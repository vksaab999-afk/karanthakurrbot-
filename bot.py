import asyncio
from datetime import datetime, timezone
import hashlib
import hmac
from io import BytesIO
import json
import logging
import mimetypes
import os
import re
from threading import Thread
import time
from urllib.parse import parse_qsl

from bson import ObjectId
from flask import Flask, Response, jsonify, render_template, request
from pymongo import ASCENDING, MongoClient
from telegram import (
    BotCommand,
    BotCommandScopeChat,
    BotCommandScopeDefault,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaAudio,
    InputMediaDocument,
    InputMediaPhoto,
    InputMediaVideo,
    MenuButtonWebApp,
    MessageEntity,
    Update,
    WebAppInfo,
)
from telegram.error import BadRequest, Forbidden, RetryAfter
from telegram.ext import (
    ApplicationBuilder,
    CallbackQueryHandler,
    ChatJoinRequestHandler,
    ChatMemberHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

# ------------------------------------------------------------------
# Logging Setup
# ------------------------------------------------------------------
logging.basicConfig(
    format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    level=logging.INFO,
)
logger = logging.getLogger(__name__)

# ------------------------------------------------------------------
# Environment & Configuration
# ------------------------------------------------------------------
TOKEN = os.environ.get("BOT_TOKEN", "").strip()
MONGO_URI = os.environ.get("MONGO_URI", "").strip()
MINIAPP_URL = os.environ.get("MINIAPP_URL", "").strip()

ADMIN_IDS_RAW = os.environ.get("ADMIN_USER_IDS", "5785924075,6477092848")
ADMIN_USER_IDS = []
for part in ADMIN_IDS_RAW.replace(";", ",").split(","):
    part = part.strip()
    if part.isdigit():
        ADMIN_USER_IDS.append(int(part))
if not ADMIN_USER_IDS:
    ADMIN_USER_IDS = [5785924075]

# ------------------------------------------------------------------
# MongoDB Connection (Pooled + Indexed)
# ------------------------------------------------------------------
if not MONGO_URI:
    raise RuntimeError("MONGO_URI environment variable missing!")

client = MongoClient(MONGO_URI, maxPoolSize=50, serverSelectionTimeoutMS=8000)
try:
    db = client.get_default_database()
except Exception:
    db = client["karanthakurrbot"]

channels_collection = db["channels"]
users_collection = db["users"]
mappings_collection = db["broadcast_mappings"]
settings_collection = db["bot_settings"]
support_messages_collection = db["support_messages"]
support_chats_collection = db["support_chats"]

try:
    support_messages_collection.create_index([("user_id", ASCENDING), ("created_at", ASCENDING)])
    support_chats_collection.create_index([("last_ts", ASCENDING)])
except Exception as e:
    logger.warning(f"Index creation warning: {e}")

# ------------------------------------------------------------------
# State Management
# ------------------------------------------------------------------
admin_modes = {}
admin_states = {}
pending_broadcast_messages = {}
pending_setup_messages = {}
admin_start_msg_buffers = {}
admin_join_msg_buffers = {}
media_group_buffers = {}

_channel_cache = {"items": [], "expires_at": 0.0}
bot_app = None
bot_loop = None

# ------------------------------------------------------------------
# Flask Web Server & Mini App Support APIs
# ------------------------------------------------------------------
app = Flask(__name__)


def _verify_init_data(init_data_str: str):
    if not init_data_str or not TOKEN:
        return None
    try:
        vals = dict(parse_qsl(init_data_str, keep_blank_values=True))
        received_hash = vals.pop("hash", None)
        if not received_hash:
            return None
        data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(vals.items()))
        secret_key = hmac.new(b"WebAppData", TOKEN.encode("utf-8"), hashlib.sha256).digest()
        calculated_hash = hmac.new(
            secret_key, data_check_string.encode("utf-8"), hashlib.sha256
        ).hexdigest()
        if not hmac.compare_digest(calculated_hash, received_hash):
            return None
        auth_date = int(vals.get("auth_date", "0") or "0")
        if auth_date and (time.time() - auth_date) > 86400:
            return None
        user_raw = vals.get("user")
        if not user_raw:
            return None
        return json.loads(user_raw)
    except Exception:
        return None


def _get_authed_admin():
    init_data = (
        request.headers.get("X-Telegram-Init-Data")
        or request.args.get("init_data")
        or (request.get_json(silent=True) or {}).get("init_data")
        or ""
    )
    user_obj = _verify_init_data(init_data)
    if not user_obj:
        return None
    uid = int(user_obj.get("id", 0) or 0)
    if uid not in ADMIN_USER_IDS:
        return None
    return uid


def _format_ts(dt):
    if not dt:
        return ""
    if isinstance(dt, (int, float)):
        dt = datetime.fromtimestamp(dt, tz=timezone.utc)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc).strftime("%H:%M")


def _extract_init_data_from_req():
    return (
        request.headers.get("X-Telegram-Init-Data")
        or request.args.get("init_data")
        or (request.get_json(silent=True) or {}).get("init_data")
        or ""
    )


def _get_authed_viewer():
    init_data = _extract_init_data_from_req()
    user_obj = _verify_init_data(init_data)
    if not user_obj:
        return None
    uid = int(user_obj.get("id", 0) or 0)
    if not uid:
        return None
    role = "admin" if uid in ADMIN_USER_IDS else "user"
    return {"user_id": uid, "role": role, "user": user_obj}


def serialize_entities(entities):
    if not entities:
        return None
    out = []
    for e in entities:
        d = {
            "type": e.type,
            "offset": e.offset,
            "length": e.length,
        }
        if getattr(e, "url", None):
            d["url"] = e.url
        if getattr(e, "user", None):
            d["user_id"] = e.user.id
        if getattr(e, "language", None):
            d["language"] = e.language
        if getattr(e, "custom_emoji_id", None):
            d["custom_emoji_id"] = e.custom_emoji_id
        out.append(d)
    return out or None


def deserialize_entities(raw_list):
    if not raw_list or not isinstance(raw_list, list):
        return None
    out = []
    for item in raw_list:
        if not isinstance(item, dict):
            continue
        etype = item.get("type")
        offset = item.get("offset")
        length = item.get("length")
        if etype is None or offset is None or length is None:
            continue
        kwargs = {}
        if item.get("url"):
            kwargs["url"] = item["url"]
        if item.get("language"):
            kwargs["language"] = item["language"]
        if item.get("custom_emoji_id"):
            kwargs["custom_emoji_id"] = str(item["custom_emoji_id"])
        try:
            out.append(MessageEntity(type=etype, offset=int(offset), length=int(length), **kwargs))
        except Exception:
            pass
    return out or None


def build_custom_emoji_entities(text: str, custom_emoji_id: str):
    if not text or not custom_emoji_id:
        return None
    cid = str(custom_emoji_id).strip()
    if not cid:
        return None
    emoji_regex = re.compile(
        "["
        "\U0001F300-\U0001F9FF"
        "\U00002600-\U000027BF"
        "\U0001FA70-\U0001FAFF"
        "\u2764\uFE0F"
        "]+"
    )
    ents = []
    for m in emoji_regex.finditer(text):
        ents.append(
            MessageEntity(
                type="custom_emoji",
                offset=m.start(),
                length=m.end() - m.start(),
                custom_emoji_id=cid,
            )
        )
    if not ents:
        ents.append(
            MessageEntity(
                type="custom_emoji",
                offset=0,
                length=min(len(text), 2),
                custom_emoji_id=cid,
            )
        )
    return ents


def extract_media_meta(msg):
    if msg.photo:
        return "photo", msg.photo[-1].file_id, "image/jpeg", (msg.caption or "")
    if msg.video:
        return "video", msg.video.file_id, (msg.video.mime_type or "video/mp4"), (msg.caption or "")
    if msg.voice:
        return "voice", msg.voice.file_id, (msg.voice.mime_type or "audio/ogg"), (msg.caption or "")
    if msg.audio:
        return "audio", msg.audio.file_id, (msg.audio.mime_type or "audio/mpeg"), (msg.caption or "")
    if msg.document:
        doc_name = msg.document.file_name or "Document"
        txt = f"{doc_name} — {msg.caption}".strip(" —") if msg.caption else doc_name
        return "document", msg.document.file_id, (msg.document.mime_type or "application/octet-stream"), txt
    if msg.sticker:
        return "sticker", msg.sticker.file_id, "image/webp", (msg.sticker.emoji or "✨")
    return "text", None, None, (msg.text or msg.caption or "")


def preview_label(msg_type, text):
    clean = (text or "").strip()
    if msg_type == "photo":
        return f"📷 Photo{': ' + clean if clean else ''}"
    if msg_type == "video":
        return f"🎥 Video{': ' + clean if clean else ''}"
    if msg_type == "voice":
        return "🎤 Voice message"
    if msg_type == "audio":
        return f"🎵 Audio{': ' + clean if clean else ''}"
    if msg_type == "document":
        return f"📎 {clean or 'Document'}"
    if msg_type == "sticker":
        return f"✨ Sticker {clean}".strip()
    return clean


def save_support_message(
    user_id: int,
    sender: str,
    text: str,
    reply_to=None,
    msg_type: str = "text",
    file_id=None,
    mime_type=None,
    tg_msg_id=None,
    entities=None,
    album_id=None,
    update_chat_summary: bool = True,
):
    now = datetime.now(timezone.utc)
    doc = {
        "user_id": int(user_id),
        "sender": sender,
        "text": text or "",
        "msg_type": msg_type or "text",
        "file_id": file_id,
        "mime_type": mime_type,
        "tg_msg_id": tg_msg_id,
        "entities": entities,
        "album_id": album_id,
        "reply_to": reply_to,
        "seen_by_admin": True if sender == "admin" else False,
        "seen_by_user": True if sender == "user" else False,
        "created_at": now,
    }
    res = support_messages_collection.insert_one(doc)
    doc["_id"] = res.inserted_id

    if update_chat_summary:
        prev = preview_label(msg_type, text)
        chat_update = {
            "$set": {
                "last_message": prev,
                "last_sender": sender,
                "last_ts": now,
            },
            "$setOnInsert": {"user_id": int(user_id)},
        }
        if sender == "user":
            chat_update["$inc"] = {"unread_count": 1}
        support_chats_collection.update_one({"user_id": int(user_id)}, chat_update, upsert=True)
    return doc


def serialize_chat_msg(m):
    has_media = bool(m.get("file_id"))
    msg_type = m.get("msg_type") or "text"
    seen = bool(m.get("seen_by_user")) if m.get("sender") == "admin" else bool(m.get("seen_by_admin"))
    return {
        "id": str(m["_id"]),
        "sender": m.get("sender"),
        "text": m.get("text", ""),
        "msg_type": msg_type,
        "has_media": has_media,
        "media_url": f"/api/media/{m['_id']}" if has_media else None,
        "album_id": m.get("album_id"),
        "tg_msg_id": m.get("tg_msg_id"),
        "reply_to": m.get("reply_to"),
        "seen": seen,
        "time": _format_ts(m.get("created_at")),
    }


def run_on_bot_loop(coro, timeout=20):
    if bot_loop and bot_loop.is_running():
        fut = asyncio.run_coroutine_threadsafe(coro, bot_loop)
        return fut.result(timeout=timeout)
    return asyncio.run(coro)


def _get_bot_username_safe():
    try:
        if bot_app and getattr(bot_app.bot, "username", None):
            return bot_app.bot.username
    except Exception:
        pass
    return ""


async def notify_admin_new_message(bot, user_obj, preview_txt):
    uid = user_obj.id
    u_doc = users_collection.find_one({"user_id": uid}) or {}
    c_doc = support_chats_collection.find_one({"user_id": uid}) or {}
    display_name = (
        u_doc.get("first_name")
        or user_obj.first_name
        or (f"@{user_obj.username}" if user_obj.username else f"User {uid}")
    )
    unread_for_user = int(c_doc.get("unread_count") or 1)
    total_unread_users = support_chats_collection.count_documents({"unread_count": {"$gt": 0}})
    total_unread_msgs = int(
        sum(
            int(x.get("unread_count") or 0)
            for x in support_chats_collection.find({"unread_count": {"$gt": 0}}, {"unread_count": 1})
        )
    )

    alert_text = (
        f"🔔 *New Support Message*\n"
        f"👤 *{display_name}* (`{uid}`)\n"
        f"💬 {preview_txt[:140]}\n"
        f"📥 Waiting: *{total_unread_users}* users ({total_unread_msgs} new msgs · {unread_for_user} in chat)"
    )
    kb = None
    if MINIAPP_URL:
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("💬 Open CHATS", web_app=WebAppInfo(url=MINIAPP_URL))]])

    for admin_id in ADMIN_USER_IDS:
        try:
            await bot.send_message(chat_id=admin_id, text=alert_text, parse_mode="Markdown", reply_markup=kb)
        except Exception:
            pass


@app.route("/")
@app.route("/miniapp/chats")
def miniapp_chats_page():
    return render_template("chats_miniapp.html")


@app.route("/api/chats")
def api_chats():
    if not _get_authed_admin():
        return jsonify({"ok": False, "error": "Unauthorized"}), 401

    chat_docs = list(support_chats_collection.find({}).sort("last_ts", -1).limit(200))
    user_ids = [int(c["user_id"]) for c in chat_docs if c.get("user_id") is not None]
    users_map = {
        int(u["user_id"]): u
        for u in users_collection.find({"user_id": {"$in": user_ids}})
    }

    items = []
    unread_users = 0
    unread_messages = 0
    for c in chat_docs:
        uid = int(c["user_id"])
        u = users_map.get(uid, {})
        first = (u.get("first_name") or "").strip()
        last = (u.get("last_name") or "").strip()
        full_name = f"{first} {last}".strip() or u.get("username") or f"User {uid}"
        uname = f"@{u['username']}" if u.get("username") else ""
        unread = int(c.get("unread_count") or 0)
        if unread > 0:
            unread_users += 1
            unread_messages += unread
        items.append({
            "user_id": uid,
            "name": full_name,
            "username": uname,
            "last_message": c.get("last_message") or "",
            "time": _format_ts(c.get("last_ts")),
            "unread": unread,
        })
    return jsonify({
        "ok": True,
        "chats": items,
        "unread_users": unread_users,
        "unread_messages": unread_messages,
        "bot_username": _get_bot_username_safe(),
    })


@app.route("/api/messages/<int:target_user_id>")
def api_messages(target_user_id):
    viewer = _get_authed_viewer()
    if not viewer:
        return jsonify({"ok": False, "error": "Unauthorized"}), 401
    if viewer["role"] != "admin" and viewer["user_id"] != int(target_user_id):
        return jsonify({"ok": False, "error": "Forbidden"}), 403

    if viewer["role"] == "admin":
        support_chats_collection.update_one(
            {"user_id": int(target_user_id)},
            {"$set": {"unread_count": 0}},
        )
        support_messages_collection.update_many(
            {"user_id": int(target_user_id), "sender": "user", "seen_by_admin": {"$ne": True}},
            {"$set": {"seen_by_admin": True}},
        )
    else:
        support_messages_collection.update_many(
            {"user_id": int(target_user_id), "sender": "admin", "seen_by_user": {"$ne": True}},
            {"$set": {"seen_by_user": True}},
        )

    msgs = list(
        support_messages_collection.find({"user_id": int(target_user_id)})
        .sort("created_at", 1)
        .limit(300)
    )
    return jsonify({
        "ok": True,
        "messages": [serialize_chat_msg(m) for m in msgs],
        "bot_username": _get_bot_username_safe(),
    })


@app.route("/api/media/<msg_id>")
def api_media(msg_id):
    viewer = _get_authed_viewer()
    if not viewer:
        return jsonify({"ok": False, "error": "Unauthorized"}), 401

    try:
        oid = ObjectId(msg_id)
    except Exception:
        return jsonify({"ok": False, "error": "Invalid id"}), 400

    doc = support_messages_collection.find_one({"_id": oid})
    if not doc or not doc.get("file_id"):
        return jsonify({"ok": False, "error": "Not found"}), 404
    if viewer["role"] != "admin" and int(doc.get("user_id", 0)) != viewer["user_id"]:
        return jsonify({"ok": False, "error": "Forbidden"}), 403

    if not bot_app:
        return jsonify({"ok": False, "error": "Bot not ready"}), 503

    async def _download():
        tg_file = await bot_app.bot.get_file(doc["file_id"])
        buf = BytesIO()
        await tg_file.download_to_memory(out=buf)
        return buf.getvalue()

    try:
        raw_bytes = run_on_bot_loop(_download(), timeout=25)
    except Exception as e:
        logger.error(f"Media download error for {msg_id}: {e}")
        return jsonify({"ok": False, "error": "Media fetch failed"}), 502

    mime = doc.get("mime_type") or "application/octet-stream"
    return Response(raw_bytes, mimetype=mime, headers={"Cache-Control": "private, max-age=300"})


@app.route("/api/send", methods=["POST"])
def api_send():
    if not _get_authed_admin():
        return jsonify({"ok": False, "error": "Unauthorized"}), 401

    data = request.get_json(silent=True) or {}
    user_id = data.get("user_id")
    text = (data.get("text") or "").strip()
    custom_emoji_id = (data.get("custom_emoji_id") or "").strip()
    reply_to = data.get("reply_to")

    if not user_id or not text:
        return jsonify({"ok": False, "error": "user_id and text required"}), 400
    if not bot_app:
        return jsonify({"ok": False, "error": "Bot not initialized"}), 503

    reply_tg_id = None
    if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
        try:
            reply_tg_id = int(reply_to["tg_msg_id"])
        except Exception:
            reply_tg_id = None

    ce_entities = build_custom_emoji_entities(text, custom_emoji_id) if custom_emoji_id else None

    async def _send():
        kwargs = {"chat_id": int(user_id), "text": text}
        if ce_entities:
            kwargs["entities"] = ce_entities
        if reply_tg_id:
            kwargs["reply_to_message_id"] = reply_tg_id
        try:
            return await bot_app.bot.send_message(**kwargs)
        except BadRequest:
            kwargs.pop("reply_to_message_id", None)
            return await bot_app.bot.send_message(**kwargs)

    try:
        sent = run_on_bot_loop(_send(), timeout=15)
    except Exception as e:
        logger.error(f"MiniApp send error to {user_id}: {e}")
        return jsonify({"ok": False, "error": "Telegram delivery failed"}), 500

    saved = save_support_message(
        user_id=int(user_id),
        sender="admin",
        text=text,
        reply_to=reply_to if isinstance(reply_to, dict) else None,
        msg_type="text",
        tg_msg_id=sent.message_id if sent else None,
        entities=serialize_entities(ce_entities),
    )
    return jsonify({"ok": True, "message": serialize_chat_msg(saved)})


@app.route("/api/send-sticker", methods=["POST"])
def api_send_sticker():
    if not _get_authed_admin():
        return jsonify({"ok": False, "error": "Unauthorized"}), 401

    data = request.get_json(silent=True) or {}
    user_id = data.get("user_id")
    file_id = (data.get("file_id") or "").strip()
    emoji_label = (data.get("emoji") or "✨").strip()
    reply_to = data.get("reply_to")

    if not user_id or not file_id:
        return jsonify({"ok": False, "error": "user_id and file_id required"}), 400
    if not bot_app:
        return jsonify({"ok": False, "error": "Bot not initialized"}), 503

    reply_tg_id = None
    if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
        try:
            reply_tg_id = int(reply_to["tg_msg_id"])
        except Exception:
            reply_tg_id = None

    async def _send_stk():
        kwargs = {"chat_id": int(user_id), "sticker": file_id}
        if reply_tg_id:
            kwargs["reply_to_message_id"] = reply_tg_id
        try:
            return await bot_app.bot.send_sticker(**kwargs)
        except BadRequest:
            kwargs.pop("reply_to_message_id", None)
            return await bot_app.bot.send_sticker(**kwargs)

    try:
        sent = run_on_bot_loop(_send_stk(), timeout=15)
        saved = save_support_message(
            user_id=int(user_id),
            sender="admin",
            text=emoji_label,
            reply_to=reply_to if isinstance(reply_to, dict) else None,
            msg_type="sticker",
            file_id=file_id,
            mime_type="image/webp",
            tg_msg_id=sent.message_id if sent else None,
        )
        return jsonify({"ok": True, "message": serialize_chat_msg(saved)})
    except Exception as e:
        logger.warning(f"Sticker send fallback to text for {user_id}: {e}")
        saved = save_support_message(
            user_id=int(user_id),
            sender="admin",
            text=emoji_label,
            reply_to=reply_to if isinstance(reply_to, dict) else None,
            msg_type="text",
        )
        return jsonify({"ok": True, "message": serialize_chat_msg(saved)})


@app.route("/api/send-media", methods=["POST"])
def api_send_media():
    if not _get_authed_admin():
        return jsonify({"ok": False, "error": "Unauthorized"}), 401

    user_id_raw = request.form.get("user_id")
    kind = (request.form.get("kind") or "auto").strip().lower()
    caption = (request.form.get("caption") or "").strip()
    custom_emoji_id = (request.form.get("custom_emoji_id") or "").strip()
    reply_raw = request.form.get("reply_to")

    files_list = request.files.getlist("files")
    if not files_list and request.files.get("file"):
        files_list = [request.files["file"]]

    if not user_id_raw or not files_list:
        return jsonify({"ok": False, "error": "user_id and file(s) required"}), 400
    if not bot_app:
        return jsonify({"ok": False, "error": "Bot not initialized"}), 503

    user_id = int(user_id_raw)
    reply_to = None
    reply_tg_id = None
    if reply_raw:
        try:
            reply_to = json.loads(reply_raw)
            if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
                reply_tg_id = int(reply_to["tg_msg_id"])
        except Exception:
            reply_to = None

    cap_entities = build_custom_emoji_entities(caption, custom_emoji_id) if (caption and custom_emoji_id) else None

    prepared_items = []
    for f_obj in files_list:
        raw_bytes = f_obj.read()
        if not raw_bytes:
            continue
        filename = f_obj.filename or "upload.bin"
        mime_type = f_obj.mimetype or mimetypes.guess_type(filename)[0] or "application/octet-stream"

        item_kind = kind
        if item_kind in ("auto", "gallery"):
            if mime_type.startswith("image/"):
                item_kind = "photo"
            elif mime_type.startswith("video/"):
                item_kind = "video"
            elif mime_type.startswith("audio/"):
                item_kind = "audio"
            else:
                item_kind = "document"

        prepared_items.append({
            "bytes": raw_bytes,
            "filename": filename,
            "mime_type": mime_type,
            "kind": item_kind,
        })

    if not prepared_items:
        return jsonify({"ok": False, "error": "Empty file(s)"}), 400

    if len(prepared_items) > 1:
        album_id = f"album_{int(time.time() * 1000)}"

        async def _send_album():
            media_group = []
            for idx, it in enumerate(prepared_items):
                bio = BytesIO(it["bytes"])
                bio.name = it["filename"]
                c_txt = caption if idx == 0 and caption else None
                c_ent = cap_entities if idx == 0 and cap_entities else None
                if it["kind"] == "photo":
                    media_group.append(InputMediaPhoto(media=bio, caption=c_txt, caption_entities=c_ent))
                elif it["kind"] == "video":
                    media_group.append(InputMediaVideo(media=bio, caption=c_txt, caption_entities=c_ent))
                elif it["kind"] == "audio":
                    media_group.append(InputMediaAudio(media=bio, caption=c_txt, caption_entities=c_ent))
                else:
                    media_group.append(InputMediaDocument(media=bio, caption=c_txt, caption_entities=c_ent))

            kwargs = {"chat_id": user_id, "media": media_group}
            if reply_tg_id:
                kwargs["reply_to_message_id"] = reply_tg_id
            try:
                return await bot_app.bot.send_media_group(**kwargs)
            except BadRequest:
                kwargs.pop("reply_to_message_id", None)
                return await bot_app.bot.send_media_group(**kwargs)

        try:
            sent_list = run_on_bot_loop(_send_album(), timeout=45)
        except Exception as e:
            logger.error(f"Album send error to {user_id}: {e}")
            return jsonify({"ok": False, "error": "Telegram gallery delivery failed"}), 500

        last_saved = None
        for idx, it in enumerate(prepared_items):
            sent_m = sent_list[idx] if sent_list and idx < len(sent_list) else None
            saved_fid = None
            if sent_m:
                if sent_m.photo:
                    saved_fid = sent_m.photo[-1].file_id
                elif sent_m.video:
                    saved_fid = sent_m.video.file_id
                elif sent_m.audio:
                    saved_fid = sent_m.audio.file_id
                elif sent_m.document:
                    saved_fid = sent_m.document.file_id

            saved_doc = save_support_message(
                user_id=user_id,
                sender="admin",
                text=(caption if idx == 0 else "") or (it["filename"] if it["kind"] == "document" else ""),
                reply_to=reply_to if idx == 0 else None,
                msg_type=it["kind"],
                file_id=saved_fid,
                mime_type=it["mime_type"],
                tg_msg_id=sent_m.message_id if sent_m else None,
                entities=serialize_entities(cap_entities) if (idx == 0 and caption) else None,
                album_id=album_id,
                update_chat_summary=(idx == len(prepared_items) - 1),
            )
            last_saved = saved_doc

        return jsonify({"ok": True, "message": serialize_chat_msg(last_saved)})

    one = prepared_items[0]
    raw_bytes = one["bytes"]
    filename = one["filename"]
    mime_type = one["mime_type"]
    item_kind = one["kind"]

    async def _send_single():
        bio = BytesIO(raw_bytes)
        bio.name = filename
        kwargs = {}
        if caption:
            kwargs["caption"] = caption
        if cap_entities:
            kwargs["caption_entities"] = cap_entities
        if reply_tg_id:
            kwargs["reply_to_message_id"] = reply_tg_id

        try:
            if item_kind == "photo":
                return await bot_app.bot.send_photo(chat_id=user_id, photo=bio, **kwargs)
            if item_kind == "video":
                return await bot_app.bot.send_video(chat_id=user_id, video=bio, **kwargs)
            if item_kind == "voice":
                return await bot_app.bot.send_voice(chat_id=user_id, voice=bio, **kwargs)
            if item_kind == "audio":
                return await bot_app.bot.send_audio(chat_id=user_id, audio=bio, **kwargs)
            return await bot_app.bot.send_document(chat_id=user_id, document=bio, **kwargs)
        except BadRequest:
            kwargs.pop("reply_to_message_id", None)
            kwargs.pop("caption_entities", None)
            bio.seek(0)
            if item_kind == "photo":
                return await bot_app.bot.send_photo(chat_id=user_id, photo=bio, **kwargs)
            if item_kind == "video":
                return await bot_app.bot.send_video(chat_id=user_id, video=bio, **kwargs)
            if item_kind == "voice":
                return await bot_app.bot.send_voice(chat_id=user_id, voice=bio, **kwargs)
            if item_kind == "audio":
                return await bot_app.bot.send_audio(chat_id=user_id, audio=bio, **kwargs)
            return await bot_app.bot.send_document(chat_id=user_id, document=bio, **kwargs)

    try:
        sent = run_on_bot_loop(_send_single(), timeout=30)
    except Exception as e:
        logger.error(f"Media send error to {user_id}: {e}")
        return jsonify({"ok": False, "error": "Telegram media delivery failed"}), 500

    saved_file_id = None
    if sent:
        if sent.photo:
            saved_file_id = sent.photo[-1].file_id
        elif sent.video:
            saved_file_id = sent.video.file_id
        elif sent.voice:
            saved_file_id = sent.voice.file_id
        elif sent.audio:
            saved_file_id = sent.audio.file_id
        elif sent.document:
            saved_file_id = sent.document.file_id

    saved = save_support_message(
        user_id=user_id,
        sender="admin",
        text=caption or (filename if item_kind == "document" else ""),
        reply_to=reply_to,
        msg_type=item_kind,
        file_id=saved_file_id,
        mime_type=mime_type,
        tg_msg_id=sent.message_id if sent else None,
        entities=serialize_entities(cap_entities) if caption else None,
    )
    return jsonify({"ok": True, "message": serialize_chat_msg(saved)})


def run_flask():
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port)


def keep_alive():
    t = Thread(target=run_flask, daemon=True)
    t.start()


# ------------------------------------------------------------------
# HELPER: Cached Live Active Admin Channels (Fast & Non-Blocking)
# ------------------------------------------------------------------
async def get_live_active_channels(bot, force_refresh=False):
    now = time.monotonic()
    if not force_refresh and _channel_cache["items"] and now < _channel_cache["expires_at"]:
        return _channel_cache["items"]

    all_channels = list(channels_collection.find({}))

    async def check_ch(ch):
        ch_id = ch["chat_id"]
        try:
            member = await bot.get_chat_member(chat_id=ch_id, user_id=bot.id)
            if member.status in ("administrator", "creator"):
                return ch
            channels_collection.delete_one({"chat_id": ch_id})
        except Exception:
            channels_collection.delete_one({"chat_id": ch_id})
        return None

    checked = await asyncio.gather(*(check_ch(c) for c in all_channels))
    valid_channels = [c for c in checked if c is not None]
    _channel_cache["items"] = valid_channels
    _channel_cache["expires_at"] = now + 30.0
    return valid_channels


# ------------------------------------------------------------------
# EXACT MENU COMMANDS SETUP + ADMIN CHATS MINI APP BUTTON
# ------------------------------------------------------------------
async def setup_bot_commands(application):
    try:
        user_commands = [
            BotCommand("start", "🚀 Start Bot / Refresh karne ke liye ✅")
        ]
        await application.bot.set_my_commands(
            commands=user_commands,
            scope=BotCommandScopeDefault(),
        )

        admin_commands = [
            BotCommand("start", "🚀 Start Bot / Refresh karne ke liye ✅"),
            BotCommand("updatestartmsg", "✏️ Set / Update Custom /start Messages ✅"),
            BotCommand("updatejoinrequest", "🤝 Set / Update Custom Join Request Welcome Messages ✅"),
            BotCommand("prediction", "📢 prediction dene or kon konse channel pe prediction dena hai set karne ke liye ✅"),
            BotCommand("broadcast", "🫂 User's ko broadcast karne ke liye ✅"),
            BotCommand("welcome", "🤝 automatic welcome msg kon konse channel pe jana chahiya kon konse pe nahi set karne ke liye ✅"),
            BotCommand("joinrequest", "📥 konse channel me join request auto accept honi chahiya konse me nahi set karne ke liye ✅"),
            BotCommand("quiz", "🧩 channel ya User's ko quiz bhejne ke liye ✅"),
            BotCommand("poll", "📊 channel ya User's ko poll bhejne ke liye ✅"),
            BotCommand("stats", "📊 View Bot Statistics dekhne ke liye ✅"),
            BotCommand("del", "🗑 channel pe dale kishi prediction ko delete karne ke liye 🟢"),
        ]

        for admin_id in ADMIN_USER_IDS:
            try:
                await application.bot.set_my_commands(
                    commands=admin_commands,
                    scope=BotCommandScopeChat(chat_id=admin_id),
                )
                if MINIAPP_URL:
                    await application.bot.set_chat_menu_button(
                        chat_id=admin_id,
                        menu_button=MenuButtonWebApp(
                            text="CHATS",
                            web_app=WebAppInfo(url=MINIAPP_URL),
                        ),
                    )
                logger.info(f"✅ Exact Admin Menu Commands applied for Admin ID: {admin_id}")
            except Exception as err:
                logger.error(f"Could not set commands for admin {admin_id}: {err}")

    except Exception as e:
        logger.error(f"❌ Error setting bot commands: {e}")


# ------------------------------------------------------------------
# STYLED BUTTON HELPER
# ------------------------------------------------------------------
def styled_button(text, *, style=None, icon_custom_emoji_id=None, url=None, callback_data=None):
    action = {"url": url} if url else {"callback_data": callback_data or "noop"}
    api_kwargs = {}

    if style:
        api_kwargs["style"] = str(style).strip()
    if icon_custom_emoji_id:
        api_kwargs["icon_custom_emoji_id"] = str(icon_custom_emoji_id).strip()

    if api_kwargs:
        try:
            return InlineKeyboardButton(text=text, api_kwargs=api_kwargs, **action)
        except Exception:
            return InlineKeyboardButton(text=text, **action)
    return InlineKeyboardButton(text=text, **action)


# ------------------------------------------------------------------
# Settings Helper Functions
# ------------------------------------------------------------------
def get_welcome_settings():
    doc = settings_collection.find_one({"_id": "welcome_config"})
    if not doc:
        default_settings = {
            "_id": "welcome_config",
            "custom_start_msgs": [],
            "custom_join_msgs": [],
        }
        settings_collection.insert_one(default_settings)
        return default_settings
    return doc


def update_welcome_setting(key_dict):
    settings_collection.update_one(
        {"_id": "welcome_config"},
        {"$set": key_dict},
        upsert=True,
    )


def build_inline_keyboard(buttons_list):
    if not buttons_list:
        return None
    keyboard = []
    for btn in buttons_list:
        text = btn.get("text", "Button")
        url = btn.get("url")
        style = btn.get("style")
        icon_id = btn.get("icon_id")

        if url:
            btn_obj = styled_button(text=text, url=url, style=style, icon_custom_emoji_id=icon_id)
            keyboard.append([btn_obj])

    return InlineKeyboardMarkup(keyboard) if keyboard else None


def parse_buttons_text(raw_text):
    lines = raw_text.strip().split("\n")
    buttons = []
    target = "video"

    for line in lines:
        line = line.strip()
        if not line:
            continue

        if line.lower().startswith("target:") or line.lower() in ["video", "apk", "audio"]:
            target_val = line.split(":", 1)[1].strip().lower() if ":" in line else line.lower()
            if "video" in target_val:
                target = "video"
            elif "apk" in target_val or "doc" in target_val:
                target = "apk"
            elif "audio" in target_val or "voice" in target_val:
                target = "audio"
            continue

        if "http://" in line or "https://" in line or "t.me" in line:
            style_val = None
            icon_val = None

            if "| style" in line.lower():
                parts_s = re.split(r"\|\s*style\s*:", line, flags=re.IGNORECASE)
                style_val = parts_s[1].strip().split()[0].strip()
                line = parts_s[0].strip()

            if "| icon" in line.lower():
                parts_i = re.split(r"\|\s*icon\s*:", line, flags=re.IGNORECASE)
                icon_val = parts_i[1].strip().split()[0].strip(" []")
                line = parts_i[0].strip()

            cleaned_line = re.sub(r"button\s*\d+\s*:", "", line, flags=re.IGNORECASE).strip()

            subparts = cleaned_line.rsplit("http", 1)
            if len(subparts) == 2:
                label_part = subparts[0].strip(" -:")
                link_part = "http" + subparts[1].strip()
                if label_part and link_part:
                    buttons.append({
                        "text": label_part,
                        "url": link_part,
                        "style": style_val,
                        "icon_id": icon_val,
                    })

    return buttons, target


async def safe_call(coro_factory, retries: int = 3):
    for attempt in range(retries):
        try:
            return await coro_factory()
        except RetryAfter as e:
            wait = int(e.retry_after) + 1
            logger.warning(f"FloodWait encountered. Retrying in {wait}s...")
            await asyncio.sleep(wait)
        except (Forbidden, BadRequest) as e:
            logger.error(f"Failed call permanently: {e}")
            raise
        except Exception as e:
            logger.warning(f"Transient error: {e}. Retrying... (Attempt {attempt+1}/{retries})")
            await asyncio.sleep(1.5)
    return await coro_factory()


# ------------------------------------------------------------------
# RAW NATIVE ENGINE (PRESERVES ANIMATED CUSTOM EMOJIS FULLY)
# ------------------------------------------------------------------
async def send_clean_with_entities(
    bot,
    chat_id,
    message,
    reply_to_channel_msg_id=None,
    message_thread_id=None,
    custom_reply_markup=None,
    override_text=None,
    override_caption=None,
):
    reply_markup_to_use = custom_reply_markup if custom_reply_markup is not None else message.reply_markup

    if message.poll:
        async def _send_poll():
            poll = message.poll
            options = [opt.text for opt in poll.options]
            poll_kwargs = {
                "chat_id": chat_id,
                "question": poll.question,
                "options": options,
                "is_anonymous": poll.is_anonymous,
                "type": poll.type,
                "allows_multiple_answers": poll.allows_multiple_answers,
            }
            if poll.type == "quiz":
                if poll.correct_option_id is not None:
                    poll_kwargs["correct_option_id"] = poll.correct_option_id
                if poll.explanation:
                    poll_kwargs["explanation"] = poll.explanation
                    poll_kwargs["explanation_entities"] = poll.explanation_entities
            return await bot.send_poll(**poll_kwargs)
        return await safe_call(_send_poll)

    if override_text is not None or override_caption is not None:
        if message.text:
            async def _send_txt():
                return await bot.send_message(
                    chat_id=chat_id,
                    text=override_text,
                    entities=message.entities,
                    reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use,
                    disable_web_page_preview=False,
                )
            return await safe_call(_send_txt)

        if message.photo:
            async def _send_ph():
                return await bot.send_photo(
                    chat_id=chat_id,
                    photo=message.photo[-1].file_id,
                    caption=override_caption,
                    caption_entities=message.caption_entities,
                    reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use,
                )
            return await safe_call(_send_ph)

        if message.video:
            async def _send_vid():
                return await bot.send_video(
                    chat_id=chat_id,
                    video=message.video.file_id,
                    caption=override_caption,
                    caption_entities=message.caption_entities,
                    reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use,
                )
            return await safe_call(_send_vid)

        if message.document:
            async def _send_doc():
                return await bot.send_document(
                    chat_id=chat_id,
                    document=message.document.file_id,
                    caption=override_caption,
                    caption_entities=message.caption_entities,
                    reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use,
                )
            return await safe_call(_send_doc)

        if message.audio or message.voice:
            file_id = message.audio.file_id if message.audio else message.voice.file_id
            async def _send_aud():
                return await bot.send_audio(
                    chat_id=chat_id,
                    audio=file_id,
                    caption=override_caption,
                    caption_entities=message.caption_entities,
                    reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use,
                )
            return await safe_call(_send_aud)

    async def _native_copy():
        return await bot.copy_message(
            chat_id=chat_id,
            from_chat_id=message.chat_id,
            message_id=message.message_id,
            reply_to_message_id=reply_to_channel_msg_id,
            message_thread_id=message_thread_id,
            reply_markup=reply_markup_to_use,
        )
    return await safe_call(_native_copy)


async def send_media_group_intact(bot, target_chat_id, messages_list, message_thread_id=None):
    media_items = []
    markup_to_use = None

    for idx, msg in enumerate(messages_list):
        caption = msg.get("caption") if isinstance(msg, dict) else (msg.caption or None)
        entities = deserialize_entities(msg.get("entities")) if isinstance(msg, dict) else (msg.caption_entities or None)
        buttons = msg.get("buttons") if isinstance(msg, dict) else None

        if buttons and idx == len(messages_list) - 1:
            markup_to_use = build_inline_keyboard(buttons)

        if isinstance(msg, dict):
            file_id = msg.get("file_id")
            m_type = msg.get("type")
        else:
            file_id = (
                msg.photo[-1].file_id
                if msg.photo
                else (
                    msg.video.file_id
                    if msg.video
                    else (
                        msg.document.file_id
                        if msg.document
                        else (msg.audio.file_id if msg.audio else (msg.voice.file_id if msg.voice else None))
                    )
                )
            )
            m_type = "photo" if msg.photo else ("video" if msg.video else ("document" if msg.document else "audio"))

        if not file_id:
            continue

        if m_type == "photo":
            media_items.append(InputMediaPhoto(media=file_id, caption=caption, caption_entities=entities))
        elif m_type == "video":
            media_items.append(InputMediaVideo(media=file_id, caption=caption, caption_entities=entities))
        elif m_type == "document":
            media_items.append(InputMediaDocument(media=file_id, caption=caption, caption_entities=entities))
        elif m_type == "audio":
            media_items.append(InputMediaAudio(media=file_id, caption=caption, caption_entities=entities))

    if media_items:
        async def _send_group():
            kwargs = {"chat_id": target_chat_id, "media": media_items}
            if message_thread_id:
                kwargs["message_thread_id"] = message_thread_id
            return await bot.send_media_group(**kwargs)

        sent_group = await safe_call(_send_group)
        if markup_to_use and sent_group:
            try:
                last_sent_msg = sent_group[-1]
                await bot.edit_message_reply_markup(
                    chat_id=target_chat_id,
                    message_id=last_sent_msg.message_id,
                    reply_markup=markup_to_use,
                )
            except Exception:
                pass
        return sent_group


async def deliver_custom_message_list(bot, target_chat_id, user_first_name, custom_msgs):
    for entry in custom_msgs:
        try:
            if isinstance(entry, list):
                await send_media_group_intact(bot, target_chat_id, entry)
            elif isinstance(entry, dict):
                msg_type = entry.get("type")
                file_id = entry.get("file_id")
                caption = entry.get("caption")
                if caption:
                    caption = caption.replace("{name}", f"**{user_first_name}**")
                entities = deserialize_entities(entry.get("entities"))
                buttons = entry.get("buttons")
                markup = build_inline_keyboard(buttons) if buttons else None

                if msg_type == "text":
                    text_content = entry.get("text", "")
                    text_content = text_content.replace("{name}", f"**{user_first_name}**")
                    await bot.send_message(
                        chat_id=target_chat_id,
                        text=text_content,
                        entities=entities,
                        reply_markup=markup,
                        parse_mode="Markdown" if not entities else None,
                    )
                elif msg_type == "photo":
                    await bot.send_photo(chat_id=target_chat_id, photo=file_id, caption=caption, caption_entities=entities, reply_markup=markup)
                elif msg_type == "video":
                    await bot.send_video(chat_id=target_chat_id, video=file_id, caption=caption, caption_entities=entities, reply_markup=markup)
                elif msg_type == "document":
                    await bot.send_document(chat_id=target_chat_id, document=file_id, caption=caption, caption_entities=entities, reply_markup=markup)
                elif msg_type == "audio":
                    await bot.send_audio(chat_id=target_chat_id, audio=file_id, caption=caption, caption_entities=entities, reply_markup=markup)
                elif msg_type == "voice":
                    await bot.send_voice(chat_id=target_chat_id, voice=file_id, caption=caption, caption_entities=entities, reply_markup=markup)

            await asyncio.sleep(0.2)
        except Exception as e:
            logger.error(f"Error delivering custom message item: {e}")


# ------------------------------------------------------------------
# Track Channel Members
# ------------------------------------------------------------------
async def track_chat_member(update: Update, context: ContextTypes.DEFAULT_TYPE):
    result = update.my_chat_member
    if not result or result.chat.type != "channel":
        return

    chat = result.chat
    new_status = result.new_chat_member.status
    if new_status in ("administrator", "creator"):
        channels_collection.update_one(
            {"chat_id": chat.id},
            {"$setOnInsert": {
                "title": chat.title,
                "username": chat.username,
                "welcome_enabled": True,
                "prediction_enabled": True,
                "auto_accept_enabled": True,
            }},
            upsert=True,
        )
        _channel_cache["expires_at"] = 0.0
    elif new_status in ("left", "kicked", "member"):
        channels_collection.delete_one({"chat_id": chat.id})
        _channel_cache["expires_at"] = 0.0


# ------------------------------------------------------------------
# Join Request Handler
# ------------------------------------------------------------------
async def handle_join_request(update: Update, context: ContextTypes.DEFAULT_TYPE):
    request_obj = update.chat_join_request
    if not request_obj:
        return

    chat_id = request_obj.chat.id
    ch_doc = channels_collection.find_one({"chat_id": chat_id})

    auto_accept = ch_doc.get("auto_accept_enabled", True) if ch_doc else True
    if auto_accept:
        try:
            await request_obj.approve()
        except Exception as e:
            logger.error(f"Failed to approve join request in {chat_id}: {e}")

    if ch_doc and not ch_doc.get("welcome_enabled", True):
        return

    user = request_obj.from_user
    settings = get_welcome_settings()
    user_first_name = user.first_name or "User"

    users_collection.update_one(
        {"user_id": user.id},
        {"$setOnInsert": {"user_id": user.id, "first_name": user.first_name, "username": user.username}},
        upsert=True,
    )

    custom_join_msgs = settings.get("custom_join_msgs", [])
    if custom_join_msgs:
        await deliver_custom_message_list(context.bot, user.id, user_first_name, custom_join_msgs)
    elif settings.get("video_id"):
        try:
            vid_cap = (settings.get("video_caption") or "").replace("{name}", f"**{user_first_name}**")
            vid_entities = deserialize_entities(settings.get("video_entities"))
            vid_markup = build_inline_keyboard(settings.get("video_buttons"))

            await context.bot.send_video(
                chat_id=user.id,
                video=settings["video_id"],
                caption=vid_cap if vid_cap else None,
                caption_entities=vid_entities,
                reply_markup=vid_markup,
            )
        except Exception as e:
            logger.error(f"Error sending video to {user.id}: {e}")


# ------------------------------------------------------------------
# Callback Query Handler
# ------------------------------------------------------------------
async def handle_callback_query(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    user = query.from_user
    await query.answer()

    if user.id not in ADMIN_USER_IDS:
        return

    if query.data.startswith("toggle_accept_"):
        ch_id = int(query.data.split("toggle_accept_")[1])
        ch = channels_collection.find_one({"chat_id": ch_id})
        if ch:
            current_st = ch.get("auto_accept_enabled", True)
            channels_collection.update_one({"chat_id": ch_id}, {"$set": {"auto_accept_enabled": not current_st}})
            _channel_cache["expires_at"] = 0.0
            await show_join_request_channels_menu(query, context, is_edit=True)
        return

    if query.data.startswith("toggle_wel_"):
        ch_id = int(query.data.split("toggle_wel_")[1])
        ch = channels_collection.find_one({"chat_id": ch_id})
        if ch:
            current_st = ch.get("welcome_enabled", True)
            channels_collection.update_one({"chat_id": ch_id}, {"$set": {"welcome_enabled": not current_st}})
            _channel_cache["expires_at"] = 0.0
            await show_welcome_channels_menu(query, context, is_edit=True)
        return

    if query.data.startswith("toggle_pred_"):
        ch_id = int(query.data.split("toggle_pred_")[1])
        ch = channels_collection.find_one({"chat_id": ch_id})
        if ch:
            current_st = ch.get("prediction_enabled", True)
            channels_collection.update_one({"chat_id": ch_id}, {"$set": {"prediction_enabled": not current_st}})
            _channel_cache["expires_at"] = 0.0
            await show_prediction_channels_menu(query, context, is_edit=True)
        return

    if query.data == "set_custom_buttons":
        admin_states[user.id] = "awaiting_custom_buttons"
        instr = (
            "🔘 **ADD STYLED & EMOJI ICON BUTTONS**\n\n"
            "Format mein message bhejey:\n\n"
            "`Button 1 : AGENT CHANNEL - https://t.me/+aO4PoFUq5gU4YmNl | icon : 5418063924933173277 | style : success`\n\n"
            "`Button 2 : VKADDAGENCY - https://t.me/+rQ8jUMlvyZozNmE1 | icon : 4990182601252668309 | style : primary`\n\n"
            "`Target: Video`"
        )
        await query.edit_message_text(instr, parse_mode="Markdown")


# ------------------------------------------------------------------
# Interactive Channel Selectors Helper Functions
# ------------------------------------------------------------------
async def show_join_request_channels_menu(target_obj, context, is_edit=False):
    all_channels = await get_live_active_channels(context.bot, force_refresh=True)
    if not all_channels:
        msg = "⚠️ Kisi channel me bot Admin nahi hai!"
        if is_edit:
            await target_obj.edit_message_text(msg)
        else:
            await target_obj.message.reply_text(msg)
        return

    keyboard = []
    for ch in all_channels:
        title = ch.get("title", f"Channel {ch['chat_id']}")
        is_enabled = ch.get("auto_accept_enabled", True)
        status_str = "⚡ Auto-Accept: ON" if is_enabled else "🛑 Auto-Accept: OFF (Manual)"
        keyboard.append([InlineKeyboardButton(f"{title} | {status_str}", callback_data=f"toggle_accept_{ch['chat_id']}")])

    markup = InlineKeyboardMarkup(keyboard)
    text = (
        "📥 **JOIN REQUEST AUTO-ACCEPT SETTINGS**\n\n"
        "Jis channel me **Instant Auto-Accept** chahiye uspar `⚡ ON` rakhein.\n"
        "Agar **Manually Accept** karna chahte hain toh click karke `🛑 OFF` kar dein:"
    )
    if is_edit:
        await target_obj.edit_message_text(text, reply_markup=markup, parse_mode="Markdown")
    else:
        await target_obj.message.reply_text(text, reply_markup=markup, parse_mode="Markdown")


async def show_welcome_channels_menu(target_obj, context, is_edit=False):
    all_channels = await get_live_active_channels(context.bot, force_refresh=True)
    if not all_channels:
        msg = "⚠️ Kisi channel me bot Admin nahi hai!"
        if is_edit:
            await target_obj.edit_message_text(msg)
        else:
            await target_obj.message.reply_text(msg)
        return

    keyboard = []
    for ch in all_channels:
        title = ch.get("title", f"Channel {ch['chat_id']}")
        is_enabled = ch.get("welcome_enabled", True)
        status_icon = "✅" if is_enabled else "❌"
        keyboard.append([InlineKeyboardButton(f"{status_icon} {title}", callback_data=f"toggle_wel_{ch['chat_id']}")])

    markup = InlineKeyboardMarkup(keyboard)
    text = "⚙️ **AUTO-WELCOME CHANNEL SETTINGS**\n\nJis channel me Auto-Welcome ON rakhna hai uspar ✅ click karein, jisme OFF rakhna hai uspar ❌ click karein:"
    if is_edit:
        await target_obj.edit_message_text(text, reply_markup=markup, parse_mode="Markdown")
    else:
        await target_obj.message.reply_text(text, reply_markup=markup, parse_mode="Markdown")


async def show_prediction_channels_menu(target_obj, context, is_edit=False):
    all_channels = await get_live_active_channels(context.bot, force_refresh=True)
    if not all_channels:
        msg = "⚠️ Kisi channel me bot Admin nahi hai!"
        if is_edit:
            await target_obj.edit_message_text(msg)
        else:
            await target_obj.message.reply_text(msg)
        return

    keyboard = []
    for ch in all_channels:
        title = ch.get("title", f"Channel {ch['chat_id']}")
        is_enabled = ch.get("prediction_enabled", True)
        status_icon = "✅" if is_enabled else "❌"
        keyboard.append([InlineKeyboardButton(f"{status_icon} {title}", callback_data=f"toggle_pred_{ch['chat_id']}")])

    markup = InlineKeyboardMarkup(keyboard)
    text = "📢 **PREDICTION MODE CHANNEL SETTINGS**\n\nPrediction Mode Active hai! Jinn channels par message post hona chahiye wahan ✅ select rakhein:"
    if is_edit:
        await target_obj.edit_message_text(text, reply_markup=markup, parse_mode="Markdown")
    else:
        await target_obj.message.reply_text(text, reply_markup=markup, parse_mode="Markdown")


# ------------------------------------------------------------------
# Admin & User Commands Setup
# ------------------------------------------------------------------
async def start_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    users_collection.update_one(
        {"user_id": user.id},
        {"$setOnInsert": {"user_id": user.id, "first_name": user.first_name, "username": user.username}},
        upsert=True,
    )

    if user.id not in ADMIN_USER_IDS:
        support_messages_collection.update_many(
            {"user_id": user.id, "sender": "admin", "seen_by_user": {"$ne": True}},
            {"$set": {"seen_by_user": True}},
        )

    if user.id in ADMIN_USER_IDS and MINIAPP_URL:
        try:
            await context.bot.set_chat_menu_button(
                chat_id=user.id,
                menu_button=MenuButtonWebApp(text="CHATS", web_app=WebAppInfo(url=MINIAPP_URL)),
            )
        except Exception as e:
            logger.error(f"Menu button error: {e}")

    settings = get_welcome_settings()
    custom_msgs = settings.get("custom_start_msgs", [])

    if custom_msgs:
        await deliver_custom_message_list(context.bot, user.id, user.first_name, custom_msgs)
    else:
        await update.message.reply_text(
            f"👋 Welcome {user.first_name}!\nAapka swagat hai. Aap jo bhi message bhejenge, hamari team tak pahunch jayega."
        )


async def update_start_msg_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return

    admin_states[user.id] = "awaiting_start_msgs_setup"
    admin_start_msg_buffers[user.id] = []

    instr = (
        "✏️ **CUSTOM /START MESSAGE SETUP MODE ACTIVE!**\n\n"
        "Aap jo jo media ya text `/start` dabane par user ko bhejna chahte hain, bhejin.\n"
        "*(Agar kishi message ke sath button lagana ho, toh message ke sath `/iwantaddbutton` likh kar bhejin)*\n\n"
        "Jab saare messages bhej lein, toh niche **`done`** likh kar bhej dein!"
    )
    await update.message.reply_text(instr, parse_mode="Markdown")


async def update_join_request_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return

    admin_states[user.id] = "awaiting_join_msgs_setup"
    admin_join_msg_buffers[user.id] = []

    instr = (
        "✏️ **CUSTOM /UPDATEJOINREQUEST SETUP MODE ACTIVE!**\n\n"
        "Aap jo jo media ya text Join Request accept hone par user ko welcome me bhejna chahte hain, bhejin.\n"
        "*(Agar kishi message ke sath button lagana ho, toh message ke sath `/iwantaddbutton` likh kar bhejin)*\n\n"
        "Jab saare messages bhej lein, toh niche **`done`** likh kar bhej dein!"
    )
    await update.message.reply_text(instr, parse_mode="Markdown")


async def prediction_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return
    admin_modes[user.id] = "channel"
    await show_prediction_channels_menu(update, context)


async def broadcast_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return
    admin_modes[user.id] = "user"
    await update.message.reply_text(
        "👥 **User Broadcast Mode Active!**\n\nAb aap jo bhi message DM me bhejenge, woh **Channels me nahi jayega**, sirf Bot ke **Users** ko private chat me jayega.",
        parse_mode="Markdown",
    )


async def welcome_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return
    await show_welcome_channels_menu(update, context)


async def joinrequest_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return
    await show_join_request_channels_menu(update, context)


async def quiz_poll_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return

    msg_text = update.message.text.strip()
    cmd = "/quiz" if msg_text.lower().startswith("/quiz") else "/poll"

    content = msg_text[len(cmd) :].strip()
    if not content:
        await update.message.reply_text(f"⚠️ Usage:\n`{cmd} Question | Option 1 | Option 2`", parse_mode="Markdown")
        return

    if "|" in content:
        parts = [p.strip() for p in content.split("|") if p.strip()]
    else:
        lines = [line.strip() for line in content.split("\n") if line.strip()]
        parts = []
        for line in lines:
            cleaned = re.sub(r"^(Question\s*[-:]*|\d+[\.\)]\s*|Option\s*\d*[-:]*)", "", line, flags=re.IGNORECASE).strip()
            if cleaned:
                parts.append(cleaned)

    if cmd == "/poll":
        if len(parts) < 3:
            await update.message.reply_text("⚠️ `/poll Question | Option 1 | Option 2` Format me bhejey!")
            return
        question = parts[0]
        options = parts[1:]
        is_quiz = False
        correct_id = None
    else:
        if len(parts) < 4:
            await update.message.reply_text("⚠️ `/quiz Question | Option 1 | Option 2 | 1` Format me bhejey!")
            return
        try:
            correct_id = int(parts[-1]) - 1
            question = parts[0]
            options = parts[1:-1]
            is_quiz = True
        except ValueError:
            await update.message.reply_text("⚠️ Quiz me last part correct option index hona chahiye!")
            return

    current_mode = admin_modes.get(user.id, "channel")

    if current_mode == "channel":
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) is not False]
        if not active_channels:
            await update.message.reply_text("⚠️ Koi bhi channel Prediction ke liye selected nahi hai!")
            return

        async def send_to_ch(ch):
            ch_id = ch["chat_id"]
            try:
                poll_kwargs = {
                    "chat_id": ch_id,
                    "question": question,
                    "options": options,
                    "is_anonymous": True,
                    "type": "quiz" if is_quiz else "regular",
                }
                if is_quiz and correct_id is not None:
                    poll_kwargs["correct_option_id"] = correct_id
                await context.bot.send_poll(**poll_kwargs)
                return True
            except Exception:
                channels_collection.delete_one({"chat_id": ch_id})
                return False

        results = await asyncio.gather(*(send_to_ch(ch) for ch in active_channels))
        success = sum(1 for r in results if r)
        prefix_icon = "💡" if is_quiz else "📊"
        msg_type = "Quiz" if is_quiz else "Poll"
        await update.message.reply_text(f"{prefix_icon} {msg_type} broadcasted to {success}/{len(active_channels)} Selected Channels!")

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}))
        success = 0
        queue = asyncio.Queue()

        for u in all_users:
            await queue.put(u["user_id"])

        async def poll_worker():
            nonlocal success
            while not queue.empty():
                u_id = await queue.get()
                try:
                    poll_kwargs = {
                        "chat_id": u_id,
                        "question": question,
                        "options": options,
                        "is_anonymous": True,
                        "type": "quiz" if is_quiz else "regular",
                    }
                    if is_quiz and correct_id is not None:
                        poll_kwargs["correct_option_id"] = correct_id
                    await context.bot.send_poll(**poll_kwargs)
                    success += 1
                    await asyncio.sleep(0.02)
                except Exception:
                    pass
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(poll_worker()) for _ in range(16)]
        await queue.join()
        for w in workers:
            w.cancel()

        prefix_icon = "💡" if is_quiz else "📊"
        msg_type = "Quiz" if is_quiz else "Poll"
        await update.message.reply_text(f"{prefix_icon} {msg_type} broadcasted to {success}/{len(all_users)} Users!")


async def stats_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return

    total_users = users_collection.count_documents({"user_id": {"$nin": ADMIN_USER_IDS}})
    live_channels = await get_live_active_channels(context.bot)
    total_channels = len(live_channels)
    current_mode = admin_modes.get(user.id, "channel")

    mode_str = "📢 Prediction Mode (Channels)" if current_mode == "channel" else "👥 Broadcast Mode (Users)"

    stats_text = (
        "📊 **BOT STATISTICS**\n\n"
        f"👥 **Total Bot Users:** `{total_users}`\n"
        f"📢 **Connected Channels:** `{total_channels}`\n"
        f"⚙️ **Current Mode:** {mode_str}"
    )

    await update.message.reply_text(stats_text, parse_mode="Markdown")


async def delete_broadcast(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if user.id not in ADMIN_USER_IDS:
        return

    message = update.message
    if not message.reply_to_message:
        await message.reply_text("⚠️ Kripya us message par reply karke /del likhein.")
        return

    replied_msg_id = message.reply_to_message.message_id
    mapping = mappings_collection.find_one({"admin_msg_id": replied_msg_id})

    if not mapping:
        await message.reply_text("⚠️ Yeh message kisi broadcast record mein nahi mila.")
        return

    channel_msg_map = mapping["channels"]

    async def delete_one(ch_str_id, ch_msg_id):
        try:
            await context.bot.delete_message(chat_id=int(ch_str_id), message_id=ch_msg_id)
            return True
        except Exception:
            return False

    results = await asyncio.gather(*(delete_one(cid, mid) for cid, mid in channel_msg_map.items()))
    deleted_count = sum(1 for r in results if r)

    mappings_collection.delete_one({"admin_msg_id": replied_msg_id})
    await message.reply_text(f"🗑️ Message deleted from {deleted_count} channels!")


# ------------------------------------------------------------------
# Execution Helper for Dynamic Button Broadcast Dispatch
# ------------------------------------------------------------------
async def dispatch_broadcast_with_markup(
    context: ContextTypes.DEFAULT_TYPE,
    admin_id: int,
    message,
    custom_markup,
    override_text=None,
    override_caption=None,
):
    current_mode = admin_modes.get(admin_id, "channel")

    if current_mode == "channel":
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) is not False]
        if not active_channels:
            await context.bot.send_message(chat_id=admin_id, text="⚠️ Koi bhi channel Prediction ke liye selected nahi hai!")
            return

        reply_mapping = None
        if message.reply_to_message:
            replied_admin_msg_id = message.reply_to_message.message_id
            mapping_doc = mappings_collection.find_one({"admin_msg_id": replied_admin_msg_id})
            if mapping_doc:
                reply_mapping = mapping_doc.get("channels", {})

        sent_channels = {}

        async def dispatch_channel(ch):
            ch_id = ch["chat_id"]
            reply_to_msg_id = reply_mapping.get(str(ch_id)) if reply_mapping else None
            try:
                sent_msg = await send_clean_with_entities(
                    context.bot,
                    ch_id,
                    message,
                    reply_to_channel_msg_id=reply_to_msg_id,
                    custom_reply_markup=custom_markup,
                    override_text=override_text,
                    override_caption=override_caption,
                )
                if sent_msg:
                    return str(ch_id), sent_msg.message_id
            except Exception as e:
                logger.error(f"Failed to post in channel {ch_id}: {e}")
                channels_collection.delete_one({"chat_id": ch_id})
            return None

        results = await asyncio.gather(*(dispatch_channel(ch) for ch in active_channels))
        for res in results:
            if res:
                ch_id_str, msg_id = res
                sent_channels[ch_id_str] = msg_id

        if sent_channels:
            mappings_collection.insert_one({
                "admin_msg_id": message.message_id,
                "channels": sent_channels,
                "created_at": datetime.now(timezone.utc),
            })

        await context.bot.send_message(
            chat_id=admin_id,
            text=f"📢 Broadcast (With Buttons) sent to {len(sent_channels)}/{len(active_channels)} Selected Channels!",
        )

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}))
        success = 0
        cleaned_users = 0
        queue = asyncio.Queue()

        for u in all_users:
            await queue.put(u["user_id"])

        async def broadcast_worker():
            nonlocal success, cleaned_users
            while not queue.empty():
                u_id = await queue.get()
                try:
                    await send_clean_with_entities(
                        context.bot,
                        u_id,
                        message,
                        custom_reply_markup=custom_markup,
                        override_text=override_text,
                        override_caption=override_caption,
                    )
                    success += 1
                    await asyncio.sleep(0.02)
                except (Forbidden, BadRequest):
                    users_collection.delete_one({"user_id": u_id})
                    cleaned_users += 1
                except Exception as e:
                    logger.error(f"User broadcast failed for {u_id}: {e}")
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(broadcast_worker()) for _ in range(16)]
        await queue.join()
        for w in workers:
            w.cancel()

        clean_msg = f" 🗑️ ({cleaned_users} Inactive users cleaned)" if cleaned_users > 0 else ""
        await context.bot.send_message(
            chat_id=admin_id,
            text=f"👥 Broadcast (With Buttons) sent to {success}/{len(all_users)} Users!{clean_msg}",
        )


# ------------------------------------------------------------------
# MEDIA GROUP / ALBUM BATCH DISPATCH WORKER (UNIVERSAL INTACT)
# ------------------------------------------------------------------
async def process_media_group_buffer(media_group_id, context):
    await asyncio.sleep(0.5)
    msg_list = media_group_buffers.pop(media_group_id, [])
    if not msg_list:
        return

    first_msg = msg_list[0]
    user = first_msg.from_user

    if user.id in ADMIN_USER_IDS and admin_states.get(user.id) == "awaiting_start_msgs_setup":
        album_items = []
        for msg in msg_list:
            item = {}
            if msg.photo:
                item = {"type": "photo", "file_id": msg.photo[-1].file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.video:
                item = {"type": "video", "file_id": msg.video.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.document:
                item = {"type": "document", "file_id": msg.document.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.audio:
                item = {"type": "audio", "file_id": msg.audio.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            if item:
                album_items.append(item)
        if album_items:
            admin_start_msg_buffers[user.id].append(album_items)
            await context.bot.send_message(
                chat_id=user.id,
                text=f"📥 Album ({len(album_items)} items) added as a single unit to /start buffer! Aur bhejin ya **`done`** likhein.",
                parse_mode="Markdown",
            )
        return

    if user.id in ADMIN_USER_IDS and admin_states.get(user.id) == "awaiting_join_msgs_setup":
        album_items = []
        for msg in msg_list:
            item = {}
            if msg.photo:
                item = {"type": "photo", "file_id": msg.photo[-1].file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.video:
                item = {"type": "video", "file_id": msg.video.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.document:
                item = {"type": "document", "file_id": msg.document.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            elif msg.audio:
                item = {"type": "audio", "file_id": msg.audio.file_id, "caption": msg.caption, "entities": serialize_entities(msg.caption_entities)}
            if item:
                album_items.append(item)
        if album_items:
            admin_join_msg_buffers[user.id].append(album_items)
            await context.bot.send_message(
                chat_id=user.id,
                text=f"📥 Album ({len(album_items)} items) added as a single unit to Join Request buffer! Aur bhejin ya **`done`** likhein.",
                parse_mode="Markdown",
            )
        return

    if user.id not in ADMIN_USER_IDS:
        users_collection.update_one(
            {"user_id": user.id},
            {"$set": {"user_id": user.id, "first_name": user.first_name, "username": user.username}},
            upsert=True,
        )
        last_prev = "📷 Album"
        for idx, m in enumerate(msg_list):
            m_type, f_id, mime, cap = extract_media_meta(m)
            last_prev = preview_label(m_type, cap)
            save_support_message(
                user_id=user.id,
                sender="user",
                text=cap,
                msg_type=m_type,
                file_id=f_id,
                mime_type=mime,
                tg_msg_id=m.message_id,
                entities=serialize_entities(m.entities or m.caption_entities),
                album_id=f"tg_{media_group_id}",
                update_chat_summary=(idx == len(msg_list) - 1),
            )
        await notify_admin_new_message(context.bot, user, last_prev)
        return

    if user.id in ADMIN_USER_IDS:
        current_mode = admin_modes.get(user.id, "channel")
        if current_mode == "channel":
            active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) is not False]
            await asyncio.gather(*(send_media_group_intact(context.bot, ch["chat_id"], msg_list) for ch in active_channels))
            await context.bot.send_message(chat_id=user.id, text=f"📢 Album Broadcast sent to {len(active_channels)} Selected Channels!")
        else:
            all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}))
            success = 0
            for u in all_users:
                try:
                    await send_media_group_intact(context.bot, u["user_id"], msg_list)
                    success += 1
                    await asyncio.sleep(0.03)
                except Exception:
                    pass
            await context.bot.send_message(chat_id=user.id, text=f"👥 Album Broadcast sent to {success}/{len(all_users)} Users!")


# ------------------------------------------------------------------
# Main Message Handler Logic
# ------------------------------------------------------------------
async def handle_all_messages(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.message
    if not message:
        return

    user = update.effective_user

    if message.media_group_id:
        mg_id = message.media_group_id
        if mg_id not in media_group_buffers:
            media_group_buffers[mg_id] = [message]
            asyncio.create_task(process_media_group_buffer(mg_id, context))
        else:
            media_group_buffers[mg_id].append(message)
        return

    if user.id in ADMIN_USER_IDS and admin_states.get(user.id) == "awaiting_start_msgs_setup":
        if message.text and message.text.strip().lower() == "done":
            admin_states.pop(user.id, None)
            buffered = admin_start_msg_buffers.pop(user.id, [])
            update_welcome_setting({"custom_start_msgs": buffered})
            await message.reply_text(f"✅ Successful! `{len(buffered)}` Custom Units/Messages saved for `/start` command!", parse_mode="Markdown")
            return

        msg_has_trigger = False
        clean_text = None
        clean_caption = None
        if message.text and "/iwantaddbutton" in message.text:
            msg_has_trigger = True
            clean_text = message.text.replace("/iwantaddbutton", "").strip()
        elif message.caption and "/iwantaddbutton" in message.caption:
            msg_has_trigger = True
            clean_caption = message.caption.replace("/iwantaddbutton", "").strip()

        item = {}
        if message.text:
            item = {"type": "text", "text": clean_text if msg_has_trigger else message.text, "entities": serialize_entities(message.entities)}
        elif message.photo:
            item = {"type": "photo", "file_id": message.photo[-1].file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.video:
            item = {"type": "video", "file_id": message.video.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.document:
            item = {"type": "document", "file_id": message.document.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.audio:
            item = {"type": "audio", "file_id": message.audio.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.voice:
            item = {"type": "voice", "file_id": message.voice.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}

        if item:
            if msg_has_trigger:
                pending_setup_messages[user.id] = item
                admin_states[user.id] = "awaiting_start_msg_buttons"
                instr = (
                    "🔘 **ADD CUSTOM STYLED BUTTONS FOR THIS START MESSAGE**\n\n"
                    "Message hold kar liya gaya hai! Ab buttons ka format bhejey:\n\n"
                    "`Button 1 : AGENT CHANNEL - https://t.me/+aO4PoFUq5gU4YmNl | icon : 5418063924933173277 | style : success`\n\n"
                    "`Button 2 : VKADDAGENCY - https://t.me/+rQ8jUMlvyZozNmE1 | icon : 4990182601252668309 | style : primary`"
                )
                await message.reply_text(instr, parse_mode="Markdown")
            else:
                admin_start_msg_buffers[user.id].append(item)
                await message.reply_text("📥 Message added to buffer! Aur messages bhejin ya finished hone par **`done`** likhein.", parse_mode="Markdown")
        return

    if user.id in ADMIN_USER_IDS and admin_states.get(user.id) == "awaiting_join_msgs_setup":
        if message.text and message.text.strip().lower() == "done":
            admin_states.pop(user.id, None)
            buffered = admin_join_msg_buffers.pop(user.id, [])
            update_welcome_setting({"custom_join_msgs": buffered})
            await message.reply_text(f"✅ Successful! `{len(buffered)}` Custom Units/Messages saved for Join Request Welcome!", parse_mode="Markdown")
            return

        msg_has_trigger = False
        clean_text = None
        clean_caption = None
        if message.text and "/iwantaddbutton" in message.text:
            msg_has_trigger = True
            clean_text = message.text.replace("/iwantaddbutton", "").strip()
        elif message.caption and "/iwantaddbutton" in message.caption:
            msg_has_trigger = True
            clean_caption = message.caption.replace("/iwantaddbutton", "").strip()

        item = {}
        if message.text:
            item = {"type": "text", "text": clean_text if msg_has_trigger else message.text, "entities": serialize_entities(message.entities)}
        elif message.photo:
            item = {"type": "photo", "file_id": message.photo[-1].file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.video:
            item = {"type": "video", "file_id": message.video.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.document:
            item = {"type": "document", "file_id": message.document.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.audio:
            item = {"type": "audio", "file_id": message.audio.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}
        elif message.voice:
            item = {"type": "voice", "file_id": message.voice.file_id, "caption": clean_caption if msg_has_trigger else message.caption, "entities": serialize_entities(message.caption_entities)}

        if item:
            if msg_has_trigger:
                pending_setup_messages[user.id] = item
                admin_states[user.id] = "awaiting_join_msg_buttons"
                instr = (
                    "🔘 **ADD CUSTOM STYLED BUTTONS FOR THIS JOIN WELCOME MESSAGE**\n\n"
                    "Message hold kar liya gaya hai! Ab buttons ka format bhejey:\n\n"
                    "`Button 1 : AGENT CHANNEL - https://t.me/+aO4PoFUq5gU4YmNl | icon : 5418063924933173277 | style : success`\n\n"
                    "`Button 2 : VKADDAGENCY - https://t.me/+rQ8jUMlvyZozNmE1 | icon : 4990182601252668309 | style : primary`"
                )
                await message.reply_text(instr, parse_mode="Markdown")
            else:
                admin_join_msg_buffers[user.id].append(item)
                await message.reply_text("📥 Message added to buffer! Aur messages bhejin ya finished hone par **`done`** likhein.", parse_mode="Markdown")
        return

    if user.id in ADMIN_USER_IDS and admin_states.get(user.id) in ["awaiting_start_msg_buttons", "awaiting_join_msg_buttons"]:
        if message.text:
            target_setup_state = admin_states.pop(user.id, None)
            pending_msg_info = pending_setup_messages.pop(user.id, None)

            if not pending_msg_info:
                await message.reply_text("⚠️ Koi pending message nahi mila. Kripya fir se koshish karein.")
                return

            parsed_btns, _ = parse_buttons_text(message.text)
            if parsed_btns:
                pending_msg_info["buttons"] = parsed_btns

                if target_setup_state == "awaiting_start_msg_buttons":
                    admin_start_msg_buffers[user.id].append(pending_msg_info)
                    await message.reply_text("✅ Message with Custom Buttons added to `/start` buffer! Aur messages bhejin ya **`done`** likhein.", parse_mode="Markdown")
                elif target_setup_state == "awaiting_join_msg_buttons":
                    admin_join_msg_buffers[user.id].append(pending_msg_info)
                    await message.reply_text("✅ Message with Custom Buttons added to Join Request buffer! Aur messages bhejin ya **`done`** likhein.", parse_mode="Markdown")
            else:
                await message.reply_text("⚠️ Buttons format galat tha! Kripya exact format me bhejey.")
            return

    msg_has_trigger = False
    if message.text and "/iwantaddbutton" in message.text:
        msg_has_trigger = True
    elif message.caption and "/iwantaddbutton" in message.caption:
        msg_has_trigger = True

    if user.id in ADMIN_USER_IDS and msg_has_trigger:
        pending_broadcast_messages[user.id] = message
        admin_states[user.id] = "awaiting_broadcast_buttons"

        instr = (
            "🔘 **ADD CUSTOM STYLED BUTTONS FOR THIS BROADCAST/PREDICTION**\n\n"
            "Aapka message hold kar liya gaya hai! Ab buttons ka format bhejey:\n\n"
            "`Button 1 : AGENT CHANNEL - https://t.me/+aO4PoFUq5gU4YmNl | icon : 5418063924933173277 | style : success`\n\n"
            "`Button 2 : VKADDAGENCY - https://t.me/+rQ8jUMlvyZozNmE1 | icon : 4990182601252668309 | style : primary`\n\n"
            "*(Style Options: `primary` (Blue), `success` (Green), `danger` (Red))*"
        )
        await message.reply_text(instr, parse_mode="Markdown")
        return

    if user.id in ADMIN_USER_IDS and user.id in admin_states:
        state = admin_states.pop(user.id)

        if state == "awaiting_broadcast_buttons" and message.text:
            pending_msg = pending_broadcast_messages.pop(user.id, None)
            if not pending_msg:
                await message.reply_text("⚠️ Koi pending message nahi mila. Kripya fir se koshish karein.")
                return

            parsed_btns, _ = parse_buttons_text(message.text)
            if parsed_btns:
                custom_markup = build_inline_keyboard(parsed_btns)

                clean_text = None
                clean_caption = None
                if pending_msg.text and "/iwantaddbutton" in pending_msg.text:
                    clean_text = pending_msg.text.replace("/iwantaddbutton", "").strip()
                elif pending_msg.caption and "/iwantaddbutton" in pending_msg.caption:
                    clean_caption = pending_msg.caption.replace("/iwantaddbutton", "").strip()

                await dispatch_broadcast_with_markup(
                    context,
                    user.id,
                    pending_msg,
                    custom_markup,
                    override_text=clean_text,
                    override_caption=clean_caption,
                )
            else:
                await message.reply_text("⚠️ Buttons format galat tha! Kripya exact format me bhejey.")
            return

        if state == "awaiting_custom_buttons" and message.text:
            parsed_btns, target_media = parse_buttons_text(message.text)
            if parsed_btns:
                db_key = f"{target_media}_buttons"
                update_welcome_setting({db_key: parsed_btns})
                await message.reply_text(f"✅ `{len(parsed_btns)}` Styled Buttons successfully set for **{target_media.upper()}** message!", parse_mode="Markdown")
            else:
                await message.reply_text("⚠️ Buttons format galat tha! Kripya exact format me bhejey.")
            return

    if user.id not in ADMIN_USER_IDS:
        users_collection.update_one(
            {"user_id": user.id},
            {"$set": {"user_id": user.id, "first_name": user.first_name, "username": user.username}},
            upsert=True,
        )

        msg_type, file_id, mime_type, msg_content = extract_media_meta(message)
        quote_obj = None
        if message.reply_to_message:
            q_txt = message.reply_to_message.text or message.reply_to_message.caption or "Message"
            quote_obj = {
                "id": str(message.reply_to_message.message_id),
                "tg_msg_id": message.reply_to_message.message_id,
                "text": q_txt[:120],
                "sender": "admin" if message.reply_to_message.from_user and message.reply_to_message.from_user.id in ADMIN_USER_IDS else "user",
            }
        save_support_message(
            user_id=user.id,
            sender="user",
            text=msg_content,
            reply_to=quote_obj,
            msg_type=msg_type,
            file_id=file_id,
            mime_type=mime_type,
            tg_msg_id=message.message_id,
            entities=serialize_entities(message.entities or message.caption_entities),
        )
        await notify_admin_new_message(context.bot, user, preview_label(msg_type, msg_content))
        return

    current_mode = admin_modes.get(user.id, "channel")

    if current_mode == "channel":
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) is not False]
        if not active_channels:
            await message.reply_text("⚠️ Koi bhi channel Prediction ke liye selected nahi hai!")
            return

        reply_mapping = None
        if message.reply_to_message:
            replied_admin_msg_id = message.reply_to_message.message_id
            mapping_doc = mappings_collection.find_one({"admin_msg_id": replied_admin_msg_id})
            if mapping_doc:
                reply_mapping = mapping_doc.get("channels", {})

        sent_channels = {}

        async def dispatch_channel(ch):
            ch_id = ch["chat_id"]
            reply_to_msg_id = reply_mapping.get(str(ch_id)) if reply_mapping else None
            try:
                sent_msg = await send_clean_with_entities(
                    context.bot, ch_id, message, reply_to_channel_msg_id=reply_to_msg_id
                )
                if sent_msg:
                    return str(ch_id), sent_msg.message_id
            except Exception as e:
                logger.error(f"Failed to post in channel {ch_id}: {e}")
                channels_collection.delete_one({"chat_id": ch_id})
                _channel_cache["expires_at"] = 0.0
            return None

        results = await asyncio.gather(*(dispatch_channel(ch) for ch in active_channels))
        for res in results:
            if res:
                ch_id_str, msg_id = res
                sent_channels[ch_id_str] = msg_id

        if sent_channels:
            mappings_collection.insert_one({
                "admin_msg_id": message.message_id,
                "channels": sent_channels,
                "created_at": datetime.now(timezone.utc),
            })

        await message.reply_text(f"📢 Broadcast sent to {len(sent_channels)}/{len(active_channels)} Selected Channels!")

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}))
        success = 0
        cleaned_users = 0
        queue = asyncio.Queue()

        for u in all_users:
            await queue.put(u["user_id"])

        async def broadcast_worker():
            nonlocal success, cleaned_users
            while not queue.empty():
                u_id = await queue.get()
                try:
                    await send_clean_with_entities(context.bot, u_id, message)
                    success += 1
                    await asyncio.sleep(0.02)
                except (Forbidden, BadRequest):
                    users_collection.delete_one({"user_id": u_id})
                    cleaned_users += 1
                except Exception as e:
                    logger.error(f"User broadcast failed for {u_id}: {e}")
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(broadcast_worker()) for _ in range(16)]
        await queue.join()
        for w in workers:
            w.cancel()

        clean_msg = f" 🗑️ ({cleaned_users} Inactive users cleaned)" if cleaned_users > 0 else ""
        await message.reply_text(f"👥 Broadcast sent to {success}/{len(all_users)} Users!{clean_msg}")


# ------------------------------------------------------------------
# Main Entry Point
# ------------------------------------------------------------------
def main():
    global bot_app, bot_loop

    if not TOKEN:
        logger.error("BOT_TOKEN missing. System exiting...")
        return

    keep_alive()

    app_bot = ApplicationBuilder().token(TOKEN).build()
    bot_app = app_bot

    app_bot.add_handler(CommandHandler("start", start_command))
    app_bot.add_handler(CommandHandler("updatestartmsg", update_start_msg_command))
    app_bot.add_handler(CommandHandler("updatejoinrequest", update_join_request_command))
    app_bot.add_handler(CommandHandler("prediction", prediction_command))
    app_bot.add_handler(CommandHandler("broadcast", broadcast_command))
    app_bot.add_handler(CommandHandler("welcome", welcome_command))
    app_bot.add_handler(CommandHandler("joinrequest", joinrequest_command))
    app_bot.add_handler(CommandHandler("quiz", quiz_poll_command))
    app_bot.add_handler(CommandHandler("poll", quiz_poll_command))
    app_bot.add_handler(CommandHandler("stats", stats_command))
    app_bot.add_handler(CommandHandler("del", delete_broadcast))

    app_bot.add_handler(ChatJoinRequestHandler(handle_join_request))
    app_bot.add_handler(CallbackQueryHandler(handle_callback_query))
    app_bot.add_handler(ChatMemberHandler(track_chat_member, ChatMemberHandler.MY_CHAT_MEMBER))
    app_bot.add_handler(MessageHandler((filters.ALL | filters.POLL) & ~filters.COMMAND, handle_all_messages))

    async def post_init(application):
        global bot_loop
        bot_loop = asyncio.get_running_loop()
        await setup_bot_commands(application)

    app_bot.post_init = post_init

    logger.info("🤖 Karan Thakur Support System & Broadcast Bot is running...")
    app_bot.run_polling(drop_pending_updates=True)


if __name__ == "__main__":
    main()
