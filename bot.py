import asyncio
import hashlib
import hmac
import io
import json
import logging
import os
import re
import time
from datetime import datetime, timezone
from functools import wraps
from threading import Thread
from urllib.parse import parse_qsl
from zoneinfo import ZoneInfo

from flask import Flask, jsonify, render_template, request, send_file
from pymongo import MongoClient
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
# Safe Config
# ------------------------------------------------------------------
TOKEN = os.environ.get("BOT_TOKEN", "").strip()
MONGO_URI = os.environ.get("MONGO_URI", "").strip()
MINIAPP_URL = os.environ.get("MINIAPP_URL", "").strip()

if not TOKEN or not MONGO_URI:
    logger.error("BOT_TOKEN ya MONGO_URI missing hai Environment Variables me!")

ADMIN_USER_IDS = [5785924075]
IST_TZ = ZoneInfo("Asia/Kolkata")
DEFAULT_MINIAPP_NAME = "Karan Thakur Support System"
DEFAULT_MINIAPP_SUBTITLE = "CHATS"

admin_modes = {}
admin_states = {}
pending_broadcast_messages = {}
pending_setup_messages = {}
admin_start_msg_buffers = {}
admin_join_msg_buffers = {}
media_group_buffers = {}

_channel_cache = {"items": [], "expires_at": 0.0}
_media_bytes_cache = {}
_MEDIA_CACHE_MAX = 80

bot_app = None
bot_loop = None

# ------------------------------------------------------------------
# Mongo Setup & Auto-TTL Index
# ------------------------------------------------------------------
client = MongoClient(
    MONGO_URI,
    maxPoolSize=50,
    connectTimeoutMS=6000,
    serverSelectionTimeoutMS=6000,
    socketTimeoutMS=15000,
)
db = client["telegram_broadcast_bot"]
channels_collection = db["active_channels"]
mappings_collection = db["broadcast_mappings"]
users_collection = db["bot_users"]
settings_collection = db["welcome_settings"]
support_messages_collection = db["support_messages"]

try:
    mappings_collection.create_index("created_at", expireAfterSeconds=604800)
    support_messages_collection.create_index([("user_id", 1), ("created_at", 1)])
    users_collection.create_index([("last_message_at", -1)])
except Exception as e:
    logger.warning(f"Mongo index warning: {e}")


def invalidate_channel_cache():
    _channel_cache["expires_at"] = 0.0


def cache_media_bytes(cache_key: str, raw_bytes: bytes, mime_type: str):
    if not raw_bytes or len(raw_bytes) > 12 * 1024 * 1024:
        return
    if len(_media_bytes_cache) >= _MEDIA_CACHE_MAX:
        oldest_key = next(iter(_media_bytes_cache))
        _media_bytes_cache.pop(oldest_key, None)
    _media_bytes_cache[cache_key] = (raw_bytes, mime_type)


def get_cached_media_bytes(cache_key: str):
    return _media_bytes_cache.get(cache_key)


def format_12h_time(dt):
    if not isinstance(dt, datetime):
        return ""
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(IST_TZ).strftime("%I:%M %p")


def extract_media_meta(msg):
    if msg.sticker:
        st_emoji = msg.sticker.emoji or "✨"
        return "sticker", msg.sticker.file_id, "image/webp", st_emoji
    if msg.photo:
        return "photo", msg.photo[-1].file_id, "image/jpeg", msg.caption or ""
    if msg.video:
        return "video", msg.video.file_id, msg.video.mime_type or "video/mp4", msg.caption or ""
    if msg.voice:
        return "voice", msg.voice.file_id, msg.voice.mime_type or "audio/ogg", msg.caption or ""
    if msg.audio:
        return "audio", msg.audio.file_id, msg.audio.mime_type or "audio/mpeg", msg.caption or ""
    if msg.document:
        doc_name = msg.document.file_name or "Document"
        cap = msg.caption if msg.caption else doc_name
        return "document", msg.document.file_id, msg.document.mime_type or "application/octet-stream", cap
    return "text", None, None, msg.text or ""


def preview_label(msg_type: str, text: str) -> str:
    if text:
        return text
    labels = {
        "sticker": "✨ Sticker",
        "photo": "📷 Photo",
        "video": "🎥 Video",
        "audio": "🎵 Audio",
        "voice": "🎤 Voice message",
        "document": "📎 Document",
    }
    return labels.get(msg_type, "Message")


def serialize_entities(entities):
    if not entities:
        return None
    res = []
    for e in entities:
        res.append({
            "type": e.type,
            "offset": e.offset,
            "length": e.length,
            "url": e.url,
            "custom_emoji_id": e.custom_emoji_id
        })
    return res


def deserialize_entities(raw_entities):
    if not raw_entities:
        return None
    res = []
    for e in raw_entities:
        res.append(MessageEntity(
            type=e["type"],
            offset=e["offset"],
            length=e["length"],
            url=e.get("url"),
            custom_emoji_id=e.get("custom_emoji_id")
        ))
    return res


def save_support_message(
    user_id: int,
    sender: str,
    text: str,
    reply_to=None,
    msg_type: str = "text",
    file_id: str = None,
    mime_type: str = None,
    tg_msg_id: int = None,
    entities=None,
    update_chat_summary: bool = True,
):
    now_dt = datetime.now(timezone.utc)
    seen_by_admin = sender == "admin"
    seen_by_user = False

    doc = {
        "user_id": int(user_id),
        "sender": sender,
        "text": text or "",
        "msg_type": msg_type,
        "file_id": file_id,
        "mime_type": mime_type,
        "tg_msg_id": tg_msg_id,
        "reply_to": reply_to,
        "entities": entities,
        "seen_by_admin": seen_by_admin,
        "seen_by_user": seen_by_user,
        "created_at": now_dt,
    }
    res = support_messages_collection.insert_one(doc)
    doc["_id"] = str(res.inserted_id)

    if update_chat_summary:
        update_fields = {
            "last_message": preview_label(msg_type, text),
            "last_message_at": now_dt,
        }
        if sender == "user":
            support_messages_collection.update_many(
                {"user_id": int(user_id), "sender": "admin", "seen_by_user": {"$ne": True}},
                {"$set": {"seen_by_user": True}},
            )
            users_collection.update_one(
                {"user_id": int(user_id)},
                {"$set": update_fields, "$inc": {"unread_count": 1}},
                upsert=True,
            )
        else:
            users_collection.update_one(
                {"user_id": int(user_id)},
                {"$set": {**update_fields, "unread_count": 0}},
                upsert=True,
            )
    return doc


def get_miniapp_profile():
    doc = settings_collection.find_one({"_id": "miniapp_profile"}) or {}
    dp_file_id = (doc.get("dp_file_id") or "").strip()
    dp_updated_at = doc.get("dp_updated_at")
    dp_version = int(dp_updated_at.timestamp()) if isinstance(dp_updated_at, datetime) else 0
    return {
        "name": (doc.get("name") or DEFAULT_MINIAPP_NAME).strip() or DEFAULT_MINIAPP_NAME,
        "subtitle": (doc.get("subtitle") or DEFAULT_MINIAPP_SUBTITLE).strip() or DEFAULT_MINIAPP_SUBTITLE,
        "has_dp": bool(dp_file_id),
        "dp_url": f"/api/profile/dp?v={dp_version}" if dp_file_id else None,
        "dp_file_id": dp_file_id,
        "dp_mime_type": doc.get("dp_mime_type") or "image/jpeg",
    }


def verify_telegram_webapp_data(init_data: str):
    if not init_data or not TOKEN:
        return None
    try:
        parsed = dict(parse_qsl(init_data, keep_blank_values=True))
        received_hash = parsed.pop("hash", None)
        if not received_hash:
            return None

        data_check_string = "\n".join(f"{k}={v}" for k, v in sorted(parsed.items()))
        secret_key = hmac.new(b"WebAppData", TOKEN.encode("utf-8"), hashlib.sha256).digest()
        calculated_hash = hmac.new(secret_key, data_check_string.encode("utf-8"), hashlib.sha256).hexdigest()

        if not hmac.compare_digest(calculated_hash, received_hash):
            return None

        user_raw = parsed.get("user")
        if not user_raw:
            return None
        user_obj = json.loads(user_raw)
        if int(user_obj.get("id", 0)) not in ADMIN_USER_IDS:
            return None
        return user_obj
    except Exception as e:
        logger.error(f"MiniApp auth error: {e}")
        return None


def admin_api_required(fn):
    @wraps(fn)
    def wrapper(*args, **kwargs):
        init_data = request.headers.get("X-Telegram-Init-Data", "") or request.args.get("init_data", "")
        admin_user = verify_telegram_webapp_data(init_data)
        if not admin_user:
            return jsonify({"ok": False, "error": "Unauthorized"}), 401
        return fn(admin_user, *args, **kwargs)
    return wrapper


def run_on_bot_loop(coro, timeout=20):
    if not bot_app or not bot_loop:
        raise RuntimeError("Bot loop not ready")
    fut = asyncio.run_coroutine_threadsafe(coro, bot_loop)
    return fut.result(timeout=timeout)


async def _download_tg_file_bytes(file_id: str, fallback_mime: str = "application/octet-stream"):
    cache_key = f"tgfile:{file_id}"
    cached = get_cached_media_bytes(cache_key)
    if cached:
        return cached[0], cached[1]
    tg_file = await bot_app.bot.get_file(file_id)
    buf = io.BytesIO()
    await tg_file.download_to_memory(out=buf)
    raw = buf.getvalue()
    cache_media_bytes(cache_key, raw, fallback_mime)
    return raw, fallback_mime


def serialize_chat_msg(m):
    msg_type = m.get("msg_type", "text")
    has_media = bool(m.get("file_id"))
    sender = m.get("sender", "user")
    if sender == "admin":
        seen = bool(m.get("seen_by_user", False))
    else:
        seen = bool(m.get("seen_by_admin", False))

    return {
        "id": str(m.get("_id")),
        "sender": sender,
        "msg_type": msg_type,
        "text": m.get("text", ""),
        "has_media": has_media,
        "media_url": f"/api/media/{m.get('_id')}" if has_media else None,
        "tg_msg_id": m.get("tg_msg_id"),
        "time": format_12h_time(m.get("created_at")),
        "seen": seen,
        "edited": bool(m.get("edited", False)),
        "reply_to": m.get("reply_to"),
        "entities": m.get("entities"),
    }


# ------------------------------------------------------------------
# Flask Web Server & Mini App APIs
# ------------------------------------------------------------------
app = Flask(__name__, template_folder="templates", static_folder="static")


@app.route("/")
def home():
    return "Karan Thakur Support System & Broadcast Bot is active 24x7!"


@app.route("/miniapp/chats")
@app.route("/chats-app")
def chats_miniapp():
    return render_template("chats_miniapp.html")


@app.route("/api/profile", methods=["GET", "POST"])
@admin_api_required
def api_profile(admin_user):
    if request.method == "GET":
        prof = get_miniapp_profile()
        prof.pop("dp_file_id", None)
        prof.pop("dp_mime_type", None)
        return jsonify({"ok": True, "profile": prof})

    update_set = {}
    if request.content_type and "multipart/form-data" in request.content_type:
        raw_name = request.form.get("name")
        raw_subtitle = request.form.get("subtitle")
        remove_dp = (request.form.get("remove_dp") or "").strip().lower() in ("1", "true", "yes")
        dp_file = request.files.get("dp") or request.files.get("file")

        if raw_name is not None:
            cleaned_name = raw_name.strip()
            if not cleaned_name:
                return jsonify({"ok": False, "error": "Name cannot be empty"}), 400
            update_set["name"] = cleaned_name[:80]

        if raw_subtitle is not None:
            update_set["subtitle"] = (raw_subtitle.strip()[:40]) or DEFAULT_MINIAPP_SUBTITLE

        if remove_dp:
            current = get_miniapp_profile()
            if current.get("dp_file_id"):
                _media_bytes_cache.pop(f"tgfile:{current['dp_file_id']}", None)
            update_set["dp_file_id"] = ""
            update_set["dp_mime_type"] = ""
            update_set["dp_updated_at"] = datetime.now(timezone.utc)
        elif dp_file:
            raw_bytes = dp_file.read()
            if not raw_bytes:
                return jsonify({"ok": False, "error": "Empty DP image"}), 400
            mime_type = dp_file.mimetype or "image/jpeg"
            if not mime_type.startswith("image/"):
                return jsonify({"ok": False, "error": "Only image files are allowed for DP"}), 400

            async def _upload_dp():
                bio = io.BytesIO(raw_bytes)
                bio.name = dp_file.filename or "dp.jpg"
                sent_ph = await bot_app.bot.send_photo(chat_id=int(admin_user["id"]), photo=bio)
                return sent_ph.photo[-1].file_id if sent_ph and sent_ph.photo else None

            try:
                new_file_id = run_on_bot_loop(_upload_dp(), timeout=25)
            except Exception as e:
                logger.error(f"Failed to upload Mini App DP: {e}")
                return jsonify({"ok": False, "error": "Failed to store DP image"}), 500

            if not new_file_id:
                return jsonify({"ok": False, "error": "Invalid photo response"}), 500

            current = get_miniapp_profile()
            if current.get("dp_file_id"):
                _media_bytes_cache.pop(f"tgfile:{current['dp_file_id']}", None)
            cache_media_bytes(f"tgfile:{new_file_id}", raw_bytes, mime_type)

            update_set["dp_file_id"] = new_file_id
            update_set["dp_mime_type"] = mime_type
            update_set["dp_updated_at"] = datetime.now(timezone.utc)
    else:
        data = request.get_json(silent=True) or {}
        if "name" in data:
            cleaned_name = str(data.get("name") or "").strip()
            if not cleaned_name:
                return jsonify({"ok": False, "error": "Name cannot be empty"}), 400
            update_set["name"] = cleaned_name[:80]
        if "subtitle" in data:
            update_set["subtitle"] = (str(data.get("subtitle") or "").strip()[:40]) or DEFAULT_MINIAPP_SUBTITLE
        if data.get("remove_dp"):
            current = get_miniapp_profile()
            if current.get("dp_file_id"):
                _media_bytes_cache.pop(f"tgfile:{current['dp_file_id']}", None)
            update_set["dp_file_id"] = ""
            update_set["dp_mime_type"] = ""
            update_set["dp_updated_at"] = datetime.now(timezone.utc)

    if update_set:
        settings_collection.update_one(
            {"_id": "miniapp_profile"},
            {"$set": update_set},
            upsert=True,
        )

    prof = get_miniapp_profile()
    prof.pop("dp_file_id", None)
    prof.pop("dp_mime_type", None)
    return jsonify({"ok": True, "profile": prof})


@app.route("/api/profile/dp", methods=["GET"])
@admin_api_required
def api_profile_dp(admin_user):
    prof = get_miniapp_profile()
    file_id = prof.get("dp_file_id")
    if not file_id:
        return jsonify({"ok": False, "error": "DP not set"}), 404
    mime_type = prof.get("dp_mime_type") or "image/jpeg"

    try:
        raw_bytes, resolved_mime = run_on_bot_loop(_download_tg_file_bytes(file_id, mime_type), timeout=20)
        return send_file(io.BytesIO(raw_bytes), mimetype=resolved_mime, as_attachment=False)
    except Exception as e:
        logger.error(f"Mini App DP fetch error: {e}")
        return jsonify({"ok": False, "error": "Failed to fetch DP"}), 500


@app.route("/api/chats", methods=["GET"])
@admin_api_required
def api_get_chats(admin_user):
    search_q = (request.args.get("q") or "").strip().lower()
    raw_users = list(
        users_collection.find(
            {"user_id": {"$nin": ADMIN_USER_IDS}},
            {
                "user_id": 1,
                "first_name": 1,
                "username": 1,
                "last_message": 1,
                "last_message_at": 1,
                "unread_count": 1,
            },
        )
    )

    latest_by_uid = {}
    pipeline = [
        {"$match": {"user_id": {"$nin": ADMIN_USER_IDS}}},
        {"$sort": {"created_at": -1}},
        {
            "$group": {
                "_id": "$user_id",
                "text": {"$first": "$text"},
                "msg_type": {"$first": "$msg_type"},
                "created_at": {"$first": "$created_at"},
            }
        },
    ]
    for row in support_messages_collection.aggregate(pipeline):
        latest_by_uid[row["_id"]] = row

    chat_items = []
    for u in raw_users:
        uid = u.get("user_id")
        if not uid:
            continue

        last_msg_doc = latest_by_uid.get(uid)
        last_text = u.get("last_message")
        last_dt = u.get("last_message_at")
        if last_msg_doc:
            last_text = preview_label(last_msg_doc.get("msg_type", "text"), last_msg_doc.get("text", ""))
            last_dt = last_msg_doc.get("created_at")

        if not last_msg_doc and not last_text:
            continue

        name = u.get("first_name") or f"User {uid}"
        username = u.get("username") or ""
        if search_q and search_q not in name.lower() and search_q not in username.lower() and search_q not in str(uid):
            continue

        sort_ts = last_dt.timestamp() if isinstance(last_dt, datetime) else 0.0
        time_str = format_12h_time(last_dt)

        chat_items.append({
            "user_id": uid,
            "name": name,
            "username": f"@{username}" if username else "",
            "last_message": last_text or "",
            "time": time_str,
            "sort_ts": sort_ts,
            "unread": int(u.get("unread_count", 0) or 0),
        })

    chat_items.sort(key=lambda x: x["sort_ts"], reverse=True)
    return jsonify({"ok": True, "chats": chat_items})


@app.route("/api/messages/<int:user_id>", methods=["GET"])
@admin_api_required
def api_get_messages(admin_user, user_id: int):
    users_collection.update_one({"user_id": user_id}, {"$set": {"unread_count": 0}})
    support_messages_collection.update_many(
        {"user_id": user_id, "sender": "user", "seen_by_admin": {"$ne": True}},
        {"$set": {"seen_by_admin": True}},
    )

    u_doc = users_collection.find_one({"user_id": user_id}) or {}
    msgs_cursor = support_messages_collection.find({"user_id": user_id}).sort("created_at", 1)
    messages = [serialize_chat_msg(m) for m in msgs_cursor]

    return jsonify({
        "ok": True,
        "user": {
            "user_id": user_id,
            "name": u_doc.get("first_name") or f"User {user_id}",
            "username": f"@{u_doc['username']}" if u_doc.get("username") else "",
        },
        "messages": messages,
    })


@app.route("/api/media/<msg_id>", methods=["GET"])
@admin_api_required
def api_get_media(admin_user, msg_id: str):
    from bson import ObjectId

    try:
        doc = support_messages_collection.find_one({"_id": ObjectId(msg_id)})
    except Exception:
        doc = None

    if not doc or not doc.get("file_id"):
        return jsonify({"ok": False, "error": "Media not found"}), 404

    file_id = doc["file_id"]
    mime_type = doc.get("mime_type") or "application/octet-stream"

    try:
        raw_bytes, resolved_mime = run_on_bot_loop(_download_tg_file_bytes(file_id, mime_type), timeout=25)
        return send_file(io.BytesIO(raw_bytes), mimetype=resolved_mime, as_attachment=False)
    except Exception as e:
        logger.error(f"Media download error for {msg_id}: {e}")
        return jsonify({"ok": False, "error": "Failed to fetch media"}), 500


@app.route("/api/send", methods=["POST"])
@admin_api_required
def api_send_message(admin_user):
    data = request.get_json(silent=True) or {}
    text = (data.get("text") or "").strip()
    reply_to = data.get("reply_to")
    custom_emoji_id = (str(data.get("custom_emoji_id") or "").strip()) or None
    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify({"ok": False, "error": "Invalid user_id"}), 400

    if not text:
        return jsonify({"ok": False, "error": "Empty text"}), 400

    reply_tg_id = None
    if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
        try:
            reply_tg_id = int(reply_to["tg_msg_id"])
        except (TypeError, ValueError):
            reply_tg_id = None

    tg_entities = None
    if custom_emoji_id:
        first_char = text[:2] if len(text) >= 2 else text
        offset = 0
        length = len(first_char.encode("utf-16-le")) // 2
        tg_entities = [MessageEntity(type="custom_emoji", offset=offset, length=length, custom_emoji_id=custom_emoji_id)]

    async def _send():
        try:
            return await bot_app.bot.send_message(
                chat_id=user_id,
                text=text,
                entities=tg_entities,
                reply_to_message_id=reply_tg_id if reply_tg_id else None,
            )
        except BadRequest:
            return await bot_app.bot.send_message(
                chat_id=user_id,
                text=text,
                reply_to_message_id=reply_tg_id if reply_tg_id else None,
            )

    try:
        sent = run_on_bot_loop(_send(), timeout=15)
    except Exception as e:
        logger.error(f"Failed to deliver Mini App reply to {user_id}: {e}")
        return jsonify({"ok": False, "error": "Telegram delivery failed"}), 500

    saved = save_support_message(
        user_id=user_id,
        sender="admin",
        text=text,
        reply_to=reply_to if reply_to else None,
        msg_type="text",
        tg_msg_id=sent.message_id if sent else None,
        entities=serialize_entities(tg_entities),
    )
    return jsonify({"ok": True, "message": serialize_chat_msg(saved)})


@app.route("/api/edit", methods=["POST"])
@admin_api_required
def api_edit_message(admin_user):
    from bson import ObjectId

    data = request.get_json(silent=True) or {}
    msg_id = (data.get("id") or "").strip()
    new_text = (data.get("text") or "").strip()
    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify({"ok": False, "error": "Invalid user_id"}), 400

    if not msg_id or not new_text:
        return jsonify({"ok": False, "error": "id and text required"}), 400

    try:
        doc = support_messages_collection.find_one({"_id": ObjectId(msg_id), "user_id": user_id})
    except Exception:
        doc = None

    if not doc:
        return jsonify({"ok": False, "error": "Message not found"}), 404

    if doc.get("sender") != "admin":
        return jsonify({"ok": False, "error": "Only sent messages can be edited"}), 403

    tg_msg_id = doc.get("tg_msg_id")
    msg_type = doc.get("msg_type", "text")
    has_media = bool(doc.get("file_id"))

    if tg_msg_id:
        async def _edit_tg():
            if has_media or msg_type in ("photo", "video", "audio", "document", "voice"):
                return await bot_app.bot.edit_message_caption(
                    chat_id=user_id,
                    message_id=int(tg_msg_id),
                    caption=new_text,
                )
            return await bot_app.bot.edit_message_text(
                chat_id=user_id,
                message_id=int(tg_msg_id),
                text=new_text,
            )

        try:
            run_on_bot_loop(_edit_tg(), timeout=15)
        except Exception as e:
            logger.error(f"Telegram edit failed for user {user_id}, msg {tg_msg_id}: {e}")
            return jsonify({"ok": False, "error": "Could not edit message on Telegram"}), 500

    support_messages_collection.update_one(
        {"_id": ObjectId(msg_id)},
        {"$set": {"text": new_text, "edited": True}},
    )

    latest_msg = support_messages_collection.find_one(
        {"user_id": user_id}, sort=[("created_at", -1)]
    )
    if latest_msg and str(latest_msg.get("_id")) == msg_id:
        users_collection.update_one(
            {"user_id": user_id},
            {"$set": {"last_message": preview_label(msg_type, new_text)}},
        )

    updated_doc = support_messages_collection.find_one({"_id": ObjectId(msg_id)})
    return jsonify({"ok": True, "message": serialize_chat_msg(updated_doc)})


@app.route("/api/send-sticker", methods=["POST"])
@admin_api_required
def api_send_sticker(admin_user):
    data = request.get_json(silent=True) or {}
    sticker_file_id = (data.get("file_id") or "").strip()
    emoji_label = (data.get("emoji") or "✨").strip()
    reply_to = data.get("reply_to")
    try:
        user_id = int(data.get("user_id"))
    except (TypeError, ValueError):
        return jsonify({"ok": False, "error": "Invalid user_id"}), 400

    if not user_id or not sticker_file_id:
        return jsonify({"ok": False, "error": "user_id and file_id required"}), 400

    reply_tg_id = None
    if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
        try:
            reply_tg_id = int(reply_to["tg_msg_id"])
        except (TypeError, ValueError):
            reply_tg_id = None

    async def _send_st():
        try:
            return await bot_app.bot.send_sticker(
                chat_id=user_id,
                sticker=sticker_file_id,
                reply_to_message_id=reply_tg_id if reply_tg_id else None,
            )
        except BadRequest:
            return await bot_app.bot.send_sticker(chat_id=user_id, sticker=sticker_file_id)

    try:
        sent = run_on_bot_loop(_send_st(), timeout=15)
    except Exception as e:
        logger.error(f"Failed to send sticker to {user_id}: {e}")
        return jsonify({"ok": False, "error": "Sticker delivery failed"}), 500

    saved = save_support_message(
        user_id=user_id,
        sender="admin",
        text=emoji_label,
        reply_to=reply_to,
        msg_type="sticker",
        file_id=sticker_file_id,
        mime_type="image/webp",
        tg_msg_id=sent.message_id if sent else None,
    )
    return jsonify({"ok": True, "message": serialize_chat_msg(saved)})


@app.route("/api/send-media", methods=["POST"])
@admin_api_required
def api_send_media(admin_user):
    try:
        user_id = int(request.form.get("user_id", 0))
    except (TypeError, ValueError):
        return jsonify({"ok": False, "error": "Invalid user_id"}), 400

    raw_caption = request.form.get("caption")
    caption = raw_caption.strip() if raw_caption is not None else ""
    kind = (request.form.get("kind") or "auto").strip().lower()
    reply_raw = request.form.get("reply_to")
    reply_to = json.loads(reply_raw) if reply_raw else None

    reply_tg_id = None
    if isinstance(reply_to, dict) and reply_to.get("tg_msg_id"):
        try:
            reply_tg_id = int(reply_to["tg_msg_id"])
        except (TypeError, ValueError):
            reply_tg_id = None

    uploads = request.files.getlist("files")
    if not uploads:
        uploads = request.files.getlist("file")

    if not user_id or not uploads:
        return jsonify({"ok": False, "error": "user_id and file(s) required"}), 400

    prepared = []
    for up in uploads:
        if not up:
            continue
        raw_bytes = up.read()
        if not raw_bytes:
            continue
        filename = up.filename or "file"
        mime_type = up.mimetype or "application/octet-stream"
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
        prepared.append({
            "bytes": raw_bytes,
            "filename": filename,
            "mime_type": mime_type,
            "kind": item_kind,
        })

    if not prepared:
        return jsonify({"ok": False, "error": "Empty file(s)"}), 400

    album_eligible = len(prepared) >= 2 and all(
        it["kind"] in ("photo", "video", "audio", "document") for it in prepared
    )

    if album_eligible:
        async def _send_album():
            media_group = []
            for idx, it in enumerate(prepared):
                bio = io.BytesIO(it["bytes"])
                bio.name = it["filename"]
                cap_val = (caption or None) if idx == 0 else None
                if it["kind"] == "photo":
                    media_group.append(InputMediaPhoto(media=bio, caption=cap_val))
                elif it["kind"] == "video":
                    media_group.append(InputMediaVideo(media=bio, caption=cap_val))
                elif it["kind"] == "audio":
                    media_group.append(InputMediaAudio(media=bio, caption=cap_val))
                else:
                    media_group.append(InputMediaDocument(media=bio, caption=cap_val))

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
            return jsonify({"ok": False, "error": "Telegram album delivery failed"}), 500

        saved_msgs = []
        for idx, it in enumerate(prepared):
            sent_m = sent_list[idx] if sent_list and idx < len(sent_list) else None
            saved_file_id = None
            if sent_m:
                if sent_m.photo:
                    saved_file_id = sent_m.photo[-1].file_id
                elif sent_m.video:
                    saved_file_id = sent_m.video.file_id
                elif sent_m.audio:
                    saved_file_id = sent_m.audio.file_id
                elif sent_m.document:
                    saved_file_id = sent_m.document.file_id

            if saved_file_id:
                cache_media_bytes(f"tgfile:{saved_file_id}", it["bytes"], it["mime_type"])

            item_text = (caption or "") if idx == 0 else (it["filename"] if it["kind"] == "document" else "")
            saved = save_support_message(
                user_id=user_id,
                sender="admin",
                text=item_text,
                reply_to=reply_to if idx == 0 else None,
                msg_type=it["kind"],
                file_id=saved_file_id,
                mime_type=it["mime_type"],
                tg_msg_id=sent_m.message_id if sent_m else None,
                update_chat_summary=(idx == len(prepared) - 1),
            )
            saved_msgs.append(serialize_chat_msg(saved))

        return jsonify({"ok": True, "messages": saved_msgs, "message": saved_msgs[-1]})

    saved_msgs = []
    for idx, it in enumerate(prepared):
        raw_bytes = it["bytes"]
        filename = it["filename"]
        mime_type = it["mime_type"]
        item_kind = it["kind"]
        item_caption = (caption or None) if idx == 0 else None

        async def _send_single(b_data=raw_bytes, fname=filename, knd=item_kind, cap_str=item_caption):
            bio = io.BytesIO(b_data)
            bio.name = fname
            kwargs = {
                "chat_id": user_id,
                "caption": cap_str,
            }
            if reply_tg_id and idx == 0:
                kwargs["reply_to_message_id"] = reply_tg_id

            try:
                if knd == "photo":
                    return await bot_app.bot.send_photo(photo=bio, **kwargs)
                if knd == "video":
                    return await bot_app.bot.send_video(video=bio, **kwargs)
                if knd == "voice":
                    return await bot_app.bot.send_voice(voice=bio, **kwargs)
                if knd == "audio":
                    return await bot_app.bot.send_audio(audio=bio, **kwargs)
                return await bot_app.bot.send_document(document=bio, **kwargs)
            except BadRequest:
                kwargs.pop("reply_to_message_id", None)
                bio.seek(0)
                if knd == "photo":
                    return await bot_app.bot.send_photo(photo=bio, **kwargs)
                if knd == "video":
                    return await bot_app.bot.send_video(video=bio, **kwargs)
                if knd == "voice":
                    return await bot_app.bot.send_voice(voice=bio, **kwargs)
                if knd == "audio":
                    return await bot_app.bot.send_audio(audio=bio, **kwargs)
                return await bot_app.bot.send_document(document=bio, **kwargs)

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

        if saved_file_id:
            cache_media_bytes(f"tgfile:{saved_file_id}", raw_bytes, mime_type)

        saved = save_support_message(
            user_id=user_id,
            sender="admin",
            text=(caption or "") if idx == 0 else (filename if item_kind == "document" else ""),
            reply_to=reply_to if idx == 0 else None,
            msg_type=item_kind,
            file_id=saved_file_id,
            mime_type=mime_type,
            tg_msg_id=sent.message_id if sent else None,
            update_chat_summary=(idx == len(prepared) - 1),
        )
        saved_msgs.append(serialize_chat_msg(saved))

    return jsonify({"ok": True, "messages": saved_msgs, "message": saved_msgs[-1]})


def run_flask():
    port = int(os.environ.get("PORT", 8080))
    app.run(host="0.0.0.0", port=port, threaded=True)


def keep_alive():
    t = Thread(target=run_flask, daemon=True)
    t.start()


# ------------------------------------------------------------------
# HELPER: Cached Parallel Live Active Admin Channels (Fast)
# ------------------------------------------------------------------
async def get_live_active_channels(bot, force_refresh=False):
    now = time.monotonic()
    if not force_refresh and _channel_cache["items"] and now < _channel_cache["expires_at"]:
        return _channel_cache["items"]

    all_channels = list(channels_collection.find({}))

    async def _check_one(ch):
        ch_id = ch["chat_id"]
        try:
            member = await bot.get_chat_member(chat_id=ch_id, user_id=bot.id)
            if member.status in ("administrator", "creator"):
                return ch
            channels_collection.delete_one({"chat_id": ch_id})
        except Exception:
            channels_collection.delete_one({"chat_id": ch_id})
        return None

    checked = await asyncio.gather(*(_check_one(c) for c in all_channels))
    valid_channels = [c for c in checked if c is not None]
    _channel_cache["items"] = valid_channels
    _channel_cache["expires_at"] = now + 20.0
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
            scope=BotCommandScopeDefault()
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
            BotCommand("del", "🗑 channel pe dale kishi prediction ko delete karne ke liye 🟢")
        ]

        for admin_id in ADMIN_USER_IDS:
            try:
                await application.bot.set_my_commands(
                    commands=admin_commands,
                    scope=BotCommandScopeChat(chat_id=admin_id)
                )
                if MINIAPP_URL:
                    await application.bot.set_chat_menu_button(
                        chat_id=admin_id,
                        menu_button=MenuButtonWebApp(
                            text="CHATS",
                            web_app=WebAppInfo(url=MINIAPP_URL)
                        )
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
            "custom_join_msgs": []
        }
        settings_collection.insert_one(default_settings)
        return default_settings
    return doc


def update_welcome_setting(key_dict):
    settings_collection.update_one(
        {"_id": "welcome_config"},
        {"$set": key_dict},
        upsert=True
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
                parts_s = re.split(r'\|\s*style\s*:', line, flags=re.IGNORECASE)
                style_val = parts_s[1].strip().split()[0].strip()
                line = parts_s[0].strip()

            if "| icon" in line.lower():
                parts_i = re.split(r'\|\s*icon\s*:', line, flags=re.IGNORECASE)
                icon_val = parts_i[1].strip().split()[0].strip(" []")
                line = parts_i[0].strip()

            cleaned_line = re.sub(r'button\s*\d+\s*:', '', line, flags=re.IGNORECASE).strip()

            subparts = cleaned_line.rsplit("http", 1)
            if len(subparts) == 2:
                label_part = subparts[0].strip(" -:")
                link_part = "http" + subparts[1].strip()
                if label_part and link_part:
                    buttons.append({
                        "text": label_part,
                        "url": link_part,
                        "style": style_val,
                        "icon_id": icon_val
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
            await asyncio.sleep(1.0)
    return await coro_factory()


# ------------------------------------------------------------------
# RAW NATIVE ENGINE (PRESERVES ANIMATED CUSTOM EMOJIS FULLY)
# ------------------------------------------------------------------
async def send_clean_with_entities(bot, chat_id, message, reply_to_channel_msg_id=None, message_thread_id=None, custom_reply_markup=None, override_text=None, override_caption=None):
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
                    chat_id=chat_id, text=override_text, entities=message.entities,
                    reply_to_message_id=reply_to_channel_msg_id, message_thread_id=message_thread_id,
                    reply_markup=reply_markup_to_use, disable_web_page_preview=False
                )
            return await safe_call(_send_txt)

        if message.photo:
            async def _send_ph():
                return await bot.send_photo(
                    chat_id=chat_id, photo=message.photo[-1].file_id, caption=override_caption,
                    caption_entities=message.caption_entities, reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id, reply_markup=reply_markup_to_use
                )
            return await safe_call(_send_ph)

        if message.video:
            async def _send_vid():
                return await bot.send_video(
                    chat_id=chat_id, video=message.video.file_id, caption=override_caption,
                    caption_entities=message.caption_entities, reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id, reply_markup=reply_markup_to_use
                )
            return await safe_call(_send_vid)

        if message.document:
            async def _send_doc():
                return await bot.send_document(
                    chat_id=chat_id, document=message.document.file_id, caption=override_caption,
                    caption_entities=message.caption_entities, reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id, reply_markup=reply_markup_to_use
                )
            return await safe_call(_send_doc)

        if message.audio or message.voice:
            file_id = message.audio.file_id if message.audio else message.voice.file_id
            async def _send_aud():
                return await bot.send_audio(
                    chat_id=chat_id, audio=file_id, caption=override_caption,
                    caption_entities=message.caption_entities, reply_to_message_id=reply_to_channel_msg_id,
                    message_thread_id=message_thread_id, reply_markup=reply_markup_to_use
                )
            return await safe_call(_send_aud)

    async def _native_copy():
        return await bot.copy_message(
            chat_id=chat_id,
            from_chat_id=message.chat_id,
            message_id=message.message_id,
            reply_to_message_id=reply_to_channel_msg_id,
            message_thread_id=message_thread_id,
            reply_markup=reply_markup_to_use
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
            file_id = msg.photo[-1].file_id if msg.photo else (msg.video.file_id if msg.video else (msg.document.file_id if msg.document else (msg.audio.file_id if msg.audio else (msg.voice.file_id if msg.voice else None))))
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
                await bot.edit_message_reply_markup(chat_id=target_chat_id, message_id=last_sent_msg.message_id, reply_markup=markup_to_use)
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
                        parse_mode="Markdown" if not entities else None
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

            await asyncio.sleep(0.15)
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
                "auto_accept_enabled": True
            }},
            upsert=True,
        )
        invalidate_channel_cache()
    elif new_status in ("left", "kicked", "member"):
        channels_collection.delete_one({"chat_id": chat.id})
        invalidate_channel_cache()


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
            logger.info(f"✅ Approved join request for {request_obj.from_user.id} in {request_obj.chat.title}")
        except Exception as e:
            logger.error(f"Failed to approve join request in {chat_id}: {e}")

    if ch_doc and not ch_doc.get("welcome_enabled", True):
        logger.info(f"🚫 Auto-welcome disabled for channel {request_obj.chat.title} ({chat_id})")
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
    else:
        if settings.get("video_id"):
            try:
                vid_cap = settings.get("video_caption") or ""
                vid_cap = vid_cap.replace("{name}", f"**{user_first_name}**")
                vid_entities = deserialize_entities(settings.get("video_entities"))
                vid_markup = build_inline_keyboard(settings.get("video_buttons"))

                await context.bot.send_video(
                    chat_id=user.id,
                    video=settings["video_id"],
                    caption=vid_cap if vid_cap else None,
                    caption_entities=vid_entities,
                    reply_markup=vid_markup
                )
            except Exception as e:
                logger.error(f"Error sending video to {user.id}: {e}")

    logger.info(f"✅ Auto-welcome delivered to {user.first_name} ({user.id}) for channel {request_obj.chat.title}")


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
            invalidate_channel_cache()
            await show_join_request_channels_menu(query, context, is_edit=True)
        return

    if query.data.startswith("toggle_wel_"):
        ch_id = int(query.data.split("toggle_wel_")[1])
        ch = channels_collection.find_one({"chat_id": ch_id})
        if ch:
            current_st = ch.get("welcome_enabled", True)
            channels_collection.update_one({"chat_id": ch_id}, {"$set": {"welcome_enabled": not current_st}})
            invalidate_channel_cache()
            await show_welcome_channels_menu(query, context, is_edit=True)
        return

    if query.data.startswith("toggle_pred_"):
        ch_id = int(query.data.split("toggle_pred_")[1])
        ch = channels_collection.find_one({"chat_id": ch_id})
        if ch:
            current_st = ch.get("prediction_enabled", True)
            channels_collection.update_one({"chat_id": ch_id}, {"$set": {"prediction_enabled": not current_st}})
            invalidate_channel_cache()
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
    all_channels = await get_live_active_channels(context.bot, force_refresh=is_edit)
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
        btn_text = f"{title} | {status_str}"
        keyboard.append([InlineKeyboardButton(btn_text, callback_data=f"toggle_accept_{ch['chat_id']}")])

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
    all_channels = await get_live_active_channels(context.bot, force_refresh=is_edit)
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
        btn_text = f"{status_icon} {title}"
        keyboard.append([InlineKeyboardButton(btn_text, callback_data=f"toggle_wel_{ch['chat_id']}")])

    markup = InlineKeyboardMarkup(keyboard)
    text = "⚙️ **AUTO-WELCOME CHANNEL SETTINGS**\n\nJis channel me Auto-Welcome ON rakhna hai uspar ✅ click karein, jisme OFF rakhna hai uspar ❌ click karein:"
    if is_edit:
        await target_obj.edit_message_text(text, reply_markup=markup, parse_mode="Markdown")
    else:
        await target_obj.message.reply_text(text, reply_markup=markup, parse_mode="Markdown")


async def show_prediction_channels_menu(target_obj, context, is_edit=False):
    all_channels = await get_live_active_channels(context.bot, force_refresh=is_edit)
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
        btn_text = f"{status_icon} {title}"
        keyboard.append([InlineKeyboardButton(btn_text, callback_data=f"toggle_pred_{ch['chat_id']}")])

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
                menu_button=MenuButtonWebApp(text="CHATS", web_app=WebAppInfo(url=MINIAPP_URL))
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
    await update.message.reply_text("👥 **User Broadcast Mode Active!**\n\nAb aap jo bhi message DM me bhejenge, woh **Channels me nahi jayega**, sirf Bot ke **Users** ko private chat me jayega.", parse_mode="Markdown")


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

    content = msg_text[len(cmd):].strip()
    if not content:
        await update.message.reply_text(f"⚠️ Usage:\n`{cmd} Question | Option 1 | Option 2`", parse_mode="Markdown")
        return

    if "|" in content:
        parts = [p.strip() for p in content.split("|") if p.strip()]
    else:
        lines = [line.strip() for line in content.split("\n") if line.strip()]
        parts = []
        for line in lines:
            cleaned = re.sub(r'^(Question\s*[-:]*|\d+[\.\)]\s*|Option\s*\d*[-:]*)', '', line, flags=re.IGNORECASE).strip()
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
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) != False]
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
                invalidate_channel_cache()
                return False

        results = await asyncio.gather(*(send_to_ch(ch) for ch in active_channels))
        success = sum(1 for r in results if r)

        prefix_icon = "💡" if is_quiz else "📊"
        msg_type = "Quiz" if is_quiz else "Poll"
        await update.message.reply_text(f"{prefix_icon} {msg_type} broadcasted to {success}/{len(active_channels)} Selected Channels!")

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}, {"user_id": 1}))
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
                    await asyncio.sleep(0.015)
                except Exception:
                    pass
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(poll_worker()) for _ in range(20)]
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
async def dispatch_broadcast_with_markup(context: ContextTypes.DEFAULT_TYPE, admin_id: int, message, custom_markup, override_text=None, override_caption=None):
    current_mode = admin_modes.get(admin_id, "channel")

    if current_mode == "channel":
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) != False]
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
                    context.bot, ch_id, message, reply_to_channel_msg_id=reply_to_msg_id,
                    custom_reply_markup=custom_markup, override_text=override_text, override_caption=override_caption
                )
                if sent_msg:
                    return str(ch_id), sent_msg.message_id
            except Exception as e:
                logger.error(f"Failed to post in channel {ch_id}: {e}")
                channels_collection.delete_one({"chat_id": ch_id})
                invalidate_channel_cache()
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
                "created_at": datetime.now(timezone.utc)
            })

        await context.bot.send_message(chat_id=admin_id, text=f"📢 Broadcast (With Buttons) sent to {len(sent_channels)}/{len(active_channels)} Selected Channels!")

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}, {"user_id": 1}))
        success = 0
        cleaned_users = 0
        inactive_ids = []
        queue = asyncio.Queue()

        for u in all_users:
            await queue.put(u["user_id"])

        async def broadcast_worker():
            nonlocal success, cleaned_users
            while not queue.empty():
                u_id = await queue.get()
                try:
                    await send_clean_with_entities(
                        context.bot, u_id, message, custom_reply_markup=custom_markup,
                        override_text=override_text, override_caption=override_caption
                    )
                    success += 1
                    await asyncio.sleep(0.015)
                except (Forbidden, BadRequest):
                    inactive_ids.append(u_id)
                    cleaned_users += 1
                except Exception as e:
                    logger.error(f"User broadcast failed for {u_id}: {e}")
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(broadcast_worker()) for _ in range(20)]
        await queue.join()
        for w in workers:
            w.cancel()

        if inactive_ids:
            users_collection.delete_many({"user_id": {"$in": inactive_ids}})

        clean_msg = f" 🗑️ ({cleaned_users} Inactive users cleaned)" if cleaned_users > 0 else ""
        await context.bot.send_message(chat_id=admin_id, text=f"👥 Broadcast (With Buttons) sent to {success}/{len(all_users)} Users!{clean_msg}")


# ------------------------------------------------------------------
# MEDIA GROUP / ALBUM BATCH DISPATCH WORKER (UNIVERSAL INTACT)
# ------------------------------------------------------------------
async def process_media_group_buffer(media_group_id, context):
    await asyncio.sleep(0.45)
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
            await context.bot.send_message(chat_id=user.id, text=f"📥 Album ({len(album_items)} items) added as a single unit to /start buffer! Aur bhejin ya **`done`** likhein.", parse_mode="Markdown")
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
            await context.bot.send_message(chat_id=user.id, text=f"📥 Album ({len(album_items)} items) added as a single unit to Join Request buffer! Aur bhejin ya **`done`** likhein.", parse_mode="Markdown")
        return

    if user.id not in ADMIN_USER_IDS:
        users_collection.update_one(
            {"user_id": user.id},
            {"$set": {"user_id": user.id, "first_name": user.first_name, "username": user.username}},
            upsert=True,
        )
        for m in msg_list:
            m_type, f_id, mime, cap = extract_media_meta(m)
            save_support_message(
                user_id=user.id,
                sender="user",
                text=cap,
                msg_type=m_type,
                file_id=f_id,
                mime_type=mime,
                tg_msg_id=m.message_id,
                entities=serialize_entities(m.entities or m.caption_entities),
            )
        return

    if user.id in ADMIN_USER_IDS:
        current_mode = admin_modes.get(user.id, "channel")
        if current_mode == "channel":
            active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) != False]

            async def _send_ch_album(ch):
                try:
                    await send_media_group_intact(context.bot, ch["chat_id"], msg_list)
                except Exception as e:
                    logger.error(f"Failed to post album to channel {ch['chat_id']}: {e}")

            await asyncio.gather(*(_send_ch_album(ch) for ch in active_channels))
            await context.bot.send_message(chat_id=user.id, text=f"📢 Album Broadcast sent to {len(active_channels)} Selected Channels!")
        else:
            all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}, {"user_id": 1}))
            success = 0
            queue = asyncio.Queue()
            for u in all_users:
                await queue.put(u["user_id"])

            async def _album_worker():
                nonlocal success
                while not queue.empty():
                    u_id = await queue.get()
                    try:
                        await send_media_group_intact(context.bot, u_id, msg_list)
                        success += 1
                        await asyncio.sleep(0.02)
                    except Exception:
                        pass
                    finally:
                        queue.task_done()

            workers = [asyncio.create_task(_album_worker()) for _ in range(16)]
            await queue.join()
            for w in workers:
                w.cancel()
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
                    context, user.id, pending_msg, custom_markup,
                    override_text=clean_text, override_caption=clean_caption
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
        return

    current_mode = admin_modes.get(user.id, "channel")

    if current_mode == "channel":
        active_channels = [ch for ch in (await get_live_active_channels(context.bot)) if ch.get("prediction_enabled", True) != False]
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
                invalidate_channel_cache()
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
                "created_at": datetime.now(timezone.utc)
            })

        await message.reply_text(f"📢 Broadcast sent to {len(sent_channels)}/{len(active_channels)} Selected Channels!")

    else:
        all_users = list(users_collection.find({"user_id": {"$nin": ADMIN_USER_IDS}}, {"user_id": 1}))
        success = 0
        cleaned_users = 0
        inactive_ids = []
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
                    await asyncio.sleep(0.015)
                except (Forbidden, BadRequest):
                    inactive_ids.append(u_id)
                    cleaned_users += 1
                except Exception as e:
                    logger.error(f"User broadcast failed for {u_id}: {e}")
                finally:
                    queue.task_done()

        workers = [asyncio.create_task(broadcast_worker()) for _ in range(20)]
        await queue.join()
        for w in workers:
            w.cancel()

        if inactive_ids:
            users_collection.delete_many({"user_id": {"$in": inactive_ids}})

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
