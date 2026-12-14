#!/usr/bin/env python3
"""
ClipForge Cloud Backend (V21 upload-only + karaoke)

L'utente carica il file video: il server analizza l'audio, sceglie i
momenti migliori, trascrive la voce delle clip con Whisper locale
(faster-whisper, parola per parola) e renderizza clip verticali MP4
con sottotitoli karaoke. Niente download da link: YouTube blocca gli
IP dei server gratuiti (provati Render/Cloady/Railway/WARP, V16-V19).

Usare solo per video propri, Creative Commons o con permesso del
proprietario. Prima di un lancio commerciale servono termini d'uso,
privacy, gestione diritti/copyright.
"""

from __future__ import annotations

import array
import csv
import base64
import hashlib
import hmac
import io
import bisect
import itertools
import json
import queue
import math
import os
import re
import secrets
import shutil
import subprocess
import threading
import time
import uuid
import wave
import zipfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any
from urllib.parse import parse_qs, quote, unquote, urlencode, urlparse
import urllib.error
import urllib.request

HOST = os.getenv("HOST", "0.0.0.0")
PORT = int(os.getenv("PORT", "8080"))
DATA_DIR = Path(os.getenv("DATA_DIR", "/data" if Path("/data").exists() else "data"))
API_KEY = os.getenv("CLIPFORGE_API_KEY", "").strip()
ALLOWED_ORIGIN = os.getenv("ALLOWED_ORIGIN", "*").strip() or "*"
MAX_DURATION = int(os.getenv("MAX_DURATION_SECONDS", str(2 * 60 * 60)))
MAX_CLIPS = int(os.getenv("MAX_CLIPS", "40"))
# V23 qualita' > quantita': 66 clip da 48 min erano troppe (Jack).
# Soglia effettiva mai sotto 55 anche se un vecchio compose dice 45.
MIN_CLIP_SCORE = max(55, int(os.getenv("MIN_CLIP_SCORE", "58")))
OUTPUT_4K = os.getenv("OUTPUT_4K", "auto").strip().lower()
MAX_WORKERS = int(os.getenv("MAX_WORKERS", "2"))
JOB_TTL_SECONDS = int(os.getenv("JOB_TTL_SECONDS", str(24 * 60 * 60)))
RATE_LIMIT_PER_HOUR = int(os.getenv("RATE_LIMIT_PER_HOUR", "20"))
MAX_ACTIVE_JOBS = int(os.getenv("MAX_ACTIVE_JOBS", "4"))
MAX_UPLOAD_BYTES = int(os.getenv("MAX_UPLOAD_MB", "1500")) * 1024 * 1024
# V21 karaoke da trascrizione locale (faster-whisper/ctranslate2 int8).
# Modello "base" (~142MB su disco, ~340MB RAM misurati): incorporato
# nell'immagine Docker in /opt/whisper-models, cosi' il primo lavoro
# non aspetta il download e il disco /data di Cloady resta libero.
# Se l'immagine non lo contiene (dev locale), scarica in DATA_DIR.
# Trascriviamo SOLO i segmenti delle clip scelte (non tutto il video):
# su Cloady 0.5 vCPU stimati ~30-60s per clip da 30s. Se la
# trascrizione fallisce, la clip esce comunque senza karaoke.
VERSION = "v44-stripe-test"
WHISPER_ENABLED = os.getenv("WHISPER_ENABLED", "1") != "0"
WHISPER_MODEL = os.getenv("WHISPER_MODEL", "base").strip() or "base"
WHISPER_THREADS = max(1, int(os.getenv("WHISPER_THREADS", "2")))
WHISPER_LOCK = threading.Lock()
WHISPER_OBJ = None
WHISPER_ERROR = ""
# V12 calendario. Pubblicazione automatica YouTube NON attiva: richiede
# OAuth ufficiale Google (scope youtube.upload), consenso del proprietario
# del canale e verifica/audit dell'app. Config predisposta ma vuota:
# YOUTUBE_OAUTH_CLIENT_ID / YOUTUBE_OAUTH_CLIENT_SECRET solo lato server
# (mai in pagina, mai su GitHub). Finche' sono vuote, ClipForge prepara
# piano con titoli, descrizioni e orari da programmare sul canale.
YOUTUBE_OAUTH_CLIENT_ID = (os.getenv("YOUTUBE_CLIENT_ID") or os.getenv("YOUTUBE_OAUTH_CLIENT_ID", "")).strip()
YOUTUBE_OAUTH_CLIENT_SECRET = (os.getenv("YOUTUBE_CLIENT_SECRET") or os.getenv("YOUTUBE_OAUTH_CLIENT_SECRET", "")).strip()
YOUTUBE_REDIRECT_URI = os.getenv("YOUTUBE_REDIRECT_URI", "").strip()
CALENDAR_TIMEZONE = os.getenv("CALENDAR_TIMEZONE", "Europe/Rome").strip() or "Europe/Rome"
# V14 monetizzazione (V13) onesta. OWNER_KEY solo env lato server (mai in
# pagina/repo): chi la inserisce in pagina e' proprietario illimitato.
# Stripe predisposto ma DISATTIVO finche' le env sono vuote: nessun
# pagamento finto, solo lista d'attesa. Per incassare davvero servono
# account Stripe intestato a un maggiorenne, DB vero e hosting stabile.
OWNER_KEY = os.getenv("OWNER_KEY", "").strip()
# V32: per sicurezza il codice proprietario va inserito a ogni nuova
# sessione. Niente riconoscimento persistente: dopo la verifica il
# server imposta solo un cookie di SESSIONE (senza Max-Age/Expires:
# muore alla chiusura del browser) con token firmato HMAC derivato da
# OWNER_KEY e scadenza massima 4 ore. Vecchi cookie persistenti V30
# (cf_owner_token) e in chiaro V<=29 (cf_owner) sono ignorati e
# cancellati. La chiave in chiaro non sta mai in cookie/localStorage.
OWNER_COOKIE = "cf_owner_session"  # solo da cancellare: V39 niente cookie owner
OWNER_OLD_COOKIES = ("cf_owner_session", "cf_owner_token", "cf_owner")
OWNER_SESSION_MAX_SECONDS = 12 * 60 * 60  # token solo in memoria pagina


def _owner_signing_key() -> bytes:
    return hashlib.sha256(
        b"clipforge-owner-memory-v3\0" + OWNER_KEY.encode()).digest()


def make_owner_token() -> str:
    exp = int(time.time()) + OWNER_SESSION_MAX_SECONDS
    sig = hmac.new(_owner_signing_key(), f"owner-session:{exp}".encode(),
                   hashlib.sha256).hexdigest()
    return f"v3.{exp}.{sig}"


def valid_owner_token(token: str) -> bool:
    if not OWNER_KEY or not token:
        return False
    parts = token.split(".")
    if len(parts) != 3 or parts[0] != "v3":
        return False
    try:
        exp = int(parts[1])
    except ValueError:
        return False
    now = int(time.time())
    if exp < now or exp > now + OWNER_SESSION_MAX_SECONDS + 60:
        return False
    expected = hmac.new(_owner_signing_key(),
                        f"owner-session:{exp}".encode(),
                        hashlib.sha256).hexdigest()
    return secrets.compare_digest(parts[2], expected)


def owner_cookie_header() -> str:
    # V39: mai cookie proprietario. Solo cancellazione di quelli vecchi.
    return clear_cookie_header(OWNER_COOKIE)


def clear_cookie_header(name: str) -> str:
    return f"{name}=; Path=/; Max-Age=0; HttpOnly; Secure; SameSite=Lax"


def clear_old_owner_cookie_headers() -> list[tuple[str, str]]:
    return [("Set-Cookie", clear_cookie_header(n)) for n in OWNER_OLD_COOKIES]


STRIPE_SECRET_KEY = os.getenv("STRIPE_SECRET_KEY", "").strip()
STRIPE_WEBHOOK_SECRET = os.getenv("STRIPE_WEBHOOK_SECRET", "").strip()
STRIPE_PRICE_CREATOR = os.getenv("STRIPE_PRICE_CREATOR", "").strip()
STRIPE_PRICE_PRO = os.getenv("STRIPE_PRICE_PRO", "").strip()
PUBLIC_BASE_URL = os.getenv("PUBLIC_BASE_URL", "").strip().rstrip("/")
# V44 Stripe: pagamenti attivi SOLO con chiave segreta E segreto
# webhook. Senza webhook non accettiamo soldi: il piano si attiva
# solo da webhook firmato, mai dal ritorno del browser. I Price ID
# sono opzionali: senza, Checkout usa prezzi mensili inline 12/24.
BILLING_ENABLED = bool(STRIPE_SECRET_KEY and STRIPE_WEBHOOK_SECRET)
BILLING_MODE = ("test" if STRIPE_SECRET_KEY.startswith("sk_test_")
                else "live" if STRIPE_SECRET_KEY.startswith("sk_live_")
                else "off" if not BILLING_ENABLED else "unknown")

# V36 tetti veri (decisione Jack 14-12): tetti clip/mese vicini a
# quanto si posta in un mese, anti-scorta (paga un mese, scarica
# tutto, posta per mesi). Free max 10 clip/mese, Creator max 45,
# Pro max 120. Crediti invariati: 1 credito = 1 minuto caricato.
# I numeri clip sono MASSIMI ottenibili, non garantiti: dipendono
# dai momenti forti del video. Niente watermark.
PLANS = {
    "free":    {"name": "Free",    "price_eur": 0,  "credits": 60,
                "trial": False, "max_clips_job": 8, "max_clips_total": 10,
                "zip": False, "calendar_entries": 10,
                "advanced_titles": False, "priority": False,
                "youtube_auto": False, "history_days": 7, "uhd_4k": False},
    "creator": {"name": "Creator", "price_eur": 12, "credits": 300,
                "trial": False, "max_clips_job": 30, "max_clips_total": 45,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True,
                "youtube_auto": False, "history_days": 30, "uhd_4k": False},
    "pro":     {"name": "Pro",     "price_eur": 24, "credits": 900,
                "trial": False, "max_clips_job": 40, "max_clips_total": 120,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True,
                "youtube_auto": True, "history_days": 90, "uhd_4k": True},
    "owner":   {"name": "Proprietario", "price_eur": 0, "credits": None,
                "trial": False, "max_clips_job": 100, "max_clips_total": None,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True,
                "youtube_auto": True, "history_days": 365, "uhd_4k": True},
}
# Anti-abuso prova gratuita: tetto crediti Free per IP (una tantum,
# non mensile: il Free non si rinnova). 180 = due prove complete da
# 90, tollera IP condivisi (famiglia/scuola) senza regalare mesi.
FREE_IP_TRIAL_CREDIT_CAP = int(os.getenv(
    "FREE_IP_TRIAL_CREDIT_CAP",
    os.getenv("FREE_IP_MONTHLY_CREDIT_CAP", "240")))


def credit_cost(duration_seconds: float) -> int:
    """Costo trasparente: 1 credito/minuto, minimo 3."""
    return max(3, math.ceil(max(0.0, duration_seconds) / 60.0))


def _period() -> str:
    # Mese corrente approssimato Europe/Rome (UTC+1; il reset esatto
    # all'ora legale non e' critico per i crediti).
    return (datetime.now(timezone.utc) + timedelta(hours=1)).strftime("%Y-%m")


ACCOUNTS_LOCK = threading.RLock()  # charge chiama account_public sotto lock


def _accounts_path() -> Path:
    return DATA_DIR / "accounts.json"


def _load_accounts() -> dict[str, Any]:
    try:
        data = json.loads(_accounts_path().read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def _save_accounts(data: dict[str, Any]) -> None:
    # Persistenza su disco: su Render gratuito il filesystem e'
    # effimero, quindi al lancio commerciale serve un DB vero
    # (Postgres) o i saldi si perdono a ogni riavvio completo.
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = DATA_DIR / f"accounts.json.{uuid.uuid4().hex}.tmp"
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, _accounts_path())
    except OSError:
        pass


def _anon_key(identity: str) -> str:
    return hashlib.sha256(("cf:" + identity).encode()).hexdigest()[:32]


def _normalize_account(acct: dict[str, Any]) -> dict[str, Any]:
    """Migrazione V13->V14 e reset: Free una tantum, pagati mensili."""
    plan = acct.get("plan") if acct.get("plan") in PLANS else "free"
    acct["plan"] = plan
    acct.setdefault("used", 0)
    acct.setdefault("clips_used", 0)
    acct.setdefault("ip_used", {})
    if acct.get("period") != _period():
        acct.update({"period": _period(), "used": 0, "clips_used": 0,
                     "ip_used": {}})
    return acct


def get_account(identity: str, ip: str = "") -> dict[str, Any]:
    """Account anonimo: Free una tantum, Creator/Pro reset mensile."""
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        key = _anon_key(identity)
        acct = data.get(key)
        if not isinstance(acct, dict):
            acct = {"plan": "free", "period": _period(), "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            data[key] = acct
        before = json.dumps(acct, sort_keys=True, default=str)
        _normalize_account(acct)
        if json.dumps(acct, sort_keys=True, default=str) != before:
            _save_accounts(data)
        return {"key": key, **acct}


def _billing_public(acct: dict[str, Any] | None = None) -> dict[str, Any]:
    acct = acct or {}
    return {"billing_enabled": BILLING_ENABLED, "billing_mode": BILLING_MODE,
            "subscription": {
                "plan": acct.get("stripe_plan") or "",
                "status": acct.get("stripe_status") or "",
                "current_period_end": acct.get("stripe_current_period_end"),
                "cancel_at_period_end": bool(
                    acct.get("stripe_cancel_at_period_end")),
                "has_customer": bool(acct.get("stripe_customer_id")),
                "active": bool(acct.get("stripe_subscription_id")) and
                (acct.get("stripe_status") in
                 {"active", "trialing", "past_due"}),
            }}


def account_public(identity: str, ip: str = "", owner: bool = False) -> dict[str, Any]:
    if owner:
        user = None; logged = False
        if str(identity).startswith("google:"):
            _a = get_account(identity, ip); logged = True
            user = {"email": _a.get("email", ""), "name": _a.get("name", ""),
                    "picture": _a.get("picture", "")}
        return {"plan": "owner", "plan_name": "Proprietario", "owner": True,
                "credits_total": None, "credits_used": 0, "credits_left": None,
                "clips_total": None, "clips_used": 0, "clips_left": None,
                "trial": False, "logged_in": logged, "user": user,
                "period": _period(), **_billing_public(),
                "plans": PLANS, "credit_rule": "1 credito = 1 minuto di video (minimo 3)"}
    if not str(identity).startswith("google:"):
        # V38: senza accesso Google niente crediti anonimi nuovi.
        return {"plan": "free", "plan_name": "Free", "owner": False,
                "logged_in": False, "user": None,
                "credits_total": PLANS["free"]["credits"], "credits_used": 0,
                "credits_left": 0, "period": _period(),
                "clips_total": PLANS["free"]["max_clips_total"],
                "clips_used": 0, "clips_left": 0, "trial": False,
                **_billing_public(), "plans": PLANS,
                "credit_rule": "1 credito = 1 minuto di video (minimo 3)"}
    acct = get_account(identity, ip)
    plan = acct.get("plan") if acct.get("plan") in PLANS else "free"
    total = PLANS[plan]["credits"]
    used = int(acct.get("used", 0) or 0)
    clips_total = PLANS[plan]["max_clips_total"]
    clips_used = int(acct.get("clips_used", 0) or 0)
    user = {"email": acct.get("email", ""), "name": acct.get("name", ""),
            "picture": acct.get("picture", "")}
    return {"plan": plan, "plan_name": PLANS[plan]["name"], "owner": False,
            "logged_in": True, "user": user,
            "credits_total": total, "credits_used": used,
            "credits_left": max(0, total - used), "period": acct.get("period"),
            "clips_total": clips_total, "clips_used": clips_used,
            "clips_left": (None if clips_total is None
                           else max(0, clips_total - clips_used)),
            "trial": bool(PLANS[plan].get("trial")),
            **_billing_public(acct), "plans": PLANS,
            "credit_rule": "1 credito = 1 minuto di video (minimo 3)"}


def charge_credits(identity: str, ip: str, cost: int,
                   owner: bool = False) -> tuple[bool, dict[str, Any]]:
    """Scala crediti lato server. Ritorna (ok, account_pubblico)."""
    if owner:
        return True, account_public(identity, ip, owner=True)
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        key = _anon_key(identity)
        acct = data.get(key)
        if not isinstance(acct, dict):
            acct = {"plan": "free", "period": _period(), "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            data[key] = acct
        _normalize_account(acct)
        plan = acct["plan"]
        total = PLANS[plan]["credits"]
        used = int(acct.get("used", 0) or 0)
        ip_key = hashlib.sha256(("ip:" + _period() + ":" + (ip or "?")).encode()).hexdigest()[:24]
        ip_map = data.setdefault("_ip_trial", {})
        # Anti-abuso: anche creando tante identita' anonime, da uno
        # stesso IP la prova gratuita totale resta limitata.
        ip_total = int(ip_map.get(ip_key, 0) or 0)
        if used + cost > total or (
                plan == "free"
                and ip_total + cost > FREE_IP_TRIAL_CREDIT_CAP):
            _save_accounts(data)
            return False, account_public(identity, ip)
        acct["used"] = used + cost
        if plan == "free":
            ip_map[ip_key] = ip_total + cost
        _save_accounts(data)
    return True, account_public(identity, ip)


def reserve_clips(identity: str, plan: str, wanted: int) -> int:
    """Prenota clip consegnabili rispettando cap video+totale piano.

    Ritorna quante clip si possono davvero consegnare ora. Il resto
    resta 'bloccato' ed e' l'upsell onesto: le abbiamo trovate, il
    piano superiore le sblocca tutte.
    """
    if plan == "owner" or not identity:
        return wanted
    spec = PLANS.get(plan, PLANS["free"])
    cap = min(wanted, int(spec["max_clips_job"]))
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        acct = data.get(_anon_key(identity))
        if not isinstance(acct, dict):
            acct = {"plan": plan, "period": _period(), "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            data[_anon_key(identity)] = acct
        _normalize_account(acct)
        total = spec["max_clips_total"]
        used = int(acct.get("clips_used", 0) or 0)
        allowed = cap if total is None else max(0, min(cap, total - used))
        acct["clips_used"] = used + allowed
        _save_accounts(data)
        return allowed


def refund_clips(identity: str, count: int) -> None:
    if count <= 0 or not identity:
        return
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        acct = data.get(_anon_key(identity))
        if isinstance(acct, dict):
            _normalize_account(acct)
            acct["clips_used"] = max(
                0, int(acct.get("clips_used", 0) or 0) - count)
            _save_accounts(data)


def refund_credits(identity: str, ip: str, cost: int) -> None:
    if cost <= 0 or not identity:
        return
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        acct = data.get(_anon_key(identity))
        if not isinstance(acct, dict):
            return
        _normalize_account(acct)
        acct["used"] = max(0, int(acct.get("used", 0) or 0) - cost)
        if acct.get("plan") == "free":
            ip_key = hashlib.sha256(("ip:" + _period() + ":" + (ip or "?")).encode()).hexdigest()[:24]
            ip_map = data.setdefault("_ip_trial", {})
            ip_map[ip_key] = max(0, int(ip_map.get(ip_key, 0) or 0) - cost)
        _save_accounts(data)



# --- V41 avvisi -------------------------------------------------------
# Jack vuole sapere quando una persona accede con Google. Gli eventi
# stanno su DATA_DIR/events.json (ultimi 500) e si vedono SOLO in
# modalita' proprietario (codice inserito): /api/owner/events.
# In /health ci sono solo conteggi anonimi (niente nomi/email), cosi'
# il controllo periodico puo' accorgersi di un nuovo accesso e poi
# Jack guarda chi e' entrato dal sito col suo codice.
# Interruttore futuro: CLIPFORGE_ALERT_MODE=logins (default, avviso a
# ogni accesso) oppure =payments (avvisi solo pagamenti/cancellazioni,
# quando Stripe sara' attivo). Cambiarlo non richiede codice nuovo:
# basta impostare la variabile sul server e riavviare.
ALERT_MODE = os.getenv("CLIPFORGE_ALERT_MODE", "logins").strip().lower()
if ALERT_MODE not in {"logins", "payments"}:
    ALERT_MODE = "logins"
EVENTS_LOCK = threading.Lock()
EVENTS_KEEP = 500


def _events_path() -> Path:
    return DATA_DIR / "events.json"


def _load_events() -> dict[str, Any]:
    try:
        data = json.loads(_events_path().read_text(encoding="utf-8"))
        if isinstance(data, dict):
            data.setdefault("events", [])
            data.setdefault("counters", {})
            return data
    except Exception:
        pass
    return {"events": [], "counters": {}}


def _save_events(data: dict[str, Any]) -> None:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = DATA_DIR / f"events.json.{uuid.uuid4().hex}.tmp"
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, _events_path())
    except OSError:
        pass


def record_event(kind: str, name: str = "", email: str = "",
                 plan: str = "", detail: str = "") -> dict[str, Any]:
    """Registra un evento importante. Niente IP, niente sub Google."""
    with EVENTS_LOCK:
        data = _load_events()
        counters = data["counters"]
        event_id = int(counters.get("last_event_id", 0) or 0) + 1
        event = {"id": event_id, "kind": kind, "ts": time.time(),
                 "name": str(name or "")[:120],
                 "email": str(email or "")[:254],
                 "plan": str(plan or "")[:20],
                 "detail": str(detail or "")[:200]}
        data["events"] = (data["events"] + [event])[-EVENTS_KEEP:]
        counters["last_event_id"] = event_id
        if kind in {"login_new", "login_return"}:
            counters["total_logins"] = int(counters.get("total_logins", 0) or 0) + 1
            counters["last_login_event_id"] = event_id
            if kind == "login_new":
                counters["total_new_users"] = int(counters.get("total_new_users", 0) or 0) + 1
        elif kind == "payment":
            counters["total_payments"] = int(counters.get("total_payments", 0) or 0) + 1
            counters["last_payment_event_id"] = event_id
        elif kind == "cancellation":
            counters["total_cancellations"] = int(counters.get("total_cancellations", 0) or 0) + 1
            counters["last_payment_event_id"] = event_id
        _save_events(data)
        return event


def record_login_event(profile: dict[str, Any], is_new: bool,
                       plan: str = "free") -> dict[str, Any]:
    return record_event("login_new" if is_new else "login_return",
                        name=str(profile.get("name", "")),
                        email=str(profile.get("email", "")), plan=plan)


def record_payment_event(name: str = "", email: str = "",
                         plan: str = "", detail: str = "") -> dict[str, Any]:
    """Predisposto per Stripe: da chiamare a pagamento confermato."""
    return record_event("payment", name=name, email=email, plan=plan,
                        detail=detail)


def record_cancellation_event(name: str = "", email: str = "",
                              plan: str = "", detail: str = "") -> dict[str, Any]:
    """Predisposto per Stripe: da chiamare a cancellazione confermata."""
    return record_event("cancellation", name=name, email=email, plan=plan,
                        detail=detail)



# --- V44 Stripe abbonamenti -------------------------------------------
# Regole di sicurezza (richiesta Jack: soldi veri, zero sorprese):
# - chiavi solo da variabili ambiente, mai in pagina/GitHub/log;
# - nessun dato carta tocca questo server (Checkout ospitato Stripe);
# - il piano si attiva SOLO da webhook con firma verificata;
# - ogni evento Stripe viene processato una volta sola (idempotenza);
# - addebito mensile automatico Stripe; cancellazione autonoma dal
#   Customer Portal, piano attivo fino a fine periodo pagato;
# - pagamento fallito: piano mantenuto durante i nuovi tentativi
#   Stripe (past_due), downgrade a Free quando Stripe chiude o
#   rende unpaid l'abbonamento.
STRIPE_API_BASE = "https://api.stripe.com/v1"
STRIPE_PLAN_AMOUNTS = {"creator": 1200, "pro": 2400}
STRIPE_ACTIVE_STATUSES = {"active", "trialing", "past_due"}


def _stripe_flatten(params: dict[str, Any], prefix: str = "") -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    for key, value in params.items():
        name = f"{prefix}[{key}]" if prefix else str(key)
        if isinstance(value, dict):
            out.extend(_stripe_flatten(value, name))
        elif isinstance(value, (list, tuple)):
            for i, item in enumerate(value):
                if isinstance(item, dict):
                    out.extend(_stripe_flatten(item, f"{name}[{i}]"))
                else:
                    out.append((f"{name}[{i}]", str(item)))
        elif isinstance(value, bool):
            out.append((name, "true" if value else "false"))
        elif value is not None:
            out.append((name, str(value)))
    return out


def stripe_api(path: str, params: dict[str, Any]) -> dict[str, Any]:
    """POST form-encoded all'API Stripe. Solleva RuntimeError pulito."""
    if not STRIPE_SECRET_KEY:
        raise RuntimeError("billing_not_active")
    body = urlencode(_stripe_flatten(params)).encode()
    req = urllib.request.Request(
        STRIPE_API_BASE + path, data=body, method="POST",
        headers={"Authorization": "Bearer " + STRIPE_SECRET_KEY,
                 "Content-Type": "application/x-www-form-urlencoded",
                 "Stripe-Version": "2024-06-20"})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        # Mai loggare chiave o payload: solo codice errore Stripe.
        try:
            err = json.loads(exc.read().decode("utf-8")).get("error", {})
            code = str(err.get("code") or err.get("type") or exc.code)
        except Exception:
            code = str(exc.code)
        raise RuntimeError("stripe_error:" + code) from None
    except Exception:
        raise RuntimeError("stripe_unreachable") from None


def public_origin(host: str) -> str:
    if PUBLIC_BASE_URL.startswith(("https://", "http://")):
        return PUBLIC_BASE_URL
    host = (host or "localhost").strip()
    if not re.fullmatch(r"[A-Za-z0-9.-]+(?::\d+)?", host):
        host = "localhost"
    scheme = "http" if host.startswith(("localhost", "127.0.0.1")) else "https"
    return f"{scheme}://{host}"


def stripe_checkout_params(identity: str, acct: dict[str, Any], plan: str,
                           origin: str) -> dict[str, Any]:
    """Parametri Checkout: abbonamento mensile, metadata account."""
    key = _anon_key(identity)
    price_id = STRIPE_PRICE_CREATOR if plan == "creator" else STRIPE_PRICE_PRO
    if price_id:
        line_item: dict[str, Any] = {"price": price_id, "quantity": 1}
    else:
        line_item = {"quantity": 1, "price_data": {
            "currency": "eur", "unit_amount": STRIPE_PLAN_AMOUNTS[plan],
            "recurring": {"interval": "month"},
            "product_data": {"name": "ClipForge " + PLANS[plan]["name"]}}}
    meta = {"account_key": key, "plan": plan}
    params: dict[str, Any] = {
        "mode": "subscription", "locale": "it",
        "line_items": [line_item],
        "client_reference_id": key, "metadata": meta,
        "subscription_data": {"metadata": meta},
        "success_url": origin + "/?billing=success#piani",
        "cancel_url": origin + "/?billing=cancel#piani",
    }
    if acct.get("stripe_customer_id"):
        params["customer"] = acct["stripe_customer_id"]
    elif acct.get("email"):
        params["customer_email"] = acct["email"]
    return params


def stripe_portal_params(acct: dict[str, Any], origin: str) -> dict[str, Any]:
    return {"customer": acct.get("stripe_customer_id", ""),
            "return_url": origin + "/#piani", "locale": "it"}


def verify_stripe_signature(payload: bytes, header: str,
                            secret: str | None = None,
                            tolerance: int = 300) -> bool:
    secret = STRIPE_WEBHOOK_SECRET if secret is None else secret
    if not secret or not header:
        return False
    parts: dict[str, list[str]] = {}
    for piece in header.split(","):
        if "=" in piece:
            k, v = piece.split("=", 1)
            parts.setdefault(k.strip(), []).append(v.strip())
    try:
        ts = int(parts["t"][0])
    except Exception:
        return False
    if abs(int(time.time()) - ts) > tolerance:
        return False
    signed = str(ts).encode() + b"." + payload
    expected = hmac.new(secret.encode(), signed, hashlib.sha256).hexdigest()
    return any(secrets.compare_digest(expected, sig)
               for sig in parts.get("v1", []))


def _stripe_plan_from(obj: dict[str, Any]) -> str:
    meta = obj.get("metadata") if isinstance(obj.get("metadata"), dict) else {}
    if meta.get("plan") in {"creator", "pro"}:
        return str(meta["plan"])
    items = ((obj.get("items") or {}).get("data") or []) \
        if isinstance(obj.get("items"), dict) else []
    lines = ((obj.get("lines") or {}).get("data") or []) \
        if isinstance(obj.get("lines"), dict) else []
    for item in list(items) + list(lines):
        if not isinstance(item, dict):
            continue
        price = item.get("price") if isinstance(item.get("price"), dict) else {}
        if price.get("id") and price["id"] == STRIPE_PRICE_CREATOR:
            return "creator"
        if price.get("id") and price["id"] == STRIPE_PRICE_PRO:
            return "pro"
        amount = price.get("unit_amount") or item.get("amount")
        for plan, cents in STRIPE_PLAN_AMOUNTS.items():
            if amount == cents:
                return plan
        nickname = str(price.get("nickname") or "").lower()
        if "creator" in nickname:
            return "creator"
        if nickname.strip() == "pro" or "clipforge pro" in nickname:
            return "pro"
    return ""


def _find_stripe_account(data: dict[str, Any], obj: dict[str, Any]) -> str:
    meta = obj.get("metadata") if isinstance(obj.get("metadata"), dict) else {}
    for candidate in (meta.get("account_key"), obj.get("client_reference_id")):
        if candidate and isinstance(data.get(str(candidate)), dict):
            return str(candidate)
    customer = obj.get("customer")
    subscription = obj.get("subscription") or (
        obj.get("id") if obj.get("object") == "subscription" else None)
    for key, acct in data.items():
        if not isinstance(acct, dict) or key.startswith("_"):
            continue
        if customer and acct.get("stripe_customer_id") == customer:
            return key
        if subscription and acct.get("stripe_subscription_id") == subscription:
            return key
    return ""


def handle_stripe_event(event: dict[str, Any]) -> dict[str, Any]:
    """Processa un webhook gia' verificato. Idempotente per event id."""
    event_id = str(event.get("id") or "")
    kind = str(event.get("type") or "")
    obj = ((event.get("data") or {}).get("object") or {})
    if not isinstance(obj, dict):
        obj = {}
    notices: list[tuple[str, dict[str, Any], str, str]] = []
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        processed = data.setdefault("_stripe_events", [])
        if event_id and event_id in processed:
            return {"ok": True, "duplicate": True, "type": kind}
        key = _find_stripe_account(data, obj)
        acct = data.get(key) if key else None
        if isinstance(acct, dict):
            _normalize_account(acct)
            plan = _stripe_plan_from(obj) or acct.get("stripe_plan") or ""
            customer = obj.get("customer")
            if customer:
                acct["stripe_customer_id"] = str(customer)
            if kind == "checkout.session.completed":
                if obj.get("subscription"):
                    acct["stripe_subscription_id"] = str(obj["subscription"])
                if plan:
                    acct["stripe_plan"] = plan
                # Attiva solo se Stripe dice pagato/completo.
                if plan and (obj.get("payment_status") == "paid"
                             or obj.get("status") == "complete"):
                    acct["plan"] = plan
                    acct["stripe_status"] = acct.get("stripe_status") or "active"
            elif kind in {"customer.subscription.created",
                          "customer.subscription.updated",
                          "customer.subscription.deleted"}:
                acct["stripe_subscription_id"] = str(obj.get("id") or
                                                     acct.get("stripe_subscription_id") or "")
                status = str(obj.get("status") or "")
                if kind.endswith("deleted"):
                    status = "canceled"
                acct["stripe_status"] = status
                if plan:
                    acct["stripe_plan"] = plan
                if obj.get("current_period_end"):
                    acct["stripe_current_period_end"] = int(obj["current_period_end"])
                cancel_flag = bool(obj.get("cancel_at_period_end"))
                was_cancel = bool(acct.get("stripe_cancel_at_period_end"))
                acct["stripe_cancel_at_period_end"] = cancel_flag
                if status in STRIPE_ACTIVE_STATUSES and plan:
                    acct["plan"] = plan
                elif status in {"canceled", "unpaid", "incomplete_expired"}:
                    acct["plan"] = "free"
                    acct["stripe_cancel_at_period_end"] = False
                # Avviso cancellazione una volta sola per periodo.
                cancel_marker = (acct.get("stripe_subscription_id", "") + ":" +
                                 str(acct.get("stripe_current_period_end") or ""))
                if (cancel_flag and not was_cancel) or kind.endswith("deleted"):
                    if acct.get("stripe_cancel_notified") != cancel_marker:
                        acct["stripe_cancel_notified"] = cancel_marker
                        notices.append(("cancellation", dict(acct),
                                        acct.get("stripe_plan") or plan,
                                        "a fine periodo" if cancel_flag
                                        else "abbonamento chiuso"))
            elif kind == "invoice.paid":
                if obj.get("subscription"):
                    acct["stripe_subscription_id"] = str(obj["subscription"])
                if plan:
                    acct["stripe_plan"] = plan
                    acct["plan"] = plan
                acct["stripe_status"] = "active"
                invoice_id = str(obj.get("id") or "")
                paid_ids = acct.setdefault("stripe_paid_invoice_ids", [])
                amount = int(obj.get("amount_paid") or 0)
                # Crediti mensili rinnovati una volta sola per fattura:
                # webhook ripetuti o doppioni non regalano crediti.
                if invoice_id and invoice_id not in paid_ids:
                    paid_ids.append(invoice_id)
                    acct["stripe_paid_invoice_ids"] = paid_ids[-24:]
                    acct["period"] = _period()
                    acct["used"] = 0
                    acct["clips_used"] = 0
                    if amount > 0:
                        notices.append(("payment", dict(acct),
                                        acct.get("stripe_plan") or plan,
                                        f"€{amount / 100:.2f}".replace(".", ",")))
                period_end = None
                lines = ((obj.get("lines") or {}).get("data") or []) \
                    if isinstance(obj.get("lines"), dict) else []
                for line in lines:
                    if isinstance(line, dict) and isinstance(line.get("period"), dict):
                        period_end = line["period"].get("end") or period_end
                if period_end:
                    acct["stripe_current_period_end"] = int(period_end)
            elif kind == "invoice.payment_failed":
                if obj.get("subscription"):
                    acct["stripe_subscription_id"] = str(obj["subscription"])
                # Grazia: piano mantenuto mentre Stripe riprova.
                acct["stripe_status"] = "past_due"
                notices.append(("payment_failed", dict(acct),
                                acct.get("stripe_plan") or plan,
                                "Stripe riprova in automatico"))
        if event_id:
            processed.append(event_id)
            data["_stripe_events"] = processed[-1000:]
        _save_accounts(data)
    for notice_kind, snap, plan, detail in notices:
        if notice_kind == "payment":
            record_payment_event(snap.get("name", ""), snap.get("email", ""),
                                 plan, detail)
        elif notice_kind == "cancellation":
            record_cancellation_event(snap.get("name", ""),
                                      snap.get("email", ""), plan, detail)
        else:
            record_event("payment_failed", snap.get("name", ""),
                         snap.get("email", ""), plan, detail)
    return {"ok": True, "duplicate": False, "type": kind,
            "account_found": bool(key)}


def alert_counts() -> dict[str, Any]:
    """Solo numeri anonimi per /health: mai nomi o email qui fuori."""
    with EVENTS_LOCK:
        counters = dict(_load_events()["counters"])
    total_users = 0
    try:
        total_users = sum(1 for a in _load_accounts().values()
                          if isinstance(a, dict) and a.get("google_sub"))
    except Exception:
        pass
    return {"mode": ALERT_MODE,
            "total_logins": int(counters.get("total_logins", 0) or 0),
            "total_new_users": int(counters.get("total_new_users", 0) or 0),
            "total_users": total_users,
            "total_payments": int(counters.get("total_payments", 0) or 0),
            "total_cancellations": int(counters.get("total_cancellations", 0) or 0),
            "last_event_id": int(counters.get("last_event_id", 0) or 0),
            "last_login_event_id": int(counters.get("last_login_event_id", 0) or 0),
            "last_payment_event_id": int(counters.get("last_payment_event_id", 0) or 0)}


def events_for_owner(limit: int = 50, offset: int = 0) -> list[dict[str, Any]]:
    with EVENTS_LOCK:
        events = list(reversed(_load_events()["events"]))
    limit = max(1, min(limit, EVENTS_KEEP))
    offset = max(0, offset)
    return events[offset:offset + limit]


def events_total() -> int:
    with EVENTS_LOCK:
        return len(_load_events()["events"])



# --- V43 pannello proprietario: presenza, utenti, eliminazione ---
# "Collegati ora": il login Google aggiunge il nome, il logout
# esplicito lo rimuove subito; se la pagina viene chiusa, il nome
# sparisce dopo PRESENCE_TIMEOUT senza segnali (il sito manda un
# segnale leggero ogni 30 secondi tramite /api/account).
PRESENCE_TIMEOUT = 150  # secondi
PRESENCE_LOCK = threading.Lock()


def _presence_path() -> Path:
    return DATA_DIR / "presence.json"


def _load_presence() -> dict[str, Any]:
    try:
        data = json.loads(_presence_path().read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def _save_presence(data: dict[str, Any]) -> None:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        tmp = DATA_DIR / f"presence.json.{uuid.uuid4().hex}.tmp"
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, _presence_path())
    except OSError:
        pass


def presence_login(identity: str, name: str, email: str, plan: str) -> None:
    with PRESENCE_LOCK:
        data = _load_presence()
        now = time.time()
        data[_anon_key(identity)] = {
            "name": str(name or "")[:120], "email": str(email or "")[:254],
            "plan": str(plan or "free")[:20], "login_at": now,
            "last_seen": now}
        _save_presence(data)


def presence_touch(identity: str) -> None:
    """Segnale leggero: tiene vivo il nome in Collegati ora."""
    with PRESENCE_LOCK:
        data = _load_presence()
        rec = data.get(_anon_key(identity))
        now = time.time()
        if isinstance(rec, dict):
            rec["last_seen"] = now
            _save_presence(data)
            return
    # Sessione valida ma presenza scaduta/assente: rientra in lista
    # con i dati dell'account (es. pagina riaperta senza nuovo login).
    acct = get_account(identity)
    if acct.get("google_sub"):
        presence_login(identity, acct.get("name", ""), acct.get("email", ""),
                       acct.get("plan", "free"))


def presence_logout(identity: str) -> None:
    with PRESENCE_LOCK:
        data = _load_presence()
        if data.pop(_anon_key(identity), None) is not None:
            _save_presence(data)


def presence_online() -> list[dict[str, Any]]:
    now = time.time()
    with PRESENCE_LOCK:
        data = _load_presence()
        alive = {k: v for k, v in data.items()
                 if isinstance(v, dict)
                 and now - float(v.get("last_seen", 0) or 0) <= PRESENCE_TIMEOUT}
        if len(alive) != len(data):
            _save_presence(alive)
    out = []
    for rec in alive.values():
        plan = rec.get("plan") if rec.get("plan") in PLANS else "free"
        out.append({"name": rec.get("name", ""), "email": rec.get("email", ""),
                    "plan": plan, "plan_name": PLANS[plan]["name"],
                    "login_at": rec.get("login_at"),
                    "last_seen": rec.get("last_seen")})
    return sorted(out, key=lambda u: u.get("login_at") or 0, reverse=True)


def registered_users(query: str = "", limit: int = 20,
                     offset: int = 0) -> tuple[list[dict[str, Any]], int]:
    q = query.strip().lower()
    users = []
    for acct in _load_accounts().values():
        if not isinstance(acct, dict) or not acct.get("google_sub"):
            continue
        name = str(acct.get("name", ""))
        email = str(acct.get("email", ""))
        if q and q not in name.lower() and q not in email.lower():
            continue
        plan = acct.get("plan") if acct.get("plan") in PLANS else "free"
        users.append({"name": name, "email": email, "plan": plan,
                      "plan_name": PLANS[plan]["name"],
                      "created_at": acct.get("created_at"),
                      "last_login_at": acct.get("last_login_at")})
    users.sort(key=lambda u: u.get("last_login_at") or u.get("created_at") or 0,
               reverse=True)
    total = len(users)
    limit = max(1, min(limit, 100))
    offset = max(0, offset)
    return users[offset:offset + limit], total


def owner_summary() -> dict[str, Any]:
    now = time.time()
    day_start = now - (now % 86400)
    new_today = new_week = total = 0
    for acct in _load_accounts().values():
        if not isinstance(acct, dict) or not acct.get("google_sub"):
            continue
        total += 1
        created = float(acct.get("created_at", 0) or 0)
        if created >= day_start:
            new_today += 1
        if created >= now - 7 * 86400:
            new_week += 1
    counts = alert_counts()
    return {"online_now": len(presence_online()), "total_users": total,
            "new_today": new_today, "new_week": new_week,
            "total_logins": counts["total_logins"]}


def delete_google_account(identity: str) -> bool:
    """Elimina account, progetti/clip, canale e dati personali.

    Gli eventi associati all'email vengono rimossi: il nome sparisce
    anche dallo storico. I conteggi anonimi restano numeri."""
    key = _anon_key(identity)
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        acct = data.get(key)
        if not isinstance(acct, dict) or not acct.get("google_sub"):
            return False
        email = str(acct.get("email", "")).lower()
        data.pop(key, None)
        if email:
            wait = data.get("_waitlist")
            if isinstance(wait, list):
                h = hashlib.sha256(email.encode()).hexdigest()
                data["_waitlist"] = [w for w in wait
                                     if not (isinstance(w, dict)
                                             and w.get("email_hash") == h)]
        _save_accounts(data)
    presence_logout(identity)
    try:
        yt_disconnect(identity)
    except Exception:
        pass
    with JOBS_LOCK:
        mine = [j.id for j in JOBS.values() if j.identity == identity]
        for jid in mine:
            JOBS.pop(jid, None)
    for jid in mine:
        shutil.rmtree(DATA_DIR / "jobs" / jid, ignore_errors=True)
    try:
        for job_json in (DATA_DIR / "jobs").glob("*/job.json"):
            try:
                jd = json.loads(job_json.read_text(encoding="utf-8"))
            except Exception:
                continue
            if isinstance(jd, dict) and jd.get("identity") == identity:
                shutil.rmtree(job_json.parent, ignore_errors=True)
    except OSError:
        pass
    if email:
        with EVENTS_LOCK:
            edata = _load_events()
            edata["events"] = [e for e in edata["events"]
                               if str(e.get("email", "")).lower() != email]
            _save_events(edata)
    return True


SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+$")
# V11 fix sicurezza: dalla cartella job si servono SOLO clip e poster.
# Prima qualsiasi nome sicuro era servito, inclusi cookies.txt (cookie
# YouTube del proprietario copiati nel workdir), job.json e source.*:
# chi creava un job conosceva l'id e poteva scaricarli.
CLIP_FILE_RE = re.compile(r"^clip-\d+-score-\d+\.mp4$|^clip-\d+-poster\.jpg$")




# V42 legale: pagine Termini e Privacy servite dal sito (/termini,
# /privacy). I dati del titolare arrivano da env lato server e vanno
# completati prima del lancio pubblico pagante (vedi nota V42):
# LEGAL_OWNER_NAME, LEGAL_OWNER_EMAIL, LEGAL_OWNER_VAT. Nessun dato
# fiscale inventato nel codice, nessuna email personale di default.
LEGAL_OWNER_NAME = os.getenv("LEGAL_OWNER_NAME", "ClipForge").strip() or "ClipForge"
LEGAL_OWNER_EMAIL = os.getenv("LEGAL_OWNER_EMAIL", "").strip()
LEGAL_OWNER_VAT = os.getenv("LEGAL_OWNER_VAT", "").strip()
LEGAL_UPDATED = "14 dicembre 2026"


def _legal_esc(text: str) -> str:
    return (text.replace("&", "&amp;").replace("<", "&lt;")
            .replace(">", "&gt;").replace('"', "&quot;"))


def _legal_contact_line() -> str:
    bits = [f"Titolare del servizio: <b>{_legal_esc(LEGAL_OWNER_NAME)}</b>."]
    if LEGAL_OWNER_VAT:
        bits.append(f"Partita IVA / codice fiscale: {_legal_esc(LEGAL_OWNER_VAT)}.")
    if LEGAL_OWNER_EMAIL:
        e = _legal_esc(LEGAL_OWNER_EMAIL)
        bits.append(f'Contatti e segnalazioni: <a href="mailto:{e}">{e}</a>.')
    return " ".join(bits)


def _legal_email_ref() -> str:
    if LEGAL_OWNER_EMAIL:
        e = _legal_esc(LEGAL_OWNER_EMAIL)
        return f'<a href="mailto:{e}">{e}</a>'
    return "l'email di contatto indicata in questa pagina"


def legal_page(kind: str) -> str:
    email = _legal_email_ref()
    if kind == "termini":
        title = "Termini di servizio"
        body = f"""
<h2>Chi fornisce il servizio</h2>
<p>{_legal_contact_line()}</p>
<h2>Cos'è ClipForge</h2>
<p>ClipForge è uno strumento online: carichi un file video che possiedi già,
il sito individua i momenti forti e crea clip verticali con sottotitoli
parola per parola. ClipForge non scarica video da YouTube o da altre
piattaforme e non concede alcun diritto sui contenuti di terzi.</p>
<h2>Account</h2>
<p>Per creare clip serve l'accesso con Google. Crediti, piano, progetti e
canale YouTube collegato sono legati al tuo account. Sei responsabile della
sicurezza del tuo account Google e di ciò che viene fatto con esso. Se sei
minorenne, usa il servizio solo con il consenso di un genitore o tutore;
gli abbonamenti a pagamento devono essere acquistati da un maggiorenne.</p>
<h2>Video caricati e diritti: responsabilità tua</h2>
<p>ClipForge è uno strumento. Caricando un video dichiari di avere il
diritto di caricarlo e modificarlo, oppure il permesso di chi detiene i
diritti, oppure un altro uso consentito dalla legge. Taglio, layout e
sottotitoli non rendono automaticamente lecita la pubblicazione di materiale
altrui. Sei tu responsabile delle clip che pubblichi, anche quando usi la
pubblicazione automatica su YouTube, e devi rispettare le regole di YouTube
e delle altre piattaforme. Se riceviamo una segnalazione credibile di
violazione dei diritti, possiamo rimuovere il progetto interessato e, in
caso di violazioni ripetute, sospendere o chiudere l'account. Per le
segnalazioni scrivi a {email}.</p>
<h2>Piani, crediti e limiti</h2>
<ul>
<li>1 credito = 1 minuto di video caricato.</li>
<li><b>Free</b> €0: 60 crediti al mese, massimo 8 clip per video e
10 clip al mese, qualità 1080p.</li>
<li><b>Creator</b> €12 al mese: 300 crediti, massimo 30 clip per video e
45 clip al mese.</li>
<li><b>Pro</b> €24 al mese: 900 crediti, massimo 40 clip per video e
120 clip al mese, 4K quando il video sorgente lo consente, pubblicazione
automatica su YouTube.</li>
</ul>
<p>I numeri di clip sono <b>massimi, non garantiti</b>: le clip effettive
dipendono dai momenti forti presenti nel video. Crediti e tetti si rinnovano
a ogni periodo di abbonamento e non si accumulano, salvo diversa indicazione
nella pagina dei piani al momento dell'acquisto. I progetti salvati restano
disponibili 7 giorni nel piano Free, 30 giorni in Creator e 90 giorni in
Pro; scaduto il periodo vengono eliminati.</p>
<h2>Pagamenti, rinnovo e cancellazione</h2>
<p>Gli abbonamenti a pagamento si rinnovano automaticamente ogni mese fino
a cancellazione. Puoi cancellare in qualsiasi momento: la cancellazione
ferma i rinnovi futuri e il piano resta attivo fino alla fine del periodo
già pagato. Il prezzo mostrato prima del pagamento è quello applicato;
eventuali variazioni valgono solo per i periodi successivi e vengono
comunicate prima del rinnovo.</p>
<h2>Rimborsi</h2>
<p>Se un pagamento è stato addebitato per errore, è duplicato, oppure il
servizio non ha funzionato per un problema tecnico nostro e i crediti non
sono stati utilizzabili, puoi chiedere il rimborso scrivendo a {email}
entro 14 giorni dall'addebito. I crediti già consumati per clip create
correttamente non sono rimborsabili. Restano salvi i diritti del
consumatore previsti dalla legge, incluso il diritto di recesso dove
applicabile: al momento dell'acquisto può esserti chiesto il consenso
espresso all'erogazione immediata del servizio digitale, con le conseguenze
previste dalla legge sul recesso per la parte già erogata.</p>
<h2>Usi vietati</h2>
<p>È vietato caricare contenuti illegali, aggirare misure tecniche di
protezione, creare account multipli per ottenere crediti gratuiti extra,
rivendere l'accesso al servizio o interferire con il funzionamento del
sito.</p>
<h2>Disponibilità e responsabilità</h2>
<p>Facciamo il possibile per mantenere il servizio attivo e correggere gli
errori, ma non garantiamo che ogni video produca clip, che la trascrizione
sia priva di errori o che il servizio sia sempre disponibile senza
interruzioni. Nei limiti consentiti dalla legge, la nostra responsabilità
per danni legati al servizio non supera quanto hai pagato negli ultimi
12 mesi. Nulla in questi termini limita i diritti inderogabili del
consumatore né la responsabilità per dolo o colpa grave.</p>
<h2>Modifiche e legge applicabile</h2>
<p>Possiamo aggiornare questi termini per esigenze tecniche, legali o di
prodotto; le modifiche rilevanti vengono comunicate sul sito o via email
prima di entrare in vigore per gli abbonamenti in corso. Si applica la
legge italiana. Per i consumatori resta competente il foro previsto dalla
legge a loro tutela.</p>
"""
    else:
        title = "Privacy"
        body = f"""
<h2>Chi tratta i dati</h2>
<p>{_legal_contact_line()}</p>
<h2>Dati che raccogliamo</h2>
<ul>
<li><b>Account Google:</b> nome, email e identificativo account, per
accesso, crediti, piano e progetti.</li>
<li><b>Canale YouTube</b> (solo se lo colleghi): dati necessari a
programmare e pubblicare le clip che scegli tu.</li>
<li><b>Progetti:</b> video caricati, clip create, titoli e impostazioni di
pubblicazione, per erogare il servizio.</li>
<li><b>Eventi di accesso:</b> registriamo gli accessi con Google (nome,
email, piano, ora) per sicurezza e per avvisare il proprietario del sito
dei nuovi utenti. Non li usiamo per pubblicità.</li>
<li><b>Dati tecnici essenziali:</b> registri di sicurezza e prevenzione
abusi, in particolare contro account gratuiti multipli.</li>
<li><b>Pagamenti</b> (quando attivi): gestiti da Stripe; ClipForge non
conserva i numeri completi delle carte.</li>
</ul>
<h2>Perché li usiamo</h2>
<p>Per erogare il servizio e gestire l'abbonamento, prevenire abusi e
frodi, e adempiere agli obblighi fiscali e contabili. Non vendiamo i dati
personali e non li usiamo per pubblicità di terzi.</p>
<h2>Cookie</h2>
<p>Usiamo solo cookie tecnici di sessione, necessari per tenerti collegato
al tuo account. Nessun cookie di tracciamento pubblicitario e nessun
profilamento: per questo non c'è un banner cookie invasivo.</p>
<h2>Quanto li conserviamo</h2>
<p>Progetti e clip: 7 giorni nel piano Free, 30 giorni in Creator,
90 giorni in Pro, poi eliminazione. Dati account: finché l'account è
attivo. Documenti fiscali: per il periodo richiesto dalla legge.</p>
<h2>I tuoi diritti</h2>
<p>Puoi chiedere accesso, rettifica, cancellazione, limitazione e
portabilità dei tuoi dati, e opporti ai trattamenti basati sul legittimo
interesse, scrivendo a {email}. Puoi anche rivolgerti all'autorità di
controllo competente (in Italia, il Garante per la protezione dei dati
personali).</p>
<h2>Fornitori tecnici</h2>
<p>Per erogare il servizio usiamo fornitori tecnici: hosting del sito,
Google per accesso e YouTube, e Stripe per i pagamenti quando attivi.
Trattano i dati solo per le finalità indicate in questa pagina.</p>
"""
    return f"""<!doctype html>
<html lang="it"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} — ClipForge</title>
<style>
*{{box-sizing:border-box}}
body{{margin:0;background:#faf6ee;color:#211c14;
font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
line-height:1.65}}
.wrap{{max-width:760px;margin:auto;padding:28px 20px 60px}}
.logo{{font-size:24px;font-weight:900;letter-spacing:-.5px}}
.logo span{{color:#8a6d2f}}
.logo a{{color:inherit;text-decoration:none}}
h1{{font-size:34px;letter-spacing:-1px;margin:26px 0 4px}}
.upd{{color:#6f6450;font-size:14px;margin:0 0 24px}}
h2{{font-size:20px;margin:30px 0 8px;letter-spacing:-.3px}}
p,li{{font-size:16.5px}}
ul{{padding-left:22px}}
a{{color:#8a6d2f;font-weight:650}}
.foot{{margin-top:44px;padding-top:18px;border-top:1px solid #e3d9c4;
color:#6f6450;font-size:14.5px;display:flex;gap:18px;flex-wrap:wrap}}
</style></head><body><div class="wrap">
<div class="logo"><a href="/">Clip<span>Forge</span></a></div>
<h1>{title}</h1>
<p class="upd">Ultimo aggiornamento: {LEGAL_UPDATED}</p>
{body}
<div class="foot"><a href="/">Torna a ClipForge</a>
<a href="/termini">Termini di servizio</a><a href="/privacy">Privacy</a></div>
</div></body></html>"""


INDEX_HTML = '<!doctype html>\n<html lang="it">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width,initial-scale=1">\n<title>ClipForge — Short pronti. Zero montaggio.</title>\n<meta name="description" content="Carica un video. ClipForge trova i momenti forti e crea Short 9:16 con facecam automatica e sottotitoli parola per parola.">\n<style>\n:root{--bg:#0a0908;--panel:#161310;--panel2:#1d1915;--line:#3a332a;--text:#f7f1e3;--muted:#cbbfa8;--gold:#c9a24b;--gold2:#d8bc7a;--beige:#e8dcc3;--green:#d8c49a;--red:#e6cfa8;--yellow:#e3c878;--radius:22px}\n*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--text);overflow-x:hidden}\nbody:before{content:"";position:fixed;inset:0;background:radial-gradient(900px 500px at 15% -5%,rgba(201,162,75,.35),transparent 60%),radial-gradient(800px 450px at 90% 0%,rgba(232,220,195,.18),transparent 60%),radial-gradient(700px 500px at 50% 110%,rgba(216,188,122,.16),transparent 60%);pointer-events:none;z-index:-1}\na{color:inherit}.wrap{max-width:1180px;margin:auto;padding:0 20px}\nnav{display:flex;align-items:center;justify-content:space-between;padding:20px 0;gap:16px}\n.logo{font-size:26px;font-weight:900;letter-spacing:-.5px}.logo span{color:var(--gold2)}\n.logo small{display:block;font-size:11px;letter-spacing:.22em;color:var(--muted);font-weight:700}\n.navlinks{display:flex;gap:22px;color:var(--muted);font-size:15px}.navlinks a{text-decoration:none}.navlinks a:hover{color:#fffaf0}\n.badge{display:inline-flex;align-items:center;gap:8px;padding:7px 13px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.04);font-size:13px;color:#ece1cc}\n.dot{width:8px;height:8px;border-radius:50%;background:var(--green);box-shadow:0 0 12px var(--green);animation:pulse 1.8s infinite}\n@keyframes pulse{50%{opacity:.45}}\n.hero{text-align:center;padding:54px 0 34px;animation:rise .7s ease both}\n@keyframes rise{from{opacity:0;transform:translateY(18px)}}\n.hero h1{font-size:clamp(38px,6.4vw,72px);line-height:1.02;letter-spacing:-2px;margin:20px auto 16px;max-width:900px}\n.hero h1 em{font-style:normal;color:#e0c98c}\n.hero p{color:var(--muted);font-size:clamp(16px,2.2vw,20px);line-height:1.55;max-width:760px;margin:auto}\n.pills{display:flex;flex-wrap:wrap;gap:9px;justify-content:center;margin-top:24px}\n.pill{padding:8px 14px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.035);font-size:13.5px;color:#eadfc9}\n.studio{background:linear-gradient(180deg,rgba(255,255,255,.055),rgba(255,255,255,.02));border:1px solid var(--line);border-radius:28px;padding:26px;box-shadow:0 30px 80px rgba(0,0,0,.45);backdrop-filter:blur(10px);animation:rise .7s .08s ease both}\n.studio h2{margin:0 0 4px;font-size:26px;letter-spacing:-.5px}.studio .sub{color:var(--muted);margin:0 0 18px;line-height:1.5}\n.server{display:flex;align-items:center;gap:10px;padding:12px 15px;border-radius:14px;border:1px solid var(--line);background:rgba(0,0,0,.25);font-size:14.5px;margin-bottom:18px}\n.server.ok{border-color:rgba(216,196,154,.45);color:#efe3c8}.server.err{border-color:rgba(230,207,168,.5);color:#f3e2c2}\n.tabs{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:16px}\n.tab{padding:14px;border-radius:16px;border:1px solid var(--line);background:rgba(255,255,255,.03);color:var(--muted);font-weight:750;cursor:pointer;font-size:15.5px;transition:.2s}\n.tab.active{background:linear-gradient(135deg,rgba(201,162,75,.35),rgba(232,220,195,.16));color:#fffaf0;border-color:rgba(216,188,122,.65)}\nlabel{display:block;font-weight:700;margin:16px 0 7px;font-size:14.5px}\ninput[type=url],select{width:100%;padding:15px 16px;border-radius:14px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font-size:16px;outline:none;transition:.2s}\ninput[type=url]:focus,select:focus{border-color:var(--gold2);box-shadow:0 0 0 4px rgba(201,162,75,.22)}\n.drop{border:1.5px dashed #4a4033;border-radius:18px;padding:26px;text-align:center;color:var(--muted);cursor:pointer;transition:.2s;background:rgba(255,255,255,.02)}\n.drop:hover,.drop.over{border-color:var(--beige);color:#fffaf0;background:rgba(232,220,195,.06)}\n.drop b{color:#fffaf0;font-size:17px}.drop input{display:none}\n.thumb{display:none;gap:14px;align-items:center;margin-top:14px;padding:12px;border:1px solid var(--line);border-radius:16px;background:rgba(0,0,0,.25)}\n.thumb img{width:128px;aspect-ratio:16/9;object-fit:cover;border-radius:10px;background:#000}\n.thumb .meta{color:var(--muted);font-size:14px;line-height:1.45}.thumb b{color:#fffaf0}\n.grid2{display:grid;grid-template-columns:1fr 1fr;gap:16px}\n.check{display:flex;gap:11px;align-items:flex-start;margin:18px 0;color:#efe6d4;line-height:1.45;font-size:14.5px;cursor:pointer}\n.check input{width:20px;height:20px;flex:none;accent-color:var(--gold);margin-top:1px}\n.cta{width:100%;padding:17px;border:0;border-radius:16px;background:#c9a24b;color:#fffaf0;font-size:18px;font-weight:850;cursor:pointer;box-shadow:0 14px 36px rgba(201,162,75,.38);transition:.2s}\n.cta:hover:not(:disabled){transform:translateY(-1px);box-shadow:0 18px 44px rgba(201,162,75,.5)}\n.cta:disabled{opacity:.55;cursor:wait}\n.progress{display:none;margin-top:22px;padding:18px;border:1px solid var(--line);border-radius:18px;background:rgba(0,0,0,.28)}\n.phases{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-bottom:16px}\n.phase{text-align:center;color:#9a8c74;font-size:12.5px;font-weight:700}\n.phase i{display:flex;align-items:center;justify-content:center;width:38px;height:38px;margin:0 auto 7px;border-radius:50%;border:1.5px solid var(--line);font-style:normal;background:#14110d;transition:.3s}\n.phase.active{color:#fffaf0}.phase.active i{border-color:var(--gold2);box-shadow:0 0 0 5px rgba(201,162,75,.2);animation:pulse 1.4s infinite}\n.phase.done{color:#efe3c8}.phase.done i{border-color:var(--green);background:rgba(216,196,154,.14)}\n.bar{height:12px;background:#2a241c;border-radius:99px;overflow:hidden}\n.bar i{display:block;height:100%;width:0;border-radius:99px;background:#c9a24b;transition:width .6s ease;position:relative}\n.status{margin-top:13px;line-height:1.55;color:#f2ead8;white-space:pre-wrap;word-break:break-word;font-size:15px}\n.status.err{color:#f3e2c2}.status.ok{color:#efe3c8}\n.results-head{display:none;align-items:center;justify-content:space-between;gap:14px;flex-wrap:wrap;margin:38px 0 16px}\n.results-head h2{margin:0;font-size:30px;letter-spacing:-.7px}\n.actions{display:flex;gap:10px;flex-wrap:wrap;align-items:center}\n.actions select{width:auto;padding:11px 13px;font-size:14px}\n.btn{display:inline-block;padding:12px 17px;border-radius:13px;border:1px solid var(--line);background:var(--panel2);color:#fffaf0;text-decoration:none;font-weight:750;cursor:pointer;font-size:14.5px}\n.btn.primary{background:#c9a24b;border:0}\n.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(258px,1fr));gap:18px}\n.clip{background:linear-gradient(180deg,var(--panel2),var(--panel));border:1px solid var(--line);border-radius:20px;padding:13px;animation:rise .5s ease both;transition:.25s}\n.clip:hover{transform:translateY(-3px);border-color:#453b2d}\n.clip video{width:100%;aspect-ratio:9/16;background:#000;border-radius:14px;display:block}\n.skel{aspect-ratio:9/16;border-radius:14px;background:linear-gradient(110deg,#1a1611 40%,#2b251d 50%,#1a1611 60%);background-size:200% 100%;animation:shimmer 1.4s infinite}\n@keyframes shimmer{to{background-position:-200% 0}}\n.score-row{display:flex;justify-content:space-between;align-items:center;margin:13px 0 5px}\n.score{font-weight:900;font-size:19px}.score span{color:var(--yellow)}\n.rank{font-size:12px;font-weight:800;letter-spacing:.08em;color:#0d0b09;background:linear-gradient(90deg,#e3c878,#c9a24b);padding:4px 9px;border-radius:99px}\n.clip h3{margin:6px 0 7px;font-size:16.5px;line-height:1.35}\n.meta{color:var(--muted);font-size:13.5px;line-height:1.55}\n.tags{color:#f0e6cf;font-size:13px;margin-top:7px;line-height:1.5;word-break:break-word}\n.clip .row{display:grid;grid-template-columns:1fr auto;gap:9px;margin-top:13px}\n.dl{display:block;text-align:center;padding:12px;border-radius:12px;background:#c9a24b;color:#fffaf0;text-decoration:none;font-weight:800}\n.copy{padding:12px 14px;border-radius:12px;border:1px solid var(--line);background:transparent;color:#fffaf0;font-weight:700;cursor:pointer}\nsection.block{padding:64px 0 8px}\nsection.block h2{text-align:center;font-size:clamp(28px,4vw,42px);letter-spacing:-1px;margin:0 0 12px}\nsection.block .lead{text-align:center;color:var(--muted);max-width:680px;margin:0 auto 32px;line-height:1.6}\n.cards{display:grid;grid-template-columns:repeat(3,1fr);gap:17px}\n.card{background:var(--panel);border:1px solid var(--line);border-radius:20px;padding:24px}\n.card .ico{font-size:30px;margin-bottom:13px}.card h3{margin:0 0 8px;font-size:18px}.card p{color:var(--muted);line-height:1.6;margin:0;font-size:14.5px}\n.stepnum{font-size:13px;font-weight:900;letter-spacing:.14em;color:var(--beige)}\n.plans{display:grid;grid-template-columns:1fr 1fr;gap:18px;max-width:860px;margin:auto}\n.plan{background:var(--panel);border:1px solid var(--line);border-radius:24px;padding:28px;position:relative}\n.plan.pro{border-color:rgba(216,188,122,.7);background:linear-gradient(180deg,rgba(201,162,75,.16),var(--panel));box-shadow:0 24px 60px rgba(201,162,75,.22)}\n.plan .tag{position:absolute;top:-13px;right:22px;background:linear-gradient(90deg,var(--gold2),var(--beige));color:#fffaf0;font-size:12px;font-weight:900;letter-spacing:.08em;padding:6px 12px;border-radius:99px}\n.plan h3{margin:0;font-size:21px}.price{font-size:42px;font-weight:900;margin:14px 0 4px}.price small{font-size:15px;color:var(--muted);font-weight:600}\n.plan ul{list-style:none;padding:0;margin:20px 0;color:#efe6d4;line-height:2;font-size:14.5px}\n.plan ul li:before{content:"✓ ";color:var(--green);font-weight:900}\n.plan .note{color:var(--muted);font-size:13.5px;line-height:1.55}\n.faq{max-width:820px;margin:auto}\ndetails{border:1px solid var(--line);border-radius:16px;padding:17px 20px;margin-bottom:11px;background:var(--panel)}\nsummary{font-weight:750;cursor:pointer}details p{color:var(--muted);line-height:1.65;margin:11px 0 0;font-size:14.5px}\nfooter{margin-top:72px;border-top:1px solid var(--line);padding:30px 0 44px;color:var(--muted);font-size:13.5px;line-height:1.7}\n.foot{display:flex;justify-content:space-between;gap:20px;flex-wrap:wrap}\n@media(max-width:760px){.navlinks{display:none}.grid2,.cards,.plans{grid-template-columns:1fr}.studio{padding:19px}.hero{padding-top:34px}.phases{grid-template-columns:repeat(4,1fr)}.phase{font-size:11px}.thumb img{width:96px}}\n:focus-visible{outline:3px solid var(--beige);outline-offset:2px}.cta,.btn,.dl,.copy,.tab{min-height:48px}.skip{position:absolute;left:-9999px}.skip:focus{left:12px;top:12px;z-index:9;background:#fffaf0;color:#000;padding:10px 14px;border-radius:10px}\n@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important;scroll-behavior:auto!important}}\n\n.cal{display:none;margin-top:34px;background:linear-gradient(180deg,rgba(255,255,255,.055),rgba(255,255,255,.02));border:1px solid var(--line);border-radius:28px;padding:26px;box-shadow:0 30px 80px rgba(0,0,0,.45)}\n.cal h2{margin:0 0 4px;font-size:28px;letter-spacing:-.6px}.cal .sub{color:var(--muted);line-height:1.55;margin:0 0 18px}\n.cal-controls{display:grid;grid-template-columns:repeat(4,1fr);gap:12px;margin-bottom:14px}\n.cal-controls label{margin:0 0 6px}\n.cal input[type=text],.cal input[type=date],.cal input[type=time]{width:100%;padding:12px 13px;border-radius:12px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font-size:15px;outline:none;color-scheme:dark}\n.cal input:focus{border-color:var(--gold2);box-shadow:0 0 0 4px rgba(201,162,75,.22)}\n.cal-actions{display:flex;gap:10px;flex-wrap:wrap;margin:14px 0 6px}\n.cal-msg{color:var(--muted);font-size:14px;min-height:20px;margin:8px 0}\n.cal-row{display:grid;grid-template-columns:48px 1fr;gap:10px;border:1px solid var(--line);border-radius:14px;padding:10px;margin-top:8px;background:rgba(0,0,0,.25)}\n.cal-row.done{opacity:.62;border-color:rgba(216,196,154,.5)}\n.cal-row img{width:48px;aspect-ratio:9/16;object-fit:cover;border-radius:10px;background:#000}\n.cal-fields{display:grid;grid-template-columns:1fr;gap:6px}.cal-fields label{margin:0 0 3px;font-size:12px}.cal-fields input,.cal-fields textarea{width:100%;padding:8px 10px;border-radius:10px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font:inherit;font-size:14px}.cal-fields textarea{height:52px;resize:vertical}\n.cal-fields .wide{grid-column:1/-1}\n.cal-when{display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin-top:8px}.cal-when input{padding:8px 10px;border-radius:10px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font:inherit;font-size:14px}\n.cal-row .meta{margin-top:8px}\n.cal-check{display:flex;gap:8px;align-items:center;font-weight:700;cursor:pointer;min-height:48px}\n.cal-check input{width:20px;height:20px;accent-color:var(--green)}\n.cal-links{display:flex;gap:8px;flex-wrap:wrap;align-items:center}\n@media(max-width:760px){.cal{padding:14px}.cal-row{grid-template-columns:40px 1fr}.cal-row img{width:40px}}\n\n.credits{display:flex;gap:12px;flex-wrap:wrap;align-items:center;justify-content:space-between;border:1px solid var(--line);border-radius:16px;padding:13px 15px;background:rgba(201,162,75,.10);margin-bottom:16px;font-size:14.5px}\n.credits b{font-size:17px}.credits .bar2{flex:1;min-width:140px;height:10px;background:#2a241c;border-radius:99px;overflow:hidden}\n.credits .bar2 i{display:block;height:100%;background:#c9a24b}\n.credits.low{border-color:rgba(250,204,21,.6);background:rgba(250,204,21,.08)}\n.estimate{color:var(--muted);font-size:14px;margin-top:10px;line-height:1.55}\n.plans3{display:grid;grid-template-columns:repeat(3,1fr);gap:18px;max-width:1080px;margin:auto}\n.compare{max-width:860px;margin:28px auto 0;overflow-x:auto}\n.compare table{width:100%;border-collapse:collapse;font-size:14.5px}\n.compare th,.compare td{padding:11px 13px;border-bottom:1px solid var(--line);text-align:left}\n.compare th{color:#fffaf0}.compare td{color:#efe6d4}\n.wait{display:flex;gap:10px;flex-wrap:wrap;justify-content:center;margin-top:18px}\n.wait input{flex:1;min-width:230px;max-width:380px;padding:14px 15px;border-radius:13px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font-size:15px}\n.ownerbox{margin-top:16px;color:var(--muted);font-size:13.5px}\n.ownerbox input{padding:10px 12px;border-radius:10px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;margin-right:8px}\n.modal{display:none;position:fixed;inset:0;background:rgba(0,0,0,.72);z-index:50;align-items:center;justify-content:center;padding:18px}\n.modal.open{display:flex}.modal .box{max-width:520px;background:var(--panel);border:1px solid rgba(216,188,122,.65);border-radius:24px;padding:28px;box-shadow:0 30px 80px rgba(0,0,0,.6)}\n.modal h3{margin:0 0 10px;font-size:25px}.modal p{color:var(--muted);line-height:1.65}\n@media(max-width:900px){.plans3{grid-template-columns:1fr}}\n\n/* ===== V22 AURA ===== */\n:root{--bg:#060505;--gold:#d9b45f;--gold2:#f3e2b8;--gold:#c9a24b;--gold2:#d8bc7a;--beige:#e8dcc3;--line:rgba(216,188,122,.22)}\nbody{background:radial-gradient(1100px 600px at 50% -10%,#20180e 0%,var(--bg) 60%)}\nbody:before{background:radial-gradient(800px 420px at 12% -5%,rgba(201,162,75,.4),transparent 60%),radial-gradient(700px 400px at 92% 2%,rgba(232,220,195,.16),transparent 60%),radial-gradient(900px 500px at 50% 115%,rgba(217,180,95,.10),transparent 60%)}\n#auracanvas{position:fixed;inset:0;z-index:-1;opacity:.85;pointer-events:none}\n.logo{letter-spacing:-1px;text-transform:uppercase}\n.logo span{background:linear-gradient(92deg,var(--gold2),var(--gold) 35%,var(--gold2) 70%,var(--beige));-webkit-background-clip:text;background-clip:text}\n.logo small{color:var(--gold);letter-spacing:.34em}\n.navlinks a{position:relative;padding:4px 0}\n.navlinks a:after{content:"";position:absolute;left:0;bottom:0;height:2px;width:0;background:linear-gradient(90deg,var(--gold),var(--beige));transition:width .3s}\n.navlinks a:hover:after{width:100%}\n.badge{border-color:rgba(217,180,95,.4);background:rgba(217,180,95,.06);letter-spacing:.08em;text-transform:uppercase;font-size:11.5px;font-weight:800}\n.hero{padding:72px 0 40px;position:relative}\n.hero h1{font-size:clamp(44px,7.4vw,88px);letter-spacing:-3px;text-transform:uppercase;font-weight:950}\n.hero h1 em{background:linear-gradient(92deg,var(--gold2),var(--gold) 30%,var(--gold2) 68%,var(--beige));-webkit-background-clip:text;background-clip:text;filter:drop-shadow(0 0 26px rgba(216,188,122,.45))}\n.hero p{font-size:clamp(16px,2vw,19px);color:#d8cbb2;max-width:640px}\n.pill{border-color:rgba(217,180,95,.28);background:rgba(10,8,24,.6);font-weight:700;letter-spacing:.02em;transition:.25s}\n.pill:hover{transform:translateY(-2px);border-color:var(--gold);box-shadow:0 8px 24px rgba(217,180,95,.18)}\n.studio{animation:none;border:1px solid rgba(216,188,122,.35);background:linear-gradient(180deg,rgba(26,16,52,.72),rgba(8,6,20,.82));box-shadow:0 40px 100px rgba(0,0,0,.6),0 0 0 1px rgba(217,180,95,.08),0 0 70px rgba(201,162,75,.22);position:relative;overflow:hidden}\n.studio:before{content:"";position:absolute;top:0;left:-40%;width:40%;height:2px;background:linear-gradient(90deg,transparent,var(--gold),var(--beige),transparent);animation:scan 4.5s linear infinite}\n@keyframes scan{to{left:110%}}\n.studio h2{text-transform:uppercase;letter-spacing:-.5px;font-size:30px}\n.drop{border:1.5px dashed rgba(216,188,122,.5);background:radial-gradient(420px 180px at 50% 0%,rgba(201,162,75,.18),rgba(255,255,255,.015));padding:38px 20px}\n.drop:hover,.drop.over{border-color:var(--gold);box-shadow:0 0 34px rgba(217,180,95,.16) inset,0 0 24px rgba(201,162,75,.25)}\n.drop b{font-size:20px;text-transform:uppercase;letter-spacing:.02em}\nselect,input[type=url],input[type=email],input[type=password],input[type=text],input[type=date],input[type=time]{background:#0d0b09!important;border-color:rgba(216,188,122,.3)!important}\nselect:focus,input:focus{border-color:var(--gold)!important;box-shadow:0 0 0 4px rgba(217,180,95,.16)!important;outline:none}\n.cta{background:linear-gradient(92deg,#a8843a,var(--gold) 28%,var(--gold) 68%,#b08d3e);background-size:180% 100%;text-transform:uppercase;letter-spacing:.06em;font-weight:950;box-shadow:0 16px 44px rgba(201,162,75,.45),0 6px 22px rgba(217,180,95,.25);transition:.35s}\n.cta:hover:not(:disabled){background-position:90% 0;transform:translateY(-2px) scale(1.005);box-shadow:0 22px 54px rgba(201,162,75,.55),0 8px 28px rgba(217,180,95,.35)}\n.cta:active:not(:disabled){transform:scale(.99)}\n.progress{border-color:rgba(232,220,195,.3);background:radial-gradient(500px 220px at 50% 0%,rgba(232,220,195,.08),rgba(0,0,0,.35));position:relative;overflow:hidden}\n.hud{display:flex;align-items:center;gap:18px;margin-bottom:16px}\n.hudring{width:92px;height:92px;flex:none;position:relative}\n.hudring svg{width:100%;height:100%;transform:rotate(-90deg)}\n.hudring .track{fill:none;stroke:rgba(216,188,122,.18);stroke-width:5}\n.hudring .arc{fill:none;stroke:url(#hudgrad);stroke-width:5;stroke-linecap:round;stroke-dasharray:251;stroke-dashoffset:251;transition:stroke-dashoffset .6s ease;filter:drop-shadow(0 0 6px rgba(232,220,195,.8))}\n.hudring .spin{position:absolute;inset:8px;border-radius:50%;border:1.5px dashed rgba(217,180,95,.5);animation:hudspin 9s linear infinite}\n.hudring .spin2{position:absolute;inset:16px;border-radius:50%;border:1px solid rgba(232,220,195,.35);border-top-color:var(--beige);animation:hudspin 3.2s linear infinite reverse}\n@keyframes hudspin{to{transform:rotate(360deg)}}\n.hudpct{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;font-weight:950;font-size:19px;color:#fffaf0;text-shadow:0 0 14px rgba(232,220,195,.8)}\n.hudtxt{min-width:0}\n.hudphase{font-size:12px;letter-spacing:.3em;text-transform:uppercase;color:var(--gold);font-weight:900}\n.hudmsg{font-size:17px;font-weight:800;margin-top:4px;line-height:1.35}\n.phase i{border-color:rgba(216,188,122,.4)}\n.phase.active i{border-color:var(--beige);box-shadow:0 0 0 5px rgba(232,220,195,.16),0 0 22px rgba(232,220,195,.5)}\n.bar{background:#1d1710;height:14px;border:1px solid rgba(216,188,122,.25)}\n.bar i{background:linear-gradient(90deg,var(--gold),var(--gold2),var(--beige));background-size:200% 100%;animation:barflow 1.6s linear infinite;box-shadow:0 0 18px rgba(216,188,122,.7)}\n@keyframes barflow{to{background-position:200% 0}}\nsection h2,.cal h2{text-transform:uppercase;letter-spacing:-.5px}\n.card,.plan{background:linear-gradient(180deg,rgba(30,20,60,.55),rgba(9,7,22,.85));border:1px solid rgba(216,188,122,.28);transition:transform .3s,box-shadow .3s,border-color .3s;will-change:transform}\n.card:hover,.plan:hover{border-color:rgba(217,180,95,.55);box-shadow:0 24px 54px rgba(0,0,0,.5),0 0 34px rgba(201,162,75,.3)}\n.ico{filter:drop-shadow(0 0 12px rgba(217,180,95,.45))}\n.plan{position:relative;overflow:hidden}\n.plan .price{font-size:52px;font-weight:950;letter-spacing:-2px}\n.plan.pro,.plan.creator{border:1.5px solid var(--gold);background:linear-gradient(180deg,rgba(84,56,4,.5),rgba(32,24,14,.92));box-shadow:0 30px 70px rgba(0,0,0,.55),0 0 54px rgba(217,180,95,.28);transform:scale(1.035)}\n.plan.pro:hover,.plan.creator:hover{transform:scale(1.045) translateY(-4px)}\n.plan .tag{top:16px;right:16px;background:linear-gradient(90deg,var(--gold),#ffdf8e);color:#241a08;font-weight:950;letter-spacing:.14em;text-transform:uppercase;box-shadow:0 6px 20px rgba(217,180,95,.45)}\n.plan ul li{font-weight:650}\n.btn{transition:.25s}\n.btn:hover{transform:translateY(-1px);border-color:var(--gold)}\n.clip{animation:clipin .55s cubic-bezier(.2,.9,.25,1.2) both}\n@keyframes clipin{from{opacity:0;transform:translateY(26px) scale(.97)}}\n.clip:hover{box-shadow:0 26px 60px rgba(0,0,0,.55),0 0 36px rgba(232,220,195,.22)}\n.score{background:linear-gradient(92deg,var(--gold),var(--gold2));-webkit-background-clip:text;background-clip:text;color:transparent;font-weight:950}\n.rank{background:linear-gradient(92deg,#a8843a,var(--gold));color:#241a08;font-weight:950}\n.reveal{opacity:0;transform:translateY(30px);transition:opacity .7s ease,transform .7s cubic-bezier(.2,.8,.25,1)}\n.reveal.in{opacity:1;transform:none}\n.faq details{border:1px solid rgba(216,188,122,.25);background:rgba(14,10,32,.6);transition:border-color .3s}\n.faq details[open]{border-color:rgba(217,180,95,.5)}\n.modal .box{border:1.5px solid var(--gold);background:linear-gradient(180deg,#241c11,#0c0a08);box-shadow:0 40px 100px rgba(0,0,0,.7),0 0 60px rgba(217,180,95,.25)}\n.foot{border-top:1px solid rgba(216,188,122,.22)}\n@media(max-width:760px){.hero{padding:44px 0 28px}.plan.pro,.plan.creator{transform:none}.hudring{width:76px;height:76px}.studio{padding:20px}}\n@media(prefers-reduced-motion:reduce){*,*:before,*:after{animation:none!important;transition:none!important}.reveal{opacity:1;transform:none}#auracanvas{display:none}}\n.feat{list-style:none;padding:0}.feat li:before{content:""!important}.feat li{line-height:1.9}.feat li.off{color:#8a7d68}.ck{color:#3ddc84;font-weight:900}.xx{color:#e5484d;font-weight:900}\n\n/* V26 console programmazione */\n.ytchan{display:flex;gap:14px;align-items:center}\n.ytchan img{width:52px;height:52px;border-radius:50%;object-fit:cover;border:1px solid var(--line);display:none}\n.ytchan .yt-name{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-size:22px;color:var(--text)}\n.yt-big{font-size:17px;padding:16px 26px;letter-spacing:.04em}\n.cal textarea{width:100%;padding:12px 13px;border-radius:3px;border:1px solid var(--line);background:#100e0b;color:#fffaf0;font:inherit;font-size:15px;outline:none;resize:vertical;min-height:64px}\n.cal textarea:focus{border-color:var(--gold2);box-shadow:0 0 0 4px rgba(201,162,75,.22)}\n.cal-status{font-size:12px;letter-spacing:.14em;text-transform:uppercase;color:var(--muted);border:1px solid var(--line);padding:6px 10px}\n.cal-status.ok{color:var(--gold2);border-color:var(--gold)}\n.cal-status.err{color:#e8a08a;border-color:#7a4433}\n.cal-sel{display:flex;gap:8px;align-items:center;font-weight:700;cursor:pointer}\n.cal-sel input{width:20px;height:20px;accent-color:var(--gold)}\n.yt-note{color:var(--muted);font-size:14px;margin-top:6px}\n\n/* V37 Semplice: font sans intuitivo, select/input chiari leggibili, piani snelli */\nbody,.logo,.hero h1,.marquee .track,.studio h2,.cal h2,section h2,.results-head h2,.drop b,.hudpct,.score,.price,.stepnum,.ytbox b,.ytchan .yt-name{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}\n.hero h1{font-weight:800;letter-spacing:-.03em}\n.hero h1 em{font-style:normal}\n.logo{font-weight:800}\nsection h2,.studio h2,.cal h2,.results-head h2{font-weight:750;letter-spacing:-.02em}\n.price{font-weight:800}\n.marquee .track{font-style:normal;font-weight:600}\nselect,input[type=url],input[type=date],input[type=time],input[type=text],input[type=email],input[type=password],textarea,.cal input,.cal textarea,.cal-fields input,.cal-fields textarea,.cal-when input,.wait input,.ownerbox input{background:#fffdf8!important;color:#211c14!important;border:1px solid #d8c9a8!important;color-scheme:light}\nselect option{background:#ffffff;color:#211c14}\n.plan-numbers{grid-template-columns:1fr 1fr}\n.feat li{font-size:15.5px;padding:7px 0}\n</style>\n\n<style id="matte-v24">\n:root{--bg:#0b0a09;--panel:#141210;--panel2:#1a1714;--line:#2e2921;--line2:#453b2b;--text:#f4ecdb;--muted:#b3a68d;--gold:#b9975b;--gold2:#cbb27f;--beige:#e3d5b8;--cream:#f7f1e3;--radius:3px}\nhtml{scroll-behavior:smooth}\nbody{background:#0b0a09;color:var(--text);font-family:"Helvetica Neue",Helvetica,Arial,system-ui,sans-serif;-webkit-font-smoothing:antialiased}\nbody:before{content:"";position:fixed;inset:0;z-index:-2;background:#0b0a09;background-image:linear-gradient(rgba(185,151,91,.045) 1px,transparent 1px),linear-gradient(90deg,rgba(185,151,91,.045) 1px,transparent 1px);background-size:120px 120px;mask-image:radial-gradient(ellipse 90% 60% at 50% 0%,#000 30%,transparent 75%);-webkit-mask-image:radial-gradient(ellipse 90% 60% at 50% 0%,#000 30%,transparent 75%)}\nbody:after{content:"";position:fixed;inset:0;z-index:-1;pointer-events:none;background:radial-gradient(ellipse 120% 90% at 50% 40%,transparent 55%,rgba(0,0,0,.55) 100%)}\n#auracanvas{display:none!important}\n#spot{position:fixed;width:560px;height:560px;border-radius:50%;pointer-events:none;z-index:0;background:radial-gradient(circle,rgba(185,151,91,.07),transparent 65%);transform:translate(-50%,-50%);left:-999px;top:-999px}\n.wrap{max-width:1160px;padding:0 28px;position:relative;z-index:1}\n/* NAV — solid bar, hairline */\nnav{position:sticky;top:0;z-index:50;margin:0 -28px;padding:18px 28px;background:#0b0a09;border-bottom:1px solid var(--line);border-radius:0;backdrop-filter:none;-webkit-backdrop-filter:none;box-shadow:none}\n.logo{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-size:25px;font-weight:400;letter-spacing:.01em}\n.logo span{color:var(--gold2);background:none;-webkit-text-fill-color:var(--gold2)}\n.logo small{font-family:"Helvetica Neue",Arial,sans-serif;font-size:9.5px;letter-spacing:.34em;color:var(--muted);font-weight:600;margin-top:2px}\n.navlinks{gap:30px;font-size:12px;letter-spacing:.18em;text-transform:uppercase}\n.navlinks a{position:relative;padding:4px 0;color:var(--muted)}\n.navlinks a:after{content:"";position:absolute;left:0;bottom:0;height:1px;width:0;background:var(--gold);transition:width .35s cubic-bezier(.22,1,.36,1)}\n.navlinks a:hover{color:var(--cream)}.navlinks a:hover:after{width:100%}\n.badge{border:1px solid var(--line2);border-radius:2px;background:transparent;font-size:10.5px;letter-spacing:.22em;text-transform:uppercase;color:var(--beige);padding:8px 14px}\n.dot{background:var(--gold);box-shadow:none;width:6px;height:6px}\n/* HERO — editorial serif, kinetic lines */\n.hero{text-align:left;padding:96px 0 64px;animation:none}\n.hero .badge{margin-bottom:34px}\n.hero h1{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-weight:400;font-size:clamp(46px,7.2vw,92px);line-height:1.04;letter-spacing:-.01em;margin:0 0 30px;max-width:980px}\n.hero h1 em{font-style:italic;color:var(--gold2);background:none;-webkit-text-fill-color:var(--gold2)}\n.hero h1 .kl{display:block;overflow:hidden}\n.hero h1 .kl>span{display:block;transform:translateY(110%);animation:klup 1s cubic-bezier(.22,1,.36,1) forwards}\n.hero h1 .kl:nth-child(2)>span{animation-delay:.14s}.hero h1 .kl:nth-child(3)>span{animation-delay:.28s}\n@keyframes klup{to{transform:translateY(0)}}\n.hero p{margin:0;font-size:17px;line-height:1.65;color:var(--muted);max-width:560px;opacity:0;animation:fadein .9s .55s ease forwards}\n@keyframes fadein{to{opacity:1}}\n.goldline{height:1px;background:var(--gold);width:0;margin:44px 0 0;animation:drawline 1.4s .5s cubic-bezier(.22,1,.36,1) forwards}\n@keyframes drawline{to{width:180px}}\n.pills{justify-content:flex-start;margin-top:36px;gap:0;border-top:1px solid var(--line);border-bottom:1px solid var(--line)}\n.pill{border:0;border-right:1px solid var(--line);border-radius:0;background:transparent;padding:14px 20px 14px 0;margin-right:20px;font-size:11px;letter-spacing:.2em;text-transform:uppercase;color:var(--beige)}\n.pill:last-child{border-right:0}\n/* MARQUEE */\n.marquee{overflow:hidden;border-top:1px solid var(--line);border-bottom:1px solid var(--line);padding:16px 0;margin:0 -28px}\n.marquee .track{display:flex;gap:0;white-space:nowrap;width:max-content;animation:mq 30s linear infinite;font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-style:italic;font-size:19px;color:var(--muted)}\n.marquee .track span{padding:0 26px}\n.marquee .track b{color:var(--gold2);font-weight:400}\n@keyframes mq{to{transform:translateX(-50%)}}\n/* PANELS — solid matte, sharp */\n.studio,.cal,.plan,.card,.clip,.modal,.compare,.studio{padding:44px;margin-top:64px;animation:none}\n.studio h2,.cal h2,section h2,.results-head h2{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-weight:400;font-size:34px;letter-spacing:0}\n.sub{color:var(--muted)}\nlabel{font-size:11px;letter-spacing:.22em;text-transform:uppercase;color:var(--muted);font-weight:600}\nselect,input[type=url],input[type=date],input[type=time],input[type=text],input[type=email],input[type=password]{background:#0e0c0a;border:1px solid var(--line2);border-radius:2px;color:var(--cream);padding:14px 16px}\nselect:focus,input:focus{border-color:var(--gold);box-shadow:none;outline:1px solid var(--gold);outline-offset:-1px}\n.drop{border:1px dashed var(--line2);border-radius:3px;padding:44px 24px;background:#0e0c0a;transition:border-color .3s,background .3s}\n.drop:hover,.drop.over{border-color:var(--gold);background:#12100d}\n.drop b{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-weight:400;font-size:24px}\n.server{border-radius:2px;background:#0e0c0a}\n.check{letter-spacing:0;text-transform:none;font-size:14.5px;color:var(--text)}\n/* BUTTONS — matte gold, magnetic */\n.btn,.cta,.dl,.copy{border-radius:2px;letter-spacing:.14em;text-transform:uppercase;font-size:12px;font-weight:700;transition:background .25s,color .25s,border-color .25s;will-change:transform}\n.btn{background:transparent;border:1px solid var(--line2);color:var(--beige);backdrop-filter:none;box-shadow:none}\n.btn:hover{border-color:var(--gold);color:var(--cream)}\n.btn.primary,.cta,.dl{background:var(--gold);color:#14100a;border:1px solid var(--gold);box-shadow:none}\n.btn.primary:hover,.cta:hover,.dl:hover{background:var(--gold2)}\n.cta{width:100%;padding:19px;font-size:13px;margin-top:22px}\n.tag{background:var(--gold);color:#14100a;border-radius:2px;letter-spacing:.2em;text-transform:uppercase;font-size:10px}\n/* HUD — watch complication */\n.hudring .track{stroke:#2e2921}.hudring .arc{stroke:var(--gold)}\n.hudpct{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-variant-numeric:tabular-nums}\n.hudphase{letter-spacing:.24em;text-transform:uppercase;font-size:12px;color:var(--gold2)}\n.spin,.spin2{border-color:transparent;border-top-color:rgba(185,151,91,.5)}\n.spin2{border-top-color:transparent;border-bottom-color:rgba(227,213,184,.35)}\n.bar{background:#1c1915;border-radius:0;height:3px}\n.bar i{background:var(--gold);border-radius:0}\n.phase{border-radius:2px;letter-spacing:.14em;text-transform:uppercase;font-size:11px}\n.phase.done,.phase.active{border-color:var(--gold);color:var(--cream)}\n/* CLIPS */\n.clip{overflow:hidden;animation:clipin .7s cubic-bezier(.22,1,.36,1) both}\n@keyframes clipin{from{opacity:0;transform:translateY(26px)}}\n.score{color:var(--gold2);font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-variant-numeric:tabular-nums}\n.rank{letter-spacing:.2em;text-transform:uppercase;font-size:10px;color:var(--muted)}\n/* PLANS */\n.plans3{gap:0;border:1px solid var(--line)}\n.plan{border:0;border-right:1px solid var(--line);border-radius:0;padding:40px 34px;position:relative;overflow:hidden;background:var(--panel)}\n.plan:last-child{border-right:0}\n.plan:before{content:"";position:absolute;top:0;left:0;height:2px;width:0;background:var(--gold);transition:width .6s cubic-bezier(.22,1,.36,1)}\n.plan:hover:before{width:100%}\n.plan.pro{background:#181410;box-shadow:none;border-color:var(--line)}\n.plan.pro:before{width:100%}\n.price{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-weight:400;font-variant-numeric:tabular-nums}\n.plan h3{letter-spacing:.26em;text-transform:uppercase;font-size:13px;color:var(--beige)}\n/* SECTIONS / REVEAL */\nsection{padding:72px 0 8px}\n.reveal{opacity:0;transform:translateY(30px);transition:opacity .9s cubic-bezier(.22,1,.36,1),transform .9s cubic-bezier(.22,1,.36,1)}\n.reveal.in{opacity:1;transform:none}\n.card{border-radius:3px}\n.stepnum{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;color:var(--gold2)}\n.faq details,.faq .box{border-bottom:1px solid var(--line)}\n.foot{border-top:1px solid var(--line);color:var(--muted);letter-spacing:.14em;text-transform:uppercase;font-size:11px}\n.ytbox{display:flex;flex-wrap:wrap;gap:14px;align-items:center;justify-content:space-between;border-radius:3px;padding:12px 14px;margin:10px 0}\n.ytbox b{font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;font-weight:400;font-size:20px;display:block}\n.ytbox span{color:var(--muted)}\n.yt-actions{display:flex;flex-wrap:wrap;gap:10px}\n.yt-kids{color:var(--muted);display:flex;gap:8px;align-items:center;letter-spacing:0;text-transform:none;font-size:14px}\nbutton:disabled{opacity:.4;cursor:not-allowed}\nsection[id]{scroll-margin-top:90px}\n@media(max-width:820px){\n .wrap{padding:0 18px}nav{margin:0 -18px;padding:14px 18px}.navlinks{display:none}\n .hero{padding:56px 0 40px}.studio{padding:26px 20px;margin-top:40px}\n .plans3{border:0;gap:14px}.plan{border:1px solid var(--line)}\n .marquee{margin:0 -18px}.pill{padding:12px 12px 12px 0;margin-right:12px}\n}\n@media(prefers-reduced-motion:reduce){\n *,*:before,*:after{animation-duration:.001s!important;animation-delay:0s!important;transition-duration:.001s!important}\n .hero h1 .kl>span{transform:none}.hero p{opacity:1}.goldline{width:180px}\n .marquee .track{animation:none}.reveal{opacity:1;transform:none}#spot{display:none}\n}\n</style>\n<style id="light-v32">\n/* V32 tema chiaro elegante: panna/bianco, carbone, oro opaco, beige */\n:root{--bg:#faf6ee;--panel:#ffffff;--panel2:#f4ecdc;--line:#ddd0b8;--line2:#c3ae85;--text:#211c14;--muted:#6b5f4c;--gold:#8a6d2f;--gold2:#7a5f24;--beige:#6f5c3d;--cream:#211c14;--green:#1e7a3c;--red:#b3261e;--yellow:#7a5f24;--radius:3px;color-scheme:light}\nbody{background:#faf6ee;color:var(--text)}\nbody:before{background:#faf6ee;background-image:linear-gradient(rgba(138,109,47,.06) 1px,transparent 1px),linear-gradient(90deg,rgba(138,109,47,.06) 1px,transparent 1px);background-size:120px 120px}\nbody:after{background:radial-gradient(ellipse 120% 90% at 50% 40%,transparent 60%,rgba(180,155,105,.14) 100%)}\n#spot{background:radial-gradient(circle,rgba(185,151,91,.14),transparent 65%)}\nnav{background:#faf6ee;border-bottom:1px solid var(--line)}\n.logo{color:var(--text)}.logo span{color:var(--gold);-webkit-text-fill-color:var(--gold)}\n.logo small{color:var(--muted)}\n.navlinks a{color:var(--muted)}.navlinks a:hover{color:var(--text)}\n.badge{border-color:var(--line2);background:#ffffff;color:var(--beige)}\n.dot{background:var(--gold)}\n.hero h1{color:var(--text)}\n.hero h1 em{color:var(--gold);-webkit-text-fill-color:var(--gold)}\n.hero p{color:var(--muted)}\n.goldline{background:var(--gold)}\n.pills{border-color:var(--line)}\n.pill{border-color:var(--line);background:transparent;color:var(--beige)}\n.marquee{border-color:var(--line)}.marquee .track{color:var(--muted)}.marquee .track b{color:var(--gold)}\n.studio,.cal,.card,.clip,.compare{background:#ffffff;border:1px solid var(--line);box-shadow:0 18px 50px rgba(120,95,50,.10);backdrop-filter:none}\n.studio:before{display:none}\n.studio h2,.cal h2,section h2,.results-head h2,.clip h3,.card h3,.modal h3{color:var(--text)}\n.sub,.studio .sub,.cal .sub,.card p,.thumb .meta,.meta,.estimate,.ytbox span,.yt-note,.cal-status,.ownerbox,.foot{color:var(--muted)}\nlabel{color:var(--muted)}\nselect,input[type=url],input[type=date],input[type=time],input[type=text],input[type=email],input[type=password],textarea,.cal input,.cal textarea,.cal-fields input,.cal-fields textarea,.wait input,.ownerbox input{background:#fffdf8;border:1px solid var(--line2);color:var(--text)}\nselect:focus,input:focus,textarea:focus,.cal input:focus,.cal textarea:focus{border-color:var(--gold);outline:1px solid var(--gold);outline-offset:-1px;box-shadow:none}\n::placeholder{color:#8a7a5f;opacity:1}\n.drop{border:1px dashed var(--line2);background:#f7f0e1;color:var(--text)}\n.drop:hover,.drop.over{border-color:var(--gold);background:#f1e7d2;color:var(--text)}\n.drop b{color:var(--text)}\n.server{background:#f7f0e1;border-color:var(--line);color:var(--text)}\n.server.ok{border-color:var(--line2);color:var(--text)}\n.server.err{border-color:#c98a80;color:#7c241c}\n.credits{background:#f4ecdc;border-color:var(--line);color:var(--text)}\n.credits .bar2{background:#e3d5b8}.credits .bar2 i{background:var(--gold)}\n.tab{background:#ffffff;border-color:var(--line);color:var(--muted)}\n.tab.active{background:#f1e7d2;color:var(--text);border-color:var(--gold)}\n.check,.yt-kids{color:var(--text)}\n.btn{background:#ffffff;border:1px solid var(--line2);color:var(--text);box-shadow:none;backdrop-filter:none}\n.btn:hover{border-color:var(--gold);color:var(--text);background:#f7f0e1}\n.btn.primary,.cta,.dl{background:#b9975b;color:#1d180f;border:1px solid #a8843a;box-shadow:none}\n.btn.primary:hover,.cta:hover:not(:disabled),.dl:hover{background:#a8843a;color:#1d180f}\n.cta:disabled{background:#e3d5b8;color:#6b5f4c;border-color:var(--line)}\n.copy{background:#ffffff;border:1px solid var(--line2);color:var(--text)}\n.tag{background:#b9975b;color:#1d180f;box-shadow:none}\n.progress,.bar{background:#e9dec9}\n.bar i{background:var(--gold)}\n.hudring .track{stroke:#e3d5b8}.hudring .arc{stroke:var(--gold)}\n.hudpct{color:var(--text)}.hudphase{color:var(--gold)}.hudtxt,.hudmsg{color:var(--muted)}\n.spin,.spin2{border-top-color:rgba(138,109,47,.55)}\n.spin2{border-bottom-color:rgba(138,109,47,.35)}\n.phase{color:#8a7a5f;border-color:var(--line);background:#ffffff}\n.phase.done,.phase.active{border-color:var(--gold);color:var(--text);background:#f7f0e1}\n.phase i{border-color:var(--line2)}\n.phase.active i{border-color:var(--gold)}\n.status{color:var(--text)}.status.ok{color:#1e7a3c}.status.err{color:#b3261e}\n.clip{background:#ffffff}\n.clip video{background:#000}\n.score{color:var(--gold);background:none;-webkit-background-clip:initial;background-clip:initial;-webkit-text-fill-color:var(--gold)}\n.score span{color:var(--gold)}\n.rank{color:var(--muted)}\n.tags{color:var(--beige)}\n.skel{background:linear-gradient(110deg,#efe6d4 40%,#e3d5b8 50%,#efe6d4 60%);background-size:200% 100%}\n.thumb{background:#f7f0e1;border-color:var(--line)}\n.thumb b{color:var(--text)}\n.plans3{border-color:var(--line);background:#ffffff}\n.plan{background:#ffffff;border-color:var(--line);color:var(--text)}\n.plan.pro,.plan.creator{background:#f7f0e1;box-shadow:none}\n.plan h3{color:var(--beige)}\n.price{color:var(--text)}.price small{color:var(--muted)}\n.plan ul li,.feat li{color:var(--text)}\n.feat li.off{color:#8a7a5f}\n.ck{color:#1e7a3c}.xx{color:#b3261e}\n.plan .note{color:var(--muted)}\n.compare th{color:var(--text)}.compare td{color:var(--text)}\n.compare th,.compare td{border-bottom-color:var(--line)}\n.cal-row{background:#fffdf8;border-color:var(--line)}\n.cal-row.done{border-color:var(--gold)}\n.cal-row .meta{color:var(--muted)}\n.cal-status.ok{color:#1e7a3c}.cal-status.err{color:#b3261e}\n.ytbox{background:#f7f0e1;border:1px solid var(--line)}\n.ytbox b{color:var(--text)}\n.modal{background:rgba(60,48,28,.45)}\n.modal .box{background:#ffffff;border:1px solid var(--line2);box-shadow:0 30px 80px rgba(120,95,50,.25)}\n.modal p{color:var(--muted)}\n.card .ico,.stepnum{color:var(--gold)}\n.faq details,.faq .box{border-bottom-color:var(--line)}\ndetails p,summary{color:var(--text)}\n.foot{border-top-color:var(--line)}\n:focus-visible{outline:3px solid var(--gold);outline-offset:2px}\n.skip{background:#ffffff;color:var(--text)}\n::selection{background:#e3d5b8;color:var(--text)}\n@media(max-width:820px){nav{background:#faf6ee}.plan{border:1px solid var(--line)}}\n</style>\n<style>\n/* V33 piani veri + popup proprietario */\n.plans3{align-items:stretch}\n.plan.free{opacity:.92}\n.plan.free .feat li.off{color:#8a7a63}\n.plan.creator{border:1px solid var(--line)}\n.plan.pro{border:2px solid #8a6d2f;background:#f7f0e1;box-shadow:0 24px 54px rgba(138,109,47,.22);transform:scale(1.03);z-index:1}\n.plan.pro .price{font-size:60px}\n.plan.pro .tag{background:#8a6d2f;color:#fffaf0}\n.feat li{line-height:1.45;padding:5px 0}\n.feat li b{font-size:1.12em}\n.feat .ck{color:#1e7a3c;font-weight:900}\n.feat .xx{color:#b3261e;font-weight:900}\n.logo{cursor:pointer;user-select:none;-webkit-user-select:none}\n.ownermodal{position:fixed;inset:0;background:rgba(33,28,20,.55);display:none;align-items:center;justify-content:center;z-index:99;padding:20px}\n.ownermodal.open{display:flex}\n.ownercard{background:#fffdf8;color:#211c14;border:1px solid #d8c9a8;border-radius:14px;padding:28px;max-width:380px;width:100%;box-shadow:0 30px 70px rgba(0,0,0,.35)}\n.ownercard h3{margin:0 0 6px;font-size:20px}\n.ownercard p{margin:0 0 16px;color:#6b5d45;font-size:14px;line-height:1.5}\n.ownercard input{width:100%;padding:12px;border:1px solid #d8c9a8;border-radius:9px;font-size:16px;margin-bottom:12px;background:#fff;color:#211c14}\n.ownercard .row{display:flex;gap:10px}\n.ownercard #ownermsg{display:block;margin-top:12px;font-size:14px;min-height:1.2em}\n@media(max-width:900px){.plan.pro{transform:none}}\n</style>\n<style>\n/* V34 crediti chiari */\n\n\n\n\n\n.plan-numbers{display:grid;grid-template-columns:1fr 1fr 1fr;gap:8px;margin:18px 0 4px}\n.plan-numbers div{background:#f7f0e1;border:1px solid #d8c9a8;border-radius:10px;padding:12px 6px;text-align:center}\n.plan-numbers b{display:block;font-size:30px;line-height:1;color:#211c14}\n.plan-numbers span{display:block;margin-top:6px;font-size:11.5px;line-height:1.35;color:#6b5d45;font-weight:700;text-transform:uppercase;letter-spacing:.04em}\n.plan.pro .plan-numbers div{background:#fffdf8;border-color:#8a6d2f}\n.plan-example{max-width:1080px;margin:26px auto 0;background:#f7f0e1;border:1px solid #d8c9a8;border-radius:14px;padding:22px 24px;color:#211c14}\n.plan-example h3{margin:0 0 6px;font-size:21px}\n.plan-example p{margin:0 0 16px;color:#4d4230;line-height:1.55}\n.plan-example .rows{display:grid;grid-template-columns:repeat(3,1fr);gap:12px}\n.plan-example .row{background:#fffdf8;border:1px solid #d8c9a8;border-radius:10px;padding:14px;line-height:1.55;font-size:15px}\n.plan-example .row b.name{display:block;font-size:13px;letter-spacing:.14em;text-transform:uppercase;color:#8a6d2f;margin-bottom:6px}\n.filecost{margin-top:12px;background:#f7f0e1;border:1.5px solid #8a6d2f;border-radius:10px;padding:14px 16px;color:#211c14;font-size:16px;line-height:1.55}\n.filecost b{color:#8a6d2f}\n.estimate{font-size:15.5px;line-height:1.6}\n@media(max-width:760px){.plan-example .rows{grid-template-columns:1fr}.plan-numbers b{font-size:25px}}\n</style>\n<style>\n.authbox{display:inline-flex;gap:8px;align-items:center;font-size:13px}\n.authbox img{width:26px;height:26px;border-radius:50%;vertical-align:middle}\n.googlebtn{display:inline-flex;align-items:center;gap:10px;background:#fff;color:#1f1f1f;border:1px solid #dadce0;border-radius:10px;padding:12px 20px;font-weight:700;font-size:16px;text-decoration:none;box-shadow:0 1px 3px rgba(0,0,0,.15)}\n.googlebtn:hover{background:#f8f9fa}\n.myjobs{margin:0 0 16px;font-size:14px}.myjobs button{margin:4px 6px 0 0}\n</style>\n</head>\n<body>\n\n<a class="skip" href="#studio">Vai alla creazione clip</a>\n<div class="wrap">\n<nav>\n  <div class="logo">Clip<span>Forge</span><small>SHORT AUTOMATICI</small></div>\n  <div class="navlinks"><a href="#studio">Crea clip</a><a href="#calendario">Programma</a><a href="#come">Come funziona</a><a href="#piani">Piani</a></div>\n  <span class="badge"><span class="dot"></span> Sistema attivo</span><span id="authbox" class="authbox"></span>\n</nav>\n\n<header class="hero">\n  <span class="badge">Momenti forti · Facecam automatica · Sottotitoli parola per parola</span>\n  <h1>Un video lungo. <em>Short pronti.</em> Zero montaggio.</h1>\n  <p>Carica. Troviamo i momenti forti, inquadriamo lo streamer, scriviamo i sottotitoli. Le clip arrivano una alla volta.</p>\n  <div class="pills"><span class="pill">Durata libera</span><span class="pill">Solo le migliori</span><span class="pill">1080p · 9:16</span><span class="pill">Max 4 parole</span><span class="pill">Titoli pronti</span><span class="pill">Programma su YouTube</span></div>\n</header>\n\n<main class="studio" id="studio">\n  <h2>Crea le clip</h2>\n  <p class="sub">Carica il file. Al resto pensiamo noi.</p>\n\n\n\n  <div id="pane-file">\n    <label for="projecttitle">Titolo del progetto</label>\n    <input type="text" id="projecttitle" maxlength="80" placeholder="Es. Stream di ieri sera" autocomplete="off">\n    <label>File video</label>\n    <div class="drop" id="drop"><b>Trascina il video</b><br>o tocca per sceglierlo · MP4 · WebM · MKV · MOV<br><span id="filename"></span><input id="file" type="file" accept="video/mp4,video/webm,video/x-matroska,video/quicktime,.mkv,.mov,.m4v"></div>\n    <p class="meta" style="margin-top:9px">Sottotitoli automatici, parola per parola.</p>\n    <div class="filecost" id="filecost" role="status" aria-live="polite"><b>1 credito = 1 minuto di video.</b></div>\n  </div>\n\n  <div class="grid2">\n    <div><label for="layout">Layout</label><select id="layout">\n      <option value="split" selected>Streamer sopra · gameplay sotto</option>\n      <option value="blur">Video intero · sfondo sfocato</option>\n      <option value="crop">Riempimento verticale</option></select></div>\n    <div><label for="sublang">Lingua della voce</label><select id="sublang">\n      <option value="auto" selected>Automatico</option>\n      <option value="it">Italiano</option>\n      <option value="en">Inglese</option></select></div>\n  </div>\n  <button class="cta" id="go" type="button">Crea le clip</button>\n\n  <div class="progress" id="progress">\n    <div class="hud" aria-hidden="true">\n      <div class="hudring"><svg viewBox="0 0 92 92"><defs><linearGradient id="hudgrad" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#d9b45f"/><stop offset=".55" stop-color="#d8bc7a"/><stop offset="1" stop-color="#e8dcc3"/></linearGradient></defs><circle class="track" cx="46" cy="46" r="40"/><circle class="arc" id="hudarc" cx="46" cy="46" r="40"/></svg><div class="spin"></div><div class="spin2"></div><div class="hudpct" id="hudpct">0%</div></div>\n      <div class="hudtxt"><div class="hudphase" id="hudphase">Sistema pronto</div><div class="hudmsg" id="hudmsg">In attesa del video.</div></div>\n    </div>\n    <div class="phases">\n      <div class="phase" data-phase="download"><i></i>Caricamento</div>\n      <div class="phase" data-phase="analyze"><i></i>Analisi</div>\n      <div class="phase" data-phase="facecam"><i></i>Facecam</div>\n      <div class="phase" data-phase="render"><i></i>Sottotitoli + clip</div>\n    </div>\n    <div class="bar" role="progressbar" aria-label="Avanzamento lavoro" aria-valuemin="0" aria-valuemax="100" aria-valuenow="0" id="barwrap"><i id="bar"></i></div>\n    <div class="status" id="status" role="status" aria-live="polite"></div>\n  </div>\n</main>\n\n<div class="results-head" id="results-head">\n  <h2 id="rt">Le clip</h2>\n  <div class="actions">\n    <select id="sort" aria-label="Ordina clip"><option value="score">Punteggio</option><option value="time">Momento nel video</option></select>\n    <a class="btn primary" id="zip" href="#" download style="display:none">Tutte in ZIP</a>\n  </div>\n</div>\n<div id="results" class="grid"></div>\n<section class="cal" id="calendario" aria-labelledby="cal-title">\n  <h2 id="cal-title">Programma su YouTube</h2>\n  <div class="ytbox" id="ytbox">\n    <div class="ytchan"><img id="yt-avatar" alt="">\n      <div><b id="yt-title">Il tuo canale YouTube</b><span id="yt-status">Controllo collegamento…</span>\n      <div class="yt-note" id="yt-note"></div></div>\n    </div>\n    <div class="yt-actions">\n      <a class="btn primary yt-big" id="yt-connect" href="/api/youtube/connect">Collega canale YouTube</a>\n      <button class="btn" id="yt-switch" type="button" style="display:none">Cambia canale</button>\n      <button class="btn" id="yt-disconnect" type="button" style="display:none">Scollega</button>\n    </div>\n    <label class="yt-kids"><input type="checkbox" id="yt-kids"> Contenuti per bambini</label>\n  </div>\n  <div id="cal-list"></div>\n</section>\n\n\n<section class="block" id="come">\n  <h2>Come funziona</h2>\n  <p class="lead">Niente da installare. Il lavoro lo fa il server.</p>\n  <div class="cards">\n    <div class="card"><div class="stepnum">PASSO 1</div><div class="ico">📁</div><h3>Carica</h3><p>Trascina il file. Fatto.</p></div>\n    <div class="card"><div class="stepnum">PASSO 2</div><div class="ico">🧠</div><h3>Momenti forti</h3><p>Reazioni, energia, parlato. Ogni clip con punteggio e motivo.</p></div>\n    <div class="card"><div class="stepnum">PASSO 3</div><div class="ico">📱</div><h3>Scarica</h3><p>1080×1920. Streamer inquadrato. Sottotitoli fissi. Titoli pronti.</p></div>\n  </div>\n</section>\n\n<section class="block">\n  <h2>Perché ClipForge</h2>\n  <p class="lead">Per chi clippa. Senza montare a mano.</p>\n  <div class="cards">\n    <div class="card"><div class="ico"></div><h3>Facecam automatica</h3><p>Ovunque sia, la troviamo. Reazione vera, sopra.</p></div>\n    <div class="card"><div class="ico"></div><h3>Sottotitoli che trattengono</h3><p>Max 4 parole. Fissi in basso. Parola evidenziata.</p></div>\n    <div class="card"><div class="ico"></div><h3>Clip subito</h3><p>La prima arriva appena è pronta. Guardala, scaricala.</p></div>\n  </div>\n</section>\n\n<section class="block" id="piani">\n  <h2>Piani</h2>\n  <p class="lead">60 crediti gratis ogni mese.</p>\n  <p class="note">Abbonandoti accetti i <a href="/termini">Termini di servizio</a> e la <a href="/privacy">Privacy</a>. Rinnovo mensile automatico, cancelli quando vuoi.</p>\n  <div class="plans">\n    <div class="plan"><h3>Free</h3><div class="price">€0</div><p class="note">Prova vera.</p>\n      <ul><li>Caricamento video</li><li>Le clip più forti</li><li>Facecam + sottotitoli</li><li>Server di prova</li></ul>\n      <a class="btn" href="#studio">Inizia gratis</a></div>\n    <div class="plan pro"><span class="tag">IN ARRIVO</span><h3>Premium</h3><div class="price">Presto</div><p class="note">Per chi pubblica ogni giorno.</p>\n      <ul><li>Server veloce</li><li>Elaborazione più veloce</li><li>Priorità in coda</li><li>Pubblicazione automatica YouTube</li></ul>\n      <p class="note">In arrivo, con pagamenti veri.</p></div>\n  </div>\n</section>\n\n\n<footer><div class="foot">\n  <div><b style="color:#fffaf0">ClipForge</b> — Short automatici.<br></div>\n  <div>Progetti salvati secondo il piano.<br>Programma su YouTube dal calendario.</div>\n  <div><a href="/termini">Termini di servizio</a> · <a href="/privacy">Privacy</a></div>\n</div></footer>\n</div>\n\n\n<div class="modal" id="upsell" role="dialog" aria-modal="true" aria-labelledby="upsell-title">\n <div class="box"><h3 id="upsell-title">🚀 Non fermarti qui</h3>\n <p id="upsell-text"></p>\n <p><b>Creator €12/mese</b>: 300 crediti/mese, massimo 30 clip per video, massimo 45 al mese, ZIP, calendario completo, titoli avanzati, priorità.<br>\n <b>Pro €24/mese</b>: 900 crediti/mese, massimo 40 clip per video, massimo 120 al mese, pubblicazione automatica YouTube, progetti salvati 90 giorni.</p>\n <p class="meta">Pagamenti in arrivo. Entra in lista d\'attesa.</p>\n <div class="cal-actions"><a class="btn primary" href="#piani" id="upsell-go">Vedi i piani</a>\n <button class="btn" type="button" id="upsell-close">Chiudi</button></div></div>\n</div>\n<script>\nconst $=i=>document.getElementById(i);\nconst fmt=s=>{s=Math.max(0,Math.round(s||0));const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return (h?h+":":"")+String(m).padStart(2,"0")+":"+String(x).padStart(2,"0")};\nconst esc=s=>String(s??"").replace(/[&<>"\']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",\'"\':"&quot;","\'":"&#39;"}[c]));\nlet timer=null,started=0,currentJob=null,allClips=[],pollFails=0,lastClipSig="";\nconst drop=$("drop"),fileInput=$("file");\ndrop.onclick=()=>fileInput.click();\n["dragover","dragenter"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.add("over")}));\n["dragleave","drop"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.remove("over")}));\ndrop.addEventListener("drop",ev=>{const f=ev.dataTransfer.files[0];if(f){fileInput.files=ev.dataTransfer.files;showFile()}});\nfileInput.onchange=showFile;\nfunction showFile(){const f=fileInput.files[0];const pt=$("projecttitle");if(f&&pt&&!pt.value.trim())pt.value=f.name.replace(/\\.[^.]+$/,"").replace(/[_-]+/g," ");$("filename").textContent=f?("✓ "+f.name+" ("+Math.round(f.size/1048576)+" MB)"):"";\nwindow._fileDurationSec=null;\nif(f){try{const v=document.createElement("video");v.preload="metadata";const u=URL.createObjectURL(f);\nv.onloadedmetadata=function(){try{if(isFinite(v.duration)&&v.duration>0)window._fileDurationSec=v.duration}catch(e){}URL.revokeObjectURL(u);if(typeof updateEstimate==="function")updateEstimate()};\nv.onerror=function(){URL.revokeObjectURL(u);if(typeof updateEstimate==="function")updateEstimate()};\nv.src=u}catch(e){}}\nif(typeof updateEstimate==="function")updateEstimate()}\nfunction phaseFor(j){const m=(j.message||"").toLowerCase();\nif(j.status==="done")return 4;if(j.status==="rendering")return 3;\nif(m.includes("facecam"))return 2;if(j.status==="analyzing")return 1;return 0}\nfunction paintPhases(j){const p=phaseFor(j);document.querySelectorAll(".phase").forEach((el,i)=>{el.classList.toggle("done",i<p);el.classList.toggle("active",i===p&&j.status!=="done")})}\nfunction st(t,c){$("progress").style.display="block";const e=$("status");e.className="status "+(c||"");e.textContent=t}\nfunction prog(p){$("progress").style.display="block";const v=Math.max(0,Math.min(100,p||0));$("bar").style.width=v+"%";$("barwrap").setAttribute("aria-valuenow",Math.round(v))}\nfunction skeletons(n){$("results-head").style.display="flex";$("rt").textContent="Sto creando le tue clip…";\n$("results").innerHTML=Array.from({length:n||3},()=>\'<div class="clip"><div class="skel"></div><div class="meta" style="margin-top:12px">Rendering in corso…</div></div>\').join("")}\nfunction clipCard(c,i){const rs=Array.isArray(c.reasons)?c.reasons.join(" · "):"";\nconst title=c.title||("Momento forte #"+(i+1));\nreturn \'<article class="clip"><video controls preload="none" playsinline \'+(c.poster_url?\'poster="\'+esc(c.poster_url)+\'" \':\'\')+\'src="\'+esc(c.download_url)+\'?inline=1"></video>\'\n+\'<div class="score-row"><div class="score">Punteggio <span>\'+esc(c.score)+\'</span></div>\'+(i===0?\'<span class="rank">TOP CLIP</span>\':"")+\'</div>\'\n+\'<h3>\'+esc(title)+\'</h3>\'\n+\'<div class="meta">Momento forte a \'+fmt(c.peak_time)+\' · clip \'+fmt(c.start)+\'–\'+fmt(c.end)+\' · \'+Math.round(c.duration||0)+\'s\'\n+(c.subtitles_burned?\'<br>Sottotitoli inclusi\'+(c.subtitles_lang?" ("+esc(String(c.subtitles_lang).toUpperCase())+")":""):(c.subtitles_error?\'<br>Sottotitoli non creati: \'+esc(c.subtitles_error):""))\n+(c.facecam_detected?\'<br> Facecam trovata automaticamente\':(c.layout_used==="blur"&&c.facecam_detected===false?\'<br>Facecam non trovata: layout sfocato\':""))\n+(rs?\'<br>\'+esc(rs):"")+\'</div>\'\n+(c.hashtags?\'<div class="tags">\'+esc(c.hashtags)+\'</div>\':"")\n+\'<div class="row"><a class="dl" href="\'+esc(c.download_url)+\'" download>Scarica MP4</a>\'\n+\'<button class="copy" type="button" data-copy="\'+esc(title+(c.hashtags?" "+c.hashtags:""))+\'">Copia titolo</button></div></article>\'}\nfunction renderClips(){const sorted=[...allClips].sort((a,b)=>$("sort").value==="time"?(a.peak_time-b.peak_time):(b.score-a.score));\n$("results").innerHTML=sorted.map(clipCard).join("");\ndocument.querySelectorAll("[data-copy]").forEach(b=>b.onclick=async()=>{try{await navigator.clipboard.writeText(b.dataset.copy);b.textContent="Copiato ✓"}catch(e){b.textContent="Copia non riuscita"}setTimeout(()=>b.textContent="Copia titolo",1800)})}\n$("sort").onchange=renderClips;\nfunction show(j,partial){allClips=j.clips||[];$("results-head").style.display="flex";\n$("rt").textContent=partial?allClips.length+" clip già pronte (altre in arrivo…)":allClips.length+" clip trovate";\n$("zip").href="/api/jobs/"+j.id+"/download.zip";$("zip").style.display=allClips.length?"inline-block":"none";\nconst sig=allClips.map(c=>c.filename||c.download_url).join("|");if(sig!==lastClipSig){lastClipSig=sig;renderClips()}}\nfunction finishBtn(){$("go").disabled=false;$("go").textContent="Crea le clip";if(typeof updateEstimate==="function")updateEstimate()}\nasync function poll(id){try{const r=await fetch("/api/jobs/"+id,{cache:"no-store"}),d=await r.json();\nif(r.status===404){clearInterval(timer);finishBtn();\nst("Questo progetto non è più disponibile. Puoi crearne uno nuovo qui sopra.","err");return}\nif(!r.ok||!d.ok)throw Error(d.error||("HTTP "+r.status));\npollFails=0;const j=d.job,el=Math.round((Date.now()-started)/1000);prog(j.progress);paintPhases(j);\nif(j.clips&&j.clips.length)show(j,j.status!=="done");\nif(j.status==="done"){clearInterval(timer);finishBtn();prog(100);\nst("✅ Fatto: "+j.clips.length+" clip pronte"+(j.locked_clips?" · 🔒 altre "+j.locked_clips+" clip trovate oltre il limite del piano: Creator le sblocca tutte":"")+". Le trovi anche in Progetti precedenti.","ok");\nif(window.loadMyJobs)loadMyJobs();$("results-head").scrollIntoView({behavior:"smooth"});return}\nif(j.status==="error"){clearInterval(timer);finishBtn();st("❌ "+(j.error||j.message),"err");return}\nst(""+j.message+" · "+j.progress+"% · tempo trascorso "+fmt(el)+"\\nPuoi lasciare la pagina aperta: le clip pronte compaiono qui sotto e puoi scaricarle subito.")}\ncatch(e){pollFails++;st("⚠️ Connessione momentaneamente persa. Riprovo automaticamente… ("+pollFails+")")}}\nfunction startPolling(id,createdAt){currentJob=id;started=createdAt||Date.now();\nclearInterval(timer);timer=setInterval(()=>poll(id),3000);poll(id)}\nasync function uploadChunked(file){\nconst CHUNK=4*1024*1024,total=Math.max(1,Math.ceil(file.size/CHUNK));\nconst sleep=ms=>new Promise(r=>setTimeout(r,ms));\nasync function call(url,opts,what){\n  let lastErr=null;\n  for(let attempt=1;attempt<=3;attempt++){\n    try{\n      const r=await fetch(url,opts),d=await r.json().catch(()=>({}));\n      if(r.ok&&d.ok)return d;\n      const err=Error(d.error||("HTTP "+r.status));err.status=r.status;\n      if(r.status>=400&&r.status<500&&r.status!==408&&r.status!==429)throw err;\n      lastErr=err;\n    }catch(e){if(e.status&&e.status>=400&&e.status<500&&e.status!==408&&e.status!==429)throw e;lastErr=e}\n    if(attempt<3){st("Connessione instabile: riprovo "+what+" automaticamente… ("+attempt+"/3)");await sleep(attempt*1500)}\n  }\n  throw lastErr||Error("Caricamento non riuscito.");\n}\nconst init=await call("/api/uploads/init",{method:"POST",headers:{"Content-Type":"application/json"},\n  body:JSON.stringify({filename:file.name,size:file.size,layout:$("layout").value,sublang:$("sublang").value,project_title:($("projecttitle")?$("projecttitle").value.trim():""),duration_seconds:(window._fileDurationSec||null)})},"l\'avvio del caricamento");\nconst uid=init.upload_id;\nfor(let i=0;i<total;i++){\n  const blob=file.slice(i*CHUNK,Math.min(file.size,(i+1)*CHUNK));\n  let lastErr=null,done=false;\n  for(let attempt=1;attempt<=3&&!done;attempt++){\n    try{\n      await new Promise((res,rej)=>{const x=new XMLHttpRequest();\n        x.open("POST","/api/uploads/"+uid+"/chunk?index="+i);\n        x.timeout=180000;\n        x.upload.onprogress=e=>{if(e.lengthComputable){const loaded=i*CHUNK+e.loaded;\n          const p=Math.min(100,Math.round(100*loaded/file.size));\n          prog(Math.max(2,p/3));st("Carico il file sul server… "+p+"% (pezzo "+(i+1)+"/"+total+")")}};\n        x.onload=()=>{try{const j=JSON.parse(x.responseText);\n          if(x.status>=200&&x.status<300&&j.ok)res(j);\n          else{const err=Error(j.error||("HTTP "+x.status));err.status=x.status;rej(err)}}\n          catch(e){const err=Error("HTTP "+x.status);err.status=x.status;rej(err)}};\n        x.onerror=()=>rej(Error("Connessione persa."));\n        x.ontimeout=()=>rej(Error("Connessione lenta."));\n        x.send(blob)});\n      done=true;\n    }catch(e){\n      if(e.status&&e.status>=400&&e.status<500&&e.status!==408&&e.status!==429)throw e;\n      lastErr=e;\n      if(attempt<3){st("Connessione instabile: riprovo il pezzo "+(i+1)+"/"+total+" senza ricaricare tutto… ("+attempt+"/3)");\n        await sleep(attempt*1500)}\n    }\n  }\n  if(!done)throw Error("Caricamento interrotto al pezzo "+(i+1)+"/"+total+". Controlla la connessione e riprova: "+(lastErr?lastErr.message:""));\n  const p=Math.round(100*Math.min(file.size,(i+1)*CHUNK)/file.size);\n  prog(Math.max(2,p/3));st("Carico il file sul server… "+p+"% (pezzo "+(i+1)+"/"+total+")");\n}\nreturn await call("/api/uploads/"+uid+"/finish",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"},"l\'avvio del lavoro");\n}\n$("go").onclick=async()=>{const file=fileInput.files[0]; if(!file)return st("Scegli o trascina un file video.","err");\n{const a=window._account;const dur=window._fileDurationSec;const cost=dur?Math.max(3,Math.ceil(dur/60)):null;\n if(a&&!a.owner&&a.logged_in&&(a.clips_left||0)<=0){updateEstimate();return st("Hai finito le clip di questo mese. Passa a Creator.","err")}\n if(a&&!a.owner&&a.logged_in&&cost&&cost>a.credits_left){updateEstimate();\n  return st("Ti mancano "+(cost-a.credits_left)+" crediti. Questo video ne costa "+cost+", te ne restano "+a.credits_left+". Passa a Creator.","err")}}\n$("go").disabled=true;$("go").textContent="Lavoro in corso…";allClips=[];lastClipSig="";skeletons(3);prog(2);paintPhases({status:"downloading",message:""});\ntry{st("Carico il file sul server… 0%");const d=await uploadChunked(file);\nst("Lavoro avviato. Analizzo il video e preparo le clip…");startPolling(d.job.id)}\ncatch(e){finishBtn();$("results").innerHTML="";$("results-head").style.display="none";st("❌ "+e.message,"err")}};\ntry{localStorage.removeItem("clipforge_job")}catch(e){}\n\n// --- V12 calendario pubblicazioni ---\nlet calPlan=[],calJob=null,calSig="",calSaveTimer=null;\nconst calKey=()=>"clipforge_plan_"+(calJob||"");\nfunction calTomorrow(){const d=new Date(Date.now()+864e5);\ntry{return new Intl.DateTimeFormat("en-CA",{timeZone:"Europe/Rome"}).format(d)}catch(e){return d.toISOString().slice(0,10)}}\nfunction calAddDays(iso,n){const d=new Date(iso+"T12:00:00Z");d.setUTCDate(d.getUTCDate()+n);return d.toISOString().slice(0,10)}\nfunction calSlots(){return["18:30","21:00"]}\nfunction calDesc(t,h,d){let s=(d||"").trim();if(!s)s=((t||"")+"\\n\\n"+(h||"")).trim();\nif(h&&s.indexOf(h)<0)s=(s+"\\n\\n"+h).trim();if(!/#shorts/i.test(s))s=(s+" #Shorts").trim();return s}\nfunction calStatus(e){if(e.youtube_id)return["Programmata \\u2713","ok"];const s=String(e.youtube_status||"");\nif(s==="programmata"||s==="pubblicata")return["Programmata \\u2713","ok"];\nif(s.indexOf("in corso")>=0)return["Programmazione in corso\\u2026",""];if(s.indexOf("errore")===0)return[s,"err"];return["",""]}\nfunction calAuto(saved){const per=2,slots=calSlots();\nconst start=calTomorrow();\nconst old={};(saved||calPlan||[]).forEach(e=>old[e.filename]=e);\nconst sorted=[...allClips].sort((a,b)=>((b.score_raw??b.score)||0)-((a.score_raw??a.score)||0)||(a.peak_time||0)-(b.peak_time||0));\ncalPlan=sorted.map((c,i)=>{const e=old[c.filename]||{};return{filename:c.filename,\ndate:e.date||calAddDays(start,Math.floor(i/per)),time:e.time||slots[i%per],\ntitle:e.title||c.title||("Momento forte #"+(i+1)),hashtags:e.hashtags??(c.hashtags||""),description:calDesc(c.title||"",e.hashtags??(c.hashtags||""),e.description),selected:e.selected!==false,\nscore:c.score||0,published:!!e.published,youtube_id:e.youtube_id||"",youtube_status:e.youtube_status||"",poster_url:c.poster_url||null,download_url:c.download_url}});\ncalRender();calSave(true)}\nfunction calMerge(saved){const by={};(saved||[]).forEach(e=>by[e.filename]=e);\nconst missing=allClips.filter(c=>!by[c.filename]);\n// V15: le clip arrivano una alla volta. Un piano salvato parziale non\n// deve assegnare a tutte le nuove la stessa data: ricalcola le date\n// secondo clip/giorno, conservando titoli/pubblicata gia\' modificati.\nif(!saved||!saved.length||missing.length){calAuto(saved||[]);return}\ncalPlan=allClips.map(c=>{const e=by[c.filename]||{};\nreturn{filename:c.filename,date:e.date||calTomorrow(),time:e.time||"18:30",\ntitle:e.title||c.title||"",hashtags:e.hashtags??(c.hashtags||""),description:calDesc(c.title||"",e.hashtags??(c.hashtags||""),e.description),selected:e.selected!==false,score:c.score||0,\npublished:!!e.published,youtube_id:e.youtube_id||"",youtube_status:e.youtube_status||"",poster_url:c.poster_url||null,download_url:c.download_url}})\n.sort((a,b)=>(a.date+a.time).localeCompare(b.date+b.time)||b.score-a.score);\ncalRender()}\nfunction calRender(){$("calendario").style.display=calPlan.length?"block":"none";\n$("cal-list").innerHTML=calPlan.map((e,i)=>{const st=calStatus(e);return(\n\'<article class="cal-row\'+(e.youtube_id?" done":"")+\'">\'\n+(e.poster_url?\'<img alt="" src="\'+esc(e.poster_url)+\'">\':\'<img alt="">\')\n+\'<div><div class="cal-fields">\'\n+\'<div><label for="ct\'+i+\'">Titolo \\u00b7 \'+esc(e.score)+\'/100</label>\'\n+\'<input type="text" id="ct\'+i+\'" maxlength="120" data-f="title" data-i="\'+i+\'" value="\'+esc(e.title)+\'"></div>\'\n+\'<div><label for="cdesc\'+i+\'">Descrizione</label>\'\n+\'<textarea id="cdesc\'+i+\'" maxlength="4900" data-f="description" data-i="\'+i+\'">\'+esc(e.description||"")+\'</textarea></div>\'\n+\'</div><div class="cal-when">\'\n+\'<input type="date" aria-label="Data" data-f="date" data-i="\'+i+\'" value="\'+esc(e.date)+\'">\'\n+\'<input type="time" aria-label="Ora" data-f="time" data-i="\'+i+\'" value="\'+esc(e.time)+\'">\'\n+\'<span class="cal-links">\'\n+(st[0]?\'<span class="cal-status \'+st[1]+\'">\'+esc(st[0])+\'</span>\':"")\n+(e.youtube_id?\'<a class="btn" href="https://youtube.com/shorts/\'+esc(e.youtube_id)+\'" target="_blank" rel="noopener">Vedi su YouTube</a>\'\n:\'<button class="btn primary" type="button" data-calpub="\'+i+\'">Programma</button>\')\n+\'</span></div></div></article>\')}).join("");\ndocument.querySelectorAll("#cal-list [data-f]").forEach(el=>el.addEventListener("change",()=>{\nconst e=calPlan[+el.dataset.i];if(!e)return;\ne[el.dataset.f]=el.value;calSave()}));\ndocument.querySelectorAll("[data-calpub]").forEach(b=>b.onclick=()=>{\nconst e=calPlan[+b.dataset.calpub];if(e&&window.ytPublish)window.ytPublish([e.filename])})}\nasync function calSave(now){if(!calJob)return;\nclearTimeout(calSaveTimer);\nconst send=async()=>{try{const r=await fetch("/api/jobs/"+calJob+"/schedule",\n{method:"POST",headers:{"Content-Type":"application/json"},\nbody:JSON.stringify({schedule:calPlan})});\nif(r.ok){const d=await r.json().catch(()=>null);\nif(d&&d.schedule)calMergeServer(d.schedule)}}catch(e){}};\nif(now)return send();calSaveTimer=setTimeout(send,700)}\nfunction calMergeServer(serverPlan){const by={};(serverPlan||[]).forEach(e=>by[e.filename]=e);\nlet changed=false;calPlan.forEach(e=>{const s=by[e.filename];if(!s)return;\nif(s.youtube_id&&!e.youtube_id){e.youtube_id=s.youtube_id;changed=true}\nif(s.youtube_status&&s.youtube_status!==e.youtube_status&&(s.youtube_id||String(e.youtube_status||"").indexOf("in corso")>=0||!e.youtube_status)){e.youtube_status=s.youtube_status;changed=true}\nif(s.published)e.published=true});\nif(changed){calRender()}\nreturn changed}\nasync function calRefresh(){if(!calJob)return false;\ntry{const r=await fetch("/api/jobs/"+calJob+"/schedule",{cache:"no-store"});\nconst d=await r.json();if(r.ok&&d.ok&&d.schedule)return calMergeServer(d.schedule)}catch(e){}\nreturn false}\nasync function calInit(){if(!currentJob||!allClips.length)return;\nconst sig=currentJob+"|"+allClips.map(c=>c.filename).join("|");\nif(sig===calSig)return;calSig=sig;calJob=currentJob;\nlet local=null,server=null;\ntry{const r=await fetch("/api/jobs/"+calJob+"/schedule",{cache:"no-store"});\nconst d=await r.json();if(r.ok&&d.ok)server=d.schedule}catch(e){}\nif(server&&server.length){const lb={};(local||[]).forEach(e=>lb[e.filename]=e);\nserver.forEach(e=>{const l=lb[e.filename];if(l&&!e.youtube_id){\ne.title=l.title||e.title;e.description=l.description||e.description;\ne.date=l.date||e.date;e.time=l.time||e.time}});\ncalMerge(server)}else calMerge(local);\nif(calPlan.some(e=>!e.youtube_id&&String(e.youtube_status||"").indexOf("in corso")>=0)){\nlet n=0;const iv=setInterval(async()=>{n++;await calRefresh();\nif(n>40||!calPlan.some(e=>!e.youtube_id&&String(e.youtube_status||"").indexOf("in corso")>=0))clearInterval(iv)},3000)}}\nsetInterval(calInit,1000);\n\n// --- V14 crediti / piani / owner ---\n(function(){\nlet cid=localStorage.getItem("clipforge_id");\nif(!cid){cid=(crypto.randomUUID?crypto.randomUUID():"id-"+Date.now()+"-"+Math.random().toString(16).slice(2));localStorage.setItem("clipforge_id",cid)}\ndocument.cookie="cf_id="+encodeURIComponent(cid)+"; path=/; max-age=31536000; SameSite=Lax";\nlocalStorage.removeItem("clipforge_owner");localStorage.removeItem("clipforge_job");\nlet ownerToken="";window.__cfSetOwnerToken=function(t){ownerToken=t||""};window.__cfClearOwnerToken=function(){ownerToken=""};\nconst origFetch=window.fetch.bind(window);\nwindow.fetch=async function(u,o){o=o||{};const url=String(u);\nif(url.startsWith("/api/")){o.headers=Object.assign({},o.headers||{},{"X-ClipForge-Id":cid});if(ownerToken)o.headers["X-Owner-Token"]=ownerToken}\nconst r=await origFetch(u,o);\nif(r.status===401){try{const d=await r.clone().json();if(d.code==="login_required")showUpsell(d.error)}catch(e){}} if(r.status===402){try{const d=await r.clone().json();showUpsell(d.error)}catch(e){}}\nreturn r};\nconst origOpen=XMLHttpRequest.prototype.open,origSend=XMLHttpRequest.prototype.send;\nXMLHttpRequest.prototype.open=function(m,u){this._cfUrl=String(u);return origOpen.apply(this,arguments)};\nXMLHttpRequest.prototype.send=function(b){if((this._cfUrl||"").startsWith("/api/")){\ntry{this.setRequestHeader("X-ClipForge-Id",cid);if(ownerToken)this.setRequestHeader("X-Owner-Token",ownerToken)}catch(e){}}\nreturn origSend.call(this,b)};\nfunction showUpsell(msg){const t=$("upsell-text"),m=$("upsell");if(!t||!m)return;\nt.textContent=msg||"Hai raggiunto un limite del piano Free.";m.classList.add("open")}\nwindow.showUpsell=showUpsell;\nif($("upsell-close"))$("upsell-close").onclick=()=>$("upsell").classList.remove("open");\nif($("upsell-go"))$("upsell-go").onclick=()=>$("upsell").classList.remove("open");\n// Barra crediti nello studio\nconst bar=document.createElement("div");bar.className="credits";bar.id="credits";\nbar.innerHTML="Carico i tuoi crediti…";\ndocument.querySelector(".studio .sub").after(bar);\nconst mj=document.createElement("div");mj.className="myjobs";mj.id="myjobs";bar.after(mj);\nwindow.loadMyJobs=async function(){try{const r=await fetch("/api/jobs/mine",{cache:"no-store"});const d=await r.json();\nif(!d.jobs||!d.jobs.length){mj.innerHTML="";return}\nconst fmtD=t=>new Date(t*1000).toLocaleDateString("it-IT",{day:"numeric",month:"short",year:"numeric"});\nconst stL=s=>({done:"Pronto",error:"Non riuscito",queued:"In coda",analyzing:"Analisi",rendering:"Creazione clip",downloading:"Caricamento"}[s]||s);\nmj.innerHTML="<h3 style=\'margin:18px 0 8px\'>Progetti precedenti</h3>"+d.jobs.map(function(j){\nreturn "<div style=\'display:flex;gap:10px;align-items:center;justify-content:space-between;border:1px solid var(--line);border-radius:12px;padding:12px 14px;margin:8px 0;background:#fffdf8\'>"\n+"<div><b>"+esc(j.project_title||"Progetto senza titolo")+"</b><div class=\'meta\'>"+fmtD(j.created_at)+" · "+esc(stL(j.status))+" · "+j.clips+" clip · scade il "+fmtD(j.expires_at)+"</div></div>"\n+"<span style=\'display:flex;gap:8px\'><button class=\'btn primary\' type=\'button\' data-open=\'"+j.id+"\'>Apri</button>"\n+"<button class=\'btn\' type=\'button\' data-del=\'"+j.id+"\'>Elimina</button></span></div>"}).join("");\nmj.querySelectorAll("[data-open]").forEach(function(b){b.onclick=async function(){\ntry{const r=await fetch("/api/jobs/"+b.dataset.open,{cache:"no-store"});const d=await r.json();\nif(!r.ok||!d.ok)throw Error(d.error||"Progetto non disponibile.");\nconst j=d.job;currentJob=j.id;started=j.created_at*1000;lastClipSig="";\nshow(j,j.status!=="done");$("rt").textContent=j.project_title||"Le clip";\nif(["queued","downloading","analyzing","rendering"].indexOf(j.status)>=0){$("go").disabled=true;$("go").textContent="Lavoro in corso…";startPolling(j.id,started)}\nelse{prog(100);st("✅ "+(j.project_title||"Progetto")+" · "+j.clips.length+" clip pronte.","ok")}\n$("results-head").scrollIntoView({behavior:"smooth"})}catch(e){st("❌ "+e.message,"err")}}});\nmj.querySelectorAll("[data-del]").forEach(function(b){b.onclick=async function(){\nif(!confirm("Eliminare questo progetto e le sue clip?"))return;\ntry{const r=await fetch("/api/jobs/"+b.dataset.del+"/delete",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"});\nconst d=await r.json().catch(()=>({}));if(!r.ok||!d.ok)throw Error(d.error||"Eliminazione non riuscita.");\nif(currentJob===b.dataset.del){currentJob=null;allClips=[];$("results").innerHTML="";$("results-head").style.display="none"}\nloadMyJobs()}catch(e){st("❌ "+e.message,"err")}}})}catch(e){}};\nconst est=document.createElement("div");est.className="estimate";est.id="estimate";\n$("go").after(est);\nasync function loadAccount(){try{const r=await fetch("/api/account",{cache:"no-store"});\nconst d=await r.json();const a=d.account;window._account=a;\nconst ab=$("authbox");\nif(!a.owner&&!a.logged_in){\n bar.className="credits";\n bar.innerHTML="<span><b>Accedi per iniziare.</b> Crediti e clip restano tuoi su ogni dispositivo.<br><small>Accedendo accetti i <a href=\'/termini\'>Termini di servizio</a> e la <a href=\'/privacy\'>Privacy</a>.</small></span><a class=\'googlebtn\' href=\'/api/auth/login\'>Accedi con Google</a>";\n if(ab)ab.innerHTML="<a class=\'btn primary\' href=\'/api/auth/login\'>Accedi con Google</a>";\n const go=$("go");if(go){go.disabled=true;go.textContent="Accedi con Google per iniziare"}\n const fi=$("file");if(fi)fi.disabled=true;\n}\nelse{\n const go=$("go");if(go&&go.textContent.indexOf("Accedi")===0){go.disabled=false;go.textContent="Crea le clip"}\n const fi=$("file");if(fi)fi.disabled=false;\n if(ab&&a.user){ab.innerHTML=(a.user.picture?"<img src=\'"+esc(a.user.picture)+"\' alt=\'\'> ":"")+"<span>"+esc(a.user.name||a.user.email||"")+"</span> <button class=\'btn\' type=\'button\' id=\'authlogout\'>Esci</button> <button class=\'btn\' type=\'button\' id=\'authdelete\' title=\'Elimina account e dati\'>Elimina account</button>";\n  const lo=$("authlogout");if(lo)lo.onclick=async()=>{try{await fetch("/api/auth/logout",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"})}catch(e){}location.reload()};\n  const del=$("authdelete");if(del)del.onclick=async()=>{if(!confirm("Eliminare il tuo account? Progetti, clip e dati personali verranno cancellati per sempre."))return;if(!confirm("Sei sicuro? Non si pu\\u00f2 annullare."))return;try{const r=await fetch("/api/auth/delete-account",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({confirm:true})});const d=await r.json().catch(()=>({}));if(!r.ok||!d.ok)throw new Error(d.error||"Eliminazione non riuscita.");alert("Account eliminato.");location.reload()}catch(e){alert(e.message)}};}\n else if(ab&&a.owner){ab.innerHTML="<span>Proprietario</span>"}\n if(a.logged_in||a.owner)loadMyJobs();\nif(window.__cfOwnerPanelSync)window.__cfOwnerPanelSync(!!a.owner);\n}\nif(a.owner){bar.className="credits";bar.innerHTML="👑 <b>Proprietario illimitato attivo</b><span>Crediti illimitati, ZIP, calendario completo e priorità attivi.</span> <button class=\'btn primary\' type=\'button\' id=\'ownerpanelbtn\'>Pannello proprietario</button> <button class=\'btn\' type=\'button\' id=\'ownerlogout\'>Esci</button>";\nconst opb=$("ownerpanelbtn");if(opb)opb.onclick=()=>{if(window.__cfOpenOwnerPanel)window.__cfOpenOwnerPanel()};\nconst ol=$("ownerlogout");if(ol)ol.onclick=async()=>{window.__cfClearOwnerToken();try{await fetch("/api/owner/logout",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"})}catch(e){}loadAccount();loadMyJobs()};\nconst om=$("ownermsg");if(om)om.textContent="✓ Proprietario illimitato attivo"}\nelse if(a.logged_in){const pct=a.credits_total?Math.round(100*a.credits_left/a.credits_total):0;\nbar.className="credits"+(pct<=20?" low":"");\nbar.innerHTML=(a.user?"<span>"+(a.user.picture?"<img src=\'"+esc(a.user.picture)+"\' alt=\'\' style=\'width:26px;height:26px;border-radius:50%;vertical-align:middle\'> ":"")+"<b>"+esc(a.user.name||"")+"</b> "+esc(a.user.email||"")+"</span>":"")+"<span>🪙 Piano <b>"+esc(a.plan_name)+"</b></span><span class=\'bar2\'><i style=\'width:"+pct+"%\'></i></span>"\n+"<span><b>"+a.credits_left+"</b> / "+a.credits_total+" crediti"+" rimasti questo mese"+" · <b>"+a.clips_left+"</b> clip rimaste</span>"\n+(a.subscription&&a.subscription.has_customer?"<button class=\'btn\' type=\'button\' id=\'billingportal\'>Gestisci abbonamento</button>":"")+(a.subscription&&a.subscription.cancel_at_period_end?"<span>Abbonamento in cancellazione: piano attivo fino a fine periodo pagato.</span>":"")+(pct<=20&&a.plan==="free"?"<a class=\'btn primary\' href=\'#piani\'>Passa a Creator</a>":"");const bp=$("billingportal");if(bp)bp.onclick=async()=>{bp.disabled=true;try{const r=await fetch("/api/billing/portal",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"});const d=await r.json().catch(()=>({}));if(r.ok&&d.url)location.href=d.url;else{alert(d.error||"Portale non disponibile.");bp.disabled=false}}catch(e){alert("Portale non disponibile. Riprova.");bp.disabled=false}}}\nupdateEstimate()}catch(e){bar.textContent="Crediti non caricati: ricarica la pagina."}}\nfunction updateEstimate(){const a=window._account;const fc=$("filecost");const dur=window._fileDurationSec;\nconst mins=dur?Math.max(1,Math.round(dur/60)):null;const cost=dur?Math.max(3,Math.ceil(dur/60)):null;\nconst go=$("go");const busy=go&&go.textContent.indexOf("Lavoro in corso")===0;\nfunction setGo(blocked,label){if(!go||busy)return;if(!a||(!a.owner&&!a.logged_in))return;\n if(blocked){go.disabled=true;go.textContent=label}\n else if(go.textContent!=="Crea le clip"){go.disabled=false;go.textContent="Crea le clip"}\n else go.disabled=false}\nif(a&&a.owner){if(fc)fc.innerHTML="";est.innerHTML="";setGo(false);return}\nif(!a||!a.logged_in){if(fc)fc.innerHTML="<b>1 credito = 1 minuto di video.</b>";est.innerHTML="";return}\nest.innerHTML="";\nif((a.clips_left||0)<=0){if(fc)fc.innerHTML="<b>Hai finito le clip di questo mese.</b> <a href=\'#piani\'>Passa a Creator</a>";setGo(true,"Clip finite");return}\nif(cost&&cost>a.credits_left){const missing=cost-a.credits_left;\n if(fc)fc.innerHTML="<b>Ti mancano "+missing+" crediti.</b> Questo video ne costa "+cost+", te ne restano "+a.credits_left+". <a href=\'#piani\'>Passa a Creator</a>";\n setGo(true,"Crediti insufficienti");return}\nif(cost){if(fc)fc.innerHTML="<b>"+mins+" minuti = "+cost+" crediti.</b> Te ne restano "+a.credits_left+", dopo questo video "+(a.credits_left-cost)+"."}\nelse if(fc)fc.innerHTML="<b>1 credito = 1 minuto di video.</b> Te ne restano "+a.credits_left+".";\nsetGo(false)}\nloadAccount();setInterval(loadAccount,30000);\n// Hero orientata al risultato, senza numeri inventati\nconst heroP=document.querySelector(".hero p");\nif(heroP)heroP.textContent="Carica il video. Momenti forti, streamer inquadrato, sottotitoli pronti. 60 crediti gratis ogni mese. Zero watermark.";\n// Sezione piani completa: confronto, ancoraggio, consigliato, waitlist onesta\nconst piani=$("piani");\nif(piani){piani.innerHTML=`<h2>Piani</h2>\n<div class="plans3"><div class="plan free"><h3>Free</h3><div class="price">€0</div><div class="plan-numbers"><div><b>60</b><span>minuti di video<br>al mese</span></div><div><b>10</b><span>MASSIMO clip<br>al mese</span></div></div><ul class="feat"><li class="off"><span class="xx">✕</span> Solo <b>60 minuti</b> di video al mese</li><li class="on"><span class="ck">✓</span> Massimo <b>10 clip</b> al mese</li><li class="on"><span class="ck">✓</span> Qualità <b>1080p</b>, niente watermark</li><li class="off"><span class="xx">✕</span> Calendario pubblicazioni</li><li class="off"><span class="xx">✕</span> Pubblica da solo su YouTube</li><li class="off"><span class="xx">✕</span> Progetti salvati · solo <b>7 giorni</b></li></ul><a class="btn" href="#studio">Inizia gratis</a></div><div class="plan creator"><h3>Creator</h3><div class="price">€12<small>/mese</small></div><div class="plan-numbers"><div><b>300</b><span>minuti di video<br>al mese</span></div><div><b>45</b><span>MASSIMO clip<br>al mese</span></div></div><ul class="feat"><li class="on"><span class="ck">✓</span> <b>300 minuti</b> di video al mese</li><li class="on"><span class="ck">✓</span> Massimo <b>45 clip</b> al mese</li><li class="on"><span class="ck">✓</span> Qualità <b>1080p</b>, niente watermark</li><li class="on"><span class="ck">✓</span> Calendario pubblicazioni</li><li class="off"><span class="xx">✕</span> Pubblica da solo su YouTube</li><li class="on"><span class="ck">✓</span> Progetti salvati · <b>30 giorni</b></li></ul><button class="btn primary" type="button" data-wait="creator" data-buy="creator">Entra in lista d\'attesa</button></div><div class="plan pro"><span class="tag">IL MIGLIORE</span><h3>Pro</h3><div class="price">€24<small>/mese</small></div><div class="plan-numbers"><div><b>900</b><span>minuti di video<br>al mese</span></div><div><b>120</b><span>MASSIMO clip<br>al mese</span></div></div><ul class="feat"><li class="on"><span class="ck">✓</span> <b>900 minuti</b> di video al mese</li><li class="on"><span class="ck">✓</span> Massimo <b>120 clip</b> al mese</li><li class="on"><span class="ck">✓</span> Qualità <b>4K</b>, niente watermark</li><li class="on"><span class="ck">✓</span> Calendario pubblicazioni</li><li class="on"><span class="ck">✓</span> Pubblica da solo su YouTube, data e ora scelte da te</li><li class="on"><span class="ck">✓</span> Progetti salvati · <b>90 giorni</b></li></ul><button class="btn primary" type="button" data-wait="pro" data-buy="pro">Entra in lista d\'attesa</button></div></div>\n<div class="cal-msg" id="billingmsg" role="status" aria-live="polite" style="text-align:center;margin-top:22px"></div><p class="lead" id="waitlead" style="margin-top:22px">Pagamenti in arrivo. Lascia l\'email: ti avvisiamo al lancio.</p>\n<form class="wait" id="waitform">\n <input type="email" id="waitemail" placeholder="La tua email" autocomplete="email" required>\n <button class="btn primary" type="submit">Avvisami al lancio</button>\n</form>\n<div class="cal-msg" id="waitmsg" role="status" aria-live="polite" style="text-align:center"></div>`;\nlet waitPlan="creator";\nfunction billingSync(){const a=window._account;const msg=$("billingmsg");\ndocument.querySelectorAll("[data-buy]").forEach(b=>{const plan=b.dataset.buy;\nconst name=plan==="creator"?"Creator":"Pro";\nif(a&&a.owner){b.textContent="Proprietario illimitato";b.disabled=true}\nelse if(a&&a.billing_enabled&&a.logged_in){\n if(a.plan===plan){b.textContent="Piano attuale";b.disabled=true}\n else if(a.subscription&&a.subscription.active){b.textContent="Gestisci abbonamento";b.disabled=false}\n else{b.textContent="Passa a "+name;b.disabled=false}}\nelse if(a&&a.billing_enabled&&!a.logged_in){b.textContent="Accedi con Google";b.disabled=false}\nelse{b.textContent="Entra in lista d\'attesa";b.disabled=false}});\nconst wl=$("waitlead"),wf=$("waitform");\nif(a&&a.billing_enabled){if(wl)wl.style.display="none";if(wf)wf.style.display="none";\nif(msg&&!msg.textContent)msg.textContent=a.billing_mode==="test"?"Pagamenti in modalità test: nessun soldo vero.":"Pagamento sicuro con Stripe. Rinnovo mensile, cancelli quando vuoi."}\nelse{if(wl)wl.style.display="";if(wf)wf.style.display=""}}\nsetInterval(billingSync,1000);billingSync();\ndocument.querySelectorAll("[data-wait]").forEach(b=>b.onclick=async()=>{const a=window._account;\nif(a&&a.billing_enabled){\n if(a.owner)return;\n if(!a.logged_in){location.href="/api/auth/login";return}\n const msg=$("billingmsg");b.disabled=true;\n const endpoint=(a.subscription&&a.subscription.active)?"/api/billing/portal":"/api/billing/checkout";\n if(msg)msg.textContent="Ti porto alla pagina sicura di Stripe…";\n try{const r=await fetch(endpoint,{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({plan:b.dataset.buy})});\n const d=await r.json().catch(()=>({}));\n if(r.ok&&d.url){location.href=d.url;return}\n if(msg)msg.textContent=d.error||"Pagamento non partito. Nessun addebito: riprova."}\n catch(e){if(msg)msg.textContent="Pagamento non partito. Nessun addebito: riprova."}\n b.disabled=false;billingSync();return}\nwaitPlan=b.dataset.wait;\n$("waitemail").focus();$("waitmsg").textContent="Piano scelto: "+waitPlan+". Lascia l\'email per essere avvisato."});\n// Ritorno da Stripe Checkout: il piano si attiva solo col webhook,\n// quindi qui diciamo "in corso" e controlliamo l\'account.\n(function(){const q=new URLSearchParams(location.search);const v=q.get("billing");\nif(!v)return;const msg=$("billingmsg");\nif(v==="cancel"){if(msg)msg.textContent="Pagamento annullato. Nessun addebito.";return}\nif(v!=="success")return;\nif(msg)msg.textContent="Pagamento ricevuto, attivazione in corso…";\nlet tries=0;const iv=setInterval(async()=>{tries++;\ntry{await loadAccount();const a=window._account;\nif(a&&(a.plan==="creator"||a.plan==="pro")){clearInterval(iv);\nif(msg)msg.textContent="Piano "+a.plan_name+" attivo. Crediti aggiornati.";billingSync();return}}catch(e){}\nif(tries>=15){clearInterval(iv);\nif(msg)msg.textContent="Pagamento ricevuto. Se il piano non compare tra un minuto, ricarica la pagina."}},2000)})();\n$("waitform").onsubmit=async e=>{e.preventDefault();\ntry{const r=await fetch("/api/waitlist",{method:"POST",headers:{"Content-Type":"application/json"},\nbody:JSON.stringify({email:$("waitemail").value,plan:waitPlan})});\nconst d=await r.json();$("waitmsg").textContent=d.message||d.error||"Fatto."}\ncatch(err){$("waitmsg").textContent="Non riuscito: riprova tra poco."}}}\n// V33 accesso proprietario nascosto: 3 clic di fila sul logo ClipForge\n// aprono il popup del codice. Nessun campo visibile in pagina.\n// Il codice vale solo per questa sessione (server V32, invariato).\nconst omodal=document.createElement("div");omodal.className="ownermodal";omodal.id="ownermodal";\nomodal.innerHTML="<div class=\'ownercard\' role=\'dialog\' aria-modal=\'true\' aria-label=\'Accesso proprietario\'>"\n+"<h3>Accesso proprietario</h3><p>Inserisci il codice. Va reinserito ogni volta che apri il sito.</p>"\n+"<input type=\'password\' id=\'ownerkey\' placeholder=\'Codice proprietario\' autocomplete=\'off\' autocapitalize=\'none\' autocorrect=\'off\' spellcheck=\'false\'>"\n+"<div class=\'row\'><button class=\'btn primary\' type=\'button\' id=\'ownersave\'>Attiva illimitato</button>"\n+"<button class=\'btn\' type=\'button\' id=\'ownerclose\'>Chiudi</button></div>"\n+"<span id=\'ownermsg\' role=\'status\' aria-live=\'polite\'></span></div>";\ndocument.body.appendChild(omodal);\nfunction closeOwner(){omodal.classList.remove("open");$("ownerkey").value=""}\n$("ownerclose").onclick=closeOwner;\nomodal.addEventListener("click",e=>{if(e.target===omodal)closeOwner()});\ndocument.addEventListener("keydown",e=>{if(e.key==="Escape")closeOwner()});\nlet logoClicks=0,logoTimer=null;\nconst logoEl=document.querySelector(".logo");\nif(logoEl)logoEl.addEventListener("click",()=>{\nlogoClicks++;clearTimeout(logoTimer);\nlogoTimer=setTimeout(()=>{logoClicks=0},1200);\nif(logoClicks>=3){logoClicks=0;omodal.classList.add("open");\nsetTimeout(()=>$("ownerkey").focus(),50)}});\n$("ownerkey").addEventListener("keydown",e=>{if(e.key==="Enter"){e.preventDefault();$("ownersave").click()}});\n$("ownersave").onclick=async()=>{const k=$("ownerkey").value.trim();\nif(!k){$("ownermsg").textContent="Inserisci il codice proprietario.";return}\n$("ownermsg").textContent="Verifico il codice con il server…";\ntry{const r=await fetch("/api/owner/verify",{method:"POST",headers:{"Content-Type":"application/json","X-Owner-Key":k},body:"{}"});\nconst d=await r.json().catch(()=>({}));\nif(r.ok&&d.owner){$("ownerkey").value="";window.__cfSetOwnerToken(d.owner_token||"");localStorage.removeItem("clipforge_owner");\nawait loadAccount();$("ownermsg").textContent="✓ Proprietario illimitato attivo";\nsetTimeout(closeOwner,700)}\nelse{$("ownermsg").textContent="✗ Codice sbagliato: controlla di averlo copiato identico."}}\ncatch(e){$("ownermsg").textContent="✗ Verifica non riuscita: server non raggiungibile, riprova."}};\nloadAccount();\n// ZIP: etichetta premium per Free\nsetInterval(()=>{const z=$("zip");if(z&&window._account&&!window._account.owner&&window._account.plan==="free")\nz.textContent="🔒 ZIP tutte le clip (Creator)";},1200);\n})();\n</script>\n<script>\n(function(){\n"use strict";\nvar reduced=window.matchMedia("(prefers-reduced-motion: reduce)").matches;\n/* HUD ring mirrors progress bar + status */\nvar hud=document.getElementById("hudarc"),pct=document.getElementById("hudpct"),\n    msg=document.getElementById("hudmsg"),bar=document.getElementById("bar"),\n    status=document.getElementById("status"),phaseEl=document.getElementById("hudphase");\nvar PHASES={download:"Caricamento",analyze:"Analisi",facecam:"Facecam",render:"Sottotitoli + clip"};\nfunction syncHud(){\n  if(!bar||!hud)return;\n  var w=parseFloat(bar.style.width)||0;\n  hud.style.strokeDashoffset=String(251-(251*Math.min(100,w)/100));\n  pct.textContent=Math.round(w)+"%";\n  var act=document.querySelector(".phase.active");\n  if(act&&phaseEl)phaseEl.textContent=PHASES[act.getAttribute("data-phase")]||"Elaborazione";\n  if(status&&msg&&status.textContent)msg.textContent=status.textContent;\n}\nif(bar&&window.MutationObserver){\n  new MutationObserver(syncHud).observe(bar,{attributes:true,attributeFilter:["style"]});\n  if(status)new MutationObserver(syncHud).observe(status,{childList:true,characterData:true,subtree:true});\n  setInterval(syncHud,900);\n}\n/* Reveal on scroll */\nvar targets=document.querySelectorAll(".block,.cal,.card,.plan,.faq details");\nif(!reduced&&window.IntersectionObserver){\n  targets.forEach(function(el,i){el.classList.add("reveal");el.style.transitionDelay=(i%3)*70+"ms"});\n  var io=new IntersectionObserver(function(es){es.forEach(function(e){\n    if(e.isIntersecting){e.target.classList.add("in");io.unobserve(e.target)}\n  })},{threshold:.12});\n  targets.forEach(function(el){io.observe(el)});\n}\n/* Tilt + glow follow on cards (fine pointer only) */\nif(!reduced&&window.matchMedia("(pointer:fine)").matches){\n  document.querySelectorAll(".card,.plan").forEach(function(el){\n    el.addEventListener("pointermove",function(e){\n      var r=el.getBoundingClientRect(),x=(e.clientX-r.left)/r.width-.5,y=(e.clientY-r.top)/r.height-.5;\n      el.style.transform="perspective(900px) rotateX("+(-y*5)+"deg) rotateY("+(x*6)+"deg) translateY(-3px)";\n    });\n    el.addEventListener("pointerleave",function(){el.style.transform=""});\n  });\n}\n/* Canvas: particles + perspective grid, throttled, paused offscreen/hidden */\nvar cv=document.getElementById("auracanvas");\nif(cv&&!reduced){\n  var ctx=cv.getContext("2d"),W=0,H=0,pts=[],raf=0,last=0,visible=true;\n  function resize(){\n    var dpr=Math.min(window.devicePixelRatio||1,1.5);\n    W=window.innerWidth;H=window.innerHeight;\n    cv.width=W*dpr;cv.height=H*dpr;ctx.setTransform(dpr,0,0,dpr,0,0);\n    var n=Math.min(70,Math.max(26,Math.floor(W/18)));\n    pts=[];for(var i=0;i<n;i++)pts.push({x:Math.random()*W,y:Math.random()*H,\n      vx:(Math.random()-.5)*.22,vy:(Math.random()-.5)*.22,r:Math.random()*1.7+.5,\n      c:Math.random()<.22?"217,180,95":(Math.random()<.5?"216,188,122":"232,220,195")});\n  }\n  function frame(t){\n    raf=requestAnimationFrame(frame);\n    if(t-last<33||!visible||document.hidden)return;last=t;\n    ctx.clearRect(0,0,W,H);\n    /* grid floor */\n    ctx.strokeStyle="rgba(201,162,75,.10)";ctx.lineWidth=1;\n    var horizon=H*.72;\n    for(var i=0;i<=14;i++){var gx=W/2+(i-7)*W*.16;\n      ctx.beginPath();ctx.moveTo(W/2+(i-7)*36,horizon);ctx.lineTo(gx,H);ctx.stroke();}\n    for(var j=0;j<6;j++){var gy=horizon+Math.pow(j/6,1.8)*(H-horizon);\n      ctx.beginPath();ctx.moveTo(0,gy);ctx.lineTo(W,gy);ctx.stroke();}\n    /* particles + links */\n    for(var a=0;a<pts.length;a++){var p=pts[a];\n      p.x+=p.vx;p.y+=p.vy;\n      if(p.x<0||p.x>W)p.vx*=-1;if(p.y<0||p.y>H)p.vy*=-1;\n      ctx.beginPath();ctx.arc(p.x,p.y,p.r,0,6.283);\n      ctx.fillStyle="rgba("+p.c+",.75)";ctx.fill();\n      for(var b=a+1;b<pts.length;b++){var q=pts[b],dx=p.x-q.x,dy=p.y-q.y,d=dx*dx+dy*dy;\n        if(d<12100){ctx.beginPath();ctx.moveTo(p.x,p.y);ctx.lineTo(q.x,q.y);\n          ctx.strokeStyle="rgba(201,162,75,"+(0.13*(1-d/12100))+")";ctx.stroke();}}\n    }\n  }\n  resize();window.addEventListener("resize",resize);\n  if(window.IntersectionObserver)new IntersectionObserver(function(es){visible=es[0].isIntersecting}).observe(cv);\n  raf=requestAnimationFrame(frame);\n}\n})();\n</script>\n\n<script>\n(function(){\nvar st=document.getElementById("yt-status"),conn=document.getElementById("yt-connect"),\ndisc=document.getElementById("yt-disconnect"),\nsw=document.getElementById("yt-switch"),note=document.getElementById("yt-note"),\ntitle=document.getElementById("yt-title"),avatar=document.getElementById("yt-avatar");\nif(!st)return;\nvar connected=false,configured=false;\nvar q=new URLSearchParams(location.search).get("youtube");\nasync function refresh(){\n try{var r=await fetch("/api/youtube/status",{cache:"no-store"}),d=await r.json(),y=d.youtube||{};\n  configured=!!y.configured;connected=!!y.connected;\n  if(!configured){\n   title.textContent="Il tuo canale YouTube";\n   st.textContent="Collegamento da attivare.";\n   note.textContent="Proprietario: attiva le credenziali Google sul server (guida YouTube), poi ricarica la pagina.";\n   conn.style.display="";conn.style.opacity=".55";disc.style.display="none";sw.style.display="none";avatar.style.display="none";return}\n  note.textContent="";conn.style.opacity="1";\n  if(connected){\n   title.textContent=y.channel_title||"Canale collegato";\n   st.textContent="Collegato \\u2713";\n   if(y.channel_avatar){avatar.src=y.channel_avatar;avatar.style.display="block"}else avatar.style.display="none";\n   conn.style.display="none";disc.style.display="";sw.style.display="";\n  }else{\n   title.textContent="Il tuo canale YouTube";\n   st.textContent="";\n   avatar.style.display="none";\n   conn.style.display="";disc.style.display="none";sw.style.display="none";\n  }\n }catch(e){st.textContent="Stato YouTube non caricato."}\n}\nif(q==="connected")st.textContent="Canale collegato.";\nif(q==="error")st.textContent="Collegamento non riuscito. Riprova.";\nif(q==="setup")st.textContent="Collegamento da attivare.";\nconn.onclick=function(ev){if(!configured){ev.preventDefault();note.textContent="Proprietario: attiva le credenziali Google sul server (guida YouTube), poi ricarica la pagina."}};\nsw.onclick=function(){window.location.href="/api/youtube/connect"};\ndisc.onclick=async function(){await fetch("/api/youtube/disconnect",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"});refresh()};\nwindow.ytPublish=async function(filenames){\n var job=(typeof currentJob!=="undefined")?currentJob:null;\n if(!job){st.textContent="Prima crea le clip.";return}\n if(!connected){st.textContent="Collega prima il tuo canale YouTube.";document.getElementById("ytbox").scrollIntoView({behavior:"smooth"});return}\n var plan=(typeof calPlan!=="undefined")?calPlan:[];\n var chosen=filenames&&filenames.length?plan.filter(function(e){return filenames.indexOf(e.filename)>=0})\n   :plan.filter(function(e){return e.selected!==false&&!e.youtube_id});\n if(!chosen.length){st.textContent="Nessuna clip selezionata da programmare.";return}\n st.textContent="Programmo su YouTube: "+chosen.length+" clip…";\n chosen.forEach(function(e){e.youtube_status="programmazione in corso"});\n if(typeof calRender==="function")calRender();\n try{\n  if(typeof calSave==="function")await calSave(true);\n  var r=await fetch("/api/jobs/"+job+"/publish-youtube",{method:"POST",headers:{"Content-Type":"application/json"},\n   body:JSON.stringify({schedule:plan,filenames:chosen.map(function(e){return e.filename}),\n    made_for_kids:document.getElementById("yt-kids").checked,category_id:"20"})});\n  var d=await r.json().catch(function(){return{}});\n  if(!r.ok){st.textContent=d.error||"Programmazione non partita.";return}\n  st.textContent="Programmazione in corso\\u2026";\n  var names=chosen.map(function(e){return e.filename});var tries=0;\n  var iv=setInterval(async function(){\n   tries++;try{var rr=await fetch("/api/jobs/"+job+"/schedule",{cache:"no-store"}),dd=await rr.json();\n    if(dd.schedule&&typeof calMergeServer==="function")calMergeServer(dd.schedule);\n    var mine=(dd.schedule||[]).filter(function(e){return names.indexOf(e.filename)>=0});\n    var done=mine.filter(function(e){return e.youtube_id}).length;\n    var failed=mine.filter(function(e){return String(e.youtube_status||"").indexOf("errore")===0}).length;\n    if(done>=names.length){clearInterval(iv);st.textContent="Programmata \\u2713"}\n    else if(failed&&done+failed>=names.length){clearInterval(iv);st.textContent="Programmazione non riuscita. Riprova."}\n    else if(tries>100){clearInterval(iv);st.textContent="Controlla lo stato qui sotto."}\n   }catch(e){if(tries>100)clearInterval(iv)}\n  },3000);\n }catch(e){st.textContent="Programmazione non partita. Riprova.";}\n};\nrefresh();\n})();\n</script>\n<script>\n(function(){\nvar reduced=window.matchMedia&&window.matchMedia("(prefers-reduced-motion: reduce)").matches;\n/* kinetic headline */\nvar h1=document.querySelector(".hero h1");\nif(h1&&!reduced){\n  h1.innerHTML=\'<span class="kl"><span>Un video lungo.</span></span><span class="kl"><span><em>Short pronti.</em></span></span><span class="kl"><span>Zero montaggio.</span></span>\';\n}\nvar hero=document.querySelector(".hero");\nif(hero){\n  var gl=document.createElement("div");gl.className="goldline";hero.appendChild(gl);\n  var mq=document.createElement("div");mq.className="marquee";mq.setAttribute("aria-hidden","true");\n  var words="Momenti forti — <b>Facecam automatica</b> — Sottotitoli parola per parola — <b>1080p</b> — Titoli pronti — <b>Programma su YouTube</b> — ";\n  mq.innerHTML=\'<div class="track"><span>\'+words+\'</span><span>\'+words+\'</span></div>\';\n  hero.parentNode.insertBefore(mq,hero.nextSibling);\n}\nif(reduced)return;\n/* gold spotlight follows cursor (desktop) */\nif(window.matchMedia("(pointer:fine)").matches){\n  var spot=document.createElement("div");spot.id="spot";document.body.appendChild(spot);\n  var sx=-999,sy=-999,tx=-999,ty=-999;\n  document.addEventListener("pointermove",function(e){tx=e.clientX;ty=e.clientY});\n  (function loop(){sx+=(tx-sx)*.08;sy+=(ty-sy)*.08;spot.style.left=sx+"px";spot.style.top=sy+"px";requestAnimationFrame(loop)})();\n  /* magnetic buttons */\n  document.querySelectorAll(".cta,.btn.primary,.dl").forEach(function(b){\n    b.addEventListener("pointermove",function(e){var r=b.getBoundingClientRect();var x=e.clientX-r.left-r.width/2,y=e.clientY-r.top-r.height/2;b.style.transform="translate("+(x*.12)+"px,"+(y*.22)+"px)"});\n    b.addEventListener("pointerleave",function(){b.style.transform=""});\n  });\n}\n/* staggered reveals */\nvar io=new IntersectionObserver(function(es){es.forEach(function(e,i){if(e.isIntersecting){e.target.style.transitionDelay=(i%3)*90+"ms";e.target.classList.add("in");io.unobserve(e.target)}})},{threshold:.12});\ndocument.querySelectorAll(".reveal,.plan,.card").forEach(function(el){el.classList.add("reveal");io.observe(el)});\n})();\n</script>\n\n<style>\n#ownerpanel{position:fixed;inset:0;z-index:999;background:rgba(33,28,20,.55);display:none;align-items:center;justify-content:center;padding:14px}\n#ownerpanel.open{display:flex}\n#ownerpanel .sheet{background:#faf6ee;color:#211c14;width:min(860px,100%);max-height:92vh;overflow:auto;border-radius:18px;border:1px solid #d8c9a3;padding:22px;box-shadow:0 30px 80px rgba(0,0,0,.4)}\n#ownerpanel h2{margin:0;font-size:24px}\n#ownerpanel .top{display:flex;justify-content:space-between;align-items:center;gap:12px}\n#ownerpanel .stats{display:flex;gap:10px;flex-wrap:wrap;margin:14px 0}\n#ownerpanel .stat{background:#fffdf8;border:1px solid #e3d5b8;border-radius:12px;padding:10px 14px;min-width:110px}\n#ownerpanel .stat b{display:block;font-size:22px}\n#ownerpanel .stat span{font-size:12.5px;color:#6b5f45}\n#ownerpanel .tabs2{display:flex;gap:8px;flex-wrap:wrap;margin:10px 0}\n#ownerpanel .tab2{padding:9px 14px;border-radius:99px;border:1px solid #d8c9a3;background:#fffdf8;cursor:pointer;font-weight:700;color:#211c14}\n#ownerpanel .tab2.active{background:#8a6d2f;color:#fff;border-color:#8a6d2f}\n#ownerpanel input[type=search]{width:100%;padding:12px 14px;border-radius:12px;border:1px solid #d8c9a3;background:#fff;color:#211c14;margin:6px 0 10px}\n#ownerpanel .row{display:flex;gap:10px;align-items:center;justify-content:space-between;border:1px solid #e3d5b8;border-radius:12px;padding:12px 14px;margin:8px 0;background:#fffdf8}\n#ownerpanel .meta{color:#6b5f45;font-size:13px}\n#ownerpanel .more{width:100%;padding:12px;border-radius:12px;border:1px solid #d8c9a3;background:#fffdf8;font-weight:700;cursor:pointer;color:#211c14}\n#ownerpanel .close{border:1px solid #d8c9a3;background:#fffdf8;border-radius:99px;width:38px;height:38px;font-size:18px;cursor:pointer;color:#211c14}\n.dotlive{display:inline-block;width:9px;height:9px;border-radius:50%;background:#1e7a3c;margin-right:6px}\n</style>\n<div id="ownerpanel" role="dialog" aria-modal="true" aria-label="Pannello proprietario">\n <div class="sheet">\n  <div class="top"><h2>Pannello proprietario</h2><button class="close" id="op-close" type="button" aria-label="Chiudi">×</button></div>\n  <div class="stats" id="op-stats"></div>\n  <div class="tabs2">\n    <button class="tab2 active" type="button" data-tab="online">Collegati ora</button>\n    <button class="tab2" type="button" data-tab="users">Utenti registrati</button>\n    <button class="tab2" type="button" data-tab="events">Ultimi accessi</button>\n  </div>\n  <input type="search" id="op-search" placeholder="Cerca nome o email" style="display:none">\n  <div id="op-list"></div>\n  <button class="more" id="op-more" type="button" style="display:none">Mostra altri</button>\n </div>\n</div>\n<script>\n(function(){\nvar panel=document.getElementById("ownerpanel"),list=document.getElementById("op-list"),\nstats=document.getElementById("op-stats"),search=document.getElementById("op-search"),\nmore=document.getElementById("op-more"),tab="online",offset=0,ownerOn=false,timer=null;\nfunction esc2(s){return String(s==null?"":s).replace(/[&<>"\']/g,function(c){return{"&":"&amp;","<":"&lt;",">":"&gt;",\'"\':"&quot;","\'":"&#39;"}[c]})}\nfunction fmtT(t){return t?new Date(t*1000).toLocaleString("it-IT",{day:"numeric",month:"short",hour:"2-digit",minute:"2-digit"}):"—"}\nfunction fmtD(t){return t?new Date(t*1000).toLocaleDateString("it-IT",{day:"numeric",month:"short",year:"numeric"}):"—"}\nvar labels={login_new:"Nuovo utente",login_return:"Ritorno",payment:"Pagamento",cancellation:"Cancellazione",payment_failed:"Pagamento fallito"};\nfunction rowOnline(u){return "<div class=\'row\'><div><span class=\'dotlive\'></span><b>"+esc2(u.name||"Senza nome")+"</b><div class=\'meta\'>"+esc2(u.email||"")+" · Piano "+esc2(u.plan_name||u.plan||"Free")+"</div></div><span class=\'meta\'>entrato "+fmtT(u.login_at)+"</span></div>"}\nfunction rowUser(u){return "<div class=\'row\'><div><b>"+esc2(u.name||"Senza nome")+"</b><div class=\'meta\'>"+esc2(u.email||"")+" · Piano "+esc2(u.plan_name||u.plan||"Free")+"</div></div><span class=\'meta\'>iscritto "+fmtD(u.created_at)+"<br>ultimo accesso "+fmtT(u.last_login_at)+"</span></div>"}\nfunction rowEvent(e){return "<div class=\'row\'><div><b>"+esc2(labels[e.kind]||e.kind)+"</b> · "+esc2(e.name||"Senza nome")+"<div class=\'meta\'>"+esc2(e.email||"")+(e.plan?" · Piano "+esc2(e.plan):"")+(e.detail?" · "+esc2(e.detail):"")+"</div></div><span class=\'meta\'>"+fmtT(e.ts)+"</span></div>"}\nasync function load(append){\n if(!ownerOn)return;\n var url;\n if(tab==="online")url="/api/owner/presence";\n else if(tab==="users")url="/api/owner/users?limit=20&offset="+offset+"&q="+encodeURIComponent(search.value.trim());\n else url="/api/owner/events?limit=20&offset="+offset;\n try{\n  var r=await fetch(url,{cache:"no-store"});\n  if(!r.ok){list.innerHTML="<p class=\'meta\'>Solo il proprietario può vedere questa lista.</p>";more.style.display="none";return}\n  var d=await r.json();\n  if(d.summary){var s=d.summary;\n   stats.innerHTML="<div class=\'stat\'><b>"+s.online_now+"</b><span>collegati ora</span></div>"\n   +"<div class=\'stat\'><b>"+s.total_users+"</b><span>utenti registrati</span></div>"\n   +"<div class=\'stat\'><b>"+s.new_today+"</b><span>nuovi oggi</span></div>"\n   +"<div class=\'stat\'><b>"+s.new_week+"</b><span>nuovi in 7 giorni</span></div>"\n   +"<div class=\'stat\'><b>"+s.total_logins+"</b><span>accessi totali</span></div>";}\n  var items=tab==="online"?(d.online||[]):tab==="users"?(d.users||[]):(d.events||[]);\n  var html=items.map(tab==="online"?rowOnline:tab==="users"?rowUser:rowEvent).join("");\n  if(!append)list.innerHTML=html||("<p class=\'meta\'>"+(tab==="online"?"Nessuno collegato ora.":tab==="users"?"Nessun utente trovato.":"Ancora nessun accesso registrato.")+"</p>");\n  else list.insertAdjacentHTML("beforeend",html);\n  var total=d.total!=null?d.total:items.length;\n  more.style.display=(tab!=="online"&&offset+items.length<total)?"block":"none";\n }catch(e){if(!append)list.innerHTML="<p class=\'meta\'>Non riesco a caricare la lista. Riprova.</p>"}\n}\nfunction setTab(t){tab=t;offset=0;\n panel.querySelectorAll(".tab2").forEach(function(b){b.classList.toggle("active",b.dataset.tab===t)});\n search.style.display=t==="users"?"block":"none";load(false)}\npanel.querySelectorAll(".tab2").forEach(function(b){b.onclick=function(){setTab(b.dataset.tab)}});\nvar deb=null;search.oninput=function(){clearTimeout(deb);deb=setTimeout(function(){offset=0;load(false)},300)};\nmore.onclick=function(){offset+=20;load(true)};\nfunction close(){panel.classList.remove("open");if(timer){clearInterval(timer);timer=null}}\ndocument.getElementById("op-close").onclick=close;\npanel.addEventListener("click",function(e){if(e.target===panel)close()});\ndocument.addEventListener("keydown",function(e){if(e.key==="Escape")close()});\nwindow.__cfOpenOwnerPanel=function(){if(!ownerOn)return;panel.classList.add("open");offset=0;load(false);\n if(timer)clearInterval(timer);\n timer=setInterval(function(){if(panel.classList.contains("open")&&tab==="online")load(false)},15000)};\nwindow.__cfOwnerPanelSync=function(on){ownerOn=!!on;if(!ownerOn){close();list.innerHTML="";stats.innerHTML=""}};\n})();\n</script>\n</body>\n</html>\n'


def sanitize_project_title(raw: Any, filename: str = "") -> str:
    title = re.sub(r"\s+", " ", str(raw or "")).strip()[:80]
    if not title and filename:
        title = re.sub(r"[_-]+", " ", Path(filename).stem).strip()[:80]
    return title or "Progetto senza titolo"


def current_plan_for_identity(identity: str, fallback: str = "free") -> str:
    """Piano attuale dell'account (per la retention progetti V39)."""
    if identity == "owner:clipforge":
        return "owner"
    if str(identity).startswith("google:"):
        try:
            acct = _load_accounts().get(_anon_key(identity))
            if isinstance(acct, dict) and acct.get("plan") in PLANS:
                return str(acct["plan"])
        except Exception:
            pass
    return fallback if fallback in PLANS else "free"


def retention_days(identity: str, job_plan: str) -> int:
    plan = "owner" if job_plan == "owner" else current_plan_for_identity(identity, job_plan)
    return int(PLANS.get(plan, PLANS["free"])["history_days"])


@dataclass
class Job:
    id: str
    video_id: str
    url: str
    layout: str = "blur"
    sub_lang: str = "auto"  # lingua voce per Whisper: auto|it|en
    sub_lang_used: str | None = None  # lingua rilevata da Whisper
    sub_fallback: bool = False  # True se la lingua scelta è fallita e si è ripiegati
    source_type: str = "upload"  # V21: solo upload file
    status: str = "queued"  # queued|downloading|analyzing|rendering|done|error
    progress: int = 0
    message: str = "In coda"
    error: str | None = None
    clips: list[dict[str, Any]] = field(default_factory=list)
    schedule: list[dict[str, Any]] = field(default_factory=list)  # V12 piano pubblicazioni
    plan: str = "free"  # V13 free|creator|pro|owner
    project_title: str = "Progetto senza titolo"  # V39 titolo scelto dall'utente
    identity: str = ""  # identita' anonima (mai esposta in public)
    client_ip: str = ""
    credits_charged: int = 0
    clips_reserved: int = 0  # V14 clip prenotate sul cap piano
    moments_found: int = 0   # V14 momenti forti trovati in totale
    locked_clips: int = 0    # V14 trovate ma oltre il cap del piano
    duration_seconds: float = 0.0
    facecam_diagnostics: dict[str, Any] = field(default_factory=dict)
    created_at: float = field(default_factory=time.time)
    updated_at: float = field(default_factory=time.time)

    def public(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "video_id": self.video_id,
            "status": self.status,
            "progress": self.progress,
            "message": self.message,
            "error": self.error,
            "clips": list(self.clips),
            "schedule": list(self.schedule),
            "layout": self.layout,
            "sub_lang": self.sub_lang,
            "sub_lang_used": self.sub_lang_used,
            "sub_fallback": self.sub_fallback,
            "source_type": self.source_type,
            "plan": self.plan,
            "project_title": self.project_title,
            "credits_charged": self.credits_charged,
            "moments_found": self.moments_found,
            "locked_clips": self.locked_clips,
            "duration_seconds": self.duration_seconds,
            "facecam_diagnostics": dict(self.facecam_diagnostics),
            "created_at": self.created_at,
            "updated_at": self.updated_at,
        }


JOBS: dict[str, Job] = {}
JOBS_LOCK = threading.Lock()
# V33 priorita' vera: i lavori Creator/Pro/proprietario in coda passano
# davanti ai Free in coda (non interrompono un lavoro gia' partito).
_JOB_QUEUE: "queue.PriorityQueue[tuple[int, int, Job]]" = queue.PriorityQueue()
_JOB_SEQ = itertools.count()


def submit_job(job: "Job") -> None:
    prio = 0 if PLANS.get(job.plan, PLANS["free"]).get("priority") else 1
    _JOB_QUEUE.put((prio, next(_JOB_SEQ), job))


def _job_worker() -> None:
    while True:
        _prio, _seq, job = _JOB_QUEUE.get()
        try:
            process_job(job)
        except Exception:
            pass
        finally:
            _JOB_QUEUE.task_done()


for _i in range(max(1, MAX_WORKERS)):
    threading.Thread(target=_job_worker, name=f"clipforge-{_i}",
                     daemon=True).start()
RATE: dict[str, list[float]] = {}
RATE_LOCK = threading.Lock()


def set_job(job: Job, status: str, progress: int, message: str) -> None:
    with JOBS_LOCK:
        job.status = status
        job.progress = max(0, min(100, progress))
        job.message = message
        job.updated_at = time.time()
    save_job(job)


def _job_dir(job_id: str) -> Path:
    return DATA_DIR / "jobs" / job_id


def save_job(job: Job) -> None:
    """V10: persiste lo stato del job su disco (job.json).

    Cosi le clip gia pronte sopravvivono a ricarica pagina e riavvio
    del processo finche i file restano su disco. Su Render gratuito il
    filesystem e effimero: dopo un riavvio completo i file possono
    sparire, e in quel caso il job viene marcato interrotto con un
    messaggio chiaro invece di sparire nel nulla.
    """
    try:
        workdir = _job_dir(job.id)
        workdir.mkdir(parents=True, exist_ok=True)
        data = job.public()
        data.update({"url": job.url, "video_id": job.video_id,
                     "identity": job.identity, "client_ip": job.client_ip})
        tmp = workdir / f"job.json.{uuid.uuid4().hex}.tmp"  # unico: niente race tra save concorrenti
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, workdir / "job.json")
    except OSError:
        pass


def load_job_from_disk(job_id: str) -> Job | None:
    try:
        data = json.loads((_job_dir(job_id) / "job.json").read_text(encoding="utf-8"))
        if not isinstance(data, dict) or data.get("id") != job_id:
            return None
        job = Job(
            id=job_id, video_id=str(data.get("video_id", "")), url=str(data.get("url", "")),
            layout=data.get("layout", "blur"), sub_lang=data.get("sub_lang", "it"),
            sub_lang_used=data.get("sub_lang_used"),
            sub_fallback=bool(data.get("sub_fallback")),
            source_type=data.get("source_type", "upload"),
            status=data.get("status", "error"), progress=int(data.get("progress", 0)),
            message=str(data.get("message", "")), error=data.get("error"),
            clips=data.get("clips", []) if isinstance(data.get("clips", []), list) else [],
            schedule=data.get("schedule", []) if isinstance(data.get("schedule", []), list) else [],
            plan=data.get("plan", "free") if data.get("plan") in PLANS else "free",
            project_title=sanitize_project_title(data.get("project_title", "")),
            identity=str(data.get("identity", "")), client_ip=str(data.get("client_ip", "")),
            credits_charged=int(data.get("credits_charged", 0) or 0),
            clips_reserved=int(data.get("clips_reserved", 0) or 0),
            moments_found=int(data.get("moments_found", 0) or 0),
            locked_clips=int(data.get("locked_clips", 0) or 0),
            duration_seconds=float(data.get("duration_seconds", 0) or 0),
            facecam_diagnostics=data.get("facecam_diagnostics", {}) if isinstance(data.get("facecam_diagnostics", {}), dict) else {},
            created_at=float(data.get("created_at", time.time())),
            updated_at=float(data.get("updated_at", time.time())),
        )
    except Exception:
        return None
    # Solo clip/poster veri, con URL rigenerati: un job.json corrotto o
    # manomesso non deve esporre altri file ne URL arbitrari in pagina.
    clean_clips = []
    for clip in job.clips:
        if not isinstance(clip, dict):
            continue
        filename = str(clip.get("filename", ""))
        if not CLIP_FILE_RE.fullmatch(filename) or filename.endswith(".jpg"):
            continue
        if not (_job_dir(job_id) / filename).is_file():
            continue
        clip = dict(clip)
        clip["download_url"] = f"/api/jobs/{job_id}/files/{filename}"
        poster = str(clip.get("poster_url") or "").rsplit("/", 1)[-1]
        clip["poster_url"] = (
            f"/api/jobs/{job_id}/files/{poster}"
            if CLIP_FILE_RE.fullmatch(poster) and (_job_dir(job_id) / poster).is_file()
            else None
        )
        clean_clips.append(clip)
    job.clips = clean_clips
    job.schedule = sanitize_schedule(job.schedule, job) or []
    if job.status in {"queued", "downloading", "analyzing", "rendering"}:
        job.status = "error"
        job.error = (
            "Il server si e riavviato durante l'elaborazione e il lavoro "
            "si e interrotto. "
            + (f"Le {len(job.clips)} clip gia pronte qui sotto sono salve: scaricale ora. "
               if job.clips else "")
            + "Rimetti il video per crearne altre."
        )
        job.message = "Lavoro interrotto da un riavvio del server"
        save_job(job)
    elif job.status == "done" and not job.clips:
        job.status = "error"
        job.error = ("Le clip sono scadute o il server gratuito si e riavviato "
                     "cancellandole. Rimetti il video per ricrearle.")
        save_job(job)
    with JOBS_LOCK:
        JOBS[job.id] = job
    return job


# --- Calendario programmazione YouTube -------------------------------------------
_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
_TIME_RE = re.compile(r"^([01]\d|2[0-3]):[0-5]\d$")


def sanitize_schedule(raw: Any, job: "Job") -> list[dict[str, Any]] | None:
    """Valida un piano: solo clip vere di questo job, date/ore vere.

    Ritorna None se il payload non e' una lista; le voci non valide
    vengono scartate (mai fidarsi del browser: filename fuori whitelist
    o di un altro job non entrano nel piano ne' negli export).
    """
    if not isinstance(raw, list):
        return None
    by_name = {str(c.get("filename", "")): c for c in job.clips if isinstance(c, dict)}
    # V31: lo stato YouTube gia' sul server vince su copie vecchie del
    # browser (bug: restava "programmazione in corso" dopo il successo,
    # perche' il salvataggio locale sovrascriveva youtube_id con "").
    existing = {str(e.get("filename", "")): e for e in (job.schedule or [])
                if isinstance(e, dict)}
    out: list[dict[str, Any]] = []
    seen: set[str] = set()
    for item in raw[:MAX_CLIPS]:
        if not isinstance(item, dict):
            continue
        filename = str(item.get("filename", ""))
        clip = by_name.get(filename)
        if clip is None or filename in seen or not CLIP_FILE_RE.fullmatch(filename) \
                or not filename.endswith(".mp4"):
            continue
        date_s, time_s = str(item.get("date", "")), str(item.get("time", ""))
        if not _DATE_RE.fullmatch(date_s) or not _TIME_RE.fullmatch(time_s):
            continue
        try:
            datetime.strptime(date_s, "%Y-%m-%d")
        except ValueError:
            continue
        seen.add(filename)
        title = re.sub(r"\s+", " ", str(item.get("title", ""))).strip()[:120] \
            or str(clip.get("title", "Clip ClipForge"))[:120]
        hashtags = re.sub(r"\s+", " ", str(item.get("hashtags", ""))).strip()[:300]
        description = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "",
                             str(item.get("description", ""))).strip()[:4900]
        if not description:
            description = (f"{title}\n\n{hashtags} #Shorts").strip()
        # V31: hashtag dentro la descrizione, niente campo separato in UI.
        if hashtags and hashtags not in description:
            description = (description + "\n\n" + hashtags).strip()[:4900]
        if "#shorts" not in description.lower():
            description = (description + " #Shorts").strip()[:4900]
        prev = existing.get(filename, {})
        yt_id = str(item.get("youtube_id", ""))
        if not re.fullmatch(r"[A-Za-z0-9_-]{6,20}", yt_id):
            yt_id = str(prev.get("youtube_id", ""))
            if not re.fullmatch(r"[A-Za-z0-9_-]{6,20}", yt_id):
                yt_id = ""
        yt_status = str(item.get("youtube_status", ""))[:40]
        if yt_id:
            yt_status = "programmata"
        elif str(prev.get("youtube_status", "")) in ("programmata", "pubblicata"):
            yt_status = str(prev["youtube_status"])
        elif "in corso" in str(prev.get("youtube_status", "")) and \
                "errore" not in yt_status:
            yt_status = str(prev["youtube_status"])[:40]
        out.append({
            "filename": filename, "date": date_s, "time": time_s,
            "title": title, "hashtags": hashtags, "description": description,
            "selected": item.get("selected") is not False,
            "score": int(clip.get("score", 0) or 0),
            "published": item.get("published") is True or prev.get("published") is True or bool(yt_id),
            "youtube_id": yt_id,
            "youtube_status": yt_status,
        })
    out.sort(key=lambda e: (e["date"], e["time"], -e["score"]))
    return out


def default_schedule(job: "Job", per_day: int = 2,
                     times: tuple[str, ...] = ("18:30", "21:00"),
                     start: datetime | None = None) -> list[dict[str, Any]]:
    """Piano automatico: clip migliori prima, 1-3 al giorno la sera."""
    per_day = max(1, min(3, int(per_day)))
    slots = list(dict.fromkeys(
        t for t in times if _TIME_RE.fullmatch(str(t))))[:per_day] or ["18:30"]
    for fallback in ("13:00", "16:00", "18:30", "21:00"):
        if len(slots) >= per_day:
            break
        if fallback not in slots:
            slots.append(fallback)
    day = (start or (datetime.now(timezone.utc) + timedelta(days=1))).date()
    clips = sorted(job.clips, key=lambda c: -int(c.get("score", 0) or 0))
    plan = []
    for i, clip in enumerate(clips):
        d = day + timedelta(days=i // per_day)
        plan.append({
            "filename": clip.get("filename", ""), "date": d.isoformat(),
            "time": slots[i % per_day], "title": clip.get("title", ""),
            "hashtags": clip.get("hashtags", ""), "score": clip.get("score", 0),
            "description": (f"{clip.get('title','')}\n\n"
                            f"{clip.get('hashtags','')} #Shorts").strip(),
            "selected": True, "published": False,
        })
    return sanitize_schedule(plan, job) or []


def _rome_to_utc(date_s: str, time_s: str) -> datetime:
    """Europe/Rome -> UTC con regola DST UE (ultima dom. mar-ott, 01 UTC)."""
    local = datetime.strptime(f"{date_s} {time_s}", "%Y-%m-%d %H:%M")

    def last_sunday(year: int, month: int) -> datetime:
        d = datetime(year, month, 28)
        while d.month == month:
            d += timedelta(days=1)
        d -= timedelta(days=1)
        return d - timedelta(days=(d.weekday() + 1) % 7)

    dst_start = last_sunday(local.year, 3).replace(hour=2)   # 02:00 -> 03:00
    dst_end = last_sunday(local.year, 10).replace(hour=3)    # 03:00 -> 02:00
    offset = 2 if dst_start <= local < dst_end else 1
    return (local - timedelta(hours=offset)).replace(tzinfo=timezone.utc)


def restore_jobs() -> None:
    try:
        base = DATA_DIR / "jobs"
        if not base.exists():
            return
        for entry in sorted(base.iterdir()):
            if entry.is_dir() and (entry / "job.json").exists():
                load_job_from_disk(entry.name)
    except OSError:
        pass


def run(command: list[str], timeout: int = 3600) -> subprocess.CompletedProcess[str]:
    try:
        return subprocess.run(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        # Timeout = esito gestito (124), non eccezione: un poster o una
        # probe lenti non devono far fallire clip gia renderizzate.
        output = exc.output if isinstance(exc.output, str) else ""
        return subprocess.CompletedProcess(command, 124, stdout=output + "\nTimeout comando.")


def probe_duration(path: Path) -> float:
    result = run(
        [
            "ffprobe",
            "-v",
            "error",
            "-show_entries",
            "format=duration",
            "-of",
            "default=noprint_wrappers=1:nokey=1",
            str(path),
        ],
        timeout=120,
    )
    try:
        return float(result.stdout.strip())
    except ValueError:
        return 0.0


def extract_wav(source: Path, wav_path: Path) -> None:
    result = run(
        [
            "ffmpeg",
            "-y",
            "-i",
            str(source),
            "-vn",
            "-ac",
            "1",
            "-ar",
            "16000",
            "-c:a",
            "pcm_s16le",
            str(wav_path),
        ],
        timeout=1800,
    )
    if result.returncode != 0 or not wav_path.exists():
        raise RuntimeError("Non riesco a estrarre l'audio dal video.")


def rms_series(wav_path: Path, bucket_seconds: float = 0.5) -> tuple[list[float], list[float]]:
    """RMS e zero-crossing rate per bucket, leggendo il WAV a blocchi.

    Prima l'intero WAV veniva caricato in RAM due volte (bytes + array):
    un video di 2 ore = ~230MB x2, oltre il limite dei 512MB gratuiti.
    """
    rms: list[float] = []
    zcr: list[float] = []
    with wave.open(str(wav_path), "rb") as wav:
        rate = wav.getframerate()
        channels = wav.getnchannels()
        width = wav.getsampwidth()
        if width != 2:
            raise RuntimeError("Formato audio non supportato per l'analisi.")
        bucket = max(1, int(rate * bucket_seconds))
        while True:
            frames = wav.readframes(bucket)
            if not frames:
                break
            samples = array.array("h")
            samples.frombytes(frames[: len(frames) - (len(frames) % 2)])
            if channels > 1:
                samples = samples[::channels]
            if not samples:
                continue
            energy = math.sqrt(sum(int(v) * int(v) for v in samples) / len(samples)) / 32768.0
            crossings = sum(
                1 for a, b in zip(samples, samples[1:]) if (a < 0 <= b) or (b < 0 <= a)
            )
            rms.append(energy)
            zcr.append(crossings / max(1, len(samples)))
    return rms, zcr


def mean(values: list[float]) -> float:
    return sum(values) / len(values) if values else 0.0


def percentile(values: list[float], pct: float) -> float:
    if not values:
        return 0.0
    ordered = sorted(values)
    index = min(len(ordered) - 1, max(0, int(round((pct / 100) * (len(ordered) - 1)))))
    return ordered[index]


def _valley_time(rms: list[float], lo: float, hi: float, fallback: float) -> float:
    """Istante piu' calmo (RMS minimo smussato) tra lo e hi secondi."""
    if not rms or hi <= lo:
        return fallback
    i_lo = max(0, int(lo / 0.5))
    i_hi = min(len(rms) - 1, int(hi / 0.5))
    if i_hi < i_lo:
        return fallback
    best_i, best_v = i_lo, None
    for i in range(i_lo, i_hi + 1):
        window = rms[max(0, i - 1) : i + 2]
        v = mean(window) + 0.002 * abs(i * 0.5 - fallback)  # a pari calma, vicino al punto ideale
        if best_v is None or v < best_v:
            best_i, best_v = i, v
    return best_i * 0.5


def choose_moments(
    rms: list[float],
    zcr: list[float],
    duration: float,
    max_clips: int,
    words: list[tuple[float, float, str]] | None = None,
) -> list[dict[str, Any]]:
    """
    Score trasparente, non casuale:
    - picco di energia rispetto alla mediana del video
    - salto improvviso rispetto ai secondi precedenti
    - contrasto con il tratto prima/dopo
    - densità vocale approssimata (energia + zero-crossing)
    - penalità per tratti quasi silenziosi
    """
    if not rms or duration <= 0:
        return []
    bucket = 0.5
    median = percentile(rms, 50)
    p90 = percentile(rms, 90) or max(rms) or 1.0
    # V15: scala in dB con saturazione morbida. Prima p90-mediana era
    # minuscola nell'audio compresso: picco+salto+contrasto+sostenuta
    # saturavano insieme e quasi tutti i momenti uscivano a 95.
    def db(v: float) -> float:
        return 20.0 * math.log10(max(1e-6, v))
    median_db = db(max(median, 1e-6))
    scale_db = max(8.0, db(percentile(rms, 99) or p90) - median_db)
    def soft(delta_db: float) -> float:
        return max(0.0, delta_db) / (max(0.0, delta_db) + scale_db * 0.38)

    sorted_words = sorted(words or [], key=lambda w: w[0])
    word_starts = [w[0] for w in sorted_words]
    scored: list[dict[str, Any]] = []
    for i, value in enumerate(rms):
        t = i * bucket
        before = rms[max(0, i - 16) : max(0, i - 2)]
        after = rms[i + 2 : i + 18]
        around = before + after
        # Ai bordi manca contesto: usa la mediana, così inizio/fine video
        # non diventano falsi picchi solo perché "prima" è vuoto.
        before_mean = mean(before) if before else median
        around_mean = mean(around) if around else median
        peak_score = soft(db(value) - median_db)
        jump_score = soft(db(value) - db(max(before_mean, 1e-6)))
        contrast_score = soft(db(value) - db(max(around_mean, 1e-6)))
        voice_score = max(0.0, min(1.0, (zcr[i] / 0.18))) * min(1.0, value / max(0.02, p90))
        # V11: reazione sostenuta. Un picco di mezzo secondo (un rumore)
        # vale meno di un momento che resta intenso per alcuni secondi.
        sustained = percentile(rms[i : i + 7], 50) if rms[i : i + 7] else value  # mediana: un singolo rumore non basta
        sustained_score = soft(db(sustained) - median_db)
        # V11: parlato vicino al picco (dai sottotitoli, se ci sono):
        # densita' di parole + esclamazioni = reazione vera, non solo rumore.
        speech_score = 0.0
        if sorted_words:
            lo = bisect.bisect_left(word_starts, t - 2)
            hi = bisect.bisect_right(word_starts, t + 8)
            near = sorted_words[lo:hi]
            if near:
                density = min(1.0, len(near) / 22)
                excited = 1.0 if any("!" in w[2] for w in near) else 0.0
                speech_score = 0.75 * density + 0.25 * excited
        silence_penalty = 0.35 if value < median * 0.45 else 0.0
        edge_penalty = 0.25 if duration > 30 and (t < 3 or t > duration - 3) else 0.0
        raw = (
            0.34 * peak_score
            + 0.24 * jump_score
            + 0.14 * contrast_score
            + 0.16 * sustained_score
            + 0.07 * voice_score
            + 0.05 * speech_score
            - silence_penalty
            - edge_penalty
        )
        reasons: list[str] = []
        if peak_score > 0.42:
            reasons.append("picco di reazione")
        if jump_score > 0.38:
            reasons.append("salto improvviso di energia")
        if contrast_score > 0.34:
            reasons.append("momento molto più intenso del contesto")
        if voice_score > 0.55:
            reasons.append("parlato/reazione densa")
        if sustained_score > 0.42:
            reasons.append("reazione sostenuta per alcuni secondi")
        if speech_score > 0.6:
            reasons.append("molto parlato/esclamazioni nel momento")
        if not reasons:
            reasons.append("energia sopra la media del video")
        raw_clamped = max(0.0, min(1.0, raw))
        # Calibrazione monotona: distingue i momenti forti senza
        # schiacciarli tutti sul tetto; il ranking usa score_raw.
        calibrated = int(round(100 * (raw_clamped ** 0.82)))
        scored.append(
            {
                "peak_time": round(t, 2),
                "sustained": round(sustained_score, 4),
                "peak": round(peak_score, 4),
                "score": calibrated,
                "score_raw": round(raw_clamped, 6),
                "reasons": reasons,
            }
        )

    # Prendi i picchi migliori, evitando clip sovrapposte o troppo vicine.
    chosen: list[dict[str, Any]] = []
    ranked = sorted(scored, key=lambda x: (x["score_raw"], x["score"]), reverse=True)
    # V23: tetto legato alla durata (~1 clip ogni 105s, max 40):
    # 48 min -> max 27 clip, le migliori. Piani sotto restano uguali.
    quality_cap = max(3, min(40, int(duration // 105) or 3))
    effective_cap = min(max_clips, quality_cap)
    for candidate in ranked:
        if candidate["score"] < MIN_CLIP_SCORE and chosen:
            break
        # Reazione vera, non un rumore: sostenuta o picco enorme.
        if chosen and candidate.get("sustained", 0) < 0.30 and candidate.get("peak", 0) < 0.65:
            continue
        peak = candidate["peak_time"]
        if any(abs(peak - c["peak_time"]) < 75 for c in chosen):
            continue
        # V11 confini puliti: la clip parte in un punto calmo prima del
        # picco (hook: si capisce il contesto, poi arriva la reazione) e
        # finisce quando l'energia scende o la frase si chiude, invece
        # di tagliare a meta' parola con finestre fisse.
        # V29 confini stretti (clip reale Jack: 24s con 7s di camminata
        # prima e coda lunga dopo): hook subito, pre-roll breve, fine
        # dopo che la reazione cala, senza perdere contesto (priorita'
        # Jack: confini secondari). Target ~15-20s, max 24s.
        start = _valley_time(rms, max(0.0, peak - 12), max(0.0, peak - 5), peak - 9)
        end = _valley_time(rms, peak + 6, min(duration, peak + 14), peak + 9)
        if words:
            for w_start, w_end, w_text in words:
                if peak + 5 <= w_end <= peak + 15 and w_text.rstrip().endswith((".", "!", "?")):
                    end = min(duration, w_end + 0.4)
                    break
        start = max(0.0, min(start, peak - 3))
        start = max(start, peak - 11)
        end = min(duration, max(end, peak + 6))
        end = min(end, peak + 14)
        if end - start < 12:
            end = min(duration, start + 14)
            start = max(0.0, min(start, end - 14))
        if end - start > 24:
            end = start + 24
        if end - start < 8:
            continue
        # Niente clip quasi duplicate: scarta sovrapposizioni forti.
        overlap = False
        for c in chosen:
            inter = max(0.0, min(end, c["end"]) - max(start, c["start"]))
            if inter > 0.30 * min(end - start, c["end"] - c["start"]):
                overlap = True
                break
        if overlap:
            continue
        chosen.append(
            {
                **candidate,
                "start": round(start, 2),
                "end": round(end, 2),
                "duration": round(end - start, 2),
            }
        )
        if len(chosen) >= effective_cap:
            break
    return sorted(chosen, key=lambda x: (x["score_raw"], x["score"]), reverse=True)




def ass_time(seconds: float) -> str:
    seconds = max(0.0, seconds)
    h = int(seconds // 3600)
    m = int((seconds % 3600) // 60)
    s = seconds % 60
    return f"{h}:{m:02d}:{s:05.2f}"












def group_words(
    words: list[tuple[float, float, str]], clip_start: float, clip_end: float
) -> list[list[tuple[float, float, str]]]:
    """Gruppi brevi per hook/ritenzione: max 4 parole (spesso 3), una riga.

    Oltre alle 4 parole c'è un tetto di caratteri: con font grande una
    riga sola resta leggibile e non va a capo (niente salti di posizione).
    """
    selected = [w for w in words if w[1] > clip_start and w[0] < clip_end]
    groups: list[list[tuple[float, float, str]]] = []
    current: list[tuple[float, float, str]] = []
    for word in selected:
        if current:
            gap = word[0] - current[-1][1]
            span = word[1] - current[0][0]
            chars = sum(len(w[2]) + 1 for w in current)
            if (
                len(current) >= 4
                or (len(current) >= 2 and chars + len(word[2]) > 19)
                or gap > 0.7
                or span > 2.0
            ):
                groups.append(current)
                current = []
        current.append(word)
        if word[2].endswith((".", "!", "?", "…")) and len(current) >= 2:
            groups.append(current)
            current = []
    if current:
        groups.append(current)
    return groups


def make_ass_karaoke(
    words: list[tuple[float, float, str]], clip_start: float, clip_end: float, out: Path,
    width: int = 1080, height: int = 1920,
) -> bool:
    """ASS karaoke: la parola pronunciata si evidenzia in giallo (tag \\k)."""
    groups = group_words(words, clip_start, clip_end)
    if not groups:
        return False
    lines = [
        "[Script Info]",
        "ScriptType: v4.00+",
        f"PlayResX: {width}",
        f"PlayResY: {height}",
        # WrapStyle 2 = niente a-capo automatico: una sola riga, sempre
        # nella stessa posizione (niente blocchi che salgono random).
        "WrapStyle: 2",
        "",
        "[V4+ Styles]",
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding",
        # Primary = colore evidenziato (giallo), Secondary = parola non ancora detta (bianco)
        f"Style: Karaoke,Arial,{round(78*width/1080)},&H0000D7FF,&H00F5EFE0,&H00000000,&H64000000,-1,0,0,0,100,100,0,0,1,{max(4,round(7*width/1080))},2,2,60,60,{round(285*height/1920)},1",
        "",
        "[Events]",
        "Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text",
    ]
    for gi, group in enumerate(groups):
        start = max(group[0][0], clip_start) - clip_start
        # Mai sovrapporre due blocchi: libass sposterebbe il secondo
        # più in alto per evitare la collisione (posizione "random").
        next_start = groups[gi + 1][0][0] if gi + 1 < len(groups) else clip_end
        end = min(group[-1][1] + 0.15, next_start, clip_end) - clip_start
        if end <= start:
            end = start + 0.4
        parts = []
        cursor = group[0][0]
        for w_start, w_end, word in group:
            # Il tag \\k dura fino alla parola successiva: così l'evidenziazione
            # resta sulla parola finché non inizia la prossima.
            parts.append((w_start, word))
        text_parts = []
        for i, (w_start, word) in enumerate(parts):
            next_start = parts[i + 1][0] if i + 1 < len(parts) else group[-1][1]
            centis = max(5, int(round((next_start - w_start) * 100)))
            clean = word.replace("{", "(").replace("}", ")").replace("\\", "/").upper()
            text_parts.append(f"{{\\k{centis}}}{clean}")
        lines.append(
            f"Dialogue: 0,{ass_time(start)},{ass_time(end)},Karaoke,,0,0,0,,"
            # Posizione FISSA in basso al centro, scalata con l'output.
            + f"{{\\an2\\pos({width//2},{round(1635*height/1920)})}}"
            + " ".join(text_parts)
        )
    out.write_text("\n".join(lines), encoding="utf-8")
    return True


def cluster_face_detections(
    detections: list[tuple[int, float, float, float, float]],
    sampled_frames: int,
) -> dict[str, Any] | None:
    """Trova la facecam fissa: il volto che ricompare sempre nella stessa zona.

    detections: (indice frame, x, y, w, h) con coordinate relative 0..1.
    Restituisce il box di crop relativo (già allargato per la fascia
    superiore 720x448) oppure None se nessun volto è abbastanza stabile.
    """
    if not detections or sampled_frames <= 0:
        return None
    clusters: list[dict[str, Any]] = []
    for frame_idx, x, y, w, h in detections:
        cx, cy = x + w / 2, y + h / 2
        best = None
        best_dist = None
        for cluster in clusters:
            dist = math.hypot(cx - cluster["cx"], cy - cluster["cy"])
            tolerance = max(0.09, cluster["w"] * 0.9)
            if dist <= tolerance and (best_dist is None or dist < best_dist):
                best, best_dist = cluster, dist
        if best is None:
            clusters.append(
                {"cx": cx, "cy": cy, "w": w, "h": h, "frames": {frame_idx}, "boxes": [(x, y, w, h)]}
            )
        else:
            n = len(best["boxes"])
            best["cx"] = (best["cx"] * n + cx) / (n + 1)
            best["cy"] = (best["cy"] * n + cy) / (n + 1)
            best["w"] = (best["w"] * n + w) / (n + 1)
            best["h"] = (best["h"] * n + h) / (n + 1)
            best["frames"].add(frame_idx)
            best["boxes"].append((x, y, w, h))
    # Il cluster vincente è quello visto in più frame diversi.
    clusters.sort(key=lambda c: (len(c["frames"]), len(c["boxes"])), reverse=True)
    winner = clusters[0]
    seen = len(winner["frames"])
    centers = [(b[0] + b[2] / 2, b[1] + b[3] / 2) for b in winner["boxes"]]
    spread = max((math.hypot(cx - winner["cx"], cy - winner["cy"])
                  for cx, cy in centers), default=0.0)
    widths = [b[2] for b in winner["boxes"]]
    size_ratio = (max(widths) / min(widths)) if widths and min(widths) > 0 else 99.0
    stable = spread <= 0.035 and size_ratio <= 1.45 and 0.025 <= winner["w"] <= 0.38
    # V15: una facecam reale ma intermittente (profilo, cuffie, buio)
    # non va buttata via solo perche' sotto il vecchio 20%, se la
    # posizione e' stabile. Senza stabilita' resta il vecchio criterio.
    if seen < 3 or (seen < 0.2 * sampled_frames and not (stable and seen >= 4 and seen >= 0.12 * sampled_frames)):
        return None
    boxes = sorted(winner["boxes"])
    mid = boxes[len(boxes) // 2]
    # Box mediano per robustezza contro detection anomale.
    xs = sorted(b[0] for b in boxes)
    ys = sorted(b[1] for b in boxes)
    ws = sorted(b[2] for b in boxes)
    hs = sorted(b[3] for b in boxes)
    m = len(boxes) // 2
    face_x, face_y, face_w, face_h = xs[m], ys[m], ws[m], hs[m]
    # Allarga intorno al volto per includere testa/spalle e riempire la
    # fascia superiore (720x448, rapporto ~1.607) senza deformare.
    target_ratio = 720 / 448
    crop_w = min(1.0, face_w * 3.1)  # V7: margine più largo, bordi faccia non tagliati
    crop_h = crop_w / target_ratio * (16 / 9)  # correzione: coordinate relative su 16:9
    # In coordinate relative, h_rel = w_rel * (W/H) / target_ratio.
    # Con sorgente 16:9 il fattore è (16/9)/1.607 ≈ 1.106; lo ricalcoliamo
    # in detect_facecam passando il rapporto reale tramite face_h minimo.
    if crop_h < face_h * 2.15:
        crop_h = face_h * 2.15
        crop_w = min(1.0, crop_h / 1.106)
    crop_h = min(1.0, crop_h)
    cx, cy = face_x + face_w / 2, face_y + face_h / 2
    crop_x = min(max(cx - crop_w / 2, 0.0), 1.0 - crop_w)
    crop_y = min(max(cy - crop_h * 0.45, 0.0), 1.0 - crop_h)
    return {
        "x": round(crop_x, 4),
        "y": round(crop_y, 4),
        "w": round(crop_w, 4),
        "h": round(crop_h, 4),
        "face": {"x": round(face_x, 4), "y": round(face_y, 4),
                 "w": round(face_w, 4), "h": round(face_h, 4)},
        "frames_seen": seen,
        "frames_sampled": sampled_frames,
        "confidence": round(seen / sampled_frames, 3),
        "method": "stable-cluster" if seen < 0.2 * sampled_frames else "cluster",
        "spread": round(spread, 4),
    }


def _dedupe_detections(
    detections: list[tuple[int, float, float, float, float]],
) -> list[tuple[int, float, float, float, float]]:
    """Una detection per volto/frame anche con piu' cascade."""
    out: list[tuple[int, float, float, float, float]] = []
    for det in sorted(detections, key=lambda d: d[3] * d[4], reverse=True):
        duplicate = False
        for kept in out:
            if kept[0] != det[0]:
                continue
            ix = max(0.0, min(det[1] + det[3], kept[1] + kept[3]) - max(det[1], kept[1]))
            iy = max(0.0, min(det[2] + det[4], kept[2] + kept[4]) - max(det[2], kept[2]))
            inter = ix * iy
            union = det[3] * det[4] + kept[3] * kept[4] - inter
            if union > 0 and inter / union > 0.35:
                duplicate = True
                break
        if not duplicate:
            out.append(det)
    return out


def detect_facecam_with_diagnostics(
    source: Path, duration: float,
    moments: list[dict[str, Any]] | None = None,
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    """Cerca la facecam fissa; diagnostica sempre il motivo del fallback.

    V15: campiona anche intorno ai momenti scelti, seconda passata
    multi-cascade/scala solo se la prima fallisce, un frame alla volta
    (memoria Render free). Haar resta un euristico: se non e' stabile
    si usa blur, mai un crop gameplay a caso.
    """
    diag: dict[str, Any] = {"method": "none", "reason": "not_started",
                            "frames_requested": 0, "frames_read": 0,
                            "detections": 0, "passes": 0}
    try:
        import cv2
    except Exception:
        diag["reason"] = "opencv_unavailable"
        return None, diag
    capture = None
    try:
        cv2.setNumThreads(1)
        cascade_dir = Path(cv2.data.haarcascades)
        cascades = []
        for name in ("haarcascade_frontalface_default.xml",
                     "haarcascade_frontalface_alt2.xml",
                     "haarcascade_profileface.xml"):
            path = cascade_dir / name
            if path.exists():
                cascade = cv2.CascadeClassifier(str(path))
                if not cascade.empty():
                    cascades.append((name, cascade))
        if not cascades:
            diag["reason"] = "cascade_unavailable"
            return None, diag
        capture = cv2.VideoCapture(str(source))
        if not capture.isOpened():
            diag["reason"] = "video_unreadable"
            return None, diag
        # Timestamp: uniformi + intorno ai momenti migliori.
        times: list[float] = []
        if duration > 0:
            uniform = 24
            times += [duration * (i + 0.5) / uniform for i in range(uniform)]
            for moment in (moments or [])[:12]:
                peak = float(moment.get("peak_time", 0) or 0)
                times += [max(0.0, peak - 2), min(duration, peak + 3)]
            times = sorted({round(t, 2) for t in times if 0 <= t < duration})[:56]
        if not times:
            times = [0.0]
        diag["frames_requested"] = len(times)

        def scan(pass_no: int) -> tuple[list[tuple[int, float, float, float, float]], int]:
            found: list[tuple[int, float, float, float, float]] = []
            read = 0
            target_w = 640 if pass_no == 1 else 960
            use_cascades = cascades[:1] if pass_no == 1 else cascades
            for frame_idx, moment in enumerate(times):
                capture.set(cv2.CAP_PROP_POS_MSEC, moment * 1000)
                ok, frame = capture.read()
                if not ok or frame is None:
                    continue
                read += 1
                height, width = frame.shape[:2]
                scale = target_w / width if width > target_w else 1.0
                small = (cv2.resize(frame, (int(width * scale), int(height * scale)))
                         if scale < 1 else frame)
                del frame
                gray0 = cv2.cvtColor(small, cv2.COLOR_BGR2GRAY)
                del small
                variants = [cv2.equalizeHist(gray0)]
                if pass_no > 1:
                    variants.append(gray0)
                    try:
                        variants.append(cv2.createCLAHE(
                            clipLimit=2.0, tileGridSize=(8, 8)).apply(gray0))
                    except Exception:
                        pass
                sh, sw = gray0.shape[:2]
                for name, cascade in use_cascades:
                    for gray in variants:
                        images = [gray]
                        if "profile" in name:
                            images.append(cv2.flip(gray, 1))
                        for image in images:
                            flipped = image is not gray
                            faces = cascade.detectMultiScale(
                                image,
                                scaleFactor=1.1 if pass_no == 1 else 1.05,
                                minNeighbors=5 if pass_no == 1 else 3,
                                minSize=(28, 28) if pass_no == 1 else (20, 20),
                            )
                            for fx, fy, fw, fh in faces:
                                x = (sw - fx - fw) / sw if flipped else fx / sw
                                found.append((frame_idx, x, fy / sh, fw / sw, fh / sh))
                # Angoli ingranditi solo in seconda passata e solo se
                # il frame intero non ha dato nulla: facecam piccole.
                if pass_no > 1 and not any(d[0] == frame_idx for d in found):
                    for qx, qy in ((0, 0), (sw // 2, 0), (0, sh // 2), (sw // 2, sh // 2)):
                        crop = variants[0][qy:qy + sh // 2, qx:qx + sw // 2]
                        if crop.size == 0:
                            continue
                        big = cv2.resize(crop, None, fx=1.7, fy=1.7)
                        faces = cascades[0][1].detectMultiScale(
                            big, scaleFactor=1.05, minNeighbors=3, minSize=(24, 24))
                        bh, bw = big.shape[:2]
                        for fx, fy, fw, fh in faces:
                            found.append((frame_idx,
                                          (qx + fx / 1.7) / sw,
                                          (qy + fy / 1.7) / sh,
                                          (fw / 1.7) / sw,
                                          (fh / 1.7) / sh))
                del gray0, variants
            return _dedupe_detections(found), read

        detections, sampled = scan(1)
        diag.update({"passes": 1, "frames_read": sampled,
                     "detections": len(detections)})
        result = cluster_face_detections(detections, sampled) if sampled else None
        if result is None:
            detections2, sampled2 = scan(2)
            diag.update({"passes": 2, "frames_read": max(sampled, sampled2),
                         "detections": len(detections2)})
            sampled = max(sampled, sampled2)
            detections = detections2
            result = cluster_face_detections(detections, sampled) if sampled else None
        if sampled == 0:
            diag["reason"] = "no_frames_read"
        elif not detections:
            diag["reason"] = "no_detections"
        elif result is None:
            frames_seen: dict[tuple[int, int], set[int]] = {}
            for fi, x, y, w, h in detections:
                key = (round((x + w / 2) * 8), round((y + h / 2) * 8))
                frames_seen.setdefault(key, set()).add(fi)
            diag["best_cell_frames"] = max(
                (len(v) for v in frames_seen.values()), default=0)
            diag["reason"] = "cluster_too_weak_or_unstable"
        else:
            diag.update({"reason": "found", "method": result.get("method", "cluster"),
                         "frames_seen": result.get("frames_seen"),
                         "confidence": result.get("confidence")})
        return result, diag
    except Exception as exc:  # mai far fallire il job per la facecam
        diag.update({"reason": "detector_error", "error": type(exc).__name__})
        return None, diag
    finally:
        if capture is not None:
            try:
                capture.release()
            except Exception:
                pass


def detect_facecam(source: Path, duration: float,
                   moments: list[dict[str, Any]] | None = None) -> dict[str, Any] | None:
    result, _diag = detect_facecam_with_diagnostics(source, duration, moments)
    return result

def probe_video_size(path: Path) -> tuple[int, int]:
    r = run(["ffprobe", "-v", "error", "-select_streams", "v:0",
             "-show_entries", "stream=width,height", "-of", "csv=p=0", str(path)], timeout=60)
    try:
        w, h = r.stdout.strip().split(",")[:2]
        return int(w), int(h)
    except Exception:
        return 0, 0


def output_size(source: Path, allow_4k: bool = False) -> tuple[int, int]:
    """1080x1920 standard. 2160x3840 solo piano Pro/proprietario e
    sorgente >=2160p (OUTPUT_4K=auto) o OUTPUT_4K=1. Mai upscale finto."""
    if not allow_4k:
        return 1080, 1920
    if OUTPUT_4K == "1":
        return 2160, 3840
    if OUTPUT_4K != "0":
        _w, h = probe_video_size(source)
        if h >= 2160:
            return 2160, 3840
    return 1080, 1920


def layout_filter(
    layout: str, subtitle_path: Path | None, facecam: dict[str, Any] | None = None,
    width: int = 1080, height: int = 1920,
    source_w: int = 0, source_h: int = 0,
) -> str:
    top_h = round(height * 0.35)
    bot_h = height - top_h
    sc = ":flags=lanczos"
    if layout == "split" and facecam:
        # V29 (clip reale Jack): prima il crop facecam era troppo largo
        # (3.1x volto) e usciva dall'overlay: a destra restava gameplay
        # duplicato. Ora crop STRETTO centrato sul volto con l'aspetto
        # esatto del pannello superiore: lo riempie tutto, niente lato.
        # Sotto: crop gameplay dal lato OPPOSTO alla facecam, cosi'
        # l'overlay originale non ricompare duplicato in piccolo.
        src_aspect = (source_w / source_h) if source_w and source_h else 16 / 9
        face = facecam.get("face") or facecam
        fcx = min(max(float(face["x"]) + float(face["w"]) / 2, 0.0), 1.0)
        fcy = min(max(float(face["y"]) + float(face["h"]) / 2, 0.0), 1.0)
        face_w = max(0.02, float(face["w"]))
        face_h = max(0.02, float(face["h"]))
        top_aspect = width / top_h
        # Altezza crop ~1.65x volto: resta dentro l'overlay (niente striscia
        # di gameplay sotto), larghezza dall'aspetto pannello.
        crop_h = min(1.0, face_h * 1.65)
        crop_w = crop_h * top_aspect / src_aspect
        if crop_w < face_w * 1.65:
            crop_w = min(1.0, face_w * 1.65)
            crop_h = min(1.0, crop_w * src_aspect / top_aspect)
        crop_w = min(1.0, crop_w)
        crop_h = min(1.0, crop_h)
        # Centro sul volto, leggermente sotto (spalle), clamp ai bordi.
        tx = min(max(fcx - crop_w / 2, 0.0), 1.0 - crop_w)
        ty = min(max(fcy - crop_h * 0.42, 0.0), 1.0 - crop_h)
        # Gameplay: aspetto pannello inferiore, ancorato al lato opposto
        # alla facecam (overlay escluso per costruzione).
        bot_aspect = width / bot_h
        game_w = min(1.0, bot_aspect / src_aspect)  # altezza piena
        game_h = 1.0
        if game_w >= 0.98:  # sorgente gia' verticale: usa altezza parziale
            game_w = 1.0
            game_h = min(1.0, src_aspect / bot_aspect)
        gx = (1.0 - game_w) if fcx < 0.5 else 0.0
        gy = min(max(0.5 - game_h / 2, 0.0), 1.0 - game_h)
        base = (
            "[0:v]split=2[top][bottom];"
            f"[top]crop=w=iw*{crop_w:.4f}:h=ih*{crop_h:.4f}:x=iw*{tx:.4f}:y=ih*{ty:.4f},"
            f"scale={width}:{top_h}:force_original_aspect_ratio=increase{sc},crop={width}:{top_h}[topv];"
            f"[bottom]crop=w=iw*{game_w:.4f}:h=ih*{game_h:.4f}:x=iw*{gx:.4f}:y=ih*{gy:.4f},"
            f"scale={width}:{bot_h}:force_original_aspect_ratio=increase{sc},crop={width}:{bot_h}[bottomv];"
            "[topv][bottomv]vstack=inputs=2[base]"
        )
    elif layout == "crop":
        base = f"[0:v]scale={width}:{height}:force_original_aspect_ratio=increase{sc},crop={width}:{height}[base]"
    else:  # blur: video intero centrato su sfondo sfocato, nessun taglio importante
        base = (
            "[0:v]split=2[bg][fg];"
            f"[bg]scale={width//4}:{height//4}:force_original_aspect_ratio=increase{sc},crop={width//4}:{height//4},boxblur=18:6,scale={width}:{height}{sc}[bgb];"
            f"[fg]scale={width}:-2{sc}[fgs];"
            "[bgb][fgs]overlay=(W-w)/2:(H-h)/2[base]"
        )
    # V29 nitidezza: denoise leggero + CAS + unsharp, contrasto/saturazione
    # minimi. Niente upscale finto: la sorgente resta quella che e'.
    sharp = "hqdn3d=1.2:1.2:3:3,cas=0.55,unsharp=5:5:0.7:5:5:0.0,eq=contrast=1.03:saturation=1.05"
    if subtitle_path:
        escaped = str(subtitle_path).replace("\\", "/").replace(":", "\\:").replace("'", "\\'")
        return f"{base};[base]{sharp},subtitles='{escaped}'[vout]"
    return f"{base};[base]{sharp}[vout]"


def probe_has_audio(path: Path) -> bool:
    result = run(
        ["ffprobe", "-v", "error", "-select_streams", "a",
         "-show_entries", "stream=index", "-of", "csv=p=0", str(path)],
        timeout=60,
    )
    return bool(result.stdout.strip())


def make_poster(clip_path: Path, poster_path: Path, at_seconds: float) -> bool:
    """V11: anteprima JPG della clip (card piu' belle, caricamento leggero)."""
    tmp_path = poster_path.with_name(poster_path.name + ".part")
    result = run(
        ["ffmpeg", "-y", "-ss", str(max(0.0, at_seconds)), "-i", str(clip_path),
         "-frames:v", "1", "-vf", "scale=540:960:flags=lanczos", "-q:v", "4",
         "-f", "image2", str(tmp_path)],
        timeout=120,
    )
    if result.returncode == 0 and tmp_path.exists():
        os.replace(tmp_path, poster_path)
        return True
    tmp_path.unlink(missing_ok=True)
    return False


def render_clip(
    source: Path,
    moment: dict[str, Any],
    subtitle_words: list[tuple[float, float, str]],
    layout: str,
    out_path: Path,
    workdir: Path,
    facecam: dict[str, Any] | None = None,
    has_audio: bool = True,
    allow_4k: bool = False,
) -> tuple[bool, str]:
    # Split senza facecam rilevata: meglio blur che gameplay tagliato sopra.
    effective_layout = layout
    if layout == "split" and not facecam:
        effective_layout = "blur"
    tmp_path = out_path.with_name(out_path.name + ".part")
    ass_path = workdir / f"{out_path.stem}.ass"
    out_w, out_h = output_size(source, allow_4k=allow_4k)
    moment["width"], moment["height"] = out_w, out_h
    moment["resolution"] = "4K" if out_h >= 3840 else "1080p"
    has_subs = make_ass_karaoke(
        subtitle_words, moment["start"], moment["end"], ass_path, out_w, out_h
    )
    command = [
        "ffmpeg",
        "-y",
        "-ss",
        str(moment["start"]),
        "-to",
        str(moment["end"]),
        "-i",
        str(source),
        "-filter_complex",
        layout_filter(effective_layout, ass_path if has_subs else None, facecam, out_w, out_h,
                      *probe_video_size(source)),
        "-map",
        "[vout]",
        "-map",
        "0:a?", 
    ]
    if has_audio:
        # V11: volume uniforme tra clip + dissolvenze brevi (niente tagli secchi).
        clip_len = max(1.0, float(moment['end']) - float(moment['start']))
        command += ['-af', f'dynaudnorm=f=150:g=15,afade=t=in:st=0:d=0.12,afade=t=out:st={max(0.0, clip_len - 0.25):.2f}:d=0.25']
    command += [
        "-c:v",
        "libx264",
        "-preset",
        "veryfast",
        "-threads",
        "2",
        "-crf",
        "17",
        "-profile:v", "high",
        "-pix_fmt", "yuv420p",
        "-r",
        "30",
        "-c:a",
        "aac",
        "-b:a",
        "192k",
        "-movflags",
        "+faststart",
        "-f",
        "mp4",
        str(tmp_path),
    ]
    result = run(command, timeout=1800)
    if result.returncode != 0 or not tmp_path.exists():
        tmp_path.unlink(missing_ok=True)
        tail = "\n".join(result.stdout.strip().splitlines()[-8:])
        raise RuntimeError(f"Rendering clip non riuscito.\n{tail[-1200:]}")
    os.replace(tmp_path, out_path)  # clip visibile solo quando completa
    return has_subs, effective_layout



def suggest_title(moment: dict[str, Any], words: list[tuple[float, float, str]],
                  advanced: bool = True, used_titles: set[str] | None = None,
                  index: int = 0) -> tuple[str, str]:
    """Titolo hook + hashtag, mai duplicato nello stesso job."""
    used = used_titles if used_titles is not None else set()
    peak = float(moment.get("peak_time", 0))
    start = float(moment.get("start", peak - 10))
    end = float(moment.get("end", peak + 15))
    candidates: list[str] = []
    # Frase migliore intorno al picco (esclamazioni/domande prima).
    near = [w for w in words if start <= w[0] <= end]
    if near:
        chunks: list[list[tuple[float, float, str]]] = []
        current: list[tuple[float, float, str]] = []
        for word in near:
            current.append(word)
            if word[2].rstrip().endswith((".", "!", "?")) or len(current) >= 9:
                chunks.append(current)
                current = []
        if current:
            chunks.append(current)
        def chunk_score(chunk: list[tuple[float, float, str]]) -> float:
            text = " ".join(w[2] for w in chunk)
            center = sum(w[0] for w in chunk) / len(chunk)
            return ((3 if "!" in text else 0) + (2 if "?" in text else 0)
                    + min(3, len(chunk) / 3) - abs(center - peak) / 12)
        for chunk in sorted(chunks, key=chunk_score, reverse=True):
            phrase = re.sub(r"\s+", " ", " ".join(w[2] for w in chunk)).strip(" .!?")
            if len(phrase.split()) >= 3:
                if len(phrase) > 64:
                    phrase = phrase[:64].rsplit(" ", 1)[0] + "…"
                candidates.append(f'"{phrase[0].upper() + phrase[1:]}" 😱')
    reasons = " ".join(moment.get("reasons", []))
    if "salto" in reasons:
        lead = ["Il salto che nessuno si aspettava ⚡", "In un secondo cambia tutto 😱",
                "Qui esplode tutto all'improvviso 🔥"]
    elif "sostenuta" in reasons:
        lead = ["La reazione dura più del previsto 🔥", "Non riesce più a fermarsi 😂",
                "Questa reazione va avanti tantissimo 👀"]
    elif "parlato" in reasons or "esclamazioni" in reasons:
        lead = ["Ascolta cosa dice in questo momento 🎧", "La frase che fa esplodere la clip 😱",
                "Qui dice la cosa più forte del video 🔥"]
    else:
        lead = ["Il momento più intenso del video ⚡", "Questa clip andava fatta 🔥",
                "Guarda bene questo momento 👀"]
    pool = lead + [
        "Non si aspettava questo momento 😱", "La reazione più forte del video 🔥",
        "Questo momento andava clippato 🔥", "Guarda cosa succede qui 👀",
        "Il momento che ha cambiato tutto ⚡", "Aspetta la fine di questa clip 😱",
        "Qui succede l'impossibile 🔥", "La clip che tutti rivedono 👀",
        "Questo è il picco del video ⚡", "Reazione vera, zero filtri 😂",
        "Il momento da non perdere 🔥", "Succede tutto in pochi secondi 😱",
        "Questa è la parte migliore 👀", "L'istante che vale il video ⚡",
        "Guarda la sua faccia qui 😂", "Il momento più assurdo 🔥",
        "Qui perde completamente il controllo 😱", "La scena che resta in testa 👀",
        "Questo picco è incredibile ⚡", "La reazione che cercavi 🔥",
        "Un momento da Short perfetto 📱", "Qui il video decolla 🚀",
        "La parte che tutti commentano 💬", "Momento forte da rivedere 🔁",
    ]
    # Rotazione deterministica per indice clip: niente modulo sul
    # secondo del picco, che produceva duplicati a raffica.
    offset = (index * 7 + int(peak) // 17) % len(pool)
    candidates += [pool[(offset + i) % len(pool)] for i in range(len(pool))]
    title = ""
    for candidate in candidates:
        key = re.sub(r"[^a-z0-9àèéìòù]+", " ", candidate.lower()).strip()
        if key not in used:
            title = candidate
            used.add(key)
            break
    if not title:  # pool esaurito: differenzia con il minuto reale
        minute = int(peak // 60)
        second = int(peak % 60)
        title = f"Momento forte al minuto {minute}:{second:02d} ⚡"
        used.add(title.lower())
    tags = ["#shorts", "#clip", "#streaming", "#gaming", "#viral",
            "#reazione", "#momentoforte", "#live", "#streamer", "#short"]
    tag_offset = index % 5
    hashtags = " ".join(tags[tag_offset:tag_offset + 5])
    return title, hashtags


# --- V21 trascrizione karaoke (faster-whisper) -----------------------
def _whisper_model_dir() -> Path:
    baked = Path("/opt/whisper-models")
    if baked.exists():
        return baked
    return DATA_DIR / "whisper-models"


def _get_whisper():
    """Modello caricato una volta sola (lazy), protetto da lock."""
    global WHISPER_OBJ, WHISPER_ERROR
    if WHISPER_OBJ is not None:
        return WHISPER_OBJ
    with WHISPER_LOCK:
        if WHISPER_OBJ is not None:
            return WHISPER_OBJ
        if WHISPER_ERROR:
            raise RuntimeError(WHISPER_ERROR)
        try:
            from faster_whisper import WhisperModel
            WHISPER_OBJ = WhisperModel(
                WHISPER_MODEL, device="cpu", compute_type="int8",
                cpu_threads=WHISPER_THREADS,
                download_root=str(_whisper_model_dir()))
        except Exception as exc:  # niente karaoke, clip comunque
            WHISPER_ERROR = f"trascrizione non disponibile ({type(exc).__name__})"
            raise RuntimeError(WHISPER_ERROR) from exc
        return WHISPER_OBJ


def whisper_status() -> dict:
    return {"enabled": WHISPER_ENABLED, "model": WHISPER_MODEL,
            "loaded": WHISPER_OBJ is not None,
            "error": WHISPER_ERROR or None}


def transcribe_clip_words(wav_path: Path, start: float, end: float,
                          lang: str) -> tuple[list[tuple[float, float, str]], str | None, str | None]:
    """Parole con tempi ASSOLUTI nel video per il segmento [start,end].

    Legge solo quel pezzo dal WAV 16kHz mono gia estratto e passa
    l'audio come array numpy (niente decode PyAV). Ritorna
    (words, lingua_rilevata, errore): in caso di errore words=[] e
    la clip viene renderizzata senza karaoke.
    """
    if not WHISPER_ENABLED:
        return [], None, "trascrizione disattivata sul server"
    try:
        import numpy as np
        with wave.open(str(wav_path), "rb") as wav:
            rate = wav.getframerate()
            first = max(0, int(start * rate))
            count = max(0, int((end - start) * rate))
            wav.setpos(min(first, wav.getnframes()))
            frames = wav.readframes(count)
        if len(frames) < rate // 2:  # meno di mezzo secondo
            return [], None, "audio troppo corto"
        audio = (np.frombuffer(frames[:len(frames) - (len(frames) % 2)],
                               dtype=np.int16).astype(np.float32) / 32768.0)
        if float(np.abs(audio).mean()) < 0.0005:
            return [], None, "nessun parlato udibile nella clip"
        # V29: normalizza il volume prima di Whisper (voce bassa sotto
        # l'audio del gioco = parole perse). RMS target, gain limitato.
        rms = float(np.sqrt(np.mean(audio * audio))) or 1e-6
        gain = min(8.0, 0.09 / rms)
        if gain > 1.15:
            audio = np.clip(audio * gain, -1.0, 1.0)
        model = _get_whisper()
        language = None if lang == "auto" else lang

        def _run(**kw):
            segments, info = model.transcribe(
                audio, language=language, word_timestamps=True,
                condition_on_previous_text=False, **kw)
            out: list[tuple[float, float, str]] = []
            for segment in segments:
                if getattr(segment, "no_speech_prob", 0) > 0.85:
                    continue
                for w in (segment.words or []):
                    text = (w.word or "").strip()
                    if text and getattr(w, "probability", 1.0) >= 0.12:
                        out.append((start + float(w.start),
                                    start + float(w.end), text))
            return out, info

        # Passaggio 1: VAD permissivo (prima tagliava quasi tutto il
        # parlato/reazione), beam 2.
        words, info = _run(
            beam_size=2, vad_filter=True,
            vad_parameters={"threshold": 0.25,
                            "min_speech_duration_ms": 100,
                            "min_silence_duration_ms": 300,
                            "speech_pad_ms": 400},
            no_speech_threshold=0.45, log_prob_threshold=-1.6)
        # Passaggio 2 se ha trovato troppo poco: niente VAD, beam 5.
        # Solo in questo caso (costa CPU su 0.5 vCPU, clip ~15s).
        if len(words) < max(4, (end - start) * 0.45):
            words2, info2 = _run(
                beam_size=5, vad_filter=False,
                no_speech_threshold=0.35, log_prob_threshold=-1.8)
            if len(words2) > len(words):
                words, info = words2, info2
        if not words:
            return [], getattr(info, "language", None), "nessun parlato riconosciuto nella clip"
        return words, getattr(info, "language", None), None
    except RuntimeError as exc:
        return [], None, str(exc)
    except Exception as exc:
        return [], None, f"trascrizione fallita ({type(exc).__name__})"


def process_job(job: Job) -> None:
    workdir = DATA_DIR / "jobs" / job.id
    workdir.mkdir(parents=True, exist_ok=True)
    source: Path | None = None
    wav_path: Path | None = None
    try:
        uploaded = sorted(workdir.glob("source.*"))
        if not uploaded:
            raise RuntimeError("File caricato non trovato sul server.")
        source = uploaded[0]
        set_job(job, "analyzing", 30, "File ricevuto: analizzo il video")
        duration = probe_duration(source)
        if duration <= 0:
            raise RuntimeError("Durata video non leggibile.")
        # V13: costo trasparente scalato a durata nota, prima del
        # rendering. Owner illimitato. Se fallisce dopo, rimborso.
        job.duration_seconds = duration
        cost = credit_cost(duration)
        ok, acct = charge_credits(job.identity, job.client_ip, cost,
                                  owner=(job.plan == "owner"))
        if not ok:
            left = int(acct.get('credits_left', 0) or 0)
            if cost > left:
                raise RuntimeError(
                    f"Ti mancano {cost - left} crediti. Questo video ne "
                    f"costa {cost}, te ne restano {left}. "
                    "Passa a Creator o Pro per continuare.")
            raise RuntimeError(
                "Limite della prova gratuita raggiunto da questa "
                "connessione. Passa a Creator o Pro per continuare.")
        job.credits_charged = cost if job.plan != "owner" else 0
        save_job(job)
        if MAX_DURATION > 0 and duration > MAX_DURATION:
            raise RuntimeError("Video troppo lungo per il limite impostato sul server.")

        set_job(job, "analyzing", 45, "Analizzo audio e cerco i momenti migliori")
        wav_path = workdir / "audio.wav"
        extract_wav(source, wav_path)
        rms, zcr = rms_series(wav_path)
        # V21: niente sottotitoli YouTube; i momenti si scelgono
        # sull'audio e il parlato si trascrive dopo, solo nelle clip.
        all_moments = choose_moments(rms, zcr, duration, MAX_CLIPS, [])
        if not all_moments:
            raise RuntimeError("Nessun momento utilizzabile trovato nel video.")
        # V14: il cap clip e' il vero confine Free/Premium (un video
        # denso da 30 min puo' dare 26 clip). Consegnamo le migliori
        # entro il piano e dichiariamo quante restano bloccate.
        allowed = reserve_clips(job.identity, job.plan, len(all_moments))
        job.clips_reserved = allowed if job.plan != "owner" else 0
        job.moments_found = len(all_moments)
        job.locked_clips = max(0, len(all_moments) - allowed)
        if allowed <= 0:
            raise RuntimeError(
                f"Ho trovato {len(all_moments)} momenti forti, ma hai "
                "finito le clip del tuo piano. Con Creator le sblocchi "
                "tutte: massimo 45 clip al mese con Creator.")
        moments = all_moments[:allowed]
        save_job(job)
        has_audio = probe_has_audio(source)

        facecam = None
        if job.layout == "split":
            set_job(job, "analyzing", 58, "Cerco la facecam dello streamer nel video")
            facecam, face_diag = detect_facecam_with_diagnostics(
                source, duration, moments)
            with JOBS_LOCK:
                job.facecam_diagnostics = face_diag
            save_job(job)

        note = ""
        if job.layout == "split" and not facecam:
            note = " (facecam non trovata: uso layout sfocato)"
        set_job(job, "rendering", 65,
                f"Creo {len(moments)} clip verticali 1080p{note}")
        clips: list[dict[str, Any]] = []
        used_titles: set[str] = set()
        render_started = time.time()
        for index, moment in enumerate(moments, start=1):
            filename = f"clip-{index}-score-{moment['score']}.mp4"
            out_path = workdir / filename
            # V21: trascrivi solo questo segmento, poi brucia i sottotitoli.
            clip_words, detected_lang, karaoke_error = ([], None, "niente audio")
            if has_audio and wav_path is not None:
                set_job(job, "rendering",
                        65 + int(30 * (index - 1) / len(moments)),
                        f"Clip {index} di {len(moments)}: ascolto la voce e "
                        "scrivo i sottotitoli parola per parola")
                clip_words, detected_lang, karaoke_error = transcribe_clip_words(
                    wav_path, float(moment["start"]), float(moment["end"]),
                    job.sub_lang)
                if detected_lang and job.sub_lang_used is None:
                    with JOBS_LOCK:
                        job.sub_lang_used = detected_lang
            subtitles_burned, layout_used = render_clip(
                source, moment, clip_words, job.layout, out_path, workdir, facecam,
                has_audio=has_audio,
                allow_4k=bool(PLANS.get(job.plan, PLANS['free']).get('uhd_4k')),
            )
            if not subtitles_burned and not karaoke_error:
                karaoke_error = "nessun parlato riconosciuto nella clip"
            poster_name = f"clip-{index}-poster.jpg"
            poster_at = min(2.0, max(0.0, moment["peak_time"] - moment["start"]))
            has_poster = make_poster(out_path, workdir / poster_name, poster_at)
            title, hashtags = suggest_title(
                moment, clip_words,
                advanced=PLANS.get(job.plan, PLANS['free'])['advanced_titles'],
                used_titles=used_titles, index=index - 1)
            clips.append(
                {
                    **moment,
                    "title": title,
                    "hashtags": hashtags,
                    "filename": filename,
                    "download_url": f"/api/jobs/{job.id}/files/{filename}",
                    "poster_url": f"/api/jobs/{job.id}/files/{poster_name}" if has_poster else None,
                    "size_bytes": out_path.stat().st_size,
                    "subtitles_burned": subtitles_burned,
                    "subtitles_karaoke": subtitles_burned,
                    "subtitles_lang": (detected_lang or job.sub_lang_used) if subtitles_burned else None,
                    "subtitles_fallback": False,
                    "karaoke_error": None if subtitles_burned else karaoke_error,
                    "subtitles_error": None if subtitles_burned else karaoke_error,
                    "layout_used": layout_used,
                    "facecam_detected": bool(facecam) if job.layout == "split" else None,
                    "facecam_box": (
                        {k: facecam[k] for k in ("x", "y", "w", "h", "confidence")}
                        if facecam
                        else None
                    ),
                    "facecam_diagnostics": dict(job.facecam_diagnostics),
                }
            )
            with JOBS_LOCK:
                job.clips = list(clips)
            save_job(job)
            eta_note = ""
            if index < len(moments):
                per_clip = (time.time() - render_started) / index
                eta_min = max(1, round(per_clip * (len(moments) - index) / 60))
                eta_note = f" · circa {eta_min} min alle altre"
            set_job(
                job,
                "rendering",
                65 + int(30 * index / len(moments)),
                f"Clip {index} di {len(moments)} pronta{eta_note}",
            )

        with JOBS_LOCK:
            job.clips = clips
        done_msg = "Clip pronte"
        if job.locked_clips:
            done_msg = (f"Clip pronte · altre {job.locked_clips} clip "
                        "trovate oltre il limite del piano: Creator le "
                        "sblocca tutte")
        set_job(job, "done", 100, done_msg)
    except Exception as exc:  # il job deve riportare l'errore, non far cadere il server
        if job.credits_charged:
            refund_credits(job.identity, job.client_ip, job.credits_charged)
            job.credits_charged = 0
        if job.clips_reserved:
            refund_clips(job.identity, job.clips_reserved)
            job.clips_reserved = 0
        with JOBS_LOCK:
            job.error = str(exc)
        set_job(job, "error", 100, "Qualcosa è andato storto")
    finally:
        # Sorgente (fino a GB), audio e copia cookie non restano su disco
        # ne in caso di successo ne di errore: niente spreco ne esposizione.
        for temporary in [source, wav_path]:
            if temporary is not None:
                temporary.unlink(missing_ok=True)



# --- V28 upload a pezzi (chunked) -------------------------------------------
# Il proxy dell'host gratuito puo' troncare/timeout su un singolo POST
# enorme (Jack: "Caricamento interrotto" due volte su Cloady). Il browser
# manda pezzi da 4MB con retry: un pezzo fallito si rimanda da solo,
# senza ricaricare tutto il file. Ogni pezzo e' idempotente (stesso
# offset), quindi un retry dopo una risposta persa e' innocuo.
CHUNK_SIZE = 4 * 1024 * 1024
UPLOAD_TTL_SECONDS = int(os.getenv("UPLOAD_TTL_SECONDS", str(6 * 3600)))
UPLOADS_LOCK = threading.Lock()


def disk_free_bytes() -> int:
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        return shutil.disk_usage(DATA_DIR).free
    except OSError:
        return 0


def _upload_dir(upload_id: str) -> Path:
    return DATA_DIR / "uploads" / upload_id


def _load_upload_meta(upload_id: str) -> dict[str, Any] | None:
    try:
        data = json.loads((_upload_dir(upload_id) / "meta.json").read_text(encoding="utf-8"))
        return data if isinstance(data, dict) and data.get("id") == upload_id else None
    except Exception:
        return None


def _save_upload_meta(meta: dict[str, Any]) -> None:
    d = _upload_dir(meta["id"])
    d.mkdir(parents=True, exist_ok=True)
    tmp = d / f"meta.json.{uuid.uuid4().hex}.tmp"
    tmp.write_text(json.dumps(meta, ensure_ascii=False), encoding="utf-8")
    os.replace(tmp, d / "meta.json")


def cleanup_disk(need_bytes: int = 0) -> None:
    """Libera disco: upload incompleti vecchi e job scaduti su disco.

    Su Cloady il disco e' 1GB: vecchi job con clip possono riempirlo e
    far fallire ogni nuovo upload. Se serve spazio per un nuovo file
    (need_bytes), cancella anche i job finiti piu' vecchi finche' basta.
    Mai toccare job attivi in memoria.
    """
    now = time.time()
    try:
        base = DATA_DIR / "uploads"
        if base.is_dir():
            for entry in base.iterdir():
                if not entry.is_dir():
                    continue
                meta = _load_upload_meta(entry.name)
                created = float((meta or {}).get("created_at", 0) or 0)
                if not created:
                    try:
                        created = entry.stat().st_mtime
                    except OSError:
                        created = now
                if now - created > UPLOAD_TTL_SECONDS:
                    shutil.rmtree(entry, ignore_errors=True)
    except OSError:
        pass
    reserve = 150 * 1024 * 1024
    candidates: list[tuple[float, str]] = []
    try:
        base = DATA_DIR / "jobs"
        if not base.is_dir():
            return
        with JOBS_LOCK:
            active = {jid for jid, j in JOBS.items()
                      if j.status in {"queued", "downloading", "analyzing", "rendering"}}
        for entry in base.iterdir():
            if not entry.is_dir() or entry.name in active:
                continue
            created, plan, status, ident = 0.0, "free", "", ""
            try:
                data = json.loads((entry / "job.json").read_text(encoding="utf-8"))
                created = float(data.get("created_at", 0) or 0)
                plan = data.get("plan") if data.get("plan") in PLANS else "free"
                status = str(data.get("status", ""))
                ident = str(data.get("identity", ""))
            except Exception:
                try:
                    created = entry.stat().st_mtime
                except OSError:
                    created = now
            if status in {"queued", "downloading", "analyzing", "rendering"}:
                continue
            history = retention_days(ident, plan) * 86400
            if created and now - created > history:
                shutil.rmtree(entry, ignore_errors=True)
                with JOBS_LOCK:
                    JOBS.pop(entry.name, None)
            else:
                candidates.append((created or now, entry.name))
    except OSError:
        return
    if need_bytes and disk_free_bytes() < need_bytes + reserve:
        for _created, job_id in sorted(candidates):
            if disk_free_bytes() >= need_bytes + reserve:
                break
            shutil.rmtree(DATA_DIR / "jobs" / job_id, ignore_errors=True)
            with JOBS_LOCK:
                JOBS.pop(job_id, None)


def cleanup_old_jobs() -> None:
    while True:
        cleanup_disk()
        time.sleep(3600)
        cutoff = time.time() - JOB_TTL_SECONDS
        with RATE_LOCK:
            for ip in [ip for ip, hits in RATE.items() if not hits or hits[-1] < time.time() - 3600]:
                RATE.pop(ip, None)
        with JOBS_LOCK:
            old = [job_id for job_id, job in JOBS.items()
                   if job.created_at < time.time() - retention_days(job.identity, job.plan) * 86400
                   and job.status not in {"queued", "downloading", "analyzing", "rendering"}]
            for job_id in old:
                JOBS.pop(job_id, None)
        for job_id in old:
            shutil.rmtree(DATA_DIR / "jobs" / job_id, ignore_errors=True)


# --- V23 YouTube auto-publish (OAuth2 ufficiale, token solo server) ---
# Quota: upload ~1600 unita', default 10.000/giorno = ~6 upload/giorno
# finche' Google non aumenta la quota / non approva l'audit dell'app.
YT_SCOPES = ("https://www.googleapis.com/auth/youtube.upload "
             "https://www.googleapis.com/auth/youtube.readonly")
YT_LOCK = threading.RLock()

def yt_configured() -> bool:
    return bool(YOUTUBE_OAUTH_CLIENT_ID and YOUTUBE_OAUTH_CLIENT_SECRET)

def _yt_store_path() -> Path:
    return DATA_DIR / "youtube_tokens.json"

def _yt_load() -> dict[str, Any]:
    try:
        data = json.loads(_yt_store_path().read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}

def _yt_save(data: dict[str, Any]) -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    tmp = _yt_store_path().with_suffix(".tmp")
    tmp.write_text(json.dumps(data), encoding="utf-8")
    try:
        os.chmod(tmp, 0o600)
    except OSError:
        pass
    os.replace(tmp, _yt_store_path())

def _yt_key() -> bytes:
    seed = (YOUTUBE_OAUTH_CLIENT_SECRET or OWNER_KEY or "clipforge-local").encode()
    return hashlib.sha256(b"clipforge-yt-v23:" + seed).digest()

def _yt_encrypt(plain: str) -> str:
    # Cifratura a riposo: stream HMAC-SHA256 + tag di integrita'.
    # La chiave deriva dal client secret (solo env server): il file
    # token da solo, senza env, non e' leggibile.
    key, nonce = _yt_key(), secrets.token_bytes(16)
    data = plain.encode()
    stream = b""
    counter = 0
    while len(stream) < len(data):
        stream += hmac.new(key, nonce + counter.to_bytes(4, "big"), hashlib.sha256).digest()
        counter += 1
    cipher = bytes(a ^ b for a, b in zip(data, stream))
    tag = hmac.new(key, b"tag" + nonce + cipher, hashlib.sha256).digest()[:16]
    return base64.urlsafe_b64encode(nonce + tag + cipher).decode()

def _yt_decrypt(blob: str) -> str:
    key = _yt_key()
    raw = base64.urlsafe_b64decode(blob.encode())
    nonce, tag, cipher = raw[:16], raw[16:32], raw[32:]
    expect = hmac.new(key, b"tag" + nonce + cipher, hashlib.sha256).digest()[:16]
    if not hmac.compare_digest(tag, expect):
        raise ValueError("token corrotto")
    stream = b""
    counter = 0
    while len(stream) < len(cipher):
        stream += hmac.new(key, nonce + counter.to_bytes(4, "big"), hashlib.sha256).digest()
        counter += 1
    return bytes(a ^ b for a, b in zip(cipher, stream)).decode()

def _yt_account_key(identity: str) -> str:
    return hashlib.sha256(("yt:" + identity).encode()).hexdigest()

def _yt_state_make(identity: str) -> str:
    payload = f"{identity}|{int(time.time()) + 900}|{secrets.token_hex(8)}"
    sig = hmac.new(_yt_key(), payload.encode(), hashlib.sha256).hexdigest()
    return base64.urlsafe_b64encode(payload.encode()).decode() + "." + sig

def _yt_state_identity(state: str) -> str | None:
    try:
        payload_b64, sig = state.rsplit(".", 1)
        payload = base64.urlsafe_b64decode(payload_b64.encode()).decode()
        expect = hmac.new(_yt_key(), payload.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(sig, expect):
            return None
        identity, expiry, _nonce = payload.split("|", 2)
        if int(expiry) < time.time():
            return None
        return identity
    except Exception:
        return None

def _yt_redirect_uri(host: str) -> str:
    if YOUTUBE_REDIRECT_URI:
        return YOUTUBE_REDIRECT_URI
    scheme = "http" if host.startswith(("localhost", "127.0.0.1")) else "https"
    return f"{scheme}://{host}/api/youtube/callback"

def _yt_http(method: str, url: str, headers: dict[str, str] | None = None,
             data: bytes | None = None, timeout: int = 120) -> tuple[int, dict[str, str], bytes]:
    req = urllib.request.Request(url, data=data, method=method, headers=headers or {})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return resp.status, {k.lower(): v for k, v in resp.headers.items()}, resp.read()
    except urllib.error.HTTPError as exc:
        return exc.code, {k.lower(): v for k, v in exc.headers.items()}, exc.read()

def _yt_token_request(form: dict[str, str]) -> dict[str, Any]:
    status, _h, body = _yt_http(
        "POST", "https://oauth2.googleapis.com/token",
        {"Content-Type": "application/x-www-form-urlencoded"},
        urlencode(form).encode())
    data = json.loads(body or b"{}")
    if status != 200 or "access_token" not in data:
        raise RuntimeError(f"Google OAuth errore {status}: {data.get('error', 'sconosciuto')}")
    return data

def yt_connect_url(identity: str, host: str) -> str:
    params = {
        "client_id": YOUTUBE_OAUTH_CLIENT_ID,
        "redirect_uri": _yt_redirect_uri(host),
        "response_type": "code",
        "scope": YT_SCOPES,
        "access_type": "offline",
        "prompt": "select_account consent",
        "state": _yt_state_make(identity),
    }
    return "https://accounts.google.com/o/oauth2/v2/auth?" + urlencode(params)

def yt_exchange_code(code: str, identity: str, host: str) -> dict[str, Any]:
    data = _yt_token_request({
        "code": code,
        "client_id": YOUTUBE_OAUTH_CLIENT_ID,
        "client_secret": YOUTUBE_OAUTH_CLIENT_SECRET,
        "redirect_uri": _yt_redirect_uri(host),
        "grant_type": "authorization_code",
    })
    refresh = data.get("refresh_token", "")
    channel = yt_channel(data["access_token"])
    with YT_LOCK:
        store = _yt_load()
        old = store.get(_yt_account_key(identity), {})
        if not refresh and old.get("refresh_enc"):
            refresh_enc = old["refresh_enc"]
        elif refresh:
            refresh_enc = _yt_encrypt(refresh)
        else:
            raise RuntimeError("Google non ha dato il refresh token: riprova il collegamento.")
        store[_yt_account_key(identity)] = {
            "refresh_enc": refresh_enc,
            "channel_id": channel.get("id", ""),
            "channel_title": channel.get("title", ""),
            "channel_avatar": channel.get("avatar", ""),
            "connected_at": int(time.time()),
        }
        _yt_save(store)
    return channel

def yt_channel(access_token: str) -> dict[str, str]:
    status, _h, body = _yt_http(
        "GET", "https://www.googleapis.com/youtube/v3/channels?part=snippet&mine=true",
        {"Authorization": f"Bearer {access_token}"})
    data = json.loads(body or b"{}")
    items = data.get("items") or []
    if status != 200 or not items:
        return {"id": "", "title": ""}
    snip = items[0].get("snippet") or {}
    thumbs = snip.get("thumbnails") or {}
    avatar = ((thumbs.get("medium") or thumbs.get("default") or {}).get("url", ""))
    return {"id": items[0].get("id", ""), "title": snip.get("title", ""),
            "avatar": avatar if str(avatar).startswith("https://") else ""}

def yt_status(identity: str) -> dict[str, Any]:
    if not yt_configured():
        return {"configured": False, "connected": False}
    rec = _yt_load().get(_yt_account_key(identity)) or {}
    return {"configured": True, "connected": bool(rec.get("refresh_enc")),
            "channel_id": rec.get("channel_id", ""),
            "channel_title": rec.get("channel_title", ""),
            "channel_avatar": rec.get("channel_avatar", "")}

def yt_disconnect(identity: str) -> None:
    with YT_LOCK:
        store = _yt_load()
        store.pop(_yt_account_key(identity), None)
        _yt_save(store)

def _yt_access_token(identity: str) -> str:
    rec = _yt_load().get(_yt_account_key(identity)) or {}
    if not rec.get("refresh_enc"):
        raise RuntimeError("Canale YouTube non collegato.")
    data = _yt_token_request({
        "client_id": YOUTUBE_OAUTH_CLIENT_ID,
        "client_secret": YOUTUBE_OAUTH_CLIENT_SECRET,
        "refresh_token": _yt_decrypt(rec["refresh_enc"]),
        "grant_type": "refresh_token",
    })
    return data["access_token"]

def yt_upload(access_token: str, path: Path, title: str, description: str,
              publish_at: datetime | None, made_for_kids: bool = False,
              category_id: str = "20") -> str:
    """Upload resumable ufficiale. publishAt futuro = privato programmato."""
    future = publish_at is not None and publish_at > datetime.now(timezone.utc) + timedelta(minutes=2)
    status_body: dict[str, Any] = {
        "privacyStatus": "private" if future else "public",
        "selfDeclaredMadeForKids": bool(made_for_kids),
    }
    if future:
        status_body["publishAt"] = publish_at.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    metadata = {
        "snippet": {"title": title[:100], "description": description[:4900],
                    "categoryId": str(category_id or "20")},
        "status": status_body,
    }
    size = path.stat().st_size
    code, headers, body = _yt_http(
        "POST",
        "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status",
        {"Authorization": f"Bearer {access_token}",
         "Content-Type": "application/json; charset=UTF-8",
         "X-Upload-Content-Length": str(size),
         "X-Upload-Content-Type": "video/mp4"},
        json.dumps(metadata).encode())
    if code not in (200, 201) or not headers.get("location"):
        raise RuntimeError(f"YouTube upload non avviato ({code}): {body[:300]!r}")
    session_url = headers["location"]
    # PUT in chunk da 8MB con Content-Range (riprendibile).
    offset = 0
    video_id = ""
    with path.open("rb") as fh:
        while offset < size:
            chunk = fh.read(8 * 1024 * 1024)
            end = offset + len(chunk) - 1
            code, headers, body = _yt_http(
                "PUT", session_url,
                {"Content-Length": str(len(chunk)),
                 "Content-Range": f"bytes {offset}-{end}/{size}"},
                chunk, timeout=600)
            if code in (200, 201):
                video_id = (json.loads(body or b"{}") or {}).get("id", "")
                offset = size
            elif code == 308:
                rng = headers.get("range", "")
                offset = int(rng.rsplit("-", 1)[-1]) + 1 if "-" in rng else end + 1
                fh.seek(offset)
            else:
                raise RuntimeError(f"YouTube upload interrotto ({code}): {body[:300]!r}")
    if not video_id:
        raise RuntimeError("YouTube non ha restituito l'id del video.")
    return video_id

def yt_publish_job(job: "Job", identity: str, made_for_kids: bool = False,
                   category_id: str = "20",
                   only_filenames: set[str] | None = None) -> dict[str, Any]:
    """Pubblica/programma le voci calendario non ancora su YouTube."""
    plan = sanitize_schedule(job.schedule, job) or default_schedule(job)
    access = _yt_access_token(identity)
    done, failed = 0, []
    for entry in plan:
        if entry.get("youtube_id"):
            continue
        if only_filenames is not None:
            if entry["filename"] not in only_filenames:
                continue
        elif entry.get("selected") is False:
            continue
        clip_path = DATA_DIR / "jobs" / job.id / entry["filename"]
        if not CLIP_FILE_RE.fullmatch(entry["filename"]) or not clip_path.is_file():
            entry["youtube_status"] = "clip non trovata"
            failed.append(entry["filename"])
            continue
        when = _rome_to_utc(entry["date"], entry["time"]).replace(tzinfo=timezone.utc)
        desc = (entry.get("description") or "").strip()
        tags = (entry.get("hashtags", "") or "").strip()
        if tags and tags not in desc:
            desc = (desc + "\n\n" + tags).strip()
        if "#shorts" not in desc.lower():
            desc = (desc + " #Shorts").strip()
        entry["youtube_status"] = "programmazione in corso"
        with JOBS_LOCK:
            job.schedule = plan
        save_job(job)
        try:
            vid = yt_upload(access, clip_path, entry["title"], desc, when,
                            made_for_kids, category_id)
            entry["youtube_id"] = vid
            entry["youtube_status"] = "programmata" if when > datetime.now(timezone.utc) else "pubblicata"
            entry["published"] = True
            done += 1
        except Exception as exc:
            entry["youtube_status"] = f"errore: {exc}"[:120]
            failed.append(entry["filename"])
            if "quota" in str(exc).lower():
                break
        with JOBS_LOCK:
            job.schedule = plan
        save_job(job)
    with JOBS_LOCK:
        job.schedule = plan
    save_job(job)
    return {"published": done, "failed": failed, "schedule": plan}


# --- V38 accesso Google obbligatorio -----------------------------------
# Identita' vera = sub Google stabile. Crediti/piani/clip/job/
# calendario/canale YouTube sono legati a "google:<sub>", quindi
# cambiando dispositivo con lo stesso account ritrovi tutto.
# Proprietario (codice 3 clic) resta bypass illimitato senza Google.
AUTH_COOKIE = "cf_auth"
AUTH_SESSION_SECONDS = 30 * 24 * 60 * 60
GOOGLE_AUTH_REDIRECT_URI = (os.getenv("GOOGLE_AUTH_REDIRECT_URI")
                            or os.getenv("AUTH_REDIRECT_URI", "")).strip()

def auth_configured() -> bool:
    return bool(YOUTUBE_OAUTH_CLIENT_ID and YOUTUBE_OAUTH_CLIENT_SECRET)

def _auth_key() -> bytes:
    seed = (YOUTUBE_OAUTH_CLIENT_SECRET or OWNER_KEY or "clipforge-local").encode()
    return hashlib.sha256(b"clipforge-auth-v38:" + seed).digest()

def _auth_redirect_uri(host: str) -> str:
    if GOOGLE_AUTH_REDIRECT_URI:
        return GOOGLE_AUTH_REDIRECT_URI
    scheme = "http" if host.startswith(("localhost", "127.0.0.1")) else "https"
    return f"{scheme}://{host}/api/auth/callback"

def _auth_state_make() -> str:
    payload = f"{int(time.time()) + 900}|{secrets.token_hex(16)}"
    sig = hmac.new(_auth_key(), ("state:" + payload).encode(),
                   hashlib.sha256).hexdigest()
    return base64.urlsafe_b64encode(payload.encode()).decode() + "." + sig

def _auth_state_ok(state: str) -> bool:
    try:
        payload_b64, sig = state.rsplit(".", 1)
        payload = base64.urlsafe_b64decode(payload_b64.encode()).decode()
        expect = hmac.new(_auth_key(), ("state:" + payload).encode(),
                          hashlib.sha256).hexdigest()
        expiry, _nonce = payload.split("|", 1)
        return (secrets.compare_digest(sig, expect)
                and int(expiry) >= time.time())
    except Exception:
        return False

def auth_login_url(host: str) -> str:
    params = {
        "client_id": YOUTUBE_OAUTH_CLIENT_ID,
        "redirect_uri": _auth_redirect_uri(host),
        "response_type": "code",
        "scope": "openid email profile",
        "prompt": "select_account",
        "state": _auth_state_make(),
    }
    return "https://accounts.google.com/o/oauth2/v2/auth?" + urlencode(params)

def make_auth_token(sub: str) -> str:
    exp = int(time.time()) + AUTH_SESSION_SECONDS
    body = base64.urlsafe_b64encode(sub.encode()).decode().rstrip("=")
    sig = hmac.new(_auth_key(), f"session:{sub}:{exp}".encode(),
                   hashlib.sha256).hexdigest()
    return f"v1.{body}.{exp}.{sig}"

def parse_auth_token(token: str) -> tuple[str, int] | None:
    try:
        parts = token.split(".")
        if len(parts) != 4 or parts[0] != "v1":
            return None
        sub = base64.urlsafe_b64decode(
            parts[1] + "=" * (-len(parts[1]) % 4)).decode()
        exp = int(parts[2])
        if not sub or exp < time.time():
            return None
        expect = hmac.new(_auth_key(), f"session:{sub}:{exp}".encode(),
                          hashlib.sha256).hexdigest()
        if not secrets.compare_digest(parts[3], expect):
            return None
        return sub, exp
    except Exception:
        return None

def auth_cookie_header(sub: str) -> str:
    return (f"{AUTH_COOKIE}={make_auth_token(sub)}; Path=/; "
            f"Max-Age={AUTH_SESSION_SECONDS}; HttpOnly; Secure; SameSite=Lax")

def google_userinfo(access_token: str) -> dict[str, Any]:
    status, _h, body = _yt_http(
        "GET", "https://openidconnect.googleapis.com/v1/userinfo",
        {"Authorization": f"Bearer {access_token}"}, timeout=30)
    data = json.loads(body or b"{}")
    if status != 200 or not data.get("sub"):
        raise RuntimeError("Google non ha confermato l'account.")
    if data.get("email_verified") is False:
        raise RuntimeError("Email Google non verificata.")
    return data

def upsert_google_account(profile: dict[str, Any],
                          anon_identity: str = "") -> tuple[str, bool, str]:
    """Crea/aggiorna account Google. Al PRIMO login collega una volta
    l'account anonimo di questo browser (saldo, job, canale YouTube),
    senza duplicare crediti ai login successivi."""
    sub = str(profile["sub"])
    identity = "google:" + sub
    with ACCOUNTS_LOCK:
        data = _load_accounts()
        key = _anon_key(identity)
        acct = data.get(key)
        is_new = not isinstance(acct, dict)
        if is_new:
            acct = {"plan": "free", "period": _period(), "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            # Migrazione una tantum dall'anonimo esistente.
            if anon_identity and not anon_identity.startswith("google:"):
                anon = data.get(_anon_key(anon_identity))
                if isinstance(anon, dict) and not anon.get("migrated_to"):
                    for field in ("plan", "used", "clips_used", "period",
                                  "created_at"):
                        if field in anon:
                            acct[field] = anon[field]
                    anon["migrated_to"] = key
                    anon["migrated_at"] = time.time()
                    _migrate_identity_data(anon_identity, identity)
            data[key] = acct
        acct["google_sub"] = sub
        acct["email"] = str(profile.get("email", ""))[:254]
        acct["name"] = str(profile.get("name", ""))[:120]
        pic = str(profile.get("picture", ""))
        acct["picture"] = pic[:500] if pic.startswith("https://") else ""
        acct["last_login_at"] = time.time()
        _normalize_account(acct)
        _save_accounts(data)
        plan = acct.get("plan") if acct.get("plan") in PLANS else "free"
    return identity, is_new, plan

def _migrate_identity_data(old: str, new: str) -> None:
    # Job in memoria + su disco: diventano dell'account Google.
    with JOBS_LOCK:
        jobs = list(JOBS.values())
    for job in jobs:
        if job.identity == old:
            job.identity = new
            save_job(job)
    try:
        for job_json in (DATA_DIR / "jobs").glob("*/job.json"):
            try:
                data = json.loads(job_json.read_text(encoding="utf-8"))
            except Exception:
                continue
            if isinstance(data, dict) and data.get("identity") == old:
                data["identity"] = new
                tmp = job_json.with_suffix(".json.tmp")
                tmp.write_text(json.dumps(data, ensure_ascii=False),
                               encoding="utf-8")
                os.replace(tmp, job_json)
    except OSError:
        pass
    # Canale YouTube gia' collegato da anonimo: passa all'account,
    # solo se l'account Google non ne ha gia' uno.
    with YT_LOCK:
        store = _yt_load()
        old_rec = store.get(_yt_account_key(old))
        if old_rec and not store.get(_yt_account_key(new)):
            store[_yt_account_key(new)] = old_rec
            store.pop(_yt_account_key(old), None)
            _yt_save(store)

def recent_jobs_for(identity: str, limit: int = 30,
                    owner: bool = False) -> list[dict[str, Any]]:
    """V39 Progetti precedenti dell'account, scaduti esclusi/cancellati."""
    cleanup_disk()
    found: dict[str, Job] = {}
    def _mine(job: Job) -> bool:
        return job.identity == identity or (owner and job.plan == "owner")
    with JOBS_LOCK:
        for job in JOBS.values():
            if _mine(job):
                found[job.id] = job
    try:
        for job_json in (DATA_DIR / "jobs").glob("*/job.json"):
            job_id = job_json.parent.name
            if job_id in found or not re.fullmatch(r"[a-f0-9-]{36}", job_id):
                continue
            try:
                data = json.loads(job_json.read_text(encoding="utf-8"))
            except Exception:
                continue
            if isinstance(data, dict) and (data.get("identity") == identity
                                           or (owner and data.get("plan") == "owner")):
                job = load_job_from_disk(job_id)
                if job and _mine(job):
                    found[job.id] = job
    except OSError:
        pass
    now = time.time(); out = []
    for j in sorted(found.values(), key=lambda x: x.created_at, reverse=True):
        days = retention_days(j.identity, j.plan)
        expires = j.created_at + days * 86400
        if expires < now and j.status not in {"queued", "downloading", "analyzing", "rendering"}:
            shutil.rmtree(DATA_DIR / "jobs" / j.id, ignore_errors=True)
            with JOBS_LOCK:
                JOBS.pop(j.id, None)
            continue
        out.append({"id": j.id, "project_title": j.project_title,
                    "status": j.status, "progress": j.progress,
                    "clips": len(j.clips), "created_at": j.created_at,
                    "expires_at": expires, "retention_days": days,
                    "message": j.message})
    return out[:limit]

class Handler(BaseHTTPRequestHandler):
    server_version = "ClipForgeCloud/1.0"

    def log_message(self, fmt: str, *args: object) -> None:
        print(f"[{self.log_date_time_string()}] {fmt % args}", flush=True)

    def cors(self) -> None:
        self.send_header("Access-Control-Allow-Origin", ALLOWED_ORIGIN)
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-API-Key, X-ClipForge-Id, X-Owner-Key, X-Owner-Token")
        self.send_header("Cache-Control", "no-store")

    def json_response(self, status: int, payload: dict[str, Any],
                      extra_headers: list[tuple[str, str]] | None = None) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.cors()
        for name, value in (extra_headers or []):
            self.send_header(name, value)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def authorized(self) -> bool:
        if not API_KEY:
            return True
        supplied = self.headers.get("X-API-Key", "")
        return secrets.compare_digest(supplied, API_KEY)

    def rate_limited(self) -> bool:
        ip = self.client_address[0]
        now = time.time()
        with RATE_LOCK:
            hits = [t for t in RATE.get(ip, []) if now - t < 3600]
            hits.append(now)
            RATE[ip] = hits
            if len(RATE) > 10000:  # niente crescita illimitata per IP visti una volta
                for old_ip in [k for k, v in RATE.items() if not v or v[-1] < now - 3600]:
                    RATE.pop(old_ip, None)
            return len(hits) > RATE_LIMIT_PER_HOUR

    def anon_identity(self) -> str:
        raw = self.headers.get("X-ClipForge-Id", "").strip()
        if re.fullmatch(r"[A-Za-z0-9-]{16,64}", raw):
            return raw
        cookie = self.headers.get("Cookie", "")
        m = re.search(r"(?:^|;\s*)cf_id=([A-Za-z0-9-]{16,64})", cookie)
        if m:
            return m.group(1)
        # Fallback stabile per IP: niente crediti infiniti senza id.
        return "ip-" + hashlib.sha256(self.client_address[0].encode()).hexdigest()[:32]

    def google_session(self) -> tuple[str, int] | None:
        return parse_auth_token(self._cookie_value(AUTH_COOKIE))

    def google_sub(self) -> str:
        sess = self.google_session()
        return sess[0] if sess else ""

    def identity(self) -> str:
        sub = self.google_sub()
        if sub:
            return "google:" + sub
        return self.anon_identity()

    def login_gate(self) -> bool:
        """V38: uso solo con Google, proprietario bypass."""
        if self.is_owner() or self.google_sub():
            return True
        self.json_response(401, {"ok": False, "code": "login_required",
            "error": "Accedi con Google per creare le clip: cosi' crediti e clip restano tuoi su ogni dispositivo."})
        return False

    def job_gate(self, job) -> bool:
        if self.is_owner():
            return True
        if not self.google_sub():
            return self.login_gate()
        if job.identity != self.identity():
            self.json_response(403, {"ok": False, "code": "not_your_job",
                "error": "Questo lavoro appartiene a un altro account."})
            return False
        return True

    def auth_renew_headers(self) -> list[tuple[str, str]]:
        sess = self.google_session()
        if sess and sess[1] < time.time() + AUTH_SESSION_SECONDS // 2:
            return [("Set-Cookie", auth_cookie_header(sess[0]))]
        return []

    def supplied_owner_key(self) -> str:
        """Codice inserito esplicitamente (solo header, mai cookie)."""
        return self.headers.get("X-Owner-Key", "").strip()

    def _cookie_value(self, name: str) -> str:
        m = re.search(r"(?:^|;\s*)" + re.escape(name) + r"=([^;]+)",
                      self.headers.get("Cookie", ""))
        return unquote(m.group(1)).strip() if m else ""

    def has_valid_owner_cookie(self) -> bool:
        # V39: i cookie proprietario NON valgono piu', mai.
        return False

    def is_owner(self) -> bool:
        if not OWNER_KEY:
            return False
        supplied = self.supplied_owner_key()
        if supplied and secrets.compare_digest(
                supplied.encode(), OWNER_KEY.encode()):
            return True
        # Solo token in header, tenuto dal browser in memoria pagina:
        # chiudere/ricaricare la pagina = codice da reinserire sempre.
        return valid_owner_token(self.headers.get("X-Owner-Token", "").strip())

    def project_identity(self) -> str:
        if self.google_sub():
            return self.identity()
        if self.is_owner():
            return "owner:clipforge"
        return self.identity()

    def owner_cookie_headers(self) -> list[tuple[str, str]]:
        """Solo cancellazione cookie proprietario vecchi."""
        return clear_old_owner_cookie_headers()

    def owner_key_gate(self) -> bool:
        """Codice esplicito sbagliato: errore chiaro. Cookie scaduto o
        manomesso invece = utente normale, mai bloccato."""
        if self.supplied_owner_key() and not self.is_owner():
            self.json_response(401, {"ok": False, "owner": False,
                "code": "owner_key_invalid",
                "error": "Chiave proprietario sbagliata: il lavoro non e' partito. "
                         "Controllalo e riprova."})
            return False
        return True

    def plan_for(self) -> str:
        if self.is_owner():
            return "owner"
        if not self.google_sub():
            return "free"
        acct = get_account(self.identity(), self.client_address[0])
        return acct.get("plan") if acct.get("plan") in PLANS else "free"

    def credits_gate(self, duration_seconds: Any = None) -> bool:
        """True se puo' partire; altrimenti 402 prima dell'upload.

        V40: se il browser dichiara la durata, il costo vero viene
        confrontato col saldo PRIMA di ricevere i byte: niente upload
        sprecato. La durata reale viene riverificata in process_job
        (addebito atomico: se non basta, nessun credito scalato)."""
        if self.is_owner():
            return True
        if not self.login_gate():
            return False
        acct = account_public(self.identity(), self.client_address[0])
        left = int(acct.get("credits_left") or 0)
        clips_left = acct.get("clips_left")
        if clips_left is not None and int(clips_left) <= 0:
            self.json_response(402, {
                "ok": False, "code": "clips_exhausted", "account": acct,
                "error": ("Hai finito le clip di questo mese. "
                          "Passa a Creator per continuare.")})
            return False
        try:
            declared = float(duration_seconds) if duration_seconds else 0.0
        except (TypeError, ValueError):
            declared = 0.0
        if declared > 0:
            cost = credit_cost(declared)
            if cost > left:
                self.json_response(402, {
                    "ok": False, "code": "credits_insufficient",
                    "account": acct, "cost": cost, "credits_left": left,
                    "missing": cost - left,
                    "error": (f"Ti mancano {cost - left} crediti. Questo "
                              f"video ne costa {cost}, te ne restano "
                              f"{left}. Passa a Creator per continuare.")})
                return False
        elif left < 3:
            self.json_response(402, {
                "ok": False, "code": "credits_insufficient",
                "account": acct, "credits_left": left,
                "error": (f"Crediti insufficienti: te ne restano {left}, "
                          "il minimo per un video e' 3. "
                          "Passa a Creator per continuare.")})
            return False
        return True

    def read_json(self, max_bytes: int = 64 * 1024) -> dict[str, Any] | None:
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            length = -1
        if length < 0 or length > max_bytes:
            return None
        try:
            payload = json.loads(self.rfile.read(length) or b"{}")
        except (ValueError, json.JSONDecodeError):
            return None
        return payload if isinstance(payload, dict) else None

    def do_OPTIONS(self) -> None:  # noqa: N802
        self.send_response(204)
        self.cors()
        self.send_header("Content-Length", "0")
        self.end_headers()

    def do_GET(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path in {"/", "/index.html"}:
            body = INDEX_HTML.encode("utf-8")
            self.send_response(200)
            self.cors()
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path in {"/termini", "/termini/", "/privacy", "/privacy/"}:
            kind = "termini" if parsed.path.startswith("/termini") else "privacy"
            body = legal_page(kind).encode("utf-8")
            self.send_response(200)
            self.cors()
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if parsed.path == "/health":
            self.json_response(
                200,
                {
                    "ok": True,
                    "service": "clipforge-cloud",
                    "version": VERSION,
                    "features": ["chunked-upload","clean-split","tight-clips","sensitive-subtitles","facecam-tracker","karaoke","whisper-karaoke","upload-only","zip-download","job-recovery","titles","smart-moments","posters","loudness","calendar","youtube-programma","compact-calendar","youtube-auto-publish","quality-clips","1080p","credits","plans","owner-unlimited","owner-memory-only","projects","project-retention","owner-hidden-access","plans-true","priority-queue","4k-pro","waitlist","google-login","credits-gate","alerts","owner-events","owner-panel","presence","legal-pages","stripe-billing","stripe-webhook","customer-portal"],
                    "whisper": whisper_status(),
                    "ffmpeg": shutil.which("ffmpeg") is not None,
                    "auth_required": bool(API_KEY),
                    "calendar_timezone": CALENDAR_TIMEZONE,
                    "billing_enabled": BILLING_ENABLED,
                    "billing_mode": BILLING_MODE,
                    "owner_configured": bool(OWNER_KEY),
                    "youtube_auto_publish": yt_configured(),
                    "youtube_configured": yt_configured(),
                    "youtube": {"configured": yt_configured()},
                    "login_required": True,
                    "google_login_configured": auth_configured(),
                    "alerts": alert_counts(),
                "disk_free_mb": disk_free_bytes() // (1024 * 1024),
                "chunk_size_mb": CHUNK_SIZE // (1024 * 1024),
                "max_upload_mb": MAX_UPLOAD_BYTES // (1024 * 1024),
                "max_duration_seconds": MAX_DURATION,
                "max_clips": MAX_CLIPS,
                "min_clip_score": MIN_CLIP_SCORE,
                },
            )
            return

        if parsed.path == "/api/auth/login":
            if self.google_sub() or self.is_owner():
                self.send_response(302); self.cors()
                self.send_header("Location", "/#studio")
                self.send_header("Content-Length", "0"); self.end_headers(); return
            if not auth_configured():
                self.send_response(302); self.cors()
                self.send_header("Location", "/?auth=setup#studio")
                self.send_header("Content-Length", "0"); self.end_headers(); return
            self.send_response(302); self.cors()
            self.send_header("Location", auth_login_url(self.headers.get("Host", "localhost")))
            self.send_header("Content-Length", "0"); self.end_headers(); return
        if parsed.path == "/api/auth/callback":
            q = parse_qs(parsed.query)
            code = q.get("code", [""])[0]
            ok, sub = False, ""
            if code and auth_configured() and _auth_state_ok(q.get("state", [""])[0]):
                try:
                    tokens = _yt_token_request({
                        "code": code,
                        "client_id": YOUTUBE_OAUTH_CLIENT_ID,
                        "client_secret": YOUTUBE_OAUTH_CLIENT_SECRET,
                        "redirect_uri": _auth_redirect_uri(self.headers.get("Host", "localhost")),
                        "grant_type": "authorization_code",
                    })
                    profile = google_userinfo(tokens["access_token"])
                    _identity, _is_new, _plan = upsert_google_account(
                        profile, self.anon_identity())
                    if not self.is_owner():
                        record_login_event(profile, _is_new, _plan)
                        presence_login(_identity, profile.get("name", ""),
                                       profile.get("email", ""), _plan)
                    sub = str(profile["sub"]); ok = True
                except Exception:
                    ok = False
            self.send_response(302); self.cors()
            if ok:
                self.send_header("Set-Cookie", auth_cookie_header(sub))
            self.send_header("Location", "/?auth=" + ("ok" if ok else "error") + "#studio")
            self.send_header("Content-Length", "0"); self.end_headers(); return
        if parsed.path == "/api/auth/me":
            owner = self.is_owner()
            acct = account_public(self.identity(), self.client_address[0], owner=owner)
            self.json_response(200, {"ok": True,
                "logged_in": bool(self.google_sub()), "owner": owner,
                "user": acct.get("user"), "account": acct},
                extra_headers=self.auth_renew_headers())
            return
        if parsed.path in {"/api/owner/events", "/api/owner/users",
                           "/api/owner/presence"}:
            # V43: pannello proprietario, solo col codice.
            if not self.is_owner():
                self.json_response(403, {"ok": False,
                    "code": "owner_required",
                    "error": "Solo il proprietario puo' vedere questa lista."})
                return
            q = parse_qs(parsed.query)
            def _int(name: str, default: int) -> int:
                try:
                    return int(q.get(name, [str(default)])[0])
                except Exception:
                    return default
            if parsed.path == "/api/owner/presence":
                online = presence_online()
                self.json_response(200, {"ok": True, "online": online,
                    "total": len(online), "summary": owner_summary()})
            elif parsed.path == "/api/owner/users":
                users, total = registered_users(
                    q.get("q", [""])[0], _int("limit", 20), _int("offset", 0))
                self.json_response(200, {"ok": True, "users": users,
                    "total": total, "summary": owner_summary()})
            else:
                self.json_response(200, {"ok": True, "mode": ALERT_MODE,
                    "counts": alert_counts(), "summary": owner_summary(),
                    "total": events_total(),
                    "events": events_for_owner(_int("limit", 20),
                                               _int("offset", 0))})
            return
        if parsed.path == "/api/jobs/mine":
            if not self.login_gate():
                return
            jobs = recent_jobs_for(self.project_identity(), owner=self.is_owner())
            self.json_response(200, {"ok": True, "jobs": jobs})
            return
        if parsed.path == "/api/youtube/connect":
            if not self.is_owner() and not self.google_sub():
                self.send_response(302); self.cors()
                self.send_header("Location", "/api/auth/login")
                self.send_header("Content-Length", "0"); self.end_headers(); return
            if not yt_configured():
                self.send_response(302); self.cors()
                self.send_header("Location", "/?youtube=setup#calendario")
                self.send_header("Content-Length", "0"); self.end_headers(); return
            self.send_response(302); self.cors()
            self.send_header("Location", yt_connect_url(self.identity(), self.headers.get("Host", "localhost")))
            self.send_header("Content-Length", "0"); self.end_headers(); return
        if parsed.path == "/api/youtube/callback":
            q = parse_qs(parsed.query)
            identity = _yt_state_identity(q.get("state", [""])[0])
            code = q.get("code", [""])[0]
            ok = False
            if identity and code and yt_configured():
                try:
                    yt_exchange_code(code, identity, self.headers.get("Host", "localhost")); ok = True
                except Exception:
                    ok = False
            self.send_response(302); self.cors()
            self.send_header("Location", "/?youtube=" + ("connected" if ok else "error") + "#calendario")
            self.send_header("Content-Length", "0"); self.end_headers(); return
        if parsed.path == "/api/youtube/status":
            if not self.is_owner() and not self.google_sub():
                self.json_response(200, {"ok": True, "youtube": {
                    "configured": yt_configured(), "connected": False,
                    "login_required": True}}); return
            self.json_response(200, {"ok": True, "youtube": yt_status(self.identity())}); return
        if parsed.path in {"/api/account", "/api/plans"}:
            owner = self.is_owner()
            if self.google_sub() and not owner:
                presence_touch(self.identity())
            # Niente rinnovo persistente: cancella solo i vecchi cookie
            # V30/in chiaro se presenti. La sessione resta quella.
            headers = clear_old_owner_cookie_headers() + self.auth_renew_headers()
            self.json_response(200, {"ok": True, "account": account_public(
                self.identity(), self.client_address[0], owner=owner)},
                extra_headers=headers)
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            with JOBS_LOCK:
                job = JOBS.get(match.group(1))
            if not job:
                job = load_job_from_disk(match.group(1))
            if not job:
                self.json_response(404, {"ok": False, "error": "Lavoro non trovato o scaduto."})
                return
            if not self.job_gate(job):
                return
            self.json_response(200, {"ok": True, "job": job.public()})
            return



        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/schedule", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            with JOBS_LOCK:
                job = JOBS.get(match.group(1))
            if not job:
                job = load_job_from_disk(match.group(1))
            if not job:
                self.json_response(404, {"ok": False, "error": "Lavoro non trovato o scaduto."})
                return
            if not self.job_gate(job):
                return
            plan = sanitize_schedule(job.schedule, job) or default_schedule(job)
            cap = PLANS.get(self.plan_for(), PLANS["free"])["calendar_entries"]
            plan = plan[:cap]
            self.json_response(200, {"ok": True, "schedule": plan,
                                     "timezone": CALENDAR_TIMEZONE})
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/download\.zip", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            with JOBS_LOCK:
                _job = JOBS.get(match.group(1))
            _job = _job or load_job_from_disk(match.group(1))
            if not _job:
                self.json_response(404, {"ok": False, "error": "Lavoro non trovato o scaduto."})
                return
            if not self.job_gate(_job):
                return
            if not PLANS.get(self.plan_for(), PLANS["free"])["zip"]:
                self.json_response(402, {"ok": False, "code": "premium_required",
                    "error": "Lo ZIP con tutte le clip e' una funzione Creator/Pro. "
                             "Sul Free scarica le clip una alla volta, oppure passa a Creator per sbloccarlo."})
                return
            workdir = DATA_DIR / "jobs" / match.group(1)
            clips = sorted(
                p for p in workdir.glob("clip-*") if CLIP_FILE_RE.fullmatch(p.name)
            ) if workdir.is_dir() else []
            if not clips:
                self.json_response(404, {"ok": False, "error": "Nessuna clip pronta da scaricare."})
                return
            # ZIP su disco temporaneo unico per richiesta: due download ZIP
            # simultanei dello stesso job non devono corrompersi a vicenda.
            zip_path = workdir / f".zip-{uuid.uuid4().hex}.tmp"
            try:
                try:
                    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_STORED) as zf:
                        for clip in clips:
                            zf.write(clip, arcname=clip.name)
                except OSError:
                    self.json_response(500, {"ok": False, "error": "Spazio insufficiente per lo ZIP: scarica le clip una alla volta."})
                    return
                size = zip_path.stat().st_size
                self.send_response(200)
                self.cors()
                self.send_header("Content-Type", "application/zip")
                self.send_header("Content-Length", str(size))
                self.send_header("Content-Disposition", 'attachment; filename="clipforge-clips.zip"')
                self.end_headers()
                with zip_path.open("rb") as fh:
                    shutil.copyfileobj(fh, self.wfile, length=1024 * 1024)
            except (BrokenPipeError, ConnectionResetError):
                pass
            finally:
                zip_path.unlink(missing_ok=True)
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/files/([^/]+)", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            filename = unquote(match.group(2))
            with JOBS_LOCK:
                _job = JOBS.get(match.group(1))
            _job = _job or load_job_from_disk(match.group(1))
            if _job and not self.job_gate(_job):
                return
            if not _job and not self.is_owner() and not self.google_sub():
                if not self.login_gate():
                    return
            if not CLIP_FILE_RE.fullmatch(filename):
                # Solo clip/poster: cookies.txt, job.json, source.* e
                # qualsiasi altro file del workdir non sono scaricabili.
                self.json_response(404, {"ok": False, "error": "Clip non trovata o scaduta."})
                return
            path = DATA_DIR / "jobs" / match.group(1) / filename
            if not path.is_file():
                self.json_response(404, {"ok": False, "error": "Clip non trovata o scaduta."})
                return
            size = path.stat().st_size
            disposition = "inline" if "inline" in parse_qs(parsed.query) else "attachment"
            range_header = self.headers.get("Range", "")
            start, end = 0, size - 1
            range_match = re.fullmatch(r"bytes=(\d*)-(\d*)", range_header.strip())
            if range_match and (range_match.group(1) or range_match.group(2)):
                # Tronca a 18 cifre: un Range con migliaia di cifre faceva
                # esplodere int() (limite Python) e chiudeva la connessione.
                if range_match.group(1):
                    start = int(range_match.group(1)[:18])
                    if range_match.group(2):
                        end = min(int(range_match.group(2)[:18]), size - 1)
                else:
                    start = max(0, size - int(range_match.group(2)[:18]))
                if start > end or start >= size:
                    self.send_response(416)
                    self.cors()
                    self.send_header("Content-Range", f"bytes */{size}")
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
                self.send_response(206)
                self.cors()
                self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
            else:
                self.send_response(200)
                self.cors()
            self.send_header("Content-Type", "image/jpeg" if filename.endswith(".jpg") else "video/mp4")
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Content-Length", str(end - start + 1))
            self.send_header("Content-Disposition", f'{disposition}; filename="{filename}"')
            self.end_headers()
            with path.open("rb") as fh:
                fh.seek(start)
                remaining = end - start + 1
                while remaining > 0:
                    chunk = fh.read(min(1024 * 1024, remaining))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    remaining -= len(chunk)
            return

        self.json_response(404, {"ok": False, "error": "Endpoint non trovato."})

    def handle_upload(self, parsed) -> None:
        """Fallback senza YouTube: il browser invia il file video grezzo.

        POST /api/jobs/upload?layout=split&rights=1&filename=video.mp4
        Body: byte del file (niente multipart, streaming su disco).
        """
        if not self.authorized():
            self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
            return
        if self.rate_limited():
            self.json_response(429, {"ok": False, "error": "Troppi lavori nell'ultima ora."})
            return
        if not self.owner_key_gate():
            return
        query = parse_qs(parsed.query)
        if not self.credits_gate(query.get("duration_seconds", [None])[0]):
            return
        layout = query.get("layout", ["blur"])[0].lower()
        if layout not in {"blur", "split", "crop"}:
            layout = "blur"
        sub_lang = query.get("sublang", ["auto"])[0].lower()
        if sub_lang not in {"it", "en", "auto"}:
            sub_lang = "auto"
        filename = query.get("filename", ["video.mp4"])[0]
        suffix = Path(filename).suffix.lower()
        if suffix not in {".mp4", ".webm", ".mkv", ".mov", ".m4v"}:
            self.json_response(400, {"ok": False, "error": "Formato non supportato: usa MP4, WebM, MKV o MOV."})
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            length = 0
        if length <= 0:
            self.json_response(400, {"ok": False, "error": "Nessun file ricevuto."})
            return
        if length > MAX_UPLOAD_BYTES:
            self.json_response(413, {"ok": False, "error": f"File troppo grande (max {MAX_UPLOAD_BYTES // (1024*1024)} MB )."})
            return
        job = Job(id=str(uuid.uuid4()), video_id="upload", url="", layout=layout, sub_lang=sub_lang, source_type="upload", plan=self.plan_for(), identity=self.project_identity(), client_ip=self.client_address[0], project_title=sanitize_project_title(query.get("project_title", [""])[0], filename))
        # Prenota il posto PRIMA di ricevere i byte, in modo atomico:
        # prima il job entrava in JOBS solo a upload finito, quindi N
        # upload simultanei superavano tutti il limite e riempivano il disco.
        with JOBS_LOCK:
            active = sum(1 for e in JOBS.values() if e.status in {"queued", "downloading", "analyzing", "rendering"})
            if active < MAX_ACTIVE_JOBS:
                JOBS[job.id] = job
        if active >= MAX_ACTIVE_JOBS:
            self.json_response(429, {"ok": False, "error": "Il server è già occupato con altri lavori. Riprova tra qualche minuto."})
            return
        workdir = DATA_DIR / "jobs" / job.id
        workdir.mkdir(parents=True, exist_ok=True)
        target = workdir / f"source{suffix}"
        remaining = length
        upload_started = time.time()
        try:
            self.connection.settimeout(180)  # niente connessioni appese per sempre
            with target.open("wb") as fh:
                while remaining > 0:
                    if time.time() - upload_started > 7200:
                        raise TimeoutError("upload troppo lento")
                    chunk = self.rfile.read(min(1024 * 1024, remaining))
                    if not chunk:
                        break
                    fh.write(chunk)
                    remaining -= len(chunk)
        except Exception:
            with JOBS_LOCK:
                JOBS.pop(job.id, None)
            shutil.rmtree(workdir, ignore_errors=True)
            try:
                self.json_response(500, {"ok": False, "error": "Caricamento interrotto. Riprova."})
            except OSError:
                pass
            return
        finally:
            try:
                self.connection.settimeout(None)
            except OSError:
                pass
        if remaining > 0 or target.stat().st_size == 0:
            with JOBS_LOCK:
                JOBS.pop(job.id, None)
            shutil.rmtree(workdir, ignore_errors=True)
            self.json_response(400, {"ok": False, "error": "Caricamento incompleto. Riprova."})
            return
        save_job(job)
        submit_job(job)
        self.json_response(202, {"ok": True, "job": job.public()})


    def handle_upload_init(self) -> None:
        """V28: avvia un upload a pezzi. POST /api/uploads/init (JSON)."""
        if not self.authorized():
            self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
            return
        if self.rate_limited():
            self.json_response(429, {"ok": False, "error": "Troppi lavori nell'ultima ora."})
            return
        if not self.owner_key_gate():
            return
        payload = self.read_json()
        if payload is None:
            self.json_response(400, {"ok": False, "error": "Dati non validi."})
            return
        if not self.credits_gate(payload.get("duration_seconds")):
            return
        filename = str(payload.get("filename", "video.mp4"))
        suffix = Path(filename).suffix.lower()
        if suffix not in {".mp4", ".webm", ".mkv", ".mov", ".m4v"}:
            self.json_response(400, {"ok": False, "error": "Formato non supportato: usa MP4, WebM, MKV o MOV."})
            return
        try:
            size = int(payload.get("size", 0))
        except (TypeError, ValueError):
            size = 0
        if size <= 0:
            self.json_response(400, {"ok": False, "error": "Nessun file ricevuto."})
            return
        if size > MAX_UPLOAD_BYTES:
            self.json_response(413, {"ok": False, "error": f"File troppo grande (max {MAX_UPLOAD_BYTES // (1024*1024)} MB )."})
            return
        layout = str(payload.get("layout", "blur")).lower()
        if layout not in {"blur", "split", "crop"}:
            layout = "blur"
        sub_lang = str(payload.get("sublang", "auto")).lower()
        if sub_lang not in {"it", "en", "auto"}:
            sub_lang = "auto"
        # Disco piccolo (Cloady 1GB): pulisci prima, poi verifica spazio.
        cleanup_disk(need_bytes=size)
        free = disk_free_bytes()
        if free and free < size + 100 * 1024 * 1024:
            self.json_response(507, {"ok": False, "code": "disk_full",
                "error": (f"Spazio insufficiente : liberi "
                          f"{free // (1024*1024)} MB, il file ne richiede "
                          f"{size // (1024*1024)} MB. Scarica le clip vecchie e riprova tra poco, "
                          f"oppure carica un file piu' leggero.")})
            return
        upload_id = str(uuid.uuid4())
        meta = {"id": upload_id, "filename": filename[:200], "suffix": suffix,
                "size": size, "layout": layout, "sub_lang": sub_lang,
                "plan": self.plan_for(), "identity": self.project_identity(),
                "project_title": sanitize_project_title(payload.get("project_title", ""), filename),
                "client_ip": self.client_address[0],
                "chunks": (size + CHUNK_SIZE - 1) // CHUNK_SIZE,
                "received": [], "created_at": time.time(), "job_id": ""}
        try:
            _upload_dir(upload_id).mkdir(parents=True, exist_ok=True)
            with (_upload_dir(upload_id) / "data.part").open("wb") as fh:
                fh.truncate(size)  # sparse: i pezzi scrivono al loro offset
            _save_upload_meta(meta)
        except OSError:
            shutil.rmtree(_upload_dir(upload_id), ignore_errors=True)
            self.json_response(507, {"ok": False, "code": "disk_full",
                "error": "Spazio insufficiente . Riprova tra poco."})
            return
        print(f"[upload] init {upload_id} size={size} chunks={meta['chunks']} "
              f"free_mb={free // (1024*1024)}", flush=True)
        self.json_response(201, {"ok": True, "upload_id": upload_id,
                                 "chunk_size": CHUNK_SIZE, "chunks": meta["chunks"]})

    def _upload_meta_gate(self, upload_id: str) -> dict[str, Any] | None:
        meta = _load_upload_meta(upload_id)
        if meta is None:
            self.json_response(404, {"ok": False, "error": "Caricamento non trovato o scaduto. Riprova dal pulsante Crea le clip."})
            return None
        if not self.is_owner() and not self.google_sub():
            self.json_response(401, {"ok": False, "code": "login_required",
                "error": "Accedi con Google per creare le clip."})
            return None
        if meta.get("identity") != self.project_identity() and not self.is_owner():
            self.json_response(403, {"ok": False, "error": "Questo caricamento appartiene a un'altra sessione."})
            return None
        return meta

    def handle_upload_chunk(self, upload_id: str, parsed) -> None:
        """V28: un pezzo. POST /api/uploads/<id>/chunk?index=N (byte grezzi)."""
        if not self.authorized():
            self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
            return
        meta = self._upload_meta_gate(upload_id)
        if meta is None:
            return
        if meta.get("job_id"):
            self.json_response(409, {"ok": False, "error": "Caricamento gia' completato."})
            return
        query = parse_qs(parsed.query)
        try:
            index = int(query.get("index", ["-1"])[0])
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            index, length = -1, 0
        size, chunks = int(meta["size"]), int(meta["chunks"])
        expected = min(CHUNK_SIZE, size - index * CHUNK_SIZE) if 0 <= index < chunks else 0
        if expected <= 0 or length != expected:
            self.json_response(400, {"ok": False,
                "error": "Caricamento non riuscito. Riprova."})
            return
        part = _upload_dir(upload_id) / "data.part"
        remaining = length
        try:
            self.connection.settimeout(180)
            with UPLOADS_LOCK:
                with part.open("r+b") as fh:
                    fh.seek(index * CHUNK_SIZE)
                    while remaining > 0:
                        chunk = self.rfile.read(min(1024 * 1024, remaining))
                        if not chunk:
                            break
                        fh.write(chunk)
                        remaining -= len(chunk)
        except OSError as exc:
            # Disco pieno o connessione caduta a meta' pezzo: il pezzo NON
            # viene segnato ricevuto, il browser lo rimanda da solo.
            code = 507 if getattr(exc, "errno", None) == 28 else 500
            try:
                self.json_response(code, {"ok": False,
                    "error": "Spazio insufficiente ." if code == 507
                             else "Pezzo interrotto: riprovo automaticamente."})
            except OSError:
                pass
            return
        finally:
            try:
                self.connection.settimeout(None)
            except OSError:
                pass
        if remaining > 0:
            self.json_response(400, {"ok": False, "error": "Pezzo incompleto: riprovo automaticamente."})
            return
        with UPLOADS_LOCK:
            meta = _load_upload_meta(upload_id) or meta
            received = sorted({int(i) for i in meta.get("received", [])} | {index})
            meta["received"] = received
            _save_upload_meta(meta)
        self.json_response(200, {"ok": True, "index": index,
                                 "received": len(received), "chunks": chunks})

    def handle_upload_finish(self, upload_id: str) -> None:
        """V28: assembla e avvia lo stesso job di sempre. Idempotente."""
        if not self.authorized():
            self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
            return
        if not self.owner_key_gate():
            return
        self.read_json()
        meta = self._upload_meta_gate(upload_id)
        if meta is None:
            return
        if meta.get("job_id"):
            with JOBS_LOCK:
                job = JOBS.get(str(meta["job_id"]))
            job = job or load_job_from_disk(str(meta["job_id"]))
            if job:
                self.json_response(202, {"ok": True, "job": job.public()})
                return
        received = {int(i) for i in meta.get("received", [])}
        missing = [i for i in range(int(meta["chunks"])) if i not in received]
        if missing:
            self.json_response(409, {"ok": False, "code": "chunks_missing",
                "missing": missing[:50],
                "error": f"Mancano {len(missing)} pezzi del file. Riprova."})
            return
        part = _upload_dir(upload_id) / "data.part"
        if not part.is_file() or part.stat().st_size != int(meta["size"]):
            self.json_response(409, {"ok": False, "error": "File assemblato incompleto. Riprova il caricamento."})
            return
        job = Job(id=str(uuid.uuid4()), video_id="upload", url="",
                  layout=meta.get("layout", "blur"), sub_lang=meta.get("sub_lang", "auto"),
                  source_type="upload", plan=meta.get("plan", "free"),
                  identity=meta.get("identity", ""), client_ip=meta.get("client_ip", ""),
                  project_title=sanitize_project_title(meta.get("project_title", ""), str(meta.get("filename", ""))))
        with JOBS_LOCK:
            active = sum(1 for e in JOBS.values() if e.status in {"queued", "downloading", "analyzing", "rendering"})
            if active < MAX_ACTIVE_JOBS:
                JOBS[job.id] = job
        if active >= MAX_ACTIVE_JOBS:
            # L'upload resta sul disco: il browser riprova finish da solo.
            self.json_response(429, {"ok": False, "error": "Il server è già occupato con altri lavori. Riprovo automaticamente tra poco."})
            return
        workdir = DATA_DIR / "jobs" / job.id
        try:
            workdir.mkdir(parents=True, exist_ok=True)
            os.replace(part, workdir / f"source{meta.get('suffix', '.mp4')}")
        except OSError:
            with JOBS_LOCK:
                JOBS.pop(job.id, None)
            self.json_response(507, {"ok": False, "code": "disk_full",
                "error": "Spazio insufficiente  per avviare il lavoro."})
            return
        with UPLOADS_LOCK:
            meta["job_id"] = job.id
            _save_upload_meta(meta)  # resta solo meta: finish ripetuto = stesso job
        save_job(job)
        submit_job(job)
        print(f"[upload] finish {upload_id} -> job {job.id} size={meta['size']}", flush=True)
        self.json_response(202, {"ok": True, "job": job.public()})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path == "/api/jobs/upload":
            self.handle_upload(parsed)
            return
        if parsed.path == "/api/uploads/init":
            self.handle_upload_init()
            return
        match = re.fullmatch(r"/api/uploads/([a-f0-9-]{36})/(chunk|finish)", parsed.path)
        if match:
            if match.group(2) == "chunk":
                self.handle_upload_chunk(match.group(1), parsed)
            else:
                self.handle_upload_finish(match.group(1))
            return

        if parsed.path == "/api/auth/logout":
            self.read_json()
            if self.google_sub():
                # V43: chi si scollega sparisce subito da Collegati ora.
                presence_logout(self.identity())
            self.json_response(200, {"ok": True, "logged_in": False,
                "message": "Accesso chiuso."},
                extra_headers=[("Set-Cookie", clear_cookie_header(AUTH_COOKIE))])
            return
        if parsed.path == "/api/auth/delete-account":
            payload = self.read_json() or {}
            if not self.google_sub():
                self.json_response(401, {"ok": False,
                    "code": "login_required",
                    "error": "Accedi con Google per eliminare l'account."})
                return
            if payload.get("confirm") is not True:
                self.json_response(400, {"ok": False,
                    "error": "Conferma mancante: account non eliminato."})
                return
            if not delete_google_account(self.identity()):
                self.json_response(404, {"ok": False,
                    "error": "Account non trovato."})
                return
            self.json_response(200, {"ok": True, "logged_in": False,
                "message": "Account eliminato."},
                extra_headers=[("Set-Cookie", clear_cookie_header(AUTH_COOKIE))])
            return
        if parsed.path == "/api/owner/verify":
            # V39: codice a ogni apertura pagina. Token breve solo in
            # memoria pagina (header), nessun cookie proprietario.
            self.read_json()
            _k = self.supplied_owner_key()
            if OWNER_KEY and _k and secrets.compare_digest(_k.encode(), OWNER_KEY.encode()):
                self.json_response(200, {"ok": True, "owner": True,
                    "owner_token": make_owner_token(),
                    "message": "Proprietario illimitato attivo",
                    "account": account_public(self.identity(),
                        self.client_address[0], owner=True)},
                    extra_headers=self.owner_cookie_headers())
            else:
                self.json_response(401, {"ok": False, "owner": False,
                    "code": "owner_key_invalid",
                    "error": "Chiave proprietario sbagliata."},
                    extra_headers=[("Set-Cookie", clear_cookie_header(OWNER_COOKIE))]
                    + clear_old_owner_cookie_headers())
            return

        if parsed.path == "/api/owner/logout":
            # Esci: cancella la sessione proprietario subito.
            self.read_json()
            self.json_response(200, {"ok": True, "owner": False,
                "message": "Sessione proprietario chiusa.",
                "account": account_public(self.identity(),
                    self.client_address[0], owner=False)},
                extra_headers=[("Set-Cookie", clear_cookie_header(OWNER_COOKIE))]
                + clear_old_owner_cookie_headers())
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/delete", parsed.path)
        if match:
            self.read_json()
            with JOBS_LOCK:
                job = JOBS.get(match.group(1))
            job = job or load_job_from_disk(match.group(1))
            if not job:
                self.json_response(404, {"ok": False, "error": "Progetto non trovato o gia' scaduto."}); return
            if not self.job_gate(job):
                return
            if job.status in {"queued", "downloading", "analyzing", "rendering"}:
                self.json_response(409, {"ok": False, "error": "Questo progetto sta ancora lavorando: aspetta che finisca."}); return
            shutil.rmtree(DATA_DIR / "jobs" / job.id, ignore_errors=True)
            with JOBS_LOCK:
                JOBS.pop(job.id, None)
            self.json_response(200, {"ok": True, "message": "Progetto eliminato."}); return
        if parsed.path == "/api/stripe/webhook":
            # Webhook Stripe: corpo grezzo + firma verificata. Mai
            # fidarsi del browser: il piano si attiva solo qui.
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                length = -1
            if length < 0 or length > 1024 * 1024:
                self.json_response(400, {"ok": False, "error": "Payload non valido."})
                return
            raw = self.rfile.read(length)
            if not BILLING_ENABLED:
                self.json_response(503, {"ok": False, "code": "billing_not_active"})
                return
            if not verify_stripe_signature(
                    raw, self.headers.get("Stripe-Signature", "")):
                self.json_response(400, {"ok": False, "code": "bad_signature"})
                return
            try:
                event = json.loads(raw.decode("utf-8"))
            except Exception:
                self.json_response(400, {"ok": False, "error": "Evento non valido."})
                return
            result = handle_stripe_event(event if isinstance(event, dict) else {})
            self.json_response(200, {"received": True, **result})
            return
        if parsed.path in {"/api/waitlist", "/api/billing/checkout",
                           "/api/billing/portal"}:
            payload = self.read_json()
            if payload is None:
                self.json_response(400, {"ok": False, "error": "Dati non validi."})
                return
            if parsed.path.startswith("/api/billing/"):
                if self.is_owner():
                    self.json_response(400, {"ok": False, "code": "owner_unlimited",
                        "error": "Proprietario illimitato: nessun pagamento necessario."})
                    return
                if not self.login_gate():
                    return
                if not BILLING_ENABLED:
                    self.json_response(503, {"ok": False, "code": "billing_not_active",
                        "error": ("I pagamenti non sono ancora attivi. Lascia l'email "
                                  "nella lista d'attesa e sarai tra i primi a saperlo.")})
                    return
                acct = get_account(self.identity(), self.client_address[0])
                origin = public_origin(self.headers.get("Host", "localhost"))
                try:
                    if parsed.path == "/api/billing/portal":
                        if not acct.get("stripe_customer_id"):
                            self.json_response(400, {"ok": False,
                                "code": "no_subscription",
                                "error": "Nessun abbonamento da gestire."})
                            return
                        session = stripe_api(
                            "/billing_portal/sessions",
                            stripe_portal_params(acct, origin))
                    else:
                        plan_wanted = str(payload.get("plan", "")).lower()
                        if plan_wanted not in {"creator", "pro"}:
                            self.json_response(400, {"ok": False,
                                "error": "Piano non valido."})
                            return
                        sub = _billing_public(acct)["subscription"]
                        if sub["active"]:
                            # Mai due abbonamenti: cambi e cancellazioni
                            # dal portale Stripe, un solo addebito.
                            self.json_response(409, {"ok": False,
                                "code": "already_subscribed",
                                "error": ("Hai gia' un abbonamento attivo: "
                                          "gestiscilo da Gestisci abbonamento.")})
                            return
                        session = stripe_api(
                            "/checkout/sessions",
                            stripe_checkout_params(self.identity(), acct,
                                                   plan_wanted, origin))
                except RuntimeError:
                    self.json_response(502, {"ok": False, "code": "stripe_error",
                        "error": "Pagamento non partito. Nessun addebito: riprova."})
                    return
                url = str(session.get("url") or "")
                if not url.startswith("https://"):
                    self.json_response(502, {"ok": False, "code": "stripe_error",
                        "error": "Pagamento non partito. Nessun addebito: riprova."})
                    return
                self.json_response(200, {"ok": True, "url": url})
                return
            email = str(payload.get("email", "")).strip().lower()
            plan_wanted = str(payload.get("plan", "creator")).lower()
            if plan_wanted not in {"creator", "pro"}:
                plan_wanted = "creator"
            if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]{2,}", email) or len(email) > 254:
                self.json_response(400, {"ok": False, "error": "Email non valida."})
                return
            with ACCOUNTS_LOCK:
                data = _load_accounts()
                wait = data.setdefault("_waitlist", [])
                entry = {"email_hash": hashlib.sha256(email.encode()).hexdigest(),
                         "plan": plan_wanted, "at": time.time()}
                if entry["email_hash"] not in {w.get("email_hash") for w in wait if isinstance(w, dict)}:
                    wait.append(entry)
                    _save_accounts(data)
            self.json_response(200, {"ok": True,
                "message": "Sei in lista d'attesa Premium. Nessun pagamento preso."})
            return

        if parsed.path == "/api/youtube/disconnect":
            self.read_json()
            if not self.login_gate():
                return
            yt_disconnect(self.identity())
            self.json_response(200, {"ok": True, "youtube": yt_status(self.identity())}); return
        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/publish-youtube", parsed.path)
        if match:
            payload = self.read_json() or {}
            if not self.login_gate():
                return
            if not self.is_owner() and not PLANS.get(self.plan_for(), PLANS["free"]).get("youtube_auto"):
                self.json_response(402, {"ok": False, "code": "plan_required",
                    "error": "Pubblicazione automatica YouTube: piano Pro."}); return
            if not yt_configured():
                self.json_response(503, {"ok": False, "code": "youtube_not_configured",
                    "error": "Collegamento YouTube non ancora configurato sul server."}); return
            if not yt_status(self.identity())["connected"]:
                self.json_response(401, {"ok": False, "code": "youtube_not_connected",
                    "error": "Collega prima il tuo canale YouTube."}); return
            with JOBS_LOCK:
                job = JOBS.get(match.group(1))
            if not job:
                job = load_job_from_disk(match.group(1))
            if not job:
                self.json_response(404, {"ok": False, "error": "Lavoro non trovato o scaduto."}); return
            if not self.job_gate(job):
                return
            if isinstance(payload.get("schedule"), list):
                plan = sanitize_schedule(payload["schedule"], job)
                if plan is not None:
                    with JOBS_LOCK:
                        job.schedule = plan
                    save_job(job)
            identity = self.identity()
            mfk = payload.get("made_for_kids") is True
            cat = str(payload.get("category_id", "20"))[:4]
            only = None
            if isinstance(payload.get("filenames"), list):
                only = {str(f) for f in payload["filenames"]
                        if CLIP_FILE_RE.fullmatch(str(f))}
            def _run_publish():
                try:
                    yt_publish_job(job, identity, mfk, cat, only)
                except Exception as exc:
                    plan = sanitize_schedule(job.schedule, job) or default_schedule(job)
                    for e in plan:
                        if not e.get("youtube_id"):
                            e["youtube_status"] = f"errore: {exc}"[:120]
                    with JOBS_LOCK:
                        job.schedule = plan
                    save_job(job)
            threading.Thread(target=_run_publish, daemon=True).start()
            self.json_response(202, {"ok": True, "message": "Pubblicazione avviata: le clip vengono caricate e programmate su YouTube."}); return
        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/schedule", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
            except ValueError:
                length = -1
            if length < 0 or length > 256 * 1024:
                self.json_response(400, {"ok": False, "error": "Dati non validi."})
                return
            try:
                payload = json.loads(self.rfile.read(length) or b"{}")
            except (ValueError, json.JSONDecodeError):
                self.json_response(400, {"ok": False, "error": "Dati non validi."})
                return
            if not isinstance(payload, dict):
                self.json_response(400, {"ok": False, "error": "Dati non validi."})
                return
            with JOBS_LOCK:
                job = JOBS.get(match.group(1))
            if not job:
                job = load_job_from_disk(match.group(1))
            if not job:
                self.json_response(404, {"ok": False, "error": "Lavoro non trovato o scaduto."})
                return
            if not self.job_gate(job):
                return
            plan = sanitize_schedule(payload.get("schedule"), job)
            if plan is None:
                self.json_response(400, {"ok": False, "error": "Piano non valido."})
                return
            with JOBS_LOCK:
                job.schedule = plan
                job.updated_at = time.time()
            save_job(job)  # piano nel job.json: mai servito dai file (whitelist)
            self.json_response(200, {"ok": True, "schedule": plan})
            return
        if parsed.path == "/api/jobs":
            # V21: niente download da link (YouTube blocca gli IP dei
            # server gratuiti). Solo upload file, con karaoke Whisper.
            self.json_response(410, {"ok": False, "code": "upload_only",
                "error": "Il download da link non e' piu' disponibile: carica il file video."})
            return
        self.json_response(404, {"ok": False, "error": "Endpoint non trovato."})


class ClipForgeServer(ThreadingHTTPServer):
    daemon_threads = True

    def handle_error(self, request, client_address) -> None:  # noqa: ANN001
        import sys
        exc = sys.exc_info()[1]
        if isinstance(exc, (BrokenPipeError, ConnectionResetError, TimeoutError)):
            return  # client che chiude un download: normale, niente traceback
        super().handle_error(request, client_address)


def main() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    cleanup_disk()  # V39: progetti scaduti via prima di tutto
    restore_jobs()  # recupera progetti/clip gia su disco
    threading.Thread(target=cleanup_old_jobs, daemon=True).start()
    print(f"ClipForge Cloud in ascolto su {HOST}:{PORT}, dati in {DATA_DIR}", flush=True)
    ClipForgeServer((HOST, PORT), Handler).serve_forever()


if __name__ == "__main__":
    main()
