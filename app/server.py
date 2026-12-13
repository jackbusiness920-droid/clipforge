#!/usr/bin/env python3
"""
ClipForge Cloud Backend

API pensata per essere messa online (VPS/Docker) e usata dal sito:
l'utente incolla un link YouTube, il server scarica il video, analizza
l'audio, sceglie i momenti migliori e renderizza clip verticali MP4.

Usare solo per video propri, Creative Commons o con permesso del
proprietario. Prima di un lancio commerciale servono termini d'uso,
privacy, gestione diritti/copyright e verifica delle regole YouTube.
"""

from __future__ import annotations

import array
import csv
import hashlib
import io
import bisect
import json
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
from urllib.parse import parse_qs, unquote, urlparse

HOST = os.getenv("HOST", "0.0.0.0")
PORT = int(os.getenv("PORT", "8080"))
DATA_DIR = Path(os.getenv("DATA_DIR", "/data" if Path("/data").exists() else "data"))
API_KEY = os.getenv("CLIPFORGE_API_KEY", "").strip()
ALLOWED_ORIGIN = os.getenv("ALLOWED_ORIGIN", "*").strip() or "*"
MAX_DURATION = int(os.getenv("MAX_DURATION_SECONDS", str(2 * 60 * 60)))
MAX_CLIPS = int(os.getenv("MAX_CLIPS", "100"))
MIN_CLIP_SCORE = int(os.getenv("MIN_CLIP_SCORE", "45"))
MAX_WORKERS = int(os.getenv("MAX_WORKERS", "2"))
JOB_TTL_SECONDS = int(os.getenv("JOB_TTL_SECONDS", str(24 * 60 * 60)))
RATE_LIMIT_PER_HOUR = int(os.getenv("RATE_LIMIT_PER_HOUR", "20"))
MAX_ACTIVE_JOBS = int(os.getenv("MAX_ACTIVE_JOBS", "4"))
MAX_UPLOAD_BYTES = int(os.getenv("MAX_UPLOAD_MB", "1500")) * 1024 * 1024
BGUTIL_HOME = Path(os.getenv("BGUTIL_HOME", "/opt/bgutil/server"))
POT_PROVIDER_OK = False
# V16 auto-download: Jack non deve riesportare cookie a mano.
# Il server si aggiorna yt-dlp da solo (in DATA_DIR, senza toccare
# l'immagine), tiene vivo il PO-token provider e ruota i client
# YouTube con backoff. Limite onesto: se YouTube blocca l'IP
# datacenter di Render, nessun trucco gratuito garantisce il
# download; in quel caso resta l'upload file, che funziona sempre.
VERSION = "v19-warp"
YTDLP_AUTO_UPDATE = os.getenv("YTDLP_AUTO_UPDATE", "1") != "0"
YTDLP_CMD: list[str] = ["yt-dlp"]
YTDLP_PYTHONPATH = ""
YTDLP_VERSION = ""
YTDLP_UPDATE_DONE = threading.Event()
YTDLP_UPDATE_LOCK = threading.Lock()
# V19 esperimento WARP: egress Cloudflare WARP gratuito via
# WireGuard in userspace (wgcf + wireproxy, niente TUN/NET_ADMIN).
# Render/Cloady/Railway sono tutti bloccati da YouTube come IP
# datacenter; WARP cambia l'IP di uscita del solo download yt-dlp
# (proxy SOCKS5 locale). Registrazione una tantum salvata in
# DATA_DIR/warp (su Cloady il disco persiste). Se WARP non parte o
# YouTube blocca anche lui, fallback automatico alla rotazione V16:
# mai peggio di prima. Disattivabile con WARP_ENABLED=0.
WARP_ENABLED = os.getenv("WARP_ENABLED", "1") != "0"
WARP_SOCKS_PORT = int(os.getenv("WARP_SOCKS_PORT", "25344"))
WARP_LOCK = threading.Lock()
WARP_PROC: subprocess.Popen | None = None
WARP_OK = False
WARP_LAST_FAIL = 0.0
# V12 calendario. Pubblicazione automatica YouTube NON attiva: richiede
# OAuth ufficiale Google (scope youtube.upload), consenso del proprietario
# del canale e verifica/audit dell'app. Config predisposta ma vuota:
# YOUTUBE_OAUTH_CLIENT_ID / YOUTUBE_OAUTH_CLIENT_SECRET solo lato server
# (mai in pagina, mai su GitHub). Finche' sono vuote, ClipForge prepara
# piano, titoli e checklist e apre YouTube Studio per l'upload manuale.
YOUTUBE_OAUTH_CLIENT_ID = os.getenv("YOUTUBE_OAUTH_CLIENT_ID", "").strip()
YOUTUBE_OAUTH_CLIENT_SECRET = os.getenv("YOUTUBE_OAUTH_CLIENT_SECRET", "").strip()
CALENDAR_TIMEZONE = os.getenv("CALENDAR_TIMEZONE", "Europe/Rome").strip() or "Europe/Rome"
# V14 monetizzazione (V13) onesta. OWNER_KEY solo env lato server (mai in
# pagina/repo): chi la inserisce in pagina e' proprietario illimitato.
# Stripe predisposto ma DISATTIVO finche' le env sono vuote: nessun
# pagamento finto, solo lista d'attesa. Per incassare davvero servono
# account Stripe intestato a un maggiorenne, DB vero e hosting stabile.
OWNER_KEY = os.getenv("OWNER_KEY", "").strip()
STRIPE_SECRET_KEY = os.getenv("STRIPE_SECRET_KEY", "").strip()
STRIPE_PRICE_CREATOR = os.getenv("STRIPE_PRICE_CREATOR", "").strip()
STRIPE_PRICE_PRO = os.getenv("STRIPE_PRICE_PRO", "").strip()
BILLING_ENABLED = bool(STRIPE_SECRET_KEY and STRIPE_PRICE_CREATOR and STRIPE_PRICE_PRO)

# V14 ribilanciamento dai dati reali di Jack: un video di 30 minuti
# puo' produrre 26 clip, quindi il valore non e' solo nei minuti
# analizzati ma nelle clip consegnate. Free = assaggio UNA TANTUM
# (90 crediti, max 4 clip/video, max 10 clip totali: una vittoria vera,
# contenuti, non un mese). Creator = pubblicazione quotidiana
# (300 crediti/mese, max 30 clip/video, 60 clip/mese: un video denso
# da 30 min puo' dare ~26 clip, quasi un mese a 1/giorno, e restano
# crediti). Pro = volumi alti/multi-canale. Niente watermark.
PLANS = {
    "free":    {"name": "Free",    "price_eur": 0,  "credits": 90,
                "trial": True, "max_clips_job": 4, "max_clips_total": 10,
                "zip": False, "calendar_entries": 4,
                "advanced_titles": False, "priority": False, "history_days": 1},
    "creator": {"name": "Creator", "price_eur": 9,  "credits": 300,
                "trial": False, "max_clips_job": 30, "max_clips_total": 60,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True, "history_days": 7},
    "pro":     {"name": "Pro",     "price_eur": 19, "credits": 900,
                "trial": False, "max_clips_job": 100, "max_clips_total": 200,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True, "history_days": 30},
    "owner":   {"name": "Proprietario", "price_eur": 0, "credits": None,
                "trial": False, "max_clips_job": 100, "max_clips_total": None,
                "zip": True,  "calendar_entries": 100,
                "advanced_titles": True, "priority": True, "history_days": 30},
}
# Anti-abuso prova gratuita: tetto crediti Free per IP (una tantum,
# non mensile: il Free non si rinnova). 180 = due prove complete da
# 90, tollera IP condivisi (famiglia/scuola) senza regalare mesi.
FREE_IP_TRIAL_CREDIT_CAP = int(os.getenv(
    "FREE_IP_TRIAL_CREDIT_CAP",
    os.getenv("FREE_IP_MONTHLY_CREDIT_CAP", "180")))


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
    if PLANS[plan].get("trial"):
        # La prova gratuita NON si rinnova ogni mese.
        acct["period"] = "trial"
    elif acct.get("period") != _period():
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
            acct = {"plan": "free", "period": "trial", "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            data[key] = acct
        before = json.dumps(acct, sort_keys=True, default=str)
        _normalize_account(acct)
        if json.dumps(acct, sort_keys=True, default=str) != before:
            _save_accounts(data)
        return {"key": key, **acct}


def account_public(identity: str, ip: str = "", owner: bool = False) -> dict[str, Any]:
    if owner:
        return {"plan": "owner", "plan_name": "Proprietario", "owner": True,
                "credits_total": None, "credits_used": 0, "credits_left": None,
                "clips_total": None, "clips_used": 0, "clips_left": None,
                "trial": False,
                "period": _period(), "billing_enabled": BILLING_ENABLED,
                "plans": PLANS, "credit_rule": "1 credito = 1 minuto di video (minimo 3)"}
    acct = get_account(identity, ip)
    plan = acct.get("plan") if acct.get("plan") in PLANS else "free"
    total = PLANS[plan]["credits"]
    used = int(acct.get("used", 0) or 0)
    clips_total = PLANS[plan]["max_clips_total"]
    clips_used = int(acct.get("clips_used", 0) or 0)
    return {"plan": plan, "plan_name": PLANS[plan]["name"], "owner": False,
            "credits_total": total, "credits_used": used,
            "credits_left": max(0, total - used), "period": acct.get("period"),
            "clips_total": clips_total, "clips_used": clips_used,
            "clips_left": (None if clips_total is None
                           else max(0, clips_total - clips_used)),
            "trial": bool(PLANS[plan].get("trial")),
            "billing_enabled": BILLING_ENABLED, "plans": PLANS,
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
            acct = {"plan": "free", "period": "trial", "used": 0,
                    "clips_used": 0, "ip_used": {},
                    "created_at": time.time()}
            data[key] = acct
        _normalize_account(acct)
        plan = acct["plan"]
        total = PLANS[plan]["credits"]
        used = int(acct.get("used", 0) or 0)
        ip_key = hashlib.sha256(("ip:" + (ip or "?")).encode()).hexdigest()[:24]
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
            acct = {"plan": plan, "period": "trial", "used": 0,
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
            ip_key = hashlib.sha256(("ip:" + (ip or "?")).encode()).hexdigest()[:24]
            ip_map = data.setdefault("_ip_trial", {})
            ip_map[ip_key] = max(0, int(ip_map.get(ip_key, 0) or 0) - cost)
        _save_accounts(data)


VIDEO_ID_RE = re.compile(r"^[A-Za-z0-9_-]{11}$")
SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+$")
# V11 fix sicurezza: dalla cartella job si servono SOLO clip e poster.
# Prima qualsiasi nome sicuro era servito, inclusi cookies.txt (cookie
# YouTube del proprietario copiati nel workdir), job.json e source.*:
# chi creava un job conosceva l'id e poteva scaricarli.
CLIP_FILE_RE = re.compile(r"^clip-\d+-score-\d+\.mp4$|^clip-\d+-poster\.jpg$")


def extract_video_id(raw_url: str) -> str | None:
    try:
        parsed = urlparse(raw_url.strip())
    except ValueError:
        return None
    host = (parsed.hostname or "").lower()
    if host not in {
        "youtube.com",
        "www.youtube.com",
        "m.youtube.com",
        "music.youtube.com",
        "youtu.be",
        "www.youtu.be",
        "youtube-nocookie.com",
        "www.youtube-nocookie.com",
    }:
        return None
    candidate = ""
    if host.endswith("youtu.be"):
        candidate = parsed.path.strip("/").split("/")[0]
    elif parsed.path == "/watch":
        candidate = parse_qs(parsed.query).get("v", [""])[0]
    else:
        parts = [p for p in parsed.path.split("/") if p]
        if len(parts) >= 2 and parts[0] in {"shorts", "live", "embed", "v"}:
            candidate = parts[1]
    return candidate if VIDEO_ID_RE.fullmatch(candidate or "") else None


INDEX_HTML = '<!doctype html>\n<html lang="it">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width,initial-scale=1">\n<title>ClipForge — Da un video lungo a Short pronti da pubblicare</title>\n<meta name="description" content="Incolla un link YouTube o carica un file: ClipForge trova i momenti forti e crea clip verticali 9:16 con facecam automatica e sottotitoli karaoke.">\n<style>\n:root{--bg:#07070d;--panel:#11111d;--panel2:#171728;--line:#262640;--text:#f6f6fb;--muted:#bcbcd2;--violet:#7c3aed;--violet2:#a855f7;--cyan:#22d3ee;--green:#34d399;--red:#fb7185;--yellow:#facc15;--radius:22px}\n*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--text);overflow-x:hidden}\nbody:before{content:"";position:fixed;inset:0;background:radial-gradient(900px 500px at 15% -5%,rgba(124,58,237,.35),transparent 60%),radial-gradient(800px 450px at 90% 0%,rgba(34,211,238,.18),transparent 60%),radial-gradient(700px 500px at 50% 110%,rgba(168,85,247,.16),transparent 60%);pointer-events:none;z-index:-1}\na{color:inherit}.wrap{max-width:1180px;margin:auto;padding:0 20px}\nnav{display:flex;align-items:center;justify-content:space-between;padding:20px 0;gap:16px}\n.logo{font-size:26px;font-weight:900;letter-spacing:-.5px}.logo span{background:linear-gradient(90deg,var(--violet2),var(--cyan));-webkit-background-clip:text;background-clip:text;color:transparent}\n.logo small{display:block;font-size:11px;letter-spacing:.22em;color:var(--muted);font-weight:700}\n.navlinks{display:flex;gap:22px;color:var(--muted);font-size:15px}.navlinks a{text-decoration:none}.navlinks a:hover{color:#fff}\n.badge{display:inline-flex;align-items:center;gap:8px;padding:7px 13px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.04);font-size:13px;color:#d9d9ea}\n.dot{width:8px;height:8px;border-radius:50%;background:var(--green);box-shadow:0 0 12px var(--green);animation:pulse 1.8s infinite}\n@keyframes pulse{50%{opacity:.45}}\n.hero{text-align:center;padding:54px 0 34px;animation:rise .7s ease both}\n@keyframes rise{from{opacity:0;transform:translateY(18px)}}\n.hero h1{font-size:clamp(38px,6.4vw,72px);line-height:1.02;letter-spacing:-2px;margin:20px auto 16px;max-width:900px}\n.hero h1 em{font-style:normal;background:linear-gradient(90deg,#c084fc,#22d3ee);-webkit-background-clip:text;background-clip:text;color:transparent}\n.hero p{color:var(--muted);font-size:clamp(16px,2.2vw,20px);line-height:1.55;max-width:760px;margin:auto}\n.pills{display:flex;flex-wrap:wrap;gap:9px;justify-content:center;margin-top:24px}\n.pill{padding:8px 14px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.035);font-size:13.5px;color:#dedeee}\n.studio{background:linear-gradient(180deg,rgba(255,255,255,.055),rgba(255,255,255,.02));border:1px solid var(--line);border-radius:28px;padding:26px;box-shadow:0 30px 80px rgba(0,0,0,.45);backdrop-filter:blur(10px);animation:rise .7s .08s ease both}\n.studio h2{margin:0 0 4px;font-size:26px;letter-spacing:-.5px}.studio .sub{color:var(--muted);margin:0 0 18px;line-height:1.5}\n.server{display:flex;align-items:center;gap:10px;padding:12px 15px;border-radius:14px;border:1px solid var(--line);background:rgba(0,0,0,.25);font-size:14.5px;margin-bottom:18px}\n.server.ok{border-color:rgba(52,211,153,.45);color:#bbf7d0}.server.err{border-color:rgba(251,113,133,.5);color:#fecdd3}\n.tabs{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:16px}\n.tab{padding:14px;border-radius:16px;border:1px solid var(--line);background:rgba(255,255,255,.03);color:var(--muted);font-weight:750;cursor:pointer;font-size:15.5px;transition:.2s}\n.tab.active{background:linear-gradient(135deg,rgba(124,58,237,.35),rgba(34,211,238,.16));color:#fff;border-color:rgba(168,85,247,.65)}\nlabel{display:block;font-weight:700;margin:16px 0 7px;font-size:14.5px}\ninput[type=url],select{width:100%;padding:15px 16px;border-radius:14px;border:1px solid var(--line);background:#0b0b16;color:#fff;font-size:16px;outline:none;transition:.2s}\ninput[type=url]:focus,select:focus{border-color:var(--violet2);box-shadow:0 0 0 4px rgba(124,58,237,.22)}\n.drop{border:1.5px dashed #3d3d63;border-radius:18px;padding:26px;text-align:center;color:var(--muted);cursor:pointer;transition:.2s;background:rgba(255,255,255,.02)}\n.drop:hover,.drop.over{border-color:var(--cyan);color:#fff;background:rgba(34,211,238,.06)}\n.drop b{color:#fff;font-size:17px}.drop input{display:none}\n.thumb{display:none;gap:14px;align-items:center;margin-top:14px;padding:12px;border:1px solid var(--line);border-radius:16px;background:rgba(0,0,0,.25)}\n.thumb img{width:128px;aspect-ratio:16/9;object-fit:cover;border-radius:10px;background:#000}\n.thumb .meta{color:var(--muted);font-size:14px;line-height:1.45}.thumb b{color:#fff}\n.grid2{display:grid;grid-template-columns:1fr 1fr;gap:16px}\n.check{display:flex;gap:11px;align-items:flex-start;margin:18px 0;color:#dcdcec;line-height:1.45;font-size:14.5px;cursor:pointer}\n.check input{width:20px;height:20px;flex:none;accent-color:var(--violet);margin-top:1px}\n.cta{width:100%;padding:17px;border:0;border-radius:16px;background:linear-gradient(90deg,var(--violet),#9333ea 55%,#0891b2);color:#fff;font-size:18px;font-weight:850;cursor:pointer;box-shadow:0 14px 36px rgba(124,58,237,.38);transition:.2s}\n.cta:hover:not(:disabled){transform:translateY(-1px);box-shadow:0 18px 44px rgba(124,58,237,.5)}\n.cta:disabled{opacity:.55;cursor:wait}\n.progress{display:none;margin-top:22px;padding:18px;border:1px solid var(--line);border-radius:18px;background:rgba(0,0,0,.28)}\n.phases{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-bottom:16px}\n.phase{text-align:center;color:#77778f;font-size:12.5px;font-weight:700}\n.phase i{display:flex;align-items:center;justify-content:center;width:38px;height:38px;margin:0 auto 7px;border-radius:50%;border:1.5px solid var(--line);font-style:normal;background:#10101c;transition:.3s}\n.phase.active{color:#fff}.phase.active i{border-color:var(--violet2);box-shadow:0 0 0 5px rgba(124,58,237,.2);animation:pulse 1.4s infinite}\n.phase.done{color:#bbf7d0}.phase.done i{border-color:var(--green);background:rgba(52,211,153,.14)}\n.bar{height:12px;background:#20203a;border-radius:99px;overflow:hidden}\n.bar i{display:block;height:100%;width:0;border-radius:99px;background:linear-gradient(90deg,var(--violet),var(--cyan));transition:width .6s ease;position:relative}\n.status{margin-top:13px;line-height:1.55;color:#e5e5f2;white-space:pre-wrap;word-break:break-word;font-size:15px}\n.status.err{color:#fecdd3}.status.ok{color:#bbf7d0}\n.results-head{display:none;align-items:center;justify-content:space-between;gap:14px;flex-wrap:wrap;margin:38px 0 16px}\n.results-head h2{margin:0;font-size:30px;letter-spacing:-.7px}\n.actions{display:flex;gap:10px;flex-wrap:wrap;align-items:center}\n.actions select{width:auto;padding:11px 13px;font-size:14px}\n.btn{display:inline-block;padding:12px 17px;border-radius:13px;border:1px solid var(--line);background:var(--panel2);color:#fff;text-decoration:none;font-weight:750;cursor:pointer;font-size:14.5px}\n.btn.primary{background:linear-gradient(90deg,var(--violet),#0891b2);border:0}\n.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(258px,1fr));gap:18px}\n.clip{background:linear-gradient(180deg,var(--panel2),var(--panel));border:1px solid var(--line);border-radius:20px;padding:13px;animation:rise .5s ease both;transition:.25s}\n.clip:hover{transform:translateY(-3px);border-color:#3b3b66}\n.clip video{width:100%;aspect-ratio:9/16;background:#000;border-radius:14px;display:block}\n.skel{aspect-ratio:9/16;border-radius:14px;background:linear-gradient(110deg,#151528 40%,#23233f 50%,#151528 60%);background-size:200% 100%;animation:shimmer 1.4s infinite}\n@keyframes shimmer{to{background-position:-200% 0}}\n.score-row{display:flex;justify-content:space-between;align-items:center;margin:13px 0 5px}\n.score{font-weight:900;font-size:19px}.score span{color:var(--yellow)}\n.rank{font-size:12px;font-weight:800;letter-spacing:.08em;color:#0b0b12;background:linear-gradient(90deg,#facc15,#f59e0b);padding:4px 9px;border-radius:99px}\n.clip h3{margin:6px 0 7px;font-size:16.5px;line-height:1.35}\n.meta{color:var(--muted);font-size:13.5px;line-height:1.55}\n.tags{color:#a5f3fc;font-size:13px;margin-top:7px;line-height:1.5;word-break:break-word}\n.clip .row{display:grid;grid-template-columns:1fr auto;gap:9px;margin-top:13px}\n.dl{display:block;text-align:center;padding:12px;border-radius:12px;background:linear-gradient(90deg,var(--violet),#7e22ce);color:#fff;text-decoration:none;font-weight:800}\n.copy{padding:12px 14px;border-radius:12px;border:1px solid var(--line);background:transparent;color:#fff;font-weight:700;cursor:pointer}\nsection.block{padding:64px 0 8px}\nsection.block h2{text-align:center;font-size:clamp(28px,4vw,42px);letter-spacing:-1px;margin:0 0 12px}\nsection.block .lead{text-align:center;color:var(--muted);max-width:680px;margin:0 auto 32px;line-height:1.6}\n.cards{display:grid;grid-template-columns:repeat(3,1fr);gap:17px}\n.card{background:var(--panel);border:1px solid var(--line);border-radius:20px;padding:24px}\n.card .ico{font-size:30px;margin-bottom:13px}.card h3{margin:0 0 8px;font-size:18px}.card p{color:var(--muted);line-height:1.6;margin:0;font-size:14.5px}\n.stepnum{font-size:13px;font-weight:900;letter-spacing:.14em;color:var(--cyan)}\n.plans{display:grid;grid-template-columns:1fr 1fr;gap:18px;max-width:860px;margin:auto}\n.plan{background:var(--panel);border:1px solid var(--line);border-radius:24px;padding:28px;position:relative}\n.plan.pro{border-color:rgba(168,85,247,.7);background:linear-gradient(180deg,rgba(124,58,237,.16),var(--panel));box-shadow:0 24px 60px rgba(124,58,237,.22)}\n.plan .tag{position:absolute;top:-13px;right:22px;background:linear-gradient(90deg,var(--violet2),var(--cyan));color:#fff;font-size:12px;font-weight:900;letter-spacing:.08em;padding:6px 12px;border-radius:99px}\n.plan h3{margin:0;font-size:21px}.price{font-size:42px;font-weight:900;margin:14px 0 4px}.price small{font-size:15px;color:var(--muted);font-weight:600}\n.plan ul{list-style:none;padding:0;margin:20px 0;color:#dcdcec;line-height:2;font-size:14.5px}\n.plan ul li:before{content:"✓ ";color:var(--green);font-weight:900}\n.plan .note{color:var(--muted);font-size:13.5px;line-height:1.55}\n.faq{max-width:820px;margin:auto}\ndetails{border:1px solid var(--line);border-radius:16px;padding:17px 20px;margin-bottom:11px;background:var(--panel)}\nsummary{font-weight:750;cursor:pointer}details p{color:var(--muted);line-height:1.65;margin:11px 0 0;font-size:14.5px}\nfooter{margin-top:72px;border-top:1px solid var(--line);padding:30px 0 44px;color:var(--muted);font-size:13.5px;line-height:1.7}\n.foot{display:flex;justify-content:space-between;gap:20px;flex-wrap:wrap}\n@media(max-width:760px){.navlinks{display:none}.grid2,.cards,.plans{grid-template-columns:1fr}.studio{padding:19px}.hero{padding-top:34px}.phases{grid-template-columns:repeat(4,1fr)}.phase{font-size:11px}.thumb img{width:96px}}\n:focus-visible{outline:3px solid var(--cyan);outline-offset:2px}.cta,.btn,.dl,.copy,.tab{min-height:48px}.skip{position:absolute;left:-9999px}.skip:focus{left:12px;top:12px;z-index:9;background:#fff;color:#000;padding:10px 14px;border-radius:10px}\n@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important;scroll-behavior:auto!important}}\n</style>\n</head>\n<body>\n<a class="skip" href="#studio">Vai alla creazione clip</a>\n<div class="wrap">\n<nav>\n  <div class="logo">Clip<span>Forge</span><small>SHORTS AUTOMATICI</small></div>\n  <div class="navlinks"><a href="#studio">Crea clip</a><a href="#come">Come funziona</a><a href="#piani">Piani</a><a href="#faq">Domande</a></div>\n  <span class="badge"><span class="dot"></span> Server gratuito attivo</span>\n</nav>\n\n<header class="hero">\n  <span class="badge">⚡ Momenti forti · Facecam automatica · Karaoke parola per parola</span>\n  <h1>Da un video lungo a <em>Short pronti</em> da pubblicare.</h1>\n  <p>Incolla un link YouTube oppure carica un file. ClipForge analizza l\'audio, trova i momenti con più energia, inquadra lo streamer e brucia i sottotitoli karaoke: le clip compaiono una alla volta, appena pronte.</p>\n  <div class="pills"><span class="pill">Nessun limite di durata</span><span class="pill">Tutte le clip trovate</span><span class="pill">Verticale 9:16</span><span class="pill">Hook max 4 parole</span><span class="pill">Titoli suggeriti</span></div>\n</header>\n\n<main class="studio" id="studio">\n  <h2>Crea le tue clip</h2>\n  <p class="sub">Due modi per iniziare. Con il link hai anche i sottotitoli karaoke; con il file caricato il download non può essere bloccato da YouTube.</p>\n  <div id="server" class="server">⏳ Controllo server…</div>\n\n  <div class="tabs" role="tablist">\n    <button class="tab active" id="tab-link" type="button" role="tab" aria-selected="true">🔗 Link YouTube</button>\n    <button class="tab" id="tab-file" type="button" role="tab" aria-selected="false">📁 Carica file video</button>\n  </div>\n\n  <div id="pane-link">\n    <label for="url">Link YouTube</label>\n    <input id="url" type="url" inputmode="url" placeholder="https://www.youtube.com/watch?v=…" autocomplete="off">\n    <div class="thumb" id="thumb"><img id="thumbimg" alt="Anteprima video"><div class="meta"><b>Video riconosciuto</b><br><span id="thumbmeta"></span></div></div>\n  </div>\n\n  <div id="pane-file" style="display:none">\n    <label>File video</label>\n    <div class="drop" id="drop"><b>Trascina qui il video</b><br>oppure tocca per sceglierlo · MP4, WebM, MKV, MOV<br><span id="filename"></span><input id="file" type="file" accept="video/mp4,video/webm,video/x-matroska,video/quicktime,.mkv,.mov,.m4v"></div>\n    <p class="meta" style="margin-top:9px">Nota onesta: con il file caricato non ci sono sottotitoli karaoke, perché mancano i sottotitoli YouTube.</p>\n  </div>\n\n  <div class="grid2">\n    <div><label for="layout">Layout clip</label><select id="layout">\n      <option value="split" selected>Streamer sopra (facecam automatica) / gameplay sotto</option>\n      <option value="blur">Video intero con sfondo sfocato</option>\n      <option value="crop">Riempimento verticale</option></select></div>\n    <div><label for="sublang">Lingua sottotitoli karaoke</label><select id="sublang">\n      <option value="it" selected>Italiano (tradotti dall\'inglese)</option>\n      <option value="en">Inglese (originali)</option>\n      <option value="auto">Automatico (originale se disponibile)</option></select></div>\n  </div>\n\n  <label class="check"><input id="rights" type="checkbox"><span>Confermo che il video è mio oppure ho il permesso di usarlo. Clip di streamer altrui possono avere problemi di copyright e monetizzazione.</span></label>\n  <button class="cta" id="go" type="button">✨ Crea le clip</button>\n\n  <div class="progress" id="progress">\n    <div class="phases">\n      <div class="phase" data-phase="download"><i>⬇</i>Download</div>\n      <div class="phase" data-phase="analyze"><i>🎧</i>Analisi</div>\n      <div class="phase" data-phase="facecam"><i>🎥</i>Facecam</div>\n      <div class="phase" data-phase="render"><i>🎬</i>Rendering</div>\n    </div>\n    <div class="bar" role="progressbar" aria-label="Avanzamento lavoro" aria-valuemin="0" aria-valuemax="100" aria-valuenow="0" id="barwrap"><i id="bar"></i></div>\n    <div class="status" id="status" role="status" aria-live="polite"></div>\n  </div>\n</main>\n\n<div class="results-head" id="results-head">\n  <h2 id="rt">Le tue clip</h2>\n  <div class="actions">\n    <select id="sort" aria-label="Ordina clip"><option value="score">Ordina: punteggio</option><option value="time">Ordina: momento nel video</option></select>\n    <a class="btn primary" id="zip" href="#" download style="display:none">⬇ Scarica tutte (ZIP)</a>\n  </div>\n</div>\n<div id="results" class="grid"></div>\n\n<section class="block" id="come">\n  <h2>Come funziona</h2>\n  <p class="lead">Nessuna installazione, nessuna configurazione: il lavoro pesante lo fa il server.</p>\n  <div class="cards">\n    <div class="card"><div class="stepnum">PASSO 1</div><div class="ico">🔗</div><h3>Incolla o carica</h3><p>Link YouTube per avere anche il karaoke, oppure file video se YouTube blocca il download dal server.</p></div>\n    <div class="card"><div class="stepnum">PASSO 2</div><div class="ico">🧠</div><h3>Trova i momenti forti</h3><p>Picchi di reazione, salti di energia, contrasto con il contesto e densità del parlato: ogni clip ha uno score e il motivo della scelta.</p></div>\n    <div class="card"><div class="stepnum">PASSO 3</div><div class="ico">📱</div><h3>Scarica gli Short</h3><p>Clip verticali 720×1280 con streamer inquadrato automaticamente, sottotitoli fissi in basso e titoli hook pronti da copiare.</p></div>\n  </div>\n</section>\n\n<section class="block">\n  <h2>Perché ClipForge</h2>\n  <p class="lead">Pensato per chi clippa streaming e vuole pubblicare in fretta, senza montare a mano.</p>\n  <div class="cards">\n    <div class="card"><div class="ico">🎥</div><h3>Facecam tracker</h3><p>Ogni streamer mette la facecam dove vuole: ClipForge la cerca da solo nel video e mette la reazione vera nella parte superiore.</p></div>\n    <div class="card"><div class="ico">🎤</div><h3>Karaoke che trattiene</h3><p>Massimo 4 parole per blocco, posizione fissa, parola pronunciata evidenziata: cambio rapido per più hook fin dal primo secondo.</p></div>\n    <div class="card"><div class="ico">⚡</div><h3>Clip progressive</h3><p>Non aspetti la fine di tutto: la prima clip compare appena è pronta e la puoi già guardare e scaricare.</p></div>\n  </div>\n</section>\n\n<section class="block" id="piani">\n  <h2>Piani</h2>\n  <p class="lead">Oggi ClipForge è gratuito in fase di prova. Il Premium arriverà con il lancio commerciale: niente pagamenti finti, qui vedi solo cosa conterrà.</p>\n  <div class="plans">\n    <div class="plan"><h3>Free</h3><div class="price">€0</div><p class="note">Per provare e clippare i tuoi video.</p>\n      <ul><li>Link YouTube e upload file</li><li>Tutte le clip dei momenti forti</li><li>Facecam automatica e karaoke</li><li>Server gratuito (può essere lento)</li></ul>\n      <a class="btn" href="#studio">Inizia gratis</a></div>\n    <div class="plan pro"><span class="tag">IN ARRIVO</span><h3>Premium</h3><div class="price">Presto</div><p class="note">Per chi pubblica ogni giorno e vuole velocità vera.</p>\n      <ul><li>Server veloce, niente attese lunghe</li><li>Download affidabile senza blocchi</li><li>Priorità in coda</li><li>Pubblicazione e programmazione (roadmap)</li></ul>\n      <p class="note">Il Premium non è ancora acquistabile: verrà attivato con pagamenti veri e un maggiorenne responsabile.</p></div>\n  </div>\n</section>\n\n<section class="block" id="faq">\n  <h2>Domande frequenti</h2>\n  <p class="lead">Le risposte oneste, senza promesse impossibili.</p>\n  <div class="faq">\n    <details><summary>Funziona con qualsiasi video?</summary><p>Con i video pubblici normali sì, quando YouTube non blocca l\'indirizzo del server. Video privati, con restrizioni di età/regione, rimossi o live in corso possono essere impossibili da scaricare per chiunque: in quel caso carica il file video, che funziona sempre.</p></details>\n    <details><summary>Quanto ci mette?</summary><p>Dipende da durata e numero di clip. Sul server gratuito un video lungo può richiedere molto tempo, ma le clip compaiono una alla volta appena pronte: scaricale subito, perché sul server gratuito restano circa 24 ore.</p></details>\n    <details><summary>Posso pubblicare clip di altri streamer?</summary><p>Solo con permesso o con una trasformazione reale del contenuto. Altrimenti rischi reclami copyright, contenuti riutilizzati e niente monetizzazione.</p></details>\n    <details><summary>Se chiudo la pagina perdo il lavoro?</summary><p>No: riaprendo ClipForge sullo stesso dispositivo, il lavoro in corso viene recuperato automaticamente finché il server non si riavvia.</p></details>\n  </div>\n</section>\n\n<footer><div class="foot">\n  <div><b style="color:#fff">ClipForge</b> — clip automatiche da streaming.<br>Usa solo video tuoi o con permesso del proprietario.</div>\n  <div>Server gratuito di prova · Clip disponibili circa 24 ore<br>Premium, live e pubblicazione automatica: roadmap, non ancora attivi.</div>\n</div></footer>\n</div>\n\n<script>\nconst $=i=>document.getElementById(i);\nconst fmt=s=>{s=Math.max(0,Math.round(s||0));const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return (h?h+":":"")+String(m).padStart(2,"0")+":"+String(x).padStart(2,"0")};\nconst esc=s=>String(s??"").replace(/[&<>"\']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",\'"\':"&quot;","\'":"&#39;"}[c]));\nlet mode="link",timer=null,started=0,currentJob=null,allClips=[],pollFails=0,lastClipSig="";\nfunction setMode(m){mode=m;$("tab-link").classList.toggle("active",m==="link");$("tab-file").classList.toggle("active",m==="file");$("tab-link").setAttribute("aria-selected",m==="link");$("tab-file").setAttribute("aria-selected",m==="file");$("pane-link").style.display=m==="link"?"block":"none";$("pane-file").style.display=m==="file"?"block":"none"}\n$("tab-link").onclick=()=>setMode("link");$("tab-file").onclick=()=>setMode("file");\nconst drop=$("drop"),fileInput=$("file");\ndrop.onclick=()=>fileInput.click();\n["dragover","dragenter"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.add("over")}));\n["dragleave","drop"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.remove("over")}));\ndrop.addEventListener("drop",ev=>{const f=ev.dataTransfer.files[0];if(f){fileInput.files=ev.dataTransfer.files;showFile()}});\nfileInput.onchange=showFile;\nfunction showFile(){const f=fileInput.files[0];$("filename").textContent=f?("✓ "+f.name+" ("+Math.round(f.size/1048576)+" MB)"):""}\nfunction videoId(url){const m=String(url).match(/(?:youtube\\.com\\/(?:watch\\?v=|shorts\\/|live\\/|embed\\/)|youtu\\.be\\/)([A-Za-z0-9_-]{11})/);return m?m[1]:null}\n$("url").addEventListener("input",()=>{const id=videoId($("url").value);if(id){$("thumb").style.display="flex";$("thumbimg").src="https://i.ytimg.com/vi/"+id+"/hqdefault.jpg";$("thumbmeta").textContent="ID video: "+id+" · layout e lingua si scelgono qui sotto."}else $("thumb").style.display="none"});\nasync function check(){try{const r=await fetch("/health",{cache:"no-store"}),d=await r.json();if(!r.ok||!d.ok)throw Error("HTTP "+r.status);\n$("server").className="server ok";$("server").textContent="✅ Server collegato e pronto · versione "+(d.version||"")+" · nessun limite di durata"}\ncatch(e){$("server").className="server err";$("server").textContent="❌ Server non raggiungibile. Se si sta svegliando dal piano gratuito può servire circa un minuto: ricarica la pagina."}}\ncheck();\nfunction phaseFor(j){const m=(j.message||"").toLowerCase();\nif(j.status==="done")return 4;if(j.status==="rendering")return 3;\nif(m.includes("facecam"))return 2;if(j.status==="analyzing")return 1;return 0}\nfunction paintPhases(j){const p=phaseFor(j);document.querySelectorAll(".phase").forEach((el,i)=>{el.classList.toggle("done",i<p);el.classList.toggle("active",i===p&&j.status!=="done")})}\nfunction st(t,c){$("progress").style.display="block";const e=$("status");e.className="status "+(c||"");e.textContent=t}\nfunction prog(p){$("progress").style.display="block";const v=Math.max(0,Math.min(100,p||0));$("bar").style.width=v+"%";$("barwrap").setAttribute("aria-valuenow",Math.round(v))}\nfunction skeletons(n){$("results-head").style.display="flex";$("rt").textContent="Sto creando le tue clip…";\n$("results").innerHTML=Array.from({length:n||3},()=>\'<div class="clip"><div class="skel"></div><div class="meta" style="margin-top:12px">Rendering in corso…</div></div>\').join("")}\nfunction clipCard(c,i){const rs=Array.isArray(c.reasons)?c.reasons.join(" · "):"";\nconst title=c.title||("Momento forte #"+(i+1));\nreturn \'<article class="clip"><video controls preload="none" playsinline \'+(c.poster_url?\'poster="\'+esc(c.poster_url)+\'" \':\'\')+\'src="\'+esc(c.download_url)+\'?inline=1"></video>\'\n+\'<div class="score-row"><div class="score">Punteggio <span>\'+esc(c.score)+\'</span></div>\'+(i===0?\'<span class="rank">TOP CLIP</span>\':"")+\'</div>\'\n+\'<h3>\'+esc(title)+\'</h3>\'\n+\'<div class="meta">Momento forte a \'+fmt(c.peak_time)+\' · clip \'+fmt(c.start)+\'–\'+fmt(c.end)+\' · \'+Math.round(c.duration||0)+\'s\'\n+(c.subtitles_burned?\'<br>🎤 Sottotitoli karaoke inclusi\'+(c.subtitles_lang?" ("+esc(String(c.subtitles_lang).toUpperCase())+")":"")+(c.subtitles_fallback?" — lingua di riserva":""):"")\n+(c.facecam_detected?\'<br>🎥 Facecam trovata automaticamente\':(c.layout_used==="blur"&&c.facecam_detected===false?\'<br>Facecam non trovata: layout sfocato\':""))\n+(rs?\'<br>\'+esc(rs):"")+\'</div>\'\n+(c.hashtags?\'<div class="tags">\'+esc(c.hashtags)+\'</div>\':"")\n+\'<div class="row"><a class="dl" href="\'+esc(c.download_url)+\'" download>Scarica MP4</a>\'\n+\'<button class="copy" type="button" data-copy="\'+esc(title+(c.hashtags?" "+c.hashtags:""))+\'">Copia titolo</button></div></article>\'}\nfunction renderClips(){const sorted=[...allClips].sort((a,b)=>$("sort").value==="time"?(a.peak_time-b.peak_time):(b.score-a.score));\n$("results").innerHTML=sorted.map(clipCard).join("");\ndocument.querySelectorAll("[data-copy]").forEach(b=>b.onclick=async()=>{try{await navigator.clipboard.writeText(b.dataset.copy);b.textContent="Copiato ✓"}catch(e){b.textContent="Copia non riuscita"}setTimeout(()=>b.textContent="Copia titolo",1800)})}\n$("sort").onchange=renderClips;\nfunction show(j,partial){allClips=j.clips||[];$("results-head").style.display="flex";\n$("rt").textContent=partial?allClips.length+" clip già pronte (altre in arrivo…)":allClips.length+" clip trovate";\n$("zip").href="/api/jobs/"+j.id+"/download.zip";$("zip").style.display=allClips.length?"inline-block":"none";\nconst sig=allClips.map(c=>c.filename||c.download_url).join("|");if(sig!==lastClipSig){lastClipSig=sig;renderClips()}}\nfunction finishBtn(){$("go").disabled=false;$("go").textContent="✨ Crea le clip"}\nasync function poll(id){try{const r=await fetch("/api/jobs/"+id,{cache:"no-store"}),d=await r.json();\nif(r.status===404){clearInterval(timer);finishBtn();localStorage.removeItem("clipforge_job");\nst("⚠️ Il server gratuito si è riavviato e questo lavoro è andato perso. Rimetti il video: le clip già scaricate restano sul tuo dispositivo.","err");return}\nif(!r.ok||!d.ok)throw Error(d.error||("HTTP "+r.status));\npollFails=0;const j=d.job,el=Math.round((Date.now()-started)/1000);prog(j.progress);paintPhases(j);\nif(j.clips&&j.clips.length)show(j,j.status!=="done");\nif(j.status==="done"){clearInterval(timer);finishBtn();prog(100);\nst("✅ Fatto: "+j.clips.length+" clip pronte"+(j.locked_clips?" · 🔒 altre "+j.locked_clips+" clip trovate oltre il limite del piano: Creator le sblocca tutte":"")+". Scaricale ora: sul server gratuito restano circa 24 ore.","ok");\n$("results-head").scrollIntoView({behavior:"smooth"});return}\nif(j.status==="error"){clearInterval(timer);finishBtn();localStorage.removeItem("clipforge_job");st("❌ "+(j.error||j.message),"err");return}\nst("⏳ "+j.message+" · "+j.progress+"% · tempo trascorso "+fmt(el)+"\\nPuoi lasciare la pagina aperta: le clip pronte compaiono qui sotto e puoi scaricarle subito.")}\ncatch(e){pollFails++;st("⚠️ Connessione momentaneamente persa. Riprovo automaticamente… ("+pollFails+")")}}\nfunction startPolling(id,createdAt){currentJob=id;started=createdAt||Date.now();\nlocalStorage.setItem("clipforge_job",JSON.stringify({id:id,started:started}));\nclearInterval(timer);timer=setInterval(()=>poll(id),3000);poll(id)}\n$("go").onclick=async()=>{const url=$("url").value.trim();const file=fileInput.files[0];\nif(mode==="link"&&!videoId(url))return st("Incolla un link YouTube valido, oppure passa alla scheda Carica file.","err");\nif(mode==="file"&&!file)return st("Scegli o trascina un file video.","err");\nif(!$("rights").checked)return st("Conferma che il video è tuo o che hai il permesso di usarlo.","err");\n$("go").disabled=true;$("go").textContent="Lavoro in corso…";allClips=[];lastClipSig="";skeletons(3);prog(2);paintPhases({status:"downloading",message:""});\ntry{let d;\nif(mode==="file"){st("Carico il file sul server… 0%");d=await new Promise((res,rej)=>{const x=new XMLHttpRequest();\nx.open("POST","/api/jobs/upload?layout="+encodeURIComponent($("layout").value)+"&sublang="+encodeURIComponent($("sublang").value)+"&rights=1&filename="+encodeURIComponent(file.name));\nx.upload.onprogress=e=>{if(e.lengthComputable){const p=Math.round(100*e.loaded/e.total);prog(Math.max(2,p/3));st("Carico il file sul server… "+p+"%")}};\nx.onload=()=>{try{const j=JSON.parse(x.responseText);if(x.status>=200&&x.status<300&&j.ok)res(j);else rej(Error(j.error||("HTTP "+x.status)))}catch(e){rej(Error("HTTP "+x.status))}};\nx.onerror=()=>rej(Error("Connessione persa durante il caricamento del file."));x.send(file)})}\nelse{st("Invio il link al server…");const r=await fetch("/api/jobs",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({url:url,rights_confirmed:true,layout:$("layout").value,sub_lang:$("sublang").value})});\nd=await r.json();if(!r.ok||!d.ok)throw Error(d.error||("HTTP "+r.status))}\nst("⏳ Lavoro avviato. Scarico e analizzo il video…");startPolling(d.job.id)}\ncatch(e){finishBtn();$("results").innerHTML="";$("results-head").style.display="none";st("❌ "+e.message,"err")}};\n// Recupero lavoro dopo chiusura/ricarica pagina (stesso dispositivo).\ntry{const saved=JSON.parse(localStorage.getItem("clipforge_job")||"null");\nif(saved&&saved.id&&Date.now()-saved.started<24*3600*1000){$("go").disabled=true;$("go").textContent="Lavoro in corso…";skeletons(3);st("↩️ Ho ritrovato il tuo lavoro: controllo a che punto è…");startPolling(saved.id,saved.started)}\nelse localStorage.removeItem("clipforge_job")}catch(e){}\n</script>\n</body>\n</html>\n'

# --- V12: sezione Calendario iniettata nella pagina (stessa origine) -------
_CAL_CSS = """
.cal{display:none;margin-top:34px;background:linear-gradient(180deg,rgba(255,255,255,.055),rgba(255,255,255,.02));border:1px solid var(--line);border-radius:28px;padding:26px;box-shadow:0 30px 80px rgba(0,0,0,.45)}
.cal h2{margin:0 0 4px;font-size:28px;letter-spacing:-.6px}.cal .sub{color:var(--muted);line-height:1.55;margin:0 0 18px}
.cal-controls{display:grid;grid-template-columns:repeat(4,1fr);gap:12px;margin-bottom:14px}
.cal-controls label{margin:0 0 6px}
.cal input[type=text],.cal input[type=date],.cal input[type=time]{width:100%;padding:12px 13px;border-radius:12px;border:1px solid var(--line);background:#0b0b16;color:#fff;font-size:15px;outline:none;color-scheme:dark}
.cal input:focus{border-color:var(--violet2);box-shadow:0 0 0 4px rgba(124,58,237,.22)}
.cal-actions{display:flex;gap:10px;flex-wrap:wrap;margin:14px 0 6px}
.cal-msg{color:var(--muted);font-size:14px;min-height:20px;margin:8px 0}
.cal-row{display:grid;grid-template-columns:64px 1fr;gap:14px;border:1px solid var(--line);border-radius:18px;padding:14px;margin-top:12px;background:rgba(0,0,0,.25)}
.cal-row.done{opacity:.62;border-color:rgba(52,211,153,.5)}
.cal-row img{width:64px;aspect-ratio:9/16;object-fit:cover;border-radius:10px;background:#000}
.cal-fields{display:grid;grid-template-columns:2fr 1fr;gap:10px}
.cal-fields .wide{grid-column:1/-1}
.cal-when{display:grid;grid-template-columns:1fr 1fr auto;gap:10px;align-items:end}
.cal-row .meta{margin-top:8px}
.cal-check{display:flex;gap:8px;align-items:center;font-weight:700;cursor:pointer;min-height:48px}
.cal-check input{width:20px;height:20px;accent-color:var(--green)}
.cal-links{display:flex;gap:9px;flex-wrap:wrap;margin-top:10px}
.checklist{margin-top:22px;border:1px solid var(--line);border-radius:18px;padding:18px;background:rgba(0,0,0,.25)}
.checklist h3{margin:0 0 10px}.checklist label{display:flex;gap:10px;align-items:flex-start;font-weight:500;color:#dcdcec;line-height:1.5;margin:9px 0;cursor:pointer}
.checklist input{width:20px;height:20px;flex:none;accent-color:var(--violet);margin-top:1px}
@media(max-width:760px){.cal{padding:19px}.cal-controls{grid-template-columns:1fr 1fr}.cal-fields,.cal-when{grid-template-columns:1fr}.cal-row{grid-template-columns:48px 1fr}.cal-row img{width:48px}}
"""

_CAL_HTML = """
<section class="cal" id="calendario" aria-labelledby="cal-title">
  <h2 id="cal-title">📅 Calendario pubblicazioni</h2>
  <p class="sub">ClipForge mette le clip migliori per prime e le distribuisce nei prossimi giorni, la sera (ora italiana). Puoi cambiare data, ora, titolo e hashtag: il piano si salva da solo su questo dispositivo e sul server.</p>
  <div class="cal-controls">
    <div><label for="cal-perday">Clip al giorno</label>
      <select id="cal-perday"><option value="1">1 al giorno</option><option value="2" selected>2 al giorno</option><option value="3">3 al giorno</option></select></div>
    <div><label for="cal-start">Si parte da</label><input type="date" id="cal-start"></div>
    <div><label for="cal-time1">Primo orario</label><input type="time" id="cal-time1" value="18:30"></div>
    <div><label for="cal-time2">Secondo orario</label><input type="time" id="cal-time2" value="21:00"></div>
  </div>
  <div class="cal-actions">
    <button class="btn primary" id="cal-auto" type="button">✨ Ricalcola automatico (migliori prime)</button>
    <button class="btn" id="cal-ics" type="button">⬇ Calendario .ics (promemoria)</button>
    <button class="btn" id="cal-csv" type="button">⬇ Piano CSV</button>
    <a class="btn" href="https://studio.youtube.com/" target="_blank" rel="noopener">▶ Apri YouTube Studio</a>
  </div>
  <div class="cal-msg" id="cal-msg" role="status" aria-live="polite"></div>
  <div id="cal-list"></div>
  <div class="checklist">
    <h3>✅ Checklist pubblicazione (onesta)</h3>
    <p class="meta">La pubblicazione automatica non è ancora attiva: richiede l'accesso ufficiale Google (OAuth) e l'approvazione del canale. Per ora ClipForge prepara tutto e tu carichi in un minuto da YouTube Studio, dove puoi anche programmare data e ora.</p>
    <label><input type="checkbox" data-check="dl"> Scarica la clip MP4 (o tutte in ZIP) prima che scada dal server gratuito</label>
    <label><input type="checkbox" data-check="copy"> Copia titolo + hashtag dal piano qui sopra</label>
    <label><input type="checkbox" data-check="studio"> Apri YouTube Studio → Crea → Carica video e scegli la clip</label>
    <label><input type="checkbox" data-check="paste"> Incolla titolo e hashtag, controlla anteprima e sottotitoli</label>
    <label><input type="checkbox" data-check="sched"> In Studio scegli “Programma” con la data e l'ora del piano</label>
    <label><input type="checkbox" data-check="mark"> Torna qui e segna la clip come pubblicata</label>
  </div>
</section>
"""

_CAL_JS = r"""
// --- V12 calendario pubblicazioni ---
let calPlan=[],calJob=null,calSig="",calSaveTimer=null;
const calKey=()=>"clipforge_plan_"+(calJob||"");
function calTomorrow(){const d=new Date(Date.now()+864e5);
try{return new Intl.DateTimeFormat("en-CA",{timeZone:"Europe/Rome"}).format(d)}catch(e){return d.toISOString().slice(0,10)}}
function calAddDays(iso,n){const d=new Date(iso+"T12:00:00Z");d.setUTCDate(d.getUTCDate()+n);return d.toISOString().slice(0,10)}
function calSlots(){const per=parseInt($("cal-perday").value||"2",10);
const t=[$("cal-time1").value||"18:30",$("cal-time2").value||"21:00","13:00"].filter(x=>/^\d{2}:\d{2}$/.test(x));
const slots=t.slice(0,per);while(slots.length<per)slots.push(slots[slots.length-1]||"18:30");return slots.sort()}
function calAuto(saved){const per=Math.max(1,parseInt($("cal-perday").value||"2",10)),slots=calSlots();
const start=$("cal-start").value||calTomorrow();
const old={};(saved||calPlan||[]).forEach(e=>old[e.filename]=e);
const sorted=[...allClips].sort((a,b)=>((b.score_raw??b.score)||0)-((a.score_raw??a.score)||0)||(a.peak_time||0)-(b.peak_time||0));
calPlan=sorted.map((c,i)=>{const e=old[c.filename]||{};return{filename:c.filename,
date:calAddDays(start,Math.floor(i/per)),time:slots[i%per],
title:e.title||c.title||("Momento forte #"+(i+1)),hashtags:e.hashtags??(c.hashtags||""),
score:c.score||0,published:!!e.published,poster_url:c.poster_url||null,download_url:c.download_url}});
calRender();calSave(true)}
function calMerge(saved){const by={};(saved||[]).forEach(e=>by[e.filename]=e);
const missing=allClips.filter(c=>!by[c.filename]);
// V15: le clip arrivano una alla volta. Un piano salvato parziale non
// deve assegnare a tutte le nuove la stessa data: ricalcola le date
// secondo clip/giorno, conservando titoli/pubblicata gia' modificati.
if(!saved||!saved.length||missing.length){calAuto(saved||[]);return}
calPlan=allClips.map(c=>{const e=by[c.filename]||{};
return{filename:c.filename,date:e.date||calTomorrow(),time:e.time||"18:30",
title:e.title||c.title||"",hashtags:e.hashtags??(c.hashtags||""),score:c.score||0,
published:!!e.published,poster_url:c.poster_url||null,download_url:c.download_url}})
.sort((a,b)=>(a.date+a.time).localeCompare(b.date+b.time)||b.score-a.score);
calRender()}
function calRender(){$("calendario").style.display=calPlan.length?"block":"none";
$("cal-list").innerHTML=calPlan.map((e,i)=>
'<article class="cal-row'+(e.published?" done":"")+'">'
+(e.poster_url?'<img alt="" src="'+esc(e.poster_url)+'">':'<img alt="">')
+'<div><div class="cal-fields">'
+'<div class="wide"><label for="ct'+i+'">Titolo · punteggio '+esc(e.score)+'/100</label>'
+'<input type="text" id="ct'+i+'" maxlength="120" data-f="title" data-i="'+i+'" value="'+esc(e.title)+'"></div>'
+'<div class="wide"><label for="ch'+i+'">Hashtag</label>'
+'<input type="text" id="ch'+i+'" maxlength="300" data-f="hashtags" data-i="'+i+'" value="'+esc(e.hashtags)+'"></div>'
+'</div><div class="cal-when">'
+'<div><label for="cd'+i+'">Data</label><input type="date" id="cd'+i+'" data-f="date" data-i="'+i+'" value="'+esc(e.date)+'"></div>'
+'<div><label for="co'+i+'">Ora (Italia)</label><input type="time" id="co'+i+'" data-f="time" data-i="'+i+'" value="'+esc(e.time)+'"></div>'
+'<label class="cal-check"><input type="checkbox" data-f="published" data-i="'+i+'"'+(e.published?" checked":"")+'> Pubblicata</label>'
+'</div><div class="cal-links">'
+'<button class="copy" type="button" data-calcopy="'+i+'">Copia titolo + hashtag</button>'
+'<a class="btn" href="'+esc(e.download_url)+'" download>Scarica MP4</a>'
+'<a class="btn" href="https://studio.youtube.com/" target="_blank" rel="noopener">YouTube Studio</a>'
+'</div></div></article>').join("");
document.querySelectorAll("#cal-list [data-f]").forEach(el=>el.addEventListener("change",()=>{
const e=calPlan[+el.dataset.i];if(!e)return;
e[el.dataset.f]=el.type==="checkbox"?el.checked:el.value;calSave();calRender()}));
document.querySelectorAll("[data-calcopy]").forEach(b=>b.onclick=async()=>{
const e=calPlan[+b.dataset.calcopy];
try{await navigator.clipboard.writeText((e.title+" "+e.hashtags).trim());b.textContent="Copiato ✓"}
catch(err){b.textContent="Copia non riuscita"}
setTimeout(()=>b.textContent="Copia titolo + hashtag",1800)})}
async function calSave(now){if(!calJob)return;
try{localStorage.setItem(calKey(),JSON.stringify(calPlan))}catch(e){}
clearTimeout(calSaveTimer);
const send=async()=>{try{const r=await fetch("/api/jobs/"+calJob+"/schedule",
{method:"POST",headers:{"Content-Type":"application/json"},
body:JSON.stringify({schedule:calPlan})});
$("cal-msg").textContent=r.ok?"✓ Piano salvato. Scarica le clip: sul server gratuito restano circa 24 ore."
:"Piano salvato su questo dispositivo (server non raggiungibile)."}
catch(e){$("cal-msg").textContent="Piano salvato su questo dispositivo."}};
if(now)send();else calSaveTimer=setTimeout(send,700)}
async function calInit(){if(!currentJob||!allClips.length)return;
const sig=currentJob+"|"+allClips.map(c=>c.filename).join("|");
if(sig===calSig)return;calSig=sig;calJob=currentJob;
if(!$("cal-start").value)$("cal-start").value=calTomorrow();
let saved=null;
try{saved=JSON.parse(localStorage.getItem(calKey())||"null")}catch(e){}
if(!saved){try{const r=await fetch("/api/jobs/"+calJob+"/schedule",{cache:"no-store"});
const d=await r.json();if(r.ok&&d.ok)saved=d.schedule}catch(e){}}
calMerge(saved)}
$("cal-auto").onclick=()=>calAuto();
["cal-perday","cal-start","cal-time1","cal-time2"].forEach(id=>$(id).addEventListener("change",()=>{if(calPlan.length)calAuto()}));
async function calExport(ext){await calSave(true);
window.location.href="/api/jobs/"+calJob+"/schedule."+ext}
$("cal-ics").onclick=()=>calExport("ics");
$("cal-csv").onclick=()=>calExport("csv");
document.querySelectorAll("[data-check]").forEach(c=>{
try{c.checked=localStorage.getItem("clipforge_check_"+c.dataset.check)==="1"}catch(e){}
c.onchange=()=>{try{localStorage.setItem("clipforge_check_"+c.dataset.check,c.checked?"1":"0")}catch(e){}}});
setInterval(calInit,1000);
"""

INDEX_HTML = (
    INDEX_HTML
    .replace("</style>", _CAL_CSS + "</style>", 1)
    .replace('<a href="#come">Come funziona</a>',
             '<a href="#calendario">Calendario</a><a href="#come">Come funziona</a>', 1)
    .replace('<span class="pill">Titoli suggeriti</span>',
             '<span class="pill">Titoli suggeriti</span><span class="pill">Calendario pubblicazioni</span>', 1)
    .replace('<div id="results" class="grid"></div>',
             '<div id="results" class="grid"></div>' + _CAL_HTML, 1)
    .replace("<li>Pubblicazione e programmazione (roadmap)</li>",
             "<li>Pubblicazione automatica YouTube (roadmap OAuth)</li>", 1)
    .replace("Premium, live e pubblicazione automatica: roadmap, non ancora attivi.",
             "Calendario pubblicazioni attivo · Premium, live e pubblicazione automatica: roadmap.", 1)
    .replace("</script>", _CAL_JS + "</script>", 1)
)


# --- V13 premium: crediti, piani, marketing etico (same-origin) ----------
_V14_CSS = """
.credits{display:flex;gap:12px;flex-wrap:wrap;align-items:center;justify-content:space-between;border:1px solid var(--line);border-radius:16px;padding:13px 15px;background:rgba(124,58,237,.10);margin-bottom:16px;font-size:14.5px}
.credits b{font-size:17px}.credits .bar2{flex:1;min-width:140px;height:10px;background:#20203a;border-radius:99px;overflow:hidden}
.credits .bar2 i{display:block;height:100%;background:linear-gradient(90deg,var(--violet),var(--cyan))}
.credits.low{border-color:rgba(250,204,21,.6);background:rgba(250,204,21,.08)}
.estimate{color:var(--muted);font-size:14px;margin-top:10px;line-height:1.55}
.plans3{display:grid;grid-template-columns:repeat(3,1fr);gap:18px;max-width:1080px;margin:auto}
.compare{max-width:860px;margin:28px auto 0;overflow-x:auto}
.compare table{width:100%;border-collapse:collapse;font-size:14.5px}
.compare th,.compare td{padding:11px 13px;border-bottom:1px solid var(--line);text-align:left}
.compare th{color:#fff}.compare td{color:#dcdcec}
.wait{display:flex;gap:10px;flex-wrap:wrap;justify-content:center;margin-top:18px}
.wait input{flex:1;min-width:230px;max-width:380px;padding:14px 15px;border-radius:13px;border:1px solid var(--line);background:#0b0b16;color:#fff;font-size:15px}
.ownerbox{margin-top:16px;color:var(--muted);font-size:13.5px}
.ownerbox input{padding:10px 12px;border-radius:10px;border:1px solid var(--line);background:#0b0b16;color:#fff;margin-right:8px}
.modal{display:none;position:fixed;inset:0;background:rgba(0,0,0,.72);z-index:50;align-items:center;justify-content:center;padding:18px}
.modal.open{display:flex}.modal .box{max-width:520px;background:var(--panel);border:1px solid rgba(168,85,247,.65);border-radius:24px;padding:28px;box-shadow:0 30px 80px rgba(0,0,0,.6)}
.modal h3{margin:0 0 10px;font-size:25px}.modal p{color:var(--muted);line-height:1.65}
@media(max-width:900px){.plans3{grid-template-columns:1fr}}
"""

_V14_HTML = """
<div class="modal" id="upsell" role="dialog" aria-modal="true" aria-labelledby="upsell-title">
 <div class="box"><h3 id="upsell-title">🚀 Continua senza fermarti</h3>
 <p id="upsell-text"></p>
 <p><b>Creator €9/mese</b>: 300 crediti/mese, fino a 30 clip per video e 60 clip al mese, ZIP, calendario completo, titoli avanzati e priorità.<br>
 <b>Pro €19/mese</b>: 900 crediti/mese, fino a 100 clip per video e 200 al mese, storico 30 giorni.</p>
 <p class="meta">Pagamenti non ancora attivi: nessun addebito finto. Entra in lista d'attesa qui sotto, nella sezione Piani.</p>
 <div class="cal-actions"><a class="btn primary" href="#piani" id="upsell-go">Vedi i piani</a>
 <button class="btn" type="button" id="upsell-close">Chiudi</button></div></div>
</div>
"""

_V14_JS = r"""
// --- V14 crediti / piani / owner ---
(function(){
let cid=localStorage.getItem("clipforge_id");
if(!cid){cid=(crypto.randomUUID?crypto.randomUUID():"id-"+Date.now()+"-"+Math.random().toString(16).slice(2));localStorage.setItem("clipforge_id",cid)}
document.cookie="cf_id="+encodeURIComponent(cid)+"; path=/; max-age=31536000; SameSite=Lax";
const ownerKey=()=>localStorage.getItem("clipforge_owner")||"";
const origFetch=window.fetch.bind(window);
window.fetch=async function(u,o){o=o||{};const url=String(u);
if(url.startsWith("/api/")){o.headers=Object.assign({},o.headers||{},{"X-ClipForge-Id":cid});
const k=ownerKey();if(k)o.headers["X-Owner-Key"]=k}
const r=await origFetch(u,o);
if(r.status===402){try{const d=await r.clone().json();showUpsell(d.error)}catch(e){}}
return r};
const origOpen=XMLHttpRequest.prototype.open,origSend=XMLHttpRequest.prototype.send;
XMLHttpRequest.prototype.open=function(m,u){this._cfUrl=String(u);return origOpen.apply(this,arguments)};
XMLHttpRequest.prototype.send=function(b){if((this._cfUrl||"").startsWith("/api/")){
try{this.setRequestHeader("X-ClipForge-Id",cid);const k=ownerKey();if(k)this.setRequestHeader("X-Owner-Key",k)}catch(e){}}
return origSend.call(this,b)};
function showUpsell(msg){const t=$("upsell-text"),m=$("upsell");if(!t||!m)return;
t.textContent=msg||"Hai raggiunto un limite del piano Free.";m.classList.add("open")}
window.showUpsell=showUpsell;
if($("upsell-close"))$("upsell-close").onclick=()=>$("upsell").classList.remove("open");
if($("upsell-go"))$("upsell-go").onclick=()=>$("upsell").classList.remove("open");
// Barra crediti nello studio
const bar=document.createElement("div");bar.className="credits";bar.id="credits";
bar.innerHTML="⏳ Carico i tuoi crediti…";
$("server").after(bar);
const est=document.createElement("div");est.className="estimate";est.id="estimate";
$("go").after(est);
async function loadAccount(){try{const r=await fetch("/api/account",{cache:"no-store"});
const d=await r.json();const a=d.account;window._account=a;
if(a.owner){bar.className="credits";bar.innerHTML="👑 <b>Proprietario illimitato attivo</b><span>Crediti illimitati, ZIP, calendario completo e priorità attivi.</span>";
const om=$("ownermsg");if(om)om.textContent="✓ Proprietario illimitato attivo"}
else{const pct=a.credits_total?Math.round(100*a.credits_left/a.credits_total):0;
bar.className="credits"+(pct<=20?" low":"");
bar.innerHTML="<span>🪙 Piano <b>"+esc(a.plan_name)+"</b></span><span class='bar2'><i style='width:"+pct+"%'></i></span>"
+"<span><b>"+a.credits_left+"</b> / "+a.credits_total+" crediti"+(a.trial?" di prova (una tantum)":" rimasti questo mese")+" · <b>"+a.clips_left+"</b> clip rimaste</span>"
+(pct<=20?"<a class='btn primary' href='#piani'>Passa a Creator</a>":"")}
updateEstimate()}catch(e){bar.textContent="Crediti non caricati: ricarica la pagina."}}
function updateEstimate(){const a=window._account;if(!a)return;
est.innerHTML=a.owner?"Costo: <b>0 crediti (proprietario)</b>. Nessun limite di durata o clip."
:"Costo trasparente: <b>1 credito per minuto di video</b> (minimo 3). Un video di 60 minuti costa 60 crediti; "
+"te ne restano <b>"+a.credits_left+"</b>. Se il lavoro fallisce, i crediti vengono rimborsati."}
loadAccount();setInterval(loadAccount,30000);
// Hero orientata al risultato, senza numeri inventati
const heroP=document.querySelector(".hero p");
if(heroP)heroP.textContent="Incolla un link e ClipForge fa il lavoro noioso: trova i momenti forti, inquadra lo streamer, scrive i sottotitoli karaoke e prepara calendario e titoli. Tu scegli le clip migliori e pubblichi. Prova gratuita vera: 90 crediti una tantum e le 4 clip migliori del tuo video, senza watermark. Vedi anche quante altre clip forti abbiamo trovato.";
// Sezione piani completa: confronto, ancoraggio, consigliato, waitlist onesta
const piani=$("piani");
if(piani){piani.innerHTML=`
<h2>Prezzi semplici, crediti chiari</h2>
<p class="lead">1 credito = 1 minuto di video analizzato. Paghi la capacità di calcolo che usi davvero, non promesse. Nessun watermark sulle clip, nemmeno gratis: la prova deve essere vera.</p>
<div class="plans3">
 <div class="plan"><h3>Free</h3><div class="price">€0</div><p class="note">Un assaggio vero, non un mese gratis.</p>
  <ul><li><b>90 crediti una tantum</b> (non si rinnovano)</li><li><b>4 clip migliori</b> per video · max 10 clip totali</li><li>Vedi quante altre clip forti restano da sbloccare</li><li>Facecam automatica + karaoke</li><li>Calendario prime 4 clip</li><li>Clip disponibili 24 ore</li></ul>
  <a class="btn" href="#studio">Inizia gratis</a></div>
 <div class="plan pro"><span class="tag">CONSIGLIATO</span><h3>Creator</h3><div class="price">€9<small>/mese</small></div>
  <p class="note">Per chi pubblica Short ogni giorno. Meno di un caffè a settimana.</p>
  <ul><li><b>300 crediti/mese</b> (~5 ore di video)</li><li><b>Fino a 30 clip per video</b> · 60 clip/mese</li><li>Un video denso da 30 min può darti quasi un mese di Short</li><li>ZIP con tutte le clip</li><li>Calendario completo + promemoria</li><li>Titoli avanzati dalla frase del momento</li><li>Priorità in coda · storico 7 giorni</li></ul>
  <button class="btn primary" type="button" data-wait="creator">Entra in lista d'attesa</button></div>
 <div class="plan"><h3>Pro</h3><div class="price">€19<small>/mese</small></div>
  <p class="note">Per volumi alti e più canali. Il costo per credito più basso.</p>
  <ul><li><b>900 crediti/mese</b> (~15 ore di video)</li><li>Fino a 100 clip per video · 200 clip/mese</li><li>Tutto Creator incluso</li><li>Storico 30 giorni</li><li>Priorità massima</li></ul>
  <button class="btn" type="button" data-wait="pro">Entra in lista d'attesa</button></div>
</div>
<div class="compare"><table aria-label="Confronto piani">
<tr><th></th><th>Free</th><th>Creator</th><th>Pro</th></tr>
<tr><td>Crediti</td><td>90 una tantum</td><td>300/mese</td><td>900/mese</td></tr>
<tr><td>Costo per 60 minuti</td><td>60 crediti</td><td>60 crediti</td><td>60 crediti</td></tr>
<tr><td>Clip per video</td><td>4 migliori</td><td>30</td><td>100</td></tr>
<tr><td>Clip totali</td><td>10 nella prova</td><td>60/mese</td><td>200/mese</td></tr>
<tr><td>ZIP tutte le clip</td><td>—</td><td>✓</td><td>✓</td></tr>
<tr><td>Calendario completo</td><td>4 clip</td><td>✓</td><td>✓</td></tr>
<tr><td>Titoli avanzati</td><td>—</td><td>✓</td><td>✓</td></tr>
</table></div>
<p class="lead" style="margin-top:22px">I pagamenti Premium non sono ancora attivi: verranno accesi con Stripe e un maggiorenne responsabile. Nessun addebito ora, nessuna carta chiesta. Lascia l'email e ti avvisiamo al lancio.</p>
<form class="wait" id="waitform">
 <input type="email" id="waitemail" placeholder="La tua email" autocomplete="email" required>
 <button class="btn primary" type="submit">Avvisami al lancio Premium</button>
</form>
<div class="cal-msg" id="waitmsg" role="status" aria-live="polite" style="text-align:center"></div>`;
let waitPlan="creator";
document.querySelectorAll("[data-wait]").forEach(b=>b.onclick=()=>{waitPlan=b.dataset.wait;
$("waitemail").focus();$("waitmsg").textContent="Piano scelto: "+waitPlan+". Lascia l'email per essere avvisato."});
$("waitform").onsubmit=async e=>{e.preventDefault();
try{const r=await fetch("/api/waitlist",{method:"POST",headers:{"Content-Type":"application/json"},
body:JSON.stringify({email:$("waitemail").value,plan:waitPlan})});
const d=await r.json();$("waitmsg").textContent=d.message||d.error||"Fatto."}
catch(err){$("waitmsg").textContent="Non riuscito: riprova tra poco."}}}
// FAQ obiezioni
const faq=document.querySelector(".faq");
if(faq){const extra=document.createElement("div");
extra.innerHTML=`
<details><summary>Perché i crediti e non clip illimitate gratis?</summary><p>Perché scaricare, analizzare e renderizzare video costa server vero. I crediti rendono il costo chiaro: sai prima quanto consuma un video (1 al minuto) e la prova gratuita ti dà 90 crediti una tantum e le 4 clip migliori per video (max 10 totali), senza watermark, e ti mostra quante altre clip forti restano da sbloccare: abbastanza per una vittoria vera e per giudicare la qualità, non per farci un mese di contenuti.</p></details>
<details><summary>Se il lavoro fallisce perdo i crediti?</summary><p>No: se ClipForge non completa il lavoro, i crediti scalati vengono rimborsati automaticamente.</p></details>
<details><summary>Posso già pagare il Premium?</summary><p>Non ancora, e non ti chiediamo la carta: i pagamenti verranno attivati con Stripe al lancio commerciale. Puoi entrare in lista d'attesa nella sezione Piani.</p></details>
<details><summary>Il Premium garantisce visualizzazioni?</summary><p>No, nessuno può garantirle onestamente. ClipForge ti fa risparmiare il tempo di montaggio e ti dà più clip pubblicabili, con hook e calendario: la crescita dipende da contenuti, costanza e canale.</p></details>`;
faq.appendChild(extra)}
// Accesso proprietario (chiave solo sul dispositivo, verificata dal server)
const foot=document.querySelector("footer .foot");
if(foot){const box=document.createElement("div");box.className="ownerbox";
box.innerHTML="Proprietario? <input type='password' id='ownerkey' placeholder='Chiave proprietario' autocomplete='off' autocapitalize='none' autocorrect='off' spellcheck='false'>"
+"<button class='btn' type='button' id='ownersave'>Verifica e attiva illimitato</button> "
+"<button class='btn' type='button' id='ownerremove'>Rimuovi</button> <span id='ownermsg' role='status' aria-live='polite'></span>";
foot.appendChild(box);
if(ownerKey())$("ownermsg").textContent="Chiave salvata su questo dispositivo: verifico…";
$("ownerkey").addEventListener("keydown",e=>{if(e.key==="Enter"){e.preventDefault();$("ownersave").click()}});
$("ownerremove").onclick=()=>{localStorage.removeItem("clipforge_owner");
document.cookie="cf_owner=; path=/; max-age=0; SameSite=Lax";$("ownerkey").value="";
$("ownermsg").textContent="Chiave rimossa da questo dispositivo.";loadAccount()};
$("ownersave").onclick=async()=>{const k=$("ownerkey").value.trim()||ownerKey();
if(!k){$("ownermsg").textContent="Inserisci la chiave proprietario.";return}
localStorage.setItem("clipforge_owner",k);
document.cookie="cf_owner="+encodeURIComponent(k)+"; path=/; max-age=31536000; SameSite=Lax";
$("ownermsg").textContent="Verifico la chiave con il server…";
try{const r=await fetch("/api/owner/verify",{method:"POST",headers:{"Content-Type":"application/json"},body:"{}"});
const d=await r.json().catch(()=>({}));
if(r.ok&&d.owner){await loadAccount();$("ownermsg").textContent="✓ Proprietario illimitato attivo"}
else{$("ownermsg").textContent="✗ Chiave proprietario sbagliata: controlla di averla copiata identica a OWNER_KEY su Render."}}
catch(e){$("ownermsg").textContent="✗ Verifica non riuscita: server non raggiungibile, riprova."}}}
// ZIP: etichetta premium per Free
setInterval(()=>{const z=$("zip");if(z&&window._account&&!window._account.owner&&window._account.plan==="free")
z.textContent="🔒 ZIP tutte le clip (Creator)";},1200);
})();
"""

INDEX_HTML = (
    INDEX_HTML
    .replace("</style>", _V14_CSS + "</style>", 1)
    .replace("<script>", _V14_HTML + "<script>", 1)
    .replace("</script>", _V14_JS + "</script>", 1)
)


@dataclass
class Job:
    id: str
    video_id: str
    url: str
    layout: str = "blur"
    sub_lang: str = "it"  # it=tradotti IT, en=originali EN, auto=originale se c'è
    sub_lang_used: str | None = None  # lingua sottotitoli effettivamente usata (V9)
    sub_fallback: bool = False  # True se la lingua scelta è fallita e si è ripiegati
    source_type: str = "youtube"  # youtube|upload
    status: str = "queued"  # queued|downloading|analyzing|rendering|done|error
    progress: int = 0
    message: str = "In coda"
    error: str | None = None
    clips: list[dict[str, Any]] = field(default_factory=list)
    schedule: list[dict[str, Any]] = field(default_factory=list)  # V12 piano pubblicazioni
    plan: str = "free"  # V13 free|creator|pro|owner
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
EXECUTOR = ThreadPoolExecutor(max_workers=MAX_WORKERS, thread_name_prefix="clipforge")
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
            source_type=data.get("source_type", "youtube"),
            status=data.get("status", "error"), progress=int(data.get("progress", 0)),
            message=str(data.get("message", "")), error=data.get("error"),
            clips=data.get("clips", []) if isinstance(data.get("clips", []), list) else [],
            schedule=data.get("schedule", []) if isinstance(data.get("schedule", []), list) else [],
            plan=data.get("plan", "free") if data.get("plan") in PLANS else "free",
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


# --- V12 calendario pubblicazioni -------------------------------------------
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
        out.append({
            "filename": filename, "date": date_s, "time": time_s,
            "title": title, "hashtags": hashtags,
            "score": int(clip.get("score", 0) or 0),
            "published": item.get("published") is True,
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
            "published": False,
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


def _ics_escape(text: str) -> str:
    return (text.replace("\\", "\\\\").replace(";", "\\;")
            .replace(",", "\\,").replace("\n", "\\n"))


def build_ics(schedule: list[dict[str, Any]], job_id: str) -> str:
    """Calendario .ics con promemoria 30 minuti prima (ora Europe/Rome)."""
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    lines = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//ClipForge//Calendario//IT",
             "CALSCALE:GREGORIAN", "METHOD:PUBLISH"]
    for e in schedule:
        start = _rome_to_utc(e["date"], e["time"])
        end = start + timedelta(minutes=30)
        desc = (f"Pubblica {e['filename']} su YouTube Studio. "
                f"Titolo: {e['title']} {e.get('hashtags','')} "
                f"(punteggio ClipForge {e.get('score',0)}/100)")
        lines += [
            "BEGIN:VEVENT",
            f"UID:{job_id}-{e['filename']}@clipforge",
            f"DTSTAMP:{stamp}",
            f"DTSTART:{start.strftime('%Y%m%dT%H%M%SZ')}",
            f"DTEND:{end.strftime('%Y%m%dT%H%M%SZ')}",
            "SUMMARY:" + _ics_escape(f"Pubblica Short: {e['title']}"),
            "DESCRIPTION:" + _ics_escape(desc),
            "BEGIN:VALARM", "TRIGGER:-PT30M", "ACTION:DISPLAY",
            "DESCRIPTION:" + _ics_escape(f"Tra 30 minuti pubblica: {e['title']}"),
            "END:VALARM", "END:VEVENT",
        ]
    lines.append("END:VCALENDAR")
    return "\r\n".join(lines) + "\r\n"


def build_schedule_csv(schedule: list[dict[str, Any]]) -> str:
    buf = io.StringIO()
    writer = csv.writer(buf)
    writer.writerow(["data", "ora", "titolo", "hashtag", "file_clip",
                     "score", "pubblicata"])
    for e in schedule:
        writer.writerow([e["date"], e["time"], e["title"], e.get("hashtags", ""),
                         e["filename"], e.get("score", 0),
                         "si" if e.get("published") else "no"])
    return "\ufeff" + buf.getvalue()  # BOM: Excel legge bene gli accenti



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
    env = None
    if command and command[0] == "yt-dlp":
        command = YTDLP_CMD + command[1:]
        if YTDLP_PYTHONPATH:
            env = dict(os.environ)
            env["PYTHONPATH"] = YTDLP_PYTHONPATH + (
                os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else ""
            )
    try:
        return subprocess.run(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
            check=False,
            env=env,
        )
    except subprocess.TimeoutExpired as exc:
        # Timeout = esito gestito (124), non eccezione: un poster o una
        # probe lenti non devono far fallire clip gia renderizzate.
        output = exc.output if isinstance(exc.output, str) else ""
        return subprocess.CompletedProcess(command, 124, stdout=output + "\nTimeout comando.")



COOKIES_LOCK = threading.Lock()


def _cookie_source() -> Path | None:
    """V8: usa la copia cookie piu recente.

    Il Secret File Render e in sola lettura e contiene la copia esportata
    da Jack; DATA_DIR/cookies.txt contiene la copia aggiornata da yt-dlp
    durante i download riusciti (YouTube ruota i valori di sessione).
    Vince la piu recente: dopo un riavvio DATA_DIR riparte vuota e torna
    a vincere il Secret File appena sostituito da Jack.
    """
    candidates = []
    for candidate in (Path("/etc/secrets/cookies.txt"), DATA_DIR / "cookies.txt"):
        try:
            if candidate.exists() and candidate.stat().st_size > 0:
                candidates.append(candidate)
        except OSError:
            pass
    if not candidates:
        return None
    return max(candidates, key=lambda c: c.stat().st_mtime)


def _persist_cookies(writable: Path) -> None:
    """V8: salva i cookie aggiornati da yt-dlp per il prossimo job.

    Prima la copia scrivibile viveva nella cartella del job e veniva
    buttata: ogni download ripartiva dai valori vecchi del Secret File,
    gia ruotati da YouTube, e la sessione moriva in poche ore.
    """
    try:
        if not writable.exists() or writable.stat().st_size == 0:
            return
        with COOKIES_LOCK:
            DATA_DIR.mkdir(parents=True, exist_ok=True)
            tmp = DATA_DIR / "cookies.txt.tmp"
            shutil.copyfile(writable, tmp)
            try:
                tmp.chmod(0o600)
            except OSError:
                pass
            os.replace(tmp, DATA_DIR / "cookies.txt")
    except OSError:
        pass


def download_video(job: Job, workdir: Path) -> Path:
    set_job(job, "downloading", 10, "Scarico il video sul server")
    output = str(workdir / "source.%(ext)s")
    command = [
        "yt-dlp",
        "--no-playlist",
        "--no-progress",
        "--socket-timeout",
        "30",
        "--retries",
        "3",
        "--fragment-retries",
        "3",
        "--restrict-filenames",
        "--format",
        # 720p H.264 è sufficiente per clip verticali 720x1280 ed è molto
        # più veloce da scaricare/processare di 1080p AV1.
        "bv*[height<=720][vcodec^=avc1]+ba[ext=m4a]/bv*[height<=720][ext=mp4]+ba[ext=m4a]/b[height<=720][ext=mp4]/best[height<=720]/best",
        "--merge-output-format",
        "mp4",
        # V9: NIENTE sottotitoli in questo comando. Il 13 dic 2026 la
        # traccia italiana tradotta ha dato HTTP 429 e ha ucciso tutto
        # il download anche se en/en-orig erano già scaricati. I
        # sottotitoli si scaricano dopo, separati e best-effort:
        # download_subtitles_best_effort().
        "--output",
        output,
        job.url,
    ]
    if MAX_DURATION > 0:
        command[1:1] = ["--match-filter", f"duration <= {MAX_DURATION}"]
    # Le versioni recenti di yt-dlp usano un runtime JS per alcuni formati YouTube.
    # Su Debian il binario può chiamarsi "nodejs" invece di "node".
    js_args: list[str] = []
    for runtime in ("deno", "node", "nodejs"):
        path = shutil.which(runtime)
        if path:
            name = "deno" if runtime == "deno" else "node"
            js_args = ["--js-runtimes", f"{name}:{path}"]
            command[1:1] = js_args
            break
    # Cookie YouTube opzionali (account del proprietario): su Render si
    # caricano come Secret File "cookies.txt" oppure variabile
    # YOUTUBE_COOKIES_B64. Servono quando YouTube blocca l'IP del server
    # chiedendo "Sign in to confirm you're not a bot".
    cookies_file = _cookie_source()
    if cookies_file is None and os.getenv("YOUTUBE_COOKIES_B64"):
        try:
            import base64

            target = workdir / "cookies.txt"
            target.write_bytes(base64.b64decode(os.environ["YOUTUBE_COOKIES_B64"]))
            cookies_file = target
        except Exception:
            cookies_file = None
    if cookies_file is not None:
        # yt-dlp riscrive il file cookie a fine download: il Secret File
        # su Render è in sola lettura, quindi ne passiamo una copia
        # scrivibile nella cartella di lavoro del job.
        try:
            writable = workdir / "cookies.txt"
            if cookies_file.resolve() != writable.resolve():
                shutil.copyfile(cookies_file, writable)
            cookies_file = writable
        except Exception:
            pass
        command[1:1] = ["--cookies", str(cookies_file)]

    base = [part for part in command]
    if cookies_file is not None:
        cookie_args = ["--cookies", str(cookies_file)]
        base = [part for part in base if part not in cookie_args]
        base = [part for part in base if part != str(cookies_file)]
    else:
        cookie_args = []
    # V16: rotazione automatica client, PO token sempre richiesto
    # (fetch_pot=always) e cookie esistenti SOLO come ultima risorsa:
    # se sono scaduti non devono avvelenare i tentativi puliti, e
    # Jack non deve riesportarli. Ordine dai test 13 dic 2026 con
    # yt-dlp 2026.12.12: visionos/android_vr danno formati pieni,
    # tv_simply e mweb richiedono il GVS PO token (bgutil lo genera).
    def _ea(clients: str) -> list[str]:
        return ["--extractor-args",
                f"youtube:player_client={clients};fetch_pot=always"]

    strategies: list[tuple[str, list[str]]] = [
        ("visionos/android_vr", _ea("visionos,android_vr")),
        ("default/mweb + PO token", _ea("default,mweb")),
        ("tv_simply + PO token", _ea("tv_simply")),
        ("tv_samsung/visionos/web_embedded",
         _ea("tv_samsung,visionos,web_embedded")),
        ("android_vr + PO token", _ea("android_vr")),
    ]
    if cookie_args:
        strategies.append(
            ("cookie salvati sul server", cookie_args + _ea("default,mweb")))
    ensure_ytdlp_fresh()
    ensure_pot_provider()
    # V19: primo tentativo via WARP (IP di uscita diverso dal
    # datacenter bloccato), poi la rotazione normale come fallback.
    warp_proxy = ensure_warp()
    if warp_proxy:
        strategies = [
            ("WARP + visionos/android_vr",
             ["--proxy", warp_proxy] + _ea("visionos,android_vr")),
            ("WARP + default/mweb + PO token",
             ["--proxy", warp_proxy] + _ea("default,mweb")),
        ] + strategies
    result = None
    success_extra: list[str] = []
    # V10: secondo giro completo solo per errori transitori (429/rete),
    # con pausa: YouTube limita a ondate e spesso il retry passa.
    # V16: due giri al massimo. Secondo giro solo per blocchi
    # transitori (bot/429/403/rete), con backoff lungo e solo i
    # primi tre metodi: martellare YouTube peggiora il blocco IP.
    for pass_index in range(2):
        active = strategies if pass_index == 0 else strategies[:3]
        for index, (label, extra) in enumerate(active):
            if index or pass_index:
                set_job(
                    job, "downloading", 10 + index * 2 + pass_index * 3,
                    f"YouTube sta limitando il server: provo {label}",
                )
                for old in workdir.glob("source.*"):
                    if old.suffix.lower() in {".mp4", ".webm", ".mkv", ".mov"}:
                        old.unlink(missing_ok=True)
            attempt = base[:-1] + extra + [base[-1]]
            result = run(attempt)
            if result.returncode == 0:
                success_extra = extra
                if cookies_file is not None and "--cookies" in attempt:
                    _persist_cookies(cookies_file)
                break
            if result.returncode == 124:
                break
            lowered = result.stdout.lower()
            if any(m in lowered for m in (
                "private video", "video unavailable",
                "this video is not available", "removed by the uploader",
                "sign in to confirm your age",
            )):
                break
        if result is not None and result.returncode == 0:
            break
        lowered = (result.stdout if result else "").lower()
        transient = any(m in lowered for m in (
            "sign in to confirm you're not a bot", "429", "403",
            "too many requests", "timed out", "connection",
        ))
        if pass_index == 0 and transient and result.returncode != 124:
            set_job(job, "downloading", 16,
                    "YouTube blocca il server: aspetto e riprovo da solo")
            time.sleep(20)
            ensure_pot_provider()  # riavvia bgutil se e' morto
        else:
            break
    if result is None or result.returncode != 0:
        tail = "\n".join((result.stdout if result else "").strip().splitlines()[-10:])
        raise RuntimeError(
            "Download non riuscito. Possibili cause: video privato, restrizioni "
            "di età/regione, live in corso, video troppo lungo oppure YouTube "
            f"sta bloccando l'IP del server nonostante metodi automatici, "
            f"PO token e yt-dlp aggiornato. Non serve riesportare cookie: "
            f"riprova piu' tardi oppure carica il file video direttamente "
            f"dal sito (funziona sempre).\nDettagli tecnici: {tail[-700:]}"
        )
    videos = [
        p
        for p in workdir.glob("source.*")
        if p.suffix.lower() in {".mp4", ".webm", ".mkv", ".mov"}
    ]
    if not videos:
        raise RuntimeError("Download completato ma file video non trovato.")
    video = max(videos, key=lambda p: p.stat().st_size)
    # V9: sottotitoli separati e best-effort. Qualsiasi errore qui
    # (429, traccia assente, timeout) NON deve mai uccidere il job:
    # al massimo le clip escono senza karaoke o con la lingua di riserva.
    try:
        download_subtitles_best_effort(job, workdir, success_extra, js_args, cookies_file)
    except Exception:
        pass
    finally:
        # La copia cookie nel workdir non deve restare su disco per 24h.
        (workdir / "cookies.txt").unlink(missing_ok=True)
    return video


def _sub_lang_order(sub_lang: str) -> list[str]:
    """Ordine lingue sottotitoli: scelta prima, altra come riserva."""
    return ["it", "en"] if sub_lang == "it" else ["en", "it"]


def _sub_patterns(lang: str) -> list[str]:
    """Pattern yt-dlp stretti, una traccia alla volta (meno richieste).

    Prima si scaricavano en-orig+en+it tutte insieme: tre richieste
    sottotitoli anche quando ne serviva una, e il 429 su una uccideva
    tutto. Ora: it.* copre it e it-en (tradotta); per en si prova
    prima "en" esatto e solo se manca "en-orig".
    """
    return ["it.*"] if lang == "it" else ["en", "en-orig"]


def _sub_file_lang(path: Path) -> str:
    parts = path.name.lower().split(".")
    return parts[1].split("-")[0] if len(parts) > 2 else ""


def _words_for_lang(workdir: Path, lang: str) -> list[tuple[float, float, str]]:
    """Parole da una traccia già su disco per la lingua data (json3 > srt)."""
    for pattern in ("source*.json3", "source*.srt"):
        for path in sorted(workdir.glob(pattern)):
            if _sub_file_lang(path) != lang:
                continue
            try:
                words = (
                    parse_json3(path)
                    if pattern.endswith("json3")
                    else srt_to_words(parse_srt(path))
                )
            except Exception:
                words = []
            if words:
                return words
    return []


def download_subtitles_best_effort(
    job: Job,
    workdir: Path,
    auth_extra: list[str],
    js_args: list[str],
    cookies_file: Path | None,
) -> None:
    """Scarica i sottotitoli DOPO il video, senza mai far fallire il job.

    V9 (errore reale 13 dic 2026): la traccia it tradotta ha dato
    HTTP 429 mentre en/en-orig erano già ok, e il download intero è
    morto. Ora: comando separato con --skip-download e --ignore-errors,
    solo la lingua scelta (meno richieste, meno 429); se fallisce,
    un retry con pausa solo per la lingua scelta in caso di 429, poi
    ripiego automatico sull'altra lingua. Esito registrato nel job
    (sub_lang_used / sub_fallback).
    """
    order = _sub_lang_order(job.sub_lang)
    set_job(job, "downloading", 18, "Video scaricato: cerco i sottotitoli karaoke")
    # V11: budget totale sottotitoli. Ogni tentativo riestrae la pagina
    # YouTube e sul server gratuito puo' durare minuti: i sottotitoli
    # sono un extra, non devono ritardare le clip all'infinito.
    deadline = time.time() + 150
    for lang_index, lang in enumerate(order):
        if _words_for_lang(workdir, lang):
            _record_sub_lang(job, lang, order)
            return
        for pattern in _sub_patterns(lang):
            if time.time() > deadline:
                break
            attempts = 2 if lang_index == 0 else 1  # retry solo lingua scelta
            for attempt in range(attempts):
                command = [
                    "yt-dlp",
                    *js_args,
                    "--no-playlist",
                    "--no-progress",
                    "--socket-timeout",
                    "30",
                    "--retries",
                    "2",
                    "--skip-download",
                    "--ignore-errors",
                    "--write-subs",
                    "--write-auto-subs",
                    "--sub-langs",
                    pattern,
                    # json3 = tempi parola per parola per il karaoke.
                    "--sub-format",
                    "json3/srt/best",
                    "--output",
                    str(workdir / "source.%(ext)s"),
                    *auth_extra,
                    job.url,
                ]
                try:
                    result = run(command, timeout=max(30, int(deadline - time.time())))
                    output = result.stdout or ""
                except Exception:
                    output = ""
                if cookies_file is not None and "--cookies" in auth_extra:
                    _persist_cookies(cookies_file)
                if _words_for_lang(workdir, lang):
                    _record_sub_lang(job, lang, order)
                    return
                # Nessun sottotitolo nel video: inutile provare altre lingue.
                if "no subtitles" in output.lower() or "no automatic captions" in output.lower():
                    with JOBS_LOCK:
                        job.sub_lang_used = None
                        job.sub_fallback = False
                    return
                # Retry con pausa solo se è un 429 sulla lingua scelta:
                # per altri errori (traccia assente) riprovare è inutile.
                if attempt + 1 < attempts and "429" in output:
                    set_job(
                        job,
                        "downloading",
                        18,
                        "YouTube limita i sottotitoli: riprovo tra poco",
                    )
                    time.sleep(6)
                    continue
                break
    # Nessuna traccia utilizzabile: clip senza karaoke, job salvo.
    with JOBS_LOCK:
        job.sub_lang_used = None
        job.sub_fallback = False


def _record_sub_lang(job: Job, lang: str, order: list[str]) -> None:
    with JOBS_LOCK:
        job.sub_lang_used = lang
        job.sub_fallback = lang != order[0]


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
                "score": calibrated,
                "score_raw": round(raw_clamped, 6),
                "reasons": reasons,
            }
        )

    # Prendi i picchi migliori, evitando clip sovrapposte o troppo vicine.
    chosen: list[dict[str, Any]] = []
    ranked = sorted(scored, key=lambda x: (x["score_raw"], x["score"]), reverse=True)
    for candidate in ranked:
        # Restituisci tutti i momenti sopra soglia qualità, senza tetto
        # artificiale basso; se nessuno supera la soglia, tieni solo il migliore.
        if candidate["score"] < MIN_CLIP_SCORE and chosen:
            break
        peak = candidate["peak_time"]
        if any(abs(peak - c["peak_time"]) < 30 for c in chosen):
            continue
        # V11 confini puliti: la clip parte in un punto calmo prima del
        # picco (hook: si capisce il contesto, poi arriva la reazione) e
        # finisce quando l'energia scende o la frase si chiude, invece
        # di tagliare a meta' parola con finestre fisse.
        start = _valley_time(rms, max(0.0, peak - 15), max(0.0, peak - 6), peak - 11)
        end = _valley_time(rms, peak + 10, min(duration, peak + 22), peak + 16)
        if words:
            for w_start, w_end, w_text in words:
                if peak + 8 <= w_end <= peak + 24 and w_text.rstrip().endswith((".", "!", "?")):
                    end = min(duration, w_end + 0.4)
                    break
        start = max(0.0, min(start, peak - 4))
        end = min(duration, max(end, peak + 7))
        if end - start < 20:
            end = min(duration, start + 25)
            start = max(0.0, end - 25)
        if end - start > 45:
            end = start + 45
        if end - start < 8:
            continue
        # Niente clip quasi duplicate: scarta sovrapposizioni forti.
        overlap = False
        for c in chosen:
            inter = max(0.0, min(end, c["end"]) - max(start, c["start"]))
            if inter > 0.45 * min(end - start, c["end"] - c["start"]):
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
        if len(chosen) >= max_clips:
            break
    return sorted(chosen, key=lambda x: (x["score_raw"], x["score"]), reverse=True)


def parse_srt(path: Path) -> list[tuple[float, float, str]]:
    text = path.read_text(encoding="utf-8", errors="ignore")
    blocks = re.split(r"\n\s*\n", text.strip())
    entries: list[tuple[float, float, str]] = []

    def ts(value: str) -> float:
        value = value.strip().replace(".", ",")
        h, m, rest = value.split(":")
        s, ms = rest.split(",")
        return int(h) * 3600 + int(m) * 60 + int(s) + int(ms) / 1000

    for block in blocks:
        lines = [line.strip() for line in block.splitlines() if line.strip()]
        timing = next((line for line in lines if "-->" in line), None)
        if not timing:
            continue
        start_raw, end_raw = timing.split("-->", 1)
        body = " ".join(
            re.sub(r"<[^>]+>", "", line)
            for line in lines
            if "-->" not in line and not line.isdigit()
        ).strip()
        if body:
            entries.append((ts(start_raw), ts(end_raw), body))
    return entries


def ass_time(seconds: float) -> str:
    seconds = max(0.0, seconds)
    h = int(seconds // 3600)
    m = int((seconds % 3600) // 60)
    s = seconds % 60
    return f"{h}:{m:02d}:{s:05.2f}"


def make_ass(
    subtitles: list[tuple[float, float, str]], clip_start: float, clip_end: float, out: Path
) -> bool:
    selected = [
        (max(start, clip_start) - clip_start, min(end, clip_end) - clip_start, text)
        for start, end, text in subtitles
        if end > clip_start and start < clip_end
    ]
    if not selected:
        return False
    lines = [
        "[Script Info]",
        "ScriptType: v4.00+",
        "PlayResX: 720",
        "PlayResY: 1280",
        # WrapStyle 2 = niente a-capo automatico: una sola riga, sempre
        # nella stessa posizione (niente blocchi che salgono random).
        "WrapStyle: 2",
        "",
        "[V4+ Styles]",
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding",
        "Style: Default,Arial,54,&H00FFFFFF,&H0000FFFF,&H00000000,&H64000000,-1,0,0,0,100,100,0,0,1,4,1,2,36,36,150,1",
        "",
        "[Events]",
        "Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text",
    ]
    for start, end, text in selected:
        clean = text.replace("{", "(").replace("}", ")").replace("\n", " ")
        lines.append(
            f"Dialogue: 0,{ass_time(start)},{ass_time(max(end, start + 0.4))},Default,,0,0,0,,{clean}"
        )
    out.write_text("\n".join(lines), encoding="utf-8")
    return True


def parse_json3(path: Path) -> list[tuple[float, float, str]]:
    """Parole con tempi dai sottotitoli json3 di YouTube.

    I sottotitoli automatici hanno un offset per ogni parola; quelli
    manuali hanno solo la riga intera, e in quel caso distribuiamo le
    parole nel tempo della riga.
    """
    try:
        data = json.loads(path.read_text(encoding="utf-8", errors="ignore"))
    except Exception:
        return []
    words: list[tuple[float, float, str]] = []
    for event in data.get("events", []) or []:
        segs = event.get("segs") or []
        if not segs:
            continue
        start_ms = event.get("tStartMs", 0) or 0
        duration_ms = event.get("dDurationMs", 0) or 0
        pieces: list[tuple[float, str]] = []
        for seg in segs:
            text = (seg.get("utf8") or "").replace("\n", " ").strip()
            if not text:
                continue
            offset = seg.get("tOffsetMs")
            # Nel json3 la prima parola spesso non ha offset: vale 0.
            if offset is None and not pieces:
                offset = 0
            pieces.append(((start_ms + offset) / 1000.0 if offset is not None else -1.0, text))
        if not pieces:
            continue
        if all(t >= 0 for t, _ in pieces) and len(pieces) > 1:
            # Tempi veri parola per parola.
            for t, text in pieces:
                for word in text.split():
                    words.append((t, t, word))
        else:
            # Riga intera: distribuisci le parole sulla durata.
            line = " ".join(text for _, text in pieces)
            line_words = line.split()
            if not line_words:
                continue
            start = start_ms / 1000.0
            span = max(duration_ms / 1000.0, 0.4 * len(line_words))
            step = span / len(line_words)
            for i, word in enumerate(line_words):
                words.append((start + i * step, start + (i + 1) * step, word))
    # Ordina, rimuovi duplicati da caption "a rullo" e fissa la fine parola.
    words.sort(key=lambda w: w[0])
    cleaned: list[tuple[float, float, str]] = []
    for start, end, word in words:
        if cleaned and word.lower() == cleaned[-1][2].lower() and start - cleaned[-1][0] < 0.35:
            continue
        cleaned.append((start, end, word))
    result: list[tuple[float, float, str]] = []
    for i, (start, end, word) in enumerate(cleaned):
        next_start = cleaned[i + 1][0] if i + 1 < len(cleaned) else start + 0.5
        if end <= start:
            end = min(next_start, start + 0.8)
        end = max(end, start + 0.12)
        result.append((round(start, 3), round(end, 3), word))
    return result


def srt_to_words(
    entries: list[tuple[float, float, str]],
) -> list[tuple[float, float, str]]:
    """Fallback senza json3: parole distribuite nel tempo di ogni blocco SRT."""
    words: list[tuple[float, float, str]] = []
    for start, end, text in entries:
        line_words = text.split()
        if not line_words:
            continue
        span = max(end - start, 0.3 * len(line_words))
        weights = [max(len(w), 2) for w in line_words]
        total = sum(weights)
        cursor = start
        for word, weight in zip(line_words, weights):
            step = span * weight / total
            words.append((round(cursor, 3), round(cursor + step, 3), word))
            cursor += step
    return words


def load_subtitle_words_with_lang(
    workdir: Path, sub_lang: str = "it"
) -> tuple[list[tuple[float, float, str]], str | None]:
    """Parole + lingua usata, con ripiego automatico sull'altra traccia.

    V9: prova ogni file in ordine di preferenza (lingua scelta prima,
    json3 prima di srt) e usa il primo che contiene davvero parole:
    una traccia vuota/corrotta o un 429 sulla lingua scelta non devono
    lasciare le clip senza karaoke se l'altra lingua è già su disco.
    """
    order = _sub_lang_order(sub_lang)
    for lang in order:
        words = _words_for_lang(workdir, lang)
        if words:
            return words, lang
    # Ultima risorsa: qualsiasi altra traccia presente su disco.
    for pattern in ("source*.json3", "source*.srt"):
        for path in sorted(workdir.glob(pattern)):
            try:
                words = (
                    parse_json3(path)
                    if pattern.endswith("json3")
                    else srt_to_words(parse_srt(path))
                )
            except Exception:
                words = []
            if words:
                return words, _sub_file_lang(path) or None
    return [], None


def load_subtitle_words(
    workdir: Path, sub_lang: str = "it"
) -> list[tuple[float, float, str]]:
    return load_subtitle_words_with_lang(workdir, sub_lang)[0]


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
    words: list[tuple[float, float, str]], clip_start: float, clip_end: float, out: Path
) -> bool:
    """ASS karaoke: la parola pronunciata si evidenzia in giallo (tag \\k)."""
    groups = group_words(words, clip_start, clip_end)
    if not groups:
        return False
    lines = [
        "[Script Info]",
        "ScriptType: v4.00+",
        "PlayResX: 720",
        "PlayResY: 1280",
        # WrapStyle 2 = niente a-capo automatico: una sola riga, sempre
        # nella stessa posizione (niente blocchi che salgono random).
        "WrapStyle: 2",
        "",
        "[V4+ Styles]",
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, MarginR, MarginV, Encoding",
        # Primary = colore evidenziato (giallo), Secondary = parola non ancora detta (bianco)
        "Style: Karaoke,Arial,52,&H0000FFFF,&H00FFFFFF,&H00000000,&H64000000,-1,0,0,0,100,100,0,0,1,5,2,2,40,40,190,1",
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
            # Posizione FISSA: ancorato in basso al centro (360,1090 su
            # 720x1280), identica per ogni blocco, qualunque sia il testo.
            + "{\\an2\\pos(360,1090)}"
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

def layout_filter(
    layout: str, subtitle_path: Path | None, facecam: dict[str, Any] | None = None
) -> str:
    if layout == "split" and facecam:
        # Sopra: crop sulla facecam rilevata automaticamente.
        # Sotto: crop centrale del gameplay.
        fx = min(max(float(facecam["x"]), 0.0), 0.99)
        fy = min(max(float(facecam["y"]), 0.0), 0.99)
        fw = min(max(float(facecam["w"]), 0.05), 1.0 - fx)
        fh = min(max(float(facecam["h"]), 0.05), 1.0 - fy)
        base = (
            "[0:v]split=2[top][bottom];"
            f"[top]crop=w=iw*{fw:.4f}:h=ih*{fh:.4f}:x=iw*{fx:.4f}:y=ih*{fy:.4f},"
            "scale=720:448:force_original_aspect_ratio=increase,crop=720:448[topv];"
            "[bottom]scale=720:832:force_original_aspect_ratio=increase,crop=720:832[bottomv];"
            "[topv][bottomv]vstack=inputs=2[base]"
        )
    elif layout == "crop":
        base = "[0:v]scale=720:1280:force_original_aspect_ratio=increase,crop=720:1280[base]"
    else:  # blur: video intero centrato su sfondo sfocato, nessun taglio importante
        base = (
            "[0:v]split=2[bg][fg];"
            "[bg]scale=180:320:force_original_aspect_ratio=increase,crop=180:320,boxblur=12:4,scale=720:1280[bgb];"
            "[fg]scale=720:-2[fgs];"
            "[bgb][fgs]overlay=(W-w)/2:(H-h)/2[base]"
        )
    if subtitle_path:
        escaped = str(subtitle_path).replace("\\", "/").replace(":", "\\:").replace("'", "\\'")
        return f"{base};[base]subtitles='{escaped}'[vout]"
    return f"{base};[base]null[vout]"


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
         "-frames:v", "1", "-vf", "scale=360:640", "-q:v", "4",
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
) -> tuple[bool, str]:
    # Split senza facecam rilevata: meglio blur che gameplay tagliato sopra.
    effective_layout = layout
    if layout == "split" and not facecam:
        effective_layout = "blur"
    tmp_path = out_path.with_name(out_path.name + ".part")
    ass_path = workdir / f"{out_path.stem}.ass"
    has_subs = make_ass_karaoke(
        subtitle_words, moment["start"], moment["end"], ass_path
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
        layout_filter(effective_layout, ass_path if has_subs else None, facecam),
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
        "ultrafast",
        "-threads",
        "2",
        "-crf",
        "25",
        "-r",
        "30",
        "-c:a",
        "aac",
        "-b:a",
        "128k",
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

def process_job(job: Job) -> None:
    workdir = DATA_DIR / "jobs" / job.id
    workdir.mkdir(parents=True, exist_ok=True)
    source: Path | None = None
    wav_path: Path | None = None
    try:
        if job.source_type == "upload":
            uploaded = sorted(workdir.glob("source.*"))
            if not uploaded:
                raise RuntimeError("File caricato non trovato sul server.")
            source = uploaded[0]
            set_job(job, "analyzing", 30, "File ricevuto: analizzo il video")
        else:
            source = download_video(job, workdir)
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
            raise RuntimeError(
                f"Crediti insufficienti: questo video costa {cost} crediti "
                f"(1 al minuto) e te ne restano {acct.get('credits_left', 0)} "
                f"sul piano {acct.get('plan_name', 'Free')}. "
                "Passa a Creator o Pro per continuare senza fermarti, "
                "La prova gratuita e' una tantum e non si rinnova.")
        job.credits_charged = cost if job.plan != "owner" else 0
        save_job(job)
        if MAX_DURATION > 0 and duration > MAX_DURATION:
            raise RuntimeError("Video troppo lungo per il limite impostato sul server.")

        set_job(job, "analyzing", 45, "Analizzo audio e cerco i momenti migliori")
        wav_path = workdir / "audio.wav"
        extract_wav(source, wav_path)
        rms, zcr = rms_series(wav_path)
        # V11: sottotitoli caricati prima della scelta momenti, cosi' il
        # parlato vicino al picco pesa nello score.
        subtitle_words, used_lang = load_subtitle_words_with_lang(workdir, job.sub_lang)
        all_moments = choose_moments(rms, zcr, duration, MAX_CLIPS, subtitle_words)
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
                "tutte: fino a 30 clip per video e 60 al mese.")
        moments = all_moments[:allowed]
        save_job(job)
        has_audio = probe_has_audio(source)
        with JOBS_LOCK:
            if job.sub_lang_used is None:
                job.sub_lang_used = used_lang
                job.sub_fallback = bool(
                    used_lang and used_lang != _sub_lang_order(job.sub_lang)[0]
                )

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
        set_job(job, "rendering", 65, f"Creo {len(moments)} clip verticali{note}")
        clips: list[dict[str, Any]] = []
        used_titles: set[str] = set()
        render_started = time.time()
        for index, moment in enumerate(moments, start=1):
            filename = f"clip-{index}-score-{moment['score']}.mp4"
            out_path = workdir / filename
            subtitles_burned, layout_used = render_clip(
                source, moment, subtitle_words, job.layout, out_path, workdir, facecam,
                has_audio=has_audio,
            )
            poster_name = f"clip-{index}-poster.jpg"
            poster_at = min(2.0, max(0.0, moment["peak_time"] - moment["start"]))
            has_poster = make_poster(out_path, workdir / poster_name, poster_at)
            title, hashtags = suggest_title(
                moment, subtitle_words,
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
                    "subtitles_lang": job.sub_lang_used if subtitles_burned else None,
                    "subtitles_fallback": bool(job.sub_fallback and subtitles_burned),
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
        for temporary in [source, wav_path, workdir / "cookies.txt"]:
            if temporary is not None:
                temporary.unlink(missing_ok=True)


def cleanup_old_jobs() -> None:
    while True:
        time.sleep(3600)
        cutoff = time.time() - JOB_TTL_SECONDS
        with RATE_LOCK:
            for ip in [ip for ip, hits in RATE.items() if not hits or hits[-1] < time.time() - 3600]:
                RATE.pop(ip, None)
        with JOBS_LOCK:
            old = [job_id for job_id, job in JOBS.items()
                   if job.created_at < time.time() - max(JOB_TTL_SECONDS, PLANS.get(job.plan, PLANS["free"])["history_days"] * 86400)
                   and job.status not in {"queued", "downloading", "analyzing", "rendering"}]
            for job_id in old:
                JOBS.pop(job_id, None)
        for job_id in old:
            shutil.rmtree(DATA_DIR / "jobs" / job_id, ignore_errors=True)


class Handler(BaseHTTPRequestHandler):
    server_version = "ClipForgeCloud/1.0"

    def log_message(self, fmt: str, *args: object) -> None:
        print(f"[{self.log_date_time_string()}] {fmt % args}", flush=True)

    def cors(self) -> None:
        self.send_header("Access-Control-Allow-Origin", ALLOWED_ORIGIN)
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-API-Key, X-ClipForge-Id, X-Owner-Key")
        self.send_header("Cache-Control", "no-store")

    def json_response(self, status: int, payload: dict[str, Any]) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.cors()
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

    def identity(self) -> str:
        raw = self.headers.get("X-ClipForge-Id", "").strip()
        if re.fullmatch(r"[A-Za-z0-9-]{16,64}", raw):
            return raw
        cookie = self.headers.get("Cookie", "")
        m = re.search(r"(?:^|;\s*)cf_id=([A-Za-z0-9-]{16,64})", cookie)
        if m:
            return m.group(1)
        # Fallback stabile per IP: niente crediti infiniti senza id.
        return "ip-" + hashlib.sha256(self.client_address[0].encode()).hexdigest()[:32]

    def supplied_owner_key(self) -> str:
        supplied = self.headers.get("X-Owner-Key", "").strip()
        if not supplied:
            m = re.search(r"(?:^|;\s*)cf_owner=([^;]+)", self.headers.get("Cookie", ""))
            supplied = unquote(m.group(1)).strip() if m else ""
        return supplied

    def is_owner(self) -> bool:
        if not OWNER_KEY:
            return False
        supplied = self.supplied_owner_key()
        return bool(supplied) and secrets.compare_digest(
            supplied.encode(), OWNER_KEY.encode())

    def owner_key_gate(self) -> bool:
        """Chiave presente ma sbagliata: errore esplicito, mai Free silenzioso."""
        if self.supplied_owner_key() and not self.is_owner():
            self.json_response(401, {"ok": False, "owner": False,
                "code": "owner_key_invalid",
                "error": "Chiave proprietario sbagliata: il lavoro non e' partito. "
                         "Correggila in fondo alla pagina e riprova."})
            return False
        return True

    def plan_for(self) -> str:
        if self.is_owner():
            return "owner"
        acct = get_account(self.identity(), self.client_address[0])
        return acct.get("plan") if acct.get("plan") in PLANS else "free"

    def credits_gate(self) -> bool:
        """True se puo' partire; altrimenti risponde 402 con upsell."""
        if self.is_owner():
            return True
        acct = account_public(self.identity(), self.client_address[0])
        if (acct.get("credits_left") or 0) <= 0 or (acct.get("clips_left") or 0) <= 0:
            self.json_response(402, {
                "ok": False, "code": "credits_exhausted", "account": acct,
                "error": ("Hai finito la prova gratuita (crediti o clip). "
                          "Con Creator (300 crediti/mese, fino a 30 clip per video, €9/mese) "
                          "continui subito, con ZIP, calendario completo e priorita'.")})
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
        if parsed.path == "/health":
            self.json_response(
                200,
                {
                    "ok": True,
                    "service": "clipforge-cloud",
                    "version": VERSION,
                    "features": ["facecam-tracker","karaoke","upload","zip-download","job-recovery","titles","smart-moments","posters","loudness","calendar","ics-export","csv-export","youtube-studio-checklist","credits","plans","owner-unlimited","waitlist","auto-ytdlp-update","pot-auto-restart","client-rotation","warp-egress"],
                    "pot_provider": pot_provider_alive(),
                    "warp": warp_status(),
                    "yt_dlp_version": YTDLP_VERSION or None,
                    "yt_dlp": shutil.which("yt-dlp") is not None,
                    "ffmpeg": shutil.which("ffmpeg") is not None,
                    "auth_required": bool(API_KEY),
                    "calendar_timezone": CALENDAR_TIMEZONE,
                    "billing_enabled": BILLING_ENABLED,
                    "owner_configured": bool(OWNER_KEY),
                    "youtube_auto_publish": bool(YOUTUBE_OAUTH_CLIENT_ID and YOUTUBE_OAUTH_CLIENT_SECRET),
                "max_duration_seconds": MAX_DURATION,
                "max_clips": MAX_CLIPS,
                "min_clip_score": MIN_CLIP_SCORE,
                },
            )
            return

        if parsed.path in {"/api/account", "/api/plans"}:
            self.json_response(200, {"ok": True, "account": account_public(
                self.identity(), self.client_address[0], owner=self.is_owner())})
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
            self.json_response(200, {"ok": True, "job": job.public()})
            return



        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/schedule(\.(?:ics|csv))?", parsed.path)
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
            plan = sanitize_schedule(job.schedule, job) or default_schedule(job)
            cap = PLANS.get(self.plan_for(), PLANS["free"])["calendar_entries"]
            plan = plan[:cap]
            ext = match.group(2)
            if not ext:
                self.json_response(200, {"ok": True, "schedule": plan,
                                         "timezone": CALENDAR_TIMEZONE})
                return
            if ext == ".ics":
                body = build_ics(plan, job.id).encode("utf-8")
                ctype, fname = "text/calendar; charset=utf-8", "clipforge-calendario.ics"
            else:
                body = build_schedule_csv(plan).encode("utf-8")
                ctype, fname = "text/csv; charset=utf-8", "clipforge-piano.csv"
            self.send_response(200)
            self.cors()
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Content-Disposition", f'attachment; filename="{fname}"')
            self.end_headers()
            self.wfile.write(body)
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/download\.zip", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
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
        if not self.credits_gate():
            return
        query = parse_qs(parsed.query)
        if query.get("rights", [""])[0] != "1":
            self.json_response(400, {"ok": False, "error": "Conferma che il video è tuo o che hai il permesso di usarlo."})
            return
        layout = query.get("layout", ["blur"])[0].lower()
        if layout not in {"blur", "split", "crop"}:
            layout = "blur"
        sub_lang = query.get("sublang", ["it"])[0].lower()
        if sub_lang not in {"it", "en", "auto"}:
            sub_lang = "it"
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
            self.json_response(413, {"ok": False, "error": f"File troppo grande (max {MAX_UPLOAD_BYTES // (1024*1024)} MB sul server gratuito)."})
            return
        job = Job(id=str(uuid.uuid4()), video_id="upload", url="", layout=layout, sub_lang=sub_lang, source_type="upload", plan=self.plan_for(), identity=self.identity(), client_ip=self.client_address[0])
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
        EXECUTOR.submit(process_job, job)
        self.json_response(202, {"ok": True, "job": job.public()})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path == "/api/jobs/upload":
            self.handle_upload(parsed)
            return

        if parsed.path == "/api/owner/verify":
            # Verifica esplicita: la pagina deve poter dire subito se la
            # chiave e' giusta, senza aspettare un job bloccato dal piano.
            self.read_json()
            if self.is_owner():
                self.json_response(200, {"ok": True, "owner": True,
                    "message": "Proprietario illimitato attivo",
                    "account": account_public(self.identity(),
                        self.client_address[0], owner=True)})
            else:
                self.json_response(401, {"ok": False, "owner": False,
                    "code": "owner_key_invalid",
                    "error": "Chiave proprietario sbagliata."})
            return

        if parsed.path in {"/api/waitlist", "/api/billing/checkout"}:
            payload = self.read_json()
            if payload is None:
                self.json_response(400, {"ok": False, "error": "Dati non validi."})
                return
            if parsed.path == "/api/billing/checkout" and not BILLING_ENABLED:
                self.json_response(503, {"ok": False, "code": "billing_not_active",
                    "error": ("I pagamenti Premium non sono ancora attivi: servono account "
                              "Stripe di un maggiorenne e lancio commerciale. Lascia l'email "
                              "nella lista d'attesa e sarai tra i primi a saperlo.")})
                return
            if parsed.path == "/api/billing/checkout":
                # Stripe configurato ma integrazione checkout da completare
                # con webhook firmati: mai fingere un pagamento riuscito.
                self.json_response(503, {"ok": False, "code": "billing_not_active",
                    "error": "Checkout in attivazione: nessun pagamento e' stato preso."})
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
        if parsed.path != "/api/jobs":
            self.json_response(404, {"ok": False, "error": "Endpoint non trovato."})
            return
        if not self.authorized():
            self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
            return
        if self.rate_limited():
            self.json_response(429, {"ok": False, "error": "Troppi lavori nell'ultima ora."})
            return
        if not self.owner_key_gate():
            return
        if not self.credits_gate():
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
        except ValueError:
            length = -1
        # Content-Length negativo faceva leggere fino a EOF (hang);
        # un payload non-oggetto faceva crashare payload.get().
        if length < 0 or length > 64 * 1024:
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

        url = str(payload.get("url", "")).strip()
        rights = payload.get("rights_confirmed") is True
        layout = str(payload.get("layout", "blur")).lower()
        if layout not in {"blur", "split", "crop"}:
            layout = "blur"
        sub_lang = str(payload.get("sub_lang", "it")).lower()
        if sub_lang not in {"it", "en", "auto"}:
            sub_lang = "it"
        if not rights:
            self.json_response(
                400,
                {
                    "ok": False,
                    "error": "Conferma che il video è tuo o che hai il permesso di usarlo.",
                },
            )
            return
        video_id = extract_video_id(url)
        if not video_id:
            self.json_response(400, {"ok": False, "error": "Link YouTube non valido."})
            return

        job = Job(
            id=str(uuid.uuid4()),
            video_id=video_id,
            url=f"https://www.youtube.com/watch?v={video_id}",
            layout=layout,
            sub_lang=sub_lang,
            plan=self.plan_for(),
            identity=self.identity(),
            client_ip=self.client_address[0],
        )
        # Controllo limite + registrazione atomici (niente race tra POST).
        with JOBS_LOCK:
            active = sum(
                1
                for existing in JOBS.values()
                if existing.status in {"queued", "downloading", "analyzing", "rendering"}
            )
            if active < MAX_ACTIVE_JOBS:
                JOBS[job.id] = job
        if active >= MAX_ACTIVE_JOBS:
            self.json_response(
                429,
                {
                    "ok": False,
                    "error": "Il server è già occupato con altri lavori. Riprova tra qualche minuto.",
                },
            )
            return
        save_job(job)
        EXECUTOR.submit(process_job, job)
        self.json_response(202, {"ok": True, "job": job.public()})



def warp_status() -> dict:
    """Stato WARP per /health, senza esporre IP o chiavi."""
    warp_dir = DATA_DIR / "warp"
    return {
        "enabled": WARP_ENABLED,
        "binaries": bool(shutil.which("wgcf") and shutil.which("wireproxy")),
        "registered": (warp_dir / "wgcf-account.toml").exists(),
        "alive": bool(WARP_PROC is not None and WARP_PROC.poll() is None
                      and WARP_OK),
    }


def _warp_proxy_url() -> str:
    return f"socks5h://127.0.0.1:{WARP_SOCKS_PORT}"


def _warp_port_open() -> bool:
    import socket
    try:
        with socket.create_connection(("127.0.0.1", WARP_SOCKS_PORT),
                                      timeout=2):
            return True
    except OSError:
        return False


def _warp_egress_ok() -> bool:
    """Verifica che l'uscita sia davvero WARP (trace Cloudflare)."""
    curl = shutil.which("curl")
    if not curl:
        return _warp_port_open()
    try:
        out = subprocess.run(
            [curl, "-fsS", "--max-time", "15",
             "--proxy", _warp_proxy_url(),
             "https://www.cloudflare.com/cdn-cgi/trace"],
            capture_output=True, text=True, timeout=25)
        return out.returncode == 0 and any(
            line.startswith("warp=") and line.strip() != "warp=off"
            for line in out.stdout.splitlines())
    except Exception:
        return False


def ensure_warp() -> str | None:
    """Avvia WARP userspace se possibile; None = fallback V16.

    Registrazione wgcf una tantum in DATA_DIR/warp (account e
    profilo WireGuard persistono tra i riavvii dove il disco e'
    persistente, es. Cloady). wireproxy espone SOCKS5 solo su
    127.0.0.1: nessun TUN, nessun privilegio, ~10-20MB RAM.
    Qualsiasi errore -> None e cooldown 10 minuti, il download
    continua con la rotazione normale.
    """
    global WARP_PROC, WARP_OK, WARP_LAST_FAIL
    if not WARP_ENABLED:
        return None
    if WARP_OK and WARP_PROC is not None and WARP_PROC.poll() is None \
            and _warp_port_open():
        return _warp_proxy_url()
    if time.time() - WARP_LAST_FAIL < 600:
        return None
    with WARP_LOCK:
        if WARP_OK and WARP_PROC is not None and WARP_PROC.poll() is None \
                and _warp_port_open():
            return _warp_proxy_url()
        if time.time() - WARP_LAST_FAIL < 600:
            return None
        try:
            wgcf = shutil.which("wgcf")
            wireproxy = shutil.which("wireproxy")
            if not wgcf or not wireproxy:
                print("WARP non disponibile (wgcf/wireproxy mancanti)",
                      flush=True)
                WARP_LAST_FAIL = time.time()
                return None
            warp_dir = DATA_DIR / "warp"
            warp_dir.mkdir(parents=True, exist_ok=True)
            try:
                warp_dir.chmod(0o700)
            except OSError:
                pass
            account = warp_dir / "wgcf-account.toml"
            profile = warp_dir / "wgcf-profile.conf"
            if not account.exists():
                reg = subprocess.run(
                    [wgcf, "register", "--accept-tos"],
                    cwd=str(warp_dir), capture_output=True, text=True,
                    timeout=90)
                if reg.returncode != 0 or not account.exists():
                    print("WARP registrazione fallita, fallback normale",
                          flush=True)
                    WARP_LAST_FAIL = time.time()
                    return None
                print("WARP registrato (una tantum, salvato su disco)",
                      flush=True)
            if not profile.exists():
                gen = subprocess.run(
                    [wgcf, "generate"], cwd=str(warp_dir),
                    capture_output=True, text=True, timeout=60)
                if gen.returncode != 0 or not profile.exists():
                    print("WARP profilo non generato, fallback normale",
                          flush=True)
                    WARP_LAST_FAIL = time.time()
                    return None
            for secret in (account, profile):
                try:
                    secret.chmod(0o600)
                except OSError:
                    pass
            conf = profile.read_text()
            if "PersistentKeepalive" not in conf:
                conf = conf.rstrip() + "\nPersistentKeepalive = 25\n"
            conf += (f"\n[Socks5]\nBindAddress = "
                     f"127.0.0.1:{WARP_SOCKS_PORT}\n")
            conf_path = warp_dir / "wireproxy.conf"
            conf_path.write_text(conf)
            try:
                conf_path.chmod(0o600)
            except OSError:
                pass
            if WARP_PROC is not None and WARP_PROC.poll() is None:
                try:
                    WARP_PROC.terminate()
                    WARP_PROC.wait(timeout=5)
                except Exception:
                    try:
                        WARP_PROC.kill()
                    except Exception:
                        pass
            WARP_OK = False
            WARP_PROC = subprocess.Popen(
                [wireproxy, "-c", str(conf_path)],
                stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
            for _ in range(15):
                if WARP_PROC.poll() is not None:
                    break
                if _warp_port_open() and _warp_egress_ok():
                    WARP_OK = True
                    print("WARP attivo: download via egress Cloudflare",
                          flush=True)
                    return _warp_proxy_url()
                time.sleep(1)
            print("WARP non risponde, fallback normale", flush=True)
            WARP_LAST_FAIL = time.time()
            return None
        except Exception as exc:
            print(f"WARP saltato ({exc}), fallback normale", flush=True)
            WARP_LAST_FAIL = time.time()
            return None


POT_LOCK = threading.Lock()
POT_PROC: subprocess.Popen | None = None
_POT_PING_CACHE = (0.0, False)


def pot_provider_alive() -> bool:
    """Ping bgutil con cache 10s (health viene chiamato spesso)."""
    global _POT_PING_CACHE, POT_PROVIDER_OK
    now = time.time()
    if now - _POT_PING_CACHE[0] < 10:
        return _POT_PING_CACHE[1]
    ok = False
    try:
        import urllib.request
        with urllib.request.urlopen(
                "http://127.0.0.1:4416/ping", timeout=1) as resp:
            ok = resp.status == 200
    except Exception:
        ok = False
    _POT_PING_CACHE = (now, ok)
    POT_PROVIDER_OK = ok
    return ok


def ensure_pot_provider() -> None:
    """V16: bgutil deve essere vivo PRIMA del download.

    V15 lo avviava una volta sola: se moriva o non partiva, restava
    morto per sempre e i client mweb/tv_simply perdevano il PO token.
    Ora: ping a ogni download, riavvio automatico se non risponde.
    Resta lazy (parte solo per i link YouTube): ~140MB RAM idle sono
    troppi da tenere sempre su Render free da 512MB.
    """
    global _POT_PING_CACHE
    if pot_provider_alive():
        return
    with POT_LOCK:
        _POT_PING_CACHE = (0.0, False)
        if pot_provider_alive():
            return
        start_pot_provider()
        _POT_PING_CACHE = (0.0, POT_PROVIDER_OK)


def start_pot_provider() -> None:
    """Avvia (o riavvia) bgutil PO-token provider su 127.0.0.1:4416."""
    global POT_PROVIDER_OK, POT_PROC
    if POT_PROC is not None and POT_PROC.poll() is None:
        try:
            POT_PROC.terminate()
            POT_PROC.wait(timeout=5)
        except Exception:
            try:
                POT_PROC.kill()
            except Exception:
                pass
    POT_PROVIDER_OK = False
    deno = shutil.which("deno")
    entry = BGUTIL_HOME / "src" / "main.ts"
    if not deno or not entry.exists():
        print("PO token provider non disponibile (deno o bgutil mancanti)",
              flush=True)
        return
    try:
        POT_PROC = subprocess.Popen(
            [deno, "run", "--allow-env", "--allow-net",
             f"--allow-ffi={BGUTIL_HOME}", f"--allow-read={BGUTIL_HOME}",
             str(entry)],
            cwd=str(BGUTIL_HOME),
            stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT,
        )
    except Exception as exc:
        print(f"PO token provider non avviato: {exc}", flush=True)
        return
    for _ in range(20):
        if POT_PROC.poll() is not None:
            break
        if pot_provider_alive():
            print("PO token provider attivo su 127.0.0.1:4416", flush=True)
            return
        time.sleep(1)
    print("PO token provider non risponde: continuo senza", flush=True)


def _ytdlp_version(cmd: list[str], pythonpath: str = "") -> str:
    try:
        env = dict(os.environ)
        if pythonpath:
            env["PYTHONPATH"] = pythonpath
        out = subprocess.run(cmd + ["--version"], capture_output=True,
                             text=True, timeout=30, env=env)
        return out.stdout.strip().splitlines()[0] if out.returncode == 0 else ""
    except Exception:
        return ""


def auto_update_ytdlp() -> None:
    """V16: aggiorna yt-dlp da solo, senza rebuild ne' lavoro di Jack.

    YouTube cambia client/protezioni di continuo e una versione
    vecchia e' la causa piu' comune di rottura improvvisa. Installa
    l'ultima yt-dlp[default] in DATA_DIR/pylibs (l'immagine Render e'
    in sola lettura per l'utente clipforge) e la usa solo se parte
    davvero; altrimenti resta quella dell'immagine. Il plugin bgutil
    resta visibile dai site-packages di sistema.
    """
    global YTDLP_CMD, YTDLP_PYTHONPATH, YTDLP_VERSION
    try:
        YTDLP_VERSION = _ytdlp_version(["yt-dlp"])
        if not YTDLP_AUTO_UPDATE:
            return
        target = DATA_DIR / "pylibs"
        target.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            [__import__("sys").executable, "-m", "pip", "install",
             "--quiet", "--upgrade", "--target", str(target),
             "--cache-dir", str(DATA_DIR / "pip-cache"),
             "yt-dlp[default]"],
            capture_output=True, text=True, timeout=240,
        )
        if result.returncode != 0:
            print("Auto-update yt-dlp fallito, uso versione immagine",
                  flush=True)
            return
        cmd = [__import__("sys").executable, "-m", "yt_dlp"]
        version = _ytdlp_version(cmd, str(target))
        if version:
            with YTDLP_UPDATE_LOCK:
                YTDLP_CMD = cmd
                YTDLP_PYTHONPATH = str(target)
                YTDLP_VERSION = version
            print(f"yt-dlp aggiornato automaticamente: {version}", flush=True)
    except Exception as exc:
        print(f"Auto-update yt-dlp saltato: {exc}", flush=True)
    finally:
        YTDLP_UPDATE_DONE.set()


def ensure_ytdlp_fresh(wait_seconds: int = 120) -> None:
    """Al primo download aspetta l'auto-update (max 2 minuti)."""
    if YTDLP_AUTO_UPDATE and not YTDLP_UPDATE_DONE.is_set():
        YTDLP_UPDATE_DONE.wait(timeout=wait_seconds)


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
    restore_jobs()  # V10: recupera job/clip gia su disco
    threading.Thread(target=cleanup_old_jobs, daemon=True).start()
    threading.Thread(target=auto_update_ytdlp, daemon=True).start()
    print(f"ClipForge Cloud in ascolto su {HOST}:{PORT}, dati in {DATA_DIR}", flush=True)
    ClipForgeServer((HOST, PORT), Handler).serve_forever()


if __name__ == "__main__":
    main()
