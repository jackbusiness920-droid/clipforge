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

VIDEO_ID_RE = re.compile(r"^[A-Za-z0-9_-]{11}$")
SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9._-]+$")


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


INDEX_HTML = '<!doctype html>\n<html lang="it">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width,initial-scale=1">\n<title>ClipForge — Da un video lungo a Short pronti da pubblicare</title>\n<meta name="description" content="Incolla un link YouTube o carica un file: ClipForge trova i momenti forti e crea clip verticali 9:16 con facecam automatica e sottotitoli karaoke.">\n<style>\n:root{--bg:#07070d;--panel:#11111d;--panel2:#171728;--line:#262640;--text:#f6f6fb;--muted:#a7a7bd;--violet:#7c3aed;--violet2:#a855f7;--cyan:#22d3ee;--green:#34d399;--red:#fb7185;--yellow:#facc15;--radius:22px}\n*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;font-family:Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;background:var(--bg);color:var(--text);overflow-x:hidden}\nbody:before{content:"";position:fixed;inset:0;background:radial-gradient(900px 500px at 15% -5%,rgba(124,58,237,.35),transparent 60%),radial-gradient(800px 450px at 90% 0%,rgba(34,211,238,.18),transparent 60%),radial-gradient(700px 500px at 50% 110%,rgba(168,85,247,.16),transparent 60%);pointer-events:none;z-index:-1}\na{color:inherit}.wrap{max-width:1180px;margin:auto;padding:0 20px}\nnav{display:flex;align-items:center;justify-content:space-between;padding:20px 0;gap:16px}\n.logo{font-size:26px;font-weight:900;letter-spacing:-.5px}.logo span{background:linear-gradient(90deg,var(--violet2),var(--cyan));-webkit-background-clip:text;background-clip:text;color:transparent}\n.logo small{display:block;font-size:11px;letter-spacing:.22em;color:var(--muted);font-weight:700}\n.navlinks{display:flex;gap:22px;color:var(--muted);font-size:15px}.navlinks a{text-decoration:none}.navlinks a:hover{color:#fff}\n.badge{display:inline-flex;align-items:center;gap:8px;padding:7px 13px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.04);font-size:13px;color:#d9d9ea}\n.dot{width:8px;height:8px;border-radius:50%;background:var(--green);box-shadow:0 0 12px var(--green);animation:pulse 1.8s infinite}\n@keyframes pulse{50%{opacity:.45}}\n.hero{text-align:center;padding:54px 0 34px;animation:rise .7s ease both}\n@keyframes rise{from{opacity:0;transform:translateY(18px)}}\n.hero h1{font-size:clamp(38px,6.4vw,72px);line-height:1.02;letter-spacing:-2px;margin:20px auto 16px;max-width:900px}\n.hero h1 em{font-style:normal;background:linear-gradient(90deg,#c084fc,#22d3ee);-webkit-background-clip:text;background-clip:text;color:transparent}\n.hero p{color:var(--muted);font-size:clamp(16px,2.2vw,20px);line-height:1.55;max-width:760px;margin:auto}\n.pills{display:flex;flex-wrap:wrap;gap:9px;justify-content:center;margin-top:24px}\n.pill{padding:8px 14px;border:1px solid var(--line);border-radius:99px;background:rgba(255,255,255,.035);font-size:13.5px;color:#dedeee}\n.studio{background:linear-gradient(180deg,rgba(255,255,255,.055),rgba(255,255,255,.02));border:1px solid var(--line);border-radius:28px;padding:26px;box-shadow:0 30px 80px rgba(0,0,0,.45);backdrop-filter:blur(10px);animation:rise .7s .08s ease both}\n.studio h2{margin:0 0 4px;font-size:26px;letter-spacing:-.5px}.studio .sub{color:var(--muted);margin:0 0 18px;line-height:1.5}\n.server{display:flex;align-items:center;gap:10px;padding:12px 15px;border-radius:14px;border:1px solid var(--line);background:rgba(0,0,0,.25);font-size:14.5px;margin-bottom:18px}\n.server.ok{border-color:rgba(52,211,153,.45);color:#bbf7d0}.server.err{border-color:rgba(251,113,133,.5);color:#fecdd3}\n.tabs{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-bottom:16px}\n.tab{padding:14px;border-radius:16px;border:1px solid var(--line);background:rgba(255,255,255,.03);color:var(--muted);font-weight:750;cursor:pointer;font-size:15.5px;transition:.2s}\n.tab.active{background:linear-gradient(135deg,rgba(124,58,237,.35),rgba(34,211,238,.16));color:#fff;border-color:rgba(168,85,247,.65)}\nlabel{display:block;font-weight:700;margin:16px 0 7px;font-size:14.5px}\ninput[type=url],select{width:100%;padding:15px 16px;border-radius:14px;border:1px solid var(--line);background:#0b0b16;color:#fff;font-size:16px;outline:none;transition:.2s}\ninput[type=url]:focus,select:focus{border-color:var(--violet2);box-shadow:0 0 0 4px rgba(124,58,237,.22)}\n.drop{border:1.5px dashed #3d3d63;border-radius:18px;padding:26px;text-align:center;color:var(--muted);cursor:pointer;transition:.2s;background:rgba(255,255,255,.02)}\n.drop:hover,.drop.over{border-color:var(--cyan);color:#fff;background:rgba(34,211,238,.06)}\n.drop b{color:#fff;font-size:17px}.drop input{display:none}\n.thumb{display:none;gap:14px;align-items:center;margin-top:14px;padding:12px;border:1px solid var(--line);border-radius:16px;background:rgba(0,0,0,.25)}\n.thumb img{width:128px;aspect-ratio:16/9;object-fit:cover;border-radius:10px;background:#000}\n.thumb .meta{color:var(--muted);font-size:14px;line-height:1.45}.thumb b{color:#fff}\n.grid2{display:grid;grid-template-columns:1fr 1fr;gap:16px}\n.check{display:flex;gap:11px;align-items:flex-start;margin:18px 0;color:#dcdcec;line-height:1.45;font-size:14.5px;cursor:pointer}\n.check input{width:20px;height:20px;flex:none;accent-color:var(--violet);margin-top:1px}\n.cta{width:100%;padding:17px;border:0;border-radius:16px;background:linear-gradient(90deg,var(--violet),#9333ea 55%,#0891b2);color:#fff;font-size:18px;font-weight:850;cursor:pointer;box-shadow:0 14px 36px rgba(124,58,237,.38);transition:.2s}\n.cta:hover:not(:disabled){transform:translateY(-1px);box-shadow:0 18px 44px rgba(124,58,237,.5)}\n.cta:disabled{opacity:.55;cursor:wait}\n.progress{display:none;margin-top:22px;padding:18px;border:1px solid var(--line);border-radius:18px;background:rgba(0,0,0,.28)}\n.phases{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin-bottom:16px}\n.phase{text-align:center;color:#77778f;font-size:12.5px;font-weight:700}\n.phase i{display:flex;align-items:center;justify-content:center;width:38px;height:38px;margin:0 auto 7px;border-radius:50%;border:1.5px solid var(--line);font-style:normal;background:#10101c;transition:.3s}\n.phase.active{color:#fff}.phase.active i{border-color:var(--violet2);box-shadow:0 0 0 5px rgba(124,58,237,.2);animation:pulse 1.4s infinite}\n.phase.done{color:#bbf7d0}.phase.done i{border-color:var(--green);background:rgba(52,211,153,.14)}\n.bar{height:12px;background:#20203a;border-radius:99px;overflow:hidden}\n.bar i{display:block;height:100%;width:0;border-radius:99px;background:linear-gradient(90deg,var(--violet),var(--cyan));transition:width .6s ease;position:relative}\n.status{margin-top:13px;line-height:1.55;color:#e5e5f2;white-space:pre-wrap;word-break:break-word;font-size:15px}\n.status.err{color:#fecdd3}.status.ok{color:#bbf7d0}\n.results-head{display:none;align-items:center;justify-content:space-between;gap:14px;flex-wrap:wrap;margin:38px 0 16px}\n.results-head h2{margin:0;font-size:30px;letter-spacing:-.7px}\n.actions{display:flex;gap:10px;flex-wrap:wrap;align-items:center}\n.actions select{width:auto;padding:11px 13px;font-size:14px}\n.btn{display:inline-block;padding:12px 17px;border-radius:13px;border:1px solid var(--line);background:var(--panel2);color:#fff;text-decoration:none;font-weight:750;cursor:pointer;font-size:14.5px}\n.btn.primary{background:linear-gradient(90deg,var(--violet),#0891b2);border:0}\n.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(258px,1fr));gap:18px}\n.clip{background:linear-gradient(180deg,var(--panel2),var(--panel));border:1px solid var(--line);border-radius:20px;padding:13px;animation:rise .5s ease both;transition:.25s}\n.clip:hover{transform:translateY(-3px);border-color:#3b3b66}\n.clip video{width:100%;aspect-ratio:9/16;background:#000;border-radius:14px;display:block}\n.skel{aspect-ratio:9/16;border-radius:14px;background:linear-gradient(110deg,#151528 40%,#23233f 50%,#151528 60%);background-size:200% 100%;animation:shimmer 1.4s infinite}\n@keyframes shimmer{to{background-position:-200% 0}}\n.score-row{display:flex;justify-content:space-between;align-items:center;margin:13px 0 5px}\n.score{font-weight:900;font-size:19px}.score span{color:var(--yellow)}\n.rank{font-size:12px;font-weight:800;letter-spacing:.08em;color:#0b0b12;background:linear-gradient(90deg,#facc15,#f59e0b);padding:4px 9px;border-radius:99px}\n.clip h3{margin:6px 0 7px;font-size:16.5px;line-height:1.35}\n.meta{color:var(--muted);font-size:13.5px;line-height:1.55}\n.tags{color:#a5f3fc;font-size:13px;margin-top:7px;line-height:1.5;word-break:break-word}\n.clip .row{display:grid;grid-template-columns:1fr auto;gap:9px;margin-top:13px}\n.dl{display:block;text-align:center;padding:12px;border-radius:12px;background:linear-gradient(90deg,var(--violet),#7e22ce);color:#fff;text-decoration:none;font-weight:800}\n.copy{padding:12px 14px;border-radius:12px;border:1px solid var(--line);background:transparent;color:#fff;font-weight:700;cursor:pointer}\nsection.block{padding:64px 0 8px}\nsection.block h2{text-align:center;font-size:clamp(28px,4vw,42px);letter-spacing:-1px;margin:0 0 12px}\nsection.block .lead{text-align:center;color:var(--muted);max-width:680px;margin:0 auto 32px;line-height:1.6}\n.cards{display:grid;grid-template-columns:repeat(3,1fr);gap:17px}\n.card{background:var(--panel);border:1px solid var(--line);border-radius:20px;padding:24px}\n.card .ico{font-size:30px;margin-bottom:13px}.card h3{margin:0 0 8px;font-size:18px}.card p{color:var(--muted);line-height:1.6;margin:0;font-size:14.5px}\n.stepnum{font-size:13px;font-weight:900;letter-spacing:.14em;color:var(--cyan)}\n.plans{display:grid;grid-template-columns:1fr 1fr;gap:18px;max-width:860px;margin:auto}\n.plan{background:var(--panel);border:1px solid var(--line);border-radius:24px;padding:28px;position:relative}\n.plan.pro{border-color:rgba(168,85,247,.7);background:linear-gradient(180deg,rgba(124,58,237,.16),var(--panel));box-shadow:0 24px 60px rgba(124,58,237,.22)}\n.plan .tag{position:absolute;top:-13px;right:22px;background:linear-gradient(90deg,var(--violet2),var(--cyan));color:#fff;font-size:12px;font-weight:900;letter-spacing:.08em;padding:6px 12px;border-radius:99px}\n.plan h3{margin:0;font-size:21px}.price{font-size:42px;font-weight:900;margin:14px 0 4px}.price small{font-size:15px;color:var(--muted);font-weight:600}\n.plan ul{list-style:none;padding:0;margin:20px 0;color:#dcdcec;line-height:2;font-size:14.5px}\n.plan ul li:before{content:"✓ ";color:var(--green);font-weight:900}\n.plan .note{color:var(--muted);font-size:13.5px;line-height:1.55}\n.faq{max-width:820px;margin:auto}\ndetails{border:1px solid var(--line);border-radius:16px;padding:17px 20px;margin-bottom:11px;background:var(--panel)}\nsummary{font-weight:750;cursor:pointer}details p{color:var(--muted);line-height:1.65;margin:11px 0 0;font-size:14.5px}\nfooter{margin-top:72px;border-top:1px solid var(--line);padding:30px 0 44px;color:var(--muted);font-size:13.5px;line-height:1.7}\n.foot{display:flex;justify-content:space-between;gap:20px;flex-wrap:wrap}\n@media(max-width:760px){.navlinks{display:none}.grid2,.cards,.plans{grid-template-columns:1fr}.studio{padding:19px}.hero{padding-top:34px}.phases{grid-template-columns:repeat(4,1fr)}.phase{font-size:11px}.thumb img{width:96px}}\n@media(prefers-reduced-motion:reduce){*{animation:none!important;transition:none!important;scroll-behavior:auto!important}}\n</style>\n</head>\n<body>\n<div class="wrap">\n<nav>\n  <div class="logo">Clip<span>Forge</span><small>SHORTS AUTOMATICI</small></div>\n  <div class="navlinks"><a href="#studio">Crea clip</a><a href="#come">Come funziona</a><a href="#piani">Piani</a><a href="#faq">Domande</a></div>\n  <span class="badge"><span class="dot"></span> Server gratuito attivo</span>\n</nav>\n\n<header class="hero">\n  <span class="badge">⚡ Momenti forti · Facecam automatica · Karaoke parola per parola</span>\n  <h1>Da un video lungo a <em>Short pronti</em> da pubblicare.</h1>\n  <p>Incolla un link YouTube oppure carica un file. ClipForge analizza l\'audio, trova i momenti con più energia, inquadra lo streamer e brucia i sottotitoli karaoke: le clip compaiono una alla volta, appena pronte.</p>\n  <div class="pills"><span class="pill">Nessun limite di durata</span><span class="pill">Tutte le clip trovate</span><span class="pill">Verticale 9:16</span><span class="pill">Hook max 4 parole</span><span class="pill">Titoli suggeriti</span></div>\n</header>\n\n<main class="studio" id="studio">\n  <h2>Crea le tue clip</h2>\n  <p class="sub">Due modi per iniziare. Con il link hai anche i sottotitoli karaoke; con il file caricato il download non può essere bloccato da YouTube.</p>\n  <div id="server" class="server">⏳ Controllo server…</div>\n\n  <div class="tabs" role="tablist">\n    <button class="tab active" id="tab-link" type="button">🔗 Link YouTube</button>\n    <button class="tab" id="tab-file" type="button">📁 Carica file video</button>\n  </div>\n\n  <div id="pane-link">\n    <label for="url">Link YouTube</label>\n    <input id="url" type="url" inputmode="url" placeholder="https://www.youtube.com/watch?v=…" autocomplete="off">\n    <div class="thumb" id="thumb"><img id="thumbimg" alt="Anteprima video"><div class="meta"><b>Video riconosciuto</b><br><span id="thumbmeta"></span></div></div>\n  </div>\n\n  <div id="pane-file" style="display:none">\n    <label>File video</label>\n    <div class="drop" id="drop"><b>Trascina qui il video</b><br>oppure tocca per sceglierlo · MP4, WebM, MKV, MOV<br><span id="filename"></span><input id="file" type="file" accept="video/mp4,video/webm,video/x-matroska,video/quicktime,.mkv,.mov,.m4v"></div>\n    <p class="meta" style="margin-top:9px">Nota onesta: con il file caricato non ci sono sottotitoli karaoke, perché mancano i sottotitoli YouTube.</p>\n  </div>\n\n  <div class="grid2">\n    <div><label for="layout">Layout clip</label><select id="layout">\n      <option value="split" selected>Streamer sopra (facecam automatica) / gameplay sotto</option>\n      <option value="blur">Video intero con sfondo sfocato</option>\n      <option value="crop">Riempimento verticale</option></select></div>\n    <div><label for="sublang">Lingua sottotitoli karaoke</label><select id="sublang">\n      <option value="it" selected>Italiano (tradotti dall\'inglese)</option>\n      <option value="en">Inglese (originali)</option>\n      <option value="auto">Automatico (originale se disponibile)</option></select></div>\n  </div>\n\n  <label class="check"><input id="rights" type="checkbox"><span>Confermo che il video è mio oppure ho il permesso di usarlo. Clip di streamer altrui possono avere problemi di copyright e monetizzazione.</span></label>\n  <button class="cta" id="go" type="button">✨ Crea le clip</button>\n\n  <div class="progress" id="progress">\n    <div class="phases">\n      <div class="phase" data-phase="download"><i>⬇</i>Download</div>\n      <div class="phase" data-phase="analyze"><i>🎧</i>Analisi</div>\n      <div class="phase" data-phase="facecam"><i>🎥</i>Facecam</div>\n      <div class="phase" data-phase="render"><i>🎬</i>Rendering</div>\n    </div>\n    <div class="bar"><i id="bar"></i></div>\n    <div class="status" id="status"></div>\n  </div>\n</main>\n\n<div class="results-head" id="results-head">\n  <h2 id="rt">Le tue clip</h2>\n  <div class="actions">\n    <select id="sort" aria-label="Ordina clip"><option value="score">Ordina: punteggio</option><option value="time">Ordina: momento nel video</option></select>\n    <a class="btn primary" id="zip" href="#" download>⬇ Scarica tutte (ZIP)</a>\n  </div>\n</div>\n<div id="results" class="grid"></div>\n\n<section class="block" id="come">\n  <h2>Come funziona</h2>\n  <p class="lead">Nessuna installazione, nessuna configurazione: il lavoro pesante lo fa il server.</p>\n  <div class="cards">\n    <div class="card"><div class="stepnum">PASSO 1</div><div class="ico">🔗</div><h3>Incolla o carica</h3><p>Link YouTube per avere anche il karaoke, oppure file video se YouTube blocca il download dal server.</p></div>\n    <div class="card"><div class="stepnum">PASSO 2</div><div class="ico">🧠</div><h3>Trova i momenti forti</h3><p>Picchi di reazione, salti di energia, contrasto con il contesto e densità del parlato: ogni clip ha uno score e il motivo della scelta.</p></div>\n    <div class="card"><div class="stepnum">PASSO 3</div><div class="ico">📱</div><h3>Scarica gli Short</h3><p>Clip verticali 720×1280 con streamer inquadrato automaticamente, sottotitoli fissi in basso e titoli hook pronti da copiare.</p></div>\n  </div>\n</section>\n\n<section class="block">\n  <h2>Perché ClipForge</h2>\n  <p class="lead">Pensato per chi clippa streaming e vuole pubblicare in fretta, senza montare a mano.</p>\n  <div class="cards">\n    <div class="card"><div class="ico">🎥</div><h3>Facecam tracker</h3><p>Ogni streamer mette la facecam dove vuole: ClipForge la cerca da solo nel video e mette la reazione vera nella parte superiore.</p></div>\n    <div class="card"><div class="ico">🎤</div><h3>Karaoke che trattiene</h3><p>Massimo 4 parole per blocco, posizione fissa, parola pronunciata evidenziata: cambio rapido per più hook fin dal primo secondo.</p></div>\n    <div class="card"><div class="ico">⚡</div><h3>Clip progressive</h3><p>Non aspetti la fine di tutto: la prima clip compare appena è pronta e la puoi già guardare e scaricare.</p></div>\n  </div>\n</section>\n\n<section class="block" id="piani">\n  <h2>Piani</h2>\n  <p class="lead">Oggi ClipForge è gratuito in fase di prova. Il Premium arriverà con il lancio commerciale: niente pagamenti finti, qui vedi solo cosa conterrà.</p>\n  <div class="plans">\n    <div class="plan"><h3>Free</h3><div class="price">€0</div><p class="note">Per provare e clippare i tuoi video.</p>\n      <ul><li>Link YouTube e upload file</li><li>Tutte le clip dei momenti forti</li><li>Facecam automatica e karaoke</li><li>Server gratuito (può essere lento)</li></ul>\n      <a class="btn" href="#studio">Inizia gratis</a></div>\n    <div class="plan pro"><span class="tag">IN ARRIVO</span><h3>Premium</h3><div class="price">Presto</div><p class="note">Per chi pubblica ogni giorno e vuole velocità vera.</p>\n      <ul><li>Server veloce, niente attese lunghe</li><li>Download affidabile senza blocchi</li><li>Priorità in coda</li><li>Pubblicazione e programmazione (roadmap)</li></ul>\n      <p class="note">Il Premium non è ancora acquistabile: verrà attivato con pagamenti veri e un maggiorenne responsabile.</p></div>\n  </div>\n</section>\n\n<section class="block" id="faq">\n  <h2>Domande frequenti</h2>\n  <p class="lead">Le risposte oneste, senza promesse impossibili.</p>\n  <div class="faq">\n    <details><summary>Funziona con qualsiasi video?</summary><p>Con i video pubblici normali sì, quando YouTube non blocca l\'indirizzo del server. Video privati, con restrizioni di età/regione, rimossi o live in corso possono essere impossibili da scaricare per chiunque: in quel caso carica il file video, che funziona sempre.</p></details>\n    <details><summary>Quanto ci mette?</summary><p>Dipende da durata e numero di clip. Sul server gratuito un video lungo può richiedere molto tempo, ma le clip compaiono una alla volta appena pronte: scaricale subito, perché sul server gratuito restano circa 24 ore.</p></details>\n    <details><summary>Posso pubblicare clip di altri streamer?</summary><p>Solo con permesso o con una trasformazione reale del contenuto. Altrimenti rischi reclami copyright, contenuti riutilizzati e niente monetizzazione.</p></details>\n    <details><summary>Se chiudo la pagina perdo il lavoro?</summary><p>No: riaprendo ClipForge sullo stesso dispositivo, il lavoro in corso viene recuperato automaticamente finché il server non si riavvia.</p></details>\n  </div>\n</section>\n\n<footer><div class="foot">\n  <div><b style="color:#fff">ClipForge</b> — clip automatiche da streaming.<br>Usa solo video tuoi o con permesso del proprietario.</div>\n  <div>Server gratuito di prova · Clip disponibili circa 24 ore<br>Premium, live e pubblicazione automatica: roadmap, non ancora attivi.</div>\n</div></footer>\n</div>\n\n<script>\nconst $=i=>document.getElementById(i);\nconst fmt=s=>{s=Math.max(0,Math.round(s||0));const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return (h?h+":":"")+String(m).padStart(2,"0")+":"+String(x).padStart(2,"0")};\nconst esc=s=>String(s??"").replace(/[&<>"\']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",\'"\':"&quot;","\'":"&#39;"}[c]));\nlet mode="link",timer=null,started=0,currentJob=null,allClips=[],pollFails=0;\nfunction setMode(m){mode=m;$("tab-link").classList.toggle("active",m==="link");$("tab-file").classList.toggle("active",m==="file");$("pane-link").style.display=m==="link"?"block":"none";$("pane-file").style.display=m==="file"?"block":"none"}\n$("tab-link").onclick=()=>setMode("link");$("tab-file").onclick=()=>setMode("file");\nconst drop=$("drop"),fileInput=$("file");\ndrop.onclick=()=>fileInput.click();\n["dragover","dragenter"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.add("over")}));\n["dragleave","drop"].forEach(e=>drop.addEventListener(e,ev=>{ev.preventDefault();drop.classList.remove("over")}));\ndrop.addEventListener("drop",ev=>{const f=ev.dataTransfer.files[0];if(f){fileInput.files=ev.dataTransfer.files;showFile()}});\nfileInput.onchange=showFile;\nfunction showFile(){const f=fileInput.files[0];$("filename").textContent=f?("✓ "+f.name+" ("+Math.round(f.size/1048576)+" MB)"):""}\nfunction videoId(url){const m=String(url).match(/(?:youtube\\.com\\/(?:watch\\?v=|shorts\\/|live\\/|embed\\/)|youtu\\.be\\/)([A-Za-z0-9_-]{11})/);return m?m[1]:null}\n$("url").addEventListener("input",()=>{const id=videoId($("url").value);if(id){$("thumb").style.display="flex";$("thumbimg").src="https://i.ytimg.com/vi/"+id+"/hqdefault.jpg";$("thumbmeta").textContent="ID video: "+id+" · layout e lingua si scelgono qui sotto."}else $("thumb").style.display="none"});\nasync function check(){try{const r=await fetch("/health",{cache:"no-store"}),d=await r.json();if(!r.ok||!d.ok)throw Error("HTTP "+r.status);\n$("server").className="server ok";$("server").textContent="✅ Server collegato e pronto · versione "+(d.version||"")+" · nessun limite di durata"}\ncatch(e){$("server").className="server err";$("server").textContent="❌ Server non raggiungibile. Se si sta svegliando dal piano gratuito può servire circa un minuto: ricarica la pagina."}}\ncheck();\nfunction phaseFor(j){const m=(j.message||"").toLowerCase();\nif(j.status==="done")return 4;if(j.status==="rendering")return 3;\nif(m.includes("facecam"))return 2;if(j.status==="analyzing")return 1;return 0}\nfunction paintPhases(j){const p=phaseFor(j);document.querySelectorAll(".phase").forEach((el,i)=>{el.classList.toggle("done",i<p);el.classList.toggle("active",i===p&&j.status!=="done")})}\nfunction st(t,c){$("progress").style.display="block";const e=$("status");e.className="status "+(c||"");e.textContent=t}\nfunction prog(p){$("progress").style.display="block";$("bar").style.width=Math.max(0,Math.min(100,p||0))+"%"}\nfunction skeletons(n){$("results-head").style.display="flex";$("rt").textContent="Sto creando le tue clip…";\n$("results").innerHTML=Array.from({length:n||3},()=>\'<div class="clip"><div class="skel"></div><div class="meta" style="margin-top:12px">Rendering in corso…</div></div>\').join("")}\nfunction clipCard(c,i){const rs=Array.isArray(c.reasons)?c.reasons.join(" · "):"";\nconst title=c.title||("Momento forte #"+(i+1));\nreturn \'<article class="clip"><video controls preload="none" playsinline src="\'+esc(c.download_url)+\'?inline=1"></video>\'\n+\'<div class="score-row"><div class="score">Score <span>\'+esc(c.score)+\'</span></div>\'+(i===0?\'<span class="rank">TOP CLIP</span>\':"")+\'</div>\'\n+\'<h3>\'+esc(title)+\'</h3>\'\n+\'<div class="meta">Momento forte a \'+fmt(c.peak_time)+\' · clip \'+fmt(c.start)+\'–\'+fmt(c.end)+\' · \'+Math.round(c.duration||0)+\'s\'\n+(c.subtitles_burned?\'<br>🎤 Sottotitoli karaoke inclusi\'+(c.subtitles_lang?" ("+esc(String(c.subtitles_lang).toUpperCase())+")":"")+(c.subtitles_fallback?" — lingua di riserva":""):"")\n+(c.facecam_detected?\'<br>🎥 Facecam trovata automaticamente\':(c.layout_used==="blur"&&c.facecam_detected===false?\'<br>Facecam non trovata: layout sfocato\':""))\n+(rs?\'<br>\'+esc(rs):"")+\'</div>\'\n+(c.hashtags?\'<div class="tags">\'+esc(c.hashtags)+\'</div>\':"")\n+\'<div class="row"><a class="dl" href="\'+esc(c.download_url)+\'" download>Scarica MP4</a>\'\n+\'<button class="copy" type="button" data-copy="\'+esc(title+(c.hashtags?" "+c.hashtags:""))+\'">Copia titolo</button></div></article>\'}\nfunction renderClips(){const sorted=[...allClips].sort((a,b)=>$("sort").value==="time"?(a.peak_time-b.peak_time):(b.score-a.score));\n$("results").innerHTML=sorted.map(clipCard).join("");\ndocument.querySelectorAll("[data-copy]").forEach(b=>b.onclick=async()=>{try{await navigator.clipboard.writeText(b.dataset.copy);b.textContent="Copiato ✓"}catch(e){b.textContent="Copia non riuscita"}setTimeout(()=>b.textContent="Copia titolo",1800)})}\n$("sort").onchange=renderClips;\nfunction show(j,partial){allClips=j.clips||[];$("results-head").style.display="flex";\n$("rt").textContent=partial?allClips.length+" clip già pronte (altre in arrivo…)":allClips.length+" clip trovate";\n$("zip").href="/api/jobs/"+j.id+"/download.zip";renderClips()}\nfunction finishBtn(){$("go").disabled=false;$("go").textContent="✨ Crea le clip"}\nasync function poll(id){try{const r=await fetch("/api/jobs/"+id,{cache:"no-store"}),d=await r.json();\nif(r.status===404){clearInterval(timer);finishBtn();localStorage.removeItem("clipforge_job");\nst("⚠️ Il server gratuito si è riavviato e questo lavoro è andato perso. Rimetti il video: le clip già scaricate restano sul tuo dispositivo.","err");return}\nif(!r.ok||!d.ok)throw Error(d.error||("HTTP "+r.status));\npollFails=0;const j=d.job,el=Math.round((Date.now()-started)/1000);prog(j.progress);paintPhases(j);\nif(j.clips&&j.clips.length)show(j,j.status!=="done");\nif(j.status==="done"){clearInterval(timer);finishBtn();prog(100);\nst("✅ Fatto: "+j.clips.length+" clip pronte. Scaricale ora (anche tutte insieme in ZIP): sul server gratuito restano circa 24 ore.","ok");\n$("results-head").scrollIntoView({behavior:"smooth"});return}\nif(j.status==="error"){clearInterval(timer);finishBtn();localStorage.removeItem("clipforge_job");st("❌ "+(j.error||j.message),"err");return}\nst("⏳ "+j.message+" · "+j.progress+"% · tempo trascorso "+fmt(el)+"\\nPuoi lasciare la pagina aperta: le clip pronte compaiono qui sotto e puoi scaricarle subito.")}\ncatch(e){pollFails++;st("⚠️ Connessione momentaneamente persa. Riprovo automaticamente… ("+pollFails+")")}}\nfunction startPolling(id,createdAt){currentJob=id;started=createdAt||Date.now();\nlocalStorage.setItem("clipforge_job",JSON.stringify({id:id,started:started}));\nclearInterval(timer);timer=setInterval(()=>poll(id),3000);poll(id)}\n$("go").onclick=async()=>{const url=$("url").value.trim();const file=fileInput.files[0];\nif(mode==="link"&&!videoId(url))return st("Incolla un link YouTube valido, oppure passa alla scheda Carica file.","err");\nif(mode==="file"&&!file)return st("Scegli o trascina un file video.","err");\nif(!$("rights").checked)return st("Conferma che il video è tuo o che hai il permesso di usarlo.","err");\n$("go").disabled=true;$("go").textContent="Lavoro in corso…";allClips=[];skeletons(3);prog(2);paintPhases({status:"downloading",message:""});\ntry{let d;\nif(mode==="file"){st("Carico il file sul server… 0%");d=await new Promise((res,rej)=>{const x=new XMLHttpRequest();\nx.open("POST","/api/jobs/upload?layout="+encodeURIComponent($("layout").value)+"&sublang="+encodeURIComponent($("sublang").value)+"&rights=1&filename="+encodeURIComponent(file.name));\nx.upload.onprogress=e=>{if(e.lengthComputable){const p=Math.round(100*e.loaded/e.total);prog(Math.max(2,p/3));st("Carico il file sul server… "+p+"%")}};\nx.onload=()=>{try{const j=JSON.parse(x.responseText);if(x.status>=200&&x.status<300&&j.ok)res(j);else rej(Error(j.error||("HTTP "+x.status)))}catch(e){rej(Error("HTTP "+x.status))}};\nx.onerror=()=>rej(Error("Connessione persa durante il caricamento del file."));x.send(file)})}\nelse{st("Invio il link al server…");const r=await fetch("/api/jobs",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({url:url,rights_confirmed:true,layout:$("layout").value,sub_lang:$("sublang").value})});\nd=await r.json();if(!r.ok||!d.ok)throw Error(d.error||("HTTP "+r.status))}\nst("⏳ Lavoro avviato. Scarico e analizzo il video…");startPolling(d.job.id)}\ncatch(e){finishBtn();$("results").innerHTML="";$("results-head").style.display="none";st("❌ "+e.message,"err")}};\n// Recupero lavoro dopo chiusura/ricarica pagina (stesso dispositivo).\ntry{const saved=JSON.parse(localStorage.getItem("clipforge_job")||"null");\nif(saved&&saved.id&&Date.now()-saved.started<24*3600*1000){$("go").disabled=true;$("go").textContent="Lavoro in corso…";skeletons(3);st("↩️ Ho ritrovato il tuo lavoro: controllo a che punto è…");startPolling(saved.id,saved.started)}\nelse localStorage.removeItem("clipforge_job")}catch(e){}\n</script>\n</body>\n</html>\n'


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
            "clips": self.clips,
            "layout": self.layout,
            "sub_lang": self.sub_lang,
            "sub_lang_used": self.sub_lang_used,
            "sub_fallback": self.sub_fallback,
            "source_type": self.source_type,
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
        data.update({"url": job.url, "video_id": job.video_id})
        tmp = workdir / "job.json.tmp"
        tmp.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        os.replace(tmp, workdir / "job.json")
    except OSError:
        pass


def load_job_from_disk(job_id: str) -> Job | None:
    try:
        data = json.loads((_job_dir(job_id) / "job.json").read_text(encoding="utf-8"))
    except Exception:
        return None
    job = Job(
        id=data["id"], video_id=data.get("video_id", ""), url=data.get("url", ""),
        layout=data.get("layout", "blur"), sub_lang=data.get("sub_lang", "it"),
        sub_lang_used=data.get("sub_lang_used"),
        sub_fallback=bool(data.get("sub_fallback")),
        source_type=data.get("source_type", "youtube"),
        status=data.get("status", "error"), progress=int(data.get("progress", 0)),
        message=data.get("message", ""), error=data.get("error"),
        clips=data.get("clips", []),
        created_at=float(data.get("created_at", time.time())),
        updated_at=float(data.get("updated_at", time.time())),
    )
    # Clip i cui file non esistono piu (filesystem effimero) vanno tolte.
    job.clips = [c for c in job.clips if (_job_dir(job_id) / c.get("filename", "")).is_file()]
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
    return subprocess.run(
        command,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
        check=False,
    )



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

    # V6 no-cookie: prima tentativi SENZA cookie con PO token provider
    # locale (bgutil su 127.0.0.1:4416, client mweb) e client default.
    # I cookie (se presenti) sono l'ultima risorsa: così quelli scaduti
    # non avvelenano i primi tentativi e quelli validi durano di più.
    # Nota onesta: il PO token NON garantisce di superare il muro IP
    # datacenter ("Sign in to confirm you're not a bot"); in quel caso
    # resta il caricamento diretto del file dal sito.
    base = [part for part in command]
    if cookies_file is not None:
        cookie_args = ["--cookies", str(cookies_file)]
        base = [part for part in base if part not in cookie_args]
        # rimuove anche il valore rimasto se l'ordine differiva
        base = [part for part in base if part != str(cookies_file)]
    else:
        cookie_args = []
    strategies: list[list[str]] = [
        ["--extractor-args", "youtube:player_client=default,mweb"],
        [],
        ["--extractor-args", "youtube:player_client=tv_samsung,visionos,web_embedded"],
    ]
    if cookie_args:
        strategies += [
            cookie_args + ["--extractor-args", "youtube:player_client=default,mweb"],
            cookie_args,
        ]
    ensure_pot_provider()
    result = None
    success_extra: list[str] = []
    # V10: secondo giro completo solo per errori transitori (429/rete),
    # con pausa: YouTube limita a ondate e spesso il retry passa.
    for pass_index in range(2):
     for index, extra in enumerate(strategies):
         if index:
             set_job(
                 job,
                 "downloading",
                 10 + index * 2,
                 "YouTube sta limitando il server: riprovo con un altro metodo",
             )
             for old in workdir.glob("source.*"):
                 old.unlink(missing_ok=True)
         attempt = base[:-1] + extra + [base[-1]]
         result = run(attempt)
         if result.returncode == 0:
             success_extra = extra
             # V8: yt-dlp ha riscritto la copia cookie con i valori ruotati
             # da YouTube: conservala, altrimenti il prossimo job riparte
             # da valori gia morti.
             if cookies_file is not None and "--cookies" in attempt:
                 _persist_cookies(cookies_file)
             break
         # Errori definitivi: inutile riprovare con altri client.
         lowered = result.stdout.lower()
         if any(
             marker in lowered
             for marker in (
                 "private video",
                 "video unavailable",
                 "this video is not available",
                 "removed by the uploader",
             )
         ):
             break
     if result is not None and result.returncode == 0:
        break
     lowered = (result.stdout if result else '').lower()
     if pass_index == 0 and not any(m in lowered for m in ('private video','video unavailable','removed by the uploader')):
        set_job(job, 'downloading', 16, 'YouTube sta limitando il server: aspetto e riprovo')
        time.sleep(8)
    if result is None or result.returncode != 0:
        tail = "\n".join((result.stdout if result else "").strip().splitlines()[-10:])
        raise RuntimeError(
            "Download non riuscito. Possibili cause: video privato, restrizioni "
            "di età/regione, live in corso, video troppo lungo oppure YouTube "
            f"sta bloccando l'IP del server. In quel caso carica il file video "
            f"direttamente dal sito (funziona sempre).\n{tail[-1500:]}"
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
    for lang_index, lang in enumerate(order):
        if _words_for_lang(workdir, lang):
            _record_sub_lang(job, lang, order)
            return
        for pattern in _sub_patterns(lang):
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
                    result = run(command, timeout=300)
                    output = result.stdout or ""
                except Exception:
                    output = ""
                if cookies_file is not None and "--cookies" in auth_extra:
                    _persist_cookies(cookies_file)
                if _words_for_lang(workdir, lang):
                    _record_sub_lang(job, lang, order)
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
    """Restituisce RMS e zero-crossing rate per bucket da 0,5 secondi."""
    with wave.open(str(wav_path), "rb") as wav:
        rate = wav.getframerate()
        channels = wav.getnchannels()
        width = wav.getsampwidth()
        frames = wav.readframes(wav.getnframes())
    if width != 2:
        raise RuntimeError("Formato audio non supportato per l'analisi.")
    samples = array.array("h")
    samples.frombytes(frames)
    if channels > 1:
        samples = samples[::channels]

    bucket = max(1, int(rate * bucket_seconds))
    rms: list[float] = []
    zcr: list[float] = []
    for start in range(0, len(samples), bucket):
        chunk = samples[start : start + bucket]
        if not chunk:
            continue
        energy = math.sqrt(sum(int(s) * int(s) for s in chunk) / len(chunk)) / 32768.0
        crossings = sum(
            1 for a, b in zip(chunk, chunk[1:]) if (a < 0 <= b) or (b < 0 <= a)
        )
        rms.append(energy)
        zcr.append(crossings / max(1, len(chunk)))
    return rms, zcr


def mean(values: list[float]) -> float:
    return sum(values) / len(values) if values else 0.0


def percentile(values: list[float], pct: float) -> float:
    if not values:
        return 0.0
    ordered = sorted(values)
    index = min(len(ordered) - 1, max(0, int(round((pct / 100) * (len(ordered) - 1)))))
    return ordered[index]


def choose_moments(
    rms: list[float], zcr: list[float], duration: float, max_clips: int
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
    scale = max(0.01, p90 - median)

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
        peak_score = max(0.0, min(1.0, (value - median) / scale))
        jump_score = max(0.0, min(1.0, (value - before_mean) / scale))
        contrast_score = max(0.0, min(1.0, (value - around_mean) / scale))
        voice_score = max(0.0, min(1.0, (zcr[i] / 0.18))) * min(1.0, value / max(0.02, p90))
        silence_penalty = 0.35 if value < median * 0.45 else 0.0
        edge_penalty = 0.25 if duration > 30 and (t < 3 or t > duration - 3) else 0.0
        raw = (
            0.42 * peak_score
            + 0.28 * jump_score
            + 0.18 * contrast_score
            + 0.12 * voice_score
            - silence_penalty
            - edge_penalty
        )
        reasons: list[str] = []
        if peak_score > 0.55:
            reasons.append("picco di reazione")
        if jump_score > 0.45:
            reasons.append("salto improvviso di energia")
        if contrast_score > 0.4:
            reasons.append("momento molto più intenso del contesto")
        if voice_score > 0.55:
            reasons.append("parlato/reazione densa")
        if not reasons:
            reasons.append("energia sopra la media del video")
        scored.append(
            {
                "peak_time": round(t, 2),
                "score": int(round(max(0.0, min(1.0, raw)) * 100)),
                "reasons": reasons,
            }
        )

    # Prendi i picchi migliori, evitando clip sovrapposte o troppo vicine.
    chosen: list[dict[str, Any]] = []
    ranked = sorted(scored, key=lambda x: x["score"], reverse=True)
    for candidate in ranked:
        # Restituisci tutti i momenti sopra soglia qualità, senza tetto
        # artificiale basso; se nessuno supera la soglia, tieni solo il migliore.
        if candidate["score"] < MIN_CLIP_SCORE and chosen:
            break
        peak = candidate["peak_time"]
        if any(abs(peak - c["peak_time"]) < 35 for c in chosen):
            continue
        start = max(0.0, peak - 12)
        end = min(duration, peak + 18)
        # Clip troppo corte a inizio/fine video: allargale se possibile.
        if end - start < 20:
            end = min(duration, start + 25)
            start = max(0.0, end - 25)
        if end - start < 8:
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
    return sorted(chosen, key=lambda x: x["score"], reverse=True)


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
    if seen < 3 or seen < 0.2 * sampled_frames:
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
    }


def detect_facecam(source: Path, duration: float) -> dict[str, Any] | None:
    """Campiona frame e cerca la facecam fissa con Haar cascade (OpenCV).

    Senza cv2 o senza volto stabile restituisce None: il chiamante usa
    il layout blur invece di ritagliare gameplay a caso.
    """
    try:
        import cv2
    except Exception:
        return None
    try:
        cascade_path = str(Path(cv2.data.haarcascades) / "haarcascade_frontalface_default.xml")
        cascade = cv2.CascadeClassifier(cascade_path)
        if cascade.empty():
            return None
        capture = cv2.VideoCapture(str(source))
        if not capture.isOpened():
            return None
        interval = max(20.0, duration / 40.0) if duration > 0 else 20.0
        times = []
        t = min(5.0, duration / 2) if duration > 0 else 0.0
        while t < duration and len(times) < 40:
            times.append(t)
            t += interval
        if not times:
            times = [0.0]
        detections: list[tuple[int, float, float, float, float]] = []
        sampled = 0
        for frame_idx, moment in enumerate(times):
            capture.set(cv2.CAP_PROP_POS_MSEC, moment * 1000)
            ok, frame = capture.read()
            if not ok or frame is None:
                continue
            sampled += 1
            height, width = frame.shape[:2]
            scale = 640 / width if width > 640 else 1.0
            small = cv2.resize(frame, (int(width * scale), int(height * scale))) if scale < 1 else frame
            gray = cv2.equalizeHist(cv2.cvtColor(small, cv2.COLOR_BGR2GRAY))
            faces = cascade.detectMultiScale(
                gray, scaleFactor=1.1, minNeighbors=5, minSize=(28, 28)
            )
            sh, sw = gray.shape[:2]
            for fx, fy, fw, fh in faces:
                detections.append(
                    (frame_idx, fx / sw, fy / sh, fw / sw, fh / sh)
                )
        capture.release()
        if sampled == 0:
            return None
        return cluster_face_detections(detections, sampled)
    except Exception:
        return None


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


def render_clip(
    source: Path,
    moment: dict[str, Any],
    subtitle_words: list[tuple[float, float, str]],
    layout: str,
    out_path: Path,
    workdir: Path,
    facecam: dict[str, Any] | None = None,
) -> tuple[bool, str]:
    # Split senza facecam rilevata: meglio blur che gameplay tagliato sopra.
    effective_layout = layout
    if layout == "split" and not facecam:
        effective_layout = "blur"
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
        str(out_path),
    ]
    result = run(command, timeout=1800)
    if result.returncode != 0 or not out_path.exists():
        tail = "\n".join(result.stdout.strip().splitlines()[-8:])
        raise RuntimeError(f"Rendering clip non riuscito.\n{tail[-1200:]}")
    return has_subs, effective_layout



def suggest_title(moment: dict[str, Any], words: list[tuple[float, float, str]]) -> tuple[str, str]:
    """Titolo hook + hashtag dalla frase detta vicino al picco."""
    peak = float(moment.get("peak_time", 0))
    near = [w for w in words if peak - 4 <= w[0] <= peak + 7]
    phrase = " ".join(w[2] for w in near).strip(" .!?")
    phrase = re.sub(r"\s+", " ", phrase)
    if len(phrase) > 64:
        phrase = phrase[:64].rsplit(" ", 1)[0] + "…"
    reasons = " ".join(moment.get("reasons", []))
    if phrase and len(phrase.split()) >= 3:
        title = f'"{phrase[0].upper() + phrase[1:]}" 😱'
    elif "salto" in reasons:
        title = "Non si aspettava questo momento 😱"
    elif "picco" in reasons:
        title = "La reazione più forte del video 🔥"
    else:
        title = "Questo momento andava clippato 🔥"
    return title, "#shorts #clip #streaming #gaming #viral"


def process_job(job: Job) -> None:
    workdir = DATA_DIR / "jobs" / job.id
    workdir.mkdir(parents=True, exist_ok=True)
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
        if MAX_DURATION > 0 and duration > MAX_DURATION:
            raise RuntimeError("Video troppo lungo per il limite impostato sul server.")

        set_job(job, "analyzing", 45, "Analizzo audio e cerco i momenti migliori")
        wav_path = workdir / "audio.wav"
        extract_wav(source, wav_path)
        rms, zcr = rms_series(wav_path)
        moments = choose_moments(rms, zcr, duration, MAX_CLIPS)
        if not moments:
            raise RuntimeError("Nessun momento utilizzabile trovato nel video.")

        subtitle_words, used_lang = load_subtitle_words_with_lang(workdir, job.sub_lang)
        with JOBS_LOCK:
            if job.sub_lang_used is None:
                job.sub_lang_used = used_lang
                job.sub_fallback = bool(
                    used_lang and used_lang != _sub_lang_order(job.sub_lang)[0]
                )

        facecam = None
        if job.layout == "split":
            set_job(job, "analyzing", 58, "Cerco la facecam dello streamer nel video")
            facecam = detect_facecam(source, duration)

        note = ""
        if job.layout == "split" and not facecam:
            note = " (facecam non trovata: uso layout sfocato)"
        set_job(job, "rendering", 65, f"Creo {len(moments)} clip verticali{note}")
        clips: list[dict[str, Any]] = []
        for index, moment in enumerate(moments, start=1):
            filename = f"clip-{index}-score-{moment['score']}.mp4"
            out_path = workdir / filename
            subtitles_burned, layout_used = render_clip(
                source, moment, subtitle_words, job.layout, out_path, workdir, facecam
            )
            title, hashtags = suggest_title(moment, subtitle_words)
            clips.append(
                {
                    **moment,
                    "title": title,
                    "hashtags": hashtags,
                    "filename": filename,
                    "download_url": f"/api/jobs/{job.id}/files/{filename}",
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
                }
            )
            with JOBS_LOCK:
                job.clips = list(clips)
            save_job(job)
            set_job(
                job,
                "rendering",
                65 + int(30 * index / len(moments)),
                f"Clip {index} di {len(moments)} pronta",
            )

        with JOBS_LOCK:
            job.clips = clips
        set_job(job, "done", 100, "Clip pronte")
        # Il sorgente e l'audio non servono più: risparmia spazio sul server.
        for temporary in [source, wav_path]:
            temporary.unlink(missing_ok=True)
    except Exception as exc:  # il job deve riportare l'errore, non far cadere il server
        with JOBS_LOCK:
            job.error = str(exc)
        set_job(job, "error", 100, "Qualcosa è andato storto")


def cleanup_old_jobs() -> None:
    while True:
        time.sleep(3600)
        cutoff = time.time() - JOB_TTL_SECONDS
        with JOBS_LOCK:
            old = [job_id for job_id, job in JOBS.items() if job.created_at < cutoff]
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
        self.send_header("Access-Control-Allow-Headers", "Content-Type, X-API-Key")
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
            return len(hits) > RATE_LIMIT_PER_HOUR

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
                    "version": "v10-complete",
                    "features": ["facecam-tracker","karaoke","upload","zip-download","job-recovery","titles"],
                    "pot_provider": POT_PROVIDER_OK,
                    "yt_dlp": shutil.which("yt-dlp") is not None,
                    "ffmpeg": shutil.which("ffmpeg") is not None,
                    "auth_required": bool(API_KEY),
                "max_duration_seconds": MAX_DURATION,
                "max_clips": MAX_CLIPS,
                "min_clip_score": MIN_CLIP_SCORE,
                },
            )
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


        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/download\.zip", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            workdir = DATA_DIR / "jobs" / match.group(1)
            clips = sorted(workdir.glob("clip-*.mp4"))
            if not clips:
                self.json_response(404, {"ok": False, "error": "Nessuna clip pronta da scaricare."})
                return
            # ZIP in streaming su disco temporaneo: niente RAM per clip grandi.
            zip_path = workdir / "clipforge-clips.zip"
            try:
                with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_STORED) as zf:
                    for clip in clips:
                        zf.write(clip, arcname=clip.name)
                size = zip_path.stat().st_size
                self.send_response(200)
                self.cors()
                self.send_header("Content-Type", "application/zip")
                self.send_header("Content-Length", str(size))
                self.send_header("Content-Disposition", 'attachment; filename="clipforge-clips.zip"')
                self.end_headers()
                with zip_path.open("rb") as fh:
                    shutil.copyfileobj(fh, self.wfile, length=1024 * 1024)
            finally:
                zip_path.unlink(missing_ok=True)
            return

        match = re.fullmatch(r"/api/jobs/([a-f0-9-]{36})/files/([^/]+)", parsed.path)
        if match:
            if not self.authorized():
                self.json_response(401, {"ok": False, "error": "Chiave API non valida."})
                return
            filename = unquote(match.group(2))
            if not SAFE_NAME_RE.fullmatch(filename):
                self.json_response(400, {"ok": False, "error": "Nome file non valido."})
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
                if range_match.group(1):
                    start = int(range_match.group(1))
                    if range_match.group(2):
                        end = min(int(range_match.group(2)), size - 1)
                else:
                    start = max(0, size - int(range_match.group(2)))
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
            self.send_header("Content-Type", "video/mp4")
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
        with JOBS_LOCK:
            active = sum(1 for e in JOBS.values() if e.status in {"queued", "downloading", "analyzing", "rendering"})
        if active >= MAX_ACTIVE_JOBS:
            self.json_response(429, {"ok": False, "error": "Il server è già occupato con altri lavori. Riprova tra qualche minuto."})
            return
        job = Job(id=str(uuid.uuid4()), video_id="upload", url="", layout=layout, sub_lang=sub_lang, source_type="upload")
        workdir = DATA_DIR / "jobs" / job.id
        workdir.mkdir(parents=True, exist_ok=True)
        target = workdir / f"source{suffix}"
        remaining = length
        try:
            with target.open("wb") as fh:
                while remaining > 0:
                    chunk = self.rfile.read(min(1024 * 1024, remaining))
                    if not chunk:
                        break
                    fh.write(chunk)
                    remaining -= len(chunk)
        except Exception:
            shutil.rmtree(workdir, ignore_errors=True)
            self.json_response(500, {"ok": False, "error": "Caricamento interrotto. Riprova."})
            return
        if remaining > 0 or target.stat().st_size == 0:
            shutil.rmtree(workdir, ignore_errors=True)
            self.json_response(400, {"ok": False, "error": "Caricamento incompleto. Riprova."})
            return
        with JOBS_LOCK:
            JOBS[job.id] = job
        save_job(job)
        EXECUTOR.submit(process_job, job)
        self.json_response(202, {"ok": True, "job": job.public()})

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path == "/api/jobs/upload":
            self.handle_upload(parsed)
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
        try:
            length = min(int(self.headers.get("Content-Length", "0")), 64 * 1024)
            payload = json.loads(self.rfile.read(length) or b"{}")
        except (ValueError, json.JSONDecodeError):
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

        with JOBS_LOCK:
            active = sum(
                1
                for existing in JOBS.values()
                if existing.status in {"queued", "downloading", "analyzing", "rendering"}
            )
        if active >= MAX_ACTIVE_JOBS:
            self.json_response(
                429,
                {
                    "ok": False,
                    "error": "Il server è già occupato con altri lavori. Riprova tra qualche minuto.",
                },
            )
            return

        job = Job(
            id=str(uuid.uuid4()),
            video_id=video_id,
            url=f"https://www.youtube.com/watch?v={video_id}",
            layout=layout,
            sub_lang=sub_lang,
        )
        with JOBS_LOCK:
            JOBS[job.id] = job
        save_job(job)
        EXECUTOR.submit(process_job, job)
        self.json_response(202, {"ok": True, "job": job.public()})


POT_LOCK = threading.Lock()
POT_TRIED = False


def ensure_pot_provider() -> None:
    """V10: avvia bgutil solo al primo download YouTube.

    bgutil occupa ~140MB di RAM idle: sul piano Render gratuito
    (512MB) non deve girare mentre si carica un file o si renderizza.
    """
    global POT_TRIED
    with POT_LOCK:
        if POT_TRIED:
            return
        POT_TRIED = True
    start_pot_provider()


def start_pot_provider() -> None:
    """Avvia bgutil PO-token provider in locale (127.0.0.1:4416).

    Se manca o muore, il server continua senza: download con client
    default, cookie opzionali e upload file restano disponibili.
    """
    global POT_PROVIDER_OK
    deno = shutil.which("deno")
    entry = BGUTIL_HOME / "src" / "main.ts"
    if not deno or not entry.exists():
        print("PO token provider non disponibile (deno o bgutil mancanti)", flush=True)
        return
    try:
        proc = subprocess.Popen(
            [deno, "run", "--allow-env", "--allow-net",
             f"--allow-ffi={BGUTIL_HOME}", f"--allow-read={BGUTIL_HOME}",
             str(entry)],
            cwd=str(BGUTIL_HOME),
            stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT,
        )
    except Exception as exc:
        print(f"PO token provider non avviato: {exc}", flush=True)
        return
    import urllib.request
    for _ in range(30):
        if proc.poll() is not None:
            break
        try:
            with urllib.request.urlopen("http://127.0.0.1:4416/ping", timeout=2) as resp:
                if resp.status == 200:
                    POT_PROVIDER_OK = True
                    print("PO token provider attivo su 127.0.0.1:4416", flush=True)
                    return
        except Exception:
            time.sleep(1)
    print("PO token provider non risponde: continuo senza", flush=True)


def main() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    restore_jobs()  # V10: recupera job/clip gia su disco
    threading.Thread(target=cleanup_old_jobs, daemon=True).start()
    print(f"ClipForge Cloud in ascolto su {HOST}:{PORT}, dati in {DATA_DIR}", flush=True)
    ThreadingHTTPServer((HOST, PORT), Handler).serve_forever()


if __name__ == "__main__":
    main()
