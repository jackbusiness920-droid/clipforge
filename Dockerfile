FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 \
    HOST=0.0.0.0 \
    PORT=8080 \
    DATA_DIR=/data \
    HF_HUB_DISABLE_TELEMETRY=1

# V21 upload-only + karaoke Whisper: niente piu yt-dlp/bgutil/WARP
# (download da link rimosso, YouTube blocca gli IP gratuiti).
# faster-whisper (ctranslate2 int8) trascrive solo i segmenti delle
# clip, parola per parola. Modello "base" (~142MB) incorporato
# nell'immagine: primo lavoro senza attesa download, disco /data
# di Cloady libero. RAM misurata modello ~340MB su 1GB Cloady.
RUN apt-get update \
    && apt-get install -y --no-install-recommends ffmpeg ca-certificates curl libglib2.0-0 fonts-dejavu-core \
    && rm -rf /var/lib/apt/lists/* \
    && pip install --no-cache-dir --upgrade "opencv-python-headless<5" "faster-whisper==1.2.1" \
    && python -c "from faster_whisper import WhisperModel; WhisperModel('base', device='cpu', compute_type='int8', download_root='/opt/whisper-models')" \
    && rm -rf /root/.cache

WORKDIR /app
COPY app/server.py /app/server.py

RUN useradd --create-home clipforge \
    && mkdir -p /data \
    && chown -R clipforge:clipforge /data /app /opt/whisper-models
USER clipforge

EXPOSE 8080

HEALTHCHECK --interval=30s --timeout=5s --start-period=10s \
  CMD curl -fsS http://127.0.0.1:8080/health || exit 1

CMD ["python", "/app/server.py"]
