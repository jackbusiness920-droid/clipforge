FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 \
    HOST=0.0.0.0 \
    PORT=8080 \
    DATA_DIR=/data \
    BGUTIL_HOME=/opt/bgutil/server

# V6 no-cookie: bgutil PO-token provider (server + plugin, versioni
# allineate 2.0.2) gira nello stesso container su 127.0.0.1:4416 e
# riusa Deno gia installato da yt-dlp[deno]. Non garantisce di superare
# il muro IP datacenter di YouTube: per quello c'e l'upload file nel sito.
RUN apt-get update \
    && apt-get install -y --no-install-recommends ffmpeg ca-certificates curl git libglib2.0-0 fonts-dejavu-core \
    && rm -rf /var/lib/apt/lists/* \
    && pip install --no-cache-dir --upgrade "yt-dlp[default,deno]" "opencv-python-headless<5" "bgutil-ytdlp-pot-provider==2.0.2" \
    && git clone --single-branch --branch 2.0.2 --depth 1 https://github.com/Brainicism/bgutil-ytdlp-pot-provider.git /opt/bgutil \
    && cd /opt/bgutil/server \
    && deno install --allow-scripts=npm:canvas --frozen \
    && rm -rf /opt/bgutil/.git

WORKDIR /app
COPY app/server.py /app/server.py

RUN useradd --create-home clipforge \
    && mkdir -p /data \
    && chown -R clipforge:clipforge /data /app /opt/bgutil
USER clipforge

VOLUME ["/data"]
EXPOSE 8080

HEALTHCHECK --interval=30s --timeout=5s --start-period=10s \
  CMD curl -fsS http://127.0.0.1:8080/health || exit 1

CMD ["python", "/app/server.py"]
