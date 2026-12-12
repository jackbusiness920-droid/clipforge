FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 \
    HOST=0.0.0.0 \
    PORT=8080 \
    DATA_DIR=/data

RUN apt-get update \
    && apt-get install -y --no-install-recommends ffmpeg ca-certificates curl libglib2.0-0 fonts-dejavu-core \
    && rm -rf /var/lib/apt/lists/* \
    && pip install --no-cache-dir --upgrade "yt-dlp[default,deno]" "opencv-python-headless<5"

WORKDIR /app
COPY app/server.py /app/server.py

RUN useradd --create-home clipforge \
    && mkdir -p /data \
    && chown -R clipforge:clipforge /data /app
USER clipforge

VOLUME ["/data"]
EXPOSE 8080

HEALTHCHECK --interval=30s --timeout=5s --start-period=10s \
  CMD curl -fsS http://127.0.0.1:8080/health || exit 1

CMD ["python", "/app/server.py"]
