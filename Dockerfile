FROM python:3.12-slim

ENV PYTHONUNBUFFERED=1 \
    HOST=0.0.0 \
    PORT=8080 \
    DATA_DIR=/data \
    BGUTIL_HOME=/opt/bgutil/server

# V19 esperimento WARP: wgcf (registrazione Cloudflare WARP) +
# wireproxy (WireGuard in userspace, SOCKS5 locale, niente
# TUN/NET_ADMIN) per cambiare l'IP di uscita del download yt-dlp:
# Render/Cloady/Railway sono bloccati da YouTube come datacenter.
# Versioni fissate e checksum verificati (release ufficiali
# ViRb3/wgcf v2.3.1 e windtf/wireproxy v1.1.3, 13 dic 2026).
ARG TARGETARCH
RUN apt-get update \
    && apt-get install -y --no-install-recommends ffmpeg ca-certificates curl git libglib2.0-0 fonts-dejavu-core \
    && rm -rf /var/lib/apt/lists/* \
    && pip install --no-cache-dir --upgrade "yt-dlp[default,deno]" "opencv-python-headless<5" "bgutil-ytdlp-pot-provider==2.0.2" "PySocks" \
    && git clone --single-branch --branch 2.0.2 --depth 1 https://github.com/Brainicism/bgutil-ytdlp-pot-provider.git /opt/bgutil \
    && cd /opt/bgutil/server \
    && deno install --allow-scripts=npm:canvas --frozen \
    && rm -rf /opt/bgutil/.git \
    && case "$TARGETARCH" in \
         amd64) WGCF_SHA=4fb7a136aa470ece11d17949c7db07b040ec9c604742dc8680bcf1889f85d0c8; \
                WP_SHA=e88c1d090740373fc606c1bafd81d9a5eadc642cce5667616e20e9d7a444f51c ;; \
         arm64) WGCF_SHA=710ab2d8ac145d81a4cf0c11bdb0e05914f77ae2a45f67b87e718d84b4cb7301; \
                WP_SHA=370e00bd2167960d1ecd1c3c1439715bbaa94a0a110a2040468670c9af6021b6 ;; \
         *) echo "arch non supportata: $TARGETARCH" && exit 1 ;; \
       esac \
    && curl -fsSL -o /usr/local/bin/wgcf \
         "https://github.com/ViRb3/wgcf/releases/download/v2.3.1/wgcf_2.3.1_linux_${TARGETARCH}" \
    && echo "${WGCF_SHA}  /usr/local/bin/wgcf" | sha256sum -c - \
    && curl -fsSL -o /tmp/wireproxy.tar.gz \
         "https://github.com/windtf/wireproxy/releases/download/v1.1.3/wireproxy_linux_${TARGETARCH}.tar.gz" \
    && echo "${WP_SHA}  /tmp/wireproxy.tar.gz" | sha256sum -c - \
    && tar -xzf /tmp/wireproxy.tar.gz -C /usr/local/bin wireproxy \
    && rm /tmp/wireproxy.tar.gz \
    && chmod +x /usr/local/bin/wgcf /usr/local/bin/wireproxy

WORKDIR /app
COPY app/server.py /app/server.py

RUN useradd --create-home clipforge \
    && mkdir -p /data \
    && chown -R clipforge:clipforge /data /app /opt/bgutil
USER clipforge

EXPOSE 8080

HEALTHCHECK --interval=30s --timeout=5s --start-period=10s \
  CMD curl -fsS http://127.0.0.1:8080/health || exit 1

CMD ["python", "/app/server.py"]
