#!/usr/bin/env bash
# Installazione definitiva ClipForge su un VPS Ubuntu/Debian.
# Uso:  ./deploy.sh clipforge.example
set -euo pipefail

DOMAIN="${1:-}"
if [ -z "$DOMAIN" ]; then
  echo "Uso: ./deploy.sh TUO-DOMINIO (es. clipforge.example)"
  exit 1
fi

cd "$(dirname "$0")"

if ! command -v docker >/dev/null 2>&1; then
  echo "Installo Docker..."
  curl -fsSL https://get.docker.com | sh
fi

echo "DOMAIN=$DOMAIN" > .env
echo "Avvio ClipForge su https://$DOMAIN ..."
DOMAIN="$DOMAIN" docker compose up -d --build

echo "Aspetto che il server risponda..."
for i in $(seq 1 30); do
  if curl -fsS "https://$DOMAIN/health" >/dev/null 2>&1; then
    echo ""
    echo "✅ ClipForge è online in modo definitivo: https://$DOMAIN/"
    curl -s "https://$DOMAIN/health"; echo
    exit 0
  fi
  sleep 5
done

echo "Il server non risponde ancora. Controlla: 1) il DNS del dominio punta a questo VPS, 2) porte 80 e 443 aperte."
echo "Log: docker compose logs -f"
exit 1
