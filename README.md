# ClipForge Cloud Backend

Questo è il modo commerciale: **il download e il processamento avvengono
su un server online**, non sul computer dell'utente.

Flusso:

1. L'utente incolla un link YouTube nel sito.
2. Il sito chiama `POST /api/jobs` su questo backend.
3. Il server scarica il video con `yt-dlp`, estrae l'audio con `ffmpeg`,
   individua i momenti migliori con uno score trasparente e renderizza
   fino a 5 clip verticali MP4 720×1280.
4. Il sito controlla `GET /api/jobs/<id>` e mostra anteprima e download
   delle clip pronte.

## Avvio su un server/VPS con Docker

```bash
cp .env.example .env
# modifica .env: chiave API e dominio del sito
docker compose up -d --build
curl http://127.0.0.1:8080/health
```

Poi metti il backend dietro HTTPS con un dominio, per esempio
`https://api.clipforge.example`, usando il reverse proxy del provider o
Caddy/Nginx. Nel sito ClipForge inserisci quell'indirizzo come
**API cloud** e la stessa chiave API.

## API

### `GET /health`

Controlla che server, `yt-dlp` e `ffmpeg` siano pronti.

### `POST /api/jobs`

Header opzionale ma consigliato: `X-API-Key: <chiave>`

```json
{
  "url": "https://www.youtube.com/watch?v=VIDEO_ID",
  "rights_confirmed": true,
  "layout": "blur"
}
```

`layout` può essere `blur` (video intero su sfondo sfocato), `split`
(streamer sopra/gameplay sotto, crop approssimato) o `crop` (riempie tutto
lo schermo verticale).

Risponde `202` con l'id del lavoro.

### `GET /api/jobs/<id>`

Restituisce stato, progresso, messaggio e, quando è pronto, le clip con
score, timestamp, motivazioni e `download_url`.

### `GET /api/jobs/<id>/files/<filename>`

Scarica la clip MP4 generata.

## Cosa serve prima di venderlo davvero

Questo backend è la base tecnica, non ancora un SaaS completo. Prima di
far pagare utenti servono almeno:

- account utente e login;
- quote per piano gratuito/premium e limiti anti-abuso;
- pagamenti con un account intestato a un maggiorenne/azienda;
- termini d'uso, privacy, policy copyright e rimozione contenuti;
- storage e backup gestiti, monitoraggio errori e costi;
- test reali su molti video: YouTube può bloccare o limitare gli IP dei
  datacenter, e video privati, con restrizioni o live in corso possono
  non essere scaricabili;
- uso solo di video propri, Creative Commons o con permesso. Vendere uno
  strumento per ripubblicare video altrui senza diritti è un rischio
  legale e di piattaforma, non un dettaglio.

## Costi da considerare

Un piccolo VPS può bastare per i primi test, ma i costi veri crescono con
minuti processati, spazio, banda in uscita e numero di lavori simultanei.
Il piano premium deve costare più di download + processamento + storage +
banda per utente, altrimenti ogni cliente fa perdere soldi.
