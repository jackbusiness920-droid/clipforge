# ClipForge gratis su Render (indirizzo fisso, niente carta)

## 1. Account GitHub (se non ce l'hai)
- Vai su github.com e registrati gratis con la tua email.
- Crea un nuovo repository chiamato `clipforge` (pubblico va bene).
- Carica dentro tutti i file di questa cartella (pulsante
  "uploading an existing file"): devono esserci `Dockerfile`,
  `render.yaml` e la cartella `app`.

## 2. Account Render
- Vai su render.com, premi **Sign up** e scegli **Continue with GitHub**.
- Autorizza Render ad accedere al repository `clipforge`.
- Nessuna carta richiesta per il piano gratuito.

## 3. Crea il sito
- Nella dashboard Render premi **New +** → **Blueprint**.
- Seleziona il repository `clipforge`: Render legge da solo
  `render.yaml` (piano gratuito, già configurato).
- Premi **Apply** e aspetta qualche minuto che costruisca il sito.
- Alla fine Render ti dà l'indirizzo fisso, tipo
  `https://clipforge.onrender.com`: quello è il tuo sito, sempre lo stesso.

## Da sapere sul piano gratuito
- Dopo 15 minuti senza visite si addormenta: la prima apertura dopo
  ci mette circa un minuto a svegliarsi, poi va normale.
- Il processore è debole: video lunghi = più tempo di elaborazione.
- Le clip create restano disponibili per circa un giorno, poi si cancellano.
- Il dominio tuo (es. clipforge.it) si collega dopo, quando vuoi.
