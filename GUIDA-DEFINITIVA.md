# ClipForge definitivo: server stabile con indirizzo fisso

Niente più link temporanei che cambiano. Serve un piccolo server sempre
acceso (VPS) e un dominio. Il sito e il motore di clipping girano lì,
con HTTPS automatico, e l'indirizzo resta sempre lo stesso.

## Costi indicativi (dicembre 2026)

- VPS Hetzner Cloud (2 vCPU, 4 GB RAM, 40 GB disco): circa **€5–6/mese**
  IVA inclusa. Basta per partire; se arrivano molti utenti si sale di piano.
- Dominio (es. `clipforge.example` o `.it`/`.com`): circa **€10/anno**.
- Totale per partire: circa **€6/mese + €10/anno**.

Account e carta devono essere di un **maggiorenne** (un genitore), perché
Jack ha 16 anni. Nessun altro costo nascosto per la fase di prova.

## Passi (una volta sola, circa 20 minuti)

1. Un genitore crea un account su Hetzner Cloud e aggiunge un metodo di
   pagamento.
2. Crea un server: Ubuntu 24.04, piano da 2 vCPU / 4 GB RAM, località
   Germania o Finlandia. Annotate l'indirizzo IP del server.
3. Comprate un dominio (da Hetzner, Cloudflare, Aruba o simili) e create
   un record DNS di tipo **A** che punta all'IP del server.
4. Sul server, caricate questa cartella e lanciate:

   ```bash
   chmod +x deploy.sh
   ./deploy.sh TUO-DOMINIO
   ```

   Lo script installa Docker, avvia ClipForge e Caddy (HTTPS automatico
   con certificato gratuito) e verifica che `https://TUO-DOMINIO/health`
   risponda.
5. Da quel momento il sito è sempre a `https://TUO-DOMINIO/`:
   si incolla il link YouTube e si creano le clip. Nessun limite di
   durata, tutte le clip sopra la soglia di qualità.

In alternativa, Muse può fare i passi tecnici 4–5 da remoto se gli
vengono dati IP del server e accesso SSH.

## Prima di farlo pagare agli utenti

- login utenti, quote per piano gratuito/premium, anti-abuso;
- pagamenti intestati a maggiorenne/azienda;
- termini d'uso, privacy, policy copyright/rimozione;
- monitoraggio e backup;
- test su molti video: YouTube può limitare gli IP dei datacenter.
