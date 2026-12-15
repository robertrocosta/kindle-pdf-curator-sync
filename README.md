# Kindle PDF Curator & Sync (`padronizar_livros.py` + `enviar_kindle.py`)

![Python](https://img.shields.io/badge/Python-3.11%2B-3776AB?logo=python&logoColor=white)
![CLI](https://img.shields.io/badge/CLI-OpenLibrary%20%7C%20Google%20Books-047857)
![Security](https://img.shields.io/badge/Seguran%C3%A7a-Zero%20Persist%C3%AAncia%20de%20Senhas-1D4ED8)
![License](https://img.shields.io/badge/Licen%C3%A7a-MIT-6D28D9)

> **English Summary:** Robust Python CLI suite for cleaning, normalizing, and syncing PDF book collections to Kindle devices. Includes metadata extraction (`/Title`, `/Author`), optional ISBN/title enrichment via OpenLibrary and Google Books APIs, automatic backup with `--dry-run` safety, USB/OTG/MTP-SAF transfer on Android/Linux, and TLS SMTP Send-to-Kindle with strict non-persistence of credentials.

---

## 1. Problema e Funcionalidades

Acervos técnicos em PDF frequentemente possuem nomes poluídos, metadados ausentes ou inválidos (`Untitled`, nomes de conversores) e enfrentam limitações de montagem MTP no Android/Linux ao transferir arquivos para leitores Kindle.

Esta suíte resolve o fluxo em duas etapas seguras:
1. **Higienização e Padronização (`src/padronizar_livros.py` — `1.841` linhas):**
   - Extrai metadados existentes (`/Title`, `/Author`), analisa páginas iniciais e ISBNs, filtra documentos não-livro (boletos, editais, simulados) e consulta opcionalmente **OpenLibrary** / **Google Books API** (`--online`) com *fallback* offline.
   - Opera em modo `--dry-run` por padrão, cria backup automático (`.backup_padronizacao/`) antes de gravar `/Title`, `/Author` e renomear para `Autor - Título.pdf`, gerando relatórios estruturados em JSON e CSV.
2. **Envio e Deduplicação (`src/enviar_kindle.py` — `2.353` linhas):**
   - Lê diretamente o relatório do padronizador, normaliza hashes para evitar reenvio de duplicatas já presentes no leitor e suporta transferência via cabo USB/OTG, Storage Access Framework (`termux-saf-*` para Kindles MTP), pasta de *staging* ou **Send-to-Kindle via SMTP TLS/STARTTLS**.
   - **Segurança por design:** `TERMOS_PROIBIDOS_CONFIG` bloqueia explicitamente a gravação de senhas, tokens ou chaves em `config.json`; credenciais SMTP são aceitas apenas via variável de ambiente (`KINDLE_SMTP_PASS`) ou `getpass()`.

---

## 2. Stack Técnica

- **Linguagem & Bibliotecas:** Python (`argparse`, `dataclasses`, `json`, `csv`, `smtplib`, `ssl`, `urllib`, `unicodedata`), `pypdf`
- **Integrações:** APIs públicas OpenLibrary & Google Books, SMTP TLS (`Gmail`, `Outlook`, `Yahoo`, `iCloud`), Android SAF / USB OTG

---

## 3. Como Executar

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt

# 1. Simular padronização (modo --dry-run padrão, não altera arquivos)
python3 src/padronizar_livros.py ./meus_livros --online --relatorio-dir ./relatorios

# 2. Aplicar padronização com backup automático
python3 src/padronizar_livros.py ./meus_livros --aplicar

# 3. Enviar para o Kindle usando o relatório gerado (detecção automática ou staging)
cp config.example.json config.json
python3 src/enviar_kindle.py --relatorio ./relatorios/relatorio_padronizacao.json --modo detectar
```

---

## 4. Sanitização Aplicada

- Nenhum relatório ou catálogo pessoal (`mapa_livros.json`, `relatorio_*.json/csv`) foi incluído no repositório.
- Fornecidos apenas `config.example.json` e `.env.example` com valores ilustrativos.

---

## 5. Licença

Código distribuído sob licença **MIT**.
