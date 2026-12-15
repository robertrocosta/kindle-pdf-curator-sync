#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
enviar_kindle.py - Envio automático de livros PDF padronizados para o Kindle.

Suporta:
1. Cabo USB/OTG (principal/mais rápido):
   - Detecção realista para Android 16 (HyperOS) + Termux + Debian 13 PRoot:
     volumes montados em /storage/<UUID>/documents, links external-* do Termux,
     e integração opcional via Storage Access Framework (termux-saf-*) para
     Kindles em modo MTP (ex.: Kindle 11ª Geração 2024).
   - Fallback automático/manual para pasta de transferência direta (staging)
     em ./staging_kindle/ com instruções passo a passo.
2. Envio Online (Send-to-Kindle):
   - SMTP seguro via TLS/STARTTLS para endereço @kindle.com, com presets
     (Gmail, Outlook, Yahoo, iCloud) ou servidor customizado.
   - Validação dos limites de tamanho (~25 MB SMTP / 50 MB Send-to-Kindle)
     e orientação para Send-to-Kindle Web (até 200 MB) ou reduzir-pdf.
   - Zero persistência de segredos: senhas/app passwords são obtidas apenas
     via variável de ambiente (KINDLE_SMTP_PASS / SMTP_PASS) ou getpass().
"""

from __future__ import annotations

import argparse
from collections import deque
import csv
from dataclasses import asdict, dataclass, field
from email.message import EmailMessage
from email.utils import formatdate
import fnmatch
import getpass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import smtplib
import ssl
import subprocess
import sys
import time
from typing import Any, Callable, Iterable, Optional, Sequence
import unicodedata
import webbrowser


# Cores ANSI (desativadas quando não há TTY ou se NO_COLOR estiver definido)
_USAR_CORES = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
RESET = "\033[0m" if _USAR_CORES else ""
BOLD = "\033[1m" if _USAR_CORES else ""
DIM = "\033[2m" if _USAR_CORES else ""
GREEN = "\033[32m" if _USAR_CORES else ""
BLUE = "\033[34m" if _USAR_CORES else ""
CYAN = "\033[36m" if _USAR_CORES else ""
YELLOW = "\033[33m" if _USAR_CORES else ""
RED = "\033[31m" if _USAR_CORES else ""

# Limites de tamanho para Send-to-Kindle
LIMITE_SMTP_SEGURO_MB = 18.0   # ~24.7 MB após codificação Base64 (+37%)
LIMITE_SMTP_PADRAO_MB = 25.0   # Limite típico de provedores SMTP (Gmail/Outlook)
LIMITE_EMAIL_KINDLE_MB = 50.0  # Limite máximo do Send-to-Kindle por e-mail
LIMITE_WEB_KINDLE_MB = 200.0   # Limite oficial do Send-to-Kindle Web

URL_SEND_TO_KINDLE_WEB = "https://www.amazon.com.br/sendtokindle"
DIR_STAGING_PADRAO = Path(os.environ.get("KINDLE_STAGING_DIR", str(Path.home() / "Kindle_Transfer")))
DIR_CONFIG_PADRAO = Path.home() / ".config" / "kindle_books"
ARQ_CONFIG_PADRAO = DIR_CONFIG_PADRAO / "config.json"

CHAVES_CONFIG_PERMITIDAS = frozenset({
    "kindle_email",
    "smtp_user",
    "smtp_host",
    "smtp_port",
    "smtp_preset",
    "staging_dir",
    "subpasta_kindle",
})

TERMOS_PROIBIDOS_CONFIG = (
    "pass",
    "senha",
    "secret",
    "token",
    "key",
    "chave",
    "cred",
)

PRESETS_SMTP: dict[str, tuple[str, int]] = {
    "gmail": ("smtp.gmail.com", 465),
    "outlook": ("smtp-mail.outlook.com", 587),
    "hotmail": ("smtp-mail.outlook.com", 587),
    "yahoo": ("smtp.mail.yahoo.com", 465),
    "icloud": ("smtp.mail.me.com", 587),
}

MARCADORES_KINDLE_VOLUMES = (
    "documents",
    "Documents",
)
MARCADORES_SISTEMA_KINDLE = (
    ".active_content_sandbox",
    "system",
    "audible",
    "fonts",
)

TERMUX_BIN_DIR = Path(os.environ.get("TERMUX_BIN_DIR", "/usr/local/bin"))
TERMUX_STORAGE_HOME = Path(os.environ.get("TERMUX_STORAGE_HOME", str(Path.home() / "storage")))

_EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")
_KINDLE_DOMAIN_RE = re.compile(r"@(?:free\.)?kindle\.[a-z.]+$", re.IGNORECASE)
_UUID_VOL_RE = re.compile(r"^[0-9A-Za-z._-]{4,}$")

EXTENSOES_KINDLE = frozenset({
    ".pdf", ".epub", ".azw3", ".azw", ".kfx", ".mobi", ".prc", ".pobi", ".txt",
})

_STOPWORDS_LIVRO = frozenset({
    "de", "da", "do", "das", "dos", "em", "no", "na", "nos", "nas",
    "e", "o", "a", "os", "as", "um", "uma", "para", "com", "por",
    "the", "of", "and", "for", "in", "to", "with", "on", "by",
    "vol", "volume", "ed", "edicao", "edition", "parte", "part", "tomo", "nivel",
    "livro", "book", "ebook", "pdf", "epub", "azw3", "kfx", "mobi",
    "impa", "colecao", "projeto", "free", "pdfcoffee", "libgen", "z", "lib", "org", "com",
})

_ASIN_RE = re.compile(r"(?:^|[_-])b0[0-9a-z]{8}(?:$|[_-])", re.IGNORECASE)
_HEX32_RE = re.compile(r"(?:^|[_-])[0-9a-f]{32}(?=$|[_.-])", re.IGNORECASE)
_BY_AUTOR_RE = re.compile(r"\b(?:by|por)\s+([^()\[\]]+)$", re.IGNORECASE)
_CAMEL_RE = re.compile(r"([a-z0-9])([A-Z])")
_INDICE_SPEC_RE = re.compile(r"^\s*\d+(?:\s*-\s*\d+)?(?:\s*,\s*\d+(?:\s*-\s*\d+)?)*\s*$")
_VOL_EXPLICITO_RE = re.compile(
    r"\b(?:vol(?:ume)?|v|parte|part|tomo|nivel)\s*\.?\s*(\d{1,2}|i{1,3}|iv|v)\b"
    r"|\bn\s*(\d{1,2})\b"
    r"|\b([1-9])\b(?!\s*(?:a|o)?\s*ed(?:icao|ition)?\b)",
    re.IGNORECASE,
)
_ROMAN_VOL_MAP = {"i": "1", "ii": "2", "iii": "3", "iv": "4", "v": "5"}


@dataclass
class AlvoCabo:
    """Representa um destino físico ou SAF detectado para envio via cabo."""

    tipo: str  # "ums", "saf", "manual"
    nome: str
    caminho_raiz: Optional[Path] = None
    caminho_documents: Optional[Path] = None
    saf_uri: Optional[str] = None
    confianca: str = "alta"  # "alta", "media", "baixa"
    gravavel: bool = False
    detalhes: str = ""


@dataclass
class ResultadoDeteccao:
    """Resultado consolidado da inspeção de conexões Kindle/Android/PRoot."""

    alvos_ums: list[AlvoCabo] = field(default_factory=list)
    alvos_saf: list[AlvoCabo] = field(default_factory=list)
    volumes_externos: list[Path] = field(default_factory=list)
    staging_dir: Path = DIR_STAGING_PADRAO
    avisos: list[str] = field(default_factory=list)
    mtp_provavel: bool = False

    @property
    def melhor_alvo(self) -> Optional[AlvoCabo]:
        """Retorna o destino via cabo com maior confiança e permissão de escrita."""
        candidatos = [a for a in self.alvos_ums + self.alvos_saf if a.gravavel]
        if not candidatos:
            candidatos = self.alvos_ums + self.alvos_saf
        if not candidatos:
            return None
        ordem_conf = {"alta": 0, "media": 1, "baixa": 2}
        ordem_tipo = {"manual": 0, "ums": 1, "saf": 2}
        candidatos.sort(
            key=lambda a: (
                0 if a.gravavel else 1,
                ordem_conf.get(a.confianca, 9),
                ordem_tipo.get(a.tipo, 9),
            )
        )
        return candidatos[0]


@dataclass
class ItemEnvio:
    """Resultado do processamento (real ou simulado) de um PDF individual."""

    arquivo_origem: str
    nome_arquivo: str
    tamanho_mb: float
    modo: str
    # status: "enviado", "simulado", "ignorado_duplicado",
    # "ignorado_ja_no_kindle", "excluido_usuario", "bloqueado_tamanho", "erro"
    status: str
    destino: str = ""
    aviso: str = ""
    erro: str = ""


@dataclass
class LivroNoKindle:
    """Representa um e-book já existente no Kindle (ou em lista/snapshot)."""

    nome: str
    caminho: str
    extensao: str
    stem_norm: str
    tokens: set[str]
    volumes: set[str]
    tokens_autor: set[str] = field(default_factory=set)


def _fmt_mb(num_bytes: int) -> float:
    return round(num_bytes / (1024 * 1024), 2)


def _binario_termux(nome: str) -> Optional[str]:
    """Localiza executável no PATH ou na pasta bin padrão do Termux."""
    no_path = shutil.which(nome)
    if no_path:
        return no_path
    candidato = TERMUX_BIN_DIR / nome
    if candidato.is_file() and os.access(candidato, os.X_OK):
        return str(candidato)
    return None


def _executar_cmd_curto(
    cmd: Sequence[str],
    timeout: float = 3.0,
    stdin_bytes: Optional[bytes] = None,
) -> tuple[int, str, str, bool]:
    """Executa comando externo com timeout rígido para não travar no PRoot."""
    try:
        proc = subprocess.run(
            list(cmd),
            input=stdin_bytes,
            capture_output=True,
            timeout=timeout,
        )
        stdout = proc.stdout.decode("utf-8", errors="replace").strip()
        stderr = proc.stderr.decode("utf-8", errors="replace").strip()
        return proc.returncode, stdout, stderr, False
    except subprocess.TimeoutExpired:
        return 124, "", f"Timeout após {timeout:.1f}s: {cmd[0]}", True
    except OSError as exc:
        return 1, "", str(exc), False


def _sha256_arquivo(caminho: Path) -> str:
    """Calcula SHA-256 em blocos de 1 MB para baixo consumo de RAM."""
    h = hashlib.sha256()
    with caminho.open("rb") as f:
        while chunk := f.read(1024 * 1024):
            h.update(chunk)
    return h.hexdigest()


def _validar_pdf(caminho: Path) -> tuple[bool, str]:
    """Valida se o arquivo existe, é PDF legível e possui assinatura %PDF-."""
    if not caminho.exists():
        return False, f"Arquivo não encontrado: {caminho}"
    if not caminho.is_file():
        return False, f"Não é um arquivo regular: {caminho}"
    if caminho.suffix.lower() != ".pdf":
        return False, f"Extensão não é .pdf: {caminho.name}"
    try:
        tamanho = caminho.stat().st_size
        if tamanho < 8:
            return False, f"Arquivo PDF vazio ou corrompido ({tamanho} bytes)"
        with caminho.open("rb") as f:
            cabecalho = f.read(1024)
        if b"%PDF-" not in cabecalho:
            return False, f"Cabeçalho '%PDF-' ausente em {caminho.name}"
    except OSError as exc:
        return False, f"Erro ao ler {caminho}: {exc}"
    return True, ""


def _escolher_caminho_registro(
    registro: dict[str, Any],
    chaves_candidatas: tuple[str, ...],
) -> tuple[Optional[Path], str]:
    """Seleciona o melhor caminho de um registro JSON/CSV, ignorando erro/ignorado."""
    status = str(registro.get("status") or "").strip().lower()
    if status == "erro" or status.startswith("ignorado"):
        return None, ""

    for chave in chaves_candidatas:
        val = registro.get(chave)
        if isinstance(val, str) and val.strip():
            p = Path(val.strip())
            if p.exists():
                return p, chave

    for chave in chaves_candidatas:
        val = registro.get(chave)
        if isinstance(val, str) and val.strip().lower().endswith(".pdf"):
            return Path(val.strip()), chave

    return None, ""


def _extrair_caminhos_relatorio(caminho_relatorio: Path) -> list[Path]:
    """Extrai caminhos de PDFs de relatórios JSON ou CSV (ex.: padronizar_livros.py)."""
    if not caminho_relatorio.is_file():
        raise FileNotFoundError(f"Relatório não encontrado: {caminho_relatorio}")

    chaves_candidatas = (
        "caminho_final",
        "caminho_original",
        "novo_caminho",
        "caminho_novo",
        "arquivo_saida",
        "destino",
        "output_path",
        "caminho",
        "path",
        "arquivo",
        "origem",
    )

    caminhos: list[Path] = []
    ext = caminho_relatorio.suffix.lower()

    if ext == ".json":
        dados = json.loads(caminho_relatorio.read_text(encoding="utf-8"))
        relatorio_dry_run = False
        if isinstance(dados, dict):
            relatorio_dry_run = dados.get("dry_run") is True
            registros: Any = None
            for k in ("livros", "resultados", "items", "arquivos", "entries"):
                if isinstance(dados.get(k), list):
                    registros = dados[k]
                    break
            if registros is None:
                registros = [dados]
        elif isinstance(dados, list):
            registros = dados
        else:
            registros = []

        usou_caminho_original = False
        for item in registros:
            if isinstance(item, str) and item.lower().endswith(".pdf"):
                caminhos.append(Path(item))
            elif isinstance(item, dict):
                p, chave_usada = _escolher_caminho_registro(item, chaves_candidatas)
                if p is not None:
                    if chave_usada == "caminho_original":
                        usou_caminho_original = True
                    caminhos.append(p)

        if relatorio_dry_run and caminhos:
            detalhe = (
                "usando 'caminho_original' porque a padronização ainda não foi aplicada"
                if usou_caminho_original
                else "padronização gerada em simulação (--dry-run)"
            )
            print(
                f"{YELLOW}⚠ Aviso: o relatório '{caminho_relatorio.name}' possui dry_run=true "
                f"({detalhe}).{RESET}",
                file=sys.stderr,
            )

    elif ext == ".csv":
        with caminho_relatorio.open("r", encoding="utf-8-sig", newline="") as f:
            reader = csv.DictReader(f)
            for row in reader:
                p, _ = _escolher_caminho_registro(row, chaves_candidatas)
                if p is not None:
                    caminhos.append(p)
    else:
        raise ValueError(f"Formato de relatório não suportado: {caminho_relatorio.suffix}")

    return caminhos


def coletar_pdfs(
    entradas: Sequence[str],
    relatorio: Optional[str] = None,
    recursivo: bool = False,
) -> list[Path]:
    """Coleta e deduplica PDFs a partir de arquivos, pastas ou relatório."""
    brutos: list[Path] = []

    if relatorio:
        brutos.extend(_extrair_caminhos_relatorio(Path(relatorio).expanduser()))

    for ent in entradas:
        p = Path(ent).expanduser()
        if p.is_dir():
            padrao = "**/*.pdf" if recursivo else "*.pdf"
            encontrados = sorted(
                x for x in p.glob(padrao)
                if x.is_file() and not x.name.endswith(".bak")
            )
            brutos.extend(encontrados)
        elif p.suffix.lower() in (".json", ".csv") and p.is_file():
            brutos.extend(_extrair_caminhos_relatorio(p))
        else:
            brutos.append(p)

    vistos: set[str] = set()
    resultado: list[Path] = []
    for p in brutos:
        chave = str(p.resolve()) if p.exists() else str(p)
        if chave not in vistos:
            vistos.add(chave)
            resultado.append(p)
    return resultado


def _normalizar_texto(texto: str) -> str:
    """Remove acentos, hashes/ASINs, separa CamelCase e normaliza pontuação."""
    sem_hex = _HEX32_RE.sub(" ", texto)
    sem_asin = _ASIN_RE.sub(" ", sem_hex)
    separado = _CAMEL_RE.sub(r"\1 \2", sem_asin)
    nfkd = unicodedata.normalize("NFKD", separado)
    sem_acentos = "".join(c for c in nfkd if not unicodedata.combining(c))
    limpo = re.sub(r"[^0-9a-zA-Z]+", " ", sem_acentos).lower()
    return " ".join(limpo.split())


def _remover_extensao_ebook(nome: str) -> str:
    """Remove extensão conhecida de e-book se presente no final do nome."""
    p = Path(nome)
    if p.suffix.lower() in EXTENSOES_KINDLE:
        return p.stem
    return nome


def _extrair_numeros_volume(texto_norm: str) -> set[str]:
    """Extrai números explícitos de volume/parte/nível (evita confundir Vol 1 vs Vol 2)."""
    vols: set[str] = set()
    for m in _VOL_EXPLICITO_RE.finditer(texto_norm):
        raw = next((g for g in m.groups() if g), "")
        if not raw:
            continue
        norm = _ROMAN_VOL_MAP.get(raw.lower(), raw.lstrip("0") or "0")
        vols.add(norm)
    return vols


def _tokenizar_livro(nome_ou_titulo: str) -> tuple[str, set[str], set[str]]:
    """Retorna (stem_normalizado, tokens_significativos, volumes_explicitos)."""
    base = _remover_extensao_ebook(nome_ou_titulo)
    norm = _normalizar_texto(base)
    vols = _extrair_numeros_volume(norm)
    tokens: set[str] = set()
    for tok in norm.split():
        if tok in _STOPWORDS_LIVRO:
            continue
        if re.fullmatch(r"(?:19|20)\d{2}", tok):
            continue
        if re.fullmatch(r"\d+(?:a|o|st|nd|rd|th|ed(?:icao|ition)?)", tok):
            continue
        if re.fullmatch(r"[nv]\d{1,2}", tok):
            continue
        if len(tok) >= 2:
            tokens.add(tok)
    return norm, tokens, vols


def _extrair_autor_sufixo_kindle(nome: str) -> set[str]:
    """Extrai tokens de autor após 'by'/'por' no nome de arquivo do Kindle."""
    base = _remover_extensao_ebook(nome)
    limpo = _HEX32_RE.sub(" ", base)
    limpo = _ASIN_RE.sub(" ", limpo).strip()
    m = _BY_AUTOR_RE.search(limpo)
    if not m:
        return set()
    _, toks_a, _ = _tokenizar_livro(m.group(1))
    return toks_a


def _construir_livro_kindle(nome: str, caminho: str, extensao: str = "") -> Optional[LivroNoKindle]:
    """Cria registro normalizado de um livro já existente no Kindle."""
    stem_norm, tokens, vols = _tokenizar_livro(nome)
    if not stem_norm:
        return None
    ext = extensao.lower() if extensao else Path(nome).suffix.lower()
    tokens_autor = _extrair_autor_sufixo_kindle(nome)
    return LivroNoKindle(
        nome=nome,
        caminho=caminho,
        extensao=ext,
        stem_norm=stem_norm,
        tokens=tokens,
        volumes=vols,
        tokens_autor=tokens_autor,
    )


def _carregar_metadados_relatorio(
    entradas: Sequence[str],
    relatorio: Optional[str] = None,
) -> dict[str, tuple[str, str]]:
    """Extrai mapa caminho -> (titulo, autor) de relatórios JSON/CSV de padronização."""
    arquivos_rel: list[Path] = []
    if relatorio:
        arquivos_rel.append(Path(relatorio).expanduser())
    for ent in entradas:
        p = Path(ent).expanduser()
        if p.is_file() and p.suffix.lower() in (".json", ".csv"):
            arquivos_rel.append(p)

    meta: dict[str, tuple[str, str]] = {}
    for arq in arquivos_rel:
        if not arq.is_file():
            continue
        try:
            if arq.suffix.lower() == ".json":
                dados = json.loads(arq.read_text(encoding="utf-8"))
                registros = dados.get("livros", dados) if isinstance(dados, dict) else dados
                if not isinstance(registros, list):
                    registros = []
            elif arq.suffix.lower() == ".csv":
                with arq.open("r", encoding="utf-8-sig", newline="") as f:
                    registros = list(csv.DictReader(f))
            else:
                continue
        except (OSError, json.JSONDecodeError):
            continue

        for reg in registros:
            if not isinstance(reg, dict):
                continue
            titulo = str(reg.get("titulo_depois") or reg.get("titulo") or reg.get("titulo_antes") or "").strip()
            autor = str(reg.get("autor_depois") or reg.get("autor") or reg.get("autor_antes") or "").strip()
            if not titulo and not autor:
                continue
            for chave in ("caminho_final", "caminho_original", "destino", "caminho", "path"):
                val = reg.get(chave)
                if isinstance(val, str) and val.strip():
                    p = Path(val.strip())
                    meta[str(p)] = (titulo, autor)
                    if p.exists():
                        meta[str(p.resolve())] = (titulo, autor)
    return meta


def coletar_livros_kindle(
    fontes: Sequence[Path | str],
    incluir_saf_uri: Optional[str] = None,
    timeout_termux: float = 10.0,
) -> list[LivroNoKindle]:
    """Indexa livros (.pdf, .epub, .azw3, .kfx, .mobi, etc.) já presentes no Kindle."""
    catalogo: list[LivroNoKindle] = []
    vistos: set[str] = set()

    def _adicionar(nome: str, caminho: str, ext: str = "") -> None:
        chave = f"{caminho}|{nome}"
        if chave in vistos:
            return
        reg = _construir_livro_kindle(nome, caminho, ext)
        if reg is not None:
            vistos.add(chave)
            catalogo.append(reg)

    for fonte in fontes:
        p = Path(fonte).expanduser()
        if not p.exists():
            continue
        if p.is_dir():
            try:
                for item in sorted(p.rglob("*")):
                    rel_parts = item.relative_to(p).parts
                    if any(parte.startswith(".") or parte.lower().endswith(".sdr") for parte in rel_parts):
                        continue
                    if item.is_file() and item.suffix.lower() in EXTENSOES_KINDLE:
                        _adicionar(item.name, str(item), item.suffix.lower())
            except OSError:
                continue
        elif p.is_file():
            ext_f = p.suffix.lower()
            try:
                if ext_f == ".json":
                    dados = json.loads(p.read_text(encoding="utf-8"))
                    itens = dados.get("livros", dados.get("arquivos", dados)) if isinstance(dados, dict) else dados
                    if isinstance(itens, list):
                        for it in itens:
                            if isinstance(it, str) and it.strip():
                                _adicionar(Path(it.strip()).name, it.strip())
                            elif isinstance(it, dict):
                                nome = str(
                                    it.get("nome_padronizado")
                                    or it.get("nome_arquivo")
                                    or it.get("nome")
                                    or it.get("titulo")
                                    or it.get("arquivo")
                                    or ""
                                ).strip()
                                cam = str(it.get("caminho_final") or it.get("caminho") or it.get("path") or nome).strip()
                                if nome:
                                    _adicionar(nome, cam)
                elif ext_f == ".csv":
                    with p.open("r", encoding="utf-8-sig", newline="") as f:
                        for row in csv.DictReader(f):
                            nome = str(
                                row.get("nome_padronizado")
                                or row.get("nome_arquivo")
                                or row.get("nome")
                                or row.get("titulo")
                                or ""
                            ).strip()
                            cam = str(row.get("caminho_final") or row.get("caminho") or nome).strip()
                            if nome:
                                _adicionar(nome, cam)
                else:
                    for linha in p.read_text(encoding="utf-8", errors="ignore").splitlines():
                        limpa = linha.strip()
                        if limpa and not limpa.startswith("#"):
                            _adicionar(Path(limpa).name, limpa)
            except (OSError, json.JSONDecodeError):
                continue

    if incluir_saf_uri:
        bin_ls = _binario_termux("termux-saf-ls")
        if bin_ls:
            fila: deque[tuple[str, int]] = deque([(incluir_saf_uri, 0)])
            uris_visitados: set[str] = {incluir_saf_uri}
            while fila:
                uri_atual, prof = fila.popleft()
                rc, out, _, timed_out = _executar_cmd_curto(
                    [bin_ls, uri_atual],
                    timeout=timeout_termux,
                )
                if timed_out or rc != 0 or not out:
                    continue
                try:
                    itens_saf = json.loads(out)
                except json.JSONDecodeError:
                    continue
                if not isinstance(itens_saf, list):
                    continue
                for it in itens_saf:
                    if not isinstance(it, dict):
                        continue
                    nome = str(it.get("name") or "").strip()
                    tipo_doc = str(it.get("type") or "").strip()
                    uri_item = str(it.get("uri") or uri_atual).strip()
                    if not nome or nome.startswith("."):
                        continue
                    nome_low = nome.lower()
                    if nome_low.endswith(".sdr") or nome_low in (".cache", "dictionaries"):
                        continue
                    if tipo_doc == "vnd.android.document/directory":
                        if prof < 4 and uri_item and uri_item not in uris_visitados:
                            uris_visitados.add(uri_item)
                            fila.append((uri_item, prof + 1))
                    elif Path(nome).suffix.lower() in EXTENSOES_KINDLE:
                        _adicionar(nome, uri_item, Path(nome).suffix.lower())

    return catalogo


def encontrar_duplicata_kindle(
    pdf: Path,
    catalogo_kindle: Sequence[LivroNoKindle],
    titulo_meta: str = "",
    autor_meta: str = "",
) -> Optional[tuple[LivroNoKindle, float, str]]:
    """Compara tokens normalizados de título/autor do PDF com livros existentes no Kindle."""
    if not catalogo_kindle:
        return None

    stem_pdf, tokens_nome, vols_nome = _tokenizar_livro(pdf.stem)
    _, tokens_titulo_m, vols_t = _tokenizar_livro(titulo_meta) if titulo_meta else ("", set(), set())
    _, tokens_autor, _ = _tokenizar_livro(autor_meta) if autor_meta else ("", set(), set())

    # Se não veio autor via metadado, tenta inferir lado autor em "Autor - Título..."
    if not tokens_autor and " - " in pdf.stem:
        partes_nome = [p.strip() for p in pdf.stem.split(" - ") if p.strip()]
        if len(partes_nome) >= 2:
            _, t_esq, _ = _tokenizar_livro(partes_nome[0])
            _, t_dir, _ = _tokenizar_livro(" - ".join(partes_nome[1:]))
            if 1 <= len(t_esq) <= 4 and len(t_dir) >= 1:
                tokens_autor = t_esq
                tokens_titulo_m = tokens_titulo_m or t_dir

    tokens_titulo = (tokens_titulo_m - tokens_autor) or (tokens_nome - tokens_autor) or tokens_nome
    tokens_pdf = tokens_titulo | tokens_autor
    vols_pdf = vols_t or vols_nome

    if not tokens_pdf and not stem_pdf:
        return None

    melhor: Optional[tuple[LivroNoKindle, float, str]] = None
    melhor_chave = (-1.0, -1)

    for livro in catalogo_kindle:
        # Evita falso positivo entre volumes diferentes (ex.: Vol 1 vs Vol 2)
        if vols_pdf and livro.volumes and vols_pdf.isdisjoint(livro.volumes):
            continue

        if _normalizar_texto(pdf.stem) == livro.stem_norm or (
            titulo_meta and _normalizar_texto(titulo_meta) == livro.stem_norm
        ):
            return livro, 1.0, "título normalizado idêntico"

        if not tokens_pdf or not livro.tokens:
            continue

        # Se ambos informam autor explícito sem interseção (ex.: by Outro), evita falso positivo
        if tokens_autor and livro.tokens_autor and not (
            livro.tokens_autor <= tokens_autor
            or tokens_autor <= livro.tokens_autor
            or bool(tokens_autor & livro.tokens_autor)
        ):
            continue

        # Separa tokens de título do livro no Kindle removendo autor conhecido/abreviado,
        # evitando que livros diferentes do mesmo autor deem falso positivo.
        remover_autor = tokens_autor | livro.tokens_autor
        tokens_k_titulo = (livro.tokens - remover_autor) if remover_autor else livro.tokens
        if not tokens_k_titulo:
            continue

        comum_t = tokens_titulo & tokens_k_titulo
        if not comum_t:
            continue

        menor_t = min(len(tokens_titulo), len(tokens_k_titulo))
        cob_t = len(comum_t) / menor_t
        jaccard_t = len(comum_t) / len(tokens_titulo | tokens_k_titulo)

        autor_bate = bool(tokens_autor & livro.tokens) or (
            bool(tokens_autor) and bool(livro.tokens_autor) and livro.tokens_autor <= tokens_autor
        )

        eh_match = False
        if len(comum_t) >= 2 and cob_t >= 0.70 and jaccard_t >= 0.45:
            eh_match = True
        elif len(comum_t) == 1 and menor_t == 1 and jaccard_t >= 0.45:
            tok_unico = next(iter(comum_t))
            if autor_bate or (len(tok_unico) >= 6 and len(tokens_titulo | tokens_k_titulo) == 1):
                eh_match = True

        if eh_match:
            chave = (jaccard_t, len(comum_t))
            if chave > melhor_chave:
                melhor_chave = chave
                tokens_str = ", ".join(sorted(comum_t)[:5])
                melhor = (
                    livro,
                    round(cob_t, 2),
                    f"título em comum ({int(cob_t * 100)}%, J={jaccard_t:.2f}): {tokens_str}",
                )

    return melhor


def _parsear_especificacao_indices(expr: str) -> Optional[set[int]]:
    """Converte especificações como '1,3,5-7' em conjunto de índices 1-based."""
    if not _INDICE_SPEC_RE.match(expr):
        return None
    indices: set[int] = set()
    for parte in expr.split(","):
        pedaco = parte.strip()
        if "-" in pedaco:
            ini_s, fim_s = pedaco.split("-", 1)
            ini, fim = int(ini_s.strip()), int(fim_s.strip())
            if ini > fim:
                ini, fim = fim, ini
            indices.update(range(ini, fim + 1))
        else:
            indices.add(int(pedaco))
    return indices


def carregar_regras_exclusao(
    excluir_args: Sequence[str],
    listas_ignorar: Sequence[str],
) -> list[str]:
    """Reúne padrões e índices de exclusão de --excluir e --lista-ignorar."""
    regras: list[str] = [r.strip() for r in excluir_args if r and r.strip()]

    for caminho_str in listas_ignorar:
        p = Path(caminho_str).expanduser()
        if not p.is_file():
            raise FileNotFoundError(f"Arquivo de lista para ignorar não encontrado: {p}")
        ext = p.suffix.lower()
        if ext == ".json":
            dados = json.loads(p.read_text(encoding="utf-8"))
            itens = dados.get("ignorar", dados.get("livros", dados)) if isinstance(dados, dict) else dados
            if isinstance(itens, list):
                for it in itens:
                    if isinstance(it, str) and it.strip():
                        regras.append(it.strip())
                    elif isinstance(it, int):
                        regras.append(str(it))
                    elif isinstance(it, dict):
                        val = str(it.get("nome") or it.get("padrao") or it.get("titulo") or it.get("caminho") or "").strip()
                        if val:
                            regras.append(val)
        elif ext == ".csv":
            with p.open("r", encoding="utf-8-sig", newline="") as f:
                for row in csv.DictReader(f):
                    val = str(row.get("padrao") or row.get("nome") or row.get("titulo") or row.get("caminho_final") or "").strip()
                    if val:
                        regras.append(val)
        else:
            for linha in p.read_text(encoding="utf-8", errors="ignore").splitlines():
                limpa = linha.strip()
                if limpa and not limpa.startswith("#"):
                    regras.append(limpa)

    return regras


def _casa_regra_texto(
    regra: str,
    pdf: Path,
    titulo_meta: str = "",
    autor_meta: str = "",
) -> bool:
    """Verifica se uma regra glob ou substring normalizada casa com o PDF."""
    alvos_brutos = [pdf.name, str(pdf)]
    if titulo_meta or autor_meta:
        alvos_brutos.append(f"{autor_meta} - {titulo_meta}".strip(" -"))

    tem_glob = any(ch in regra for ch in ("*", "?", "["))
    if tem_glob:
        regra_low = regra.lower()
        return any(fnmatch.fnmatch(a.lower(), regra_low) for a in alvos_brutos)

    regra_norm = _normalizar_texto(regra)
    if not regra_norm:
        return False
    return any(regra_norm in _normalizar_texto(a) for a in alvos_brutos)


def filtrar_pdfs_excluidos(
    pdfs: Sequence[Path],
    regras: Sequence[str],
    metadados: Optional[dict[str, tuple[str, str]]] = None,
) -> tuple[list[Path], list[ItemEnvio]]:
    """Separa PDFs mantidos dos excluídos por --excluir / --lista-ignorar."""
    if not regras:
        return list(pdfs), []

    indices_excluir: set[int] = set()
    regras_texto: list[str] = []
    for regra in regras:
        parsed_idx = _parsear_especificacao_indices(regra)
        if parsed_idx is not None:
            indices_excluir.update(parsed_idx)
        else:
            regras_texto.append(regra)

    mantidos: list[Path] = []
    excluidos: list[ItemEnvio] = []
    meta_map = metadados or {}

    for idx, pdf in enumerate(pdfs, start=1):
        titulo_m, autor_m = meta_map.get(str(pdf), meta_map.get(str(pdf.resolve()) if pdf.exists() else str(pdf), ("", "")))
        motivo = ""
        if idx in indices_excluir:
            motivo = f"Índice #{idx} excluído pelo usuário"
        else:
            for r in regras_texto:
                if _casa_regra_texto(r, pdf, titulo_m, autor_m):
                    motivo = f"Regra de exclusão: '{r}'"
                    break

        if motivo:
            tam_mb = _fmt_mb(pdf.stat().st_size) if pdf.is_file() else 0.0
            excluidos.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="filtro",
                    status="excluido_usuario",
                    destino="(ignorado)",
                    aviso=motivo,
                )
            )
        else:
            mantidos.append(pdf)

    return mantidos, excluidos


def carregar_config(caminho: Path = ARQ_CONFIG_PADRAO) -> dict[str, Any]:
    """Carrega configuração não-sensível do usuário, filtrando chaves proibidas."""
    if not caminho.is_file():
        return {}
    try:
        bruto = json.loads(caminho.read_text(encoding="utf-8"))
        if not isinstance(bruto, dict):
            return {}
        return {
            k: v for k, v in bruto.items()
            if k in CHAVES_CONFIG_PERMITIDAS
            and not any(t in k.lower() for t in TERMOS_PROIBIDOS_CONFIG)
        }
    except (OSError, json.JSONDecodeError):
        return {}


def salvar_config(dados: dict[str, Any], caminho: Path = ARQ_CONFIG_PADRAO) -> Path:
    """Salva exclusivamente preferências não-sensíveis com permissão 0600."""
    limpo: dict[str, Any] = {}
    for k, v in dados.items():
        if k not in CHAVES_CONFIG_PERMITIDAS:
            continue
        if any(t in k.lower() for t in TERMOS_PROIBIDOS_CONFIG):
            continue
        if v is not None and v != "":
            limpo[k] = v

    caminho.parent.mkdir(parents=True, exist_ok=True)
    caminho.write_text(
        json.dumps(limpo, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    os.chmod(caminho, 0o600)
    return caminho


def _analisar_volume_externo(vol: Path) -> Optional[AlvoCabo]:
    """Avalia se um volume em /storage/<UUID> ou /mnt/media_rw/<UUID> é um Kindle."""
    if not vol.is_dir():
        return None

    try:
        itens = {p.name: p for p in vol.iterdir()}
    except PermissionError:
        return AlvoCabo(
            tipo="ums",
            nome=f"Volume {vol.name} (sem permissão de listagem)",
            caminho_raiz=vol,
            caminho_documents=vol / "documents",
            confianca="baixa",
            gravavel=False,
            detalhes="Acesso negado pelo FUSE/Android; conceda permissão ou use SAF/staging.",
        )
    except OSError as exc:
        return AlvoCabo(
            tipo="ums",
            nome=f"Volume {vol.name}",
            caminho_raiz=vol,
            confianca="baixa",
            gravavel=False,
            detalhes=f"Erro ao inspecionar volume: {exc}",
        )

    pasta_docs: Optional[Path] = None
    for nome_doc in MARCADORES_KINDLE_VOLUMES:
        if nome_doc in itens and itens[nome_doc].is_dir():
            pasta_docs = itens[nome_doc]
            break

    marcadores_kindle = [m for m in MARCADORES_SISTEMA_KINDLE if m in itens]
    versao_txt = vol / "system" / "version.txt"
    eh_kindle_confirmado = False
    detalhe_extra = ""
    if versao_txt.is_file():
        try:
            cab = versao_txt.read_text(encoding="utf-8", errors="ignore")[:120]
            if "kindle" in cab.lower():
                eh_kindle_confirmado = True
                detalhe_extra = cab.splitlines()[0].strip()
        except OSError:
            pass

    if pasta_docs and (eh_kindle_confirmado or len(marcadores_kindle) >= 1):
        gravavel = os.access(pasta_docs, os.W_OK)
        return AlvoCabo(
            tipo="ums",
            nome=f"Kindle USB ({vol.name})",
            caminho_raiz=vol,
            caminho_documents=pasta_docs,
            confianca="alta",
            gravavel=gravavel,
            detalhes=detalhe_extra or f"Marcadores Kindle: {', '.join(marcadores_kindle)}",
        )

    if pasta_docs:
        gravavel = os.access(pasta_docs, os.W_OK)
        return AlvoCabo(
            tipo="ums",
            nome=f"Volume USB com documents/ ({vol.name})",
            caminho_raiz=vol,
            caminho_documents=pasta_docs,
            confianca="media",
            gravavel=gravavel,
            detalhes="Pasta documents/ encontrada sem pasta system/ típica do Kindle.",
        )

    return None


def _descobrir_volumes_storage() -> tuple[list[Path], list[str]]:
    """Lista volumes externos reais visíveis em /storage, /mnt/media_rw e Termux external-*."""
    volumes: list[Path] = []
    vistos: set[str] = set()
    avisos: list[str] = []

    for base in (Path("/storage"), Path("/mnt/media_rw")):
        if not base.is_dir():
            continue
        try:
            for entry in sorted(base.iterdir()):
                if entry.name in ("emulated", "self", "enc_emulated"):
                    continue
                if entry.is_dir() and _UUID_VOL_RE.match(entry.name):
                    key = str(entry)
                    if key not in vistos:
                        vistos.add(key)
                        volumes.append(entry)
        except PermissionError:
            avisos.append(f"Sem permissão para listar {base}.")
        except OSError as exc:
            avisos.append(f"Erro ao listar {base}: {exc}")

    # Termux cria symlinks ~/storage/external-1 -> /storage/<UUID>/Android/data/...
    if TERMUX_STORAGE_HOME.is_dir():
        try:
            for link in sorted(TERMUX_STORAGE_HOME.glob("external-*")):
                try:
                    alvo = link.resolve()
                except OSError:
                    continue
                partes = alvo.parts
                if len(partes) >= 3 and partes[1] == "storage" and partes[2] not in ("emulated", "self"):
                    raiz_vol = Path("/storage") / partes[2]
                    if raiz_vol.is_dir() and str(raiz_vol) not in vistos:
                        vistos.add(str(raiz_vol))
                        volumes.append(raiz_vol)
        except OSError:
            pass

    return volumes, avisos


def _detectar_alvos_saf(timeout: float = 10.0) -> tuple[list[AlvoCabo], list[str]]:
    """Consulta diretórios SAF autorizados no Android via termux-saf-dirs (com timeout)."""
    bin_saf = _binario_termux("termux-saf-dirs")
    if not bin_saf:
        return [], ["termux-saf-dirs não encontrado (opcional para modo MTP/SAF)."]

    rc, out, err, timed_out = _executar_cmd_curto([bin_saf], timeout=timeout)
    if timed_out:
        return [], [
            "termux-saf-dirs expirou dentro do PRoot (Termux:API não respondeu a tempo). "
            "Para MTP via SAF, execute no Termux nativo ou use --modo staging."
        ]
    if rc != 0 or not out:
        msg = err or f"código {rc}"
        return [], [f"termux-saf-dirs indisponível ({msg})."]

    try:
        itens = json.loads(out)
    except json.JSONDecodeError:
        return [], ["Saída não-JSON recebida de termux-saf-dirs."]

    if not isinstance(itens, list):
        return [], []

    alvos: list[AlvoCabo] = []
    for item in itens:
        if not isinstance(item, dict):
            continue
        uri = str(item.get("uri") or "")
        nome = str(item.get("name") or uri or "SAF")
        if not uri:
            continue
        eh_mtp = "mtp" in uri.lower() or "kindle" in nome.lower()
        eh_docs = "documents" in nome.lower() or "kindle" in nome.lower()
        conf = "alta" if (eh_mtp or eh_docs) else "baixa"
        alvos.append(
            AlvoCabo(
                tipo="saf",
                nome=f"SAF: {nome}",
                saf_uri=uri,
                confianca=conf,
                gravavel=True,
                detalhes=f"URI SAF autorizada: {uri}",
            )
        )
    return alvos, []


def detectar_ambiente_cabo(
    destino_cabo: Optional[str] = None,
    staging_dir: Path = DIR_STAGING_PADRAO,
    timeout_termux: float = 10.0,
    consultar_saf: bool = True,
) -> ResultadoDeteccao:
    """Inspeciona volumes montados, SAF e staging sem gravar nada."""
    res = ResultadoDeteccao(staging_dir=staging_dir)

    if destino_cabo:
        p = Path(destino_cabo).expanduser()
        docs = p / "documents" if (p / "documents").is_dir() else p
        gravavel = docs.is_dir() and os.access(docs, os.W_OK)
        res.alvos_ums.append(
            AlvoCabo(
                tipo="manual",
                nome=f"Destino manual ({p})",
                caminho_raiz=p,
                caminho_documents=docs,
                confianca="alta" if docs.is_dir() else "baixa",
                gravavel=gravavel,
                detalhes="Informado via --destino-cabo." if docs.is_dir() else "Diretório ainda não existe.",
            )
        )
        return res

    volumes, avisos_vol = _descobrir_volumes_storage()
    res.volumes_externos = volumes
    res.avisos.extend(avisos_vol)

    for vol in volumes:
        alvo = _analisar_volume_externo(vol)
        if alvo is not None:
            res.alvos_ums.append(alvo)

    if consultar_saf:
        alvos_saf, avisos_saf = _detectar_alvos_saf(timeout=timeout_termux)
        res.alvos_saf.extend(alvos_saf)
        res.avisos.extend(avisos_saf)

    if not res.alvos_ums and not res.alvos_saf:
        res.mtp_provavel = True

    return res


def imprimir_guia_otg_android(deteccao: ResultadoDeteccao) -> None:
    """Exibe instruções realistas para Android 16 (HyperOS) + Termux + PRoot."""
    print(f"\n{YELLOW}{BOLD}ℹ️  Nenhum Kindle montado como pasta USB gravável foi detectado.{RESET}")
    print("   No Redmi Pad Pro (Android 16 / HyperOS) + Debian PRoot:")
    print("   • Dispositivos USB não montam em /dev/sdX no PRoot.")
    print("   • Kindles recentes (como o Kindle 11ª Geração 2024) conectam por padrão em modo MTP,")
    print("     e não USB Mass Storage (/storage/<UUID>/documents).")
    if deteccao.volumes_externos:
        vols = ", ".join(str(v) for v in deteccao.volumes_externos)
        print(f"   • Volumes externos detectados sem pasta Kindle: {vols}")
    print("\n   Como prosseguir:")
    print(f"   {CYAN}1. Pasta de Transferência (mais simples e confiável em MTP):{RESET}")
    print(f"      Rode com {BOLD}--modo staging{RESET} para copiar os PDFs para {deteccao.staging_dir}/")
    print("      Depois abra o app 'Arquivos' (Files) do tablet, toque no Kindle na barra lateral")
    print("      e mova/copie para a pasta 'documents' do Kindle.")
    print(f"   {CYAN}2. Transferência direta via SAF (após autorizar 1 vez):{RESET}")
    print("      No Termux nativo (fora do PRoot), conecte o Kindle via OTG, aceite o prompt USB")
    print("      do Android e execute: termux-saf-managedir  (selecione Kindle -> documents).")
    print(f"   {CYAN}3. Envio Online:{RESET}")
    print("      Use --modo online (SMTP para @kindle.com, ideal <= 25 MB) ou --modo web (<= 200 MB).")


def _copiar_para_diretorio(
    pdfs: Sequence[Path],
    destino_dir: Path,
    modo_label: str,
    dry_run: bool,
    sobrescrever: bool,
) -> list[ItemEnvio]:
    """Copia (ou simula cópia de) PDFs para um diretório local/montado."""
    resultados: list[ItemEnvio] = []
    if not dry_run:
        destino_dir.mkdir(parents=True, exist_ok=True)

    for pdf in pdfs:
        valido, erro_val = _validar_pdf(pdf)
        if not valido:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=0.0,
                    modo=modo_label,
                    status="erro",
                    erro=erro_val,
                )
            )
            continue

        tam_mb = _fmt_mb(pdf.stat().st_size)
        alvo_arq = destino_dir / pdf.name

        if alvo_arq.exists() and not sobrescrever:
            try:
                if alvo_arq.stat().st_size == pdf.stat().st_size and _sha256_arquivo(alvo_arq) == _sha256_arquivo(pdf):
                    resultados.append(
                        ItemEnvio(
                            arquivo_origem=str(pdf),
                            nome_arquivo=pdf.name,
                            tamanho_mb=tam_mb,
                            modo=modo_label,
                            status="ignorado_duplicado",
                            destino=str(alvo_arq),
                            aviso="Arquivo idêntico já existe no destino (use --sobrescrever para reenviar).",
                        )
                    )
                    continue
            except OSError:
                pass
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo=modo_label,
                    status="ignorado_duplicado",
                    destino=str(alvo_arq),
                    aviso="Arquivo com mesmo nome e conteúdo diferente já existe (use --sobrescrever).",
                )
            )
            continue

        if dry_run:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo=modo_label,
                    status="simulado",
                    destino=str(alvo_arq),
                )
            )
            continue

        try:
            tmp_arq = destino_dir / f".{pdf.name}.tmp.{os.getpid()}"
            shutil.copy2(pdf, tmp_arq)
            os.replace(tmp_arq, alvo_arq)
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo=modo_label,
                    status="enviado",
                    destino=str(alvo_arq),
                )
            )
        except OSError as exc:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo=modo_label,
                    status="erro",
                    destino=str(alvo_arq),
                    erro=str(exc),
                )
            )

    return resultados


def _extrair_uri_saf(saida: str) -> str:
    """Extrai URI retornada por termux-saf-create (texto puro ou JSON)."""
    limpo = saida.strip()
    if limpo.startswith("{"):
        try:
            obj = json.loads(limpo)
            if isinstance(obj, dict) and obj.get("uri"):
                return str(obj["uri"]).strip()
        except json.JSONDecodeError:
            pass
    return limpo.strip('"').strip("'")


def _enviar_via_saf(
    pdfs: Sequence[Path],
    tree_uri: str,
    dry_run: bool,
    timeout_termux: float = 15.0,
) -> list[ItemEnvio]:
    """Envia PDFs via ponte Termux SAF (termux-saf-create + termux-saf-write)."""
    bin_create = _binario_termux("termux-saf-create")
    bin_write = _binario_termux("termux-saf-write")
    resultados: list[ItemEnvio] = []

    if not dry_run and (not bin_create or not bin_write):
        for pdf in pdfs:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=_fmt_mb(pdf.stat().st_size) if pdf.exists() else 0.0,
                    modo="saf",
                    status="erro",
                    destino=tree_uri,
                    erro="Comandos termux-saf-create / termux-saf-write não disponíveis.",
                )
            )
        return resultados

    for pdf in pdfs:
        valido, erro_val = _validar_pdf(pdf)
        if not valido:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=0.0,
                    modo="saf",
                    status="erro",
                    erro=erro_val,
                )
            )
            continue

        tam_mb = _fmt_mb(pdf.stat().st_size)
        if dry_run:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="saf",
                    status="simulado",
                    destino=f"{tree_uri}/{pdf.name}",
                )
            )
            continue

        rc, raw_uri, err, timed_out = _executar_cmd_curto(
            [bin_create, "-t", "application/pdf", tree_uri, pdf.name],  # type: ignore[list-item]
            timeout=max(timeout_termux, 15.0),
        )
        novo_uri = _extrair_uri_saf(raw_uri)
        if timed_out or rc != 0 or not novo_uri:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="saf",
                    status="erro",
                    destino=tree_uri,
                    erro=err or f"Falha ao criar documento SAF (rc={rc})",
                )
            )
            continue

        try:
            with pdf.open("rb") as f_pdf:
                proc = subprocess.run(
                    [bin_write, novo_uri],  # type: ignore[list-item]
                    stdin=f_pdf,
                    capture_output=True,
                    timeout=max(timeout_termux, 300.0),
                )
            if proc.returncode != 0:
                stderr = proc.stderr.decode("utf-8", errors="replace").strip()
                resultados.append(
                    ItemEnvio(
                        arquivo_origem=str(pdf),
                        nome_arquivo=pdf.name,
                        tamanho_mb=tam_mb,
                        modo="saf",
                        status="erro",
                        destino=novo_uri,
                        erro=stderr or f"termux-saf-write retornou {proc.returncode}",
                    )
                )
            else:
                resultados.append(
                    ItemEnvio(
                        arquivo_origem=str(pdf),
                        nome_arquivo=pdf.name,
                        tamanho_mb=tam_mb,
                        modo="saf",
                        status="enviado",
                        destino=novo_uri,
                    )
                )
        except (OSError, subprocess.TimeoutExpired) as exc:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="saf",
                    status="erro",
                    destino=novo_uri,
                    erro=str(exc),
                )
            )

    return resultados


def _avaliar_tamanho_smtp(tam_mb: float, forcar_tamanho: bool) -> tuple[bool, str]:
    """Avalia limites de tamanho para Send-to-Kindle por e-mail."""
    estimativa_mime_mb = round(tam_mb * 1.37, 1)
    if tam_mb > LIMITE_EMAIL_KINDLE_MB and not forcar_tamanho:
        return (
            False,
            f"Excede o limite de {LIMITE_EMAIL_KINDLE_MB:.0f} MB do Send-to-Kindle por e-mail "
            f"({tam_mb:.2f} MB). Use Cabo OTG, Send-to-Kindle Web (até 200 MB) ou reduzir-pdf.",
        )
    if tam_mb > LIMITE_SMTP_PADRAO_MB:
        return (
            True,
            f"ATENÇÃO: {tam_mb:.2f} MB (> {LIMITE_SMTP_PADRAO_MB:.0f} MB; ~{estimativa_mime_mb} MB em Base64). "
            "Provedores como Gmail/Outlook costumam rejeitar; prefira Cabo OTG, Send-to-Kindle Web ou reduzir-pdf.",
        )
    if tam_mb > LIMITE_SMTP_SEGURO_MB:
        return (
            True,
            f"Aviso: {tam_mb:.2f} MB gera ~{estimativa_mime_mb} MB após Base64; "
            "pode atingir o limite de 25 MB de alguns servidores SMTP.",
        )
    return True, ""


def inferir_smtp_por_email(email_remetente: str) -> Optional[tuple[str, int]]:
    """Infere servidor e porta SMTP a partir do domínio do remetente."""
    dominio = email_remetente.split("@")[-1].lower() if "@" in email_remetente else ""
    if dominio in ("gmail.com", "googlemail.com"):
        return PRESETS_SMTP["gmail"]
    if dominio in ("outlook.com", "hotmail.com", "live.com", "msn.com"):
        return PRESETS_SMTP["outlook"]
    if "yahoo." in dominio:
        return PRESETS_SMTP["yahoo"]
    if dominio in ("icloud.com", "me.com", "mac.com"):
        return PRESETS_SMTP["icloud"]
    return None


def obter_senha_smtp_segura(dry_run: bool) -> tuple[Optional[str], str]:
    """Obtém senha via env ou getpass sem persistir ou registrar o segredo."""
    env_pass = os.environ.get("KINDLE_SMTP_PASS") or os.environ.get("SMTP_PASS")
    if env_pass:
        return env_pass, "variável de ambiente (KINDLE_SMTP_PASS/SMTP_PASS)"
    if dry_run:
        return None, "não solicitada em --dry-run (usará KINDLE_SMTP_PASS ou getpass no envio real)"
    if not sys.stdin.isatty():
        raise RuntimeError(
            "Senha SMTP não informada. Defina KINDLE_SMTP_PASS no ambiente "
            "ou execute em terminal interativo para digitar com getpass."
        )
    senha = getpass.getpass("App Password / Senha SMTP (oculta, não será salva): ")
    if not senha:
        raise RuntimeError("Senha SMTP vazia; envio cancelado.")
    return senha, "prompt interativo (getpass)"


def montar_mensagem_kindle(
    pdf_path: Path,
    smtp_user: str,
    kindle_email: str,
    converter_kindle: bool = False,
) -> EmailMessage:
    """Constrói EmailMessage MIME com PDF anexado para Send-to-Kindle."""
    msg = EmailMessage()
    msg["From"] = smtp_user
    msg["To"] = kindle_email
    msg["Date"] = formatdate(localtime=True)
    # Assunto 'Convert' solicita conversão Amazon; assunto comum preserva PDF original
    msg["Subject"] = "Convert" if converter_kindle else pdf_path.stem[:120]
    msg.set_content(f"Envio automático para Kindle: {pdf_path.name}")

    dados = pdf_path.read_bytes()
    msg.add_attachment(
        dados,
        maintype="application",
        subtype="pdf",
        filename=pdf_path.name,
    )
    return msg


def enviar_via_smtp(
    pdfs: Sequence[Path],
    kindle_email: str,
    smtp_user: str,
    smtp_host: str,
    smtp_port: int,
    dry_run: bool,
    forcar_tamanho: bool = False,
    converter_kindle: bool = False,
    usar_ssl_direto: Optional[bool] = None,
    smtp_factory: Optional[Callable[..., Any]] = None,
) -> list[ItemEnvio]:
    """Envia PDFs individualmente via SMTP TLS/STARTTLS para Send-to-Kindle."""
    if not _EMAIL_RE.match(kindle_email):
        raise ValueError(f"Endereço Kindle inválido: {kindle_email}")
    if not _EMAIL_RE.match(smtp_user):
        raise ValueError(f"E-mail remetente SMTP inválido: {smtp_user}")

    resultados_idx: dict[int, ItemEnvio] = {}
    elegiveis: list[tuple[int, Path, float, str]] = []

    for idx, pdf in enumerate(pdfs):
        valido, erro_val = _validar_pdf(pdf)
        if not valido:
            resultados_idx[idx] = ItemEnvio(
                arquivo_origem=str(pdf),
                nome_arquivo=pdf.name,
                tamanho_mb=0.0,
                modo="online",
                status="erro",
                destino=kindle_email,
                erro=erro_val,
            )
            continue

        tam_mb = _fmt_mb(pdf.stat().st_size)
        permitido, aviso_tam = _avaliar_tamanho_smtp(tam_mb, forcar_tamanho)
        if not permitido:
            resultados_idx[idx] = ItemEnvio(
                arquivo_origem=str(pdf),
                nome_arquivo=pdf.name,
                tamanho_mb=tam_mb,
                modo="online",
                status="bloqueado_tamanho",
                destino=kindle_email,
                erro=aviso_tam,
            )
            continue

        elegiveis.append((idx, pdf, tam_mb, aviso_tam))

    if not elegiveis:
        return [resultados_idx[i] for i in range(len(pdfs))]

    if dry_run:
        _, origem_cred = obter_senha_smtp_segura(dry_run=True)
        aviso_dom = ""
        if not _KINDLE_DOMAIN_RE.search(kindle_email):
            aviso_dom = "Aviso: endereço destino não termina em @kindle.com. "
        for idx, pdf, tam_mb, aviso_tam in elegiveis:
            msg_aviso = f"{aviso_dom}{aviso_tam}".strip()
            resultados_idx[idx] = ItemEnvio(
                arquivo_origem=str(pdf),
                nome_arquivo=pdf.name,
                tamanho_mb=tam_mb,
                modo="online",
                status="simulado",
                destino=f"{kindle_email} via {smtp_host}:{smtp_port} ({origem_cred})",
                aviso=msg_aviso,
            )
        return [resultados_idx[i] for i in range(len(pdfs))]

    senha, _ = obter_senha_smtp_segura(dry_run=False)
    if not senha:
        raise RuntimeError("Senha SMTP indisponível.")

    ssl_direto = usar_ssl_direto if usar_ssl_direto is not None else (smtp_port == 465)
    ctx = ssl.create_default_context()

    def _conectar() -> Any:
        if smtp_factory is not None:
            return smtp_factory(smtp_host, smtp_port, ssl_direto, ctx)
        if ssl_direto:
            return smtplib.SMTP_SSL(smtp_host, smtp_port, timeout=60, context=ctx)
        srv = smtplib.SMTP(smtp_host, smtp_port, timeout=60)
        srv.ehlo()
        srv.starttls(context=ctx)
        srv.ehlo()
        return srv

    try:
        with _conectar() as servidor:
            servidor.login(smtp_user, senha)
            for idx, pdf, tam_mb, aviso_tam in elegiveis:
                try:
                    msg = montar_mensagem_kindle(
                        pdf,
                        smtp_user=smtp_user,
                        kindle_email=kindle_email,
                        converter_kindle=converter_kindle,
                    )
                    servidor.send_message(msg)
                    resultados_idx[idx] = ItemEnvio(
                        arquivo_origem=str(pdf),
                        nome_arquivo=pdf.name,
                        tamanho_mb=tam_mb,
                        modo="online",
                        status="enviado",
                        destino=kindle_email,
                        aviso=aviso_tam,
                    )
                except (smtplib.SMTPException, OSError) as exc:
                    resultados_idx[idx] = ItemEnvio(
                        arquivo_origem=str(pdf),
                        nome_arquivo=pdf.name,
                        tamanho_mb=tam_mb,
                        modo="online",
                        status="erro",
                        destino=kindle_email,
                        erro=f"Falha SMTP ao enviar {pdf.name}: {exc}",
                    )
    except smtplib.SMTPAuthenticationError:
        raise RuntimeError(
            "Falha de autenticação SMTP. Para Gmail/Yahoo/iCloud, use uma 'Senha de App' "
            "(App Password) e lembre de autorizar seu e-mail remetente nas Configurações da Amazon "
            "-> Gerenciar seu conteúdo e dispositivos -> Preferências -> Documentos Pessoais."
        )
    except (smtplib.SMTPException, OSError, ssl.SSLError) as exc:
        raise RuntimeError(f"Erro de conexão SMTP com {smtp_host}:{smtp_port}: {exc}")

    return [resultados_idx[i] for i in range(len(pdfs))]


def _enviar_via_web_guia(pdfs: Sequence[Path], dry_run: bool) -> list[ItemEnvio]:
    """Valida limites para Send-to-Kindle Web (até 200 MB) e exibe instruções."""
    resultados: list[ItemEnvio] = []
    for pdf in pdfs:
        valido, erro_val = _validar_pdf(pdf)
        if not valido:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=0.0,
                    modo="web",
                    status="erro",
                    erro=erro_val,
                )
            )
            continue
        tam_mb = _fmt_mb(pdf.stat().st_size)
        if tam_mb > LIMITE_WEB_KINDLE_MB:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="web",
                    status="bloqueado_tamanho",
                    destino=URL_SEND_TO_KINDLE_WEB,
                    erro=f"Excede 200 MB do Send-to-Kindle Web ({tam_mb:.2f} MB). Use cabo OTG ou reduzir-pdf.",
                )
            )
        else:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="web",
                    status="simulado" if dry_run else "enviado",
                    destino=URL_SEND_TO_KINDLE_WEB,
                    aviso="Pronto para upload manual na página Send-to-Kindle Web.",
                )
            )

    if not dry_run:
        bin_url = _binario_termux("termux-open-url")
        if bin_url:
            _executar_cmd_curto([bin_url, URL_SEND_TO_KINDLE_WEB], timeout=3.0)
        else:
            try:
                webbrowser.open(URL_SEND_TO_KINDLE_WEB)
            except Exception:
                pass
    return resultados


def _enviar_via_android_share(pdfs: Sequence[Path], dry_run: bool) -> list[ItemEnvio]:
    """Dispara compartilhamento Android (app Kindle) via termux-open --send."""
    bin_open = _binario_termux("termux-open")
    resultados: list[ItemEnvio] = []
    for pdf in pdfs:
        valido, erro_val = _validar_pdf(pdf)
        if not valido:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=0.0,
                    modo="android-share",
                    status="erro",
                    erro=erro_val,
                )
            )
            continue
        tam_mb = _fmt_mb(pdf.stat().st_size)
        if dry_run:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="android-share",
                    status="simulado",
                    destino="Intent Android SEND (app Kindle)",
                )
            )
            continue
        if not bin_open:
            resultados.append(
                ItemEnvio(
                    arquivo_origem=str(pdf),
                    nome_arquivo=pdf.name,
                    tamanho_mb=tam_mb,
                    modo="android-share",
                    status="erro",
                    erro="termux-open não disponível.",
                )
            )
            continue
        rc, _, err, timed_out = _executar_cmd_curto(
            [bin_open, "--send", "--content-type", "application/pdf", str(pdf)],
            timeout=5.0,
        )
        resultados.append(
            ItemEnvio(
                arquivo_origem=str(pdf),
                nome_arquivo=pdf.name,
                tamanho_mb=tam_mb,
                modo="android-share",
                status="enviado" if (not timed_out and rc == 0) else "erro",
                destino="Intent Android SEND",
                erro="" if (not timed_out and rc == 0) else (err or f"rc={rc}"),
            )
        )
    return resultados


def _filtrar_duplicados_kindle(
    pdfs: Sequence[Path],
    catalogo_kindle: Sequence[LivroNoKindle],
    metadados: Optional[dict[str, tuple[str, str]]],
    auto: bool,
    dry_run: bool,
    incluir_existentes: bool,
) -> tuple[list[Path], list[ItemEnvio]]:
    """Identifica e pula (ou pede confirmação) livros que já existem no Kindle."""
    if incluir_existentes or not catalogo_kindle:
        return list(pdfs), []

    mantidos: list[Path] = []
    pulados: list[ItemEnvio] = []
    meta_map = metadados or {}

    for pdf in pdfs:
        chave_res = str(pdf.resolve()) if pdf.exists() else str(pdf)
        titulo_m, autor_m = meta_map.get(str(pdf), meta_map.get(chave_res, ("", "")))
        match = encontrar_duplicata_kindle(
            pdf,
            catalogo_kindle=catalogo_kindle,
            titulo_meta=titulo_m,
            autor_meta=autor_m,
        )
        if not match:
            mantidos.append(pdf)
            continue

        livro_k, _, motivo = match
        if not dry_run and not auto and sys.stdin.isatty():
            if _confirmar_acao(
                f"Possível duplicata já no Kindle ('{livro_k.nome}') para '{pdf.name}' [{motivo}]. Enviar mesmo assim?",
                auto=False,
                dry_run=False,
            ):
                mantidos.append(pdf)
                continue

        tam_mb = _fmt_mb(pdf.stat().st_size) if pdf.is_file() else 0.0
        pulados.append(
            ItemEnvio(
                arquivo_origem=str(pdf),
                nome_arquivo=pdf.name,
                tamanho_mb=tam_mb,
                modo="dedup_kindle",
                status="ignorado_ja_no_kindle",
                destino=livro_k.caminho,
                aviso=f"Provável livro já no Kindle: '{livro_k.nome}' ({motivo}).",
            )
        )

    return mantidos, pulados


def imprimir_diagnostico(
    deteccao: ResultadoDeteccao,
    config: dict[str, Any],
    catalogo_kindle: Sequence[LivroNoKindle] = (),
) -> None:
    """Imprime relatório de diagnóstico de hardware/armazenamento/SMTP."""
    print(f"\n{BOLD}{CYAN}🔍 Diagnóstico de Envio para Kindle (Redmi Pad Pro / Android 16 + PRoot){RESET}")
    print("-" * 72)
    print(f"• Pasta de staging padrão : {deteccao.staging_dir}")
    print(f"• Volumes em /storage     : {len(deteccao.volumes_externos)} encontrado(s)")
    for v in deteccao.volumes_externos:
        print(f"    - {v}")

    if deteccao.alvos_ums:
        print(f"• Alvos USB/Mass Storage  :")
        for a in deteccao.alvos_ums:
            perm = "gravável" if a.gravavel else "somente leitura/bloqueado"
            print(f"    - [{a.confianca}] {a.nome} -> {a.caminho_documents} ({perm})")
            if a.detalhes:
                print(f"      {DIM}{a.detalhes}{RESET}")
    else:
        print(f"• Alvos USB/Mass Storage  : {YELLOW}nenhum Kindle UMS montado{RESET}")

    if deteccao.alvos_saf:
        print(f"• Árvores SAF autorizadas :")
        for a in deteccao.alvos_saf:
            print(f"    - [{a.confianca}] {a.nome} ({a.saf_uri})")
    else:
        print("• Árvores SAF autorizadas : nenhuma detectada")

    if catalogo_kindle:
        print(f"• Livros já no Kindle     : {len(catalogo_kindle)} título(s) indexado(s)")

    for av in deteccao.avisos:
        print(f"  {YELLOW}⚠ {av}{RESET}")

    print("\n• Configuração Online (sem segredos):")
    print(f"    - kindle_email   : {config.get('kindle_email') or '(não definido)'}")
    print(f"    - smtp_user      : {config.get('smtp_user') or '(não definido)'}")
    print(f"    - smtp_host/port : {config.get('smtp_host') or '(auto)'}:{config.get('smtp_port') or '(auto)'}")
    tem_env = bool(os.environ.get("KINDLE_SMTP_PASS") or os.environ.get("SMTP_PASS"))
    print(f"    - KINDLE_SMTP_PASS: {'[DEFINIDA NO AMBIENTE]' if tem_env else '[não definida — usará getpass]'}")

    if deteccao.mtp_provavel:
        imprimir_guia_otg_android(deteccao)


def imprimir_resumo_envio(itens: Sequence[ItemEnvio], dry_run: bool) -> None:
    """Exibe resumo formatado de todos os itens processados."""
    titulo = "SIMULAÇÃO (--dry-run)" if dry_run else "RESULTADO DO ENVIO"
    print(f"\n{BOLD}{CYAN}📚 {titulo} — {len(itens)} arquivo(s){RESET}")
    print("-" * 72)
    for item in itens:
        cor = {
            "enviado": GREEN,
            "simulado": CYAN,
            "ignorado_duplicado": YELLOW,
            "ignorado_ja_no_kindle": YELLOW,
            "excluido_usuario": DIM,
            "bloqueado_tamanho": RED,
            "erro": RED,
        }.get(item.status, "")
        print(f"{cor}[{item.status.upper()}]{RESET} {item.nome_arquivo} ({item.tamanho_mb:.2f} MB) -> {item.destino}")
        if item.aviso:
            print(f"   {YELLOW}⚠ {item.aviso}{RESET}")
        if item.erro:
            print(f"   {RED}✖ {item.erro}{RESET}")

    contagem: dict[str, int] = {}
    for item in itens:
        contagem[item.status] = contagem.get(item.status, 0) + 1
    resumo_str = ", ".join(f"{k}: {v}" for k, v in sorted(contagem.items()))
    print("-" * 72)
    print(f"{BOLD}Resumo:{RESET} {resumo_str}")


def salvar_relatorio_envio(
    itens: Sequence[ItemEnvio],
    caminho: Path,
    dry_run: bool,
    modo: str,
) -> Path:
    """Grava relatório JSON auditável sem incluir qualquer dado sensível."""
    payload = {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "modo": modo,
        "dry_run": dry_run,
        "total": len(itens),
        "itens": [asdict(i) for i in itens],
    }
    caminho.parent.mkdir(parents=True, exist_ok=True)
    caminho.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return caminho


def _confirmar_acao(pergunta: str, auto: bool, dry_run: bool) -> bool:
    """Solicita confirmação interativa salvo em --auto ou --dry-run."""
    if dry_run or auto:
        return True
    if not sys.stdin.isatty():
        return False
    resp = input(f"{pergunta} [s/N]: ").strip().lower()
    return resp in ("s", "sim", "y", "yes")


def _resolver_parametros_smtp(
    args: argparse.Namespace,
    config: dict[str, Any],
) -> tuple[str, str, str, int]:
    """Resolve parâmetros SMTP a partir de CLI, config não-sensível e presets."""
    kindle_email = args.kindle_email or config.get("kindle_email") or ""
    smtp_user = args.smtp_user or config.get("smtp_user") or ""
    smtp_host = args.smtp_host or config.get("smtp_host") or ""
    smtp_port = args.smtp_port or config.get("smtp_port") or 0

    if not kindle_email and sys.stdin.isatty() and not args.auto:
        kindle_email = input("E-mail do Kindle (ex.: usuario@kindle.com): ").strip()
    if not smtp_user and sys.stdin.isatty() and not args.auto:
        smtp_user = input("E-mail remetente autorizado na Amazon: ").strip()

    preset = args.smtp_preset or config.get("smtp_preset")
    if preset and preset.lower() in PRESETS_SMTP:
        p_host, p_port = PRESETS_SMTP[preset.lower()]
        smtp_host = smtp_host or p_host
        smtp_port = smtp_port or p_port

    if not smtp_host or not smtp_port:
        inferido = inferir_smtp_por_email(smtp_user)
        if inferido:
            smtp_host = smtp_host or inferido[0]
            smtp_port = smtp_port or inferido[1]

    if not smtp_host and sys.stdin.isatty() and not args.auto:
        smtp_host = input("Servidor SMTP (ex.: smtp.gmail.com): ").strip()
    if not smtp_port:
        smtp_port = 465 if args.smtp_ssl else 587

    if not kindle_email or not smtp_user or not smtp_host:
        raise ValueError(
            "Parâmetros online incompletos. Informe --kindle-email, --smtp-user e --smtp-host "
            "(ou --smtp-preset gmail|outlook|yahoo|icloud)."
        )
    return kindle_email, smtp_user, smtp_host, int(smtp_port)


def _executar_menu_interativo(
    args: argparse.Namespace,
    config: dict[str, Any],
) -> argparse.Namespace:
    """Menu interativo simples quando chamado sem entradas nem modo detectar."""
    print(f"\n{BOLD}{CYAN}📖 Enviador de Livros PDF para Kindle{RESET}")
    print("1. Detectar Kindle / diagnosticar conexão USB/OTG/SAF")
    print("2. Enviar PDFs via Cabo OTG (ou pasta de staging)")
    print("3. Enviar PDFs Online (Send-to-Kindle via SMTP)")
    print("4. Validar PDFs para Send-to-Kindle Web (até 200 MB)")
    print("0. Sair")
    escolha = input("\nEscolha uma opção [1]: ").strip() or "1"

    if escolha == "0":
        sys.exit(0)
    if escolha == "1":
        args.modo = "detectar"
        return args

    caminho = input("Caminho do arquivo PDF, pasta ou relatório JSON: ").strip()
    if caminho:
        args.entradas = [caminho]
    if escolha == "2":
        args.modo = "auto"
    elif escolha == "3":
        args.modo = "online"
    elif escolha == "4":
        args.modo = "web"

    sim = input("Executar primeiro em simulação (--dry-run)? [S/n]: ").strip().lower()
    if sim in ("", "s", "sim", "y", "yes"):
        args.dry_run = True
    return args


def construir_parser() -> argparse.ArgumentParser:
    """Constrói o parser CLI completo."""
    parser = argparse.ArgumentParser(
        prog="enviar-kindle",
        description="Envio automático de livros PDF padronizados para o Kindle (Cabo OTG/SAF/Staging e Online).",
    )
    parser.add_argument(
        "entradas",
        nargs="*",
        help="Arquivos PDF, pastas com PDFs ou relatório JSON/CSV de padronizar_livros.py.",
    )
    parser.add_argument(
        "--relatorio",
        help="Arquivo JSON ou CSV gerado por padronizar_livros.py.",
    )
    parser.add_argument(
        "--modo",
        choices=("auto", "cabo", "saf", "staging", "online", "web", "android-share", "detectar"),
        default="auto",
        help="Método de envio ou diagnóstico (padrão: auto).",
    )
    parser.add_argument(
        "-r", "--recursivo",
        action="store_true",
        help="Buscar PDFs recursivamente ao informar diretórios.",
    )
    parser.add_argument(
        "-n", "--dry-run",
        action="store_true",
        help="Simula toda a operação sem copiar, criar arquivos ou enviar e-mails.",
    )
    parser.add_argument(
        "-y", "--auto",
        action="store_true",
        help="Executa sem confirmações interativas.",
    )
    parser.add_argument(
        "--sobrescrever",
        action="store_true",
        help="Sobrescreve arquivos existentes no destino em vez de pular.",
    )
    parser.add_argument(
        "--kindle-existente",
        action="append",
        default=[],
        help="Pasta do Kindle (.pdf/.epub/.azw3/.kfx/.mobi) ou arquivo .txt/.json/.csv com livros já no Kindle.",
    )
    parser.add_argument(
        "--incluir-existentes-kindle",
        action="store_true",
        help="Envia mesmo livros detectados como provável duplicata já no Kindle.",
    )
    parser.add_argument(
        "--excluir",
        action="append",
        default=[],
        help="Exclui livros por índice (ex.: '1,3,5-7') ou padrão/título (ex.: 'halliday', '*stewart*').",
    )
    parser.add_argument(
        "--lista-ignorar",
        action="append",
        default=[],
        help="Arquivo (.txt/.json/.csv) com padrões ou números de livros a ignorar antes do envio.",
    )
    parser.add_argument(
        "--destino-cabo",
        help="Caminho manual do volume/pasta documents do Kindle (útil para testes ou UUID customizado).",
    )
    parser.add_argument(
        "--destino-staging",
        help=f"Pasta de transferência direta no tablet (padrão: {DIR_STAGING_PADRAO}).",
    )
    parser.add_argument(
        "--subpasta-kindle",
        default="",
        help="Subpasta opcional dentro de documents/ no Kindle (ex.: Matematica).",
    )
    parser.add_argument(
        "--fallback-staging",
        action="store_true",
        help="No modo cabo, cai automaticamente para pasta de staging se Kindle OTG não estiver montado.",
    )
    parser.add_argument(
        "--kindle-email",
        help="Endereço Send-to-Kindle (ex.: usuario@kindle.com).",
    )
    parser.add_argument(
        "--smtp-user",
        help="E-mail remetente autorizado na conta Amazon.",
    )
    parser.add_argument(
        "--smtp-host",
        help="Host SMTP (ex.: smtp.gmail.com).",
    )
    parser.add_argument(
        "--smtp-port",
        type=int,
        help="Porta SMTP (465 para SSL, 587 para STARTTLS).",
    )
    parser.add_argument(
        "--smtp-preset",
        choices=tuple(PRESETS_SMTP.keys()),
        help="Preset de servidor SMTP conhecido.",
    )
    parser.add_argument(
        "--smtp-ssl",
        action="store_true",
        help="Força SSL direto (útil para portas diferentes de 465).",
    )
    parser.add_argument(
        "--converter-kindle",
        action="store_true",
        help="Usa assunto 'Convert' no Send-to-Kindle (não recomendado para livros com equações).",
    )
    parser.add_argument(
        "--forcar-tamanho",
        action="store_true",
        help="Permite tentar envio SMTP acima de 50 MB (não recomendado).",
    )
    parser.add_argument(
        "--salvar-config",
        action="store_true",
        help="Salva preferências não-sensíveis (sem senhas!) em ~/.config/kindle_books/config.json.",
    )
    parser.add_argument(
        "--relatorio-envio",
        help="Salva relatório JSON do envio neste caminho.",
    )
    parser.add_argument(
        "--timeout-termux",
        type=float,
        default=10.0,
        help="Timeout em segundos para comandos termux-saf-* (padrão: 10.0).",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = construir_parser()
    args = parser.parse_args(argv)
    config = carregar_config()

    staging_dir = Path(
        args.destino_staging or config.get("staging_dir") or DIR_STAGING_PADRAO
    ).expanduser()

    if not args.entradas and not args.relatorio and args.modo != "detectar":
        if sys.stdin.isatty():
            args = _executar_menu_interativo(args, config)
        else:
            parser.print_help()
            return 2

    if args.salvar_config:
        cfg_novo = dict(config)
        if args.kindle_email:
            cfg_novo["kindle_email"] = args.kindle_email
        if args.smtp_user:
            cfg_novo["smtp_user"] = args.smtp_user
        if args.smtp_host:
            cfg_novo["smtp_host"] = args.smtp_host
        if args.smtp_port:
            cfg_novo["smtp_port"] = args.smtp_port
        if args.smtp_preset:
            cfg_novo["smtp_preset"] = args.smtp_preset
        if args.destino_staging:
            cfg_novo["staging_dir"] = str(staging_dir)
        if args.subpasta_kindle:
            cfg_novo["subpasta_kindle"] = args.subpasta_kindle
        caminho_cfg = salvar_config(cfg_novo)
        print(f"{GREEN}✔ Preferências não-sensíveis salvas em {caminho_cfg} (0600).{RESET}")

    if args.modo == "detectar":
        deteccao = detectar_ambiente_cabo(
            destino_cabo=args.destino_cabo,
            staging_dir=staging_dir,
            timeout_termux=args.timeout_termux,
            consultar_saf=True,
        )
        fontes_k: list[Path | str] = list(args.kindle_existente)
        saf_uri_k: Optional[str] = None
        for a in deteccao.alvos_ums:
            if a.caminho_documents and a.caminho_documents.is_dir():
                fontes_k.append(a.caminho_documents)
        if deteccao.alvos_saf:
            saf_uri_k = deteccao.alvos_saf[0].saf_uri
        catalogo_k = coletar_livros_kindle(
            fontes_k,
            incluir_saf_uri=saf_uri_k,
            timeout_termux=args.timeout_termux,
        )
        imprimir_diagnostico(deteccao, config, catalogo_kindle=catalogo_k)
        return 0

    try:
        pdfs = coletar_pdfs(args.entradas, relatorio=args.relatorio, recursivo=args.recursivo)
        regras_exclusao = carregar_regras_exclusao(args.excluir, args.lista_ignorar)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"{RED}Erro ao ler entradas/exclusões: {exc}{RESET}", file=sys.stderr)
        return 1

    if not pdfs:
        print(f"{YELLOW}Nenhum arquivo PDF encontrado nas entradas informadas.{RESET}")
        return 1

    metadados_rel = _carregar_metadados_relatorio(args.entradas, relatorio=args.relatorio)
    pdfs, itens_excluidos = filtrar_pdfs_excluidos(pdfs, regras_exclusao, metadados=metadados_rel)

    subpasta = (args.subpasta_kindle or config.get("subpasta_kindle") or "").strip("/\\ ")
    itens: list[ItemEnvio] = list(itens_excluidos)
    modo_executado = args.modo

    deteccao_cabo: Optional[ResultadoDeteccao] = None
    alvo_cabo: Optional[AlvoCabo] = None
    if args.modo in ("auto", "cabo", "saf"):
        deteccao_cabo = detectar_ambiente_cabo(
            destino_cabo=args.destino_cabo,
            staging_dir=staging_dir,
            timeout_termux=args.timeout_termux,
            consultar_saf=(args.modo in ("auto", "saf")),
        )
        alvo_cabo = deteccao_cabo.melhor_alvo
        if args.modo == "saf":
            alvos_saf = [a for a in deteccao_cabo.alvos_saf if a.saf_uri]
            alvo_cabo = alvos_saf[0] if alvos_saf else None

    fontes_kindle: list[Path | str] = list(args.kindle_existente)
    saf_uri_kindle: Optional[str] = None
    if alvo_cabo and alvo_cabo.caminho_documents and alvo_cabo.caminho_documents.is_dir():
        fontes_kindle.append(alvo_cabo.caminho_documents)
    elif alvo_cabo and alvo_cabo.tipo == "saf" and alvo_cabo.saf_uri:
        saf_uri_kindle = alvo_cabo.saf_uri

    catalogo_kindle = coletar_livros_kindle(
        fontes_kindle,
        incluir_saf_uri=saf_uri_kindle,
        timeout_termux=args.timeout_termux,
    )
    pdfs, itens_ja_kindle = _filtrar_duplicados_kindle(
        pdfs,
        catalogo_kindle=catalogo_kindle,
        metadados=metadados_rel,
        auto=args.auto,
        dry_run=args.dry_run,
        incluir_existentes=args.incluir_existentes_kindle,
    )
    itens.extend(itens_ja_kindle)

    if not pdfs:
        imprimir_resumo_envio(itens, dry_run=args.dry_run)
        if args.relatorio_envio:
            arq_rel = salvar_relatorio_envio(
                itens,
                caminho=Path(args.relatorio_envio).expanduser(),
                dry_run=args.dry_run,
                modo=modo_executado,
            )
            print(f"{DIM}📄 Relatório salvo em: {arq_rel}{RESET}")
        return 0

    if args.modo in ("auto", "cabo", "saf"):
        assert deteccao_cabo is not None
        alvo = alvo_cabo

        if alvo and alvo.tipo in ("manual", "ums") and alvo.caminho_documents:
            destino_final = alvo.caminho_documents / subpasta if subpasta else alvo.caminho_documents
            if not _confirmar_acao(
                f"Enviar {len(pdfs)} PDF(s) via cabo para '{destino_final}'?",
                auto=args.auto,
                dry_run=args.dry_run,
            ):
                print("Operação cancelada pelo usuário.")
                return 0
            modo_executado = "cabo"
            itens.extend(_copiar_para_diretorio(
                pdfs,
                destino_dir=destino_final,
                modo_label="cabo",
                dry_run=args.dry_run,
                sobrescrever=args.sobrescrever,
            ))
        elif alvo and alvo.tipo == "saf" and alvo.saf_uri:
            if not _confirmar_acao(
                f"Enviar {len(pdfs)} PDF(s) via SAF para '{alvo.nome}'?",
                auto=args.auto,
                dry_run=args.dry_run,
            ):
                print("Operação cancelada pelo usuário.")
                return 0
            modo_executado = "saf"
            itens.extend(_enviar_via_saf(
                pdfs,
                tree_uri=alvo.saf_uri,
                dry_run=args.dry_run,
                timeout_termux=max(args.timeout_termux, 15.0),
            ))
        else:
            imprimir_guia_otg_android(deteccao_cabo)
            if args.modo == "auto" or args.fallback_staging:
                destino_final = staging_dir / subpasta if subpasta else staging_dir
                if not _confirmar_acao(
                    f"Usar pasta de transferência direta (staging) '{destino_final}'?",
                    auto=args.auto,
                    dry_run=args.dry_run,
                ):
                    return 2
                modo_executado = "staging"
                itens.extend(_copiar_para_diretorio(
                    pdfs,
                    destino_dir=destino_final,
                    modo_label="staging",
                    dry_run=args.dry_run,
                    sobrescrever=args.sobrescrever,
                ))
            else:
                return 2

    elif args.modo == "staging":
        destino_final = staging_dir / subpasta if subpasta else staging_dir
        if not _confirmar_acao(
            f"Copiar {len(pdfs)} PDF(s) para pasta de transferência '{destino_final}'?",
            auto=args.auto,
            dry_run=args.dry_run,
        ):
            print("Operação cancelada pelo usuário.")
            return 0
        itens.extend(_copiar_para_diretorio(
            pdfs,
            destino_dir=destino_final,
            modo_label="staging",
            dry_run=args.dry_run,
            sobrescrever=args.sobrescrever,
        ))

    elif args.modo == "online":
        try:
            kindle_email, smtp_user, smtp_host, smtp_port = _resolver_parametros_smtp(args, config)
        except ValueError as exc:
            print(f"{RED}Erro: {exc}{RESET}", file=sys.stderr)
            return 2

        if not _confirmar_acao(
            f"Enviar {len(pdfs)} PDF(s) online via {smtp_host}:{smtp_port} para {kindle_email}?",
            auto=args.auto,
            dry_run=args.dry_run,
        ):
            print("Operação cancelada pelo usuário.")
            return 0

        try:
            itens.extend(enviar_via_smtp(
                pdfs,
                kindle_email=kindle_email,
                smtp_user=smtp_user,
                smtp_host=smtp_host,
                smtp_port=smtp_port,
                dry_run=args.dry_run,
                forcar_tamanho=args.forcar_tamanho,
                converter_kindle=args.converter_kindle,
                usar_ssl_direto=True if args.smtp_ssl else None,
            ))
        except (ValueError, RuntimeError) as exc:
            print(f"{RED}Erro no envio online: {exc}{RESET}", file=sys.stderr)
            return 1

    elif args.modo == "web":
        itens.extend(_enviar_via_web_guia(pdfs, dry_run=args.dry_run))

    elif args.modo == "android-share":
        itens.extend(_enviar_via_android_share(pdfs, dry_run=args.dry_run))

    imprimir_resumo_envio(itens, dry_run=args.dry_run)

    if args.relatorio_envio:
        arq_rel = salvar_relatorio_envio(
            itens,
            caminho=Path(args.relatorio_envio).expanduser(),
            dry_run=args.dry_run,
            modo=modo_executado,
        )
        print(f"{DIM}📄 Relatório salvo em: {arq_rel}{RESET}")

    tem_falha = any(i.status in ("erro", "bloqueado_tamanho") for i in itens)
    return 1 if tem_falha else 0


if __name__ == "__main__":
    raise SystemExit(main())
