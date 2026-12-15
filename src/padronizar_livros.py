#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
padronizar_livros.py - Padronizador inteligente de títulos, autores e nomes de PDFs para Kindle.

Extrai metadados existentes (`/Title`, `/Author`), limpa nomes de arquivos poluídos
(tags de sites, coleções, underscores, hífens), analisa as primeiras páginas e ISBNs
(com consulta opcional leve online via OpenLibrary / Google Books e fallback offline),
gera relatório JSON/CSV (antes -> depois) e atualiza metadados + nome de arquivo com
segurança (modo `--dry-run` padrão e backup automático antes de qualquer alteração).
"""

from __future__ import annotations

import argparse
import csv
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unicodedata
from typing import Any, Optional, Sequence
from urllib.error import URLError
from urllib.parse import quote_plus
from urllib.request import Request, urlopen

try:
    import pypdf  # type: ignore
except ImportError:
    pypdf = None


# Cores ANSI para o terminal (desativadas automaticamente se NO_COLOR estiver definido).
_USAR_CORES = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
RESET = "\033[0m" if _USAR_CORES else ""
BOLD = "\033[1m" if _USAR_CORES else ""
DIM = "\033[2m" if _USAR_CORES else ""
GREEN = "\033[32m" if _USAR_CORES else ""
CYAN = "\033[36m" if _USAR_CORES else ""
YELLOW = "\033[33m" if _USAR_CORES else ""
RED = "\033[31m" if _USAR_CORES else ""


_PASTAS_IGNORADAS = {
    ".backup_padronizacao",
    ".git",
    "__pycache__",
    "Kindle_Transfer",
}

_PALAVRAS_NAO_LIVRO = (
    "boleto",
    "comprovante",
    "certidao",
    "certidão",
    "fatura",
    "contrato",
    "edital",
    "processo_",
    "lista_exercicios",
    "lista de exercicios",
    "simulado",
    "gabarito",
)

_METADADOS_LIXO_EXATOS = {
    "",
    "none",
    "null",
    "n/a",
    "na",
    "unknown",
    "desconhecido",
    "untitled",
    "sem titulo",
    "sem título",
    "author",
    "autor",
    "admin",
    "user",
    "owner",
    "root",
    "john",
    "nelly",
    "documento",
    "document",
    "livro",
    "book",
    "microsoft word",
    "writer",
}

_PADROES_LIXO_SUBSTRING = (
    "camscanner",
    "scan2pdf",
    "nicocuppen",
    "produced by",
    "pdfcoffee",
    "z-lib",
    "libgen",
    "ilovepdf",
    "smallpdf",
    "adobe acrobat",
    "acrobat distiller",
    "libreoffice",
    "wps office",
    "foxit",
    "nitro pdf",
    "calibre",
    "ghostscript",
    "pdftex",
    "xelatex",
    "lualatex",
)

_DOMINIOS_OU_TAGS_NOME = (
    r"pdfcoffee\.com_",
    r"pdfcoffeecom_",
    r"z-lib\.org",
    r"zlib\.org",
    r"libgen\.li",
    r"libgen\.rs",
    r"libgen\.is",
    r"b-ok\.[a-z]+",
    r"oceanofpdf\.com",
    r"docer\.com\.[a-z]+",
    r"sci-hub\.[a-z]+",
    r"pdf-free",
    r"free-pdf",
)

_PALAVRAS_TITULO = {
    "analise",
    "análise",
    "algebra",
    "álgebra",
    "aritmetica",
    "aritmética",
    "calculo",
    "cálculo",
    "combinatoria",
    "combinatória",
    "complex",
    "curso",
    "diferencial",
    "diferenciais",
    "dinamica",
    "dinâmica",
    "edp",
    "equacoes",
    "equações",
    "equations",
    "espacos",
    "espaços",
    "euclidean",
    "fisica",
    "física",
    "funcoes",
    "funções",
    "fundamentos",
    "geometria",
    "geometries",
    "geometry",
    "intelligence",
    "introducao",
    "introdução",
    "linear",
    "manual",
    "mecanica",
    "mecânica",
    "metricos",
    "métricos",
    "modern",
    "numeros",
    "números",
    "puzzles",
    "real",
    "solutions",
    "solucoes",
    "soluções",
    "teoria",
    "topology",
    "topologia",
    "volume",
    "vol",
}

_STOPWORDS_MINUSCULA = {
    "a",
    "an",
    "and",
    "as",
    "at",
    "by",
    "com",
    "da",
    "das",
    "de",
    "do",
    "dos",
    "e",
    "em",
    "for",
    "in",
    "na",
    "nas",
    "no",
    "nos",
    "o",
    "of",
    "on",
    "or",
    "os",
    "para",
    "the",
    "to",
    "um",
    "uma",
    "with",
}

_SIGLAS_MAIUSCULAS = {"IMPA", "OBMEP", "PIC", "EDP", "EDO", "RNA", "IA", "AI", "RN", "II", "III", "IV"}

_TERMOS_NAO_AUTOR = {
    "undergraduate",
    "texts",
    "series",
    "digitalizado",
    "universo",
    "restrito",
    "conteudo",
    "sumario",
    "applications",
    "ciencias",
    "termodinamica",
    "polos",
    "olimpicos",
    "treinamento",
    "universidade",
    "university",
    "institute",
    "instituto",
    "editora",
    "capitulo",
    "section",
    "catalogacao",
    "publicacao",
    "prefacio",
    "indice",
    "impa",
    "obmep",
    "springer",
    "prentice",
    "colecao",
    "projeto",
    "leitores",
    "caros",
    "alunos",
    "professores",
    "glor",
    "visita",
    "reta",
    "sorgenfrey",
    "respostas",
    "questoes",
    "exercicios",
    "banco",
    "apendice",
    "formulas",
    "termodinamica",
    "transmissao",
    "fluidos",
    "mecanica",
    "topmat",
    "poti",
    "ufpr",
    "ufal",
    "hallidav",
}

_ISBN_CANDIDATE_RE = re.compile(
    r"(?:ISBN(?:-1[03])?\s*[:#]?\s*)?((?:97[89][-\s]?)?(?:\d[-\s]?){9}[\dXx])",
    re.IGNORECASE,
)


@dataclass
class InfoExtracaoPDF:
    """Informações brutas extraídas de um arquivo PDF."""

    caminho: Path
    tamanho_bytes: int = 0
    paginas: int = 0
    titulo_meta: str = ""
    autor_meta: str = ""
    criptografado: bool = False
    texto_inicial: str = ""
    isbns: list[str] = field(default_factory=list)
    erro: str = ""


@dataclass
class PropostaPadronizacao:
    """Registro antes -> depois da padronização de um livro PDF."""

    caminho_original: str
    nome_original: str
    tamanho_mb: float
    paginas: int
    titulo_antes: str
    autor_antes: str
    titulo_depois: str
    autor_depois: str
    nome_padronizado: str
    caminho_final: str
    isbns_encontrados: list[str]
    fonte_dados: str
    confianca: str
    precisa_alterar_metadados: bool
    precisa_renomear: bool
    status: str
    observacoes: list[str] = field(default_factory=list)
    backup_criado: str = ""
    backend_escrita: str = ""


def _normalizar_espacos(texto: str) -> str:
    """Normaliza espaços em branco e caracteres de controle invisíveis."""
    limpo = unicodedata.normalize("NFC", texto or "")
    limpo = re.sub(r"[\x00-\x1f\x7f]+", " ", limpo)
    limpo = re.sub(r"\s+", " ", limpo).strip()
    return limpo


def _remover_acentos_para_comparacao(texto: str) -> str:
    """Remove acentos e converte para minúsculas apenas para heurísticas de comparação."""
    nfkd = unicodedata.normalize("NFKD", texto or "")
    sem_acento = "".join(ch for ch in nfkd if not unicodedata.combining(ch))
    return sem_acento.lower().strip()


def eh_metadado_lixo(valor: str) -> bool:
    """Identifica metadados vazios, genéricos ou gerados por scanners/conversores."""
    limpo = _normalizar_espacos(valor)
    if not limpo:
        return True
    comp = _remover_acentos_para_comparacao(limpo)
    if comp in _METADADOS_LIXO_EXATOS:
        return True
    if any(pad in comp for pad in _PADROES_LIXO_SUBSTRING):
        return True
    if re.search(r"\.(pdf|djvu|docx?|epub|mobi)$", comp) and (" " not in comp or len(comp) < 20):
        return True
    if re.fullmatch(r"[\d\W_]+", limpo):
        return True
    return False


def validar_isbn10(isbn: str) -> bool:
    """Valida dígito verificador de ISBN-10."""
    digitos = re.sub(r"[^0-9Xx]", "", isbn).upper()
    if len(digitos) != 10 or not digitos[:-1].isdigit():
        return False
    soma = 0
    for idx, ch in enumerate(digitos):
        val = 10 if (idx == 9 and ch == "X") else (int(ch) if ch.isdigit() else -1)
        if val < 0:
            return False
        soma += (10 - idx) * val
    return soma % 11 == 0


def validar_isbn13(isbn: str) -> bool:
    """Valida dígito verificador de ISBN-13."""
    digitos = re.sub(r"[^0-9]", "", isbn)
    if len(digitos) != 13 or not digitos.startswith(("978", "979")):
        return False
    soma = sum(int(ch) * (1 if idx % 2 == 0 else 3) for idx, ch in enumerate(digitos[:12]))
    dv = (10 - (soma % 10)) % 10
    return dv == int(digitos[12])


def extrair_isbns_texto(texto: str) -> list[str]:
    """Extrai e valida ISBN-13 e ISBN-10 únicos presentes no texto."""
    encontrados: list[str] = []
    vistos: set[str] = set()
    for match in _ISBN_CANDIDATE_RE.finditer(texto or ""):
        bruto = match.group(1)
        limpo = re.sub(r"[^0-9Xx]", "", bruto).upper()
        # Evita falsos positivos de números longos soltos sem prefixo ISBN quando não for 978/979.
        contexto = (match.group(0) or "").lower()
        tem_prefixo_isbn = "isbn" in contexto
        if len(limpo) == 13 and validar_isbn13(limpo):
            if limpo not in vistos:
                vistos.add(limpo)
                encontrados.append(limpo)
        elif len(limpo) == 10 and tem_prefixo_isbn and validar_isbn10(limpo):
            if limpo not in vistos:
                vistos.add(limpo)
                encontrados.append(limpo)
    return encontrados


def _parse_pdfinfo_output(saida: str) -> dict[str, str]:
    """Faz o parsing de linhas `Chave: Valor` retornadas por `pdfinfo`."""
    dados: dict[str, str] = {}
    for linha in saida.splitlines():
        if ":" not in linha:
            continue
        chave, valor = linha.split(":", 1)
        dados[chave.strip()] = _normalizar_espacos(valor)
    return dados


def extrair_info_pdf(caminho: Path, max_paginas_texto: int = 8) -> InfoExtracaoPDF:
    """Extrai metadados (`pdfinfo`) e texto inicial (`pdftotext`) sem alterar o arquivo."""
    info = InfoExtracaoPDF(caminho=caminho)
    try:
        info.tamanho_bytes = caminho.stat().st_size
    except OSError as exc:
        info.erro = f"Erro ao acessar arquivo: {exc}"
        return info

    if info.tamanho_bytes == 0:
        info.erro = "Arquivo PDF vazio (0 bytes)."
        return info

    try:
        res_info = subprocess.run(
            ["pdfinfo", str(caminho)],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
        )
    except FileNotFoundError:
        info.erro = "Ferramenta 'pdfinfo' não encontrada (instale poppler-utils)."
        return info
    except subprocess.TimeoutExpired:
        info.erro = "Tempo esgotado ao executar pdfinfo."
        return info

    if res_info.returncode != 0:
        detalhe = _normalizar_espacos(res_info.stderr or res_info.stdout)
        info.erro = f"PDF inválido ou ilegível no pdfinfo: {detalhe or 'erro desconhecido'}"
        return info

    campos = _parse_pdfinfo_output(res_info.stdout)
    info.titulo_meta = campos.get("Title", "")
    info.autor_meta = campos.get("Author", "")
    paginas_str = campos.get("Pages", "0")
    try:
        info.paginas = int(re.sub(r"[^\d]", "", paginas_str) or "0")
    except ValueError:
        info.paginas = 0

    enc = campos.get("Encrypted", "no").lower()
    info.criptografado = enc.startswith("yes")

    try:
        res_txt = subprocess.run(
            ["pdftotext", "-f", "1", "-l", str(max_paginas_texto), "-enc", "UTF-8", str(caminho), "-"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=20,
        )
        if res_txt.returncode == 0:
            info.texto_inicial = res_txt.stdout
            info.isbns = extrair_isbns_texto(res_txt.stdout)
    except (FileNotFoundError, subprocess.TimeoutExpired):
        # Texto inicial é auxiliar; seguimos com metadados e nome se falhar.
        pass

    return info


def _capitalizar_inteligente(texto: str) -> str:
    """Ajusta textos inteiramente em MAIÚSCULAS ou minúsculas preservando siglas."""
    limpo = _normalizar_espacos(texto)
    if not limpo:
        return ""
    letras = [ch for ch in limpo if ch.isalpha()]
    if not letras:
        return limpo

    maiusculas = sum(1 for ch in letras if ch.isupper())
    minusculas = sum(1 for ch in letras if ch.islower())
    # Só re-capitaliza quando está quase tudo em caixa alta, todo minúsculo ou slug inicial minúsculo.
    precisa = (maiusculas / len(letras) > 0.85) or (minusculas == len(letras)) or (limpo[0].islower() and maiusculas <= 3)
    if not precisa:
        return limpo

    palavras = limpo.split(" ")
    resultado: list[str] = []
    for idx, pal in enumerate(palavras):
        sem_pont = re.sub(r"^[^\w]+|[^\w]+$", "", pal)
        if sem_pont.upper() in _SIGLAS_MAIUSCULAS:
            resultado.append(pal.upper())
            continue
        low = pal.lower()
        if idx > 0 and low in _STOPWORDS_MINUSCULA:
            resultado.append(low)
        else:
            # Capitaliza primeiro caractere alfabético preservando pontuação inicial.
            chars = list(low)
            for c_idx, ch in enumerate(chars):
                if ch.isalpha():
                    chars[c_idx] = ch.upper()
                    break
            resultado.append("".join(chars))
    return " ".join(resultado)


def _corrigir_ocr_e_typos(texto: str) -> str:
    """Descola letras separadas por OCR (ex: 'H a L L I D a Y') e corrige erros comuns."""
    limpo = _normalizar_espacos(texto)
    if not limpo:
        return ""
    # Junta sequências de 4+ letras isoladas por espaço (ex.: 'H a L L I D a Y' -> 'HALLIDaY').
    limpo = re.sub(
        r"\b(?:[A-Za-z]\s+){3,}[A-Za-z]\b",
        lambda m: m.group(0).replace(" ", ""),
        limpo,
    )
    # Normaliza palavras com ruído de caixa mista (ex.: 'HALLIDaY' -> 'Halliday').
    tokens_norm: list[str] = []
    for tok in limpo.split(" "):
        letras = [c for c in tok if c.isalpha()]
        if len(letras) >= 4 and sum(1 for c in letras if c.isupper()) >= 3 and any(c.islower() for c in letras):
            tokens_norm.append(tok.capitalize())
        else:
            tokens_norm.append(tok)
    limpo = " ".join(tokens_norm)

    # Substituições pontuais de OCR / slugs sem acento.
    substituicoes = (
        (r"\bAmp\b", "&"),
        (r"\bequacees\b", "Equações"),
        (r"\bsoluoes\b", "Soluções"),
        (r"\bsolucoes\b", "Soluções"),
        (r"\bediao\b", "Edição"),
        (r"\bapproch\b", "Approach"),
        (r"\bpuzzlespdf\b", "Puzzles"),
        (r"\bgeometr[ií]a\b", "Geometria"),
    )
    for padrao, repl in substituicoes:
        limpo = re.sub(padrao, repl, limpo, flags=re.IGNORECASE)

    # Restaura acentos apenas em contexto claramente em português.
    comp = _remover_acentos_para_comparacao(limpo)
    if re.search(r"\b(?:de|da|do|dos|das|e|em|para|um|uma|volume|vol|edicao|fisica|calculo|analise|mecanica|espacos)\b", comp):
        pt_fixes = (
            (r"\banalise\b", "Análise"),
            (r"\bcalculo\b", "Cálculo"),
            (r"\bfisica\b", "Física"),
            (r"\bmecanica\b", "Mecânica"),
            (r"\bespacos\b", "Espaços"),
            (r"\bmetricos\b", "Métricos"),
            (r"\bfuncoes\b", "Funções"),
            (r"\bvariaveis\b", "Variáveis"),
            (r"\baplicacoes\b", "Aplicações"),
            (r"\bequacoes\b", "Equações"),
            (r"\bedicao\b", "Edição"),
            (r"\bdinamica\b", "Dinâmica"),
            (r"\bclassica\b", "Clássica"),
            (r"\bparticulas\b", "Partículas"),
            (r"\bperdigao\b", "Perdigão"),
            (r"\bintroducao\b", "Introdução"),
            (r"\bnumeros\b", "Números"),
            (r"\baritmetica\b", "Aritmética"),
            (r"\bcombinatoria\b", "Combinatória"),
        )
        for padrao, repl in pt_fixes:
            limpo = re.sub(padrao, repl, limpo, flags=re.IGNORECASE)
        limpo = re.sub(r"\balgebra\b", "Álgebra", limpo, flags=re.IGNORECASE)
    return _normalizar_espacos(limpo)


def _limpar_titulo_bruto(titulo: str) -> str:
    """Remove prefixos colados (ex: IMPA...), extensões e tags de sites do título."""
    t = _normalizar_espacos(titulo)
    if not t:
        return ""
    # Remove prefixo 'IMPA' colado em letra maiúscula (ex: 'IMPACurso de analise').
    t = re.sub(r"^IMPA(?=[A-ZÁÉÍÓÚÂÊÔÃÕ])", "", t)
    t = re.sub(r"^IMPA\s+", "", t)
    t = re.sub(r"\.(pdf|djvu|docx?)$", "", t, flags=re.IGNORECASE)
    t = re.sub(r"\s*\((?:19|20)\d{2}(?:,\s*IMPA)?\)\s*$", "", t, flags=re.IGNORECASE)
    t = re.sub(r"\s*[-–]\s*IMPA\s*$", "", t, flags=re.IGNORECASE)
    t = re.sub(r"\s+WW\s*$", "", t)
    t = re.sub(r"^\s*[-–_]+\s*|\s*[-–_]+\s*$", "", t)
    return _corrigir_ocr_e_typos(t)


def _parece_titulo_livro(texto: str) -> bool:
    """Heurística para distinguir um título de livro de um nome de autor."""
    comp = _remover_acentos_para_comparacao(texto)
    tokens = set(re.findall(r"[a-z0-9]+", comp))
    if tokens & _PALAVRAS_TITULO:
        return True
    if re.search(r"\b(?:vol\.?|volume|ed\.?|edition|edicao|edição|n[º°]?)\s*\d+\b", comp):
        return True
    if ":" in texto:
        return True
    return False


def _parece_nome_autor(texto: str, min_palavras: int = 1) -> bool:
    """Heurística para reconhecer nomes próprios de autores."""
    limpo = _normalizar_espacos(re.sub(r"[‡†*§¶]+", "", texto or "")).strip(" ,;-–")
    if not limpo or "/" in limpo or _parece_titulo_livro(limpo):
        return False
    # Rejeita fragmentos iniciados por minúscula (ex.: 'de Glor') ou saudações/artigos iniciais.
    if limpo[0].islower():
        return False
    comp = _remover_acentos_para_comparacao(limpo)
    if re.match(r"^(?:aos|caros|uma|um|os|as|o|a|para|dos|das|de|do)\s+", comp):
        return False
    tokens = set(re.findall(r"[a-z]+", comp))
    if tokens & _TERMOS_NAO_AUTOR:
        return False
    palavras = [p for p in re.split(r"[\s,&]+", limpo) if p]
    if not (min_palavras <= len(palavras) <= 8):
        return False
    if any(ch.isdigit() for ch in limpo):
        return False
    return True


def analisar_nome_arquivo(caminho: Path) -> tuple[str, str]:
    """
    Infere (titulo, autor) a partir do nome do arquivo PDF.

    Lida com prefixos de coleção `(Projeto Euclides)`, `[Coleção ...]`,
    tags de sites (`pdfcoffee.com_`, `- libgen.li`, `(z-lib.org)`, `-pdf-free`),
    underscores/slugs hifenizados e padrões `Autor - Título`, `Título - Autor`
    ou `Título (Autor)`.
    """
    stem = caminho.stem
    limpo = _normalizar_espacos(stem)

    # Remove primeiro blocos entre parênteses/colchetes de sites e coleções antes das tags soltas.
    limpo = re.sub(r"^[\[(](?:Cole[cç][aã]o|Projeto)\s+[^\]\)]+[\])]\s*", "", limpo, flags=re.IGNORECASE)
    limpo = re.sub(
        r"\s*[\[(](?:z-lib\.org|zlib\.org|libgen\.[a-z]+|pdfcoffee\.com|b-ok\.[a-z]+|oceanofpdf\.com|sci-hub\.[a-z]+)[\])]\s*$",
        "",
        limpo,
        flags=re.IGNORECASE,
    )
    limpo = re.sub(r"\s*[-–]\s*libgen\.[a-z]+\s*$", "", limpo, flags=re.IGNORECASE)

    for tag in _DOMINIOS_OU_TAGS_NOME:
        limpo = re.sub(tag, " ", limpo, flags=re.IGNORECASE)

    # Remove parênteses/colchetes vazios residuais, sufixos watermark e ano/editora ao final.
    limpo = re.sub(r"\(\s*\)|\[\s*\]", " ", limpo)
    limpo = re.sub(r"(?:\s*\(\d+\))?\s*[_\s-]*watermark\b", "", limpo, flags=re.IGNORECASE)
    limpo = re.sub(r"\s*[-–]\s*$", "", limpo)
    limpo = re.sub(r"\s*\((?:19|20)\d{2}(?:,\s*IMPA)?\)\s*$", "", limpo, flags=re.IGNORECASE)

    # Converte underscores em espaços; preserva '_ ' quando usado como ': ' após sigla (ex: EDP_ Um Curso).
    limpo = re.sub(r"([A-Za-z0-9])_\s+", r"\1: ", limpo)
    limpo = limpo.replace("_", " ")
    limpo = re.sub(r"^[\s\-–]+|[\s\-–]+$", "", limpo)
    limpo = _normalizar_espacos(limpo)

    # Se for slug todo hifenizado sem espaços (ex: 'espacos-metricos-elon-lages-lima').
    if " " not in limpo and "-" in limpo:
        limpo = limpo.replace("-", " ")
        limpo = _normalizar_espacos(limpo)

    titulo = ""
    autor = ""

    # Caso 1: padrão "... by Autor"
    m_by = re.search(r"\bby\s+([A-ZÁÉÍÓÚÂÊÔÃÕ][^()\[\]]{3,70})$", limpo, flags=re.IGNORECASE)
    if m_by:
        cand_autor = re.sub(r"\s+\d+$", "", m_by.group(1)).strip(" -–,")
        if _parece_nome_autor(cand_autor):
            autor = _capitalizar_inteligente(cand_autor)
            limpo = limpo[: m_by.start()].strip(" -–,")
            if limpo.lower().startswith(autor.lower() + " "):
                limpo = limpo[len(autor) :].strip(" -–,")

    # Caso 2: padrão "Título (Autor1, Autor2)" no final
    m_paren = re.search(r"\(([^()]{4,70})\)\s*$", limpo)
    if m_paren and not autor:
        dentro = _normalizar_espacos(m_paren.group(1))
        if not re.search(r"\b(?:19|20)\d{2}\b|\bed\b|\bvol\b", dentro, flags=re.IGNORECASE) and _parece_nome_autor(dentro):
            autor = _capitalizar_inteligente(dentro)
            limpo = limpo[: m_paren.start()].strip(" -–")

    # Caso 3: separador " - "
    partes = [p.strip() for p in re.split(r"\s+[-–]\s+", limpo) if p.strip()]
    # Remove sufixos de editora/ano isolados ao final.
    while len(partes) > 1 and re.fullmatch(r"(?:IMPA|LTC|Pearson|Springer|\d{4})", partes[-1], flags=re.IGNORECASE):
        partes.pop()

    if len(partes) >= 2 and not autor:
        esq, dir_ = partes[0], " - ".join(partes[1:])
        esq_t = _parece_titulo_livro(esq)
        dir_t = _parece_titulo_livro(dir_)
        esq_a = _parece_nome_autor(esq)
        ultima_a = _parece_nome_autor(partes[-1])
        prefixo_t = _parece_titulo_livro(" - ".join(partes[:-1]))

        if ultima_a and prefixo_t:
            autor, titulo = partes[-1], " - ".join(partes[:-1])
        elif dir_t and not esq_t and esq_a:
            autor, titulo = esq, dir_
        elif esq_t and not dir_t and _parece_nome_autor(dir_):
            titulo, autor = esq, dir_
        elif not esq_t and esq_a and len(esq.split()) <= 4 and len(dir_.split()) >= 2:
            autor, titulo = esq, dir_
        elif ultima_a and not esq_a:
            autor, titulo = partes[-1], " - ".join(partes[:-1])
        else:
            titulo, autor = " - ".join(partes), ""
    elif partes:
        texto_unico = " - ".join(partes)
        # Caso especial: "4TH ED-ARTIFICIAL INTELLIGENCE..."
        m_ed = re.match(r"^(\d+(?:ST|ND|RD|TH)\s+ED\.?)\s*[-–:]\s*(.+)$", texto_unico, flags=re.IGNORECASE)
        if m_ed:
            titulo = f"{_capitalizar_inteligente(m_ed.group(2))} ({m_ed.group(1).lower()})"
        else:
            titulo = texto_unico

    titulo = _capitalizar_inteligente(_limpar_titulo_bruto(titulo))
    autor = _capitalizar_inteligente(autor)

    # Evita retornar como título apenas o nome de um autor (ex: "Boyce DiPrima.pdf").
    if titulo and not autor and _parece_nome_autor(titulo) and len(titulo.split()) <= 4:
        autor = titulo
        titulo = ""

    return titulo, autor


def _limpar_candidato_autor_texto(cand: str) -> str:
    """Limpa símbolos de nota de rodapé e pontuação residual em autor extraído de texto."""
    limpo = re.sub(r"[‡†*§¶]+", "", cand or "")
    return _normalizar_espacos(limpo).strip(" ,;-–.")


def extrair_candidatos_texto(texto: str) -> tuple[str, str]:
    """Extrai possíveis (titulo, autor) da capa, folha de rosto ou ficha CIP."""
    if not texto:
        return "", ""

    linhas_raw = [_normalizar_espacos(ln) for ln in texto.splitlines()]
    linhas = [ln for ln in linhas_raw if ln and len(ln) >= 3]

    titulo_cand = ""
    autor_cand = ""

    # 1. Procura ficha catalográfica (CIP): "Sobrenome, Nome." e "Título / Autor."
    for idx, ln in enumerate(linhas[:120]):
        if "catalogacao na publicacao" in _remover_acentos_para_comparacao(ln) or "cataloging-in-publication" in ln.lower():
            bloco = linhas[idx + 1 : idx + 10]
            for b_idx, bl in enumerate(bloco):
                m_cip_autor = re.match(r"^([A-ZÁÉÍÓÚÂÊÔÃÕÇ][a-zà-öø-ÿ\-]+),\s+([A-ZÁÉÍÓÚÂÊÔÃÕÇ][^\d.]{2,50})\.?$", bl)
                if m_cip_autor and not autor_cand:
                    cand = _limpar_candidato_autor_texto(f"{m_cip_autor.group(2).strip()} {m_cip_autor.group(1).strip()}")
                    if _parece_nome_autor(cand, min_palavras=2):
                        autor_cand = cand
                    if b_idx + 1 < len(bloco) and not titulo_cand:
                        prox = bloco[b_idx + 1].split("/")[0].strip(" .")
                        if len(prox) >= 4:
                            titulo_cand = prox
                    break
            break

    # 2. Procura copyright "Copyright © 2014 by Nome" ou "© 2014 Nome"
    if not autor_cand:
        for ln in linhas[:100]:
            m_copy = re.search(
                r"(?:Copyright\s*)?©\s*(?:19|20)\d{2}\s*(?:by\s+)?([A-ZÁÉÍÓÚÂÊÔÃÕÇ][A-Za-zÀ-ÖØ-öø-ÿ.\s,&-]{4,60})",
                ln,
                flags=re.IGNORECASE,
            )
            if m_copy:
                cand = _limpar_candidato_autor_texto(re.split(r"[.;|]", m_copy.group(1))[0])
                if _parece_nome_autor(cand, min_palavras=2):
                    autor_cand = cand
                    break

    # 3. Primeiras linhas da capa / folha de rosto (incluindo linha "by <Autor>" / "por <Autor>")
    cabecalho = [
        ln
        for ln in linhas[:35]
        if not any(lixo in ln.lower() for lixo in ("pdfcoffee", "z-lib", "libgen", "http://", "https://", "www."))
        and not re.fullmatch(r"[\d\s\-–/.]+", ln)
    ]
    for ln in cabecalho[:20]:
        if not autor_cand:
            m_by_ln = re.match(r"^(?:by|por)\s+([A-ZÁÉÍÓÚÂÊÔÃÕÇ][A-Za-zÀ-ÖØ-öø-ÿ.\s,&-]{4,70})$", ln, flags=re.IGNORECASE)
            if m_by_ln:
                cand_by = _limpar_candidato_autor_texto(m_by_ln.group(1))
                if _parece_nome_autor(cand_by, min_palavras=2):
                    autor_cand = cand_by
                    continue
        if not titulo_cand and _parece_titulo_livro(ln) and 5 <= len(ln) <= 120:
            titulo_cand = ln
        elif not autor_cand:
            cand_ln = _limpar_candidato_autor_texto(ln)
            if _parece_nome_autor(cand_ln, min_palavras=2) and 5 <= len(cand_ln) <= 70:
                autor_cand = cand_ln
        if titulo_cand and autor_cand:
            break

    return _capitalizar_inteligente(_limpar_titulo_bruto(titulo_cand)), _capitalizar_inteligente(autor_cand)


def _fetch_json(url: str, timeout: float = 6.0) -> Optional[dict[str, Any]]:
    """Executa GET JSON leve com User-Agent explícito e timeout curto."""
    req = Request(url, headers={"User-Agent": "PadronizadorLivrosKindle/1.0 (local-tool)"})
    try:
        with urlopen(req, timeout=timeout) as resp:
            if resp.status != 200:
                return None
            dados = json.loads(resp.read().decode("utf-8", errors="replace"))
            return dados if isinstance(dados, dict) else None
    except (URLError, TimeoutError, OSError, ValueError):
        return None


def consultar_metadados_online(
    isbns: Sequence[str],
    titulo_hint: str,
    autor_hint: str,
    timeout: float = 6.0,
) -> tuple[str, str, str]:
    """
    Consulta OpenLibrary e Google Books (APIs públicas gratuitas) com fallback seguro.

    Retorna `(titulo, autor, fonte)`. Em caso de falha de rede ou ausência de match,
    retorna `("", "", "")` sem interromper o fluxo offline.
    """
    # 1. Consulta por ISBN (maior precisão)
    for isbn in isbns[:2]:
        ol_url = f"https://openlibrary.org/api/books?bibkeys=ISBN:{isbn}&format=json&jscmd=data"
        ol_data = _fetch_json(ol_url, timeout=timeout)
        if ol_data and f"ISBN:{isbn}" in ol_data:
            livro = ol_data[f"ISBN:{isbn}"]
            t = _normalizar_espacos(livro.get("title", ""))
            autores = [a.get("name", "") for a in livro.get("authors", []) if isinstance(a, dict)]
            a = ", ".join(_normalizar_espacos(x) for x in autores if _normalizar_espacos(x))
            if t:
                return t, a, f"openlibrary_isbn:{isbn}"

        gb_url = f"https://www.googleapis.com/books/v1/volumes?q=isbn:{isbn}&maxResults=1"
        gb_data = _fetch_json(gb_url, timeout=timeout)
        items = (gb_data or {}).get("items") or []
        if items:
            vinfo = items[0].get("volumeInfo", {})
            t = _normalizar_espacos(vinfo.get("title", ""))
            autores = vinfo.get("authors") or []
            a = ", ".join(_normalizar_espacos(x) for x in autores if _normalizar_espacos(x))
            if t:
                return t, a, f"google_books_isbn:{isbn}"

    # 2. Busca por título/autor se houver pista razoável
    if titulo_hint and len(titulo_hint) >= 4:
        q_ol = f"https://openlibrary.org/search.json?title={quote_plus(titulo_hint)}"
        if autor_hint:
            q_ol += f"&author={quote_plus(autor_hint)}"
        q_ol += "&limit=2"
        ol_search = _fetch_json(q_ol, timeout=timeout)
        docs = (ol_search or {}).get("docs") or []
        if docs:
            doc = docs[0]
            t = _normalizar_espacos(doc.get("title", ""))
            autores = doc.get("author_name") or []
            a = ", ".join(_normalizar_espacos(x) for x in autores[:3] if _normalizar_espacos(x))
            if t:
                return t, a, "openlibrary_search"

        q_gb = f"intitle:{titulo_hint}"
        if autor_hint:
            q_gb += f"+inauthor:{autor_hint}"
        gb_search = _fetch_json(
            f"https://www.googleapis.com/books/v1/volumes?q={quote_plus(q_gb)}&maxResults=2",
            timeout=timeout,
        )
        items = (gb_search or {}).get("items") or []
        if items:
            vinfo = items[0].get("volumeInfo", {})
            t = _normalizar_espacos(vinfo.get("title", ""))
            autores = vinfo.get("authors") or []
            a = ", ".join(_normalizar_espacos(x) for x in autores[:3] if _normalizar_espacos(x))
            if t:
                return t, a, "google_books_search"

    return "", "", ""


def _pontuar_candidato_titulo(titulo: str, origem: str) -> int:
    """Pontua qualidade de um candidato de título (acentuação, limpeza, ausência de lixo)."""
    if not titulo or eh_metadado_lixo(titulo):
        return -100
    score = 0
    if origem == "online":
        score += 45
    elif origem == "nome_arquivo":
        score += 30
    elif origem == "texto":
        score += 25
    elif origem == "metadado":
        score += 20

    # Prefere títulos com acentuação preservada em vez de versões sem acento.
    if any(ch in "áéíóúâêôãõçÁÉÍÓÚÂÊÔÃÕÇ" for ch in titulo):
        score += 12
    # Penaliza se metadado tinha prefixo IMPA colado ou excesso de espaços duplos.
    if re.search(r"^IMPA(?=[A-Z])", titulo):
        score -= 15
    if len(titulo) < 4:
        score -= 20
    if len(titulo) > 140:
        score -= 10
    return score


def _pontuar_candidato_autor(autor: str, origem: str) -> int:
    """Pontua qualidade de um candidato de autor."""
    if not autor or eh_metadado_lixo(autor):
        return -100
    score = 0
    if origem == "online":
        score += 45
    elif origem == "metadado":
        score += 40
    elif origem == "nome_arquivo":
        score += 28
    elif origem == "texto":
        score += 24

    palavras = autor.split()
    if len(palavras) >= 2:
        score += 15
    elif len(palavras) == 1:
        score -= 10  # Um único nome (ex.: "John") é suspeito quando há nome completo.
    if any(ch in "áéíóúâêôãõçÁÉÍÓÚÂÊÔÃÕÇ" for ch in autor):
        score += 6
    return score


def sanitizar_nome_arquivo(texto: str, max_len: int = 160) -> str:
    """
    Sanitiza texto para nome de arquivo seguro em Linux e Android FAT32/FUSE,
    preservando acentos e caracteres latinos válidos.
    """
    limpo = _normalizar_espacos(texto)
    # Substitui ':' por ' -' para manter legibilidade de subtítulos.
    limpo = re.sub(r"\s*:\s*", " - ", limpo)
    # Remove caracteres proibidos em sistemas de arquivos Android/FAT32.
    limpo = re.sub(r'[/\\*?"<>|\x00-\x1f]+', " ", limpo)
    limpo = re.sub(r"\s+", " ", limpo).strip(" .-_")
    if len(limpo) > max_len:
        limpo = limpo[:max_len].rstrip(" .-_")
    return limpo


def montar_nome_padronizado(titulo: str, autor: str, formato: str = "{autor} - {titulo}") -> str:
    """Gera o nome de arquivo `.pdf` padronizado e sanitizado."""
    t_limpo = sanitizar_nome_arquivo(titulo, max_len=120)
    a_limpo = sanitizar_nome_arquivo(autor, max_len=80)
    if a_limpo and t_limpo:
        try:
            base = formato.format(autor=a_limpo, titulo=t_limpo)
        except (KeyError, ValueError):
            base = f"{a_limpo} - {t_limpo}"
    elif t_limpo:
        base = t_limpo
    elif a_limpo:
        base = a_limpo
    else:
        base = "Livro Sem Titulo"
    base = sanitizar_nome_arquivo(base, max_len=190)
    return f"{base}.pdf"


def carregar_mapa_livros(caminho_mapa: Path) -> dict[str, tuple[str, str]]:
    """
    Carrega arquivo JSON de mapeamento manual/curado (`titulo` e `autor` por caminho ou nome).

    Suporta:
    - dict `{ "livros": { "<caminho_ou_nome>": { "titulo": "...", "autor": "..." } } }`
    - dict direto `{ "<caminho_ou_nome>": { "titulo": "...", "autor": "..." } }`
    - lista `[ { "caminho": "...", "nome": "...", "titulo": "...", "autor": "..." } ]`
    """
    dados = json.loads(caminho_mapa.read_text(encoding="utf-8"))
    mapa: dict[str, tuple[str, str]] = {}

    def _registrar(chave: str, titulo: Any, autor: Any) -> None:
        k_norm = unicodedata.normalize("NFC", (chave or "").strip())
        if not k_norm:
            return
        t_val = _normalizar_espacos(str(titulo or ""))
        a_val = _normalizar_espacos(str(autor or ""))
        mapa[k_norm] = (t_val, a_val)

    if isinstance(dados, dict):
        bloco = dados.get("livros") if isinstance(dados.get("livros"), (dict, list)) else (
            dados.get("arquivos") if isinstance(dados.get("arquivos"), (dict, list)) else dados
        )
        if isinstance(bloco, dict):
            for k, v in bloco.items():
                if isinstance(v, dict):
                    _registrar(str(k), v.get("titulo", v.get("titulo_depois", "")), v.get("autor", v.get("autor_depois", "")))
        elif isinstance(bloco, list):
            for item in bloco:
                if not isinstance(item, dict):
                    continue
                t = item.get("titulo", item.get("titulo_depois", ""))
                a = item.get("autor", item.get("autor_depois", ""))
                for campo_chave in ("caminho", "caminho_original", "nome", "nome_original"):
                    if item.get(campo_chave):
                        _registrar(str(item[campo_chave]), t, a)
    elif isinstance(dados, list):
        for item in dados:
            if not isinstance(item, dict):
                continue
            t = item.get("titulo", item.get("titulo_depois", ""))
            a = item.get("autor", item.get("autor_depois", ""))
            for campo_chave in ("caminho", "caminho_original", "nome", "nome_original"):
                if item.get(campo_chave):
                    _registrar(str(item[campo_chave]), t, a)
    else:
        raise ValueError("Formato inválido em --mapa: esperado objeto ou lista JSON.")

    return mapa


def _buscar_no_mapa(caminho: Path, mapa: Optional[dict[str, tuple[str, str]]]) -> Optional[tuple[str, str]]:
    """Procura entrada correspondente ao PDF no mapa normalizando Unicode (NFC)."""
    if not mapa:
        return None
    candidatos = [
        unicodedata.normalize("NFC", str(caminho)),
        unicodedata.normalize("NFC", str(caminho.resolve())),
        unicodedata.normalize("NFC", caminho.name),
    ]
    for chave in candidatos:
        if chave in mapa:
            return mapa[chave]
    return None


def _palavras_significativas(texto: str) -> set[str]:
    """Extrai palavras significativas (>= 4 letras, sem acentos) para comparar títulos."""
    comp = _remover_acentos_para_comparacao(texto)
    return {p for p in re.findall(r"[a-z]+", comp) if len(p) >= 4}


def propor_padronizacao(
    info: InfoExtracaoPDF,
    usar_online: bool = False,
    formato: str = "{autor} - {titulo}",
    mapa: Optional[dict[str, tuple[str, str]]] = None,
) -> PropostaPadronizacao:
    """Consolida todas as fontes (metadados, nome, texto/ISBN, online opcional) em uma proposta."""
    tam_mb = round(info.tamanho_bytes / (1024 * 1024), 2)
    if info.erro:
        return PropostaPadronizacao(
            caminho_original=str(info.caminho),
            nome_original=info.caminho.name,
            tamanho_mb=tam_mb,
            paginas=info.paginas,
            titulo_antes=info.titulo_meta,
            autor_antes=info.autor_meta,
            titulo_depois=info.titulo_meta,
            autor_depois=info.autor_meta,
            nome_padronizado=info.caminho.name,
            caminho_final=str(info.caminho),
            isbns_encontrados=info.isbns,
            fonte_dados="erro",
            confianca="baixa",
            precisa_alterar_metadados=False,
            precisa_renomear=False,
            status="erro",
            observacoes=[info.erro],
        )

    entrada_mapa = _buscar_no_mapa(info.caminho, mapa)
    t_mapa, a_mapa = entrada_mapa if entrada_mapa else ("", "")

    t_nome, a_nome = analisar_nome_arquivo(info.caminho)
    t_txt, a_txt = extrair_candidatos_texto(info.texto_inicial)
    t_meta = "" if eh_metadado_lixo(info.titulo_meta) else _limpar_titulo_bruto(info.titulo_meta)
    a_meta = "" if eh_metadado_lixo(info.autor_meta) else _normalizar_espacos(info.autor_meta)

    # Só permite que t_txt substitua t_nome se houver convergência léxica (evita catálogos de editora na pág. 1).
    t_txt_filtrado = t_txt
    sig_nome = _palavras_significativas(t_nome)
    if t_nome and len(t_nome) >= 6 and sig_nome and t_txt:
        if not (sig_nome & _palavras_significativas(t_txt)):
            t_txt_filtrado = ""

    t_online, a_online, fonte_online = "", "", ""
    if usar_online and not (t_mapa and a_mapa):
        t_hint = t_nome or t_meta or t_txt_filtrado
        a_hint = a_meta or a_nome or a_txt
        t_online, a_online, fonte_online = consultar_metadados_online(info.isbns, t_hint, a_hint)

    if t_mapa:
        melhor_t, fonte_t = t_mapa, "mapa"
    else:
        candidatos_titulo = [
            (t_online, "online"),
            (t_nome, "nome_arquivo"),
            (t_txt_filtrado, "texto"),
            (t_meta, "metadado"),
        ]
        melhor_t, fonte_t = max(candidatos_titulo, key=lambda item: _pontuar_candidato_titulo(item[0], item[1]))
        if _pontuar_candidato_titulo(melhor_t, fonte_t) < 0:
            melhor_t, fonte_t = "", "nenhuma"

    if a_mapa:
        melhor_a, fonte_a = a_mapa, "mapa"
    else:
        candidatos_autor = [
            (a_online, "online"),
            (a_meta, "metadado"),
            (a_nome, "nome_arquivo"),
            (a_txt, "texto"),
        ]
        melhor_a, fonte_a = max(candidatos_autor, key=lambda item: _pontuar_candidato_autor(item[0], item[1]))
        if _pontuar_candidato_autor(melhor_a, fonte_a) < 0:
            melhor_a, fonte_a = "", "nenhuma"

    observacoes: list[str] = []
    if info.criptografado:
        observacoes.append("PDF criptografado: edição de metadados internos pode não ser suportada.")
    if not melhor_t:
        melhor_t = sanitizar_nome_arquivo(info.caminho.stem, max_len=120) or "Sem Título"
        observacoes.append("Título não identificado com clareza; mantido fallback do nome do arquivo.")
    if not melhor_a:
        observacoes.append("Autor não identificado automaticamente; recomenda-se revisão.")
    if usar_online and not fonte_online:
        observacoes.append("Consulta online sem retorno (usado fallback offline).")

    nome_pad = montar_nome_padronizado(melhor_t, melhor_a, formato=formato)
    caminho_final = str(info.caminho.with_name(nome_pad))
    precisa_meta = (melhor_t != info.titulo_meta) or (melhor_a != info.autor_meta)
    precisa_ren = nome_pad != info.caminho.name

    fontes = sorted({f for f in (fonte_t, fonte_a, fonte_online) if f and f != "nenhuma"})
    fonte_dados = "+".join(fontes) if fontes else "offline"

    if melhor_t and melhor_a and not info.criptografado:
        confianca = "alta" if ((t_mapa and a_mapa) or fonte_online or (t_nome and a_nome) or (t_meta and a_meta)) else "media"
    else:
        confianca = "baixa"

    status = "sem_alteracao" if (not precisa_meta and not precisa_ren) else ("precisa_revisao" if confianca == "baixa" else "pronto")

    return PropostaPadronizacao(
        caminho_original=str(info.caminho),
        nome_original=info.caminho.name,
        tamanho_mb=tam_mb,
        paginas=info.paginas,
        titulo_antes=info.titulo_meta,
        autor_antes=info.autor_meta,
        titulo_depois=melhor_t,
        autor_depois=melhor_a,
        nome_padronizado=nome_pad,
        caminho_final=caminho_final,
        isbns_encontrados=info.isbns,
        fonte_dados=fonte_dados,
        confianca=confianca,
        precisa_alterar_metadados=precisa_meta,
        precisa_renomear=precisa_ren,
        status=status,
        observacoes=observacoes,
    )


def _codificar_utf16be_hex(texto: str) -> str:
    """Codifica string Unicode em literal hexadecimal PDF UTF-16BE com BOM."""
    return "FEFF" + texto.encode("utf-16-be").hex().upper()


def _ler_tail_e_startxref(caminho: Path) -> tuple[int, int]:
    """Lê tamanho do arquivo e offset `startxref` no final sem carregar o PDF na RAM."""
    tamanho = caminho.stat().st_size
    janela = min(tamanho, 4096)
    with caminho.open("rb") as f:
        f.seek(tamanho - janela)
        cauda = f.read(janela)
    matches = list(re.finditer(rb"startxref\s+(\d+)\s+%%EOF", cauda))
    if not matches:
        raise ValueError("Marcador 'startxref ... %%EOF' não encontrado.")
    return tamanho, int(matches[-1].group(1))


def _extrair_dicionario_bytes(buf: bytes) -> dict[str, bytes]:
    """Extrai campos de topo (`/Size`, `/Root`, `/Info`, `/ID`, `/Encrypt`, `/Type`) de um dict PDF."""
    inicio = buf.find(b"<<")
    if inicio < 0:
        raise ValueError("Dicionário PDF '<<' não encontrado.")
    prof = 0
    pos = inicio
    fim = -1
    while pos < len(buf) - 1:
        if buf[pos : pos + 2] == b"<<":
            prof += 1
            pos += 2
        elif buf[pos : pos + 2] == b">>":
            prof -= 1
            pos += 2
            if prof == 0:
                fim = pos
                break
        else:
            pos += 1
    if fim < 0:
        raise ValueError("Dicionário PDF sem fechamento '>>'.")

    corpo = buf[inicio + 2 : fim - 2]
    campos: dict[str, bytes] = {}
    for chave, regex in (
        ("Type", rb"/Type\s*/([A-Za-z]+)"),
        ("Size", rb"/Size\s+(\d+)"),
        ("Root", rb"/Root\s+(\d+\s+\d+\s+R)"),
        ("Info", rb"/Info\s+(\d+\s+\d+\s+R)"),
        ("Prev", rb"/Prev\s+(\d+)"),
        ("Encrypt", rb"/Encrypt\s+(\d+\s+\d+\s+R|<<)"),
        ("ID", rb"/ID\s*(\[(?:<[^>]*>|\((?:\\.|[^\\)])*\)|\s)+\])"),
    ):
        m = re.search(regex, corpo)
        if m:
            campos[chave] = m.group(1)
    return campos


def _ler_trailer_pdf(caminho: Path, startxref: int, tamanho: int) -> tuple[str, dict[str, bytes]]:
    """Lê o trailer clássico ou objeto `/Type /XRef` no offset `startxref`."""
    if startxref < 0 or startxref >= tamanho:
        raise ValueError(f"Offset startxref inválido: {startxref}")

    with caminho.open("rb") as f:
        f.seek(startxref)
        amostra = f.read(min(131072, tamanho - startxref))

    cabecalho = amostra.lstrip()[:20]
    if cabecalho.startswith(b"xref"):
        idx_trailer = amostra.find(b"trailer")
        if idx_trailer < 0:
            # Xref muito longa: lê em blocos até localizar `trailer`.
            with caminho.open("rb") as f:
                f.seek(startxref)
                acum = bytearray()
                while len(acum) < 2 * 1024 * 1024:
                    bloco = f.read(65536)
                    if not bloco:
                        break
                    acum.extend(bloco)
                    idx_t = acum.find(b"trailer")
                    if idx_t >= 0 and b">>" in acum[idx_t:]:
                        return "classic", _extrair_dicionario_bytes(bytes(acum[idx_t:]))
            raise ValueError("Bloco 'trailer' não localizado após tabela xref.")
        return "classic", _extrair_dicionario_bytes(amostra[idx_trailer:])

    campos = _extrair_dicionario_bytes(amostra)
    if campos.get("Type") != b"XRef":
        raise ValueError("Estrutura em startxref não é tabela xref nem stream /Type /XRef.")
    return "xref_stream", campos


def _copiar_em_blocos(origem: Path, destino: Path) -> None:
    """Copia arquivo em blocos de 1 MB mantendo baixo uso de RAM."""
    with origem.open("rb") as src, destino.open("wb") as dst:
        while True:
            bloco = src.read(1024 * 1024)
            if not bloco:
                break
            dst.write(bloco)


def _atualizar_metadados_incremental(origem: Path, destino: Path, titulo: str, autor: str) -> str:
    """
    Atualiza `/Title` e `/Author` via atualização incremental ISO 32000-1.

    Preserva 100% dos bytes, imagens, fontes e páginas originais do PDF,
    funcionando com uso mínimo de memória mesmo em livros de ~100 MB.
    """
    tamanho, old_startxref = _ler_tail_e_startxref(origem)
    tipo, campos = _ler_trailer_pdf(origem, old_startxref, tamanho)

    if "Encrypt" in campos:
        raise RuntimeError("PDF criptografado não suporta atualização incremental simples.")

    # Segue /Prev caso /Root ou /Size não estejam no último trailer (caso raro).
    visitados: set[int] = {old_startxref}
    cur_campos = dict(campos)
    while ("Root" not in cur_campos or "Size" not in cur_campos) and "Prev" in cur_campos:
        prev_off = int(cur_campos["Prev"])
        if prev_off in visitados:
            break
        visitados.add(prev_off)
        _, prev_campos = _ler_trailer_pdf(origem, prev_off, tamanho)
        for k, v in prev_campos.items():
            cur_campos.setdefault(k, v)

    if "Root" not in cur_campos or "Size" not in cur_campos:
        raise ValueError("Trailer do PDF não contém /Root ou /Size.")

    size = int(cur_campos["Size"])
    root_ref = cur_campos["Root"].decode("ascii")
    id_part = f" /ID {cur_campos['ID'].decode('latin1')}" if "ID" in cur_campos else ""

    _copiar_em_blocos(origem, destino)

    title_hex = _codificar_utf16be_hex(titulo)
    author_hex = _codificar_utf16be_hex(autor)
    info_id = size

    with destino.open("ab") as f:
        # Garante quebra de linha antes do novo objeto.
        f.write(b"\n")
        info_offset = f.tell()
        info_obj = (
            f"{info_id} 0 obj\n"
            f"<< /Title <{title_hex}> /Author <{author_hex}> >>\n"
            f"endobj\n"
        ).encode("ascii")
        f.write(info_obj)

        if tipo == "classic":
            xref_offset = f.tell()
            xref_sec = (
                f"xref\n"
                f"{info_id} 1\n"
                f"{info_offset:010d} 00000 n \n"
                f"trailer\n"
                f"<< /Size {info_id + 1} /Root {root_ref} /Info {info_id} 0 R /Prev {old_startxref}{id_part} >>\n"
                f"startxref\n"
                f"{xref_offset}\n"
                f"%%EOF\n"
            ).encode("latin1")
            f.write(xref_sec)
            return "incremental_xref"

        # PDF 1.5+ com /Type /XRef stream
        xref_id = info_id + 1
        xref_offset = f.tell()
        stream_bytes = struct.pack(">BIH", 1, info_offset, 0) + struct.pack(">BIH", 1, xref_offset, 0)
        cab_xref = (
            f"{xref_id} 0 obj\n"
            f"<< /Type /XRef /Size {xref_id + 1} /Root {root_ref} /Info {info_id} 0 R "
            f"/Prev {old_startxref}{id_part} /Index [{info_id} 2] /W [1 4 2] /Length {len(stream_bytes)} >>\n"
            f"stream\n"
        ).encode("latin1")
        rod_xref = (
            f"\nendstream\nendobj\nstartxref\n{xref_offset}\n%%EOF\n"
        ).encode("latin1")
        f.write(cab_xref + stream_bytes + rod_xref)
        return "incremental_xref_stream"


def _atualizar_metadados_pypdf(origem: Path, destino: Path, titulo: str, autor: str) -> str:
    """Atualiza metadados via `pypdf` quando disponível."""
    assert pypdf is not None
    reader = pypdf.PdfReader(str(origem))
    if reader.is_encrypted:
        raise RuntimeError("PDF criptografado.")
    writer = pypdf.PdfWriter()
    writer.append(reader)
    meta_atual = dict(reader.metadata or {})
    meta_atual["/Title"] = titulo
    meta_atual["/Author"] = autor
    writer.add_metadata(meta_atual)
    with destino.open("wb") as f:
        writer.write(f)
    return "pypdf"


def _atualizar_metadados_ghostscript(origem: Path, destino: Path, titulo: str, autor: str) -> str:
    """Fallback via Ghostscript `pdfmark` caso `pypdf` e atualização incremental falhem."""
    with tempfile.NamedTemporaryFile("w", suffix=".ps", encoding="utf-8", delete=False) as tmp_ps:
        ps_path = Path(tmp_ps.name)
        t_hex = _codificar_utf16be_hex(titulo)
        a_hex = _codificar_utf16be_hex(autor)
        tmp_ps.write(f"[ /Title <{t_hex}> /Author <{a_hex}> /DOCINFO pdfmark\n")
    try:
        res = subprocess.run(
            [
                "gs",
                "-q",
                "-dBATCH",
                "-dNOPAUSE",
                "-sDEVICE=pdfwrite",
                f"-sOutputFile={destino}",
                str(origem),
                str(ps_path),
            ],
            capture_output=True,
            text=True,
            timeout=120,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Ghostscript falhou: {_normalizar_espacos(res.stderr)}")
    finally:
        ps_path.unlink(missing_ok=True)
    return "ghostscript"


def _verificar_pdf_gravado(caminho: Path, paginas_esperadas: int, titulo: str, autor: str) -> tuple[bool, str]:
    """Valida integridade do PDF gerado com `pdfinfo` antes de substituir o original."""
    res = subprocess.run(
        ["pdfinfo", str(caminho)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=15,
    )
    if res.returncode != 0:
        return False, f"pdfinfo falhou após gravação: {_normalizar_espacos(res.stderr)}"
    if "Syntax Error" in res.stderr or "Couldn't read xref" in res.stderr:
        return False, f"Aviso estrutural do poppler: {_normalizar_espacos(res.stderr)}"

    campos = _parse_pdfinfo_output(res.stdout)
    try:
        pags = int(re.sub(r"[^\d]", "", campos.get("Pages", "0")) or "0")
    except ValueError:
        pags = 0
    if paginas_esperadas > 0 and pags != paginas_esperadas:
        return False, f"Divergência de páginas ({pags} != {paginas_esperadas})."

    t_lido = campos.get("Title", "")
    a_lido = campos.get("Author", "")
    if t_lido != _normalizar_espacos(titulo) or a_lido != _normalizar_espacos(autor):
        return False, f"Metadados lidos diferem (Title={t_lido!r}, Author={a_lido!r})."

    return True, ""


def escrever_metadados_pdf(
    origem: Path,
    destino: Path,
    titulo: str,
    autor: str,
    paginas_esperadas: int,
) -> str:
    """
    Grava `/Title` e `/Author` em `destino` escolhendo o backend mais leve e seguro,
    validando o resultado final com `pdfinfo`.
    """
    estrategias = []
    if pypdf is not None:
        estrategias.append(_atualizar_metadados_pypdf)
    estrategias.append(_atualizar_metadados_incremental)
    estrategias.append(_atualizar_metadados_ghostscript)

    erros: list[str] = []
    for fn in estrategias:
        try:
            backend = fn(origem, destino, titulo, autor)
            ok, motivo = _verificar_pdf_gravado(destino, paginas_esperadas, titulo, autor)
            if ok:
                return backend
            erros.append(f"{fn.__name__}: {motivo}")
        except Exception as exc:  # noqa: BLE001
            erros.append(f"{fn.__name__}: {exc}")

    destino.unlink(missing_ok=True)
    raise RuntimeError("Falha em todos os backends de escrita PDF: " + " | ".join(erros))


def _criar_backup_seguro(origem: Path, backup_dir: Optional[Path], modo_bak: bool) -> Path:
    """Cria cópia de backup preservando o arquivo original antes de alterar ou renomear."""
    if modo_bak:
        alvo = Path(f"{origem}.bak")
    else:
        pasta_bkp = backup_dir if backup_dir is not None else (origem.parent / ".backup_padronizacao")
        pasta_bkp.mkdir(parents=True, exist_ok=True)
        alvo = pasta_bkp / origem.name

    contador = 1
    candidato = alvo
    while candidato.exists():
        if modo_bak:
            candidato = Path(f"{origem}.bak.{contador}")
        else:
            candidato = alvo.with_name(f"{alvo.stem}_{contador}{alvo.suffix}")
        contador += 1

    shutil.copy2(origem, candidato)
    return candidato


def _resolver_colisao_destino(destino: Path, origem: Path) -> Path:
    """Evita sobrescrever outro livro caso já exista arquivo distinto com o mesmo nome."""
    if not destino.exists():
        return destino
    try:
        if os.path.samefile(destino, origem):
            return destino
    except OSError:
        pass

    idx = 2
    while True:
        cand = destino.with_name(f"{destino.stem} ({idx}){destino.suffix}")
        if not cand.exists():
            return cand
        idx += 1


def aplicar_proposta(
    proposta: PropostaPadronizacao,
    backup_dir: Optional[Path] = None,
    modo_bak: bool = False,
) -> PropostaPadronizacao:
    """Executa backup, atualização de metadados e renomeação segura de um livro."""
    origem = Path(proposta.caminho_original)
    if not origem.exists():
        proposta.status = "erro"
        proposta.observacoes.append("Arquivo original não encontrado no momento da aplicação.")
        return proposta

    if not proposta.precisa_alterar_metadados and not proposta.precisa_renomear:
        proposta.status = "sem_alteracao"
        return proposta

    destino_desejado = Path(proposta.caminho_final)
    destino_final = _resolver_colisao_destino(destino_desejado, origem)
    proposta.caminho_final = str(destino_final)
    proposta.nome_padronizado = destino_final.name

    backup_path = _criar_backup_seguro(origem, backup_dir=backup_dir, modo_bak=modo_bak)
    proposta.backup_criado = str(backup_path)

    if proposta.precisa_alterar_metadados:
        fd, tmp_nome = tempfile.mkstemp(prefix=".tmp_padronizar_", suffix=".pdf", dir=str(destino_final.parent))
        os.close(fd)
        tmp_path = Path(tmp_nome)
        try:
            backend = escrever_metadados_pdf(
                origem=origem,
                destino=tmp_path,
                titulo=proposta.titulo_depois,
                autor=proposta.autor_depois,
                paginas_esperadas=proposta.paginas,
            )
            proposta.backend_escrita = backend
            os.replace(tmp_path, destino_final)
            if destino_final != origem and origem.exists():
                origem.unlink()
        except Exception as exc:  # noqa: BLE001
            tmp_path.unlink(missing_ok=True)
            proposta.status = "erro"
            proposta.observacoes.append(f"Erro ao gravar metadados (original preservado em backup): {exc}")
            return proposta
    elif proposta.precisa_renomear:
        shutil.move(str(origem), str(destino_final))
        proposta.backend_escrita = "renomeacao_apenas"

    proposta.status = "aplicado"
    return proposta


def coletar_pdfs(
    caminhos: Sequence[str],
    recursivo: bool = False,
    somente_livros: bool = False,
    min_paginas: int = 0,
) -> list[Path]:
    """Coleta arquivos `.pdf` válidos a partir de pastas ou caminhos explícitos."""
    encontrados: list[Path] = []
    vistos: set[Path] = set()

    for raw in caminhos:
        p = Path(raw).expanduser()
        if not p.exists():
            print(f"{YELLOW}Aviso: caminho não encontrado: {p}{RESET}", file=sys.stderr)
            continue
        if p.is_file():
            if p.suffix.lower() == ".pdf" and not p.name.endswith(".bak"):
                res = p.resolve()
                if res not in vistos:
                    vistos.add(res)
                    encontrados.append(p)
            continue

        iterador = p.rglob("*.pdf") if recursivo else p.glob("*.pdf")
        for arq in sorted(iterador):
            if any(part in _PASTAS_IGNORADAS or part.startswith(".") for part in arq.parts):
                continue
            if arq.name.endswith(".bak"):
                continue
            if somente_livros:
                nome_low = _remover_acentos_para_comparacao(arq.stem)
                if any(pal in nome_low for pal in _PALAVRAS_NAO_LIVRO):
                    continue
            res = arq.resolve()
            if res not in vistos:
                vistos.add(res)
                encontrados.append(arq)

    if min_paginas > 0:
        filtrados: list[Path] = []
        for arq in encontrados:
            info = extrair_info_pdf(arq, max_paginas_texto=1)
            if info.paginas >= min_paginas:
                filtrados.append(arq)
        return filtrados

    return encontrados


def salvar_relatorio_json(propostas: Sequence[PropostaPadronizacao], destino: Path, dry_run: bool) -> Path:
    """Grava relatório estruturado JSON (`antes -> depois`) compatível com `enviar_kindle.py`."""
    destino.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schema_version": "1.0",
        "dry_run": dry_run,
        "total_arquivos": len(propostas),
        "resumo": {
            "prontos_ou_aplicados": sum(1 for p in propostas if p.status in ("pronto", "aplicado")),
            "precisa_revisao": sum(1 for p in propostas if p.status == "precisa_revisao"),
            "sem_alteracao": sum(1 for p in propostas if p.status == "sem_alteracao"),
            "erros": sum(1 for p in propostas if p.status == "erro"),
        },
        "livros": [asdict(p) for p in propostas],
    }
    destino.write_text(json.dumps(payload, ensure_ascii=False, indent=2), encoding="utf-8")
    return destino


def salvar_relatorio_csv(propostas: Sequence[PropostaPadronizacao], destino: Path) -> Path:
    """Grava relatório CSV (`antes -> depois`) para revisão rápida em planilha."""
    destino.parent.mkdir(parents=True, exist_ok=True)
    colunas = [
        "status",
        "confianca",
        "nome_original",
        "nome_padronizado",
        "titulo_antes",
        "titulo_depois",
        "autor_antes",
        "autor_depois",
        "paginas",
        "tamanho_mb",
        "isbns",
        "fonte_dados",
        "caminho_original",
        "caminho_final",
        "backup_criado",
        "observacoes",
    ]
    with destino.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=colunas)
        writer.writeheader()
        for p in propostas:
            writer.writerow(
                {
                    "status": p.status,
                    "confianca": p.confianca,
                    "nome_original": p.nome_original,
                    "nome_padronizado": p.nome_padronizado,
                    "titulo_antes": p.titulo_antes,
                    "titulo_depois": p.titulo_depois,
                    "autor_antes": p.autor_antes,
                    "autor_depois": p.autor_depois,
                    "paginas": p.paginas,
                    "tamanho_mb": p.tamanho_mb,
                    "isbns": ";".join(p.isbns_encontrados),
                    "fonte_dados": p.fonte_dados,
                    "caminho_original": p.caminho_original,
                    "caminho_final": p.caminho_final,
                    "backup_criado": p.backup_criado,
                    "observacoes": " | ".join(p.observacoes),
                }
            )
    return destino


def _confirmar_interativo(proposta: PropostaPadronizacao, aplicar_todos: bool) -> tuple[str, PropostaPadronizacao, bool]:
    """Solicita confirmação/edição do usuário no modo interativo."""
    if aplicar_todos:
        return "sim", proposta, True

    print(f"\n{BOLD}📘 {proposta.nome_original}{RESET} ({proposta.paginas} pág, {proposta.tamanho_mb:.2f} MB)")
    print(f"   Título : {DIM}{proposta.titulo_antes or '(vazio)'}{RESET}  ➜  {CYAN}{proposta.titulo_depois}{RESET}")
    print(f"   Autor  : {DIM}{proposta.autor_antes or '(vazio)'}{RESET}  ➜  {CYAN}{proposta.autor_depois or '(vazio)'}{RESET}")
    print(f"   Arquivo: {GREEN}{proposta.nome_padronizado}{RESET}  [{proposta.confianca} | {proposta.fonte_dados}]")

    while True:
        resp = input("   Aplicar? [s]im / [n]ão / [e]ditar / [t]odos / [q]sair: ").strip().lower()
        if resp in ("s", "sim", "y", "yes"):
            return "sim", proposta, False
        if resp in ("n", "nao", "não", ""):
            return "nao", proposta, False
        if resp in ("t", "todos", "a", "all"):
            return "sim", proposta, True
        if resp in ("q", "sair", "quit"):
            return "sair", proposta, False
        if resp in ("e", "editar"):
            novo_t = input(f"   Novo título [{proposta.titulo_depois}]: ").strip()
            novo_a = input(f"   Novo autor  [{proposta.autor_depois}]: ").strip()
            if novo_t:
                proposta.titulo_depois = _normalizar_espacos(novo_t)
            if novo_a:
                proposta.autor_depois = _normalizar_espacos(novo_a)
            proposta.nome_padronizado = montar_nome_padronizado(proposta.titulo_depois, proposta.autor_depois)
            proposta.caminho_final = str(Path(proposta.caminho_original).with_name(proposta.nome_padronizado))
            proposta.precisa_alterar_metadados = (
                proposta.titulo_depois != proposta.titulo_antes or proposta.autor_depois != proposta.autor_antes
            )
            proposta.precisa_renomear = proposta.nome_padronizado != proposta.nome_original
            return "sim", proposta, False


def _imprimir_resumo_proposta(p: PropostaPadronizacao, idx: int, total: int) -> None:
    """Exibe resumo compacto antes -> depois no terminal."""
    cor_st = GREEN if p.status in ("pronto", "aplicado") else (YELLOW if p.status == "precisa_revisao" else (RED if p.status == "erro" else DIM))
    print(f"[{idx}/{total}] {cor_st}{p.status.upper()}{RESET} | {BOLD}{p.nome_original}{RESET}")
    if p.status == "erro":
        print(f"   {RED}Erro: {'; '.join(p.observacoes)}{RESET}")
        return
    print(f"   Título : {DIM}{p.titulo_antes or '(vazio)'}{RESET} ➜ {CYAN}{p.titulo_depois}{RESET}")
    print(f"   Autor  : {DIM}{p.autor_antes or '(vazio)'}{RESET} ➜ {CYAN}{p.autor_depois or '(vazio)'}{RESET}")
    print(f"   Arquivo: {GREEN}{p.nome_padronizado}{RESET} ({p.paginas} pág, {p.tamanho_mb:.2f} MB, {p.fonte_dados})")
    if p.observacoes:
        print(f"   Obs    : {YELLOW}{'; '.join(p.observacoes)}{RESET}")


def criar_parser() -> argparse.ArgumentParser:
    """Constrói parser de argumentos da CLI."""
    parser = argparse.ArgumentParser(
        description="Padroniza título, autor (metadados PDF) e nome de arquivo de livros em PDF para Kindle.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Exemplos:\n"
            "  python3 padronizar_livros.py ./books\n"
            "  python3 padronizar_livros.py ./books --online --relatorio-dir /tmp/rel\n"
            "  python3 padronizar_livros.py /tmp/teste_livros --aplicar --auto\n"
        ),
    )
    parser.add_argument("caminhos", nargs="+", help="Pasta(s) ou arquivo(s) PDF para analisar/padronizar.")
    parser.add_argument("--dry-run", action="store_true", help="Simula alterações sem modificar arquivos (padrão seguro).")
    parser.add_argument("--aplicar", "--apply", action="store_true", dest="aplicar", help="Aplica alterações nos arquivos (cria backup antes).")
    parser.add_argument("--auto", action="store_true", help="Com --aplicar, executa em lote sem pedir confirmação interativa.")
    parser.add_argument("-r", "--recursivo", action="store_true", help="Busca PDFs recursivamente em subpastas.")
    parser.add_argument("--somente-livros", action="store_true", help="Ignora PDFs com nomes típicos de boletos/editais/listas.")
    parser.add_argument("--min-paginas", type=int, default=0, help="Filtra apenas PDFs com pelo menos N páginas (padrão: 0).")
    parser.add_argument("--online", action="store_true", help="Habilita consulta leve via OpenLibrary/Google Books (com fallback offline).")
    parser.add_argument("--mapa", default=None, help="Arquivo JSON com título/autor exatos por caminho ou nome de arquivo.")
    parser.add_argument("--formato", default="{autor} - {titulo}", help="Formato do nome sem extensão (padrão: '{autor} - {titulo}').")
    parser.add_argument("--backup-dir", default=None, help="Pasta para salvar backups antes de alterar (padrão: .backup_padronizacao/).")
    parser.add_argument("--backup-modo", choices=("pasta", "bak"), default="pasta", help="Estratégia de backup: 'pasta' ou '.bak' ao lado.")
    parser.add_argument("--relatorio-json", default=None, help="Caminho de saída do relatório JSON.")
    parser.add_argument("--relatorio-csv", default=None, help="Caminho de saída do relatório CSV.")
    parser.add_argument("--relatorio-dir", default=None, help="Pasta onde salvar relatório JSON e CSV automaticamente.")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Ponto de entrada da CLI."""
    parser = criar_parser()
    args = parser.parse_args(argv)

    # Por segurança, --dry-run vence caso seja passado junto com --aplicar, e é o padrão sem --aplicar.
    dry_run = bool(args.dry_run or not args.aplicar)

    pdfs = coletar_pdfs(
        args.caminhos,
        recursivo=args.recursivo,
        somente_livros=args.somente_livros,
        min_paginas=args.min_paginas,
    )
    if not pdfs:
        print("Nenhum arquivo PDF encontrado nos caminhos informados.")
        return 0

    modo_txt = "DRY-RUN (simulação segura)" if dry_run else ("APLICAR AUTOMÁTICO (--auto)" if args.auto else "APLICAR INTERATIVO")
    print(f"{BOLD}📚 Padronizador de Livros PDF{RESET} — Modo: {CYAN}{modo_txt}{RESET} | Encontrados: {len(pdfs)} PDF(s)")
    if pypdf is None:
        print(f"{DIM}Info: usando extrator poppler + gravador incremental puro-Python (pypdf ausente).{RESET}")

    propostas: list[PropostaPadronizacao] = []
    backup_dir = Path(args.backup_dir).expanduser() if args.backup_dir else None
    modo_bak = args.backup_modo == "bak"
    aplicar_todos = bool(args.auto)
    mapa = carregar_mapa_livros(Path(args.mapa).expanduser()) if args.mapa else None

    for idx, pdf_path in enumerate(pdfs, start=1):
        info = extrair_info_pdf(pdf_path)
        prop = propor_padronizacao(info, usar_online=args.online, formato=args.formato, mapa=mapa)

        if dry_run or prop.status in ("erro", "sem_alteracao"):
            _imprimir_resumo_proposta(prop, idx, len(pdfs))
            propostas.append(prop)
            continue

        if not prop.precisa_alterar_metadados and not prop.precisa_renomear:
            prop.status = "sem_alteracao"
            _imprimir_resumo_proposta(prop, idx, len(pdfs))
            propostas.append(prop)
            continue

        acao, prop_editada, aplicar_todos = _confirmar_interativo(prop, aplicar_todos)
        if acao == "sair":
            print(f"{YELLOW}Execução interrompida pelo usuário.{RESET}")
            break
        if acao == "nao":
            prop_editada.status = "ignorado"
            propostas.append(prop_editada)
            continue

        resultado = aplicar_proposta(prop_editada, backup_dir=backup_dir, modo_bak=modo_bak)
        _imprimir_resumo_proposta(resultado, idx, len(pdfs))
        propostas.append(resultado)

    # Gera relatórios JSON/CSV (sempre em pasta temporária se nenhum caminho foi informado).
    base_rel_dir = Path(args.relatorio_dir).expanduser() if args.relatorio_dir else (Path(tempfile.gettempdir()) / "kindle_books_relatorios")
    json_path = Path(args.relatorio_json).expanduser() if args.relatorio_json else (base_rel_dir / "relatorio_padronizacao.json")
    csv_path = Path(args.relatorio_csv).expanduser() if args.relatorio_csv else (base_rel_dir / "relatorio_padronizacao.csv")

    salvar_relatorio_json(propostas, json_path, dry_run=dry_run)
    salvar_relatorio_csv(propostas, csv_path)

    print(f"\n{BOLD}📄 Relatório JSON:{RESET} {json_path}")
    print(f"{BOLD}📊 Relatório CSV :{RESET} {csv_path}")
    return 1 if any(p.status == "erro" for p in propostas) else 0


if __name__ == "__main__":
    raise SystemExit(main())
