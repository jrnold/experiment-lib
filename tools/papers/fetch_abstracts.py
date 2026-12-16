"""Fetch paper abstracts into docs/abstracts.json for the results page.

For each paper in docs/papers.json, looks up its abstract and stores it under the paper's key:

- arXiv papers: the abstract from the arXiv API for the recorded version. arXiv metadata,
  abstracts included, is released under CC0.
- other papers with a DOI: the abstract Crossref holds, when the publisher deposited one.

Each entry is {"abstract": ..., "source": "arxiv" | "crossref", "url": ...}. Papers already in
the file are skipped unless --refresh is given, so the file can be edited by hand (for example to
spell out a \\citet the authors left in an arXiv abstract) and rerun safely; --refresh undoes such
edits. Papers with no abstract available are listed at the end.

Usage: uv run --with defusedxml python3 tools/papers/fetch_abstracts.py [--refresh] [--only Key ...]
"""

from __future__ import annotations

import argparse
import html
import json
import re
import time
import urllib.parse
import urllib.request
from pathlib import Path

from defusedxml import ElementTree as ET

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "docs/abstracts.json"
ATOM = {"a": "http://www.w3.org/2005/Atom"}
AGENT = "experiment-lib-abstracts/1.0 (https://github.com/jrnold/experiment-lib)"


def get(url: str) -> bytes:
    req = urllib.request.Request(url, headers={"User-Agent": AGENT})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read()


def escape_percent(match: re.Match[str]) -> str:
    """Escape a bare % in inline math, which TeX (and KaTeX) would read as a comment."""
    return re.sub(r"(?<!\\)%", r"\\%", match.group(0))


def tidy(text: str) -> str:
    """Join hard-wrapped lines, squeeze spaces, curl TeX quotes, and escape % in math."""
    paras = re.split(r"\n\s*\n", text.strip())
    out = "\n\n".join(re.sub(r"\s+", " ", p).strip() for p in paras if p.strip())
    out = re.sub(r"``(.*?)''", "\u201c\\1\u201d", out)  # TeX quotes to curly quotes
    return re.sub(r"\$[^$]+\$", escape_percent, out)


def arxiv_abstracts(ids: list[str]) -> dict[str, str]:
    """Abstracts by versioned arXiv id, fetched in batches."""
    found: dict[str, str] = {}
    for i in range(0, len(ids), 50):
        batch = ids[i : i + 50]
        q = urllib.parse.urlencode({"id_list": ",".join(batch), "max_results": len(batch)})
        root = ET.fromstring(get(f"https://export.arxiv.org/api/query?{q}"))
        for e in root.findall("a:entry", ATOM):
            eid = (e.findtext("a:id", "", ATOM) or "").rsplit("/abs/", 1)[-1]
            summary = e.findtext("a:summary", "", ATOM)
            if eid and summary:
                found[eid] = tidy(summary)
        time.sleep(3)  # arXiv asks for at most one request every three seconds
    return found


def crossref_abstract(doi: str) -> str | None:
    try:
        msg = json.loads(get(f"https://api.crossref.org/works/{urllib.parse.quote(doi)}"))["message"]
    except Exception:  # noqa: BLE001  (missing DOI or network error: report as unavailable)
        return None
    raw = msg.get("abstract")
    if not raw:
        return None
    text = re.sub(r"<jats:title>[^<]*</jats:title>", "", raw)
    text = re.sub(r"</jats:p>\s*<jats:p>", "\n\n", text)
    text = html.unescape(re.sub(r"<[^>]+>", "", text))
    return re.sub(r"^\s*Abstract[.:]?\s+", "", tidy(text)) or None


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--refresh", action="store_true", help="refetch papers already in the file")
    ap.add_argument("--only", nargs="+", metavar="KEY", help="only these papers")
    args = ap.parse_args()

    papers = json.loads((ROOT / "docs/papers.json").read_text())["papers"]
    store: dict[str, dict] = json.loads(OUT.read_text()) if OUT.exists() else {}
    todo = [
        p
        for p in papers
        if (not args.only or p["key"] in args.only) and (args.refresh or p["key"] not in store)
    ]

    vid = {p["key"]: f"{p['arxiv']}v{p['arxivVersion']}" for p in todo if p.get("arxiv")}
    found = arxiv_abstracts(sorted(set(vid.values()))) if vid else {}
    missing = []
    for p in todo:
        key = p["key"]
        if key in vid and vid[key] in found:
            store[key] = {
                "abstract": found[vid[key]],
                "source": "arxiv",
                "url": f"https://arxiv.org/abs/{vid[key]}",
            }
        elif p.get("doi") and (text := crossref_abstract(p["doi"])):
            store[key] = {"abstract": text, "source": "crossref", "url": f"https://doi.org/{p['doi']}"}
        else:
            missing.append(key)

    OUT.write_text(json.dumps(dict(sorted(store.items())), ensure_ascii=False, indent=2) + "\n")
    print(f"wrote {OUT.relative_to(ROOT)}: {len(store)} abstracts ({len(todo) - len(missing)} fetched)")
    if missing:
        print("no abstract found for: " + ", ".join(missing))


if __name__ == "__main__":
    main()
