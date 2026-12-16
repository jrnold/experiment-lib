"""Build the results-index page (JRN-648 stage 3).

Reads docs/papers.json and the full index .lake/build/results_index.json (both written by
`lake exe results_index`) and writes a self-contained site to .lake/build/results-page/:

- index.html   the page (copied from tools/index/page.html)
- browse.html  the library browser: every declaration and paper result (tools/index/browse.html)
- papers.json  the papers file plus the commit that source links point to, the foundation
               results (below), for each paper result the foundation declarations it uses, and
               from each proof-check note its statement grades (each alias's grade and
               back-translation) and its proof sketches (by label), when the note has them, and
               each paper's abstract from docs/abstracts.json (tools/papers/fetch_abstracts.py)
- the favicons in tools/index/assets/
- decls.json   one array per declaration: [name, kind, module, line, statement, doc, deps], where
               deps are indices into this array

Foundation declarations are those outside the paper folders: `ExperimentLib.*` except
`ExperimentLib.Papers` and `ExperimentLib.Meta`, and the vendored Causalean. A paper result uses
a foundation declaration directly when a dependency path from its Lean declaration reaches it
through the paper's own declarations only, and transitively when any dependency path reaches it.
A foundation declaration is a main result when its module docstring lists it under "Main results".

Publish that folder as the artifact (see the README, "Results index").

Usage: uv run --with pyyaml python3 tools/index/render_page.py [--out DIR]
"""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import notelib  # noqa: E402
STATEMENT_MAX = 1200
DOC_MAX = 600
FOUNDATION_DOC_MAX = 300
MAIN_HEADING = re.compile(r"^##\s+Main (results|theorems|statements)\s*$", re.MULTILINE)
BULLET_NAMES = re.compile(r"^\s*[*-]\s+((?:`[^`]+`[,\s]*(?:and\s+)?)+)", re.MULTILINE)
TICKED = re.compile(r"`([^`\s]+)`")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def is_foundation(module: str) -> bool:
    if module.startswith("Causalean"):
        return True
    return module.startswith("ExperimentLib") and not module.startswith(("ExperimentLib.Papers", "ExperimentLib.Meta"))


def folder_of(module: str) -> str:
    if module.startswith("Causalean"):
        return "Causalean"
    parts = module.split(".")
    return parts[1] if len(parts) > 2 else "ExperimentLib"


def main_result_names(doc: str | None) -> list[str]:
    """Names listed at the start of the bullets of a module docstring's "Main results" section."""
    if not doc:
        return []
    m = MAIN_HEADING.search(doc)
    if not m:
        return []
    rest = doc[m.end() :]
    nxt = re.search(r"^##\s", rest, re.MULTILINE)
    section = rest[: nxt.start()] if nxt else rest
    return [n for b in BULLET_NAMES.finditer(section) for n in TICKED.findall(b.group(1))]


def note_blocks(note: Path) -> tuple[list, list]:
    """The "Statement grades" and "Proof sketches" YAML lists of a proof-check note.

    A block that is missing, empty or doesn't parse gives an empty list; the commit hooks
    (check-grades.py, check-sketches.py) report malformed blocks, so this only warns.
    """
    if not note.is_file():
        return [], []
    text = notelib.strip_comments(note.read_text(encoding="utf-8"))
    out = []
    for heading in ("Statement grades", "Proof sketches"):
        block = notelib.section_yaml(text, heading)
        try:
            entries = yaml.safe_load(block) if block and block.strip() else []
        except yaml.YAMLError:
            print(f"warning: {note}: '{heading}' does not parse; skipped")
            entries = []
        out.append([e for e in entries or [] if isinstance(e, dict)])
    return out[0], out[1]


def attach_notes(papers: dict) -> tuple[int, int]:
    """Add each alias's grade and back-translation, and each label's proof sketch."""
    n_plain = n_sketch = 0
    for p in papers["papers"]:
        grades, sketches = note_blocks(ROOT / p["note"])
        by_alias = {str(g.get("alias", "")).strip(): g for g in grades}
        for r in p["results"]:
            g = by_alias.get(r["decl"].rsplit(".", 1)[-1])
            if g and isinstance(g.get("back_translation"), str):
                r["grade"] = str(g.get("grade", "")).strip()
                r["plain"] = g["back_translation"].strip()
                n_plain += 1
        labels = {notelib.label_key(x["label"]): x["label"] for x in p["results"] + p["notFormalized"]}
        p["sketches"] = {}
        for e in sketches:
            label = labels.get(notelib.label_key(str(e.get("label", ""))))
            if label and isinstance(e.get("sketch"), str):
                p["sketches"][label] = e["sketch"].strip()
        n_sketch += len(p["sketches"])
    return n_plain, n_sketch


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=ROOT / ".lake/build/results-page")
    args = ap.parse_args()

    papers = json.loads((ROOT / "docs/papers.json").read_text())
    full = json.loads((ROOT / ".lake/build/results_index.json").read_text())

    head = git("rev-parse", "HEAD")
    gen = full["generated"]
    if gen["commit"] != head:
        print(f"warning: full index is from {gen['commit'][:8]}, HEAD is {head[:8]}; rerun lake exe results_index")
    if git("status", "--porcelain", "--", "ExperimentLib", "docs/papers.json"):
        print("warning: uncommitted changes under ExperimentLib/; source links may be off")

    # Declarations in file order; the first record of a name wins for dependency lookups.
    recs = [(m["name"], d) for m in full["modules"] for d in m["decls"]]
    index: dict[str, int] = {}
    for i, (_, d) in enumerate(recs):
        index.setdefault(d["name"], i)
    n = len(recs)
    deps = [sorted({index[x] for x in d.get("deps", []) if x in index and index[x] != i}) for i, (_, d) in enumerate(recs)]
    found = [is_foundation(m) for m, _ in recs]

    # Transitive closures as bitsets, in reverse topological order (the graph is acyclic up to
    # mutual recursion, which the iteration below tolerates by stopping at revisits).
    closure: list[int | None] = [None] * n
    for start in range(n):
        if closure[start] is not None:
            continue
        stack, on = [(start, iter(deps[start]))], {start}
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                stack.pop()
                c = 0
                for u in deps[v]:
                    c |= (1 << u) | (closure[u] or 0)
                closure[v] = c
                on.discard(v)
            elif closure[w] is None and w not in on:
                on.add(w)
                stack.append((w, iter(deps[w])))

    def frontier(t: int) -> list[int]:
        """Foundation declarations reached from t through non-foundation declarations only."""
        if found[t]:
            return [t]
        out, seen, todo = set(), {t}, [t]
        while todo:
            v = todo.pop()
            for u in deps[v]:
                if u in seen:
                    continue
                seen.add(u)
                (out.add if found[u] else todo.append)(u)
        return sorted(out)

    # Main results named in module docstrings.
    mods_by_name = {m["name"]: m for m in full["modules"]}
    main: set[int] = set()
    for mname, m in mods_by_name.items():
        if not is_foundation(mname):
            continue
        names = [d["name"] for d in m["decls"]]
        for short in main_result_names(m.get("doc")):
            for nm in names:
                if nm == short or nm.endswith("." + short):
                    main.add(index[nm])

    # Paper results: direct (frontier) and transitive foundation uses.
    direct_users: dict[int, set[tuple[str, str]]] = {}
    trans_users: dict[int, set[tuple[str, str]]] = {}
    uses: dict[int, list[int]] = {}
    for p in papers["papers"]:
        for r in p["results"]:
            t = index.get(r["target"], index.get(r["decl"]))
            if t is None:
                r["uses"] = []
                continue
            fr = frontier(t)
            uses[id(r)] = fr
            key = (p["key"], r["label"])
            for f in fr:
                direct_users.setdefault(f, set()).add(key)
            c = (closure[t] or 0) | (1 << t)
            while c:
                low = c & -c
                f = low.bit_length() - 1
                c ^= low
                if found[f]:
                    trans_users.setdefault(f, set()).add(key)

    keep = sorted(set(direct_users) | main | {f for f in trans_users if recs[f][1]["kind"] == "theorem"})
    fidx = {f: k for k, f in enumerate(keep)}
    foundations = []
    for f in keep:
        mname, d = recs[f]
        du, tu = direct_users.get(f, set()), trans_users.get(f, set())
        foundations.append(
            {
                "i": f,
                "n": d["name"],
                "k": d["kind"],
                "m": mname,
                "l": d["line"],
                "doc": (d.get("doc") or "")[:FOUNDATION_DOC_MAX],
                "f": folder_of(mname),
                "main": f in main,
                "dp": len({k for k, _ in du}),
                "dr": len(du),
                "tp": len({k for k, _ in tu}),
                "tr": len(tu),
            }
        )
    for p in papers["papers"]:
        for r in p["results"]:
            r["uses"] = [fidx[f] for f in uses.get(id(r), []) if f in fidx]

    decls = [
        [d["name"], d["kind"], m, d["line"], d["statement"][:STATEMENT_MAX], (d.get("doc") or "")[:DOC_MAX], deps[i]]
        for i, (m, d) in enumerate(recs)
    ]
    modfile = {m["name"]: m["file"] for m in full["modules"]}

    papers["source"] = {
        "repo": "https://github.com/jrnold/experiment-lib",
        "prefix": git("rev-parse", "--show-prefix"),
        "commit": head,
        "indexDate": gen["date"],
    }
    papers["moduleFiles"] = modfile
    n_plain, n_sketch = attach_notes(papers)
    abstracts_file = ROOT / "docs/abstracts.json"
    abstracts = json.loads(abstracts_file.read_text()) if abstracts_file.exists() else {}
    for p in papers["papers"]:
        if a := abstracts.get(p["key"]):
            p["abstract"] = {"text": a["abstract"], "source": a["source"], "url": a["url"]}
    papers["foundations"] = foundations

    out: Path = args.out
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "tools/index/page.html", out / "index.html")
    shutil.copyfile(ROOT / "tools/index/browse.html", out / "browse.html")
    for asset in (ROOT / "tools/index/assets").iterdir():
        shutil.copyfile(asset, out / asset.name)
    (out / "papers.json").write_text(json.dumps(papers, ensure_ascii=False, separators=(",", ":")))
    with (out / "decls.json").open("w") as f:
        f.write("[\n")
        f.write(",\n".join(json.dumps(d, ensure_ascii=False, separators=(",", ":")) for d in decls))
        f.write("\n]\n")
    nres = sum(len(p["results"]) for p in papers["papers"])
    used = sum(1 for x in foundations if x["tr"])
    print(
        f"wrote {out}: {len(papers['papers'])} papers, {nres} tagged results, {len(decls)} declarations, "
        f"{len(foundations)} foundation entries ({len(main)} main results, {used} used by paper results), "
        f"{sum(len(x) for x in deps)} dependency edges, {n_plain} back-translations, {n_sketch} proof sketches"
    )


if __name__ == "__main__":
    main()
