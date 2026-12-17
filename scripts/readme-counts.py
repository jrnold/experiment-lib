#!/usr/bin/env python3
"""Keep the counts in README.md in step with docs/papers.json and the proof-check notes.

README.md states two sets of counts that change with every paper:

- the coverage sentence near the top:

      The library covers 79 papers and 1,830 of their numbered results. 1,214 of these are
      formalized: 809 are proved as stated, and 231 are shown false as printed (205 of them
      with a corrected statement proved).

- the review sentence in "Read this before relying on anything here":

      So far 20 of the 79 papers have the re-derivation review and 14 have the
      statement-by-statement grades.

Results are counted by label, one verdict per label (all aliases of a label share it):
"formalized" is every label not `notFormalized`, "false as printed" is `corrected` plus
`falseCounterexample`, and "with a corrected statement" is `corrected`. A paper has the
re-derivation review when its `review` is `rederivation`, and has statement grades when its
proof-check note's "Statement grades" block has at least one entry.

The script rewrites the numbers in place (a sentence may wrap anywhere) and exits 1 when it
changed README.md, so the commit hook fails once and the fixed file can be staged. It also exits
1, with an error, when it can't find a sentence: reword a sentence and this script together.

Usage: scripts/readme-counts.py [--check]

--check reports stale counts without rewriting README.md.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import notelib

ROOT = notelib.ROOT
README = ROOT / "README.md"
PAPERS = ROOT / "docs" / "papers.json"

W = r"\s+"
N = r"(\d[\d,]*)"


def words(*parts: str) -> re.Pattern[str]:
    """Words and number groups joined by any whitespace, so a sentence may wrap anywhere."""
    return re.compile(W.join(parts))


COVERAGE = words(
    "The", "library", "covers", N, "papers", "and", N, "of", "their", "numbered",
    r"results\.", N, "of", "these", "are", "formalized:", N, "are", "proved", "as",
    "stated,", "and", N, "are", "shown", "false", "as", "printed", r"\(" + N, "of", "them",
    "with", "a", "corrected", "statement", r"proved\)",
)
REVIEW = words(
    "So", "far", N, "of", "the", N, "papers", "have", "the", "re-derivation", "review",
    "and", N, "have", "the", "statement-by-statement", "grades",
)


def has_grades(note: Path) -> bool:
    """Whether a proof-check note's "Statement grades" block has at least one entry."""
    if not note.is_file():
        return False
    text = notelib.strip_comments(note.read_text(encoding="utf-8"))
    block = notelib.section_yaml(text, "Statement grades")
    if not block or not block.strip():
        return False
    try:
        entries = yaml.safe_load(block)
    except yaml.YAMLError:
        return False
    return any(isinstance(e, dict) for e in entries or [])


def counts() -> dict[str, tuple[int, ...]]:
    """The numbers each sentence should state, in the order they appear in it."""
    papers = json.loads(PAPERS.read_text(encoding="utf-8"))["papers"]
    verdicts: Counter[str] = Counter()
    for p in papers:
        by_label = {r["label"]: r["verdict"] for r in p["results"] + p["notFormalized"]}
        verdicts.update(by_label.values())
    labels = sum(verdicts.values())
    coverage = (
        len(papers),
        labels,
        labels - verdicts["notFormalized"],
        verdicts["asStated"],
        verdicts["corrected"] + verdicts["falseCounterexample"],
        verdicts["corrected"],
    )
    review = (
        sum(p.get("review") == "rederivation" for p in papers),
        len(papers),
        sum(has_grades(ROOT / p["note"]) for p in papers if p.get("note")),
    )
    return {"coverage": coverage, "review": review}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="report only; don't rewrite")
    parser.add_argument("files", nargs="*", help="ignored (the hook passes changed files)")
    args = parser.parse_args()

    text = README.read_text(encoding="utf-8")
    want = counts()
    out = text
    stale = []
    for name, pattern in (("coverage", COVERAGE), ("review", REVIEW)):
        m = pattern.search(out)
        if not m:
            print(
                f"README.md: the {name} sentence is missing or reworded; update "
                "scripts/readme-counts.py with it",
                file=sys.stderr,
            )
            return 1
        have = tuple(int(g.replace(",", "")) for g in m.groups())
        if have == want[name]:
            continue
        stale.append(f"{name} {have} -> {want[name]}")
        # Replace the numbers right to left so earlier offsets stay valid.
        for i in range(len(have), 0, -1):
            out = out[: m.start(i)] + f"{want[name][i - 1]:,}" + out[m.end(i) :]
    if not stale:
        return 0
    msg = "README.md: stale counts: " + "; ".join(stale)
    if args.check:
        print(msg, file=sys.stderr)
        return 1
    README.write_text(out, encoding="utf-8")
    print(msg + " (fixed; stage README.md)")
    return 1


if __name__ == "__main__":
    sys.exit(main())
