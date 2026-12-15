#!/usr/bin/env python3
"""Search every Lean library this repo can use for a result before calling it "not available".

Usage: scripts/find-upstream.py [-s SLUG] [-n TOP] [-p] TERM [TERM ...]

Each TERM is a case-insensitive ripgrep regex, matched as whole words (-p: partial words)
against declaration names, docstrings and module headers alike. Give the source's own words,
not only Lean-style names: author surnames ('Li.?Ding', 'Talagrand'), the theorem's common
name, both abbreviated and spelled out ('combinatorial (CLT|central limit)', 'Berry.?Esseen'),
and two or more concept terms ('finite.?population', 'random permutations?'). Each term is
also matched against file names, with spaces as optional separators, so 'combinatorial CLT'
finds CombinatorialCLT.lean. For each term it prints the number of
matching files per library and the top files with their module title, then writes the whole
output to ~/data/experiment-lib/logs/upstream-search/<date>-<slug>.txt for the proof-check
note.

The search fails loudly instead of returning silent zeros: it stops if ripgrep is missing, or
if any library is missing, has no .lean files, or does not match a canary term.
"""

from __future__ import annotations

import argparse
import datetime as dt
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARIES = {
    "ExperimentLib": "ExperimentLib",
    "Causalean": "vendor/Causalean",
    "PaperLib": ".lake/packages/PaperLib/PaperLib",
    "TauCeti": ".lake/packages/TauCeti",
    "cslib": ".lake/packages/cslib",
    "cslib-frontier": ".lake/packages/cslib-frontier",
    "Statlib": ".lake/packages/Statlib/Statlib",
    "LML": ".lake/packages/LeanMachineLearning/LeanMachineLearning",
    "LMLExplore": ".lake/packages/LMLExplore/LMLExplore",
    "Mathlib": ".lake/packages/mathlib/Mathlib",
}
LOG_DIR = Path.home() / "data/experiment-lib/logs/upstream-search"
TITLE = re.compile(r"^# (.+)$", re.MULTILINE)


class SearchBrokenError(RuntimeError):
    """The search cannot be trusted, so its zeros would mean nothing."""


def rg(*args: str) -> list[str]:
    """Run ripgrep and return its output lines; exit code 1 (no match) is not an error."""
    proc = subprocess.run(["rg", *args], capture_output=True, text=True, check=False)
    if proc.returncode > 1:
        raise SearchBrokenError(f"rg {' '.join(args)} failed: {proc.stderr.strip()}")
    return proc.stdout.splitlines()


def check_libraries() -> list[str]:
    """Confirm each library exists, has Lean files, and matches a canary term."""
    lines = []
    for name, rel in LIBRARIES.items():
        path = ROOT / rel
        if not path.is_dir():
            raise SearchBrokenError(f"library {name} missing at {path} (seed .lake first)")
        n_files = len(rg("--files", "-g", "*.lean", str(path)))
        n_canary = len(rg("-l", "-g", "*.lean", "-e", "^theorem ", str(path)))
        if n_files == 0 or n_canary == 0:
            raise SearchBrokenError(
                f"library {name} has {n_files} .lean files, {n_canary} with theorems"
            )
        lines.append(f"{name:<15} {n_files:>6} .lean files searched")
    return lines


def module_title(path: Path) -> str:
    """Return the first markdown heading in a file's module docstring, or ''."""
    try:
        match = TITLE.search(path.read_text(errors="replace"))
    except OSError:
        return ""
    return match.group(1).strip() if match else ""


def search(term: str, *, whole_words: bool, top: int) -> list[str]:
    """Report per-library file counts and the top files for one term."""
    flags = ["-c", "-i", "-g", "*.lean", "-e", term]
    if whole_words:
        flags.insert(0, "-w")
    hits: list[tuple[int, Path]] = []
    for line in rg(*flags, *(str(ROOT / rel) for rel in LIBRARIES.values())):
        file, _, count = line.rpartition(":")
        hits.append((int(count), Path(file)))
    lines = [f"## {term}"]
    for name, rel in LIBRARIES.items():
        base = ROOT / rel
        n = sum(1 for _, f in hits if f.is_relative_to(base))
        lines.append(f"  {name:<15} {n:>5} files")
    if hits:
        lines.append("  top files (matches, file, module title):")
        for count, file in sorted(hits, key=lambda h: -h[0])[:top]:
            rel = file.relative_to(ROOT)
            lines.append(f"    {count:>4}  {rel}  {module_title(file)}")
    else:
        lines.append("  no matches in any library")
    # File names: CamelCase module names hide phrases from a text search, so match the term
    # against paths with spaces turned into optional separators.
    path_re = re.compile(re.sub(r"(\\ | )+", "[ _.-]?", term), re.IGNORECASE)
    named = [f for f in all_files() if path_re.search(f.stem)]
    if named:
        lines.append(f"  file names matching ({len(named)}):")
        lines += [f"    {f.relative_to(ROOT)}  {module_title(f)}" for f in named[:top]]
    lines.append("")
    return lines


_FILES: list[Path] = []


def all_files() -> list[Path]:
    """Every .lean file in every library, listed once per run."""
    if not _FILES:
        for rel in LIBRARIES.values():
            _FILES.extend(Path(f) for f in rg("--files", "-g", "*.lean", str(ROOT / rel)))
    return _FILES


def main() -> int:
    """Parse arguments, run the searches, print and log the report."""
    parser = argparse.ArgumentParser(
        description=__doc__.split("\n\n", 1)[0],
        epilog="See the module docstring (scripts/find-upstream.py) for search-term advice.",
    )
    parser.add_argument("terms", nargs="+", metavar="TERM")
    parser.add_argument("-s", "--slug", default="search", help="name for the log file")
    parser.add_argument("-n", "--top", type=int, default=8, help="top files to list per term")
    parser.add_argument("-p", "--partial", action="store_true", help="match partial words")
    args = parser.parse_args()

    try:
        if shutil.which("rg") is None:
            raise SearchBrokenError("ripgrep (rg) is not on PATH")
        now = dt.datetime.now().astimezone()
        out = [
            f"# find-upstream {now:%Y-%m-%d %H:%M:%S} in {ROOT}",
            f"# terms: {' '.join(args.terms)}",
            "",
            *check_libraries(),
            "",
        ]
        for term in args.terms:
            out += search(term, whole_words=not args.partial, top=args.top)
    except SearchBrokenError as err:
        print(f"find-upstream: search is broken, so no result can be trusted: {err}", file=sys.stderr)
        return 3

    LOG_DIR.mkdir(parents=True, exist_ok=True)
    log = LOG_DIR / f"{now:%Y-%m-%d}-{args.slug}.txt"
    text = "\n".join(out) + "\n"
    log.write_text(text)
    print(text, end="")
    print(f"log: {log}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
