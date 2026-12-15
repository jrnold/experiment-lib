#!/usr/bin/env python3
"""Check that a paper's Lean tags cover its proof-check note's outline.

Usage: scripts/check-outline-coverage.py [--folder DIR] [--require] FILE...

FILE is a proof-check note or a .lean file under a paper folder (which stands for that paper's
note). The paper folder comes from docs/papers.json, or from --folder for a paper not yet in the
index (one note only). For each note with a "## Paper outline" block:

- every outline entry of kind "result" is tagged with its label, by a `paper_result` alias or a
  `paper_not_formalized` command;
- every alias's label is an outline label (catches typos and results missing from the outline;
  a paper_not_formalized label need not be in the outline, which lists what the Lean must match);
  labels match after normalizing dashes and an "Eq."/"Equations" prefix (notelib.label_key);
- all tags of one label share the same verdict and severity.

Without --require (as a commit hook), a note is skipped when it has no outline, when its paper
is not yet in docs/papers.json, or when the paper has no tags yet. The outline's own format is
checked by check-note-outline.py.

Exit status: 0 if every note passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import sys
from collections import defaultdict
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import notelib


def check_coverage(outline, found: list[notelib.Alias]) -> list[str]:
    errors: list[str] = []
    entries = outline.get("results") if isinstance(outline, dict) else None
    if not isinstance(entries, list):
        return ["outline has no results list (run check-note-outline.py)"]
    labelled = [e for e in entries if isinstance(e, dict) and isinstance(e.get("label"), str)]
    kinds = {notelib.label_key(e["label"]): e.get("kind") for e in labelled}
    written = {notelib.label_key(e["label"]): e["label"] for e in labelled}
    by_label: dict[str, list[notelib.Alias]] = defaultdict(list)
    for alias in found:
        by_label[notelib.label_key(alias.label)].append(alias)

    for label, kind in kinds.items():
        if kind == "result" and label not in by_label:
            errors.append(
                f"outline result {written[label]!r} is not tagged (give it a paper_result "
                "alias, or a paper_not_formalized command with the reason)"
            )
    for label, group in sorted(by_label.items()):
        first = group[0]
        named = [a for a in group if a.name]
        if label not in kinds and named:
            errors.append(
                f"{named[0].file}:{named[0].line}: alias {named[0].name} has label "
                f"{first.label!r}, which is not an outline label"
            )
        pairs = {(a.verdict, a.severity) for a in group}
        if len(pairs) > 1:
            shown = ", ".join(
                f"{a.name or 'paper_not_formalized'} ({a.verdict}, {a.severity})" for a in group
            )
            errors.append(
                f"label {first.label!r}: tags disagree on verdict or severity: {shown}"
            )
    return errors


def check_note(note: Path, folder: Path | None, require: bool) -> list[str]:
    text = notelib.strip_comments(note.read_text(encoding="utf-8"))
    block = notelib.section_yaml(text, "Paper outline")
    if block is None or not block.strip():
        return ["missing '## Paper outline' yaml block"] if require else []
    try:
        outline = yaml.safe_load(block)
    except yaml.YAMLError:
        return ["outline YAML does not parse (run check-note-outline.py)"]
    paper = notelib.folder_for(note, folder)
    if paper is None:
        if not require:
            return []  # a new paper, not yet in docs/papers.json
        return ["no paper folder: the note is not in docs/papers.json; pass --folder"]
    if not paper.is_dir():
        return [f"paper folder {paper} does not exist"]
    found = notelib.tags(paper)
    if not found:
        if not require and folder is None:
            return []  # nothing tagged yet
        return [f"no paper_result or paper_not_formalized tags under {paper}"]
    return check_coverage(outline, found)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--folder", type=Path, help="the paper folder, for one note")
    parser.add_argument(
        "--require", action="store_true", help="fail when a note has no outline",
    )
    args = parser.parse_args(argv)
    notes = [p for p in args.files if p.suffix == ".md"]
    for note in notelib.notes_for_lean([p for p in args.files if p.suffix == ".lean"]):
        if all(note.resolve() != n.resolve() for n in notes):
            notes.append(note)
    if args.folder is not None and len(notes) != 1:
        parser.error("--folder needs exactly one note")
    failed = False
    for note in notes:
        for err in check_note(note, args.folder, args.require):
            failed = True
            print(f"{note}: {err}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
