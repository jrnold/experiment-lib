#!/usr/bin/env python3
"""Check a proof-check note's proof sketches against the paper's tagged labels.

Usage: scripts/check-sketches.py [--folder DIR] [--require] FILE...

FILE is a proof-check note or a .lean file under a paper folder (which stands for that paper's
note). The paper folder comes from docs/papers.json, or from --folder for a paper not yet in the
index (one note only).

The "## Proof sketches" section holds a ```yaml list written by the step-9 re-derivation reviewer
(AGENTS.md step 9, docs/proof-check-guide.md section 3), one entry per formalized label:

    - label: "Theorem 2"
      sketch: |
        Expand the variance as a double sum over pairs ...

The results page shows each sketch beside its label.

The check fails when:

- an entry is malformed or still holds a template placeholder;
- an entry's label is not a tagged label of the paper, or a label is sketched twice;
- with --require, a label with a `paper_result` alias other than `notFormalized` has no sketch.

Without --require (as a commit hook), a note is skipped when it has no sketches section, or when
its paper is not yet in docs/papers.json.

Exit status: 0 if every note passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import notelib

ENTRY_KEYS = ("label", "sketch")
# The template's placeholders open with a letter right after `<`; math such as `a < b, c > d`
# does not, so it isn't mistaken for one (notelib.PLACEHOLDER is broader).
PLACEHOLDER = re.compile(r"<[A-Za-z][^<>\n]*>")


def check_entries(entries, found: list[notelib.Alias], require: bool) -> list[str]:
    errors: list[str] = []
    if not isinstance(entries, list) or not entries:
        return ["sketches must be a non-empty list"]
    for i, entry in enumerate(entries):
        for key, value in entry.items() if isinstance(entry, dict) else ():
            if isinstance(value, str) and PLACEHOLDER.search(value):
                errors.append(f"sketches[{i}].{key}: template placeholder left: "
                              f"{value.strip()[:60]!r}")
    labels = {notelib.label_key(t.label): t.label for t in found}
    sketched: set[str] = set()
    for i, entry in enumerate(entries):
        where = f"sketches[{i}]"
        if not isinstance(entry, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        missing = [k for k in ENTRY_KEYS if not isinstance(entry.get(k), str)
                   or not entry[k].strip()]
        if missing:
            errors.append(f"{where}: missing or empty {', '.join(missing)}")
            continue
        key = notelib.label_key(entry["label"])
        where = f"sketches[{entry['label']!r}]"
        if key not in labels:
            errors.append(f"{where}: not a tagged label of the paper")
            continue
        if key in sketched:
            errors.append(f"{where}: sketched more than once")
            continue
        sketched.add(key)

    if require:
        formalized = sorted({
            t.label for t in found if t.name is not None and t.verdict != "notFormalized"
        })
        errors.extend(
            f"label {label!r} has no proof sketch"
            for label in formalized if notelib.label_key(label) not in sketched
        )
    return errors


def check_note(note: Path, folder: Path | None, require: bool) -> list[str]:
    text = notelib.strip_comments(note.read_text(encoding="utf-8"))
    block = notelib.section_yaml(text, "Proof sketches")
    if block is None:
        return ["missing '## Proof sketches' section"] if require else []
    if not block.strip():
        return ["'## Proof sketches' has no ```yaml block"]
    try:
        entries = yaml.safe_load(block)
    except yaml.YAMLError as err:
        return [f"sketches YAML does not parse: {err}".replace("\n", " ")]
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
        return [f"no tagged results under {paper}"]
    return check_entries(entries, found, require)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--folder", type=Path, help="the paper folder, for one note")
    parser.add_argument(
        "--require", action="store_true",
        help="fail when a note has no sketches section or a formalized label has no sketch",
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
