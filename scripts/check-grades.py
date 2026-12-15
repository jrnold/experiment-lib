#!/usr/bin/env python3
"""Check a proof-check note's statement grades against the paper's aliases and verdicts.

Usage: scripts/check-grades.py [--folder DIR] [--require] FILE...

FILE is a proof-check note or a .lean file under a paper folder (which stands for that paper's
note). The paper folder comes from docs/papers.json, or from --folder for a paper not yet in the
index (one note only).

The "## Statement grades" section holds a ```yaml list written by the back-translation reviewer
(AGENTS.md step 9, docs/proof-check-guide.md section 2), one entry per `paper_result` alias:

    - alias: lemma_4_1
      label: "Lemma 4.1"
      grade: repair
      back_translation: |
        For every X with X_E^T X_E invertible, ...

The check fails when:

- an entry is malformed, has an unknown grade, or still holds a template placeholder;
- an alias has no entry, an entry names no alias, or an entry's label differs from its alias's;
- any alias is graded drift or assumed crux (these block the commit);
- the grades of a label's aliases don't support the label's verdict (VERDICT_RULES).

Without --require (as a commit hook), a note is skipped when it has no grades section, or when
its paper is not yet in docs/papers.json.

Exit status: 0 if every note passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import notelib

ENTRY_KEYS = ("alias", "label", "grade", "back_translation")
BLOCKING = ("drift", "assumed crux")
SIDE = "side result"
GRADES = (
    "matched", "regularity", "extra hypothesis", "cited hypothesis", "weaker",
    "counterexample", "repair", "substitute", SIDE, *BLOCKING,
)


@dataclass(frozen=True)
class Rule:
    """Which main grades (those other than "side result") a verdict allows and needs.

    `allowed`: every main grade must be one of these. `needs`: at least one main grade must be
    one of these (empty means at least one main grade of any allowed kind).
    """

    allowed: frozenset[str]
    needs: frozenset[str] = frozenset()
    why: str = ""


_PROVED = frozenset({"matched", "regularity"})
_HYP = frozenset({"extra hypothesis", "cited hypothesis"})
VERDICT_RULES: dict[str, Rule] = {
    "asStated": Rule(_PROVED, why="asStated needs every alias matched or regularity"),
    "specialization": Rule(_PROVED, why="specialization needs matched or regularity"),
    "conditional": Rule(
        _PROVED | _HYP, _HYP,
        why="conditional needs an extra or cited hypothesis, and no weaker grade",
    ),
    "partialProof": Rule(
        _PROVED | _HYP | {"weaker"}, frozenset({"weaker"}),
        why="partialProof needs a weaker grade",
    ),
    "corrected": Rule(
        _PROVED | _HYP | {"weaker", "counterexample", "repair"}, frozenset({"repair"}),
        why="corrected needs a repair grade",
    ),
    "falseCounterexample": Rule(
        frozenset({"counterexample"}), frozenset({"counterexample"}),
        why="falseCounterexample needs a counterexample and no repair or proof of the claim",
    ),
    "notFormalized": Rule(
        frozenset({"substitute"}), why="notFormalized aliases name substitutes",
    ),
}


def check_entries(entries, found: list[notelib.Alias]) -> list[str]:
    errors: list[str] = []
    if not isinstance(entries, list) or not entries:
        return ["grades must be a non-empty list"]
    notelib.placeholders(entries, "grades", errors)
    by_name = {a.name: a for a in found}
    graded: dict[str, str] = {}
    for i, entry in enumerate(entries):
        where = f"grades[{i}]"
        if not isinstance(entry, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        missing = [k for k in ENTRY_KEYS if not isinstance(entry.get(k), str)
                   or not entry[k].strip()]
        if missing:
            errors.append(f"{where}: missing or empty {', '.join(missing)}")
            continue
        name, grade = entry["alias"].strip(), entry["grade"].strip()
        where = f"grades[{name}]"
        if grade not in GRADES:
            errors.append(f"{where}: grade {grade!r} is not one of {', '.join(GRADES)}")
            continue
        if name in graded:
            errors.append(f"{where}: graded more than once")
            continue
        alias = by_name.get(name)
        if alias is None:
            errors.append(f"{where}: no paper_result alias named {name!r}")
            continue
        if notelib.label_key(entry["label"]) != notelib.label_key(alias.label):
            errors.append(
                f"{where}: label {entry['label']!r} differs from the alias's {alias.label!r}"
            )
        if grade in BLOCKING:
            errors.append(f"{where}: graded {grade!r}, which blocks the commit")
        graded[name] = grade

    for alias in found:
        if alias.name not in graded:
            errors.append(f"{alias.file}:{alias.line}: alias {alias.name} has no grade")

    by_label: dict[str, list[notelib.Alias]] = defaultdict(list)
    for alias in found:
        by_label[alias.label].append(alias)
    for label, group in sorted(by_label.items()):
        grades = [graded[a.name] for a in group if a.name in graded]
        if len(grades) < len(group) or any(g in BLOCKING for g in grades):
            continue  # already reported
        verdict = group[0].verdict
        rule = VERDICT_RULES.get(verdict or "")
        if rule is None:
            errors.append(f"label {label!r}: unknown verdict {verdict!r}")
            continue
        main = [g for g in grades if g != SIDE]
        bad = sorted({g for g in main if g not in rule.allowed})
        if not main:
            if verdict != "notFormalized":
                errors.append(
                    f"label {label!r} ({verdict}): every alias is a side result; "
                    "grade the alias that states the result"
                )
        elif bad or (rule.needs and not rule.needs & set(main)):
            shown = ", ".join(f"{a.name}: {graded[a.name]}" for a in group)
            errors.append(f"label {label!r} ({verdict}): {rule.why}; grades are {shown}")
    return errors


def check_note(note: Path, folder: Path | None, require: bool) -> list[str]:
    text = notelib.strip_comments(note.read_text(encoding="utf-8"))
    block = notelib.section_yaml(text, "Statement grades")
    if block is None:
        return ["missing '## Statement grades' section"] if require else []
    if not block.strip():
        return ["'## Statement grades' has no ```yaml block"]
    try:
        entries = yaml.safe_load(block)
    except yaml.YAMLError as err:
        return [f"grades YAML does not parse: {err}".replace("\n", " ")]
    paper = notelib.folder_for(note, folder)
    if paper is None:
        if not require:
            return []  # a new paper, not yet in docs/papers.json
        return ["no paper folder: the note is not in docs/papers.json; pass --folder"]
    if not paper.is_dir():
        return [f"paper folder {paper} does not exist"]
    found = notelib.aliases(paper)
    if not found:
        if not require and folder is None:
            return []  # nothing tagged yet
        return [f"no paper_result aliases under {paper}"]
    return check_entries(entries, found)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument("--folder", type=Path, help="the paper folder, for one note")
    parser.add_argument(
        "--require", action="store_true", help="fail when a note has no grades section",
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
