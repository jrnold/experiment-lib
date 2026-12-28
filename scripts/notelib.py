"""Shared helpers for the proof-check gate scripts.

Reads YAML blocks from proof-check notes, maps a note to its paper's Lean folder, and parses the
`@[paper_result ...]` aliases and `paper_not_formalized` commands in that folder. Used by check-outline-coverage.py and
check-grades.py.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PLACEHOLDER = re.compile(r"<[^<>\n]*>")

ALIAS = re.compile(
    r'@\[\s*paper_result\s+"((?:[^"\\]|\\.)*)"(.*?)\]\s*alias\s+([^\s:]+)',
    re.DOTALL,
)
NOT_FORMALIZED = re.compile(
    r'^paper_not_formalized\s+"((?:[^"\\]|\\.)*)"((?:\s*\([^()\n]*\))*)', re.MULTILINE,
)
VERDICT = re.compile(r"verdict\s*:=\s*\.?(\w+)")
SEVERITY = re.compile(r"severity\s*:=\s*\.?(\w+)")


@dataclass(frozen=True)
class Alias:
    """One tag of a paper result in the Lean.

    Either `@[paper_result "<label>" ...] alias <name> := ...` (name is the alias), or
    `paper_not_formalized "<label>"` (name is None, verdict notFormalized).
    """

    name: str | None
    label: str
    verdict: str | None
    severity: str | None
    file: str
    line: int


EQ_PREFIX = re.compile(r"^(?:Eqs?\.|Equations?)\s*(?=\()")
DASHES = re.compile(r"\s*[-\u2010-\u2015]\s*")


def label_key(label: str) -> str:
    """A label normalized for matching: one dash style, no "Eq."/"Equations" prefix.

    `Equations (3.1)–(3.10)` and `(3.1)-(3.10)` name the same result; other spellings must
    match exactly.
    """
    key = " ".join(label.split())
    key = EQ_PREFIX.sub("", key)
    return DASHES.sub("-", key)


def strip_comments(text: str) -> str:
    return re.sub(r"<!--.*?-->", "", text, flags=re.DOTALL)


def section_yaml(text: str, heading: str) -> str | None:
    """The first ```yaml block in the `## <heading>` section.

    None if the heading is absent; "" if the section has no yaml block.
    """
    match = re.search(rf"^## {re.escape(heading)}\s*$", text, flags=re.MULTILINE)
    if match is None:
        return None
    rest = text[match.end():]
    nxt = re.search(r"^## ", rest, flags=re.MULTILINE)
    section = rest[: nxt.start()] if nxt else rest
    block = re.search(r"^```ya?ml\s*\n(.*?)^```\s*$", section, flags=re.MULTILINE | re.DOTALL)
    return block.group(1) if block else ""


def placeholders(value, path: str, errors: list[str]) -> None:
    """Report every string (or key) that still holds a `<...>` template placeholder."""
    if isinstance(value, str):
        if PLACEHOLDER.search(value):
            errors.append(f"{path}: template placeholder left: {value.strip()[:60]!r}")
    elif isinstance(value, dict):
        for key, item in value.items():
            if isinstance(key, str) and PLACEHOLDER.search(key):
                errors.append(f"{path}: template placeholder left as a key: {key!r}")
            placeholders(item, f"{path}.{key}", errors)
    elif isinstance(value, list):
        for i, item in enumerate(value):
            placeholders(item, f"{path}[{i}]", errors)


def note_folders(root: Path = ROOT) -> dict[str, str]:
    """Map each note path in docs/papers.json to its paper folder (both repo-relative)."""
    index = root / "docs" / "papers.json"
    if not index.exists():
        return {}
    papers = json.loads(index.read_text(encoding="utf-8")).get("papers", [])
    out: dict[str, str] = {}
    for paper in papers:
        note, folders = paper.get("note"), paper.get("folders") or []
        if note and folders:
            out[note] = folders[0]
    return out


def folder_for(note: Path, folder: Path | None, root: Path = ROOT) -> Path | None:
    """The paper folder for a note: `folder` if given, else the one docs/papers.json lists."""
    if folder is not None:
        return folder
    try:
        rel = note.resolve().relative_to(root).as_posix()
    except ValueError:
        rel = note.as_posix()
    found = note_folders(root).get(rel)
    return root / found if found else None


def notes_for_lean(paths: list[Path], root: Path = ROOT) -> list[Path]:
    """The notes of the paper folders that contain the given Lean files."""
    by_folder = {folder: note for note, folder in note_folders(root).items()}
    notes: list[Path] = []
    for path in paths:
        try:
            rel = path.resolve().relative_to(root).as_posix()
        except ValueError:
            continue
        for folder, note in by_folder.items():
            if rel.startswith(folder.rstrip("/") + "/") and (root / note) not in notes:
                notes.append(root / note)
    return notes


def aliases(folder: Path) -> list[Alias]:
    """Every paper_result alias in the .lean files under `folder`."""
    return [tag for tag in tags(folder) if tag.name is not None]


def tags(folder: Path) -> list[Alias]:
    """Every paper_result alias and paper_not_formalized command under `folder`."""
    out: list[Alias] = []
    for path in sorted(folder.rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        for m in NOT_FORMALIZED.finditer(text):
            severity = SEVERITY.search(m.group(2))
            out.append(Alias(
                name=None,
                label=m.group(1).replace('\\"', '"'),
                verdict="notFormalized",
                severity=severity.group(1) if severity else None,
                file=path.as_posix(),
                line=text.count("\n", 0, m.start()) + 1,
            ))
        for m in ALIAS.finditer(text):
            verdict = VERDICT.search(m.group(2))
            severity = SEVERITY.search(m.group(2))
            out.append(Alias(
                name=m.group(3),
                label=m.group(1).replace('\\"', '"'),
                verdict=verdict.group(1) if verdict else None,
                severity=severity.group(1) if severity else None,
                file=path.as_posix(),
                line=text.count("\n", 0, m.start()) + 1,
            ))
    return out
