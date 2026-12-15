#!/usr/bin/env python3
"""Check the "Paper outline" block and "Read from:" line of proof-check notes.

Usage: scripts/check-note-outline.py [--require] FILE...

Run by prek on docs/notes/*-proof-check.md. Every note that has a "## Paper outline" section must
have a valid outline: a ```yaml block that parses, with the fields docs/templates/proof-check.md
defines, no "<...>" placeholders left, and labels that resolve. A note being added in this commit
(or every file, with --require) must also have the section and a "Read from:" line with one of the
allowed values. Older notes without an outline are left alone.

Exit status: 0 if every file passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

import yaml

READ_FROM = ("LaTeX source", "PDF text extraction", "OCR of a scan")
KINDS = ("definition", "assumption", "result")
SETTING_KEYS = ("random", "fixed", "law", "results")
RESULT_KEYS = ("label", "kind", "source", "statement", "inherits", "depends_on", "readings")
READING_KEYS = ("choice", "reading", "evidence")
PLACEHOLDER = re.compile(r"<[^<>\n]*>")


def added_files() -> set[str]:
    """Paths staged as added in the current commit, relative to the repository root."""
    try:
        out = subprocess.run(
            ["git", "diff", "--cached", "--name-only", "--diff-filter=A"],
            capture_output=True, text=True, check=True,
        ).stdout
    except (OSError, subprocess.CalledProcessError):
        return set()
    return {line.strip() for line in out.splitlines() if line.strip()}


def strip_comments(text: str) -> str:
    return re.sub(r"<!--.*?-->", "", text, flags=re.DOTALL)


def outline_block(text: str) -> str | None:
    """The first ```yaml block after the "## Paper outline" heading, or None if no heading."""
    match = re.search(r"^## Paper outline\s*$", text, flags=re.MULTILINE)
    if match is None:
        return None
    rest = text[match.end():]
    nxt = re.search(r"^## ", rest, flags=re.MULTILINE)
    section = rest[: nxt.start()] if nxt else rest
    block = re.search(r"^```ya?ml\s*\n(.*?)^```\s*$", section, flags=re.MULTILINE | re.DOTALL)
    return block.group(1) if block else ""


def placeholders(value, path: str, errors: list[str]) -> None:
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


def str_list(value, path: str, errors: list[str]) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        errors.append(f"{path}: must be a list of strings (use [] for none)")
        return []
    return value


def check_outline(data, errors: list[str]) -> None:
    if not isinstance(data, dict):
        errors.append("outline: must be a mapping")
        return
    placeholders(data, "outline", errors)
    if not isinstance(data.get("estimand"), str) or not data["estimand"].strip():
        errors.append("estimand: missing or empty")

    results = data.get("results")
    if not isinstance(results, list) or not results:
        errors.append("results: must be a non-empty list")
        results = []
    labels: list[str] = []
    for i, entry in enumerate(results):
        where = f"results[{i}]"
        if not isinstance(entry, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        for key in RESULT_KEYS:
            if key not in entry:
                errors.append(f"{where}: missing {key!r}")
        label = entry.get("label")
        if isinstance(label, str) and label.strip():
            labels.append(label)
            where = f"results[{label!r}]"
        else:
            errors.append(f"{where}: label missing or empty")
        if entry.get("kind") not in KINDS:
            errors.append(f"{where}: kind must be one of {', '.join(KINDS)}")
        source = entry.get("source")
        if not isinstance(source, str) or not (
            source == "own" or source.startswith("cited:")
        ):
            errors.append(f"{where}: source must be 'own' or 'cited: <key and number>'")
        if not isinstance(entry.get("statement"), str) or not entry["statement"].strip():
            errors.append(f"{where}: statement missing or empty")
        str_list(entry.get("inherits", []), f"{where}.inherits", errors)
        str_list(entry.get("depends_on", []), f"{where}.depends_on", errors)
        readings = entry.get("readings", [])
        if not isinstance(readings, list):
            errors.append(f"{where}.readings: must be a list (use [] for none)")
            readings = []
        for j, reading in enumerate(readings):
            if not isinstance(reading, dict) or any(
                not isinstance(reading.get(k), str) or not reading[k].strip()
                for k in READING_KEYS
            ):
                errors.append(f"{where}.readings[{j}]: needs choice, reading, and evidence")

    dupes = {label for label in labels if labels.count(label) > 1}
    for label in sorted(dupes):
        errors.append(f"results: label {label!r} appears more than once")
    known = set(labels)
    for entry in results:
        if not isinstance(entry, dict):
            continue
        for field in ("inherits", "depends_on"):
            value = entry.get(field, [])
            for ref in value if isinstance(value, list) else []:
                if isinstance(ref, str) and ref not in known:
                    errors.append(
                        f"results[{entry.get('label')!r}].{field}: {ref!r} is not a label in "
                        "results (add it, as a cited or assumption entry if need be)"
                    )

    settings = data.get("settings")
    if not isinstance(settings, dict) or not settings:
        errors.append("settings: must be a non-empty mapping")
        settings = {}
    for name, setting in settings.items():
        where = f"settings[{name!r}]"
        if not isinstance(setting, dict):
            errors.append(f"{where}: must be a mapping")
            continue
        for key in SETTING_KEYS:
            if key not in setting:
                errors.append(f"{where}: missing {key!r}")
        for key in ("random", "fixed", "law"):
            if key in setting and (not isinstance(setting[key], str) or not setting[key].strip()):
                errors.append(f"{where}.{key}: must be non-empty text")
        for ref in str_list(setting.get("results", []), f"{where}.results", errors):
            if ref not in known:
                errors.append(f"{where}.results: {ref!r} is not a label in results")

    symbols = data.get("symbols", [])
    if not isinstance(symbols, list):
        errors.append("symbols: must be a list (use [] for none)")
    else:
        for i, sym in enumerate(symbols):
            if not isinstance(sym, dict) or not sym.get("name") or not sym.get("meaning"):
                errors.append(f"symbols[{i}]: needs name and meaning")


def check_file(path: Path, require: bool) -> list[str]:
    text = strip_comments(path.read_text(encoding="utf-8"))
    errors: list[str] = []
    block = outline_block(text)
    if require:
        read_from = re.search(r"^Read from:\s*(.+?)\s*$", text, flags=re.MULTILINE)
        if read_from is None:
            errors.append(
                "missing 'Read from:' line (one of: " + ", ".join(READ_FROM) + ")"
            )
        elif not read_from.group(1).startswith(READ_FROM):
            errors.append(
                f"'Read from:' must start with one of: {', '.join(READ_FROM)}; "
                f"got {read_from.group(1)!r}"
            )
        if block is None:
            errors.append("missing '## Paper outline' section (docs/templates/proof-check.md)")
    if block is None:
        return errors
    if not block.strip():
        errors.append("'## Paper outline' has no ```yaml block")
        return errors
    try:
        data = yaml.safe_load(block)
    except yaml.YAMLError as err:
        errors.append(f"outline YAML does not parse: {err}".replace("\n", " "))
        return errors
    check_outline(data, errors)
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="*", type=Path)
    parser.add_argument(
        "--require", action="store_true",
        help="require the outline and 'Read from:' line in every file, not only added ones",
    )
    args = parser.parse_args(argv)
    added = added_files()
    failed = False
    for path in args.files:
        require = args.require or path.as_posix() in added
        errors = check_file(path, require)
        if errors:
            failed = True
            for err in errors:
                print(f"{path}: {err}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
