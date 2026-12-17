#!/usr/bin/env python3
"""Fail on a Lean line longer than 100 characters (AGENTS.md, "Lean conventions").

Usage: scripts/check-line-length.py FILE...

Length counts Unicode codepoints, as Mathlib's longLine linter does. A long string literal
can be split with a string gap: end the line with `\\` inside the string, and the newline and
the next line's leading spaces are skipped.

Exit status: 0 if every line fits, 1 otherwise.
"""

import sys

LIMIT = 100


def main(paths: list[str]) -> int:
    bad = 0
    for path in paths:
        with open(path, encoding="utf-8") as f:
            for n, line in enumerate(f, 1):
                width = len(line.rstrip("\n"))
                if width > LIMIT:
                    print(f"{path}:{n}: {width} characters (limit {LIMIT})")
                    bad += 1
    if bad:
        print(f"{bad} line(s) over {LIMIT} characters; wrap them (see AGENTS.md).")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
