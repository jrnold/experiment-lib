#!/usr/bin/env python3
"""Check that every paper_witness uses the theorem it witnesses.

A witness shows that a label's hypotheses can all hold. It does so only if its proof applies
(or instantiates the hypotheses of) one of that label's aliases; a free-standing example that
never mentions the theorem proves nothing about it. This reads the declaration dependencies in
`.lake/build/results_index.json` (written by `lake exe results_index`) and fails on any
label none of whose witnesses has one of the label's aliases among its transitive dependencies.

A witness can instead prove every hypothesis directly on a model (no dependency on the
theorem), so a failure here means "check by hand or apply the theorem", not "wrong".

Usage: scripts/check-witness-deps.py [--only FOLDER ...]
"""

import argparse
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
ap = argparse.ArgumentParser()
ap.add_argument("--only", nargs="*", default=None, help="paper keys (folder names) to check")
args = ap.parse_args()
idx = json.loads((root / ".lake/build/results_index.json").read_text())
deps = {d["name"]: d.get("deps", []) for m in idx["modules"] for d in m["decls"]}


def closure(name: str) -> set[str]:
    seen, stack = set(), [name]
    while stack:
        for y in deps.get(stack.pop(), []):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


bad = checked = 0
for p in json.loads((root / "docs/papers.json").read_text())["papers"]:
    if args.only is not None and p["key"] not in args.only:
        continue
    by_label: dict[str, list[tuple[str, set[str]]]] = {}
    for w in p.get("witnesses", []):
        target = w.get("target") or w["decl"]
        used = closure(target) | {target}
        for lab in w["labels"]:
            by_label.setdefault(lab, []).append((w["decl"], used))
    for lab, ws in sorted(by_label.items()):
        aliases = [r for r in p["results"] if r["label"] == lab]
        if not aliases:
            continue
        checked += 1
        if not any(r["target"] in used or r["decl"] in used for _, used in ws for r in aliases):
            bad += 1
            names = ", ".join(d.rsplit(".", 1)[-1] for d, _ in ws)
            print(f"FAIL {p['key']}: no witness of \"{lab}\" ({names}) uses its aliases")
print(f"witness labels checked={checked} failed={bad}")
sys.exit(1 if bad else 0)
