"""Tests for scripts/check-note-outline.py, the proof-check note outline check."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location(
    "check_note_outline", ROOT / "scripts" / "check-note-outline.py"
)
assert _spec is not None and _spec.loader is not None
check = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(check)

GOOD_OUTLINE = """\
```yaml
estimand: "the sample average treatment effect tau"
settings:
  design:
    random: "the assignment vector only"
    fixed: "potential outcomes"
    law: "complete randomization, n1 of n treated"
    results: ["Theorem 1"]
results:
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      Potential outcomes are bounded: |Y_i(z)| <= M.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      Under Assumption 1, E[hat tau] = tau and Var(hat tau) = S_1^2/n_1 + S_0^2/n_0 - S_tau^2/n.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "divisor of S_1^2"
        reading: "S_1^2 divides by n - 1"
        evidence: "the proof expands it with n - 1 in eq. (A.2)"
symbols:
  - name: "S_tau^2"
    meaning: "finite-population variance of unit effects, divisor n - 1"
```
"""


def note(outline: str | None = GOOD_OUTLINE, read_from: str | None = "LaTeX source") -> str:
    parts = ["# Proof check: A and B, \"Title\" (arXiv:0000.00000v1)\n", "Source: v1.\n"]
    if read_from is not None:
        parts.append(f"Read from: {read_from}\n")
    parts.append("## Summary\n\nAll holds.\n")
    if outline is not None:
        parts.append("## Paper outline\n\n" + outline)
    parts.append("\n## Findings\n\nNone.\n")
    return "\n".join(parts)


def run(tmp_path: Path, text: str, require: bool = True) -> list[str]:
    path = tmp_path / "x-proof-check.md"
    path.write_text(text, encoding="utf-8")
    return check.check_file(path, require)


def test_good_note_passes(tmp_path: Path) -> None:
    assert run(tmp_path, note()) == []


def test_old_note_without_outline_passes_when_not_required(tmp_path: Path) -> None:
    assert run(tmp_path, note(outline=None, read_from=None), require=False) == []


def test_new_note_needs_outline_and_read_from(tmp_path: Path) -> None:
    errors = run(tmp_path, note(outline=None, read_from=None))
    assert any("Read from" in e for e in errors)
    assert any("Paper outline" in e for e in errors)


@pytest.mark.parametrize("value", ["PDF text extraction (pages checked: 3, 7)", "OCR of a scan"])
def test_read_from_values_accepted(tmp_path: Path, value: str) -> None:
    assert run(tmp_path, note(read_from=value)) == []


def test_read_from_placeholder_rejected(tmp_path: Path) -> None:
    errors = run(tmp_path, note(read_from="<LaTeX source | PDF text extraction | OCR of a scan>"))
    assert any("Read from" in e for e in errors)


def test_read_from_inside_comment_does_not_count(tmp_path: Path) -> None:
    commented = "<!--\nRead from: LaTeX source\n-->\n## Summary"
    text = note(read_from=None).replace("## Summary", commented)
    assert any("Read from" in e for e in run(tmp_path, text))


def test_existing_outline_is_checked_even_when_not_required(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('kind: result', 'kind: theorem')
    errors = run(tmp_path, note(outline=bad), require=False)
    assert any("kind must be one of" in e for e in errors)


def test_placeholder_left_in_outline(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('"the assignment vector only"', '"<what is random>"')
    assert any("placeholder" in e for e in run(tmp_path, note(outline=bad)))


def test_unknown_label_reference(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('inherits: ["Assumption 1"]', 'inherits: ["Assumption 9"]')
    assert any("'Assumption 9' is not a label" in e for e in run(tmp_path, note(outline=bad)))


def test_setting_lists_unknown_result(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('results: ["Theorem 1"]', 'results: ["Theorem 2"]')
    assert any("'Theorem 2' is not a label" in e for e in run(tmp_path, note(outline=bad)))


def test_yaml_that_does_not_parse(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('source: own\n    statement: |\n      Potential',
                               'source: own: yes\n    statement: |\n      Potential')
    assert any("does not parse" in e for e in run(tmp_path, note(outline=bad)))


def test_bad_source_and_incomplete_reading(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace("source: own\n    statement: |\n      Under",
                               "source: theirs\n    statement: |\n      Under")
    bad = bad.replace('        evidence: "the proof expands it with n - 1 in eq. (A.2)"\n', "")
    errors = run(tmp_path, note(outline=bad))
    assert any("source must be" in e for e in errors)
    assert any("needs choice, reading, and evidence" in e for e in errors)


def test_duplicate_labels(tmp_path: Path) -> None:
    bad = GOOD_OUTLINE.replace('label: "Assumption 1"', 'label: "Theorem 1"').replace(
        'inherits: ["Assumption 1"]', "inherits: []")
    assert any("more than once" in e for e in run(tmp_path, note(outline=bad)))


def test_heading_without_yaml_block(tmp_path: Path) -> None:
    assert any("no ```yaml block" in e for e in run(tmp_path, note(outline="Prose only.\n")))


def test_template_is_complete_but_unfilled(tmp_path: Path) -> None:
    """The template has every section and field; it fails only because it isn't filled in."""
    text = (ROOT / "docs" / "templates" / "proof-check.md").read_text(encoding="utf-8")
    errors = run(tmp_path, text)
    assert any("placeholder" in e for e in errors), "the unfilled template must not pass"
    structural = ("missing", "does not parse", "no ```yaml", "must be a")
    assert not [e for e in errors if any(s in e for s in structural)], errors
