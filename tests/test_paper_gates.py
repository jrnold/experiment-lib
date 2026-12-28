"""Tests for the proof-check gate scripts: check-outline-coverage.py, check-grades.py and
check-sketches.py."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _load(name: str, file: str):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / file)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module  # dataclasses look the module up while it loads
    spec.loader.exec_module(module)
    return module


coverage = _load("check_outline_coverage", "check-outline-coverage.py")
grades = _load("check_grades", "check-grades.py")
sketches = _load("check_sketches", "check-sketches.py")


def alias(label: str, name: str, verdict: str = "asStated", severity: str | None = None) -> str:
    sev = f" (severity := {severity})" if severity else ""
    return (
        f'/-- {label}. -/\n@[paper_result "{label}" (verdict := {verdict}){sev}]\n'
        f"alias {name} := target_{name}\n"
    )


OUTLINE = """\
## Paper outline

```yaml
estimand: "tau"
settings:
  design:
    random: "assignment"
    fixed: "outcomes"
    law: "complete randomization"
    results: ["Theorem 1"]
results:
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      Bounded outcomes.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      E[hat tau] = tau.
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Equations (3.1)–(3.2)"
    kind: result
    source: own
    statement: |
      Two identities.
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 2"
    kind: result
    source: own
    statement: |
      A lemma.
    inherits: []
    depends_on: []
    readings: []
```
"""


def paper(tmp_path: Path, lean: str, note: str) -> tuple[Path, Path]:
    folder = tmp_path / "Papers" / "Demo"
    folder.mkdir(parents=True)
    (folder / "Paper.lean").write_text(lean, encoding="utf-8")
    note_path = tmp_path / "demo-proof-check.md"
    note_path.write_text(note, encoding="utf-8")
    return note_path, folder


FULL_LEAN = (
    alias("Theorem 1", "thm_1")
    + alias("Theorem 1", "thm_1_sharp")
    + alias("(3.1)-(3.2)", "eq_3_1")
    + alias("Lemma 2", "lemma_2", "corrected", "minor")
    + alias("Lemma 2", "lemma_2_counterexample", "corrected", "minor")
)


# Coverage


def test_coverage_passes(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, OUTLINE)
    assert coverage.check_note(note, folder, require=False) == []


def test_untagged_result_fails(tmp_path):
    lean = alias("Theorem 1", "thm_1") + alias("Lemma 2", "lemma_2")
    note, folder = paper(tmp_path, lean, OUTLINE)
    errors = coverage.check_note(note, folder, require=False)
    assert len(errors) == 1 and "'Equations (3.1)–(3.2)' is not tagged" in errors[0]


def not_formalized(label: str, severity: str | None = None) -> str:
    sev = f" (severity := {severity})" if severity else ""
    return f'/-- Not formalized. -/\npaper_not_formalized "{label}"{sev}\n'


def test_paper_not_formalized_tags_a_result(tmp_path):
    lean = alias("Theorem 1", "thm_1") + alias("Lemma 2", "lemma_2")
    lean += not_formalized("Equations (3.1)–(3.2)", "remark")
    note, folder = paper(tmp_path, lean, OUTLINE)
    assert coverage.check_note(note, folder, require=False) == []


@pytest.mark.parametrize(
    "options",
    [
        " (scope := numerical)",
        " (severity := minor) (scope := numerical)",
        " (severity := minor)\n  (scope := numerical)",
    ],
)
def test_scope_after_severity_is_parsed(tmp_path, options):
    path = tmp_path / "Paper.lean"
    path.write_text(f'/-- Numbers. -/\npaper_not_formalized "Table 1"{options}\n')
    (tag,) = sys.modules["notelib"].tags(tmp_path)
    assert (tag.label, tag.verdict) == ("Table 1", "notFormalized")
    assert tag.severity == ("minor" if "severity" in options else None)


def test_scope_on_a_result_is_parsed(tmp_path):
    path = tmp_path / "Paper.lean"
    path.write_text(
        '/-- A definition. -/\n@[paper_result "Definition 1" (verdict := asStated)\n'
        "  (scope := definition)]\nalias def_1 := foo\n"
    )
    (tag,) = sys.modules["notelib"].tags(tmp_path)
    assert (tag.name, tag.verdict, tag.severity) == ("def_1", "asStated", None)


def test_paper_not_formalized_label_need_not_be_in_outline(tmp_path):
    lean = FULL_LEAN + not_formalized("Table 9")
    note, folder = paper(tmp_path, lean, OUTLINE)
    assert coverage.check_note(note, folder, require=False) == []


def test_prose_mention_does_not_tag(tmp_path):
    lean = alias("Theorem 1", "thm_1") + alias("Lemma 2", "lemma_2")
    text = OUTLINE + "\n## What is not formalized, and why\n\n- (3.1)–(3.2): needs X.\n"
    note, folder = paper(tmp_path, lean, text)
    assert len(coverage.check_note(note, folder, require=False)) == 1


def test_alias_label_not_in_outline_fails(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN + alias("Theorem 9", "thm_9"), OUTLINE)
    errors = coverage.check_note(note, folder, require=False)
    assert len(errors) == 1 and "alias thm_9 has label 'Theorem 9'" in errors[0]


def test_label_typo_fails(tmp_path):
    lean = FULL_LEAN.replace('"Lemma 2"', '"Lemma  2."', 1)
    note, folder = paper(tmp_path, lean, OUTLINE)
    assert any("not an outline label" in e for e in coverage.check_note(note, folder, False))


def test_verdicts_must_agree_within_label(tmp_path):
    lean = FULL_LEAN + alias("Theorem 1", "thm_1_other", "conditional")
    note, folder = paper(tmp_path, lean, OUTLINE)
    errors = coverage.check_note(note, folder, require=False)
    assert len(errors) == 1 and "tags disagree on verdict or severity" in errors[0]


def test_definitions_and_assumptions_need_no_alias(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, OUTLINE)
    assert not any("Assumption 1" in e for e in coverage.check_note(note, folder, False))


def test_note_without_outline(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, "# Old note\n")
    assert coverage.check_note(note, folder, require=False) == []
    assert coverage.check_note(note, folder, require=True) == [
        "missing '## Paper outline' yaml block"
    ]


@pytest.mark.parametrize(
    ("a", "b"),
    [
        ("Equations (3.1)–(3.10)", "(3.1)-(3.10)"),
        ("Eq. (2.1)", "(2.1)"),
        ("Eqs. (4.2) — (4.3)", "(4.2)-(4.3)"),
    ],
)
def test_label_key_normalizes(a, b):
    assert coverage.notelib.label_key(a) == coverage.notelib.label_key(b)


def test_label_key_keeps_other_differences():
    key = coverage.notelib.label_key
    assert key("Lemma 2") != key("Lemma 2.1")
    assert key("Theorem 1") != key("Theorem 1'")


def test_unindexed_note_is_skipped_unless_required(tmp_path):
    note, _ = paper(tmp_path, FULL_LEAN, OUTLINE)
    assert coverage.check_note(note, None, require=False) == []
    assert "not in docs/papers.json" in coverage.check_note(note, None, require=True)[0]
    graded = tmp_path / "graded-proof-check.md"
    graded.write_text(grades_note(GOOD_GRADES), encoding="utf-8")
    assert grades.check_note(graded, None, require=False) == []
    assert "not in docs/papers.json" in grades.check_note(graded, None, require=True)[0]


def test_lee_note_is_covered():
    """The Lee, Sun, Sun & Taylor note, resolved through docs/papers.json, passes."""
    note = ROOT / "docs" / "notes" / "lee-sun-sun-taylor-proof-check.md"
    assert coverage.check_note(note, None, require=True) == []


def test_lean_file_maps_to_its_note():
    lean = ROOT / "ExperimentLib" / "Papers" / "LeeSunSunTaylor" / "Paper.lean"
    notes = coverage.notelib.notes_for_lean([lean])
    assert [n.name for n in notes] == ["lee-sun-sun-taylor-proof-check.md"]


# Grades


def grades_note(entries: list[tuple[str, str, str]]) -> str:
    body = "".join(
        f'- alias: {name}\n  label: "{label}"\n  grade: {grade}\n'
        f"  back_translation: |\n    Some statement about {name}.\n"
        for name, label, grade in entries
    )
    return f"## Statement grades\n\n```yaml\n{body}```\n"


GOOD_GRADES = [
    ("thm_1", "Theorem 1", "matched"),
    ("thm_1_sharp", "Theorem 1", "regularity"),
    ("eq_3_1", "Equations (3.1)–(3.2)", "matched"),
    ("lemma_2", "Lemma 2", "repair"),
    ("lemma_2_counterexample", "Lemma 2", "counterexample"),
]


def check_grades(tmp_path, lean: str, entries) -> list[str]:
    note, folder = paper(tmp_path, lean, grades_note(entries))
    return grades.check_note(note, folder, require=False)


def test_grades_pass(tmp_path):
    assert check_grades(tmp_path, FULL_LEAN, GOOD_GRADES) == []


def test_missing_grade(tmp_path):
    errors = check_grades(tmp_path, FULL_LEAN, GOOD_GRADES[1:])
    assert len(errors) == 1 and "alias thm_1 has no grade" in errors[0]


def test_unknown_alias_and_label_mismatch(tmp_path):
    entries = [*GOOD_GRADES[:-1], ("lemma_2_counterexample", "Lemma 3", "counterexample"),
               ("ghost", "Theorem 1", "matched")]
    errors = check_grades(tmp_path, FULL_LEAN, entries)
    assert any("no paper_result alias named 'ghost'" in e for e in errors)
    assert any("label 'Lemma 3' differs" in e for e in errors)


@pytest.mark.parametrize("grade", ["drift", "assumed crux"])
def test_blocking_grades(tmp_path, grade):
    entries = [("thm_1", "Theorem 1", grade), *GOOD_GRADES[1:]]
    errors = check_grades(tmp_path, FULL_LEAN, entries)
    assert errors == [f"grades[thm_1]: graded {grade!r}, which blocks the commit"]


def test_unknown_grade(tmp_path):
    entries = [("thm_1", "Theorem 1", "close enough"), *GOOD_GRADES[1:]]
    assert any("is not one of" in e for e in check_grades(tmp_path, FULL_LEAN, entries))


def test_placeholder_left(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, grades_note(GOOD_GRADES).replace(
        "Some statement about thm_1.", "<back-translation>"))
    assert any("placeholder" in e for e in grades.check_note(note, folder, False))


@pytest.mark.parametrize(
    ("verdict", "label_grades", "ok"),
    [
        ("asStated", ["matched", "regularity"], True),
        ("asStated", ["matched", "side result"], True),
        ("asStated", ["matched", "weaker"], False),
        ("asStated", ["extra hypothesis"], False),
        ("asStated", ["counterexample"], False),
        ("asStated", ["side result"], False),
        ("specialization", ["matched"], True),
        ("conditional", ["extra hypothesis", "matched"], True),
        ("conditional", ["cited hypothesis"], True),
        ("conditional", ["matched"], False),
        ("conditional", ["extra hypothesis", "weaker"], False),
        ("partialProof", ["weaker", "extra hypothesis"], True),
        ("partialProof", ["matched"], False),
        ("corrected", ["counterexample", "repair"], True),
        ("corrected", ["repair", "side result"], True),
        ("corrected", ["counterexample"], False),
        ("falseCounterexample", ["counterexample", "side result"], True),
        ("falseCounterexample", ["counterexample", "repair"], False),
        ("falseCounterexample", ["counterexample", "matched"], False),
        ("notFormalized", ["substitute"], True),
        ("notFormalized", ["matched"], False),
    ],
)
def test_verdict_rules(tmp_path, verdict, label_grades, ok):
    lean = "".join(alias("Theorem 1", f"a{i}", verdict) for i in range(len(label_grades)))
    entries = [(f"a{i}", "Theorem 1", g) for i, g in enumerate(label_grades)]
    errors = check_grades(tmp_path, lean, entries)
    assert (errors == []) == ok, errors


def test_not_formalized_tags_need_no_grade(tmp_path):
    lean = FULL_LEAN + not_formalized("Table 9", "minor")
    assert check_grades(tmp_path, lean, GOOD_GRADES) == []


def test_note_without_grades(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, OUTLINE)
    assert grades.check_note(note, folder, require=False) == []
    assert grades.check_note(note, folder, require=True) == [
        "missing '## Statement grades' section"
    ]


def test_grades_yaml_must_parse(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, "## Statement grades\n\n```yaml\n- a: [\n```\n")
    assert grades.check_note(note, folder, False)[0].startswith("grades YAML does not parse")


# Proof sketches


def sketches_note(labels: list[str]) -> str:
    body = "".join(f'- label: "{label}"\n  sketch: |\n    How {label} is proved.\n' for label in labels)
    return f"## Proof sketches\n\n```yaml\n{body}```\n"


def test_sketches_pass(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, sketches_note(["Theorem 1", "(3.1)-(3.2)", "Lemma 2"]))
    assert sketches.check_note(note, folder, require=True) == []


def test_sketch_label_normalized(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, sketches_note(["Theorem 1", "Equations (3.1)–(3.2)", "Lemma 2"]))
    assert sketches.check_note(note, folder, require=True) == []


def test_missing_sketch_fails_only_when_required(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, sketches_note(["Theorem 1"]))
    assert sketches.check_note(note, folder, require=False) == []
    errs = sketches.check_note(note, folder, require=True)
    assert sorted(errs) == ["label '(3.1)-(3.2)' has no proof sketch", "label 'Lemma 2' has no proof sketch"]


def test_not_formalized_label_needs_no_sketch_but_may_have_one(tmp_path):
    lean = alias("Theorem 1", "thm_1") + not_formalized("Remark 3")
    note, folder = paper(tmp_path, lean, sketches_note(["Theorem 1"]))
    assert sketches.check_note(note, folder, require=True) == []
    note.write_text(sketches_note(["Theorem 1", "Remark 3"]), encoding="utf-8")
    assert sketches.check_note(note, folder, require=True) == []


def test_unknown_and_duplicate_sketch_labels_fail(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, sketches_note(["Theorem 9", "Lemma 2", "Lemma 2"]))
    errs = sketches.check_note(note, folder, require=False)
    assert any("Theorem 9" in e and "not a tagged label" in e for e in errs)
    assert any("sketched more than once" in e for e in errs)


def test_sketch_placeholder_and_empty_fail(tmp_path):
    body = '## Proof sketches\n\n```yaml\n- label: "<a tagged label>"\n  sketch: |\n    <how it is proved>\n- label: "Lemma 2"\n  sketch: ""\n```\n'
    note, folder = paper(tmp_path, FULL_LEAN, body)
    errs = sketches.check_note(note, folder, require=False)
    assert any("placeholder" in e for e in errs)
    assert any("missing or empty sketch" in e for e in errs)


def test_sketch_math_comparisons_are_not_placeholders(tmp_path):
    body = (
        '## Proof sketches\n\n```yaml\n- label: "Lemma 2"\n  sketch: |\n'
        "    For 0 < p < 1 the bound holds, and when n > 2 the sum is positive.\n```\n"
    )
    note, folder = paper(tmp_path, FULL_LEAN, body)
    assert sketches.check_note(note, folder, require=False) == []


def test_note_without_sketches(tmp_path):
    note, folder = paper(tmp_path, FULL_LEAN, OUTLINE)
    assert sketches.check_note(note, folder, require=False) == []
    assert sketches.check_note(note, folder, require=True) == ["missing '## Proof sketches' section"]
