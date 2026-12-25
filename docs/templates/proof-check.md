# Proof check: <Authors>, "<Title>" (<arXiv:XXXX.XXXXXvN or DOI>)

<!--
Template for docs/notes/<slug>-proof-check.md. Copy it, fill it in, and delete these comments.
How to referee and grade is in docs/proof-check-guide.md; how to prove is in
docs/proving-guide.md. Plain prose, findings first, no em dashes, serial comma.
-->

Source: <version read, where the LaTeX or PDF is (~/data/experiment-lib/papers/...)>, licence
<licence>.

Read from: <LaTeX source | PDF text extraction | OCR of a scan>
<!--
Keep the "Read from:" line; scripts/check-note-outline.py requires it in new notes. Use one of
the three values; with PDF text extraction or OCR, say which page images findings were checked
against (docs/proof-check-guide.md, "Reading from a PDF").
-->

## Summary

<!--
Findings first: one paragraph on what holds, then a numbered list of what is wrong, most severe
first, each with its severity, the smallest witness, and what a reader would get wrong. Say
which findings are verified (by hand, in Lean, or in the mirror test) and which are suspected.
-->

## Paper outline

<!--
Written before any Lean, and frozen once the statements are drafted (docs/proof-check-guide.md,
section 1). The back-translation review in step 9 compares the Lean against this block, so it
holds what the paper says, not what the Lean does. Keep it to the results in scope.

- settings: one entry per probability setting the paper works in. Say what is random, what is
  fixed, and the law, and list the results that live in it.
- results: one entry per numbered result, definition, or assumption the Lean has to match.
  statement: the paper's words, verbatim (TeX is fine), transcribed from the LaTeX source or a
  page image, never from extracted text. kind: definition, assumption, or
  result. source: own (the paper proves it) or cited (give the citation; check it against the
  source itself). inherits: standing or section-level assumptions the result relies on without
  restating them. depends_on: the other entries its statement or proof uses. readings: each
  choice the text leaves open, the reading taken, and the evidence for it (the proof uses it,
  the notation section fixes it, or the other reading makes a nearby claim false); a choice the
  paper doesn't settle and that changes the result is a finding, not a reading.
- symbols: only symbols that are ambiguous, reused with a new meaning, or easy to misread
  (a variance divisor, a normalization), with the meaning taken.

Quote free text, and write statements as `|` block scalars: TeX is full of colons. The block
must stay valid YAML, so a script can read it.
-->

```yaml
estimand: "<the target, in the paper's notation>"
settings:
  <setting-id>:
    random: "<what is random, e.g. the assignment vector only>"
    fixed: "<what is fixed, e.g. potential outcomes and covariates>"
    law: "<the design or distribution, e.g. complete randomization, n1 of n treated>"
    results: ["<label>"]
results:
  - label: "<Theorem 1, as the paper numbers it>"
    kind: "<definition | assumption | result>"
    source: "<own, or cited: key and theorem number>"
    statement: |
      <verbatim, TeX allowed; a block scalar, so colons and quotes need no escaping>
    inherits: ["<Assumption 2>"]
    depends_on: ["<label>"]
    readings:
      - choice: "<what the text leaves open>"
        reading: "<the reading taken, as one condition in the paper's notation>"
        evidence: "<why the paper determines it>"
symbols:
  - name: "<symbol>"
    meaning: "<what it denotes here, and where it is defined>"
```

## Findings

<!--
One subsection per finding, most severe first: the printed claim, what is true, the witness or
derivation, the severity and its reason (README.md, "Severities"), and where it is checked
(Lean declaration, mirror test). Grade slips by where they sit (docs/proof-check-guide.md).
-->

## Assumption ledger

<!--
Every hypothesis the Lean carries that the paper doesn't state. One row each.
Status: stated elsewhere in the paper, implied by the setting, regularity the paper's
expressions presuppose, cited result taken as a hypothesis (with its witness), or omitted by the
paper (a finding).
-->

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|

## What is formalized

<!-- Each result with its Lean declaration, verdict, and severity. -->

## What is not formalized, and why

<!--
Each outline result that is not formalized gets `paper_not_formalized "<label>"` in Paper.lean
(with a `(scope := …)` if it is not a claim),
with the reason as its docstring (scripts/check-outline-coverage.py fails on an untagged
result). Summarize those reasons here.
-->

## Upstream search

<!--
For each general ingredient: present (declaration and file), partial (nearest declaration and
what it lacks), or absent (search terms and the find-upstream.py log). A claim without this is
"not searched", never "not available" (AGENTS.md, "Search before you prove").
-->

## Statement grades

<!--
Written by the step-9 back-translation reviewer, who reads only the Lean (docs/proof-check-guide.md,
section 2). One entry per paper_result alias; the grades and what each verdict needs are in the
guide's "Grades" table. scripts/check-grades.py checks this block against the aliases and their
verdicts. Keep it valid YAML: quote one-line values, and use | for the back-translation.
-->

```yaml
- alias: "<alias name, as in Paper.lean>"
  label: "<its paper_result label>"
  grade: "<a grade from the Grades table in docs/proof-check-guide.md>"
  back_translation: |
    <the Lean statement in plain mathematics, every definition unfolded>
```

## Proof sketches

<!--
Written by the step-9 re-derivation reviewer (docs/proof-check-guide.md, section 3), one entry per
label with a Lean proof; a label that is not formalized may have one too. The results page shows
each sketch beside its label. scripts/check-sketches.py checks this block against the tagged
labels. Keep it valid YAML: quote the label, and use | for the sketch.
-->

```yaml
- label: "<a paper_result label>"
  sketch: |
    <how the Lean proof goes, in two to six sentences; for a false result, the counterexample and
    where the printed argument fails>
```

## Verification

<!--
What was run: the Lean build and axiom check, the mirror test and what it checks, and the
review (who reviewed, and the back-translation grades).
-->

## Upstream results used
