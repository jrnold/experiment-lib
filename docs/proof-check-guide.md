# Proof-check guide: refereeing a paper and checking statements

Two checks that bracket the Lean work: refereeing the paper before formalizing (AGENTS.md step 2,
the proof-check note) and checking that each Lean statement says what the paper says (step 9,
the review). Compiling proves a statement, not that it is the paper's. Both checks are adapted
from PaperFormalizer's referee (stage V1.5) and faithfulness reviewer (stages F4 and F5), by
Jiyuan Tan and coauthors (arXiv:2610.31810, `github.com/Jiyuan-Tan/PaperFormalizer`; MIT with
a responsible-use condition). We use their rules, not their code.

## 1. Refereeing the paper (step 2)

Judge three things for every numbered result, and nothing else (not novelty, importance, or
style):

- **Faithfulness of your reading.** Which earlier assumptions the result inherits ("under
  Assumptions 1 to 3", section-level standing assumptions), what each cross-reference points to,
  and which symbol means what. A hypothesis the paper imposes that your reading drops changes
  the claim.
- **Ambiguity.** Does the statement admit more than one formal reading? If the paper settles it
  (its proof uses one reading, its notation section fixes it, or the other reading makes a nearby
  claim false), record the reading in the note and formalize it. If the paper doesn't settle it
  and the choice changes whether the result is true or how strong it is, that is a finding.
- **Correctness.** Is the result true under that reading, and does the proof prove it?

### Conventions to settle for each result

A formalization can't rely on the field's unstated conventions. For each result, write down the
ones it depends on:

- **What is random and what is fixed:** fixed potential outcomes with randomization of the
  assignment only (design-based), an i.i.d. superpopulation, or conditional on covariates.
- **The estimand:** the sample average treatment effect or the population one; which units and
  which exposure.
- **Conditioning:** what a probability or expectation conditions on (the realized covariates, a
  first-stage sample, a stopping time).
- **Modality and convergence:** surely, almost surely, in probability, or in distribution, and the
  mode of each limit.
- **Asymptotic regime:** which indices grow (units, clusters, cluster size, periods), jointly or
  in sequence, at what relative rates, and along what sequence of finite populations.
- **Regularity taken as given:** moment and boundedness conditions on potential outcomes,
  propensities bounded away from 0 and 1, existence of densities.
- **Variance conventions:** divisor `n` or `n - 1`, population or sample variance, and whether a
  "variance" is of the estimator or of an outcome.
- **Boundaries and quantifiers:** strict or weak inequalities, open or closed ends, which symbols
  in a display are fixed and which are quantified, and symbols reused with a new meaning.
- **Qualitative claims** ("is identified", "is unbiased", "places no restriction"): restate each
  as one formal statement, saying what is quantified over which class and compared with what.

### Reproduce, don't check

Checking each displayed line catches lines that are wrong but not terms that are missing, and a
missing term (behind "a standard argument gives" or "after some algebra") is the dangerous kind.
So for each result:

1. Identify the few load-bearing steps its conclusion rests on.
2. Derive each yourself from the definitions and assumptions, without reading the paper's
   derivation of that step. Write your own list of terms.
3. Compare your list with the paper's. Report every term you have that the paper lacks and every
   term the paper has that you can't reproduce. The Python mirror test is the place to confirm a
   discrepancy with exact arithmetic.
4. Only then read the printed proof step by step, and report a step only if it is wrong as
   printed.

### Reading from a PDF

Prefer the LaTeX source. Text extracted from a PDF, or OCR of a scan, loses exactly what
findings hinge on: absolute-value and norm bars, hats and bars over symbols, primes and
transposes, minus signs, subscripts and superscripts, fraction structure, summation limits,
strict versus weak inequalities, and sometimes whole displays. One finding has already been
withdrawn for this reason: an earlier formalization of Bright, Delarue, and Lobel read Theorem 2
from extracted text that lost the bars in `|Δ̂_RCT| ≥ |Δ|`, and reported the false reading as an
error (`docs/notes/bright-delarue-lobel-proof-check.md`).

So, when the paper was read from extracted text:

- Record it in the note's "Read from:" line.
- Transcribe the outline's verbatim statements from page images (the Read tool shows a PDF
  page), not from the extracted text.
- Before reporting any finding that depends on how a symbol, sign, or index is printed, check
  it against the page image and name the page in the finding. Until then it is suspected.

**Cited results.** Don't re-derive a result the paper cites, but check it against the cited
source itself, never against the paper's quotation of it: quantifiers, hypotheses, model class,
constants, and conclusion. Then check that the paper establishes the cited result's hypotheses
where it uses it. A bespoke bound with a citation that doesn't yield it is the paper's error.

### Grading what you find

Map what you find onto the verdict and severity tables in `README.md`:

- **A slip in what a result asserts** (its displayed conclusion, bound, variance formula,
  constant) makes the printed result false even when the proof shows what was meant: the verdict
  is `corrected` or `falseCounterexample`, with the severity the error's effect deserves. Readers
  use statements, not proofs.
- **A slip in a hypothesis or definition** whose meaning the paper's own derivation makes plain
  is a reading to record, not an error: formalize the intended meaning and record the slip as
  `nit` or `minor`.
- **A slip in a proof** that the next lines correct, leaving the result true (a wrong index,
  sign, or equation reference), is a typo: `asStated`, severity `nit`.
- **A failure only in a degenerate case** every reader excludes (zero variance, an empty
  treatment arm, a cluster of size one, equality at the boundary of a strict inequality): add the
  exclusion as a hypothesis, list it in the assumption ledger, and grade it `remark`, not an
  error. A failure on a genuine instance of the paper's setting is an error.
- **Confidence.** Call something an error only if you would derive the same thing again tomorrow
  and can exhibit it (a counterexample, an exact computation). A finding you would phrase with
  "seems" or "may not" goes in the note as suspected, not verified.

## 2. Checking the Lean statements (step 9)

The bar is logical equivalence: Lean implies the paper, and the paper implies Lean. A Lean
statement that type-checks can still be about a different object, through a hypothesis, a
quantifier, or a definition it unfolds to.

### Back-translation

For every tagged result, a reviewer with fresh context (not the agent that wrote the Lean):

1. Reads only the Lean: the statement, with every definition it uses unfolded down to Mathlib or
   upstream primitives (`lean_hover_info` and `lean_declaration_file` help). It doesn't open the
   paper or the proof-check note.
2. Writes each statement in plain mathematics, in the paper's style: hypotheses, quantifiers,
   conclusion, and what each defined object is.
3. Then compares the back-translation with the note's "Paper outline" block (the verbatim
   statement, its setting, the assumptions it inherits, and the readings taken), in both
   directions, and grades each result as below.

Check notation by elaborating it, not by guessing: before claiming a symbol means the wrong
thing, check its type and instance. A claimed counterexample counts only if it type-checks
against the statement.

### Grades

| Grade | Meaning | Verdict it supports |
|---|---|---|
| matched | Equivalent to the paper, or proves more (weaker hypotheses or a sharper conclusion) | `asStated` |
| regularity | Adds only a side condition the paper's setting entails or its expressions presuppose (measurability, integrability, finiteness, a nonzero denominator) | `asStated`, listed in the ledger |
| extra hypothesis | Adds a hypothesis the paper's setting doesn't entail | `conditional`, said in the finding |
| cited hypothesis | Takes a result the paper cites as a hypothesis, no stronger than the source, with a witness | `conditional` |
| weaker | Proves a strictly weaker consequence of the paper's claim, or replaces a paper assumption by some of its consequences | `partialProof` |
| assumed crux | Takes as a hypothesis a step the paper proves itself | not acceptable: prove the step, or set the verdict to `partialProof`, regrade the alias weaker, and say which step is assumed |
| drift | Any other mismatch: a different quantifier, bound, model class, or defined object | fix the statement before commit |
| counterexample | Proves that the printed statement fails | `corrected` or `falseCounterexample` |
| repair | A corrected statement that the finding describes; graded against the finding, not the printed text | `corrected` (needs one) |
| substitute | The alias of a result that is not formalized names a related result | `notFormalized` |
| side result | A fact tagged beside the result (a proof step, a related example, or a check that a hypothesis is needed), not a version of the claim, or a special case of the claim that another alias of the label proves in full | any verdict, but every label except `notFormalized` needs one alias graded otherwise |

Record the grades in the note's "Statement grades" block, one entry per alias: its name, its
label, the grade, and the back-translation. `scripts/check-grades.py` fails when an alias has no
grade, when any grade is `drift` or `assumed crux`, and when a label's grades don't support its
verdict: `asStated` and `specialization` allow only matched and regularity; `conditional` needs
an extra or cited hypothesis; `partialProof` needs weaker; `corrected` needs a repair;
`falseCounterexample` needs a counterexample and allows no proved version of the claim. Side
results are ignored in this comparison.

Writing a gap down doesn't close it: a hypothesis listed in the ledger is evidence of a
difference, not a defence against one. Grade only the two implications.

Definitions get the same check: a Lean definition matches only when the objects it describes are
exactly the paper's. A definition that bundles extra properties used in proofs matches only if
the paper's definition implies them.

### Proof steps worth reporting

When the Lean proof shows that a printed proof step is wrong or incomplete, add it to the note:
the printed step, what the Lean proof uses instead, and whether the printed text is a different
valid route, an omission that words would fix, or an error. Don't report differences of
notation, order, or Lean-only bookkeeping.

## 3. Proof sketches (step 9)

The re-derivation reviewer writes, in the note's "Proof sketches" block, one sketch for every
label that has a Lean proof, so that a reader of the results page can follow the proof without
opening the Lean. A note written before this block existed gets it when its paper is reviewed.

A sketch is two to six sentences of plain mathematics:

- the route of the Lean proof: the decomposition, the key identity or bound, and the induction
  or limit argument, in the order the proof uses them;
- the library and upstream results it rests on, by their Lean names (`varHat_unbiased`,
  `Var_cv`), so the reader can find them on the page's dependency graph;
- where the Lean route differs from the paper's, and why;
- for a `corrected` or `falseCounterexample` label: the counterexample, the step of the printed
  argument that fails, and how the repair avoids it.

Write the sketch from the Lean proof, read after re-deriving the result. A sketch that describes
the paper's proof when the Lean proof goes another way is wrong. `scripts/check-sketches.py
--require` fails when a formalized label has no sketch, when a sketch names a label that is not
tagged, and when a label is sketched twice.
