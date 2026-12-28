module

/-! # Results index: verdicts, severities, scopes and paper metadata

The closed vocabularies of the results index (`docs/index.json`), and the metadata record each
paper's `Paper.lean` fills in. The attributes that use them are in
`ExperimentLib.Meta.ResultsIndex`; `docs/notes/results-index.md` documents the JSON. -/

@[expose] public section

namespace ExperimentLib.ResultsIndex

/-- What the formalization establishes about one numbered result of a paper. -/
inductive Verdict where
  /-- Proved as printed (possibly with a sharper or more general statement alongside). -/
  | asStated
  /-- The printed statement is false; a counterexample or failure is shown and a repair is
  proved. -/
  | corrected
  /-- The printed statement is false; a counterexample is proved and no repair is offered. -/
  | falseCounterexample
  /-- Proved under an extra or stronger hypothesis than the paper states. -/
  | conditional
  /-- Only part of the result is proved. -/
  | partialProof
  /-- Covered by an existing theorem (here or in a library) that specializes to it. -/
  | specialization
  /-- No Lean proof; the tagged declaration, if any, names a substitute. -/
  | notFormalized
  deriving DecidableEq, Repr

/-- Severity of the finding attached to a result: how much an error, or a gap, matters to a
reader of the paper. `none` means there is no finding. -/
inductive Severity where
  /-- A main claim is false, or an error changes what a reader would conclude or compute. -/
  | major
  /-- A secondary claim, a rate or a proof step is wrong; the main conclusion survives. -/
  | moderate
  /-- A local slip (a sign, a transposed exponent, a missing hypothesis in a remark) that is
  easy to repair. -/
  | minor
  /-- A typo or notational slip with no mathematical consequence. -/
  | nit
  /-- Not an error: a sharpening, a different route or a caveat worth recording. -/
  | remark
  /-- No finding. -/
  | none
  deriving DecidableEq, Repr

/-- What kind of item a label names, which decides whether it counts toward the share of results
formalized. Only `claim` counts. A claim that is hard, or that needs tools Lean lacks, is still a
`claim`: the other scopes are for items with nothing to prove, not for difficult proofs. -/
inductive Scope where
  /-- A precise mathematical claim of the paper. Counted. -/
  | claim
  /-- A definition, assumption, model, estimator, or algorithm with no claim of its own. -/
  | definition
  /-- A result the paper quotes from elsewhere without proving it. -/
  | cited
  /-- A table of numbers or a computed value. A table of formulas or claims is a `claim`. -/
  | numerical
  /-- No mathematical claim: a simulation, case study, discussion, or pointer. -/
  | noClaim
  /-- An assertion too imprecise to state as a theorem: a heuristic, or an approximation with no
  error bound or limit. -/
  | imprecise
  deriving DecidableEq, Repr

/-- Whether a paper can go to Google DeepMind's formal-papers (see
`docs/notes/paperlib-contributions.md`). -/
inductive FormalPapers where
  /-- Permissive license; not yet in formal-papers. -/
  | eligible
  /-- Already in formal-papers. -/
  | included
  /-- The license excludes it (non-commercial, no-derivatives, share-alike or arXiv default). -/
  | ineligible
  /-- Not yet checked. -/
  | unknown
  deriving DecidableEq, Repr

/-- How the paper's text was read for the proof check (the note's "Read from:" line).
Extracted PDF text and OCR drop bars, hats, signs and indices, so findings from them must be
confirmed against page images (`docs/proof-check-guide.md`). -/
inductive PaperSource where
  /-- The LaTeX source (arXiv). -/
  | latex
  /-- Text extracted from a PDF's text layer. -/
  | pdfText
  /-- OCR of a scanned PDF. -/
  | ocr
  /-- Not recorded; the paper predates the "Read from:" rule (JRN-714). -/
  | unrecorded
  deriving DecidableEq, Repr

/-- Whether the paper's findings went through the step-9 re-derivation review (an independent
reviewer re-derives every finding from the paper). -/
inductive ReviewStatus where
  /-- The re-derivation review ran, and its fixes are applied. -/
  | rederivation
  /-- Not recorded; the paper may have had an older review, but no record of a re-derivation
  review exists (JRN-714). -/
  | unrecorded
  deriving DecidableEq, Repr

/-- Bibliographic and bookkeeping metadata of one formalized paper. Each paper's `Paper.lean`
declares one `@[paper_metadata] def metadata : PaperMeta`. -/
structure PaperMeta where
  /-- Title as printed. -/
  title : String
  /-- Authors in printed order. -/
  authors : List String
  /-- arXiv identifier without version, e.g. `"2103.06392"`. -/
  arxiv : String
  /-- The arXiv version the result labels refer to. -/
  arxivVersion : Nat
  /-- Journal or conference of the published version, if any. -/
  venue : Option String := none
  /-- DOI of the published version, if any. -/
  doi : Option String := none
  /-- License of the arXiv version, e.g. `"CC BY 4.0"`. -/
  license : String
  /-- Eligibility for formal-papers. -/
  formalPapers : FormalPapers
  /-- Linear issues, e.g. `["JRN-630"]`. -/
  linear : List String
  /-- Path of the proof-check note, relative to the project root. -/
  note : String
  /-- Source folders of the formalization, relative to the project root. -/
  folders : List String
  /-- How the paper was read; `unrecorded` until the note has a "Read from:" line. -/
  source : PaperSource := .unrecorded
  /-- Whether the re-derivation review ran; `unrecorded` until it has. -/
  review : ReviewStatus := .unrecorded
  deriving Repr

end ExperimentLib.ResultsIndex
