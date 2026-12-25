# Results index: `docs/papers.json` and the full index

`lake exe results_index` writes two files from the built library (JRN-648). This note is the
schema, field by field, for whoever builds a UI from them. How to tag a paper and regenerate the
files is in the README ("Results index").

- **`docs/papers.json`** is committed. It holds the papers, their results and verdicts. It contains
  nothing that changes between runs or commits (no date, no commit hash), so identical inputs give
  identical bytes and the file changes only when a `Paper.lean`, a tagged declaration or a
  docstring changes.
- **`.lake/build/results_index.json`** is not committed (about 4.7 MB). It holds the same papers,
  the generating commit and time, and every `ExperimentLib.*` and vendored `Causalean.*`
  declaration with its module docs, for declaration search. Causalean files are listed under
  `vendor/Causalean/`. The stage 3 page reads it at build time.

## Where the data comes from

- **Declarations** come from the elaborated environment, through the extractor core vendored from
  CausalSmith (`tools/index/LibraryIndexCore.lean`). Every built module under `ExperimentLib/`
  is imported. Two modules that declare the same name can't be imported together (as of
  2026-12-10, `Core/Design/MixtureDesign.lean` and `Papers/WeinsteinNevo/WeinsteinNevoAsymptotic.lean`
  both declare `ExperimentLib.uniformDesign`), so the exe imports the library as two
  environments and merges them. Each module is indexed once, so a name declared in two modules
  appears once per module: twice, with different `modules[].name`. Look declarations up by module
  and name, not by name alone.
- **Papers** come from the tags in each `Papers/<Paper>/Paper.lean`: `@[paper_metadata]`,
  `@[paper_result]`, `@[paper_witness]` and `paper_not_formalized`
  (`ExperimentLib/Meta/ResultsIndex.lean`). They are checked when the file elaborates, so a
  file that builds has a well-formed paper entry. The exe also checks that each paper's `note` and
  `folders` exist.
- **Axioms** of tagged declarations are always derived afresh, through every dependency (Mathlib,
  Causalean and core included). The exe fails, without writing `docs/papers.json`, if any tagged
  result or witness uses an axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- **Prose** comes from docstrings only. A result's one-line finding is its alias's docstring; a
  not-formalized entry's reason is its doc comment. Docstrings are Markdown with Lean code in
  backticks, and some carry Causalean's link markup (`[text](goal)`, `[text](hyp:x)`).

## Layout

Each file is one JSON object, written with one paper result (and, in the full index, one
declaration) per line so that diffs stay readable; parse it as ordinary JSON. Key order within an
object is not meaningful.

```
docs/papers.json                      .lake/build/results_index.json
{                                     {
  "schemaVersion": 1,                   "schemaVersion": 1,
  "toolchain": "leanprover/lean4:…",    "generated": {...},
  "papers": [ {paper}, ... ]            "papers": [ {paper}, ... ],
}                                       "modules": [ {module}, ... ]
                                      }
```

### `schemaVersion`

Integer, currently `1`. Bumped when a field changes meaning or is removed.

### `toolchain` (papers file)

The Lean toolchain, e.g. `leanprover/lean4:v4.36.0`.

### `generated` (full index only)

| Field | Type | Meaning |
|---|---|---|
| `commit` | string | `git rev-parse HEAD` when the index was generated. |
| `dirty` | bool | Whether tracked files had uncommitted changes at that time. |
| `date` | string | UTC time of generation, ISO 8601. |
| `toolchain` | string | Lean toolchain. |

### `papers[]`

One object per `Paper.lean` with a `paper_metadata`, sorted by `key`.

| Field | Type | Meaning |
|---|---|---|
| `key` | string | Folder name under `ExperimentLib/Papers/`, e.g. `Harshaw`. Stable identifier for the paper. |
| `module` | string | Module of the tags, e.g. `ExperimentLib.Papers.Harshaw.Paper`. |
| `file` | string | Its path from the project root. |
| `metaDecl` | string | The `PaperMeta` declaration. |
| `title` | string | Title as printed. |
| `authors` | string[] | Authors in printed order. |
| `arxiv` | string | arXiv identifier without version. |
| `arxivVersion` | int | The arXiv version that the labels refer to. |
| `venue` | string or null | Published venue, if any. |
| `doi` | string or null | DOI of the published version, if any. |
| `license` | string | License of the arXiv version, e.g. `CC BY 4.0`. |
| `formalPapers` | string | Eligibility for google-deepmind/formal-papers: `eligible`, `included` (already there), `ineligible` (license) or `unknown`. |
| `linear` | string[] | Linear issues, e.g. `["JRN-630"]`. |
| `note` | string | Path of the proof-check note (`docs/notes/*-proof-check.md`), with the full verdicts and findings in prose. |
| `folders` | string[] | Source folders of the formalization. |
| `source` | string | How the paper was read for the proof check: `latex`, `pdfText` (a PDF's text layer), `ocr` (OCR of a scan) or `unrecorded` (no "Read from:" line yet; JRN-714). |
| `review` | string | `rederivation` if the step-9 re-derivation review ran and its fixes are applied, else `unrecorded` (JRN-714). |
| `verdictCounts` | object | Number of distinct labels per verdict, over `results` and `notFormalized` together, e.g. `{"asStated": 17, "corrected": 7}`. A label tagged on several declarations counts once. Verdicts with no labels are absent. |
| `claimCounts` | object | The same, over labels with scope `claim` only: the results that could be formalized. |
| `scopeCounts` | object | Number of distinct labels per scope. |
| `results` | object[] | The `paper_result` tags, in file order (see below). |
| `witnesses` | object[] | The `paper_witness` tags, in file order. |
| `notFormalized` | object[] | The `paper_not_formalized` entries, in file order. |

#### `results[]`

One object per tagged declaration. Several declarations can share a label (for example the
counterexample and the repair of one theorem); they then share `verdict` and `severity`, which the
attribute enforces. Group by `label` to show one row per numbered result.

| Field | Type | Meaning |
|---|---|---|
| `label` | string | The paper's own label: `Theorem 4.2`, `Lemma B.5`, `Remark after Theorem 4`, `§5.1 zero-covariance rule`. |
| `verdict` | string | One of the verdicts below. |
| `severity` | string | One of the severities below; `none` if there is no finding. |
| `scope` | string | One of the scopes below; `claim` unless the tag says otherwise. |
| `decl` | string | The tagged declaration, usually an alias such as `ExperimentLib.Harshaw.Paper.thm_4_3`. |
| `target` | string | The declaration the alias points to (the end of an alias chain); `decl` itself if it is not an alias. It may lie in the vendored Causalean (indexed in `modules` like `ExperimentLib`) or in Mathlib or PaperLib, which have no entry in `modules`. |
| `doc` | string or null | Docstring of `decl`: the one-line finding. |
| `module`, `file`, `line` | string, string, int | Where `decl` is declared. `null` only if `decl` has no entry (see `inIndex`). |
| `axioms` | string[] | Non-standard axioms that `decl` (and so `target`) depends on, through every dependency including Mathlib and Causalean, derived afresh on every run. `propext`, `Classical.choice` and `Quot.sound` are left out, so `[]` means the result is checked against the standard axioms only. The exe refuses to write the file otherwise, so in a written file this is always `[]`. |
| `usesSorry` | bool | `axioms` contains `sorryAx`; always false in a written file. |
| `inIndex` | bool | Whether `decl` has an entry in `modules`. Always true for aliases in `Paper.lean`. |

To show the statement, look up `decl` (or `target`) in the full index's `modules[].decls[]`, in
the module given by `module`.

#### `witnesses[]`

Non-vacuity witnesses: concrete instances showing that a result's hypotheses can hold. Same fields
as `results[]` without `label`, `verdict` and `severity`, plus:

| Field | Type | Meaning |
|---|---|---|
| `labels` | string[] | The result labels the witness instantiates; each matches a `results[].label` of the same paper. |

#### `notFormalized[]`

Results with no Lean declaration.

| Field | Type | Meaning |
|---|---|---|
| `label` | string | The paper's label, or a section (`§8 simulations`). |
| `verdict` | string | Always `notFormalized`. |
| `severity` | string | Usually `none`; set when a finding was checked outside Lean (for example in Python). |
| `scope` | string | One of the scopes below. `claim` means not yet formalized. |
| `reason` | string | Why it is not formalized (the doc comment). |
| `file`, `line` | string, int | Where the entry is written in `Paper.lean`. |

A result can be tagged `notFormalized` in `results[]` too: then its alias names a substitute
(Harshaw's Lemma A.4, replaced by Rinott's Kolmogorov bound).

### `modules[]` (full index only)

Every `ExperimentLib` module, sorted by name.

| Field | Type | Meaning |
|---|---|---|
| `name` | string | Module name. |
| `file` | string | Path from the project root. |
| `doc` | string or null | The module's first `/-! … -/` doc comment. A file whose header is a plain `/- … -/` comment (most `Paper.lean` files) has none, or shows its first section heading. |
| `decls` | object[] | Declarations of the module, by line. |

#### `modules[].decls[]`

Declarations are those the extractor considers authored: auxiliary, private and compiler-generated
names (`.eq_1`, `.induct`, constructors, projections) are left out.

| Field | Type | Meaning |
|---|---|---|
| `name` | string | Full name, e.g. `ExperimentLib.Harshaw.erl_kolmogorov`. |
| `kind` | string | `theorem`, `def`, `instance`, `structure`, `class`, `inductive`, `axiom` or `opaque`. |
| `line` | int | Line of the declaration (of its docstring, if it has one) in the module's `file`. |
| `statement` | string | The pretty-printed type: a theorem's statement, a definition's signature. Unicode, up to 1000 columns wide, may contain newlines. Binder names of non-dependent arguments are not shown. |
| `axioms` | string[] | As in `results[]`, but taken from the cache when `RESULTS_INDEX_CACHE` is set; a proof-only edit outside the library can then leave it stale. Without the cache (the default) it is derived afresh. |
| `doc` | string | Docstring. Absent if there is none. |
| `source` | string | Verbatim source of a non-theorem declaration, from the docstring on, at most 30 lines (longer ones end in `-- …`). Absent for theorems: proofs are left out to keep the file small; link to `file` and `line` instead. |
| `deps` | string[] | Names of the other indexed declarations (this library and Causalean) that its type or value mentions, sorted. Private and auxiliary constants (`_proof_n`, `match_n`, constructors) are looked through to the declarations they use; Mathlib, PaperLib and core are left out. Absent when empty. |

## Verdicts

What the formalization establishes about the printed result.

| Verdict | Meaning |
|---|---|
| `asStated` | Proved as printed, possibly with a sharper statement beside it. Also used for formalized definitions and assumptions. |
| `corrected` | The printed statement is false; a counterexample or failure is shown and a repair is proved. |
| `falseCounterexample` | The printed statement is false; a counterexample is proved, with no repair. |
| `conditional` | Proved under an extra or stronger hypothesis than the paper states. |
| `partialProof` | Only part of the result is proved. |
| `specialization` | Covered by an existing theorem that specializes to it. |
| `notFormalized` | No Lean proof. |

## Scopes

A tag's optional `(scope := …)`, after the severity, says what kind of item the label names. Only
`claim`, the default, counts toward the share of results formalized, on both sides of the fraction.

| Scope | Meaning |
|---|---|
| `claim` | A precise mathematical claim of the paper. **A claim that is hard, false as printed, or needs tools Lean lacks is still a `claim`.** |
| `definition` | A definition, assumption, model, estimator, or algorithm with no claim of its own. |
| `cited` | A result the paper quotes from elsewhere without proving it. |
| `numerical` | A table of numbers or a computed value. A table of formulas or claims is a `claim`. |
| `noClaim` | A simulation, case study, discussion, or pointer. |
| `imprecise` | An assertion too vague to state as a theorem: a heuristic, or an approximation with no error bound or limit. |

If in doubt, use `claim`: leaving an item out makes the coverage look better.

## Severities

Of the finding attached to a result, independent of the verdict: a true theorem whose printed
proof has a false step is `asStated` with severity `moderate`. `corrected` and
`falseCounterexample` always have a severity other than `none`.

| Severity | Meaning |
|---|---|
| `major` | A main claim is false, or the error changes what a reader would conclude or compute. |
| `moderate` | A secondary claim, a rate or a proof step is wrong; the main conclusion survives. |
| `minor` | A local slip easy to repair: a sign, a transposed exponent, a missing hypothesis in a remark. |
| `nit` | A typo or notational slip with no mathematical consequence. |
| `remark` | Not an error: a sharpening, a different route or a caveat worth recording. |
| `none` | No finding. |

## Size and cost

As of 2026-12-10, with two tagged papers: `docs/papers.json` is about 50 KB; the full index has
7,425 declarations in 266 modules and is about 4.7 MB. The extractor's full records (with proof
sources, binder lists and Mathlib references) are about 21 MB; the full index drops proof sources,
binder lists, `refs`/`proofRefs`/`extRefs` and the `result` field. A run takes about 3 minutes,
most of it importing (a first attempt that fails on the name clash, then the two environments).
Peak memory is about 3.3 GB.
