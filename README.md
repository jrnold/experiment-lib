# ExperimentLib

[![lint](https://github.com/jrnold/experiment-lib/actions/workflows/lint.yml/badge.svg)](https://github.com/jrnold/experiment-lib/actions/workflows/lint.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![docs](https://img.shields.io/badge/docs-jrnold.github.io-blue.svg)](https://jrnold.github.io/experiment-lib/)

**Status: active.** Maintained and changing; see [Status](#status-work-in-progress) for what is not yet checked.

A Lean 4 library of machine-checked theorems about experiments: A/B tests, design-based
inference, interference and network experiments, sequential testing and variance reduction. It is
built by formalizing papers. Each paper's numbered results are stated in Lean, proved or refuted,
and tagged with a verdict saying what the formalization established about the printed statement.
Finding errors in papers is a by-product: the general results each paper needs go into a reusable
base of theorems that later papers build on.

The library covers 97 papers and 1,704 of their results that could be formalized. 1,378 of these
(81%) are formalized: 889 are proved as stated, and 345 are shown false as printed (301 of them
with a corrected statement proved). The rest are proved under extra hypotheses, in part, or as
special cases.

Not counted: 502 definitions and assumptions (327 of them formalized), 101 results quoted from other
papers, 52 tables of numbers and computed values, and 102 items with no precise claim to prove. A
claim that is hard to formalize still counts ([scopes](#scopes)).

**Browse the results:** <https://jrnold.github.io/experiment-lib/>. The page lists every paper
with its verdicts, each result's finding and Lean statement, and the general theorems it rests on.
A [library browser](https://jrnold.github.io/experiment-lib/browse.html) covers every declaration.

## Status: work in progress

Read this before relying on anything here.

- **Most of the Lean and the notes were written by AI agents** (Claude) under my direction,
  following the process in [`AGENTS.md`](AGENTS.md).
- **Lean checks the proofs, not the translation.** Every tagged result builds with no `sorry` and
  only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). That guarantees each Lean
  theorem follows from its hypotheses. It does not guarantee that the Lean statement says what the
  paper says, that its definitions match the paper's, or that a hypothesis the paper doesn't state
  has not crept in.
- **Not every formalization has been double-checked yet.** The process ends with two independent
  reviews: a re-derivation of the main findings from the paper, and a back-translation of every
  Lean statement into plain mathematics graded against the paper. So far 97 of the 97 papers have
  the re-derivation review and 97 have the statement-by-statement grades. The results page marks
  the papers without the re-derivation review *Unchecked*.
- **Findings about papers are provisional.** A verdict such as "corrected" or "false as printed"
  has not been checked by the papers' authors or peer-reviewed. Read the paper's proof-check note
  (`docs/notes/<paper>-proof-check.md`), which gives the argument and says which claims were
  verified and which are only suspected, before citing one.

Corrections are welcome, especially from the papers' authors: open an issue.

## What is in the repo

- `ExperimentLib/Papers/<Paper>/`: one folder per paper, with the paper's setting, its results as
  tagged aliases in `Paper.lean`, counterexamples and corrections, and a `README.md` with the
  source, licence and attribution.
- Subject folders laid out like Mathlib's (`Probability/`, `Statistics/DesignBased/`,
  `Statistics/Sequential/`, `Statistics/Regression/`, `Statistics/Testing/`, ...), `Core/`
  (graphs, designs, exposure mappings, outcome models) and `ForMathlib/`: the general results
  that papers share. `Results/` holds new results that are not claims from any paper.
- `docs/notes/*-proof-check.md`: one proof-check note per paper, with the findings, their
  severity, what is and isn't formalized, and the reviews. `docs/papers.json` is the
  machine-readable index of every tagged result.
- `tests/test_exact_*.py`: exact-arithmetic Python mirrors of the main formulas.
- `vendor/Causalean/`: the 47 modules of [Causalean](https://github.com/Jiyuan-Tan/CausalSmith)
  the library uses (Apache-2.0; see its README for the source commit and changes).

## Verdicts and severities

**Verdicts** (what the formalization establishes about the printed result):

| Verdict | Meaning |
|---|---|
| `asStated` | Proved as printed, possibly with a sharper statement beside it. Also used for formalized definitions and assumptions. |
| `corrected` | The printed statement is false; a counterexample or failure is shown and a repair is proved. |
| `falseCounterexample` | The printed statement is false; a counterexample is proved, with no repair. |
| `conditional` | Proved under an extra or stronger hypothesis than the paper states. |
| `partialProof` | Only part of the result is proved. (`partial` is a Lean keyword.) |
| `specialization` | Covered by an existing theorem that specializes to it. |
| `notFormalized` | No Lean proof; a tagged alias, if any, names a substitute. The [scope](#scopes) says whether there is a claim to prove. |

**Severities** (of the finding attached to the result; independent of the verdict, so a true
theorem with a false proof step is `asStated` with a severity):

| Severity | Meaning |
|---|---|
| `major` | A main claim is false, or the error changes what a reader would conclude or compute. |
| `moderate` | A secondary claim, a rate or a proof step is wrong; the main conclusion survives. |
| `minor` | A local slip easy to repair: a sign, a transposed exponent, a missing hypothesis in a remark. |
| `nit` | A typo or notational slip with no mathematical consequence. |
| `remark` | Not an error: a sharpening, a different route or a caveat worth recording. |
| `none` | No finding (the default). |

## Development

The process for adding a paper, the search-before-you-prove rule and the Lean conventions are in
[`AGENTS.md`](AGENTS.md); [`docs/proof-check-guide.md`](docs/proof-check-guide.md) and
[`docs/proving-guide.md`](docs/proving-guide.md) go into detail. The milestone log of the early
work is in [`docs/notes/milestones.md`](docs/notes/milestones.md).

### Build

```sh
export PATH=$HOME/.elan/bin:$PATH
lake build
```

(Lean `v4.37.0`. On a new machine run `lake update` once; it downloads Mathlib's prebuilt cache.
Dependencies: Mathlib, [PaperLib](https://github.com/google-deepmind/formal-papers) and TauCeti at
their `v4.37.0` releases; cslib-frontier, which only `scripts/find-upstream.py` uses;
[Statlib](https://github.com/stat-lib/statlib), [LML](https://github.com/LeanMachineLearning/LML)
and [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore) at commits written for
`v4.37.0-rc1`, since none has a `v4.37.0` release yet (LMLExplore's e-value modules don't build
on `v4.37.0`, so it is for searching, not importing); and the vendored Causalean subset in
`vendor/Causalean/`. TauCeti is required directly because LMLExplore tracks its main branch, which
moves to later Lean versions. Don't fetch PaperLib's full prebuilt cache (about 49,000 modules):
lake builds only the PaperLib modules a file imports.)

- `lake build` builds every module (the lakefile globs), not only those the umbrella
  `ExperimentLib.lean` imports, plus the vendored Causalean library. A new paper folder
  must be added to the globs list.
- PaperLib supplies the local-dependence Wasserstein bound, the standard normal CDF, covariance
  Cauchy–Schwarz and the α-mixing covariance inequality; Mathlib's `fkg` supplies Harris. Rinott's
  bound for the dependency-graph CLT is a copy of PaperLib v4.36.0's proof, in `vendor/Causalean/`.
  Our own `Core/Probability/` keeps what PaperLib lacks: the Hoeffding decomposition with the
  subset Efron–Stein inequality, fibre expectations, packing counts.
- On macOS, lake warns "PaperLib: repository has local changes". PaperLib has 30 pairs of
  paths that differ only in case (`FlowShop.lean`, `Flowshop.lean`), which collide on a
  case-insensitive disk. None is a module we import; ignore the warning.

- Always run a full `lake build` before calling work sorry-free; a module can build
  alone while a file that imports it doesn't.
- Import only the modules a file uses (never `import Mathlib`). Wide imports made
  builds I/O-bound.
- An inherited `GIT_DIR` breaks lake's cache; unset it.
- Concurrent agents serialize `lake` with a lock: run lake through `scripts/lake-locked.sh`.

#### Fast builds and checks

Timings measured on 2026-12-13 on this machine.

- **Build the target, not the library.** `scripts/lake-locked.sh build
  ExperimentLib.Papers.<Folder>.Paper` while you work; keep the full `lake build` for the end.
- **Proof and docstring edits stay local.** Every file is a `module`, so editing a proof or a
  docstring rebuilds only that module, even in a file that 26 others import (a full `lake build`
  then takes 13 s). Changing a statement, a definition's body under `@[expose]`, or an import
  rebuilds everything downstream, so batch such edits to the shared `Statistics/`,
  `Probability/` and `Core/` files.
- **Check axioms in one run.** `scripts/axcheck.sh --all` checks every alias of every paper in
  one `lean` process (about 30 s for 65 folders and 2,646 aliases; one process per folder took
  about 30 minutes). It also takes several folder names. The same run probes every alias for
  hypotheses that contradict each other at `n = 0` or `n = 1` (`scripts/vacuity-probe.lean`),
  and checks that each label about a sequence has a `paper_witness`. With the probe, `--all`
  takes about ten minutes.
- **Seed a new worktree.** `scripts/seed-lake.sh <existing experiment-lib dir>` clones another
  worktree's `.lake/packages` and `.lake/build` with APFS copy-on-write (about a minute and
  almost no disk for 18 GB), so the first build compiles nothing. Both worktrees must pin the
  same `lake-manifest.json`. Never copy `.lake` with a plain `cp`: the disk has little room.
- The first `lake build` in a fresh checkout spends about 90 s rehashing sources even when
  nothing needs compiling.

### Results index

`lake exe results_index` writes two files. The schema of both is in `docs/notes/results-index.md`.

- `docs/papers.json` (committed) lists, for each tagged paper, every numbered result with its
  verdict, the severity of the finding, and the Lean declarations behind it (docstrings, source
  locations, axioms). It is deterministic: the same `Paper.lean` files give the same bytes.
- `.lake/build/results_index.json` (not committed) adds the records of every
  `ExperimentLib.*` declaration (statements, docstrings, axioms) for declaration search.

After changing a `Paper.lean` or the results it points to, regenerate `docs/papers.json` and
commit it:

```sh
lake build && lake exe results_index
```

The exe fails, and leaves `docs/papers.json` alone, if a tagged declaration uses an axiom other
than `propext`, `Classical.choice` and `Quot.sound` (a `sorry` included), if a paper's `note` or
`folders` path is missing, or if a module in the build globs isn't built. A run takes about 3
minutes, most of it importing the library. It rederives everything; `RESULTS_INDEX_CACHE=1` reuses
the declarations of unchanged modules from `.lake/build/results_index_cache.json`, but the axioms of
tagged declarations are always rederived. The extractor core, `tools/index/LibraryIndexCore.lean`,
is vendored from CausalSmith (Apache-2.0; see its header).

#### Per-paper files in PaperLib's format

Each paper folder also gets the files a formal-papers package has, without changing this repo's
layout: a `README.md` (`arXiv:<id>vN`, Source & Attribution, Main Results, Formalization Notes),
a `formalization.yaml` (v0.4) and, for CC BY and CC0 papers, an attribution header in every
`.lean` file. `python3 tools/papers/package.py [--only <Key> ...]` writes them from
`docs/papers.json`, using code copied from PaperLib v4.36.0 (`tools/papers/paperlib_*.py`), so rerun
it after `lake exe results_index`. It rewrites only the README block between the GENERATED
markers; the Formalization Notes below it are written by hand. `--check` reports files that are
out of date. PaperLib's gates run from this project too:
`lake exe runLinter --no-build <Module>` and `lake exe module-system <Module>`.

#### The results page

`uv run --with pyyaml python3 tools/index/render_page.py` turns both files into a browsable site in
`.lake/build/results-page/`: `index.html` from `tools/index/page.html`, the library browser
`browse.html`, `papers.json`, and a 10 MB `decls.json` that the pages fetch. The page lists papers
with their verdict bars; each paper shows its results grouped by label, with the finding, the Lean
statement, a GitHub link to the source at the indexed commit, and the foundation results it is built
on. The Foundations view (`#f`) lists the theorems of the subject folders and Causalean that paper
results depend on, ranked by how many papers use them and starting with the main results named in
module docstrings; each one's page lists the paper results that use it and its dependencies both
ways.

Three things help a reader follow a result without opening the Lean. Each alias shows its
back-translation ("In plain mathematics") and its grade, taken from the note's "Statement grades"
block once the back-translation review has written it. Each label shows its proof sketch, from
the note's "Proof sketches" block, which the re-derivation reviewer writes (`AGENTS.md`, step 9).
Each label also has a dependency graph: the result, the paper's own lemmas and definitions its
proof uses, and the foundation results they rest on (Mathlib and PaperLib are not in the index). The library browser shows what each declaration uses and what uses it. Dependencies come from
the `deps` field of the full index. The search box covers paper results and every declaration.

Each paper's page shows its abstract, taken from `docs/abstracts.json`: the arXiv abstract
(arXiv metadata is CC0) or, for a paper not on arXiv, the one Crossref holds, if any. Math in an
abstract is typeset with KaTeX, loaded from jsDelivr only when the abstract has some. When you add
a paper, fetch its abstract with `uv run --with defusedxml python3 tools/papers/fetch_abstracts.py`
(it skips papers already in the file). The favicons in `tools/index/assets/` are copies of the
jrnold logo files (`~/jrnold-projects/logo/output/`).

The page is served by GitHub Pages at <https://jrnold.github.io/experiment-lib/>. It needs a full
build, so it is rendered locally, not in CI. After a PR merges into `main`, pull it, then run

```sh
scripts/lake-locked.sh build && scripts/lake-locked.sh exe results_index
scripts/publish-pages.sh
```

The script refuses to run unless `HEAD` is on `origin` (source links point at it), renders the
site, force-pushes it as the only commit of the `gh-pages` branch, and starts the `pages` workflow
(`.github/workflows/pages.yml`), which deploys that branch.

#### Tagging a paper

A paper's `Paper.lean` imports `ExperimentLib.Meta.ResultsIndex`, declares its metadata
before any tag, and tags each alias. The alias's docstring is the one-line finding: keep the prose
there, not in the attribute.

```lean
public import ExperimentLib.Meta.ResultsIndex

namespace ExperimentLib.PSIM.Paper
open ExperimentLib.ResultsIndex

@[paper_metadata] def metadata : PaperMeta where
  title := "Causal inference when intervention units and outcome units differ"
  authors := ["Georgia Papadogeorgou", "Zhaoyan Song", "Guido Imbens", "Fabrizia Mealli"]
  arxiv := "2507.20231"
  arxivVersion := 1
  license := "CC BY-NC-ND 4.0"   -- `venue` and `doi` are optional
  formalPapers := .ineligible
  linear := ["JRN-639"]
  note := "docs/notes/papadogeorgou-proof-check.md"
  folders := ["ExperimentLib/Papers/PapadogeorgouSongImbensMealli"]
  source := .latex        -- how it was read: latex | pdfText | ocr (default: unrecorded)
  review := .rederivation  -- after the step-9 re-derivation review (default: unrecorded)

/-- Theorem 5 as printed is biased for `K = 2`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := major)]
alias thm_5_counterexample := plusK_counterexample

/-- The same experiment: `κ = 2`. -/
@[paper_witness "Corollary 1"]
alias witness_kappa := Witness.kappa

/-- The complete-randomization `K = 1` weight; checked exactly in Python. -/
paper_not_formalized "Special Case 12"

/-- Simulations. -/
paper_not_formalized "§8" (scope := noClaim)
```

- One `paper_result` per alias. Every alias of one label carries the same verdict, severity, and scope;
  the label is the paper's own (`"Theorem 5"`, `"Lemma B.5"`, `"Remark after Theorem 4"`).
- `paper_witness` lists labels already tagged in the file. `paper_not_formalized` takes the reason
  as its doc comment, an optional `(severity := …)` for a finding checked outside Lean, and a
  `(scope := …)` when the item is not a claim.
- Elaboration fails on an empty label, an unknown verdict or severity, `corrected` or
  `falseCounterexample` without a severity, inconsistent tags for one label, a declaration tagged
  twice, a label used by both `paper_result` and `paper_not_formalized`, a missing docstring, or a
  tag before `paper_metadata`.
- Severities come from the paper's proof-check note; record the reason for each one there.

### Scopes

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

## History and licence

The library began as the Lean companion to `clustersel`, a cluster-selection tool for network
experiments, and to the network-interference papers it draws on. It was split out of
`cluster-randomization/lean/` as `network-interference-lean/` (library `NetworkInterference`, then
`ClusterSel`), renamed `experiment-lib`/`ExperimentLib` on 2026-12-13 as it became a general base
of theorems about experiments, and moved out of a private monorepo into this repo the same day,
keeping its history since 2026-12-05. Paths written `jrnold-projects/<project>/...` in the notes
refer to that monorepo, which is not public.

The code is under the [MIT licence](LICENSE). Each paper folder's `README.md` and `.lean` headers
give the source paper's licence and attribution; no paper text is included. The vendored
Causalean modules are Apache-2.0, and so are the files copied from PaperLib: `DependencyGraphW1.lean`
and `PairDependencyW1.lean` in `ExperimentLib/Probability/CentralLimitTheorem/`,
`ExperimentLib/Probability/Martingale/SublinearGrowth.lean`, and
`vendor/Causalean/Mathlib/Probability/SteinMethod/Rinott.lean` (see their headers for the source
commit and changes).
