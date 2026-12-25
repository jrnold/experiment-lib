# ExperimentLib (Lean): instructions for agents

This library is a reusable base of theorems about experiments (A/B tests, design-based
inference, sequential testing, interference), built by formalizing papers. Finding errors in
papers is a by-product. Build commands, the results index and the tagging syntax are in
`README.md`; this file is the process. Keep it current: when the process changes, update this
file in the same commit.

## Branches and worktrees

This is its own repo, `jrnold/experiment-lib` (public), checked out at `~/code/experiment-lib`.
It left the `jrnold/projects` monorepo on 2026-12-13.

- Work on a branch; the `no-commit-to-branch` hook refuses commits on `main`. `main` changes only
  through a pull request: the repository's ruleset blocks direct pushes, force pushes and
  deletion of `main` for everyone, admins included.
- To land a branch: push it (`git push -u origin <branch>`), open a PR (`gh pr create --fill`),
  and merge it with `gh pr merge --squash --delete-branch` once the `lint` check passes, or with
  `--auto` added to merge when it does. Then update the main checkout
  (`git -C ~/code/experiment-lib pull --ff-only`) and remove the worktree. Before starting new
  work in an older worktree, rebase it on `origin/main`.
- Several sessions may work at once. Give each its own worktree beside the checkout:
  `git worktree add -b <name> ../experiment-lib.<name> main`, then
  `scripts/seed-lake.sh ~/code/experiment-lib` in it before the first build.
- Paths written `jrnold-projects/<project>/...` (the `clustersel` and `bipex` mirrors) refer to
  the monorepo checkout at `~/jrnold-projects`.

## Search before you prove

Before formalizing anything general, and before calling a result unformalizable because "the
library lacks X", search for an existing proof. Use the first source that has it:

1. **Mathlib** (`.lake/packages/mathlib`).
2. **PaperLib** (`.lake/packages/PaperLib/PaperLib`, upstream's v4.37.0 release; mainly
   `Probability/` and `Statistics/`):
   martingales (Ville, LIL, Chow strong law, martingale CLT, mixture and self-normalized
   martingales), e-processes, confidence sequences, DKW, multiple testing, linear models and FWL,
   survey sampling (HT, Neyman, finite-population CLT), control variates.
3. **Causalean** (`vendor/Causalean`, vendored; don't edit): design-based estimators and
   variances, finite designs, exposure mappings, CLTs.
4. **Statlib**, **LML** and **LMLExplore** (`.lake/packages/{Statlib,LeanMachineLearning,
   LMLExplore}`; e-values, test martingales, likelihood-ratio and mixture martingales,
   confidence sequences, testing by betting). LML is the curated library; LMLExplore is its
   AI-written companion, whose results move into LML once curated, so search LML first and
   read an LMLExplore statement and its hypotheses before relying on it.
5. **Other statistics and econometrics libraries** (sources to search and copy from with
   attribution, not dependencies: each pins its own Mathlib). Surveyed in
   `~/data/experiment-lib/lean-stats-projects-survey-2026-12-13.md`:
   - `StatLean/Stat-Lean` (Apache-2.0): Neyman difference in means, Fisher randomization tests,
     Horvitz–Thompson, AIPW, Benjamini–Hochberg, permutation tests.
   - `LeanEconomics/LeanEconometrics` (Apache-2.0): OLS, Gauss–Markov, IV/LATE, GMM, panel,
     TWFE and DiD, delta method, bootstrap.
   - `lean-statistics/linear-model-lean`, `ethanxli/lean-regression` (Apache-2.0): OLS CLT,
     HC0–HC3 sandwich variances, FWL, Gauss–Markov.
   - `kajitetsuya/lean-late-design` (Apache-2.0): designs with noncompliance.
   - `RemyDegenne/Yagouti2026Response` (Apache-2.0): martingale Freedman, LIL, strong law.
   - `adamrsophie/Causal-Inference-Lean` is **GPL-3.0**: read it for ideas, never copy code.
   - cslib-frontier (`.lake/packages/cslib-frontier`) and the libraries in
     `docs/notes/upstream-map.md` section 3.
   Copy only from permissive licenses, keep the license and attribution, and say in the
   proof-check note which file a result came from. Add a library here when you rely on one.
6. **This repo's subject folders** (see "Where code goes"), then `Core/`.

Search with `scripts/find-upstream.py -s <slug> TERM...`. It searches every library above that
is a dependency, matches whole words case-insensitively, prints per-library counts and the top
files with their module titles, and logs the run to `~/data/experiment-lib/logs/upstream-search/`.
It also matches each term against file names (`'combinatorial CLT'` finds
`CombinatorialCLT.lean`). It stops with an error, rather than reporting zeros, when a library is missing or the search
itself is broken. A bare `rg`/`grep` that finds nothing proves nothing: in zsh,
`--include=*.lean` silently matches no files, so use `-g '*.lean'` if you search by hand.

Search with the source's words, not only the names you would give the Lean declaration.
PaperLib's module docstrings cite their sources, so for each cited ingredient use at least:
- the author surnames as cited (`'Li.?Ding'`, `'Talagrand'`, `'Chernozhukov'`);
- the theorem's common name, abbreviated and spelled out
  (`'combinatorial (CLT|central limit)'`, `'Berry.?Esseen'`, `'optional stopping'`);
- two or more concept terms (`'finite.?population'`, `'random permutations?'`,
  `'Kolmogorov distance'`).

Then open the top candidates and read the statement itself, not only its name.

**Every claim that something is missing carries its evidence.** Whenever a proof-check note, a
report or a Linear issue says a result is "not available upstream", "not in PaperLib", or that
a result can't be formalized for lack of a tool, give each needed ingredient one of three
verdicts:
- **present:** name the declaration and its file;
- **partial:** name the nearest declaration and what it lacks (a weaker conclusion, extra
  hypotheses, a different setting);
- **absent:** give the search terms used and the log file from `find-upstream.py`.

A claim without this is written as "not searched", never as "not available". In the
proof-check note, put it under a heading "Upstream search". Name the upstream theorem you
used, or say why its hypotheses don't fit; proving your own version of an existing result
needs that stated reason.

`docs/notes/upstream-map.md` lists known matches and duplicates; add to it when you find more.

## Where code goes

The library follows Mathlib and PaperLib conventions.

- **General results live in subject folders that mirror Mathlib's layout**, for example
  `ExperimentLib/Probability/Martingale/`, `ExperimentLib/Statistics/Sequential/`,
  `Statistics/DesignBased/`, `Statistics/Regression/`, `Statistics/Testing/`. Put a result in
  the folder for its subject, not for the paper it came from. These hold only what neither
  Mathlib, PaperLib nor Causalean has.
- **Lemmas that belong in Mathlib** go in `ExperimentLib/ForMathlib/<Mathlib path>.lean`,
  in Mathlib's own namespaces (for example `MeasureTheory`, `ProbabilityTheory`), so they can be
  upstreamed unchanged.
- **`Papers/<Folder>/`**: one folder per paper. The paper's setting, its results as tagged
  aliases, counterexamples and corrections. Papers import the subject folders and upstream
  libraries, never other papers' folders. A lemma that a second paper needs, or a textbook
  result, moves to its subject folder. Subject folders never import Papers.
- Each fact is proved once.

## Lean conventions

- **Modules.** Every file is a `module` with `public import` and `@[expose] public section`.
  Import only the modules a file uses (never `import Mathlib`); check with `shake`.
- **Naming.** Follow the Mathlib naming conventions: theorem names describe the statement in
  `snake_case`, definitions are `lowerCamelCase`, structures, classes and `Prop`-valued
  predicates are `UpperCamelCase`. Paper-style names (`thm_5_3`, `lemma_B_1`) appear only as
  aliases in `Paper.lean`.
- **Namespaces.** Library code in subject folders uses `ExperimentLib.<Subject>` (or
  Mathlib's namespaces under `ForMathlib/`); paper code uses the paper's own namespace.
- **Documentation.** Each file starts with a module docstring (`/-! # Title`, a summary,
  `## Main definitions`, `## Main results`, `## References`). Every definition and main theorem
  has a docstring. Cite with keys from `docs/references.bib` (for example `[ville1939]`).
- **Proving.** `docs/proving-guide.md` covers the per-goal loop, when you are stuck, handoffs
  with evidence, and measure-theory pitfalls.
- **Style.** Lines of at most 100 characters (the `check-line-length` hook; split a long string
  with a string gap, `\` at the end of the line); files under 1500 lines; `theorem` for
  statements; no `sorry`, no new `axiom`; no `autoImplicit`. Mathlib's standard linter set is
  the target, enabled folder by folder as code is cleaned up.
- **Renames and moves.** Leave `@[deprecated (since := "YYYY-MM-DD")] alias` at the old name
  until the next cleanup, so downstream files keep building.

## Interactive Lean tools (lean-lsp MCP)

`.mcp.json` configures the `lean-lsp` MCP server ([lean-lsp-mcp], pinned in `.mcp.json`). It
runs `lake serve` for the worktree that holds the file it is given, so each worktree gets its
own language server.

- **While proving, use it instead of rebuilding.** `lean_goal`, `lean_diagnostic_messages`,
  `lean_hover_info` and `lean_file_outline` show goals and errors for one file without a
  `lake build`. `lean_multi_attempt` tries several tactics at one position in one call.
- **Search.** `lean_leanfinder`, `lean_leansearch`, `lean_loogle` and `lean_hammer_premise`
  query public services that index Mathlib only, not PaperLib, Causalean or this repo. Use
  them to find Mathlib lemmas while proving; they don't replace `scripts/find-upstream.py`, and
  a miss there is not evidence that something is absent.
- **Builds stay on the lock.** `lean_build` is disabled because it runs `lake build` (and can
  run `lake clean`) without the lake lock. Build with `scripts/lake-locked.sh` as before. Opening
  a file whose imports are stale makes the server build them; build the target first.
- **Checks.** `lean_verify` lists a theorem's axioms, which is handy while you work, but
  `scripts/axcheck.sh` remains the pass/fail check.
- **Automation.** Try `grind` on short real-algebra goals, and pass it the definitions it must
  unfold (`grind [varMain, varApp]`); it doesn't unfold them on its own. Elsewhere it rarely
  beats `ring`, `field_simp`, `linarith`, or `simp`, and it doesn't reach integrals,
  measurability, or inner products. LeanHammer (`hammer`) is not a dependency: in a pilot it
  closed none of the goals `grind` missed and cost about 2 GB per worktree
  (`docs/notes/automation-pilot.md`).
- Each language server holds Mathlib in memory (several GB). With many worktrees open, restart
  the MCP server (`/mcp`) when you are done with one.

[lean-lsp-mcp]: https://github.com/oOo0oOo/lean-lsp-mcp

## Adding a new paper

1. **Source.** arXiv: download the LaTeX to `~/data/experiment-lib/papers/<arxiv-id>/src`
   (durable; never `/tmp` or the scratchpad). Otherwise read the PDF from Zotero
   (`zotero-cli read KEY`). Record the version and licence (they set `formalPapers`), and how
   the paper was read (the note's "Read from:" line, and `source` in `@[paper_metadata]`). Extracted PDF text and OCR drop bars,
   hats, signs, and indices: transcribe statements from page images, and confirm against the
   page any finding that depends on how a symbol is printed (`docs/proof-check-guide.md`).
2. **Proof check.** Read every numbered result and its proof. Write
   `docs/notes/<slug>-proof-check.md` from `docs/templates/proof-check.md`, including its
   "Paper outline" block (settings, and each result's verbatim statement, inherited assumptions,
   dependencies, and readings), written before any Lean. The `check-note-outline` prek hook
   (`scripts/check-note-outline.py`) rejects a new note without a valid outline or a "Read
   from:" line. Summary first, then findings with
   severity, each verified
   by hand or by a Lean counterexample, then what is and isn't formalized and why, and which
   upstream theorems were used. Say which claims you verified and which you only suspect.
   Referee as `docs/proof-check-guide.md` (section 1) describes: settle each result's
   conventions (what is random, the estimand, conditioning, the asymptotic regime), reproduce
   the load-bearing steps before reading the paper's derivations, and grade slips by where they
   sit.
3. **Search upstream** for every general ingredient (section above).
4. **Formalize** in `ExperimentLib/Papers/<Folder>/`. Exact, finite results first;
   asymptotic results where upstream supplies the limit theorems. Every file is a `module` with
   `public import` and `@[expose] public section`; import only the modules you use (never
   `import Mathlib`). Prefix top-level names with the paper's namespace. A cited result that
   nothing upstream provides may enter as a hypothesis stated no stronger than the source, with a
   witness that it is satisfiable; say so in the note. Every label whose statement is about a
   sequence (indexed by `n : ℕ`, or with a limit along `atTop`) gets a `@[paper_witness]`
   theorem showing its hypotheses can all hold. A theorem whose hypotheses contradict each other
   at `n = 0` (say `0 < M n` and `M n ≤ n` for all `n`) is proved vacuously and passes every
   other check; this happened three times before the rule. A witness should apply the
   theorem itself to a concrete instance, so it breaks when the hypotheses change;
   `scripts/check-witness-deps.py --only <Folder>` (after `results_index`, step 10) fails on a
   label none of whose witnesses depends on one of its aliases.
   Work as `docs/proving-guide.md` describes: draft every statement as a `sorry` skeleton and
   check it against the paper before proving any; then transcribe each proof's steps and fill
   them. Record every hypothesis the paper doesn't state in the note's "Assumption ledger". A
   step that stays stuck after triage gets a small-instance check, since it may be the paper's
   error.
5. **Lakefile.** Add `"ExperimentLib.Papers.<Folder>.+"` to the globs. Re-read
   `lakefile.toml` right before editing; other agents add lines concurrently.
6. **Paper.lean.** `@[paper_metadata]`, then a `@[paper_result "<label>" (verdict := …)
   (severity := …)]` alias for every numbered result with mathematical content, its docstring the
   one-line finding (syntax and the verdict and severity tables are in `README.md`). All aliases
   of one label share the same verdict and severity. A result left out gets
   `paper_not_formalized "<label>"` with the reason as its docstring. An item that is not a claim
   also gets a `(scope := …)` (definition, quoted result, numbers only, no claim, no precise
   claim; README, "Scopes"), which leaves it out of the coverage percentage. A claim that is hard,
   or that Lean lacks the tools for, keeps the default scope and counts as not yet formalized.
   `scripts/check-outline-coverage.py --require --folder ExperimentLib/Papers/<Folder>
   docs/notes/<slug>-proof-check.md` checks that every outline result is tagged, that every
   alias label is an outline label, and that verdicts agree; run it once the skeleton is tagged
   and again before commit. As a commit hook it runs on notes and paper files, but skips a paper
   until it is in `docs/papers.json` (step 10).
7. **Python mirror test** `tests/test_exact_<slug>.py`, exact `Fraction` arithmetic where
   possible: `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest tests/test_exact_<slug>.py -q`.
8. **Checks.** Run every lake command through `scripts/lake-locked.sh`, which holds this
   worktree's lake lock (`.lake/agent-lake.lock`) so concurrent agents don't build at once, sets
   `PATH`, unsets `GIT_DIR`, and releases the lock on exit:
   ```sh
   scripts/lake-locked.sh build ExperimentLib.Papers.<Folder>.Paper
   scripts/axcheck.sh <Folder>   # axioms, vacuity probe, witnesses; takes the lock itself
   ```
   Build only the target while you work; `README.md` ("Fast builds and checks") says what
   rebuilds what. In a new worktree, run `scripts/seed-lake.sh <existing experiment-lib dir>`
   before the first build.
   Pass: no `sorry`; every alias uses only `propext`, `Classical.choice`, `Quot.sound`; no
   alias is flagged vacuous; every sequence label has a witness; `typos` is clean (it flags
   some short identifiers; rename them); the test passes. If a crashed agent left the lock
   behind, check no `lake` is running, then `rmdir .lake/agent-lake.lock`.
9. **Review.** Work done by an agent gets an independent review (a Sonnet reviewer re-derives the
   main findings from the source and checks the Lean statements against the paper) before commit;
   once its fixes are in, set `review := .rederivation` in `@[paper_metadata]`.
   The reviewer also reruns `scripts/find-upstream.py` for every ingredient the note calls
   absent or partial, with its own terms, and reports any it finds. A second fresh-context
   reviewer, who reads only the Lean, back-translates every tagged statement into plain
   mathematics and grades it against the paper in both directions (`docs/proof-check-guide.md`,
   section 2), recording one entry per alias in the note's "Statement grades" block.
   `scripts/check-grades.py --require` (same arguments as the coverage check) must pass: it
   fails on a missing grade, on `drift` or `assumed crux`, and on grades that don't support the
   verdict. It also runs as a commit hook once the paper is indexed.
   The re-derivation reviewer also writes a proof sketch for every formalized label in the
   note's "Proof sketches" block (`docs/proof-check-guide.md`, section 3), and backfills the
   block when reviewing a paper whose note has none. `scripts/check-sketches.py --require` (same
   arguments) must pass before `review := .rederivation` is set. The results page shows the
   back-translations and the sketches, so a paper gets them as soon as its review is committed.
10. **Index and package.** Regenerate `docs/papers.json` with
    `lake build && lake exe results_index`, then write the paper's PaperLib-format files with
    `python3 tools/papers/package.py --only <Folder>`: a `README.md`, `formalization.yaml`, and
    attribution headers for CC BY papers. Replace the README's placeholder "Formalization Notes"
    with a short summary of the proof-check note. Add the paper's abstract to
    `docs/abstracts.json` with `uv run --with defusedxml python3 tools/papers/fetch_abstracts.py
    --only <Folder>`. Update the paper, result, and review counts in `README.md` with
    `uv run --with pyyaml python3 scripts/readme-counts.py` (the `readme-counts` hook, run in CI on
    every file, fails while they are stale). Republish the results page (README, "The results
    page").
11. **Commit, push and open a PR.** Stage only the paper's folder, note, test, its lakefile line,
    `docs/papers.json`, `docs/abstracts.json`, and `README.md`; run `prek run --files <files>` and
    `git status --short` before committing. Push the branch right after and land it through a PR
    ("Branches and worktrees").

## Changing shared code

Moving or merging general results (into subject folders or onto upstream) must not change what any
paper result says. Keep every `paper_result` alias name, verdict and severity; if the upstream
form differs, keep the paper's theorem and prove it from the upstream one. Check the alias list
before and after (`rg -g '*.lean' -o 'paper_result "[^"]*"' ExperimentLib | sort`), and
run a full `lake build` and the axiom check (`scripts/axcheck.sh --all`).

## Don't

- Don't edit `vendor/Causalean` or `.lake/`.
- Don't commit another session's uncommitted work.
- Don't weaken a statement to make it provable without saying so in the note and the verdict.
- Don't put downloads or build logs in `/tmp` or the scratchpad; use `~/data/experiment-lib/`.

## Writing style for notes and docstrings

Plain prose, findings first, no em dashes, serial comma. Cite papers by author and year.
