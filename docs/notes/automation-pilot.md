# Proof automation pilot: grind and LeanHammer (2026-12-14)

Neither tool saves much work on this repo's proofs. `grind` closes the short real-algebra
identities that `ring` or `field_simp` already close in one line, and only once it is given the
paper's definitions. LeanHammer (`hammer`, v4.36.0) closed none of the goals that `grind` left
open, at its default 5 second budget or at 60 seconds, and costs about 2 GB per worktree. It was
not added as a dependency.

Raw logs, per-theorem tables (`pilot_results.parquet`), and the scripts are in
`~/data/experiment-lib/automation-pilot/`.

## Setup

The trial used the 56 tactic proofs in `ExperimentLib/Papers/DimmeryBakshySekhon` (Dimmery,
Bakshy, and Sekhon 2019), chosen because it mixes finite real-algebra results (shrinkage factors,
the variance formulas of Eqs. (3) and (9)) with Gaussian and Gamma integrals, measurability, and
integrability. The median proof is 3 lines; 9 are one-liners and 26 are longer than 3 lines.
Each proof was replaced at its first tactic, so a success means the tool proves the whole
statement alone. Library proofs were not changed.

## grind

`grind` alone closed 4 of 56: `max_zero_one_sub`, `varMain_middle`, `mixture_mean`, and
`mixture_var`. With the paper's definitions as hints (`grind [js, xi, varMain, ...]`) it closed 7
of 56, adding `js_sub_self`, `varMain_sub_varApp`, and `var_example`. Six of the seven are
one-line proofs, and the seventh replaces a three-line case split on `le_total`, the only real
saving. It closed none of the 26 proofs longer than 3 lines.

The failures share a cause. `grind` does not unfold definitions unless told to, so goals about
`js`, `xi`, or `varMain` fail until the definitions are passed. Goals that need integrals,
measurability, `EuclideanSpace` inner products, `Fintype.card` casts, or `min` inside a quotient
are out of its reach. Two goals hit the heartbeat limit (`cx_good_prob` and
`abs_ppExcess_mul_inner_le`). When it fails, a call usually takes under 3 seconds.

## LeanHammer

`hammer` was run on the 49 goals `grind` left open, each written as a proof that is `hammer` alone
in a throwaway copy of the paper files, built with `lake build`. It closed 0 of 49 at the default
budget (5 seconds wall clock, about 5.5 seconds per call) and 0 of 49 with
`hammer.wallclockTimeoutDefault 60` and `hammer.solverLongTimeoutDefault 30` (81 minutes of
build time for the five files). No call produced a suggestion without `sorry`. On
`xi_neg_of_card_lt_three` its `grind` stage built a proof that the kernel rejected
("application type mismatch" in `Lean.Grind.Order.eq_trans_true`), which suggests a bug in
`grind` v4.36 (not investigated). The kernel caught it, so nothing unsound got through. On toy
goals in a scratch file it did work: it returned `duper`
(through Zipperposition) and `smt` (through cvc5) proofs on arm64 macOS.

## Cost of LeanHammer

- **Dependencies.** `lake update Hammer` with the require placed before PaperLib left every
  existing package at its rev and added seven: Hammer, Duper, Smt (lean-smt), PremiseSelection,
  auto (lean-auto), cvc5 (FFI), and a second copy of Qq under the package name `quote4`, at the
  same commit as `Qq`. Hammer sets `precompileModules`, so the first build also compiles Aesop
  and cvc5 to native code: 2 minutes 35 seconds, and about 1.1 GB in `.lake/packages`.
- **Premise selection.** On first use it downloads, into each worktree's `.lake/build/lib`, a
  llama.cpp server (23 MB, from the fork `FrederickPu/llama.cpp`), a 160 MB model from Hugging
  Face, and an 881 MB Mathlib embedding database from GitHub. It embeds the non-Mathlib
  declarations a file imports locally (the database grew by about 5 MB for PaperLib, TauCeti,
  and this paper). It also starts a `llama-server` daemon on the fixed port 127.0.0.1:8766 that
  outlives the build. All worktrees share that port, and the daemon restarts when another
  worktree's database differs.
- **Zipperposition** ships as an x86_64 binary, which runs under Rosetta on Apple silicon.
- **Running `lean` directly fails.** Under `lake env lean`, the process aborts when `hammer`
  reaches cvc5 ("Could not find native implementation of external declaration
  'cvc5.TermManager.new'"). It works under `lake build` and in the editor.
- `lean_multi_attempt` from the lean-lsp MCP server does not report `hammer` results reliably.
  Several calls returned the goal unchanged after about 6 seconds with no message.

## When to revisit

Try LeanHammer again if a later version closes goals on a sample like this one (for example,
after the `lean-v437` move), or for a paper whose proofs are mostly first-order glue over Mathlib
lemmas rather than computation with the paper's own definitions.
