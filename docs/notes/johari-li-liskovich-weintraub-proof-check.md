# Proof check: Johari, Li, Liskovich & Weintraub, "Experimental Design in Two-Sided Platforms: An Analysis of Bias" (arXiv:2002.05670)

This is the two-sided randomization paper (Management Science 2022), not the always-valid
inference paper of Johari, Koomen, Pekelis and Walsh (`johari-koomen-pekelis-walsh-proof-check.md`).

Lean: `ExperimentLib/Papers/JohariLiLiskovichWeintraub/` (namespace
`ExperimentLib.JohariLiLiskovichWeintraub`): `TwoSided.lean` (the mean-field model and the
bias results), `Witness.lean` (the homogeneous market of Section 6.1.3), `Paper.lean` (the index).
Built by the `ExperimentLib.Papers.JohariLiLiskovichWeintraub.+` glob. Sorry-free; the
aliases use only `propext`, `Classical.choice` and `Quot.sound`. No Python mirror: the source had
none; the witness computes the limiting biases `7/30` and `2/3` exactly.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/Johari.lean`, `PriorWork/Witness/Johari.lean`, written 2026-12-11). Statements are
unchanged.

Source: arXiv v5 (26 Sep 2021, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2002.05670/src/`. Published in Management Science
68(10), 2022, DOI 10.1287/mnsc.2021.4247. Licence: arXiv non-exclusive distribution license 1.0
(`formalPapers := .ineligible`). The class option `TheoremsNumberedThrough` gives separate
counters numbered through the paper: Propositions 1 to 4, Theorems 1 to 4, Corollary 1, appendix
Lemmas 1 to 3.

## Summary

The steady-state results are right. Theorem 1's existence and uniqueness hold, by a different
proof. Corollary 1 (TSRN unbiased in both limits) is proved only after scaling by `λ` or `τ`, as
in Theorems 3 and 4; the paper's unscaled claim does not follow from Propositions 2 and 3.

Findings:

1. **Corollary 1 needs scaling (minor; by hand, Lean proves the scaled form).** Propositions 2
   and 3 control only the rates divided by `λ` or `τ`, so when both diverge the unscaled
   difference `ĜTE_TSRN − GTE → 0` is not implied. `tsrn_unbiased_demand` and
   `tsrn_unbiased_supply` prove the scaled limits. Whether the unscaled claim is false was not
   checked.
2. **"Generically nonzero" bias (remark).** Theorems 3 and 4 say the LR (demand side) and CR
   (supply side) biases are nonzero for Lebesgue-almost all parameters. The formalization proves
   instead a strictly positive limit under a positive intervention (Proposition 4), which is a
   different, checkable sufficient condition.
3. **Theorem 1 by a different route (remark; Lean).** Existence comes from Knaster–Tarski on the
   box `S`, uniqueness from a max-ratio argument, instead of the paper's convex program. Global
   asymptotic stability and the optimization characterization (10)–(11) are not proved.

## What is formalized

A generic mean-field model `Prim` (customer types `C`, listing types `L`) with choice
probabilities (7) and the steady-state equation (9) in `κ = λ/τ` (`isSteady_div_iff`):
Theorem 1's existence, uniqueness and interiority; Propositions 2 and 3, steps 1 to 3, along any
filter and with `φ`, `ρ` allowed to move (`FamilyLimit`). The TSR system (13)–(16) (`Market.tsr`),
eq. (18) (`Market.Q`), and the estimators (19)–(21); Propositions 2 and 3 for the TSR system;
Theorems 3 and 4 as in finding 2; Proposition 4; Corollary 1 with the design (26), as in finding
1.

Not formalized: Proposition 1 (ODE well-posedness); global stability in Theorem 1; Theorem 2
(Kurtz mean-field limit); the transient (`T < ∞`) estimators; the TSRI-k heuristics (28);
Appendix Lemmas 1 to 3; the simulations.

## Upstream

Nothing general was needed beyond Mathlib (Knaster–Tarski via `OrderHom` fixed points on a
complete lattice box, and filter limits). Mathlib and PaperLib have no mean-field (Kurtz)
convergence theorem, so Theorem 2 stays unformalized.
