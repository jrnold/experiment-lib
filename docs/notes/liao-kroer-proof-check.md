# Proof check: Liao & Kroer, "Statistical Inference and A/B Testing for First-Price Pacing Equilibria" (arXiv:2301.02276)

Lean: `ExperimentLib/Papers/LiaoKroer/` (namespace `ExperimentLib.LiaoKroer`):
`PacingEquilibrium.lean` (the results), `Witness.lean` (a two-buyer, two-item FPPE), `Paper.lean`
(the index). The finite FPPE market is in
`ExperimentLib/Economics/Market/FPPE.lean` (namespace `ExperimentLib.Economics`).
Built by the `ExperimentLib.Papers.LiaoKroer.+` and `ExperimentLib.Economics.+`
globs. Sorry-free; the aliases use only `propext`, `Classical.choice` and `Quot.sound`. No Python
mirror: the source had none; the witness checks every main result on an exact instance.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/LiaoKroer.lean`, `PriorWork/Witness/LiaoKroer.lean`, `PriorWork/FPPE.lean`, written
2026-12-11). `FPPE.lean` there was copied from that project's `BudgetSplit/LogBound.lean`
(definitions and three basic lemmas only); it is the standard FPPE of Conitzer et al. (2022),
not a result of that project. Statements are unchanged.

Source: arXiv v3 (29 Jun 2023, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2301.02276/src/`. ICML 2023 (PMLR 202). Licence: arXiv
non-exclusive distribution license 1.0 (`formalPapers := .ineligible`). Definitions, facts,
assumptions, lemmas, theorems, corollaries and remarks have separate counters numbered through
the appendix (Lemmas 1 to 20).

## Summary

The finite, exact properties of an observed FPPE that the paper uses all check out, and Fact 1
holds without one of its constraints. The paper's main results (consistency, CLTs, local
minimaxity, variance estimation, the A/B-testing CLTs) are asymptotic and rest on M-estimation and
empirical-process theory that no upstream library has; they are not formalized.

Findings:

1. **Fact 1 holds without `y ≤ 1` (remark; Lean).** Each buyer's FPPE allocation maximizes its
   quasi-linear utility over all affordable bundles, bounded or not (`buyer_satisfaction`).
2. **The FPPE is unique in `β`, prices, revenue and utilities (remark; Lean).** From Lemma 2 with
   a strict-convexity margin (`egObjective_sub_ge`), `beta_unique`, `auctionPrice_unique`,
   `revenue_unique` and `utility_unique` follow, though allocations need not be unique.

No errors were found.

## What is formalized

The market has buyers `ι` and items `J` with values `v i j ≥ 0`, each item's supply weight folded
in, so `IsFPPE v b β x` is the observed FPPE of Definitions 2 and 3 with the empirical supply.
Proved: eq. (1) and eq. (2) (`uᵢ = bᵢ/βᵢ`, `(βᵢ − 1) δᵢ = 0`); revenue identities
(`REV = ∑ b − ∑ δ`, `REV = ∑ βᵢ µ̄ᵢ`, homogeneity); Fact 1; Lemma 2 in the FPPE ⇒ EG direction
with uniqueness; Lemma 5 (scale invariance, both directions); the Section 4 budget-split design
in the proportional market (`budgetSplit_estimator_eq_global`); SCS (Assumption 2) and the
first-order condition (6); and, without ties (`NoTies`, the finite analogue of Lemma 1's
conclusion), `∇H(β) = −δ` and the Hessian `diag(bᵢ/βᵢ²)` (the gradient part of Lemma 7).

Not formalized: Theorems 1 to 5 and Corollary 1; Lemma 1 (SMO ⇒ no ties almost surely); Lemmas
3, 4 and 6 (limit FPPE); Lemmas 8 to 20 (Shapiro's M-estimation, Donsker and VC-class
arguments); FPPE existence (Conitzer et al.); the EG ⇒ FPPE direction of Lemma 2; the limit FPPE
over a continuum of items.

## Upstream

- cslib-frontier's `CslibFrontier/GameTheory/Market/EisenbergGale.lean` and `Basic.lean` cover
  linear Fisher markets, demand sets and the Eisenberg–Gale program for linear utilities. The
  FPPE is a quasi-linear market with pacing multipliers and its EG dual
  `H(β) = ∑_j max_i βᵢ v_ij − ∑ᵢ bᵢ log βᵢ` is different, so nothing there applies. PaperLib and
  Mathlib have no pacing or FPPE material. The market therefore lives in
  `Economics/Market/FPPE.lean`.
- No M-estimation or empirical-process library exists upstream (PaperLib has
  `Probability/EmpiricalProcess/ConvexUniformLaw.lean`, not Donsker theorems for VC classes), so
  the asymptotic results stay unformalized.
