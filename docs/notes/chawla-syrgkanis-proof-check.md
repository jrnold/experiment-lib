# Proof check: Chawla & Syrgkanis, "The Double Diagonal Estimator: Reducing Bias in Two-Sided Marketplace Experiments" (arXiv:2610.41294)

Lean: `ExperimentLib/Papers/ChawlaSyrgkanis/` (namespace
`ExperimentLib.ChawlaSyrgkanis`): `DoubleDiagonal.lean` (the model, the DD identity and
Theorem 1), `Witness.lean` (the App. A.9 values at `a = 1` and branches on both sides of the
threshold), `Paper.lean` (the index). Built by the `ExperimentLib.Papers.ChawlaSyrgkanis.+`
glob. Sorry-free; the aliases use only `propext`, `Classical.choice` and `Quot.sound`. No Python
mirror in this repo; the paper ships a SymPy notebook
(`double_diagonal_sympy_proofs_supplement.ipynb`, in the source folder), and the witness checks
its App. A.9 values exactly.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/ChawlaSyrgkanis.lean`, `PriorWork/Witness/ChawlaSyrgkanis.lean`, written
2026-12-11). Statements are unchanged.

Source: arXiv v1 (30 Oct 2026, the only version); LaTeX in
`~/data/experiment-lib/papers/2610.41294/src/`. Licence: CC BY 4.0
(`formalPapers := .eligible`; packaging adds the attribution header). Theorems (1 to 5), lemmas
(1 to 9), corollaries (1, 2), definitions (1 to 3), assumptions (1, 2) and Remark 1 have
separate counters.

## Summary

No errors found. Lemma 2 (the DD identity, any numbers of types), Lemma 5, the bias coefficients
`B_DD` and `B_TSRN`, the closed form (37), `a*(1/2) = 4/3 + 8√7/21`, the monotonicity of `a*`, and
the App. A.9 values at `a = 1` all agree with the Lean proofs. Theorem 1 (i) to (v) is proved.

Remarks:

1. **Theorem 4 by a different route (remark; Lean).** Substituting `s = ŝ_C(a)`, so that
   `a = s²/(1 − s)`, makes every first-order quantity rational in `s` and `αL`, and the sign of
   `Ψ` becomes that of a quadratic with one root in `(0, 1)` (`psi_eq`, `psiPoly_factor`).
   Uniqueness of `a*` then needs neither Lemma 6 nor the paper's conjugate, simple-zero and
   connectedness argument.
2. **Steady-state branches (remark).** Uniqueness of the experimental steady state for `ε ≠ 0` is
   not proved. The results hold along every differentiable branch through Lemma 7's point
   (`SteadyBranch`), and one exists by Mathlib's implicit function theorem
   (`exists_steadyBranch`), so Theorem 1's "for all sufficiently small `ε > 0`"
   (`∀ᶠ ε in 𝓝[>] 0`) is proved along each branch.

## What is formalized

The mean-field model of Sections 3 and 4 with turnover `τ = 1` (Assumption 1): Lemma 1
(`gte_eq_sum_sub_sum`) and Lemma 2 (`availability_diff_eq_ddEst`, via `cohort_flow`) for any numbers of customer and
listing types. Under Assumption 2 (`singleMarket`): Lemmas 3 to 5, eq. (33), Lemma 7, Lemma 8's
invertibility (`isInvertible_flowMap`), Corollary 2 (`steadyBranch_deriv`), Theorems 2 and 3,
Theorem 4 with the closed form (37), Corollary 1, Theorem 5, and Theorem 1 (`steadyBranch_bias_comparison` and its
parts).

Not formalized: Remark 1; the dynamics (3) as an ODE (only the steady-state condition (4));
uniqueness of the experimental steady state for `ε ≠ 0`; Lemma 6 (not needed); Lemma 9 as a
separate statement; the explicit matrix and determinant formula of Lemma 8 (the determinant
`(2 − s)/s` appears inside `steadyBranch_deriv`); the `t = √a`, `u = √(a + 4)` polynomials of
App. C; the bounds `4/3 < a* < 4` (85); the simulations of Section 8.

## Upstream

The branch existence uses Mathlib's `ContDiffAt.implicitFunction`. Nothing else general was
needed.
