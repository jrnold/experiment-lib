# Proof check: Bright, Delarue & Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices" (arXiv:2205.02274)

Lean: `ExperimentLib/Papers/BrightDelarueLobel/` (namespace `ExperimentLib.BrightDelarueLobel`):
`ShadowPrices.lean` (the fluid-limit results), `FiniteSample.lean` (Corollary 2, 2026-12-13,
JRN-689), `Witness.lean` (a one-type market with contention), `Paper.lean` (the index). Built by the
`ExperimentLib.Papers.BrightDelarueLobel.+` glob. Sorry-free; the aliases use only `propext`,
`Classical.choice` and `Quot.sound`. Shared pieces:
`ExperimentLib/ForMathlib/Analysis/Convex/Supergradient.lean` (supergradients on `[0, 1]`) and
`ExperimentLib/ForMathlib/Probability/Distributions/Poisson.lean` (Lemma 5). No Python mirror: the
source had none; the witnesses check the main theorems on exact instances.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/Bright.lean`, `PriorWork/Witness/Bright.lean`, the supergradient part of
`PriorWork/Calculus.lean` and `poisson_mul_tsum` from `PriorWork/BrightSmooth.lean`, written
2026-12-11). Statements are unchanged; `poisson_mul_tsum` was renamed
`ProbabilityTheory.integral_natCast_mul_poissonMeasure`.

Source: arXiv v4 (14 Mar 2024, the latest on 2026-12-13); LaTeX in
`~/data/experiment-lib/papers/2205.02274/src/`. Published in Management Science
(2025), DOI 10.1287/mnsc.2022.01881. Licence: arXiv non-exclusive distribution license 1.0
(`formalPapers := .ineligible`). Theorems (1 to 11), propositions (1 to 8), corollaries (1, 2),
definitions (1 to 8), assumptions (1 to 3) and appendix lemmas (1 to 5) have separate counters.

## Summary

The fluid-limit comparisons are right and several hold more generally than printed. Theorem 9
does not need `ρ < 1/2`; Theorem 10 holds for any sign of `β`, though its condition (19) is
vacuous for `β ≤ 0`; Proposition 6 needs no differentiability; Assumption 2 is never used. One
typo after Theorem 8.

Findings:

1. **Theorem 9 holds at every `ρ ∈ (0, 1)` (remark; Lean).** The paper's proof (terms `T₁`, `T₂`)
   and the Lean proof use only `0 ≤ ρ < 1`, so SP+ never has more bias than RCT for `β ≤ 0`
   (`bias_spPlus_le_bias_rct`). The mirrored SP+ `(2ρ − 1)Δ̂_RCT + 2(1 − ρ)Δ̂_SP` reduces bias for
   `β ≥ 0` at every `ρ`, not only `ρ > 1/2` (`bias_spPlus'_le_bias_rct`). The paper's per-type step
   `aᵢ ≤ v̄ᵢ` is replaced by the aggregate `Δ̂_RCT ≤ Δ̂_SP`.
2. **Theorem 10's condition (19) is vacuous for `β ≤ 0` (remark; by hand, from Theorem 2).**
   Theorem 2 gives `Δ̂_RCT ≤ Δ ≤ a⁰ ⬝ β`, so (19) forces `Δ̂_RCT = Δ`. The theorem itself holds
   for any sign of `β` and any `ρ ∈ (0, 1)`; the mirrored condition `(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β`
   is the useful one (`bias_sp_le_bias_rct_of_cond'`).
3. **Proposition 6 and Theorem 8 need no differentiability (remark; Lean).**
   `delta_eq_integral_sp` assumes only an optimal dual at each `η`; there is no finiteness of
   breakpoints or sign consistency. It rests on `sub_eq_integral_of_supergradient`.
4. **Theorem 4 extends to one-sided `ρ` (remark; Lean).** For `β ≥ 0` it holds at every
   `ρ ∈ (0, 1/2]`, as Section 6.4 says, and for `β ≤ 0` at every `ρ ∈ [1/2, 1)`.
5. **Assumption 2 is never needed (remark).** Every statement holds for any optimal primal and
   any optimal dual.
6. **The text after Theorem 8 says `Δ̂_RCT = a^ρ ⬝ β` (nit).** That is `Δ̂_SP` (Proposition 5),
   as the proof in Appendix C.4.5 has it.
7. **Lemma 5 needs no integrability (remark; Lean).** `E[D f(D)] = λ E[f(D + 1)]` holds for every
   `f`, because Mathlib's integral is the weighted series and both sides are zero when it
   diverges.

A finding in the source formalization is withdrawn: its notes said Theorem 2 reads
`Δ̂_RCT ≥ |Δ|`, false for `β ≤ 0`. That came from an extracted text; v4 prints
`|Δ̂_RCT| ≥ |Δ|`, which is what `abs_delta_le_abs_rct` proves, so Theorem 2 is `asStated` here.

## What is formalized

The model is the path form of LP (2): demand types `I`, paths `P` and resources `R`, finite;
`Φ(d)` is the supremum over feasible flows (`Market.phi`). Attainment and strong duality are not
proved: an optimal primal (`IsOptimal`) and an optimal dual (`IsOptimalDual`) are hypotheses, as
the platform reports both. `Ψ`, `Δ`, `Δ̂_RCT`, `Δ̂_SP` and `Δ̂_SP+` are the fluid formulas
(Definition 3, Corollary 1, Propositions 2 and 5, Definition 7).

Proved: Proposition 1 (concavity and monotonicity; not piecewise linearity), weak duality and the
supergradient property of the shadow price, Proposition 2 at the experiment state, Theorem 2,
Proposition 6, Theorem 4, Proposition 7 (the counterexample, as `Witness.witness_bias_sp_gt_bias_rct`),
Theorem 8, Theorem 9, Theorem 10, Lemma 5, and Corollary 2 with Theorem 6's identity as a
hypothesis (below).

Not formalized: Theorem 1, Corollary 1 and Theorem 3 (fluid limits); Propositions 3 and 4 and
Theorem 5 (Two-LP and variance); Theorem 6 (`E[Δ̂^τ_SP] = Ψ'_τ(ρ)`; Lemma 5 is its Poisson step);
Theorem 7 (local linearity via integrality); Proposition 8 and Theorem 11; Appendix Lemmas 1 to
4; Assumption 1; the equivalence of the path and edge forms of (2) and (5); LP attainment and
strong duality.

**Corollary 2 (2026-12-13, JRN-689).** Statement (Section 6, "Finite-sample Performance",
after Theorem 6): if the finite-sample partial-treatment value function `Ψ_τ` is twice differentiable on `[0, 1]` with
`|Ψ''_τ(η)| ≤ M` for all `η ∈ [0, 1]`, then `|E[Δ̂^τ_SP] − Δ^τ| ≤ M/2`, where
`Δ^τ = Ψ_τ(1) − Ψ_τ(0)`. The paper gives no separate proof; it follows from Theorem 6,
`E[Δ̂^τ_SP] = Ψ'_τ(ρ)`.

*Before.* Tagged `paper_not_formalized`. The budget-splitting project had a derivative-form proof
(`PriorWork/BrightSmooth.lean`), but through that project's own sharper bound
`M (ρ² + (1 − ρ)²)/2` (`BudgetSplit/Corollary2.lean`), an unpublished result there, so it was not
moved. A Taylor bound from Mathlib (`taylor_mean_remainder_bound`) gives only `M`.

*Proof now* (`FiniteSample.lean`), via `Δ = ∫ Ψ'`, using nothing from budget-splitting:

1. `integral_deriv_eq_delta`: `∫₀¹ Ψ' = Ψ(1) − Ψ(0)`, from Mathlib's
   `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` (continuity on `[0, 1]` and a
   derivative on `(0, 1)`, both from `HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t`, plus integrability
   of `Ψ'`).
2. `abs_deriv_sub_le_of_second`: `|Ψ'(t) − Ψ'(ρ)| ≤ M |t − ρ|` on `[0, 1]`, from Mathlib's
   mean value theorem `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
3. `integral_abs_sub_le_half`: `∫₀¹ |t − ρ| dt ≤ 1/2` for `ρ ∈ [0, 1]` (split at `ρ`; the integral
   is `(ρ² + (1 − ρ)²)/2`, used only inside the proof).
4. `abs_deriv_sub_delta_le` (Lipschitz form): `Ψ'(ρ) − Δ = ∫₀¹ (Ψ'(ρ) − Ψ'(t)) dt`, so
   `|Ψ'(ρ) − Δ| ≤ M ∫₀¹ |t − ρ| ≤ M/2`. `abs_deriv_sub_delta_le_of_second` is the paper's form
   (`|Ψ''| ≤ M`; `Ψ'` is continuous on `[0, 1]` hence integrable, and `M ≥ 0` follows from the
   bound). `abs_spMean_sub_delta_le` adds the hypothesis `hSP : spMean = Ψ' ρ`, Theorem 6's
   conclusion, and gives `|spMean − Δ| ≤ M/2`.

`delta_eq_integral_sp` (Proposition 6) was not usable: it is about the fluid-limit `Ψ`, which is
piecewise linear, whereas Corollary 2 is about the smooth finite-sample `Ψ_τ`, which the library
does not define (Definition 6 is not formalized). The same identity `Δ = ∫ Ψ'` is therefore
proved from Mathlib's fundamental theorem of calculus for an abstract `Ψ`.

*Hypotheses.* "Twice differentiable on `[0, 1]`" is read with one-sided derivatives at the
endpoints (`HasDerivWithinAt … (Icc 0 1)`), weaker than the budget-splitting form, which asked for
two-sided derivatives on the closed interval. `ρ ∈ [0, 1]` is allowed, including the endpoints.

*Tag.* `paper_not_formalized` becomes `paper_result "Corollary 2" (verdict := conditional)`,
severity none, with aliases `cor_2` (`abs_spMean_sub_delta_le`), `cor_2_deriv`
(`abs_deriv_sub_delta_le_of_second`) and `cor_2_lipschitz` (`abs_deriv_sub_delta_le`).
`conditional`, not `asStated`: the expected estimator `E[Δ̂^τ_SP]` enters through Theorem 6's
identity as a hypothesis, and Theorem 6 (with the finite-sample model it needs) is not
formalized. The analytic step the corollary adds is proved in full. No finding: the `M/2` bound is
right.

## Upstream

- `sub_eq_integral_of_supergradient` and `antitoneOn_of_supergradient` are kept in
  `ForMathlib/Analysis/Convex/Supergradient.lean`: Mathlib has no supergradient or subgradient
  API for real functions, and its fundamental theorem of calculus needs a derivative. PaperLib's
  subgradient files (`Analysis/FunctionalEquation/AdditiveSubgradient.lean`, Lovász and spectral
  subdifferentials) are about other settings.
- Lemma 5 is kept in `ForMathlib/Probability/Distributions/Poisson.lean`: Mathlib has
  `poissonMeasure` and `integral_poissonMeasure` but not this identity, and PaperLib's Poisson
  files (moments, cumulants, large deviations) do not state it.
- Corollary 2 uses Mathlib only: the mean value theorem
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, the fundamental theorem of calculus
  `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, and
  `intervalIntegral.norm_integral_le_of_norm_le`. Nothing from the budget-splitting project.
