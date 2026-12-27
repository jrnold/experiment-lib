/-
Index of Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets and Paced
Auctions" (arXiv:2406.15522v3), by the paper's numbering. The main text numbers definitions,
assumptions, lemmas, theorems, and corollaries separately, and the e-companion restarts each with
the prefix EC. `docs/notes/liao-kroer-inference-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Economics.Market.BudgetSplit
public import ExperimentLib.Economics.Market.ObservedFisher
public import ExperimentLib.Meta.ResultsIndex
public import ExperimentLib.Papers.LiaoKroerInference.Consistency
public import ExperimentLib.Papers.LiaoKroerInference.OneBuyer
public import ExperimentLib.Papers.LiaoKroerInference.SampleExamples
public import ExperimentLib.Papers.LiaoKroerInference.SmoothnessCounterexample
public import ExperimentLib.Papers.LiaoKroerInference.UniformExample

@[expose] public section

namespace ExperimentLib
namespace LiaoKroerInference
namespace Paper

open ExperimentLib.ResultsIndex ExperimentLib.Economics

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Statistical Inference and A/B Testing in Fisher Markets and Paced Auctions"
  authors := ["Luofeng Liao", "Christian Kroer"]
  arxiv := "2406.15522"
  arxivVersion := 3
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := []
  note := "docs/notes/liao-kroer-inference-proof-check.md"
  folders := ["ExperimentLib/Papers/LiaoKroerInference"]
  source := .latex

/-! ### Setting -/

/-- The dual objective `H(β) = ∫ max_i βᵢ vᵢ dμ − ∑ᵢ bᵢ log βᵢ`. The sample version `H_t` is the
same function for the empirical measure. -/
@[paper_result "Section 2 (standing setup)" (verdict := asStated) (scope := definition)]
alias dual_objective := dualObjective

/-- Definition 1 (limit LFM), by demands: feasible shares, free unsold items, and bundles that
maximize value over all nonnegative bounded bundles within budget. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1 := Continuum.IsEquilibrium
/-- Definition 1 by first-order conditions, the form used by the later results: for bounded
values with positive means, `(x, p)` is an equilibrium iff some multipliers `β` satisfy
`IsLimitLFM` and `p = max_i βᵢ vᵢ`. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1_iff := isEquilibrium_iff_isLimitLFM
/-- Such an equilibrium exists (Gao and Kroer, cited by the paper). -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1_exists := exists_isLimitLFM

/-- Definition 2 (finite LFM). The paper prints the prices as a vector of `ℝⁿ₊₊`; there is one
nonnegative price per item. -/
@[paper_result "Definition 2" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_2 := IsObservedLFM
/-- The finite market is a market on a measure space, for `σ` times the counting measure. -/
@[paper_result "Definition 2" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_2_iff := isObservedLFM_iff_isLimitLFM

/-- Definition 3 (limit FPPE), with the paper's "for all items" read as almost everywhere. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := IsLimitFPPE
/-- A limit FPPE exists for bounded values and positive budgets (cited by the paper). -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3_exists := exists_isLimitFPPE
/-- Its multipliers are unique, as the definition says. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3_unique := IsLimitFPPE.beta_unique

/-- Definition 4 (finite FPPE). -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4 := IsObservedFPPE
/-- The finite FPPE is the limit FPPE of `σ` times the counting measure. -/
@[paper_result "Definition 4" (verdict := asStated) (scope := definition)]
alias def_4_iff := isObservedFPPE_iff_isLimitFPPE

/-- Assumption 1 (SMO): the mean highest bid is `C²` near `β`. -/
@[paper_result "Assumption 1" (verdict := asStated) (scope := definition)]
alias assumption_1 := SMO

/-- Assumption 2 (SCS): every unpaced buyer has budget left over. -/
@[paper_result "Assumption 2" (verdict := asStated) (scope := definition)]
alias assumption_2 := SCS

/-- The normalization of E-Companion B: budgets sum to one and mean values are one. -/
@[paper_result "Normalization (E-Companion B)" (verdict := asStated) (scope := definition)]
alias normalization := IsNormalized
/-- Under it, and already when mean values lie in `[1/2, 2]`, the multipliers lie in the box
`C = ∏ [bᵢ/2, 2]`. -/
@[paper_result "Normalization (E-Companion B)" (verdict := asStated) (scope := definition)]
alias normalization_box := Economics.IsLimitLFM.mem_lfmBox

/-! ### Deterministic results -/

/-- Equation (17): `µ̄ᵢ + δᵢ = bᵢ/βᵢ` at a limit FPPE. -/
@[paper_result "Equation (17)" (verdict := asStated) (scope := cited)]
alias eq_17 := IsLimitFPPE.utility_eq_div

/-- Lemma 1: if `H` is `C²` near `β*`, then `∇H(β*) = −δ*` and `∇²H(β*) β* = (bᵢ/βᵢ*)ᵢ`. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := gradient_and_hessian

/-- Theorem 15(iii) as printed counts ties between losing bidders. With values `(2, 1, 1)` and
`β = (1, 1, 1)`, `H` is differentiable and the gap is positive, but buyers 2 and 3 tie. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15_counterexample := tieBelowTop_counterexample
/-- On an item worth 0 to everybody, `H` is differentiable and the gap is 0, so (i) does not imply
(ii) without excluding such items. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15_counterexample_worthless := worthlessItem_counterexample
/-- Theorem 15, corrected: with ties counted only at the highest bid, and items almost surely worth
something to somebody, the three conditions are equivalent and `∇f̄(β) = E[∇f(θ, β)]`. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15 := tfae_differentiableAt

/-- Theorem 16(i) is false as printed: here `E[1/bidgap]` is finite at `β = (1, 1)`, and `H` is not
differentiable in any neighborhood. Theorem EC.1 is the correct statement. Parts (ii) and (iii) are
not formalized. -/
@[paper_result "Theorem 16" (verdict := falseCounterexample) (severity := minor)]
alias thm_16_counterexample := gapInverse_counterexample

/-- Theorem EC.1: `H` differentiable near `β` and `E[1/bidgap(β, θ)] < ∞` give `∇²f̄(β) = 0` and
`∇²H(β) = Diag(bᵢ/βᵢ²)`. It holds at every positive `β`. -/
@[paper_result "Theorem EC.1" (verdict := asStated)]
alias thm_EC_1 := twice_differentiable

/-- Example EC.1: with finitely many value profiles and no ties, the bid gap is bounded below, so
`E[1/bidgap]` is finite. -/
@[paper_result "Example EC.1" (verdict := asStated)]
alias example_EC_1 := exists_le_bidGap_of_finite_values

/-- Example EC.2: at `β = (1, 4)` the mean highest bid is `7/4`; the printed branch gives `11`. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_counterexample := uniformExample_counterexample
/-- Example EC.2, corrected: `f̄(β) = (5/12) β₂ + β₁²/(3β₂)` for `β₂ ≥ 2β₁`. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2 := uniformExample_of_two_mul_le
/-- Example EC.2, middle region, as printed: `f̄(β) = (β₁ + β₂)/3`. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_middle := uniformExample_between
/-- Example EC.2, corrected second derivatives for `β₂ > 2β₁`: `2/(3β₂)`, `−2β₁/(3β₂²)`, and
`2β₁²/(3β₂³)`. The paper prints these with the buyers exchanged. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_hessian := uniformExample_hessian

/-- Lemma EC.1, first bullet: at distance exactly `bidgap/v̄` the winner can change. -/
@[paper_result "Lemma EC.1" (verdict := corrected) (severity := minor)]
alias lemma_EC_1_counterexample := winnerChange_counterexample
/-- Lemma EC.1, first bullet, corrected: within distance less than `bidgap/(2v̄)` the only
subgradient is the gradient at `β`. -/
@[paper_result "Lemma EC.1" (verdict := corrected) (severity := minor)]
alias lemma_EC_1_constant := IsTopBidSubgradient.eq_topBidGrad
/-- Lemma EC.1, second bullet, as printed:
`‖G(β') − G(β)‖₂ ≤ 6v̄² ‖β' − β‖₂ / bidgap(β, θ)`, for any choice of subgradients. -/
@[paper_result "Lemma EC.1" (verdict := corrected) (severity := minor)]
alias lemma_EC_1_lipschitz := IsTopBidSubgradient.norm_sub_le

/-- Section B.1: scaling each buyer's values leaves allocation and prices alone. -/
@[paper_result "Section B.1 (scale invariance of LFM)" (verdict := asStated)]
alias sec_B_1_value := IsLimitLFM.scale_value
/-- Section B.1: budgets times `α₁` and supply times `α₂` scale prices by `α₁/α₂`. -/
@[paper_result "Section B.1 (scale invariance of LFM)" (verdict := asStated)]
alias sec_B_1_budget_supply := IsLimitLFM.scale_budget_supply
/-- Section B.1 for the finite market: scaling values. -/
@[paper_result "Section B.1 (scale invariance of LFM)" (verdict := asStated)]
alias sec_B_1_value_observed := IsObservedLFM.scale_value
/-- Section B.1 for the finite market: scaling budgets and supply. -/
@[paper_result "Section B.1 (scale invariance of LFM)" (verdict := asStated)]
alias sec_B_1_budget_supply_observed := IsObservedLFM.scale_budget_supply

/-- Section E.1: budgets and supply times `α` leave the limit FPPE alone. -/
@[paper_result "Section E.1 (scale invariance of FPPE)" (verdict := asStated)]
alias sec_E_1 := isLimitFPPE_scale_iff
/-- Section E.1 for the finite FPPE. -/
@[paper_result "Section E.1 (scale invariance of FPPE)" (verdict := asStated)]
alias sec_E_1_observed := isObservedFPPE_scale_budget_supply

/-- Lemma EC.5: `H` is `(2n + v̄)`-Lipschitz on `C` in the sup norm. It is stated for any
probability measure, so it covers `H_t`. -/
@[paper_result "Lemma EC.5" (verdict := asStated)]
alias lemma_EC_5_lipschitz := abs_dualObjective_sub_le
/-- Lemma EC.5: `H` is `(v̄ + 2√n)`-Lipschitz on `C` in the Euclidean norm. -/
@[paper_result "Lemma EC.5" (verdict := asStated)]
alias lemma_EC_5_lipschitz_l2 := abs_dualObjective_sub_le_sqrt
/-- Lemma EC.5: `H` is `(b̲/4)`-strongly convex on `C` in the sup norm. -/
@[paper_result "Lemma EC.5" (verdict := asStated)]
alias lemma_EC_5_strongly_convex := strongConvexOn_dualObjective

/-- Claim EC.1, for any set `X` within `ν` of every point of `S` that contains `β*`. -/
@[paper_result "Claim EC.1" (verdict := asStated)]
alias claim_EC_1 := inclusion_of_net
/-- Claim EC.2, for `S = C ∩ {H ≤ H* + a}` and any `a > ε`. -/
@[paper_result "Claim EC.2" (verdict := asStated)]
alias claim_EC_2 := inclusion_of_sublevel

/-! ### The A/B test -/

/-- Section 4.4's estimator `REV^γ(1) − REV^γ(0)`, with revenue `σ ∑ p` at the printed supplies
`π/t₁` and `(1 − π)/t₀`: with one buyer and no treatment effect it is `(2π − 1)/2` for every
sample. -/
@[paper_result "Section 4.4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias sec_4_4_counterexample := printedEstimator_ne_effect
/-- At `π = 1/2` the printed estimator returns half of a nonzero effect. -/
@[paper_result "Section 4.4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias sec_4_4_counterexample_half := printedEstimator_ne_effect_half
/-- The repair divides each arm by its share. Here for arms that hold an exact share of every item:
`REV₁/π − REV₀/(1 − π)` equals the effect. -/
@[paper_result "Section 4.4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias sec_4_4 := budgetSplit_estimator_eq_global
/-- With randomized items and the printed supplies, `REV^γ(1) − REV^γ(0)` converges almost surely to
`π REV*(1) − (1 − π) REV*(0)`, and `REV^γ(1)/π − REV^γ(0)/(1 − π)` to the effect. -/
@[paper_result "Section 4.4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias sec_4_4_limits := IsBudgetSplitSample.ae_tendsto_estimators

/-! ### Finite samples -/

/-- Theorem 2 needs the normalization of E-Companion B, which its statement omits: with one buyer
whose values are scaled down, the printed bound fails in every sample, for any constant. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_counterexample := nashWelfare_normalization_counterexample
/-- Theorem 2 for a normalized market, in the printed form with `O(1) = 8`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2 := nashWelfare_concentration_printed
/-- Theorem 2 with the explicit bound that the proof gives. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_explicit := nashWelfare_concentration

/-- Theorem 3 for a normalized market (the statement omits this), with `O(1) = 512` and
probability `1 - α` in place of `1 - 2α`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3 := approxMin_containment

/-- Corollary 1 as printed fails for every hidden constant: Equation (9) can hold with `t = 1`, and
`H(β^γ) ≤ H(β*) + ε` then has probability at most `1/2` where `4/5` is claimed. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1_counterexample := multiplier_concentration_counterexample
/-- Corollary 1 holds with the additional condition `t ≥ 2 v̄² log(2n/α)`. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1 := multiplier_concentration

/-- Corollary 2 as printed fails in the same market. -/
@[paper_result "Corollary 2" (verdict := corrected) (severity := minor)]
alias cor_2_counterexample := multiplier_concentration_counterexample
/-- Corollary 2 holds with the additional condition `t ≥ 2 v̄² log(2n/α)`. -/
@[paper_result "Corollary 2" (verdict := corrected) (severity := minor)]
alias cor_2 := multiplier_concentration

/-- Section 3.3: observed log Nash welfare is biased downward. -/
@[paper_result "Section 3.3 (negative bias of NSW)" (verdict := asStated)]
alias sec_3_3_bias := integral_sampleNashWelfare_le
/-- Section 3.3: its mean is monotone in the number of items. -/
@[paper_result "Section 3.3 (negative bias of NSW)" (verdict := asStated)]
alias sec_3_3_monotone := integral_sampleNashWelfare_mono

/-- Theorem 9's revenue bound is not uniform over markets as printed: for one buyer it shrinks with
the budget and the error does not. The proof uses `∑ᵢ bᵢ = 1`, which Section 4 does not state. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_counterexample := revenueRate_counterexample
/-- Theorem 9 for the multipliers, sharper: `E ‖β^γ - β*‖₂² ≤ v̄² / (b̲² t)`, with no logarithm, no
dimension, and no normalization. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_beta := IsLimitFPPE.lintegral_sum_sq_sub_le
/-- Theorem 9 for revenue: `E (REV^γ - REV*)² ≤ 2 v̄² (v̄²/b̲² + 1) / t`. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_revenue := IsLimitFPPE.lintegral_revenue_sub_sq_le

/-- Lemma EC.4: (i) `P(β^γ ∈ C) ≥ 1 − η` for `t ≥ 2 v̄² log(2n/η)`, through the event that average
values lie in `[1/2, 2]`. -/
@[paper_result "Lemma EC.4" (verdict := asStated)]
alias lemma_EC_4_i := one_sub_le_measureReal_mem_lfmBox
/-- Lemma EC.4: (ii) `β^γ ∈ C` for all large `t`, almost surely. -/
@[paper_result "Lemma EC.4" (verdict := asStated)]
alias lemma_EC_4_ii := ae_eventually_mem_lfmBox

/-! ### Consistency -/

/-- Theorem 1: strong consistency of `β^γ`, `u^γ`, and `NSW^γ` in the Fisher market. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1 := ae_tendsto_fisher
/-- Theorem 1 for approximate equilibria. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_approximate := ae_outerLimit_approxMin
/-- Theorem EC.4(i) and (ii): `NSW^γ`, `u^γ`, and `β^γ` converge almost surely. -/
@[paper_result "Theorem EC.4" (verdict := asStated)]
alias thm_EC_4 := ae_tendsto_fisher
/-- Theorem EC.4(iii): `limsup B^γ(ε_t) ⊆ B*(ε)` when `ε_t → ε`, with `B*(0) = {β*}`. -/
@[paper_result "Theorem EC.4" (verdict := asStated)]
alias thm_EC_4_iii := ae_outerLimit_approxMin

/-- Theorem 8: `β^γ → β*` and `REV^γ → REV*` almost surely in the pacing market. -/
@[paper_result "Theorem 8" (verdict := asStated)]
alias thm_8 := IsLimitFPPE.ae_tendsto

/-- Lemma EC.6: first and second moments of any subgradient selection at `β^γ`. The proof differs:
the printed one overlooks ties at `β^γ`, which are typical. -/
@[paper_result "Lemma EC.6" (verdict := asStated) (severity := minor)]
alias lemma_EC_6 := average_subgradient

/-! ### Witnesses -/

/-- Lemma 1 on one buyer with budget 2 and value 1. -/
@[paper_witness "Lemma 1"]
alias witness_lemma_1 := lemma_1_witness
/-- Claims EC.1 and EC.2 on one buyer with budget and value 1. -/
@[paper_witness "Claim EC.1" "Claim EC.2"]
alias witness_claims := claims_witness

/-- Theorems 2 and 3 and Corollaries 1 and 2 on one buyer with value 1 and 3000 items. -/
@[paper_witness "Theorem 2" "Theorem 3" "Corollary 1" "Corollary 2"]
alias witness_concentration := concentration_witness
/-- Theorem 9 on one buyer with values 0 and 1, for every sample size. -/
@[paper_witness "Theorem 9"]
alias witness_rate := rate_witness
/-- Section 3.3 on one buyer with value 1, for every sample size. -/
@[paper_witness "Section 3.3 (negative bias of NSW)"]
alias witness_bias := bias_witness

/-- Theorems 1, 8, and EC.4 and Lemma EC.4 on one buyer with random values. -/
@[paper_witness "Theorem 1" "Theorem EC.4" "Theorem 8" "Lemma EC.4"]
alias witness_consistency := consistency_witness
/-- Lemma EC.6 in the same market. -/
@[paper_witness "Lemma EC.6"]
alias witness_EC_6 := average_subgradient_witness
/-- Section 4.4 without a treatment effect: the printed estimator converges to `2π − 1`. -/
@[paper_witness "Section 4.4 (budget-split design)"]
alias witness_sec_4_4 := budgetSplit_witness

/-! ### Not formalized -/

/-- Not proved yet. The CLT for Nash social welfare. -/
paper_not_formalized "Theorem 4" (severity := nit)

/-- Not proved yet. The CLT for multipliers and utilities. -/
paper_not_formalized "Theorem 5" (severity := nit)

/-- The perturbed supplies `(1 + αᵀg) s` of the minimax theorems. As printed they can be negative
for every small `α` when `g` is unbounded below (by hand); restrict to bounded `g`. -/
paper_not_formalized "Section 3.2.1 (perturbed supply)" (severity := minor) (scope := definition)

/-- Asymptotic minimaxity for LFM. PaperLib's local asymptotic minimax theorem needs a full-rank
target in a locally asymptotically normal experiment. Missing are local asymptotic normality of the
perturbed supply, the derivative of `β*_{α,g}` in `α`, the supremum over submodels, and singular
limits. -/
paper_not_formalized "Theorem 6" (severity := minor)

/-- Not proved yet. Coverage of the interval for Nash social welfare; it needs a positive variance.
-/
paper_not_formalized "Theorem 7" (severity := remark)

/-- Not proved yet. The CLT for FPPE. -/
paper_not_formalized "Theorem 10"

/-- Not proved yet. The CLT for FPPE utilities and leftover budgets. -/
paper_not_formalized "Corollary 3"

/-- The minimax bound for pacing multipliers; see Theorem 6. -/
paper_not_formalized "Section 4.2.2 (minimax bound for beta)" (severity := minor)

/-- Asymptotic minimaxity for FPPE revenue; see Theorem 6. The constraints `β ≤ 1` add the
derivative of a constrained minimizer. -/
paper_not_formalized "Theorem 11" (severity := minor)

/-- Not proved yet. The plug-in variance estimators. -/
paper_not_formalized "Equations (22) to (25) (plug-in estimators)" (scope := definition)

/-- Not proved yet. Consistency of the plug-in variance estimators. -/
paper_not_formalized "Theorem 12"

/-- Not proved yet. The confidence region for the multipliers uses the chi-square quantile as its
radius. -/
paper_not_formalized "Equation (26)" (severity := moderate)

/-- Not proved yet. The Hessian-free variance estimators. -/
paper_not_formalized "Section 4.3.1 (Hessian-free estimators)" (scope := definition)

/-- Not proved yet. Consistency of the Hessian-free variance estimators. -/
paper_not_formalized "Theorem 13"

/-- Not proved yet. The CLT for the A/B estimator, false for the printed estimator. -/
paper_not_formalized "Theorem 14" (severity := major)

/-- Not proved yet. The A/B confidence interval lacks a square root and `1/√t`. -/
paper_not_formalized "Equation (29)" (severity := major)

/-- Second-order differentiability for linear values on `[0, 1]`. An explicit calculation with the
breakpoints of an upper envelope; nothing else in the paper uses it. -/
paper_not_formalized "Theorem EC.2"

/-- The angular density of the values, used only by Theorem EC.3. -/
paper_not_formalized "Definition EC.1" (scope := definition)

/-- Second-order differentiability for smoothly distributed angles. It needs differentiation of an
integral over a moving cone. Two of the examples after it have the wrong power (checked by
quadrature). -/
paper_not_formalized "Theorem EC.3" (severity := minor)

/-- A cited fact on differentiability of convex functions. -/
paper_not_formalized "Remark EC.1" (scope := cited)

/-- Commentary. -/
paper_not_formalized "Remark EC.2" (scope := noClaim)

/-- A step of Theorem EC.2. -/
paper_not_formalized "Lemma EC.2"

/-- Adapted from Wang (1985). -/
paper_not_formalized "Lemma EC.3" (scope := cited)

/-- Commentary. -/
paper_not_formalized "Remark EC.3" (scope := noClaim)

/-- The Hessian as integrals over the tie sets; see Theorem EC.3. -/
paper_not_formalized "Section A.3 (closed-form Hessian)"

/-- Epi-convergence. -/
paper_not_formalized "Definition EC.2" (scope := definition)

/-- Quoted definition. -/
paper_not_formalized "Definition EC.3" (scope := definition)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.7" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.8" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.9" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.10" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.11" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.12" (scope := cited)

/-- Commentary. -/
paper_not_formalized "Remark EC.4" (scope := noClaim)

/-- Commentary. -/
paper_not_formalized "Remark EC.5" (scope := noClaim)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.14" (scope := cited)

/-- Quoted definition. -/
paper_not_formalized "Definition EC.4" (scope := definition)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.15" (severity := nit) (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.16" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.17" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.18" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.19" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.20" (scope := cited)

/-- Quoted. The proofs here do not use it. -/
paper_not_formalized "Lemma EC.21" (scope := cited)

/-- Not proved yet. Consistency of the numerical-difference Hessian. -/
paper_not_formalized "Lemma EC.13"

/-- The Donsker property of three function classes. The proofs here use convexity instead. -/
paper_not_formalized "Lemma EC.22" (severity := nit)

/-- Not proved yet. The CLT for leftover budgets. -/
paper_not_formalized "Corollary EC.1"

/-- Not proved yet. Unpaced buyers are identified. -/
paper_not_formalized "Lemma EC.23"

/-- Not proved yet. A CLT with a binomial number of items. -/
paper_not_formalized "Lemma EC.24" (severity := nit)

/-- Not proved yet. A pseudo-inverse identity. -/
paper_not_formalized "Lemma EC.25"

end Paper
end LiaoKroerInference
end ExperimentLib
