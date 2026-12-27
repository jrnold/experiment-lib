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
public import ExperimentLib.Papers.LiaoKroerInference.LemmaExamples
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

/-- Theorem 15(iii) as printed counts ties between losing bidders. With values `(2, 1, 1)` on every
item of `[0, 1]` (Lebesgue measure, no atoms) and `β = (1, 1, 1)`, `H` is differentiable and the gap
is positive, but buyers 2 and 3 tie on every item. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15_counterexample := tieBelowTop_counterexample
/-- Both buyers have a positive mean value, half of the items of `[0, 1]` are worth 0 to both, and
`H` is differentiable at `β = (1, 1)`; the gap is 0 on that half. So (i) does not imply (ii) without
excluding worthless items, which the paper's setup allows. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15_counterexample_worthless := worthlessItem_counterexample
/-- Theorem 15, corrected: with ties counted only at the highest bid, and items almost surely worth
something to somebody, the three conditions are equivalent and `∇f̄(β) = E[∇f(θ, β)]`. -/
@[paper_result "Theorem 15" (verdict := corrected) (severity := minor)]
alias thm_15 := tfae_differentiableAt

/-- Theorem 16(i) is false as printed: here the supply has no atoms, `E[1/bidgap]` is finite at
`β = (1, 1)`, and `H` is not differentiable in any neighborhood. Theorem EC.1, a
separate label, assumes more and concludes less, so it does not repair the `C²` claim. Parts (ii)
and (iii) are not formalized. -/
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
/-- Example EC.2, corrected: `f̄(β) = (5/12) β₁ + β₂²/(3β₁)` for `β₁ ≥ 2β₂`. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_third := uniformExample_of_le_half
/-- Example EC.2, middle region, as printed: `f̄(β) = (β₁ + β₂)/3`. -/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_middle := uniformExample_between
/-- Example EC.2, corrected second derivatives for `β₂ > 2β₁`: `2/(3β₂)`, `−2β₁/(3β₂²)`, and
`2β₁²/(3β₂³)`. The paper prints these with the buyers exchanged. Not formalized: the example's
claims on where `E[1/bidgap]` is finite, and that `f̄` is not twice differentiable on the two rays.
-/
@[paper_result "Example EC.2" (verdict := corrected) (severity := minor)]
alias example_EC_2_hessian := uniformExample_hessian

/-- Lemma EC.1, first bullet, fails at distance `bidgap/v̄` or less. Items are uniform on the unit
square, so there are no atoms and `H` is differentiable at every positive `β`. For `β = (2, 1)` and
`β' = (1, 2)` the winner changes on a set of items of positive measure. -/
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
/-- Theorem 2 for a normalized market, in the printed form with `O(1) = 8`. The event is not shown
to be measurable, so its probability is an outer probability. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2 := nashWelfare_concentration_printed
/-- Theorem 2 with the explicit bound that the proof gives, for the outer probability. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_explicit := nashWelfare_concentration

/-- Theorem 3 for a normalized market (the statement omits this), with `O(1) = 512` and
probability `1 - α` in place of `1 - 2α`. The event is not shown to be measurable, so its
probability is an outer probability. That the statement fails without the normalization is shown by
hand in the note, not in Lean. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3 := approxMin_containment

/-- Corollary 1 as printed fails for every hidden constant: Equation (9) can hold with `t = 1`, and
`H(β^γ) ≤ H(β*) + ε` then has probability at most `1/2` where `4/5` is claimed. The tolerance is `ε
= 1000`, so large that Equation (9) asks for almost no items. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1_counterexample := multiplier_concentration_counterexample
/-- Corollary 1 holds in the normalized market of E-Companion B with the additional condition
`t ≥ 2 v̄² log(2n/α)`, for the outer probability. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1 := multiplier_concentration

/-- Corollary 2 as printed fails in the same market. -/
@[paper_result "Corollary 2" (verdict := corrected) (severity := minor)]
alias cor_2_counterexample := multiplier_concentration_counterexample
/-- Corollary 2 holds in the normalized market of E-Companion B with the additional condition
`t ≥ 2 v̄² log(2n/α)`, for the outer probability. -/
@[paper_result "Corollary 2" (verdict := corrected) (severity := minor)]
alias cor_2 := multiplier_concentration

/-- Section 3.3: observed log Nash welfare is biased downward. -/
@[paper_result "Section 3.3 (negative bias of NSW)" (verdict := asStated)]
alias sec_3_3_bias := integral_sampleNashWelfare_le
/-- Section 3.3: its mean is monotone in the number of items. -/
@[paper_result "Section 3.3 (negative bias of NSW)" (verdict := asStated)]
alias sec_3_3_monotone := integral_sampleNashWelfare_mono

/-- Theorem 9's revenue bound is not uniform over markets as printed: for one buyer it shrinks with
the budget and the error does not. The proof uses `∑ᵢ bᵢ = 1`, which Section 4 does not state. For
one fixed market the printed rate holds, with a constant that depends on the market. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_counterexample := revenueRate_counterexample
/-- Theorem 9 for the multipliers, sharper and for all sampled equilibria at once: an integrable
random variable with mean at most `v̄² / (b̲² t)` bounds `‖β^γ - β*‖₂²`, with no logarithm, no
dimension, and no normalization. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_beta_dominated := IsLimitFPPE.exists_integrable_sum_sq_sub_le
/-- Theorem 9 for revenue in the same form, with mean at most `2 v̄² (v̄²/b̲² + 1) / t`. -/
@[paper_result "Theorem 9" (verdict := corrected) (severity := minor)]
alias thm_9_revenue_dominated := IsLimitFPPE.exists_integrable_revenue_sub_sq_le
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

/-- Theorem 1: strong consistency of `β^γ`, `u^γ`, and `NSW^γ` in the Fisher market, for any
positive budgets. The normalization of E-Companion B is not needed. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1 := ae_tendsto_fisher
/-- Theorem 1 for approximate equilibria. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_approximate := ae_outerLimit_approxMin
/-- Theorem EC.4(i) and (ii): `NSW^γ`, `u^γ`, and `β^γ` converge almost surely, without the
normalization of E-Companion B. -/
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

/-! ### Limit laws in Fisher markets -/

/-- Theorem 4: `√t (NSW^γ − NSW*)` is asymptotically normal with variance `Var(p*)`. The statement
asks for SMO, which the proof does not use. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := nit)]
alias thm_4 := IsLimitLFM.tendstoInDistribution_nsw

/-- Theorem 5: `√t (β^γ − β*)` is asymptotically normal. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := nit)]
alias thm_5_beta := IsLimitLFM.tendstoInDistribution_multipliers

/-- Theorem 5: `√t (u^γ − u*)` is asymptotically normal. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := nit)]
alias thm_5_utility := IsLimitLFM.tendstoInDistribution_utility

/-- Theorem 5: the covariance of the multipliers is `𝓗⁻¹ cov(µ*) 𝓗⁻¹`. -/
@[paper_result "Theorem 5" (verdict := asStated) (severity := nit)]
alias thm_5_covariance := multiplierVar_univ

/-- Theorem 7: the sample variance of the prices is consistent at any consistent multipliers. -/
@[paper_result "Theorem 7" (verdict := conditional) (severity := remark)]
alias thm_7_variance := tendstoInMeasure_priceVarHat

/-- Theorem 7: the sample variance of the equilibrium prices of the sampled markets is
consistent. -/
@[paper_result "Theorem 7" (verdict := conditional) (severity := remark)]
alias thm_7_variance_equilibrium := IsLimitLFM.tendstoInMeasure_priceVarHat

/-- Theorem 7: the interval for Nash social welfare has limiting coverage `1 − α`, provided the
limit price is not constant, a hypothesis that the statement omits. -/
@[paper_result "Theorem 7" (verdict := conditional) (severity := remark)]
alias thm_7 := IsLimitLFM.tendsto_coverage_nsw

/-! ### Limit laws in pacing markets -/

/-- Theorem 10: the multipliers are asymptotically linear with influence function `D_β`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_beta_expansion := IsLimitFPPE.isAsymptoticallyLinear

/-- Theorem 10: revenue is asymptotically linear with influence function `D_REV`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_revenue_expansion := IsLimitFPPE.isAsymptoticallyLinear_revenue

/-- Theorem 10: `√t (β^γ − β*)` is asymptotically normal with covariance `E[D_β D_β']`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_beta := IsLimitFPPE.tendstoInDistribution_pacing

/-- Theorem 10: `√t (REV^γ − REV*)` is asymptotically normal with variance `E[D_REV²]`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_revenue := IsLimitFPPE.tendstoInDistribution_revenue

/-- Theorem 10: `Σ_β = (𝓗_B)⁺ cov(µ*) (𝓗_B)⁺`. -/
@[paper_result "Theorem 10" (verdict := asStated)]
alias thm_10_covariance := multiplierVar_eq

/-- Corollary 3: the paced buyers are identified with probability tending to one. Any threshold `0 ≤
ε_t → 0` works. -/
@[paper_result "Corollary 3" (verdict := asStated)]
alias cor_3 := IsLimitFPPE.tendsto_prob_pacedHat

/-- Corollary EC.1: the limit law of the utilities `bᵢ/βᵢ`. -/
@[paper_result "Corollary EC.1" (verdict := asStated)]
alias cor_EC_1_utility := IsLimitFPPE.tendstoInDistribution_utility

/-- Corollary EC.1: the limit law of the leftover budgets, assumed measurable because tied buyers
can share an item in several ways. -/
@[paper_result "Corollary EC.1" (verdict := asStated)]
alias cor_EC_1_leftover := IsLimitFPPE.tendstoInDistribution_leftover

/-- Corollary EC.1: the limit law of Nash social welfare. -/
@[paper_result "Corollary EC.1" (verdict := asStated)]
alias cor_EC_1_nsw := IsLimitFPPE.tendstoInDistribution_nsw

/-- Lemma EC.23: `P(βᵢ^γ = 1) → 1` for an unpaced buyer. -/
@[paper_result "Lemma EC.23" (verdict := asStated)]
alias lemma_EC_23_unpaced := IsLimitFPPE.tendsto_prob_unpaced

/-- Lemma EC.23: `P(δᵢ^γ = 0) → 1` for a paced buyer. -/
@[paper_result "Lemma EC.23" (verdict := asStated)]
alias lemma_EC_23_leftover := IsLimitFPPE.tendsto_prob_leftover

/-! ### Variance estimation -/

/-- The estimated set of paced buyers, `βᵢ^γ < 1 − ε_t`. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_paced := pacedHat

/-- The numerical-difference Hessian of `H_t`. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_hessian := hessianHat

/-- The estimate `(P̂ 𝓗̂ P̂)⁺`. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_pinv := pinvHat

/-- The plug-in covariance of the multipliers, from the estimated influence function. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_beta := multiplierVarHat

/-- It is the sandwich `(P̂ 𝓗̂ P̂)⁺ Ω̂ (P̂ 𝓗̂ P̂)⁺`. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_beta_sandwich := multiplierVarHat_pinvHat

/-- The plug-in variance of revenue. -/
@[paper_result "Equations (22) to (25) (plug-in estimators)" (verdict := asStated)
  (scope := definition)]
alias eq_22_25_revenue := revenueVarHat

/-- Lemma EC.13, for criteria that are Lipschitz near `β₀`, as in Lemma EC.12. The nonsingular
Hessian and the limit law that the paper assumes are not needed. -/
@[paper_result "Lemma EC.13" (verdict := asStated)]
alias lemma_EC_13 :=
  ExperimentLib.Statistics.Asymptotics.tendstoInMeasure_secondDifference_of_equicontinuity

/-- Lemma EC.13 for the sampled dual objective. -/
@[paper_result "Lemma EC.13" (verdict := asStated)]
alias lemma_EC_13_market := IsLimitFPPE.tendstoInMeasure_hessianHat

/-- Theorem 12: `Σ̂_β → Σ_β` in probability. -/
@[paper_result "Theorem 12" (verdict := asStated)]
alias thm_12_beta := IsLimitFPPE.tendstoInMeasure_multiplierVarHat

/-- Theorem 12: `σ̂²_REV → σ²_REV` in probability. -/
@[paper_result "Theorem 12" (verdict := asStated)]
alias thm_12_revenue := IsLimitFPPE.tendstoInMeasure_revenueVarHat

/-- Equation (26) as printed uses the `χ²` quantile `q` as the radius. For one paced buyer the
limiting coverage is then not `1 − α`; with radius `√q` it is. -/
@[paper_result "Equation (26)" (verdict := corrected) (severity := moderate)]
alias eq_26_counterexample := region_counterexample

/-- With every buyer paced, the printed region has limiting coverage `P(χ²_n ≤ q²)`, which is `1 −
α` only if `q = 1`. -/
@[paper_result "Equation (26)" (verdict := corrected) (severity := moderate)]
alias eq_26_printed := IsLimitFPPE.tendsto_coverage_region_quantile

/-- Equation (26), corrected: with radius `√q`, for `q` the quantile of `χ²_k` with `k` the number
of paced buyers, the region has limiting coverage `1 − α`. It needs `Σ_β` nonsingular on the paced
buyers. -/
@[paper_result "Equation (26)" (verdict := corrected) (severity := moderate)]
alias eq_26_beta := IsLimitFPPE.tendsto_coverage_region_sqrt

/-- The interval for revenue has limiting coverage `1 − α` when `σ²_REV > 0`, for any consistent
variance estimator. -/
@[paper_result "Equation (26)" (verdict := corrected) (severity := moderate)]
alias eq_26_revenue := IsLimitFPPE.tendsto_coverage_revenue

/-- The interval for revenue with the paper's plug-in variance has limiting coverage `1 − α` when
`σ²_REV > 0`. -/
@[paper_result "Equation (26)" (verdict := corrected) (severity := moderate)]
alias eq_26_revenue_plugin := IsLimitFPPE.tendsto_coverage_revenue_plugin

/-- The price less the part paid by paced buyers. -/
@[paper_result "Section 4.3.1 (Hessian-free estimators)" (verdict := asStated)
  (scope := definition)]
alias sec_4_3_1_price := unpacedPrice

/-- The Hessian-free variance of revenue. -/
@[paper_result "Section 4.3.1 (Hessian-free estimators)" (verdict := asStated)
  (scope := definition)]
alias sec_4_3_1_revenue := simpleRevenueVarHat

/-- The Hessian-free covariance of the multipliers. -/
@[paper_result "Section 4.3.1 (Hessian-free estimators)" (verdict := asStated)
  (scope := definition)]
alias sec_4_3_1_beta := simpleMultiplierVarHat

/-- Theorem 13: with `E[1/bidgap] < ∞`, the closed form of `Σ_β`. -/
@[paper_result "Theorem 13" (verdict := asStated)]
alias thm_13_beta := integral_influence_mul_of_gap

/-- Theorem 13: with `E[1/bidgap] < ∞`, `σ²_REV` is the variance of the price less the part paid by
paced buyers. -/
@[paper_result "Theorem 13" (verdict := asStated)]
alias thm_13_revenue := IsLimitFPPE.integral_revenueInfluence_sq_of_gap

/-- Theorem 13: the Hessian-free variance of revenue is consistent for that closed form, with or
without the gap condition. -/
@[paper_result "Theorem 13" (verdict := asStated)]
alias thm_13_revenue_consistent := IsLimitFPPE.tendstoInMeasure_simpleRevenueVarHat

/-- Theorem 13: so is the Hessian-free covariance of the multipliers. -/
@[paper_result "Theorem 13" (verdict := asStated)]
alias thm_13_beta_consistent := IsLimitFPPE.tendstoInMeasure_simpleMultiplierVarHat

/-! ### Limit laws for the A/B test -/

/-- Theorem 14 as printed is false. In a one-buyer market with `π = 1/2`, `√t (REV^γ(1) − REV^γ(0) −
τ_REV)` is not bounded in probability, so it has no normal limit. -/
@[paper_result "Theorem 14" (verdict := corrected) (severity := major)]
alias thm_14_counterexample := effect_counterexample

/-- The same holds whenever `π REV*(1) − (1 − π) REV*(0) ≠ REV*(1) − REV*(0)`. -/
@[paper_result "Theorem 14" (verdict := corrected) (severity := major)]
alias thm_14_printed := IsBudgetSplitOutcome.not_boundedInProbability_printed

/-- Theorem 14, corrected: `REV^γ(1)/π − REV^γ(0)/(1 − π)` is asymptotically normal around `τ_REV`
with the printed variance. -/
@[paper_result "Theorem 14" (verdict := corrected) (severity := major)]
alias thm_14 := IsBudgetSplitOutcome.tendstoInDistribution_effect

/-- The printed half-width of Equation (29) lacks the square root and `1/√t`. Around the corrected
estimator `REV^γ(1)/π − REV^γ(0)/(1 − π)`, which is not the paper's center, its coverage tends to
one, and its width does not shrink. -/
@[paper_result "Equation (29)" (verdict := corrected) (severity := major)]
alias eq_29_printed := IsBudgetSplitOutcome.tendsto_coverage_printed_plugin

/-- Equation (29) exactly as printed, centered at `REV^γ(1) − REV^γ(0)`: its coverage tends to one
or to zero, according to whether the asymptotic bias of the center is below or above the limit
half-width. A bias equal to the half-width is not covered. -/
@[paper_result "Equation (29)" (verdict := corrected) (severity := major)]
alias eq_29_printed_center := IsBudgetSplitOutcome.tendsto_coverage_printed_center_plugin

/-- Equation (29) exactly as printed, in the one-buyer experiment of `thm_14_counterexample`: the
bias of the center is `1/4` and the limit half-width `z/2`, so the coverage tends to one for `z >
1/2` and to zero for `z < 1/2`. -/
@[paper_result "Equation (29)" (verdict := corrected) (severity := major)]
alias eq_29_counterexample := effect_interval_counterexample

/-- Equation (29), corrected: with half-width `z √((σ̂²(1)/π + σ̂²(0)/(1 − π))/t)` around the
corrected estimator, the coverage tends to `1 − α`. -/
@[paper_result "Equation (29)" (verdict := corrected) (severity := major)]
alias eq_29 := IsBudgetSplitOutcome.tendsto_coverage_effect_plugin

/-- The plug-in variance computed in each arm is consistent. -/
@[paper_result "Equation (29)" (verdict := corrected) (severity := major)]
alias eq_29_variance := IsBudgetSplitOutcome.tendstoInMeasure_armVarHat

/-- Lemma EC.24, first part: `√t (β^γ(w) − β^{lin,N}) → 0` in probability, with SMO, SCS, and
equilibria assumed for arm `w` only. -/
@[paper_result "Lemma EC.24" (verdict := asStated) (severity := nit)]
alias lemma_EC_24_arm := tendstoInMeasure_linearPacing_arm

/-- Lemma EC.24, second part: the linear approximations at `t₁` and at `⌊π t⌋` differ by
`o_P(1/√t)`. -/
@[paper_result "Lemma EC.24" (verdict := asStated) (severity := nit)]
alias lemma_EC_24_floor := tendstoInMeasure_linearPacing_floor

/-- Lemma EC.25: convergence in probability survives an independent binomial index. -/
@[paper_result "Lemma EC.25" (verdict := asStated)]
alias lemma_EC_25 := ExperimentLib.Statistics.Asymptotics.tendstoInMeasure_binomialIndex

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
/-- Theorem 9 on one buyer whose sampled multiplier varies with the sample. -/
@[paper_witness "Theorem 9"]
alias witness_varying_rate := varying_rate_witness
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

/-- Theorems 4, 5, and 7 on one buyer with values `1/2` and `3/2`. -/
@[paper_witness "Theorem 4" "Theorem 5" "Theorem 7"]
alias witness_fisher_limits := fisher_limit_witness
/-- Theorems 10, 12, and 13, Corollaries 3 and EC.1, and Lemma EC.23 on the same buyer, paced. -/
@[paper_witness "Theorem 10" "Theorem 12" "Theorem 13" "Corollary 3" "Corollary EC.1"
  "Lemma EC.23"]
alias witness_pacing_limits := pacing_limit_witness
/-- Lemma EC.23 and the leftover budgets of Corollary EC.1 on an unpaced buyer. -/
@[paper_witness "Lemma EC.23" "Corollary EC.1"]
alias witness_leftover_limits := leftover_limit_witness
/-- Equation (26) on the paced buyer. -/
@[paper_witness "Equation (26)"]
alias witness_eq_26 := region_counterexample
/-- Theorem 10 and the revenue interval of Equation (26) on an unpaced buyer, with a positive
revenue variance. -/
@[paper_witness "Theorem 10" "Theorem 12" "Equation (26)"]
alias witness_revenue_interval := revenue_interval_witness
/-- Theorem 14, Equation (29), and Lemma EC.24 on one buyer whose values are changed by the
treatment. -/
@[paper_witness "Theorem 14" "Equation (29)" "Lemma EC.24"]
alias witness_effect_limits := effect_limit_witness
/-- Lemma EC.13 on a quadratic criterion with a random slope. -/
@[paper_witness "Lemma EC.13"]
alias witness_EC_13 := numericalHessian_witness
/-- Lemma EC.25 on a sequence that shrinks at rate `1/n`. -/
@[paper_witness "Lemma EC.25"]
alias witness_EC_25 := binomialIndex_witness

/-! ### Not formalized -/

/-- The perturbed supplies `(1 + αᵀg) s` of the minimax theorems. As printed they can be negative
for every small `α` when `g` is unbounded below (by hand); restrict to bounded `g`. -/
paper_not_formalized "Section 3.2.1 (perturbed supply)" (severity := minor) (scope := definition)

/-- Asymptotic minimaxity for LFM. PaperLib's local asymptotic minimax theorem needs a full-rank
target in a locally asymptotically normal experiment. Missing are local asymptotic normality of the
perturbed supply, the derivative of `β*_{α,g}` in `α`, the supremum over submodels, and singular
limits. -/
paper_not_formalized "Theorem 6" (severity := minor)

/-- The minimax bound for pacing multipliers; see Theorem 6. -/
paper_not_formalized "Section 4.2.2 (minimax bound for beta)" (severity := minor)

/-- Asymptotic minimaxity for FPPE revenue; see Theorem 6. The constraints `β ≤ 1` add the
derivative of a constrained minimizer. -/
paper_not_formalized "Theorem 11" (severity := minor)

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

/-- The Donsker property of three function classes. The proofs here use convexity instead. -/
paper_not_formalized "Lemma EC.22" (severity := nit)

end Paper
end LiaoKroerInference
end ExperimentLib
