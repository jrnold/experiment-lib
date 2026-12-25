/-
Index of Liao and Kroer, "Statistical Inference and A/B Testing for First-Price Pacing
Equilibria" (arXiv:2301.02276v3; ICML 2023, PMLR 202), by the paper's numbering. Definitions,
facts, assumptions, lemmas, theorems, corollaries and remarks have separate counters numbered
through the appendix. `docs/notes/liao-kroer-proof-check.md` gives the verdicts.

Only non-asymptotic results are formalized, for a market with finitely many items
(`ExperimentLib.Economics.IsFPPE`, with each item's supply weight folded into the values, and
`IsObservedFPPE`, with the supply separate). A result the paper states for the limit market is
tagged `partialProof` when only this finite case is proved. The revenue estimator of Section 4 is
wrong as printed, and Theorems 4 and 5 fail with it.
Not formalized: the limit FPPE over a continuum of items, the CLTs and inference results
(Theorems 1 to 5, Corollary 1), the M-estimation and empirical-process lemmas (Lemmas 8 to 20),
FPPE existence, and the primal program of Lemma 2.
-/
module

public import ExperimentLib.Papers.LiaoKroer.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LiaoKroer
namespace Paper

open ExperimentLib.ResultsIndex ExperimentLib.Economics

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Statistical Inference and A/B Testing for First-Price Pacing Equilibria"
  authors := ["Luofeng Liao", "Christian Kroer"]
  arxiv := "2301.02276"
  arxivVersion := 3
  venue := some "ICML 2023 (PMLR 202)"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/liao-kroer-proof-check.md"
  folders := ["ExperimentLib/Papers/LiaoKroer"]
  source := .latex
  review := .rederivation

/-- Equation (1), for a finite market: the utility `uᵢ = µ̄ᵢ + δᵢ`. The paper defines it for the
limit market. -/
@[paper_result "Equation (1)" (verdict := partialProof) (scope := definition)]
alias eq_1 := utility

/-- Equation (2), for a finite market: `uᵢ = bᵢ/βᵢ` at an FPPE. The paper states it for the limit
market. -/
@[paper_result "Equation (2)" (verdict := partialProof) (scope := cited)]
alias eq_2_utility := utility_eq_div
/-- Equation (2), for a finite market: `(βᵢ − 1) δᵢ = 0` at an FPPE. -/
@[paper_result "Equation (2)" (verdict := partialProof) (scope := cited)]
alias eq_2_slackness := sub_one_mul_leftover

/-- Fact 1 (Conitzer et al. 2022, Theorem 2), for a finite market: each buyer's FPPE allocation
maximizes its quasi-linear utility over affordable bundles, without the constraint `y ≤ 1`. -/
@[paper_result "Fact 1" (verdict := partialProof) (severity := remark) (scope := cited)]
alias fact_1 := buyer_satisfaction

/-- Definition 2 (observed FPPE, informal), with the supply per item folded into the values. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := Economics.IsFPPE

/-- Definition 3 (observed FPPE, formal), with the supply per item folded into the values. -/
@[paper_result "Definition 3" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_3 := Economics.IsFPPE
/-- Definition 3 with the supply `σ` and the price `p` kept separate. The paper's first-price
condition prints `x_i` where it needs `v_i`. -/
@[paper_result "Definition 3" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_3_observed := IsObservedFPPE
/-- The two forms of Definition 3 agree when `σ > 0` and budgets are positive. -/
@[paper_result "Definition 3" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_3_iff := isObservedFPPE_iff

/-- Assumption 2 (SCS), for a finite market: every buyer with `βᵢ = 1` has budget left over. The
paper assumes it of the limit market. -/
@[paper_result "Assumption 2" (verdict := partialProof) (scope := definition)]
alias assumption_2 := SCS

/-- Equation (6), for a finite market, in the translated form `βᵢ < 1 ⇒ δᵢ = 0` and
`βᵢ = 1 ⇒ δᵢ ≥ 0`; the normal-cone form is not stated. -/
@[paper_result "Equation (6)" (verdict := partialProof)]
alias eq_6 := first_order_condition

/-- Lemma 2, for a finite market: an FPPE's `β` minimizes the dual objective `H` over `(0, 1]ⁿ`. The
limit market and the primal program are not covered. -/
@[paper_result "Lemma 2" (verdict := partialProof) (scope := cited)]
alias lemma_2 := egObjective_le
/-- Lemma 2, for a finite market: `H(β') − H(β) ≥ ∑ᵢ bᵢ (rᵢ − 1 − log rᵢ)` with `rᵢ = β'ᵢ/βᵢ`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (scope := cited)]
alias lemma_2_margin := egObjective_sub_ge
/-- Lemma 2, for a finite market: an FPPE's `β` is the unique minimizer of `H` over `(0, 1]ⁿ`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (scope := cited)]
alias lemma_2_unique_min := egObjective_lt
/-- Lemma 2, for a finite market: two FPPEs have the same multipliers. -/
@[paper_result "Lemma 2" (verdict := partialProof) (scope := cited)]
alias lemma_2_unique := beta_unique
/-- Beside Lemma 2, for a finite market: two FPPEs give each buyer the same utility. -/
@[paper_result "Lemma 2" (verdict := partialProof) (scope := cited)]
alias lemma_2_utility_unique := utility_unique

/-- Lemma 5, second display: the printed price `p` is wrong after `v ↦ α v`, `σ ↦ σ/α`. On one item
with `α = 2` the price must be `2`, not `1`. -/
@[paper_result "Lemma 5" (verdict := corrected) (severity := minor)]
alias lemma_5_counterexample := lemma5_printed_price_fails
/-- Lemma 5, second display, corrected, for the observed market: `(x, β, α p)` is an FPPE of
`(b, α v, σ/α)`. -/
@[paper_result "Lemma 5" (verdict := corrected) (severity := minor)]
alias lemma_5_value_supply := isObservedFPPE_scale_value_supply
/-- Lemma 5, first display, for the observed market: `(x, β, α p)` is an FPPE of
`(α b, α v, σ)`. -/
@[paper_result "Lemma 5" (verdict := corrected) (severity := minor)]
alias lemma_5_budget_value := isObservedFPPE_scale_budget_value
/-- Lemma 5, first display, with supply folded into the values: `(β, x)` is an FPPE of `(cb, cv)`
iff it is one of `(b, v)`. -/
@[paper_result "Lemma 5" (verdict := corrected) (severity := minor)]
alias lemma_5 := isFPPE_scale_iff

/-- Lemma 7, for a market without ties: `∂H/∂βₖ = µ̄ₖ − bₖ/βₖ = −δₖ`. The lemma's subgradient
inclusions, which allow ties, and its formula for Nash social welfare are not proved. -/
@[paper_result "Lemma 7" (verdict := partialProof) (scope := cited)]
alias lemma_7_gradient := partialDeriv_egObjective
/-- Beside Lemma 7, which states no Hessian: in a finite market without ties the second partial
derivatives of `H` at `β` are `diag(bᵢ/βᵢ²)`. -/
@[paper_result "Lemma 7" (verdict := partialProof) (scope := cited)]
alias lemma_7_hessian := hasDerivAt_partialDeriv_egObjective

/-- Section 4's estimator `REV(1) − REV(0)` is wrong: with one buyer and no treatment effect it is
`(2π − 1)/2`, for any numbers of items in the arms. -/
@[paper_result "Section 4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias budget_split_counterexample := printedEstimator_ne_effect
/-- At `π = 1/2` the printed estimator returns half of a nonzero effect on a one-buyer market. -/
@[paper_result "Section 4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias budget_split_counterexample_half := printedEstimator_ne_effect_half
/-- The repair, dividing each arm by its share: `REV₁/π − REV₀/(1 − π)` equals the effect. This is a
deterministic identity for a proportional market, where each arm holds an exact share of every
item; it says nothing about randomly sampled arms. -/
@[paper_result "Section 4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias budget_split := budgetSplit_estimator_eq_global
/-- In the proportional market the printed `REV₁ − REV₀` equals
`π REV(b, v₁) − (1 − π) REV(b, v₀)`. -/
@[paper_result "Section 4 (budget-split design)" (verdict := corrected) (severity := major)
  (scope := definition)]
alias budget_split_printed := budgetSplit_printed_estimator_eq

/-! ### Witnesses -/

/-- A two-buyer, two-item FPPE with one paced and one unpaced buyer and no ties. -/
@[paper_witness "Definition 2" "Definition 3"]
alias witness_fppe := Witness.witness_isFPPE

/-- Definition 3 with supply `1` per item, and both displays of Lemma 5 at `α = 2`, on the
instance. -/
@[paper_witness "Definition 3" "Lemma 5"]
alias witness_observed_fppe := Witness.witness_observedFPPE

/-- Equation (2) on the instance: `u = b/β = (2, 2)`. -/
@[paper_witness "Equation (2)"]
alias witness_eq_2 := Witness.witness_utility

/-- Fact 1 on the instance. -/
@[paper_witness "Fact 1"]
alias witness_fact_1 := Witness.witness_bundleUtility_le

/-- Lemma 2 on the instance. -/
@[paper_witness "Lemma 2"]
alias witness_lemma_2 := Witness.witness_egObjective_min

/-- The budget-split repair on the instance, with the same values in both arms. -/
@[paper_witness "Lemma 5" "Section 4 (budget-split design)"]
alias witness_budget_split := Witness.witness_budgetSplit

/-- One buyer, effect `1/4`, `π = 1/3`: the rescaled estimator is `1/4` and the printed one is
`0`. -/
@[paper_witness "Section 4 (budget-split design)"]
alias witness_budget_split_effect := Witness.witness_budgetSplit_effect

/-- SCS holds on the instance. -/
@[paper_witness "Assumption 2"]
alias witness_scs := Witness.witness_scs

/-- The gradient and Hessian formulas on the instance. -/
@[paper_witness "Lemma 7"]
alias witness_gradient := Witness.witness_gradient

/-! ### Not formalized -/

/-- The limit FPPE over a continuum of items. The finite observed FPPE is formalized. -/
paper_not_formalized "Definition 1" (scope := definition)

/-- SMO: `β ↦ E[max_i βᵢ vᵢ(θ)]` is `C²` near `β*`. `NoTies` stands in for its consequence in a
finite market. -/
paper_not_formalized "Assumption 1" (scope := definition)

/-- SMO implies no ties almost surely. False as printed (checked by hand and in Python): the printed
tie set includes ties below the top bid. With values `(1, 1/4, 1/4)` and `b₁ = 1/2`, buyers 2 and 3
tie on every item while SMO holds. The proof covers ties for the top bid only. -/
paper_not_formalized "Lemma 1" (severity := minor)

/-- Consistency and CLT for `β` and revenue. -/
paper_not_formalized "Theorem 1"

/-- CLTs for utilities, leftover budgets, and Nash social welfare. The covariance `Ω` in `Σ_δ` is
`cov[µ*]`; the proof of Theorem 1 wrongly calls it diagonal (checked by hand and in Python): two
buyers who each win half the items at value 1 have covariance `−1/4`. -/
paper_not_formalized "Corollary 1" (severity := minor)

/-- Asymptotic local minimaxity for revenue. -/
paper_not_formalized "Theorem 2"

/-- Variance estimation. The confidence region for `β` uses the chi-square quantile as its radius
where it needs the square root (checked by hand, coverage computed in Python): with one paced buyer
and `α = 0.1` the limiting coverage is `0.993`, not `0.9`. -/
paper_not_formalized "Theorem 3" (severity := moderate)

/-- The revenue treatment-effect CLT. False as printed (by hand, from the revenues in
`budget_split_counterexample`): with one buyer, value 1 and budget 1/2 in both arms, the estimator
is `(2π − 1)/2` for every sample, nonzero unless `π = 1/2`, while the effect and the
limiting variance are 0. The confidence interval printed after it also lacks the square root and the
factor `1/√t`. -/
paper_not_formalized "Theorem 4" (severity := major)

/-- The treatment-effect CLT for other estimands. The revenue, utility, and welfare parts are false
as printed (by hand): in the market of Theorem 4 the utility estimator is `2π − 1`, not 0, and the
welfare estimator is `(1/2) log(π/(1 − π))`, not 0. The part for `β` is unaffected. -/
paper_not_formalized "Theorem 5" (severity := major)

/-- First-order conditions of the limit FPPE (Gao and Kroer, cited). Equations (2) and (6) are
proved for finite markets. -/
paper_not_formalized "Lemma 3" (scope := cited)

/-- From EG to FPPE in the limit market. -/
paper_not_formalized "Lemma 4" (scope := cited)

/-- `p* = µ̄*ᵀ H⁻¹ µ*` for the limit FPPE. -/
paper_not_formalized "Lemma 6"

end Paper
end LiaoKroer
end ExperimentLib
