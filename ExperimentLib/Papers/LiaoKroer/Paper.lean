/-
Index of Liao and Kroer, "Statistical Inference and A/B Testing for First-Price Pacing
Equilibria" (arXiv:2301.02276v3; ICML 2023, PMLR 202), by the paper's numbering. Definitions,
facts, assumptions, lemmas, theorems, corollaries and remarks have separate counters numbered
through the appendix. `docs/notes/liao-kroer-proof-check.md` gives the verdicts.

Only the finite, non-asymptotic results are formalized, for the observed FPPE of a finite market
(`ExperimentLib.Economics.IsFPPE`, with each item's supply weight folded into the values).
Not formalized: the limit FPPE over a continuum of items, the CLTs and inference results
(Theorems 1 to 5, Corollary 1), the M-estimation and empirical-process lemmas (Lemmas 8 to 20),
FPPE existence and the EG ⇒ FPPE direction of Lemma 2.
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

/-- Equation (1): the utility `uᵢ = µ̄ᵢ + δᵢ`. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1 := utility

/-- Equation (2): `uᵢ = bᵢ/βᵢ` at an FPPE. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_utility := utility_eq_div
/-- Equation (2): `(βᵢ − 1) δᵢ = 0` at an FPPE. -/
@[paper_result "Equation (2)" (verdict := asStated)]
alias eq_2_slackness := sub_one_mul_leftover

/-- Fact 1 (Conitzer et al. 2022, Theorem 2): each buyer's FPPE allocation maximizes its
quasi-linear utility over affordable bundles. It holds without the constraint `y ≤ 1`. -/
@[paper_result "Fact 1" (verdict := asStated) (severity := remark)]
alias fact_1 := buyer_satisfaction

/-- Definition 2 (observed FPPE, informal), for a finite market with the empirical supply folded
into the values. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias def_2 := Economics.IsFPPE

/-- Definition 3 (observed FPPE, formal), the same object. -/
@[paper_result "Definition 3" (verdict := asStated)]
alias def_3 := Economics.IsFPPE

/-- Assumption 2 (SCS): every unpaced buyer has budget left over. -/
@[paper_result "Assumption 2" (verdict := asStated)]
alias assumption_2 := SCS

/-- Equation (6), the first-order condition: `βᵢ < 1 ⇒ δᵢ = 0` and `βᵢ = 1 ⇒ δᵢ ≥ 0`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := first_order_condition

/-- Lemma 2, FPPE ⇒ EG: an FPPE's `β` minimizes `H` over `(0, 1]ⁿ`. The converse is not proved. -/
@[paper_result "Lemma 2" (verdict := partialProof)]
alias lemma_2 := egObjective_le
/-- Lemma 2 with a strict-convexity margin. -/
@[paper_result "Lemma 2" (verdict := partialProof)]
alias lemma_2_margin := egObjective_sub_ge
/-- Lemma 2: the FPPE multipliers are unique. -/
@[paper_result "Lemma 2" (verdict := partialProof)]
alias lemma_2_unique := beta_unique
/-- Lemma 2: the FPPE utilities are unique. -/
@[paper_result "Lemma 2" (verdict := partialProof)]
alias lemma_2_utility_unique := utility_unique

/-- Lemma 5 (scale invariance): `(β, x)` is an FPPE of `(cb, cv)` iff it is one of `(b, v)`. -/
@[paper_result "Lemma 5" (verdict := asStated)]
alias lemma_5 := isFPPE_scale_iff

/-- Lemma 7 for the finite observed market without ties: `∇H(β) = µ̄ − b/β = −δ`. The other
items of Lemma 7 are the FPPE conditions themselves. -/
@[paper_result "Lemma 7" (verdict := partialProof)]
alias lemma_7_gradient := partialDeriv_egObjective
/-- Lemma 7: the Hessian of `H` at `β` is `diag(bᵢ/βᵢ²)` in the finite market without ties. -/
@[paper_result "Lemma 7" (verdict := partialProof)]
alias lemma_7_hessian := hasDerivAt_partialDeriv_egObjective

/-- Section 4's budget-split design in the proportional market: each arm is an FPPE at the global
multipliers, and the estimator recovers the global revenue effect. -/
@[paper_result "Section 4 (budget-split design)" (verdict := asStated)]
alias budget_split := budgetSplit_estimator_eq_global

/-! ### Witnesses -/

/-- A two-buyer, two-item FPPE with one paced and one unpaced buyer and no ties. -/
@[paper_witness "Definition 2" "Definition 3"]
alias witness_fppe := Witness.witness_isFPPE

/-- Equation (2) on the instance: `u = b/β = (2, 2)`. -/
@[paper_witness "Equation (2)"]
alias witness_eq_2 := Witness.witness_utility

/-- Fact 1 on the instance. -/
@[paper_witness "Fact 1"]
alias witness_fact_1 := Witness.witness_bundleUtility_le

/-- Lemma 2 on the instance. -/
@[paper_witness "Lemma 2"]
alias witness_lemma_2 := Witness.witness_egObjective_min

/-- Lemma 5 and the budget-split design on the instance. -/
@[paper_witness "Lemma 5" "Section 4 (budget-split design)"]
alias witness_budget_split := Witness.witness_budgetSplit

/-- SCS holds on the instance. -/
@[paper_witness "Assumption 2"]
alias witness_scs := Witness.witness_scs

/-- The gradient and Hessian formulas on the instance. -/
@[paper_witness "Lemma 7"]
alias witness_gradient := Witness.witness_gradient

/-! ### Not formalized -/

/-- The limit FPPE over a continuum of items. The finite observed FPPE is formalized. -/
paper_not_formalized "Definition 1"

/-- SMO: `β ↦ E[max_i βᵢ vᵢ(θ)]` is `C²` near `β*`. `NoTies` is its finite analogue. -/
paper_not_formalized "Assumption 1"

/-- SMO implies no ties almost surely. -/
paper_not_formalized "Lemma 1"

/-- Consistency and CLT for `β` and revenue. -/
paper_not_formalized "Theorem 1"

/-- CLTs for utilities and Nash social welfare. -/
paper_not_formalized "Corollary 1"

/-- Asymptotic local minimaxity for revenue. -/
paper_not_formalized "Theorem 2"

/-- Variance estimation. -/
paper_not_formalized "Theorem 3"

/-- The revenue treatment-effect CLT. -/
paper_not_formalized "Theorem 4"

/-- The treatment-effect CLT for other estimands. -/
paper_not_formalized "Theorem 5"

/-- First-order conditions of the limit FPPE (Gao and Kroer, cited). The finite analogue is
Equation (6). -/
paper_not_formalized "Lemma 3"

/-- From EG to FPPE in the limit market. -/
paper_not_formalized "Lemma 4"

/-- `p* = µ̄*ᵀ H⁻¹ µ*` for the limit FPPE. -/
paper_not_formalized "Lemma 6"

end Paper
end LiaoKroer
end ExperimentLib
