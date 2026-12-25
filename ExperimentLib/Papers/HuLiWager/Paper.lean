/-
Index of Hu, Li & Wager, "Average direct and indirect causal effects under interference"
(arXiv:2104.03802), by the paper's numbering. Each numbered result, the §2–§3 claims and the
examples have an alias pointing to the Lean result that formalizes it. The declarations live in
`HuLiWager.lean`, `HuLiWagerExamples.lean` and `HuLiWagerExample3.lean` here, and in
`Core/Model/DirectIndirect.lean`, `Core/Model/DirectIndirectBernoulli.lean`, and
`Core/Design/BernoulliPoly.lean`, which are paper-independent. Where the printed statement
is wrong, the aliases name the counterexample and the repair.
`docs/notes/hu-li-wager-proof-check.md` gives the verdicts.

Not formalized:
* Remark 2's distributional claims (`Yᵢ` is approximately standard normal; `Ȳ` does not
  concentrate).
* The exposure-mapping contrasts `μ(k)`, `τ(k, k')` of §3 (covered by the Aronow–Samii module).
* Example 2's identifiability remark and the curves of Figure 1.
-/
module

public import ExperimentLib.Papers.HuLiWager.HuLiWager
public import ExperimentLib.Papers.HuLiWager.HuLiWagerExamples
public import ExperimentLib.Papers.HuLiWager.HuLiWagerExample3
public import ExperimentLib.Papers.HuLiWager.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace HuLiWager
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Average direct and indirect causal effects under interference"
  authors := ["Yuchen Hu", "Shuangning Li", "Stefan Wager"]
  arxiv := "2104.03802"
  arxivVersion := 4
  venue := some "Biometrika 109(4), 1165–1172 (2022)"
  doi := some "10.1093/biomet/asac008"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/hu-li-wager-proof-check.md"
  folders := ["ExperimentLib/Papers/HuLiWager"]
  source := .latex
  review := .rederivation

/-! ### §2: definitions and Theorem 1 -/

/-- Definition 3: `τ_AOE = τ_ADE + τ_AIE`. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := aoe_eq_ade_add_aie
/-- §2: without interference `τ_ADE` is the ATE (the average of the unit effects). -/
@[paper_result "Section 2, no interference" (verdict := asStated)]
alias sec_2_ade_sutva := ade_sutva
/-- §2: without interference `τ_AIE = 0`. -/
@[paper_result "Section 2, no interference" (verdict := asStated)]
alias sec_2_aie_zero := aie_eq_zero_of_noInterference
/-- §2: `τ_ADE` is Sävje, Aronow and Hudgens's estimand (Causalean's `EATE`). -/
@[paper_result "Section 2, ADE is the SAH estimand" (verdict := asStated) (scope := definition)]
alias sec_2_ade_eq_EATE := ade_eq_EATE
/-- The derivative step of Theorem 1: at every real `π`, `τ_INF` is the sum over units of the change
in `E_π[Ȳ]` when that unit is switched from control to treatment. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1_switch := infEffect_eq_sum_margEffect
/-- Theorem 1: `τ_AOE(π) = τ_INF(π)` in a Bernoulli design. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias thm_1 := infEffect_eq_aoe
/-- §2: with constant `π₀` in `[0, 1]`, `d/dπ₀ E_{π₀}[Ȳ] = τ_AOE(π₀)`, the constant-probability form
of Theorem 1. -/
@[paper_result "Section 2, constant π" (verdict := asStated)]
alias sec_2_constant_pi := deriv_bernPoly_const_eq_aoe
/-- §2: with constant `π₀`, `τ_INF = d/dπ₀ E_{π₀}[Ȳ]`. -/
@[paper_result "Section 2, constant π" (verdict := asStated)]
alias sec_2_constant_pi_deriv := infEffect_const
/-- Remark 1: in a Bernoulli design with probabilities in `(0, 1)`, both `τ_ADE` and `τ_AIE` have an
unbiased estimator that uses only the assignment and the observed outcomes. -/
@[paper_result "Remark 1" (verdict := asStated)]
alias remark_1 := exists_unbiased_ade_aie

/-! ### Appendix A: Horvitz–Thompson estimators -/

/-- Appendix A: the HT estimator of `τ_ADE` is unbiased in a Bernoulli design. -/
@[paper_result "Appendix A, HT estimator of the ADE" (verdict := asStated)]
alias app_A_ht_ade := hlw_ht_ade_unbiased
/-- Theorem 2: the HT estimator of `τ_AIE` is unbiased under condition (A.2). -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2 := E_htAIE_eq_aie_of_respectsGraph
/-- Theorem 2 with the complete graph, where condition (A.2) is vacuous. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_complete := E_htAIE_eq_aie_complete
/-- Theorem 2: condition (A.2) is needed; with an omitted edge the estimator can have mean zero
while `τ_AIE = 1/2`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_graph_needed := htAIE_biased_of_missing_edge

/-! ### §3: alternative definitions -/

/-- §3: the Hudgens–Halloran direct effect equals `τ_ADE` in a Bernoulli design. -/
@[paper_result "Section 3, Hudgens–Halloran direct effect" (verdict := asStated)]
alias sec_3_hh_bernoulli := hhDE_bernoulli
/-- §3: under complete randomization the Hudgens–Halloran direct effect can be nonzero although no
unit's own treatment changes its outcome at any assignment (two units, value `−1/2`). -/
@[paper_result "Section 3, Hudgens–Halloran direct effect" (verdict := asStated)]
alias sec_3_hh_crd := hh_crd_counterexample
/-- §3: for two Bernoulli trials the conditional-mean indirect effect reduces to `τ_IE(π, π')`. The
display prints `E_π` in both terms; the second should be `E_π'`. -/
@[paper_result "Section 3, τ_IE display" (verdict := asStated) (severity := nit)]
alias sec_3_ie := hhIE_bernoulli
/-- §3: read literally, with the same design in both terms, the `τ_IE` display is zero for every
outcome schedule, which is why the second `E_π` is read as `E_π'`. -/
@[paper_result "Section 3, τ_IE display" (verdict := asStated) (severity := nit)]
alias sec_3_ie_typo := ieContrast_self
/-- §3: normalizing the AIE like `τ_AMR` breaks Theorem 1. -/
@[paper_result "Section 3, τ_AMR normalization" (verdict := asStated)]
alias sec_3_amr_normalization := amr_normalization_counterexample

/-- Remark 2, corrected: `τ_AIE = (n − 1)/√(nπ(1 − π))`, not `√n`. -/
@[paper_result "Remark 2" (verdict := corrected) (severity := minor)]
alias remark_2 := remark_aie
/-- Remark 2: at `n = 4`, `π = 1/2`, `τ_AIE = 3`, not the printed `√n = 2`. -/
@[paper_result "Remark 2" (verdict := corrected) (severity := minor)]
alias remark_2_counterexample := remark_aie_counterexample
/-- Remark 2: `τ_AIE` does diverge at the rate `√n`: `τ_AIE/√n → 1/√(π(1 − π)) ≥ 2`. -/
@[paper_result "Remark 2" (verdict := corrected) (severity := minor)]
alias remark_2_rate := remark_aie_tendsto

/-! ### §4: examples -/

/-- Example 1: `τ_ADE = β₂` for every design. -/
@[paper_result "Example 1" (verdict := asStated) (severity := nit)]
alias example_1_ade := ade_limOutcome
/-- Example 1, general: `τ_AIE = β₃ · #{units with a neighbour}/n`, reading `0/0` as `0`. -/
@[paper_result "Example 1" (verdict := asStated) (severity := nit)]
alias example_1_aie := aie_limOutcome_eq
/-- Example 1: `τ_ADE = β₂` and `τ_AIE = β₃` when every unit has a neighbour (otherwise the model
has a `0/0`). The derivation swaps `i` and `j` in the effect of `i` on `j`; the sum is unchanged. -/
@[paper_result "Example 1" (verdict := asStated) (severity := nit)]
alias example_1 := ade_aie_limOutcome
/-- Example 2: `τ_ADE = mean βᵢ` and `τ_AIE = (1/n) ∑ᵢ ∑_{j≠i} νᵢⱼ`, any design. The derivation
writes `νᵢⱼ` for the effect of `i` on `j`, which is `νⱼᵢ`; the sum is unchanged. -/
@[paper_result "Example 2" (verdict := asStated) (severity := nit)]
alias example_2 := ade_aie_satOutcome
/-- Example 3, general: `τ_ADE` for any design that treats at most one unit per cluster and every
unit with the same probability, with clusters of equal size. -/
@[paper_result "Example 3" (verdict := asStated) (severity := nit)]
alias example_3_ade := ade_expoOutcome_eq
/-- Example 3, general: `τ_AIE` for any design that treats at most one unit per cluster and every
unit with the same probability, with clusters of equal size. -/
@[paper_result "Example 3" (verdict := asStated) (severity := nit)]
alias example_3_aie := aie_expoOutcome_eq
/-- Example 3: the targets `τ_ADE`, `τ_AIE` under the two-stage design. -/
@[paper_result "Example 3" (verdict := asStated) (severity := nit)]
alias example_3 := ade_aie_twoStage_expoOutcome
/-- Example 3, a typo in the derivation: the line before the final display of `τ_AIE` prints
`P(Cᵢ = 1)` for `P(Cᵢ = 0)` in the coefficient on `τ_SPILL,0`. Corrected, it gives the display; as
printed, only when `ρ = 1/2`. -/
@[paper_result "Example 3" (verdict := asStated) (severity := nit)]
alias example_3_printed_line := twoStage_spill_coef
/-- Example 3 for large `m`, corrected: `τ_ADE ≈ ρ τ_SELF,1 + (1 − ρ) τ_SELF,0` and
`τ_AIE/(m − 1) ≈ (1 − ρ) τ_SPILL,0`, each with error `ρ/m` times a fixed contrast. The sentence
prints `τ_ADE` for `τ_AIE/(m − 1)`. -/
@[paper_result "Example 3, large clusters" (verdict := corrected) (severity := nit)]
alias example_3_large_m := twoStage_large_cluster
/-- Example 3 for large `m`: read literally, `τ_ADE ≈ (1 − ρ) τ_SPILL,0` fails; with an own effect
of 1 and no spillover, `τ_ADE = 1` at every cluster size and `τ_SPILL,0 = 0`. -/
@[paper_result "Example 3, large clusters" (verdict := corrected) (severity := nit)]
alias example_3_large_m_counterexample := twoStage_large_cluster_counterexample

/-! ### Non-vacuity -/

/-- Theorem 2 on `linB` outcomes, whose support graph satisfies condition (A.2). -/
@[paper_witness "Theorem 2"]
alias witness_thm_2 := ExperimentLib.Witness.HuLiWager.E_htAIE_linB_eq_aie
/-- Example 1 on two units that are each other's neighbour. -/
@[paper_witness "Example 1"]
alias witness_example_1 := ExperimentLib.Witness.HuLiWager.ade_aie_limOutcome_pair
/-- Example 3 on four units in two clusters of size two. -/
@[paper_witness "Example 3"]
alias witness_example_3 := ExperimentLib.Witness.HuLiWager.ade_aie_twoStage_halves
/-- The large-cluster form of Example 3 on the same four units, with `τ_ADE = 3/4`. -/
@[paper_witness "Example 3, large clusters"]
alias witness_example_3_large_m := ExperimentLib.Witness.HuLiWager.twoStage_large_cluster_halves
/-- Remark 2's rate at `π = 1/2` under Bernoulli designs, where the limit is `2`. -/
@[paper_witness "Remark 2"]
alias witness_remark_2 := ExperimentLib.Witness.HuLiWager.remark_aie_tendsto_half

/-! ### Not formalized -/

/-- Distributional claims: `Yᵢ` is approximately standard normal and `Ȳ` does not concentrate. Not
attempted; Mathlib and PaperLib have the central limit theorem they need. -/
paper_not_formalized "Remark 2, distributional claims"

/-- The exposure-mapping contrasts `μ(k)`, `τ(k, k')`; they are the Aronow–Samii estimands. The
display prints `hᵢ(Wᵢ)` for `hᵢ(W)`. -/
paper_not_formalized "Section 3, exposure-mapping contrasts" (severity := nit) (scope := definition)

/-- The remark that the individual parameters are not identifiable. -/
paper_not_formalized "Example 2, identifiability"

/-- The plotted curves of three settings; Setting 1 follows from `ade_aie_limOutcome`. -/
paper_not_formalized "Figure 1" (scope := numerical)

end Paper
end HuLiWager
end ExperimentLib
