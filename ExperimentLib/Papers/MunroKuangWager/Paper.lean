/-
Index of Munro, Kuang and Wager, "Treatment Effects in Market Equilibrium" (arXiv:2109.11647v4),
by the paper's numbering. Theorems, propositions and lemmas share one counter (Theorem 1 to
Proposition 23); assumptions and designs are numbered separately.
`docs/notes/munro-kuang-wager-proof-check.md` gives the verdicts.

Only the exact results are formalized: the population form of Theorem 2, the finite-sample
decomposition (5), Propositions 6, 9 and 12, the sufficiency part of Theorem 13, and the
non-identification of `τ_TOT`. The asymptotic results (Theorems 1, 3 to 5, 7, 8, 10 and 11,
Proposition 18, Lemmas 14 to 22) and Proposition 23 are not.
-/
module

public import ExperimentLib.Papers.MunroKuangWager.Witness
public import ExperimentLib.Papers.MunroKuangWager.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace MunroKuangWager
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Treatment Effects in Market Equilibrium"
  authors := ["Evan Munro", "Xu Kuang", "Stefan Wager"]
  arxiv := "2109.11647"
  arxivVersion := 4
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/munro-kuang-wager-proof-check.md"
  folders := ["ExperimentLib/Papers/MunroKuangWager"]
  source := .latex
  review := .rederivation

/-- Section 2: `τ_TOT` (eq. (2)) is not identified. Two markets agreeing near `p*_{1/2}`
(so in `p*`, `ξ_z`, `ξ_y`, `τ_ADE`, `τ_AIE` and `τ_MPE`) have total effects `1` and `5/4`. -/
@[paper_result "Remark (τ_TOT not identified)" (verdict := asStated)]
alias remark_tot := tot_not_identified

/-- Equation (5), in the sample: `τ_MPE = τ_ADE + τ_AIE` for arbitrary interference (Hu et al.
2022). -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := cited)]
alias eq_5 := hasDerivAt_sampleValue

/-- Theorem 2 at the population level: the closed forms (10) sum to the derivative of the policy
value, `V'(π) = τ*_ADE + τ*_AIE`, given a differentiable clearing price. The limits
`τ* = lim E[τ]` are not proved. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := remark)]
alias thm_2 := hasDerivAt_value
/-- Theorem 2 with the implicit-function step derived from Assumption 3 and strict
differentiability. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := remark)]
alias thm_2_ift := hasDerivAt_value_of_unique
/-- Theorem 2 for one good: `τ*_AIE = −ξ_y [z(1, p*) − z(0, p*)] / ξ_z`. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := remark)]
alias thm_2_scalar := hasDerivAt_value_scalar
/-- Theorem 2, eq. (10) in coordinates, `τ*_AIE = −γᵀ τ^z`. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := remark)]
alias thm_2_matrix := aie_matrix

/-- Proposition 6: `σ̄_D² ≤ σ_D²`. -/
@[paper_result "Proposition 6" (verdict := asStated) (severity := remark)]
alias prop_6 := sigmaBarD2_le_sigmaD2
/-- Proposition 6: the gap is exactly `E[(a(1) − a(0))²]`; the proof's AM–GM and Cauchy–Schwarz
steps are not needed. -/
@[paper_result "Proposition 6" (verdict := asStated) (severity := remark)]
alias prop_6_gap := sigmaD2_sub_sigmaBarD2

/-- Proposition 9 without conditioning on `X_k = x`: the partial derivative of the design
expectation in `π_k` is the expected effect of switching unit `k` (Hu et al. 2022, Theorem 1).
The conditional version averages the same identity over units with `X_k = x`. -/
@[paper_result "Proposition 9" (verdict := partialProof)]
alias prop_9 := hasDerivAt_expect_update

/-- Proposition 12 on a finite covariate space with population moments: with unique clearing
prices, `p*_ν = p*_π` iff `E[(ν − π) τ*,z_CADE] = 0`. -/
@[paper_result "Proposition 12" (verdict := conditional)]
alias prop_12 := stable_iff
/-- Proposition 12: the objective is `E[Y(0, p*_π)] + E[ν τ*_CADE]`. -/
@[paper_result "Proposition 12" (verdict := conditional)]
alias prop_12_objective := policyMix_eq_base

/-- Theorem 13, sufficiency: a stable threshold rule maximizes `E[ν τ*_CADE]` among stable
policies. Existence (Dantzig–Wald) is not proved. -/
@[paper_result "Theorem 13" (verdict := partialProof)]
alias thm_13 := threshold_optimal
/-- Proposition 12 and Theorem 13 combined. -/
@[paper_result "Theorem 13" (verdict := partialProof)]
alias thm_13_combined := stable_policy_optimal

/-! ### Witnesses -/

/-- On a linear market every hypothesis of the implicit-function step holds at `π = 1/2`. -/
@[paper_witness "Theorem 2"]
alias witness_pstar := Witness.witness_pstar

/-- On the linear market `V'(1/2) = τ_ADE + τ_AIE = 3/2 + 3/2`, with `τ_AIE ≠ 0`. -/
@[paper_witness "Theorem 2"]
alias witness_thm_2 := Witness.witness_decomposition

/-- With two units whose outcome is the number treated, `τ_ADE = τ_AIE = 1`. -/
@[paper_witness "Equation (5)" "Proposition 9"]
alias witness_eq_5 := Witness.witness_sample
/-- Proposition 9 applied to two units whose outcome is the number treated: derivative `1`. -/
@[paper_witness "Proposition 9"]
alias witness_prop_9_applied := WitnessApplied.hasDerivAt_expect_update_model

/-- A one-point law with `σ_D² − σ̄_D² = 1`. -/
@[paper_witness "Proposition 6"]
alias witness_prop_6 := Witness.witness_variance_gap

/-- On two covariate cells a stable threshold rule is optimal among stable policies. -/
@[paper_witness "Theorem 13" "Proposition 12"]
alias witness_thm_13 := Witness.witness_targeting

/-! ### Not formalized -/

/-- Asymptotic linearity and the CLT of the clearing price `P_n`. -/
paper_not_formalized "Theorem 1"

/-- Consistency and the CLT of the ADE estimator. Eq. (13) prints `Δ_i(1)` where expansion (11)
has `Δ_i(0)`; checked by hand. -/
paper_not_formalized "Theorem 3" (severity := minor)

/-- Consistency of the AIE estimator. -/
paper_not_formalized "Theorem 4"

/-- Inference for the ADE. The expansion's remainder is printed `o_p(1)` for `o_p(n^{-1/2})`. -/
paper_not_formalized "Theorem 5" (severity := nit)

/-- Inference for the AIE with price shifters. -/
paper_not_formalized "Theorem 7"

/-- Variance estimation. As printed, eq. (24)'s `1/(n √h_n)` sends `σ̂_I²` to 0; with
`1/(n h_n²)` it is consistent. Checked by hand. -/
paper_not_formalized "Theorem 8" (severity := moderate)

/-- The limit statement for heterogeneous effects. -/
paper_not_formalized "Theorem 10"

/-- Nearest-neighbour CADE estimation. -/
paper_not_formalized "Theorem 11"

/-- Appendix lemma: the clearing-price rate with random price shifts. The limit law omits the
`ξ_z⁻¹ … ξ_z⁻ᵀ` sandwich that Theorem 1 has; checked by hand. -/
paper_not_formalized "Lemma 14" (severity := minor)

/-- Appendix lemma: the ADE expansion. Both displays have `Δ_i(1)` where the second should be
`Δ_i(0)`; checked by hand. -/
paper_not_formalized "Lemma 15" (severity := minor)

/-- Appendix lemma: the AIE expansion. The `ξ_yᵀ ξ_z⁻¹ (z(1) − z(0))` term should enter with a
minus, as in Theorem 2; checked by hand. -/
paper_not_formalized "Lemma 16" (severity := minor)

/-- Appendix lemma: price perturbation from one unit's treatment. -/
paper_not_formalized "Lemma 17"

/-- Appendix proposition: an empirical-process bound. -/
paper_not_formalized "Proposition 18"

/-- Appendix lemma: a supremum bound. -/
paper_not_formalized "Lemma 19"

/-- Appendix lemma: bracketing. -/
paper_not_formalized "Lemma 20"

/-- Appendix lemma: subgaussian random functions. -/
paper_not_formalized "Lemma 21"

/-- Appendix lemma: asymptotic equicontinuity. -/
paper_not_formalized "Lemma 22"

/-- Sufficient conditions for Assumption 2 in a single-good market. -/
paper_not_formalized "Proposition 23"

/-- Assumption 3 (compact price set, locally unique clearing price, invertible `ξ_z`). It enters
as the hypotheses of the implicit-function step, with strict differentiability of `z(w, ·)`. -/
paper_not_formalized "Assumption 3" (scope := definition)

end Paper
end MunroKuangWager
end ExperimentLib
