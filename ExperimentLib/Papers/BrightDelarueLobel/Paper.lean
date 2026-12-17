/-
Index of Bright, Delarue and Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
(arXiv:2205.02274v4; Management Science 2025), by the paper's numbering. Theorems,
propositions, corollaries, definitions, assumptions and lemmas have separate counters; the
appendix lemmas are Lemmas 1 to 5. `docs/notes/bright-delarue-lobel-proof-check.md` gives the
verdicts.

Not formalized: the fluid limits (Theorems 1 and 3, Corollary 1, the limit parts of
Propositions 2 and 5), the finite-sample results (Propositions 3 and 4, Theorems 5, 6 and 7),
the secondary-metric results (Proposition 8, Theorem 11) and Appendix Lemmas 1 to 4. The fluid
formulas are the definitions `psi`, `delta`, `rct` and `sp`. Corollary 2 is proved with
Theorem 6's identity `E[Δ̂^τ_SP] = Ψ'_τ(ρ)` as a hypothesis (see the note).
-/
module

public import ExperimentLib.Papers.BrightDelarueLobel.Witness
public import ExperimentLib.Papers.BrightDelarueLobel.FiniteSample
public import ExperimentLib.Papers.BrightDelarueLobel.WitnessApplied
public import ExperimentLib.ForMathlib.Probability.Distributions.Poisson
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace BrightDelarueLobel
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Reducing Marketplace Interference Bias Via Shadow Prices"
  authors := ["Ido Bright", "Arthur Delarue", "Ilan Lobel"]
  arxiv := "2205.02274"
  arxivVersion := 4
  venue := some "Management Science"
  doi := some "10.1287/mnsc.2022.01881"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/bright-delarue-lobel-proof-check.md"
  folders := ["ExperimentLib/Papers/BrightDelarueLobel"]

/-! ### Section 4: the RCT estimator -/

/-- Definition 3: the partial-treatment value function `Ψ(η) = Φ(λ + ηβ)`. -/
@[paper_result "Definition 3" (verdict := asStated)]
alias def_3 := Market.psi

/-- Proposition 1, concavity of `Φ` on the nonnegative orthant. The piecewise-linearity part is
not proved. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_phi := Market.phi_concaveOn
/-- Proposition 1, concavity of `Ψ` on `[0, 1]`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_psi := Market.psi_concaveOn
/-- Proposition 1, monotonicity of `Φ`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_mono := Market.phi_mono

/-- Proposition 2: the value at the experiment state, `Ψ(ρ) = v̄ ⬝ λ + ρ Δ̂_RCT`. The fluid limit
itself is not proved; `rct` is defined as its right side. -/
@[paper_result "Proposition 2" (verdict := partialProof)]
alias prop_2 := Market.psi_rho_eq

/-- Theorem 2: `|Δ| ≤ |Δ̂_RCT|` under sign consistency. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2 := Market.abs_delta_le_abs_rct
/-- Theorem 2, `β ≥ 0`: `Δ` lies between `0` and `Δ̂_RCT`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_nonneg := Market.delta_mem_of_nonneg
/-- Theorem 2, `β ≤ 0`: `Δ` lies between `Δ̂_RCT` and `0`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_nonpos := Market.delta_mem_of_nonpos

/-! ### Section 6: the shadow-price estimator -/

/-- Proposition 6: `Δ = ∫₀¹ a^η ⬝ β dη`, with no differentiability, finiteness of breakpoints or
sign consistency. -/
@[paper_result "Proposition 6" (verdict := asStated) (severity := remark)]
alias prop_6 := Market.delta_eq_integral_sp

/-- Theorem 4: in a symmetric experiment the SP estimator has no more bias than the RCT
estimator. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4 := Market.bias_sp_le_bias_rct
/-- Theorem 4 for `β ≥ 0` holds at every `ρ ∈ (0, 1/2]` (Section 6.4). -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_nonneg := Market.bias_sp_le_bias_rct_of_nonneg
/-- Theorem 4 for `β ≤ 0` holds at every `ρ ∈ [1/2, 1)`. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_nonpos := Market.bias_sp_le_bias_rct_of_nonpos

/-- Proposition 7: an asymmetric experiment (`ρ = 3/4`) in which the SP estimator has more bias
than the RCT estimator, `5/8 > 5/24`. -/
@[paper_result "Proposition 7" (verdict := asStated)]
alias prop_7 := Witness.witness_bias_sp_gt_bias_rct

/-- Theorem 8: a uniformly random treated share makes the SP estimator unbiased, through
Proposition 6. The text after it should say `Δ̂_SP`, not `Δ̂_RCT`. -/
@[paper_result "Theorem 8" (verdict := asStated) (severity := nit)]
alias thm_8 := Market.delta_eq_integral_sp

/-- Definition 7: the SP+ estimator `(1 − 2ρ) Δ̂_RCT + 2ρ Δ̂_SP`. -/
@[paper_result "Definition 7" (verdict := asStated)]
alias def_7 := Market.spPlus

/-- Theorem 9: for `β ≤ 0` the SP+ estimator has no more bias than the RCT estimator at every
`ρ ∈ (0, 1)`; the paper assumes `ρ < 1/2`, which the proof does not use. -/
@[paper_result "Theorem 9" (verdict := asStated) (severity := remark)]
alias thm_9 := Market.bias_spPlus_le_bias_rct
/-- The mirrored SP+ estimator for `β ≥ 0` reduces bias at every `ρ ∈ (0, 1)`, not only
`ρ > 1/2`. -/
@[paper_result "Theorem 9" (verdict := asStated) (severity := remark)]
alias thm_9_mirror := Market.bias_spPlus'_le_bias_rct

/-- Theorem 10 (i): condition (19) gives `Bias_SP ≤ Bias_RCT` for any sign of `β`. For `β ≤ 0`
it forces `Δ̂_RCT = Δ`, so it is vacuous there. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_i := Market.bias_sp_le_bias_rct_of_cond
/-- Theorem 10 (i), mirrored: `(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β` is the useful condition for
`β ≤ 0`. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_i_mirror := Market.bias_sp_le_bias_rct_of_cond'
/-- Theorem 10 (ii): condition (20) gives `Bias_SP = 0`. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_ii := Market.bias_sp_eq_zero_of_cond
/-- Theorem 10, the bound `Bias_SP ≤ (a⁰ − a¹) ⬝ β` behind both parts. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_bound := Market.bias_sp_le_sp_zero_sub_sp_one

/-! ### Appendix -/

/-- Lemma 5: `E[D f(D)] = λ E[f(D + 1)]` for `D ~ Poisson(λ)`, with no integrability
assumption. -/
@[paper_result "Lemma 5" (verdict := asStated) (severity := remark)]
alias lemma_5 := ProbabilityTheory.integral_natCast_mul_poissonMeasure
/-- The hypotheses of `integral_natCast_mul_poissonMeasure` are satisfiable. -/
@[paper_witness "Lemma 5"]
alias witness_lemma_5_applied := ExperimentLib.BrightDelarueLobel.WitnessApplied.lemma_5_model

/-! ### Witnesses -/

/-- A one-type market with contention satisfies every hypothesis of Theorems 2 and 4. -/
@[paper_witness "Theorem 2" "Theorem 4"]
alias witness_thm_2_thm_4 := Witness.witness_bias_sp_le_bias_rct

/-- A dual path with one breakpoint satisfies the hypotheses of Theorem 8. -/
@[paper_witness "Theorem 8" "Proposition 6"]
alias witness_thm_8 := Witness.witness_integral_sp_eq_delta

/-- Theorem 9 applies at `ρ = 3/4`, outside the paper's range. -/
@[paper_witness "Theorem 9"]
alias witness_thm_9 := Witness.witness_bias_spPlus_le_bias_rct

/-- Optimal duals at `0`, `ρ` and `1` satisfy the hypotheses of Theorem 10. -/
@[paper_witness "Theorem 10"]
alias witness_thm_10 := Witness.witness_bias_sp_le_sp_zero_sub_sp_one

/-! ### Not formalized -/

/-- The finite-`τ` global treatment effect; the formal results use its fluid limit `delta`. -/
paper_not_formalized "Definition 1"

/-- The LP is blind to treatment status. No formal result needs it. -/
paper_not_formalized "Assumption 1"

/-- The finite-`τ` RCT estimator; its fluid limit is the definition `rct`. -/
paper_not_formalized "Definition 2"

/-- The fluid limit of the average total value (law of large numbers for the matching LP). -/
paper_not_formalized "Theorem 1"

/-- The fluid limit of the global treatment effect; `delta` is defined as its right side. -/
paper_not_formalized "Corollary 1"

/-- Uniqueness of the optimal primal and dual solutions. Never needed: every formal result holds
for any optimal primal and any optimal dual. -/
paper_not_formalized "Assumption 2" (severity := remark)

/-- Sign consistency of `β`. It enters as the hypothesis `hsign` of Theorems 2 and 4. -/
paper_not_formalized "Assumption 3"

/-- The Two-LP estimator. -/
paper_not_formalized "Definition 4"

/-- The simplified form of the Two-LP estimator. -/
paper_not_formalized "Proposition 3"

/-- The Two-LP estimator is unbiased in the fluid limit. -/
paper_not_formalized "Theorem 3"

/-- A worst case for the Two-LP estimator. -/
paper_not_formalized "Proposition 4"

/-- The finite-`τ` SP estimator; its fluid limit is the definition `sp`. -/
paper_not_formalized "Definition 5"

/-- The fluid limit of the SP estimator; `sp` is defined as its right side. -/
paper_not_formalized "Proposition 5"

/-- The asymptotic variance of the SP estimator. -/
paper_not_formalized "Theorem 5"

/-- The finite-sample partial-treatment value function `Ψ_τ`. -/
paper_not_formalized "Definition 6"

/-- `E[Δ̂^τ_SP] = Ψ'_τ(ρ)`. Its Poisson step is Lemma 5, proved; the rest is not. -/
paper_not_formalized "Theorem 6"

/-- Corollary 2: `|E[Δ̂^τ_SP] − Δ^τ| ≤ M/2` for `|Ψ''_τ| ≤ M` on `[0, 1]`, proved through
`Δ = ∫₀¹ Ψ'`, with Theorem 6's `E[Δ̂^τ_SP] = Ψ'_τ(ρ)` (not formalized) as a hypothesis. `Ψ` is
an abstract function and `E[Δ̂^τ_SP]` a real number, since Definition 6 is not formalized: only the
analytic step the corollary adds is proved. -/
@[paper_result "Corollary 2" (verdict := conditional)]
alias cor_2 := abs_spMean_sub_delta_le
/-- Corollary 2, derivative form: `|Ψ'(ρ) − (Ψ(1) − Ψ(0))| ≤ M/2` when `|Ψ''| ≤ M` on `[0, 1]`,
for any `ρ ∈ [0, 1]`. -/
@[paper_result "Corollary 2" (verdict := conditional)]
alias cor_2_deriv := abs_deriv_sub_delta_le_of_second
/-- Corollary 2, Lipschitz form: an integrable `Ψ'` that is `M`-Lipschitz at `ρ` gives the same
`M/2` bound. -/
@[paper_result "Corollary 2" (verdict := conditional)]
alias cor_2_lipschitz := abs_deriv_sub_delta_le

/-- Local linearity of the integral matching function. -/
paper_not_formalized "Theorem 7"

/-- The secondary shadow price. -/
paper_not_formalized "Definition 8"

/-- Complementary slackness for secondary metrics. -/
paper_not_formalized "Proposition 8"

/-- Undersupply and oversupply in bipartite matching. -/
paper_not_formalized "Theorem 11"

/-- The scaled matching problem. -/
paper_not_formalized "Lemma 1"

/-- The maximum of scaled Poisson variables. -/
paper_not_formalized "Lemma 2"

/-- The derivative of a Poisson expectation in its rate. -/
paper_not_formalized "Lemma 3"

/-- An intermediate derivative step for Theorem 6. -/
paper_not_formalized "Lemma 4"

end Paper
end BrightDelarueLobel
end ExperimentLib
