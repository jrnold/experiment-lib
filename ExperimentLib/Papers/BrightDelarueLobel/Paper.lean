/-
Index of Bright, Delarue and Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
(arXiv:2205.02274v4; Management Science 2025), by the paper's numbering. Theorems,
propositions, corollaries, definitions, assumptions and lemmas have separate counters; the
appendix lemmas are Lemmas 1 to 5. `docs/notes/bright-delarue-lobel-proof-check.md` gives the
verdicts.

Theorem 5 (the SP estimator's asymptotic variance is at most the RCT estimator's) is false; the
tagged alias compares the two delta-method variances on an instance and doesn't prove the limits.

Not formalized: the fluid limits (Theorems 1 and 3, Corollary 1, Propositions 2 and 5), the
finite-sample results (Propositions 3 and 4, Theorems 6 and 7), the limit in Theorem 5, the
secondary-metric result (Proposition 8), Theorem 11 and Appendix Lemmas 1 to 4. The fluid formulas
are the definitions `psi`, `delta`, `rct` and `sp`. Corollary 2 is proved only with Theorem 6's
identity `E[Δ̂^τ_SP] = Ψ'_τ(ρ)` as a hypothesis (see the note).
-/
module

public import ExperimentLib.Papers.BrightDelarueLobel.Witness
public import ExperimentLib.Papers.BrightDelarueLobel.FiniteSample
public import ExperimentLib.Papers.BrightDelarueLobel.WitnessApplied
public import ExperimentLib.Papers.BrightDelarueLobel.Variance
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
  source := .latex
  review := .rederivation

/-! ### Section 4: the RCT estimator -/

/-- Definition 3: the partial-treatment value function `Ψ(η) = Φ(λ + ηβ)`. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := Market.psi

/-- Proposition 1, concavity of `Φ` on the nonnegative orthant. The piecewise-linearity part is
not proved. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_phi := Market.phi_concaveOn
/-- Proposition 1, concavity of `Ψ` on `[0, 1]`. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_psi := Market.psi_concaveOn
/-- `Φ` is monotone, a fact beside Proposition 1, which does not state it. -/
@[paper_result "Proposition 1" (verdict := partialProof)]
alias prop_1_mono := Market.phi_mono

/-- The fluid limit of the RCT estimator is not proved; `rct` is defined as its right side `v̄ ⬝ β`.
This substitute is an identity at the experiment state, `Ψ(ρ) = v̄ ⬝ λ + ρ Δ̂_RCT`. By hand: under
Assumption 1 alone the estimator of Definition 2 need not converge; the appendix proves the limit
for its conditional mean given the counts. -/
@[paper_result "Proposition 2" (verdict := notFormalized) (severity := remark)]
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
/-- Theorem 2, second sentence, `β ≥ 0`: the RCT estimator underestimates the value of global
control, `v̄ ⬝ λ = Ψ(ρ) − ρ Δ̂_RCT ≤ Ψ(0)`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_control_nonneg := Market.psi_rho_sub_le_psi_zero
/-- Theorem 2, second sentence, `β ≥ 0`: the RCT estimator overestimates the value of global
treatment, `Ψ(1) ≤ Ψ(ρ) + (1 − ρ) Δ̂_RCT = v̄ ⬝ (λ + β)`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_treatment_nonneg := Market.psi_one_le_of_nonneg
/-- Theorem 2, second sentence, `β ≤ 0`: the RCT estimator underestimates the value of global
treatment, `v̄ ⬝ (λ + β) = Ψ(ρ) + (1 − ρ) Δ̂_RCT ≤ Ψ(1)`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_treatment_nonpos := Market.psi_rho_add_le_psi_one
/-- Theorem 2, second sentence, `β ≤ 0`: the RCT estimator overestimates the value of global
control, `Ψ(0) ≤ Ψ(ρ) − ρ Δ̂_RCT = v̄ ⬝ λ`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias thm_2_control_nonpos := Market.psi_zero_le_of_nonpos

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

/-- Theorem 5 is false: `β` multiplies the fluctuations of the average values, which the paper's
proof replaces by their limits. On a bipartite instance with `ρ = 1/2` the delta-method variance is
`0.960…` for the SP estimator and `0.897…` for the RCT estimator's conditional mean (`0.917…` with
random tie-breaking, by exact computation). Lean proves these two values and their order; that they
are the limits of the variances is argued by hand, so this is not a Lean disproof. -/
@[paper_result "Theorem 5" (verdict := notFormalized) (severity := major)]
alias thm_5_instance := VarianceInstance.deltaVar_rct_lt_deltaVar_sp
/-- The instance for Theorem 5 satisfies Assumptions 2 and 3: `λ > 0`, `β ≥ 0`, and the experiment
state lies in the region where the optimal matching and the optimal dual are unique. -/
@[paper_result "Theorem 5" (verdict := notFormalized) (severity := major)]
alias thm_5_instance_state := VarianceInstance.experiment_state

/-- Proposition 7: for every `ρ ∈ (0, 1)` other than `1/2` there is a one-type market with unique
optimal solutions in which the SP estimator has more bias than the RCT estimator. -/
@[paper_result "Proposition 7" (verdict := asStated)]
alias prop_7 := Witness.exists_bias_sp_gt_bias_rct
/-- The paper's example for Proposition 7: `ρ = 3/4`, with biases `5/8 > 5/24`. -/
@[paper_result "Proposition 7" (verdict := asStated)]
alias prop_7_example := Witness.witness_bias_sp_gt_bias_rct

/-- Theorem 8: the fluid SP estimate `a^ρ ⬝ β`, integrated over `ρ` uniform on `[0, 1]`, is `Δ`;
the same statement as Proposition 6. The text after it should say `Δ̂_SP`, not `Δ̂_RCT`. -/
@[paper_result "Theorem 8" (verdict := asStated) (severity := nit)]
alias thm_8 := Market.delta_eq_integral_sp

/-- Definition 7: the SP+ estimator `(1 − 2ρ) Δ̂_RCT + 2ρ Δ̂_SP`. -/
@[paper_result "Definition 7" (verdict := asStated) (scope := definition)]
alias def_7 := Market.spPlus

/-- Theorem 9: for `β ≤ 0` the SP+ estimator has no more bias than the RCT estimator at every
`ρ ∈ (0, 1)`; the paper assumes `ρ < 1/2`, which the proof does not use. -/
@[paper_result "Theorem 9" (verdict := asStated) (severity := remark)]
alias thm_9 := Market.bias_spPlus_le_bias_rct
/-- The mirrored SP+ estimator for `β ≥ 0` reduces bias at every `ρ ∈ (0, 1)`, not only
`ρ > 1/2`. -/
@[paper_result "Theorem 9" (verdict := asStated) (severity := remark)]
alias thm_9_mirror := Market.bias_spPlus'_le_bias_rct

/-- Theorem 10 (i): condition (19) gives `Bias_SP ≤ Bias_RCT` for any sign of `β`. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_i := Market.bias_sp_le_bias_rct_of_cond
/-- Theorem 10 (i), mirrored: `(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β` is the useful condition for
`β ≤ 0`. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_i_mirror := Market.bias_sp_le_bias_rct_of_cond'
/-- For `β ≤ 0`, an optimal `y` and positive demand, condition (19) forces `Δ̂_RCT = Δ`, so there
is no RCT bias to reduce. -/
@[paper_result "Theorem 10" (verdict := asStated) (severity := remark)]
alias thm_10_i_nonpos := Market.rct_eq_delta_of_cond_of_nonpos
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
/-- An instance where conditions (19) and (20) hold and `Bias_SP = 0 < Bias_RCT`. -/
@[paper_witness "Theorem 10"]
alias witness_thm_10_cond := Witness.witness_bias_sp_of_cond
/-- An instance with `β < 0` where the mirror of condition (19) holds. -/
@[paper_witness "Theorem 10"]
alias witness_thm_10_cond_mirror := Witness.witness_bias_sp_of_cond'
/-- The selections in `thm_5_instance` exist: the explicit matching and the constant dual. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5 := VarianceInstance.witness_deltaVar

/-! ### Not formalized -/

/-- The finite-`τ` global treatment effect; the formal results use its fluid limit `delta`. -/
paper_not_formalized "Definition 1" (scope := definition)

/-- The LP is blind to treatment status. No formal result needs it. -/
paper_not_formalized "Assumption 1" (scope := definition)

/-- The finite-`τ` RCT estimator; its fluid limit is the definition `rct`. -/
paper_not_formalized "Definition 2" (scope := definition)

/-- The fluid limit of the average total value (law of large numbers for the matching LP). The
almost sure convergence of the solutions needs them to be unique at `(λ, π)`, which the proof
assumes and the statement leaves to the word "the". -/
paper_not_formalized "Theorem 1" (severity := nit)

/-- The fluid limit of the global treatment effect; `delta` is defined as its right side. -/
paper_not_formalized "Corollary 1"

/-- Uniqueness of the optimal primal and dual solutions. The results proved here hold for any
optimal primal and any optimal dual; the limit results, not proved here, rely on it. -/
paper_not_formalized "Assumption 2" (severity := remark) (scope := definition)

/-- Sign consistency of `β`. It enters as the hypothesis `hsign` of Theorems 2 and 4. -/
paper_not_formalized "Assumption 3" (scope := definition)

/-- The Two-LP estimator. -/
paper_not_formalized "Definition 4" (scope := definition)

/-- The simplified form of the Two-LP estimator. -/
paper_not_formalized "Proposition 3"

/-- The Two-LP estimator is unbiased in the fluid limit. -/
paper_not_formalized "Theorem 3"

/-- A worst case for the Two-LP estimator. The stated biases are limits as the number of types in
the construction grows, not values at a finite marketplace, as the proof's `o(1/n)` terms show. -/
paper_not_formalized "Proposition 4" (severity := nit)

/-- The finite-`τ` SP estimator; its fluid limit is the definition `sp`. -/
paper_not_formalized "Definition 5" (scope := definition)

/-- The fluid limit of the SP estimator; `sp` is defined as its right side. -/
paper_not_formalized "Proposition 5"

/-- The finite-sample partial-treatment value function `Ψ_τ`. -/
paper_not_formalized "Definition 6" (scope := definition)

/-- `E[Δ̂^τ_SP] = Ψ'_τ(ρ)`. Its Poisson step is Lemma 5, proved; the rest is not. If `A` is an
optimal dual, the identity needs integer capacities `τk`, which the statement omits. -/
paper_not_formalized "Theorem 6" (severity := minor)

/-- Corollary 2, only the step it adds to Theorem 6: a number equal to `Ψ'(ρ)` is within `M/2` of
`Ψ(1) − Ψ(0)` when `|Ψ''| ≤ M` on `[0, 1]`. That `E[Δ̂^τ_SP]` is such a number is Theorem 6, which
is assumed, not proved; `Ψ` is an abstract function. The printed corollary also needs Theorem 6's
integer capacities `τk`: without them its bound can fail (by hand). -/
@[paper_result "Corollary 2" (verdict := partialProof) (severity := minor)]
alias cor_2 := abs_spMean_sub_delta_le
/-- The analytic step of Corollary 2: `|Ψ'(ρ) − (Ψ(1) − Ψ(0))| ≤ M/2` when `|Ψ''| ≤ M` on `[0, 1]`,
for any `ρ ∈ [0, 1]`. -/
@[paper_result "Corollary 2" (verdict := partialProof) (severity := minor)]
alias cor_2_deriv := abs_deriv_sub_delta_le_of_second
/-- The same bound for an integrable `Ψ'` that is `M`-Lipschitz at `ρ`. -/
@[paper_result "Corollary 2" (verdict := partialProof) (severity := minor)]
alias cor_2_lipschitz := abs_deriv_sub_delta_le

/-- Local linearity of the integral matching function. -/
paper_not_formalized "Theorem 7"

/-- The secondary shadow price. -/
paper_not_formalized "Definition 8" (scope := definition)

/-- Complementary slackness for secondary metrics. As an existence statement it is empty (take the
identity matrix); the content is the construction in the proof. -/
paper_not_formalized "Proposition 8" (severity := remark)

/-- Undersupply and oversupply in bipartite matching. The `≠ 0` of part (b) fails if `β = 0`, or if
the supply rate tends to `0` with the demand rate fixed. -/
paper_not_formalized "Theorem 11" (severity := minor)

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
