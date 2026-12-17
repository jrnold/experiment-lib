/-
Index of Li, Deng, Wang & Miao, "Causal inference with dyadic data in randomized experiments"
(arXiv:2505.20780v2; v1's appendix holds the supplement with the proofs), by the paper's
numbering (v2). Each numbered result with Lean content has an alias pointing to the Lean result
that formalizes it, in `LiMiaoDyadic.lean` here or in `Core/Dyadic/` (paper-independent). Where
the printed statement is false or needs a hypothesis, the alias names the counterexample.
`docs/notes/dyadic-proof-check.md` ("paper B") gives the verdicts.

Asymptotics (JRN-670): `LiMiaoRate.lean` (Theorems 2(ii) and 3 for `τ̂_HT` under Bernoulli
assignment, with explicit constants), `LiMiaoCLT.lean` (Theorem 4 for `τ̂_HT`), and
`LiMiaoVarianceLimits.lean` (Theorems 5 and 6 reduced by Chebyshev to the variance of the variance
estimator). Witnesses: `WitnessAsymptotic.lean` (Theorems 2(ii) to 4) and `WitnessMatching.lean`
(the limits of Theorems 5 and 6 at the corrected scale). The printed scale of Theorem 5 and the
printed limit of Theorem 6 are wrong; the counterexamples are checked in
`tests/test_exact_li_miao_asymptotic.py`.

Not formalized:
* The Hájek estimator (its rates and CLT), complete randomization in Theorem 2(ii) (the library
  has no variance under that design), the degree bounds on `Var(σ̂²)` and `Var(σ̂²(Δ))` behind
  Theorems 5 and 6, and the cluster-randomization results of the supplement.
* The variance under complete randomization and the relative-difference estimators of the
  application.
* The claim in Section 2 that the unit-level contrasts are inconsistent (v1) or have
  non-vanishing bias (v2) along sequences of outcomes.
* Simulations and applications; v2's revised supplement (not read).
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
public import ExperimentLib.Papers.LiMiao.LiMiaoRate
public import ExperimentLib.Papers.LiMiao.LiMiaoCLT
public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceLimits
public import ExperimentLib.Papers.LiMiao.WitnessAsymptotic
public import ExperimentLib.Papers.LiMiao.WitnessMatching
public import ExperimentLib.Papers.LiMiao.WitnessDyadic
public import ExperimentLib.Papers.LiMiao.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LiMiao
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Causal inference with dyadic data in randomized experiments"
  authors := ["Yilin Li", "Lu Deng", "Yong Wang", "Wang Miao"]
  arxiv := "2505.20780"
  arxivVersion := 2
  venue := some "Journal of the Royal Statistical Society Series B: Statistical Methodology"
  doi := some "10.1093/jrsssb/qkag140"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-594", "JRN-670"]
  note := "docs/notes/dyadic-proof-check.md"
  folders := ["ExperimentLib/Papers/LiMiao", "ExperimentLib/Core/Dyadic"]

/-! ### Theorem 1: unit-level weights -/

/-- Theorem 1(i) under independent assignment with at least two units: no weights make the
received-only or the sent-only contrast unbiased for every pair outcome. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i := Dyadic.not_exists_recvHT_sentHT_unbiased
/-- Theorem 1(i): the one exception among designs with positive treatment probabilities, where
everyone or no one is treated. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := minor)]
alias thm_1_i_one_arm := Dyadic.recvHT_sentHT_unbiased_oneArm
/-- Theorem 1(ii) under independent assignment with at least three units: the contrast on
received plus sent is unbiased for all outcomes iff `p_i = a_i = b_i = 1/2`. -/
@[paper_result "Theorem 1(ii)" (verdict := conditional) (severity := moderate)]
alias thm_1_ii := Dyadic.sumHT_unbiased_iff_half
/-- Theorem 1(ii) with two units: the exact set of solutions. -/
@[paper_result "Theorem 1(ii)" (verdict := conditional) (severity := moderate)]
alias thm_1_ii_two_iff := Dyadic.sumHT_unbiased_iff_two
/-- Theorem 1(ii) with two units: `p = (0.3, 0.7)` and all weights `0.42` is unbiased. -/
@[paper_result "Theorem 1(ii)" (verdict := conditional) (severity := moderate)]
alias thm_1_ii_two_units := Dyadic.exists_sumHT_unbiased_two_ne_half
/-- Theorem 1(ii) fails for dependent designs (complete randomization of half the units). -/
@[paper_result "Theorem 1(ii)" (verdict := conditional) (severity := moderate)]
alias thm_1_ii_dependent := Dyadic.sumHT_unbiased_iff_fails_crUnits

/-! ### Theorem 2 and Section 7 -/

/-- Theorem 2(i): the pair HT estimator is unbiased under Bernoulli designs. -/
@[paper_result "Theorem 2(i)" (verdict := asStated)]
alias thm_2_i_bernoulli := Dyadic.E_pairHTb_eq_tauP
/-- Theorem 2(i): the pair HT estimator is unbiased under complete randomization with at least two
units per arm. -/
@[paper_result "Theorem 2(i)" (verdict := asStated)]
alias thm_2_i_complete := Dyadic.E_pairHT_crUnits_eq_tauP
/-- Theorem 2(ii) for `τ̂_HT` under Bernoulli assignment: the variance is at most
`(8K²/n)(d₂(1)/P₁ + d₂(0)/P₀ + d₁(1)/P₁² + d₁(0)/P₀²)`. -/
@[paper_result "Theorem 2(ii)" (verdict := partialProof) (severity := minor)]
alias thm_2_ii_var := Dyadic.lm_var_le
/-- Theorem 2(ii): the variance is at most `32K² rₙ²`. -/
@[paper_result "Theorem 2(ii)" (verdict := partialProof) (severity := minor)]
alias thm_2_ii_var_rate := Dyadic.lm_var_le_rateSq
/-- Theorem 2(ii) for `τ̂_HT` under Bernoulli assignment: `Pr(|τ̂_HT − τ| ≥ M rₙ) ≤ 32K²/M²`,
that is `O_p(rₙ)`. -/
@[paper_result "Theorem 2(ii)" (verdict := partialProof) (severity := minor)]
alias thm_2_ii := Dyadic.Pr_pairHTb_dev_ge_le_rateSq
/-- Theorem 3 for `τ̂_HT` under Bernoulli assignment: `Var(τ̂_HT) ≤ (32K²/c²) max_b d₂(b)/n`. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := nit)]
alias thm_3_var := Dyadic.var_pairHTb_le_sqDeg
/-- Theorem 3: `Pr(|τ̂_HT − τ| ≥ M (max_b d₂(b)/n)^{1/2}) ≤ 32K²/(c² M²)`. -/
@[paper_result "Theorem 3" (verdict := partialProof) (severity := nit)]
alias thm_3 := Dyadic.Pr_pairHTb_dev_ge_le_sqDeg
/-- Theorem 4 for `τ̂_HT` under Bernoulli assignment, with Assumption 4 as printed. -/
@[paper_result "Theorem 4" (verdict := partialProof)]
alias thm_4 := Dyadic.pairHTb_clt
/-- Theorem 4 for `τ̂_HT`, with Assumption 4 in cube form `d_∞³/(n² σ³) → 0`. -/
@[paper_result "Theorem 4" (verdict := partialProof)]
alias thm_4_cube := Dyadic.pairHTb_clt_of_cube_rate

/-- Section 7: the estimator with unit outcomes `Y_ii(z_i)` is unbiased. -/
@[paper_result "Section 7, unit outcomes" (verdict := asStated)]
alias sec_7_unit_outcomes := Dyadic.lm_mixHT

/-! ### Section 4: variance -/

/-- Eq. (6): the exact variance of the pair estimator; the printed last product belongs inside the
sum over `k`. -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := nit)]
alias eq_6 := Dyadic.lm_variance
/-- Theorem 5 without the asymptotics: the bias of `σ̂²` is exact at every `n`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5 := Dyadic.E_varHat_sub_var_eq
/-- Theorem 5, Chebyshev form: `Pr(|s (σ̂² − σ² − bias)| ≥ ε) ≤ s² Var(σ̂²)/ε²` for any scale. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_chebyshev := Dyadic.Pr_varHat_dev_ge_le
/-- Theorem 5 along a sequence: convergence in probability at any scale `sₙ` with
`sₙ² Var(σ̂²) → 0`. The printed scale `max_b n/d₂(b)` fails (Python counterexample). Per v1's
proof (its variance bound is not formalized), `n/max_b d₂(b)` meets the hypothesis under
Assumption 5; a perfect matching witnesses it at that scale. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_tendsto := Dyadic.tendsto_Pr_varHat_dev_ge
/-- Theorem 6 in expectation at every `n`, with the paper's degrees. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6 := Dyadic.var_pairHTb_le_E_varHatAdj
/-- Theorem 6: `σ̂²(Δ)` is conservative in expectation under a weaker condition on `Δ`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_conservative := Dyadic.varHatAdj_conservative
/-- Theorem 6: with zero control outcomes, `Δ = 0` is enough. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_zero := Dyadic.varHatAdj_zero_conservative
/-- Theorem 6, v1 supplement: the claimed lower bound `n⁻² ∑ T_ij²` on the excess is off by a
factor `2`; counterexample. Conservativeness in expectation stands. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_supplement_counterexample := Dyadic.supplement_lower_bound_counterexample
/-- Theorem 6, Chebyshev form: `Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_chebyshev := Dyadic.Pr_varHatAdj_le_var_sub_le
/-- Theorem 6 as v1's proof shows it: `Pr(sₙ (σ̂²(Δ) − σ²) ≤ −ε) → 0` when
`sₙ² Var(σ̂²(Δ)) → 0`. The printed `Pr(σ̂²(Δ) ≥ σ²) → 1` is false (Python counterexample: the
complete graph with constant outcomes, limit about `0.39`). -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_tendsto := Dyadic.tendsto_Pr_varHatAdj_le_var_sub
/-- Section 4: `σ̂²` is not guaranteed to be conservative; `E σ̂² = 0` with variance `1/4`. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := asStated)]
alias sec_4_anticonservative := Dyadic.varHat_anticonservative_witness
/-- Section 4: `σ̂²` can be negative. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := asStated)]
alias sec_4_negative := Dyadic.varHat_negative_witness
/-- Section 4: the plug-in maximum degree has `E d̂_∞` at least the sum of a unit's two degrees. -/
@[paper_result "Section 4, plug-in degree" (verdict := asStated)]
alias sec_4_dHat := Dyadic.lm_dHat_ge

/-! ### Non-vacuity -/

/-- Theorem 1(ii): three fair coins with weights `1/2` are unbiased; with `p = 1/4` no weights
are. -/
@[paper_witness "Theorem 1(ii)"]
alias witness_thm_1_ii := Witness.Dyadic.sumHT_unbiased_iff_half_witness
/-- Theorem 1(ii) under complete randomization of half the units, weights `1/3`. -/
@[paper_witness "Theorem 1(ii)"]
alias witness_thm_1_ii_complete := Witness.Dyadic.completeRandomization_witness
/-- Theorem 2(i) under complete randomization: pair probabilities `1/6`. -/
@[paper_witness "Theorem 2(i)"]
alias witness_thm_2_i := Witness.Dyadic.E_pairHT_crUnits_eq_tauP_witness
/-- Eq. (6) on a three-user outcome: `Var(τ̂_HT) = 5840/9`. -/
@[paper_witness "Equation (6)"]
alias witness_eq_6 := Witness.Dyadic.var_pairHTb_witness
/-- Theorem 5 on the same outcome: the plug-in estimator overstates the variance by `144`. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5 := Witness.Dyadic.bias_varHat_witness
/-- Theorem 6 with `Δ = 2`: the adjusted estimator overstates the variance by `832/3`. -/
@[paper_witness "Theorem 6"]
alias witness_thm_6 := Witness.Dyadic.varHatAdj_witness
/-- Theorem 6 with `Δ = 0` on the ring with alternating signs: `E σ̂²(0) = 1/2`. -/
@[paper_witness "Theorem 6"]
alias witness_thm_6_zero := Witness.Dyadic.varHatAdj_zero_witness
/-- Section 4: every unit has two partners, so `E d̂_∞ ≥ 4`. -/
@[paper_witness "Section 4, plug-in degree"]
alias witness_sec_4_dHat := Witness.Dyadic.lm_dHat_witness

/-- Theorems 2(ii) and 3: outcome `1` on every pair, `max_b d₂(b) = (n − 1)² > 0`. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := Witness.Dyadic.witness_allOnes_sqDeg
/-- Theorem 2(ii): the same population. -/
@[paper_witness "Theorem 2(ii)"]
alias witness_thm_2_ii := Witness.Dyadic.witness_allOnes_sqDeg
/-- The hypotheses of `Dyadic.lm_variance` are satisfiable. -/
@[paper_witness "Equation (6)"]
alias witness_lm_variance_applied := Witness.Dyadic.Applied.lm_variance_model
/-- The hypotheses of `Dyadic.Pr_pairHTb_dev_ge_le_rateSq` are satisfiable. -/
@[paper_witness "Theorem 2(ii)"]
alias witness_Pr_pairHTb_dev_ge_le_rateSq_applied :=
  Witness.Dyadic.Applied.Pr_pairHTb_dev_ge_le_rateSq_model
/-- The hypotheses of `Dyadic.Pr_pairHTb_dev_ge_le_sqDeg` are satisfiable. -/
@[paper_witness "Theorem 3"]
alias witness_Pr_pairHTb_dev_ge_le_sqDeg_applied :=
  Witness.Dyadic.Applied.Pr_pairHTb_dev_ge_le_sqDeg_model
/-- Theorem 4: the complete graph with outcome `1` and `p = 1/2` meets every hypothesis
(`d_∞³/(n² σ³) = 1/(64 √n)`), so the CLT holds. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := Witness.Dyadic.witness_pairHTb_clt
/-- Theorem 5 at the corrected scale `n/max_b d₂(b)`: on a perfect matching with `p = 1/2`,
`N² Var(σ̂²) → 0`, so `tendsto_Pr_varHat_dev_ge` applies. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5_tendsto := Witness.Dyadic.witness_tendsto_Pr_varHat_dev_ge
/-- Theorem 6 at the corrected scale with `Δ = d_∞ = 1`: on the same matching,
`N² Var(σ̂²(1)) → 0`, so `tendsto_Pr_varHatAdj_le_var_sub` applies. -/
@[paper_witness "Theorem 6"]
alias witness_thm_6_tendsto := Witness.Dyadic.witness_tendsto_Pr_varHatAdj

/-! ### Not formalized -/

/-- The unit-level contrasts are inconsistent (v1) or have non-vanishing bias (v2) along sequences
of outcomes. -/
paper_not_formalized "Section 2, inconsistency of the unit-level contrasts"

/-- The Hájek estimator of the application. -/
paper_not_formalized "Hájek estimator"

/-- The variance under complete randomization. -/
paper_not_formalized "Variance under complete randomization"

/-- The relative-difference estimators of the application. -/
paper_not_formalized "Relative-difference estimators"

/-- Cluster randomization (supplement S.1). -/
paper_not_formalized "Supplement S.1, cluster randomization"

/-- Simulations and applications. -/
paper_not_formalized "Simulations and applications"

end Paper
end LiMiao
end ExperimentLib
