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
estimator), and `LiMiaoVarianceBound.lean` (that variance bounded by degrees, and Theorems 5 and 6
at the scale `n/max_b d₂(b)` under the paper's assumptions, with an observed zero counted as no
interaction). `LiMiaoCounterexamples.lean` shows
that Theorem 5's printed scale, Theorem 6's printed limit, and the claim of Section 4 on
nonnegative effects are false. Witnesses: `WitnessAsymptotic.lean` (Theorems 2(ii) to 4) and
`WitnessMatching.lean` (the corrected limits). Exact mirror:
`tests/test_exact_li_miao_asymptotic.py`.

Not formalized:
* The Hájek estimator of eq. (5) (its rates and CLT), complete randomization in Theorems 2(ii) and
  3 (the library has no variance of a pair statistic under that design), and the
  cluster-randomization results of the supplement.
* The large-sample properties of the estimator with unit outcomes (Section 7), and the
  relative-difference estimators of the application.
* The claim in Section 2 that the unit-level contrasts are inconsistent or have non-vanishing bias
  along sequences of outcomes (both versions).
* Simulations and applications; v2's revised supplement (not read).
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
public import ExperimentLib.Papers.LiMiao.LiMiaoRate
public import ExperimentLib.Papers.LiMiao.LiMiaoCLT
public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceLimits
public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceBound
public import ExperimentLib.Papers.LiMiao.LiMiaoCounterexamples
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
  source := .latex
  review := .rederivation
  note := "docs/notes/dyadic-proof-check.md"
  folders := ["ExperimentLib/Papers/LiMiao", "ExperimentLib/Core/Dyadic"]

/-! ### Theorem 1: unit-level weights -/

/-- Theorem 1(i) under independent assignment with at least two units: no weights make the
received-only or the sent-only contrast unbiased for every pair outcome. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := remark)]
alias thm_1_i := Dyadic.not_exists_recvHT_sentHT_unbiased
/-- Theorem 1(i) for any design with treatment probabilities in `(0, 1)`: weights that make the
received-only contrast unbiased exist iff no pair is ever split between the arms. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := remark)]
alias thm_1_i_recv_iff := Dyadic.recvHT_exists_weights_iff
/-- Theorem 1(i): the same for the sent-only contrast. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := remark)]
alias thm_1_i_sent_iff := Dyadic.sentHT_exists_weights_iff
/-- Theorem 1(i): a design with positive treatment probabilities where the claim fails. Everyone is
treated with probability `p` and no one otherwise, and the weights `p` and `1 − p` are unbiased. -/
@[paper_result "Theorem 1(i)" (verdict := conditional) (severity := remark)]
alias thm_1_i_one_arm := Dyadic.recvHT_sentHT_unbiased_oneArm
/-- Theorem 1(ii) under independent assignment with at least three units: the contrast on
received plus sent is unbiased for all outcomes iff `p_i = a_i = b_i = 1/2`. -/
@[paper_result "Theorem 1(ii)" (verdict := corrected) (severity := moderate)]
alias thm_1_ii := Dyadic.sumHT_unbiased_iff_half
/-- Theorem 1(ii) with two units: the exact set of solutions. The paper's weights are in `(0, 1)`;
Lean also admits a zero weight, read as `1/0 = 0`. -/
@[paper_result "Theorem 1(ii)" (verdict := corrected) (severity := moderate)]
alias thm_1_ii_two_iff := Dyadic.sumHT_unbiased_iff_two
/-- Theorem 1(ii) with two units: there is an unbiased contrast with `p₁ ≠ 1/2`. The proof takes
`p = (0.3, 0.7)` and all weights `0.42`. -/
@[paper_result "Theorem 1(ii)" (verdict := corrected) (severity := moderate)]
alias thm_1_ii_two_units := Dyadic.exists_sumHT_unbiased_two_ne_half
/-- Theorem 1(ii) fails for a dependent design. Under complete randomization of half the units,
weights `1/2` have mean `τ (n − 2)/(n − 1)` and weights `(n − 2)/(2(n − 1))` are unbiased. -/
@[paper_result "Theorem 1(ii)" (verdict := corrected) (severity := moderate)]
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

/-- Section 7: the estimator with unit outcomes `Y_ii(z_i)` is unbiased. The paper claims
large-sample properties, which are not proved. -/
@[paper_result "Section 7, unit outcomes" (verdict := partialProof)]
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
/-- Theorem 5, the degree bound behind the limit:
`Var(σ̂²) ≤ (128 K⁴/(c⁸ n³)) ∑_b (2 d_∞(b))² d₂(b)`. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_var := Dyadic.var_varHat_le
/-- Theorem 5 at the corrected scale: under the paper's assumptions, with degrees that count
partners with a nonzero outcome,
`(n/max_b d₂(b)) (σ̂² − σ² − bias) → 0` in probability. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_tendsto := Dyadic.tendsto_Pr_varHat_dev_ge_of_balance
/-- Theorem 5 at the printed scale `max_b n/d₂(b)` is false: a perfect matching with few control
outcomes meets every assumption, and the error does not tend to `0` in probability. -/
@[paper_result "Theorem 5" (verdict := corrected) (severity := moderate)]
alias thm_5_counterexample := Witness.Dyadic.varHat_printed_scale_counterexample
/-- Theorem 6 in expectation at every `n`, with the paper's degrees. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6 := Dyadic.var_pairHTb_le_E_varHatAdj
/-- Theorem 6: `σ̂²(Δ)` is conservative in expectation under a weaker condition on `Δ`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_conservative := Dyadic.varHatAdj_conservative
/-- Theorem 6: when each pair's two control outcomes sum to zero, `Δ = 0` is enough in
expectation. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_zero := Dyadic.varHatAdj_zero_conservative
/-- Theorem 6, v1 supplement: the claimed lower bound `n⁻² ∑ T_ij²` on the excess is off by a
factor `2`; counterexample. Conservativeness in expectation stands. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_supplement_counterexample := Dyadic.supplement_lower_bound_counterexample
/-- Theorem 6, Chebyshev form: `Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_chebyshev := Dyadic.Pr_varHatAdj_le_var_sub_le
/-- Theorem 6 corrected: under the paper's assumptions, with degrees that count partners with a
nonzero outcome, and any `Δₙ ≥ max_b d_∞(b)`,
`Pr((n/max_b d₂(b)) (σ̂²(Δₙ) − σ²) ≤ −ε) → 0`: conservative up to `o_p(max_b d₂(b)/n)`. No upper
bound on `Δₙ` is needed. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_tendsto := Dyadic.tendsto_Pr_varHatAdj_le_var_sub_of_balance
/-- Theorem 6 as printed is false: on the complete graph with constant outcomes and `Δ = d_∞`,
`Pr(σ̂²(Δ) ≥ σ²) → 2 (1 − Φ(√3/2)) ≈ 0.386`. -/
@[paper_result "Theorem 6" (verdict := corrected) (severity := moderate)]
alias thm_6_counterexample := Witness.Dyadic.varHatAdj_conservative_counterexample
/-- Section 4: with nonnegative effects `σ̂²` is not "asymptotically conservative" in the sense of
Theorem 6. On the complete graph with constant outcomes, `Pr(σ̂² ≥ σ²) → 2 (1 − Φ(1)) ≈ 0.317`. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := corrected) (severity := moderate)]
alias sec_4_nonneg_counterexample := Witness.Dyadic.varHat_nonneg_conservative_counterexample
/-- Section 4 corrected: with nonnegative effects,
`Pr((n/max_b d₂(b)) (σ̂² − σ²) ≤ −ε) → 0` under the assumptions of Theorem 5. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := corrected) (severity := moderate)]
alias sec_4_nonneg_tendsto := Dyadic.tendsto_Pr_varHat_le_var_sub_of_nonneg
/-- Section 4 corrected: with nonnegative effects `σ̂²` is conservative in expectation at every
`n`. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := corrected) (severity := moderate)]
alias sec_4_nonneg := Dyadic.varHat_conservative_of_nonneg
/-- Section 4: `σ̂²` is not guaranteed to be conservative; `E σ̂² = 0` with variance `1/4`. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := corrected) (severity := moderate)]
alias sec_4_anticonservative := Dyadic.varHat_anticonservative_witness
/-- Section 4: `σ̂²` can be negative. -/
@[paper_result "Section 4, σ̂² not conservative" (verdict := corrected) (severity := moderate)]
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
/-- Theorem 5 at the corrected scale: a perfect matching with outcome `1` and `p = 1/2` meets every
hypothesis. -/
@[paper_witness "Theorem 5"]
alias witness_thm_5_tendsto := Witness.Dyadic.witness_tendsto_Pr_varHat_dev_ge
/-- Theorem 6 at the corrected scale: the same matching with `Δ = d_∞ = 1`. -/
@[paper_witness "Theorem 6"]
alias witness_thm_6_tendsto := Witness.Dyadic.witness_tendsto_Pr_varHatAdj
/-- Section 4, nonnegative effects: the same matching, where every effect is `0`. -/
@[paper_witness "Section 4, σ̂² not conservative"]
alias witness_sec_4_nonneg := Witness.Dyadic.witness_tendsto_Pr_varHat_of_nonneg

/-! ### Not formalized -/

/-- The unit-level contrasts are inconsistent or have non-vanishing bias along sequences of outcomes
(claimed in both versions). -/
paper_not_formalized "Section 2, inconsistency of the unit-level contrasts"

/-- The Hájek estimator, eq. (5): its rates and CLT. -/
paper_not_formalized "Hájek estimator"

/-- The bound on the variance of `τ̂_HT` under complete randomization (v1's proof of Theorem 2). -/
paper_not_formalized "Variance under complete randomization"

/-- The relative-difference estimators of the application. -/
paper_not_formalized "Relative-difference estimators" (scope := definition)

/-- Cluster randomization (supplement S.1). -/
paper_not_formalized "Supplement S.1, cluster randomization"

/-- Simulations and applications. -/
paper_not_formalized "Simulations and applications" (scope := noClaim)

end Paper
end LiMiao
end ExperimentLib
