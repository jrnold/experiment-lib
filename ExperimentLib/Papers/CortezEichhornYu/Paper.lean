/-
Index of Cortez, Eichhorn & Yu, "Staggered Rollout Designs Enable Causal Inference Under
Interference Without Network Knowledge" (arXiv:2205.14552v4, NeurIPS 2022). Labels number each
kind of environment separately; arXiv v4 uses one shared counter, so its Theorem 2 is our
Theorem 1 (the note has the full table). Each result has aliases pointing to the Lean results of
this directory. No numbered result is false. The proofs have gaps and slips, and one baseline
formula in the experiments section is wrong; `docs/notes/cortez-eichhorn-yu-proof-check.md` records
them with the verdicts and the severities. Theorem 3's variance bound and Lemma `inv_bin_bound`
have no Lean proof.

The noise in every noisy result is a family of pairwise independent, square-integrable, mean-zero
variables with common variance `σ²` on any probability space (`Noise`), which includes the paper's
iid Gaussian noise (`Noise.gaussian`).

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.RealizedCounts
public import ExperimentLib.Papers.CortezEichhornYu.CRDVariance
public import ExperimentLib.Papers.CortezEichhornYu.CRDLinear
public import ExperimentLib.Papers.CortezEichhornYu.CrazyBound
public import ExperimentLib.Papers.CortezEichhornYu.Asymptotic
public import ExperimentLib.Papers.CortezEichhornYu.GeneralVariance
public import ExperimentLib.Papers.CortezEichhornYu.GrowingDegree
public import ExperimentLib.Papers.CortezEichhornYu.WitnessCRD
public import ExperimentLib.Papers.CortezEichhornYu.WitnessGeneral
public import ExperimentLib.Papers.CortezEichhornYu.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace CortezEichhornYu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Staggered Rollout Designs Enable Causal Inference Under Interference Without Network Knowledge"
  authors := ["Mayleen Cortez", "Matthew Eichhorn", "Christina Lee Yu"]
  arxiv := "2205.14552"
  arxivVersion := 4
  venue := some "Advances in Neural Information Processing Systems 35 (NeurIPS 2022)"
  doi := some "10.52202/068431-0540"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-622"]
  note := "docs/notes/cortez-eichhorn-yu-proof-check.md"
  folders := ["ExperimentLib/Papers/CortezEichhornYu"]
  source := .latex
  review := .rederivation

/-! ### Theorem 1 -/
/-- Staggered Bernoulli rollout with distinct `p_t` and degree `β ≤ T`, without noise: `E TTÊ =
TTE`; `p_0 = 0` and `T = β` are not needed. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_unbiased := CortezEichhornYu.unbiased_bernoulli
/-- The generic unbiasedness argument: Lagrange interpolation of the polynomial stage means. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_unbiased_marginals := CortezEichhornYu.unbiased_of_marginals
/-- Theorem 1's unbiasedness for the observed outcomes, with independent mean-zero noise of any
law with a variance. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_unbiased_obs := CortezEichhornYu.unbiased_bernoulli_obs
/-- The exact variance of the estimator as a covariance sum. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var_eq := CortezEichhornYu.var_est_eq
/-- Variance bound when monomials on disjoint sets of treated units have zero covariance. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var_le := CortezEichhornYu.var_est_le
/-- Variance bound in terms of `d_in d_out`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var_le_deg := CortezEichhornYu.var_est_le_deg
/-- Theorem 1's variance bound without noise, with explicit constant `4(T+1)² d_in d_out Y²/(n
Δ^{2T})`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var := CortezEichhornYu.var_bernoulli_le
/-- The exact variance with noise: the noise adds `(σ²/n) Σ_t w_t²`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var_estObs := CortezEichhornYu.var_estObs
/-- Theorem 1's variance bound: `4(T+1)² d_in d_out Y²/(n Δ^{2T}) + 4(T+1) σ²/(n Δ^{2T})`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_var_obs := CortezEichhornYu.var_bernoulli_obs_le

/-! ### Theorem 2 -/
/-- Staggered complete randomization with distinct `k_t/n`, without noise: `E TTÊ = TTE`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_unbiased := CortezEichhornYu.unbiased_crd
/-- Theorem 2's unbiasedness for the observed outcomes, with independent mean-zero noise. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_unbiased_obs := CortezEichhornYu.unbiased_crd_obs
/-- The joint moment of two monomials on disjoint sets at stages `t ≤ t'` (the paper's display). -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_cross_moment := CortezEichhornYu.Counts.E_mono_pair_q
/-- The covariance of two monomials on disjoint sets at stages `t ≤ t'`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_cov := CortezEichhornYu.Counts.cov_mono_pair
/-- Disjoint-set covariance is at most `β²/n` at every pair of stages, sharper than the printed
`O(β²/k_1)`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_cov_disjoint := CortezEichhornYu.Counts.abs_cov_mono_disjoint_le
/-- Theorem 2's variance bound without noise, with explicit constants and `β²/n` in place of
`β²/k_1`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_var := CortezEichhornYu.var_crd_le
/-- Theorem 2's variance bound with noise, and `β²/n` in place of `β²/k_1`. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_var_obs := CortezEichhornYu.var_crd_obs_le
/-- Theorem 2's variance bound in the paper's shape, `β²/k_1`, with noise. -/
@[paper_result "Theorem 2" (verdict := asStated) (severity := minor)]
alias thm_2_var_paper := CortezEichhornYu.var_crd_obs_le_paper

/-! ### Corollary 1 -/
/-- The exact variance under BRD with a linear model. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_bern_eq := CortezEichhornYu.Schedule.var_linear_bernoulli_eq
/-- Corollary 1 for BRD without noise: `Var ≤ (1−p)/(np) L²`. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_bern := CortezEichhornYu.Schedule.var_linear_bernoulli_le
/-- Corollary 1 for BRD: `Var ≤ (1−p)/(np) L² + 2σ²/(np²)`. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_bern_obs := CortezEichhornYu.Schedule.var_linear_bernoulli_obs_le
/-- The exact variance under CRD with a linear model; needs `n ≥ 2`. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_crd_eq := CortezEichhornYu.Counts.var_linear_crd_eq
/-- Corollary 1 for CRD without noise: `Var ≤ (n−k)/((n−1)k) L²`. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_crd := CortezEichhornYu.Counts.var_linear_crd_le
/-- Corollary 1 for CRD: `Var ≤ (n−k)/((n−1)k) L² + 2σ²n/k²`. -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias cor_1_crd_obs := CortezEichhornYu.Counts.var_linear_crd_obs_le

/-! ### Theorem 3 bias -/
/-- For a model of degree `β ≤ T` without noise, `E[TTÊ(k̂/n)] = TTE · P(E₁)`. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_E := CortezEichhornYu.E_estHat
/-- The bias without noise is `−TTE · P(E₁ᶜ)`. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_bias := CortezEichhornYu.bias_estHat
/-- `|bias| ≤ |TTE| T (1 − Δ)^n` without noise. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_bias_le := CortezEichhornYu.abs_bias_estHat_le
/-- `|bias| ≤ |TTE| T e^{−Δn}` without noise, replacing the paper's Chernoff `e^{−Δn/2}`. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_bias_exp := CortezEichhornYu.abs_bias_estHat_le_exp
/-- Noise does not change the mean of `TTÊ(k̂/n)`, whose weights depend on the assignment. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_E_obs := CortezEichhornYu.E_estHatObs
/-- Theorem 3's bias claim for the observed outcomes: `|bias| ≤ |TTE| T e^{−Δn}` with noise. -/
@[paper_result "Theorem 3 bias" (verdict := asStated) (severity := remark)]
alias thm_3_bias_exp_obs := CortezEichhornYu.abs_bias_estHatObs_le_exp

/-! ### Lemma gen_var_bound -/
/-- The lemma: any weights `|α_{i,t}| ≤ a`, any design, general `B₁` and `B₂`, and noise. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var := CortezEichhornYu.var_genEst_le
/-- Its noiseless part, `a²(T+1)² Y² (d_in d_out/n · max B₁ B₂ + B₂)`. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var_noiseless := CortezEichhornYu.var_genEst_noiseless_le
/-- At most `d_in d_out` units have neighbourhoods overlapping `N_i`. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var_overlap := CortezEichhornYu.card_overlap_le
/-- The special case of the general variance bound with the interpolation weights, `B₁ = 1`, no
noise, and a covariance bound `B₂` on disjoint sets. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var_cov := CortezEichhornYu.var_est_le_cov
/-- The same special case in terms of `d_in d_out` and `B₂`. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var_cov_deg := CortezEichhornYu.var_est_le_cov_deg
/-- Monomials on disjoint sets of units are uncorrelated under BRD. -/
@[paper_result "Lemma gen_var_bound" (verdict := asStated)]
alias gen_var_disjoint := CortezEichhornYu.Schedule.cov_mono_disjoint

/-! ### Lemma bern_interp_bound -/
/-- Bound on a Lagrange basis polynomial at every point of `[0, 1]`. -/
@[paper_result "Lemma bern_interp_bound" (verdict := asStated)]
alias bern_interp_lag := CortezEichhornYu.abs_lag_le
/-- `|w_t| ≤ 2/Δ^T`. -/
@[paper_result "Lemma bern_interp_bound" (verdict := asStated)]
alias bern_interp_wt := CortezEichhornYu.abs_wt_le
/-- Bound on `∑ |w_t|`. -/
@[paper_result "Lemma bern_interp_bound" (verdict := asStated)]
alias bern_interp_sum := CortezEichhornYu.sum_abs_wt_le
/-- Bound on `∑ w_t²`. -/
@[paper_result "Lemma bern_interp_bound" (verdict := asStated)]
alias bern_interp_sq := CortezEichhornYu.sum_wt_sq_le

/-- The special case `var_est_le_cov` applied to a concrete design. -/
@[paper_witness "Lemma gen_var_bound"]
alias witness_gen_var_bound_applied := CortezEichhornYu.WitnessApplied.gen_var_model
/-- The general lemma applied to weights that vary across units, with Gaussian noise. -/
@[paper_witness "Lemma gen_var_bound"]
alias witness_gen_var_general := CortezEichhornYu.WitnessApplied.gen_var_general
/-- The hypotheses of `abs_wt_le` are satisfiable. -/
@[paper_witness "Lemma bern_interp_bound"]
alias witness_bern_interp_bound_applied := CortezEichhornYu.WitnessApplied.bern_interp_model

/-! ### Lemma crazy_bound -/
/-- `|ratio − 1| ≤ ab/k` for `a, b ≤ k ≤ n` and `a + b ≤ n`: the paper's `O(ab/(pn))` with
constant 1, uniformly in `a` and `b`. -/
@[paper_result "Lemma crazy_bound" (verdict := asStated) (severity := minor)]
alias crazy := CortezEichhornYu.crazy_bound
/-- The same bound in the paper's bracket notation. -/
@[paper_result "Lemma crazy_bound" (verdict := asStated) (severity := minor)]
alias crazy_bracket := CortezEichhornYu.crazy_bound_bracket
/-- The difference form used for Theorem 2: `0 ≤ [k/n]^b − [(k−a)/(n−a)]^b ≤ ab/n`. -/
@[paper_result "Lemma crazy_bound" (verdict := asStated) (severity := minor)]
alias crazy_scaled := CortezEichhornYu.scaled_crazy_bound

/-! ### Appendix extra points theorem -/
/-- Lower bound on the stage variance among weights that sum to 0 and satisfy `∑ α p = 1`. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_ge := CortezEichhornYu.Schedule.stageVar_ge
/-- The endpoint weights attain the lower bound. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_endpoint := CortezEichhornYu.Schedule.stageVar_endpoint
/-- The minimum is attained exactly at the endpoint weights. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_min_iff := CortezEichhornYu.Schedule.stageVar_eq_min_iff
/-- No weighting that is unbiased for every linear model has smaller variance than the endpoint
weighting. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_dont_help := CortezEichhornYu.Schedule.extra_points_dont_help
/-- The endpoint weighting is the only minimizer when the network constant is positive; otherwise
every unbiased weighting has variance zero. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_unique := CortezEichhornYu.Schedule.extra_points_unique
/-- A weighting is unbiased for every linear model iff `∑ α = 0` and `∑ α p = 1`. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_linear_iff := CortezEichhornYu.Schedule.unbiased_linear_iff
/-- The variance under a linear model for any weights. -/
@[paper_result "Appendix extra points theorem" (verdict := asStated) (severity := minor)]
alias extra_var_linear := CortezEichhornYu.Schedule.var_estW_linear

/-! ### Remark after Theorem 2 -/
/-- BRD with a fixed schedule: the variance tends to 0 when `n → ∞` and `d_in d_out / n → 0`, which
`d = o(log n)` implies. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_var_bern := CortezEichhornYu.variance_tendsto_bernoulli_obs
/-- The same for CRD with count gaps at least `c n`. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_var_crd := CortezEichhornYu.variance_tendsto_crd_obs
/-- `d = o(log n)` when the number of stages may grow up to `d`, for evenly spaced BRD stages. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_var_bern_growing := CortezEichhornYu.variance_tendsto_bernoulli_growing
/-- `d = o(log n)` when the degree and the number of stages may grow up to `d`, for evenly spaced
CRD stages. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_var_crd_growing := CortezEichhornYu.variance_tendsto_crd_growing
/-- On evenly spaced nodes ending at `c` or later, `Σ_t |w_t| ≤ 2(2e/c)^T`, with no factor
`T^T`. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_weights_even := CortezEichhornYu.sum_abs_wt_even_le_exp
/-- Chebyshev tail bound from the explicit variance bound, BRD without noise. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_tail := CortezEichhornYu.tail_bernoulli
/-- Chebyshev tail bound under BRD with noise. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_tail_obs := CortezEichhornYu.tail_bernoulli_obs
/-- Chebyshev tail bound under CRD with noise. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_tail_crd_obs := CortezEichhornYu.tail_crd_obs
/-- With a fixed number of stages and schedule, consistency holds under BRD without noise when
`d_in d_out / n → 0`. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_consistent := CortezEichhornYu.consistent_bernoulli
/-- Consistency under BRD with noise and a fixed schedule. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_consistent_obs := CortezEichhornYu.consistent_bernoulli_obs
/-- Consistency under CRD with noise and count gaps at least `c n`. -/
@[paper_result "Remark after Theorem 2" (verdict := conditional) (severity := remark)]
alias remark_consistent_crd := CortezEichhornYu.consistent_crd_obs

/-! ### Witnesses -/
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.unbiased`. -/
@[paper_witness "Theorem 1"]
alias witness_witness_unbiased := CortezEichhornYu.Witness.unbiased
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.variance`. -/
@[paper_witness "Theorem 1"]
alias witness_witness_variance := CortezEichhornYu.Witness.variance
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.unbiased_obs`. -/
@[paper_witness "Theorem 1"]
alias witness_witness_unbiased_obs := CortezEichhornYu.Witness.unbiased_obs
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.variance_obs`. -/
@[paper_witness "Theorem 1"]
alias witness_witness_variance_obs := CortezEichhornYu.Witness.variance_obs
/-- Non-vacuity: the hypotheses of the cited results hold in `Deg2.unbiased`. -/
@[paper_witness "Theorem 1"]
alias witness_deg2_unbiased := CortezEichhornYu.Deg2.unbiased
/-- Non-vacuity: the hypotheses of the cited results hold in `Deg2.variance`. -/
@[paper_witness "Theorem 1"]
alias witness_deg2_variance := CortezEichhornYu.Deg2.variance
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.linear_exact`. -/
@[paper_witness "Corollary 1"]
alias witness_witness_linear_exact := CortezEichhornYu.Witness.linear_exact
/-- Corollary 1 for BRD with Gaussian noise on two units: `Var ≤ 9/2`. -/
@[paper_witness "Corollary 1"]
alias witness_witness_linear_obs := CortezEichhornYu.Witness.linear_obs
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.extra_points`. -/
@[paper_witness "Appendix extra points theorem"]
alias witness_witness_extra_points := CortezEichhornYu.Witness.extra_points
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.extra_points_unique'`. -/
@[paper_witness "Appendix extra points theorem"]
alias witness_witness_extra_points_unique_prime := CortezEichhornYu.Witness.extra_points_unique'
/-- Non-vacuity: the hypotheses of the cited results hold in `Witness.unbiased_crd'`. -/
@[paper_witness "Theorem 2"]
alias witness_witness_unbiased_crd_prime := CortezEichhornYu.Witness.unbiased_crd'
/-- Non-vacuity: the hypotheses of the cited results hold in `Seq.tail`. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_tail := CortezEichhornYu.Seq.tail
/-- Non-vacuity: the hypotheses of the cited results hold in `Seq.tail_obs`. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_tail_obs := CortezEichhornYu.Seq.tail_obs
/-- Non-vacuity: the hypotheses of the cited results hold in `Seq.consistent`. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_consistent := CortezEichhornYu.Seq.consistent
/-- `consistent_bernoulli_obs` along `Fin (2k + 2)` with Gaussian noise. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_consistent_obs := CortezEichhornYu.Seq.consistent_obs
/-- `consistent_crd_obs` along `Fin (2k + 2)` with half of the units treated. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_consistent_crd := CortezEichhornYu.Seq.consistent_crd
/-- `variance_tendsto_bernoulli_growing` with `k + 1` stages. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_growing_bernoulli := CortezEichhornYu.Seq.growing_bernoulli
/-- `variance_tendsto_crd_growing` with `k + 1` stages. -/
@[paper_witness "Remark after Theorem 2"]
alias witness_seq_growing_crd := CortezEichhornYu.Seq.growing_crd
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.crazy`. -/
@[paper_witness "Lemma crazy_bound"]
alias witness_witnesscrd_crazy := CortezEichhornYu.WitnessCRD.crazy
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.cross_moment`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_cross_moment := CortezEichhornYu.WitnessCRD.cross_moment
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.cross_cov`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_cross_cov := CortezEichhornYu.WitnessCRD.cross_cov
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.cross_cov_le`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_cross_cov_le := CortezEichhornYu.WitnessCRD.cross_cov_le
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.variance_crd`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_variance_crd := CortezEichhornYu.WitnessCRD.variance_crd
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.variance_crd_two_stage`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_variance_crd_two_stage :=
    CortezEichhornYu.WitnessCRD.variance_crd_two_stage
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.variance_crd_paper`. -/
@[paper_witness "Theorem 2"]
alias witness_witnesscrd_variance_crd_paper := CortezEichhornYu.WitnessCRD.variance_crd_paper
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.linear_crd_exact`. -/
@[paper_witness "Corollary 1"]
alias witness_witnesscrd_linear_crd_exact := CortezEichhornYu.WitnessCRD.linear_crd_exact
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.linear_crd_le`. -/
@[paper_witness "Corollary 1"]
alias witness_witnesscrd_linear_crd_le := CortezEichhornYu.WitnessCRD.linear_crd_le
/-- Corollary 1 for CRD with Gaussian noise on two units: `Var ≤ 5`. -/
@[paper_witness "Corollary 1"]
alias witness_witnesscrd_linear_crd_obs := CortezEichhornYu.WitnessCRD.linear_crd_obs
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.E_estHat'`. -/
@[paper_witness "Theorem 3 bias"]
alias witness_witnesscrd_E_estHat_prime := CortezEichhornYu.WitnessCRD.E_estHat'
/-- Non-vacuity: the hypotheses of the cited results hold in `WitnessCRD.bias_tight`. -/
@[paper_witness "Theorem 3 bias"]
alias witness_witnesscrd_bias_tight := CortezEichhornYu.WitnessCRD.bias_tight
/-- With Gaussian noise the mean of `TTÊ(k̂/n)` is still `3/4`. -/
@[paper_witness "Theorem 3 bias"]
alias witness_witnesscrd_E_estHatObs := CortezEichhornYu.WitnessCRD.E_estHatObs'
/-- The noisy exponential bias bound on two units. -/
@[paper_witness "Theorem 3 bias"]
alias witness_witnesscrd_bias_obs_le := CortezEichhornYu.WitnessCRD.bias_obs_le

/-! ### Not formalized -/

/-- Theorem 3's variance bound is asymptotic: it conditions on a concentration event for `k̂` with
tuning `δ = 1/log n` and holds for sufficiently large `n`. The bias half is proved. The proof
slips (`Δ_p − δp` should be `Δ_p − 2δp_T`, a two-sided Chernoff bound without its factor 2) do not
change the `O(·)` conclusion. -/
paper_not_formalized "Theorem 3 variance" (severity := nit)

/-- The last line of the proof of Lemma `inv_bin_bound` has `np^{−β}` for `(np)^{−β}`, and its last
step needs `np ≳ log³ n`, which "large enough `n`" hides. The statement is printed correctly, and
nothing in the paper uses the lemma. -/
paper_not_formalized "Lemma inv_bin_bound" (severity := nit)

end Paper
end CortezEichhornYu
end ExperimentLib
