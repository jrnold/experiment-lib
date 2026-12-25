/-
Index of Deng, Knoblich & Lu, "Applying the Delta Method in Metric Analytics: A Practical Guide
with Novel Ideas" (arXiv:1803.06336v4), by the paper's numbering. The paper has no numbered
theorems; its numbered displays are eqs. (1)–(8) and Algorithm 1, and the other labels name the
section of an unnumbered claim. `docs/notes/deng-knoblich-lu-proof-check.md` gives the verdicts.

Not formalized: the Edgeworth expansion of Section 2.2, the interval of Section 2.1, and the
simulations. Section 4.2 is partial: the consistency of the paper's plug-in variance and the
post-adjusted interval are not proved.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic
public import ExperimentLib.Papers.DengKnoblichLu.Cluster
public import ExperimentLib.Papers.DengKnoblichLu.Quantile
public import ExperimentLib.Papers.DengKnoblichLu.MissingData
public import ExperimentLib.Papers.DengKnoblichLu.Delta
public import ExperimentLib.Papers.DengKnoblichLu.DiffMeans
public import ExperimentLib.Papers.DengKnoblichLu.Interval
public import ExperimentLib.Papers.DengKnoblichLu.ClusterModel
public import ExperimentLib.Papers.DengKnoblichLu.Coverage
public import ExperimentLib.Papers.DengKnoblichLu.QuantileCLT
public import ExperimentLib.Papers.DengKnoblichLu.GLSModel
public import ExperimentLib.Papers.DengKnoblichLu.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengKnoblichLu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Applying the Delta Method in Metric Analytics: A Practical Guide with Novel Ideas"
  authors := ["Alex Deng", "Ulf Knoblich", "Jiannan Lu"]
  arxiv := "1803.06336"
  arxivVersion := 4
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-678"]
  note := "docs/notes/deng-knoblich-lu-proof-check.md"
  folders := ["ExperimentLib/Papers/DengKnoblichLu"]
  source := .latex
  review := .rederivation

/-! ### §1–2: the Delta method, percent changes and Fieller's interval -/

/-- Eq. (1), the univariate Delta method, for `φ` differentiable at `θ`. Section 1.2 claims the
normal limit for "any continuous transformation", which is false (`eq_1_continuous`). -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := minor) (scope := cited)]
alias eq_1 := delta_univariate
/-- §1.2: continuity of `φ` is not enough. For `φ(x) = |x|` at `θ = 0`, `√n (φ(Tₙ) − φ(θ))` has no
normal limit. -/
@[paper_result "Equation (1)" (verdict := asStated) (severity := minor) (scope := cited)]
alias eq_1_continuous := delta_continuous_counterexample

/-- §2.1: `Var(Ȳ − X̄) = Var Ȳ + Var X̄ − 2 Cov(X̄, Ȳ)`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_var := variance_sub_eq
/-- §2.1: for iid pairs the covariance of two sample means is the pair covariance over `n`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_cov_mean := cov_mean_mean_iid
/-- §2.1: `Var(Δ̂) = (σy² + σx² − 2σxy)/n` for the means of `n` iid pairs. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_var_diff := variance_diff_means
/-- §2.1: `Δ̂ = Ȳ − X̄` is unbiased for `μy − μx`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_unbiased := integral_diff_means
/-- §2.1: `√n (Δ̂ − Δ) ⇒ N(0, σy² + σx² − 2σxy)`. -/
@[paper_result "Section 2.1, variance of the difference" (verdict := asStated)]
alias sec_2_1_clt := diff_means_clt

/-- §2.1's interval `Δ̂ ± z_α V̂ar(Δ̂)` should use `z_{α/2}` and the standard error; as printed its
half-width is too small by a factor of order `√n`. -/
paper_not_formalized "Section 2.1, confidence interval" (severity := minor)

/-- Eq. (2), repaired: Fieller's set for the ratio is the interval `c ± (t/|x̄|)√Q/(1 − g)` when
`g < 1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_fieller := fieller_mem_iff
/-- Eq. (2): completing the square in Fieller's quadratic. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_quad := fiellerQuad_eq
/-- Eq. (2): the radicand `Q` is nonnegative for a positive semidefinite covariance and `g ≤ 1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_Q_nonneg := fiellerQ_nonneg
/-- Eq. (2) as printed subtracts `1/(1 − g)` from the ratio interval instead of `1`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_shift := printed_center_sub
/-- Eq. (2) as printed has the wrong centre whenever Fieller's `g` is neither 0 nor 1. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_ne := printed_center_ne
/-- Eq. (2): the printed `g = n s_x² t²/x̄²` is `n²` times Fieller's `g`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := minor)]
alias eq_2_printed_g := printed_g_eq

/-- Eq. (3), exact: the first-order term is `W(x̄, ȳ)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := linearized_ratio_eq_ratioW
/-- Eq. (3), exact form of the approximation: `ȳ/x̄ − μy/μx = (μx/x̄) W(x̄, ȳ)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_exact := ratio_sub_eq
/-- Eq. (3): `W` at the sample means is the sample mean of the `Wᵢ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_mean := ratioW_mean

/-- Eq. (4): `Var W = (σy² − 2R σxy + R² σx²)/μx²`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_var := variance_ratioW
/-- Eq. (4): for iid pairs, `Var W̄ₙ = (σy² − 2R σxy + R² σx²)/(n μx²)` exactly. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_var_mean := variance_mean_ratioW
/-- Eq. (4): `√n (Ȳₙ/X̄ₙ − μy/μx) ⇒ N(0, (σy² − 2R σxy + R² σx²)/μx²)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_ratio_clt := ratio_clt
/-- Eq. (4): the percent change `(Ȳₙ − X̄ₙ)/X̄ₙ` has the same normal limit. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_pct_clt := pct_change_clt
/-- Eq. (4): the ratio metric is strongly consistent. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_consistent := ratio_ae_tendsto
/-- Eq. (4): the interval with the variance estimated from the sample covers `Δ%` with probability
tending to `P(|N(0, 1)| ≤ z)`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4_coverage := eq4_interval_coverage

/-- §2.2's Edgeworth CDF prints the coefficient `6n^{-1/2}κ` for `κ/(6√n)`, omits the curvature of
`y/x`, so that it is not the ratio's expansion, and puts the quantiles of the standardized
statistic into the interval without inverting it. Checked numerically, not in Lean. -/
paper_not_formalized "Section 2.2, Edgeworth expansion" (severity := moderate) (scope := cited)

/-- §2.2's bias correction divides by `(n x̄)²`, which gives Algorithm 1's correction over `n`. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := moderate)]
alias sec_2_2_bias_text := bias_text_eq
/-- §2.2: with `n = 2` the text's correction is `1/4` and Algorithm 1's `1/2`. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := moderate)]
alias sec_2_2_bias_ne := bias_text_ne_alg
/-- §2.2: the exact second-order expansion of the ratio, behind the correction. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := moderate)]
alias sec_2_2_second_order := ratio_sub_second_order
/-- §2.2, repaired: the second-order term of `Ȳ/X̄ − R` has mean `(R σx² − σxy)/(n μx²)`. This is
the quantity to estimate and to subtract, not add. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := moderate)]
alias sec_2_2_second_order_mean := E_second_order_term
/-- §2.2: adding the printed correction raises the bias from `1/24` to `13/216` for two draws of
`X` uniform on `{1, 2}` with `Y = 1`. -/
@[paper_result "Section 2.2, bias correction" (verdict := corrected) (severity := moderate)]
alias sec_2_2_bias_example := pestText_bias_example

/-- Algorithm 1: `vest` is eq. (4)'s variance (right as printed, apart from the `s_{xt}` typo). -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_vest := vestAlg_eq_ratio_variance
/-- Algorithm 1, repaired: the second-order term of `Ȳ/X̄ − R` has mean `(R σx² − σxy)/(n μx²)`,
of which `bc` is the plug-in. So `bc` should be subtracted; `pest` adds it. -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_bc := E_second_order_term
/-- Algorithm 1: for two draws of `X` uniform on `{1, 2}` with `Y = 1`, `pest` has bias `17/216`,
against `1/24` with no correction and `1/216` with `bc` subtracted. -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_bias_example := pestAlg_bias_example
/-- Algorithm 1: the interval covers `Δ%` with probability tending to `P(|N(0, 1)| ≤ z)`, whether
`bc` is added, subtracted, or left out; the sign matters only at higher order. -/
@[paper_result "Algorithm 1" (verdict := corrected) (severity := moderate)]
alias alg_1_coverage := delta_interval_coverage

/-! ### §3: cluster randomization -/

/-- Eq. (5): `(σ² + τ²)(1 + (m − 1)ρ)/(K m) = (σ² + m τ²)/(K m)`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_algebra := donner_eq
/-- Eq. (5) from the two-level model: conditionally independent observations with mean `μᵢ` and
variance `σ²` given the cluster parameters, and independent `μᵢ` with variance `τ²`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_two_level := donner_two_level
/-- Eq. (5): the model gives `Cov(Yᵢⱼ, Yᵢ'ⱼ') = 1{i = i'}(τ² + 1{j = j'} σ²)`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_cov := covariance_two_level
/-- Eq. (5) from that covariance structure alone. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5 := variance_cluster_mean
/-- Eq. (5), first extreme case: `σ = 0` gives `ρ = 1` and `τ²/K`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_sigma_zero := donner_sigma_zero
/-- Eq. (5), second extreme case: `τ = 0` gives `σ²/(K m)`. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := remark)]
alias eq_5_tau_zero := donner_tau_zero

/-- §3.2: the analysis-unit mean is `S̄/N̄`, a ratio of randomization-unit means. -/
@[paper_result "Section 3.2, ratio representation" (verdict := asStated)]
alias sec_3_2_ratio := clusterMean_eq_ratio

/-- Eq. (6), the unit-of-analysis argument: `√K (Ȳ − μS/μN)` has the Delta-method normal limit
with clusters as the iid unit. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := cluster_clt
/-- Eq. (6) with `Var N = Cov(S, N) = 0` and `σS² = m σ² + m² τ²` put in by hand is eq. (5). -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6_const_size := clusterVar_eq_of_const_size

/-- §3.3, repaired: weighted and plain means of cluster means agree iff sizes and means are
uncorrelated across clusters. -/
@[paper_result "Section 3.3, weighted and unweighted means" (verdict := corrected)
  (severity := minor)]
alias sec_3_3_iff := weighted_eq_unweighted_iff
/-- §3.3: sizes `(1, 2, 3)` and means `(0, 1, 0)` give `1/3` both ways, against the "only if". -/
@[paper_result "Section 3.3, weighted and unweighted means" (verdict := corrected)
  (severity := minor)]
alias sec_3_3_counterexample := weighted_eq_unweighted_counterexample

/-! ### §4: quantile metrics -/

/-- Eq. (7), the quantile CLT for iid observations, when `F` has a positive derivative at the
quantile. -/
@[paper_result "Equation (7)" (verdict := asStated) (scope := cited)]
alias eq_7_iid := quantile_clt_iid
/-- Eq. (7) for clustered observations, with `σ²/n` the variance of eq. (6) for the indicators. -/
@[paper_result "Equation (7)" (verdict := asStated) (scope := cited)]
alias eq_7_clustered := quantile_clt_clustered

/-- §4.2: `x₍ᵣ₎ ≤ q ↔ r ≤ #{i : xᵢ ≤ q}`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_duality := orderStat_le_iff
/-- §4.2: `x₍L₎ ≤ q < x₍U₎ ↔ L ≤ n Ȳ < U`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_outer := outerCI_iff
/-- §4.2: the coverage event equals the count event as a set, for any joint law. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_event := outerCI_event_eq
/-- §4.2: with ranks `⌈n(p − h)⌉` and `⌊n(p + h)⌋ + 1` the interval covers `q` iff `|Ȳ − p| ≤ h`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_ranks := outerCI_ranks_iff
/-- §4.2: the traditional interval for iid data has asymptotic coverage `P(|N(0, 1)| ≤ z)`. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_coverage_iid := outerCI_coverage_iid
/-- §4.2: the pre-adjusted interval for clustered data has the same asymptotic coverage for any
consistent estimate of eq. (6)'s variance. That the paper's plug-in is consistent, and the
post-adjusted interval, are not proved. -/
@[paper_result "Section 4.2, outer confidence interval" (verdict := partialProof)
  (severity := remark)]
alias sec_4_2_coverage_clustered := outerCI_coverage_clustered

/-- §4.2's pre-adjustment step 5, repaired: the ranks are `n(p ± z σ/√n)`, for any consistent
estimate of the clustered ratio variance. -/
@[paper_result "Section 4.2, pre-adjustment step 5" (verdict := corrected) (severity := minor)]
alias step_5_repaired := outerCI_coverage_clustered
/-- §4.2's pre-adjustment step 5 as printed, `n(p ± z σ)`: for `n = 10000`, `p = .95` and
`z = 1.96` the upper rank exceeds `n`. -/
@[paper_result "Section 4.2, pre-adjustment step 5" (verdict := corrected) (severity := minor)]
alias step_5_printed := printed_ranks_example

/-! ### §5: missing data and within-subject analyses -/

/-- §5.2: after augmentation the mean over present users is `X̄ₜ/Īₜ`. -/
@[paper_result "Section 5.2, data augmentation" (verdict := asStated)]
alias sec_5_2_augment := augmented_mean_eq
/-- §5.2: the covariance of two linearized ratios from the covariance matrix of the four means. -/
@[paper_result "Section 5.2, data augmentation" (verdict := asStated)]
alias sec_5_2_cov := cov_ratioW

/-- Eq. (8) and §5.2: if `E X̄ = Mθ` and `Cov X̄ = Σ_X`, then `θ̂` has mean `θ` and covariance
`(Mᵀ Σ_X⁻¹ M)⁻¹`, the inverse Fisher information. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_gls := gls_mean_cov
/-- Eq. (8) and §5.2: `θ̂` is the unique minimizer of `(x − Mβ)ᵀ Σ_X⁻¹ (x − Mβ)`, so it is the
normal maximum likelihood estimate. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_mle := gls_unique_minimizer
/-- Eq. (8): the matrix identity `A M = 1` behind unbiasedness. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_unbiased := gls_unbiased
/-- Eq. (8): the matrix identity `A Σ Aᵀ = (Mᵀ Σ⁻¹ M)⁻¹` behind the variance. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_cov := gls_cov
/-- Eq. (8): for the cross-over model with `Σ_X = diag(Σ, Σ)`, the GLS estimate of `Δ` is
`((b + c)(X̄₁₁ − X̄₂₁) + (a + c)(X̄₂₂ − X̄₁₂))/(a + b + 2c)`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_crossover_gls := crossoverW_eq_gls
/-- Eq. (8): that estimate has mean `Δ` and variance `2(ab − c²)/(a + b + 2c)`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_crossover_estimator := crossover_estimator
/-- Eq. (8): the weights return `Δ` from the mean vector. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_crossover := crossover_unbiased
/-- Eq. (8): the variance formula as algebra, when both groups share `Σ`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_crossover_var := crossover_var
/-- Eq. (8): equal weights `(1, −1, −1, 1)/2` when the period variances agree. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_equal_var := crossover_equal_var
/-- §5.2: `Σ_X = diag(Σ, Σ)` does not follow from random assignment. If treatment changes the
variance from `1` to `2`, using group I's `Σ` for both groups claims `4/3` where it is `5/3`. -/
@[paper_result "Equation (8)" (verdict := asStated) (severity := minor)]
alias eq_8_common_cov := crossover_common_cov_fails

/-- The simulations of Sections 2.3, 3.3, 4.3 and 5.3 (Tables 1–5) are empirical. Table 4's
variance for the mixed effect model is ten times smaller than Table 3's standard error implies. -/
paper_not_formalized "Simulations" (severity := nit) (scope := noClaim)

/-! ### Witnesses -/

/-- The hypotheses of `delta_univariate` are satisfiable. -/
@[paper_witness "Equation (1)"]
alias witness_delta_univariate_applied := WitnessApplied.delta_univariate_model
/-- The hypotheses of `diff_means_clt` are satisfiable. -/
@[paper_witness "Section 2.1, variance of the difference"]
alias witness_diff_means_clt_applied := WitnessApplied.diff_means_clt_model
/-- The hypotheses of `cov_mean_mean_iid` are satisfiable. -/
@[paper_witness "Section 2.1, variance of the difference"]
alias witness_cov_mean_mean_iid_applied := WitnessApplied.cov_mean_mean_iid_model
/-- The hypotheses of `ratioW_mean` are satisfiable. -/
@[paper_witness "Equation (3)"]
alias witness_ratioW_mean_applied := WitnessApplied.ratioW_mean_model
/-- The hypotheses of `ratio_clt` are satisfiable. -/
@[paper_witness "Equation (4)"]
alias witness_ratio_clt_applied := WitnessApplied.ratio_clt_model
/-- The hypotheses of `E_second_order_term` are satisfiable. -/
@[paper_witness "Algorithm 1"]
alias witness_E_second_order_term_applied := WitnessApplied.E_second_order_term_model
/-- The hypotheses of `E_second_order_term` are satisfiable. -/
@[paper_witness "Section 2.2, bias correction"]
alias witness_second_order_mean_applied := WitnessApplied.E_second_order_term_model
/-- The hypotheses of `donner_two_level` are satisfiable. -/
@[paper_witness "Equation (5)"]
alias witness_donner_two_level_applied := WitnessApplied.donner_two_level_model
/-- The hypotheses of `clusterMean_eq_ratio` are satisfiable. -/
@[paper_witness "Section 3.2, ratio representation"]
alias witness_clusterMean_eq_ratio_applied := WitnessApplied.clusterMean_eq_ratio_model
/-- The hypotheses of `cluster_clt` are satisfiable. -/
@[paper_witness "Equation (6)"]
alias witness_cluster_clt_applied := WitnessApplied.cluster_clt_model
/-- The hypotheses of `quantile_clt_iid`, and through it of `quantile_clt_clustered`, are
satisfiable. -/
@[paper_witness "Equation (7)"]
alias witness_quantile_clt_iid_applied := WitnessApplied.quantile_clt_iid_model
/-- The hypotheses of `outerCI_coverage_iid` are satisfiable. -/
@[paper_witness "Section 4.2, outer confidence interval"]
alias witness_outerCI_coverage_iid_applied := WitnessApplied.outerCI_coverage_iid_model
/-- The hypotheses of `outerCI_coverage_clustered` are satisfiable. -/
@[paper_witness "Section 4.2, outer confidence interval"]
alias witness_outerCI_coverage_clustered_applied :=
  WitnessApplied.outerCI_coverage_clustered_model
/-- The hypotheses of `outerCI_coverage_clustered` are satisfiable. -/
@[paper_witness "Section 4.2, pre-adjustment step 5"]
alias witness_step_5_applied := WitnessApplied.outerCI_coverage_clustered_model

end Paper
end DengKnoblichLu
end ExperimentLib
