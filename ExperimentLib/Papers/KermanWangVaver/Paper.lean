/-
Index of Kerman, Wang, and Vaver, "Estimating Ad Effectiveness using Geo Experiments in a
Time-Based Regression Framework" (Google Inc. technical report, March 2017; not on arXiv), by
equation and section. `docs/notes/kerman-wang-vaver-2017-proof-check.md` gives the verdicts.

Settings: the time-based regression of Equation (1) and the posterior moments of the cumulative
effect (`Basic.lean`); the scale of iROAS as the periods change (`Asymptotics.lean`); the design
process and Section 9.6 (`Design.lean`); the slope of Section 9.7 (`Deming.lean`); the
simulation model of Section 5.1 (`Simulation.lean`); the t posterior's moments (`Posterior.lean`).

Not formalized: Section 5.2 (simulation results).
-/
module

public import ExperimentLib.Papers.KermanWangVaver.Deming
public import ExperimentLib.Papers.KermanWangVaver.Design
public import ExperimentLib.Papers.KermanWangVaver.Simulation
public import ExperimentLib.Papers.KermanWangVaver.Posterior
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace KermanWangVaver
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.Regression
open Filter Topology

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Estimating Ad Effectiveness using Geo Experiments in a Time-Based Regression Framework"
  authors := ["Jouni Kerman", "Peng Wang", "Jon Vaver"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Google Inc. technical report (March 2017)"
  license := "none stated (Google Research publication 45950; no open licence)"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/kerman-wang-vaver-2017-proof-check.md"
  folders := ["ExperimentLib/Papers/KermanWangVaver"]
  source := .pdfText
  review := .rederivation

/-! ### Section 3.2 and Appendix 9.1: the model and the cumulative effect -/

/-- Equation (1): the design matrix, rows `(1, x_t)`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_design := simpleDesign
/-- Equation (1): the mean `α + β x_t`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_mean := simpleDesign_mulVec

/-- Section 9.1: only the moment claim is formalized; the t law with `n - 2` degrees of freedom
has a standard deviation exactly when `n > 4`, as the paper says. The normal and t posteriors
under the flat prior (Gelman et al. 2013) are not formalized. -/
@[paper_result "Section 9.1, posterior" (verdict := partialProof)]
alias sec_9_1_sd_defined_iff := sq_integrable_studentT_iff

/-- Equation (2): the cumulative effect; the sign of `ε_t^*` in the last expression should be
minus. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := nit)]
alias eq_2_corrected := eq2_sum_sub
/-- Equation (2) as printed differs from `Σ_t (y_t - y_t^*)` when `Σ_t ε_t^* ≠ 0`. -/
@[paper_result "Equation (2)" (verdict := corrected) (severity := nit)]
alias eq_2_printed_counterexample := eq2_printed_counterexample

/-- Equations (3) and (4): `E Δ(T) = T (ȳ_T - E(α) - x̄_T E(β))`. -/
@[paper_result "Equations (3) and (4)" (verdict := asStated)]
alias eq_3_4 := eq34

/-- Equation (5): the conditional variance of `Δ(T)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5 := eq5

/-- Equation (6): the scale `T s (v_α + 2 x̄_T v_{αβ} + v_β x̄_T² + 1/T)^{1/2}`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := eq6

/-- Equation (7): the posterior mean of iROAS. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := eq7

/-- Equation (8): the scale of the posterior of iROAS, (6) divided by `c̄ T`. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := eq8

/-! ### Appendix 9.3 to 9.5: the periods -/

/-- Equation (9): `V = (1/n)(1/Var(x)) [[(1/n) Σ x_i², -x̄_n], [-x̄_n, 1]]`. -/
@[paper_result "Equation (9)" (verdict := asStated)]
alias eq_9 := inv_gram_simpleDesign

/-- Equation (10) holds, with the `O(1/n)` term explicit. At fixed `s` the scale approaches its
floor at rate `1/n`, so the paper's `1/√n` is an upper bound; `σ_0/(c̄ √T)` is the limit of the
scale, not of the interval's width, which also has the t quantile. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := nit)]
alias eq_10_identity := eq10_identity
/-- Equation (10): the excess of (8) over `s/(c̄ √T)` is `O(1/n)`. -/
@[paper_result "Equation (10)" (verdict := asStated) (severity := nit)]
alias eq_10_excess_le := eq10_excess_le

/-- Equation (11): the limit of (8) as `T → ∞`. -/
@[paper_result "Equation (11)" (verdict := asStated)]
alias eq_11 := eq11_tendsto
/-- Section 9.4: the scale (8) decreases in `T`. -/
@[paper_result "Equation (11)" (verdict := asStated)]
alias eq_11_antitone := eq8_antitone_T

/-- Equation (11) applied to the pretest series `0, 1, 2`, with `s = c̄ = 1` and `x̄_T = 1`. -/
@[paper_witness "Equation (11)"]
theorem eq_11_witness :
    Tendsto (fun T : ℕ ↦ scaleIROAS (pretestV ![(0 : ℝ), 1, 2]) 1 1 T 1) atTop
      (𝓝 (1 / 1 * Real.sqrt (tbrQuad (pretestV ![(0 : ℝ), 1, 2]) 1))) :=
  eq_11 _ 1 1 tendsto_const_nhds

/-- Equation (12) is right, but the scale grows like `T`, not `√T`, for large `T`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12 := eq12_eq_scaleIROAS
/-- Equation (12): `(s √T / C)(1 + T Q_T)^{1/2}`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_identity := eq12_identity
/-- Equation (12): (12)/`T` tends to `(s/C) √Q`, with `Q = v_α + 2 x̄ v_{αβ} + v_β x̄²`, which is
positive when `s`, `C`, and `Q` are. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_linear := eq12_div_T_tendsto
/-- Equation (12): (12)/`√T` tends to infinity. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_not_sqrt := eq12_not_sqrt_rate
/-- Equation (12): (12)/`√T` has no finite limit. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_no_sqrt_limit := eq12_no_sqrt_limit
/-- The quadratic form under (12) is positive for `V = (X'X)⁻¹`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := moderate)]
alias eq_12_quad_pos := tbrQuad_pretestV_pos

/-- Equation (12) applied to the pretest series `0, 1, 2`, with `s = C = 1` and `x̄_T = 1`: the
scale divided by `√T` tends to infinity. -/
@[paper_witness "Equation (12)"]
theorem eq_12_witness :
    Tendsto (fun T : ℕ ↦ scale12 (pretestV ![(0 : ℝ), 1, 2]) 1 1 T 1 / Real.sqrt T) atTop
      atTop :=
  eq_12_not_sqrt _ one_pos one_pos tendsto_const_nhds <|
    eq_12_quad_pos _ (by simp) (by norm_num [sVar, sMeanSq, sMean, Fin.sum_univ_three]) 1

/-! ### Appendix 9.6: group volumes -/

/-- Section 9.6: `v_α` is unchanged when `x` is rescaled. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_v_alpha := section96_v_alpha
/-- Section 9.6: `v_{αβ}` is scaled by `1/κ_x`. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_v_alpha_beta := section96_v_alpha_beta
/-- Section 9.6: `v_β` is scaled by `1/κ_x²`. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_v_beta := section96_v_beta
/-- Section 9.6: the terms under the square root of (8) do not change. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_quad := section96_quad
/-- Section 9.6: the residuals do not change. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_resid := section96_resid
/-- Section 9.6: the scale (8) does not change. -/
@[paper_result "Section 9.6, control group volume" (verdict := asStated)]
alias sec_9_6_control := section96_control

/-- Section 9.6: `s` scales with `y`. -/
@[paper_result "Section 9.6, treatment group volume" (verdict := corrected) (severity := minor)]
alias sec_9_6_residSD := section96_residSD_smul
/-- Section 9.6: the scale (8) scales with `y`; halving the treatment volume halves it. -/
@[paper_result "Section 9.6, treatment group volume" (verdict := corrected) (severity := minor)]
alias sec_9_6_treatment := section96_treatment
/-- Section 9.6: a larger treatment group does not "lower uncertainty": at fixed cost it raises
the scale (8). -/
@[paper_result "Section 9.6, treatment group volume" (verdict := corrected) (severity := minor)]
alias sec_9_6_treatment_larger := section96_treatment_lt
/-- Section 9.6, corrected: if the cost grows in proportion to the treatment group's volume, the
scale (8) does not change. -/
@[paper_result "Section 9.6, treatment group volume" (verdict := corrected) (severity := minor)]
alias sec_9_6_treatment_cost := section96_treatment_cost

/-! ### Appendix 9.7: TBR-OR -/

/-- Section 9.7: with the variance ratio estimated by `Var(y)/Var(x)`, the correlation cancels
from the slope, which is `±(Var(y)/Var(x))^{1/2}`. -/
@[paper_result "Section 9.7, TBR-OR" (verdict := corrected) (severity := moderate)]
alias sec_9_7_slope := demingSlope_varRatio
/-- Section 9.7: so a correlation near 0 does not make the slope large; only its sign is
unstable. -/
@[paper_result "Section 9.7, TBR-OR" (verdict := corrected) (severity := moderate)]
alias sec_9_7_slope_abs := abs_demingSlope_varRatio

/-! ### Section 4: the design process -/

/-- Section 4.1, step 1: in the paired assignment each geo is treated in half the
assignments. -/
@[paper_result "Section 4.1, step 1" (verdict := asStated) (scope := definition)]
alias sec_4_1_pairs := card_pair_choices_mem

/-- Section 4.1, step 3: the `T` circular data sets are distinct as sequences. -/
@[paper_result "Section 4.1, step 3" (verdict := asStated) (severity := remark)]
alias sec_4_1_window_injective := window_injective
/-- Section 4.1, step 3: the paper's `D_{T-1}`. -/
@[paper_result "Section 4.1, step 3" (verdict := asStated) (severity := remark)]
alias sec_4_1_window_example := window_T_sub_one
/-- Section 4.1, step 3: as day sets they coincide once `N_exp ≥ T`. -/
@[paper_result "Section 4.1, step 3" (verdict := asStated) (severity := remark)]
alias sec_4_1_window_univ := window_image_eq_univ

/-- Section 4.2: with the same `Δ_resp`, the event `Δ_resp/(f Δ_cost) < u/f` is
`Δ_resp/Δ_cost < u`. -/
@[paper_result "Section 4.2, ad spend intensity" (verdict := asStated) (severity := remark)]
alias sec_4_2_event := section42_event
/-- Section 4.2: the probabilities agree. -/
@[paper_result "Section 4.2, ad spend intensity" (verdict := asStated) (severity := remark)]
alias sec_4_2_measure := section42_measure
/-- Section 4.2: if both quantiles are divided by `f`, so is the half-width. -/
@[paper_result "Section 4.2, ad spend intensity" (verdict := asStated) (severity := remark)]
alias sec_4_2_halfWidth := section42_halfWidth
/-- Section 4.2: the scale (8) is divided by `f`, even if `Δ_resp` changes with the spend. -/
@[paper_result "Section 4.2, ad spend intensity" (verdict := asStated) (severity := remark)]
alias sec_4_2_scale := section42_scale

/-- Section 4.3: `0.5 · 22,000/20,000 = 0.55`. -/
@[paper_result "Section 4.3" (verdict := asStated) (scope := numerical)]
alias sec_4_3_rescaled := section43_rescaled
/-- Section 4.3: `20,000 · 0.55 = 11,000`. -/
@[paper_result "Section 4.3" (verdict := asStated) (scope := numerical)]
alias sec_4_3_predicted := section43_predicted
/-- Section 4.3: `18,273 · 0.62 = 11,329.26`, printed `11,329`. -/
@[paper_result "Section 4.3" (verdict := asStated) (scope := numerical)]
alias sec_4_3_actual := section43_actual
/-- Section 4.3: the difference is about 3%. -/
@[paper_result "Section 4.3" (verdict := asStated) (scope := numerical)]
alias sec_4_3_three_percent := section43_three_percent

/-! ### Section 5: simulation -/

/-- Section 5.1: `Cov(y_it, y_jt) = m_i m_j c_w²/4`, for uncorrelated components. -/
@[paper_result "Section 5.1, correlation" (verdict := conditional) (severity := remark)]
alias sec_5_1_cov := cov_y_eq
/-- Section 5.1: `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`, for uncorrelated components (not stated
in the paper). -/
@[paper_result "Section 5.1, correlation" (verdict := conditional) (severity := remark)]
alias sec_5_1_cor := cor_y_eq

/-- Section 5.1: the coefficient of variation of `y_it` is `c/2`, not the `c` the paper calls
the total coefficient of variation. -/
@[paper_result "Section 5.1, coefficient of variation" (verdict := corrected) (severity := minor)]
alias sec_5_1_cv := cv_y_eq_half
/-- Section 5.1: `E y_it = m_i`. -/
@[paper_result "Section 5.1, coefficient of variation" (verdict := corrected) (severity := minor)]
alias sec_5_1_mean := mean_y_eq
/-- Section 5.1: `Var y_it = m_i² (c_w² + c_z²)/4`. -/
@[paper_result "Section 5.1, coefficient of variation" (verdict := corrected) (severity := minor)]
alias sec_5_1_variance := variance_y_eq
/-- Section 5.1: `c_w² = ρ c²` and `c_z² = (1 - ρ) c²`. -/
@[paper_result "Section 5.1, coefficient of variation" (verdict := corrected) (severity := minor)]
alias sec_5_1_rho := rho_mul_csq

/-- Empirical coverage and bias from simulation; no mathematical claim to formalize. -/
paper_not_formalized "Section 5.2" (scope := noClaim)

end Paper
end KermanWangVaver
end ExperimentLib
