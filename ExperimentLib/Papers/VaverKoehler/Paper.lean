/-
Index of Vaver and Koehler, "Measuring Ad Effectiveness Using Geo Experiments" (Google Inc.
technical report, 2011; not on arXiv), by equation and section.
`docs/notes/vaver-koehler-2011-proof-check.md` gives the verdicts.

Settings: the geo-level regression of Equation (1), fit by weighted least squares with weights
`w_i = 1/y_{i,0}` and errors of variance `σ² y_{i,0}` (`Basic.lean`, `Variance.lean`); the spend
side and the rank-and-group assignment (`ExperimentLib/Statistics/GeoExperiments/Basic.lean`);
finite arithmetic for Section 4 and footnote 2 (`Arithmetic.lean`).

Not formalized: Equations (2) and (7) (model fits with no exact claim), the half-width rule and
the empirical claims of Section 5.
-/
module

public import ExperimentLib.Papers.VaverKoehler.Variance
public import ExperimentLib.Papers.VaverKoehler.Arithmetic
public import ExperimentLib.Statistics.GeoExperiments.Basic
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace VaverKoehler
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.GeoExperiments

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Measuring Ad Effectiveness Using Geo Experiments"
  authors := ["Jon Vaver", "Jim Koehler"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Google Inc. technical report (2011)"
  license := "Google Inc., \"Confidential and Proprietary\" footer (no open licence)"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/vaver-koehler-2011-proof-check.md"
  folders := ["ExperimentLib/Papers/VaverKoehler"]
  source := .pdfText
  review := .rederivation

/-! ### Section 3: the linear model -/

/-- Equation (1): the design matrix, columns `1`, `y_{i,0}`, `δ_i`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_design := geoDesign
/-- Equation (1): the weights `w_i = 1/y_{i,0}`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_weights := geoWeights
/-- Equation (1): the mean `β₀ + β₁ y_{i,0} + β₂ δ_i`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1_mean := geoDesign_mulVec

/-- A WLS fit of the spend model on the control geos; its coefficients enter Equation (3) as
given numbers, and there is no claim about the fit to prove. -/
paper_not_formalized "Equation (2)" (scope := definition)

/-- Equation (3): the ad spend differential, test spend minus the counterfactual. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3 := spendDifferential
/-- Equation (3): in treatment geos, `δ_i = s_{i,1} - (γ₀ + γ₁ s_{i,0})`. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3_treated := spendDifferential_of_mem
/-- Equation (3): control geos have zero differential. -/
@[paper_result "Equation (3)" (verdict := asStated) (scope := definition)]
alias eq_3_control := spendDifferential_of_not_mem

/-! ### Section 5: design -/

/-- Equation (4) holds for the paper's weights `w_i = 1/y_{i,0}`, with unweighted means as
printed; "`σ_ε` is the residual variance" should read `σ_ε²`. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4 := var_wlsEstimate_beta2_eq_eq4
/-- Side result, not a claim of the paper (whose weights are `1/y_{i,0}`): with weights
`(1, 1, 1, 2)` the formula of Equation (4) gives `20/17` against the true `46/39`. -/
@[paper_result "Equation (4)" (verdict := asStated) (severity := nit)]
alias eq_4_general_weights := eq4_general_weights_counterexample

/-- Equation (5): `ρ²_{yδ}`, with unweighted means. -/
@[paper_result "Equation (5)" (verdict := asStated) (scope := definition)]
alias eq_5 := rhoSq

/-- Equation (6): the proportional allocation, reading the unindexed sum as over `T` (the
paper's own convention elsewhere would be all `N` geos; suspected). -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := nit)]
alias eq_6 := propAllocation
/-- Equation (6): the allocation adds up to the aggregate `Δ` over the treatment geos. -/
@[paper_result "Equation (6)" (verdict := asStated) (severity := nit)]
alias eq_6_sum := sum_propAllocation

/-- An approximation of `σ_ε` by the residual variance of a reduced model on pseudo data; a
heuristic with no exact claim. -/
paper_not_formalized "Equation (7)" (scope := imprecise)

/-- Ranking geos and treating one per group of `M` treats `N/M` geos. -/
@[paper_result "Section 5, rank-and-group assignment" (verdict := asStated)]
alias sec5_rankGroup_card := card_rankGroupTreated
/-- Each geo is treated in a fraction `1/M` of the equally likely assignments. -/
@[paper_result "Section 5, rank-and-group assignment" (verdict := asStated)]
alias sec5_rankGroup_prob := card_rankGroup_choices_mem

/-- `2 √(average variance)`: a rule of thumb (2 for `z_{0.975}`), a definition with no claim. -/
paper_not_formalized "Section 5, half width" (scope := definition)

/-- The 10% reduction, the optimism of reusing pretest data, and Figure 5 are empirical, on data
not in the paper. -/
paper_not_formalized "Section 5, empirical claims" (scope := noClaim)

/-! ### Section 4 and footnote 2 -/

/-- Section 4: `1/3` click per dollar is a CPIC of `$3`. -/
@[paper_result "Section 4, CPIC" (verdict := asStated)]
alias sec4_cpic := section4_cpic
/-- Section 4: CPC `$2.40` underestimates CPIC `$3` by `20%`. -/
@[paper_result "Section 4, CPIC" (verdict := asStated)]
alias sec4_underestimate := section4_underestimate

/-- Footnote 2: the incremental fraction of paid clicks is `CPC / CPIC`. -/
@[paper_result "Footnote 2" (verdict := asStated)]
alias fn2_iac_eq := footnote2_iac_eq
/-- Footnote 2: `IAC = 2.40 / 3 = 80%`. -/
@[paper_result "Footnote 2" (verdict := asStated)]
alias fn2_iac := footnote2_iac

/-! ### Appendix -/

/-- Equation (8) as printed, with error `ε_i`, fails (an `N = 1` instance): centering leaves
`ε_i - ε̄`, so Equation (10) does not apply to the centered model. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_counterexample := eq8_counterexample
/-- Equation (8) corrected: the centered model's error is `ε_i - ε̄`. -/
@[paper_result "Equation (8)" (verdict := corrected) (severity := minor)]
alias eq_8_corrected := eq8_corrected

/-- Equation (10): the WLS covariance `σ²(XᵀWX)⁻¹`, for uncorrelated errors of variance
`σ²/w_i`. -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10 := cov_wlsEstimate
/-- Equation (10) for the design and weights of Equation (1). -/
@[paper_result "Equation (10)" (verdict := asStated)]
alias eq_10_geo := cov_geo_wlsEstimate

/-- Equation (12) is wrong in its `var(β₁)` entry even with the paper's weights: `11/32` against
the true `15/32`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_counterexample := eq12_var_beta1_counterexample
/-- Equation (12) corrected: its `var(β₂)` and covariance entries are right when
`w_i y_{i,0} = 1`. -/
@[paper_result "Equation (12)" (verdict := corrected) (severity := minor)]
alias eq_12_corrected := eq12_corrected

/-- Equation (13): the `(2, 2)` entry of a two-column `(XᵀWX)⁻¹`. -/
@[paper_result "Equation (13)" (verdict := asStated)]
alias eq_13 := inv_wlsGram_two_one_one

/-- Equation (14) corrected: the identity holds with `1 - ρ²`. -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := nit)]
alias eq_14 := eq14
/-- Equation (14) as printed, with `(1 - ρ)²`, fails at `a = b = 1`, `ρ = 1/2`. -/
@[paper_result "Equation (14)" (verdict := corrected) (severity := nit)]
alias eq_14_printed := eq14_printed_counterexample

end Paper
end VaverKoehler
end ExperimentLib
