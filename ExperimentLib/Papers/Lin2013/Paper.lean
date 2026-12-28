/-
Index of Lin, "Agnostic notes on regression adjustments to experimental data: Reexamining Freedman's
critique" (Annals of Applied Statistics 7(1), 2013; arXiv:1208.2301v2), by the paper's numbering.
Lemmas 1-9 and Condition 4 are those of the proof supplement. Results without a number are labeled
by section. `docs/notes/lin-2013-proof-check.md` gives the findings and what is not formalized.
-/
module

public import ExperimentLib.Papers.Lin2013.Witness
public import ExperimentLib.Papers.Lin2013.ConstantEffect
public import ExperimentLib.Papers.Lin2013.FiniteSample
public import ExperimentLib.Papers.Lin2013.Poststratification
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.Lin2013.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Agnostic Notes on Regression Adjustments to Experimental Data: Reexamining \
    Freedman's Critique"
  authors := ["Winston Lin"]
  arxiv := "1208.2301"
  arxivVersion := 2
  venue := "Annals of Applied Statistics 7(1), 295-318 (2013)"
  doi := "10.1214/12-AOAS583"
  source := .latex
  review := .rederivation
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-877"]
  note := "docs/notes/lin-2013-proof-check.md"
  folders := ["ExperimentLib/Papers/Lin2013"]

/-! ### Setting and estimators -/

/-- The observed outcome `Y = a T + b (1 - T)`. The law of `T` is `Populations.law`. -/
@[paper_result "Section 2.1" (verdict := asStated) (scope := definition)]
alias sec_2_1_observed := observed
/-- The average treatment effect. -/
@[paper_result "Section 2.1" (verdict := asStated) (scope := definition)]
alias sec_2_1_ate := ate
/-- A simple random sample of `nA n` subjects gets treatment `A`. -/
@[paper_result "Section 2.1" (verdict := asStated) (scope := definition)]
alias sec_2_1_law := Populations.law
/-- The difference in means. -/
@[paper_result "Section 2.2" (verdict := asStated) (scope := definition)]
alias sec_2_2_unadj := ateUnadj
/-- The usual adjustment; the difference in means if the regressors are collinear, as in the
supplement. -/
@[paper_result "Section 2.2" (verdict := asStated) (scope := definition)]
alias sec_2_2_adj := ateAdj
/-- The interacted adjustment, with the same convention. -/
@[paper_result "Section 2.2" (verdict := asStated) (scope := definition)]
alias sec_2_2_interact := ateInteract
/-- With indicators of a categorical variable as covariates, `ATÊ_interact` is the poststratified
estimator, when each subgroup has members in both treatment groups. -/
@[paper_result "Section 2.2 (poststratification)" (verdict := asStated)]
alias sec_2_2_poststratification := ateInteract_eq_postStrat

/-! ### The sampling analogy -/

/-- `ATÊ_interact` is the difference of the regression estimators with slopes from separate
regressions in the two groups. -/
@[paper_result "Section 3 (regression estimators)" (verdict := asStated)]
alias sec_3_interact := ateInteract_eq
/-- `ATÊ_adj` is the difference of the regression estimators with the pooled slope. -/
@[paper_result "Section 3 (regression estimators)" (verdict := asStated)]
alias sec_3_adj := ateAdj_eq
/-- The sample mean, and any regression estimator with a fixed slope, is unbiased. -/
@[paper_result "Section 3 (regression estimators)" (verdict := asStated)]
alias sec_3_unbiased := integral_regMean
/-- The fixed-slope estimator is the sample mean of `y - q (z - z̄)`. -/
@[paper_result "Section 4.1 (fixed slope)" (verdict := asStated)]
alias sec_4_1_mean := regMean_eq_armMean
/-- Its variance, with the finite-population correction. -/
@[paper_result "Section 4.1 (fixed slope)" (verdict := asStated)]
alias sec_4_1_variance := variance_regMean
/-- The population least squares slope minimizes the variance. -/
@[paper_result "Section 4.1 (fixed slope)" (verdict := asStated)]
alias sec_4_1_pls := variance_plsSlope_le
/-- The minimum is below the variance of the sample mean unless `q_PLS = 0`. -/
@[paper_result "Section 4.1 (fixed slope)" (verdict := asStated)]
alias sec_4_1_pls_lt := variance_plsSlope_lt
/-- The OLS and PLS estimators differ by the product of the errors in the slope and in the mean of
the covariate. -/
@[paper_result "Section 4.1 (OLS slope)" (verdict := conditional) (severity := remark)]
alias sec_4_1_difference := regMean_sub
/-- The slope error is `O_p(1 / √n)` under Conditions 1-3. -/
@[paper_result "Section 4.1 (OLS slope)" (verdict := conditional) (severity := remark)]
alias sec_4_1_slope_error := Conditions.bounded_slope_error
/-- The errors of `z̄_S` and of the PLS estimator are `O_p(1 / √n)`, and the difference between the
OLS and PLS estimators is `O_p(1 / n)`. -/
@[paper_result "Section 4.1 (OLS slope)" (verdict := conditional) (severity := remark)]
alias sec_4_1_rates := Conditions.bounded_ols_sub_pls
/-- `√n` times that difference tends to zero in probability. This is for a sampling fraction with a
limit in `(0, 1)`; the paper omits its regularity conditions. The variances compared are read as
those of the limit laws. -/
@[paper_result "Section 4.1 (OLS slope)" (verdict := conditional) (severity := remark)]
alias sec_4_1_negligible := Conditions.tendsto_ols_sub_pls

/-! ### Asymptotic results -/

/-- The three estimators are consistent; asymptotic normality is in the aliases of Theorem 1 and
Corollaries 1.1 and 1.2. -/
@[paper_result "Section 4.2 (consistency)" (verdict := asStated)]
alias sec_4_2_consistency := Conditions.consistent
/-- Bounded fourth moments: the field `fourth` of `Conditions`. -/
@[paper_result "Condition 1" (verdict := asStated) (scope := definition)]
alias condition_1 := Conditions.fourth
/-- Convergence of `n⁻¹ Z'Z` to an invertible matrix. -/
@[paper_result "Condition 2" (verdict := asStated) (scope := definition)]
alias condition_2_gram := Conditions.gram
/-- Convergence of the other population moments. -/
@[paper_result "Condition 2" (verdict := asStated) (scope := definition)]
alias condition_2_moments := Conditions.moments
/-- Convergence of the share of group `A`, with limit in `(0, 1)`. -/
@[paper_result "Condition 3" (verdict := asStated) (scope := definition)]
alias condition_3 := Conditions.share
/-- The limiting share is positive. -/
@[paper_result "Condition 3" (verdict := asStated) (scope := definition)]
alias condition_3_pos := Conditions.share_pos
/-- The limiting share is below one. -/
@[paper_result "Condition 3" (verdict := asStated) (scope := definition)]
alias condition_3_lt_one := Conditions.share_lt_one
/-- `Q_a`; `Q_b` is `Populations.Qb`. -/
@[paper_result "Section 4.2.2 (prediction errors)" (verdict := asStated) (scope := definition)]
alias sec_4_2_2_Qa := Populations.Qa
/-- The prediction errors `a*` and `b*`. -/
@[paper_result "Section 4.2.2 (prediction errors)" (verdict := asStated) (scope := definition)]
alias sec_4_2_2_resid := resid
/-- The population covariance, with divisor `n`. -/
@[paper_result "Section 4.2.2 (prediction errors)" (verdict := asStated) (scope := definition)]
alias sec_4_2_2_cov := ExperimentLib.Statistics.DesignBased.popCov
/-- Asymptotic normality of `ATÊ_interact`; the variance is nonnegative. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1 := Conditions.clt_interact
/-- The limit law of the difference in means. -/
@[paper_result "Corollary 1.1" (verdict := asStated)]
alias corollary_1_1_clt := Conditions.clt_unadj
/-- The difference between the two asymptotic variances. -/
@[paper_result "Corollary 1.1" (verdict := asStated)]
alias corollary_1_1_difference := Conditions.avar_unadj_sub
/-- `ATÊ_unadj` has at least as much asymptotic variance as `ATÊ_interact`. -/
@[paper_result "Corollary 1.1" (verdict := asStated)]
alias corollary_1_1 := Conditions.avar_le_unadj
/-- Adjustment helps if `Q_E ≠ 0`. -/
@[paper_result "Corollary 1.1" (verdict := asStated)]
alias corollary_1_1_helps := Conditions.avar_lt_unadj
/-- Adjustment is neutral if `Q_E = 0`. -/
@[paper_result "Corollary 1.1" (verdict := asStated)]
alias corollary_1_1_neutral := Conditions.avar_eq_unadj
/-- With `s = 1 - p_A` and `t = p_A`, the slopes of `s a + t b` on `z` tend to `Q_E`. -/
@[paper_result "Corollary 1.1, remark (i)" (verdict := asStated)]
alias corollary_1_1_remark_i := Conditions.tendsto_popSlope_comb
/-- The covariate mean of each group differs from the population mean in proportion to the size of
the other group. -/
@[paper_result "Corollary 1.1, remark (ii)" (verdict := asStated)]
alias corollary_1_1_remark_ii := zbar_sub_zbarArm
/-- If `(1 - p_A) Q_a = -p_A Q_b`, adjustment has no effect on the asymptotic variance. -/
@[paper_result "Corollary 1.1, remark (iii)" (verdict := asStated)]
alias corollary_1_1_remark_iii := Conditions.cancel
/-- More than two groups: the comparison of the two variance formulas. The central limit theorem
that yields the formulas is not formalized. -/
@[paper_result "Corollary 1.1, remark (iv)" (verdict := partialProof) (severity := none)]
alias corollary_1_1_remark_iv := Conditions.avarMulti_le
/-- The strict comparison, unless both slopes are zero. -/
@[paper_result "Corollary 1.1, remark (iv)" (verdict := partialProof) (severity := none)]
alias corollary_1_1_remark_iv_strict := Conditions.avarMulti_lt
/-- The limit law of `ATÊ_adj`. -/
@[paper_result "Corollary 1.2" (verdict := asStated)]
alias corollary_1_2_clt := Conditions.clt_adj
/-- The difference between the two asymptotic variances. -/
@[paper_result "Corollary 1.2" (verdict := asStated)]
alias corollary_1_2_difference := Conditions.avar_adj_sub
/-- `ATÊ_adj` has at least as much asymptotic variance as `ATÊ_interact`. -/
@[paper_result "Corollary 1.2" (verdict := asStated)]
alias corollary_1_2 := Conditions.avar_le_adj
/-- Equal precision if `p_A = 1 / 2` or `Q_a = Q_b`. -/
@[paper_result "Corollary 1.2" (verdict := asStated)]
alias corollary_1_2_eq := Conditions.avar_eq_adj
/-- Otherwise `ATÊ_interact` is more efficient. -/
@[paper_result "Corollary 1.2" (verdict := asStated)]
alias corollary_1_2_lt := Conditions.avar_lt_adj
/-- With `s = 1` and `t = -1`, the slopes of `a - b` on `z` tend to `Q_a - Q_b`. -/
@[paper_result "Corollary 1.2, remark (i)" (verdict := asStated)]
alias corollary_1_2_remark_i := Conditions.tendsto_popSlope_comb
/-- The pooled slope tends to `6` or `9.2`. -/
@[paper_result "Corollary 1.2, remark (ii)" (verdict := asStated)]
alias corollary_1_2_remark_ii_slope := Conditions.pooled_slope_values
/-- If group `A` is `r` times as large as group `B`, `z̄ - z̄_B = -r (z̄ - z̄_A)`. -/
@[paper_result "Corollary 1.2, remark (ii)" (verdict := asStated)]
alias corollary_1_2_remark_ii_means := zbar_sub_ratio
/-- The adjustments are `12` and `12` in the balanced case, `28` and `92` in the other. -/
@[paper_result "Corollary 1.2, remark (ii)" (verdict := asStated)]
alias corollary_1_2_remark_ii := pooled_example
/-- `√n` times the difference between the tyranny estimator and `ATÊ_interact` tends to zero. -/
@[paper_result "Corollary 1.2, remark (iii)" (verdict := asStated)]
alias corollary_1_2_remark_iii := Conditions.tendsto_tyranny_sub_interact
/-- The tyranny estimator minimizes the weighted sum of squares. -/
@[paper_result "Corollary 1.2, remark (iii)" (verdict := asStated)]
alias corollary_1_2_remark_iii_wls := tyrannyCoef_minimizes
/-- In a balanced design it equals `ATÊ_adj`. -/
@[paper_result "Corollary 1.2, remark (iii)" (verdict := asStated)]
alias corollary_1_2_remark_iii_half := ateTyranny_half
/-- The condition is necessary, with the covariances compared in absolute value. -/
@[paper_result "Corollary 1.2, remark (v)" (verdict := asStated) (severity := remark)]
alias corollary_1_2_remark_v := Conditions.imbalance_or_covariance
/-- The condition is not sufficient. -/
@[paper_result "Corollary 1.2, remark (v)" (verdict := asStated) (severity := remark)]
alias corollary_1_2_remark_v_not_sufficient := imbalance_not_sufficient
/-- With signed covariances the condition is not necessary. -/
@[paper_result "Corollary 1.2, remark (v)" (verdict := asStated) (severity := remark)]
alias corollary_1_2_remark_v_signed := signed_covariance_false
/-- The limit of `n v̂_adj`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias theorem_2_adj := Conditions.tendsto_vAdj
/-- The limit of `n v̂_interact`. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias theorem_2_interact := Conditions.tendsto_vInteract
/-- The excess of the first limit over the asymptotic variance. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias theorem_2_adj_difference := Conditions.sandwich_adj_sub
/-- The excess of the second limit over the asymptotic variance. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias theorem_2_interact_difference := Conditions.sandwich_interact_sub
/-- Both limits are at least the asymptotic variances. -/
@[paper_result "Theorem 2" (verdict := asStated)]
alias theorem_2_conservative := Conditions.avar_le_sandwich
/-- HC2 for the regression on `T` is Neyman's variance estimate. -/
@[paper_result "Theorem 2, remark (v)" (verdict := asStated)]
alias theorem_2_remark_v := hc2_eq_neyman

/-! ### Bias -/

/-- The populations of the counterexample satisfy Conditions 1-3. -/
@[paper_result "Section 6 (order of the bias)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_6_conditions := biasS_conditions
/-- Conditions 1-3 do not make the bias of `ATÊ_adj` of order `1 / n`: here it tends to `-∞`. -/
@[paper_result "Section 6 (order of the bias)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_6_adj := tendsto_bias_adj
/-- The same for `ATÊ_interact`. -/
@[paper_result "Section 6 (order of the bias)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_6_interact := tendsto_bias_interact
/-- Conditional on the subgroup counts the poststratified estimator is unbiased. -/
@[paper_result "Section 6, remark (ii)" (verdict := asStated)]
alias sec_6_remark_ii := integral_postStrat
/-- Conditional on the same counts the difference in means can be biased. -/
@[paper_result "Section 6, remark (ii)" (verdict := asStated)]
alias sec_6_remark_ii_unadj := ateUnadj_conditionally_biased
/-- With a slope that varies with the sample the bias is `-cov(q, z̄_S)`. -/
@[paper_result "Section 6, remark (iii)" (verdict := partialProof) (severity := remark)]
alias sec_6_remark_iii := bias_regMean
/-- With a fixed slope the estimator is unbiased. -/
@[paper_result "Section 6, remark (iii)" (verdict := partialProof) (severity := remark)]
alias sec_6_remark_iii_fixed := integral_regMean
/-- The leading term is the expectation of the linearized error, up to the factor `N / (N - 1)`.
That the remainder is of smaller order needs more than Conditions 1-3. -/
@[paper_result "Section 6, remark (iii)" (verdict := partialProof) (severity := remark)]
alias sec_6_remark_iii_leading := leading_bias
/-- The same for `ATÊ_interact`, with the factor `n / (n - 1)`. -/
@[paper_result "Section 6, remark (iv)" (verdict := partialProof) (severity := remark)]
alias sec_6_remark_iv := leading_bias_interact
/-- Adjustment factors that do not vary with the assignment give an unbiased estimator. -/
@[paper_result "Section 6, remark (v)" (verdict := asStated)]
alias sec_6_remark_v := integral_fixed_adjustment
/-- The leading term is the expectation of the linearized error of `ATÊ_adj`, up to the factor
`n / (n - 1)`. -/
@[paper_result "Section 7.3 (leading term)" (verdict := partialProof) (severity := remark)]
alias sec_7_3_leading := leading_bias_adj
/-- With a constant treatment effect it is zero. -/
@[paper_result "Section 7.3 (leading term)" (verdict := partialProof) (severity := remark)]
alias sec_7_3_leading_const := leading_bias_adj_const
/-- The populations of the second counterexample satisfy Conditions 1-3. -/
@[paper_result "Section 7.3 (constant effect)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_7_3_conditions := constS_conditions
/-- In them the treatment has no effect on any subject. -/
@[paper_result "Section 7.3 (constant effect)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_7_3_effect := constS_effect
/-- With a constant treatment effect the bias need not be of order `n ^ (-3/2)`: here it tends to
`-∞`. -/
@[paper_result "Section 7.3 (constant effect)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_7_3_bias := tendsto_bias_adj_const

/-! ### The supplement -/

/-- The population means are zero. -/
@[paper_result "Condition 4" (verdict := asStated) (scope := definition)]
alias condition_4 := Populations.MeanZero
/-- Group means of outcomes, covariates, and their products converge in probability. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := Conditions.groupMeans
/-- The pooled-slopes estimator of the mean potential outcomes. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := betaAdj_eq
/-- The separate-slopes estimator of the mean potential outcomes. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3 := betaInteract_eq
/-- If the regressors are collinear it is the vector of group means, by the supplement's
convention. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3_collinear := betaInteract_of_collinear
/-- The pooled slope converges in probability to `Q`. -/
@[paper_result "Lemma 4" (verdict := asStated)]
alias lemma_4 := Conditions.tendsto_slopeAdj
/-- The slopes within the groups converge in probability to `Q_a` and `Q_b`. -/
@[paper_result "Lemma 5" (verdict := asStated)]
alias lemma_5 := Conditions.tendsto_slopeArm
/-- Joint asymptotic normality of the pooled-slopes estimator. -/
@[paper_result "Lemma 6" (verdict := asStated)]
alias lemma_6 := Conditions.clt_betaAdj
/-- Group means of squared linear forms converge in probability. -/
@[paper_result "Lemma 7" (verdict := asStated)]
alias lemma_7 := Conditions.tendsto_armMean_sq
/-- The sandwich estimator in terms of the regression without an intercept. -/
@[paper_result "Lemma 8" (verdict := asStated)]
alias lemma_8 := vAdj_eq
/-- The mean squared residuals within the groups converge in probability. Condition 4 is not
needed once the covariates are centered in the regression. -/
@[paper_result "Lemma 9" (verdict := asStated)]
alias lemma_9 := Conditions.tendsto_armMean_residual
/-- The `O_p(1)` claims for each group. -/
@[paper_result "Lemma 9" (verdict := asStated)]
alias lemma_9_bounded := Conditions.bounded_residual_moments
/-- The `O_p(1)` claim for all subjects. -/
@[paper_result "Lemma 9" (verdict := asStated)]
alias lemma_9_bounded_total := Conditions.bounded_residual_moments_total
/-- Under Condition 4 the regressors are those of the lemma. -/
@[paper_result "Lemma 9" (verdict := asStated)]
alias lemma_9_design := Populations.MeanZero.centeredDesign_eq

/-! ### Witnesses -/

/-- The slope estimators in the example. -/
@[paper_witness "Lemma 4" "Lemma 5"]
alias witness_slopes := Witness.slopes
/-- Theorem 1 and the two strict comparisons in the example. -/
@[paper_witness "Theorem 1" "Corollary 1.1" "Corollary 1.2" "Section 2.1"
  "Section 4.2.2 (prediction errors)"]
alias witness_limits := Witness.limits
/-- Conditions 1-3 in the example. -/
@[paper_witness "Condition 1" "Condition 2" "Condition 3"]
alias witness_conditions := Witness.conditions
/-- Consistency in the example. -/
@[paper_witness "Section 4.2 (consistency)"]
alias witness_consistent := Witness.consistent
/-- The slopes of the two combinations in the example. -/
@[paper_witness "Corollary 1.1, remark (i)" "Corollary 1.2, remark (i)"]
alias witness_combinations := Witness.combinations
/-- Adjustments that cancel. -/
@[paper_witness "Corollary 1.1, remark (iii)"]
alias witness_cancel := Witness.cancel
/-- Three equal groups. -/
@[paper_witness "Corollary 1.1, remark (iv)"]
alias witness_multi := Witness.multi
/-- The pooled slope in the example. -/
@[paper_witness "Corollary 1.2, remark (ii)"]
alias witness_pooled := Witness.pooled
/-- The tyranny estimator in the example. -/
@[paper_witness "Corollary 1.2, remark (iii)"]
alias witness_tyranny := Witness.tyranny
/-- Populations for which the usual adjustment raises the variance. -/
@[paper_witness "Corollary 1.2, remark (v)"]
alias witness_harmful := Witness.harmful
/-- The sandwich estimator in the example. -/
@[paper_witness "Theorem 2"]
alias witness_sandwich := Witness.sandwich
/-- The slope error in the example. -/
@[paper_witness "Section 4.1 (OLS slope)"]
alias witness_slope_error := Witness.slope_error
/-- Lemma 6 in the example. -/
@[paper_witness "Lemma 6"]
alias witness_joint := Witness.joint
/-- Lemmas 1, 7, and 9 in the example. -/
@[paper_witness "Lemma 1" "Lemma 7" "Lemma 9"]
alias witness_groupMeans := Witness.groupMeans

/-! ### Not formalized -/

/-- The relation to targeted ANCOVA is attributed to Rubin and van der Laan (2011). -/
paper_not_formalized "Corollary 1.2, remark (iv)" (scope := cited)

/-- That the usual adjustment can hurt in balanced designs with more than two groups is quoted from
Freedman (2008b). -/
paper_not_formalized "Corollary 1.2, remark (vi)" (scope := cited)

/-- That the bias is exactly zero in a balanced design with a constant treatment effect is quoted
from Freedman (2008b). -/
paper_not_formalized "Section 7.3 (balanced design)" (scope := cited)

/-- A simulation of one population. -/
paper_not_formalized "Section 4.2.3" (scope := numerical)

/-- The sandwich estimator with more than two groups. The proof of Theorem 2 carries over, but the
random assignment of subjects to more than two groups is not set up in Lean. -/
paper_not_formalized "Theorem 2, remark (i)"

/-- The conventional variance estimator in balanced designs is quoted from Freedman (2008a). -/
paper_not_formalized "Theorem 2, remark (ii)" (scope := cited)

end ExperimentLib.Lin2013.Paper
