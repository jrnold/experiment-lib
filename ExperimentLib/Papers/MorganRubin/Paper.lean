/-
Index of Morgan and Rubin, "Rerandomization to improve covariate balance in experiments"
(arXiv:1207.5625v1; Annals of Statistics 40(2), 2012), by the numbering of the arXiv version.
Results without a number are labeled by section.
`docs/notes/morgan-rubin-proof-check.md` gives the findings and what is not formalized.
-/
module

public import ExperimentLib.Papers.MorganRubin.Ancova
public import ExperimentLib.Papers.MorganRubin.Calipers
public import ExperimentLib.Papers.MorganRubin.FiniteSample
public import ExperimentLib.Papers.MorganRubin.HalfExample
public import ExperimentLib.Papers.MorganRubin.Manova
public import ExperimentLib.Papers.MorganRubin.Population
public import ExperimentLib.Papers.MorganRubin.Procedure
public import ExperimentLib.Papers.MorganRubin.Several
public import ExperimentLib.Papers.MorganRubin.Tests
public import ExperimentLib.Papers.MorganRubin.Unbiased
public import ExperimentLib.Papers.MorganRubin.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.MorganRubin.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Rerandomization to improve covariate balance in experiments"
  authors := ["Kari Lock Morgan", "Donald B. Rubin"]
  arxiv := "1207.5625"
  arxivVersion := 1
  venue := "Annals of Statistics 40(2), 1263-1282 (2012)"
  doi := "10.1214/12-AOS1008"
  source := .latex
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  review := .rederivation
  linear := ["JRN-879"]
  note := "docs/notes/morgan-rubin-proof-check.md"
  folders := ["ExperimentLib/Papers/MorganRubin"]

/-! ### Sections 1 and 2.1: the procedure -/

/-- The chance that one of `k` independent tests of level `α` rejects is `1 - (1 - α)^k`. -/
@[paper_result "Section 1 (chance of an imbalance)" (verdict := asStated)]
alias sec_1_chance := prob_some_imbalance
/-- For ten covariates and level 0.05 it is 40%, to the nearest percent. -/
@[paper_result "Section 1 (chance of an imbalance)" (verdict := asStated)]
alias sec_1_ten := prob_ten_covariates

/-- The initial randomization given that the criterion holds, for any criterion. -/
@[paper_result "Section 2.1 (acceptance criterion)" (verdict := asStated) (scope := definition)]
alias sec_2_1_criterion := rerandomized

/-- Theorem 2.1 holds when the criterion depends on the step: the estimator is unbiased for the
final assignment. A random choice of the criterion is covered if it has finitely many values, with
the same probabilities at every step. -/
@[paper_result "Section 2.1 (several criteria)" (verdict := corrected) (severity := minor)]
alias sec_2_1_several_mean := expect_final
/-- With fixed thresholds `a s`, the factor in Theorem 3.1 is the average of the `v_{a s}` over the
step at which the procedure stops. The paper does not say how the factor changes. -/
@[paper_result "Section 2.1 (several criteria)" (verdict := corrected) (severity := minor)]
alias sec_2_1_several_cov := cov_final

/-- The accepted assignment has the distribution of the initial randomization given the criterion.
-/
@[paper_result "Section 2.1 (set of acceptable randomizations)" (verdict := asStated)]
alias sec_2_1_accepted := prob_accepted
/-- From the uniform randomization every acceptable assignment has the same probability. -/
@[paper_result "Section 2.1 (set of acceptable randomizations)" (verdict := asStated)]
alias sec_2_1_uniform := rerandomized_uniform

/-- Fixed group sizes give the completely randomized design. -/
@[paper_result "Section 2.1 (classical designs)" (verdict := asStated)]
alias sec_2_1_crd := rerandomized_uniform_crd
/-- Fixed numbers in each block give the randomized block design. -/
@[paper_result "Section 2.1 (classical designs)" (verdict := asStated)]
alias sec_2_1_blocks := rerandomized_blocks
/-- The Latin square criterion gives a uniform Latin square. -/
@[paper_result "Section 2.1 (classical designs)" (verdict := asStated)]
alias sec_2_1_latin := rerandomized_latin

/-! ### Section 2.2: inference -/

/-- Under the sharp null hypothesis the observed outcomes do not depend on the assignment. -/
@[paper_result "Section 2.2 (sharp null hypothesis)" (verdict := asStated)]
alias sec_2_2_sharp := observed_of_sharp

/-- The test over the acceptable assignments preserves its level, for any statistic. -/
@[paper_result "Section 2.2 (randomization test)" (verdict := asStated)]
alias sec_2_2_test := prob_randPValue_le_rerandomized
/-- The same for any design, if the test uses the design that was used. -/
@[paper_result "Section 2.2 (randomization test)" (verdict := asStated)]
alias sec_2_2_test_any := prob_randPValue_le

/-- The simulated p-value is unbiased. -/
@[paper_result "Section 2.2 (simulated p-value)" (verdict := asStated)]
alias sec_2_2_mc_mean := mean_simulated
/-- Its variance is at most `1 / (4 N)`. -/
@[paper_result "Section 2.2 (simulated p-value)" (verdict := asStated)]
alias sec_2_2_mc_var := variance_simulated_le

/-- The number of rejected assignments is geometric with parameter `p_a`. -/
@[paper_result "Section 2.2 (waiting time)" (verdict := asStated)]
alias sec_2_2_geometric := map_waiting
/-- `N` acceptable assignments take `N / p_a` draws on average. -/
@[paper_result "Section 2.2 (waiting time)" (verdict := asStated)]
alias sec_2_2_draws := mean_draws

/-- The three binomial coefficients have the stated orders of magnitude. -/
@[paper_result "Section 2.2 (number of randomizations)" (verdict := asStated) (scope := numerical)]
alias sec_2_2_number := card_assignments

/-- The effects that are not rejected contain a constant effect with probability at least `1 - α`.
-/
@[paper_result "Section 2.2 (confidence interval)" (verdict := asStated)]
alias sec_2_2_ci := coverage

/-- False for groups of unequal size: with a quarter of the units treated, the variance under
additivity can be at most 4/9 of the actual variance, for every assignment and every `n = 4 m`. -/
@[paper_result "Section 2.2 (additivity is conservative)"
  (verdict := corrected) (severity := minor)]
alias sec_2_2_not_conservative := additiveVar_not_conservative
/-- True on average for groups of equal size, exactly and for every finite population, when the
average effect that is assumed is the true one. -/
@[paper_result "Section 2.2 (additivity is conservative)"
  (verdict := corrected) (severity := minor)]
alias sec_2_2_conservative := additiveVar_conservative

/-- With an additive effect the expected variance estimate is above its value under pure
randomization exactly when the actual variance is below that value. -/
@[paper_result "Section 2.2 (estimated standard error)" (verdict := asStated)]
alias sec_2_2_se := pooledVar_increases
/-- The expected estimate as a decreasing function of the actual variance. -/
@[paper_result "Section 2.2 (estimated standard error)" (verdict := asStated)]
alias sec_2_2_se_formula := expect_pooledVar

/-! ### Section 2.3: unbiased estimates -/

/-- The average treatment effect. -/
@[paper_result "Section 2.3 (average treatment effect)" (verdict := asStated) (scope := definition)]
alias sec_2_3_ate := ate

/-- The difference in observed means. -/
@[paper_result "Section 2.3 (estimator)" (verdict := asStated) (scope := definition)]
alias sec_2_3_estimator := effectHat

/-- The estimator is unbiased, for any initial randomization that does not distinguish the two
groups. The proof uses this property, which the theorem does not state. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1 := expect_effectHat

/-- The difference in the means of any covariate has mean zero. -/
@[paper_result "Corollary 2.2" (verdict := asStated) (severity := remark)]
alias cor_2_2 := expect_covariate

/-- Additivity is enough if the initial randomization does not distinguish the two groups. -/
@[paper_result "Section 2.3 (random group sizes)" (verdict := corrected) (severity := minor)]
alias sec_2_3_random := expect_effectHat_additive
/-- The printed condition, that each unit is treated with probability 1/2, is not enough: the bias
can be 1/12 with no effect at all and every assignment acceptable. -/
@[paper_result "Section 2.3 (random group sizes)" (verdict := corrected) (severity := minor)]
alias sec_2_3_half := biased_of_half

/-- The two acceptable assignments. -/
@[paper_result "Section 2.3 (example)" (verdict := asStated)]
alias sec_2_3_example := example_acceptable
/-- The estimate is 1/2 for both, and the effect is 1/3. -/
@[paper_result "Section 2.3 (example)" (verdict := asStated)]
alias sec_2_3_example_values := example_estimates

/-- With two treated units and one control unit only one assignment is acceptable. Its estimate is
1/2, and the effect is 1/3. -/
@[paper_result "Section 2.3 (unequal groups)" (verdict := asStated)]
alias sec_2_3_unequal := example_unequal

/-! ### Section 3: Mahalanobis distance -/

/-- The difference in means as a linear function of the assignment. -/
@[paper_result "Section 3 (difference in covariate means)" (verdict := asStated)]
alias sec_3_diff := diffX_eq

/-- The covariance matrix of the difference in means is `cov(x) / (n p_w (1 - p_w))`, with divisor
`n - 1` in `cov(x)`. -/
@[paper_result "Section 3 (Mahalanobis distance)" (verdict := asStated)]
alias sec_3_cov := cov_diffX
/-- The two expressions for `M` agree. -/
@[paper_result "Section 3 (Mahalanobis distance)" (verdict := asStated)]
alias sec_3_distance := mahalanobis_eq

/-- When the difference in means is exactly normal, `M` with a generalized inverse is chi-squared
with the rank as its degrees of freedom. -/
@[paper_result "Section 3 (singular covariance matrix)"
  (verdict := corrected) (severity := moderate)]
alias sec_3_singular_law := singular_law
/-- Theorem 3.1 holds with the rank in place of `k`. -/
@[paper_result "Section 3 (singular covariance matrix)"
  (verdict := corrected) (severity := moderate)]
alias sec_3_singular_cov := cov_linear
/-- With three copies of one covariate the factor is `v_a` for `k = 1`, not for `k = 3`. -/
@[paper_result "Section 3 (singular covariance matrix)"
  (verdict := corrected) (severity := moderate)]
alias sec_3_singular_example := singular_example
/-- In the paper's own example, `k ≥ n`, `M` with a pseudo-inverse is `n - 1` for every assignment
when every variable on the units is an affine function of the covariates (units in general
position). A criterion `M ≤ a` then accepts everything or nothing. -/
@[paper_result "Section 3 (singular covariance matrix)"
  (verdict := corrected) (severity := moderate)]
alias sec_3_singular_constant := distance_constant

/-- `M` is chi-squared with `k` degrees of freedom. -/
@[paper_result "Section 3 (chi-squared distribution)" (verdict := asStated) (scope := cited)]
alias sec_3_chi := law_mahalanobis

/-- The distance in the criterion `M ≤ a`. -/
@[paper_result "Section 3 (criterion)" (verdict := asStated) (scope := definition)]
alias sec_3_criterion := distance
/-- The threshold with a given acceptance probability. -/
@[paper_result "Section 3 (criterion)" (verdict := asStated) (scope := definition)]
alias sec_3_threshold := threshold

/-- The covariance matrix shrinks by `v_a`, for a centered normal difference in means. Groups of
equal size are not needed. -/
@[paper_result "Theorem 3.1" (verdict := asStated)]
alias thm_3_1 := cov_coordinates
/-- The mean stays zero. -/
@[paper_result "Theorem 3.1" (verdict := asStated)]
alias thm_3_1_mean := mean_coordinates
/-- The two expressions for `v_a` agree. -/
@[paper_result "Theorem 3.1" (verdict := asStated)]
alias thm_3_1_factor := varFactor_eq

/-- The reduction is `100 (1 - v_a)` for every linear combination with positive variance. -/
@[paper_result "Section 3.1 (percent reduction in variance)" (verdict := asStated)]
alias sec_3_1_percent := percent_reduction

/-- `v_a` lies strictly between zero and one. -/
@[paper_result "Section 3.1 (range of the reduction)" (verdict := asStated)]
alias sec_3_1_range := varFactor_mem
/-- The reduction falls with the acceptance probability. -/
@[paper_result "Section 3.1 (range of the reduction)" (verdict := asStated)]
alias sec_3_1_acceptance := reduction_acceptance
/-- For a fixed acceptance probability it falls with the number of covariates. -/
@[paper_result "Section 3.1 (range of the reduction)" (verdict := asStated)]
alias sec_3_1_covariates := reduction_covariates

/-- Theorem 3.1 holds in the limit under the conditions of the finite-population central limit
theorem. -/
@[paper_result "Section 3.1 (large samples)" (verdict := asStated) (severity := remark)]
alias sec_3_1_cov := tendsto_cov
/-- So does the percent reduction. -/
@[paper_result "Section 3.1 (large samples)" (verdict := asStated) (severity := remark)]
alias sec_3_1_reduction := tendsto_reduction
/-- The acceptance probability converges to the chi-squared probability. -/
@[paper_result "Section 3.1 (large samples)" (verdict := asStated) (severity := remark)]
alias sec_3_1_accept := tendsto_accept
/-- In small samples the variance can go up: from 2/3 to 1 for one of two covariates, with four
units and two thirds of the assignments accepted. -/
@[paper_result "Section 3.1 (large samples)" (verdict := asStated) (severity := remark)]
alias sec_3_1_small := mahalanobis_increase

/-- At the threshold that accepts the share `p` of the randomizations, the reduction for every
linear combination of the covariates is `100 (1 - v_a)`. The plotted values are not computed. -/
@[paper_result "Figure 2" (verdict := asStated)]
alias fig_2 := figure_two

/-! ### Section 3.2: precision -/

/-- The reduction for the estimator is `100 (1 - v_a) R²`, with `R²` the share of the variance of
the outcome that the covariates explain. The effect is additive, and the difference in the
covariate means and the estimator are jointly normal with the moments of complete randomization. -/
@[paper_result "Theorem 3.2" (verdict := asStated)]
alias thm_3_2 := reduction_population

/-- The projection on the covariates exists. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_projection := exists_projection
/-- The estimator is the effect plus a covariate part plus a residual part. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_decomposition := estimate_decomposition
/-- The two parts are uncorrelated under complete randomization. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_uncorrelated := parts_uncorrelated
/-- The variance of the outcome splits in the same way. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_split := fpVar_split
/-- The displayed variances of the parts and of the estimator. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_variances := variances
/-- Under joint normality the residual part is independent of the covariate part. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_independent := indep_residual
/-- Rerandomization shrinks the covariate part by `v_a` and leaves the residual part. -/
@[paper_result "Theorem 3.2 (decomposition)" (verdict := asStated)]
alias thm_3_2_given := var_estimate

/-- At the threshold that accepts the share `p`, the reduction is `100 (1 - v_a) R²`. The plotted
values are not computed. -/
@[paper_result "Figure 3" (verdict := asStated)]
alias fig_3 := figure_three
/-- It increases with `R²`, and falls with the acceptance probability and with the number of
covariates. -/
@[paper_result "Figure 3" (verdict := asStated)]
alias fig_3_direction := figure_three_monotone

/-- The mean of the estimator does not change. -/
@[paper_result "Section 3.2 (mean squared error)" (verdict := asStated)]
alias sec_3_2_mean := mean_estimate
/-- The estimator has mean `τ` after rerandomization, and the reduction in mean squared error is the
same. -/
@[paper_result "Section 3.2 (mean squared error)" (verdict := asStated)]
alias sec_3_2_mse := reduction_mse_population

/-- The adjusted estimator is the least squares coefficient on treatment. -/
@[paper_result "Section 3.2 (regression adjustment)"
  (verdict := corrected) (severity := minor) (scope := cited)]
alias sec_3_2_adjusted := adjusted_unique
/-- The exact variance factor is `1 + M / (n - 1 - M)`; the paper has `1 + M / n`. -/
@[paper_result "Section 3.2 (regression adjustment)"
  (verdict := corrected) (severity := minor) (scope := cited)]
alias sec_3_2_var := var_adjusted
/-- The exact percent reduction, by algebra from the variance factor and a residual variance of
`1 - R²` times the initial one. -/
@[paper_result "Section 3.2 (regression adjustment)"
  (verdict := corrected) (severity := minor) (scope := cited)]
alias sec_3_2_exact := regression_exact
/-- For `R² < 1` and `M < n - 1` the printed formula overstates it whenever there is an imbalance.
-/
@[paper_result "Section 3.2 (regression adjustment)"
  (verdict := corrected) (severity := minor) (scope := cited)]
alias sec_3_2_printed := regression_printed_gt

/-- When the reduction from rerandomization is the larger of the two printed formulas. -/
@[paper_result "Section 3.2 (comparison with regression)" (verdict := asStated)]
alias sec_3_2_compare := regression_lt_iff
/-- For every `R²` between zero and one and every imbalance there is a threshold for which it is.
-/
@[paper_result "Section 3.2 (comparison with regression)" (verdict := asStated)]
alias sec_3_2_can := regression_lt
/-- Neither formula exceeds `100 R²`. -/
@[paper_result "Section 3.2 (comparison with regression)" (verdict := asStated)]
alias sec_3_2_highest := reduction_le

/-! ### Section 4: affinely invariant criteria -/

/-- Invariance under nonsingular affine transformations; the paper writes any. -/
@[paper_result "Section 4 (affinely invariant criterion)"
  (verdict := asStated) (severity := nit) (scope := definition)]
alias sec_4_invariant := AffineInvariant

/-- The criterion is affinely invariant. The constant factor `n p_w (1 - p_w)` is left out of `M`.
-/
@[paper_result "Section 4 (Mahalanobis distance)" (verdict := asStated)]
alias sec_4_criterion := mahalanobis_affineInvariant
/-- So is the distance itself. -/
@[paper_result "Section 4 (Mahalanobis distance)" (verdict := asStated)]
alias sec_4_distance := mahalanobis_affine
/-- So is the estimated linear discriminant. -/
@[paper_result "Section 4 (Mahalanobis distance)" (verdict := asStated)]
alias sec_4_discriminant := discriminant_affine

/-- The means after rerandomization are zero. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := nit)]
alias thm_4_1_mean := mean_affine
/-- The means before are zero. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := nit)]
alias thm_4_1_mean_initial := mean_initial
/-- The covariances after are one common multiple of those before. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := nit)]
alias thm_4_1_cov := cov_affine
/-- The step in the proof: the canonical difference in means keeps a spherically symmetric law.
The proof says that the acceptance region is a union of spheres, which need not hold. -/
@[paper_result "Theorem 4.1" (verdict := asStated) (severity := nit)]
alias thm_4_1_proof := spherical_meanDiff

/-- Every linear function of the covariates has a difference in means with mean zero, whatever the
group sizes. -/
@[paper_result "Corollary 4.2" (verdict := asStated)]
alias cor_4_2 := mean_affine

/-- The correlations do not change. -/
@[paper_result "Corollary 4.3" (verdict := asStated)]
alias cor_4_3 := corr_affine

/-- There are ellipsoidally symmetric covariates and separate bounds for which the correlation
changes. -/
@[paper_result "Section 4 (separate bounds)" (verdict := asStated)]
alias sec_4_bounds := separate_bounds
/-- The same for two concrete normal rows. -/
@[paper_result "Section 4 (separate bounds)" (verdict := asStated)]
alias sec_4_bounds_model := separate_bounds_model

/-- The percent reduction is the same for every linear function of the covariates. -/
@[paper_result "Corollary 4.4" (verdict := asStated)]
alias cor_4_4 := percent_affine

/-- With separate bounds the variance of `x₁ - x₂` goes from 4/3 to 4 in an example with four
units. -/
@[paper_result "Section 4 (increase in variance)" (verdict := asStated) (scope := cited)]
alias sec_4_increase := caliper_increase

/-! ### Section 5.2: extensions -/

/-- Wilks's lambda is `1 - t`. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_wilks := wilks
/-- Pillai's trace is `t`. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_pillai := pillai
/-- The Lawley-Hotelling trace is `t / (1 - t)`. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_lawley := lawley_hotelling
/-- The matrix for Roy's largest root has `t / (1 - t)` as its only nonzero eigenvalue. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_roy := roy
/-- `t / (1 - t)` is increasing. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_monotone := ratio_strictMono
/-- The matrices are those of the two groups. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_within := total_within
/-- `t = M / (n - 1)`. -/
@[paper_result "Section 5.2 (multiple treatment groups)" (verdict := asStated)]
alias sec_5_2_ratio := ratio_eq

/-- Merging groups of equal size after rerandomization gives an unbiased estimator. -/
@[paper_result "Section 5.2 (merging groups)" (verdict := asStated)]
alias sec_5_2_merge := expect_merged

/-- Compares the variance formulas before and after discarding units, with the same outcome
variance and `R²` for the units that are kept. For `R²` above half the share by which the smaller
group falls short, there is a threshold for which discarding and rerandomizing gives the smaller
variance. -/
@[paper_result "Section 5.2 (discarding units)" (verdict := partialProof) (scope := cited)]
alias sec_5_2_discard := discard_can_increase
/-- The exact condition, given the factor by which discarding units raises the variance. -/
@[paper_result "Section 5.2 (discarding units)" (verdict := partialProof) (scope := cited)]
alias sec_5_2_discard_iff := discard_iff

/-! ### Appendix -/

/-- `E(M | M ≤ a) = 2 γ(k/2 + 1, a/2) / γ(k/2, a/2)`. -/
@[paper_result "Appendix (mean of M)" (verdict := asStated)]
alias app_mean := mean_mahalanobis

/-- The covariance matrix is `v_a I`. -/
@[paper_result "Appendix (covariance of Z)" (verdict := asStated)]
alias app_cov := cov_canonical

/-- The squares of two coordinates are negatively correlated. -/
@[paper_result "Appendix (dependence of Z)" (verdict := asStated)]
alias app_dependence := cov_sq_canonical

/-! ### Witnesses -/

/-- Fair coin tosses, with heads as the criterion. -/
@[paper_witness "Section 2.1 (set of acceptable randomizations)"]
alias witness_accepted := coin_accepted
/-- The number of tails before the first head. -/
@[paper_witness "Section 2.2 (waiting time)"]
alias witness_waiting := coin_waiting
/-- Two units and a criterion that rejects the first draw. -/
@[paper_witness "Section 2.1 (several criteria)"]
alias witness_several := coin_final
/-- Standard normal draws with one threshold. -/
@[paper_witness "Section 2.1 (several criteria)"]
alias witness_several_normal := normal_final
/-- `tendsto_cov` for sign covariates with half of the units treated. -/
@[paper_witness "Section 3.1 (large samples)"]
alias witness_cov := sign_cov
/-- `tendsto_reduction` for the same sequence. -/
@[paper_witness "Section 3.1 (large samples)"]
alias witness_reduction := sign_reduction
/-- A normal model for every population whose covariates have a nonsingular covariance matrix. -/
@[paper_witness "Theorem 3.2"]
alias witness_normal := normal_reduction
/-- Four standard normal rows, two units treated, and the Mahalanobis criterion with a threshold for
which the acceptance probability is positive. -/
@[paper_witness "Theorem 4.1" "Corollary 4.2" "Corollary 4.3" "Corollary 4.4"]
alias witness_ellipsoidal := ellipsoidal_results

end ExperimentLib.MorganRubin.Paper
