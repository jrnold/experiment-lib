/-
Index of Yu, Airoldi, Borgs & Chayes, "Estimating total treatment effect in randomized experiments
with unknown network structure" (PNAS 119(44), 2022; arXiv:2205.12803v2), by the paper's
numbering. Theorems and corollaries share one counter (Theorems 1, 2, Corollary 3, Theorem 4,
Corollary 5, Theorems 6 to 8); the variance results are labelled by section (§8.0.1 to §8.0.3)
and the appendix variance formulas by appendix section (D, D.1 to D.3). Each result with
mathematical content has an alias pointing to the Lean result that formalizes it; where the
printed statement is false, the alias names the counterexample and the repair.
`docs/notes/yu-airoldi-borgs-chayes-proof-check.md` gives the verdicts and the severities.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

Not formalized: the cluster-stratified closed forms (appendix D.3, wrong as printed; checked by
exact enumeration), the "≈" simplifications of appendices B and C, and the §8.0.3 advice on when the
saturation design beats complete randomization.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Unbiased
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Variance
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.VarianceBounds
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.DesignComparison
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.ATEAIE
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.CRDMoments
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.GeneralVariance
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace YuAiroldiBorgsChayes
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title :=
    "Estimating Total Treatment Effect in Randomized Experiments with Unknown Network Structure"
  authors := ["Christina Lee Yu", "Edoardo M. Airoldi", "Christian Borgs", "Jennifer T. Chayes"]
  arxiv := "2205.12803"
  arxivVersion := 2
  venue := some "Proceedings of the National Academy of Sciences 119(44)"
  doi := some "10.1073/pnas.2208975119"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := ["JRN-640"]
  note := "docs/notes/yu-airoldi-borgs-chayes-proof-check.md"
  folders := ["ExperimentLib/Papers/YuAiroldiBorgsChayes"]
  source := .latex
  review := .rederivation

/-! ### §6: total treatment effect without a baseline, and with one -/

/-- Theorem 1, first step: `est(w, v)` is unbiased iff its weights and the design's moments solve
the coefficient equations for `α`, `β` and `γ`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_coef := unbiasedTTE_iff_coef

/-- Theorem 1, the characterization as an iff: `est(w, v)` is unbiased iff `0 < E z_i < 1`, the
weights are Horvitz–Thompson, and `P(z_k = z_i) = 1` on every edge. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1 := thm_TTE

/-- Theorem 1, last sentence: the all-or-nothing design with Horvitz–Thompson weights is unbiased
on any network. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_all_or_nothing := aon_unbiasedTTE

/-- Theorem 1, last sentence, is false: on two units joined in both directions some design has an
unbiased estimator. (A hard cap `p < 1` on every realized treated fraction would exclude that
design; the theorem states none.) -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_last_sentence_false := thm_TTE_last_sentence_false

/-- Theorem 1, repaired: on a connected network an unbiased estimator exists iff the design is
all-or-nothing almost surely and `0 < E z_i < 1`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_connected := thm_TTE_connected

/-- Display after Theorem 1: the HT bias is `(1/n) ∑ (Cov/Var − 1) γ_{ki}`. -/
@[paper_result "Display after Theorem 1" (verdict := asStated)]
alias display_after_thm_1 := bias_HT

/-- Theorem 2, corrected sign: the estimator with `+ρ_i/E[1 − z_i]` is unbiased. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias thm_2 := thm_TTE_2

/-- Theorem 2, the printed estimator (minus sign) is biased: two units, one edge, complete
randomization treating one. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias thm_2_printed_biased := thm_TTE_2_printed_biased

/-- Theorem 2, coefficient matching: `est_{−α}(w, v)` is unbiased iff `w_i E z_i = 1/n` and the
coefficient of every edge effect is `1/n`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias thm_2_iff := thm_TTE_2_iff

/-- Corollary 3: equal marginals on edges make the simple estimator unbiased. `E z_i > 0` is
presupposed by the estimator, which divides by it. -/
@[paper_result "Corollary 3" (verdict := asStated) (severity := remark)]
alias cor_3 := thm_TTE_corr

/-- Corollary 3, second part: with every marginal `p`, the simple estimator equals
`(1/p)(mean Y − mean α)` at every assignment. -/
@[paper_result "Corollary 3" (verdict := asStated) (severity := remark)]
alias cor_3_const := thm_TTE_corr_const

/-! ### §7 and §8: bias, influences and variance -/

/-- §7: the bias of the simple estimator is `(1/n) ∑ (E z_i/E z_k − 1) γ_{ik}`. -/
@[paper_result "Section 7" (verdict := asStated)]
alias sec_7_bias := bias_simple

/-- §7: the same bias for the simple estimator over a design. -/
@[paper_result "Section 7" (verdict := asStated)]
alias sec_7_bias_simpleEst := bias_simpleEst

/-- §7: the simple estimator is the inverse-propensity-weighted sum of influences
`(1/n) Σ L_i z_i/E[z_i]`. -/
@[paper_result "Section 7" (verdict := asStated)]
alias sec_7_estimator_eq_influences := simpleEst_eq_infl

/-- §7: with marginals equal across edges, `TTE` is the mean influence `(1/n) Σ L_i`. -/
@[paper_result "Section 7" (verdict := asStated)]
alias sec_7_tte_eq_mean_infl := tte_eq_mean_infl

/-- §7: the simple estimator is unbiased under the equal-marginals condition. -/
@[paper_result "Section 7" (verdict := asStated)]
alias sec_7_unbiased := simpleEst_unbiased

/-- §8: `Var = ∑ L_i L_j Cov(z_i, z_j)/(n² p_i p_j)`. -/
@[paper_result "Section 8" (verdict := asStated)]
alias sec_8_variance := var_simpleEst

/-- §8.0.1: under complete randomization `Var = (1 − p)/(p(n − 1)) · popVar L`. -/
@[paper_result "Section 8.0.1 (complete randomization)" (verdict := asStated)]
alias sec_8_0_1_crd := var_simpleEst_crd

/-- §8.0.1: the covariances under complete randomization. -/
@[paper_result "Section 8.0.1 (complete randomization)" (verdict := asStated)]
alias sec_8_0_1_cov_crd := cov_crd

/-- §8.0.1: the variance bound `B² d_max²` is off by one: two units with no edges and `β = ±B`
give `B²` where the bound gives `0`. -/
@[paper_result "Section 8.0.1 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_1_bound_false := popVar_bound_paper_false

/-- §8.0.1: the printed bound fails at every out-degree `d`: two complete groups of `d + 1` units
with effects `B` and `−B` give `popVar L = B²(d + 1)²`, so the corrected bound is attained. -/
@[paper_result "Section 8.0.1 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_1_bound_false_all := popVar_infl_crd_clique

/-- §8.0.1: the corrected bound `popVar L ≤ B²(d_max + 1)²`. -/
@[paper_result "Section 8.0.1 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_1_bound_corrected := popVar_infl_crd_le

/-- §8.0.1: the corrected variance bound under complete randomization. -/
@[paper_result "Section 8.0.1 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_1_variance_bound := var_simpleEst_crd_le

/-- §8.0.2: the cluster randomization assignment probabilities. -/
@[paper_result "Section 8.0.2 (cluster randomization)" (verdict := asStated)]
alias sec_8_0_2_pr := pr_clusterRD

/-- §8.0.2: `Var = (1 − p)/(p(T − 1)) · popVar L'`, for any cluster sizes. -/
@[paper_result "Section 8.0.2 (cluster randomization)" (verdict := asStated)]
alias sec_8_0_2_variance := var_simpleEst_clusterRD

/-- §8.0.2: the bound `B² (max_τ d̄_τ)²` is off by one, at every average out-degree `d`: two
clusters of `d + 1` units with effects `B` and `−B` give `popVar L' = B²(d + 1)²`. -/
@[paper_result "Section 8.0.2 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_2_bound_false := popVar_clusterInfl_clique

/-- §8.0.2: the corrected bound `popVar L' ≤ B² (max_τ d̄_τ + 1)²`, for clusters of equal size. -/
@[paper_result "Section 8.0.2 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_2_bound_corrected := popVar_clusterInfl_le

/-- §8.0.2: the corrected variance bound under cluster randomization. -/
@[paper_result "Section 8.0.2 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_2_variance_bound := var_simpleEst_clusterRD_le

/-- §8.0.2: the claim that cluster randomization has the larger variance when `d_max` is constant
and `T` is of smaller order than `n` is false: clusters made of pairs with direct effects `1` and
`−1` give variance `0`, against a positive variance under complete randomization. -/
@[paper_result "Section 8.0.2 (design comparison)" (verdict := falseCounterexample)
  (severity := moderate)]
alias sec_8_0_2_comparison_false := clusterRD_larger_false

/-- §8.0.3: the saturation design's assignment probabilities. -/
@[paper_result "Section 8.0.3 (saturation design)" (verdict := asStated)]
alias sec_8_0_3_pr := pr_satRD

/-- §8.0.3: the general saturation-design variance. -/
@[paper_result "Section 8.0.3 (saturation design)" (verdict := asStated)]
alias sec_8_0_3_variance := var_simpleEst_satRD

/-- §8.0.3: the uniform saturation-design variance. -/
@[paper_result "Section 8.0.3 (saturation design)" (verdict := asStated)]
alias sec_8_0_3_variance_uniform := var_simpleEst_satRD_uniform

/-- §8.0.3: the simple estimator is unbiased under the uniform saturation design. -/
@[paper_result "Section 8.0.3 (saturation design)" (verdict := asStated)]
alias sec_8_0_3_unbiased := simpleEst_satRD_unbiased

/-! ### Appendix B and C: the ATE and the AIE -/

/-- Theorem 4, first step: `est(w, v)` is unbiased for the ATE iff its weights and the design's
moments solve the coefficient equations; the coefficient of every edge effect is zero. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4_coef := unbiasedATE_iff_coef

/-- Theorem 4, the characterization as an iff: Horvitz–Thompson weights with `0 < E z_i < 1`, and
`E z_i z_k = E z_i E z_k` on every edge. The paper's networks have no self-edges. -/
@[paper_result "Theorem 4" (verdict := asStated) (severity := remark)]
alias thm_4 := thm_ATE

/-- Corollary 5: HT with pairwise uncorrelated treatments is unbiased for the ATE. -/
@[paper_result "Corollary 5" (verdict := asStated)]
alias cor_5 := cor_ATE

/-- Corollary 5 for Bernoulli randomization. -/
@[paper_result "Corollary 5" (verdict := asStated)]
alias cor_5_bernoulli := cor_ATE_bernoulli

/-- Theorem 6: with `P(z_i = 1 | z_k = 1) = ρ_i` the baseline-adjusted estimator is unbiased for
the ATE. `ρ_i ≠ 1` and `E z_i > 0` are presupposed by its denominators. -/
@[paper_result "Theorem 6" (verdict := asStated) (severity := remark)]
alias thm_6 := thm_ATE_2

/-- Theorem 6 under complete randomization: `ρ = (pn − 1)/(n − 1)`. -/
@[paper_result "Theorem 6" (verdict := asStated) (severity := remark)]
alias thm_6_crd := thm_ATE_2_crd

/-- Theorem 7 for an unknown network, the paper's setting: with at least two units, no `est(w, v)`
is unbiased for the AIE over all parameters without self-effects. -/
@[paper_result "Theorem 7" (verdict := asStated) (severity := remark)]
alias thm_7_unknown := thm_AIE_unknown

/-- Theorem 7 for any given network with at least one edge: no `est(w, v)` is unbiased for the
AIE. -/
@[paper_result "Theorem 7" (verdict := asStated) (severity := remark)]
alias thm_7 := thm_AIE

/-- The degenerate empty network, which Theorem 7 has to exclude when the network is given: there
`AIE = 0` and zero weights are unbiased. -/
@[paper_result "Theorem 7" (verdict := asStated) (severity := remark)]
alias thm_7_empty := thm_AIE_empty

/-- Theorem 8: with `P(z_k = 1 | z_i = 0) = ρ_i` the baseline-adjusted estimator is unbiased for
the AIE. `ρ_i ≠ 0` and `E z_i < 1` are presupposed by its denominators. -/
@[paper_result "Theorem 8" (verdict := asStated) (severity := remark)]
alias thm_8 := thm_AIE_2

/-- Theorem 8 under complete randomization: `ρ = pn/(n − 1)`. -/
@[paper_result "Theorem 8" (verdict := asStated) (severity := remark)]
alias thm_8_crd := thm_AIE_2_crd

/-! ### Appendix D: the general variance -/

/-- Appendix D: the decomposition, with the pair sum written over all ordered pairs:
`est = ∑ v α + ∑ L z + (1/2) ∑_{i,j} H_ij z_i z_j`. -/
@[paper_result "Appendix D (decomposition)" (verdict := asStated)]
alias app_d_decomposition := linEst_eq

/-- Appendix D: the interaction coefficients `H` are symmetric. -/
@[paper_result "Appendix D (decomposition)" (verdict := asStated)]
alias app_d_coefH_symm := coefH_symm

/-- Appendix D: the interaction coefficients have zero diagonal on a network without self-edges. -/
@[paper_result "Appendix D (decomposition)" (verdict := asStated)]
alias app_d_coefH_diag := coefH_diag

/-- Appendix D: the general variance `∑ L L Cov + 2 ∑ L H Cov + ∑ H H Cov`. -/
@[paper_result "Appendix D (general variance)" (verdict := asStated)]
alias app_d_general_variance := Var_linEst_general

/-- Appendix D.1: the product moments under complete randomization, for all `k ≤ n`. -/
@[paper_result "Appendix D.1 (moments)" (verdict := asStated)]
alias app_d_1_moments := E_crd_prod

/-- Appendix D.1: the closed form of the fourth falling-factorial ratio, the value of the fourth
moment in `app_d_1_moments`. -/
@[paper_result "Appendix D.1 (moments)" (verdict := asStated)]
alias app_d_1_moment_four := ExperimentLib.Statistics.DesignBased.crdMom_four

/-- Appendix D.1: the printed closed form is not the variance (`n = 4`, `k = 2`, one edge). The
values, `17/36` printed against `5/9`, are computed in the Python test. -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance_printed := paperCRDVar_ne

/-- Appendix D.1: the printed formula misses a factor 2 on the `L–H` term; the difference from the
corrected one is explicit. -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance_sub := paperCRDVar_sub

/-- Appendix D.1: the corrected closed-form variance under complete randomization. -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance := Var_crd_linEst

/-- Appendix D.2: the printed formula is not the variance, because its squared mean omits `H'_ττ`:
four clusters of two units with one edge inside a cluster. This does not depend on how the
coefficient of a pair of clusters is read. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_printed_mean := paperClusterVar_mean_ne

/-- Appendix D.2: the printed pair terms are also wrong, under both readings of the coefficient
`H'_ττ' + H'_τ'τ`: four clusters of two units with one edge between two clusters. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_printed_pair := paperClusterVar_pair_ne

/-- Appendix D.2: at a cluster assignment the unit-level statistic equals the cluster-level one,
with the within-cluster pair terms moved into the linear coefficients. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_reduction := qstat_cluster

/-- Appendix D.2: the corrected variance under cluster randomization. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_variance := Var_clusterCRD_linEst

/-! ### Not formalized -/

/-- Appendix D.3 (cluster-stratified variance): the decomposition omits the factor 2 on
`∑ Cov(A_τ, B_ττ')`; `Var A_τ` has a wrong `L–H` term, and `Cov(A_τ, B_ττ')` prints one term twice.
`Var B_ττ'` and `Cov(B_ττ', B_ττ'')` are right, up to an index in the latter. Checked by exact
enumeration in Python, not in Lean (`test_stratified_decomposition_missing_factor_two`,
`test_stratified_block_formulas`). -/
paper_not_formalized "Appendix D.3 (stratified randomization)" (severity := moderate)

/-- The "≈" simplifications replace the average baseline of the treated units (appendix B) or of the
control units (appendix C, where the text says treated) with the population average. They are
heuristics as approximations. The simplified estimators are still exactly unbiased under complete
randomization (hand derivation, and exact enumeration at `n = 5`). -/
paper_not_formalized "Appendices B and C (approximations)" (severity := nit) (scope := imprecise)

/-- The §8.0.3 advice on when the saturation design beats complete randomization is informal. The
comparison depends on the cluster sizes: with random matched pairs the average within-pair variance
is about half the population variance, and the two designs have the same variance on average (exact
enumeration at `n = 6`). -/
paper_not_formalized "Section 8.0.3 (design advice)" (severity := remark) (scope := imprecise)
