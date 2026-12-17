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

Not formalized: the cluster-stratified closed forms (appendix D.3), the "≈" simplifications of
appendices B and C, and the §8 discussion of when cluster or saturation designs beat complete
randomization.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Unbiased
public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Variance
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

/-! ### §6: total treatment effect without a baseline, and with one -/

/-- Theorem 1: an unbiased `est(w, v)` must be Horvitz–Thompson with `P(z_k = z_i) = 1` on
edges, proved as an iff in the coefficient equations. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_coef := unbiasedTTE_iff_coef

/-- Theorem 1, the characterization as an iff. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1 := thm_TTE

/-- Theorem 1, last sentence: the all-or-nothing design with Horvitz–Thompson weights is unbiased
on any network. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias thm_1_all_or_nothing := aon_unbiasedTTE

/-- Theorem 1, last sentence, is false on a fully connected network. -/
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

/-- Theorem 2, necessity: the ratio condition is also necessary, as an iff. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias thm_2_iff := thm_TTE_2_iff

/-- Corollary 3: equal marginals on edges make the simple estimator unbiased; needs
`E z_i > 0`. -/
@[paper_result "Corollary 3" (verdict := conditional) (severity := minor)]
alias cor_3 := thm_TTE_corr

/-- Corollary 3, second part: with every marginal `p`, `(1/p)(mean Y − mean α)` is unbiased. -/
@[paper_result "Corollary 3" (verdict := conditional) (severity := minor)]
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
give `B²`. -/
@[paper_result "Section 8.0.1 (variance bound)" (verdict := corrected) (severity := minor)]
alias sec_8_0_1_bound_false := popVar_bound_paper_false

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

/-- Theorem 4: unbiased for the ATE iff HT with `z_k ⊥ z_i` on edges; needs no self-edges. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := minor)]
alias thm_4_coef := unbiasedATE_iff_coef

/-- Theorem 4, the characterization as an iff, for a network without self-edges. -/
@[paper_result "Theorem 4" (verdict := conditional) (severity := minor)]
alias thm_4 := thm_ATE

/-- Corollary 5: HT with pairwise uncorrelated treatments is unbiased for the ATE. -/
@[paper_result "Corollary 5" (verdict := asStated)]
alias cor_5 := cor_ATE

/-- Corollary 5 for Bernoulli randomization. -/
@[paper_result "Corollary 5" (verdict := asStated)]
alias cor_5_bernoulli := cor_ATE_bernoulli

/-- Theorem 6: with `P(z_i = 1 | z_k = 1) = ρ_i` the baseline-adjusted estimator is unbiased for
the ATE; needs `ρ_i ≠ 1` and `E z_i > 0`. -/
@[paper_result "Theorem 6" (verdict := conditional) (severity := minor)]
alias thm_6 := thm_ATE_2

/-- Theorem 6 under complete randomization: `ρ = (pn − 1)/(n − 1)`. -/
@[paper_result "Theorem 6" (verdict := conditional) (severity := minor)]
alias thm_6_crd := thm_ATE_2_crd

/-- Theorem 7: no unbiased `est(w, v)` for the AIE; holds iff the network has an edge. -/
@[paper_result "Theorem 7" (verdict := conditional) (severity := minor)]
alias thm_7 := thm_AIE

/-- Theorem 7 fails for the empty network: `AIE = 0` and zero weights are unbiased. -/
@[paper_result "Theorem 7" (verdict := conditional) (severity := minor)]
alias thm_7_empty := thm_AIE_empty

/-- Theorem 8: with `P(z_k = 1 | z_i = 0) = ρ_i` the baseline-adjusted estimator is unbiased for
the AIE; needs `ρ_i ≠ 0` and `E z_i < 1`. -/
@[paper_result "Theorem 8" (verdict := conditional) (severity := minor)]
alias thm_8 := thm_AIE_2

/-- Theorem 8 under complete randomization: `ρ = pn/(n − 1)`. -/
@[paper_result "Theorem 8" (verdict := conditional) (severity := minor)]
alias thm_8_crd := thm_AIE_2_crd

/-! ### Appendix D: the general variance -/

/-- Appendix D: the decomposition `est = ∑ v α + ∑ L z + ∑_{i<j} H z z`; `H_ii = 0` needs no
self-edges. -/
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

/-- Appendix D.1: the fourth moment under complete randomization. -/
@[paper_result "Appendix D.1 (moments)" (verdict := asStated)]
alias app_d_1_moment_four := ExperimentLib.Statistics.DesignBased.crdMom_four

/-- Appendix D.1: the printed closed form is not the variance (`n = 4`, `k = 2`, differing by
`1/12`). -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance_printed := paperCRDVar_ne

/-- Appendix D.1: the printed formula misses a factor 2 on the `L–H` term; the difference from the
corrected one is explicit. -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance_sub := paperCRDVar_sub

/-- Appendix D.1: the corrected closed-form variance under complete randomization. -/
@[paper_result "Appendix D.1 (variance)" (verdict := corrected) (severity := moderate)]
alias app_d_1_variance := Var_crd_linEst

/-- Appendix D.2: the cluster randomization formula is wrong as printed; the correct statement
reduces to complete randomization at the cluster level. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_reduction := qstat_cluster

/-- Appendix D.2: the corrected variance under cluster randomization. -/
@[paper_result "Appendix D.2 (cluster randomization)" (verdict := corrected) (severity := moderate)]
alias app_d_2_variance := Var_clusterCRD_linEst

/-! ### Not formalized -/

/-- Appendix D.3 (cluster-stratified variance): the decomposition omits the factor 2 on
`∑ Cov(A_τ, B_ττ')`, and `Var A_τ` and `Cov(A_τ, B_ττ')` are wrong while `Var B_ττ'` is right.
Checked in Python only (`test_stratified_decomposition_missing_factor_two`). -/
paper_not_formalized "Appendix D.3 (stratified randomization)" (severity := moderate)

/-- The "≈" simplifications of appendices B and C replace the treated units' average baseline
with the population average; they are heuristics. -/
paper_not_formalized "Appendices B and C (approximations)"

/-- The §8 discussion of when cluster or saturation designs beat complete randomization is stated
informally. -/
paper_not_formalized "Section 8 (design comparison)"
