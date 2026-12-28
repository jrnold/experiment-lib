/-
Index of Eckles, Karrer & Ugander, "Design and analysis of experiments in networks: Reducing bias
from interference" (arXiv:1404.7530v2; Journal of Causal Inference 2017), by the paper's
numbering: Theorem 2.1 (§2.4.1), Theorem 2.2 (§2.4.2), the unbiasedness claim of §2.4.3, the
appendix theorem on the balanced linear case (it prints as Theorem A.1), and Corollary A.2. The
directory also holds Holtz et al.'s Propositions 1 and 2, which belong to a different paper and are
not indexed here. Their difference-in-means analysis (`HajekGap.lean`, `Results/DiffInMeans.lean`)
also serves the repair of §2.4.3. `docs/notes/eku-holtz-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.BiasReduction
public import ExperimentLib.Papers.EcklesKarrerUgander.BalancedBias
public import ExperimentLib.Papers.EcklesKarrerUgander.ExposureEstimand
public import ExperimentLib.Papers.EcklesKarrerUgander.ExposureBias
public import ExperimentLib.Papers.EcklesKarrerUgander.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace EcklesKarrerUgander
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Design and analysis of experiments in networks: Reducing bias from interference"
  authors := ["Dean Eckles", "Brian Karrer", "Johan Ugander"]
  arxiv := "1404.7530"
  arxivVersion := 2
  venue := some "Journal of Causal Inference 5(1) (2017)"
  doi := some "10.1515/jci-2015-0021"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/eku-holtz-proof-check.md"
  folders := ["ExperimentLib/Papers/EcklesKarrerUgander"]
  source := .latex
  review := .rederivation

/-! ### §2.4.1: bias reduction by cluster randomization -/

/-- The exact Horvitz–Thompson bias under `Y_i(z) = a_i + ∑ⱼ B_ij zⱼ` is `−cutMass(B, C)/N`, for
any `p` in `(0, 1)` and any baselines. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_bias := bias_linB
/-- The Horvitz–Thompson expectation in these theorems is the paper's estimand `τ^d_ITR(1, 0)`,
under Bernoulli cluster randomization and for any outcomes. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_ht_eq_itr := E_tauHat_eq_tauITR_bernoulli
/-- Theorem 2.1: cluster randomization under any clustering has no larger absolute bias than
independent assignment. One-signed spillovers suffice; `B_ii ≥ 0` is not needed. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1 := abs_bias_le_indep
/-- Coarsening a clustering never increases the absolute bias under one-signed spillovers. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_coarsen := abs_bias_antitone_coarsen
/-- The sign condition cannot be dropped: three units with mixed-sign spillovers give absolute
bias `1/3` under clustering against zero under independent assignment. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_mixed_sign := mixed_sign_counterexample

/-! ### §2.4.2 and Appendix A.3: bias reduction by the exposure condition -/

/-- With monotone responses in one common direction and independent assignment, a more restrictive
threshold exposure has no larger absolute bias for the average treatment effect. -/
@[paper_result "Theorem 2.2" (verdict := asStated) (severity := remark)]
alias thm_2_2 := abs_bias_threshold_le_indep
/-- The corollary holds: with thresholds that count matching clusters, the more restrictive
exposure has no larger absolute bias under cluster randomization. -/
@[paper_result "Corollary A.2" (verdict := asStated) (severity := minor)]
alias cor_A_2 := abs_bias_threshold_le
/-- The remark after the corollary, that FNTR is a cluster-level exposure condition of its kind, is
false: in the paper's own example (other clusters holding 10, 1, and 1 neighbors, two matches
required) no set of clusters and threshold give the same event. -/
@[paper_result "Corollary A.2" (verdict := asStated) (severity := minor)]
alias cor_A_2_fntr_not_cluster_level := nbr_not_threshold
/-- The comparison that remark wanted still holds, by Harris's inequality: with monotone responses
FNTR has no larger absolute bias than ITR under cluster randomization. -/
@[paper_result "Corollary A.2" (verdict := asStated) (severity := minor)]
alias cor_A_2_fntr_vs_itr := abs_bias_nbr_le_itr
/-- The paper's counterexample is right: under cluster randomization, requiring three matching
neighbors gives a conditional mean of `1/2` and requiring two gives `3/5`, against `1`. -/
@[paper_result "Corollary A.2" (verdict := asStated) (severity := minor)]
alias cor_A_2_fntr_counterexample := nbr_restrictive_counterexample

/-! ### §2.4.3: the difference in sample means -/

/-- The difference in sample means is not unbiased for `τ^d_ITR` under independent assignment: with
`Y₁ = Z₂` and `Y₂ = Z₁` it is `−1` whenever it is defined, and the estimand is `0`. -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_counterexample_indep := dim_unbiased_counterexample_indep
/-- Nor under graph clustered assignment, even with no interference: with clusters `{1}`, `{2, 3}`
and `Y₁ = Z₁` its mean is `1/2` and the estimand is `1/3`. -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_counterexample_cluster := dim_unbiased_counterexample_cluster
/-- Repair: the Horvitz–Thompson estimator with the design's treatment probability is unbiased for
`τ^d_ITR`, for any outcomes and any design that treats every unit with the same probability. -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_ht_unbiased := E_tauHat_eq_tauITR
/-- Repair: the difference in sample means is unbiased when the arm sizes are fixed (equal-size
clusters and a fixed number of treated clusters). -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_dim_balanced := condE_dim_eq_tauITR_balanced
/-- Repair: under Bernoulli cluster randomization with bounded outcomes the bias is at most
`gapBound`, of order the square root of `H`, the sum of squared cluster shares. -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_dim_bias_le := abs_condE_dim_sub_tauITR_le
/-- Repair: so the bias vanishes along any sequence of experiments with bounded outcomes and
`H → 0`. -/
@[paper_result "Section 2.4.3 (difference in sample means)" (verdict := corrected)
  (severity := moderate)]
alias sec_2_4_3_dim_bias_tendsto := tendsto_condE_dim_sub_tauITR

/-! ### Appendix: the balanced linear case (Theorem A.1) -/

/-- For a fixed clustering and any number `0 < n₁ < K` of treated clusters, the Horvitz–Thompson
expectation is `(1/N) ∑ᵢⱼ B_ij (1[same] − 1[different]/(K − 1))`: EKU's fixed-clustering formula
is correct. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_E := E_tauHat_balanced
/-- The bias under the balanced design is `−(K/(K − 1)) cutMass(B, C)/N`, for `0 < n₁ < K`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_bias := bias_balanced
/-- A fixed clustering can increase bias, as §2.4.1 says: four units, spillovers on `{0,2}` and
`{1,3}`, clusters `{0,1}`, `{2,3}` give bias `−2` against `−4/3` for balanced independent
assignment. The theorem claims only some mapping. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_fixed_counterexample := balanced_fixed_counterexample
/-- Read as printed, against independent coin flips with probability `p`, the theorem is false for
every mapping: with `B_ij = 1` off the diagonal every equal-size clustering has bias `−N` and
independent assignment `−(N − 1)`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_vs_bernoulli_counterexample := balanced_gt_bernoulli_of_complete
/-- Repair: against balanced independent assignment, which the proof uses, some clustering into
clusters of the same size has no larger absolute bias, when the spillovers share a sign. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_exists := exists_balanced_clustering_abs_bias_le
/-- The proof's co-membership probability `(N/K − 1)/N` is wrong: for a uniformly random equal-size
clustering it is `(N/K − 1)/(N − 1)`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_comembership := pr_same_cluster_uniform
/-- So a uniformly random equal-size clustering gives, on average, exactly the expected estimate of
balanced independent assignment: the proof's averaging shows equality, not a reduction. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_uniform_eq_indep := balanced_uniform_eq_indep
/-- The same equality for any random clustering in which each pair of distinct units shares a
cluster with probability `(N/K − 1)/(N − 1)`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_random_eq_indep := balanced_random_eq_indep

/-! ### Witnesses -/

/-- Four units under a uniformly random pairing into two clusters satisfy the co-membership
hypothesis of `balanced_random_eq_indep`. -/
@[paper_witness "Appendix balanced linear case"]
alias witness_balanced_random := Witness.BiasReduction.balanced_random_eq_indep_witness
/-- Independent assignment of `k + 1` units, with any bounded outcomes and any interference,
satisfies the hypotheses of `tendsto_condE_dim_sub_tauITR`. -/
@[paper_witness "Section 2.4.3 (difference in sample means)"]
alias witness_dim_bias_tendsto := tendsto_condE_dim_sub_tauITR_singletons

end Paper
end EcklesKarrerUgander
end ExperimentLib
