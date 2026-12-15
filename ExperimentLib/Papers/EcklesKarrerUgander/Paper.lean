/-
Index of Eckles, Karrer & Ugander, "Design and analysis of experiments in networks: Reducing bias
from interference" (arXiv:1404.7530v2; Journal of Causal Inference 2017), by the paper's
numbering: Theorem 2.1 (§2.4.1) and the appendix theorem on the balanced linear case. The
directory also holds Holtz et al.'s Propositions 1 and 2 and the difference-in-means analysis
(`HajekGap.lean`, `Results/DiffInMeans.lean`); those belong to a different paper and are not
indexed here. `docs/notes/eku-holtz-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).
-/
module

public import ExperimentLib.Papers.EcklesKarrerUgander.BiasReduction
public import ExperimentLib.Papers.EcklesKarrerUgander.BalancedBias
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

/-! ### §2.4.1: bias reduction by cluster randomization -/

/-- The exact Horvitz–Thompson bias under `Y_i(z) = a_i + ∑ⱼ B_ij zⱼ` is `−cutMass(B, C)/N`, for
any `p` and any baselines. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_bias := bias_linB
/-- Theorem 2.1: with one-signed spillovers, cluster randomization under any clustering has no
larger absolute bias than independent assignment; the monotonicity assumption is not needed. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1 := abs_bias_le_indep
/-- Coarsening a clustering never increases the absolute bias under one-signed spillovers. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_coarsen := abs_bias_antitone_coarsen
/-- The sign condition cannot be dropped: three units with mixed-sign spillovers give absolute
bias `1/3` under clustering against zero under independent assignment. -/
@[paper_result "Theorem 2.1" (verdict := asStated) (severity := remark)]
alias thm_2_1_mixed_sign := mixed_sign_counterexample

/-! ### Appendix: the balanced linear case -/

/-- For a fixed clustering and any number of treated clusters, the Horvitz–Thompson expectation is
`(1/N) ∑ᵢⱼ B_ij (1[same] − 1[different]/(K − 1))`: EKU's fixed-clustering formula is correct. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_E := E_tauHat_balanced
/-- The bias under the balanced design is `−(K/(K − 1)) cutMass(B, C)/N`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_bias := bias_balanced
/-- A fixed clustering can increase bias: four units, spillovers on `{0,2}` and `{1,3}`,
clusters `{0,1}`, `{2,3}` give bias `−2` against `−4/3`. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_fixed_counterexample := balanced_fixed_counterexample
/-- With the correct co-membership probability `(N/K − 1)/(N − 1)`, a random clustering gives
exactly the bias of balanced independent assignment: the printed reduction is zero. -/
@[paper_result "Appendix balanced linear case" (verdict := corrected) (severity := moderate)]
alias app_balanced_random_eq_indep := balanced_random_eq_indep

/-! ### Witnesses -/

/-- Four units under a uniformly random pairing into two clusters satisfy the co-membership
hypothesis of `balanced_random_eq_indep`. -/
@[paper_witness "Appendix balanced linear case"]
alias witness_balanced_random := Witness.BiasReduction.balanced_random_eq_indep_witness

end Paper
end EcklesKarrerUgander
end ExperimentLib
