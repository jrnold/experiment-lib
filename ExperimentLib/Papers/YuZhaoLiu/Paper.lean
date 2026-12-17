/-
Index of Yu, Zhao, and Liu, "Unbiased Treatment Effect Estimation under Network Interference via
Neighborhood-Excluded Cross-Fitting" (arXiv:2609.23284v1, CC BY 4.0), by the paper's numbering.
Each numbered result with mathematical content has an alias pointing to the Lean result that
formalizes it. `docs/notes/yu-zhao-liu-proof-check.md` gives the verdicts and findings.

The Supplementary Material, which holds every proof, is not available; every Lean proof here is
our own. Not formalized: the asymptotic results (Theorems 2, 3, 5, 6, 7 and Corollary 1) and the
assumptions only they use (Assumptions 3 to 8).
-/
module

public import ExperimentLib.Papers.YuZhaoLiu.CILength
public import ExperimentLib.Papers.YuZhaoLiu.Counterexample
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace YuZhaoLiu
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Unbiased Treatment Effect Estimation under Network Interference via \
    Neighborhood-Excluded Cross-Fitting"
  authors := ["Haoyang Yu", "Anqi Zhao", "Hanzhong Liu"]
  arxiv := "2609.23284"
  arxivVersion := 1
  license := "CC BY 4.0"
  formalPapers := .eligible
  linear := ["JRN-734"]
  note := "docs/notes/yu-zhao-liu-proof-check.md"
  folders := ["ExperimentLib/Papers/YuZhaoLiu"]
  source := .latex
  review := .rederivation

/-! ### Section 2 -/

/-- Assumption 1: neighborhood interference, `Yᵢ(z) = Yᵢ(z')` whenever `z_{M_i} = z'_{M_i}`. -/
@[paper_result "Assumption 1" (verdict := asStated)]
alias assumption_1 := ExperimentLib.NIA

/-- Assumption 2: conditional independence of `Z_{O_{*,I_k}}` and `Z_{M_{T_{*,k}}}` given the
split, and positivity. -/
@[paper_result "Assumption 2" (verdict := asStated)]
alias assumption_2 := Assumption2
/-- Assumption 2 is satisfiable: Algorithm 1 under Bernoulli randomization satisfies it. -/
@[paper_witness "Assumption 2"]
alias witness_assumption_2 := necf_assumption2

/-- Theorem 1: `E(τ̂*^adj) = τ*` for `* ∈ {dir, ind, gate}`. The paper's proof is in the
unavailable supplement; the Lean proof is our own. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1 := adjEst_unbiased
/-- Theorem 1's two ingredients: the Horvitz–Thompson estimator is unbiased. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1_ht := ht_unbiased
/-- Theorem 1's two ingredients: the weights have mean zero. -/
@[paper_result "Theorem 1" (verdict := asStated)]
alias theorem_1_weights := E_omega_eq_zero

/-- Section 2.2: standard cross-fitting is biased under interference; an example with bias
`−1/2` under Bernoulli(1/2). -/
@[paper_result "Section 2.2 (standard cross-fitting under interference)" (verdict := asStated)]
alias standard_crossfit_biased := Counterexample.standard_crossfit_biased

/-- Section 2.3: non-overlap holds iff the training set avoids the minimal exclusion set. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_iff := nonoverlap_iff
/-- Section 2.3: any superset of the minimal exclusion set suffices. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_superset := nonoverlap_of_superset
/-- Section 2.3: for the direct effect, the evaluation unit and its out-neighbors. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_dir := not_disjoint_dir_iff
/-- Section 2.3: for the GATE, the evaluation unit and its second-order neighbors. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_gate := not_disjoint_gate_iff
/-- Section 2.3: for the indirect effect, the second-order neighbors that are not pure
out-neighbors. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_ind := not_disjoint_ind_iff
/-- Section 2.3, remark: an evaluation unit is in its own indirect-effect minimal exclusion set
only if it has an in-neighbor; harmless, since training sets exclude evaluation units. -/
@[paper_result "Section 2.3 (minimal exclusion sets)" (verdict := asStated) (severity := remark)]
alias sec_2_3_ind_self := not_disjoint_ind_self_iff

/-- Algorithm 1 enforces non-overlap. -/
@[paper_result "Algorithm 1" (verdict := asStated)]
alias algorithm_1_nonoverlap := necf_nonoverlap
/-- Under Bernoulli randomization, disjoint subvectors of `Z` are independent. -/
@[paper_result "Algorithm 1" (verdict := asStated)]
alias algorithm_1_indep := indepBlocks_bern
/-- Under Bernoulli randomization with `r ∈ (0, 1)`, positivity holds automatically. -/
@[paper_result "Algorithm 1" (verdict := asStated)]
alias algorithm_1_positivity := positivity_bern
/-- Non-overlap is sufficient for Assumption 2 under Bernoulli randomization. -/
@[paper_result "Algorithm 1" (verdict := asStated)]
alias algorithm_1_assumption_2 := assumption2_of_nonoverlap
/-- Algorithm 1 is unbiased for every split independent of `Z`. -/
@[paper_result "Algorithm 1" (verdict := asStated)]
alias algorithm_1_unbiased := necf_unbiased

/-! ### Section 3 -/

/-- Definition 1: unit-level independent random splitting. -/
@[paper_result "Definition 1" (verdict := asStated)]
alias definition_1 := unitSplit

/-- Definition 2: cluster-level independent random splitting. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias definition_2 := clusterSplit

/-- Section 3.2: with the interference clusters as splitting clusters, standard cross-fitting
satisfies non-overlap. -/
@[paper_result "Section 3.2 (cluster-level splitting under partial interference)"
  (verdict := asStated)]
alias sec_3_2_cluster_nonoverlap := cluster_nonoverlap
/-- Section 3.2: so Assumption 2 holds without neighborhood exclusion. -/
@[paper_result "Section 3.2 (cluster-level splitting under partial interference)"
  (verdict := asStated)]
alias sec_3_2_cluster_assumption_2 := cluster_assumption2
/-- Section 3.2: and the estimator is unbiased. -/
@[paper_result "Section 3.2 (cluster-level splitting under partial interference)"
  (verdict := asStated)]
alias sec_3_2_cluster_unbiased := cluster_unbiased

/-- Section 3.2: for an edgeless graph (`nρ_n = 0`) and `C < 1`,
`K = max{2, ⌈(C+1)(1+nρ_n)⌉}` does not keep the expected excluded fraction below `C/(C+1)`:
`C = 1/2` gives `K = 2` and `1/2 > 1/3`, for every number of units. -/
@[paper_result "Section 3.2 (choice of K)" (verdict := corrected) (severity := remark)]
alias sec_3_2_choice_of_K_counterexample := excluded_fraction_counterexample
/-- Section 3.2, repaired: with `C ≥ 1`, `K ≥ (C+1)(1+nρ_n)` keeps the expected excluded fraction
at most `C/(C+1)`. -/
@[paper_result "Section 3.2 (choice of K)" (verdict := corrected) (severity := remark)]
alias sec_3_2_choice_of_K := excluded_fraction_le
/-- Section 3.2: Assumption 3(iv) forces `C ≥ 1` once the graph has an edge, since `nρ_n` is the
average in-degree and the maximum is at least the average. -/
@[paper_result "Section 3.2 (choice of K)" (verdict := corrected) (severity := remark)]
alias sec_3_2_choice_of_K_C_ge_one := one_le_of_inDeg_le_avg
/-- Section 3.2, in the paper's setting: for every graph with an edge, the printed claim holds
with no condition on `C`. -/
@[paper_result "Section 3.2 (choice of K)" (verdict := corrected) (severity := remark)]
alias sec_3_2_choice_of_K_of_edge := excluded_fraction_le_of_edge

/-- Assumption 3 (network sparsity as `n → ∞`) is used only by the asymptotic Theorems 2, 3, 5
and 6 and Corollary 1, which are not formalized. Part (iv) enters the Section 3.2 choice of `K`
as the hypothesis `n_j ≤ C nρ_n`. -/
paper_not_formalized "Assumption 3"

/-- Assumption 4 (foldwise stability as `n → ∞`) is used only by the asymptotic results, which are
not formalized. -/
paper_not_formalized "Assumption 4"

/-- Assumption 5 (bounded outcomes and single-neighbor influence) is used only by the asymptotic
results, which are not formalized. -/
paper_not_formalized "Assumption 5"

/-- Assumption 6 (bounded oracle-residual coefficients and variance nondegeneracy as `n → ∞`) is
used only by the asymptotic results, which are not formalized. -/
paper_not_formalized "Assumption 6"

/-- Theorem 2 (asymptotic normality of `τ̂_dir^adj` and `τ̂_ind^adj`): not attempted. Its
statement is in the main text, but the paper's proof and the baseline CLT of Lu et al. (2026) it
extends are in the unavailable Supplementary Material, so there is no printed proof to follow.
The route needs a growing-degree dependency-graph CLT for Bernoulli designs (present:
`design_cdf_clt_of_depGraph_growing`, `bernDepGraph`), control of the cross-fitted remainder
under Assumption 4 (absent), and the variance lower bound of Assumption 6 (a hypothesis). -/
paper_not_formalized "Theorem 2"

/-- Theorem 3 (variance estimators): the bias terms `Δ_AS,*` and `Δ_dense,dir` it states are
defined only in the unavailable Supplementary Material (Lemma S2), so the statement cannot be
written down faithfully. -/
paper_not_formalized "Theorem 3"

/-- Corollary 1 (Wald coverage): not attempted. It follows from Theorems 2 and 3, which are not
formalized, and its part (ii) uses `Δ_dense,dir`, defined only in the supplement (Lemma S2). -/
paper_not_formalized "Corollary 1"

/-! ### Section 4 -/

/-- Theorem 4, direct effect: the displayed coefficient is the unique minimizer of the variance,
and no harm. Proved for every `β ∈ ℝᵈ` under Bernoulli(`r`) with at least one unit. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias theorem_4_dir := ExperimentLib.YuZhaoLiu.theorem_4_dir
/-- Theorem 4, indirect effect: the same with `XᵀAAᵀX` and `Ã`. -/
@[paper_result "Theorem 4" (verdict := asStated)]
alias theorem_4_ind := ExperimentLib.YuZhaoLiu.theorem_4_ind

/-- Section 4.1: under unit-level splitting, unit `i` stays in the direct-effect training set
with probability `(1 − 1/K)^{n_i+1}`. -/
@[paper_result "Section 4.1 (retention probabilities)" (verdict := asStated) (severity := remark)]
alias sec_4_1_retention_dir := retention_dir
/-- Section 4.1: and in the indirect-effect training set with probability exactly
`(1 − 1/K)^{ñ_i+1}` (the paper says "of order"). -/
@[paper_result "Section 4.1 (retention probabilities)" (verdict := asStated) (severity := remark)]
alias sec_4_1_retention_ind := retention_ind

/-- Assumption 7 (retention probability bounded below by a constant `ε` independent of `n`) is
used only by Theorems 5 and 6, which are not formalized; its exact ingredient, the retention
probability, is formalized under Section 4.1. -/
paper_not_formalized "Assumption 7"

/-- Assumption 8 (covariate leverage bounds as `n → ∞`) is used only by Theorems 5 and 6, which are
not formalized; its nonsingularity parts are the hypotheses of Theorem 4. -/
paper_not_formalized "Assumption 8"

/-- Theorem 5 (stability of variance-optimal linear adjustment as `n → ∞`): not attempted. Its
statement is in the main text but its proof is in the unavailable Supplementary Material. The
route needs Theorem 2 (not formalized), consistency of the fold-wise `β̂^V` uniformly over folds
under Assumptions 7 and 8 (partial: PaperLib's McDiarmid inequality,
`Probability/Concentration/BoundedDifferences.lean`, is for independent coordinates, and nothing
upstream treats the fold-wise coefficients), and a design-based Slutsky step (present: Causalean
`Experimentation/DesignBased/Slutsky.lean`). -/
paper_not_formalized "Theorem 5"

/-- Section 4.2: the CI-length-optimal direct-effect coefficient is the unique minimizer of the
expected dense-network variance estimator. -/
@[paper_result "Section 4.2 (CI-length-optimal coefficients)" (verdict := asStated)]
alias sec_4_2_dir := ci_optimal_dir
/-- Section 4.2: the indirect-effect coefficient is the unique minimizer of `Q_n`. -/
@[paper_result "Section 4.2 (CI-length-optimal coefficients)" (verdict := asStated)]
alias sec_4_2_ind := ci_optimal_ind

/-- Theorem 6 (stability of CI-length-optimal linear adjustment): not attempted, for the reasons
of Theorem 5; it also needs the `O(ρ_n)` approximations of Section 4.2, which rest on Lu et al.
(2026). -/
paper_not_formalized "Theorem 6"

/-! ### Section 5 -/

/-- Theorem 7 (GATE under cluster randomization): it assumes Assumption S1, which is stated only
in the unavailable Supplementary Material, as are the proof and the full construction
(Section S1). -/
paper_not_formalized "Theorem 7"

end Paper
end YuZhaoLiu
end ExperimentLib
