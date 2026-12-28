/-
Index of Peng, Ye & Zheng, "Differences-in-Neighbors for Network Interference in Experiments"
(arXiv:2503.02271v1), by the paper's numbering. Theorems, corollaries, lemmas, assumptions and
tables carry global counters (Theorem 1 is the general bias bound, Theorem 2 the variance bound,
Theorems 3 and 4 the cluster bias and variance); displayed equations and the estimators have no
numbers, so they are labelled by the section or the name the note uses. Each result with Lean
content has an alias pointing to the Lean result that formalizes it. Where the printed statement is
wrong, the alias names the counterexample and the repair;
`docs/notes/differences-in-neighbors-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` tag (label, verdict, severity of the finding) for the results
index (`lake exe results_index`, `docs/notes/results-index.md`).

`dn_clt` (asymptotic normality) is an addition: the paper states no limit theorem, so it has no
label and is not tagged. `dn_half_unbiased_aoe` (at `p = 1/2`, `E[DN]` is the average overall
effect) and `xi_eq` (`ξ = p(1 − p) η²`) are additions too and are not tagged.
-/
module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighbors
public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighborsCLT
public import ExperimentLib.Papers.DifferencesInNeighbors.Smooth
public import ExperimentLib.Papers.DifferencesInNeighbors.VarianceBounds
public import ExperimentLib.Papers.DifferencesInNeighbors.VarianceCounterexamples
public import ExperimentLib.Papers.DifferencesInNeighbors.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DiffNbrs
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Differences-in-Neighbors for Network Interference in Experiments"
  authors := ["Tianyi Peng", "Naimeng Ye", "Andrew Zheng"]
  arxiv := "2503.02271"
  arxivVersion := 1
  venue := some "Proceedings of the 26th ACM Conference on Economics and Computation (EC '25)"
  doi := some "10.1145/3736252.3742626"
  license := "arXiv-1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/differences-in-neighbors-proof-check.md"
  folders := ["ExperimentLib/Papers/DifferencesInNeighbors"]
  source := .latex
  review := .rederivation

/-- The paper says its estimators and results "generalize immediately to directed" graphs. With
`Nᵢ` the in-neighbors, that needs a reading: the form eq. DN-p-probability must sum over
out-neighbors, and Theorem 2 needs the out-degree bounded too. Shown by exact computation, not in
Lean (proof-check note, finding 10). -/
paper_not_formalized "§2.1 interference graph" (severity := minor) (scope := imprecise)

/-! ### The estimator and its first-order expansion -/

/-- The DN estimator written with the `p`-probability weights equals the neighbor-assignment view.
-/
@[paper_result "Eq. DN-assignment-view" (verdict := asStated)]
alias eq_dn_assignment_view := dn_eq_dnNbr
/-- At `p = 1/2`, DN is the HT direct estimator plus Hu, Li & Wager's HT AIE. -/
@[paper_result "Eq. DN-equal-probability" (verdict := asStated)]
alias eq_dn_half := dn_half_eq_ht_add_htAIE
/-- The moments of `η`: `E η = 0`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_eta := coin_eta
/-- The moments of `η`: `E |η|`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_abs_eta := coin_abs_eta
/-- The moments of `ξ`: `E ξ = 1`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_xi := coin_xi
/-- The moments of `η`: `E η²`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_eta_sq := coin_eta_sq
/-- The moments of `ξ`: `E ξ²`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_xi_sq := coin_xi_sq
/-- §3.3: `E[DN]` is the first-order expansion; needs no interference assumption. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_E_dn := E_dn
/-- §3.3: the expectation of one unit's DN weight times an arbitrary function of the assignment. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_weight := E_dnWeight_mul
/-- §3.3: the expected first difference in coordinate `j` is the upstream `margEffect`, the
difference `E[g | zⱼ = 1] − E[g | zⱼ = 0]`. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_margEffect := E_fd_eq_margEffect

/-! ### The Horvitz–Thompson estimator -/

/-- For any exposure sets `Sᵢ`, `E[HT_S]` is the average of `E[yᵢ(z^{Sᵢ=1})] − E[yᵢ(z^{Sᵢ=0})]`.
The printed estimator is `Sᵢ = Nᵢ`, which leaves `zᵢ` random. -/
@[paper_result "HT estimator" (verdict := corrected) (severity := major)]
alias ht_E_printed := E_htEstS
/-- The printed HT estimator is biased: with `yᵢ = zᵢ` its expectation is `0` and the ATE is `1`. -/
@[paper_result "HT estimator" (verdict := corrected) (severity := major)]
alias ht_printed_counterexample := htPrinted_counterexample
/-- The repaired HT estimator (products over `Nᵢ ∪ {i}`) is unbiased. -/
@[paper_result "HT estimator" (verdict := corrected) (severity := major)]
alias ht_closed_unbiased := htClosed_unbiased

/-! ### Bias -/

/-- Theorem 1: if `|Δⱼₖ g| ≤ w j k` on pairs of the block, the remainder of the first-order
expansion is at most `(b − p)² ∑_{pairs} w`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_taylor := abs_taylorRem_le
/-- Theorem 1: adding `k` to the block, the remainder of `g` is that of `g(z^{k=b})` plus
`(b − p)² ∑_{j ∈ S} E[Δⱼₖ g]`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_insert := taylorRem_insert
/-- Theorem 1, sharp bound: `|ATE − E DN|` is at most the average over units of
`((1 − p)² + p²) C(dᵢ, 2) εᵢ`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_sharp := dn_bias_le
/-- Theorem 1 as printed: `|ATE − E DN| ≤ d² ε`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1 := dn_bias_le_d_sq
/-- Theorem 1: the exact bias formula. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_exact := dn_bias_eq
/-- The multiplicative outcome model: the exact second difference
`Δⱼₖ f = c₀ aⱼ aₖ ∏_{l ≠ j,k} (1 + aₗ zₗ)`. -/
@[paper_result "Multiplicative outcome model" (verdict := corrected) (severity := moderate)]
alias mult_model_sdiff := sdiff_multModel
/-- The multiplicative outcome model with `|aₗ| ≤ δc/d`: `|Δⱼₖ f| ≤ |c₀| (δc/d)² e^{δc}`, so
`ε = O(δ²/d²)`. -/
@[paper_result "Multiplicative outcome model" (verdict := corrected) (severity := moderate)]
alias mult_model_eps := multModel_eps_le
/-- The multiplicative outcome model in the `g(x)` parameterization, repaired: Assumption 2 holds
with `L = |c₀| (c/d)² e^{δc}`, of order `1/d²` and not shrinking with `δ`. -/
@[paper_result "Multiplicative outcome model" (verdict := corrected) (severity := moderate)]
alias mult_model_L := multG_mixedPartialLe
/-- `L = O(δ²)` is false for the multiplicative model: with two neighbors and unit coefficients
every valid `L` is at least `1/4`, for every `δ > 0`. -/
@[paper_result "Multiplicative outcome model" (verdict := corrected) (severity := moderate)]
alias mult_model_counterexample := multG_counterexample

/-- The smoothness constant of the low-order polynomial model needs `|c_{k,S}|`, and `Sᵢᵏ` is
defined with `|S| ≤ k` but described as "size `k` subsets"; the bound itself is not formalized. -/
paper_not_formalized "Low-order polynomial model" (severity := nit)

/-- Corollary 1: under Assumption 2, `|ATE − E DN| ≤ d² δ² L`. -/
@[paper_result "Corollary 1" (verdict := asStated)]
alias corollary_1 := dn_bias_le_smooth
/-- Corollary 1, the step of its proof: Assumption 2 bounds the second differences of `fᵢᵇ` on
neighbor pairs by `L δ²`. -/
@[paper_result "Corollary 1" (verdict := asStated)]
alias corollary_1_sdiff := SmoothInterference.sdiff_le

/-! ### Variance -/

/-- Theorem 2: at fixed `p`, `Var(DN) ≤ (d + 1)⁴ κ⁴ Y²/N`, the paper's order in `d` and `N`. The
paper's finer dependence on `p` is not reproduced. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2 := var_dn_le
/-- Theorem 2 with a sharper dependence on `p`: `Var(DN) ≤ (d + 1)⁴ Y²/(N p² (1 − p)²)`. The paper
separates the terms `d⁴`, `d³/(p(1 − p))` and `d/(p(1 − p))²`; this bound does not. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_sq := var_dn_le_sq
/-- Theorem 2: the main-text sketch's zero-covariance claim is false; adjacent units are dependent
with no common neighbor (`Cov = 3` on one edge at `p = 1/2`). The appendix proof does not use the
claim. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_adjacent_counterexample := cov_adjacent_counterexample
/-- Theorem 2: each unit's closed neighborhood meets those of at most `(d + 1)²` units, itself
included; the paper's `d²` others is sharper. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := minor)]
alias thm_2_depSet := DiffNbrs.card_depSet_le

/-! ### Clustering -/

/-- Lemma 1 under Assumption 2, in absolute value: the second difference of `fᵢᵇ` between the
neighbors of `i` in two clusters is at most `mn · L δ²`. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1_smooth := abs_blockDiff_condOut_le
/-- Lemma 1, the induction step in discrete form: a second difference between two disjoint blocks
is at most the sum of the pairwise bounds. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1 := abs_blockDiff_le
/-- Lemma 1 in discrete form with one bound `ε` for all pairs. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1_const := abs_blockDiff_le_const
/-- §4: with the main-text `N_i^C` (which includes the own cluster) the estimator is biased even
without interference: `E = 1/p` against `ATE = 1`. -/
@[paper_result "§4 definition of N_i^C" (verdict := corrected) (severity := moderate)
  (scope := definition)]
alias sec_4_mainText_bias := dnCluster_mainText_bias
/-- §4 repaired: with the appendix's `N_i^C`, which excludes the own cluster, DN-Cluster is unbiased
on every graph and clustering when the outcomes have no second differences, in particular
without interference. -/
@[paper_result "§4 definition of N_i^C" (verdict := corrected) (severity := moderate)
  (scope := definition)]
alias sec_4_appendix_unbiased := dnCluster_unbiased_of_sdiff_eq_zero
/-- Theorem 3 under Assumption 2, with the appendix's `N_i^C`:
`|ATE − E DN-Cluster| ≤ (1/N) ∑ᵢ (dᵢ − dᵢᶜ)² · L δ²`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_smooth := dnCluster_bias_le_smooth
/-- Theorem 3: the cluster estimator's bias, as a difference of first-order remainders. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_exact := dnCluster_bias_eq
/-- Theorem 3: the cluster second differences are at most `mᵢ(c) mᵢ(d) εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_sdiff := abs_sdiff_clusOut_le
/-- Theorem 3 from discrete bounds `|Δⱼₖ fᵢᵇ| ≤ εᵢ`, with the sharper constant
`((1 − p)² + p²) ∑_{c < c'} mᵢ(c) mᵢ(c') εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3 := dnCluster_bias_le
/-- Theorem 3 from discrete bounds: `|bias| ≤ (1/N) ∑ᵢ (dᵢ − dᵢᶜ)² εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_cut := dnCluster_bias_le_cut_sq
/-- Theorem 4 is false: no constant makes the bound hold, even for equal clusters, `p = 1/2`, and
`d_C = 1`. `d_C` does not limit how many units see one cluster. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := major)]
alias thm_4_counterexample := dnCluster_variance_counterexample
/-- Theorem 4: on the hub graph with `m` leaf clusters, `Y ≡ 1` and `p = 1/2`, the variance is
`4 + 4/m`; the printed bound is a constant times `5/(m + 1)`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := major)]
alias thm_4_hub := var_dnCluster_hub
/-- Theorem 4 repaired: `Var ≤ (d_C + 1)³ Y²/(p(1 − p))² · n/N`, with `n` the most units whose
closed cluster neighborhood contains one cluster. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := major)]
alias thm_4 := var_dnCluster_le
/-- Theorem 4 repaired, balanced case: if `n/N ≤ K/|C|`, the variance is at most
`K (d_C + 1)³ Y²/((p(1 − p))² |C|)`, the printed order in `|C|`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := major)]
alias thm_4_balanced := var_dnCluster_le_card

/-! ### Tables and §5 -/

/-- Table 1, unit-level DN bias, in `ε`: for the outcome `±ε C(Tᵢ, 2)` the bias is exactly the
average of `((1 − p)² + p²) C(dᵢ, 2) ε`, on every graph. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dn_bias_tight := dn_bias_tight
/-- Table 1, unit-level DN bias, in `δ`: on every graph some outcome satisfying Assumptions 1 and 2
has bias exactly the average of `((1 − p)² + p²) C(dᵢ, 2) L δ²`, of order `d² δ²` on regular graphs
with `d ≥ 2`. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dn_bias_smooth := dn_bias_tight_smooth
/-- Table 2, cluster DN bias: it is zero for every outcome when no unit has two cluster neighbors,
however large the cut degrees, so the `Θ` entry fails as a lower bound there. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dn_cluster_bias_zero := dnCluster_unbiased_of_card_le_one
/-- Table 1, DM variance: it is `4` on every complete graph for the product outcome at `p = 1/2`,
so it is not `Θ(1/N)` uniformly in the degree. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dm_counterexample := var_dm_complete
/-- Table 1, HT variance: on the complete graph with `Y ≡ 1` and `p = 1/2` it is `2^{n+1}`, against
the printed order `2^{n−1}/n`. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_ht_counterexample := var_htClosed_complete
/-- Table 1, DM variance repaired: at most `(d + 1)² Y²/(N p(1 − p))`. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dm := var_dm_le
/-- Table 1, HT variance repaired, with products over `Nᵢ ∪ {i}`: at most
`(d + 1)² (p^{−(d+1)} + (1 − p)^{−(d+1)}) Y²/N`. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_ht := var_htClosed_le
/-- Table 2, DM variance repaired: at most `(d_C + 1) Y²/(p(1 − p)) · n/N`, with `n` as in the
repaired Theorem 4. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_dm_cluster := var_dmCluster_le
/-- Table 2, HT variance repaired: at most
`(d_C + 1) (p^{−(d_C+1)} + (1 − p)^{−(d_C+1)}) Y² · n/N`. -/
@[paper_result "Tables 1 and 2" (verdict := corrected) (severity := moderate)]
alias tables_1_2_ht_cluster := var_htCluster_le

/-- §5: the bound `Var(DM) ≤ Y²/(N p(1 − p))` is false: on the ring of three units the variance is
`4` and the bound is `4/3`. -/
@[paper_result "§5 DM variance bound" (verdict := corrected) (severity := minor)]
alias sec_5_dm_variance_counterexample := dm_variance_counterexample
/-- §5 repaired: `Var(DM) ≤ (d + 1)² Y²/(N p(1 − p))`; the factor is logarithmic in the
paper's regime, so the `Õ` rate survives. -/
@[paper_result "§5 DM variance bound" (verdict := corrected) (severity := minor)]
alias sec_5_dm_variance := var_dm_le

/-- The small-world rates are `Õ` statements about a random graph model (Watts–Strogatz
rewiring), which the library does not have. The RMSE-optimal cluster sizes were checked by hand.
The claim that the DN variance is exponentially smaller than that of any unbiased estimator is
not proved in the paper and was not checked. -/
paper_not_formalized "§5 small-world rates and optimal cluster sizes"

/-- The experiments. The stated second difference of the outcome model, `c₂²`, is wrong: it is
`c₁ c₂²` times the product of `1 + c₂ zₗ` over the other units (by hand and exact computation). -/
paper_not_formalized "§6 experiments" (severity := minor)

/-! ### Witnesses -/

/-- The triangle with the extremal outcome satisfies the hypotheses of Theorem 1. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := ExperimentLib.Witness.DifferencesInNeighbors.dn_bias_le_d_sq_witness
/-- Singleton clusters on the triangle satisfy the hypotheses of Theorem 3. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := ExperimentLib.Witness.DifferencesInNeighbors.dnCluster_bias_witness
/-- The repaired HT estimator is unbiased on the triangle for the extremal outcome. -/
@[paper_witness "HT estimator"]
alias witness_ht := ExperimentLib.Witness.DifferencesInNeighbors.htClosed_witness
/-- The extremal outcome on the triangle satisfies Assumption 2, and Corollary 1 applies. -/
@[paper_witness "Corollary 1"]
alias witness_corollary_1 := ExperimentLib.Witness.DifferencesInNeighbors.corollary_1_witness
/-- Singleton clusters on the triangle satisfy the hypotheses of Theorem 3 with Assumption 2. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3_smooth :=
  ExperimentLib.Witness.DifferencesInNeighbors.dnCluster_bias_smooth_witness
/-- Lemma 1 applies to one unit of the triangle and the clusters of its two neighbors. -/
@[paper_witness "Lemma 1"]
alias witness_lemma_1 := ExperimentLib.Witness.DifferencesInNeighbors.blockDiff_witness
/-- Singleton clusters on the complete graph on three units satisfy the hypotheses of the repaired
Theorem 4. -/
@[paper_witness "Theorem 4"]
alias witness_thm_4 := ExperimentLib.Witness.DifferencesInNeighbors.var_dnCluster_witness

end Paper
end DiffNbrs
end ExperimentLib
