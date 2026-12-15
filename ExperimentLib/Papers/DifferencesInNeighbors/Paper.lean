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
label and is not tagged.
-/
module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighbors
public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighborsCLT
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

/-! ### The estimator and its first-order expansion -/

/-- The DN estimator written with the `p`-probability weights equals the neighbor-assignment view. -/
@[paper_result "Eq. DN-assignment-view" (verdict := asStated)]
alias eq_dn_assignment_view := dn_eq_dnNbr
/-- At `p = 1/2`, DN is the HT direct estimator plus Hu, Li & Wager's HT AIE. -/
@[paper_result "Eq. DN-equal-probability" (verdict := asStated)]
alias eq_dn_half := dn_half_eq_ht_add_htAIE
/-- At `p = 1/2`, `E[DN]` is the average overall effect. -/
@[paper_result "Eq. DN-equal-probability" (verdict := asStated)]
alias eq_dn_half_aoe := dn_half_unbiased_aoe
/-- The moments of `η`: `E η = 0`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_eta := coin_eta
/-- The moments of `η`: `E |η|`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_abs_eta := coin_abs_eta
/-- The moments of `ξ`: `E ξ = 0`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_xi := coin_xi
/-- The moments of `η`: `E η²`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_eta_sq := coin_eta_sq
/-- The moments of `ξ`: `E ξ²`. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_xi_sq := coin_xi_sq
/-- The identity relating `ξ` to the coin. -/
@[paper_result "Eq. basic-property" (verdict := asStated)]
alias eq_basic_xi_eq := xi_eq
/-- §3.3: `E[DN]` is the first-order expansion; needs no interference assumption. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_E_dn := E_dn
/-- §3.3: the expectation of the DN weight times the coin. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_weight := E_dnWeight_mul
/-- §3.3: the expected finite difference is the marginal effect. -/
@[paper_result "§3.3 first-order expansion" (verdict := asStated)]
alias sec_3_3_margEffect := E_fd_eq_margEffect

/-! ### The Horvitz–Thompson estimator -/

/-- The printed HT estimator (products over `Nᵢ`) has expectation `E[yᵢ(z^{Nᵢ=1})] −
E[yᵢ(z^{Nᵢ=0})]`, which leaves `zᵢ` random. -/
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
/-- Theorem 1: the remainder grows by `(b − p)² ∑_{j ∈ S} E[Δⱼₖ f]` per inserted coordinate. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_insert := taylorRem_insert
/-- Theorem 1, sharp bound: `|ATE − E DN| ≤ ((1 − p)² + p²) C(dᵢ, 2) εᵢ`, at most `d² ε / 2`. -/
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
/-- The multiplicative outcome model: `ε = O(δ²/d²)`, not `L = O(δ²)`, so `d² ε` does not grow
with the degree. -/
@[paper_result "Multiplicative outcome model" (verdict := corrected) (severity := moderate)]
alias mult_model_eps := multModel_eps_le

/-- The smoothness constant of the low-order polynomial model needs `|c_{k,S}|`, and `Sᵢᵏ` is
defined with `|S| ≤ k` but described as "size `k` subsets"; the bound itself is not formalized. -/
paper_not_formalized "Low-order polynomial model" (severity := nit)

/-- The step from a bound `L` on continuous second derivatives to `ε = δ² L` needs calculus on
`g : [0, δ]^N → ℝ`; the discrete `ε` statements carry the content. -/
paper_not_formalized "Corollary 1"

/-! ### Variance -/

/-- Theorem 2: at fixed `p`, `Var(DN) ≤ (d + 1)⁴ κ⁴ Y²/N`, the paper's order in `d` and `N`. The
paper's finer dependence on `p` is not reproduced. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := moderate)]
alias thm_2 := var_dn_le
/-- Theorem 2: the proof's independence claim is false; adjacent units are dependent even with no
common neighbor (`Cov = 3` on one edge at `p = 1/2`). -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := moderate)]
alias thm_2_adjacent_counterexample := cov_adjacent_counterexample
/-- Theorem 2: each unit depends on at most `(d + 1)²` others. -/
@[paper_result "Theorem 2" (verdict := partialProof) (severity := moderate)]
alias thm_2_depSet := DiffNbrs.card_depSet_le

/-! ### Clustering -/

/-- Lemma 1 (the cluster block lemma), in absolute value and with pair weights. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1 := abs_blockDiff_le
/-- Lemma 1 with constant weights. -/
@[paper_result "Lemma 1" (verdict := asStated) (severity := nit)]
alias lemma_1_const := abs_blockDiff_le_const
/-- §4: with the main-text `N_i^C` (which includes the own cluster) the estimator is biased even
without interference: `E = 1/p` against `ATE = 1`. -/
@[paper_result "§4 definition of N_i^C" (verdict := corrected) (severity := moderate)]
alias sec_4_mainText_bias := dnCluster_mainText_bias
/-- Theorem 3: the cluster estimator's bias, exactly. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_exact := dnCluster_bias_eq
/-- Theorem 3: the cluster second differences are at most `mᵢ(c) mᵢ(d) εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_sdiff := abs_sdiff_clusOut_le
/-- Theorem 3 with the appendix's `N_i^C`, with a sharper constant
`∑_{c < c'} mᵢ(c) mᵢ(c') εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3 := dnCluster_bias_le
/-- Theorem 3 in the paper's form: `|bias| ≤ (1/N) ∑ᵢ (dᵢ − dᵢᶜ)² εᵢ`. -/
@[paper_result "Theorem 3" (verdict := asStated) (severity := remark)]
alias thm_3_cut := dnCluster_bias_le_cut_sq
/-- Tables 1 and 2: the `Θ` entries are only upper bounds in the paper. The DN bias row has a
matching worst-case lower bound in `ε` terms: the bias is exactly
`((1 − p)² + p²) C(dᵢ, 2) ε` on every graph. -/
@[paper_result "Tables 1 and 2" (verdict := partialProof) (severity := minor)]
alias tables_1_2_dn_bias_tight := dn_bias_tight

/-- The cluster variance bound: the `var_dn_le` argument transfers to cluster coins with
dependency sets built from cluster neighborhoods; not checked in detail and not formalized. -/
paper_not_formalized "Theorem 4"

/-- The small-world rates are `Õ` statements about a random graph model (Watts–Strogatz
rewiring); there is no random-graph layer here. The RMSE-optimal cluster sizes were checked by
hand. -/
paper_not_formalized "§5 small-world rates and optimal cluster sizes"

/-- The experiments. -/
paper_not_formalized "§6 experiments"

/-! ### Witnesses -/

/-- The triangle with the extremal outcome satisfies the hypotheses of Theorem 1. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := ExperimentLib.Witness.DifferencesInNeighbors.dn_bias_le_d_sq_witness
/-- Singleton clusters on the triangle satisfy the hypotheses of Theorem 3. -/
@[paper_witness "Theorem 3"]
alias witness_thm_3 := ExperimentLib.Witness.DifferencesInNeighbors.dnCluster_bias_witness
/-- The repaired HT estimator is unbiased on the triangle with singleton clusters. -/
@[paper_witness "HT estimator"]
alias witness_ht := ExperimentLib.Witness.DifferencesInNeighbors.htClosed_witness

end Paper
end DiffNbrs
end ExperimentLib
