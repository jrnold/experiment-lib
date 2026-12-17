/-
Index of Park & Wager, "Treatment effect estimation under convergent network interference"
(arXiv:2603.25032v2), by the paper's numbering. Lemmas, the proposition and the corollary share
one counter (`\newtheorem{corollary}[lemma]`, `\newtheorem{proposition}[lemma]`), and the appendix
does not reset it, so the appendix lemmas are 9–16: 9 (unnamed: SUTVA convergence gives
`Fₙ ⇒ F`), 10 `interpret`, 11 `rare`, 12 `exp`, 13 `concentration_deg`, 14 `move_Haj`,
15 `coupling_lemma_Haj`, 16 `permutation`.

Theorem 1 is formalized for HT with the limiting variance as a hypothesis (`thm_1_ht`); the
identification of that variance with `V^HT_{L,ℓ,π}` (Lemma 1, Proposition 5, Lemma 6, Corollary 8)
and the Hájek half are not. Lemma 10(b) and (c) restate Condition 3; they appear as the
hypotheses `h3b` and `h3a` of `tendstoInDistribution_htPW_of_var`.
`docs/notes/park-wager-convergent-interference-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.ParkWager.Witness
public import ExperimentLib.Papers.ParkWager.Remarks
public import ExperimentLib.Papers.ParkWager.Consistency
public import ExperimentLib.Papers.ParkWager.LimitVariance
public import ExperimentLib.Papers.ParkWager.LinearStat
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace ParkWager
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Treatment effect estimation under convergent network interference"
  authors := ["Bryan Park", "Stefan Wager"]
  arxiv := "2603.25032"
  arxivVersion := 2
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-650"]
  note := "docs/notes/park-wager-convergent-interference-proof-check.md"
  folders := ["ExperimentLib/Papers/ParkWager"]

/-! ### §2–§3: setting, cut norm, examples -/

/-- §2.1: the HT estimator as displayed. -/
@[paper_result "§2.1" (verdict := asStated)]
alias sec_2_1_ht := htPW_eq
/-- §2.1: HT is unbiased for the ADE on a simple graph under Bernoulli(`π`). -/
@[paper_result "§2.1" (verdict := asStated)]
alias sec_2_1_ht_unbiased := htPW_unbiased
/-- Definition 2 (cut norm), on step functions of the `n × n` grid; `le_cutNorm` is the display
after it. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias def_2 := cutNorm
/-- Definition 2: fractional sets do no better than sets, so the grid cut norm is the paper's. -/
@[paper_result "Definition 2" (verdict := asStated)]
alias def_2_fractional := abs_bilinear_le_cutNorm
/-- The remark after Definition 3: cut-norm convergence gives convergence of edge densities. -/
@[paper_result "Remark after Definition 3" (verdict := partialProof)]
alias def_3_edge_density := edgeDensity_tendsto
/-- The hypotheses of Remark after Definition 3 are satisfiable. -/
@[paper_witness "Remark after Definition 3"]
alias witness_def_3_edge_density := Witness.edgeDensity_tendsto_gap
/-- Lemma 2's construction copies the graphon's diagonal: self-loops when `L(u, u) ≠ 0`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_diag := graphonMatrix_diag
/-- Finding: with Lemma 2's self-loops HT is biased by `1/n`. -/
@[paper_result "Lemma 2" (verdict := partialProof) (severity := nit)]
alias lemma_2_loop_bias := loop_ht_bias
/-- §3.1.2: the half graph is Lemma 2's construction. -/
@[paper_result "§3.1.2 half graph" (verdict := partialProof) (severity := remark)]
alias lemma_2_half_graph := graphonMatrix_half
/-- §3.1.2: the half graph has a vertex of degree 1, so it fails Condition 3(b). -/
@[paper_result "§3.1.2 half graph" (verdict := partialProof) (severity := remark)]
alias half_graph_fails_cond_3b := halfGraph_first
/-- Lemma 4 (`perturb`), finite form. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_finite := perturb_finite
/-- Lemma 4 (`perturb`). -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4 := perturb_tendsto
/-- Finding: Lemma 4 keeps cut-norm convergence but can break Condition 3(b). -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_breaks_cond_3b := gap_sequence
/-- The hypotheses of Lemma 4 are satisfiable. -/
@[paper_witness "Lemma 4"]
alias witness_lemma_4 := gap_sequence

/-! ### §4: Conditions and Theorem 1 -/

/-- The remark after Condition 3: in the dense case Condition 3(a) holds. -/
@[paper_result "Remark after Condition 3" (verdict := asStated)]
alias cond_3a_dense := sum_deg_pow_four_le
/-- Theorem 1 (HT), with the limiting variance `V` as a hypothesis. -/
@[paper_result "Theorem 1 (HT)" (verdict := conditional) (severity := remark)]
alias thm_1_ht := tendstoInDistribution_htPW_of_var
/-- Theorem 1, the probabilistic step: a statistic within `o_p(n^{-1/2})` of a linear form with
converging variance and a Lyapunov bound is asymptotically normal. -/
@[paper_result "Theorem 1 (HT)" (verdict := conditional) (severity := remark)]
alias thm_1_clt_step := tendstoInDistribution_of_linear
/-- Theorem 1, the remainder rate `n E[rem²] = O(1/(n ρₙ))` (Lemma 7 with Lemma 10). -/
@[paper_result "Theorem 1 (HT)" (verdict := conditional) (severity := remark)]
alias thm_1_remainder_rate := n_E_remHT_sq_le
/-- Theorem 1, the Lyapunov rate `(1/n²) ∑ ψᵢ⁴ = O(1/n)`. -/
@[paper_result "Theorem 1 (HT)" (verdict := conditional) (severity := remark)]
alias thm_1_lyapunov_rate := sum_psi_four_le
/-- Non-vacuity: Theorem 1 (HT) on `Kₙ`, `π = 1/2`, limit `N(0, 1)`. -/
@[paper_witness "Theorem 1 (HT)"]
alias thm_1_witness := Witness.tendstoInDistribution_htPW_complete
/-- Theorem 1's first-moment shadow: HT is consistent when the minimum degree grows. -/
@[paper_result "Theorem 1 (HT)" (verdict := conditional) (severity := remark)]
alias thm_1_consistency := ht_consistent

/-- Lemma 7 (`move`) for HT, exact form: `τ̂_HT − τ̄` is the linear term plus a remainder. -/
@[paper_result "Lemma 7 (HT)" (verdict := asStated) (severity := remark)]
alias lemma_7_decomp := htPW_decomp
/-- Lemma 7 (`move`) for HT, the remainder's second moment (Efron–Stein). -/
@[paper_result "Lemma 7 (HT)" (verdict := asStated) (severity := remark)]
alias lemma_7_remainder := E_remHT_sq_le
/-- Lemma 7: the class `ℱ` gives the Taylor flip bound (orders 0–2 suffice). -/
@[paper_result "§2.1 class ℱ" (verdict := asStated) (severity := remark)]
alias lemma_7_taylor := taylorFlip_of_classF

/-- §4.2: `V^HT ≥ V^HAJ` iff `(E[R + Q])² ≥ (E Q)²`. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_comparison := vHaj_le_vHT_iff
/-- §4.2: without interference the Hájek variance is never larger. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_no_interference := vHaj_le_vHT_of_Q_zero
/-- §4.2: under interference HT can have the smaller limiting variance. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_ht_can_win := vHT_lt_vHaj_witness

/-! ### Appendix -/

/-- Lemma 10(a) (`interpret`): `log ρₙ / log n > α` eventually gives `ρₙ ≥ n^α`. -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_a := interpret_a
/-- The hypotheses of Lemma 10 are satisfiable. -/
@[paper_witness "Lemma 10"]
alias witness_lemma_10_a := Witness.interpret_a_const_two
/-- Lemma 10 (c) ⇒ (d). -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_d := sum_sq_le_of_sum_pow_four_le
/-- Lemma 10 (c) ⇒ (e). -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_e := sum_le_of_sum_pow_four_le
/-- Eq. (`useful`): `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²`. -/
@[paper_result "Eq. (useful)" (verdict := asStated)]
alias eq_useful := sum_gamma_eq
/-- Lemma 15 (`coupling_lemma_Haj`): the factorization of `D₃`. -/
@[paper_result "Lemma 15" (verdict := partialProof)]
alias lemma_15_d3 := d3_eq
/-- Lemma 15 (`coupling_lemma_Haj`): the bound on `D₃`. -/
@[paper_result "Lemma 15" (verdict := partialProof)]
alias lemma_15_d3_bound := d3_bound
/-- Lemma 16 (`permutation`) for HT. -/
@[paper_result "Lemma 16" (verdict := asStated)]
alias lemma_16_ht := permutation_law_ht
/-- Lemma 16 (`permutation`) for Hájek. -/
@[paper_result "Lemma 16" (verdict := asStated)]
alias lemma_16_hajek := permutation_law_hajek

/-! ### Not formalized -/

/-- Convergence under SUTVA: `L¹` convergence of step functions. -/
paper_not_formalized "Definition 1"
/-- Convergence of `(Gₙ, vₙ)`: needs measure-preserving relabelings of `[0, 1]`. Used through its
consequence, the variance hypothesis of `thm_1_ht`. -/
paper_not_formalized "Definition 4"
/-- `G(n, L, ρₙ)` converges almost surely: random graphons. -/
paper_not_formalized "Lemma 1"
/-- The Erdős–Rényi special case of Lemma 1. -/
paper_not_formalized "Remark after Lemma 1"
/-- Random thinning converges almost surely. -/
paper_not_formalized "Lemma 3"
/-- Dense case, Condition 2(a): a statement about the kernel `L`. -/
paper_not_formalized "Remark after Condition 3: Condition 2(a)"
/-- The identification `V = V^HT_{L,ℓ,π}` in Theorem 1 (graphons, cut distance, the coupling). -/
paper_not_formalized "Theorem 1: identification of the variance"
/-- Theorem 1 for Hájek: a ratio estimator, undefined when one arm is empty. -/
paper_not_formalized "Theorem 1 (Hájek)" (severity := nit)
/-- Li & Wager's Theorem 4, cited. -/
paper_not_formalized "Proposition 5"
/-- The coupling of `(Gₙ, vₙ)` with `(Lₙ, ℓₙ)`. -/
paper_not_formalized "Lemma 6"
/-- The conditional CLT for almost every `(Lₙ, ℓₙ)`. -/
paper_not_formalized "Corollary 8"
/-- SUTVA convergence gives `Fₙ ⇒ F`. -/
paper_not_formalized "Lemma 9"
/-- Minimum degree of `Lₙ` (random-graph side). -/
paper_not_formalized "Lemma 11"
/-- Degree moments of `Lₙ`; the proof writes `E[deg]^k` for `E[deg^k]`. -/
paper_not_formalized "Lemma 12" (severity := nit)
/-- `Lₙ` satisfies Condition 3 almost surely. -/
paper_not_formalized "Lemma 13"
/-- The Hájek linearization. -/
paper_not_formalized "Lemma 14"
/-- The simulations; the limiting variances are checked in Python, and HT's `0.19958` is printed
as 0.199. -/
paper_not_formalized "§5 simulations" (severity := nit)

end Paper
end ParkWager
end ExperimentLib
