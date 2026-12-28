/-
Index of Park & Wager, "Treatment effect estimation under convergent network interference"
(arXiv:2603.25032v2), by the paper's numbering. Lemmas, the proposition and the corollary share
one counter (`\newtheorem{corollary}[lemma]`, `\newtheorem{proposition}[lemma]`), and the appendix
does not reset it, so the appendix lemmas are 9–16: 9 (unnamed: SUTVA convergence gives
`Fₙ ⇒ F`), 10 `interpret`, 11 `rare`, 12 `exp`, 13 `concentration_deg`, 14 `move_Haj`,
15 `coupling_lemma_Haj`, 16 `permutation`.

Theorem 1 is formalized for HT with the limiting variance as a hypothesis (`thm_1_ht`); the
identification of that variance with `V^HT_{L,ℓ,π}` (Lemma 1, Proposition 5, Lemma 6, Corollary 8)
and the Hájek half are not. Definitions 2 and 3, the remarks after Definition 3 and Condition 3,
Lemma 4, §4.2 and Lemma 10 are stated for the paper's own objects on `[0, 1]`.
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
public import ExperimentLib.Papers.ParkWager.OutcomeClass
public import ExperimentLib.Papers.ParkWager.Kernel
public import ExperimentLib.Papers.ParkWager.DegreeProfile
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
  source := .latex
  review := .rederivation

/-! ### §2–§3: setting, cut norm, examples -/

/-- §2.1: the HT estimator as displayed. -/
@[paper_result "§2.1" (verdict := asStated) (scope := definition)]
alias sec_2_1_ht := htPW_eq
/-- §2.1, not claimed by the paper: HT is unbiased for the ADE on a simple graph under
Bernoulli(`π`). -/
@[paper_result "§2.1" (verdict := asStated) (scope := definition)]
alias sec_2_1_ht_unbiased := htPW_unbiased
/-- §2.1: the class `ℱ`, with derivatives of orders 0 to 3 bounded by `C`. The direct proof of
Theorem 1 needs only orders 0 to 2. -/
@[paper_result "§2.1 class ℱ" (verdict := asStated) (severity := remark) (scope := definition)]
alias sec_2_1_classF := outcomeClass
/-- §2.1: a member of `ℱ` satisfies the order-two class that the proofs use. -/
@[paper_result "§2.1 class ℱ" (verdict := asStated) (severity := remark) (scope := definition)]
alias sec_2_1_classF_order_two := classF_of_mem_outcomeClass
/-- Definition 2 (cut norm): the supremum over measurable `S, T ⊆ [0, 1]`. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := kernelCutNorm
/-- The display after Definition 2, for two graphs on `n` vertices. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2_display := abs_block_le_kernelCutNorm
/-- Definition 2 on step functions: the supremum is a maximum over sets of units. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2_step := kernelCutNorm_stepFn
/-- Definition 2 on the grid: weights in `[0, 1]` do no better than sets of units, the step that
reduces measurable sets to unions of cells in `def_2_step`. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2_fractional := abs_bilinear_le_cutNorm
/-- Definition 3: graph convergence at scale `ρₙ`, up to relabeling. -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def_3 := GraphTendsto
/-- A sequence that converges in the sense of Definition 3: `Kₙ` with one vertex isolated. -/
@[paper_witness "Definition 3"]
alias witness_def_3 := isolateFirst_graphTendsto
/-- The remark after Definition 3: `‖Aₙ‖₁/ρₙ → ‖A‖₁` when `Aₙ` converges to the kernel `A`. -/
@[paper_result "Remark after Definition 3" (verdict := asStated)]
alias def_3_edge_density := graphTendsto_edgeDensity
/-- The remark after Definition 3 applies to `Kₙ` with one vertex isolated. -/
@[paper_witness "Remark after Definition 3"]
alias witness_def_3_edge_density := isolateFirst_edgeDensity
/-- Lemma 2's convergence claims are not formalized. Its construction copies the graphon's
diagonal, so it has a self-loop at every unit when `L(u, u) = 1`. -/
@[paper_result "Lemma 2" (verdict := notFormalized) (severity := nit)]
alias lemma_2_diag := graphonMatrix_diag
/-- Finding: with every self-loop present and `f(w, x) = x`, `E[τ̂_HT] = 1/n` while the displayed
estimand, which holds `Rᵢ` fixed, is 0. -/
@[paper_result "Lemma 2" (verdict := notFormalized) (severity := nit)]
alias lemma_2_loop_bias := loop_ht_bias
/-- §3.1.2: the half graph is Lemma 2's construction. The `L¹` limit is not formalized. -/
@[paper_result "§3.1.2 half graph" (verdict := partialProof) (severity := remark)]
alias lemma_2_half_graph := graphonMatrix_half
/-- The half graph has a vertex of degree 1, so it fails Condition 3(b), as the paper's §5 says. -/
@[paper_result "§3.1.2 half graph" (verdict := partialProof) (severity := remark)]
alias half_graph_fails_cond_3b := not_minDeg_halfGraph
/-- The half graphs therefore fail Condition 3 as a whole. -/
@[paper_witness "§3.1.2 half graph"]
alias witness_half_graph := not_degreeCondition_halfGraph
/-- Lemma 4 (`perturb`), with a rate: on the grid, `k` changed pairs move the cut-norm distance by
at most `2k/(n²ρ)`. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_finite := perturb_finite
/-- Lemma 4 (`perturb`), for any integrable limit. -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4 := perturb_kernel_tendsto
/-- Finding: Lemma 4 keeps cut-norm convergence but can break Condition 3(b). -/
@[paper_result "Lemma 4" (verdict := asStated) (severity := remark)]
alias lemma_4_breaks_cond_3b := isolateFirst_breaks_minDeg
/-- Lemma 4 applies to `Kₙ` with the edges at one vertex deleted. -/
@[paper_witness "Lemma 4"]
alias witness_lemma_4 := isolateFirst_tendsto

/-! ### §4: Conditions and Theorem 1 -/

/-- The remark after Condition 3: in the dense case Condition 3(a) holds. -/
@[paper_result "Remark after Condition 3" (verdict := asStated)]
alias cond_3a_dense := sum_deg_pow_four_le
/-- The remark after Condition 3: a graphon is in `L⁴`, so Condition 2(a) holds in the dense
case. -/
@[paper_result "Remark after Condition 3: Condition 2(a)" (verdict := asStated)]
alias cond_2a_dense := memLp_four_of_graphon
/-- Theorem 1 (HT), assuming that `π(1 − π)(1/n) ∑ ψᵢ²` converges. The paper derives this from the
graph limit and identifies the limit as `V^HT`; neither step is formalized. -/
@[paper_result "Theorem 1 (HT)" (verdict := partialProof) (severity := remark)]
alias thm_1_ht := tendstoInDistribution_htPW_of_var
/-- Theorem 1, the probabilistic step: a statistic within `o(n^{-1/2})` in `L²` of a linear form
with converging variance and a Lyapunov bound is asymptotically normal. -/
@[paper_result "Theorem 1 (HT)" (verdict := partialProof) (severity := remark)]
alias thm_1_clt_step := tendstoInDistribution_of_linear
/-- Theorem 1, the remainder rate `n E[rem²] = O(1/(n ρₙ))` (Lemma 7 with Lemma 10). -/
@[paper_result "Theorem 1 (HT)" (verdict := partialProof) (severity := remark)]
alias thm_1_remainder_rate := n_E_remHT_sq_le
/-- Theorem 1, the Lyapunov rate `(1/n²) ∑ ψᵢ⁴ = O(1/n)`. -/
@[paper_result "Theorem 1 (HT)" (verdict := partialProof) (severity := remark)]
alias thm_1_lyapunov_rate := sum_psi_four_le
/-- Non-vacuity: Theorem 1 (HT) on `Kₙ`, `π = 1/2`, limit `N(0, 1)`. -/
@[paper_witness "Theorem 1 (HT)"]
alias thm_1_witness := Witness.tendstoInDistribution_htPW_complete
/-- Beside Theorem 1, not claimed by the paper: HT is consistent when the minimum degree grows. -/
@[paper_result "Theorem 1 (HT)" (verdict := partialProof) (severity := remark)]
alias thm_1_consistency := ht_consistent

/-- Lemma 7 (`move`) for HT, exact form: `τ̂_HT` is a constant plus the linear term, a cross term,
and a Taylor term. -/
@[paper_result "Lemma 7 (HT)" (verdict := partialProof) (severity := remark)]
alias lemma_7_decomp := htPW_decomp
/-- Lemma 7 (`move`) for HT and a deterministic population: the remainder's second moment
(Efron–Stein). The display for the random `(Lₙ, ℓₙ)` is not formalized. -/
@[paper_result "Lemma 7 (HT)" (verdict := partialProof) (severity := remark)]
alias lemma_7_remainder := E_remHT_sq_le
/-- Lemma 7: the class `ℱ` gives the Taylor flip bound (orders 0–2 suffice). -/
@[paper_result "Lemma 7 (HT)" (verdict := partialProof) (severity := remark)]
alias lemma_7_taylor := taylorFlip_of_classF

/-- §4.2: `V^HT ≥ V^HAJ` iff `(E[ℛᵢ + 𝒬ᵢ])² ≥ (E 𝒬ᵢ)²`, for `(L, ℓ)` under Condition 2. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_comparison := kernel_vHaj_le_vHT_iff
/-- §4.2: without interference `𝒬ᵢ = 0` and the Hájek variance is never larger. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_no_interference := kernel_vHaj_le_vHT_of_no_interference
/-- §4.2: HT can have the smaller limiting variance, from `L ≡ 1`, `ℓ(t, w, x) = w (x − 1)` and
`π = 1/2`. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_ht_can_win := vHT_lt_vHaj_witness
/-- §4.2: `ℛᵢ + 𝒬ᵢ` is square integrable under Condition 2, so both variances are finite. -/
@[paper_result "§4.2" (verdict := asStated)]
alias sec_4_2_finite := memLp_influence

/-! ### Appendix -/

/-- Lemma 10 (`interpret`), (a) to (e), from Conditions 1 and 3. -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10 := interpret_of_conditions
/-- Lemma 10 applies to `Kₙ` with `ρₙ = 1`. -/
@[paper_witness "Lemma 10"]
alias witness_lemma_10 := interpret_complete
/-- Lemma 10(a), the step: `log ρₙ / log n > α` eventually gives `ρₙ ≥ n^α`. -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_a := interpret_a
/-- The hypotheses of the step for Lemma 10(a) are satisfiable. -/
@[paper_witness "Lemma 10"]
alias witness_lemma_10_a := Witness.interpret_a_const_two
/-- Lemma 10, the step (c) ⇒ (d). -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_d := sum_sq_le_of_sum_pow_four_le
/-- Lemma 10, the step (c) ⇒ (e). -/
@[paper_result "Lemma 10" (verdict := asStated)]
alias lemma_10_e := sum_le_of_sum_pow_four_le
/-- Eq. (`useful`): `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²`, an equality where the paper prints `≤`. -/
@[paper_result "Eq. (useful)" (verdict := asStated)]
alias eq_useful := sum_gamma_eq
/-- Lemma 15 (`coupling_lemma_Haj`) is not formalized. One step of its proof: the factorization of
`D₃`. -/
@[paper_result "Lemma 15" (verdict := notFormalized)]
alias lemma_15_d3 := d3_eq
/-- Lemma 15 (`coupling_lemma_Haj`), one step of its proof: the bound on the coefficient factor of
`D₃`. -/
@[paper_result "Lemma 15" (verdict := notFormalized)]
alias lemma_15_d3_bound := d3_bound
/-- Lemma 16 (`permutation`) for HT, for a fixed population and permutation; the random case follows
by conditioning. -/
@[paper_result "Lemma 16" (verdict := asStated)]
alias lemma_16_ht := permutation_law_ht
/-- Lemma 16 (`permutation`) for Hájek, for a fixed population and permutation, with an empty arm
contributing 0. -/
@[paper_result "Lemma 16" (verdict := asStated)]
alias lemma_16_hajek := permutation_law_hajek

/-! ### Not formalized -/

/-- Convergence under SUTVA: `L¹` convergence of step functions. -/
paper_not_formalized "Definition 1" (scope := definition)
/-- Joint convergence of `(Gₙ, vₙ)` under one relabeling. Definition 3 covers the graph part; no
formalized result uses the joint form. -/
paper_not_formalized "Definition 4" (scope := definition)
/-- `G(n, L, ρₙ)` converges almost surely: random graphons. -/
paper_not_formalized "Lemma 1"
/-- The Erdős–Rényi special case of Lemma 1. -/
paper_not_formalized "Remark after Lemma 1"
/-- Random thinning converges almost surely. -/
paper_not_formalized "Lemma 3"
/-- The identification `V = V^HT_{L,ℓ,π}` in Theorem 1 (graphons, cut distance, the coupling). -/
paper_not_formalized "Theorem 1: identification of the variance"
/-- Theorem 1 for Hájek: a ratio estimator, undefined when one arm is empty. -/
paper_not_formalized "Theorem 1 (Hájek)" (severity := remark)
/-- Li & Wager's Theorem 4, cited. -/
paper_not_formalized "Proposition 5" (scope := cited)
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
as 0.199, which may be a Monte Carlo value. -/
paper_not_formalized "§5 simulations" (severity := nit) (scope := noClaim)

end Paper
end ParkWager
end ExperimentLib
