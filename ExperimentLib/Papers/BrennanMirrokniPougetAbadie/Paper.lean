/-
Index of Brennan, Mirrokni, and Pouget-Abadie, "Cluster Randomized Designs for One-Sided
Bipartite Experiments" (arXiv:2210.16415v1), by the paper's numbering. Each numbered result has
an alias pointing to the Lean that formalizes it.
`docs/notes/brennan-mirrokni-pouget-abadie-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Papers.BrennanMirrokniPougetAbadie.Bias
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.BrennanMirrokniPougetAbadie.Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.BrennanMirrokniPougetAbadie

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Cluster Randomized Designs for One-Sided Bipartite Experiments"
  authors := ["Jennifer Brennan", "Vahab Mirrokni", "Jean Pouget-Abadie"]
  arxiv := "2210.16415"
  arxivVersion := 1
  license := "arXiv-1.0"
  source := .latex
  review := .rederivation
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/brennan-mirrokni-pouget-abadie-proof-check.md"
  folders := ["ExperimentLib/Papers/BrennanMirrokniPougetAbadie"]

/-! ### The model and the design -/

/-- Equation (1): the linear potential outcomes model `Y_i = α_i + β_i Z_i + γ_i e_i`. -/
@[paper_result "Equation (1)" (verdict := asStated) (scope := definition)]
alias eq_1 := linOutcome

/-- Equation (2): the dose of an interference unit, the weighted average of its neighbours'
assignments. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2_dose := dose
/-- Equation (2): the exposure of an experimental unit, the weighted average of its neighbours'
doses. -/
@[paper_result "Equation (2)" (verdict := asStated) (scope := definition)]
alias eq_2_expo := expo

/-- Definition 3.1: the balanced `K`-cluster design treats `K_T` of the `K` clusters, chosen
uniformly at random (complete randomization of clusters). -/
@[paper_result "Definition 3.1" (verdict := asStated) (scope := definition)]
alias def_3_1_design := balancedDesign
/-- Definition 3.1: the clusterings into clusters of equal size. -/
@[paper_result "Definition 3.1" (verdict := asStated) (scope := definition)]
alias def_3_1_balanced := Balanced

/-- Lemma F.3: the exposure is linear in the assignment, `e = CZ`. -/
@[paper_result "Lemma F.3" (verdict := asStated)]
alias lemma_F_3 := expo_eq_cmat

/-- Equation (3): flipping `Z_j` from `−1` to `1` moves `e_i` by `2 C_ij`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := expo_update_sub

/-! ### The bias of the difference in means -/

/-- Lemma F.1: the bias is the average over units of the conditional gaps
`E[g_i(Z_i, e_i) − g_i(Z_i, Z_i) | Z_i = ±1]`. -/
@[paper_result "Lemma F.1" (verdict := asStated)]
alias lemma_F_1' := lemma_F_1

/-- Lemma F.2: the weighted conditional gaps of the exposure equal `(2/N)(K/(K−1))` times the
cross-cluster folded weight. The proof writes the conditional probabilities with `i` and `j`
swapped (nit). -/
@[paper_result "Lemma F.2" (verdict := asStated) (severity := nit)]
alias lemma_F_2' := lemma_F_2

/-- Lemma 3.2: the exact bias `τ − E[τ̂_DIM] = (2/N)(K/(K−1)) Σ_i Σ_{j ∉ C(i)} γ_i C_ij`. -/
@[paper_result "Lemma 3.2" (verdict := asStated) (severity := nit)]
alias lemma_3_2_bias' := lemma_3_2_bias
/-- Lemma 3.2: the worst case over `γ ∈ [Γ_0, Γ_1]^N` is `max(|Γ_0|, |Γ_1|) (2/N)(K/(K−1)) H(C)`.
The proof says it is attained at `γ_i = max(|Γ_0|, |Γ_1|)`, which need not lie in the box; it is
attained at the constant vector `Γ_0` or `Γ_1` (nit). -/
@[paper_result "Lemma 3.2" (verdict := asStated) (severity := nit)]
alias lemma_3_2_isGreatest' := lemma_3_2_isGreatest
/-- Lemma 3.2: the balanced clusterings minimizing the worst-case bias are the minimizers of
`H(C)`, for a box with `max(|Γ_0|, |Γ_1|) > 0`. -/
@[paper_result "Lemma 3.2" (verdict := asStated) (severity := nit)]
alias lemma_3_2_argmin' := lemma_3_2_argmin

/-- Lemma 3.3: `Tr Cov(Z, e) = (1 − ((K_T − K_C)/K)²)(N − (K/(K−1)) H(C))`. The proof's
cross-cluster moment `(K_T − K_C)²/(K(K−1))` is wrong; the correct one is
`((K_T − K_C)² − K)/(K(K−1))`, and the lemma survives (moderate). -/
@[paper_result "Lemma 3.3" (verdict := asStated) (severity := moderate)]
alias lemma_3_3_trace' := lemma_3_3_trace
/-- Lemma 3.3: maximizing `Tr Cov(Z, e)` over balanced clusterings is minimizing `H(C)`. -/
@[paper_result "Lemma 3.3" (verdict := asStated) (severity := moderate)]
alias lemma_3_3_argmax' := lemma_3_3_argmax
/-- Lemma 3.3, proof step: the cross-cluster moment `E[Z_i Z_j] = ((K_T − K_C)² − K)/(K(K−1))`. -/
@[paper_result "Lemma 3.3" (verdict := asStated) (severity := moderate)]
alias lemma_3_3_cross_moment := cross_moment_pm
/-- Lemma 3.3, proof step: with `K = 2`, `K_T = 1`, `E[Z_i Z_j] = −1` across clusters, not the
printed `0`. -/
@[paper_result "Lemma 3.3" (verdict := asStated) (severity := moderate)]
alias lemma_3_3_proof_counterexample := lemma_3_3_proof_step_counterexample

/-! ### Robustness -/

/-- Lemma 4.1: for `L`-Lipschitz responses, `|E[τ̂_DIM] − τ*| ≤ (2/N)(K/(K−1)) L H(C)`. -/
@[paper_result "Lemma 4.1" (verdict := asStated) (severity := remark)]
alias lemma_4_1_bound' := lemma_4_1_bound
/-- Lemma 4.1: the bound is attained over `Lip_L(e)`, by `g_i(Z, e) = L e`. -/
@[paper_result "Lemma 4.1" (verdict := asStated) (severity := remark)]
alias lemma_4_1_isGreatest' := lemma_4_1_isGreatest
/-- Lemma 4.1: for `L > 0` the minimax clusterings are the minimizers of `H(C)`; with `L = 0`
every clustering is minimax (remark). -/
@[paper_result "Lemma 4.1" (verdict := asStated) (severity := remark)]
alias lemma_4_1_argmin' := lemma_4_1_argmin

/-- Equation (4): the `Δ`-neighbourhood potential outcomes model. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := Eq4

/-- Lemma 4.2: under Equation (4), `|E[τ̂_DIM] − τ*| ≤ (2B/(NΔ))(K/(K−1)) H(C)`. The proof has
sign and `1/N` slips, and its strict inequality makes the intermediate bound false at
`|Z − e| = Δ`; the final bound holds (nit). -/
@[paper_result "Lemma 4.2" (verdict := asStated) (severity := nit)]
alias lemma_4_2 := lemma_4_2_bound

/-- Equation (5): `Tr Var(d)` is an affine function of the dose-normalized cut, with negative
slope. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5_trace' := eq_5_trace
/-- Equation (5): maximizing `Tr Var(d)` over balanced clusterings is minimizing
`Σ_i Σ_{j ∉ C(i)} Σ_s (w_is/Σ_k w_ks)(w_js/Σ_k w_ks)`. -/
@[paper_result "Equation (5)" (verdict := asStated)]
alias eq_5_argmax' := eq_5_argmax

/-- Appendix A: the bias formula holds for any linear exposure `e = CZ`, normalized or not. The
text says the objective "minimizes" `Tr Cov(Z, e)` where it maximizes it, and swaps `w_is` and
`w_js` in the unnormalized flip differences (nit). The graphical interpretation for a general `C`
is not formalized. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := nit)]
alias appendixA_bias := bias_linearExposure
/-- Appendix A: for a nonnegative `C`, the minimax clusterings over `γ ∈ [Γ_0, Γ_1]^N` minimize
`Σ_i Σ_{j ∉ C(i)} C_ij`. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := nit)]
alias appendixA_argmin := argmin_linBiasSetC
/-- Appendix A: for any `C`, maximizing `Tr Cov(Z, CZ)` is minimizing `Σ_i Σ_{j ∉ C(i)} C_ij`. -/
@[paper_result "Appendix A" (verdict := asStated) (severity := nit)]
alias appendixA_trace := argmax_trace_cov

end ExperimentLib.BrennanMirrokniPougetAbadie.Paper
