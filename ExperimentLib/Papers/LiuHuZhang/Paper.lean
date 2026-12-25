/-
Index of Liu, Hu & Zhang, "Estimating Treatment and Spillover Effects with the Ego-Cluster
Experimental Design" (arXiv:2605.00534v1), by the paper's numbering. Theorems, assumptions and
algorithms have separate counters; remarks are numbered within sections. Unnumbered claims in the
text with mathematical content are indexed by section.
`docs/notes/liu-hu-zhang-ego-cluster-proof-check.md` gives the verdicts.

Theorems 1 to 5 (consistency and asymptotic normality of the regression estimators, consistency of
`σ̂²_ε`) are not formalized; their proofs are in a supplement that is not part of the arXiv source.
The finite-sample algebra behind Theorem 2's variances is formalized (`Moments.lean`).
-/
module

public import ExperimentLib.Papers.LiuHuZhang.Reassign
public import ExperimentLib.Papers.LiuHuZhang.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LiuHuZhang
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Estimating Treatment and Spillover Effects with the Ego-Cluster Experimental Design"
  authors := ["Xiao Liu", "Feifang Hu", "Jingfei Zhang"]
  arxiv := "2605.00534"
  arxivVersion := 1
  license := "arXiv-1.0"
  source := .latex
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/liu-hu-zhang-ego-cluster-proof-check.md"
  folders := ["ExperimentLib/Papers/LiuHuZhang"]
  review := .rederivation

/-! ### §2: model, design and estimands -/

/-- §2.1: `τ_GTE = β + γ`, the global treatment parameter. It holds for every draw of the errors,
so the paper's expectation is not needed. -/
@[paper_result "Section 2.1 estimands" (verdict := asStated)]
alias sec_2_1_tauGTE := tauGTE_eq
/-- §2.1: `τ_SE = γ` for either own treatment (Lean allows every real `t`), for every draw of the
errors. -/
@[paper_result "Section 2.1 estimands" (verdict := asStated)]
alias sec_2_1_tauSE := tauSE_eq

/-- §2.2: `R = diag(D)⁻¹ A C`. -/
@[paper_result "Section 2.2 interference matrix" (verdict := asStated)]
alias sec_2_2_R_matrix := R_eq_matrix
/-- §2.2: `ρ_i = ∑_k R_ik T^E_k`. -/
@[paper_result "Section 2.2 interference matrix" (verdict := asStated)]
alias sec_2_2_rho := rho_eq_sum_R
/-- §2.2: under complete randomization every loss rate is 1. -/
@[paper_result "Section 2.2 interference matrix" (verdict := asStated)]
alias sec_2_2_cr_lossRate := lossRate_id
/-- §2.2: under complete randomization `𝒦_i = 𝒩(i;1)`. -/
@[paper_result "Section 2.2 interference matrix" (verdict := asStated)]
alias sec_2_2_cr_Kset := Kset_id
/-- The average loss rate `r̄_n` is the cut share `Graph.bn` used for other cluster designs in
this library (a cross-reference, when every unit has a neighbour). -/
@[paper_result "Section 2.2 interference matrix" (verdict := asStated)]
alias sec_2_2_rbar_eq_bn := rbar_eq_bn

/-- Assumption 1's design (i.i.d. Bernoulli(1/2) egos, alters follow their ego). The cluster-size
condition `max_k |E_k| = o(n)` is a condition on a sequence of designs, used only by Theorems 1
to 5, which are not formalized. -/
@[paper_result "Assumption 1" (verdict := notFormalized) (scope := definition)]
alias assumption_1_design := egoDesign

/-- §2.3: `ρ_i = (1 − r_i) T^E_{e(i)} + ∑_{k ≠ e(i)} R_ik T^E_k`. -/
@[paper_result "Section 2.3 decomposition" (verdict := asStated)]
alias sec_2_3_decomp := rho_eq_decomp
/-- §2.3: if every loss rate is zero then `ρ_i = T_i`. -/
@[paper_result "Section 2.3 decomposition" (verdict := asStated)]
alias sec_2_3_rho_eq_T := rho_eq_treat_of_forall_lossRate_eq_zero

/-- Assumption 2 (i.i.d. errors independent of `T`) is a probabilistic condition used only by
Theorems 1 to 3, which are not formalized. -/
paper_not_formalized "Assumption 2" (scope := definition)

/-! ### §3: the dependency graph and the theorems -/

/-- §3.1: `Λ` is symmetric. -/
@[paper_result "Section 3.1 dependency graph" (verdict := asStated)]
alias sec_3_1_symm := lam_symm
/-- §3.1: `Λ_ii = 1`. -/
@[paper_result "Section 3.1 dependency graph" (verdict := asStated)]
alias sec_3_1_self := mem_depSet_self
/-- §3.1: under complete randomization `Λ_ij = I(A_ij + max_k A_ik A_kj)` for `i ≠ j`. -/
@[paper_result "Section 3.1 dependency graph" (verdict := asStated)]
alias sec_3_1_cr := lam_id_iff
/-- §3.1: `ρ_i` is a function of the egos in `𝒦_i` only (so, under the product design,
independent of every `ρ_j` with `𝒦_i ∩ 𝒦_j = ∅`). -/
@[paper_result "Section 3.1 dependency graph" (verdict := asStated)]
alias sec_3_1_rho_local := rho_congr
/-- §3.1: `T_i` is a function of the egos in `𝒦_i` only. The independence claims of §3.1
(`(Y_i, T_i, ρ_i)` independent of the units outside `N_i`, and dependence iff `Λ_ij = 1`) are not
formalized; these locality facts are their deterministic core. -/
@[paper_result "Section 3.1 dependency graph" (verdict := asStated)]
alias sec_3_1_T_local := treat_congr

/-- Figure 1: the printed `N₁ = {2, …, 8, 10}` omits unit 1 itself, which belongs to `N₁` since
`Λ₁₁ = 1` (a notational slip). -/
@[paper_result "Figure 1 example" (verdict := corrected) (severity := nit)]
alias fig1_counterexample := Fig1.fig1_depSet_ne_printed
/-- Figure 1, corrected: `N₁ = {1, 2, …, 8, 10}`. -/
@[paper_result "Figure 1 example" (verdict := corrected) (severity := nit)]
alias fig1_depSet := Fig1.fig1_depSet
/-- Figure 1: the printed list is `N₁ \ {1}`. -/
@[paper_result "Figure 1 example" (verdict := corrected) (severity := nit)]
alias fig1_depSet_erase := Fig1.fig1_depSet_erase
/-- Figure 1: `𝒦₇ = {2, 4}`, as printed. -/
@[paper_result "Figure 1 example" (verdict := corrected) (severity := nit)]
alias fig1_Kset_seven := Fig1.fig1_Kset_seven
/-- Figure 1 is an ego-cluster partition with egos `1, 5, 8, 10`. -/
@[paper_result "Figure 1 example" (verdict := corrected) (severity := nit)]
alias fig1_isEgoPartition := Fig1.fig1_isEgoPartition

/-- Assumption 3 (`n⁻¹ ∑ |N_i| = o(n)`) is a condition on a sequence of designs, used only by
Theorems 1 and 4, which are not formalized. -/
paper_not_formalized "Assumption 3" (scope := definition)

/-- The text after Assumption 3: every `j ∈ N_i` is within graph distance 4 of `i`. -/
@[paper_result "Text after Assumption 3" (verdict := asStated)]
alias text_ass_3_dist := depSet_subset_ball_four
/-- The text after Assumption 3: `|N_i| ≤ |𝒩(i;4)|`. -/
@[paper_result "Text after Assumption 3" (verdict := asStated)]
alias text_ass_3_card := card_depSet_le

/-- Assumption 4 bounds `max{n⁻¹ ∑∑_{k≠e(i)} R_ik², n⁻¹ ∑ (r_i − r̄_n)²}` below along a sequence of
designs; the substitute is the finite-`n` quantity `b_n`, the sum of the two terms. -/
@[paper_result "Assumption 4" (verdict := notFormalized) (scope := definition)]
alias assumption_4_bN := bN

/-- The text after Assumption 4: `r_i² ≤ (|𝒦_i| − 1) ∑_{k ≠ e(i)} R_ik²`, the division-free
form of the printed Cauchy–Schwarz bound (which reads `0/0` when `|𝒦_i| = 1`). -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_cs := sq_lossRate_le_qOut_mul
/-- The text after Assumption 4: under complete randomization the first term is `1/D_i` per
unit. -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_cr_q := qOut_id
/-- The text after Assumption 4: under complete randomization the second term is `0` and
`b_n = n⁻¹ ∑ 1/D_i`. -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_cr := bN_id
/-- The text after Assumption 4: the upper bound by `n⁻¹ ∑ r_i² + n⁻¹ ∑ (r_i − r̄_n)²`. This is
the sum form the paper prints after Theorem 2; it implies the printed bound on the maximum. -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_upper := bN_le_mean_sq_add_var
/-- The text after Assumption 4: `0 ≤ r_i`. -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_r_nonneg := lossRate_nonneg
/-- The text after Assumption 4: `r_i ≤ 1`. -/
@[paper_result "Text after Assumption 4" (verdict := asStated) (severity := remark)]
alias text_ass_4_r_le_one := lossRate_le_one

/-- Theorem 1 (consistency of `τ̂` and `γ̂`): an asymptotic result for OLS with
dependency-graph dependence; its proof is in the supplement, which is not in the arXiv source. -/
paper_not_formalized "Theorem 1"

/-- Assumption 5 (moment conditions on `|N_i|` and `Λ³`) is a condition on a sequence of designs,
used only by Theorems 2, 3 and 5, which are not formalized. -/
paper_not_formalized "Assumption 5" (scope := definition)

/-- The text after Assumption 5: `∑ |N_i|^p ≤ n (max_i |N_i|)^p`. -/
@[paper_result "Text after Assumption 5" (verdict := asStated)]
alias text_ass_5_pow := sum_card_pow_le
/-- The text after Assumption 5: `∑_{i,j} (Λ³)_ij ≤ n (max_i |N_i|)³`. -/
@[paper_result "Text after Assumption 5" (verdict := asStated)]
alias text_ass_5_cube := sum_lamMat_cube_le

/-- Not Theorem 2 (the CLT is not formalized): the substitute is its variance algebra. The
limiting Gram matrix `M` of `(T, ρ)` has `(M⁻¹)_{ρρ} = 4/b_n`, so `σ²_{γ,n} = 4σ²_ε/b_n` as
printed. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := remark)]
alias thm_2_substitute_gamma := inv_momentMatrix_gamma
/-- Not Theorem 2: `(1,1) M⁻¹ (1,1)ᵀ = 4(r̄_n²/b_n + 1)`, so `σ²_{τ,n} = 4σ²_ε(r̄_n²/b_n + 1)` as
printed. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := remark)]
alias thm_2_substitute_tau := inv_momentMatrix_tau
/-- Not Theorem 2: `det M = b_n/16`, so Assumption 4 is what keeps `M` invertible. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := remark)]
alias thm_2_substitute_det := det_momentMatrix
/-- Not Theorem 2: Theorem 2 omits Assumption 3, but Assumption 5 implies it, since
`(n⁻¹ ∑ |N_i|)² ≤ n⁻¹ ∑ |N_i|²`. -/
@[paper_result "Theorem 2" (verdict := notFormalized) (severity := remark)]
alias thm_2_substitute_ass_3 := sq_avg_card_depSet_le

/-- The variance identities apply to Figure 1's ego-cluster partition, with `b_n > 0`. -/
@[paper_witness "Theorem 2"]
alias wit_thm_2 := fig1_variance

/-- The text after Theorem 2: `b_n ≤ r̄_n (2 − r̄_n) ≤ 2 r̄_n`. -/
@[paper_result "Text after Theorem 2" (verdict := asStated)]
alias text_thm_2 := bN_le_rbar_mul

/-- Remark 3.1 (the partition is chosen from `A` alone, so Theorems 1 and 2 apply without sample
splitting): it is a remark about conditioning on `(A, ℰ)`, which every formal statement here
already does; there is nothing further to prove. -/
paper_not_formalized "Remark 3.1" (scope := noClaim)

/-- Theorem 3 (consistency of `σ̂²_ε`): asymptotic, proof in the unavailable supplement. Like
Theorem 2 it omits Assumption 3, which Assumption 5 implies (`sq_avg_card_depSet_le`). -/
paper_not_formalized "Theorem 3" (severity := remark)

/-- Not Assumption 6 (a probabilistic condition on the errors). Its part (a) asks only pairwise
independence of far-apart errors, strictly weaker than the dependency-graph property the paper
uses it for (minor). The substitute shows that part (c1) adds nothing to Assumption 3 under the
uniform reading of (b), since
`𝒩(i;2) ⊆ N_i` and `∑ᵢ ∑_{j ∈ 𝒩(i;2)\{i}} |ν_ij| ≤ M ∑ᵢ |N_i|`. -/
@[paper_result "Assumption 6" (verdict := notFormalized) (severity := minor) (scope := definition)]
alias assumption_6_c1 := sum_abs_cov_le
/-- Not Assumption 6: units within graph distance 2 are dependent, `𝒩(i;2) ⊆ N_i`. -/
@[paper_result "Assumption 6" (verdict := notFormalized) (severity := minor) (scope := definition)]
alias assumption_6_ball := ball_two_subset_depSet

/-- Theorem 4 (consistency under correlated errors): asymptotic, proof in the unavailable
supplement. -/
paper_not_formalized "Theorem 4"

/-- Theorem 5 (asymptotic normality under correlated errors): asymptotic; its variances are given
only in the unavailable supplement. Like Theorem 2 it omits Assumption 3, which Assumption 5
implies (`sq_avg_card_depSet_le`). -/
paper_not_formalized "Theorem 5" (severity := remark)

/-- Algorithm 1 (ego selection) is a randomized greedy procedure with no claim to prove. -/
paper_not_formalized "Algorithm 1" (scope := definition)

/-- Algorithm 2 (alter reassignment) is a greedy procedure; its update formulas are formalized
under "Section 4.2 update formulas". -/
paper_not_formalized "Algorithm 2" (scope := definition)

/-! ### §4.2: alter reassignment -/

/-- §4.2: `R*_{hk₁} = R_{hk₁} − 1/D_h` for `h ∈ 𝒩_m`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_R_k1 := R_update_k1
/-- §4.2: `R*_{hk₂} = R_{hk₂} + 1/D_h` for `h ∈ 𝒩_m`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_R_k2 := R_update_k2
/-- §4.2: the other entries of `R` are unchanged. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_R_other := R_update_of_ne
/-- §4.2: `r*_h = r_h + 1/D_h` for `h ∈ E_{k₁} ∩ 𝒩_m`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_r_k1 := lossRate_update_k1
/-- §4.2: `r*_h = r_h − 1/D_h` for `h ∈ E_{k₂} ∩ 𝒩_m`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_r_k2 := lossRate_update_k2
/-- §4.2: `r*_m = r_m + (|𝒩_m ∩ E_{k₁}| − |𝒩_m ∩ E_{k₂}|)/D_m`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_r_m := lossRate_update_self
/-- §4.2: the display for `r̄*_n`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_rbar := rbar_update
/-- §4.2: the display for `b*_n`. -/
@[paper_result "Section 4.2 update formulas" (verdict := asStated)]
alias sec_4_2_bN := bN_update

end Paper
end LiuHuZhang
end ExperimentLib
