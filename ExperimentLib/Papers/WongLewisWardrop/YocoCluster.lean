/-
Wong, Forsell, Lewis, Mao & Wardrop (arXiv:2102.11297v3), §5.3 and Appendix A: cluster-robust
covariances from compressed data.

Clusters are given by `cl : ι → C`; `clusterMat cl` is the paper's `W_C`, and
`meatNW M W e = Mᵀ diag(e) W Wᵀ diag(e) M` is the cluster-robust meat.

* `meatNW_eq_score`, `meatNW_apply`: the meat is `SᵀS` with cluster scores
  `S_c = ∑_{i∈c} eᵢ mᵢ`, i.e. `∑_c M_cᵀ e_c e_cᵀ M_c`.
* `meatNW_id` (§5.3): with one observation per cluster the cluster-robust meat is the EHW meat.
  (The homoskedastic estimate is not a special case; see the note.)
* `meatNW_within_compress` (§5.3.1): when every group lies inside one cluster, the meat is
  `M̃ᵀ diag(ẽ') W̃ W̃ᵀ diag(ẽ') M̃` with `ẽ' = ỹ' − ñ ⊙ M̃β`.
* `meatNW_between_group` (§5.3.2): for a group of clusters sharing one feature matrix `M_g`, the
  sum of their contributions is `M_gᵀ(∑y_cy_cᵀ − (∑y_c)ŷᵀ − ŷ(∑y_c)ᵀ + n_g ŷŷᵀ)M_g`.
* `sum_K1`, `sum_K2`, `meatNW_static` (§5.3.3): `MᵀM = ∑_c K¹_c`, `Mᵀy = ∑_c K²_c` and the meat
  is `∑_c (K²_c − K¹_cβ)(K²_c − K¹_cβ)ᵀ`; with static features `M₁`, the top blocks
  `K1_inl_inl`, `K1_inl_inr`, `K1_mulVec_inl`, `K2_inl`.
* Appendix A, balanced panels: `kron_gram` (`M₃ᵀM₃ = (M̃₁ᵀM̃₁) ⊗ (M̃₂ᵀM̃₂)`),
  `panel_gram_inl_inr` (the corrected `(1,2)` block `(M̃₁ᵀ1_C)(1_TᵀM̃₂)`), `panel_gram_inr_inr`,
  and `kron_score` (column `c` of `M₃ᵀ diag(y) W_C` is `m̃_{1,c} ⊗ M̃₂ᵀy_c`).
-/
module

public import ExperimentLib.Papers.WongLewisWardrop.YocoCompression
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

open scoped BigOperators Kronecker
open Finset Matrix

namespace ExperimentLib
namespace WongLewisWardrop

noncomputable section

set_option linter.unusedSectionVars false

variable {ι γ κ C : Type*} [Fintype ι] [Fintype γ] [Fintype κ] [Fintype C] [DecidableEq ι]
  [DecidableEq γ] [DecidableEq κ] [DecidableEq C]

/-! ### The cluster-robust meat -/

/-- The cluster matrix `W_C`: entry `(i, c)` is `1` if observation `i` is in cluster `c`. -/
def clusterMat (cl : ι → C) : Matrix ι C ℝ := Matrix.of fun i c => if cl i = c then 1 else 0

/-- The cluster-robust meat `Mᵀ diag(e) W Wᵀ diag(e) M`. -/
def meatNW (M : Matrix ι κ ℝ) (W : Matrix ι C ℝ) (e : ι → ℝ) : Matrix κ κ ℝ :=
  Mᵀ * diagonal e * W * Wᵀ * diagonal e * M

/-- Cluster scores `S = Wᵀ diag(e) M`. -/
def clusterScore (M : Matrix ι κ ℝ) (W : Matrix ι C ℝ) (e : ι → ℝ) : Matrix C κ ℝ :=
  Wᵀ * diagonal e * M

/-- The meat is `SᵀS`. -/
theorem meatNW_eq_score (M : Matrix ι κ ℝ) (W : Matrix ι C ℝ) (e : ι → ℝ) :
    meatNW M W e = (clusterScore M W e)ᵀ * clusterScore M W e := by
  unfold meatNW clusterScore
  rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Row `c` of the score is `∑_{i∈c} eᵢ mᵢ`. -/
theorem clusterScore_apply (M : Matrix ι κ ℝ) (cl : ι → C) (e : ι → ℝ) (c : C) (k : κ) :
    clusterScore M (clusterMat cl) e c k = ∑ i with cl i = c, e i * M i k := by
  unfold clusterScore
  rw [Matrix.mul_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_diagonal, transpose_apply, clusterMat, of_apply]
  split_ifs <;> ring

/-- **§5.3.** `Mᵀ diag(e) W Wᵀ diag(e) M = ∑_c M_cᵀ e_c e_cᵀ M_c`, entrywise. -/
theorem meatNW_apply (M : Matrix ι κ ℝ) (cl : ι → C) (e : ι → ℝ) (j k : κ) :
    meatNW M (clusterMat cl) e j k
      = ∑ c, (∑ i with cl i = c, e i * M i j) * (∑ i with cl i = c, e i * M i k) := by
  rw [meatNW_eq_score, Matrix.mul_apply]
  simp only [transpose_apply, clusterScore_apply]

/-- **§5.3.** With one observation per cluster (`n = C`), the cluster-robust meat is the EHW
meat `Mᵀ diag(e²) M`. -/
theorem meatNW_id (M : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    meatNW M (clusterMat (id : ι → ι)) (resid M y β) = meatEHW M y β := by
  have hW : clusterMat (id : ι → ι) = 1 := by
    ext i c
    simp [clusterMat, Matrix.one_apply]
  have hd : (fun i => resid M y β i * resid M y β i) = fun i => resid M y β i ^ 2 :=
    funext fun i => by ring
  unfold meatNW meatEHW
  rw [hW, transpose_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc Mᵀ,
    diagonal_mul_diagonal, hd]

/-! ### §5.3.1: within-cluster compression -/

/-- Within a group, `∑_{i∈g} eᵢ = ỹ'_g − ñ_g ŷ_g`. -/
theorem gsum_resid {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) (y : ι → ℝ) (β : κ → ℝ) (g : γ) :
    gsum grp (resid M y β) g = gsum grp y g - gcount grp g * (Mt *ᵥ β) g := by
  simp only [gsum, gcount, resid]
  rw [Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fitted_comp h, (Finset.mem_filter.1 hi).2, one_mul]

/-- **§5.3.1.** If each group lies in one cluster (`cl i = clg (grp i)`), the cluster scores,
and so the meat, are computed from the compressed records with `ẽ' = ỹ' − ñ ⊙ M̃β`. -/
theorem clusterScore_within_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) {cl : ι → C} {clg : γ → C} (hcl : ∀ i, cl i = clg (grp i))
    (y : ι → ℝ) (β : κ → ℝ) :
    clusterScore M (clusterMat cl) (resid M y β)
      = clusterScore Mt (clusterMat clg)
          (fun g => gsum grp y g - gcount grp g * (Mt *ᵥ β) g) := by
  ext c k
  rw [clusterScore_apply, clusterScore_apply, Finset.sum_filter, Finset.sum_filter]
  calc ∑ i, (if cl i = c then resid M y β i * M i k else 0)
      = ∑ i, resid M y β i * (if clg (grp i) = c then Mt (grp i) k else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcl i, h i]; split_ifs <;> ring
    _ = ∑ g, gsum grp (resid M y β) g * (if clg g = c then Mt g k else 0) :=
        sum_mul_comp grp _ (fun g => if clg g = c then Mt g k else 0)
    _ = _ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [gsum_resid h]; split_ifs <;> ring

/-- **§5.3.1.** The meat from within-cluster compressed records. -/
theorem meatNW_within_compress {M : Matrix ι κ ℝ} {grp : ι → γ} {Mt : Matrix γ κ ℝ}
    (h : IsCompression M grp Mt) {cl : ι → C} {clg : γ → C} (hcl : ∀ i, cl i = clg (grp i))
    (y : ι → ℝ) (β : κ → ℝ) :
    meatNW M (clusterMat cl) (resid M y β)
      = meatNW Mt (clusterMat clg) (fun g => gsum grp y g - gcount grp g * (Mt *ᵥ β) g) := by
  rw [meatNW_eq_score, meatNW_eq_score, clusterScore_within_compress h hcl]

/-! ### §5.3.2: between-cluster compression -/

/-- **§5.3.2.** For clusters `S` sharing the feature matrix `M_g`,
`∑_{c∈S} M_gᵀ(y_c − M_gβ)(y_c − M_gβ)ᵀM_g
  = M_gᵀ(∑y_cy_cᵀ − (∑y_c)(M_gβ)ᵀ − (M_gβ)(∑y_c)ᵀ + |S|(M_gβ)(M_gβ)ᵀ)M_g`. -/
theorem meatNW_between_group {τ : Type*} [Fintype τ] (Mg : Matrix τ κ ℝ) (S : Finset C)
    (ys : C → τ → ℝ) (β : κ → ℝ) :
    ∑ c ∈ S, Mgᵀ * vecMulVec (fun t => ys c t - (Mg *ᵥ β) t)
        (fun t => ys c t - (Mg *ᵥ β) t) * Mg
      = Mgᵀ * (∑ c ∈ S, vecMulVec (ys c) (ys c) - vecMulVec (∑ c ∈ S, ys c) (Mg *ᵥ β)
          - vecMulVec (Mg *ᵥ β) (∑ c ∈ S, ys c)
          + (S.card : ℝ) • vecMulVec (Mg *ᵥ β) (Mg *ᵥ β)) * Mg := by
  have hV : ∑ c ∈ S, vecMulVec (fun t => ys c t - (Mg *ᵥ β) t) (fun t => ys c t - (Mg *ᵥ β) t)
      = ∑ c ∈ S, vecMulVec (ys c) (ys c) - vecMulVec (∑ c ∈ S, ys c) (Mg *ᵥ β)
          - vecMulVec (Mg *ᵥ β) (∑ c ∈ S, ys c)
          + (S.card : ℝ) • vecMulVec (Mg *ᵥ β) (Mg *ᵥ β) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      vecMulVec_apply, Finset.sum_apply, smul_eq_mul]
    have hc : ∀ c, (ys c a - (Mg *ᵥ β) a) * (ys c b - (Mg *ᵥ β) b)
        = ys c a * ys c b - ys c a * (Mg *ᵥ β) b - (Mg *ᵥ β) a * ys c b
          + (Mg *ᵥ β) a * (Mg *ᵥ β) b := fun c => by ring
    simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hV]

/-! ### §5.3.3: within-cluster compression on static features -/

/-- `K¹_c = M_cᵀM_c`. -/
def K1 (M : Matrix ι κ ℝ) (cl : ι → C) (c : C) : Matrix κ κ ℝ :=
  ∑ i with cl i = c, vecMulVec (M i) (M i)

/-- `K²_c = M_cᵀy_c`. -/
def K2 (M : Matrix ι κ ℝ) (y : ι → ℝ) (cl : ι → C) (c : C) : κ → ℝ :=
  ∑ i with cl i = c, y i • M i

/-- **§5.3.3.** `MᵀM = ∑_c K¹_c`. -/
theorem sum_K1 (M : Matrix ι κ ℝ) (cl : ι → C) : ∑ c, K1 M cl c = Mᵀ * M := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [K1, Matrix.sum_apply, vecMulVec_apply, transpose_apply]
  exact Finset.sum_fiberwise Finset.univ cl (fun i => M i j * M i k)

/-- **§5.3.3.** `Mᵀy = ∑_c K²_c`. -/
theorem sum_K2 (M : Matrix ι κ ℝ) (y : ι → ℝ) (cl : ι → C) : ∑ c, K2 M y cl c = Mᵀ *ᵥ y := by
  funext k
  simp only [K2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply]
  rw [Finset.sum_fiberwise Finset.univ cl (fun i => y i * M i k)]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `K²_c − K¹_cβ = M_cᵀe_c = ∑_{i∈c} eᵢ mᵢ`. -/
theorem K2_sub_K1 (M : Matrix ι κ ℝ) (y : ι → ℝ) (cl : ι → C) (β : κ → ℝ) (c : C) (k : κ) :
    (K2 M y cl c - K1 M cl c *ᵥ β) k = ∑ i with cl i = c, resid M y β i * M i k := by
  simp only [K1, K2, resid, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec,
    dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **§5.3.3.** `Ξ̂_NW = ∑_c (K²_c − K¹_cβ)(K²_c − K¹_cβ)ᵀ`. -/
theorem meatNW_static (M : Matrix ι κ ℝ) (y : ι → ℝ) (cl : ι → C) (β : κ → ℝ) :
    ∑ c, vecMulVec (K2 M y cl c - K1 M cl c *ᵥ β) (K2 M y cl c - K1 M cl c *ᵥ β)
      = meatNW M (clusterMat cl) (resid M y β) := by
  ext j k
  rw [meatNW_apply]
  simp only [Matrix.sum_apply, vecMulVec_apply, K2_sub_K1]

section Static

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- Static features: `M i (inl j) = m₁(cl i) j`, so `M_{1,c} = 1_{n_c} m_{1,c}ᵀ`. -/
def IsStatic (M : Matrix ι (κ₁ ⊕ κ₂) ℝ) (cl : ι → C) (m1 : Matrix C κ₁ ℝ) : Prop :=
  ∀ i j, M i (Sum.inl j) = m1 (cl i) j

/-- **§5.3.3.** The `(1,1)` block of `K¹_c` is `n_c m_{1,c} m_{1,c}ᵀ`. -/
theorem K1_inl_inl {M : Matrix ι (κ₁ ⊕ κ₂) ℝ} {cl : ι → C} {m1 : Matrix C κ₁ ℝ}
    (hs : IsStatic M cl m1) (c : C) (j j' : κ₁) :
    K1 M cl c (Sum.inl j) (Sum.inl j') = gcount cl c * m1 c j * m1 c j' := by
  simp only [K1, Matrix.sum_apply, vecMulVec_apply, gcount, gsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hs, hs, (Finset.mem_filter.1 hi).2, one_mul]

/-- **§5.3.3.** The `(1,2)` block of `K¹_c` is `m_{1,c} 1ᵀ M_{2,c}`. -/
theorem K1_inl_inr {M : Matrix ι (κ₁ ⊕ κ₂) ℝ} {cl : ι → C} {m1 : Matrix C κ₁ ℝ}
    (hs : IsStatic M cl m1) (c : C) (j : κ₁) (k : κ₂) :
    K1 M cl c (Sum.inl j) (Sum.inr k) = m1 c j * ∑ i with cl i = c, M i (Sum.inr k) := by
  simp only [K1, Matrix.sum_apply, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hs, (Finset.mem_filter.1 hi).2]

/-- Fitted values split into the static and dynamic parts. -/
theorem fitted_static {M : Matrix ι (κ₁ ⊕ κ₂) ℝ} {cl : ι → C} {m1 : Matrix C κ₁ ℝ}
    (hs : IsStatic M cl m1) (β : κ₁ ⊕ κ₂ → ℝ) (i : ι) :
    (M *ᵥ β) i = ∑ j, m1 (cl i) j * β (Sum.inl j) + ∑ k, M i (Sum.inr k) * β (Sum.inr k) := by
  have hs' : ∀ j, M i (Sum.inl j) = m1 (cl i) j := hs i
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, hs']

/-- **§5.3.3.** The top block of `K¹_cβ` is
`m_{1,c}(n_c m_{1,c}ᵀβ₁ + 1ᵀM_{2,c}β₂)`, the paper's
`M̃₁ᵀ diag(M̃₁β₁ ⊙ ñ) + M̃₁ᵀ diag(W_CᵀM₂β₂)`, column `c`. -/
theorem K1_mulVec_inl {M : Matrix ι (κ₁ ⊕ κ₂) ℝ} {cl : ι → C} {m1 : Matrix C κ₁ ℝ}
    (hs : IsStatic M cl m1) (β : κ₁ ⊕ κ₂ → ℝ) (c : C) (j : κ₁) :
    (K1 M cl c *ᵥ β) (Sum.inl j) = m1 c j * (gcount cl c * ∑ j', m1 c j' * β (Sum.inl j')
      + ∑ i with cl i = c, ∑ k, M i (Sum.inr k) * β (Sum.inr k)) := by
  have h1 : (K1 M cl c *ᵥ β) (Sum.inl j) = m1 c j * ∑ i with cl i = c, (M *ᵥ β) i := by
    simp only [K1, mulVec, dotProduct, Matrix.sum_apply, vecMulVec_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun x _ => ?_
    rw [hs, (Finset.mem_filter.1 hi).2]; ring
  rw [h1]
  congr 1
  simp only [gcount, gsum]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [fitted_static hs, (Finset.mem_filter.1 hi).2, one_mul]

/-- **§5.3.3.** The top block of `K²_c` is `m_{1,c} ỹ'_c`. -/
theorem K2_inl {M : Matrix ι (κ₁ ⊕ κ₂) ℝ} {cl : ι → C} {m1 : Matrix C κ₁ ℝ}
    (hs : IsStatic M cl m1) (y : ι → ℝ) (c : C) (j : κ₁) :
    K2 M y cl c (Sum.inl j) = m1 c j * gsum cl y c := by
  simp only [K2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hs, (Finset.mem_filter.1 hi).2]; ring

end Static

/-! ### Appendix A: balanced panels -/

section Panel

variable {τ κ₁ κ₂ : Type*} [Fintype τ] [Fintype κ₁] [Fintype κ₂] [DecidableEq τ]
  [DecidableEq κ₁] [DecidableEq κ₂]

/-- **Appendix A, item 1.** For the interaction features `M₃ = M̃₁ ⊗ M̃₂`,
`M₃ᵀM₃ = (M̃₁ᵀM̃₁) ⊗ (M̃₂ᵀM̃₂)`. -/
theorem kron_gram (A : Matrix C κ₁ ℝ) (B : Matrix τ κ₂ ℝ) :
    (A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = (Aᵀ * A) ⊗ₖ (Bᵀ * B) := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul]

/-- The balanced-panel feature matrix `[M₁ M₂]`: row `(c, t)` is `(m̃_{1,c}, m̃_{2,t})`. -/
def panelMat (A : Matrix C κ₁ ℝ) (B : Matrix τ κ₂ ℝ) : Matrix (C × τ) (κ₁ ⊕ κ₂) ℝ :=
  Matrix.of fun ct => Sum.elim (A ct.1) (B ct.2)

/-- **§5.3.3, balanced panel, corrected.** The `(1,2)` block of `∑_c K¹_c = MᵀM` is the outer
product `(M̃₁ᵀ1_C)(1_TᵀM̃₂)`; the printed `(1_CᵀM̃₁)(M̃₂ᵀ1_C)` does not type-check. -/
theorem panel_gram_inl_inr (A : Matrix C κ₁ ℝ) (B : Matrix τ κ₂ ℝ) (j : κ₁) (k : κ₂) :
    ((panelMat A B)ᵀ * panelMat A B) (Sum.inl j) (Sum.inr k)
      = (∑ c, A c j) * (∑ t, B t k) := by
  rw [Matrix.mul_apply, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

/-- **§5.3.3, balanced panel.** The `(2,2)` block of `MᵀM` is `C · M̃₂ᵀM̃₂`. -/
theorem panel_gram_inr_inr (A : Matrix C κ₁ ℝ) (B : Matrix τ κ₂ ℝ) (k k' : κ₂) :
    ((panelMat A B)ᵀ * panelMat A B) (Sum.inr k) (Sum.inr k')
      = (Fintype.card C : ℝ) * (Bᵀ * B) k k' := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product]
  simp [panelMat]

/-- **Appendix A, last item.** Column `c` of `M₃ᵀ diag(y) W_C` is `m̃_{1,c} ⊗ M̃₂ᵀy_c`. -/
theorem kron_score (A : Matrix C κ₁ ℝ) (B : Matrix τ κ₂ ℝ) (y : C × τ → ℝ) (j : κ₁ × κ₂)
    (c : C) :
    ((A ⊗ₖ B)ᵀ * diagonal y * clusterMat (Prod.fst : C × τ → C)) j c
      = A c j.1 * (Bᵀ *ᵥ fun t => y (c, t)) j.2 := by
  rw [Matrix.mul_apply, ← Finset.univ_product_univ, Finset.sum_product]
  simp only [mul_diagonal, transpose_apply, kroneckerMap_apply, clusterMat, of_apply, mulVec,
    dotProduct, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single c]
  · simp only [ite_true]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  · intro c' _ hc'
    simp [hc']
  · simp

end Panel

end

end WongLewisWardrop
end ExperimentLib
