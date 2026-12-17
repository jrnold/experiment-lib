module

public import ExperimentLib.Papers.YuZhaoLiu.LinearAdjust

/-!
# CI-length-optimal linear adjustment (Section 4.2)

Yu, Zhao, and Liu (2026), Section 4.2. The expected dense-network variance estimator of the
direct effect, `E{V̂_dense,dir^LR(β)}`, has the unique minimizer
`β_dir^{ora-CI} = (XᵀX)⁻¹ ∑ᵢ E[{(r₀/r₁) Zᵢ + (r₁/r₀)(1 − Zᵢ)} Xᵢ Yᵢ]`, and the quadratic
`Q_n(β) = n⁻² (r₁r₀)⁻¹ E{Ỹ(β)}ᵀ AAᵀ E{Ỹ(β)}` has the unique minimizer
`β_ind^{ora-CI} = (XᵀAAᵀX)⁻¹ ∑ᵢ ∑ⱼ nᵢⱼ Xⱼ E(Yᵢ)`, `nᵢⱼ = ∑ₖ Aᵢₖ Aⱼₖ`.

## Main definitions

* `vDenDirLR`: `V̂_dense,dir^LR(β)`. `bCIDir`, `bCIInd`: the vectors of the displays. `qInd`:
  `Q_n(β)`.

## Main results

* `ci_optimal_dir`, `ci_optimal_ind`: the minimizers are the displayed coefficients, unique.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U] (g : InNbhd U) {d : ℕ}

/-- [`(k A)⁻¹ = k⁻¹ A⁻¹`](goal) for [`k ≠ 0`](hyp:hk) and [`A` invertible](hyp:hA). -/
theorem inv_smul_real (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) {k : ℝ} (hk : k ≠ 0) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ :=
  inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hk, one_smul, nonsing_inv_mul A hA])

section Bernoulli

variable (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)

/-- The [dense-network variance estimator of `τ̂_dir^LR(β)`](goal), eq. (5) with `Yᵢ` replaced
by `Yᵢ − Xᵢᵀβ`: `n⁻² ∑ᵢ (Yᵢ − Xᵢᵀβ)² {Zᵢ/r₁² + (1 − Zᵢ)/r₀²}`. -/
noncomputable def vDenDirLR (y : U → (U → Bool) → ℝ) (X : Matrix U (Fin d) ℝ) (β : Fin d → ℝ)
    (z : U → Bool) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ ^ 2 * ∑ i, (y i z - X i ⬝ᵥ β) ^ 2
    * ((if z i then 1 else 0) / r ^ 2 + (if z i then 0 else 1) / (1 - r) ^ 2)

/-- The [vector `∑ᵢ E[{(r₀/r₁) Zᵢ + (r₁/r₀)(1 − Zᵢ)} Yᵢ] Xᵢ`](goal) of Section 4.2. -/
noncomputable def bCIDir (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) : Fin d → ℝ :=
  ∑ i, D.E (fun z => ((1 - r) / r * (if z i then 1 else 0)
    + r / (1 - r) * (if z i then 0 else 1)) * y i z) • X i

/-- **Section 4.2, direct effect.** Under [Bernoulli(`r`)](hyp:r) and [`XᵀX`
nonsingular](hyp:hX), [`β_dir^{ora-CI} = (XᵀX)⁻¹ ∑ᵢ E[{(r₀/r₁) Zᵢ + (r₁/r₀)(1 − Zᵢ)} Xᵢ Yᵢ]`
minimizes `E{V̂_dense,dir^LR(β)}`, uniquely](goal). -/
theorem ci_optimal_dir [Nonempty U] (y : U → (U → Bool) → ℝ) (X : Matrix U (Fin d) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) :
    (∀ β, (bernUniform U r hr0.le hr1.le).E
          (vDenDirLR r y X ((Xᵀ * X)⁻¹ *ᵥ bCIDir r (bernUniform U r hr0.le hr1.le) y X))
        ≤ (bernUniform U r hr0.le hr1.le).E (vDenDirLR r y X β))
    ∧ (∀ β, (bernUniform U r hr0.le hr1.le).E (vDenDirLR r y X β)
        = (bernUniform U r hr0.le hr1.le).E
          (vDenDirLR r y X ((Xᵀ * X)⁻¹ *ᵥ bCIDir r (bernUniform U r hr0.le hr1.le) y X))
        → β = (Xᵀ * X)⁻¹ *ᵥ bCIDir r (bernUniform U r hr0.le hr1.le) y X) := by
  set D := bernUniform U r hr0.le hr1.le
  have h1r : (1 - r) ≠ 0 := by linarith
  have hk : 0 < (r * (1 - r))⁻¹ := inv_pos.mpr (mul_pos hr0 (by linarith))
  set w : U → (U → Bool) → ℝ := fun i z =>
    (if z i then 1 else 0) / r ^ 2 + (if z i then 0 else 1) / (1 - r) ^ 2
  have hEw : ∀ i, D.E (w i) = (r * (1 - r))⁻¹ := fun i => by
    refine (bernUniform_E_eval r hr0.le hr1.le i
      (fun b : Bool => (if b then 1 else 0) / r ^ 2 + (if b then 0 else 1) / (1 - r) ^ 2)).trans ?_
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  set b' : Fin d → ℝ := ∑ i, D.E (fun z => w i z * y i z) • X i
  have hc : (0 : ℝ) < (Fintype.card U : ℝ)⁻¹ ^ 2 := by
    have : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    positivity
  have hf : ∀ β, D.E (vDenDirLR r y X β)
      = (Fintype.card U : ℝ)⁻¹ ^ 2 * ∑ i, D.E (fun z => w i z * y i z ^ 2)
        - 2 * (Fintype.card U : ℝ)⁻¹ ^ 2 * (b' ⬝ᵥ β)
        + (Fintype.card U : ℝ)⁻¹ ^ 2 * (β ⬝ᵥ (((r * (1 - r))⁻¹ • (Xᵀ * X)) *ᵥ β)) := by
    intro β
    have hpt : ∀ z, vDenDirLR r y X β z = (Fintype.card U : ℝ)⁻¹ ^ 2 * ∑ i,
        (w i z * y i z ^ 2 - 2 * (X i ⬝ᵥ β) * (w i z * y i z) + (X i ⬝ᵥ β) ^ 2 * w i z) :=
      fun z => by
        simp only [vDenDirLR, w]
        congr 1
        exact sum_congr rfl fun i _ => by ring
    have h1 : b' ⬝ᵥ β = ∑ i, D.E (fun z => w i z * y i z) * (X i ⬝ᵥ β) := by
      simp only [b', sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have h2 : β ⬝ᵥ (((r * (1 - r))⁻¹ • (Xᵀ * X)) *ᵥ β)
        = (r * (1 - r))⁻¹ * ∑ i, (X i ⬝ᵥ β) ^ 2 := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_gram]
      simp only [dotProduct, mulVec, sq]
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_const_mul, FiniteDesign.E_sum, h1, h2]
    have h3 : ∀ i, D.E (fun z => w i z * y i z ^ 2 - 2 * (X i ⬝ᵥ β) * (w i z * y i z)
        + (X i ⬝ᵥ β) ^ 2 * w i z)
        = D.E (fun z => w i z * y i z ^ 2) - 2 * (X i ⬝ᵥ β) * D.E (fun z => w i z * y i z)
          + (X i ⬝ᵥ β) ^ 2 * (r * (1 - r))⁻¹ := fun i => by
      rw [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
        FiniteDesign.E_const_mul, hEw]
    simp only [h3, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub, mul_sum]
    congr 1
    · congr 1
      exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  have hMdet : IsUnit ((r * (1 - r))⁻¹ • (Xᵀ * X)).det := by
    rw [det_smul]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk.ne') hX)
  have hβ : ((r * (1 - r))⁻¹ • (Xᵀ * X))⁻¹ *ᵥ b' = (Xᵀ * X)⁻¹ *ᵥ bCIDir r D y X := by
    rw [inv_smul_real _ (isUnit_iff_ne_zero.mpr hX) hk.ne', smul_mulVec, ← mulVec_smul]
    congr 1
    simp only [b', bCIDir, smul_sum, smul_smul, inv_inv]
    refine sum_congr rfl fun i _ => ?_
    rw [← FiniteDesign.E_const_mul]
    congr 2
    funext z
    simp only [w]
    split_ifs <;> field_simp <;> ring
  have key := quad_min (fun β => D.E (vDenDirLR r y X β)) ((r * (1 - r))⁻¹ • (Xᵀ * X)) b'
    _ _ hc (by rw [transpose_smul, transpose_mul, transpose_transpose]) hMdet
    (fun v hv => gram_pos X hX hk hv) hf
  rw [hβ] at key
  exact ⟨key.1, key.2.1⟩

/-- The [quadratic `Q_n(β) = n⁻² (r₁r₀)⁻¹ E{Ỹ(β)}ᵀ AAᵀ E{Ỹ(β)}`](goal),
`Ỹᵢ(β) = Yᵢ − Xᵢᵀβ`. -/
noncomputable def qInd (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) (β : Fin d → ℝ) : ℝ :=
  (Fintype.card U : ℝ)⁻¹ ^ 2 * (r * (1 - r))⁻¹ *
    ((fun i => D.E (y i) - X i ⬝ᵥ β) ⬝ᵥ ((adjMat g * (adjMat g)ᵀ) *ᵥ fun i => D.E (y i) - X i ⬝ᵥ β))

/-- The [vector `∑ᵢ ∑ⱼ nᵢⱼ Xⱼ E(Yᵢ)`](goal), `nᵢⱼ = ∑ₖ Aᵢₖ Aⱼₖ`. -/
noncomputable def bCIInd (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) : Fin d → ℝ :=
  ∑ i, ∑ j, ((∑ k, adj g i k * adj g j k) * D.E (y i)) • X j

include hr0 hr1 in
/-- **Section 4.2, indirect effect.** If [`XᵀAAᵀX` is nonsingular](hyp:hX), [the unique
minimizer of `Q_n(β)` is `β_ind^{ora-CI} = (XᵀAAᵀX)⁻¹ ∑ᵢ ∑ⱼ nᵢⱼ Xⱼ E(Yᵢ)`](goal), for
[`0 < r < 1`](hyp:hr0,hr1) and [any assignment law](hyp:D). -/
theorem ci_optimal_ind [Nonempty U] (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (X : Matrix U (Fin d) ℝ) (hX : (Xᵀ * adjMat g * (adjMat g)ᵀ * X).det ≠ 0) :
    (∀ β, qInd g r D y X ((Xᵀ * adjMat g * (adjMat g)ᵀ * X)⁻¹ *ᵥ bCIInd g D y X)
        ≤ qInd g r D y X β)
    ∧ (∀ β, qInd g r D y X β
        = qInd g r D y X ((Xᵀ * adjMat g * (adjMat g)ᵀ * X)⁻¹ *ᵥ bCIInd g D y X)
        → β = (Xᵀ * adjMat g * (adjMat g)ᵀ * X)⁻¹ *ᵥ bCIInd g D y X) := by
  set A := adjMat g
  set G := A * Aᵀ
  set μ : U → ℝ := fun i => D.E (y i)
  have hk : 0 < (r * (1 - r))⁻¹ := inv_pos.mpr (mul_pos hr0 (by linarith))
  have hc : (0 : ℝ) < (Fintype.card U : ℝ)⁻¹ ^ 2 * (r * (1 - r))⁻¹ := by
    have : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
    positivity
  have hG : Gᵀ = G := by simp [G, transpose_mul]
  have hgram : Xᵀ * A * Aᵀ * X = (Aᵀ * X)ᵀ * (Aᵀ * X) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hb : bCIInd g D y X = Xᵀ *ᵥ (G *ᵥ μ) := by
    ext l
    rw [bCIInd, Finset.sum_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      transpose_apply, G, A, Matrix.mul_apply, adjMat, Matrix.of_apply, μ]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ∑ k, adj g j k * adj g i k = ∑ k, adj g i k * adj g j k :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]; ring
  have hf : ∀ β, qInd g r D y X β
      = (Fintype.card U : ℝ)⁻¹ ^ 2 * (r * (1 - r))⁻¹ * (μ ⬝ᵥ (G *ᵥ μ))
        - 2 * ((Fintype.card U : ℝ)⁻¹ ^ 2 * (r * (1 - r))⁻¹) * (bCIInd g D y X ⬝ᵥ β)
        + (Fintype.card U : ℝ)⁻¹ ^ 2 * (r * (1 - r))⁻¹
          * (β ⬝ᵥ ((Xᵀ * A * Aᵀ * X) *ᵥ β)) := by
    intro β
    have hv : (fun i => D.E (y i) - X i ⬝ᵥ β) = μ - X *ᵥ β := rfl
    have hsym : (X *ᵥ β) ⬝ᵥ (G *ᵥ μ) = μ ⬝ᵥ (G *ᵥ (X *ᵥ β)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]
    have hq : β ⬝ᵥ ((Xᵀ * A * Aᵀ * X) *ᵥ β) = (X *ᵥ β) ⬝ᵥ (G *ᵥ (X *ᵥ β)) := by
      rw [show Xᵀ * A * Aᵀ * X = Xᵀ * G * X by simp only [G, Matrix.mul_assoc],
        ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hbv : bCIInd g D y X ⬝ᵥ β = (X *ᵥ β) ⬝ᵥ (G *ᵥ μ) := by
      rw [hb, dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
    rw [qInd, hv, hq, hbv, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]
    ring
  have hMdet : IsUnit (Xᵀ * A * Aᵀ * X).det := isUnit_iff_ne_zero.mpr hX
  have key := quad_min (fun β => qInd g r D y X β) (Xᵀ * A * Aᵀ * X) (bCIInd g D y X) _ _ hc
    (by rw [hgram, transpose_mul, transpose_transpose]) hMdet
    (fun v hv => by
      have := gram_pos (Aᵀ * X) (hgram ▸ hX) one_pos hv
      rwa [one_smul, ← hgram] at this) hf
  exact ⟨key.1, key.2.1⟩

end Bernoulli

end ExperimentLib.YuZhaoLiu
