module

public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.MoorePenroseReal
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-!
# The Moore–Penrose inverse of a matrix projected onto coordinates

For a set `J` of coordinates with projection `P = Diag(1_J)`, and a matrix `H` whose block on `J`
is positive definite, `(P H P)⁺ = (P H P + 1 - P)⁻¹ - (1 - P)`. The right side is continuous in `H`,
which the Moore–Penrose inverse is not in general.

## Main definitions

* `Matrix.coordProj J`: the projection `Diag(1_J)`.
* `Matrix.projInv J H`: `(P H P + 1 - P)⁻¹ - (1 - P)`.

## Main results

* `Matrix.moorePenrose_coordProj`: `(P H P)⁺ = projInv J H` when `P H P + 1 - P` is invertible.
* `Matrix.isUnit_projected`: that holds when the quadratic form of `H` is positive on `J`.
* `Matrix.rank_eq_ncard`: a matrix supported on `J` and nonsingular there has rank `|J|`.
* `Matrix.continuousAt_projInv`: `projInv J` is continuous there.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.2 (`(𝓗_B)⁺ = Diag(0, (𝓗_<)⁻¹)`).
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- The [projection onto the coordinates in `J`](goal). -/
noncomputable def coordProj (J : Set n) : Matrix n n ℝ := diagonal fun i => if i ∈ J then 1 else 0

/-- [`(P H P + 1 - P)⁻¹ - (1 - P)`](goal), for `P` the projection onto `J`. -/
noncomputable def projInv (J : Set n) (H : Matrix n n ℝ) : Matrix n n ℝ :=
  (coordProj J * H * coordProj J + (1 - coordProj J))⁻¹ - (1 - coordProj J)

theorem coordProj_mul_self (J : Set n) : coordProj J * coordProj J = coordProj J := by
  classical
  rw [coordProj, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

omit [Fintype n] in
theorem coordProj_transpose (J : Set n) : (coordProj J)ᵀ = coordProj J := diagonal_transpose _

theorem coordProj_mulVec (J : Set n) (w : n → ℝ) (i : n) [Decidable (i ∈ J)] :
    (coordProj J *ᵥ w) i = if i ∈ J then w i else 0 := by
  rw [coordProj, mulVec_diagonal]
  split_ifs <;> simp

theorem coordProj_mulVec_of_support {J : Set n} {h : n → ℝ} (hh : ∀ i ∉ J, h i = 0) :
    coordProj J *ᵥ h = h := by
  classical
  funext i
  rw [coordProj_mulVec]
  split_ifs with hi
  · rfl
  · exact (hh i hi).symm

/-- [Projecting onto every coordinate changes nothing](goal), so `projInv` is the inverse. -/
theorem projInv_univ (H : Matrix n n ℝ) : projInv Set.univ H = H⁻¹ := by
  have h1 : coordProj (Set.univ : Set n) = 1 := by
    simp only [coordProj, Set.mem_univ, ↓reduceIte, diagonal_one]
  rw [projInv, h1, one_mul, mul_one, sub_self, add_zero, sub_zero]

theorem coordProj_add_compl_transpose (J : Set n) (H : Matrix n n ℝ) :
    (coordProj J * H * coordProj J + (1 - coordProj J))ᵀ =
      coordProj J * Hᵀ * coordProj J + (1 - coordProj J) := by
  simp only [transpose_add, transpose_mul, transpose_sub, transpose_one, coordProj_transpose,
    Matrix.mul_assoc]

/-- [`projInv` commutes with transposition](goal). -/
theorem projInv_transpose (J : Set n) (H : Matrix n n ℝ) :
    (projInv J H)ᵀ = projInv J Hᵀ := by
  rw [projInv, transpose_sub, transpose_nonsing_inv, coordProj_add_compl_transpose, transpose_sub,
    transpose_one, coordProj_transpose, projInv]

section Unit

variable {J : Set n} {H : Matrix n n ℝ}

/-- When `P H P + 1 - P` is invertible, `projInv J H` is supported on `J` and inverts `P H P`
there: [`P X = X`, `X P = X`, `P H P X = P`, and `X P H P = P`](goal). -/
theorem projInv_mul (h : IsUnit (coordProj J * H * coordProj J + (1 - coordProj J))) :
    coordProj J * projInv J H = projInv J H ∧ projInv J H * coordProj J = projInv J H ∧
      coordProj J * H * coordProj J * projInv J H = coordProj J ∧
      projInv J H * (coordProj J * H * coordProj J) = coordProj J := by
  set P := coordProj J
  set A := P * H * P with hA
  set Q := 1 - P with hQ
  set N := A + Q with hN
  have hP : P * P = P := coordProj_mul_self J
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hP, sub_self]
  have hQP : Q * P = 0 := by rw [hQ, sub_mul, one_mul, hP, sub_self]
  have hQQ : Q * Q = Q := by nth_rw 1 [hQ]; rw [sub_mul, one_mul, hPQ, sub_zero]
  have hAQ : A * Q = 0 := by rw [hA, mul_assoc, hPQ, mul_zero]
  have hQA : Q * A = 0 := by rw [hA, ← mul_assoc, ← mul_assoc, hQP, zero_mul, zero_mul]
  have hdet : IsUnit N.det := (isUnit_iff_isUnit_det N).mp h
  have h1 : N * N⁻¹ = 1 := mul_nonsing_inv N hdet
  have h2 : N⁻¹ * N = 1 := nonsing_inv_mul N hdet
  have hNQ : N⁻¹ * Q = Q := by
    have : N * Q = Q := by rw [hN, add_mul, hAQ, zero_add, hQQ]
    calc N⁻¹ * Q = N⁻¹ * (N * Q) := by rw [this]
      _ = Q := by rw [← mul_assoc, h2, one_mul]
  have hQN : Q * N⁻¹ = Q := by
    have : Q * N = Q := by rw [hN, mul_add, hQA, zero_add, hQQ]
    calc Q * N⁻¹ = Q * N * N⁻¹ := by rw [this]
      _ = Q := by rw [mul_assoc, h1, mul_one]
  have hPe : P = 1 - Q := by rw [hQ, sub_sub_cancel]
  have hAe : A = N - Q := by rw [hN, add_sub_cancel_right]
  have hX : projInv J H = N⁻¹ - Q := rfl
  rw [hX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPe, sub_mul, one_mul, mul_sub, hQN, hQQ, sub_self, sub_zero]
  · rw [hPe, mul_sub, mul_one, sub_mul, hNQ, hQQ, sub_self, sub_zero]
  · calc A * (N⁻¹ - Q) = A * N⁻¹ - A * Q := mul_sub _ _ _
      _ = (N - Q) * N⁻¹ := by rw [hAQ, sub_zero, ← hAe]
      _ = N * N⁻¹ - Q * N⁻¹ := sub_mul _ _ _
      _ = P := by rw [h1, hQN, ← hPe]
  · calc (N⁻¹ - Q) * A = N⁻¹ * A - Q * A := sub_mul _ _ _
      _ = N⁻¹ * (N - Q) := by rw [hQA, sub_zero, ← hAe]
      _ = N⁻¹ * N - N⁻¹ * Q := mul_sub _ _ _
      _ = P := by rw [h2, hNQ, ← hPe]

/-- **The Moore–Penrose inverse of a projected matrix.** If [`P H P + 1 - P` is
invertible](hyp:h), then [`(P H P)⁺ = (P H P + 1 - P)⁻¹ - (1 - P)`](goal). -/
theorem moorePenrose_coordProj (h : IsUnit (coordProj J * H * coordProj J + (1 - coordProj J))) :
    moorePenrose (coordProj J * H * coordProj J) = projInv J H := by
  obtain ⟨h1, h2, h3, h4⟩ := projInv_mul h
  refine IsMoorePenrose.moorePenrose_eq ⟨?_, ?_, ?_, ?_⟩
  · rw [h3, ← mul_assoc, ← mul_assoc, coordProj_mul_self]
  · rw [h4, h1]
  · rw [h3, coordProj_transpose]
  · rw [h4, coordProj_transpose]

/-- If [the quadratic form of `H` is positive on nonzero vectors supported on `J`](hyp:h), then
[`P H P + 1 - P` is invertible](goal). -/
theorem isUnit_projected (h : ∀ z : n → ℝ, z ≠ 0 → (∀ i ∉ J, z i = 0) → 0 < z ⬝ᵥ H *ᵥ z) :
    IsUnit (coordProj J * H * coordProj J + (1 - coordProj J)) := by
  classical
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨z, hz, hz0⟩ := exists_mulVec_eq_zero_iff.mpr h0
  set P := coordProj J
  have hP : P * P = P := coordProj_mul_self J
  have h1 : P *ᵥ (H *ᵥ (P *ᵥ z)) + (z - P *ᵥ z) = 0 := by
    rw [← hz0, add_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]
  have h2 : z - P *ᵥ z = 0 := by
    have k1 : P *ᵥ (P *ᵥ (H *ᵥ (P *ᵥ z)) + (z - P *ᵥ z)) = 0 := by rw [h1, mulVec_zero]
    have k2 : ∀ u, P *ᵥ (P *ᵥ u) = P *ᵥ u := fun u => by rw [mulVec_mulVec, hP]
    rw [mulVec_add, mulVec_sub, k2, k2, sub_self, add_zero] at k1
    rwa [k1, zero_add] at h1
  have h3 : P *ᵥ z = z := (sub_eq_zero.mp h2).symm
  rw [h2, add_zero, h3] at h1
  have h4 : ∀ i ∉ J, z i = 0 := fun i hi => by
    rw [← h3, coordProj_mulVec, ite_eq_right hi]
  refine (h z hz h4).ne' ?_
  have h5 : z ⬝ᵥ H *ᵥ z = (P *ᵥ z) ⬝ᵥ H *ᵥ z := by rw [h3]
  rw [h5, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, coordProj_transpose, h1,
    zero_dotProduct]

/-- [`projInv J` is continuous](goal) at matrices with [`P H P + 1 - P` invertible](hyp:h). -/
theorem continuousAt_projInv (h : IsUnit (coordProj J * H * coordProj J + (1 - coordProj J))) :
    ContinuousAt (projInv J) H := by
  have hdet := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp h)
  have h1 : Continuous fun G : Matrix n n ℝ => coordProj J * G * coordProj J + (1 - coordProj J) :=
    by fun_prop
  unfold projInv
  refine ContinuousAt.sub ?_ continuousAt_const
  simp only [inv_def, Ring.inverse_eq_inv']
  exact ((h1.matrix_det.continuousAt).inv₀ hdet).smul h1.matrix_adjugate.continuousAt

end Unit

/-- [The Moore–Penrose inverse of a matrix supported on `J` is supported on `J`](goal). -/
theorem coordProj_mul_moorePenrose (J : Set n) (H : Matrix n n ℝ) :
    coordProj J * moorePenrose (coordProj J * H * coordProj J) =
      moorePenrose (coordProj J * H * coordProj J) := by
  set A := coordProj J * H * coordProj J with hA
  by_cases he : ∃ G, IsMoorePenrose A G
  · obtain ⟨G, hG⟩ := he
    rw [hG.moorePenrose_eq]
    obtain ⟨-, h2, -, h4⟩ := hG
    have h5 : coordProj J * Aᵀ = Aᵀ := by
      rw [hA, transpose_mul, coordProj_transpose, ← mul_assoc, coordProj_mul_self]
    have h6 : G = Aᵀ * (Gᵀ * G) := by
      rw [← mul_assoc, ← transpose_mul, h4, h2]
    rw [h6, ← mul_assoc, h5]
  · rw [moorePenrose, dite_eq_right he, mul_zero]

/-- [A matrix `S` supported on `J`](hyp:hJ) with [`S + 1 - P` invertible](hyp:hU) has [rank equal to
the number of elements of `J`](goal). -/
theorem rank_eq_ncard {J : Set n} {S : Matrix n n ℝ} (hJ : coordProj J * S * coordProj J = S)
    (hU : IsUnit (S + (1 - coordProj J))) : S.rank = J.ncard := by
  classical
  have hP := coordProj_mul_self J
  have hdet := (isUnit_iff_isUnit_det _).mp hU
  have h1 : (1 - coordProj J) * (S + (1 - coordProj J)) = 1 - coordProj J := by
    have k : (1 - coordProj J) * S = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      nth_rw 2 [← hJ]
      rw [← mul_assoc, ← mul_assoc, hP, hJ]
    rw [mul_add, k, zero_add, mul_sub, mul_one, sub_mul, one_mul, hP, sub_self, sub_zero]
  have h2 : (1 - coordProj J) * (S + (1 - coordProj J))⁻¹ = 1 - coordProj J := by
    nth_rw 1 [← h1]
    rw [mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  have h3 : S * (S + (1 - coordProj J))⁻¹ = coordProj J := by
    have k : (S + (1 - coordProj J)) * (S + (1 - coordProj J))⁻¹ = 1 := mul_nonsing_inv _ hdet
    rw [add_mul, h2] at k
    rw [← add_sub_cancel_right (S * _) (1 - coordProj J), k, sub_sub_cancel]
  rw [← rank_mul_eq_left_of_isUnit_det _ S (isUnit_nonsing_inv_det _ hdet), h3, coordProj,
    rank_diagonal, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  by_cases hi : i ∈ J <;> simp [hi]

end Matrix
