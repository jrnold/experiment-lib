module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# The Moore–Penrose inverse of a real matrix

`G` is a Moore–Penrose inverse of a real square-or-rectangular matrix `A` when the four Penrose
equations hold: `A G A = A`, `G A G = G`, and `A G`, `G A` are symmetric. It is unique
(`Matrix.IsMoorePenrose.unique`), so `Matrix.moorePenrose A`, defined by choice, is the
Moore–Penrose inverse whenever one exists (for real matrices one always does, by the singular
value decomposition; that existence is not needed here). A diagonal matrix inverts its nonzero
entries (`Matrix.moorePenrose_diagonal`).

PaperLib's `Matrix.pinv` (`PaperLib/LinearAlgebra/Matrix/GeneralizedInverse.lean`) proves
existence over star-ordered fields but does not build against this repository's Mathlib pin;
TauCeti's `LinearMap.moorePenroseInverse` builds but is stated for linear maps between inner
product spaces. The names here avoid PaperLib's.

## Main definitions

* `Matrix.IsMoorePenrose`, `Matrix.moorePenrose`.

## Main results

* `Matrix.IsMoorePenrose.unique`, `Matrix.IsMoorePenrose.moorePenrose_eq`,
  `Matrix.moorePenrose_diagonal`.

## References

* R. Penrose, "A generalized inverse for matrices", Proc. Cambridge Philos. Soc. 51 (1955).
-/

@[expose] public section

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- [`G` is a Moore–Penrose inverse of `A`](goal): the four Penrose equations `A G A = A`,
`G A G = G`, `(A G)ᵀ = A G` and `(G A)ᵀ = G A`. -/
def IsMoorePenrose (A : Matrix m n ℝ) (G : Matrix n m ℝ) : Prop :=
  A * G * A = A ∧ G * A * G = G ∧ (A * G)ᵀ = A * G ∧ (G * A)ᵀ = G * A

/-- **Uniqueness of the Moore–Penrose inverse.** [Two Moore–Penrose inverses of `A` are
equal](goal) ([`G`](hyp:hG) and [`K`](hyp:hK)). -/
theorem IsMoorePenrose.unique {A : Matrix m n ℝ} {G K : Matrix n m ℝ} (hG : IsMoorePenrose A G)
    (hK : IsMoorePenrose A K) : G = K := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hAG : A * G = A * K := by
    calc A * G = (A * G)ᵀ := g3.symm
      _ = Gᵀ * Aᵀ := transpose_mul _ _
      _ = Gᵀ * (A * K * A)ᵀ := by rw [k1]
      _ = (Gᵀ * Aᵀ) * (Kᵀ * Aᵀ) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (A * G) * (A * K) := by rw [← transpose_mul, ← transpose_mul, g3, k3]
      _ = A * K := by rw [← Matrix.mul_assoc, g1]
  have hGA : G * A = K * A := by
    calc G * A = (G * A)ᵀ := g4.symm
      _ = Aᵀ * Gᵀ := transpose_mul _ _
      _ = (A * K * A)ᵀ * Gᵀ := by rw [k1]
      _ = (Aᵀ * Kᵀ) * (Aᵀ * Gᵀ) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (K * A) * (G * A) := by rw [← transpose_mul, ← transpose_mul, g4, k4]
      _ = K * A := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, g1]
  calc G = G * A * G := g2.symm
    _ = G * (A * K) := by rw [Matrix.mul_assoc, hAG]
    _ = K * A * K := by rw [← Matrix.mul_assoc, hGA]
    _ = K := k2

open Classical in
/-- [The Moore–Penrose inverse `A⁺`](goal) of [a real matrix `A`](hyp:A): the unique matrix
satisfying the four Penrose equations, chosen when it exists (`0` otherwise). -/
noncomputable def moorePenrose (A : Matrix m n ℝ) : Matrix n m ℝ :=
  if h : ∃ G, IsMoorePenrose A G then h.choose else 0

/-- [Any Moore–Penrose inverse of `A` is `A⁺`](goal) ([`G`](hyp:hG)). -/
theorem IsMoorePenrose.moorePenrose_eq {A : Matrix m n ℝ} {G : Matrix n m ℝ}
    (hG : IsMoorePenrose A G) : moorePenrose A = G := by
  have he : ∃ G, IsMoorePenrose A G := ⟨G, hG⟩
  simp only [moorePenrose, he, ↓reduceDIte]
  exact he.choose_spec.unique hG

/-- **Diagonal matrices.** [`(Diag d)⁺ = Diag(d⁻¹)`](goal), with `0⁻¹ = 0`. -/
theorem moorePenrose_diagonal [DecidableEq n] (d : n → ℝ) :
    moorePenrose (diagonal d) = diagonal fun i => (d i)⁻¹ := by
  refine IsMoorePenrose.moorePenrose_eq ?_
  have h1 : ∀ x : ℝ, x * x⁻¹ * x = x := fun x => by
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · rw [mul_inv_cancel₀ hx, one_mul]
  have h2 : ∀ x : ℝ, x⁻¹ * x * x⁻¹ = x⁻¹ := fun x => by
    rcases eq_or_ne x 0 with hx | hx
    · simp [hx]
    · rw [inv_mul_cancel₀ hx, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [diagonal_mul_diagonal, h1]
  · simp only [diagonal_mul_diagonal, h2]
  · simp [diagonal_mul_diagonal]
  · simp [diagonal_mul_diagonal]

end Matrix
