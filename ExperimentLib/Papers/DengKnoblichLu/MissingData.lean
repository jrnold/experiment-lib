/-
Missing data and within-subject analyses, Deng, Knoblich & Lu (arXiv:1803.06336v4), Section 5.

* `augmented_mean_eq`: with the augmentation `(Iᵢₜ, Xᵢₜ)` (`Xᵢₜ = 0` when user `i` is absent),
  the mean over present users is `X̄ₜ/Īₜ` over any fixed set of users that contains them, the
  identity behind Section 5.2's covariance formula. `cov_ratioW` (in `Variance`) then gives
  `Cov(X̄ₜ/Īₜ, X̄ₜ'/Īₜ')` of the linearizations from the covariance matrix of
  `(Īₜ, X̄ₜ, Īₜ', X̄ₜ')`.
* `gls_unbiased`, `gls_cov`: for a linear mean model `μ(θ) = Mθ` and a known symmetric
  covariance `Σ`, `θ̂ = (Mᵀ Σ⁻¹ M)⁻¹ Mᵀ Σ⁻¹ X̄` is unbiased (`A M = 1`) and has covariance
  `A Σ Aᵀ = (Mᵀ Σ⁻¹ M)⁻¹`, the inverse Fisher information.
* `crossover_unbiased`, `crossover_var`: for the cross-over model eq. (8) with
  `Σ_X = diag(Σ, Σ)`, `Σ = [[a, c], [c, b]]`, the GLS estimate of `Δ` is
  `((b + c)(X̄₁₁ − X̄₂₁) + (a + c)(X̄₂₂ − X̄₁₂))/(a + b + 2c)` with variance
  `2(ab − c²)/(a + b + 2c)`. It weights the two period contrasts equally when `a = b`
  (`crossover_equal_var`). `GLSModel` proves that these are the GLS weights.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Matrix

namespace ExperimentLib
namespace DengKnoblichLu

/-- **Data augmentation.** For a set `s` of users and a presence predicate, the mean of `x` over
present users equals `X̄/Ī` over `s`, with `Xᵢ = 1{present} xᵢ` and `Iᵢ = 1{present}`. -/
theorem augmented_mean_eq {ι : Type*} (s : Finset ι) (present : ι → Prop) [DecidablePred present]
    (x : ι → ℝ) :
    (∑ i ∈ s.filter present, x i) / (s.filter present).card =
      ((∑ i ∈ s, if present i then x i else 0) / s.card) /
        ((∑ i ∈ s, if present i then (1 : ℝ) else 0) / s.card) := by
  rw [← sum_filter, sum_boole]
  rcases Nat.eq_zero_or_pos s.card with h0 | hs
  · rw [card_eq_zero.mp h0]; simp
  · have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [div_div_div_cancel_right₀ this]

section GLS

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- `A = (Mᵀ Σ⁻¹ M)⁻¹ Mᵀ Σ⁻¹` satisfies `A M = 1`, the identity behind GLS unbiasedness
(`gls_mean_cov` in `GLSModel` states it for a random vector). -/
theorem gls_unbiased (M : Matrix m k ℝ) (S : Matrix m m ℝ) (hF : IsUnit (Mᵀ * S⁻¹ * M).det) :
    (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * M = 1 := by
  rw [show (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ * M = (Mᵀ * S⁻¹ * M)⁻¹ * (Mᵀ * S⁻¹ * M) by
    simp only [Matrix.mul_assoc]]
  exact Matrix.nonsing_inv_mul _ hF

/-- For symmetric invertible `Σ`, `A Σ Aᵀ = (Mᵀ Σ⁻¹ M)⁻¹`, the identity behind the GLS covariance
(`gls_mean_cov` in `GLSModel` states it for a random vector). -/
theorem gls_cov (M : Matrix m k ℝ) (S : Matrix m m ℝ) (hS : Sᵀ = S) (hSu : IsUnit S.det)
    (hF : IsUnit (Mᵀ * S⁻¹ * M).det) :
    ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) * S * ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹)ᵀ =
      (Mᵀ * S⁻¹ * M)⁻¹ := by
  set F := Mᵀ * S⁻¹ * M with hFdef
  have hSt : (S⁻¹)ᵀ = S⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS]
  have hFt : Fᵀ = F := by
    rw [hFdef, Matrix.transpose_mul, Matrix.transpose_mul, hSt, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hFit : (F⁻¹)ᵀ = F⁻¹ := by rw [Matrix.transpose_nonsing_inv, hFt]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hSt, hFit, Matrix.transpose_transpose]
  have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hSu
  have h2 : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul _ hF
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S⁻¹ S, h1, Matrix.one_mul]
  rw [show Mᵀ * (S⁻¹ * (M * F⁻¹)) = F * F⁻¹ by rw [hFdef]; simp only [Matrix.mul_assoc]]
  rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

end GLS

section Crossover

/-- The GLS weights for `Δ` in the cross-over model with `Σ = [[a, c], [c, b]]`, applied to
`(X̄₁₁, X̄₁₂, X̄₂₁, X̄₂₂)`. -/
noncomputable def crossoverW (a b c : ℝ) : Fin 4 → ℝ :=
  ![(b + c) / (a + b + 2 * c), -(a + c) / (a + b + 2 * c), -(b + c) / (a + b + 2 * c),
    (a + c) / (a + b + 2 * c)]

/-- Eq. (8): `μ(θ) = (θ₁ + Δ, θ₂, θ₁, θ₂ + Δ)`. -/
def crossoverMean (θ₁ θ₂ Δ : ℝ) : Fin 4 → ℝ := ![θ₁ + Δ, θ₂, θ₁, θ₂ + Δ]

/-- The cross-over estimate is unbiased for `Δ` for every `θ₁, θ₂`. -/
theorem crossover_unbiased (a b c θ₁ θ₂ Δ : ℝ) (h : a + b + 2 * c ≠ 0) :
    ∑ i, crossoverW a b c i * crossoverMean θ₁ θ₂ Δ i = Δ := by
  unfold crossoverW
  generalize hD : a + b + 2 * c = D at h ⊢
  simp [crossoverMean, Fin.sum_univ_four]
  field_simp
  rw [← hD]
  ring

/-- Its variance under `Σ_X = diag(Σ, Σ)` is `2(ab − c²)/(a + b + 2c)`. -/
theorem crossover_var (a b c : ℝ) (h : a + b + 2 * c ≠ 0) :
    let w := crossoverW a b c
    (a * w 0 ^ 2 + 2 * c * w 0 * w 1 + b * w 1 ^ 2) +
      (a * w 2 ^ 2 + 2 * c * w 2 * w 3 + b * w 3 ^ 2) =
      2 * (a * b - c ^ 2) / (a + b + 2 * c) := by
  unfold crossoverW
  generalize hD : a + b + 2 * c = D at h ⊢
  simp
  field_simp
  rw [← hD]
  ring

/-- With equal period variances `a = b` the weights are the classical `(1, −1, −1, 1)/2`. -/
theorem crossover_equal_var (a c : ℝ) (h : a + c ≠ 0) :
    crossoverW a a c = ![1 / 2, -1 / 2, -1 / 2, 1 / 2] := by
  have h2 : a + a + 2 * c = 2 * (a + c) := by ring
  unfold crossoverW
  rw [h2]
  funext i
  fin_cases i <;> simp <;> field_simp <;> ring

end Crossover

end DengKnoblichLu
end ExperimentLib
