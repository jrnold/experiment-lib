module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simple linear regression: the inverse Gram matrix and rescaling

The design matrix of a simple linear regression `y_t = α + β x_t + ε_t` has a column of ones and
the column `x`. This file gives the closed form of `(XᵀX)⁻¹` in terms of the mean, the mean
square and the (population) variance of `x`, the prediction-variance identity
`v₀₀ + 2 a v₀₁ + a² v₁₁ = (1/n)(1 + (a - x̄)²/Var(x))`, and how the inverse Gram matrix and the
least-squares fit change when the columns of the design are rescaled.

## Main definitions

* `simpleDesign x`: the `n × 2` design matrix with rows `(1, x_i)`.
* `sMean`, `sMeanSq`, `sVar`: the mean, mean square, and population variance of `x`.
* `olsFitted X y`: the least-squares fitted values `X (XᵀX)⁻¹ Xᵀ y`; `olsResid X y`: the
  residuals `y - olsFitted X y`.

## Main results

* `inv_gram_simpleDesign`: `(XᵀX)⁻¹ = (1/n)(1/Var(x)) [[mean square, -x̄], [-x̄, 1]]`.
* `quadForm_inv_gram_simpleDesign`: the prediction-variance identity.
* `olsFitted_mul_of_isUnit`: right multiplication of the design by an invertible matrix does not
  change the fitted values; `olsFitted_smul`: the fit is linear in `y`.
* `simpleDesign_smul`, `inv_gram_mul_diagonal`: rescaling `x` by `κ` rescales the design by
  `diag(1, κ)`, and the inverse Gram matrix by `diag(1, 1/κ)` on both sides.

## References

* [kerman2017], Appendix, Equation (9) and Section 9.6.
-/

@[expose] public section

open Matrix Finset

namespace ExperimentLib.Statistics.Regression

variable {n : Type*} [Fintype n]

/-- The design matrix of a simple linear regression: row `i` is `(1, x_i)`. -/
def simpleDesign (x : n → ℝ) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i ↦ ![1, x i]

omit [Fintype n] in
theorem simpleDesign_mulVec (x : n → ℝ) (b : Fin 2 → ℝ) (i : n) :
    (simpleDesign x *ᵥ b) i = b 0 + b 1 * x i := by
  simp [simpleDesign, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- The mean `(1/n) Σ x_i`. -/
noncomputable def sMean (x : n → ℝ) : ℝ := (∑ i, x i) / Fintype.card n

/-- The mean square `(1/n) Σ x_i²`. -/
noncomputable def sMeanSq (x : n → ℝ) : ℝ := (∑ i, x i ^ 2) / Fintype.card n

/-- The population variance `(1/n) Σ x_i² - x̄²`. -/
noncomputable def sVar (x : n → ℝ) : ℝ := sMeanSq x - sMean x ^ 2

theorem gram_simpleDesign (x : n → ℝ) :
    (simpleDesign x)ᵀ * simpleDesign x =
      !![(Fintype.card n : ℝ), ∑ i, x i; ∑ i, x i, ∑ i, x i ^ 2] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [simpleDesign, Matrix.mul_apply, sq, Function.swap]

/-- **Equation (9) of [kerman2017].** The inverse Gram matrix of a simple linear regression. -/
theorem inv_gram_simpleDesign (x : n → ℝ) (hn : Fintype.card n ≠ 0) (hv : sVar x ≠ 0) :
    ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ =
      ((1 / Fintype.card n) * (1 / sVar x)) • !![sMeanSq x, -sMean x; -sMean x, 1] := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hS : ∑ i, x i = Fintype.card n * sMean x := by
    rw [sMean]; field_simp
  have hS2 : ∑ i, x i ^ 2 = Fintype.card n * sMeanSq x := by
    rw [sMeanSq]; field_simp
  have hv' : sMeanSq x - sMean x ^ 2 ≠ 0 := hv
  refine Matrix.inv_eq_left_inv ?_
  rw [gram_simpleDesign, hS, hS2]
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sVar] <;> field_simp <;> ring

/-- The `(0,0)` entry `v_α` of `(XᵀX)⁻¹`. -/
theorem inv_gram_simpleDesign_zero_zero (x : n → ℝ) (hn : Fintype.card n ≠ 0)
    (hv : sVar x ≠ 0) :
    ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 0 0 = sMeanSq x / (Fintype.card n * sVar x) := by
  rw [inv_gram_simpleDesign x hn hv]; simp; field_simp

/-- The `(0,1)` entry `v_{αβ}` of `(XᵀX)⁻¹`. -/
theorem inv_gram_simpleDesign_zero_one (x : n → ℝ) (hn : Fintype.card n ≠ 0)
    (hv : sVar x ≠ 0) :
    ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 0 1 = -sMean x / (Fintype.card n * sVar x) := by
  rw [inv_gram_simpleDesign x hn hv]; simp; field_simp

/-- The `(1,1)` entry `v_β` of `(XᵀX)⁻¹`. -/
theorem inv_gram_simpleDesign_one_one (x : n → ℝ) (hn : Fintype.card n ≠ 0)
    (hv : sVar x ≠ 0) :
    ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 1 1 = 1 / (Fintype.card n * sVar x) := by
  rw [inv_gram_simpleDesign x hn hv]; simp; ring

/-- **Prediction-variance identity.** With `V = (XᵀX)⁻¹`,
`v₀₀ + 2 a v₀₁ + a² v₁₁ = (1/n)(1 + (a - x̄)²/Var(x))`. -/
theorem quadForm_inv_gram_simpleDesign (x : n → ℝ) (hn : Fintype.card n ≠ 0)
    (hv : sVar x ≠ 0) (a : ℝ) :
    ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 0 0
        + 2 * a * ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 0 1
        + ((simpleDesign x)ᵀ * simpleDesign x)⁻¹ 1 1 * a ^ 2 =
      (1 / Fintype.card n) * (1 + (a - sMean x) ^ 2 / sVar x) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [inv_gram_simpleDesign_zero_zero x hn hv, inv_gram_simpleDesign_zero_one x hn hv,
    inv_gram_simpleDesign_one_one x hn hv]
  have hv' : sVar x = sMeanSq x - sMean x ^ 2 := rfl
  field_simp
  rw [hv']
  ring

/-! ### Rescaling and the least-squares fit -/

section Fit

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- The least-squares fitted values `X (XᵀX)⁻¹ Xᵀ y`. -/
noncomputable def olsFitted (X : Matrix n p ℝ) (y : n → ℝ) : n → ℝ :=
  X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y))

/-- The least-squares residuals `y - X (XᵀX)⁻¹ Xᵀ y`. -/
noncomputable def olsResid (X : Matrix n p ℝ) (y : n → ℝ) : n → ℝ :=
  y - olsFitted X y

/-- Reparameterizing the design by an invertible matrix does not change the fitted values. -/
theorem olsFitted_mul_of_isUnit (X : Matrix n p ℝ) (D : Matrix p p ℝ) (hD : IsUnit D.det)
    (y : n → ℝ) : olsFitted (X * D) y = olsFitted X y := by
  have hDt : IsUnit Dᵀ.det := by rwa [det_transpose]
  have h : ((X * D)ᵀ * (X * D))⁻¹ = D⁻¹ * (Xᵀ * X)⁻¹ * (Dᵀ)⁻¹ := by
    rw [transpose_mul, show Dᵀ * Xᵀ * (X * D) = Dᵀ * (Xᵀ * X) * D by
      simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  unfold olsFitted
  rw [h, transpose_mul]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc X D, mul_nonsing_inv D hD, Matrix.mul_one,
    Matrix.mul_assoc _ (Dᵀ)⁻¹ Dᵀ, nonsing_inv_mul _ hDt, Matrix.mul_one]

/-- Residuals are unchanged by an invertible reparameterization of the design. -/
theorem olsResid_mul_of_isUnit (X : Matrix n p ℝ) (D : Matrix p p ℝ) (hD : IsUnit D.det)
    (y : n → ℝ) : olsResid (X * D) y = olsResid X y := by
  simp [olsResid, olsFitted_mul_of_isUnit X D hD]

/-- The fitted values are linear in the response. -/
theorem olsFitted_smul (X : Matrix n p ℝ) (κ : ℝ) (y : n → ℝ) :
    olsFitted X (κ • y) = κ • olsFitted X y := by
  simp [olsFitted, mulVec_smul]

/-- The residuals are linear in the response. -/
theorem olsResid_smul (X : Matrix n p ℝ) (κ : ℝ) (y : n → ℝ) :
    olsResid X (κ • y) = κ • olsResid X y := by
  simp [olsResid, olsFitted_smul, smul_sub]

end Fit

omit [Fintype n] in
/-- Rescaling `x` by `κ` rescales the simple design on the right by `diag(1, κ)`. -/
theorem simpleDesign_smul (κ : ℝ) (x : n → ℝ) :
    simpleDesign (κ • x) = simpleDesign x * diagonal ![1, κ] := by
  ext i j
  fin_cases j <;> simp [simpleDesign, mul_comm]

/-- Under `X ↦ X diag(d)`, the inverse Gram matrix becomes `diag(d)⁻¹ (XᵀX)⁻¹ diag(d)⁻¹`;
entrywise, `(i, j)` is divided by `d_i d_j`. -/
theorem inv_gram_mul_diagonal {p : Type*} [Fintype p] [DecidableEq p] (X : Matrix n p ℝ)
    (d : p → ℝ) (hd : ∀ i, d i ≠ 0) (i j : p) :
    ((X * diagonal d)ᵀ * (X * diagonal d))⁻¹ i j = (Xᵀ * X)⁻¹ i j / (d i * d j) := by
  have hinv : (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    simp [hd i]
  rw [transpose_mul, diagonal_transpose,
    show diagonal d * Xᵀ * (X * diagonal d) = diagonal d * (Xᵀ * X) * diagonal d by
      simp only [Matrix.mul_assoc], Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinv]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp

end ExperimentLib.Statistics.Regression
