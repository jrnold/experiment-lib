module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Covariance

/-!
# Weighted least squares: covariance and the two-regressor closed form

For a fixed design `X` and positive weights `w`, the weighted least squares (WLS) estimator is
`β̂ = (XᵀWX)⁻¹ XᵀW Y` with `W = diag(w)`. If the errors are uncorrelated with
`Var(ε_i) = σ² / w_i`, then `Cov(β̂) = σ² (XᵀWX)⁻¹` [kutner2005].

For the design `[1, x, d]` (an intercept and two regressors) the entries of `(XᵀWX)⁻¹` that
belong to `x` and `d` have a closed form in the weighted cross moments about the *weighted*
means: with `S_ab = Σ w_i (a_i - ā_w)(b_i - b̄_w)` and `D = S_xx S_dd - S_xd²`, the lower right
block is `[S_dd, -S_xd; -S_xd, S_xx] / D`. This is the weighted Frisch–Waugh–Lovell reduction
for two regressors. Centering by *unweighted* means gives the same `d` entries only in special
cases, for example when `w_i x_i = 1` for every `i`.

## Main definitions

* `wlsGram X w`: the weighted Gram matrix `XᵀWX`.
* `wlsMap X w`, `wlsEstimate X w y`: the WLS map `(XᵀWX)⁻¹XᵀW` and the estimator.
* `interceptDesign x d`: the design matrix with columns `1`, `x`, `d`.
* `wMean`, `wCross`: weighted means and weighted cross moments about given centers.

## Main results

* `cov_mulVec_eq`: `Cov((AY)_j, (AY)_k) = (A Σ Aᵀ)_{jk}` for any matrix `A`.
* `cov_wlsEstimate`: `Cov(β̂_j, β̂_k) = σ² ((XᵀWX)⁻¹)_{jk}`.
* `inv_wlsGram_interceptDesign_one_one`, `_one_two`, `_two_two`: the closed-form entries.
* `wCross_uMean_eq_of_mul_eq_one`, `div_det_uMean_eq_of_mul_eq_one`: when `w_i x_i = 1`, the
  `d` entries computed with unweighted means agree with the correct ones.

## Implementation notes

`cov_wlsEstimate` overlaps PaperLib's `PaperLib.ProbabilityTheory.estimatorCov_glsEstimate`
(`Statistics/LinearModel/GaussMarkov.lean`), which with `Ω = diag(1/w)` is exactly
`σ² (XᵀWX)⁻¹`, and `ProbabilityTheory.cov_glsEstimator` (`GeneralizedLeastSquares.lean`). It is
not derived from them because `GaussMarkov.lean` is not built in this environment (the only
unbuilt module in its import closure), so `cov_wlsEstimate` follows the GLS proof, as
`OLSCovariance.lean` does for OLS. Replace it once that module is built.

## References

* [kutner2005]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace ExperimentLib.Statistics.Regression

section Covariance

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- The weighted Gram matrix `XᵀWX`, `W = diag(w)`. -/
noncomputable def wlsGram (X : Matrix n p ℝ) (w : n → ℝ) : Matrix p p ℝ :=
  Xᵀ * diagonal w * X

/-- The WLS map `(XᵀWX)⁻¹ XᵀW`, so that `β̂ = wlsMap X w *ᵥ Y`. -/
noncomputable def wlsMap (X : Matrix n p ℝ) (w : n → ℝ) : Matrix p n ℝ :=
  (wlsGram X w)⁻¹ * Xᵀ * diagonal w

/-- The weighted least squares estimator `β̂ = (XᵀWX)⁻¹ XᵀW y`. -/
noncomputable def wlsEstimate (X : Matrix n p ℝ) (w : n → ℝ) (y : n → ℝ) : p → ℝ :=
  wlsMap X w *ᵥ y

omit [Fintype p] [DecidableEq p] in
theorem wlsGram_apply (X : Matrix n p ℝ) (w : n → ℝ) (j k : p) :
    wlsGram X w j k = ∑ i, w i * X i j * X i k := by
  rw [wlsGram, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype p] [DecidableEq p] in
theorem wlsGram_transpose (X : Matrix n p ℝ) (w : n → ℝ) : (wlsGram X w)ᵀ = wlsGram X w := by
  ext j k
  simp only [transpose_apply, wlsGram_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The WLS estimator is unbiased in the algebraic sense: `(XᵀWX)⁻¹ XᵀW X = 1`. -/
theorem wlsMap_mul_self (X : Matrix n p ℝ) (w : n → ℝ) (hG : IsUnit (wlsGram X w).det) :
    wlsMap X w * X = 1 := by
  rw [wlsMap, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← wlsGram,
    nonsing_inv_mul _ hG]

/-- `A (σ² W⁻¹) Aᵀ = σ² (XᵀWX)⁻¹` for the WLS map `A`. -/
theorem wlsMap_mul_cov_mul_transpose (X : Matrix n p ℝ) (w : n → ℝ) (hw : ∀ i, w i ≠ 0)
    (hG : IsUnit (wlsGram X w).det) (σsq : ℝ) :
    wlsMap X w * (σsq • diagonal fun i ↦ (w i)⁻¹) * (wlsMap X w)ᵀ =
      σsq • (wlsGram X w)⁻¹ := by
  have hdiag : diagonal w * diagonal (fun i ↦ (w i)⁻¹) * diagonal w = diagonal w := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    field_simp [hw i]
  have hsymm : ((wlsGram X w)⁻¹)ᵀ = (wlsGram X w)⁻¹ := by
    rw [transpose_nonsing_inv, wlsGram_transpose]
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [wlsMap, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, hsymm]
  calc _
      = (wlsGram X w)⁻¹ * (Xᵀ * (diagonal w * diagonal (fun i ↦ (w i)⁻¹) * diagonal w) * X) *
          (wlsGram X w)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (wlsGram X w)⁻¹ * wlsGram X w * (wlsGram X w)⁻¹ := by
          rw [hdiag, wlsGram, Matrix.mul_assoc]
    _ = (wlsGram X w)⁻¹ := by rw [nonsing_inv_mul _ hG, Matrix.one_mul]

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
/-- **Covariance of a linear estimator.** If the coordinates of `Y` are square-integrable with
covariances `S`, then `Cov((AY)_j, (AY)_k) = (A S Aᵀ)_{jk}`. -/
theorem cov_mulVec_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix p n ℝ) (S : Matrix n n ℝ) (Y : Ω → n → ℝ)
    (hY_mem : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hY_cov : ∀ i i', cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i'; μ] = S i i') (j k : p) :
    cov[fun ω ↦ (A *ᵥ Y ω) j, fun ω ↦ (A *ᵥ Y ω) k; μ] = (A * S * Aᵀ) j k := by
  have hsum : ∀ r : p, (fun ω ↦ (A *ᵥ Y ω) r) = fun ω ↦ ∑ i : n, A r i * Y ω i := by
    intro r
    funext ω
    simp [Matrix.mulVec, dotProduct]
  rw [hsum j, hsum k,
    covariance_fun_sum_fun_sum (fun i ↦ (hY_mem i).const_mul (A j i))
      (fun i' ↦ (hY_mem i').const_mul (A k i'))]
  have hterm : ∀ i i' : n,
      cov[fun ω ↦ A j i * Y ω i, fun ω ↦ A k i' * Y ω i'; μ] = A j i * S i i' * A k i' := by
    intro i i'
    rw [covariance_const_mul_left, covariance_const_mul_right, hY_cov i i']
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, Finset.sum_mul]

/-- **Covariance of the WLS estimator** [kutner2005]. If `Y = Xβ + u` with square-integrable,
uncorrelated errors of variance `Var(u_i) = σ² / w_i`, nonzero weights, and `XᵀWX` invertible,
then `Cov(β̂_j, β̂_k) = σ² ((XᵀWX)⁻¹)_{jk}`. -/
theorem cov_wlsEstimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Matrix n p ℝ) (w : n → ℝ) (hw : ∀ i, w i ≠ 0)
    (hG : IsUnit (wlsGram X w).det) (β : p → ℝ) (σsq : ℝ) (Y u : Ω → n → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + u ω i)
    (hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ)
    (hu_cov : ∀ i i', cov[fun ω ↦ u ω i, fun ω ↦ u ω i'; μ] =
      if i = i' then σsq / w i else 0) (j k : p) :
    cov[fun ω ↦ wlsEstimate X w (Y ω) j, fun ω ↦ wlsEstimate X w (Y ω) k; μ] =
      σsq * (wlsGram X w)⁻¹ j k := by
  have hY_eq : ∀ i, (fun ω ↦ Y ω i) = fun ω ↦ u ω i + (X *ᵥ β) i :=
    fun i ↦ funext fun ω ↦ by rw [hY ω i, add_comm]
  have hY_mem : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ by
    rw [hY_eq i]
    exact (hu_mem i).add (memLp_const ((X *ᵥ β) i))
  have hY_cov : ∀ i i', cov[fun ω ↦ Y ω i, fun ω ↦ Y ω i'; μ] =
      (σsq • diagonal fun i ↦ (w i)⁻¹) i i' := fun i i' ↦ by
    rw [hY_eq i, hY_eq i',
      covariance_add_const_left ((hu_mem i).integrable one_le_two) ((X *ᵥ β) i),
      covariance_add_const_right ((hu_mem i').integrable one_le_two) ((X *ᵥ β) i'),
      hu_cov i i']
    by_cases h : i = i'
    · subst h; simp [div_eq_mul_inv]
    · simp [h]
  have := cov_mulVec_eq (wlsMap X w) _ Y hY_mem hY_cov j k
  simp only [wlsEstimate]
  rw [this, wlsMap_mul_cov_mul_transpose X w hw hG σsq]
  simp

end Covariance

section InterceptDesign

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The design matrix with columns `1`, `x`, `d` (an intercept and two regressors). -/
def interceptDesign (x d : n → ℝ) : Matrix n (Fin 3) ℝ :=
  Matrix.of fun i ↦ ![1, x i, d i]

/-- The weighted mean `Σ w_i a_i / Σ w_i`. -/
noncomputable def wMean (w a : n → ℝ) : ℝ := (∑ i, w i * a i) / ∑ i, w i

/-- The weighted cross moment `Σ w_i (a_i - c_a)(b_i - c_b)` about the centers `c_a`, `c_b`. -/
def wCross (w a b : n → ℝ) (ca cb : ℝ) : ℝ := ∑ i, w i * (a i - ca) * (b i - cb)

omit [DecidableEq n] in
/-- Expansion of a cross moment in raw weighted moments. -/
theorem wCross_eq (w a b : n → ℝ) (ca cb : ℝ) :
    wCross w a b ca cb = (∑ i, w i * a i * b i) - cb * (∑ i, w i * a i) -
      ca * (∑ i, w i * b i) + ca * cb * ∑ i, w i := by
  simp only [wCross, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The weighted cross moment about the weighted means. -/
noncomputable def wCov (w a b : n → ℝ) : ℝ := wCross w a b (wMean w a) (wMean w b)

omit [DecidableEq n] in
theorem wCov_eq (w a b : n → ℝ) (hw : ∑ i, w i ≠ 0) :
    wCov w a b = (∑ i, w i * a i * b i) - (∑ i, w i * a i) * (∑ i, w i * b i) / ∑ i, w i := by
  rw [wCov, wCross_eq, wMean, wMean]
  field_simp
  ring

/-- The raw weighted moments of the intercept design: its Gram matrix, entry by entry. -/
theorem wlsGram_interceptDesign (x d w : n → ℝ) :
    wlsGram (interceptDesign x d) w =
      !![∑ i, w i, ∑ i, w i * x i, ∑ i, w i * d i;
        ∑ i, w i * x i, ∑ i, w i * x i * x i, ∑ i, w i * x i * d i;
        ∑ i, w i * d i, ∑ i, w i * x i * d i, ∑ i, w i * d i * d i] := by
  ext j k
  rw [wlsGram_apply]
  fin_cases j <;> fin_cases k <;> simp [interceptDesign]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The determinant of `XᵀWX` for the intercept design is `Σw · (S_xx S_dd - S_xd²)`, with
the cross moments about the weighted means. -/
theorem det_wlsGram_interceptDesign (x d w : n → ℝ) (hw : ∑ i, w i ≠ 0) :
    (wlsGram (interceptDesign x d) w).det =
      (∑ i, w i) * (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  rw [wlsGram_interceptDesign, det_fin_three, wCov_eq _ _ _ hw, wCov_eq _ _ _ hw,
    wCov_eq _ _ _ hw]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, tail_cons, head_fin_const]
  field_simp
  ring

private theorem inv_apply_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (_h : M.det ≠ 0)
    (j k : Fin 3) : M⁻¹ j k = M.adjugate j k / M.det := by
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]

/-- The `(x, x)` entry of `(XᵀWX)⁻¹` for the intercept design: `S_dd / (S_xx S_dd - S_xd²)`. -/
theorem inv_wlsGram_interceptDesign_one_one (x d w : n → ℝ) (hw : ∑ i, w i ≠ 0)
    (hD : wCov w x x * wCov w d d - wCov w x d ^ 2 ≠ 0) :
    (wlsGram (interceptDesign x d) w)⁻¹ 1 1 =
      wCov w d d / (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  have hdet := det_wlsGram_interceptDesign x d w hw
  rw [inv_apply_of_det_ne_zero (by rw [hdet]; exact mul_ne_zero hw hD), hdet,
    div_eq_div_iff (mul_ne_zero hw hD) hD, adjugate_fin_three, wlsGram_interceptDesign]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, tail_cons, head_fin_const, wCov_eq w _ _ hw]
  field_simp

/-- The `(x, d)` entry of `(XᵀWX)⁻¹` for the intercept design: `-S_xd / (S_xx S_dd - S_xd²)`. -/
theorem inv_wlsGram_interceptDesign_one_two (x d w : n → ℝ) (hw : ∑ i, w i ≠ 0)
    (hD : wCov w x x * wCov w d d - wCov w x d ^ 2 ≠ 0) :
    (wlsGram (interceptDesign x d) w)⁻¹ 1 2 =
      -wCov w x d / (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  have hdet := det_wlsGram_interceptDesign x d w hw
  rw [inv_apply_of_det_ne_zero (by rw [hdet]; exact mul_ne_zero hw hD), hdet,
    div_eq_div_iff (mul_ne_zero hw hD) hD, adjugate_fin_three, wlsGram_interceptDesign]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, tail_cons, head_fin_const, wCov_eq w _ _ hw]
  field_simp
  ring

/-- The `(d, d)` entry of `(XᵀWX)⁻¹` for the intercept design: `S_xx / (S_xx S_dd - S_xd²)`,
with cross moments about the weighted means. -/
theorem inv_wlsGram_interceptDesign_two_two (x d w : n → ℝ) (hw : ∑ i, w i ≠ 0)
    (hD : wCov w x x * wCov w d d - wCov w x d ^ 2 ≠ 0) :
    (wlsGram (interceptDesign x d) w)⁻¹ 2 2 =
      wCov w x x / (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  have hdet := det_wlsGram_interceptDesign x d w hw
  rw [inv_apply_of_det_ne_zero (by rw [hdet]; exact mul_ne_zero hw hD), hdet,
    div_eq_div_iff (mul_ne_zero hw hD) hD, adjugate_fin_three, wlsGram_interceptDesign]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, tail_cons, head_fin_const, wCov_eq w _ _ hw]
  field_simp

/-- `S_xx / (S_xx S_dd - S_xd²) = 1 / ((1 - ρ²) S_dd)` with `ρ² = S_xd² / (S_xx S_dd)`. -/
theorem div_det_eq_inv_one_sub_rhoSq (sxx sdd sxd : ℝ) (hxx : sxx ≠ 0) (hdd : sdd ≠ 0)
    (hD : sxx * sdd - sxd ^ 2 ≠ 0) :
    sxx / (sxx * sdd - sxd ^ 2) = 1 / ((1 - sxd ^ 2 / (sxx * sdd)) * sdd) := by
  have : (1 - sxd ^ 2 / (sxx * sdd)) * sdd = (sxx * sdd - sxd ^ 2) / sxx := by
    field_simp
  rw [this, one_div_div]

/-- The unweighted mean `(1/N) Σ a_i`. -/
noncomputable def uMean (a : n → ℝ) : ℝ := (∑ i, a i) / Fintype.card n

omit [DecidableEq n] in
private theorem sums_of_mul_eq_one (x d w : n → ℝ) (hwx : ∀ i, w i * x i = 1) :
    (∑ i, w i * x i) = Fintype.card n ∧ (∑ i, w i * x i * x i) = ∑ i, x i ∧
      (∑ i, w i * x i * d i) = ∑ i, d i := by
  refine ⟨by simp [hwx], ?_, ?_⟩ <;> exact Finset.sum_congr rfl fun i _ ↦ by rw [hwx i, one_mul]

omit [DecidableEq n] in
/-- When `w_i x_i = 1`, cross moments with `x` about the unweighted means are a fixed multiple
`k = x̄ Σw / N` of those about the weighted means, and so is `S_xx S_dd - S_xd²`. -/
theorem wCross_uMean_eq_of_mul_eq_one [Nonempty n] (x d w : n → ℝ)
    (hwx : ∀ i, w i * x i = 1) (hw : ∑ i, w i ≠ 0) :
    let k := uMean x * (∑ i, w i) / Fintype.card n
    wCross w x x (uMean x) (uMean x) = k * wCov w x x ∧
    wCross w x d (uMean x) (uMean d) = k * wCov w x d ∧
    wCross w x x (uMean x) (uMean x) * wCross w d d (uMean d) (uMean d) -
        wCross w x d (uMean x) (uMean d) ^ 2 =
      k * (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  intro k
  obtain ⟨h1, h2, h3⟩ := sums_of_mul_eq_one x d w hwx
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [k, wCross_eq, wCov_eq w _ _ hw, uMean, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

omit [DecidableEq n] in
/-- **Unweighted centering is exact for the `d` entries when `w_i x_i = 1`.** With cross
moments about the unweighted means, `S_xx / (S_xx S_dd - S_xd²)` and
`-S_xd / (S_xx S_dd - S_xd²)` equal the same quantities about the weighted means, provided
`Σ x_i ≠ 0`. -/
theorem div_det_uMean_eq_of_mul_eq_one [Nonempty n] (x d w : n → ℝ)
    (hwx : ∀ i, w i * x i = 1) (hw : ∑ i, w i ≠ 0) (hx : ∑ i, x i ≠ 0) :
    wCross w x x (uMean x) (uMean x) /
        (wCross w x x (uMean x) (uMean x) * wCross w d d (uMean d) (uMean d) -
          wCross w x d (uMean x) (uMean d) ^ 2) =
      wCov w x x / (wCov w x x * wCov w d d - wCov w x d ^ 2) ∧
    -wCross w x d (uMean x) (uMean d) /
        (wCross w x x (uMean x) (uMean x) * wCross w d d (uMean d) (uMean d) -
          wCross w x d (uMean x) (uMean d) ^ 2) =
      -wCov w x d / (wCov w x x * wCov w d d - wCov w x d ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := wCross_uMean_eq_of_mul_eq_one x d w hwx hw
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : uMean x * (∑ i, w i) / Fintype.card n ≠ 0 := by
    unfold uMean
    exact div_ne_zero (mul_ne_zero (div_ne_zero hx hN) hw) hN
  rw [h3, h1, h2, neg_mul_eq_mul_neg]
  exact ⟨mul_div_mul_left _ _ hk, mul_div_mul_left _ _ hk⟩

end InterceptDesign

end ExperimentLib.Statistics.Regression
