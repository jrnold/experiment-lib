module

public import ExperimentLib.Papers.VaverKoehler.Basic

/-!
# Vaver and Koehler (2011): the variance of the ROAS estimate

Equation (4) of [vaver2011] gives the variance of the WLS estimate of `β₂` in Equation (1) in
terms of unweighted means. It is correct for the paper's weights `w_i = 1/y_{i,0}`
(`var_wlsEstimate_beta2_eq_eq4`), but the Appendix's route to it is not valid for WLS in
general: centering by unweighted means and dropping the intercept (Equation (8)) changes the
error term to `ε_i - ε̄`, and Equation (12) is wrong in its `var(β₁)` entry
(`eq12_var_beta1_counterexample`). The `var(β₂)` and covariance entries survive because
`w_i y_{i,0} = 1` (`eq12_corrected`); with other weights even the `var(β₂)` formula fails
(`eq4_general_weights_counterexample`).

## Main results

* `cov_geo_wlsEstimate`: Equation (10) for the model of Equation (1).
* `var_wlsEstimate_beta2_eq_eq4`: Equation (4).
* `eq8_corrected`, `eq8_counterexample`: Equation (8) holds with error `ε_i - ε̄`, not `ε_i`.
* `eq12_corrected`, `eq12_var_beta1_counterexample`: Equation (12).
* `inv_wlsGram_two_one_one`: Equation (13); `eq14`: Equation (14).

## References

* [vaver2011]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.VaverKoehler

section General

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **Equation (13).** For a two-column design, the `(2, 2)` entry of `(XᵀWX)⁻¹` is
`Σ w a² / (Σ w a² Σ w b² - (Σ w a b)²)`. (Both sides are `0` when the Gram matrix is singular.) -/
theorem inv_wlsGram_two_one_one (X : Matrix N (Fin 2) ℝ) (w : N → ℝ) :
    (wlsGram X w)⁻¹ 1 1 =
      (∑ i, w i * X i 0 ^ 2) /
        ((∑ i, w i * X i 0 ^ 2) * (∑ i, w i * X i 1 ^ 2) - (∑ i, w i * X i 0 * X i 1) ^ 2) := by
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_fin_two,
    det_fin_two]
  simp only [of_apply, cons_val', cons_val_one, empty_val', cons_val_fin_one,
    wlsGram_apply]
  have h10 : ∑ i, w i * X i 1 * X i 0 = ∑ i, w i * X i 0 * X i 1 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h10, div_eq_inv_mul]
  simp only [sq, mul_assoc]

/-- The `(1, 2)` entry of `(XᵀWX)⁻¹` for a two-column design. -/
theorem inv_wlsGram_two_zero_one (X : Matrix N (Fin 2) ℝ) (w : N → ℝ) :
    (wlsGram X w)⁻¹ 0 1 =
      -(∑ i, w i * X i 0 * X i 1) /
        ((∑ i, w i * X i 0 ^ 2) * (∑ i, w i * X i 1 ^ 2) - (∑ i, w i * X i 0 * X i 1) ^ 2) := by
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_fin_two,
    det_fin_two]
  simp only [of_apply, cons_val', cons_val_one, cons_val_zero, empty_val', cons_val_fin_one,
    wlsGram_apply]
  have h10 : ∑ i, w i * X i 1 * X i 0 = ∑ i, w i * X i 0 * X i 1 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h10, div_eq_inv_mul]
  simp only [sq, mul_assoc]

/-- **Equation (14)**, with `1 - ρ²` (printed `(1 - ρ)²`): `a b (1 - c²/(a b)) = a b - c²`. -/
theorem eq14 (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b * (1 - c ^ 2 / (a * b)) = a * b - c ^ 2 := by
  field_simp

/-- Equation (14) as printed, with `(1 - ρ)²`, fails: `a = b = 1`, `ρ = c = 1/2`. -/
theorem eq14_printed_counterexample :
    ¬ ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 →
      a * b * (1 - c / Real.sqrt (a * b)) ^ 2 = a * b - c ^ 2 := by
  intro h
  have := h 1 1 (1 / 2) one_ne_zero one_ne_zero
  norm_num at this

omit [DecidableEq N] in
/-- **Equation (8), corrected.** If `y_{i,1} = β₀ + β₁ y_{i,0} + β₂ δ_i + ε_i` for every geo,
then centering by unweighted means gives
`y'_{i,1} = β₁ y'_{i,0} + β₂ δ'_i + (ε_i - ε̄)`. -/
theorem eq8_corrected [Nonempty N] (y₁ y₀ δ ε : N → ℝ) (β₀ β₁ β₂ : ℝ)
    (h : ∀ i, y₁ i = β₀ + β₁ * y₀ i + β₂ * δ i + ε i) (i : N) :
    y₁ i - uMean y₁ = β₁ * (y₀ i - uMean y₀) + β₂ * (δ i - uMean δ) + (ε i - uMean ε) := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ j, y₁ j = Fintype.card N * β₀ + β₁ * ∑ j, y₀ j + β₂ * ∑ j, δ j + ∑ j, ε j := by
    simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp only [uMean, hsum, h i]
  field_simp
  ring

/-- The `(1, 1)` entry of `(XᵀWX)⁻¹` for a two-column design. -/
theorem inv_wlsGram_two_zero_zero (X : Matrix N (Fin 2) ℝ) (w : N → ℝ) :
    (wlsGram X w)⁻¹ 0 0 =
      (∑ i, w i * X i 1 ^ 2) /
        ((∑ i, w i * X i 0 ^ 2) * (∑ i, w i * X i 1 ^ 2) - (∑ i, w i * X i 0 * X i 1) ^ 2) := by
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_fin_two,
    det_fin_two]
  simp only [of_apply, cons_val', cons_val_zero, empty_val', cons_val_fin_one,
    wlsGram_apply]
  have h10 : ∑ i, w i * X i 1 * X i 0 = ∑ i, w i * X i 0 * X i 1 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h10, div_eq_inv_mul]
  simp only [sq, mul_assoc]

omit [DecidableEq N] in
/-- The weighted moments of the centered design are cross moments about the unweighted means. -/
theorem sums_centeredDesign (y₀ δ w : N → ℝ) :
    (∑ i, w i * centeredDesign y₀ δ i 0 ^ 2) = wCross w y₀ y₀ (uMean y₀) (uMean y₀) ∧
    (∑ i, w i * centeredDesign y₀ δ i 1 ^ 2) = wCross w δ δ (uMean δ) (uMean δ) ∧
    (∑ i, w i * centeredDesign y₀ δ i 0 * centeredDesign y₀ δ i 1) =
      wCross w y₀ δ (uMean y₀) (uMean δ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact Finset.sum_congr rfl fun i _ ↦ by
      first | (simp [centeredDesign]; done) | (simp [centeredDesign]; ring)

end General

section Geo

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [Fintype N] [DecidableEq N] in
private theorem geo_facts (y₀ : N → ℝ) (hy : ∀ i, 0 < y₀ i) :
    (∀ i, geoWeights y₀ i * y₀ i = 1) ∧ (∀ i, geoWeights y₀ i ≠ 0) := by
  refine ⟨fun i ↦ inv_mul_cancel₀ (hy i).ne', fun i ↦ inv_ne_zero (hy i).ne'⟩

omit [DecidableEq N] in
private theorem geo_sums_ne [Nonempty N] (y₀ : N → ℝ) (hy : ∀ i, 0 < y₀ i) :
    ∑ i, geoWeights y₀ i ≠ 0 ∧ ∑ i, y₀ i ≠ 0 := by
  refine ⟨(Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hy i)) Finset.univ_nonempty).ne',
    (Finset.sum_pos (fun i _ ↦ hy i) Finset.univ_nonempty).ne'⟩

/-- **Equation (10)** for the model of Equation (1): if `Y_i = β₀ + β₁ y_{i,0} + β₂ δ_i + ε_i`
with square-integrable, uncorrelated errors of variance `σ² y_{i,0} = σ² / w_i`, then the WLS
estimates with weights `w_i = 1/y_{i,0}` have covariance `σ² (XᵀWX)⁻¹`. -/
theorem cov_geo_wlsEstimate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (y₀ δ : N → ℝ) (hy : ∀ i, 0 < y₀ i)
    (hG : IsUnit (wlsGram (geoDesign y₀ δ) (geoWeights y₀)).det) (β : Fin 3 → ℝ) (σsq : ℝ)
    (Y ε : Ω → N → ℝ) (hY : ∀ ω i, Y ω i = β 0 + β 1 * y₀ i + β 2 * δ i + ε ω i)
    (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; μ] =
      if i = i' then σsq * y₀ i else 0) (j k : Fin 3) :
    cov[fun ω ↦ wlsEstimate (geoDesign y₀ δ) (geoWeights y₀) (Y ω) j,
        fun ω ↦ wlsEstimate (geoDesign y₀ δ) (geoWeights y₀) (Y ω) k; μ] =
      σsq * (wlsGram (geoDesign y₀ δ) (geoWeights y₀))⁻¹ j k := by
  refine cov_wlsEstimate _ _ (geo_facts y₀ hy).2 hG β σsq Y ε
    (fun ω i ↦ by rw [hY, geoDesign_mulVec]) hε_mem (fun i i' ↦ ?_) j k
  rw [hε_cov]
  simp [geoWeights, div_inv_eq_mul]

/-- **Equation (4).** In the model of Equation (1) with `Var(ε_i) = σ² y_{i,0}`, uncorrelated
errors, and weights `w_i = 1/y_{i,0}`, the WLS estimate of `β₂` has variance
`σ² / ((1 - ρ²_{yδ}) Σ w_i (δ_i - δ̄)²)`, with the unweighted means of the paper. -/
theorem var_wlsEstimate_beta2_eq_eq4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (y₀ δ : N → ℝ) (hy : ∀ i, 0 < y₀ i)
    (hxx : wCross (geoWeights y₀) y₀ y₀ (uMean y₀) (uMean y₀) ≠ 0)
    (hden : (1 - rhoSq (geoWeights y₀) y₀ δ) *
      wCross (geoWeights y₀) δ δ (uMean δ) (uMean δ) ≠ 0)
    (β : Fin 3 → ℝ) (σsq : ℝ)
    (Y ε : Ω → N → ℝ) (hY : ∀ ω i, Y ω i = β 0 + β 1 * y₀ i + β 2 * δ i + ε ω i)
    (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; μ] =
      if i = i' then σsq * y₀ i else 0) :
    cov[fun ω ↦ wlsEstimate (geoDesign y₀ δ) (geoWeights y₀) (Y ω) 2,
        fun ω ↦ wlsEstimate (geoDesign y₀ δ) (geoWeights y₀) (Y ω) 2; μ] =
      eq4Var σsq (geoWeights y₀) y₀ δ := by
  set w := geoWeights y₀ with hw_def
  have hne : Nonempty N := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hxx (by simp [wCross])
  obtain ⟨hwx, -⟩ := geo_facts y₀ hy
  obtain ⟨hw, hx⟩ := geo_sums_ne y₀ hy
  obtain ⟨-, -, h3⟩ := wCross_uMean_eq_of_mul_eq_one y₀ δ w hwx hw
  have hdd : wCross w δ δ (uMean δ) (uMean δ) ≠ 0 := right_ne_zero_of_mul hden
  have hDu : wCross w y₀ y₀ (uMean y₀) (uMean y₀) * wCross w δ δ (uMean δ) (uMean δ) -
      wCross w y₀ δ (uMean y₀) (uMean δ) ^ 2 ≠ 0 := by
    have : wCross w y₀ y₀ (uMean y₀) (uMean y₀) * wCross w δ δ (uMean δ) (uMean δ) -
        wCross w y₀ δ (uMean y₀) (uMean δ) ^ 2 =
        wCross w y₀ y₀ (uMean y₀) (uMean y₀) *
          ((1 - rhoSq w y₀ δ) * wCross w δ δ (uMean δ) (uMean δ)) := by
      rw [rhoSq]
      field_simp
    rw [this]
    exact mul_ne_zero hxx hden
  have hDw : wCov w y₀ y₀ * wCov w δ δ - wCov w y₀ δ ^ 2 ≠ 0 := by
    intro h0
    rw [h3, h0, mul_zero] at hDu
    exact hDu rfl
  have hG : IsUnit (wlsGram (geoDesign y₀ δ) w).det := by
    rw [isUnit_iff_ne_zero, geoDesign, det_wlsGram_interceptDesign _ _ _ hw]
    exact mul_ne_zero hw hDw
  rw [cov_geo_wlsEstimate y₀ δ hy hG β σsq Y ε hY hε_mem hε_cov, geoDesign,
    inv_wlsGram_interceptDesign_two_two _ _ _ hw hDw,
    ← (div_det_uMean_eq_of_mul_eq_one y₀ δ w hwx hw hx).1,
    div_det_eq_inv_one_sub_rhoSq _ _ _ hxx hdd hDu, eq4Var, rhoSq, mul_one_div]

/-- **Equation (12), corrected.** With `w_i = 1/y_{i,0}`, the `var(β₂)` and `cov(β₁, β₂)`
entries of the inverse centered Gram matrix `(X'ᵀWX')⁻¹` equal the corresponding entries of
`(XᵀWX)⁻¹` for the design of Equation (1). (The `var(β₁)` entry need not:
`eq12_var_beta1_counterexample`.) -/
theorem eq12_corrected [Nonempty N] (y₀ δ : N → ℝ) (hy : ∀ i, 0 < y₀ i)
    (hD : wCov (geoWeights y₀) y₀ y₀ * wCov (geoWeights y₀) δ δ -
      wCov (geoWeights y₀) y₀ δ ^ 2 ≠ 0) :
    (wlsGram (centeredDesign y₀ δ) (geoWeights y₀))⁻¹ 1 1 =
        (wlsGram (geoDesign y₀ δ) (geoWeights y₀))⁻¹ 2 2 ∧
      (wlsGram (centeredDesign y₀ δ) (geoWeights y₀))⁻¹ 0 1 =
        (wlsGram (geoDesign y₀ δ) (geoWeights y₀))⁻¹ 1 2 := by
  obtain ⟨hwx, -⟩ := geo_facts y₀ hy
  obtain ⟨hw, hx⟩ := geo_sums_ne y₀ hy
  obtain ⟨s1, s2, s3⟩ := sums_centeredDesign y₀ δ (geoWeights y₀)
  obtain ⟨e1, e2⟩ := div_det_uMean_eq_of_mul_eq_one y₀ δ (geoWeights y₀) hwx hw hx
  rw [inv_wlsGram_two_one_one, inv_wlsGram_two_zero_one, s1, s2, s3, geoDesign,
    inv_wlsGram_interceptDesign_two_two _ _ _ hw hD,
    inv_wlsGram_interceptDesign_one_two _ _ _ hw hD]
  exact ⟨e1, e2⟩

end Geo

/-- The geos of the counterexamples: pretest responses `(1, 1, 2, 4)`. -/
def cexY₀ : Fin 4 → ℝ := ![1, 1, 2, 4]

/-- The ad spend differentials of the counterexamples: `(1, 0, 1, 0)`. -/
def cexδ : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- **Equation (12) as printed fails** in its `var(β₁)` entry, with the paper's weights
`w = (1, 1, 1/2, 1/4)`: `((XᵀWX)⁻¹)_{β₁β₁} = 15/32`, while the centered Gram matrix gives
`((X'ᵀWX')⁻¹)_{β₁β₁} = 11/32`. -/
theorem eq12_var_beta1_counterexample :
    (wlsGram (geoDesign cexY₀ cexδ) (geoWeights cexY₀))⁻¹ 1 1 = 15 / 32 ∧
      (wlsGram (centeredDesign cexY₀ cexδ) (geoWeights cexY₀))⁻¹ 0 0 = 11 / 32 := by
  have hw : ∑ i, geoWeights cexY₀ i ≠ 0 := by
    norm_num [geoWeights, cexY₀, Fin.sum_univ_four]
  have hD : wCov (geoWeights cexY₀) cexY₀ cexY₀ * wCov (geoWeights cexY₀) cexδ cexδ -
      wCov (geoWeights cexY₀) cexY₀ cexδ ^ 2 ≠ 0 := by
    norm_num [wCov, wCross, wMean, geoWeights, cexY₀, cexδ, Fin.sum_univ_four]
  constructor
  · rw [geoDesign, inv_wlsGram_interceptDesign_one_one _ _ _ hw hD]
    norm_num [wCov, wCross, wMean, geoWeights, cexY₀, cexδ, Fin.sum_univ_four]
  · rw [inv_wlsGram_two_zero_zero]
    norm_num [centeredDesign, uMean, geoWeights, cexY₀, cexδ, Fin.sum_univ_four]

/-- The weights of the general-weights counterexample, `(1, 1, 1, 2)`. -/
def cexW : Fin 4 → ℝ := ![1, 1, 1, 2]

/-- **Equation (4) needs the paper's weights.** With weights `(1, 1, 1, 2)` on the geos of
`eq12_var_beta1_counterexample`, `((XᵀWX)⁻¹)_{β₂β₂} = 46/39`, but the right side of
Equation (4) (with `σ² = 1`) is `20/17`. -/
theorem eq4_general_weights_counterexample :
    (wlsGram (geoDesign cexY₀ cexδ) cexW)⁻¹ 2 2 = 46 / 39 ∧ eq4Var 1 cexW cexY₀ cexδ = 20 / 17 := by
  have hw : ∑ i, cexW i ≠ 0 := by norm_num [cexW, Fin.sum_univ_four]
  have hD : wCov cexW cexY₀ cexY₀ * wCov cexW cexδ cexδ - wCov cexW cexY₀ cexδ ^ 2 ≠ 0 := by
    norm_num [wCov, wCross, wMean, cexW, cexY₀, cexδ, Fin.sum_univ_four]
  constructor
  · rw [geoDesign, inv_wlsGram_interceptDesign_two_two _ _ _ hw hD]
    norm_num [wCov, wCross, wMean, cexW, cexY₀, cexδ, Fin.sum_univ_four]
  · norm_num [eq4Var, rhoSq, wCross, uMean, cexW, cexY₀, cexδ, Fin.sum_univ_four]

/-- **Equation (8) as printed fails.** Centering removes the mean of the errors: with one geo,
`y₀ = δ = 0`, `β = 0` and `ε = 1`, the centered response is `0`, not `ε = 1`. -/
theorem eq8_counterexample :
    ¬ ∀ (y₁ y₀ δ ε : Fin 1 → ℝ) (β₀ β₁ β₂ : ℝ),
      (∀ i, y₁ i = β₀ + β₁ * y₀ i + β₂ * δ i + ε i) →
      ∀ i, y₁ i - uMean y₁ = β₁ * (y₀ i - uMean y₀) + β₂ * (δ i - uMean δ) + ε i := by
  intro h
  have := h (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 0 0 0 (fun _ ↦ by ring) 0
  norm_num [uMean] at this

end ExperimentLib.VaverKoehler
