module

public import ExperimentLib.Statistics.Regression.WeightedLeastSquares
public import Mathlib.Probability.Moments.Variance

/-!
# Kerman, Wang, and Vaver (2017): the simulation model of Section 5.1

Section 5.1 of [kerman2017] simulates geo `i` at time `t` as
`y_it = m_i (0.5 W_t + 0.5 Z_it)`, where the seasonal term `W_t` and the noise `Z_it` have mean
one and standard deviations `c_w` and `c_z`. It states `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`
and calls `c = (c_w² + c_z²)^{1/2}` the total coefficient of variation.

The correlation formula holds when `W_t`, `Z_it`, `Z_jt` are uncorrelated (`cor_y_eq`), but the
coefficient of variation of `y_it` is `c/2`, not `c` (`cv_y_eq_half`).

## Main results

* `mean_y_eq`, `variance_y_eq`, `cov_y_eq`: the moments of `y_it`.
* `cor_y_eq`: `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`.
* `cv_y_eq_half`: the coefficient of variation of `y_it` is `c/2`.

## References

* [kerman2017], Section 5.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.KermanWangVaver

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The simulated series of a geo with baseline `m`: `m (0.5 W + 0.5 Z)`. -/
def simY (m : ℝ) (W Z : Ω → ℝ) : Ω → ℝ := fun ω ↦ m * (0.5 * W ω + 0.5 * Z ω)

omit [IsProbabilityMeasure μ] in
/-- **Section 5.1.** `E y_it = m_i` when `E W_t = E Z_it = 1`. -/
theorem mean_y_eq (m : ℝ) {W Z : Ω → ℝ} (hW : Integrable W μ) (hZ : Integrable Z μ)
    (hW1 : ∫ ω, W ω ∂μ = 1) (hZ1 : ∫ ω, Z ω ∂μ = 1) :
    ∫ ω, simY m W Z ω ∂μ = m := by
  simp only [simY]
  rw [integral_const_mul, integral_add (hW.const_mul _) (hZ.const_mul _), integral_const_mul,
    integral_const_mul, hW1, hZ1]
  norm_num

/-- The covariances of the two simulated geos, from the covariance of a linear map. -/
theorem cov_simY {W Z₁ Z₂ : Ω → ℝ} (hW : MemLp W 2 μ) (hZ₁ : MemLp Z₁ 2 μ) (hZ₂ : MemLp Z₂ 2 μ)
    {cw2 cz2 : ℝ} (hWW : cov[W, W; μ] = cw2) (hZZ₁ : cov[Z₁, Z₁; μ] = cz2)
    (hZZ₂ : cov[Z₂, Z₂; μ] = cz2) (hWZ₁ : cov[W, Z₁; μ] = 0) (hWZ₂ : cov[W, Z₂; μ] = 0)
    (hZ₁₂ : cov[Z₁, Z₂; μ] = 0) (m₁ m₂ : ℝ) :
    cov[simY m₁ W Z₁, simY m₁ W Z₁; μ] = m₁ ^ 2 * (cw2 + cz2) / 4 ∧
      cov[simY m₂ W Z₂, simY m₂ W Z₂; μ] = m₂ ^ 2 * (cw2 + cz2) / 4 ∧
      cov[simY m₁ W Z₁, simY m₂ W Z₂; μ] = m₁ * m₂ * cw2 / 4 := by
  let U : Ω → Fin 3 → ℝ := fun ω ↦ ![W ω, Z₁ ω, Z₂ ω]
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![m₁ / 2, m₁ / 2, 0; m₂ / 2, 0, m₂ / 2]
  let S : Matrix (Fin 3) (Fin 3) ℝ := !![cw2, 0, 0; 0, cz2, 0; 0, 0, cz2]
  have hU : ∀ i, MemLp (fun ω ↦ U ω i) 2 μ := by
    intro i; fin_cases i
    · exact hW
    · exact hZ₁
    · exact hZ₂
  have hS : ∀ i i', cov[fun ω ↦ U ω i, fun ω ↦ U ω i'; μ] = S i i' := by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [U, S, hWW, hZZ₁, hZZ₂, hWZ₁, hWZ₂, hZ₁₂, covariance_comm Z₁ W,
        covariance_comm Z₂ W, covariance_comm Z₂ Z₁]
  have hY₁ : simY m₁ W Z₁ = fun ω ↦ (A *ᵥ U ω) 0 := by
    funext ω; simp [simY, A, U, mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hY₂ : simY m₂ W Z₂ = fun ω ↦ (A *ᵥ U ω) 1 := by
    funext ω; simp [simY, A, U, mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hY₁, hY₂, cov_mulVec_eq A S U hU hS, cov_mulVec_eq A S U hU hS,
    cov_mulVec_eq A S U hU hS]
  simp [A, S, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨by ring, by ring, by ring⟩

/-- **Section 5.1.** `Var(y_it) = m_i² (c_w² + c_z²)/4`, for uncorrelated `W_t` and `Z_it`. -/
theorem variance_y_eq {W Z : Ω → ℝ} (hW : MemLp W 2 μ) (hZ : MemLp Z 2 μ) {cw2 cz2 : ℝ}
    (hWW : cov[W, W; μ] = cw2) (hZZ : cov[Z, Z; μ] = cz2) (hWZ : cov[W, Z; μ] = 0) (m : ℝ) :
    Var[simY m W Z; μ] = m ^ 2 * (cw2 + cz2) / 4 := by
  let U : Ω → Fin 2 → ℝ := fun ω ↦ ![W ω, Z ω]
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![m / 2, m / 2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![cw2, 0; 0, cz2]
  have hU : ∀ i, MemLp (fun ω ↦ U ω i) 2 μ := by
    intro i; fin_cases i
    · exact hW
    · exact hZ
  have hS : ∀ i i', cov[fun ω ↦ U ω i, fun ω ↦ U ω i'; μ] = S i i' := by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [U, S, hWW, hZZ, hWZ, covariance_comm Z W]
  have hY : simY m W Z = fun ω ↦ (A *ᵥ U ω) 0 := by
    funext ω; simp [simY, A, U, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hm : AEMeasurable (simY m W Z) μ :=
    ((hW.const_mul 0.5).add (hZ.const_mul 0.5)).const_mul m |>.aestronglyMeasurable
      |>.aemeasurable
  rw [← covariance_self hm, hY, cov_mulVec_eq A S U hU hS]
  simp [A, S, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **Section 5.1.** `Cov(y_it, y_jt) = m_i m_j c_w²/4`. -/
theorem cov_y_eq {W Z₁ Z₂ : Ω → ℝ} (hW : MemLp W 2 μ) (hZ₁ : MemLp Z₁ 2 μ) (hZ₂ : MemLp Z₂ 2 μ)
    {cw2 cz2 : ℝ} (hWW : cov[W, W; μ] = cw2) (hZZ₁ : cov[Z₁, Z₁; μ] = cz2)
    (hZZ₂ : cov[Z₂, Z₂; μ] = cz2) (hWZ₁ : cov[W, Z₁; μ] = 0) (hWZ₂ : cov[W, Z₂; μ] = 0)
    (hZ₁₂ : cov[Z₁, Z₂; μ] = 0) (m₁ m₂ : ℝ) :
    cov[simY m₁ W Z₁, simY m₂ W Z₂; μ] = m₁ * m₂ * cw2 / 4 :=
  (cov_simY hW hZ₁ hZ₂ hWW hZZ₁ hZZ₂ hWZ₁ hWZ₂ hZ₁₂ m₁ m₂).2.2

/-- `√(m² c / 4) = m √c / 2` for `m ≥ 0`. -/
theorem sqrt_sq_mul_div_four {m c : ℝ} (hm : 0 ≤ m) :
    Real.sqrt (m ^ 2 * c / 4) = m * Real.sqrt c / 2 := by
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm, Real.sqrt_div' _ (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-- **Section 5.1, correlation.** `Cor(y_it, y_jt) = c_w²/(c_w² + c_z²)`, when `W_t`, `Z_it`,
`Z_jt` are pairwise uncorrelated (not stated in the paper). -/
theorem cor_y_eq {W Z₁ Z₂ : Ω → ℝ} (hW : MemLp W 2 μ) (hZ₁ : MemLp Z₁ 2 μ) (hZ₂ : MemLp Z₂ 2 μ)
    {cw cz : ℝ} (hWW : cov[W, W; μ] = cw ^ 2) (hZZ₁ : cov[Z₁, Z₁; μ] = cz ^ 2)
    (hZZ₂ : cov[Z₂, Z₂; μ] = cz ^ 2) (hWZ₁ : cov[W, Z₁; μ] = 0) (hWZ₂ : cov[W, Z₂; μ] = 0)
    (hZ₁₂ : cov[Z₁, Z₂; μ] = 0) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hc : 0 < cw ^ 2 + cz ^ 2) :
    cov[simY m₁ W Z₁, simY m₂ W Z₂; μ] /
        (Real.sqrt (cov[simY m₁ W Z₁, simY m₁ W Z₁; μ]) *
          Real.sqrt (cov[simY m₂ W Z₂, simY m₂ W Z₂; μ])) =
      cw ^ 2 / (cw ^ 2 + cz ^ 2) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := cov_simY hW hZ₁ hZ₂ hWW hZZ₁ hZZ₂ hWZ₁ hWZ₂ hZ₁₂ m₁ m₂
  rw [h₁, h₂, h₁₂, sqrt_sq_mul_div_four hm₁.le, sqrt_sq_mul_div_four hm₂.le]
  have hs : Real.sqrt (cw ^ 2 + cz ^ 2) ^ 2 = cw ^ 2 + cz ^ 2 := Real.sq_sqrt hc.le
  have hs0 : Real.sqrt (cw ^ 2 + cz ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  field_simp
  rw [hs]
  ring

/-- **Section 5.1, coefficient of variation.** The coefficient of variation of
`y_it = m_i (0.5 W_t + 0.5 Z_it)` is `c/2` with `c = (c_w² + c_z²)^{1/2}`, so it differs from
`c`, the "total coefficient of variation", whenever `c > 0`. -/
theorem cv_y_eq_half {W Z : Ω → ℝ} (hW : MemLp W 2 μ) (hZ : MemLp Z 2 μ) {cw cz : ℝ}
    (hW1 : ∫ ω, W ω ∂μ = 1) (hZ1 : ∫ ω, Z ω ∂μ = 1) (hWW : cov[W, W; μ] = cw ^ 2)
    (hZZ : cov[Z, Z; μ] = cz ^ 2) (hWZ : cov[W, Z; μ] = 0) {m : ℝ} (hm : 0 < m) :
    Real.sqrt (Var[simY m W Z; μ]) / ∫ ω, simY m W Z ω ∂μ =
        Real.sqrt (cw ^ 2 + cz ^ 2) / 2 ∧
      (0 < cw ^ 2 + cz ^ 2 →
        Real.sqrt (Var[simY m W Z; μ]) / ∫ ω, simY m W Z ω ∂μ ≠
          Real.sqrt (cw ^ 2 + cz ^ 2)) := by
  have hcv : Real.sqrt (Var[simY m W Z; μ]) / ∫ ω, simY m W Z ω ∂μ =
      Real.sqrt (cw ^ 2 + cz ^ 2) / 2 := by
    rw [variance_y_eq hW hZ hWW hZZ hWZ m,
      mean_y_eq m (hW.integrable one_le_two) (hZ.integrable one_le_two) hW1 hZ1,
      sqrt_sq_mul_div_four hm.le]
    field_simp
  refine ⟨hcv, fun hc ↦ ?_⟩
  rw [hcv]
  have : 0 < Real.sqrt (cw ^ 2 + cz ^ 2) := Real.sqrt_pos.mpr hc
  linarith

/-- **Section 5.1.** With `ρ = c_w²/(c_w² + c_z²)` and `c² = c_w² + c_z²`,
`c_w² = ρ c²` and `c_z² = (1 - ρ) c²`. -/
theorem rho_mul_csq {cw2 cz2 : ℝ} (hc : cw2 + cz2 ≠ 0) :
    cw2 = cw2 / (cw2 + cz2) * (cw2 + cz2) ∧ cz2 = (1 - cw2 / (cw2 + cz2)) * (cw2 + cz2) := by
  refine ⟨by field_simp, ?_⟩
  field_simp
  ring

end ExperimentLib.KermanWangVaver
