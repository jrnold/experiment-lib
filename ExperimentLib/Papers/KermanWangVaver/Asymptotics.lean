module

public import ExperimentLib.Papers.KermanWangVaver.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kerman, Wang, and Vaver (2017): the scale of iROAS as the periods change

Sections 9.3 to 9.5 of [kerman2017] study the scale (8) of the posterior of iROAS as the pretest
length `n`, the test length `T`, and the cooldown length change. With `V = (X'X)⁻¹` in the
closed form of Equation (9), `v_α + 2 a v_{αβ} + v_β a² = (1/n)(1 + (a - x̄_n)²/Var(x))`
(`quadForm_inv_gram_simpleDesign`), which drives every result here.

## Main results

* `eq10_identity`: Equation (10) with its `O(1/n)` term explicit.
* `eq10_excess_le`: at fixed `T` and `s`, the scale exceeds its floor `s/(c̄ √T)` by `O(1/n)`.
* `eq11_tendsto`, `eq8_antitone_T`: Equation (11), and the scale decreases in `T`.
* `eq12_identity`, `eq12_div_T_tendsto`, `eq12_not_sqrt_rate`: Equation (12) grows like `T`, not
  like `√T` as the paper says.

## References

* [kerman2017], Appendix 9.3 to 9.5.
-/

@[expose] public section

open Filter Topology Finset Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.KermanWangVaver

/-- `√(a + b) - √a ≤ b / (2 √a)` for `a > 0`, `b ≥ 0`. -/
theorem sqrt_add_sub_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) - Real.sqrt a ≤ b / (2 * Real.sqrt a) := by
  have hv : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hu : Real.sqrt a ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have hprod : (Real.sqrt (a + b) - Real.sqrt a) * (Real.sqrt (a + b) + Real.sqrt a) = b := by
    have h1 := Real.sq_sqrt (show 0 ≤ a + b by linarith)
    have h2 := Real.sq_sqrt ha.le
    nlinarith
  have hpos : 0 < Real.sqrt (a + b) + Real.sqrt a := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

variable {ι : Type*} [Fintype ι]

/-- `V = (X'X)⁻¹` for the pretest series `x`. -/
noncomputable abbrev pretestV (x : ι → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((simpleDesign x)ᵀ * simpleDesign x)⁻¹

/-- `v_α + 2 a v_{αβ} + v_β a² = (1/n)(1 + (a - x̄_n)²/Var(x))`. -/
theorem tbrQuad_pretestV (x : ι → ℝ) (hn : Fintype.card ι ≠ 0) (hv : sVar x ≠ 0) (a : ℝ) :
    tbrQuad (pretestV x) a = (1 / Fintype.card ι) * (1 + (a - sMean x) ^ 2 / sVar x) :=
  quadForm_inv_gram_simpleDesign x hn hv a

/-- The quadratic form is at least `1/n`, so it is positive. -/
theorem tbrQuad_pretestV_pos (x : ι → ℝ) (hn : Fintype.card ι ≠ 0) (hv : 0 < sVar x)
    (a : ℝ) : 0 < tbrQuad (pretestV x) a := by
  rw [tbrQuad_pretestV x hn hv.ne' a]
  have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  positivity

/-- **Equation (10).** The scale (8) is
`s/(c̄ √T) (1 + (T/n)(1 + (x̄_T - x̄_n)²/Var(x)))^{1/2}`, the paper's `(1 + O(1/n))^{1/2}` with
the `O(1/n)` term written out. -/
theorem eq10_identity (x : ι → ℝ) (hn : Fintype.card ι ≠ 0) (hv : sVar x ≠ 0)
    (s cbar T a : ℝ) (hT : 0 < T) :
    scaleIROAS (pretestV x) s cbar T a =
      s / (cbar * Real.sqrt T) *
        Real.sqrt (1 + T / Fintype.card ι * (1 + (a - sMean x) ^ 2 / sVar x)) := by
  rw [scaleIROAS, tbrQuad_pretestV x hn hv a]
  have h : 1 / Fintype.card ι * (1 + (a - sMean x) ^ 2 / sVar x) + 1 / T =
      T⁻¹ * (1 + T / Fintype.card ι * (1 + (a - sMean x) ^ 2 / sVar x)) := by
    field_simp
    ring
  rw [h, Real.sqrt_mul (inv_nonneg.mpr hT.le), Real.sqrt_inv]
  ring

/-- **Equation (10), the rate.** At fixed `s ≥ 0`, `c̄ > 0`, and `T > 0`, the scale (8) exceeds
its floor `s/(c̄ √T)` by at most `(s/c̄) √T (1 + (x̄_T - x̄_n)²/Var(x)) / (2n)`: a `1/n` rate. -/
theorem eq10_excess_le (x : ι → ℝ) (hn : Fintype.card ι ≠ 0) (hv : 0 < sVar x)
    (s cbar T a : ℝ) (hs : 0 ≤ s) (hc : 0 < cbar) (hT : 0 < T) :
    scaleIROAS (pretestV x) s cbar T a - s / (cbar * Real.sqrt T) ≤
      s / cbar * Real.sqrt T * ((1 + (a - sMean x) ^ 2 / sVar x) / (2 * Fintype.card ι)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hQ : 0 ≤ tbrQuad (pretestV x) a := (tbrQuad_pretestV_pos x hn hv a).le
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have key := sqrt_add_sub_sqrt_le (inv_pos.mpr hT) hQ
  rw [Real.sqrt_inv] at key
  have hfloor : s / (cbar * Real.sqrt T) = s / cbar * (Real.sqrt T)⁻¹ := by
    field_simp
  rw [scaleIROAS, hfloor, ← mul_sub, one_div, add_comm]
  calc s / cbar * (Real.sqrt (T⁻¹ + tbrQuad (pretestV x) a) - (Real.sqrt T)⁻¹)
      ≤ s / cbar * (tbrQuad (pretestV x) a / (2 * (Real.sqrt T)⁻¹)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg hs hc.le)
    _ = _ := by
        rw [tbrQuad_pretestV x hn hv.ne' a]
        field_simp

/-- **Section 9.4.** At fixed `s`, `c̄` and `x̄_T`, the scale (8) decreases as `T` grows. -/
theorem eq8_antitone_T (V : Matrix (Fin 2) (Fin 2) ℝ) (s cbar a : ℝ) (hsc : 0 ≤ s / cbar)
    {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) :
    scaleIROAS V s cbar T₂ a ≤ scaleIROAS V s cbar T₁ a := by
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hsc
  gcongr

/-- **Equation (11).** If `x̄_T → x̄`, the scale (8) tends to
`(s/c̄)(v_α + 2 x̄ v_{αβ} + v_β x̄²)^{1/2}` as `T → ∞`. -/
theorem eq11_tendsto (V : Matrix (Fin 2) (Fin 2) ℝ) (s cbar : ℝ) {xbar : ℕ → ℝ} {L : ℝ}
    (h : Tendsto xbar atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ scaleIROAS V s cbar T (xbar T)) atTop
      (𝓝 (s / cbar * Real.sqrt (tbrQuad V L))) := by
  have hq : Tendsto (fun T : ℕ ↦ tbrQuad V (xbar T) + 1 / (T : ℝ)) atTop
      (𝓝 (tbrQuad V L + 0)) := by
    refine Tendsto.add ?_ tendsto_one_div_atTop_nhds_zero_nat
    simp only [tbrQuad]
    exact ((tendsto_const_nhds.add ((tendsto_const_nhds.mul h).mul tendsto_const_nhds)).add
      (tendsto_const_nhds.mul (h.pow 2)))
  rw [add_zero] at hq
  exact (Real.continuous_sqrt.tendsto _ |>.comp hq).const_mul _

/-- **Equation (12).** The scale (8) with `c̄ = C/T`. -/
noncomputable def scale12 (V : Matrix (Fin 2) (Fin 2) ℝ) (s C T a : ℝ) : ℝ :=
  s * T / C * Real.sqrt (tbrQuad V a + 1 / T)

/-- **Equation (12).** Replacing `c̄` by `C/T` in (8) gives (12). -/
theorem eq12_eq_scaleIROAS (V : Matrix (Fin 2) (Fin 2) ℝ) (s C T a : ℝ) :
    scaleIROAS V s (C / T) T a = scale12 V s C T a := by
  rw [scaleIROAS, scale12, div_div_eq_mul_div]

/-- (12) equals `(s √T / C)(1 + T (v_α + 2 x̄_T v_{αβ} + v_β x̄_T²))^{1/2}`. -/
theorem eq12_identity (V : Matrix (Fin 2) (Fin 2) ℝ) (s C T a : ℝ) (hT : 0 < T) :
    scale12 V s C T a = s * Real.sqrt T / C * Real.sqrt (1 + T * tbrQuad V a) := by
  have h : tbrQuad V a + 1 / T = T⁻¹ * (1 + T * tbrQuad V a) := by
    field_simp
    ring
  rw [scale12, h, Real.sqrt_mul (inv_nonneg.mpr hT.le), Real.sqrt_inv,
    show s * T / C * ((Real.sqrt T)⁻¹ * Real.sqrt (1 + T * tbrQuad V a)) =
      s * (T / Real.sqrt T) / C * Real.sqrt (1 + T * tbrQuad V a) by ring, Real.div_sqrt]

/-- **Equation (12): the growth is linear.** If `x̄_T → x̄`, then (12)/`T` tends to
`(s/C)(v_α + 2 x̄ v_{αβ} + v_β x̄²)^{1/2}`. -/
theorem eq12_div_T_tendsto (V : Matrix (Fin 2) (Fin 2) ℝ) (s C : ℝ) {xbar : ℕ → ℝ} {L : ℝ}
    (h : Tendsto xbar atTop (𝓝 L)) :
    Tendsto (fun T : ℕ ↦ scale12 V s C T (xbar T) / T) atTop
      (𝓝 (s / C * Real.sqrt (tbrQuad V L))) := by
  refine (eq11_tendsto V s C h).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  rw [scaleIROAS, scale12]
  field_simp

/-- **Equation (12): not a `√T` rate.** If `x̄_T → x̄` with `v_α + 2 x̄ v_{αβ} + v_β x̄² > 0`
(always true for `V = (X'X)⁻¹`, `tbrQuad_pretestV_pos`) and `s, C > 0`, then (12)/`√T` tends to
infinity, so (12) does not grow proportionally to `√T`. -/
theorem eq12_not_sqrt_rate (V : Matrix (Fin 2) (Fin 2) ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {xbar : ℕ → ℝ} {L : ℝ} (h : Tendsto xbar atTop (𝓝 L)) (hQ : 0 < tbrQuad V L) :
    Tendsto (fun T : ℕ ↦ scale12 V s C T (xbar T) / Real.sqrt T) atTop atTop := by
  have hq : Tendsto (fun T : ℕ ↦ tbrQuad V (xbar T)) atTop (𝓝 (tbrQuad V L)) := by
    simp only [tbrQuad]
    exact ((tendsto_const_nhds.add ((tendsto_const_nhds.mul h).mul tendsto_const_nhds)).add
      (tendsto_const_nhds.mul (h.pow 2)))
  have hev : ∀ᶠ T : ℕ in atTop, tbrQuad V L / 2 < tbrQuad V (xbar T) :=
    hq.eventually (lt_mem_nhds (by linarith))
  have hlow : Tendsto (fun T : ℕ ↦ s / C * Real.sqrt (tbrQuad V L / 2) * Real.sqrt T) atTop
      atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [hev, eventually_ne_atTop 0] with T hTq hT0
  have hT : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hmono : Real.sqrt (tbrQuad V L / 2) ≤ Real.sqrt (tbrQuad V (xbar T) + 1 / T) :=
    Real.sqrt_le_sqrt (by have : 0 < 1 / (T : ℝ) := by positivity
                          linarith)
  have hval : scale12 V s C T (xbar T) / Real.sqrt T =
      s / C * Real.sqrt (tbrQuad V (xbar T) + 1 / T) * Real.sqrt T := by
    rw [scale12, show s * T / C * Real.sqrt (tbrQuad V (xbar T) + 1 / T) / Real.sqrt T =
      s / C * Real.sqrt (tbrQuad V (xbar T) + 1 / T) * (T / Real.sqrt T) by ring, Real.div_sqrt]
  rw [hval]
  have hsc : 0 ≤ s / C := by positivity
  gcongr

/-- **Equation (12): no finite `√T` limit.** Under `eq12_not_sqrt_rate`, (12)/`√T` has no limit
in `ℝ`. -/
theorem eq12_no_sqrt_limit (V : Matrix (Fin 2) (Fin 2) ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {xbar : ℕ → ℝ} {L : ℝ} (h : Tendsto xbar atTop (𝓝 L)) (hQ : 0 < tbrQuad V L) :
    ¬ ∃ k : ℝ, Tendsto (fun T : ℕ ↦ scale12 V s C T (xbar T) / Real.sqrt T) atTop (𝓝 k) :=
  fun ⟨k, hk⟩ ↦ not_tendsto_nhds_of_tendsto_atTop (eq12_not_sqrt_rate V hs hC h hQ) k hk

end ExperimentLib.KermanWangVaver
