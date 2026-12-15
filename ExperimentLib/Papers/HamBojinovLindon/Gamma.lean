/-
The truncated gamma mixing density of Theorem 3.2 of Ham, Lindon, Tingley and Bojinov
(arXiv:2210.08639v4, Section 3.2 and Appendix D):
`f(λ) = δ^δ e^{−δ(1−λ)} (1 − λ)^{δ−1}/(Γ(δ) − Γ(δ, δ))` on `(0, 1)`.

* `gammaLower δ = ∫_0^δ e^{−v} v^{δ−1} dv`, the lower incomplete gamma function `γ(δ, δ)`. By the
  definition of the upper incomplete gamma function, `Γ(δ) − Γ(δ, δ) = γ(δ, δ)`; Mathlib has `Γ`
  but not `Γ(·, ·)`, so the normalizer is kept as this integral. `gammaLower_pos`: it is positive.
* `integral_gammaDensity`: `∫_0^1 f = 1` (substitute `u = 1 − λ`, then `v = δu`), so `f` is a
  probability density on `(0, 1)` for every `δ > 0`.
* `gammaDensity_mul_exp`: for `λ ∈ (0, 1)`,
  `f(λ) exp(λA + ψ(λ)B) = (δ^δ e^{−δ}/γ(δ,δ)) e^{λ(A + B + δ)} (1 − λ)^{B + δ − 1}`, Appendix D's
  integrand identity. Its integral over `(0, 1)` is `₁F₁(1; B + δ + 1; A + B + δ)/(B + δ)` by
  Euler's integral for Kummer's function (checked by hand; Mathlib has no `₁F₁`).
* `gammaWeight δ`: `f` extended by zero outside `(0, 1)`; measurable, nonnegative, integral `1`.
-/
module

public import ExperimentLib.Probability.FanGramaLiu
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

open MeasureTheory Set Real

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

/-- `γ(δ, δ) = ∫_0^δ e^{−v} v^{δ−1} dv`, the paper's `Γ(δ) − Γ(δ, δ)`. -/
noncomputable def gammaLower (δ : ℝ) : ℝ := ∫ v in (0 : ℝ)..δ, Real.exp (-v) * v ^ (δ - 1)

lemma intervalIntegrable_gammaKernel {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    IntervalIntegrable (fun v => Real.exp (-v) * v ^ (δ - 1)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < δ - 1)).continuousOn_mul
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-v)).continuousOn

lemma gammaLower_pos {δ : ℝ} (hδ : 0 < δ) : 0 < gammaLower δ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_gammaKernel hδ 0 δ)
    (fun _ hv => mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv.1 _)) hδ

/-- The truncated gamma density `f(λ) = δ^δ e^{−δ(1−λ)}(1 − λ)^{δ−1}/γ(δ, δ)`. -/
noncomputable def gammaDensity (δ l : ℝ) : ℝ :=
  δ ^ δ * Real.exp (-(δ * (1 - l))) * (1 - l) ^ (δ - 1) / gammaLower δ

lemma gammaDensity_pos {δ l : ℝ} (hδ : 0 < δ) (hl : l < 1) : 0 < gammaDensity δ l := by
  have h1 : 0 < 1 - l := by linarith
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hδ _) (Real.exp_pos _))
    (Real.rpow_pos_of_pos h1 _)) (gammaLower_pos hδ)

lemma intervalIntegrable_gammaDensity {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (gammaDensity δ) volume 0 1 := by
  have h1 : IntervalIntegrable (fun l : ℝ => (1 - l) ^ (δ - 1)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
      (by linarith : -1 < δ - 1)).comp_sub_left 1
    simpa using this
  have hfun : gammaDensity δ = fun l =>
      (δ ^ δ * Real.exp (-(δ * (1 - l))) / gammaLower δ) * (1 - l) ^ (δ - 1) := by
    funext l
    unfold gammaDensity
    ring
  rw [hfun]
  exact h1.continuousOn_mul (by fun_prop : Continuous fun l : ℝ =>
    δ ^ δ * Real.exp (-(δ * (1 - l))) / gammaLower δ).continuousOn

lemma integrableOn_gammaDensity {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (gammaDensity δ) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_gammaDensity hδ)

/-- **The mixing density is normalized:** `∫_0^1 f(λ) dλ = 1`. -/
theorem integral_gammaDensity {δ : ℝ} (hδ : 0 < δ) :
    ∫ l in Ioo (0 : ℝ) 1, gammaDensity δ l = 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hγ := gammaLower_pos hδ
  have hfun : gammaDensity δ = fun l =>
      (δ ^ δ / gammaLower δ) * (Real.exp (-(δ * (1 - l))) * (1 - l) ^ (δ - 1)) := by
    funext l
    unfold gammaDensity
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hsub : ∫ l in (0 : ℝ)..1, Real.exp (-(δ * (1 - l))) * (1 - l) ^ (δ - 1) =
      ∫ u in (0 : ℝ)..1, Real.exp (-(δ * u)) * u ^ (δ - 1) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun u => Real.exp (-(δ * u)) * u ^ (δ - 1)) (a := 0) (b := 1) 1
    simpa using this
  rw [hsub]
  have hδ1 : δ ^ (1 - δ) * δ ^ (δ - 1) = 1 := by
    rw [← Real.rpow_add hδ]
    simp
  have hpt : EqOn (fun u => Real.exp (-(δ * u)) * u ^ (δ - 1))
      (fun u => δ ^ (1 - δ) * (Real.exp (-(δ * u)) * (δ * u) ^ (δ - 1))) (uIcc 0 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only
    rw [Real.mul_rpow hδ.le hu.1]
    calc Real.exp (-(δ * u)) * u ^ (δ - 1)
        = (δ ^ (1 - δ) * δ ^ (δ - 1)) * (Real.exp (-(δ * u)) * u ^ (δ - 1)) := by
          rw [hδ1, one_mul]
      _ = _ := by ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun v => Real.exp (-v) * v ^ (δ - 1)) (a := 0) (b := 1) hδ.ne'
  simp only [mul_zero, mul_one] at hcomp
  rw [hcomp, smul_eq_mul]
  change δ ^ δ / gammaLower δ * (δ ^ (1 - δ) * (δ⁻¹ * gammaLower δ)) = 1
  have hδδ : δ ^ δ * δ ^ (1 - δ) = δ := by
    rw [← Real.rpow_add hδ]
    simp
  calc δ ^ δ / gammaLower δ * (δ ^ (1 - δ) * (δ⁻¹ * gammaLower δ))
      = (δ ^ δ * δ ^ (1 - δ)) * δ⁻¹ * (gammaLower δ / gammaLower δ) := by ring
    _ = 1 := by rw [hδδ, div_self hγ.ne', mul_inv_cancel₀ hδ.ne', one_mul]

/-- **Appendix D's integrand identity.** For `λ < 1`,
`f(λ) exp(λA + ψ(λ)B) = (δ^δ e^{−δ}/γ(δ,δ)) e^{λ(A + B + δ)} (1 − λ)^{B + δ − 1}`. -/
lemma gammaDensity_mul_exp {δ A B l : ℝ} (hl : l < 1) :
    gammaDensity δ l * Real.exp (l * A + fanPsi l * B) =
      δ ^ δ * Real.exp (-δ) / gammaLower δ *
        (Real.exp (l * (A + B + δ)) * (1 - l) ^ (B + δ - 1)) := by
  have h1 : 0 < 1 - l := by linarith
  have hB : (1 - l) ^ (B + δ - 1) = (1 - l) ^ B * (1 - l) ^ (δ - 1) := by
    rw [← Real.rpow_add h1]
    ring_nf
  have hψ : Real.exp (l * A + fanPsi l * B) = Real.exp (l * A + l * B) * (1 - l) ^ B := by
    rw [Real.rpow_def_of_pos h1, ← Real.exp_add, fanPsi]
    ring_nf
  have he : Real.exp (-(δ * (1 - l))) * Real.exp (l * A + l * B) =
      Real.exp (-δ) * Real.exp (l * (A + B + δ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hB, hψ, gammaDensity]
  calc δ ^ δ * Real.exp (-(δ * (1 - l))) * (1 - l) ^ (δ - 1) / gammaLower δ *
        (Real.exp (l * A + l * B) * (1 - l) ^ B)
      = δ ^ δ * (Real.exp (-(δ * (1 - l))) * Real.exp (l * A + l * B)) *
          ((1 - l) ^ B * (1 - l) ^ (δ - 1)) / gammaLower δ := by ring
    _ = δ ^ δ * (Real.exp (-δ) * Real.exp (l * (A + B + δ))) *
          ((1 - l) ^ B * (1 - l) ^ (δ - 1)) / gammaLower δ := by rw [he]
    _ = _ := by ring

/-- The density extended by zero outside `(0, 1)`. -/
noncomputable def gammaWeight (δ : ℝ) : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (gammaDensity δ)

lemma gammaWeight_nonneg {δ : ℝ} (hδ : 0 < δ) (l : ℝ) : 0 ≤ gammaWeight δ l := by
  unfold gammaWeight
  by_cases hl : l ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hl]; exact (gammaDensity_pos hδ hl.2).le
  · rw [indicator_of_notMem hl]

lemma measurable_gammaDensity (δ : ℝ) : Measurable (gammaDensity δ) := by
  unfold gammaDensity
  fun_prop

lemma measurable_gammaWeight (δ : ℝ) : Measurable (gammaWeight δ) :=
  (measurable_gammaDensity δ).indicator measurableSet_Ioo

lemma integrable_gammaWeight {δ : ℝ} (hδ : 0 < δ) : Integrable (gammaWeight δ) :=
  (integrableOn_gammaDensity hδ).integrable_indicator measurableSet_Ioo

lemma integral_gammaWeight {δ : ℝ} (hδ : 0 < δ) : ∫ l, gammaWeight δ l = 1 := by
  rw [gammaWeight, integral_indicator measurableSet_Ioo]
  exact integral_gammaDensity hδ

end HamBojinovLindon
end ExperimentLib
