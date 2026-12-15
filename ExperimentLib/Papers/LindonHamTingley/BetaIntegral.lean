/-
Theorem 4.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5) from the likelihood, for one
tested coefficient (`d = 1`).

The design `X : ℝ^p → V` is any injective linear map into an inner product space (`V = ℝⁿ` in
the paper), `Y, Z ∈ V`, and the residuals `ry = (I - P_X)Y`, `rz = Z̃ = (I - P_X)Z` are given by
`IsResidual`. The marginal likelihoods integrate the Gaussian likelihood
`(2πt)^{-n/2} exp(-‖Y - Xβ - δZ‖²/(2t))` over `β` (flat), `δ` (`N(0, t/φ)` under the
alternative, `δ = 0` under the null) and `t = σ²` (right-Haar `1/t`), in that order (eq. (41)).

* `gaussConst_pos`: `C_X = ∫ exp(-‖Xu‖²/2) du` is finite and positive for injective `X`.
* `integral_beta`: `∫ exp(-‖Xb - Xβ‖²/(2t)) dβ = t^{p/2} C_X` (translation and scaling).
* `margAlt_div_margNull_eq_bayesFactor` (**Theorem 4.1, eq. (9)**, `d = 1`): the ratio of the
  marginal likelihoods is `bayesFactor φ ‖Z̃‖² ν ξ̂` with `ν = n - p - 1` and `ξ̂ = δ̂/s`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.ClosedForm
public import ExperimentLib.Papers.LindonHamTingley.Decomposition
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory Real Set
open scoped InnerProductSpace NNReal

namespace ExperimentLib
namespace LindonHamTingley

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {p : ℕ}

/-- `C_X = ∫ exp(-‖Xu‖²/2) du`. -/
noncomputable def gaussConst (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) : ℝ :=
  ∫ u, exp (-‖X u‖ ^ 2 / 2)

/-- `C_X` is positive for an injective design. -/
theorem gaussConst_pos (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) (hX : LinearMap.ker X = ⊥) :
    0 < gaussConst X := by
  obtain ⟨K, hK, hX'⟩ := X.exists_antilipschitzWith hX
  have hK' : (0 : ℝ) < K := hK
  have hb : ∀ u, ‖u‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖X u‖ ^ 2 := by
    intro u
    have h := hX'.le_mul_dist u 0
    simp only [dist_zero_right, map_zero] at h
    have h0 : 0 ≤ ‖u‖ := norm_nonneg _
    nlinarith
  have hc : 0 < 1 / (2 * (K : ℝ) ^ 2) := by positivity
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin p) =>
      exp (-(1 / (2 * (K : ℝ) ^ 2)) * ‖u‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
    positivity
  have hXc : Continuous X := X.continuous_of_finiteDimensional
  have hint2 : Integrable (fun u => exp (-‖X u‖ ^ 2 / 2)) := by
    refine hint.mono' (by fun_prop : Continuous fun u => exp (-‖X u‖ ^ 2 / 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    have h2 : ‖u‖ ^ 2 / (2 * (K : ℝ) ^ 2) ≤ ‖X u‖ ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hb u]
    have h1 : -(1 / (2 * (K : ℝ) ^ 2)) * ‖u‖ ^ 2 = -(‖u‖ ^ 2 / (2 * (K : ℝ) ^ 2)) := by ring
    rw [h1]
    linarith
  exact integral_exp_pos hint2

/-- **The `β`-integral**: `∫ exp(-‖Xb - Xβ‖²/(2t)) dβ = t^{p/2} C_X`. -/
theorem integral_beta (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) (b : EuclideanSpace ℝ (Fin p))
    {t : ℝ} (ht : 0 < t) :
    ∫ β, exp (-‖X b - X β‖ ^ 2 / (2 * t)) = t ^ ((p : ℝ) / 2) * gaussConst X := by
  have hsym : ∀ β, ‖X b - X β‖ = ‖X (β - b)‖ := by
    intro β
    rw [map_sub, norm_sub_rev]
  simp_rw [hsym]
  rw [integral_sub_right_eq_self (μ := volume) (fun β => exp (-‖X β‖ ^ 2 / (2 * t))) b]
  have h2 := Measure.integral_comp_smul (μ := volume) (fun β => exp (-‖X β‖ ^ 2 / (2 * t))) (√t)
  have hpt : ∀ u : EuclideanSpace ℝ (Fin p),
      exp (-‖X (√t • u)‖ ^ 2 / (2 * t)) = exp (-‖X u‖ ^ 2 / 2) := by
    intro u
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg t), mul_pow,
      sq_sqrt ht.le]
    congr 1
    field_simp
  simp only [hpt, finrank_euclideanSpace_fin] at h2
  have hs : 0 < √t ^ p := by positivity
  have hr : t ^ ((p : ℝ) / 2) = √t ^ p := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht.le]
    ring_nf
  unfold gaussConst
  rw [h2, smul_eq_mul, abs_of_pos (inv_pos.2 hs), hr, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul]

/-- The likelihood of the linear model (7) with one tested coefficient. -/
noncomputable def lmLikelihood (n : ℝ) (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) (Y Z : V)
    (β : EuclideanSpace ℝ (Fin p)) (δ t : ℝ) : ℝ :=
  (2 * π * t) ^ (-n / 2) * exp (-‖Y - X β - δ • Z‖ ^ 2 / (2 * t))

/-- The alternative's marginal likelihood (eq. (41)): flat prior on `β`, `N(0, t/φ)` on `δ`,
right-Haar `1/t` on `t = σ²`. -/
noncomputable def margAlt (n φ : ℝ) (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) (Y Z : V) : ℝ :=
  ∫ t in Ioi 0, (∫ δ, (∫ β, lmLikelihood n X Y Z β δ t) * priorDens φ t δ) * t⁻¹

/-- The null's marginal likelihood (`δ = 0`). -/
noncomputable def margNull (n : ℝ) (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) (Y Z : V) : ℝ :=
  ∫ t in Ioi 0, (∫ β, lmLikelihood n X Y Z β 0 t) * t⁻¹

/-- The likelihood integrated over `β`. -/
lemma integral_lmLikelihood (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V) {Y Z ry rz : V}
    (hY : IsResidual (LinearMap.range X) Y ry) (hZ : IsResidual (LinearMap.range X) Z rz)
    (hrz : rz ≠ 0) (n : ℝ) {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    ∫ β, lmLikelihood n X Y Z β δ t = (2 * π) ^ (-n / 2) * gaussConst X *
      (t ^ (-((n - p - 1) + 1) / 2) * exp (-(‖rz‖ ^ 2 * (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 - δ) ^ 2 +
        ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) / (2 * t))) := by
  obtain ⟨b, hb⟩ := LinearMap.mem_range.1
    ((LinearMap.range X).sub_mem hY.1 ((LinearMap.range X).smul_mem δ hZ.1))
  have hpt : ∀ β, lmLikelihood n X Y Z β δ t =
      ((2 * π * t) ^ (-n / 2) * exp (-(‖rz‖ ^ 2 * (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 - δ) ^ 2 +
        ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) / (2 * t))) *
        exp (-‖X b - X β‖ ^ 2 / (2 * t)) := by
    intro β
    unfold lmLikelihood
    rw [norm_sub_sub_smul_sq_eq hY hZ hrz (LinearMap.mem_range_self X β) δ, ← hb,
      mul_assoc ((2 * π * t) ^ (-n / 2)), ← exp_add]
    congr 2
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_beta X b ht, mul_rpow (by positivity) ht.le]
  have hr : t ^ (-n / 2) * t ^ ((p : ℝ) / 2) = t ^ (-((n - p - 1) + 1) / 2) := by
    rw [← rpow_add ht]
    congr 1
    ring
  rw [← hr]
  ring

/-- **Theorem 4.1, eq. (9), `d = 1`, from the likelihood.** For an injective design `X`, the ratio
of the marginal likelihoods is the closed form `bayesFactor φ m ν ξ̂` with `m = ‖Z̃‖²`,
`ν = n - p - 1`, `δ̂ = ⟪ry, Z̃⟫/m`, `s² = ‖(I - P_W)Y‖²/ν` and `ξ̂ = δ̂/s`. -/
theorem margAlt_div_margNull_eq_bayesFactor (X : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] V)
    (hX : LinearMap.ker X = ⊥)
    {Y Z ry rz : V} (hY : IsResidual (LinearMap.range X) Y ry)
    (hZ : IsResidual (LinearMap.range X) Z rz) (hrz : rz ≠ 0) {n φ : ℝ} (hφ : 0 < φ)
    (hν : 0 < n - p - 1) (hrss : 0 < ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) :
    margAlt n φ X Y Z / margNull n X Y Z =
      bayesFactor φ (‖rz‖ ^ 2) (n - p - 1)
        ((⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) / √(‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2 / (n - p - 1))) := by
  have hm : 0 < ‖rz‖ ^ 2 := by
    have := norm_pos_iff.2 hrz
    positivity
  have hC : (2 * π) ^ (-n / 2) * gaussConst X ≠ 0 :=
    mul_ne_zero (rpow_pos_of_pos (by positivity) _).ne' (gaussConst_pos X hX).ne'
  have hnum : margAlt n φ X Y Z = ((2 * π) ^ (-n / 2) * gaussConst X) *
      bfNum φ (‖rz‖ ^ 2) (n - p - 1) (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2)
        (‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) := by
    unfold margAlt bfNum
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [integral_lmLikelihood X hY hZ hrz n ht]
    have hre : ∀ δ : ℝ, (2 * π) ^ (-n / 2) * gaussConst X *
        (t ^ (-((n - p - 1) + 1) / 2) * exp (-(‖rz‖ ^ 2 * (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 - δ) ^ 2 +
          ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) / (2 * t))) * priorDens φ t δ =
        (2 * π) ^ (-n / 2) * gaussConst X *
          (t ^ (-((n - p - 1) + 1) / 2) * exp (-(‖rz‖ ^ 2 * (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2 - δ) ^ 2 +
            ‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) / (2 * t)) * priorDens φ t δ) :=
      fun δ => by ring
    simp_rw [hre]
    rw [integral_const_mul]
    ring
  have hden : margNull n X Y Z = ((2 * π) ^ (-n / 2) * gaussConst X) *
      bfDen (‖rz‖ ^ 2) (n - p - 1) (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2)
        (‖ry - (⟪ry, rz⟫_ℝ / ‖rz‖ ^ 2) • rz‖ ^ 2) := by
    unfold margNull bfDen
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [integral_lmLikelihood X hY hZ hrz n ht, sub_zero]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hC, bf_closedForm hφ hm hν hrss]

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")]
alias thm_4_1_closedForm := margAlt_div_margNull_eq_bayesFactor

end ExperimentLib.LindonHamTingley
