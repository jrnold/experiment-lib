module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Normal likelihood ratios and their normal mixture in closed form

The likelihood ratio of `n` iid `N(θ, σ²)` observations against `N(θ₀, σ²)`, and its integral
against a normal prior on `θ` in closed form, as in the normal mSPRT of [johari2022].

## Main definitions

* `normalLR σ² θ₀ n s θ = exp(n((θ − θ₀)s − (θ² − θ₀²)/2)/σ²)`.
* `normalMixLR`: its mixture over `θ ~ N(θ₀, τ²)`, in closed form.

## Main results

* `normal_lr_prod`: `normalLR` is the likelihood ratio of `n` iid `N(θ, σ²)` observations
  against `N(θ₀, σ²)` at the sample mean `s`.
* `normalLR_mul_pdf`, `normal_mixture_closed_form`: with the mixing distribution
  `H = N(θ₀, τ²)`, `∫ normalLR dH = √(σ²/(σ² + nτ²)) exp(n²τ²(s − θ₀)²/(2σ²(σ² + nτ²)))`.
* `gauss_mixture_closed_form`: `∫ exp(λL − λ²V/2) dN(0, η²)(λ) =
  √(1/(1 + η²V)) exp(η²L²/(2(1 + η²V)))`.

## Implementation notes

Collected from `Papers/JohariKoomenPekelisWalsh/Normal.lean` and
`Papers/HamBojinovLindon/Gaussian.lean` (the same integral in the `exp(λL − λ²V/2)`
parameterization). `Papers/LindonHamTingley/GaussianMixture.lean` rewrites its eq. (20) as
`normalMixLR`. PaperLib's `SubgaussianMixture.lean` mixes over a half-normal prior for a
one-sided boundary; the full-normal closed form is not upstream.

## References

* [johari2022]
* [robbins1970]
-/

@[expose] public section

open MeasureTheory Finset Real ProbabilityTheory
open scoped NNReal ENNReal

namespace ExperimentLib
namespace Statistics
namespace Sequential

/-! ### Normal data -/

/-- The normal likelihood ratio of `θ` against `θ₀` on `n` observations with mean `s` and known
variance `σ²`: `exp(n((θ − θ₀)s − (θ² − θ₀²)/2)/σ²)`. -/
noncomputable def normalLR (σ2 θ₀ : ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  exp (n * ((θ - θ₀) * s - (θ ^ 2 - θ₀ ^ 2) / 2) / σ2)

lemma gaussianPDFReal_ratio (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal a v x / gaussianPDFReal b v x =
      exp (((x - b) ^ 2 - (x - a) ^ 2) / (2 * v)) := by
  have hc : (√(2 * π * v))⁻¹ ≠ 0 := by
    have : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    positivity
  unfold gaussianPDFReal
  rw [mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  ring

/-- The likelihood ratio of `n` iid `N(θ, σ²)` observations against `N(θ₀, σ²)` is
`normalLR σ² θ₀ n s_n θ`. -/
theorem normal_lr_prod {σ2 : ℝ≥0} (hσ : σ2 ≠ 0) (θ θ₀ : ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∏ i ∈ range n, gaussianPDFReal θ σ2 (x i) / gaussianPDFReal θ₀ σ2 (x i) =
      normalLR σ2 θ₀ n ((∑ i ∈ range n, x i) / n) θ := by
  have hσ' : (σ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hσ
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [prod_congr rfl fun i _ => gaussianPDFReal_ratio θ θ₀ hσ (x i), ← exp_sum, normalLR]
  congr 1
  have : ∀ i ∈ range n, ((x i - θ₀) ^ 2 - (x i - θ) ^ 2) / (2 * (σ2 : ℝ)) =
      ((θ - θ₀) * x i - (θ ^ 2 - θ₀ ^ 2) / 2) / σ2 := fun i _ => by
    field_simp; ring
  rw [sum_congr rfl this, ← sum_div, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  field_simp

/-- The closed form of the normal-mixture mSPRT statistic:
`√(σ²/(σ² + nτ²)) exp(n²τ²(s − θ₀)²/(2σ²(σ² + nτ²)))`. -/
noncomputable def normalMixLR (σ2 τ2 θ₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  √(σ2 / (σ2 + n * τ2)) * exp (n ^ 2 * τ2 * (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2)))

/-- The posterior variance `τ²σ²/(σ² + nτ²)`. -/
noncomputable def postVar (σ2 τ2 : ℝ≥0) (n : ℕ) : ℝ≥0 := τ2 * σ2 / (σ2 + n * τ2)

/-- The posterior mean `θ₀ + nτ²(s − θ₀)/(σ² + nτ²)`. -/
noncomputable def postMean (σ2 τ2 θ₀ : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  θ₀ + n * τ2 * (s - θ₀) / (σ2 + n * τ2)

lemma postVar_ne_zero {σ2 τ2 : ℝ≥0} (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) (n : ℕ) : postVar σ2 τ2 n ≠ 0 := by
  have hσp : 0 < σ2 := pos_iff_ne_zero.2 hσ
  have hτp : 0 < τ2 := pos_iff_ne_zero.2 hτ
  unfold postVar
  positivity

/-- Completing the square: likelihood ratio times the `N(θ₀, τ²)` density equals the closed form
times the posterior `N(postMean, postVar)` density. -/
theorem normalLR_mul_pdf {σ2 τ2 : ℝ≥0} (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) (θ₀ : ℝ) (n : ℕ)
    (s θ : ℝ) :
    normalLR σ2 θ₀ n s θ * gaussianPDFReal θ₀ τ2 θ =
      normalMixLR σ2 τ2 θ₀ n s * gaussianPDFReal (postMean σ2 τ2 θ₀ n s) (postVar σ2 τ2 n) θ := by
  have hσp : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  have hτp : (0 : ℝ) < τ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ)
  have hD : (0 : ℝ) < σ2 + n * τ2 := by positivity
  have hv : ((postVar σ2 τ2 n : ℝ≥0) : ℝ) = τ2 * σ2 / (σ2 + n * τ2) := by
    simp [postVar, NNReal.coe_div]
  unfold normalLR normalMixLR gaussianPDFReal
  rw [hv]
  -- prefactors
  have hr : (0 : ℝ) < σ2 / (σ2 + n * τ2) := by positivity
  have hsq : √(2 * π * (τ2 * σ2 / (σ2 + n * τ2))) = √(2 * π * τ2) * √(σ2 / (σ2 + n * τ2)) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hpre : √(σ2 / (σ2 + n * τ2)) * (√(2 * π * (τ2 * σ2 / (σ2 + n * τ2))))⁻¹ =
      (√(2 * π * τ2))⁻¹ := by
    rw [hsq, mul_inv, ← mul_assoc, mul_comm (√(σ2 / (σ2 + n * τ2))), mul_assoc,
      mul_inv_cancel₀ (sqrt_pos.2 hr).ne', mul_one]
  -- exponents
  have hexp : n * ((θ - θ₀) * s - (θ ^ 2 - θ₀ ^ 2) / 2) / (σ2 : ℝ) +
      -(θ - θ₀) ^ 2 / (2 * τ2) =
      n ^ 2 * τ2 * (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2)) +
      -(θ - (θ₀ + n * τ2 * (s - θ₀) / (σ2 + n * τ2))) ^ 2 / (2 * (τ2 * σ2 / (σ2 + n * τ2))) := by
    field_simp
    ring
  calc exp (n * ((θ - θ₀) * s - (θ ^ 2 - θ₀ ^ 2) / 2) / (σ2 : ℝ)) *
        ((√(2 * π * τ2))⁻¹ * exp (-(θ - θ₀) ^ 2 / (2 * τ2)))
      = (√(2 * π * τ2))⁻¹ * exp (n * ((θ - θ₀) * s - (θ ^ 2 - θ₀ ^ 2) / 2) / (σ2 : ℝ) +
          -(θ - θ₀) ^ 2 / (2 * τ2)) := by rw [exp_add]; ring
    _ = (√(σ2 / (σ2 + n * τ2)) * (√(2 * π * (τ2 * σ2 / (σ2 + n * τ2))))⁻¹) *
          exp (n ^ 2 * τ2 * (s - θ₀) ^ 2 / (2 * σ2 * (σ2 + n * τ2)) +
          -(θ - (θ₀ + n * τ2 * (s - θ₀) / (σ2 + n * τ2))) ^ 2 /
            (2 * (τ2 * σ2 / (σ2 + n * τ2)))) := by rw [hpre, hexp]
    _ = _ := by rw [exp_add, postMean]; ring

/-- **The normal-mixture mSPRT statistic in closed form.** For `N(θ, σ²)` data and mixing
distribution `H = N(θ₀, τ²)`,
`∫ normalLR σ² θ₀ n s θ dH(θ) = √(σ²/(σ² + nτ²)) exp(n²τ²(s − θ₀)²/(2σ²(σ² + nτ²)))`. -/
theorem normal_mixture_closed_form {σ2 τ2 : ℝ≥0} (hσ : σ2 ≠ 0) (hτ : τ2 ≠ 0) (θ₀ : ℝ) (n : ℕ)
    (s : ℝ) :
    ∫ θ, normalLR σ2 θ₀ n s θ ∂(gaussianReal θ₀ τ2) = normalMixLR σ2 τ2 θ₀ n s := by
  rw [integral_gaussianReal_eq_integral_smul hτ]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal θ₀ τ2 _), normalLR_mul_pdf hσ hτ]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (postVar_ne_zero hσ hτ n), mul_one]

lemma normalLR_pos (σ2 θ₀ : ℝ) (n : ℕ) (s θ : ℝ) : 0 < normalLR σ2 θ₀ n s θ := exp_pos _

lemma normalMixLR_nonneg (σ2 τ2 θ₀ : ℝ) (n : ℕ) (s : ℝ) : 0 ≤ normalMixLR σ2 τ2 θ₀ n s :=
  mul_nonneg (sqrt_nonneg _) (exp_pos _).le

/-- **Normal mixture of exponential tilts.** For `V > 0`, `η² > 0`:
`∫ exp(λL − λ²V/2) dN(0, η²)(λ) = √(1/(1 + η²V)) exp(η²L²/(2(1 + η²V)))`. -/
theorem gauss_mixture_closed_form {V : ℝ} (hV : 0 < V) {η2 : ℝ≥0} (hη : η2 ≠ 0) (L : ℝ) :
    ∫ l, Real.exp (l * L - l ^ 2 * V / 2) ∂(gaussianReal 0 η2) =
      √(1 / (1 + η2 * V)) * Real.exp (η2 * L ^ 2 / (2 * (1 + η2 * V))) := by
  have hV' : (0 : ℝ) ≤ 1 / V := by positivity
  set σ2 : ℝ≥0 := (1 / V).toNNReal with hσ2
  have hσc : (σ2 : ℝ) = 1 / V := Real.coe_toNNReal _ hV'
  have hσ : σ2 ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hpt : (fun l => Real.exp (l * L - l ^ 2 * V / 2)) =
      fun l => normalLR σ2 0 1 (L / V) l := by
    funext l
    simp only [normalLR, hσc, Nat.cast_one, one_mul, sub_zero]
    congr 1
    field_simp
    ring
  rw [hpt, normal_mixture_closed_form hσ hη 0 1 (L / V)]
  simp only [normalMixLR, hσc, Nat.cast_one, one_mul, one_pow, sub_zero]
  have hη0 : (0 : ℝ) ≤ η2 := η2.2
  have h1 : (1 : ℝ) + η2 * V ≠ 0 := by positivity
  congr 2
  · field_simp
  · field_simp

end Sequential
end Statistics
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Sequential

@[deprecated (since := "2026-12-13")]
alias normalLR := ExperimentLib.Statistics.Sequential.normalLR
@[deprecated (since := "2026-12-13")]
alias gaussianPDFReal_ratio := ExperimentLib.Statistics.Sequential.gaussianPDFReal_ratio
@[deprecated (since := "2026-12-13")]
alias normal_lr_prod := ExperimentLib.Statistics.Sequential.normal_lr_prod
@[deprecated (since := "2026-12-13")]
alias normalMixLR := ExperimentLib.Statistics.Sequential.normalMixLR
@[deprecated (since := "2026-12-13")]
alias postVar := ExperimentLib.Statistics.Sequential.postVar
@[deprecated (since := "2026-12-13")]
alias postMean := ExperimentLib.Statistics.Sequential.postMean
@[deprecated (since := "2026-12-13")]
alias postVar_ne_zero := ExperimentLib.Statistics.Sequential.postVar_ne_zero
@[deprecated (since := "2026-12-13")]
alias normalLR_mul_pdf := ExperimentLib.Statistics.Sequential.normalLR_mul_pdf
@[deprecated (since := "2026-12-13")]
alias normal_mixture_closed_form := ExperimentLib.Statistics.Sequential.normal_mixture_closed_form
@[deprecated (since := "2026-12-13")]
alias normalLR_pos := ExperimentLib.Statistics.Sequential.normalLR_pos
@[deprecated (since := "2026-12-13")]
alias normalMixLR_nonneg := ExperimentLib.Statistics.Sequential.normalMixLR_nonneg
@[deprecated (since := "2026-12-13")]
alias gauss_mixture_closed_form := ExperimentLib.Statistics.Sequential.gauss_mixture_closed_form

end ExperimentLib.Foundations.Sequential
