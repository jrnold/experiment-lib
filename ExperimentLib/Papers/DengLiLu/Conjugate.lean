/-
The Gaussian prior in Deng, Li & Lu (arXiv:1910.03788v2): Eq. (3), the James–Stein posterior
mean, and the conjugate posterior in general.

With prior `μ ~ Normal(m₀, τ)` and noise `Δ | μ ~ Normal(μ, v)` (variances `τ`, `v`), the joint
density factors as
  `φ(μ; m₀, τ) φ(Δ; μ, v) = φ(Δ; m₀, τ + v) φ(μ; m̂, τv/(τ + v))`,  `m̂ = (τΔ + v m₀)/(τ + v)`,
so the marginal is `Normal(m₀, τ + v)` and the posterior is `Normal(m̂, τv/(τ + v))`.
Eq. (3) is the case `m₀ = 0`: `E(μ | Δ) = τ/(v + τ) ⋅ Δ`.

Two consequences used in the proof check:
* the Gaussian-prior correction `Δ − E(μ | Δ) = v/(τ + v) ⋅ Δ` is unbounded in `Δ`, the contrast
  §3.2 draws with the Laplace prior's bounded correction;
* the §4.3 step "because of log-concavity, `E(μ | Δ, H₁) ≤ Δ` for positive `Δ`" needs the
  alternative to be centred at zero: the log-concave prior `Normal(2, 1)` with `v = 1`, `Δ = 1`
  gives `E(μ | Δ) = 3/2 > Δ`.
-/
module

public import ExperimentLib.Papers.DengLiLu.Model
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Posterior variance `τv/(τ + v)` of the conjugate Gaussian model. -/
noncomputable def postVarG (τ v : ℝ≥0) : ℝ≥0 := τ * v / (τ + v)

/-- Posterior mean `(τΔ + v m₀)/(τ + v)` of the conjugate Gaussian model. -/
noncomputable def postMeanG (m₀ : ℝ) (τ v : ℝ≥0) (Δ : ℝ) : ℝ := (τ * Δ + v * m₀) / (τ + v)

/-- The joint density of `(μ, Δ)` factors into the marginal of `Δ` and the posterior of `μ`. -/
lemma gauss_factor {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (m₀ μ Δ : ℝ) :
    gaussianPDFReal m₀ τ μ * like v μ Δ
      = gaussianPDFReal m₀ (τ + v) Δ * gaussianPDFReal (postMeanG m₀ τ v Δ) (postVarG τ v) μ := by
  have hτ' : (0 : ℝ) < τ := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  have hpv : ((postVarG τ v : ℝ≥0) : ℝ) = τ * v / (τ + v) := by
    simp [postVarG, NNReal.coe_div]
  simp only [gaussianPDFReal, like, hpv, NNReal.coe_add]
  have hs : √(2 * π * τ) * √(2 * π * v)
      = √(2 * π * (τ + v)) * √(2 * π * (τ * v / (τ + v))) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1; field_simp
  have he : -(μ - m₀) ^ 2 / (2 * τ) + -(Δ - μ) ^ 2 / (2 * v)
      = -(Δ - m₀) ^ 2 / (2 * (τ + v))
        + -(μ - postMeanG m₀ τ v Δ) ^ 2 / (2 * (τ * v / (τ + v))) := by
    unfold postMeanG; field_simp; ring
  calc (√(2 * π * τ))⁻¹ * rexp (-(μ - m₀) ^ 2 / (2 * τ))
        * ((√(2 * π * v))⁻¹ * rexp (-(Δ - μ) ^ 2 / (2 * v)))
      = (√(2 * π * τ) * √(2 * π * v))⁻¹
          * rexp (-(μ - m₀) ^ 2 / (2 * τ) + -(Δ - μ) ^ 2 / (2 * v)) := by
        rw [mul_inv, exp_add]; ring
    _ = (√(2 * π * (τ + v)) * √(2 * π * (τ * v / (τ + v))))⁻¹
          * rexp (-(Δ - m₀) ^ 2 / (2 * (τ + v))
            + -(μ - postMeanG m₀ τ v Δ) ^ 2 / (2 * (τ * v / (τ + v)))) := by rw [hs, he]
    _ = _ := by rw [mul_inv, exp_add]; ring

lemma postVarG_ne_zero {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) : postVarG τ v ≠ 0 := by
  unfold postVarG
  have : τ + v ≠ 0 := by positivity
  positivity

/-- Under a Gaussian prior, every posterior expectation is an expectation under
`Normal(m̂, τv/(τ + v))`. -/
theorem postE_gauss {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (m₀ : ℝ) (h : ℝ → ℝ) (Δ : ℝ) :
    postE (gaussianReal m₀ τ) v h Δ
      = ∫ μ, h μ ∂gaussianReal (postMeanG m₀ τ v Δ) (postVarG τ v) := by
  have hpv := postVarG_ne_zero hτ hv
  have hc : 0 < gaussianPDFReal m₀ (τ + v) Δ :=
    gaussianPDFReal_pos _ _ _ (by positivity)
  unfold postE marg
  rw [integral_gaussianReal_eq_integral_smul hτ, integral_gaussianReal_eq_integral_smul hτ,
    integral_gaussianReal_eq_integral_smul hpv]
  simp only [smul_eq_mul]
  have e1 : (fun μ ↦ gaussianPDFReal m₀ τ μ * (h μ * like v μ Δ))
      = fun μ ↦ gaussianPDFReal m₀ (τ + v) Δ
          * (gaussianPDFReal (postMeanG m₀ τ v Δ) (postVarG τ v) μ * h μ) := by
    ext μ
    rw [show gaussianPDFReal m₀ τ μ * (h μ * like v μ Δ)
      = h μ * (gaussianPDFReal m₀ τ μ * like v μ Δ) by ring, gauss_factor hτ hv]
    ring
  have e2 : (fun μ ↦ gaussianPDFReal m₀ τ μ * like v μ Δ)
      = fun μ ↦ gaussianPDFReal m₀ (τ + v) Δ
          * gaussianPDFReal (postMeanG m₀ τ v Δ) (postVarG τ v) μ := by
    ext μ; rw [gauss_factor hτ hv]
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one _ hpv]
  field_simp

/-- The marginal of `Δ` under a Gaussian prior is `Normal(m₀, τ + v)`. -/
theorem marg_gauss {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (m₀ Δ : ℝ) :
    marg (gaussianReal m₀ τ) v Δ = gaussianPDFReal m₀ (τ + v) Δ := by
  unfold marg
  rw [integral_gaussianReal_eq_integral_smul hτ]
  simp only [smul_eq_mul]
  simp_rw [gauss_factor hτ hv]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (postVarG_ne_zero hτ hv), mul_one]

/-- The conjugate posterior mean. -/
theorem postMean_gauss {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (m₀ Δ : ℝ) :
    postMean (gaussianReal m₀ τ) v Δ = postMeanG m₀ τ v Δ := by
  unfold postMean
  rw [postE_gauss hτ hv]
  exact integral_id_gaussianReal

/-- The conjugate posterior variance. -/
theorem postVar_gauss {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (m₀ Δ : ℝ) :
    postVar (gaussianReal m₀ τ) v Δ = postVarG τ v := by
  unfold postVar
  rw [postE_gauss hτ hv, postMean_gauss hτ hv]
  have := variance_eq_integral (X := fun x : ℝ ↦ x)
    (μ := gaussianReal (postMeanG m₀ τ v Δ) (postVarG τ v)) measurable_id.aemeasurable
  rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at this
  exact this.symm

/-- Eq. (3): under the prior `Normal(0, τ)`, `E(μ | Δ) = τ/(v + τ) ⋅ Δ`. -/
theorem postMean_gaussianReal {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (Δ : ℝ) :
    postMean (gaussianReal 0 τ) v Δ = τ / (v + τ) * Δ := by
  rw [postMean_gauss hτ hv, postMeanG]
  ring

/-- The Gaussian-prior correction `Δ − E(μ | Δ) = v/(τ + v) ⋅ Δ`, unbounded in `Δ`. -/
theorem gauss_correction_unbounded {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (B : ℝ) :
    ∃ Δ : ℝ, B < Δ - postMean (gaussianReal 0 τ) v Δ := by
  have hτ' : (0 : ℝ) < τ := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  refine ⟨(|B| + 1) * (τ + v) / v, ?_⟩
  rw [postMean_gauss hτ hv, postMeanG]
  have : (|B| + 1) * (τ + v) / v - (τ * ((|B| + 1) * (τ + v) / v) + v * 0) / (τ + v)
      = |B| + 1 := by field_simp; ring
  rw [this]; linarith [le_abs_self B]

/-- §4.3, missing hypothesis: a log-concave prior not centred at zero can push the posterior
mean above a positive `Δ`. Prior `Normal(2, 1)`, `v = 1`, `Δ = 1`: `E(μ | Δ) = 3/2`. -/
theorem postMean_gt_of_shifted :
    postMean (gaussianReal 2 1) 1 1 = 3 / 2 ∧ (1 : ℝ) < postMean (gaussianReal 2 1) 1 1 := by
  rw [postMean_gauss one_ne_zero one_ne_zero, postMeanG]
  norm_num

/-- For a prior centred at zero the Gaussian bound does hold: `0 ≤ E(μ | Δ) ≤ Δ` for `Δ ≥ 0`. -/
theorem postMean_le_of_centred {τ v : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ postMean (gaussianReal 0 τ) v Δ ∧ postMean (gaussianReal 0 τ) v Δ ≤ Δ := by
  have hτ' : (0 : ℝ) < τ := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  rw [postMean_gaussianReal hτ hv]
  constructor
  · positivity
  · have : (τ : ℝ) / (v + τ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith

end DengLiLu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.DengLiLu

@[deprecated (since := "2026-12-13")] alias eq_3 := postMean_gaussianReal

end ExperimentLib.DengLiLu
