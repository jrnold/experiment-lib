/-
The closed form of the Bayes factor in Theorem 4.1 of Lindon, Ham, Tingley & Bojinov
(arXiv:2210.08589v5), for one tested coefficient (`d = 1`).

After the integral over the nuisance coefficients `β` (see `BetaIntegral.lean`), the likelihood
of the linear model (7) depends on `(δ, σ²)` only through the kernel
`t^{-(ν+1)/2} exp(-(m(δ̂ - δ)² + RSS)/(2t))`, with `t = σ²`, `m = ‖Z̃‖²`, `δ̂` the OLS
coefficient, `RSS = ‖(I - P_W)Y‖² = ν s²`, and `ν = n - p - 1` (Appendix B).

* `integral_delta`: the `δ`-integral against the `N(0, σ²/φ)` prior, by completing the square.
* `sigmaInt_scale`, `sigmaInt_one`: the `σ²`-integral against the right-Haar prior `1/σ²` scales
  as `B^{-(ν+1)/2}` and is finite and positive (`2^a Γ(a)`).
* `bf_closedForm` (**eq. (9)**, `d = 1`): the ratio of the two marginal likelihoods equals
  `bayesFactor φ m ν ξ̂` with `ξ̂ = δ̂/s`.
* `bayesFactor_eq_tDens_ratio` (**eq. (10)**, `d = 1`): the same number is the ratio of the
  Student-t densities `t_ν(ξ̂ | 0, 1/φ + 1/m) / t_ν(ξ̂ | 0, 1/m)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Real Set

namespace ExperimentLib
namespace LindonHamTingley

/-- **Eq. (9)** for `d = 1`:
`√(φ/(φ+m)) (1 + ξ²(m - m²/(φ+m))/ν)^{-(ν+1)/2} / (1 + ξ²m/ν)^{-(ν+1)/2}`, where `m = ‖Z̃‖²`,
`φ` is the prior precision factor, `ν` the residual degrees of freedom, and `ξ = δ̂/s`. -/
noncomputable def bayesFactor (φ m ν ξ : ℝ) : ℝ :=
  √(φ / (φ + m)) * (1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) ^ (-(ν + 1) / 2) /
    (1 + ξ ^ 2 * m / ν) ^ (-(ν + 1) / 2)

/-- The `N(0, t/φ)` prior density of `δ` given `σ² = t`. -/
noncomputable def priorDens (φ t δ : ℝ) : ℝ :=
  √(φ / (2 * π * t)) * exp (-(φ * δ ^ 2) / (2 * t))

/-- The alternative's marginal likelihood after the `β`-integral (constants dropped): the kernel
integrated against the `N(0, σ²/φ)` prior on `δ` and the right-Haar prior `1/σ²`. -/
noncomputable def bfNum (φ m ν δh rss : ℝ) : ℝ :=
  ∫ t in Ioi 0, (∫ δ, t ^ (-(ν + 1) / 2) * exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) *
    priorDens φ t δ) * t⁻¹

/-- The null's marginal likelihood after the `β`-integral (`δ = 0`, constants dropped). -/
noncomputable def bfDen (m ν δh rss : ℝ) : ℝ :=
  ∫ t in Ioi 0, t ^ (-(ν + 1) / 2) * exp (-(m * δh ^ 2 + rss) / (2 * t)) * t⁻¹

/-- The `σ²`-integral `∫_{t>0} t^{-a} exp(-B/(2t)) t⁻¹ dt`. -/
noncomputable def sigmaInt (a B : ℝ) : ℝ :=
  ∫ t in Ioi 0, t ^ (-a) * exp (-B / (2 * t)) * t⁻¹

lemma shrink_pos {φ m : ℝ} (hφ : 0 < φ) (hm : 0 < m) : 0 < m - m * m / (φ + m) := by
  rw [show m - m * m / (φ + m) = m * φ / (φ + m) by field_simp; ring]
  positivity

/-- **The `δ`-integral** (Appendix B): completing the square against the `N(0, σ²/φ)` prior. -/
theorem integral_delta {φ m t : ℝ} (hφ : 0 < φ) (hm : 0 < m) (ht : 0 < t) (δh rss : ℝ) :
    ∫ δ, exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) * priorDens φ t δ =
      √(φ / (φ + m)) * exp (-(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t)) := by
  have hpt : ∀ δ, exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) * priorDens φ t δ =
      (√(φ / (2 * π * t)) * exp (-(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t))) *
        exp (-((φ + m) / (2 * t)) * (δ - m * δh / (φ + m)) ^ 2) := by
    intro δ
    unfold priorDens
    have hsplit : -(m * (δh - δ) ^ 2 + rss) / (2 * t) + -(φ * δ ^ 2) / (2 * t) =
        -(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t) +
          -((φ + m) / (2 * t)) * (δ - m * δh / (φ + m)) ^ 2 := by
      field_simp
      ring
    calc _ = √(φ / (2 * π * t)) * (exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) *
          exp (-(φ * δ ^ 2) / (2 * t))) := by ring
      _ = _ := by rw [← exp_add, hsplit, exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ => exp (-((φ + m) / (2 * t)) * x ^ 2)) (m * δh / (φ + m))
  rw [hshift, integral_gaussian]
  have hs : √(φ / (2 * π * t)) * √(π / ((φ + m) / (2 * t))) = √(φ / (φ + m)) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc _ = (√(φ / (2 * π * t)) * √(π / ((φ + m) / (2 * t)))) *
        exp (-(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t)) := by ring
    _ = _ := by rw [hs]

/-- **The `σ²`-integral scales**: `∫ t^{-a} e^{-B/(2t)} t⁻¹ dt = B^{-a} ∫ t^{-a} e^{-1/(2t)} t⁻¹ dt`
for `B > 0`. -/
theorem sigmaInt_scale (a : ℝ) {B : ℝ} (hB : 0 < B) : sigmaInt a B = B ^ (-a) * sigmaInt a 1 := by
  unfold sigmaInt
  have h := integral_comp_mul_left_Ioi (fun t => t ^ (-a) * exp (-B / (2 * t)) * t⁻¹) 0 hB
  rw [mul_zero] at h
  have hpt : EqOn (fun x => (B * x) ^ (-a) * exp (-B / (2 * (B * x))) * (B * x)⁻¹)
      (fun x => B ^ (-a) * B⁻¹ * (x ^ (-a) * exp (-1 / (2 * x)) * x⁻¹)) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only
    rw [mul_rpow hB.le hx.le]
    have : -B / (2 * (B * x)) = -1 / (2 * x) := by field_simp
    rw [this, mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, smul_eq_mul] at h
  have hB' : B ≠ 0 := hB.ne'
  calc ∫ t in Ioi 0, t ^ (-a) * exp (-B / (2 * t)) * t⁻¹
      = B * (B⁻¹ * ∫ t in Ioi 0, t ^ (-a) * exp (-B / (2 * t)) * t⁻¹) := by field_simp
    _ = B * (B ^ (-a) * B⁻¹ * ∫ t in Ioi 0, t ^ (-a) * exp (-1 / (2 * t)) * t⁻¹) := by rw [h]
    _ = _ := by field_simp

/-- **The `σ²`-integral at `B = 1`** is `2^a Γ(a)`, finite and positive for `a > 0`
(substitute `t = 1/y`). -/
theorem sigmaInt_one {a : ℝ} (ha : 0 < a) : sigmaInt a 1 = 2 ^ a * Gamma a := by
  unfold sigmaInt
  have h := integral_comp_rpow_Ioi (fun t : ℝ => t ^ (-a) * exp (-1 / (2 * t)) * t⁻¹)
    (p := -1) (by norm_num)
  rw [← h]
  have hpt : EqOn (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      ((fun t : ℝ => t ^ (-a) * exp (-1 / (2 * t)) * t⁻¹) (x ^ (-1 : ℝ))))
      (fun x => x ^ (a - 1) * exp (-(1 / 2 * x))) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [smul_eq_mul, abs_neg, abs_one, one_mul, rpow_neg_one]
    rw [inv_rpow hx.le, rpow_neg hx.le, inv_inv, inv_inv]
    have he : -1 / (2 * x⁻¹) = -(1 / 2 * x) := by field_simp
    rw [he]
    have hp : x ^ ((-1 : ℝ) - 1) * x ^ a * x ^ (1 : ℝ) = x ^ (a - 1) := by
      rw [← rpow_add hx, ← rpow_add hx]
      congr 1
      ring
    rw [rpow_one] at hp
    rw [← hp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

lemma sigmaInt_one_pos {a : ℝ} (ha : 0 < a) : 0 < sigmaInt a 1 := by
  rw [sigmaInt_one ha]
  exact mul_pos (rpow_pos_of_pos two_pos a) (Gamma_pos_of_pos ha)

/-- The numerator of eq. (9) after both integrals over `δ` and `σ²`. -/
theorem bfNum_eq_sigmaInt {φ m : ℝ} (hφ : 0 < φ) (hm : 0 < m) (ν δh rss : ℝ) :
    bfNum φ m ν δh rss =
      √(φ / (φ + m)) * sigmaInt ((ν + 1) / 2) (rss + (m - m * m / (φ + m)) * δh ^ 2) := by
  have hexp : -(ν + 1) / 2 = -((ν + 1) / 2) := by ring
  unfold bfNum sigmaInt
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have hfun : (fun δ => t ^ (-(ν + 1) / 2) * exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) *
      priorDens φ t δ) = fun δ => t ^ (-(ν + 1) / 2) *
        (exp (-(m * (δh - δ) ^ 2 + rss) / (2 * t)) * priorDens φ t δ) := by
    funext δ; ring
  rw [hfun, integral_const_mul, integral_delta hφ hm ht, hexp]
  ring

/-- The denominator of eq. (9) is a `σ²`-integral. -/
theorem bfDen_eq_sigmaInt (m ν δh rss : ℝ) :
    bfDen m ν δh rss = sigmaInt ((ν + 1) / 2) (m * δh ^ 2 + rss) := by
  unfold bfDen sigmaInt
  rw [show -(ν + 1) / 2 = -((ν + 1) / 2) by ring]

/-- **Theorem 4.1, eq. (9), `d = 1`.** The ratio of the alternative's and the null's marginal
likelihoods under the right-Haar prior `1/σ²` and the `N(0, σ²/φ)` prior on `δ` equals the
closed form `bayesFactor φ m ν ξ̂` with `ξ̂ = δ̂/s` and `s² = RSS/ν`. -/
theorem bf_closedForm {φ m ν rss : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (hrss : 0 < rss)
    (δh : ℝ) :
    bfNum φ m ν δh rss / bfDen m ν δh rss = bayesFactor φ m ν (δh / √(rss / ν)) := by
  have hexp : -(ν + 1) / 2 = -((ν + 1) / 2) := by ring
  have ha : 0 < (ν + 1) / 2 := by positivity
  have hk := shrink_pos hφ hm
  have hB1 : 0 < rss + (m - m * m / (φ + m)) * δh ^ 2 := by positivity
  have hB0 : 0 < m * δh ^ 2 + rss := by positivity
  have hJ := sigmaInt_one_pos ha
  rw [bfNum_eq_sigmaInt hφ hm, bfDen_eq_sigmaInt, sigmaInt_scale _ hB1, sigmaInt_scale _ hB0]
  unfold bayesFactor
  have hξ : (δh / √(rss / ν)) ^ 2 = δh ^ 2 * ν / rss := by
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  have h1 : 1 + (δh / √(rss / ν)) ^ 2 * (m - m * m / (φ + m)) / ν =
      (rss + (m - m * m / (φ + m)) * δh ^ 2) / rss := by
    rw [hξ]; field_simp
  have h0 : 1 + (δh / √(rss / ν)) ^ 2 * m / ν = (m * δh ^ 2 + rss) / rss := by
    rw [hξ]; field_simp; ring
  rw [h1, h0, hexp, div_rpow hB1.le hrss.le, div_rpow hB0.le hrss.le]
  have hr : rss ^ (-((ν + 1) / 2)) ≠ 0 := (rpow_pos_of_pos hrss _).ne'
  have hb1 : (rss + (m - m * m / (φ + m)) * δh ^ 2) ^ (-((ν + 1) / 2)) ≠ 0 :=
    (rpow_pos_of_pos hB1 _).ne'
  have hb0 : (m * δh ^ 2 + rss) ^ (-((ν + 1) / 2)) ≠ 0 := (rpow_pos_of_pos hB0 _).ne'
  field_simp

/-- The location-zero Student-t density with `ν` degrees of freedom and squared scale `v`. -/
noncomputable def tDens (ν v x : ℝ) : ℝ :=
  Gamma ((ν + 1) / 2) / (Gamma (ν / 2) * √(ν * π * v)) * (1 + x ^ 2 / (ν * v)) ^ (-(ν + 1) / 2)

/-- **Theorem 4.1, eq. (10), `d = 1`.** The closed form is the ratio of the Student-t densities
`t_ν(ξ | 0, 1/φ + 1/m)` and `t_ν(ξ | 0, 1/m)`. -/
theorem bayesFactor_eq_tDens_ratio {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (ξ : ℝ) :
    bayesFactor φ m ν ξ = tDens ν (1 / φ + 1 / m) ξ / tDens ν (1 / m) ξ := by
  unfold bayesFactor tDens
  have h1 : 1 + ξ ^ 2 / (ν * (1 / φ + 1 / m)) = 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by
    field_simp; ring
  have h0 : 1 + ξ ^ 2 / (ν * (1 / m)) = 1 + ξ ^ 2 * m / ν := by
    field_simp
  rw [h1, h0]
  have hs : √(ν * π * (1 / m)) / √(ν * π * (1 / φ + 1 / m)) = √(φ / (φ + m)) := by
    rw [← sqrt_div' _ (by positivity)]
    congr 1
    field_simp
    ring
  rw [← hs]
  have hk := shrink_pos hφ hm
  have hA1 : 0 < 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by positivity
  have hA0 : 0 < 1 + ξ ^ 2 * m / ν := by positivity
  have hp1 := (rpow_pos_of_pos hA1 (-(ν + 1) / 2)).ne'
  have hp0 := (rpow_pos_of_pos hA0 (-(ν + 1) / 2)).ne'
  have hG1 := (Gamma_pos_of_pos (by positivity : 0 < (ν + 1) / 2)).ne'
  have hG0 := (Gamma_pos_of_pos (by positivity : 0 < ν / 2)).ne'
  have hq1 : √(ν * π * (1 / φ + 1 / m)) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hq0 : √(ν * π * (1 / m)) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

end LindonHamTingley
end ExperimentLib
