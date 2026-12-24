/-
The posterior under the Laplace prior in §3.2 of Deng, Li & Lu (arXiv:1910.03788v2), Eqs. (4)–(8).

`Laplace.lean` treats the right side of Eq. (4) for an arbitrary function `F`. Here `b`, `w`, `F`
and `f` are the paper's own (`lapB`, `lapWeight`, `lapCdfF`, `lapDensF`), with `Φ` and `φ` the
standard Gaussian distribution function and density, and the prior is the Laplace law with mean `0`
and variance `ν²` (`lapPrior`, TauCeti's `laplaceMeasure` with scale `ν/√2`).

* `marg_laplace`: completing the square on each side of zero gives
  `marg Δ = C (F(Δ) + F(−Δ))` with `C` free of `Δ`.
* `hasDerivAt_lapCdfF` and `lapDensF_neg`: `F' = (√2/ν)(F − f)` and `f` is even, so the density
  terms cancel in the derivative of `F(Δ) + F(−Δ)`.
* `postMean_laplace` (**Eq. (4)**) and `postVar_laplace` (**Eq. (5)**) follow from Tweedie's
  formula. The paper's text gives no derivation.
* `lapWeight_le`: `w(Δ) ≤ exp(−(Δ − b)²/(2v))` for `Δ ≥ b`, from the Gaussian tail bound. Hence the
  asymptotes `Δ ∓ b` of §3.2 (`tendsto_postMean_laplace_atTop`, `tendsto_postMean_laplace_atBot`).
* `postMean_laplace_bounded`: `|E(μ | Δ) − Δ| ≤ b` for every `Δ`.
-/
module

public import ExperimentLib.Papers.DengLiLu.Conjugate
public import ExperimentLib.Papers.DengLiLu.Laplace
public import ExperimentLib.Papers.DengLiLu.Tweedie
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Laplace.Basic

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open TauCeti.Probability
open scoped NNReal

/-- Eq. (6): `b = √2 σ²/(N ν)`, with `v = σ²/N`. -/
noncomputable def lapB (v : ℝ≥0) (ν : ℝ) : ℝ := √2 * v / ν

/-- Eq. (7): `F(Δ) = exp(√2 Δ/ν) Φ((√N/σ)(−Δ − b))`, with `Φ` the standard Gaussian distribution
function and `σ/√N = √v`. -/
noncomputable def lapCdfF (v : ℝ≥0) (ν Δ : ℝ) : ℝ :=
  lapF (√2 / ν) (lapB v ν) √(v : ℝ) (cdf (gaussianReal 0 1)) Δ

/-- Eq. (6): `w(Δ) = F(Δ)/(F(Δ) + F(−Δ))`, with `F` of Eq. (7). -/
noncomputable def lapWeight (v : ℝ≥0) (ν Δ : ℝ) : ℝ := lapW (lapCdfF v ν) Δ

/-- Eq. (8): `f(Δ) = (ν√N/(σ√2)) exp(√2 Δ/ν) φ((√N/σ)(−Δ − b))`, with `φ` the standard Gaussian
density. -/
noncomputable def lapDensF (v : ℝ≥0) (ν Δ : ℝ) : ℝ :=
  ν / (√(v : ℝ) * √2) * rexp (√2 * Δ / ν) * gaussianPDFReal 0 1 ((-Δ - lapB v ν) / √(v : ℝ))

/-- The Laplace prior with mean `0` and variance `ν²`. -/
noncomputable def lapPrior (ν : ℝ) : Measure ℝ := laplaceMeasure 0 (ν / √2)

variable {v : ℝ≥0} {ν : ℝ}

lemma isProbabilityMeasure_lapPrior (hν : 0 < ν) : IsProbabilityMeasure (lapPrior ν) :=
  isProbabilityMeasure_laplaceMeasure (by positivity) 0

/-- `lapPrior ν` has mean `0` and variance `ν²`. -/
lemma lapPrior_mean_variance (hν : 0 < ν) :
    ∫ x, x ∂lapPrior ν = 0 ∧ Var[id; lapPrior ν] = ν ^ 2 := by
  have hb : 0 < ν / √2 := by positivity
  refine ⟨integral_id_laplaceMeasure hb 0, ?_⟩
  unfold lapPrior
  rw [variance_id_laplaceMeasure hb 0, div_pow, sq_sqrt zero_le_two]
  ring

/-! ### The marginal -/

/-- Completing the square: `e^{aμ} φ(Δ; μ, v) = e^{aΔ + a²v/2} φ(μ; Δ + av, v)`. -/
lemma exp_mul_like (hv : v ≠ 0) (a μ Δ : ℝ) :
    rexp (a * μ) * like v μ Δ
      = rexp (a * Δ + a ^ 2 * v / 2) * gaussianPDFReal (Δ + a * v) v μ := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [like, gaussianPDFReal]
  rw [mul_left_comm, mul_left_comm (rexp (a * Δ + a ^ 2 * v / 2)), ← exp_add, ← exp_add]
  congr 2
  field_simp
  ring

lemma lapCdfF_eq (v : ℝ≥0) (ν Δ : ℝ) :
    lapCdfF v ν Δ = rexp (√2 / ν * Δ) * cdf (gaussianReal 0 1) ((-Δ - lapB v ν) / √(v : ℝ)) := rfl

lemma lapCdfF_pos (v : ℝ≥0) (ν Δ : ℝ) : 0 < lapCdfF v ν Δ :=
  lapF_pos (fun x ↦ cdf_gaussianReal_pos 0 one_ne_zero x) Δ

/-- The marginal density of `Δ` under the Laplace prior is a constant times `F(Δ) + F(−Δ)`. -/
theorem marg_laplace (hv : v ≠ 0) (hν : 0 < ν) (Δ : ℝ) :
    marg (lapPrior ν) v Δ
      = √2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2) * (lapCdfF v ν Δ + lapCdfF v ν (-Δ)) := by
  have hb : 0 < ν / √2 := by positivity
  have := isProbabilityMeasure_lapPrior hν
  have hI : Integrable (fun y ↦ laplacePDFReal 0 (ν / √2) y * like v y Δ) :=
    (integrable_laplaceMeasure_iff 0 (ν / √2)).1 (integrable_like (P := lapPrior ν) v Δ)
  have hlam : √2 / ν * v = lapB v ν := by unfold lapB; ring
  have hc : (2 * (ν / √2))⁻¹ = √2 / ν / 2 := by field_simp
  have hneg : ∫ y in Iic (0 : ℝ), laplacePDFReal 0 (ν / √2) y * like v y Δ
      = √2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2) * lapCdfF v ν Δ := by
    have e : ∀ y ∈ Iic (0 : ℝ), laplacePDFReal 0 (ν / √2) y * like v y Δ
        = √2 / ν / 2 * rexp (√2 / ν * Δ + (√2 / ν) ^ 2 * v / 2)
          * gaussianPDFReal (Δ + √2 / ν * v) v y := fun y hy ↦ by
      rw [laplacePDFReal_of_pos hb, sub_zero, abs_of_nonpos hy, hc,
        show -(-y) / (ν / √2) = √2 / ν * y by field_simp, mul_assoc, exp_mul_like hv, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Iic e, integral_const_mul,
      integral_Iic_gaussianPDFReal _ hv, ← cdf_gaussianReal_eq _ hv,
      cdf_gaussianReal_eq_cdf_zero_one _ hv, lapCdfF_eq, exp_add, hlam,
      show 0 - (Δ + lapB v ν) = -Δ - lapB v ν by ring]
    ring
  have hpos : ∫ y in Ioi (0 : ℝ), laplacePDFReal 0 (ν / √2) y * like v y Δ
      = √2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2) * lapCdfF v ν (-Δ) := by
    have e : ∀ y ∈ Ioi (0 : ℝ), laplacePDFReal 0 (ν / √2) y * like v y Δ
        = √2 / ν / 2 * rexp (-(√2 / ν) * Δ + (-(√2 / ν)) ^ 2 * v / 2)
          * gaussianPDFReal (Δ + -(√2 / ν) * v) v y := fun y hy ↦ by
      rw [laplacePDFReal_of_pos hb, sub_zero, abs_of_pos hy, hc,
        show -y / (ν / √2) = -(√2 / ν) * y by field_simp, mul_assoc, exp_mul_like hv, mul_assoc]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_Ioi_gaussianPDFReal_eq_cdf _ hv, lapCdfF_eq, exp_add, neg_mul, neg_mul, hlam,
      show Δ + -lapB v ν - 0 = -(-Δ) - lapB v ν by ring, neg_sq, mul_neg]
    ring
  unfold marg
  rw [show lapPrior ν = laplaceMeasure 0 (ν / √2) from rfl, integral_laplaceMeasure_eq]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hI.integrableOn hI.integrableOn, hneg,
    hpos]
  ring

/-! ### Derivatives of `F` and `f` -/

/-- `F'(Δ) = (√2/ν)(F(Δ) − f(Δ))`. -/
lemma hasDerivAt_lapCdfF (hv : v ≠ 0) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (lapCdfF v ν) (√2 / ν * (lapCdfF v ν x - lapDensF v ν x)) x := by
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 (by positivity)
  have h1 : HasDerivAt (fun y : ℝ ↦ (-y - lapB v ν) / √(v : ℝ)) (-1 / √(v : ℝ)) x :=
    ((hasDerivAt_id x).neg.sub_const _).div_const _
  have h2 := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero ((-x - lapB v ν) / √(v : ℝ))).comp x h1
  have h3 : HasDerivAt (fun y : ℝ ↦ rexp (√2 / ν * y)) (rexp (√2 / ν * x) * (√2 / ν)) x := by
    simpa using ((hasDerivAt_id x).const_mul (√2 / ν)).exp
  refine (h3.mul h2).congr_deriv ?_
  rw [lapCdfF_eq, lapDensF, show √2 * x / ν = √2 / ν * x by ring]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- `f` is even: the cancellation of the two density terms, `lap_cancel`. -/
lemma lapDensF_neg (hv : v ≠ 0) (x : ℝ) : lapDensF v ν (-x) = lapDensF v ν x := by
  have hs : √(v : ℝ) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hb : lapB v ν = √2 / ν * √(v : ℝ) ^ 2 := by
    rw [sq_sqrt (NNReal.coe_nonneg v)]; unfold lapB; ring
  have h := lap_cancel (lam := √2 / ν) hs x
  simp only [lapDensF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [hb, show √2 * -x / ν = -(√2 / ν * x) by ring, show √2 * x / ν = √2 / ν * x by ring,
    show - -x - √2 / ν * √(v : ℝ) ^ 2 = x - √2 / ν * √(v : ℝ) ^ 2 by ring,
    show (-x - √2 / ν * √(v : ℝ) ^ 2) / √(v : ℝ) = -((x + √2 / ν * √(v : ℝ) ^ 2) / √(v : ℝ)) by
      ring, neg_sq]
  linear_combination -(ν / (√(v : ℝ) * √2) * (√(2 * π))⁻¹) * h

lemma hasDerivAt_lapCdfF_neg (hv : v ≠ 0) (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (fun y ↦ lapCdfF v ν (-y))
      (-(√2 / ν * (lapCdfF v ν (-x) - lapDensF v ν x))) x := by
  have h := (hasDerivAt_lapCdfF hv hν (-x)).comp x (hasDerivAt_neg x)
  refine h.congr_deriv ?_
  rw [lapDensF_neg hv]; ring

/-- `l'(Δ) = (√2/ν)(F(Δ) − F(−Δ))/(F(Δ) + F(−Δ))` for the Laplace prior. -/
lemma deriv_log_marg_laplace (hv : v ≠ 0) (hν : 0 < ν) :
    deriv (fun y ↦ Real.log (marg (lapPrior ν) v y))
      = fun y ↦ √2 / ν * (lapCdfF v ν y - lapCdfF v ν (-y))
          / (lapCdfF v ν y + lapCdfF v ν (-y)) := by
  ext x
  have hF := lapCdfF_pos v ν x
  have hF' := lapCdfF_pos v ν (-x)
  have hC : 0 < √2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2) := by positivity
  have hd := ((hasDerivAt_lapCdfF hv hν x).fun_add (hasDerivAt_lapCdfF_neg hv hν x)).const_mul
    (√2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2))
  have e : (fun y ↦ Real.log (marg (lapPrior ν) v y)) = fun y ↦ Real.log
      (√2 / ν / 2 * rexp ((√2 / ν) ^ 2 * v / 2) * (lapCdfF v ν y + lapCdfF v ν (-y))) := by
    ext y; rw [marg_laplace hv hν]
  rw [e, (hd.log (by positivity)).deriv]
  field_simp
  ring

/-! ### Eqs. (4) and (5) -/

/-- **Eq. (4).** Under the Laplace prior with mean `0` and variance `ν²`,
`E(μ | Δ) = w(Δ)(Δ + b) + (1 − w(Δ))(Δ − b)`. -/
theorem postMean_laplace (hv : v ≠ 0) (hν : 0 < ν) (Δ : ℝ) :
    postMean (lapPrior ν) v Δ
      = lapWeight v ν Δ * (Δ + lapB v ν) + (1 - lapWeight v ν Δ) * (Δ - lapB v ν) := by
  have := isProbabilityMeasure_lapPrior hν
  have hF := lapCdfF_pos v ν Δ
  have hF' := lapCdfF_pos v ν (-Δ)
  rw [tweedie_mean hv, deriv_log_marg_laplace hv hν]
  unfold lapWeight lapW lapB
  field_simp
  ring

/-- **Eq. (5).** Under the Laplace prior with mean `0` and variance `ν²`, with `v = σ²/N`,
`Var(μ | Δ) = v − (4v²/ν²) {(F(Δ) + F(−Δ)) f(Δ) − 2F(Δ)F(−Δ)}/(F(Δ) + F(−Δ))²`. -/
theorem postVar_laplace (hv : v ≠ 0) (hν : 0 < ν) (Δ : ℝ) :
    postVar (lapPrior ν) v Δ
      = v - 4 * v ^ 2 / ν ^ 2
        * (((lapCdfF v ν Δ + lapCdfF v ν (-Δ)) * lapDensF v ν Δ
            - 2 * lapCdfF v ν Δ * lapCdfF v ν (-Δ))
          / (lapCdfF v ν Δ + lapCdfF v ν (-Δ)) ^ 2) := by
  have := isProbabilityMeasure_lapPrior hν
  have hF := lapCdfF_pos v ν Δ
  have hF' := lapCdfF_pos v ν (-Δ)
  have hd1 := hasDerivAt_lapCdfF hv hν Δ
  have hd2 := hasDerivAt_lapCdfF_neg hv hν Δ
  have hq := ((hd1.fun_sub hd2).const_mul (√2 / ν)).fun_div (hd1.fun_add hd2)
    (by positivity)
  have hd : deriv (fun y ↦ √2 / ν * (lapCdfF v ν y - lapCdfF v ν (-y))
          / (lapCdfF v ν y + lapCdfF v ν (-y))) Δ = _ := hq.deriv
  rw [tweedie_var hv, deriv_log_marg_laplace hv hν, hd]
  generalize lapCdfF v ν Δ = A at *
  generalize lapCdfF v ν (-Δ) = B at *
  generalize lapDensF v ν Δ = g at *
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  field_simp
  ring_nf
  simp only [h2]
  ring

/-! ### §3.2: bounded bias correction -/

lemma lapB_nonneg (v : ℝ≥0) (hν : 0 < ν) : 0 ≤ lapB v ν := by unfold lapB; positivity

lemma postMean_laplace_eq_lapMean (hv : v ≠ 0) (hν : 0 < ν) (Δ : ℝ) :
    postMean (lapPrior ν) v Δ = lapMean (lapB v ν) (lapCdfF v ν) Δ := postMean_laplace hv hν Δ

/-- §3.2: under the Laplace prior the correction is bounded, `|E(μ | Δ) − Δ| ≤ b` for every `Δ`. -/
theorem postMean_laplace_bounded (hv : v ≠ 0) (hν : 0 < ν) (Δ : ℝ) :
    |postMean (lapPrior ν) v Δ - Δ| ≤ lapB v ν := by
  rw [postMean_laplace_eq_lapMean hv hν]
  exact lapMean_bounded (lapB_nonneg v hν) (lapCdfF_pos v ν) Δ

/-- For `Δ ≥ b`, `w(Δ) ≤ exp(−(Δ − b)²/(2v))`. -/
theorem lapWeight_le (hv : v ≠ 0) (hν : 0 < ν) {Δ : ℝ} (hΔ : lapB v ν ≤ Δ) :
    lapWeight v ν Δ ≤ rexp (-(Δ - lapB v ν) ^ 2 / (2 * v)) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 hv'
  have hb := lapB_nonneg v hν
  have hF := lapCdfF_pos v ν Δ
  have hF' := lapCdfF_pos v ν (-Δ)
  have hhalf : (1 : ℝ) / 2 ≤ cdf (gaussianReal 0 1) ((- -Δ - lapB v ν) / √(v : ℝ)) := by
    rw [← cdf_gaussianReal_self 0 one_ne_zero]
    exact monotone_cdf _ (div_nonneg (by linarith) hs.le)
  have htail : cdf (gaussianReal 0 1) ((-Δ - lapB v ν) / √(v : ℝ))
      ≤ rexp (-(Δ + lapB v ν) ^ 2 / (2 * v)) / 2 := by
    have h := one_sub_cdf_gaussianReal_le_exp_div_two
      (r := (Δ + lapB v ν) / √(v : ℝ)) (div_nonneg (by linarith) hs.le)
    rw [← cdf_gaussianReal_zero_one_neg, div_pow, sq_sqrt hv'.le] at h
    rw [show (-Δ - lapB v ν) / √(v : ℝ) = -((Δ + lapB v ν) / √(v : ℝ)) by ring]
    refine h.trans (le_of_eq ?_)
    congr 2
    field_simp
  have hup : lapCdfF v ν Δ
      ≤ rexp (-(Δ - lapB v ν) ^ 2 / (2 * v)) * lapCdfF v ν (-Δ) := by
    have hexp : rexp (√2 / ν * Δ) * rexp (-(Δ + lapB v ν) ^ 2 / (2 * v))
        = rexp (-(Δ - lapB v ν) ^ 2 / (2 * v)) * rexp (√2 / ν * -Δ) := by
      rw [← exp_add, ← exp_add]
      congr 1
      unfold lapB
      field_simp
      ring
    calc lapCdfF v ν Δ
        ≤ rexp (√2 / ν * Δ) * (rexp (-(Δ + lapB v ν) ^ 2 / (2 * v)) / 2) :=
          mul_le_mul_of_nonneg_left htail (exp_pos _).le
      _ = rexp (-(Δ - lapB v ν) ^ 2 / (2 * v)) * (rexp (√2 / ν * -Δ) * (1 / 2)) := by
          linear_combination (1 / 2) * hexp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hhalf (exp_pos _).le) (exp_pos _).le
  unfold lapWeight lapW
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos (exp_pos (-(Δ - lapB v ν) ^ 2 / (2 * (v : ℝ)))) hF]

lemma tendsto_lapWeight_atTop (hv : v ≠ 0) (hν : 0 < ν) :
    Tendsto (lapWeight v ν) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h1 : Tendsto (fun x : ℝ ↦ (x - lapB v ν) ^ 2 / (2 * v)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ (-lapB v ν) tendsto_id)
      |>.congr fun x ↦ by simp [sub_eq_add_neg]).atTop_div_const (by positivity)
  have h2 : Tendsto (fun x : ℝ ↦ rexp (-(x - lapB v ν) ^ 2 / (2 * v))) atTop (𝓝 0) := by
    refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr fun x ↦ ?_
    simp [neg_div]
  refine squeeze_zero' (Eventually.of_forall fun x ↦ (lapW_mem (lapCdfF_pos v ν) x).1.le) ?_ h2
  filter_upwards [eventually_ge_atTop (lapB v ν)] with x hx using lapWeight_le hv hν hx

/-- **§3.2, asymptote for large positive `Δ`:** `E(μ | Δ) − (Δ − b) → 0` as `Δ → ∞`, with
`b = √2 σ²/(Nν)`. -/
theorem tendsto_postMean_laplace_atTop (hv : v ≠ 0) (hν : 0 < ν) :
    Tendsto (fun Δ ↦ postMean (lapPrior ν) v Δ - (Δ - lapB v ν)) atTop (𝓝 0) := by
  have h := (tendsto_lapWeight_atTop hv hν).const_mul (2 * lapB v ν)
  rw [mul_zero] at h
  refine h.congr fun Δ ↦ ?_
  rw [postMean_laplace hv hν]; ring

/-- **§3.2, asymptote for large negative `Δ`:** `E(μ | Δ) − (Δ + b) → 0` as `Δ → −∞`. -/
theorem tendsto_postMean_laplace_atBot (hv : v ≠ 0) (hν : 0 < ν) :
    Tendsto (fun Δ ↦ postMean (lapPrior ν) v Δ - (Δ + lapB v ν)) atBot (𝓝 0) := by
  have h := ((tendsto_postMean_laplace_atTop hv hν).comp tendsto_neg_atBot_atTop).neg
  rw [neg_zero] at h
  refine h.congr fun Δ ↦ ?_
  simp only [Function.comp_apply]
  rw [postMean_laplace_eq_lapMean hv hν, postMean_laplace_eq_lapMean hv hν,
    lapMean_odd (lapCdfF_pos v ν)]
  ring

/-- **§3.2, bounded bias correction.** For the Laplace prior with mean `0` and variance `ν²`:
`|E(μ | Δ) − Δ| ≤ b` for every `Δ`, `E(μ | Δ) − (Δ − b) → 0` as `Δ → ∞`, and
`E(μ | Δ) − (Δ + b) → 0` as `Δ → −∞`, with `b = √2 σ²/(Nν)`. -/
theorem postMean_laplace_correction (hv : v ≠ 0) (hν : 0 < ν) :
    (∀ Δ, |postMean (lapPrior ν) v Δ - Δ| ≤ √2 * v / ν) ∧
      Tendsto (fun Δ ↦ postMean (lapPrior ν) v Δ - (Δ - √2 * v / ν)) atTop (𝓝 0) ∧
      Tendsto (fun Δ ↦ postMean (lapPrior ν) v Δ - (Δ + √2 * v / ν)) atBot (𝓝 0) :=
  ⟨postMean_laplace_bounded hv hν, tendsto_postMean_laplace_atTop hv hν,
    tendsto_postMean_laplace_atBot hv hν⟩

/-- **§3.2, the Gaussian contrast.** Under the prior `Normal(0, τ)` the size of the correction is
`|E(μ | Δ) − Δ| = v/(v + τ) |Δ|`, which increases without bound in `|Δ|`. -/
theorem abs_gauss_correction {τ : ℝ≥0} (hτ : τ ≠ 0) (hv : v ≠ 0) (Δ : ℝ) :
    |postMean (gaussianReal 0 τ) v Δ - Δ| = v / (v + τ) * |Δ| ∧ 0 < (v : ℝ) / (v + τ) := by
  have hτ' : (0 : ℝ) < τ := by positivity
  have hv' : (0 : ℝ) < v := by positivity
  have hp : 0 < (v : ℝ) / (v + τ) := by positivity
  refine ⟨?_, hp⟩
  rw [postMean_gaussianReal hτ hv, show (τ : ℝ) / (v + τ) * Δ - Δ = -(v / (v + τ) * Δ) by
    field_simp; ring, abs_neg, abs_mul, abs_of_pos hp]

end DengLiLu
end ExperimentLib
