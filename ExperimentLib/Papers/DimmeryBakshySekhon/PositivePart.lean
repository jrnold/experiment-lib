/-
Positive-part James–Stein dominance in the canonical problem `y ~ N(θ, I_d)`, `d ≥ 3`, shrinking
toward zero (Baranchik 1964; Lehmann & Casella 1998, Thm 5.5.4). Dimmery, Bakshy & Sekhon
(arXiv:1904.12918v1) use the positive-part estimator (Eq. (1)); PaperLib supplies Stein's risk
identity and the dominance of the ordinary James–Stein estimator (`jamesStein_mse_lt_ml`), which
this file extends to the positive part.

* `norm_jsPlus_sub_sq`: `‖δ⁺(y) − θ‖² = ‖δᴶˢ(y) − θ‖² − a(y)²‖y‖² − 2 a(y) ⟪θ, y⟫`, with
  `a(y) = (c/‖y‖² − 1)⁺` the extra shrinkage of the positive part.
* `integral_mul_inner_nonneg`: for `h ≥ 0` even, `E_θ[h(y) ⟪θ, y⟫] ≥ 0`. The proof pairs `y` with
  `−y`: the `N(θ, I)` and `N(−θ, I)` densities differ by a factor `exp(2⟪θ, y⟫)`, so
  `2 E_θ[h ⟪θ, y⟫] = ∫ h(y) ⟪θ, y⟫ (p_θ(y) − p_{−θ}(y)) dy ≥ 0`.
* `jsPlus_risk_le`, `jsPlus_risk_lt`: `E‖δ⁺ − θ‖² ≤ E‖δᴶˢ − θ‖² < d`.
-/
module

public import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Affine

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

namespace ExperimentLib
namespace DimmeryBakshySekhon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-part James–Stein estimator toward zero, `(1 − (d − 2)/‖y‖²)⁺ y`. -/
noncomputable def jsPlus (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  max 0 (1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2) • y

/-- The extra shrinkage of the positive part, `a(y) = ((d − 2)/‖y‖² − 1)⁺`. -/
noncomputable def ppExcess (y : EuclideanSpace ℝ ι) : ℝ :=
  max 0 (((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2 - 1)

omit [DecidableEq ι] in
lemma measurable_ppExcess : Measurable (ppExcess : EuclideanSpace ℝ ι → ℝ) := by
  unfold ppExcess; fun_prop

omit [DecidableEq ι] in
lemma measurable_jsPlus : Measurable (jsPlus : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  unfold jsPlus; fun_prop

omit [DecidableEq ι] in
lemma ppExcess_nonneg (y : EuclideanSpace ℝ ι) : 0 ≤ ppExcess y := le_max_left _ _

omit [DecidableEq ι] in
lemma ppExcess_neg (y : EuclideanSpace ℝ ι) : ppExcess (-y) = ppExcess y := by
  simp [ppExcess]

omit [DecidableEq ι] in
/-- The pointwise risk identity between the positive part and the ordinary estimator. -/
theorem norm_jsPlus_sub_sq (y θ : EuclideanSpace ℝ ι) :
    ‖jsPlus y - θ‖ ^ 2 = ‖PaperLib.ProbabilityTheory.jamesSteinEstimator y - θ‖ ^ 2
      - ppExcess y ^ 2 * ‖y‖ ^ 2 - 2 * (ppExcess y * ⟪θ, y⟫) := by
  set t : ℝ := 1 - ((Fintype.card ι : ℝ) - 2) / ‖y‖ ^ 2 with ht
  have hexc : ppExcess y = max 0 (-t) := by simp only [ppExcess, ht]; ring_nf
  have hjs : PaperLib.ProbabilityTheory.jamesSteinEstimator y = t • y := rfl
  have hp : jsPlus y = max 0 t • y := rfl
  rw [hexc, hjs, hp]
  have expand : ∀ s : ℝ, ‖s • y - θ‖ ^ 2 = s ^ 2 * ‖y‖ ^ 2 - 2 * (s * ⟪θ, y⟫) + ‖θ‖ ^ 2 := by
    intro s
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
      real_inner_comm]
  rw [expand, expand]
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

omit [DecidableEq ι] in
lemma ppExcess_sq_mul_le (y : EuclideanSpace ℝ ι) :
    ppExcess y ^ 2 * ‖y‖ ^ 2 ≤ ((Fintype.card ι : ℝ) - 2) ^ 2 * (‖y‖ ^ 2)⁻¹ := by
  set c : ℝ := (Fintype.card ι : ℝ) - 2
  rcases (ppExcess_nonneg y).lt_or_eq with hpos | hzero
  · have ha : ppExcess y = c / ‖y‖ ^ 2 - 1 := by
      unfold ppExcess at hpos ⊢
      rcases le_total 0 (c / ‖y‖ ^ 2 - 1) with h | h
      · exact max_eq_right h
      · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
    have hy : ‖y‖ ^ 2 ≠ 0 := by
      intro h0; rw [ha, h0, div_zero] at hpos; linarith
    have hy' : 0 < ‖y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hy)
    have hlt : ppExcess y < c / ‖y‖ ^ 2 := by rw [ha]; linarith
    have hsq : ppExcess y ^ 2 ≤ (c / ‖y‖ ^ 2) ^ 2 := pow_le_pow_left₀ hpos.le hlt.le 2
    calc ppExcess y ^ 2 * ‖y‖ ^ 2 ≤ (c / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq hy'.le
      _ = c ^ 2 * (‖y‖ ^ 2)⁻¹ := by field_simp
  · rw [← hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))

omit [DecidableEq ι] in
lemma abs_ppExcess_mul_inner_le (y θ : EuclideanSpace ℝ ι) :
    |ppExcess y * ⟪θ, y⟫| ≤ ‖θ‖ * (1 + ((Fintype.card ι : ℝ) - 2) ^ 2 * (‖y‖ ^ 2)⁻¹) := by
  have h1 : |ppExcess y * ⟪θ, y⟫| ≤ ‖θ‖ * (ppExcess y * ‖y‖) := by
    rw [abs_mul, abs_of_nonneg (ppExcess_nonneg y)]
    calc ppExcess y * |⟪θ, y⟫| ≤ ppExcess y * (‖θ‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm θ y) (ppExcess_nonneg y)
      _ = _ := by ring
  have h2 : ppExcess y * ‖y‖ ≤ 1 + ppExcess y ^ 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (ppExcess y * ‖y‖ - 1)]
  calc _ ≤ ‖θ‖ * (ppExcess y * ‖y‖) := h1
    _ ≤ ‖θ‖ * (1 + ((Fintype.card ι : ℝ) - 2) ^ 2 * (‖y‖ ^ 2)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg θ)
      linarith [ppExcess_sq_mul_le y]

/-- The density of `N(θ, I)` at `y`: a constant times `exp(−‖y − θ‖²/2)`. -/
lemma pdfReal_one (θ y : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix ι ι ℝ) y =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖y - θ‖ ^ 2 / 2) := by
  simp [TauCeti.Probability.multivariateGaussianPDFReal_def]

lemma map_neg_multivariateGaussian_one (θ : EuclideanSpace ℝ ι) :
    (multivariateGaussian θ (1 : Matrix ι ι ℝ)).map (fun y => -y) =
      multivariateGaussian (-θ) (1 : Matrix ι ι ℝ) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian θ Matrix.PosSemidef.one 0 (-1)
  simpa using h

/-- **Sign lemma.** For `y ~ N(θ, I)` and an even nonnegative weight `h`,
`E[h(y) ⟪θ, y⟫] ≥ 0`. -/
theorem integral_mul_inner_nonneg (θ : EuclideanSpace ℝ ι) {h : EuclideanSpace ℝ ι → ℝ}
    (hh : Measurable h) (h0 : ∀ y, 0 ≤ h y) (heven : ∀ y, h (-y) = h y)
    (hint : Integrable (fun y => h y * ⟪θ, y⟫) (multivariateGaussian θ 1)) :
    0 ≤ ∫ y, h y * ⟪θ, y⟫ ∂(multivariateGaussian θ 1) := by
  set f : EuclideanSpace ℝ ι → ℝ := fun y => h y * ⟪θ, y⟫ with hf
  have fmeas : Measurable f := hh.mul (by fun_prop)
  have fodd : ∀ y, f (-y) = -f y := fun y => by simp [hf, heven, inner_neg_right]
  -- `E_{−θ} f = −E_θ f`.
  have hneg_int : ∫ y, f y ∂(multivariateGaussian (-θ) 1) =
      -∫ y, f y ∂(multivariateGaussian θ 1) := by
    rw [← map_neg_multivariateGaussian_one, integral_map (by fun_prop) fmeas.aestronglyMeasurable]
    simp_rw [fodd]; exact integral_neg _
  have hint' : Integrable f (multivariateGaussian (-θ) 1) := by
    rw [← map_neg_multivariateGaussian_one, integrable_map_measure fmeas.aestronglyMeasurable
      (by fun_prop)]
    have : f ∘ (fun y => -y) = fun y => -f y := funext fodd
    rw [this]; exact hint.neg
  -- Pass to Lebesgue densities.
  have hdens : ∀ m : EuclideanSpace ℝ ι, multivariateGaussian m (1 : Matrix ι ι ℝ) =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m 1) :=
    fun m => TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m
  have hpdf_meas := fun m : EuclideanSpace ℝ ι =>
    TauCeti.Probability.measurable_multivariateGaussianPDF m (1 : Matrix ι ι ℝ)
  have hpdf_lt := fun m : EuclideanSpace ℝ ι => Filter.Eventually.of_forall
    (f := MeasureTheory.ae (volume : Measure (EuclideanSpace ℝ ι)))
    (TauCeti.Probability.multivariateGaussianPDF_lt_top m (1 : Matrix ι ι ℝ))
  have htoReal : ∀ m y, (TauCeti.Probability.multivariateGaussianPDF m
      (1 : Matrix ι ι ℝ) y).toReal = TauCeti.Probability.multivariateGaussianPDFReal m 1 y :=
    fun m y => TauCeti.Probability.toReal_multivariateGaussianPDF m 1 y
  have hint_vol : ∀ m, Integrable f (multivariateGaussian m 1) →
      Integrable (fun y => TauCeti.Probability.multivariateGaussianPDFReal m 1 y * f y) volume := by
    intro m hm
    rw [hdens, integrable_withDensity_iff_integrable_smul' (hpdf_meas m) (hpdf_lt m)] at hm
    simpa [htoReal, smul_eq_mul] using hm
  have hint_eq : ∀ m, ∫ y, f y ∂(multivariateGaussian m 1) =
      ∫ y, TauCeti.Probability.multivariateGaussianPDFReal m 1 y * f y := by
    intro m
    rw [hdens, integral_withDensity_eq_integral_toReal_smul (hpdf_meas m) (hpdf_lt m)]
    simp [htoReal, smul_eq_mul]
  -- The paired integrand is pointwise nonnegative.
  have hpt : ∀ y, 0 ≤ (TauCeti.Probability.multivariateGaussianPDFReal θ 1 y -
      TauCeti.Probability.multivariateGaussianPDFReal (-θ) 1 y) * f y := by
    intro y
    rw [pdfReal_one, pdfReal_one, sub_neg_eq_add, hf]
    have hC : 0 < (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
    have key : ‖y + θ‖ ^ 2 - ‖y - θ‖ ^ 2 = 4 * ⟪θ, y⟫ := by
      rw [@norm_add_sq_real, @norm_sub_sq_real, real_inner_comm]; ring
    rcases le_total 0 ⟪θ, y⟫ with hs | hs
    · have hexp : exp (-‖y + θ‖ ^ 2 / 2) ≤ exp (-‖y - θ‖ ^ 2 / 2) :=
        exp_le_exp.2 (by linarith)
      exact mul_nonneg (by nlinarith) (mul_nonneg (h0 y) hs)
    · have hexp : exp (-‖y - θ‖ ^ 2 / 2) ≤ exp (-‖y + θ‖ ^ 2 / 2) :=
        exp_le_exp.2 (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (mul_nonpos_of_nonneg_of_nonpos (h0 y) hs)
  have hsum : 0 ≤ ∫ y, f y ∂(multivariateGaussian θ 1) - ∫ y,
    f y ∂(multivariateGaussian (-θ) 1) := by
    rw [hint_eq, hint_eq, ← integral_sub (hint_vol θ hint) (hint_vol (-θ) hint')]
    refine integral_nonneg fun y => ?_
    have := hpt y; simpa [sub_mul] using this
  rw [hneg_int] at hsum
  linarith

section Dominance

variable (hcard : 3 ≤ Fintype.card ι)
include hcard

lemma integrable_norm_jamesStein_sub_sq (θ : EuclideanSpace ℝ ι) :
    Integrable (fun y => ‖PaperLib.ProbabilityTheory.jamesSteinEstimator y - θ‖ ^ 2)
      (multivariateGaussian θ 1) := by
  have h := (PaperLib.ProbabilityTheory.memLp_two_jamesSteinEstimator_multivariateGaussian
    hcard θ).sub (memLp_const θ)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

lemma integrable_ppExcess_sq_mul (θ : EuclideanSpace ℝ ι) :
    Integrable (fun y => ppExcess y ^ 2 * ‖y‖ ^ 2) (multivariateGaussian θ 1) := by
  refine Integrable.mono'
    ((PaperLib.ProbabilityTheory.integrable_inv_norm_sq_multivariateGaussian hcard θ).const_mul
      (((Fintype.card ι : ℝ) - 2) ^ 2))
    ((measurable_ppExcess.pow_const 2).mul (by fun_prop)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact ppExcess_sq_mul_le y

lemma integrable_ppExcess_mul_inner (θ : EuclideanSpace ℝ ι) :
    Integrable (fun y => ppExcess y * ⟪θ, y⟫) (multivariateGaussian θ 1) := by
  refine Integrable.mono'
    (((integrable_const 1).add
      ((PaperLib.ProbabilityTheory.integrable_inv_norm_sq_multivariateGaussian hcard θ).const_mul
        (((Fintype.card ι : ℝ) - 2) ^ 2))).const_mul ‖θ‖)
    (measurable_ppExcess.mul (by fun_prop)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => by
    simpa [Real.norm_eq_abs] using abs_ppExcess_mul_inner_le y θ

lemma integrable_norm_jsPlus_sub_sq (θ : EuclideanSpace ℝ ι) :
    Integrable (fun y => ‖jsPlus y - θ‖ ^ 2) (multivariateGaussian θ 1) := by
  simp_rw [norm_jsPlus_sub_sq]
  exact ((integrable_norm_jamesStein_sub_sq hcard θ).sub
    (integrable_ppExcess_sq_mul hcard θ)).sub ((integrable_ppExcess_mul_inner hcard θ).const_mul 2)

/-- **Positive part dominates James–Stein** (Baranchik 1964): `E‖δ⁺ − θ‖² ≤ E‖δᴶˢ − θ‖²`. -/
theorem jsPlus_risk_le (θ : EuclideanSpace ℝ ι) :
    ∫ y, ‖jsPlus y - θ‖ ^ 2 ∂(multivariateGaussian θ 1) ≤
      ∫ y, ‖PaperLib.ProbabilityTheory.jamesSteinEstimator y - θ‖ ^ 2
        ∂(multivariateGaussian θ 1) := by
  have hI1 := integrable_norm_jamesStein_sub_sq hcard θ
  have hI2 := integrable_ppExcess_sq_mul hcard θ
  have hI3 := integrable_ppExcess_mul_inner hcard θ
  have e1 := integral_sub (hI1.sub hI2) (hI3.const_mul 2)
  have e2 := integral_sub hI1 hI2
  simp only [Pi.sub_apply] at e1 e2
  simp_rw [norm_jsPlus_sub_sq]
  rw [e1, e2, integral_const_mul]
  have h2 : 0 ≤ ∫ y, ppExcess y ^ 2 * ‖y‖ ^ 2 ∂(multivariateGaussian θ 1) :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ ∫ y, ppExcess y * ⟪θ, y⟫ ∂(multivariateGaussian θ 1) :=
    integral_mul_inner_nonneg θ measurable_ppExcess ppExcess_nonneg ppExcess_neg hI3
  linarith

/-- **Positive-part James–Stein dominates the MLE** in dimension `d ≥ 3`:
`E‖δ⁺(y) − θ‖² < d = E‖y − θ‖²` for every `θ`. -/
theorem jsPlus_risk_lt (θ : EuclideanSpace ℝ ι) :
    ∫ y, ‖jsPlus y - θ‖ ^ 2 ∂(multivariateGaussian θ 1) < Fintype.card ι :=
  (jsPlus_risk_le hcard θ).trans_lt (PaperLib.ProbabilityTheory.jamesStein_mse_lt_ml hcard θ)

end Dominance

end DimmeryBakshySekhon
end ExperimentLib
