module

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaQuantile

/-!
# The mean of a truncated chi-squared variable

For `X` with the chi-squared distribution with `k` degrees of freedom, the mean of `X` given
`X ≤ a` is `k` times

  `chiSqRatio k a = P(χ²_{k+2} ≤ a) / P(χ²_k ≤ a)`,

which is the factor by which conditioning on the ball of squared radius `a` shrinks the variance of
each coordinate of a standard normal vector in dimension `k` [morgan2012rerandomization].

## Main definitions

* `chiSqRatio`: the ratio.

## Main results

* `setIntegral_id_mul_chiSquaredMeasure`: weighting `χ²_k` by `x` gives `k` times `χ²_{k+2}`.
* `chiSqRatio_eq_lowerIncompleteGamma`: the ratio in terms of incomplete gamma functions.
* `chiSqRatio_pos`, `chiSqRatio_lt_one`, `chiSqRatio_strictMonoOn`: it lies between zero and one,
  and increases with the threshold.
* `chiSqRatio_quantile_lt`: at a fixed probability `P(χ²_k ≤ a)` it increases with `k`.
* `cdf_mul_cdf_lt_sq`: `P(χ²_{k+4} ≤ a) P(χ²_k ≤ a) < P(χ²_{k+2} ≤ a)²`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open MeasureTheory Set TauCeti TauCeti.Probability

namespace ProbabilityTheory

variable {k a : ℝ}

/-- `P(χ²_{k+2} ≤ a) / P(χ²_k ≤ a)`. -/
noncomputable def chiSqRatio (k a : ℝ) : ℝ :=
  cdf (chiSquaredMeasure (k + 2)) a / cdf (chiSquaredMeasure k) a

lemma id_mul_chiSquaredPDFReal (hk : 0 < k) (x : ℝ) :
    x * chiSquaredPDFReal k x = k * chiSquaredPDFReal (k + 2) x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [chiSquaredPDFReal_of_neg hx, chiSquaredPDFReal_of_neg hx, mul_zero, mul_zero]
  rw [chiSquaredPDFReal_of_nonneg hx, chiSquaredPDFReal_of_nonneg hx,
    show (k + 2) / 2 = k / 2 + 1 by ring, Real.Gamma_add_one (by positivity),
    Real.rpow_add two_pos, Real.rpow_one, add_sub_cancel_right]
  have hG : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : (2 : ℝ) ^ (k / 2) ≠ 0 := by positivity
  rcases hx.eq_or_lt with rfl | hx0
  · have h0 : (0 : ℝ) ^ (k / 2) = 0 := Real.zero_rpow (by positivity)
    rw [h0]
    ring
  · have h : x ^ (k / 2) = x ^ (k / 2 - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
    rw [h]
    field_simp

/-- Weighting the chi-squared distribution by `x` adds two degrees of freedom. -/
theorem setIntegral_id_mul_chiSquaredMeasure (hk : 0 < k) (s : Set ℝ) (hs : MeasurableSet s)
    (g : ℝ → ℝ) : ∫ x in s, x * g x ∂chiSquaredMeasure k =
      k * ∫ x in s, g x ∂chiSquaredMeasure (k + 2) := by
  have hk2 : 0 < k + 2 := by linarith
  have hd : ∀ j : ℝ, 0 < j → ∀ f : ℝ → ℝ, ∫ x in s, f x ∂chiSquaredMeasure j =
      ∫ x in s, chiSquaredPDFReal j x * f x := fun j hj f ↦ by
    rw [chiSquaredMeasure_eq_withDensity hj, restrict_withDensity hs,
      integral_withDensity_eq_integral_toReal_smul (measurable_chiSquaredPDF j)
        (ae_of_all _ fun x ↦ by rw [chiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul]
    rw [chiSquaredPDF_eq_ofReal, ENNReal.toReal_ofReal (chiSquaredPDFReal_nonneg hj.le x)]
  rw [hd k hk, hd (k + 2) hk2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  linear_combination g x * id_mul_chiSquaredPDFReal hk x

lemma cdf_chiSquared_eq_real (hk : 0 < k) (a : ℝ) :
    cdf (chiSquaredMeasure k) a = (chiSquaredMeasure k).real (Iic a) := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  exact cdf_eq_real _ _

/-- The mean of `χ²_k` over `x ≤ a` is `k P(χ²_{k+2} ≤ a)`. -/
theorem setIntegral_Iic_id_chiSquaredMeasure (hk : 0 < k) (a : ℝ) :
    ∫ x in Iic a, x ∂chiSquaredMeasure k = k * cdf (chiSquaredMeasure (k + 2)) a := by
  have h := setIntegral_id_mul_chiSquaredMeasure hk (Iic a) measurableSet_Iic fun _ ↦ 1
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h
  rw [h, cdf_chiSquared_eq_real (by linarith)]

/-- The second moment of `χ²_k` over `x ≤ a` is `k (k + 2) P(χ²_{k+4} ≤ a)`. -/
theorem setIntegral_Iic_sq_chiSquaredMeasure (hk : 0 < k) (a : ℝ) :
    ∫ x in Iic a, x ^ 2 ∂chiSquaredMeasure k =
      k * (k + 2) * cdf (chiSquaredMeasure (k + 4)) a := by
  have h := setIntegral_id_mul_chiSquaredMeasure hk (Iic a) measurableSet_Iic fun x ↦ x
  simp only [← sq] at h
  rw [h, setIntegral_Iic_id_chiSquaredMeasure (by linarith), show k + 2 + 2 = k + 4 by ring]
  ring

lemma cdf_chiSquared_pos (hk : 0 < k) (ha : 0 < a) : 0 < cdf (chiSquaredMeasure k) a := by
  rw [cdf_chiSquaredMeasure_eq hk]
  exact regularizedGamma_pos (by positivity) (by positivity)

/-- The recurrence for the distribution function in the degrees of freedom. -/
lemma cdf_chiSquared_add_two (hk : 0 < k) (ha : 0 ≤ a) :
    cdf (chiSquaredMeasure (k + 2)) a = cdf (chiSquaredMeasure k) a -
      (a / 2) ^ (k / 2) * Real.exp (-(a / 2)) / Real.Gamma (k / 2 + 1) := by
  rw [cdf_chiSquaredMeasure_eq (by linarith), cdf_chiSquaredMeasure_eq hk,
    show (k + 2) / 2 = k / 2 + 1 by ring, regularizedGamma_add_one (by positivity) (by positivity)]

lemma integrableOn_id_chiSquaredMeasure (hk : 0 < k) (s : Set ℝ) :
    IntegrableOn (fun x ↦ x) s (chiSquaredMeasure k) := by
  have h := (integrable_rpow_chiSquaredMeasure_iff hk 1).2 (by linarith)
  simp only [Real.rpow_one] at h
  exact h.integrableOn

/-- The mean over `x ≤ a` is less than `a` times the probability. -/
lemma mul_cdf_add_two_lt (hk : 0 < k) (ha : 0 < a) :
    k * cdf (chiSquaredMeasure (k + 2)) a < a * cdf (chiSquaredMeasure k) a := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hc : IntegrableOn (fun _ ↦ a) (Iic a) (chiSquaredMeasure k) := integrable_const _
  have hi := integrableOn_id_chiSquaredMeasure hk (Iic a)
  have h0 : 0 < ∫ x in Iic a, (a - x) ∂chiSquaredMeasure k := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have h1 : Iic (a / 2) ⊆ (Function.support fun x ↦ a - x) ∩ Iic a := fun x hx ↦ by
        simp only [mem_Iic] at hx
        exact ⟨by simp only [Function.mem_support]; linarith, by simp only [mem_Iic]; linarith⟩
      refine lt_of_lt_of_le ?_ (measure_mono h1)
      have h2 := cdf_chiSquared_pos hk (half_pos ha)
      rw [cdf_chiSquared_eq_real hk] at h2
      exact (measureReal_pos_iff (by finiteness)).1 h2
    · exact (ae_restrict_mem measurableSet_Iic).mono fun x hx ↦ sub_nonneg.2 hx
    · exact hc.sub hi
  rw [integral_sub hc hi, setIntegral_Iic_id_chiSquaredMeasure hk, setIntegral_const, smul_eq_mul,
    ← cdf_chiSquared_eq_real hk] at h0
  linarith

/-- The ratio in terms of the incomplete gamma function. -/
theorem chiSqRatio_eq_lowerIncompleteGamma (hk : 0 < k) (a : ℝ) :
    chiSqRatio k a = 2 / k * (lowerIncompleteGamma (k / 2 + 1) (a / 2) /
      lowerIncompleteGamma (k / 2) (a / 2)) := by
  have hG : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [chiSqRatio, cdf_chiSquaredMeasure_eq (by linarith), cdf_chiSquaredMeasure_eq hk,
    show (k + 2) / 2 = k / 2 + 1 by ring, regularizedGamma_eq_div, regularizedGamma_eq_div,
    Real.Gamma_add_one (by positivity)]
  rcases eq_or_ne (lowerIncompleteGamma (k / 2) (a / 2)) 0 with h | h
  · simp [h]
  · field_simp

/-- The conditional mean of `χ²_k` given `x ≤ a`, divided by `k`, is the ratio. -/
theorem setIntegral_Iic_id_div_cdf (hk : 0 < k) (a : ℝ) :
    (∫ x in Iic a, x ∂chiSquaredMeasure k) / cdf (chiSquaredMeasure k) a = k * chiSqRatio k a := by
  rw [setIntegral_Iic_id_chiSquaredMeasure hk, chiSqRatio, mul_div_assoc]

theorem chiSqRatio_pos (hk : 0 < k) (ha : 0 < a) : 0 < chiSqRatio k a :=
  div_pos (cdf_chiSquared_pos (by linarith) ha) (cdf_chiSquared_pos hk ha)

theorem chiSqRatio_nonneg (k a : ℝ) : 0 ≤ chiSqRatio k a :=
  div_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)

theorem chiSqRatio_lt_one (hk : 0 < k) (ha : 0 < a) : chiSqRatio k a < 1 := by
  rw [chiSqRatio, div_lt_one (cdf_chiSquared_pos hk ha), cdf_chiSquared_add_two hk ha.le]
  have : 0 < (a / 2) ^ (k / 2) * Real.exp (-(a / 2)) / Real.Gamma (k / 2 + 1) :=
    div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  linarith

/-- The ratio increases with the threshold. -/
theorem chiSqRatio_strictMonoOn (hk : 0 < k) : StrictMonoOn (chiSqRatio k) (Ioi 0) := by
  intro a ha b hb hab
  rw [mem_Ioi] at ha hb
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [chiSqRatio, chiSqRatio, div_lt_div_iff₀ (cdf_chiSquared_pos hk ha) (cdf_chiSquared_pos hk hb)]
  have hd : 0 ≤ cdf (chiSquaredMeasure k) b - cdf (chiSquaredMeasure k) a :=
    sub_nonneg.2 (monotone_cdf _ hab.le)
  have hsplit : ∀ f : ℝ → ℝ, IntegrableOn f (Iic a) (chiSquaredMeasure k) →
      IntegrableOn f (Ioc a b) (chiSquaredMeasure k) →
      ∫ x in Iic b, f x ∂chiSquaredMeasure k = ∫ x in Iic a, f x ∂chiSquaredMeasure k +
        ∫ x in Ioc a b, f x ∂chiSquaredMeasure k := fun f h1 h2 ↦ by
    rw [← Iic_union_Ioc_eq_Iic hab.le]
    exact setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc h1 h2
  have h1 := hsplit (fun x ↦ x) (integrableOn_id_chiSquaredMeasure hk _)
    (integrableOn_id_chiSquaredMeasure hk _)
  have h2 := hsplit (fun _ ↦ 1) (integrable_const _) (integrable_const _)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h2
  rw [← cdf_chiSquared_eq_real hk, ← cdf_chiSquared_eq_real hk] at h2
  have h3 : a * (chiSquaredMeasure k).real (Ioc a b) ≤ ∫ x in Ioc a b, x ∂chiSquaredMeasure k := by
    have h := setIntegral_mono_on (μ := chiSquaredMeasure k) (s := Ioc a b) (f := fun _ ↦ a)
      (g := fun x ↦ x) (integrable_const _) (integrableOn_id_chiSquaredMeasure hk _)
      measurableSet_Ioc fun x hx ↦ hx.1.le
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  rw [setIntegral_Iic_id_chiSquaredMeasure hk, setIntegral_Iic_id_chiSquaredMeasure hk] at h1
  have h4 := mul_cdf_add_two_lt hk ha
  have h5 := cdf_chiSquared_pos hk ha
  have h6 : cdf (chiSquaredMeasure k) a < cdf (chiSquaredMeasure k) b := by
    rw [cdf_chiSquaredMeasure_eq hk, cdf_chiSquaredMeasure_eq hk]
    exact strictMonoOn_regularizedGamma (by positivity) (mem_Ici.2 (by positivity))
      (mem_Ici.2 (by positivity)) (by linarith)
  set Fa := cdf (chiSquaredMeasure k) a
  set Fb := cdf (chiSquaredMeasure k) b
  set Ga := cdf (chiSquaredMeasure (k + 2)) a
  set Gb := cdf (chiSquaredMeasure (k + 2)) b
  have h7 : (chiSquaredMeasure k).real (Ioc a b) = Fb - Fa := by linarith
  rw [h7] at h3
  have h8 : k * (Ga * Fb) < k * (Gb * Fa) := by
    nlinarith [mul_lt_mul_of_pos_right h4 (sub_pos.2 h6), mul_le_mul_of_nonneg_right h3 h5.le]
  exact lt_of_mul_lt_mul_left h8 hk.le

lemma cdf_quantile_chiSquared (hk : 0 < k) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    cdf (chiSquaredMeasure k) ((chiSquaredMeasure k).quantile u) = u := by
  rw [quantile_chiSquaredMeasure hk.le hu, cdf_chiSquaredMeasure_eq hk,
    mul_div_cancel_left₀ _ two_ne_zero, regularizedGamma_inverseRegularizedGamma (by positivity) hu]

/-- At a fixed probability of `χ²_k ≤ a`, the ratio increases with the degrees of freedom. -/
theorem chiSqRatio_quantile_lt {k₁ k₂ u : ℝ} (hk₁ : 0 < k₁) (hk : k₁ < k₂) (hu : u ∈ Ioo 0 1) :
    chiSqRatio k₁ ((chiSquaredMeasure k₁).quantile u) <
      chiSqRatio k₂ ((chiSquaredMeasure k₂).quantile u) := by
  have hk₂ := hk₁.trans hk
  rw [chiSqRatio, chiSqRatio, cdf_quantile_chiSquared hk₁ hu, cdf_quantile_chiSquared hk₂ hu]
  refine div_lt_div_of_pos_right ?_ hu.1
  rw [quantile_chiSquaredMeasure hk₁.le hu, quantile_chiSquaredMeasure hk₂.le hu,
    cdf_chiSquaredMeasure_eq (by linarith), cdf_chiSquaredMeasure_eq (by linarith),
    mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
    show (k₁ + 2) / 2 = k₁ / 2 + 1 by ring, show (k₂ + 2) / 2 = k₂ / 2 + 1 by ring]
  exact Real.regularizedGamma_add_inverse_lt (by positivity) (by linarith) one_pos hu

/-- A Turán-type inequality for the chi-squared distribution function in the degrees of freedom. -/
theorem cdf_mul_cdf_lt_sq (hk : 0 < k) (ha : 0 < a) :
    cdf (chiSquaredMeasure (k + 4)) a * cdf (chiSquaredMeasure k) a <
      cdf (chiSquaredMeasure (k + 2)) a ^ 2 := by
  have h1 := cdf_chiSquared_add_two hk ha.le
  have h2 := cdf_chiSquared_add_two (k := k + 2) (by linarith) ha.le
  have h3 := mul_cdf_add_two_lt (k := k + 2) (by linarith) ha
  rw [show k + 2 + 2 = k + 4 by ring] at h2 h3
  have hG : 0 < Real.Gamma (k / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  set c := (a / 2) ^ (k / 2) * Real.exp (-(a / 2)) / Real.Gamma (k / 2 + 1) with hc
  have hc0 : 0 < c := div_pos (by positivity) hG
  have hc2 : (a / 2) ^ ((k + 2) / 2) * Real.exp (-(a / 2)) / Real.Gamma ((k + 2) / 2 + 1) =
      c * (a / (k + 2)) := by
    rw [hc, show (k + 2) / 2 = k / 2 + 1 by ring,
      Real.Gamma_add_one (s := k / 2 + 1) (by positivity),
      Real.rpow_add_one (by positivity)]
    field_simp
  rw [hc2] at h2
  set F := cdf (chiSquaredMeasure (k + 2)) a
  set F4 := cdf (chiSquaredMeasure (k + 4)) a
  have hF : cdf (chiSquaredMeasure k) a = F + c := by linarith
  rw [hF]
  have hk2 : 0 < k + 2 := by linarith
  have h4 : F4 * (k + 2) = F * (k + 2) - c * a := by
    rw [h2]; field_simp
  have h5 : 0 < (a * F - (k + 2) * F4) * c := mul_pos (by linarith) hc0
  have h6 : (k + 2) * (F4 * (F + c)) < (k + 2) * F ^ 2 := by
    have h7 : (k + 2) * (F4 * (F + c)) = (F * (k + 2) - c * a) * (F + c) := by rw [← h4]; ring
    have h8 : (a * F - (k + 2) * F4) * c = (a * F - (F * (k + 2) - c * a)) * c := by rw [← h4]; ring
    rw [h8] at h5
    rw [h7]
    linarith
  exact lt_of_mul_lt_mul_left h6 hk2.le

end ProbabilityTheory
