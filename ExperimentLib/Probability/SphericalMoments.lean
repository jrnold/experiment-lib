module

public import PaperLib.Probability.Distributions.Elliptical

/-!
# First and second moments of a spherically symmetric distribution

A finite measure on a Euclidean space that is invariant under all linear isometries has mean zero,
and its second moments are those of a multiple of the identity:
`∫ ⟪u, x⟫ ⟪v, x⟫ = ⟪u, v⟫ (∫ ‖x‖²) / d` in dimension `d`. Spherical symmetry is kept by restriction
to a set that depends only on the norm.

## Main results

* `IsSphericallySymmetric.integral_inner`: linear functions have mean zero.
* `IsSphericallySymmetric.integral_inner_mul_inner`: the second moments.
* `IsSphericallySymmetric.integral_sq_mul_sq`: the mean of `⟪u, x⟫² ⟪v, x⟫²` for orthonormal
  `u` and `v` is `(∫ ‖x‖⁴) / (d (d + 2))`.
* `IsSphericallySymmetric.restrict`: restriction to a set that every isometry preserves.
-/

public section

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E}

/-- Integrals against a spherically symmetric measure do not change under an isometry. -/
lemma IsSphericallySymmetric.integral_comp (hμ : IsSphericallySymmetric μ) (U : E ≃ₗᵢ[ℝ] E)
    (f : E → ℝ) : ∫ x, f (U x) ∂μ = ∫ x, f x ∂μ := by
  conv_rhs => rw [← hμ U]
  exact (U.toHomeomorph.measurableEmbedding.integral_map f).symm

/-- A linear function has mean zero under a spherically symmetric measure. -/
theorem IsSphericallySymmetric.integral_inner (hμ : IsSphericallySymmetric μ) (u : E) :
    ∫ x, ⟪u, x⟫ ∂μ = 0 := by
  have h := hμ.integral_comp (LinearIsometryEquiv.neg ℝ) fun x ↦ ⟪u, x⟫
  simp only [LinearIsometryEquiv.coe_neg, inner_neg_right, integral_neg] at h
  linarith

/-- Restriction to a measurable set that every isometry preserves keeps spherical symmetry. -/
theorem IsSphericallySymmetric.restrict (hμ : IsSphericallySymmetric μ) {s : Set E}
    (hinv : ∀ U : E ≃ₗᵢ[ℝ] E, U ⁻¹' s = s) : IsSphericallySymmetric (μ.restrict s) := by
  intro U
  have h := U.toHomeomorph.measurableEmbedding.restrict_map μ s
  have hU : ⇑U.toHomeomorph = ⇑U := rfl
  rw [hU, hμ U, hinv U] at h
  exact h.symm

variable [FiniteDimensional ℝ E]

/-- **Second moments of a spherically symmetric measure.** -/
theorem IsSphericallySymmetric.integral_inner_mul_inner (hμ : IsSphericallySymmetric μ)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (u v : E) :
    ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂μ = ⟪u, v⟫ * ((∫ x, ‖x‖ ^ 2 ∂μ) / finrank ℝ E) := by
  have hint : ∀ u v : E, Integrable (fun x ↦ ⟪u, x⟫ * ⟪v, x⟫) μ := fun u v ↦ by
    refine (h2.const_mul (‖u‖ * ‖v‖)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪u, x⟫| * |⟪v, x⟫| ≤ (‖u‖ * ‖x‖) * (‖v‖ * ‖x‖) :=
          mul_le_mul (abs_real_inner_le_norm u x) (abs_real_inner_le_norm v x) (abs_nonneg _)
            (by positivity)
      _ = ‖u‖ * ‖v‖ * ‖x‖ ^ 2 := by ring
  set q : E → ℝ := fun u ↦ ∫ x, ⟪u, x⟫ * ⟪u, x⟫ ∂μ with hq
  have hiso : ∀ a b : E, ‖a‖ = ‖b‖ → q a = q b := fun a b hab ↦ by
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq hab
    rw [hq]
    beta_reduce
    rw [← hμ.integral_comp U fun x ↦ ⟪b, x⟫ * ⟪b, x⟫]
    simp only [← hU, LinearIsometryEquiv.inner_map_map]
  have hsq : ∀ (c : ℝ) (a : E), q (c • a) = c ^ 2 * q a := fun c a ↦ by
    simp only [hq, real_inner_smul_left]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  set b := stdOrthonormalBasis ℝ E
  have hsum : ∑ i, q (b i) = ∫ x, ‖x‖ ^ 2 ∂μ := by
    rw [hq]
    beta_reduce
    rw [← integral_finsetSum _ fun i _ ↦ hint _ _]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    rw [← b.sum_sq_norm_inner_right x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hval : ∀ a : E, q a = ‖a‖ ^ 2 * ((∫ x, ‖x‖ ^ 2 ∂μ) / finrank ℝ E) := fun a ↦ by
    rcases subsingleton_or_nontrivial E with hE | hE
    · rw [Subsingleton.elim a 0]
      simp [hq]
    · have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
      have h1 : ∀ i, q a = ‖a‖ ^ 2 * q (b i) := fun i ↦ by
        rw [← hsq]
        refine hiso _ _ ?_
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
      have h3 : (finrank ℝ E : ℝ) * q a = ‖a‖ ^ 2 * ∑ i, q (b i) := by
        rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hsum]
      field_simp
      linarith
  have hpol : ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂μ = (q (u + v) - q (u - v)) / 4 := by
    rw [hq]
    beta_reduce
    rw [← integral_sub (hint _ _) (hint _ _), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [inner_add_left, inner_sub_left]
    ring
  rw [hpol, hval, hval, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Fourth moments of a spherically symmetric measure in two orthogonal directions. -/
theorem IsSphericallySymmetric.integral_sq_mul_sq (hμ : IsSphericallySymmetric μ)
    (h4 : Integrable (fun x ↦ ‖x‖ ^ 4) μ) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    ∫ x, ⟪u, x⟫ ^ 2 * ⟪v, x⟫ ^ 2 ∂μ =
      (∫ x, ‖x‖ ^ 4 ∂μ) / (finrank ℝ E * (finrank ℝ E + 2)) := by
  have hint : ∀ u v : E, Integrable (fun x ↦ ⟪u, x⟫ ^ 2 * ⟪v, x⟫ ^ 2) μ := fun u v ↦ by
    refine (h4.const_mul (‖u‖ ^ 2 * ‖v‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    calc |⟪u, x⟫| ^ 2 * |⟪v, x⟫| ^ 2 ≤ (‖u‖ * ‖x‖) ^ 2 * (‖v‖ * ‖x‖) ^ 2 := by
          gcongr
          · exact abs_real_inner_le_norm u x
          · exact abs_real_inner_le_norm v x
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖x‖ ^ 4 := by ring
  set q : E → ℝ := fun u ↦ ∫ x, ⟪u, x⟫ ^ 2 * ⟪u, x⟫ ^ 2 ∂μ with hq
  have hiso : ∀ a b : E, ‖a‖ = ‖b‖ → q a = q b := fun a b hab ↦ by
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_apply_eq_of_norm_eq hab
    rw [hq]
    beta_reduce
    rw [← hμ.integral_comp U fun x ↦ ⟪b, x⟫ ^ 2 * ⟪b, x⟫ ^ 2]
    simp only [← hU, LinearIsometryEquiv.inner_map_map]
  have hscale : ∀ (c : ℝ) (a : E), q (c • a) = c ^ 4 * q a := fun c a ↦ by
    simp only [hq, real_inner_smul_left]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  -- the mean of the product is a third of the fourth moment in one direction
  have hpair : ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = 0 →
      ∫ x, ⟪a, x⟫ ^ 2 * ⟪b, x⟫ ^ 2 ∂μ = q u / 3 := fun a b ha hb hab ↦ by
    have h1 : ‖a + b‖ = ‖√2 • u‖ := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        ← Real.sqrt_sq (norm_nonneg (a + b)), norm_add_sq_real, ha, hb, hab]
      norm_num
    have h2 : ‖a - b‖ = ‖√2 • u‖ := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        ← Real.sqrt_sq (norm_nonneg (a - b)), norm_sub_sq_real, ha, hb, hab]
      norm_num
    have h3 : √2 ^ 4 = (4 : ℝ) := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    have h4 : q (a + b) + q (a - b) = 2 * q a + 2 * q b +
        12 * ∫ x, ⟪a, x⟫ ^ 2 * ⟪b, x⟫ ^ 2 ∂μ := by
      have e1 := integral_add ((hint a a).const_mul 2) ((hint b b).const_mul 2)
      have e2 := integral_add (((hint a a).const_mul 2).add ((hint b b).const_mul 2))
        ((hint a b).const_mul 12)
      simp only [Pi.add_apply] at e2
      rw [integral_const_mul, e1, integral_const_mul, integral_const_mul] at e2
      rw [hq]
      beta_reduce
      rw [← e2, ← integral_add (hint _ _) (hint _ _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [inner_add_left, inner_sub_left]
      ring
    rw [hiso _ _ h1, hiso _ _ h2, hscale, h3, hiso a u (ha.trans hu.symm),
      hiso b u (hb.trans hu.symm)] at h4
    linarith
  set b := stdOrthonormalBasis ℝ E
  have hsum : ∫ x, ‖x‖ ^ 4 ∂μ = ∑ i, ∑ j, ∫ x, ⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2 ∂μ := by
    simp only [← integral_finsetSum _ fun j _ ↦ hint _ _]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    beta_reduce
    have h : ‖x‖ ^ 2 = ∑ i, ⟪b i, x⟫ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [show ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 by ring, h, Finset.sum_mul_sum]
  have hval : ∀ i j, ∫ x, ⟪b i, x⟫ ^ 2 * ⟪b j, x⟫ ^ 2 ∂μ =
      q u / 3 + if i = j then 2 * (q u / 3) else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij
      have h := hiso (b i) u ((b.orthonormal.1 i).trans hu.symm)
      rw [hq] at h
      beta_reduce at h
      rw [h, hq]
      ring
    · rw [hpair _ _ (b.orthonormal.1 i) (b.orthonormal.1 j) (b.orthonormal.2 hij), add_zero]
  have hd : 0 < (finrank ℝ E : ℝ) := by
    have : Nontrivial E := ⟨u, 0, fun h ↦ by simp [h] at hu⟩
    exact_mod_cast finrank_pos
  rw [hpair u v hu hv huv, hsum]
  simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end ProbabilityTheory
