/-
The Bayesian model of Appendices A and B of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1): the
marginal law of an arm's sample mean (Eq. (5)), the conditional posterior of an arm mean (Eq. (4)),
and the posterior of `(μ, τ²)` under the improper priors (Eq. (8) and the alternative prior).

* `marginal_law`: Eq. (5), `N(μ, τ² − σ²) ∗ N(0, σ²) = N(μ, τ²)`.
* `arm_posterior`: Eq. (4), by Bayes' rule, given the arm's own mean and any data independent of it.
* `likelihood_factor`: the likelihood of `(μ, τ²)` is a positive constant times
  `(τ²)^{−(K − 1)/2} exp(−s²/(2τ²))` times the `N(m̄, τ²/K)` density at `μ`.
* `flat_posterior`, `inv_prior_posterior`: with prior `1` (`K ≥ 4`) or `1/τ²` (`K ≥ 2`), prior times
  likelihood is a constant times the normal density times the inverse-gamma density with shape
  `(K − 3)/2` or `(K − 1)/2`.
* `flat_posterior_improper`: at `K = 3` the flat-prior posterior has infinite mass, on
  `τ² > c` for every `c`, so the restriction `τ² ≥ σ²` does not help.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Statistics.Bayes.Conjugate.NormalNormal
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-! ### Eq. (5) and Eq. (4) -/

/-- **Eq. (5)**: if `μₖ ~ N(μ, τ² − σ²)` and `mₖ = μₖ + e` with independent `e ~ N(0, σ²)`, then
`mₖ ~ N(μ, τ²)`, for `τ² ≥ σ²`. -/
theorem marginal_law (μ : ℝ) {σ2 τ2 : ℝ≥0} (h : σ2 ≤ τ2) :
    gaussianReal μ (τ2 - σ2) ∗ gaussianReal 0 σ2 = gaussianReal μ τ2 := by
  rw [gaussianReal_conv_gaussianReal, add_zero, tsub_add_cancel_of_le h]

/-! ### Eq. (8) -/

variable {ι : Type*} [Fintype ι]

lemma sum_sq_sub_eq [Nonempty ι] (m : ι → ℝ) (μ : ℝ) :
    ∑ k, (m k - μ) ^ 2 = s2 m + Fintype.card ι * (μ - mbar m) ^ 2 := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ k, m k = Fintype.card ι * mbar m := by unfold mbar; field_simp
  unfold s2
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_mul, ← mul_sum, hsum]
  ring

/-- The likelihood of `(μ, τ²)` under Eq. (5): the product over arms of the `N(μ, τ²)` density at
`mₖ`. With a flat prior it is the unnormalized posterior density. -/
noncomputable def likelihood (m : ι → ℝ) (μ t : ℝ) : ℝ :=
  ∏ k, gaussianPDFReal μ t.toNNReal (m k)

/-- The constant of `likelihood_factor`, `(2π)^{−K/2} √(2π/K)`. -/
noncomputable def flatConst (ι : Type*) [Fintype ι] : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * √(2 * Real.pi / Fintype.card ι)

lemma flatConst_pos [Nonempty ι] : 0 < flatConst ι := by
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  unfold flatConst; positivity

/-- The likelihood factors as a positive constant times `(τ²)^{−(K − 1)/2} exp(−s²/(2τ²))` times the
`N(m̄, τ²/K)` density at `μ`. -/
theorem likelihood_factor [Nonempty ι] (m : ι → ℝ) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    likelihood m μ t = flatConst ι * (t ^ (-((Fintype.card ι : ℝ) - 1) / 2) *
      Real.exp (-(s2 m / 2) / t)) *
        gaussianPDFReal (mbar m) (t / Fintype.card ι).toNNReal μ := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have htK : 0 < t / Fintype.card ι := by positivity
  unfold likelihood
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ htK.le]
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum]
  have hexp : ∑ k, -(m k - μ) ^ 2 / (2 * t) =
      -(s2 m / 2) / t + -(μ - mbar m) ^ 2 / (2 * (t / Fintype.card ι)) := by
    rw [← sum_div, sum_neg_distrib, sum_sq_sub_eq]
    field_simp
    ring
  have hpow : ((√(2 * Real.pi * t))⁻¹) ^ Fintype.card ι =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * t ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.mul_rpow hπ.le ht.le, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hsq : t ^ (-((Fintype.card ι : ℝ) - 1) / 2) = t ^ (-(Fintype.card ι : ℝ) / 2) * √t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    congr 1; ring
  have hroot : √(2 * Real.pi * (t / Fintype.card ι)) = √(2 * Real.pi / Fintype.card ι) * √t := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [hexp, Real.exp_add, hpow, hsq, hroot, flatConst]
  have h1 : √(2 * Real.pi / Fintype.card ι) ≠ 0 := by positivity
  have h2 : √t ≠ 0 := by positivity
  field_simp

/-- Prior `(τ²)^{−q}` times likelihood, as a constant times the normal density of `μ` given `τ²` and
the inverse-gamma density of `τ²` with shape `a = (K − 3)/2 + q > 0`. -/
theorem prior_mul_likelihood [Nonempty ι] (m : ι → ℝ) (q : ℝ)
    (ha : 0 < ((Fintype.card ι : ℝ) - 3) / 2 + q) (hs : 0 < s2 m) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ t : ℝ, 0 < t →
      t ^ (-q) * likelihood m μ t =
        c * (gaussianPDFReal (mbar m) (t / Fintype.card ι).toNNReal μ *
          TauCeti.Probability.inverseGammaPDFReal (((Fintype.card ι : ℝ) - 3) / 2 + q)
            (s2 m / 2) t) := by
  set a := ((Fintype.card ι : ℝ) - 3) / 2 + q with ha_def
  have hs' : 0 < s2 m / 2 := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  have hb : 0 < (s2 m / 2) ^ a := Real.rpow_pos_of_pos hs' _
  refine ⟨flatConst ι * (Real.Gamma a / (s2 m / 2) ^ a),
    mul_pos flatConst_pos (div_pos hG hb), fun μ t ht => ?_⟩
  rw [likelihood_factor m μ ht, TauCeti.Probability.inverseGammaPDFReal_of_pos ha hs' ht]
  have hp : t ^ (-a - 1) = t ^ (-q) * t ^ (-((Fintype.card ι : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add ht]
    congr 1; rw [ha_def]; ring
  rw [hp]
  field_simp

/-- **Eq. (8)**, with `K ≥ 4` added: under `p(μ, τ²) ∝ 1`, the posterior density of `(μ, τ²)` on
`τ² > 0` is proportional to the `N(m̄, τ²/K)` density at `μ` times the
Inverse-Gamma`((K − 3)/2, s²/2)` density at `τ²`, both of which are probability densities. -/
theorem flat_posterior (m : ι → ℝ) (hK : 4 ≤ Fintype.card ι) (hs : 0 < s2 m) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ t : ℝ, 0 < t →
      likelihood m μ t =
        c * (gaussianPDFReal (mbar m) (t / Fintype.card ι).toNNReal μ *
          TauCeti.Probability.inverseGammaPDFReal (((Fintype.card ι : ℝ) - 3) / 2)
            (s2 m / 2) t) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hK' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  obtain ⟨c, hc, h⟩ := prior_mul_likelihood m 0 (by linarith) hs
  refine ⟨c, hc, fun μ t ht => ?_⟩
  simpa using h μ t ht

/-- **The alternative prior** `p(τ²) ∝ 1/τ²`: the shape is `(K − 1)/2`, and `K ≥ 2` suffices. -/
theorem inv_prior_posterior (m : ι → ℝ) (hK : 2 ≤ Fintype.card ι) (hs : 0 < s2 m) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ t : ℝ, 0 < t →
      1 / t * likelihood m μ t =
        c * (gaussianPDFReal (mbar m) (t / Fintype.card ι).toNNReal μ *
          TauCeti.Probability.inverseGammaPDFReal (((Fintype.card ι : ℝ) - 1) / 2)
            (s2 m / 2) t) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hK' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  obtain ⟨c, hc, h⟩ := prior_mul_likelihood m 1 (by linarith) hs
  have e : ((Fintype.card ι : ℝ) - 3) / 2 + 1 = ((Fintype.card ι : ℝ) - 1) / 2 := by ring
  refine ⟨c, hc, fun μ t ht => ?_⟩
  have := h μ t ht
  rwa [e, Real.rpow_neg_one, ← one_div] at this

/-- Integrating the flat-prior posterior density over `μ`. -/
lemma integral_likelihood [Nonempty ι] (m : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ μ, likelihood m μ t = flatConst ι * (t ^ (-((Fintype.card ι : ℝ) - 1) / 2) *
      Real.exp (-(s2 m / 2) / t)) := by
  have hK : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hv : (t / Fintype.card ι).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  simp_rw [likelihood_factor m _ ht]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- **Eq. (8) fails at `K = 3`**: the flat-prior marginal density of `τ²` is a constant times
`exp(−s²/(2τ²))/τ²`, which is not integrable on `(c, ∞)` for any `c`. The posterior is improper,
with or without the restriction `τ² ≥ σ²`. -/
theorem flat_posterior_improper (m : ι → ℝ) (hK : Fintype.card ι = 3) (c : ℝ) :
    ¬ IntegrableOn (fun t => ∫ μ, likelihood m μ t) (Set.Ioi c) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro h
  set b := max (max c (s2 m / 2)) 0
  have hC := flatConst_pos (ι := ι)
  have hsub : IntegrableOn (fun t => ∫ μ, likelihood m μ t) (Set.Ioi b) :=
    h.mono_set (Set.Ioi_subset_Ioi ((le_max_left _ _).trans (le_max_left _ _)))
  refine not_integrableOn_Ioi_inv (a := b)
    ((hsub.const_mul (flatConst ι * Real.exp (-1))⁻¹).mono' (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hbt : b < t := ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) hbt
  have hst : s2 m / 2 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans hbt.le
  have hexp : Real.exp (-1) ≤ Real.exp (-(s2 m / 2) / t) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, div_le_one ht0]; exact hst
  have hpow : t ^ (-((Fintype.card ι : ℝ) - 1) / 2) = t⁻¹ := by
    rw [hK, ← Real.rpow_neg_one]; norm_num
  rw [integral_likelihood m ht0, hpow, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
  have hE := Real.exp_pos (-1)
  have ht' : 0 < t⁻¹ := inv_pos.2 ht0
  calc t⁻¹ = (flatConst ι * Real.exp (-1))⁻¹ * (flatConst ι * (t⁻¹ * Real.exp (-1))) := by
        field_simp
    _ ≤ _ := by gcongr

/-! ### Eq. (4) -/

section Arm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Adding data whose law does not depend on the parameter does not change the posterior: if
`x ~ κ θ` and `y ~ ρ` independently, the posterior of `θ` given `(x, y)` is that given `x`. -/
lemma posterior_prod_const {X : Type*} [MeasurableSpace X] (π : Measure ℝ)
    [IsProbabilityMeasure π] (κ : Kernel ℝ X) [IsMarkovKernel κ] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] :
    ∀ᵐ z ∂((κ ×ₖ Kernel.const ℝ ρ) ∘ₘ π),
      ((κ ×ₖ Kernel.const ℝ ρ)†π) z = (κ†π) z.1 := by
  set η : Kernel (X × Ω) ℝ := (κ†π).comap Prod.fst measurable_fst
  suffices h : η =ᵐ[(κ ×ₖ Kernel.const ℝ ρ) ∘ₘ π] (κ ×ₖ Kernel.const ℝ ρ)†π by
    filter_upwards [h] with z hz
    rw [← hz, Kernel.comap_apply]
  refine ae_eq_posterior_of_compProd_eq (Measure.ext_of_lintegral _ fun f hf => ?_)
  have key : ∀ y : Ω, ∫⁻ θ, ∫⁻ x, ∫⁻ θ', f ((x, y), θ') ∂((κ†π) x) ∂(κ θ) ∂π =
      ∫⁻ θ, ∫⁻ x, f ((x, y), θ) ∂(κ θ) ∂π := by
    intro y
    have hg : Measurable fun p : X × ℝ => f ((p.1, y), p.2) := by fun_prop
    have h1 := Measure.lintegral_compProd (μ := κ ∘ₘ π) (κ := κ†π) hg
    rw [compProd_posterior_eq_map_swap, lintegral_map hg measurable_swap] at h1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    rw [Measure.lintegral_compProd (f := fun q : ℝ × X => f ((q.2, y), q.1)) (by fun_prop),
      Measure.lintegral_bind κ.aemeasurable
        (hg.lintegral_kernel_prod_right' (κ := κ†π)).aemeasurable] at h1
    simpa using h1.symm
  have hin : Measurable fun z : X × Ω => ∫⁻ θ', f (z, θ') ∂(η z) :=
    hf.lintegral_kernel_prod_right' (κ := η)
  have hin' : Measurable fun z : X × Ω => ∫⁻ θ', f (z, θ') ∂((κ†π) z.1) := by
    simpa [η, Kernel.comap_apply] using hin
  have hκm : ∀ F : X × Ω → ℝ → ℝ≥0∞, Measurable (Function.uncurry F) →
      ∫⁻ θ, ∫⁻ z, F z θ ∂((κ θ).prod ρ) ∂π = ∫⁻ y, ∫⁻ θ, ∫⁻ x, F (x, y) θ ∂(κ θ) ∂π ∂ρ := by
    intro F hF
    have e : ∀ θ, ∫⁻ z, F z θ ∂((κ θ).prod ρ) = ∫⁻ y, ∫⁻ x, F (x, y) θ ∂(κ θ) ∂ρ := fun θ =>
      lintegral_prod_symm' _ (hF.comp (measurable_id.prodMk measurable_const))
    simp_rw [e]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have hm : Measurable fun q : (ℝ × Ω) × X => F (q.2, q.1.2) q.1.1 :=
      hF.comp ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_fst))
    exact hm.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  rw [Measure.lintegral_compProd hf, lintegral_map hf measurable_swap]
  change _ = ∫⁻ q : ℝ × (X × Ω), f (q.2, q.1) ∂_
  rw [Measure.lintegral_compProd (f := fun q : ℝ × (X × Ω) => f (q.2, q.1)) (by fun_prop),
    Measure.lintegral_bind (Kernel.aemeasurable _) hin.aemeasurable]
  simp only [Kernel.prod_apply, Kernel.const_apply, η, Kernel.comap_apply]
  rw [hκm (fun z _ => ∫⁻ θ', f (z, θ') ∂((κ†π) z.1)) (hin'.comp measurable_fst),
    hκm (fun z θ => f (z, θ)) hf]
  exact lintegral_congr fun y => key y

/-- **Eq. (4)**: under `μₖ ~ N(μ, τ² − σ²)` and `mₖ | μₖ ~ N(μₖ, σ²)`, `0 < σ² ≤ τ²`, and any
further data `y` independent of `(μₖ, mₖ)` (the other arms), the posterior of `μₖ` given `(mₖ, y)`
is `N(μ + (1 − σ²/τ²)(mₖ − μ), (1 − σ²/τ²)σ²)`, for almost every `(mₖ, y)`. -/
theorem arm_posterior (μ : ℝ) {σ2 τ2 : ℝ≥0} (hσ : σ2 ≠ 0) (h : σ2 ≤ τ2)
    {κ : Kernel ℝ (Fin 1 → ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ θ, κ θ = Measure.pi fun _ => gaussianReal θ σ2)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] :
    ∀ᵐ z ∂((κ ×ₖ Kernel.const ℝ ρ) ∘ₘ gaussianReal μ (τ2 - σ2)),
      ((κ ×ₖ Kernel.const ℝ ρ)†(gaussianReal μ (τ2 - σ2))) z =
        gaussianReal (μ + (1 - (σ2 : ℝ) / τ2) * (z.1 0 - μ))
          ((1 - (σ2 : ℝ) / τ2) * σ2).toNNReal := by
  have hτ : τ2 ≠ 0 := fun h0 => hσ (le_antisymm (h0 ▸ h) bot_le)
  have hτ' : (τ2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hτ
  have hpost := TauCeti.posterior_gaussianReal_gaussianReal (m := μ) (v := τ2 - σ2) hσ rfl hκ
  have hden : ((1 : ℕ) : ℝ≥0) * (τ2 - σ2) + σ2 = τ2 := by
    rw [Nat.cast_one, one_mul, tsub_add_cancel_of_le h]
  have hden' : ((1 : ℕ) : ℝ) * ((τ2 - σ2 : ℝ≥0) : ℝ) + σ2 = τ2 := by exact_mod_cast hden
  have hfst : ((κ ×ₖ Kernel.const ℝ ρ) ∘ₘ gaussianReal μ (τ2 - σ2)).map Prod.fst =
      κ ∘ₘ gaussianReal μ (τ2 - σ2) := by
    rw [Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  rw [← hfst] at hpost
  filter_upwards [posterior_prod_const (gaussianReal μ (τ2 - σ2)) κ ρ,
    ae_of_ae_map measurable_fst.aemeasurable hpost] with z h1 h2
  rw [h1, h2, hden', hden]
  congr 1
  · rw [NNReal.coe_sub h]
    simp only [univ_unique, Fin.default_eq_zero, sum_singleton]
    field_simp
  · apply NNReal.eq
    have hle : (σ2 : ℝ) ≤ τ2 := by exact_mod_cast h
    have : 0 ≤ 1 - (σ2 : ℝ) / τ2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hle
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast [NNReal.coe_sub h]
    field_simp

/-- The first line of Eq. (4): the precision-weighted mean and variance equal the shrinkage form,
for `0 < σ² < τ²`. -/
theorem precision_form {σ2 τ2 : ℝ} (hσ : 0 < σ2) (h : σ2 < τ2) (μ mk : ℝ) :
    ((τ2 - σ2)⁻¹ * μ + σ2⁻¹ * mk) / ((τ2 - σ2)⁻¹ + σ2⁻¹) = μ + (1 - σ2 / τ2) * (mk - μ) ∧
      ((τ2 - σ2)⁻¹ + σ2⁻¹)⁻¹ = (1 - σ2 / τ2) * σ2 := by
  have h1 : 0 < τ2 - σ2 := by linarith
  have h2 : 0 < τ2 := by linarith
  have h3 : (τ2 - σ2)⁻¹ + σ2⁻¹ = τ2 / ((τ2 - σ2) * σ2) := by field_simp; ring
  rw [h3]
  constructor
  · field_simp; ring
  · field_simp

end Arm

end DimmeryBakshySekhon
end ExperimentLib
