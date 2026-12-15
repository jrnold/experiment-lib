/-
The empirical Bayes model of Deng, Li & Lu, "On Post-Selection Inference in A/B Tests"
(arXiv:1910.03788v2), §1.2 and §2.3.

The observed effect is `Δ | μ ~ Normal(μ, v)`, with `v = σ²/N` the noise variance, and the true
effect has a prior `μ ~ P` (any finite measure on `ℝ`; probability measures in the paper). We
write
* `like v μ Δ = φ(Δ; μ, v)`, the Gaussian likelihood (Mathlib's `gaussianPDFReal μ v Δ`);
* `marg P v Δ = ∫ φ(Δ; μ, v) dP(μ)`, the marginal density of `Δ` (the paper's `e^{l(Δ)}`);
* `postE P v h Δ = ∫ h(μ) φ(Δ; μ, v) dP(μ) / marg P v Δ = E(h(μ) | Δ)`;
* `postMean`, `postVar`, the posterior mean and variance.

This file proves the bounds that make every `μ ↦ μʲ φ(Δ; μ, v)` (`j ≤ 2`) and its `Δ`-derivatives
bounded uniformly in `μ` and `Δ`, the integrability that follows, linearity of `postE`, and the
mixture rule for a two-component prior `a • P₀ + b • P₁`: the posterior is the mixture of the
component posteriors with weights `P(component | Δ)`.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The likelihood `φ(Δ; μ, v)` of the observed effect `Δ` given the true effect `μ`. -/
noncomputable def like (v : ℝ≥0) (μ Δ : ℝ) : ℝ :=
  (√(2 * π * v))⁻¹ * rexp (-(Δ - μ) ^ 2 / (2 * v))

lemma like_eq_gaussianPDFReal (v : ℝ≥0) (μ Δ : ℝ) : like v μ Δ = gaussianPDFReal μ v Δ := rfl

lemma like_symm (v : ℝ≥0) (μ Δ : ℝ) : like v μ Δ = like v Δ μ := by
  unfold like; congr 2; ring

lemma like_pos {v : ℝ≥0} (hv : v ≠ 0) (μ Δ : ℝ) : 0 < like v μ Δ :=
  gaussianPDFReal_pos μ v Δ hv

lemma like_nonneg (v : ℝ≥0) (μ Δ : ℝ) : 0 ≤ like v μ Δ :=
  gaussianPDFReal_nonneg μ v Δ

@[fun_prop] lemma continuous_like_left (v : ℝ≥0) (Δ : ℝ) : Continuous fun μ ↦ like v μ Δ := by
  unfold like; fun_prop

@[fun_prop] lemma continuous_like_right (v : ℝ≥0) (μ : ℝ) : Continuous fun Δ ↦ like v μ Δ := by
  unfold like; fun_prop

/-- The normalizing constant `(2Pv)^{-1/2}`. -/
noncomputable def c0 (v : ℝ≥0) : ℝ := (√(2 * π * v))⁻¹

lemma c0_nonneg (v : ℝ≥0) : 0 ≤ c0 v := by unfold c0; positivity

lemma like_eq_c0 (v : ℝ≥0) (μ Δ : ℝ) : like v μ Δ = c0 v * rexp (-(Δ - μ) ^ 2 / (2 * v)) := rfl

/-- `y² e^{-y²/(2v)} ≤ 2v`. -/
lemma sq_mul_exp_le {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    y ^ 2 * rexp (-y ^ 2 / (2 * v)) ≤ 2 * v := by
  have hv' : (0 : ℝ) < v := by positivity
  have h1 := add_one_le_exp (y ^ 2 / (2 * v))
  have h2 : y ^ 2 / (2 * v) ≤ rexp (y ^ 2 / (2 * v)) := by linarith
  have h3 : rexp (-y ^ 2 / (2 * v)) * rexp (y ^ 2 / (2 * v)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hE : 0 < rexp (-y ^ 2 / (2 * v)) := exp_pos _
  have h4 : y ^ 2 = 2 * v * (y ^ 2 / (2 * v)) := by field_simp
  calc y ^ 2 * rexp (-y ^ 2 / (2 * v))
      = 2 * v * ((y ^ 2 / (2 * v)) * rexp (-y ^ 2 / (2 * v))) := by rw [h4]; field_simp
    _ ≤ 2 * v * (rexp (y ^ 2 / (2 * v)) * rexp (-y ^ 2 / (2 * v))) := by gcongr
    _ = 2 * v := by rw [mul_comm (rexp _), h3, mul_one]

/-- `|y| e^{-y²/(2v)} ≤ 1 + 2v`. -/
lemma abs_mul_exp_le {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    |y| * rexp (-y ^ 2 / (2 * v)) ≤ 1 + 2 * v := by
  have hE : 0 < rexp (-y ^ 2 / (2 * v)) := exp_pos _
  have hE1 : rexp (-y ^ 2 / (2 * v)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : (0 : ℝ) ≤ y ^ 2 / (2 * v) := by positivity
    rw [neg_div]; linarith
  have hy : |y| ≤ 1 + y ^ 2 := by
    nlinarith [abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]
  calc |y| * rexp (-y ^ 2 / (2 * v)) ≤ (1 + y ^ 2) * rexp (-y ^ 2 / (2 * v)) := by gcongr
    _ = rexp (-y ^ 2 / (2 * v)) + y ^ 2 * rexp (-y ^ 2 / (2 * v)) := by ring
    _ ≤ 1 + 2 * v := add_le_add hE1 (sq_mul_exp_le hv y)

lemma exp_neg_sq_le_one (v : ℝ≥0) (y : ℝ) : rexp (-y ^ 2 / (2 * v)) ≤ 1 := by
  rw [exp_le_one_iff, neg_div]
  have : (0 : ℝ) ≤ y ^ 2 / (2 * v) := by positivity
  linarith

lemma like_le (v : ℝ≥0) (μ Δ : ℝ) : like v μ Δ ≤ c0 v := by
  rw [like_eq_c0]
  calc c0 v * rexp (-(Δ - μ) ^ 2 / (2 * v)) ≤ c0 v * 1 :=
        mul_le_mul_of_nonneg_left (exp_neg_sq_le_one v _) (c0_nonneg v)
    _ = c0 v := mul_one _

lemma abs_sub_mul_like_le {v : ℝ≥0} (hv : v ≠ 0) (μ Δ : ℝ) :
    |μ - Δ| * like v μ Δ ≤ c0 v * (1 + 2 * v) := by
  rw [like_eq_c0]
  have h := abs_mul_exp_le hv (Δ - μ)
  rw [abs_sub_comm]
  calc |Δ - μ| * (c0 v * rexp (-(Δ - μ) ^ 2 / (2 * v)))
      = c0 v * (|Δ - μ| * rexp (-(Δ - μ) ^ 2 / (2 * v))) := by ring
    _ ≤ c0 v * (1 + 2 * v) := mul_le_mul_of_nonneg_left h (c0_nonneg v)

lemma sq_sub_mul_like_le {v : ℝ≥0} (hv : v ≠ 0) (μ Δ : ℝ) :
    (μ - Δ) ^ 2 * like v μ Δ ≤ c0 v * (2 * v) := by
  rw [like_eq_c0]
  have h := sq_mul_exp_le hv (Δ - μ)
  have : (μ - Δ) ^ 2 = (Δ - μ) ^ 2 := by ring
  rw [this]
  calc (Δ - μ) ^ 2 * (c0 v * rexp (-(Δ - μ) ^ 2 / (2 * v)))
      = c0 v * ((Δ - μ) ^ 2 * rexp (-(Δ - μ) ^ 2 / (2 * v))) := by ring
    _ ≤ c0 v * (2 * v) := mul_le_mul_of_nonneg_left h (c0_nonneg v)

/-! ### Marginal and posterior -/

/-- The marginal density of `Δ` under the prior `P`. -/
noncomputable def marg (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ := ∫ μ, like v μ Δ ∂P

/-- The posterior expectation `E(h(μ) | Δ)`. -/
noncomputable def postE (P : Measure ℝ) (v : ℝ≥0) (h : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  (∫ μ, h μ * like v μ Δ ∂P) / marg P v Δ

/-- The posterior mean `E(μ | Δ)`. -/
noncomputable def postMean (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ := postE P v (fun μ ↦ μ) Δ

/-- The posterior variance `Var(μ | Δ)`. -/
noncomputable def postVar (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ :=
  postE P v (fun μ ↦ (μ - postMean P v Δ) ^ 2) Δ

section Integrability

variable {P : Measure ℝ} [IsFiniteMeasure P] {v : ℝ≥0}

lemma integrable_like (v : ℝ≥0) (Δ : ℝ) : Integrable (fun μ ↦ like v μ Δ) P := by
  refine Integrable.of_bound (by fun_prop) (c0 v) (ae_of_all _ fun μ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (like_nonneg _ _ _)]; exact like_le v μ Δ

lemma integrable_sub_mul_like (hv : v ≠ 0) (Δ a : ℝ) :
    Integrable (fun μ ↦ (μ - a) * like v μ Δ) P := by
  have hb : Integrable (fun μ ↦ (μ - Δ) * like v μ Δ) P := by
    refine Integrable.of_bound (by fun_prop) (c0 v * (1 + 2 * v)) (ae_of_all _ fun μ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (like_nonneg _ _ _)]
    exact abs_sub_mul_like_le hv μ Δ
  have := hb.add ((integrable_like (P := P) v Δ).const_mul (Δ - a))
  refine this.congr (ae_of_all _ fun μ ↦ ?_)
  simp only [Pi.add_apply]; ring

lemma integrable_id_mul_like (hv : v ≠ 0) (Δ : ℝ) :
    Integrable (fun μ ↦ μ * like v μ Δ) P := by
  simpa using integrable_sub_mul_like (P := P) hv Δ 0

lemma integrable_sq_sub_mul_like (hv : v ≠ 0) (Δ a : ℝ) :
    Integrable (fun μ ↦ (μ - a) ^ 2 * like v μ Δ) P := by
  have h2 : Integrable (fun μ ↦ (μ - Δ) ^ 2 * like v μ Δ) P := by
    refine Integrable.of_bound (by fun_prop) (c0 v * (2 * v)) (ae_of_all _ fun μ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := like_nonneg v μ Δ; positivity)]
    exact sq_sub_mul_like_le hv μ Δ
  have h1 := (integrable_sub_mul_like (P := P) hv Δ Δ).const_mul (2 * (Δ - a))
  have h0 := (integrable_like (P := P) v Δ).const_mul ((Δ - a) ^ 2)
  refine ((h2.add h1).add h0).congr (ae_of_all _ fun μ ↦ ?_)
  simp only [Pi.add_apply]; ring

end Integrability

section Linear

variable {P : Measure ℝ} [IsFiniteMeasure P] {v : ℝ≥0}

lemma marg_pos [NeZero P] (hv : v ≠ 0) (Δ : ℝ) : 0 < marg P v Δ := by
  unfold marg
  rw [integral_pos_iff_support_of_nonneg (fun μ ↦ like_nonneg v μ Δ) (integrable_like v Δ)]
  have hs : Function.support (fun μ ↦ like v μ Δ) = Set.univ :=
    Set.eq_univ_of_forall fun μ ↦ (like_pos hv μ Δ).ne'
  rw [hs]; exact Measure.measure_univ_pos.mpr (NeZero.ne P)

lemma postE_one [NeZero P] (hv : v ≠ 0) (Δ : ℝ) : postE P v (fun _ ↦ 1) Δ = 1 := by
  unfold postE; simp only [one_mul]; exact div_self (marg_pos hv Δ).ne'

/-- The posterior variance is the second moment minus the squared mean. -/
lemma postVar_eq (hv : v ≠ 0) {Δ : ℝ} (hm : marg P v Δ ≠ 0) :
    postVar P v Δ = postE P v (fun μ ↦ μ ^ 2) Δ - postMean P v Δ ^ 2 := by
  set m := postMean P v Δ
  have hI2 : Integrable (fun μ ↦ μ ^ 2 * like v μ Δ) P := by
    simpa using integrable_sq_sub_mul_like (P := P) hv Δ 0
  have hI1 := (integrable_id_mul_like (P := P) hv Δ).const_mul (2 * m)
  have hI0 := (integrable_like (P := P) v Δ).const_mul (m ^ 2)
  have hmean : (∫ μ, μ * like v μ Δ ∂P) = m * marg P v Δ := by
    simp only [m, postMean, postE]; field_simp
  unfold postVar postE
  have : (∫ μ, (μ - m) ^ 2 * like v μ Δ ∂P)
      = (∫ μ, μ ^ 2 * like v μ Δ ∂P) - 2 * m * (∫ μ, μ * like v μ Δ ∂P)
        + m ^ 2 * marg P v Δ := by
    have e : (fun μ ↦ (μ - m) ^ 2 * like v μ Δ)
        = fun μ ↦ (μ ^ 2 * like v μ Δ - 2 * m * (μ * like v μ Δ)) + m ^ 2 * like v μ Δ := by
      ext μ; ring
    rw [e, integral_add (f := fun μ ↦ μ ^ 2 * like v μ Δ - 2 * m * (μ * like v μ Δ))
      (hI2.sub hI1) hI0, integral_sub hI2 hI1, integral_const_mul, integral_const_mul, marg]
  rw [this, hmean]; field_simp; ring

end Linear

/-! ### Mixture priors -/

section Mixture

variable {P₀ P₁ : Measure ℝ} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] {v : ℝ≥0}

/-- Posterior probability of component `1` of the mixture prior `a • P₀ + b • P₁`. -/
noncomputable def postWeight (a b : ℝ≥0) (P₀ P₁ : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ :=
  b * marg P₁ v Δ / (a * marg P₀ v Δ + b * marg P₁ v Δ)

omit [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] in
lemma integral_mix (a b : ℝ≥0) {f : ℝ → ℝ} (h₀ : Integrable f P₀) (h₁ : Integrable f P₁) :
    ∫ μ, f μ ∂(a • P₀ + b • P₁) = a * ∫ μ, f μ ∂P₀ + b * ∫ μ, f μ ∂P₁ := by
  rw [integral_add_measure (h₀.smul_measure_nnreal) (h₁.smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def, smul_eq_mul]

lemma marg_mix (a b : ℝ≥0) (Δ : ℝ) :
    marg (a • P₀ + b • P₁) v Δ = a * marg P₀ v Δ + b * marg P₁ v Δ :=
  integral_mix a b (integrable_like v Δ) (integrable_like v Δ)

/-- The marginal under a mixture prior is positive when both component marginals are. -/
lemma marg_mix_pos (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) {Δ : ℝ} (m0 : 0 < marg P₀ v Δ)
    (m1 : 0 < marg P₁ v Δ) : 0 < marg (a • P₀ + b • P₁) v Δ := by
  rw [marg_mix]
  set c := min (marg P₀ v Δ) (marg P₁ v Δ)
  have hc : 0 < c := lt_min m0 m1
  have h0 : (a : ℝ) * c ≤ a * marg P₀ v Δ := mul_le_mul_of_nonneg_left (min_le_left _ _) a.2
  have h1 : (b : ℝ) * c ≤ b * marg P₁ v Δ := mul_le_mul_of_nonneg_left (min_le_right _ _) b.2
  nlinarith

/-- The posterior under a two-component mixture prior is the mixture of the component posteriors,
weighted by the posterior component probabilities. -/
lemma postE_mix (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b)
    {Δ : ℝ} (m0 : 0 < marg P₀ v Δ) (m1 : 0 < marg P₁ v Δ) {h : ℝ → ℝ}
    (h₀ : Integrable (fun μ ↦ h μ * like v μ Δ) P₀)
    (h₁ : Integrable (fun μ ↦ h μ * like v μ Δ) P₁) :
    postE (a • P₀ + b • P₁) v h Δ
      = (1 - postWeight a b P₀ P₁ v Δ) * postE P₀ v h Δ
        + postWeight a b P₀ P₁ v Δ * postE P₁ v h Δ := by
  have hden := marg_mix_pos a b hab m0 m1
  rw [marg_mix] at hden
  unfold postE postWeight
  rw [integral_mix a b h₀ h₁, marg_mix]
  field_simp
  ring

omit [IsFiniteMeasure P₀] [IsFiniteMeasure P₁] in
lemma postWeight_mem' (a b : ℝ≥0) {Δ : ℝ} (m0 : 0 < marg P₀ v Δ) (m1 : 0 < marg P₁ v Δ) :
    0 ≤ postWeight a b P₀ P₁ v Δ ∧ postWeight a b P₀ P₁ v Δ ≤ 1 := by
  unfold postWeight
  have ha : 0 ≤ (a : ℝ) * marg P₀ v Δ := by positivity
  have hb : 0 ≤ (b : ℝ) * marg P₁ v Δ := by positivity
  rcases hb.lt_or_eq with hb' | hb'
  · exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · rw [← hb']; simp

end Mixture

end DengLiLu
end ExperimentLib
