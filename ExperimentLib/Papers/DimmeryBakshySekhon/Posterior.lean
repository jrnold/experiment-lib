/-
The hierarchical posterior of Appendix B of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1): the
law of an arm mean `μₖ` given the data, and its mean and variance (Eqs. (6), (9), and (11)).

Write `l = τ⁻²`, `d = mₖ − m̄`. The posterior is built in three steps, as in the paper:
`l | m ~ ν`, `μ | l, m ~ N(m̄, 1/(K l))` (Eq. (8)), and
`μₖ | μ, l, m ~ N(μ + (1 − σ² l)(mₖ − μ), (1 − σ² l) σ²)` (Eq. (4)).

The last law needs `σ² l ≤ 1`, that is `τ² ≥ σ²`, which the paper assumes and which the untruncated
Gamma law of `l` violates with positive probability. So the paper's "ignoring the truncation" is
made precise in two steps: the variance of `μₖ` is computed exactly for a law `ν` that respects the
constraint (`armPost_variance`), and the paper's Gamma moments are then put into that formula
(`armPost_truncGamma`).

* `variance_armMean`: `Var(E[μₖ | μ, l, m]) = σ⁴ (E l / K + d² Var l)`, the law-of-total-variance
  step of Eq. (11), for every law of `l` on `(0, ∞)` with two moments.
* `second_term_gamma`: Eq. (11) from its first line, under the untruncated Gamma law.
* `armPost_mean`, `armPost_variance`: mean and variance of `μₖ` given the data.
* `armPost_truncGamma`: Eqs. (6) and (9), for the flat prior and for the prior `1/τ²`.
* `plugin_posterior`: Eqs. (2) and (7), the posterior with point estimates of `μ` and `τ⁻²`.
* `mixPost_mean`, `mixPost_variance`: the two-component mixture at the end of Appendix B.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Moments.Mixture
public import TauCeti.Probability.Distributions.Gamma.Support

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-! ### The three stages -/

/-- Eq. (8), first line: `μ | τ², m ~ N(m̄, τ²/K)`, as a kernel in `l = τ⁻²`. -/
noncomputable def muKernel (K mb : ℝ) : Kernel ℝ ℝ where
  toFun l := gaussianReal mb (1 / (K * l)).toNNReal
  measurable' := measurable_gaussianReal.comp
    (by fun_prop : Measurable fun l : ℝ => (mb, (1 / (K * l)).toNNReal))

/-- The conditional posterior mean of Eq. (4), `μ + (1 − σ² l)(mₖ − μ)`, with `l = τ⁻²`. -/
noncomputable def armMean (σ2 mk l μ : ℝ) : ℝ := μ + (1 - σ2 * l) * (mk - μ)

/-- The conditional posterior variance of Eq. (4), `(1 − σ² l) σ²`, with `l = τ⁻²`. -/
noncomputable def armVar (σ2 l : ℝ) : ℝ := (1 - σ2 * l) * σ2

/-- Eq. (4): `μₖ | μ, τ², m ~ N(μ + (1 − σ²/τ²)(mₖ − μ), (1 − σ²/τ²)σ²)`, as a kernel in
`(l, μ)`. -/
noncomputable def armKernel (σ2 mk : ℝ) : Kernel (ℝ × ℝ) ℝ where
  toFun p := gaussianReal (armMean σ2 mk p.1 p.2) (armVar σ2 p.1).toNNReal
  measurable' := measurable_gaussianReal.comp (by unfold armMean armVar; fun_prop :
    Measurable fun p : ℝ × ℝ => (armMean σ2 mk p.1 p.2, (armVar σ2 p.1).toNNReal))

lemma muKernel_apply (K mb l : ℝ) :
    muKernel K mb l = gaussianReal mb (1 / (K * l)).toNNReal := rfl

lemma armKernel_apply (σ2 mk : ℝ) (p : ℝ × ℝ) :
    armKernel σ2 mk p = gaussianReal (armMean σ2 mk p.1 p.2) (armVar σ2 p.1).toNNReal := rfl

instance (K mb : ℝ) : IsMarkovKernel (muKernel K mb) :=
  ⟨fun l => by rw [muKernel_apply]; infer_instance⟩

instance (σ2 mk : ℝ) : IsMarkovKernel (armKernel σ2 mk) :=
  ⟨fun p => by rw [armKernel_apply]; infer_instance⟩

/-- The posterior of the hyperparameters `(l, μ)`: `l ~ ν` and `μ | l ~ N(m̄, 1/(K l))`. -/
noncomputable def hyperPost (ν : Measure ℝ) (K mb : ℝ) : Measure (ℝ × ℝ) := ν ⊗ₘ muKernel K mb

/-- The posterior law of `μₖ` given the data, when `l = τ⁻²` has posterior law `ν`. -/
noncomputable def armPost (ν : Measure ℝ) (σ2 K mb mk : ℝ) : Measure ℝ :=
  armKernel σ2 mk ∘ₘ hyperPost ν K mb

/-- The value of Eqs. (9)–(11) at a law `ν` of `l`:
`(1 − σ² E l) σ² + σ⁴ (E l / K + d² Var l)`. -/
noncomputable def hierVar (ν : Measure ℝ) (σ2 K d : ℝ) : ℝ :=
  (1 - σ2 * ∫ l, l ∂ν) * σ2 + σ2 ^ 2 * ((∫ l, l ∂ν) / K + d ^ 2 * Var[id; ν])

/-- **Eqs. (2) and (7)**: put the point estimates `m̄` for `μ` and `(K − 3)/s²` for `τ⁻²` into the
posterior of Eq. (4), as if they were known. When the implied `τ²` respects `τ² ≥ σₖ²`, that is
when the cap on `ξₖ` does not bind, the result is a normal law with mean Eq. (1) and variance
`(1 − ξₖ)σₖ²`. -/
theorem plugin_posterior {ι : Type*} [Fintype ι] {σ2 m : ι → ℝ} {k : ι}
    (hcap : σ2 k * ((Fintype.card ι : ℝ) - 3) / s2 m ≤ 1) :
    armKernel (σ2 k) (m k) (((Fintype.card ι : ℝ) - 3) / s2 m, mbar m) =
      gaussianReal (js σ2 m k) ((1 - xi σ2 m k) * σ2 k).toNNReal := by
  have h : xi σ2 m k = σ2 k * (((Fintype.card ι : ℝ) - 3) / s2 m) := by
    rw [xi, min_eq_left hcap, mul_div_assoc]
  rw [armKernel_apply, js, h, armMean, armVar]

/-! ### Gaussian moments -/

lemma integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal m v) = v + m ^ 2 := by
  have h := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp))
  rw [variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith

lemma integrable_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x) (gaussianReal m v) :=
  (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp)).integrable one_le_two

lemma integrable_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) :=
  (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp)).integrable_sq

lemma integral_affine_gaussianReal (a b m : ℝ) (v : ℝ≥0) :
    ∫ x, (a + b * x) ∂(gaussianReal m v) = a + b * m := by
  rw [integral_add (integrable_const a) ((integrable_id_gaussianReal m v).const_mul b),
    integral_const_mul, integral_id_gaussianReal]
  simp

lemma integrable_affine_sq_gaussianReal (a b m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => (a + b * x) ^ 2) (gaussianReal m v) := by
  have h := ((integrable_const (a ^ 2)).add
    ((integrable_id_gaussianReal m v).const_mul (2 * a * b))).add
    ((integrable_sq_gaussianReal m v).const_mul (b ^ 2))
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]; ring

lemma integral_affine_sq_gaussianReal (a b m : ℝ) (v : ℝ≥0) :
    ∫ x, (a + b * x) ^ 2 ∂(gaussianReal m v) = (a + b * m) ^ 2 + b ^ 2 * v := by
  have e : ∀ x : ℝ, (a + b * x) ^ 2 = a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 := fun x => by ring
  have h1 := (integrable_id_gaussianReal m v).const_mul (2 * a * b)
  have h2 := (integrable_sq_gaussianReal m v).const_mul (b ^ 2)
  simp_rw [e]
  rw [integral_add (f := fun x : ℝ => a ^ 2 + 2 * a * b * x) ((integrable_const _).add h1) h2,
    integral_add (integrable_const _) h1, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, integral_sq_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ### The second term: the variance of the conditional mean -/

section Hyper

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ}

lemma armMean_affine (σ2 mk l μ : ℝ) :
    armMean σ2 mk l μ = (1 - σ2 * l) * mk + σ2 * l * μ := by unfold armMean; ring

lemma measurable_armMean (σ2 mk : ℝ) :
    Measurable (fun p : ℝ × ℝ => armMean σ2 mk p.1 p.2) := by unfold armMean; fun_prop

/-- Given `l > 0`, the conditional mean has second moment
`(mₖ − σ² l d)² + σ⁴ l/K`. -/
lemma integral_armMean_sq_muKernel (hK : 0 < K) (σ2 mb mk : ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ μ, armMean σ2 mk l μ ^ 2 ∂(muKernel K mb l) =
      mk ^ 2 - (2 * mk * σ2 * (mk - mb)) * l + σ2 ^ 2 * (mk - mb) ^ 2 * l ^ 2 +
        σ2 ^ 2 / K * l := by
  simp_rw [armMean_affine]
  rw [muKernel_apply, integral_affine_sq_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  field_simp
  ring

lemma integral_armMean_muKernel (σ2 mb mk l : ℝ) :
    ∫ μ, armMean σ2 mk l μ ∂(muKernel K mb l) = mk - σ2 * (mk - mb) * l := by
  simp_rw [armMean_affine]
  rw [muKernel_apply, integral_affine_gaussianReal]
  ring

/-- The conditional mean is square integrable under the hyperparameters' posterior. -/
lemma memLp_armMean (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν) (σ2 mb mk : ℝ) :
    MemLp (fun p : ℝ × ℝ => armMean σ2 mk p.1 p.2) 2 (hyperPost ν K mb) := by
  have hm := measurable_armMean σ2 mk
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, hyperPost,
    Measure.integrable_compProd_iff (hm.pow_const 2).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun l => ?_, ?_⟩
  · simp_rw [armMean_affine]
    rw [muKernel_apply]
    exact integrable_affine_sq_gaussianReal _ _ _ _
  · have h1 : Integrable (fun l : ℝ => l) ν := hν.integrable one_le_two
    have h2 : Integrable (fun l : ℝ => l ^ 2) ν := hν.integrable_sq
    have h := (((integrable_const (mk ^ 2)).sub (h1.const_mul (2 * mk * σ2 * (mk - mb)))).add
      (h2.const_mul (σ2 ^ 2 * (mk - mb) ^ 2))).add (h1.const_mul (σ2 ^ 2 / K))
    refine h.congr ?_
    filter_upwards [hpos] with l hl
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_pow, sq_abs]
    exact (integral_armMean_sq_muKernel hK σ2 mb mk hl).symm

/-- The posterior mean of the conditional mean: `mₖ − σ² (mₖ − m̄) E l`. -/
theorem integral_armMean (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν)
    (σ2 mb mk : ℝ) :
    ∫ p, armMean σ2 mk p.1 p.2 ∂(hyperPost ν K mb) = mk - σ2 * (mk - mb) * ∫ l, l ∂ν := by
  have h1 : Integrable (fun l : ℝ => l) ν := hν.integrable one_le_two
  have : IsProbabilityMeasure (hyperPost ν K mb) := by unfold hyperPost; infer_instance
  have hi := (memLp_armMean hK hpos hν σ2 mb mk).integrable one_le_two
  rw [hyperPost, Measure.integral_compProd hi]
  simp_rw [integral_armMean_muKernel]
  rw [integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul]
  simp

/-- **Eq. (11), for a general law of `l = τ⁻²`**: under `l ~ ν` and `μ | l ~ N(m̄, 1/(K l))`, the
variance of the conditional posterior mean `μ + (1 − σ² l)(mₖ − μ)` is
`σ⁴ (E l / K + (mₖ − m̄)² Var l)`. -/
theorem variance_armMean (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν)
    (σ2 mb mk : ℝ) :
    Var[fun p : ℝ × ℝ => armMean σ2 mk p.1 p.2; hyperPost ν K mb] =
      σ2 ^ 2 * ((∫ l, l ∂ν) / K + (mk - mb) ^ 2 * Var[id; ν]) := by
  have h1 : Integrable (fun l : ℝ => l) ν := hν.integrable one_le_two
  have h2 : Integrable (fun l : ℝ => l ^ 2) ν := hν.integrable_sq
  have hL := memLp_armMean hK hpos hν σ2 mb mk
  have : IsProbabilityMeasure (hyperPost ν K mb) := by unfold hyperPost; infer_instance
  have hsq : ∫ p, armMean σ2 mk p.1 p.2 ^ 2 ∂(hyperPost ν K mb) =
      mk ^ 2 - (2 * mk * σ2 * (mk - mb)) * (∫ l, l ∂ν) +
        σ2 ^ 2 * (mk - mb) ^ 2 * (∫ l, l ^ 2 ∂ν) + σ2 ^ 2 / K * ∫ l, l ∂ν := by
    have hi := hL.integrable_sq
    rw [hyperPost] at hi ⊢
    rw [Measure.integral_compProd hi]
    have heq : (fun l => ∫ μ, armMean σ2 mk l μ ^ 2 ∂(muKernel K mb l)) =ᵐ[ν] fun l =>
        mk ^ 2 - (2 * mk * σ2 * (mk - mb)) * l + σ2 ^ 2 * (mk - mb) ^ 2 * l ^ 2 +
          σ2 ^ 2 / K * l := by
      filter_upwards [hpos] with l hl using integral_armMean_sq_muKernel hK σ2 mb mk hl
    have a1 : Integrable (fun l : ℝ => mk ^ 2 - (2 * mk * σ2 * (mk - mb)) * l) ν :=
      (integrable_const _).sub (h1.const_mul _)
    have a2 : Integrable (fun l : ℝ => σ2 ^ 2 * (mk - mb) ^ 2 * l ^ 2) ν := h2.const_mul _
    have a3 : Integrable (fun l : ℝ => mk ^ 2 - (2 * mk * σ2 * (mk - mb)) * l +
      σ2 ^ 2 * (mk - mb) ^ 2 * l ^ 2) ν := a1.add a2
    rw [integral_congr_ae heq, integral_add a3 (h1.const_mul _), integral_add a1 a2,
      integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp
  have hv := variance_eq_sub hν
  simp only [Pi.pow_apply, id_eq] at hv
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply]
  rw [hsq, integral_armMean hK hpos hν, hv]
  ring

/-! ### The posterior law of `μₖ` -/

lemma integrable_armVar (hν : MemLp id 2 ν) (σ2 mb : ℝ) :
    Integrable (fun p : ℝ × ℝ => armVar σ2 p.1) (hyperPost ν K mb) := by
  have h1 : Integrable (fun l : ℝ => l) ν := hν.integrable one_le_two
  have h : Integrable (armVar σ2) ν := by
    unfold armVar; exact ((integrable_const 1).sub (h1.const_mul σ2)).mul_const σ2
  have hf : (hyperPost ν K mb).map Prod.fst = ν := by
    rw [hyperPost]; exact Measure.fst_compProd ν _
  rw [← hf] at h
  exact h.comp_measurable measurable_fst

lemma ae_fst_hyperPost {p : ℝ → Prop} (hp : ∀ᵐ l ∂ν, p l) (mb : ℝ) :
    ∀ᵐ q ∂(hyperPost ν K mb), p q.1 := by
  have hf : (hyperPost ν K mb).map Prod.fst = ν := by
    rw [hyperPost]; exact Measure.fst_compProd ν _
  rw [← hf] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

lemma memLp_id_armPost (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν) {σ2 : ℝ}
    (hσ : 0 ≤ σ2) (hle : ∀ᵐ l ∂ν, σ2 * l ≤ 1) (mb mk : ℝ) :
    MemLp id 2 (armPost ν σ2 K mb mk) := by
  have hL := memLp_armMean hK hpos hν σ2 mb mk
  rw [armPost, Measure.memLp_two_bind_iff (armKernel σ2 mk).aemeasurable
    measurable_id.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · rw [armKernel_apply]; exact memLp_id_gaussianReal' 2 (by simp)
  · refine ((integrable_armVar hν σ2 mb).add hL.integrable_sq).congr ?_
    filter_upwards [ae_fst_hyperPost hle mb] with p hp
    have hv : 0 ≤ armVar σ2 p.1 := mul_nonneg (by linarith) hσ
    simp only [Pi.add_apply, id_eq, Real.norm_eq_abs, sq_abs]
    rw [armKernel_apply, integral_sq_gaussianReal, Real.coe_toNNReal _ hv]

/-- The posterior mean of `μₖ` when `τ⁻² ~ ν` respects `τ² ≥ σ²`:
`mₖ − σ² (mₖ − m̄) E τ⁻²`. -/
theorem armPost_mean (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν) {σ2 : ℝ}
    (hσ : 0 ≤ σ2) (hle : ∀ᵐ l ∂ν, σ2 * l ≤ 1) (mb mk : ℝ) :
    ∫ x, x ∂(armPost ν σ2 K mb mk) = mk - σ2 * (mk - mb) * ∫ l, l ∂ν := by
  have : IsProbabilityMeasure (hyperPost ν K mb) := by unfold hyperPost; infer_instance
  have : IsProbabilityMeasure (armPost ν σ2 K mb mk) := by unfold armPost; infer_instance
  have hi := (memLp_id_armPost hK hpos hν hσ hle mb mk).integrable one_le_two
  rw [← integral_armMean hK hpos hν]
  rw [armPost] at hi ⊢
  have h := Measure.integral_bind (armKernel σ2 mk).aemeasurable hi
  simp only [id_eq] at h
  rw [h]
  simp_rw [armKernel_apply, integral_id_gaussianReal]

/-- **The posterior variance of `μₖ`** when `τ⁻² ~ ν` respects `τ² ≥ σ²`:
`(1 − σ² E τ⁻²) σ² + σ⁴ (E τ⁻² / K + (mₖ − m̄)² Var τ⁻²)`. This is the law of total variance of
Appendix B, before the moments of `τ⁻²` are put in. -/
theorem armPost_variance (hK : 0 < K) (hpos : ∀ᵐ l ∂ν, 0 < l) (hν : MemLp id 2 ν) {σ2 : ℝ}
    (hσ : 0 ≤ σ2) (hle : ∀ᵐ l ∂ν, σ2 * l ≤ 1) (mb mk : ℝ) :
    Var[id; armPost ν σ2 K mb mk] = hierVar ν σ2 K (mk - mb) := by
  have : IsProbabilityMeasure (hyperPost ν K mb) := by unfold hyperPost; infer_instance
  have h1 : Integrable (fun l : ℝ => l) ν := hν.integrable one_le_two
  have hf : (hyperPost ν K mb).map Prod.fst = ν := by
    rw [hyperPost]; exact Measure.fst_compProd ν _
  have hfirst : ∫ p, Var[id; armKernel σ2 mk p] ∂(hyperPost ν K mb) =
      (1 - σ2 * ∫ l, l ∂ν) * σ2 := by
    have heq : (fun p => Var[id; armKernel σ2 mk p]) =ᵐ[hyperPost ν K mb]
        fun p => armVar σ2 p.1 := by
      filter_upwards [ae_fst_hyperPost hle mb] with p hp
      have hv : 0 ≤ armVar σ2 p.1 := mul_nonneg (by linarith) hσ
      rw [armKernel_apply, variance_id_gaussianReal, Real.coe_toNNReal _ hv]
    rw [integral_congr_ae heq]
    have hmap := integral_map (μ := hyperPost ν K mb) measurable_fst.aemeasurable
      (f := armVar σ2) (by unfold armVar; fun_prop)
    rw [← hmap, hf]
    unfold armVar
    rw [integral_mul_const, integral_sub (integrable_const 1) (h1.const_mul σ2),
      integral_const_mul]
    simp
  have hmean : (fun p => ∫ x, id x ∂(armKernel σ2 mk p)) =
      fun p : ℝ × ℝ => armMean σ2 mk p.1 p.2 := by
    funext p; simp only [id_eq]; rw [armKernel_apply, integral_id_gaussianReal]
  have hL := memLp_id_armPost hK hpos hν hσ hle mb mk
  rw [armPost] at hL ⊢
  rw [Kernel.variance_comp (armKernel σ2 mk) hL, hfirst, hmean, variance_armMean hK hpos hν,
    hierVar]

end Hyper

/-! ### The Gamma law of `τ⁻²` -/

/-- The posterior law of `τ⁻²` in Appendix B with the constraint `τ² ≥ σ²`: the
`Gamma(N/2, s²/2)` law conditioned on `τ⁻² ≤ 1/σ²`. The flat prior has `N = K − 3`; the prior
`1/τ²` has `N = K − 1`. -/
noncomputable def truncGamma (σ2 N s2 : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (gammaMeasure (N / 2) (s2 / 2)) (Set.Iic (1 / σ2))

section Gamma

variable {σ2 N K s2 : ℝ}

lemma gamma_mean (hN : 0 < N) (hs : 0 < s2) :
    ∫ l, l ∂(gammaMeasure (N / 2) (s2 / 2)) = N / s2 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (by linarith) (by linarith)]
  field_simp

lemma gamma_variance (hN : 0 < N) (hs : 0 < s2) :
    Var[id; gammaMeasure (N / 2) (s2 / 2)] = 2 * N / s2 ^ 2 := by
  rw [TauCeti.Probability.variance_id_gammaMeasure (by linarith) (by linarith)]
  field_simp

lemma gamma_Iic_ne_zero (hσ : 0 < σ2) (hN : 0 < N) (hs : 0 < s2) :
    gammaMeasure (N / 2) (s2 / 2) (Set.Iic (1 / σ2)) ≠ 0 := by
  have h0 : (0 : ℝ) ∈ (gammaMeasure (N / 2) (s2 / 2)).support := by
    rw [TauCeti.Probability.support_gammaMeasure (by linarith) (by linarith)]
    exact Set.self_mem_Ici
  exact ((Measure.mem_support_iff_forall _).1 h0 _ (Iic_mem_nhds (by positivity))).ne'

lemma isProbabilityMeasure_truncGamma (hσ : 0 < σ2) (hN : 0 < N) (hs : 0 < s2) :
    IsProbabilityMeasure (truncGamma σ2 N s2) := by
  have := isProbabilityMeasure_gammaMeasure (a := N / 2) (r := s2 / 2) (by linarith)
    (by linarith)
  exact cond_isProbabilityMeasure (gamma_Iic_ne_zero hσ hN hs)

lemma truncGamma_ae_pos (σ2 N s2 : ℝ) : ∀ᵐ l ∂(truncGamma σ2 N s2), 0 < l :=
  cond_absolutelyContinuous.ae_le (TauCeti.Probability.ae_pos_gammaMeasure _ _)

lemma truncGamma_ae_le (hσ : 0 < σ2) (N s2 : ℝ) : ∀ᵐ l ∂(truncGamma σ2 N s2), σ2 * l ≤ 1 := by
  filter_upwards [ae_cond_mem (μ := gammaMeasure (N / 2) (s2 / 2))
    (measurableSet_Iic (a := 1 / σ2))] with l hl
  have := mul_le_mul_of_nonneg_left (Set.mem_Iic.1 hl) hσ.le
  rwa [mul_one_div_cancel hσ.ne'] at this

lemma truncGamma_memLp (hσ : 0 < σ2) (hN : 0 < N) (hs : 0 < s2) :
    MemLp id 2 (truncGamma σ2 N s2) := by
  have := isProbabilityMeasure_truncGamma hσ hN hs
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (1 / σ2) ?_
  filter_upwards [truncGamma_ae_pos σ2 N s2, truncGamma_ae_le hσ N s2] with l h0 h1
  rw [id_eq, Real.norm_eq_abs, abs_of_pos h0, le_div_iff₀ hσ]
  linarith

/-- The formula of Eqs. (9)–(11) at the untruncated Gamma moments. -/
lemma hierVar_gamma (hN : 0 < N) (hs : 0 < s2) (σ2 K d : ℝ) :
    hierVar (gammaMeasure (N / 2) (s2 / 2)) σ2 K d =
      (1 - σ2 * N / s2) * σ2 + (σ2 * N / s2) * σ2 / K + 2 * (σ2 * N / s2) ^ 2 * d ^ 2 / N := by
  rw [hierVar, gamma_mean hN hs, gamma_variance hN hs]
  field_simp
  ring

/-- **Eq. (11)** from its first line: with `τ⁻² | m ~ Gamma((K − 3)/2, s²/2)` and
`μ | τ², m ~ N(m̄, τ²/K)`, the variance of `μ + (1 − σ²/τ²)(mₖ − μ)` is
`σ²ξ/K + 2ξ²(mₖ − m̄)²/(K − 3)`, with `ξ = σ²(K − 3)/s²`. -/
theorem second_term_gamma (hK : 3 < K) (hs : 0 < s2) (σ2 mb mk : ℝ) :
    Var[fun p : ℝ × ℝ => armMean σ2 mk p.1 p.2;
        hyperPost (gammaMeasure ((K - 3) / 2) (s2 / 2)) K mb] =
      σ2 * (σ2 * (K - 3) / s2) / K +
        2 * (σ2 * (K - 3) / s2) ^ 2 * (mk - mb) ^ 2 / (K - 3) := by
  have hN : 0 < K - 3 := by linarith
  have hK0 : 0 < K := by linarith
  have := isProbabilityMeasure_gammaMeasure (a := (K - 3) / 2) (r := s2 / 2) (by linarith)
    (by linarith)
  rw [variance_armMean hK0 (TauCeti.Probability.ae_pos_gammaMeasure _ _)
    (TauCeti.Probability.memLp_id_gammaMeasure (by linarith) (by linarith)),
    gamma_mean hN hs, gamma_variance hN hs]
  field_simp

/-- **Eqs. (6) and (9), with either prior.** Let `τ⁻² | m` be the `Gamma(N/2, s²/2)` law
restricted to `τ² ≥ σ²`, `μ | τ², m ~ N(m̄, τ²/K)`, and `μₖ | μ, τ², m` as in Eq. (4). The
posterior mean and variance of `μₖ` are the functions `mₖ − σ²(mₖ − m̄) E τ⁻²` and
`(1 − σ² E τ⁻²)σ² + σ⁴(E τ⁻²/K + (mₖ − m̄)² Var τ⁻²)` of the restricted moments; at the moments
of the unrestricted Gamma law, which the paper uses, they equal `m̄ + (1 − ξ)(mₖ − m̄)` and
`(1 − ξ)σ² + ξσ²/K + 2ξ²(mₖ − m̄)²/N`, with `ξ = σ² N/s²`. -/
theorem armPost_truncGamma (hσ : 0 < σ2) (hN : 0 < N) (hK : 0 < K) (hs : 0 < s2) (mb mk : ℝ) :
    (∫ x, x ∂(armPost (truncGamma σ2 N s2) σ2 K mb mk) =
        mk - σ2 * (mk - mb) * ∫ l, l ∂(truncGamma σ2 N s2) ∧
      Var[id; armPost (truncGamma σ2 N s2) σ2 K mb mk] =
        hierVar (truncGamma σ2 N s2) σ2 K (mk - mb)) ∧
    (mk - σ2 * (mk - mb) * ∫ l, l ∂(gammaMeasure (N / 2) (s2 / 2)) =
        mb + (1 - σ2 * N / s2) * (mk - mb) ∧
      hierVar (gammaMeasure (N / 2) (s2 / 2)) σ2 K (mk - mb) =
        (1 - σ2 * N / s2) * σ2 + (σ2 * N / s2) * σ2 / K +
          2 * (σ2 * N / s2) ^ 2 * (mk - mb) ^ 2 / N) := by
  have := isProbabilityMeasure_truncGamma hσ hN hs
  have hp := truncGamma_ae_pos σ2 N s2
  have hL := truncGamma_memLp hσ hN hs
  have hle := truncGamma_ae_le hσ N s2
  refine ⟨⟨armPost_mean hK hp hL hσ.le hle mb mk, armPost_variance hK hp hL hσ.le hle mb mk⟩,
    ?_, hierVar_gamma hN hs σ2 K _⟩
  rw [gamma_mean hN hs]; ring

/-- **Eq. (9)**: `armPost_truncGamma` with the flat prior on `τ²` (`N = K − 3`, `K > 3`). The
last formula is `varApp`, with `ξσ²/K` in the middle. -/
theorem posterior_mean_variance (hσ : 0 < σ2) (hK : 3 < K) (hs : 0 < s2) (mb mk : ℝ) :
    (∫ x, x ∂(armPost (truncGamma σ2 (K - 3) s2) σ2 K mb mk) =
        mk - σ2 * (mk - mb) * ∫ l, l ∂(truncGamma σ2 (K - 3) s2) ∧
      Var[id; armPost (truncGamma σ2 (K - 3) s2) σ2 K mb mk] =
        hierVar (truncGamma σ2 (K - 3) s2) σ2 K (mk - mb)) ∧
    (mk - σ2 * (mk - mb) * ∫ l, l ∂(gammaMeasure ((K - 3) / 2) (s2 / 2)) =
        mb + (1 - σ2 * (K - 3) / s2) * (mk - mb) ∧
      hierVar (gammaMeasure ((K - 3) / 2) (s2 / 2)) σ2 K (mk - mb) =
        varApp σ2 K (σ2 * (K - 3) / s2) (mk - mb)) :=
  armPost_truncGamma hσ (by linarith) (by linarith) hs mb mk

/-- **The alternative prior** `p(τ²) ∝ 1/τ²`: `armPost_truncGamma` with `N = K − 1`. -/
theorem posterior_mean_variance_alt (hσ : 0 < σ2) (hK : 1 < K) (hs : 0 < s2) (mb mk : ℝ) :
    (∫ x, x ∂(armPost (truncGamma σ2 (K - 1) s2) σ2 K mb mk) =
        mk - σ2 * (mk - mb) * ∫ l, l ∂(truncGamma σ2 (K - 1) s2) ∧
      Var[id; armPost (truncGamma σ2 (K - 1) s2) σ2 K mb mk] =
        hierVar (truncGamma σ2 (K - 1) s2) σ2 K (mk - mb)) ∧
    (mk - σ2 * (mk - mb) * ∫ l, l ∂(gammaMeasure ((K - 1) / 2) (s2 / 2)) =
        mb + (1 - σ2 * (K - 1) / s2) * (mk - mb) ∧
      hierVar (gammaMeasure ((K - 1) / 2) (s2 / 2)) σ2 K (mk - mb) =
        (1 - σ2 * (K - 1) / s2) * σ2 + (σ2 * (K - 1) / s2) * σ2 / K +
          2 * (σ2 * (K - 1) / s2) ^ 2 * (mk - mb) ^ 2 / (K - 1)) :=
  armPost_truncGamma hσ (by linarith) (by linarith) hs mb mk

end Gamma

/-! ### Appendix B, the mixture view -/

/-- The mixture of Appendix B: weight `1 − ξ` on `N(mₖ, σ²)` and `ξ` on `N(m̄, σ²/K)`. -/
noncomputable def mixPost (ξ σ2 K mb mk : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ξ) • gaussianReal mk σ2.toNNReal +
    ENNReal.ofReal ξ • gaussianReal mb (σ2 / K).toNNReal

section Mixture

variable {ξ σ2 K : ℝ}

lemma isProbabilityMeasure_mixPost (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (σ2 K mb mk : ℝ) :
    IsProbabilityMeasure (mixPost ξ σ2 K mb mk) := by
  refine ⟨?_⟩
  simp only [mixPost, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]; simp

lemma integral_mixPost (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (σ2 K mb mk : ℝ) {f : ℝ → ℝ}
    (hf : ∀ m v, Integrable f (gaussianReal m v)) :
    ∫ x, f x ∂(mixPost ξ σ2 K mb mk) = (1 - ξ) * ∫ x, f x ∂(gaussianReal mk σ2.toNNReal) +
      ξ * ∫ x, f x ∂(gaussianReal mb (σ2 / K).toNNReal) := by
  rw [mixPost, integral_add_measure ((hf _ _).smul_measure ENNReal.ofReal_ne_top)
    ((hf _ _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

/-- **Appendix B, mixture view, mean**: for `0 ≤ ξ ≤ 1`, the mixture
`(1 − ξ) N(mₖ, σ²) + ξ N(m̄, σ²/K)` has mean `m̄ + (1 − ξ)(mₖ − m̄)`. -/
theorem mixPost_mean (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (σ2 K mb mk : ℝ) :
    ∫ x, x ∂(mixPost ξ σ2 K mb mk) = mb + (1 - ξ) * (mk - mb) := by
  rw [integral_mixPost h0 h1 σ2 K mb mk integrable_id_gaussianReal, integral_id_gaussianReal,
    integral_id_gaussianReal]
  ring

/-- **Appendix B, mixture view, variance**: for `0 ≤ ξ ≤ 1`, the mixture
`(1 − ξ) N(mₖ, σ²) + ξ N(m̄, σ²/K)` has variance `(1 − ξ)σ² + σ²ξ/K + ξ(1 − ξ)(mₖ − m̄)²`. -/
theorem mixPost_variance (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (hσ : 0 ≤ σ2) (hK : 0 < K) (mb mk : ℝ) :
    Var[id; mixPost ξ σ2 K mb mk] =
      (1 - ξ) * σ2 + σ2 * ξ / K + ξ * (1 - ξ) * (mk - mb) ^ 2 := by
  have hp := isProbabilityMeasure_mixPost h0 h1 σ2 K mb mk
  have hs := integral_mixPost h0 h1 σ2 K mb mk integrable_sq_gaussianReal
  rw [integral_sq_gaussianReal, integral_sq_gaussianReal, Real.coe_toNNReal _ hσ,
    Real.coe_toNNReal _ (by positivity)] at hs
  have hL : MemLp id 2 (mixPost ξ σ2 K mb mk) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, mixPost]
    exact ((integrable_sq_gaussianReal _ _).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_sq_gaussianReal _ _).smul_measure ENNReal.ofReal_ne_top)
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply, id_eq]
  rw [hs, mixPost_mean h0 h1]; ring

end Mixture

end DimmeryBakshySekhon
end ExperimentLib
