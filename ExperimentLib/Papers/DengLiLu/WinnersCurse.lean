/-
The winner's curse in Deng, Li & Lu (arXiv:1910.03788v2), §1.2 and §2.1.

`Δ ~ Normal(μ, v)` with `v = σ²/N`. For a selection event `S` (a set of reported values of `Δ`),
`selProb v μ S = P(Δ ∈ S)` and `selBias v μ S = E(Δ − μ | Δ ∈ S)`. The key identity is the
truncated first moment
  `∫_{Δ > c} (Δ − μ) φ(Δ; μ, v) dΔ = v φ(c; μ, v)`,
from `∂/∂Δ φ = −(Δ − μ)/v ⋅ φ`. Consequences:
* §1.2: selecting `Δ > c` (for example the paper's `c = μ + 1.65σ/√N`, or a significance
  threshold) biases the selected estimate upward, `E(Δ − μ | Δ > c) = v φ(c)/P(Δ > c) > 0`;
* Remark 1 (Lee & Shen's marginal bias) and Eq. (1) (the CMLE estimating equation of Reid,
  Taylor & Tibshirani): `E[(Δ − μ) 1{|Δ| > K}] = v {φ(K; μ, v) − φ(−K; μ, v)}`, and dividing by
  `P(|Δ| > K)` gives the right side of Eq. (1) (with the paper's `σ` read as the standard
  deviation `√v` of `Δ`). The selection bias is positive exactly when `μ > 0`;
* the winner's curse for a maximum: `E[maxⱼ Δⱼ] ≥ maxⱼ E Δⱼ` for any integrable estimates.
-/
module

public import ExperimentLib.Papers.DengLiLu.Tweedie
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

/-- `P(Δ ∈ S)` for `Δ ~ Normal(μ, v)`. -/
noncomputable def selProb (v : ℝ≥0) (μ : ℝ) (S : Set ℝ) : ℝ := ∫ x in S, like v μ x

/-- `E[(Δ − μ) 1{Δ ∈ S}]`, the marginal selection bias of Lee & Shen (Remark 1). -/
noncomputable def selBiasMarg (v : ℝ≥0) (μ : ℝ) (S : Set ℝ) : ℝ := ∫ x in S, (x - μ) * like v μ x

/-- `E(Δ − μ | Δ ∈ S)`, the conditional selection bias. -/
noncomputable def selBias (v : ℝ≥0) (μ : ℝ) (S : Set ℝ) : ℝ := selBiasMarg v μ S / selProb v μ S

variable {v : ℝ≥0}

lemma integrable_sub_mul_like_volume (hv : v ≠ 0) (μ : ℝ) :
    Integrable (fun x ↦ (x - μ) * like v μ x) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hb : (0 : ℝ) < 1 / (2 * v) := by positivity
  have h := ((integrable_mul_exp_neg_mul_sq hb).comp_sub_right μ).const_mul (c0 v)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [like_eq_c0]
  rw [show -(1 / (2 * (v : ℝ))) * (x - μ) ^ 2 = -(x - μ) ^ 2 / (2 * v) by ring]
  ring

lemma integrable_like_volume (_hv : v ≠ 0) (μ : ℝ) : Integrable (fun x ↦ like v μ x) := by
  simpa [like_eq_gaussianPDFReal] using integrable_gaussianPDFReal μ v

lemma tendsto_like_atTop (hv : v ≠ 0) (μ : ℝ) : Tendsto (fun x ↦ like v μ x) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h1 : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2 / (2 * v)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id)
      |>.congr fun x ↦ by simp [sub_eq_add_neg]).atTop_div_const (by positivity)
  have h2 : Tendsto (fun x : ℝ ↦ rexp (-(x - μ) ^ 2 / (2 * v))) atTop (𝓝 0) := by
    refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).congr fun x ↦ ?_
    simp [neg_div]
  simpa [like_eq_c0] using h2.const_mul (c0 v)

/-- The truncated first moment: `∫_{Δ > c} (Δ − μ) φ(Δ; μ, v) dΔ = v φ(c; μ, v)`. -/
theorem integral_Ioi_sub_mul_like (hv : v ≠ 0) (μ c : ℝ) :
    ∫ x in Ioi c, (x - μ) * like v μ x = v * like v μ c := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun x ↦ -(v : ℝ) * like v μ x) ((x - μ) * like v μ x)
    x := by
    intro x _
    have := (hasDerivAt_like v μ x).const_mul (-(v : ℝ))
    convert this using 1
    unfold like1; field_simp; ring
  have hlim : Tendsto (fun x ↦ -(v : ℝ) * like v μ x) atTop (𝓝 0) := by
    simpa using (tendsto_like_atTop hv μ).const_mul (-(v : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrable_sub_mul_like_volume hv μ).integrableOn hlim]
  ring

/-- `∫ (Δ − μ) φ(Δ; μ, v) dΔ = 0`. -/
lemma integral_sub_mul_like (hv : v ≠ 0) (μ : ℝ) : ∫ x, (x - μ) * like v μ x = 0 := by
  have h1 : ∫ x, x * like v μ x = μ := by
    have := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) (f := fun x : ℝ ↦ x) hv
    rw [integral_id_gaussianReal] at this
    simp only [smul_eq_mul] at this
    calc ∫ x, x * like v μ x = ∫ x, gaussianPDFReal μ v x * x := by
          congr 1; ext x; rw [like_eq_gaussianPDFReal, mul_comm]
      _ = μ := this.symm
  have hI : Integrable (fun x ↦ x * like v μ x) := by
    refine ((integrable_sub_mul_like_volume hv μ).add
      ((integrable_like_volume hv μ).const_mul μ)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]; ring
  have e : (fun x ↦ (x - μ) * like v μ x) = fun x ↦ x * like v μ x - μ * like v μ x := by
    ext x; ring
  rw [e, integral_sub hI ((integrable_like_volume hv μ).const_mul μ), integral_const_mul, h1]
  have : ∫ x, like v μ x = 1 := by
    simpa [like_eq_gaussianPDFReal] using integral_gaussianPDFReal_eq_one μ hv
  rw [this]; ring

/-- The lower tail: `∫_{Δ < c} (Δ − μ) φ(Δ; μ, v) dΔ = −v φ(c; μ, v)`. -/
theorem integral_Iio_sub_mul_like (hv : v ≠ 0) (μ c : ℝ) :
    ∫ x in Iio c, (x - μ) * like v μ x = -(v * like v μ c) := by
  have hI := integrable_sub_mul_like_volume hv μ
  have := intervalIntegral.integral_Iic_add_Ioi (b := c) hI.integrableOn hI.integrableOn
  rw [integral_sub_mul_like hv, integral_Ioi_sub_mul_like hv] at this
  rw [← integral_Iic_eq_integral_Iio]
  linarith

lemma selProb_pos (hv : v ≠ 0) (μ : ℝ) {S : Set ℝ} (_hS : MeasurableSet S)
    (hvol : 0 < volume S) : 0 < selProb v μ S := by
  unfold selProb
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ like_nonneg v μ x)
    (integrable_like_volume hv μ).integrableOn]
  have hs : Function.support (fun x ↦ like v μ x) = univ :=
    eq_univ_of_forall fun x ↦ (like_pos hv μ x).ne'
  rw [hs, univ_inter]; exact hvol

/-- §1.2, winner's curse: reporting only `Δ > c` overestimates on average, for every threshold
`c`: `E(Δ − μ | Δ > c) = v φ(c; μ, v)/P(Δ > c) > 0`. -/
theorem selBias_Ioi (hv : v ≠ 0) (μ c : ℝ) :
    selBias v μ (Ioi c) = v * like v μ c / selProb v μ (Ioi c) ∧ 0 < selBias v μ (Ioi c) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hp := selProb_pos hv μ (S := Ioi c) measurableSet_Ioi (by simp)
  have hnum : selBiasMarg v μ (Ioi c) = v * like v μ c := integral_Ioi_sub_mul_like hv μ c
  refine ⟨by rw [selBias, hnum], ?_⟩
  rw [selBias, hnum]
  have := like_pos hv μ c
  positivity

/-- §1.2's illustration: if only `Δ > μ + 1.65 σ/√N` is reported, every reported value
overestimates `μ`, and so does the conditional mean. -/
theorem selBias_illustration (hv : v ≠ 0) (μ : ℝ) :
    (∀ x ∈ Ioi (μ + 1.65 * √(v : ℝ)), μ < x) ∧
      0 < selBias v μ (Ioi (μ + 1.65 * √(v : ℝ))) := by
  refine ⟨fun x hx ↦ ?_, (selBias_Ioi hv μ _).2⟩
  have : 0 ≤ 1.65 * √(v : ℝ) := by positivity
  exact lt_of_le_of_lt (by linarith) hx

lemma abs_gt_eq_union {K : ℝ} (hK : 0 ≤ K) : {x : ℝ | K < |x|} = Iio (-K) ∪ Ioi K := by
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  constructor
  · intro h
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h; exact Or.inr h
    · rw [abs_of_neg hx] at h; left; linarith
  · rintro (h | h)
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h

/-- Remark 1 (Lee & Shen's marginal selection bias):
`E[(Δ − μ) 1{|Δ| > K}] = v {φ(K; μ, v) − φ(−K; μ, v)}`. -/
theorem selBiasMarg_abs_gt_eq (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    selBiasMarg v μ {x | K < |x|} = v * (like v μ K - like v μ (-K)) := by
  unfold selBiasMarg
  rw [abs_gt_eq_union hK, setIntegral_union
    (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp only [mem_Iio, mem_Ioi] at h1 h2; linarith)
    measurableSet_Ioi
    (integrable_sub_mul_like_volume hv μ).integrableOn
    (integrable_sub_mul_like_volume hv μ).integrableOn,
    integral_Iio_sub_mul_like hv, integral_Ioi_sub_mul_like hv]
  ring

/-- Eq. (1): `E(Δ − μ | |Δ| > K) = v {φ(K; μ, v) − φ(−K; μ, v)}/P(|Δ| > K)`, the right side of
the CMLE estimating equation (with `σ` the standard deviation of `Δ`). -/
theorem selBias_abs_gt_eq (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    selBias v μ {x | K < |x|}
      = v * (like v μ K - like v μ (-K)) / selProb v μ {x | K < |x|} := by
  rw [selBias, selBiasMarg_abs_gt_eq hv μ hK]

/-- Sign of the selection bias under `|Δ| > K` (`K > 0`): it is positive exactly when `μ > 0`. -/
theorem selBias_abs_gt_pos_iff (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 < K) :
    0 < selBias v μ {x | K < |x|} ↔ 0 < μ := by
  have hv' : (0 : ℝ) < v := by positivity
  have hp : 0 < selProb v μ {x | K < |x|} := by
    refine selProb_pos hv μ ?_ ?_
    · rw [abs_gt_eq_union hK.le]; exact measurableSet_Iio.union measurableSet_Ioi
    · rw [abs_gt_eq_union hK.le]
      exact lt_of_lt_of_le (by simp) (measure_mono subset_union_right)
  rw [selBias_abs_gt_eq hv μ hK.le, div_pos_iff_of_pos_right hp]
  have hlt : like v μ (-K) < like v μ K ↔ 0 < μ := by
    simp only [like_eq_c0]
    have hc : 0 < c0 v := by unfold c0; positivity
    rw [mul_lt_mul_iff_right₀ hc, exp_lt_exp, div_lt_div_iff_of_pos_right (by positivity),
      neg_lt_neg_iff]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [← hlt]
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith
  · intro h; nlinarith

/-- The winner's curse for a maximum: for integrable estimates `Δⱼ`, the expected maximum is at
least every expected value, so `E[maxⱼ Δⱼ] ≥ maxⱼ μⱼ`. -/
theorem integral_sup'_ge {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    (hs : s.Nonempty) (X : ι → Ω → ℝ) (hX : ∀ j ∈ s, Integrable (X j) P)
    (hmax : Integrable (fun ω ↦ s.sup' hs (X · ω)) P) :
    s.sup' hs (fun j ↦ ∫ ω, X j ω ∂P) ≤ ∫ ω, s.sup' hs (X · ω) ∂P := by
  refine Finset.sup'_le hs _ fun j hj ↦ integral_mono (hX j hj) hmax fun ω ↦ ?_
  exact Finset.le_sup' (fun k ↦ X k ω) hj

end DengLiLu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.DengLiLu

@[deprecated (since := "2026-12-13")] alias remark_1 := selBiasMarg_abs_gt_eq
@[deprecated (since := "2026-12-13")] alias eq_1 := selBias_abs_gt_eq
@[deprecated (since := "2026-12-13")] alias eq_1_pos_iff := selBias_abs_gt_pos_iff

end ExperimentLib.DengLiLu
