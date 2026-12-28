/-
The conditional maximum likelihood estimate of Deng, Li & Lu (arXiv:1910.03788v2), Eq. (1), and the
tail probability in the illustration of §1.2.

Given `|Δ| > K`, the likelihood of `μ` is `φ(Δ; μ, v)/P(|Δ| > K)` (`condLike`). Its log has
derivative `{(Δ − μ) − E(Δ − μ | |Δ| > K)}/v` (`hasDerivAt_log_condLike`), so the stationary points
of the conditional log-likelihood are exactly the solutions of Eq. (1), and any local maximizer,
in particular the CMLE, solves it (`cmle_equation`). The right side is written as printed, in the
standard Gaussian `φ` and `Φ`, with the paper's `σ` the standard deviation `√v` of `Δ`. Existence
and uniqueness of the maximizer are not studied.

`selection_illustration` adds the probability `P(Δ > μ + 1.65 σ/√N) ∈ (0.0494, 0.0495)` to the §1.2
illustration, from TauCeti's power series bounds on `Φ`.
-/
module

public import ExperimentLib.Papers.DengLiLu.WinnersCurse
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open TauCeti.Probability
open scoped NNReal

variable {v : ℝ≥0}

/-- `P(|Δ| > K) = Φ((−K − μ)/σ) + 1 − Φ((K − μ)/σ)`, with `σ = √v`. -/
lemma selProb_abs_gt_eq (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    selProb v μ {x | K < |x|}
      = cdf (gaussianReal 0 1) ((-K - μ) / √(v : ℝ)) + 1
        - cdf (gaussianReal 0 1) ((K - μ) / √(v : ℝ)) := by
  have hI := integrable_like_volume hv μ
  unfold selProb
  rw [abs_gt_eq_union hK, setIntegral_union
    (Set.disjoint_left.mpr fun x h1 h2 ↦ by simp only [mem_Iio, mem_Ioi] at h1 h2; linarith)
    measurableSet_Ioi hI.integrableOn hI.integrableOn, ← integral_Iic_eq_integral_Iio]
  simp only [like_eq_gaussianPDFReal]
  rw [integral_Iic_gaussianPDFReal _ hv, ← cdf_gaussianReal_eq _ hv,
    cdf_gaussianReal_eq_cdf_zero_one _ hv, integral_Ioi_gaussianPDFReal_eq_cdf _ hv,
    show (μ - K) / √(v : ℝ) = -((K - μ) / √(v : ℝ)) by ring, cdf_gaussianReal_zero_one_neg]
  ring

lemma selProb_abs_gt_pos (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 < selProb v μ {x | K < |x|} := by
  refine selProb_pos hv μ ?_ ?_
  · rw [abs_gt_eq_union hK]; exact measurableSet_Iio.union measurableSet_Ioi
  · rw [abs_gt_eq_union hK]
    exact lt_of_lt_of_le (by simp) (measure_mono subset_union_right)

/-- `φ(x; μ, v) = φ((x − μ)/σ)/σ`, with `σ = √v`. -/
lemma like_eq_std (hv : v ≠ 0) (μ x : ℝ) :
    like v μ x = gaussianPDFReal 0 1 ((x - μ) / √(v : ℝ)) / √(v : ℝ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 hv'
  simp only [like, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [div_pow, sq_sqrt hv'.le, sqrt_mul (by positivity) (v : ℝ), mul_inv,
    show -((x - μ) ^ 2 / (v : ℝ)) / 2 = -(x - μ) ^ 2 / (2 * v) by field_simp]
  ring

/-- The right side of Eq. (1), as printed, with `σ = √v` the standard deviation of `Δ`. -/
noncomputable def cmleRhs (v : ℝ≥0) (K μ : ℝ) : ℝ :=
  √(v : ℝ) * ((gaussianPDFReal 0 1 ((K - μ) / √(v : ℝ))
      - gaussianPDFReal 0 1 ((-K - μ) / √(v : ℝ)))
    / (cdf (gaussianReal 0 1) ((-K - μ) / √(v : ℝ)) + 1
      - cdf (gaussianReal 0 1) ((K - μ) / √(v : ℝ))))

/-- The likelihood of `μ` given `Δ` and the selection `|Δ| > K`. -/
noncomputable def condLike (v : ℝ≥0) (K Δ μ : ℝ) : ℝ := like v μ Δ / selProb v μ {x | K < |x|}

/-- `E(Δ − μ | |Δ| > K)` is the right side of Eq. (1). -/
lemma selBias_eq_cmleRhs (hv : v ≠ 0) (μ : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    selBias v μ {x | K < |x|} = cmleRhs v K μ := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 hv'
  have hss : (v : ℝ) = √(v : ℝ) * √(v : ℝ) := (mul_self_sqrt hv'.le).symm
  rw [selBias_abs_gt_eq hv μ hK, selProb_abs_gt_eq hv μ hK, like_eq_std hv, like_eq_std hv,
    cmleRhs, ← sub_div]
  rw [show (v : ℝ) * ((gaussianPDFReal 0 1 ((K - μ) / √(v : ℝ))
      - gaussianPDFReal 0 1 ((-K - μ) / √(v : ℝ))) / √(v : ℝ))
      = √(v : ℝ) * (gaussianPDFReal 0 1 ((K - μ) / √(v : ℝ))
      - gaussianPDFReal 0 1 ((-K - μ) / √(v : ℝ))) by
    nth_rewrite 1 [hss]; field_simp]
  ring

/-- The conditional score: `∂/∂μ log{φ(Δ; μ, v)/P(|Δ| > K)} = {(Δ − μ) − E(Δ − μ | |Δ| > K)}/v`. -/
theorem hasDerivAt_log_condLike (hv : v ≠ 0) {K : ℝ} (hK : 0 ≤ K) (Δ μ : ℝ) :
    HasDerivAt (fun m ↦ Real.log (condLike v K Δ m)) ((Δ - μ - cmleRhs v K μ) / v) μ := by
  have hv' : (0 : ℝ) < v := by positivity
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 hv'
  have hss : √(v : ℝ) * √(v : ℝ) = v := mul_self_sqrt hv'.le
  have hL : HasDerivAt (fun m ↦ like v m Δ) (like1 v Δ μ) μ := by
    have := hasDerivAt_like v Δ μ
    simpa only [like_symm v _ Δ] using this
  have hc : ∀ c : ℝ, HasDerivAt (fun m : ℝ ↦ cdf (gaussianReal 0 1) ((c - m) / √(v : ℝ)))
      (gaussianPDFReal 0 1 ((c - μ) / √(v : ℝ)) * (-1 / √(v : ℝ))) μ := fun c ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp μ
      (((hasDerivAt_id μ).const_sub c).div_const _)
  have hP : HasDerivAt (fun m ↦ selProb v m {x | K < |x|})
      (gaussianPDFReal 0 1 ((-K - μ) / √(v : ℝ)) * (-1 / √(v : ℝ))
        - gaussianPDFReal 0 1 ((K - μ) / √(v : ℝ)) * (-1 / √(v : ℝ))) μ := by
    have e : (fun m ↦ selProb v m {x | K < |x|})
        = fun m ↦ cdf (gaussianReal 0 1) ((-K - m) / √(v : ℝ)) + 1
          - cdf (gaussianReal 0 1) ((K - m) / √(v : ℝ)) := by
      ext m; exact selProb_abs_gt_eq hv m hK
    rw [e]
    exact ((hc (-K)).add_const 1).sub (hc K)
  have hLpos := like_pos hv μ Δ
  have hPpos := selProb_abs_gt_pos hv μ hK
  have e : (fun m ↦ Real.log (condLike v K Δ m))
      = fun m ↦ Real.log (like v m Δ) - Real.log (selProb v m {x | K < |x|}) := by
    ext m
    exact Real.log_div (like_pos hv m Δ).ne' (selProb_abs_gt_pos hv m hK).ne'
  rw [e]
  refine ((hL.log hLpos.ne').sub (hP.log hPpos.ne')).congr_deriv ?_
  rw [cmleRhs, ← selProb_abs_gt_eq hv μ hK, like1, like_symm v Δ μ]
  generalize selProb v μ {x | K < |x|} = p at *
  generalize like v μ Δ = L at *
  generalize gaussianPDFReal 0 1 ((-K - μ) / √(v : ℝ)) = φ₁
  generalize gaussianPDFReal 0 1 ((K - μ) / √(v : ℝ)) = φ₂
  generalize √(v : ℝ) = s at hs hss ⊢
  rw [← hss]
  field_simp
  ring

/-- **Eq. (1).** Let `v = σ²` be the variance of `Δ`, `K ≥ 0`, and `L(m) = φ(Δ; m, v)/P_m(|Δ| > K)`
the conditional likelihood. For every `Δ` and `μ`:
* the right side of Eq. (1) at `μ` is the selection bias `E(Δ − μ | |Δ| > K)`;
* the score `(log L)'(μ)` is zero exactly when `μ` solves Eq. (1);
* if `μ` is a local maximizer of `L`, in particular the CMLE, then `μ` solves Eq. (1). -/
theorem cmle_equation (hv : v ≠ 0) {K : ℝ} (hK : 0 ≤ K) (Δ μ : ℝ) :
    selBias v μ {x | K < |x|} = cmleRhs v K μ ∧
      (deriv (fun m ↦ Real.log (condLike v K Δ m)) μ = 0 ↔ Δ - μ = cmleRhs v K μ) ∧
      (IsLocalMax (condLike v K Δ) μ → Δ - μ = cmleRhs v K μ) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hiff : deriv (fun m ↦ Real.log (condLike v K Δ m)) μ = 0 ↔ Δ - μ = cmleRhs v K μ := by
    rw [(hasDerivAt_log_condLike hv hK Δ μ).deriv, div_eq_zero_iff]
    simp only [hv', or_false, sub_eq_zero]
  refine ⟨selBias_eq_cmleRhs hv μ hK, hiff, fun hmax ↦ hiff.1 ?_⟩
  have hlog : IsLocalMax (fun m ↦ Real.log (condLike v K Δ m)) μ := by
    filter_upwards [hmax] with m hm
    exact Real.log_le_log (div_pos (like_pos hv m Δ) (selProb_abs_gt_pos hv m hK)) hm
  exact hlog.deriv_eq_zero

/-- **§1.2, illustration.** If only `Δ > μ + 1.65 σ/√N` is reported, then a fraction between
`0.0494` and `0.0495` of the draws is reported (the paper's 5%), every reported value overestimates
`μ`, and so does their mean. -/
theorem selection_illustration (hv : v ≠ 0) (μ : ℝ) :
    (0.0494 < selProb v μ (Ioi (μ + 1.65 * √(v : ℝ))) ∧
      selProb v μ (Ioi (μ + 1.65 * √(v : ℝ))) < 0.0495) ∧
      (∀ x ∈ Ioi (μ + 1.65 * √(v : ℝ)), μ < x) ∧
      0 < selBias v μ (Ioi (μ + 1.65 * √(v : ℝ))) := by
  refine ⟨?_, selBias_illustration hv μ⟩
  have hs : 0 < √(v : ℝ) := sqrt_pos.2 (by positivity)
  have e : selProb v μ (Ioi (μ + 1.65 * √(v : ℝ))) = 1 - cdf (gaussianReal 0 1) 1.65 := by
    unfold selProb
    simp only [like_eq_gaussianPDFReal]
    rw [integral_Ioi_gaussianPDFReal_eq_cdf _ hv, ← cdf_gaussianReal_zero_one_neg]
    congr 1
    field_simp
    ring
  rw [e]
  have hlo := mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half (r := 1.65) (by norm_num)
    (by norm_num) 6
  have hhi := cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one (r := 1.65)
    (by norm_num) (by norm_num) 6
  have h1 := inv_sqrt_two_mul_pi_gt_d8
  have h2 := inv_sqrt_two_mul_pi_lt_d8
  rw [div_eq_mul_inv _ √(2 * π)] at hlo hhi
  generalize (√(2 * π))⁻¹ = s at hlo hhi h1 h2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi h1 h2 ⊢
  constructor <;> linarith

end DengLiLu
end ExperimentLib
