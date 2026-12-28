/-
The difference of two sample means, Deng, Knoblich & Lu (arXiv:1803.06336v4), Section 2.1.

For iid pairs `(Xₖ, Yₖ)`, `Δ̂ = Ȳₙ − X̄ₙ` has mean `μy − μx` (`integral_diff_means`), variance
`(σy² + σx² − 2σxy)/n` (`variance_diff_means`), and a normal limit with that variance
(`diff_means_clt`).
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Asymptotic

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace DengKnoblichLu

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ} (hX : ∀ k, MemLp (X k) 2 P) (hY : ∀ k, MemLp (Y k) 2 P)
  (hindep : iIndepFun (fun k ω => (X k ω, Y k ω)) P)
  (hident : ∀ k, IdentDistrib (fun ω => (X k ω, Y k ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)

include hX hY hident in
/-- `Δ̂ = Ȳₙ − X̄ₙ` is unbiased for `μy − μx` (Section 2.1). -/
theorem integral_diff_means {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, (smean Y n ω - smean X n ω) ∂P = (∫ ω, Y 0 ω ∂P) - ∫ ω, X 0 ω ∂P := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have iX : ∀ k, Integrable (X k) P := fun k => (hX k).integrable one_le_two
  have iY : ∀ k, Integrable (Y k) P := fun k => (hY k).integrable one_le_two
  have eX : ∀ k, ∫ ω, X k ω ∂P = ∫ ω, X 0 ω ∂P :=
    fun k => ((hident k).comp measurable_fst).integral_eq
  have eY : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, Y 0 ω ∂P :=
    fun k => ((hident k).comp measurable_snd).integral_eq
  unfold smean
  rw [integral_sub ((integrable_finsetSum _ fun k _ => iY k).div_const _)
    ((integrable_finsetSum _ fun k _ => iX k).div_const _), integral_div, integral_div,
    integral_finsetSum _ (fun k _ => iY k), integral_finsetSum _ (fun k _ => iX k)]
  simp only [eX, eY, sum_const, card_range, nsmul_eq_mul]
  field_simp

include hX hY hindep hident in
/-- **The variance of the difference** (Section 2.1): for iid pairs,
`Var(Ȳₙ − X̄ₙ) = (σy² + σx² − 2σxy)/n`. -/
theorem variance_diff_means (n : ℕ) :
    Var[fun ω => smean Y n ω - smean X n ω; P] =
      (Var[Y 0; P] + Var[X 0; P] - 2 * cov[X 0, Y 0; P]) / n := by
  have h := variance_mean_ratioW hX hY hindep hident 1 1 one_ne_zero n
  simp only [ratioW, div_one, one_mul, one_pow, mul_one] at h
  unfold smean
  rw [h]
  ring

include hX hY hindep hident in
/-- **The normal limit of the difference** (Section 2.1): for iid pairs,
`√n (Δ̂ₙ − (μy − μx)) ⇒ N(0, σy² + σx² − 2σxy)`. -/
theorem diff_means_clt {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (Var[Y 0; P] + Var[X 0; P] - 2 * cov[X 0, Y 0; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * ((smean Y n ω - smean X n ω) -
        ((∫ ω, Y 0 ω ∂P) - ∫ ω, X 0 ω ∂P))) atTop Z (fun _ => P) P' := by
  have hg : Measurable (fun p : ℝ × ℝ => p.2 - p.1) := by fun_prop
  have hD : iIndepFun (fun k => Y k - X k) P := hindep.comp (fun _ p => p.2 - p.1) fun _ => hg
  have hid : ∀ k, IdentDistrib (Y k - X k) (Y 0 - X 0) P P := fun k => (hident k).comp hg
  rw [← variance_sub_eq (hX 0) (hY 0)] at hZ
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k => Y k - X k) hZ
    ((hY 0).sub (hX 0)) hD hid
  convert h using 3 with n ω
  rw [inv_sqrt_mul_sub', integral_sub' ((hY 0).integrable one_le_two)
    ((hX 0).integrable one_le_two)]
  simp only [smean, Pi.sub_apply, sum_sub_distrib]
  ring

end DengKnoblichLu
end ExperimentLib
