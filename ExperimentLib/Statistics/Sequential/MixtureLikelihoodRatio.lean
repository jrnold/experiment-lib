module

public import ExperimentLib.Statistics.Sequential.LikelihoodRatio
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Mixtures of log-likelihood-ratio processes

If each law `κ θ` has a log-likelihood-ratio process `L θ` against `P`, then the mixture
`w.bind κ = ∫ κ θ dw(θ)` has the log-likelihood-ratio process
`log ∫ exp (L θ n) dw(θ)`. This is the likelihood ratio of a weighted alternative in [wald1945]
§6.1. The observations are dependent under the mixture even when they are independent under each
`κ θ`.

## Main definitions

* `mixtureLogLR w L`: the process `log ∫ exp (L θ n ω) dw(θ)`.

## Main results

* `measurable_mixtureLogLR`: `mixtureLogLR` is measurable when `L` is jointly measurable.
* `IsLogLRProcess.mixture`: `mixtureLogLR w L` is a log-likelihood-ratio process of the mixture.

LMLExplore's `MeasureTheory.Measure.rnDeriv_trim_bind_ae_eq` is the a.e. form of
`IsLogLRProcess.mixture` for Radon–Nikodym derivatives of trimmed measures. The statement here
is for given versions `L θ` in the set-integral form of `IsLogLRProcess`, and is proved directly by
Tonelli's theorem.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open ExperimentLib.Probability.StoppingRule

namespace ExperimentLib
namespace Statistics
namespace Sequential

variable {Θ Ω α : Type*} [MeasurableSpace Θ] {mΩ : MeasurableSpace Ω} [MeasurableSpace α]

/-- The log-likelihood ratio of a mixture: `log ∫ exp (L θ n ω) dw(θ)`, where `L θ` is the
log-likelihood-ratio process of the component `θ`. -/
noncomputable def mixtureLogLR (w : Measure Θ) (L : Θ → ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => Real.log (∫ θ, Real.exp (L θ n ω) ∂w)

/-- The mixture log-likelihood ratio at time `n` is measurable for any σ-algebra on `Ω` for which
`(θ, ω) ↦ L θ n ω` is jointly measurable. -/
theorem measurable_mixtureLogLR {w : Measure Θ} [SFinite w] {L : Θ → ℕ → Ω → ℝ} {n : ℕ}
    (hL : Measurable fun p : Θ × Ω => L p.1 n p.2) : Measurable (mixtureLogLR w L n) :=
  Real.measurable_log.comp
    (StronglyMeasurable.integral_prod_left' (μ := w)
      (Real.measurable_exp.comp hL).stronglyMeasurable).measurable

/-- **The likelihood ratio of a mixture is the mixture of the likelihood ratios**: if `L θ` is a
log-likelihood-ratio process of `κ θ` against `P` for every `θ`, then `log ∫ e^{L θ n} dw(θ)` is
one of the mixture `w.bind κ` against `P`. -/
theorem IsLogLRProcess.mixture {X : ℕ → Ω → α} {P : Measure Ω} [SFinite P] {w : Measure Θ}
    [SFinite w] [NeZero w] {κ : Θ → Measure Ω} (hκ : Measurable κ) [IsFiniteMeasure (w.bind κ)]
    {L : Θ → ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hL : ∀ n, Measurable fun p : Θ × Ω => L p.1 n p.2)
    (h : ∀ θ, IsLogLRProcess P (κ θ) X (L θ)) :
    IsLogLRProcess P (w.bind κ) X (mixtureLogLR w L) := by
  intro n s hs
  have hm : Measurable fun p : Θ × Ω => ENNReal.ofReal (Real.exp (L p.1 n p.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hL n))
  -- Tonelli on every event of the past
  have key : ∀ t, MeasurableSet[pastSigma X n] t → (w.bind κ) t =
      ∫⁻ ω in t, ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ n ω)) ∂w ∂P := by
    intro t ht
    rw [Measure.bind_apply (pastSigma_le hX n t ht) hκ.aemeasurable,
      lintegral_congr fun θ => h θ n t ht]
    exact lintegral_lintegral_swap hm.aemeasurable
  -- the mixture density is finite `P`-a.e., since the mixture is a finite measure
  have hfin : ∀ᵐ ω ∂P, ∫⁻ θ, ENNReal.ofReal (Real.exp (L θ n ω)) ∂w < ⊤ := by
    refine ae_lt_top hm.lintegral_prod_left' ?_
    rw [← setLIntegral_univ, ← key _ MeasurableSet.univ]
    exact measure_ne_top _ _
  rw [key s hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hfin] with ω hω
  have hnn : 0 ≤ᵐ[w] fun θ => Real.exp (L θ n ω) := ae_of_all _ fun θ => (Real.exp_pos _).le
  have hint : Integrable (fun θ => Real.exp (L θ n ω)) w :=
    ⟨(Real.measurable_exp.comp ((hL n).comp measurable_prodMk_right)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 hω⟩
  rw [mixtureLogLR, Real.exp_log (integral_exp_pos hint),
    ofReal_integral_eq_lintegral_ofReal hint hnn]

end Sequential
end Statistics
end ExperimentLib
