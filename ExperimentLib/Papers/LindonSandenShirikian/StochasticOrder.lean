/-
Stochastic order and expected loss (Lindon, Sanden & Shirikian, arXiv:2205.14762v2, §3.1 and
eq. (1)), from TauCeti's
`MeasureTheory.Measure.cdf_le_iff_integral_le_of_monotone`.

* `stochasticLE_iff_integral_le` (**§3.1**): `B ≼ A`, that is `F_b ≥ F_a` everywhere, iff
  `E L(B) ≤ E L(A)` for every nondecreasing `L` with both expectations finite.
* `risk_difference_nonpos` (**eq. (1)**): if `B ≼ A` then `E L(B) − E L(A) ≤ 0` for such `L`.
-/
module

public import TauCeti.Probability.StochasticOrder.Integral

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace LindonSandenShirikian

/-- **§3.1.** For Borel probability laws `ν_a`, `ν_b` on `ℝ`, `F_b(x) ≥ F_a(x)` for all `x` iff
`E L(B) ≤ E L(A)` for every nondecreasing loss `L` integrable under both laws. -/
theorem stochasticLE_iff_integral_le (νa νb : Measure ℝ) [IsProbabilityMeasure νa]
    [IsProbabilityMeasure νb] :
    (∀ x, cdf νa x ≤ cdf νb x) ↔
      ∀ L : ℝ → ℝ, Monotone L → Integrable L νb → Integrable L νa →
        ∫ x, L x ∂νb ≤ ∫ x, L x ∂νa :=
  MeasureTheory.Measure.cdf_le_iff_integral_le_of_monotone

/-- **Eq. (1).** If `B ≼ A` (`F_b ≥ F_a`), the risk difference `E L(B) − E L(A)` is at most `0` for
every nondecreasing loss `L` with `L(A)` and `L(B)` integrable. The two observations may live on
different probability spaces. -/
theorem risk_difference_nonpos {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {A : Ω → ℝ} {B : Ω' → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hle : ∀ x, cdf (P.map A) x ≤ cdf (P'.map B) x) {L : ℝ → ℝ} (hL : Monotone L)
    (hLA : Integrable (fun ω => L (A ω)) P) (hLB : Integrable (fun ω => L (B ω)) P') :
    ∫ ω, L (B ω) ∂P' - ∫ ω, L (A ω) ∂P ≤ 0 := by
  have : IsProbabilityMeasure (P.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P'.map B) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  have hLm := hL.measurable
  have h := (stochasticLE_iff_integral_le (P.map A) (P'.map B)).1 hle L hL
    ((integrable_map_measure hLm.aestronglyMeasurable hB.aemeasurable).2 hLB)
    ((integrable_map_measure hLm.aestronglyMeasurable hA.aemeasurable).2 hLA)
  rw [integral_map hB.aemeasurable hLm.aestronglyMeasurable,
    integral_map hA.aemeasurable hLm.aestronglyMeasurable] at h
  linarith

end LindonSandenShirikian
end ExperimentLib
