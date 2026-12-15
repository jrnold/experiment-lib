/-
# Conditional means on events under independence

Conditional expectations given an event, written as set averages `⨍ ω in s, f ω ∂μ`, are the
form in which experimental papers state identification results: `E[Y | Z = T, D(T) = 1]`.
Two facts do most of the work.

* If `Z` is independent of `W`, conditioning a function of `W` on an event of `W` and on an
  event of `Z` gives the same mean as conditioning on the event of `W` alone:
  `E[g(W) | Z ∈ A, W ∈ B] = E[g(W) | W ∈ B]` whenever `P(Z ∈ A) > 0`.
* The law of total expectation over the partition of `s` by `t`:
  `E[f | s] = E[f | s ∩ t] P(t | s) + E[f | s \ t] P(tᶜ | s)`.

Mathlib has the ingredients (`IndepFun.integral_fun_mul_eq_mul_integral`,
`integral_inter_add_sdiff`, `measure_smul_setAverage`) but not these set-average statements.

## Main results

* `ProbabilityTheory.measureReal_preimage_inter_of_indepFun`:
  `P(Z ∈ A, W ∈ B) = P(Z ∈ A) P(W ∈ B)` in `μ.real`.
* `ProbabilityTheory.setAverage_preimage_inter_of_indepFun`:
  `E[g(W) | Z ∈ A, W ∈ B] = E[g(W) | W ∈ B]`.
* `ProbabilityTheory.condReal_preimage_inter_of_indepFun`:
  `P(W ∈ C | Z ∈ A, W ∈ B) = P(W ∈ C | W ∈ B)`.
* `MeasureTheory.setAverage_eq_add_sdiff`: the law of total expectation for set averages.

## References

* Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of Measuring Online Ad
  Effectiveness" (SSRN 2620078, 2017), Web Appendix B, proofs of Lemmas 1, 3 and 4.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Integration

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Law of total expectation for set averages.** For a finite measure, a measurable `t` and
`f` integrable on `s`, `⨍_s f = ⨍_{s ∩ t} f · μ(s ∩ t)/μ(s) + ⨍_{s \ t} f · μ(s \ t)/μ(s)`.
With `μ s = 0` both sides are `0`. -/
theorem setAverage_eq_add_sdiff [IsFiniteMeasure μ] {s t : Set Ω} (ht : MeasurableSet t)
    {f : Ω → ℝ} (hf : IntegrableOn f s μ) :
    ⨍ ω in s, f ω ∂μ =
      (⨍ ω in s ∩ t, f ω ∂μ) * (μ.real (s ∩ t) / μ.real s) +
        (⨍ ω in s \ t, f ω ∂μ) * (μ.real (s \ t) / μ.real s) := by
  have h1 := measure_smul_setAverage f (μ := μ) (s := s ∩ t) (measure_ne_top _ _)
  have h2 := measure_smul_setAverage f (μ := μ) (s := s \ t) (measure_ne_top _ _)
  have hsum := integral_inter_add_sdiff ht hf
  rw [setAverage_eq, smul_eq_mul, ← hsum, ← h1, ← h2]
  simp only [smul_eq_mul]
  rcases eq_or_ne (μ.real s) 0 with hs | hs
  · simp [hs]
  · field_simp

end MeasureTheory

namespace ProbabilityTheory

variable {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure Ω} {Z : Ω → γ} {W : Ω → β}

/-- Under independence, `P(Z ∈ A, W ∈ B) = P(Z ∈ A) P(W ∈ B)`, in `μ.real`. -/
theorem measureReal_preimage_inter_of_indepFun (hZW : IndepFun Z W μ) {A : Set γ} {B : Set β}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (Z ⁻¹' A ∩ W ⁻¹' B) = μ.real (Z ⁻¹' A) * μ.real (W ⁻¹' B) := by
  simp only [Measure.real, hZW.measure_inter_preimage_eq_mul A B hA hB, ENNReal.toReal_mul]

/-- **Conditioning on an independent event leaves a conditional mean unchanged.** If `Z` is
independent of `W` and `P(Z ∈ A) > 0`, then `E[g(W) | Z ∈ A, W ∈ B] = E[g(W) | W ∈ B]`. No
integrability is needed: both sides are `0` when `g ∘ W` is not integrable on `W ∈ B`. -/
theorem setAverage_preimage_inter_of_indepFun [IsProbabilityMeasure μ] (hZW : IndepFun Z W μ)
    (hZ : Measurable Z) (hW : Measurable W) {A : Set γ} {B : Set β} (hA : MeasurableSet A)
    (hB : MeasurableSet B) {g : β → ℝ} (hg : Measurable g) (hZA : μ (Z ⁻¹' A) ≠ 0) :
    ⨍ ω in Z ⁻¹' A ∩ W ⁻¹' B, g (W ω) ∂μ = ⨍ ω in W ⁻¹' B, g (W ω) ∂μ := by
  have hZAm : MeasurableSet (Z ⁻¹' A) := hZ hA
  have hWBm : MeasurableSet (W ⁻¹' B) := hW hB
  -- the integral over the intersection factors
  have hind : IndepFun ((A.indicator fun _ ↦ (1 : ℝ)) ∘ Z) ((B.indicator g) ∘ W) μ :=
    hZW.comp (measurable_const.indicator hA) (hg.indicator hB)
  have hint : ∫ ω in Z ⁻¹' A ∩ W ⁻¹' B, g (W ω) ∂μ =
      μ.real (Z ⁻¹' A) * ∫ ω in W ⁻¹' B, g (W ω) ∂μ := by
    rw [← integral_indicator (hZAm.inter hWBm), ← integral_indicator hWBm]
    have heq : (Z ⁻¹' A ∩ W ⁻¹' B).indicator (fun ω ↦ g (W ω)) =
        fun ω ↦ ((A.indicator fun _ ↦ (1 : ℝ)) ∘ Z) ω * ((B.indicator g) ∘ W) ω := by
      ext ω
      by_cases ha : Z ω ∈ A <;> by_cases hb : W ω ∈ B <;>
        simp [Set.indicator, ha, hb, Set.mem_inter_iff, Set.mem_preimage]
    have heq' : (W ⁻¹' B).indicator (fun ω ↦ g (W ω)) = (B.indicator g) ∘ W := by
      ext ω; by_cases hb : W ω ∈ B <;> simp [Set.indicator, hb]
    rw [heq, heq', hind.integral_fun_mul_eq_mul_integral
      ((measurable_const.indicator hA).comp hZ).aestronglyMeasurable
      ((hg.indicator hB).comp hW).aestronglyMeasurable]
    congr 1
    have : ((A.indicator fun _ ↦ (1 : ℝ)) ∘ Z) = (Z ⁻¹' A).indicator fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases ha : Z ω ∈ A <;> simp [Set.indicator, ha]
    rw [this, integral_indicator_const (1 : ℝ) hZAm, smul_eq_mul, mul_one]
  have hmeas := measureReal_preimage_inter_of_indepFun hZW hA hB
  have hpos : μ.real (Z ⁻¹' A) ≠ 0 :=
    (ENNReal.toReal_pos hZA (measure_ne_top μ _)).ne'
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint, hmeas, mul_inv]
  field_simp

/-- **Conditional probabilities under independence.** If `Z` is independent of `W` and
`P(Z ∈ A) > 0`, then `P(W ∈ C | Z ∈ A, W ∈ B) = P(W ∈ C | W ∈ B)`. -/
theorem condReal_preimage_inter_of_indepFun [IsFiniteMeasure μ] (hZW : IndepFun Z W μ)
    {A : Set γ} {B C : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hZA : μ (Z ⁻¹' A) ≠ 0) :
    μ.real (Z ⁻¹' A ∩ W ⁻¹' B ∩ W ⁻¹' C) / μ.real (Z ⁻¹' A ∩ W ⁻¹' B) =
      μ.real (W ⁻¹' B ∩ W ⁻¹' C) / μ.real (W ⁻¹' B) := by
  have hpos : μ.real (Z ⁻¹' A) ≠ 0 :=
    (ENNReal.toReal_pos hZA (measure_ne_top μ _)).ne'
  rw [Set.inter_assoc, ← Set.preimage_inter,
    measureReal_preimage_inter_of_indepFun hZW hA (hB.inter hC),
    measureReal_preimage_inter_of_indepFun hZW hA hB, Set.preimage_inter,
    mul_div_mul_left _ _ hpos]

end ProbabilityTheory
