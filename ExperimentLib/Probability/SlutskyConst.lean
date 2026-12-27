module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Slutsky's theorem for a deterministic sequence, with varying probability spaces

Mathlib's `TendstoInDistribution.prodMk_of_tendstoInMeasure_const` needs all the random variables on
one probability space. Finite-population limit theorems have a different space for each `n`, and the
second component is then usually a deterministic sequence.

## Main results

* `TendstoInDistribution.prodMk_const`: if `X i` converges in distribution to `Z` and `s i → c`,
  then `(X i, s i)` converges in distribution to `(Z, c)`.
* `TendstoInDistribution.tendsto_integral_comp`: the means of a bounded function of `(X i, s i)`
  converge when the function is continuous at almost every limit point.
-/

@[expose] public section

open Filter
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory

variable {ι E F Ω' : Type*} {Ω : ι → Type*} {l : Filter ι} [∀ i, MeasurableSpace (Ω i)]
  [MeasurableSpace Ω'] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {X : (i : ι) → Ω i → E} {Z : Ω' → E}

/-- **Slutsky's theorem** for a deterministic sequence, on varying probability spaces. -/
theorem TendstoInDistribution.prodMk_const (h : TendstoInDistribution X l Z μ μ') {s : ι → F}
    {c : F}
    (hs : Tendsto s l (𝓝 c)) :
    TendstoInDistribution (fun i ω ↦ (X i ω, s i)) l (fun ω ↦ (Z ω, c)) μ μ' where
  forall_aemeasurable i := (h.forall_aemeasurable i).prodMk aemeasurable_const
  aemeasurable_limit := h.aemeasurable_limit.prodMk aemeasurable_const
  tendsto := by
    have h1 := (ProbabilityMeasure.continuous_prod (α := E) (β := F)).tendsto
      ((μ'.map Z).toProbabilityMeasure, diracProba c)
    have h2 := h1.comp (h.tendsto.prodMk_nhds ((continuous_diracProba.tendsto c).comp hs))
    convert! h2 using 2 with i
    · refine Subtype.ext ?_
      change (μ i).map (fun ω ↦ (X i ω, s i)) = ((μ i).map (X i)).prod (Measure.dirac (s i))
      rw [Measure.prod_dirac, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (h.forall_aemeasurable i)]
      rfl
    · refine Subtype.ext ?_
      change μ'.map (fun ω ↦ (Z ω, c)) = (μ'.map Z).prod (Measure.dirac c)
      rw [Measure.prod_dirac, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        h.aemeasurable_limit]
      rfl

/-- The means of a bounded function of `(X i, s i)` converge when the function is continuous at
almost every limit point. -/
theorem TendstoInDistribution.tendsto_integral_comp [l.IsCountablyGenerated]
    (h : TendstoInDistribution X l Z μ μ') {s : ι → F}
    {c : F} (hs : Tendsto s l (𝓝 c)) {g : E × F → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p, |g p| ≤ C) (hcont : ∀ᵐ ω ∂μ', ContinuousAt g (Z ω, c)) :
    Tendsto (fun i ↦ ∫ ω, g (X i ω, s i) ∂μ i) l (𝓝 (∫ ω, g (Z ω, c) ∂μ')) := by
  have h1 := h.prodMk_const hs
  have h2 := h1.comp_of_ae_continuousAt (fun _ ↦ hg.aemeasurable)
    ((ae_map_iff h1.aemeasurable_limit (measurableSet_of_continuousAt g)).2 hcont)
  have hb : ∀ x : ℝ, ‖max (-|C|) (min |C| x)‖ ≤ |C| := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max (-|C|) (min |C| x)) (by fun_prop) |C| hb
  have h3 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h2.forall_aemeasurable
    h2.aemeasurable_limit).1 h2 f
  have hf : ∀ p, f (g p) = g p := fun p ↦ by
    have := abs_le.1 ((hC p).trans (le_abs_self C))
    change max (-|C|) (min |C| (g p)) = g p
    rw [min_eq_right this.2, max_eq_right this.1]
  simpa only [Function.comp_apply, hf] using h3

end MeasureTheory
