module

public import ExperimentLib.Papers.Wald1945.Model
public import ExperimentLib.Statistics.Sequential.MixtureLikelihoodRatio
public import Mathlib.Probability.Kernel.Basic
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Wald (1945) §6.1: the SPRT against a weighted alternative

The simple hypothesis `θ = θ⁰` is tested against a mixture of the alternatives, `θ` drawn from a
weight `w`. Given `θ` the observations are i.i.d. with law `κ θ`; under the mixture they are not
independent. The likelihood ratio is `p₁ₙ/p₀ₙ = ∫ ∏_{k<n} e^{z θ (x_k)} dw(θ)`, Wald's (6.1)
divided by `p₀ₙ`, where `e^{z θ}` is the density of `κ θ` with respect to the null law.

## Main definitions

* `mixtureModel w κ`: the law of the observations under the mixture.
* `mixtureWalk w z`: the log-likelihood ratio `log (p₁ₙ/p₀ₙ)`.

## Main results

* `isLogLRProcess_mixtureWalk`: `mixtureWalk` is a log-likelihood-ratio process of the mixture.
* `mixture_sprt`: (6.5), `∫ β(θ) dw(θ) = β`, and the error bounds (3.18), (3.19) for the test
  (6.2)–(6.4), without a termination hypothesis.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ExperimentLib.Probability.StoppingRule
open ExperimentLib.Statistics.Sequential

namespace ExperimentLib
namespace Wald1945

variable {Θ α : Type*} [MeasurableSpace Θ] [MeasurableSpace α]

/-- The law of the observations under the weighted alternative: draw `θ` from `w`, then
`x₁, x₂, …` i.i.d. with law `κ θ`. Wald's `p₁ₙ` (6.1) is the density of its first `n`
observations. -/
noncomputable def mixtureModel (w : Measure Θ) (κ : Kernel Θ α) [IsMarkovKernel κ] :
    Measure (ℕ → α) :=
  w.bind fun θ => iidModel (κ θ)

/-- The i.i.d. laws depend measurably on the parameter. -/
theorem measurable_iidModel (κ : Kernel Θ α) [IsMarkovKernel κ] :
    Measurable fun θ => iidModel (κ θ) :=
  TauCeti.MeasureTheory.measurable_infinitePi_const.comp
    (κ.measurable.subtype_mk (h := fun θ => IsMarkovKernel.isProbabilityMeasure θ))

instance (w : Measure Θ) [IsProbabilityMeasure w] (κ : Kernel Θ α) [IsMarkovKernel κ] :
    IsProbabilityMeasure (mixtureModel w κ) :=
  isProbabilityMeasure_bind (measurable_iidModel κ).aemeasurable
    (ae_of_all _ fun _ => inferInstance)

/-- The log-likelihood ratio `log (p₁ₙ/p₀ₙ) = log ∫ ∏_{k<n} e^{z θ (x_k)} dw(θ)` of the weighted
alternative (6.1), where `e^{z θ}` is the one-observation likelihood ratio of `θ` against the
null. -/
noncomputable def mixtureWalk (w : Measure Θ) (z : Θ → α → ℝ) : ℕ → (ℕ → α) → ℝ :=
  fun n ω => Real.log (∫ θ, ∏ k ∈ range n, Real.exp (z θ (ω k)) ∂w)

omit [MeasurableSpace α] in
theorem mixtureWalk_eq (w : Measure Θ) (z : Θ → α → ℝ) :
    mixtureWalk w z = mixtureLogLR w fun θ => walk coord (z θ) := by
  funext n ω
  simp only [mixtureWalk, mixtureLogLR, walk, Real.exp_sum]

/-- The walks `∑_{k<n} z θ (X k)` are jointly measurable in `(θ, ω)`, for any σ-algebra that makes
the first `n` observations measurable. -/
theorem measurable_uncurry_walk {Ω : Type*} {m : MeasurableSpace Ω} {X : ℕ → Ω → α}
    {z : Θ → α → ℝ} (hz : Measurable fun p : Θ × α => z p.1 p.2) {n : ℕ}
    (hX : ∀ j < n, Measurable (X j)) :
    Measurable fun p : Θ × Ω => walk X (z p.1) n p.2 := by
  simp only [walk]
  exact Finset.measurable_sum _ fun j hj =>
    hz.comp (measurable_fst.prodMk ((hX j (mem_range.1 hj)).comp measurable_snd))

/-- The mixture log-likelihood ratio at time `k` depends only on the first `k` observations. -/
theorem measurable_mixtureWalk {w : Measure Θ} [SFinite w] {z : Θ → α → ℝ}
    (hz : Measurable fun p : Θ × α => z p.1 p.2) (k n : ℕ) (hkn : k ≤ n) :
    Measurable[pastSigma (coord (α := α)) n] (mixtureWalk w z k) := by
  rw [mixtureWalk_eq]
  refine measurable_mixtureLogLR (mΩ := pastSigma (coord (α := α)) n) ?_
  refine measurable_uncurry_walk (m := pastSigma (coord (α := α)) n) hz fun j hj => ?_
  exact (comap_measurable _).mono (comap_le_pastSigma coord (hj.trans_le hkn)) le_rfl

/-- **The mixture ratio (6.1) is a likelihood ratio**: `log ∫ ∏_{k<n} e^{z θ (x_k)} dw(θ)` is a
log-likelihood-ratio process of the weighted alternative against `H₀`. -/
theorem isLogLRProcess_mixtureWalk {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {w : Measure Θ}
    [IsProbabilityMeasure w] {κ : Kernel Θ α} [IsMarkovKernel κ] {z : Θ → α → ℝ}
    (hz : Measurable fun p : Θ × α => z p.1 p.2)
    (h : ∀ θ, κ θ = μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (z θ x))) :
    IsLogLRProcess (iidModel μ₀) (mixtureModel w κ) coord (mixtureWalk w z) := by
  have : IsFiniteMeasure (w.bind fun θ => iidModel (κ θ)) :=
    inferInstanceAs (IsFiniteMeasure (mixtureModel w κ))
  rw [mixtureWalk_eq]
  exact IsLogLRProcess.mixture (measurable_iidModel κ) measurable_coord
    (fun n => measurable_uncurry_walk hz fun j _ => measurable_coord j)
    fun θ => iid_isLogLRProcess (hz.comp measurable_prodMk_left) (h θ)

/-- **Wald's §6.1, (6.1)–(6.5)**: the SPRT (6.2)–(6.4) of `H₀` against the weighted alternative,
with thresholds `A = e^b`, `B = e^a`. Write `D₀`, `D₁` for the events that it accepts `H₀`, `H₁`,
`β(θ) = P_θ(D₀)`, `β` for the probability of `D₀` under the mixture, and `α = P₀(D₁)`. Then
`∫ β(θ) dw(θ) = β` (6.5), and the bounds (3.18), (3.19) hold: `A α ≤ 1 - β` and
`β ≤ B (1 - α)`. -/
theorem mixture_sprt {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {w : Measure Θ}
    [IsProbabilityMeasure w] {κ : Kernel Θ α} [IsMarkovKernel κ] {z : Θ → α → ℝ}
    (hz : Measurable fun p : Θ × α => z p.1 p.2)
    (h : ∀ θ, κ θ = μ₀.withDensity fun x => ENNReal.ofReal (Real.exp (z θ x))) {a b : ℝ}
    (hab : a < b) :
    let τ := sprt coord (mixtureWalk w z) (measurable_mixtureWalk hz) a b
    let D₀ := stoppedEvent τ (acceptZero (mixtureWalk w z) a)
    let D₁ := stoppedEvent τ (acceptOne (mixtureWalk w z) b)
    ∫ θ, (iidModel (κ θ)).real D₀ ∂w = (mixtureModel w κ).real D₀ ∧
      Real.exp b * (iidModel μ₀).real D₁ ≤ 1 - (mixtureModel w κ).real D₀ ∧
      (mixtureModel w κ).real D₀ ≤ Real.exp a * (1 - (iidModel μ₀).real D₁) := by
  intro τ D₀ D₁
  refine ⟨?_, sprt_error_bounds' (isLogLRProcess_mixtureWalk hz h) measurable_coord hab⟩
  have hD₀ : MeasurableSet D₀ := measurableSet_stoppedEvent τ measurable_coord
    (measurableSet_acceptZero (measurable_mixtureWalk hz))
  have hm : Measurable fun θ => iidModel (κ θ) D₀ :=
    (Measure.measurable_coe hD₀).comp (measurable_iidModel κ)
  simp only [measureReal_def]
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun θ => measure_lt_top _ _), mixtureModel,
    Measure.bind_apply hD₀ (measurable_iidModel κ).aemeasurable]

end Wald1945
end ExperimentLib
