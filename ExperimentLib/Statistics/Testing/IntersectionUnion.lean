module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.Probability.Coupling.BooleFrechet.FrechetBounds

/-!
# Intersection–union tests

The level and size of intersection–union tests [berger1982] [bergerhsu1996].

A model is a family of probability measures `P θ` on a sample space `Ω`, indexed by a parameter
`θ : Θ`. A test is its rejection region `R ⊆ Ω`. A test is level `α` for a null `H₀ ⊆ Θ` when
`P θ R ≤ α` for every `θ ∈ H₀`, and size `α` when `α` is the least upper bound of these
rejection probabilities.

## Main definitions

* `IsLevel`, `IsSize`: level and size of a test for a null.

## Main results

* `iut_isLevel_max`: the intersection–union test `⋂ᵢ Rᵢ` of tests with levels `αᵢ ≤ a` is level
  `a` for `H₀ = ⋃ᵢ Θᵢ`. Any index type; no measurability.
* `real_iInter_ge`: `P(⋂ⱼ Rⱼ) ≥ P(Rᵢ) − ∑_{j ≠ i} (1 − P(Rⱼ))`.
* `iut_isSize_max`: if one test `i` has rejection probability tending to its level
  `αᵢ = maxⱼ αⱼ` along a sequence in `Θᵢ` on which every other test's rejection probability
  tends to `1`, the intersection–union test has size exactly `αᵢ`.
* `IsLevel.isSize_of_tendsto`: level `α` plus rejection probabilities tending to `α` give size
  `α`.

## Implementation notes

Moved from `Papers/BergerHsu/IUT.lean`. PaperLib has no intersection–union test; the Bonferroni
lower bound used for the size result is PaperLib's Boole–Fréchet bound
`measureReal_iInter_ge_max` (`PaperLib/Probability/Coupling/BooleFrechet/FrechetBounds.lean`).

## References

* [berger1982]
* [bergerhsu1996]
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset

namespace ExperimentLib
namespace Statistics
namespace Testing

variable {Θ Ω : Type*} [MeasurableSpace Ω]

/-! ### Level and size -/

/-- The test with rejection region `R` is **level `α`** for the null `H₀`:
`P θ (R) ≤ α` for every `θ ∈ H₀`. -/
def IsLevel (P : Θ → Measure Ω) (H₀ : Set Θ) (R : Set Ω) (α : ℝ) : Prop :=
  ∀ θ ∈ H₀, (P θ).real R ≤ α

/-- The test with rejection region `R` has **size `α`** for the null `H₀`: `α` is the least upper
bound of `P θ (R)` over `θ ∈ H₀` (Lehmann's `size = sup_{H₀} P(reject H₀)`). The supremum need not
be attained. -/
def IsSize (P : Θ → Measure Ω) (H₀ : Set Θ) (R : Set Ω) (α : ℝ) : Prop :=
  IsLUB ((fun θ => (P θ).real R) '' H₀) α

variable {P : Θ → Measure Ω}

lemma IsSize.isLevel {H₀ : Set Θ} {R : Set Ω} {α : ℝ} (h : IsSize P H₀ R α) :
    IsLevel P H₀ R α :=
  fun θ hθ => h.1 ⟨θ, hθ, rfl⟩

/-- A size is unique. -/
lemma IsSize.unique {H₀ : Set Θ} {R : Set Ω} {α β : ℝ} (h : IsSize P H₀ R α)
    (h' : IsSize P H₀ R β) : α = β :=
  IsLUB.unique h h'

/-- On a nonempty null, size `α` is `sSup_{H₀} P θ (R) = α` (rejection probabilities are at
most `1`, so the supremum exists). -/
lemma isSize_iff_sSup [∀ θ, IsProbabilityMeasure (P θ)] {H₀ : Set Θ} (hne : H₀.Nonempty)
    (R : Set Ω) (α : ℝ) : IsSize P H₀ R α ↔ sSup ((fun θ => (P θ).real R) '' H₀) = α := by
  have hbdd : BddAbove ((fun θ => (P θ).real R) '' H₀) :=
    ⟨1, by rintro _ ⟨θ, -, rfl⟩; exact measureReal_le_one⟩
  constructor
  · intro h; exact h.csSup_eq (hne.image _)
  · rintro rfl; exact isLUB_csSup (hne.image _) hbdd

/-! ### Intersection–union tests -/

variable [∀ θ, IsProbabilityMeasure (P θ)]

/-- **Intersection–union tests are level `max αᵢ`** ([berger1982], Theorem 1): the
intersection–union test `⋂ᵢ Rᵢ` is level `a` for `H₀ = ⋃ᵢ Θᵢ`. Any index type, no
measurability, no assumption on the joint law of the tests. -/
theorem iut_isLevel_max {ι : Type*} (H : ι → Set Θ) (R : ι → Set Ω) {α : ι → ℝ} {a : ℝ}
    (hα : ∀ i, α i ≤ a) (h : ∀ i, IsLevel P (H i) (R i) (α i)) :
    IsLevel P (⋃ i, H i) (⋂ i, R i) a := by
  intro θ hθ
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hθ
  exact (measureReal_mono (Set.iInter_subset R i)).trans ((h i θ hi).trans (hα i))

/-- Bonferroni's lower bound for a finite intersection, keeping one event whole:
`P(⋂ⱼ Rⱼ) ≥ P(Rᵢ) − ∑_{j ≠ i} (1 − P(Rⱼ))`. This is PaperLib's Boole–Fréchet bound
`1 − ∑ⱼ (1 − P(Rⱼ)) ≤ P(⋂ⱼ Rⱼ)` with the `i` term split off. -/
lemma real_iInter_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (R : ι → Set Ω) (hR : ∀ j, MeasurableSet (R j)) (i : ι) :
    μ.real (R i) - ∑ j ∈ univ.erase i, (1 - μ.real (R j)) ≤ μ.real (⋂ j, R j) := by
  have h := (le_max_right _ _).trans (PaperLib.ProbabilityTheory.measureReal_iInter_ge_max μ hR)
  rw [← Finset.add_sum_erase _ _ (mem_univ i)] at h
  linarith

/-- **Size of an intersection–union test** ([bergerhsu1996], Theorem 2, general
levels): let every `Rⱼ` be level `αⱼ` for `Θⱼ`, and let `i` attain the largest level. If a
sequence `θₗ ∈ Θᵢ` has `P_{θₗ}(Rᵢ) → αᵢ` and `P_{θₗ}(Rⱼ) → 1` for every `j ≠ i`, the IUT `⋂ⱼ Rⱼ` has
size exactly `αᵢ` for `⋃ⱼ Θⱼ`. Finitely many tests, all measurable; no assumption on their joint
law. -/ theorem iut_isSize_max {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Set Θ) (R : ι → Set
Ω)
    (hR : ∀ j, MeasurableSet (R j)) {α : ι → ℝ} (hlev : ∀ j, IsLevel P (H j) (R j) (α j))
    (i : ι) (hmax : ∀ j, α j ≤ α i) (θs : ℕ → Θ) (hθs : ∀ l, θs l ∈ H i)
    (hi : Tendsto (fun l => (P (θs l)).real (R i)) atTop (𝓝 (α i)))
    (hj : ∀ j ≠ i, Tendsto (fun l => (P (θs l)).real (R j)) atTop (𝓝 1)) :
    IsSize P (⋃ j, H j) (⋂ j, R j) (α i) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact iut_isLevel_max H R hmax hlev θ hθ
  · intro b hb
    have hθ : ∀ l, θs l ∈ ⋃ j, H j := fun l => Set.mem_iUnion.2 ⟨i, hθs l⟩
    have hlow : Tendsto (fun l => (P (θs l)).real (R i) -
        ∑ j ∈ univ.erase i, (1 - (P (θs l)).real (R j))) atTop (𝓝 (α i - 0)) := by
      refine hi.sub ?_
      have : (0 : ℝ) = ∑ j ∈ univ.erase i, (1 - 1) := by simp
      rw [this]
      refine tendsto_finsetSum _ fun j hj' => ?_
      exact tendsto_const_nhds.sub (hj j (mem_erase.1 hj').1)
    rw [sub_zero] at hlow
    refine le_of_tendsto' hlow fun l => ?_
    exact (real_iInter_ge (P (θs l)) R hR i).trans (hb ⟨θs l, hθ l, rfl⟩)

/-- A level-`α` test whose rejection probability tends to `α` along a sequence in the null has
size `α`. -/
theorem IsLevel.isSize_of_tendsto {H₀ : Set Θ} {R : Set Ω} {α : ℝ} (hlev : IsLevel P H₀ R α)
    (θs : ℕ → Θ) (hθs : ∀ l, θs l ∈ H₀)
    (hi : Tendsto (fun l => (P (θs l)).real R) atTop (𝓝 α)) : IsSize P H₀ R α :=
  ⟨by rintro _ ⟨θ, hθ, rfl⟩; exact hlev θ hθ,
    fun _ hb => le_of_tendsto' hi fun l => hb ⟨θs l, hθs l, rfl⟩⟩

end Testing
end Statistics
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Testing

@[deprecated (since := "2026-12-13")]
alias IsLevel := ExperimentLib.Statistics.Testing.IsLevel
@[deprecated (since := "2026-12-13")]
alias IsSize := ExperimentLib.Statistics.Testing.IsSize
@[deprecated (since := "2026-12-13")]
alias IsSize.isLevel := ExperimentLib.Statistics.Testing.IsSize.isLevel
@[deprecated (since := "2026-12-13")]
alias IsSize.unique := ExperimentLib.Statistics.Testing.IsSize.unique
@[deprecated (since := "2026-12-13")]
alias isSize_iff_sSup := ExperimentLib.Statistics.Testing.isSize_iff_sSup
@[deprecated (since := "2026-12-13")]
alias iut_isLevel_max := ExperimentLib.Statistics.Testing.iut_isLevel_max
@[deprecated (since := "2026-12-13")]
alias real_iInter_ge := ExperimentLib.Statistics.Testing.real_iInter_ge
@[deprecated (since := "2026-12-13")]
alias iut_isSize_max := ExperimentLib.Statistics.Testing.iut_isSize_max
@[deprecated (since := "2026-12-13")]
alias IsLevel.isSize_of_tendsto := ExperimentLib.Statistics.Testing.IsLevel.isSize_of_tendsto

end ExperimentLib.Foundations.Testing
