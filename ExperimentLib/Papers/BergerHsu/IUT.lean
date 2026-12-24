/-
Berger & Hsu, "Bioequivalence trials, intersection–union tests and equivalence confidence sets"
(Statistical Science 11(4), 1996), and Berger, "Multiparameter hypothesis testing and acceptance
sampling" (Technometrics 24(4), 1982): the general theory.

Levels and sizes (`IsLevel`, `IsSize`), the general intersection–union results `iut_isLevel_max`
and `iut_isSize_max`, and `IsLevel.isSize_of_tendsto` are in
`Statistics/Testing/IntersectionUnion.lean`.

* `isLevel_iut` (**Theorem 1**, Berger 1982 Theorem 1): the intersection–union test `⋂ᵢ Rᵢ` of
  level-`α` tests is level `α` for `H₀ = ⋃ᵢ Θᵢ`.
* `isSize_iut_of_tendsto` (**Theorem 2**): if `Rᵢ` has rejection probability tending to `α` along a
  sequence in `Θᵢ` on which every other test's rejection probability tends to `1`, the IUT has size
  exactly `α`. The printed hypothesis that `Rᵢ` is size `α` is implied by the others
  (`IsLevel.isSize_of_tendsto`).
* `iut_size_counterexample`: without the limit condition two size-`1/2` tests can form an IUT of
  size `0`.
* `coverage_ge_of_acceptance` (**Theorem 3**, test inversion; `hasConfidenceCoverage_of_isLevel` is
  the measurable case through TauCeti's confidence sets), `isLevel_of_coverage` (**Theorem 4**,
  a confidence set defines a level-`α` test), `coverage_interval_ge` (**Theorem 5**, two one-sided
  bounds give a `1 − α₁ − α₂` interval).
-/
module

public import ExperimentLib.Statistics.Testing.IntersectionUnion
public import ExperimentLib.Probability.FairCoin
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Statistics.Experiments.ConfidenceSets

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Finset

namespace ExperimentLib
namespace BergerHsu

open Statistics.Testing Probability

variable {Θ Ω : Type*} [MeasurableSpace Ω]

variable {P : Θ → Measure Ω}

/-! ### Theorem 1: an IUT of level-`α` tests is level `α` -/

variable [∀ θ, IsProbabilityMeasure (P θ)]

/-- **Theorem 1** (Berger 1982, Theorem 1): if each `Rᵢ` is a level-`α` test of `H₀ᵢ : θ ∈ Θᵢ`,
the IUT with rejection region `⋂ᵢ Rᵢ` is a level-`α` test of `H₀ : θ ∈ ⋃ᵢ Θᵢ`. -/
theorem isLevel_iut {ι : Type*} (H : ι → Set Θ) (R : ι → Set Ω) {α : ℝ}
    (h : ∀ i, IsLevel P (H i) (R i) α) : IsLevel P (⋃ i, H i) (⋂ i, R i) α :=
  iut_isLevel_max (α := fun _ => α) H R (fun _ => le_rfl) h

/-! ### Theorem 2: conditions for size exactly `α` -/

/-- **Theorem 2** as printed (Berger & Hsu's generalization of Berger 1982, Theorem 2): `Rᵢ` is
size `α` for `Θᵢ`, every other `Rⱼ` is level `α` for `Θⱼ`, and a sequence `θₗ ∈ Θᵢ` has
`P_{θₗ}(Rᵢ) → α` and `P_{θₗ}(Rⱼ) → 1` for `j ≠ i`. Then the IUT is size `α`. -/
theorem isSize_iut_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → Set Θ)
    (R : ι → Set Ω)
    (hR : ∀ j, MeasurableSet (R j)) {α : ℝ} (i : ι) (hsize : IsSize P (H i) (R i) α)
    (hlev : ∀ j ≠ i, IsLevel P (H j) (R j) α) (θs : ℕ → Θ) (hθs : ∀ l, θs l ∈ H i)
    (hi : Tendsto (fun l => (P (θs l)).real (R i)) atTop (𝓝 α))
    (hj : ∀ j ≠ i, Tendsto (fun l => (P (θs l)).real (R j)) atTop (𝓝 1)) :
    IsSize P (⋃ j, H j) (⋂ j, R j) α := by
  have hlev' : ∀ j, IsLevel P (H j) (R j) α := fun j => by
    by_cases h : j = i
    · subst h; exact hsize.isLevel
    · exact hlev j h
  exact iut_isSize_max (α := fun _ => α) H R hR hlev' i (fun _ => le_rfl) θs hθs hi hj

/-! ### The limit condition of Theorem 2 cannot be dropped -/

/-- Two tests, each of size `1/2` for its own null, whose intersection–union test has size `0`:
the law of the data does not depend on the parameter, so no sequence drives one test's rejection
probability to `1` while the other stays at its size. This is the situation of a scale-invariant
test such as a variance-ratio `F` test at a fixed number of degrees of freedom. -/
theorem iut_size_counterexample :
    (∀ b : Bool, IsSize (fun _ : Bool => fairCoin) {b} {b} (1 / 2)) ∧
      IsSize (fun _ : Bool => fairCoin) (⋃ b : Bool, {b}) (⋂ b : Bool, {b}) 0 := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold IsSize
    rw [Set.image_singleton, fairCoin_real_singleton]
    exact isLUB_singleton
  · have h : (⋂ b : Bool, ({b} : Set Bool)) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_forall]
      exact ⟨!x, by cases x <;> simp⟩
    have hu : (⋃ b : Bool, ({b} : Set Bool)) = Set.univ := by
      ext x; simp
    unfold IsSize
    rw [h, hu, Set.image_univ]
    simp only [measureReal_empty]
    rw [Set.range_const]
    exact isLUB_singleton

/-! ### Theorems 3–5: confidence sets and tests -/

/-- **Theorem 3** (Lehmann 1986, p. 90; test inversion): if `A θ₀` is the acceptance region of a
level-`α` test of `θ = θ₀` (`P_{θ₀}(A θ₀) ≥ 1 − α`), then `C x = {θ | x ∈ A θ}` is a
`100(1 − α)%` confidence set. -/
theorem coverage_ge_of_acceptance (A : Θ → Set Ω) {α : ℝ} (h : ∀ θ, 1 - α ≤ (P θ).real (A θ))
    (θ : Θ) :
    1 - α ≤ (P θ).real {x | θ ∈ {θ' | x ∈ A θ'}} :=
  h θ

/-- **Theorem 3 for measurable tests**, from TauCeti's duality of tests and confidence sets
(`TauCeti.hasConfidenceCoverage_confidenceSetOfTests`): if for every `θ₀` the test that rejects off
the measurable region `A θ₀` is level `α` for `{θ₀}`, the parameters not rejected at `x` form a
confidence set of coverage `1 − α`, with measurable coverage events. -/
theorem hasConfidenceCoverage_of_isLevel (A : Θ → Set Ω) (hA : ∀ θ, MeasurableSet (A θ)) {α : ℝ}
    (h : ∀ θ, IsLevel P {θ} (A θ)ᶜ α) :
    TauCeti.HasConfidenceCoverage P (TauCeti.confidenceSetOfTests fun θ => (A θ)ᶜ) α :=
  TauCeti.hasConfidenceCoverage_confidenceSetOfTests fun θ =>
    TauCeti.HasTestLevel.mk (TauCeti.isStatisticalTest_indicator_one_iff.2 (hA θ).compl)
      fun θ' hθ' => by
        rw [TauCeti.testPower_indicator_one (hA θ).compl]
        exact h θ θ' hθ'

/-- **Theorem 4**: if `C` is a `100(1 − α)%` confidence set, the test that rejects `H₀ : θ ∈ Θ₀`
when `C(X) ∩ Θ₀ = ∅` is level `α`. The printed hypothesis `Θ₀ ∩ Θ₁ = ∅` is not needed. -/
theorem isLevel_of_coverage (C : Ω → Set Θ) (hC : ∀ θ, MeasurableSet {x | θ ∈ C x}) {α : ℝ}
    (hcov : ∀ θ, 1 - α ≤ (P θ).real {x | θ ∈ C x}) (Θ₀ : Set Θ) :
    IsLevel P Θ₀ {x | C x ∩ Θ₀ = ∅} α := by
  intro θ hθ
  have hsub : {x | C x ∩ Θ₀ = ∅} ⊆ {x | θ ∈ C x}ᶜ := by
    intro x hx hmem
    have hx' : C x ∩ Θ₀ = ∅ := hx
    have : θ ∈ C x ∩ Θ₀ := ⟨hmem, hθ⟩
    rw [hx'] at this
    exact this
  have h1 := measureReal_mono (μ := P θ) hsub
  rw [probReal_compl_eq_one_sub (hC θ)] at h1
  linarith [hcov θ]

/-- `P(A ∩ B) ≥ P(A) + P(B) − 1`. -/
lemma real_inter_ge (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hB : MeasurableSet B) : μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hB] at h1
  linarith

/-- **Theorem 5** (Casella & Berger 1990, Exercise 9.1): if `(−∞, U(X)]` is a `100(1 − α₁)%` upper
confidence bound and `[L(X), ∞)` a `100(1 − α₂)%` lower confidence bound for `g(θ)`, then
`[L(X), U(X)]` is a `100(1 − α₁ − α₂)%` confidence interval. -/
theorem coverage_interval_ge (g : Θ → ℝ) (L U : Ω → ℝ) {α₁ α₂ : ℝ}
    (hLm : ∀ θ, MeasurableSet {x | L x ≤ g θ})
    (hU : ∀ θ, 1 - α₁ ≤ (P θ).real {x | g θ ≤ U x})
    (hL : ∀ θ, 1 - α₂ ≤ (P θ).real {x | L x ≤ g θ}) (θ : Θ) :
    1 - (α₁ + α₂) ≤ (P θ).real {x | L x ≤ g θ ∧ g θ ≤ U x} := by
  have h := real_inter_ge (P θ) (A := {x | g θ ≤ U x}) (hLm θ)
  have he : {x | g θ ≤ U x} ∩ {x | L x ≤ g θ} = {x | L x ≤ g θ ∧ g θ ≤ U x} := by
    ext x; simp [and_comm]
  rw [he] at h
  linarith [hU θ, hL θ]

end BergerHsu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BergerHsu

@[deprecated (since := "2026-12-13")] alias theorem_1 := isLevel_iut
@[deprecated (since := "2026-12-13")] alias theorem_2 := isSize_iut_of_tendsto
@[deprecated (since := "2026-12-13")] alias theorem_3 := coverage_ge_of_acceptance
@[deprecated (since := "2026-12-13")] alias theorem_4 := isLevel_of_coverage
@[deprecated (since := "2026-12-13")] alias theorem_5 := coverage_interval_ge

end ExperimentLib.BergerHsu
