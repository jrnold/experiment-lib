module

public import ExperimentLib.Probability.StoppingRule.Basic
public import PaperLib.Statistics.Sequential.WaldIdentity

/-!
# Stopping rules as stopping times for the prefix filtration

This file connects the stopping rules of `StoppingRule.Basic` with PaperLib's stopping-time API.
The σ-algebra `pastSigma X n` of the first `n` observations is PaperLib's
`prefixFiltration X hX n`, the stopping time of a rule is an `IsStoppingTime` for that
filtration, and every such stopping time comes from a rule. Reading a process at the stopping
time agrees with Mathlib's `stoppedValue`, so a stopped sum `∑_{k<N} z(X k)` is
`stoppedValue (partialSumProcess fun k ω => z (X k ω)) N`. Results proved upstream for
`IsStoppingTime`, `prefixFiltration` and `partialSumProcess` transfer through these lemmas.

## Main results

* `pastSigma_eq_prefixFiltration`: `pastSigma X n = prefixFiltration X hX n`.
* `StoppingRule.isStoppingTime_stopTime`: a rule's stopping time is an `IsStoppingTime` for
  `prefixFiltration X hX`.
* `StoppingRule.ofIsStoppingTime`, `StoppingRule.stopTime_ofIsStoppingTime`: the converse.
* `StoppingRule.eq_of_forall_le_natCast_iff`: two times in `ℕ∞` are equal if they are `≤ n`
  for the same `n`; used to identify stopping times defined in different ways.
* `StoppingRule.stoppedValue_stopTime`: `stoppedValue F N ω = F (N ω) ω`, with `N` read in `ℕ`.
* `StoppingRule.stoppedValue_partialSumProcess`: the stopped sums agree with
  `partialSumProcess`.
* `StoppingRule.indep_prefixFiltration_comp`: for independent observations, `z(X n)` is
  independent of the first `n` observations.

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExperimentLib
namespace Probability
namespace StoppingRule

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α}

/-- The σ-algebra of the first `n` observations is PaperLib's prefix filtration. -/
theorem pastSigma_eq_prefixFiltration (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    pastSigma X n = prefixFiltration X hX n :=
  rfl

/-- For independent observations, a function of `X n` is independent of the first `n`
observations: the step-independence hypothesis of PaperLib's Wald identities. -/
theorem indep_prefixFiltration_comp {P : Measure Ω} (hX : ∀ n, Measurable (X n))
    (hind : iIndepFun X P) {z : α → ℝ} (hz : Measurable z) (n : ℕ) :
    Indep (prefixFiltration X hX n)
      (MeasurableSpace.comap (fun ω => z (X n ω)) inferInstance) P := by
  refine indep_of_indep_of_le_right (indep_pastSigma hX hind n) ?_
  exact (hz.comp (Measurable.of_comap_le le_rfl)).comap_le

/-- `z(X k)` is measurable for the prefix filtration at `k + 1`. -/
theorem stronglyMeasurable_prefixFiltration_comp (hX : ∀ n, Measurable (X n)) {z : α → ℝ}
    (hz : Measurable z) (k : ℕ) :
    StronglyMeasurable[prefixFiltration X hX (k + 1)] (fun ω => z (X k ω)) :=
  (hz.comp (measurable_pastSigma X (Nat.lt_succ_self k))).stronglyMeasurable

/-- Two times in `ℕ∞` that are `≤ n` for the same `n` are equal. -/
theorem eq_of_forall_le_natCast_iff {x y : ℕ∞} (h : ∀ n : ℕ, x ≤ n ↔ y ≤ n) : x = y := by
  induction x using ENat.recTopCoe with
  | top =>
    induction y using ENat.recTopCoe with
    | top => rfl
    | coe m => exact absurd ((h m).2 le_rfl) (by simp)
  | coe m =>
    have hy : y ≤ m := (h m).1 le_rfl
    induction y using ENat.recTopCoe with
    | top => simp at hy
    | coe k =>
      have h1 : (m : ℕ∞) ≤ k := (h k).2 le_rfl
      have h2 : k ≤ m := by exact_mod_cast hy
      have h3 : m ≤ k := by exact_mod_cast h1
      rw [le_antisymm h2 h3]

variable (τ : StoppingRule X)

/-- **Bridge**: the stopping time of a rule is a stopping time for the prefix filtration. -/
theorem isStoppingTime_stopTime (hX : ∀ n, Measurable (X n)) :
    IsStoppingTime (prefixFiltration X hX) τ.stopTime := by
  intro n
  exact (τ.measurableSet_cont n).compl.congr
    (Set.ext fun ω => (τ.stopTime_le_iff (n := n) (ω := ω)).symm)

/-- On `{N < ∞}`, `stoppedValue` at a rule's stopping time reads the process at `N`. (On
`{N = ∞}`, Mathlib's `stoppedValue` reads it at an arbitrary index, `stopIndex` at `0`.) -/
theorem stoppedValue_stopTime {β : Type*} (F : ℕ → Ω → β) {ω : Ω} (h : τ.stopTime ω ≠ ⊤) :
    stoppedValue F τ.stopTime ω = F (τ.stopIndex ω) ω := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  simp only [stoppedValue, stopIndex, ← hn]
  rfl

/-- If the rule stops almost surely, `stoppedValue` at its stopping time is the process read at
`stopIndex`, almost everywhere. -/
theorem stoppedValue_stopTime_ae {β : Type*} (F : ℕ → Ω → β) {P : Measure Ω}
    (hfin : P {ω | τ.stopTime ω = ⊤} = 0) :
    stoppedValue F τ.stopTime =ᵐ[P] fun ω => F (τ.stopIndex ω) ω := by
  have h_ae : ∀ᵐ ω ∂P, τ.stopTime ω ≠ ⊤ := by
    rw [ae_iff]; simpa using hfin
  filter_upwards [h_ae] with ω hω using τ.stoppedValue_stopTime F hω

/-- **Bridge**: on `{N < ∞}`, the stopped sum `∑_{k<N} z(X k)` is PaperLib's
`partialSumProcess` read at the stopping time. -/
theorem stoppedValue_partialSumProcess {z : α → ℝ} {ω : Ω} (h : τ.stopTime ω ≠ ⊤) :
    stoppedValue (partialSumProcess fun k ω => z (X k ω)) τ.stopTime ω =
      ∑ k ∈ range (τ.stopIndex ω), z (X k ω) :=
  τ.stoppedValue_stopTime _ h

/-- The lintegral of the stopping time, in PaperLib's form. -/
theorem lintegral_toENNReal_stopTime (P : Measure Ω) :
    ∫⁻ ω, ENat.toENNReal (τ.stopTime ω) ∂P = ∫⁻ ω, (τ.stopTime ω : ℝ≥0∞) ∂P :=
  rfl

end StoppingRule

namespace StoppingRule

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [mα : MeasurableSpace α]
variable {X : ℕ → Ω → α}

/-- **Bridge, converse**: a stopping time for the prefix filtration is the stopping time of the
rule that continues while `n < σ`. -/
def ofIsStoppingTime (hX : ∀ n, Measurable (X n)) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime (prefixFiltration X hX) σ) : StoppingRule X where
  cont n := {ω | (n : WithTop ℕ) < σ ω}
  measurableSet_cont n := by
    have : {ω | (n : WithTop ℕ) < σ ω} = {ω | σ ω ≤ n}ᶜ := by
      ext ω; simp
    rw [this]
    exact (hσ n).compl
  antitone_cont m n hmn ω hω := by
    show ((m : ℕ) : WithTop ℕ) < σ ω
    exact lt_of_le_of_lt (WithTop.coe_le_coe.2 hmn) hω

theorem stopTime_ofIsStoppingTime (hX : ∀ n, Measurable (X n)) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime (prefixFiltration X hX) σ) (ω : Ω) :
    (ofIsStoppingTime hX hσ).stopTime ω = σ ω := by
  refine eq_of_forall_le_natCast_iff fun n => ?_
  rw [stopTime_le_iff]
  show ¬ ((n : WithTop ℕ) < σ ω) ↔ σ ω ≤ n
  exact not_lt

end StoppingRule
end Probability
end ExperimentLib
