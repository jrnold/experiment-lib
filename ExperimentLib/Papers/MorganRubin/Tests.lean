module

public import ExperimentLib.Papers.MorganRubin.Setup
public import ExperimentLib.Statistics.Testing.MonteCarloPValue

/-!
# Morgan and Rubin (2012), Section 2.2: randomization tests and intervals

A test statistic is a function of the assignment and of the observed outcomes, and a p-value is the
probability, over the design that was actually used and with the observed outcomes held fixed, of a
statistic at least as extreme as the observed one.

## Main results

* `observed_of_sharp`: under the sharp null hypothesis the observed outcomes do not depend on the
  assignment.
* `prob_randPValue_le`: the test preserves its level, for any design and any statistic, and
  `prob_randPValue_le_rerandomized`: in particular after rerandomization.
* `mean_simulated`, `variance_simulated_le`: the simulated p-value is unbiased, with variance at
  most `1 / (4 N)`.
* `coverage`: under additivity the effects that are not rejected contain the true effect with
  probability at least `1 - α`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Finset ProbabilityTheory MeasureTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased ExperimentLib.Statistics.Testing

namespace ExperimentLib.MorganRubin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The observed outcomes. -/
def observed (y1 y0 : ι → ℝ) (w : ι → Bool) : ι → ℝ := fun i ↦ if w i then y1 i else y0 i

omit [Fintype ι] [DecidableEq ι] in
/-- **Section 2.2**: under the sharp null hypothesis the observed outcomes are the same for every
assignment. -/
theorem observed_of_sharp {y1 y0 : ι → ℝ} (h : ∀ i, y1 i = y0 i) (w w' : ι → Bool) :
    observed y1 y0 w = observed y1 y0 w' := by
  funext i
  simp [observed, h]

/-- The p-value of the randomization test with statistic `t`, computed from the observed outcomes
`y` and the assignment `w`: the probability under `D` of a statistic at least `t w y`. -/
noncomputable def randPValue (D : FiniteDesign (ι → Bool)) (t : (ι → Bool) → (ι → ℝ) → ℝ)
    (y : ι → ℝ) (w : ι → Bool) : ℝ :=
  pval D (fun w' ↦ t w' y) w

/-- **Section 2.2**: under the sharp null hypothesis the randomization test over the design that was
used rejects with probability at most `α`, whatever the design and the statistic. -/
theorem prob_randPValue_le (D : FiniteDesign (ι → Bool)) (t : (ι → Bool) → (ι → ℝ) → ℝ)
    {y1 y0 : ι → ℝ} (h : ∀ i, y1 i = y0 i) {α : ℝ} (hα : 0 ≤ α)
    [DecidablePred fun w ↦ randPValue D t (observed y1 y0 w) w ≤ α] :
    D.Pr (fun w ↦ randPValue D t (observed y1 y0 w) w ≤ α) ≤ α := by
  have h1 : ∀ w, observed y1 y0 w = y0 := fun w ↦ by
    funext i
    simp [observed, h]
  have h2 := pval_valid D (fun w ↦ t w y0) hα
  refine le_trans (le_of_eq ?_) h2
  refine D.Pr_congr _ _ fun w ↦ ?_
  rw [h1, randPValue]

/-- **Section 2.2**: the test that uses only acceptable assignments preserves its level after
rerandomization. -/
theorem prob_randPValue_le_rerandomized (D : FiniteDesign (ι → Bool)) (φ : (ι → Bool) → Prop)
    [DecidablePred φ] (hφ : 0 < D.Pr φ) (t : (ι → Bool) → (ι → ℝ) → ℝ) {y1 y0 : ι → ℝ}
    (h : ∀ i, y1 i = y0 i) {α : ℝ} (hα : 0 ≤ α)
    [DecidablePred fun w ↦ randPValue (rerandomized D φ hφ) t (observed y1 y0 w) w ≤ α] :
    (rerandomized D φ hφ).Pr
      (fun w ↦ randPValue (rerandomized D φ hφ) t (observed y1 y0 w) w ≤ α) ≤ α :=
  prob_randPValue_le _ t h hα

section Simulated

variable {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **Section 2.2**: the share of `N` acceptable draws with a statistic at least the observed one
has the p-value as its mean. -/
theorem mean_simulated [IsProbabilityMeasure P] (D : FiniteDesign (ι → Bool))
    (φ : (ι → Bool) → Prop) [DecidablePred φ] (hφ : 0 < D.Pr φ) (t : (ι → Bool) → (ι → ℝ) → ℝ)
    (y : ι → ℝ) (w : ι → Bool) {N : ℕ} (hN : 0 < N) {W : Fin N → Ω' → ι → Bool}
    (hW : ∀ b, Measurable (W b)) (hD : ∀ b, P.map (W b) = (rerandomized D φ hφ).toMeasure) :
    ∫ x, monteCarlo (fun w' ↦ t w' y) w W x ∂P = randPValue (rerandomized D φ hφ) t y w :=
  integral_monteCarlo _ _ w hN hW hD

/-- **Section 2.2**: with independent draws its variance is at most `1 / (4 N)`. -/
theorem variance_simulated_le (t : (ι → Bool) → (ι → ℝ) → ℝ) (y : ι → ℝ) (w : ι → Bool) {N : ℕ}
    (hN : 0 < N) {W : Fin N → Ω' → ι → Bool} (hW : ∀ b, Measurable (W b))
    (hind : iIndepFun W P) :
    Var[monteCarlo (fun w' ↦ t w' y) w W; P] ≤ 1 / (4 * N) :=
  variance_monteCarlo_le _ w hN hW hind

end Simulated

/-- The constant effects `θ` that the test does not reject: the outcomes without treatment implied
by `θ` are `Y - θ W`. -/
def effectSet (D : FiniteDesign (ι → Bool)) (t : (ι → Bool) → (ι → ℝ) → ℝ) (α : ℝ) (y : ι → ℝ)
    (w : ι → Bool) : Set ℝ :=
  {θ | α < randPValue D t (fun i ↦ y i - if w i then θ else 0) w}

/-- **Section 2.2**: when the treatment adds `τ` to the outcome of each unit, the effects that are
not rejected at level `α` contain `τ` with probability at least `1 - α`. -/
theorem coverage (D : FiniteDesign (ι → Bool)) (t : (ι → Bool) → (ι → ℝ) → ℝ) (y0 : ι → ℝ) (τ : ℝ)
    {α : ℝ} (hα : 0 ≤ α)
    [DecidablePred fun w ↦ τ ∈ effectSet D t α (observed (fun i ↦ y0 i + τ) y0 w) w] :
    1 - α ≤ D.Pr (fun w ↦ τ ∈ effectSet D t α (observed (fun i ↦ y0 i + τ) y0 w) w) := by
  classical
  have h1 : ∀ w, (fun i ↦ observed (fun i ↦ y0 i + τ) y0 w i - if w i then τ else 0) = y0 :=
    fun w ↦ by
      funext i
      cases hw : w i <;> simp [observed, hw]
  have h2 := pval_valid D (fun w ↦ t w y0) hα
  have h3 : D.Pr (fun w ↦ τ ∈ effectSet D t α (observed (fun i ↦ y0 i + τ) y0 w) w) =
      1 - D.Pr (fun w ↦ pval D (fun w ↦ t w y0) w ≤ α) := by
    rw [← pr_not]
    refine D.Pr_congr _ _ fun w ↦ ?_
    rw [effectSet, Set.mem_ofPred_eq, h1, randPValue, not_le]
  rw [h3]
  have h7 : D.Pr (fun w ↦ pval D (fun w ↦ t w y0) w ≤ α) ≤ α := by convert h2
  linarith

end ExperimentLib.MorganRubin
