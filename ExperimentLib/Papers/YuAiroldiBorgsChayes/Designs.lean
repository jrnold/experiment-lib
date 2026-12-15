/-
Yu, Airoldi, Borgs & Chayes (arXiv:2205.12803v2), §8: the completely randomized design as a law
on treatment vectors.

* `crd k hk`: treat a uniformly random set of exactly `k` of the `n` units. It is Causalean's
  `crdOn` (the pushforward of `completeRandomization` along `S ↦ (· ∈ S)`); see
  `ExperimentLib.Statistics.DesignBased.CompleteRandomization`.
* `pr_crd`: `E[z_i] = k/n`; `mm_crd`: `E[z_i z_j] = k(k − 1)/(n(n − 1))` for `i ≠ j`.
-/
module

public import ExperimentLib.Papers.YuAiroldiBorgsChayes.Model
public import ExperimentLib.Statistics.DesignBased.CompleteRandomization

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace YuAiroldiBorgsChayes

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [completely randomized design](goal) treating exactly [`k` units](hyp:k) chosen
uniformly at random, as a law on treatment vectors; [`k ≤ n`](hyp:hk). -/
noncomputable abbrev crd (k : ℕ) (hk : k ≤ Fintype.card U) : FiniteDesign (U → Bool) :=
  Causalean.Experimentation.TwoStageInterference.crdOn k hk

/-- Expectations under `crd` are expectations over the uniform `k`-subset. -/
lemma E_crd (k : ℕ) (hk : k ≤ Fintype.card U) (g : (U → Bool) → ℝ) :
    (crd k hk).E g = (completeRandomization k hk).E (fun S => g (fun i => decide (i ∈ S.val))) :=
  ExperimentLib.Statistics.DesignBased.E_crdOn k hk g

/-- Under complete randomization [each unit](hyp:i) is [treated with probability
`k/n`](goal). -/
theorem pr_crd (k : ℕ) (hk : k ≤ Fintype.card U) (i : U) :
    pr (crd k hk) i = (k : ℝ) / (Fintype.card U : ℝ) := by
  unfold pr
  rw [E_crd, ← completeRandomization_incl k hk i]
  unfold FiniteDesign.Pr FiniteDesign.ind
  exact FiniteDesign.E_congr _ fun S => by simp [zr]

/-- Under complete randomization [two distinct units](hyp:hij) are [jointly treated with
probability `k(k − 1)/(n(n − 1))`](goal). -/
theorem mm_crd (k : ℕ) (hk : k ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    mm (crd k hk) i j =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  unfold mm
  rw [E_crd, ← completeRandomization_incl_pair k hk hij]
  unfold FiniteDesign.Pr FiniteDesign.ind
  refine FiniteDesign.E_congr _ fun S => ?_
  by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val <;> simp [zr, hi, hj]

end YuAiroldiBorgsChayes
