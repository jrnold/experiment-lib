module

public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Linearization
public import ExperimentLib.Core.GraphExamples

/-!
# An example population under anonymous interference

The complete graph `Kₙ` with the outcome functions `fᵢ(1, x) = x`, `fᵢ(0, x) = 0`, which lie in the
class `ℱ` with `C = 1`. Park and Wager ([parkwager2026]) and Li and Wager ([liwager2022]) use it
as the non-vacuity witness for their central limit theorems.

## Main definitions

* `shareOutcome`, `shareOutcomeDeriv`, `shareOutcomeDeriv2`: the outcome functions and their first
  two derivatives in the exposure.

## Main results

* `shareOutcome_classF`: the outcome functions are in `ℱ` with `C = 1`.
* `psi_complete_shareOutcome`: on `Kₙ` with `n ≥ 2` and `π = 1/2`, `ψᵢ = 2` at every unit.

## Implementation notes

Moved from `Papers/ParkWager/Witness.lean` (JRN-755), where the outcome functions were `wf`,
`wf'` and `wf''`.

## References

* [liwager2022]
* [parkwager2026]
-/

@[expose] public section



namespace ExperimentLib.Statistics.DesignBased.AnonymousInterference

/-- The [outcome functions](goal) `fᵢ(1, x) = x`, `fᵢ(0, x) = 0` on `n` units: a treated unit's
outcome is the share of its treated neighbors, a control unit's outcome is `0`. -/
noncomputable def shareOutcome (n : ℕ) : Fin n → Bool → ℝ → ℝ := fun _ w x => if w then x else 0

/-- The [derivatives](goal) of `shareOutcome` in the exposure. -/
noncomputable def shareOutcomeDeriv (n : ℕ) : Fin n → Bool → ℝ → ℝ :=
  fun _ w _ => if w then 1 else 0

/-- The [second derivatives](goal) of `shareOutcome` in the exposure. -/
noncomputable def shareOutcomeDeriv2 (n : ℕ) : Fin n → Bool → ℝ → ℝ := fun _ _ _ => 0

/-- `shareOutcome` is in the class `ℱ` with `C = 1`. -/
lemma shareOutcome_classF (n : ℕ) (i : Fin n) (w : Bool) :
    ClassF 1 (shareOutcome n i w) (shareOutcomeDeriv n i w) (shareOutcomeDeriv2 n i w) := by
  have e2 : shareOutcomeDeriv2 n i w = fun _ => (0 : ℝ) := rfl
  cases w
  · have e0 : shareOutcome n i false = fun _ => (0 : ℝ) := by funext y; simp [shareOutcome]
    have e1 : shareOutcomeDeriv n i false = fun _ => (0 : ℝ) := by
      funext y; simp [shareOutcomeDeriv]
    rw [e0, e1, e2]
    exact ⟨fun x _ => hasDerivWithinAt_const _ _ _, fun x _ => hasDerivWithinAt_const _ _ _,
      fun x _ => by simp, fun x _ => by simp, fun x _ => by simp⟩
  · have e0 : shareOutcome n i true = fun y => y := by funext y; simp [shareOutcome]
    have e1 : shareOutcomeDeriv n i true = fun _ => (1 : ℝ) := by
      funext y; simp [shareOutcomeDeriv]
    rw [e0, e1, e2]
    exact ⟨fun x _ => hasDerivWithinAt_id x _, fun x _ => hasDerivWithinAt_const _ _ _,
      fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2, fun x _ => by simp,
      fun x _ => by simp⟩

/-- On the complete graph `Kₙ` with `n ≥ 2` and `π = 1/2`, `shareOutcome` has
`ψᵢ = 1 + (n − 1)/(n − 1) = 2` at every unit. -/
lemma psi_complete_shareOutcome (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    psi (Graph.complete (Fin n)) (shareOutcome n) (fun i w => shareOutcomeDeriv n i w (1 / 2))
      (1 / 2) i = 2 := by
  have hd : ∀ j : Fin n, (Graph.complete (Fin n)).degC j = ((n - 1 : ℕ) : ℝ) := by
    intro j
    rw [Graph.degC, Graph.card_N_complete_fin]
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    exact max_eq_right this
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  unfold psi rPart qPart
  simp only [shareOutcome, shareOutcomeDeriv, ↓reduceIte, Bool.false_eq_true, hd]
  rw [Finset.sum_const, Graph.card_N_complete_fin, nsmul_eq_mul]
  field_simp
  norm_num

end ExperimentLib.Statistics.DesignBased.AnonymousInterference
