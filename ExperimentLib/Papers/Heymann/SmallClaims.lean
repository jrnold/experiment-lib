module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Heymann (2025): two smaller claims

The capped running sum of Section 4 and the variational inequality of Section 6.

## Main results

* `cappedSum_eq`: the capped running sum is the cap of the sum.
* `complementarity_iff_vi`: complementarity is equivalent to the variational inequality on the cube.
* `vi_not_complementarity`: the condition on the spend at zero is needed.

## References

* [heymann2025counterfactual]
-/

@[expose] public section

namespace ExperimentLib.Heymann

open Finset

/-- [The capped running sum: `S 0 = 0` and `S (k + 1) = min (S k + x k) B`](goal). In the paper,
indices start at 1, so this `S k` is the paper's `S_{k+1}`, and `x k` its `x_{k+1}`. -/
noncomputable def cappedSum (x : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => min (cappedSum x B k + x k) B

/-- [After `k` steps the capped running sum is the cap of the sum of the first `k` terms](goal),
for [nonnegative terms](hyp:hx) and a [nonnegative cap](hyp:hB). So the paper's `S_T` is the cap of
the first `T - 1` terms, not of all `T` as printed in its Algorithm "Trivial Algorithm". -/
theorem cappedSum_eq {x : ℕ → ℝ} {B : ℝ} (hx : ∀ k, 0 ≤ x k) (hB : 0 ≤ B) (k : ℕ) :
    cappedSum x B k = min B (∑ i ∈ range k, x i) := by
  induction k with
  | zero => simp [cappedSum, hB]
  | succ k ih =>
    rw [cappedSum, ih, sum_range_succ]
    have := hx k
    rcases le_total B (∑ i ∈ range k, x i) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith), min_eq_left (by linarith)]
    · rw [min_eq_right h, min_comm]

/-- [The printed output of the trivial algorithm is wrong for two terms equal to 1 and a cap of 5:
the paper's `S_2` is 1, and the printed output is 2](goal). -/
theorem cappedSum_index_counterexample :
    cappedSum (fun _ => 1) 5 1 = 1 ∧ min (5 : ℝ) (∑ _i ∈ range 2, 1) = 2 := by
  constructor
  · norm_num [cappedSum]
  · norm_num

variable {C : Type*} [Fintype C]

/-- [The complementarity conditions of Section 6: every campaign is within budget, and one that
stops early has used its budget](goal), where `G` is the expected spend minus the budget. -/
def Complementarity (G : (C → ℝ) → C → ℝ) (p : C → ℝ) : Prop :=
  ∀ c, 0 ≤ 1 - p c ∧ G p c ≤ 0 ∧ (1 - p c) * G p c = 0

/-- [The variational inequality on the unit cube](goal). The printed inequality has the sign of a
minimization problem, `⟨G(p), q - p⟩ ≥ 0`. -/
def SolvesVI (G : (C → ℝ) → C → ℝ) (p : C → ℝ) : Prop :=
  ∀ q : C → ℝ, (∀ c, q c ∈ Set.Icc 0 1) → 0 ≤ ∑ c, G p c * (q c - p c)

/-- On the unit cube, [the complementarity conditions are equivalent to the variational
inequality](goal), if [a campaign that never runs is below its budget](hyp:h0). -/
theorem complementarity_iff_vi {G : (C → ℝ) → C → ℝ} {p : C → ℝ}
    (hp : ∀ c, p c ∈ Set.Icc (0 : ℝ) 1) (h0 : ∀ c, p c = 0 → G p c ≤ 0) :
    Complementarity G p ↔ SolvesVI G p := by
  classical
  constructor
  · intro h q hq
    refine sum_nonneg fun c _ => ?_
    obtain ⟨_, h2, h3⟩ := h c
    have h4 : G p c * (q c - p c) = G p c * (q c - 1) := by linarith
    rw [h4]
    exact mul_nonneg_of_nonpos_of_nonpos h2 (by linarith [(hq c).2])
  · intro h c
    have key : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G p c * (y - p c) := fun y hy => by
      have := h (Function.update p c y) fun d => by
        by_cases hd : d = c
        · subst hd; simpa using hy
        · simpa [hd] using hp d
      rw [sum_eq_single c (fun d _ hd => by simp [hd]) (by simp)] at this
      simpa using this
    have k0 := key 0 ⟨le_rfl, zero_le_one⟩
    have k1 := key 1 ⟨zero_le_one, le_rfl⟩
    have hle : G p c ≤ 0 := by
      rcases (hp c).1.eq_or_lt with h | h
      · exact h0 c h.symm
      · by_contra hpos; push Not at hpos; nlinarith [mul_pos hpos h]
    refine ⟨by linarith [(hp c).2], hle, le_antisymm ?_ (by linarith)⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(hp c).2]) hle

/-- [Without the condition at zero the equivalence fails](goal): one campaign and `G = 1`. -/
theorem vi_not_complementarity :
    ∃ (G : (Unit → ℝ) → Unit → ℝ) (p : Unit → ℝ), (∀ c, p c ∈ Set.Icc (0 : ℝ) 1) ∧
      SolvesVI G p ∧ ¬ Complementarity G p := by
  refine ⟨fun _ _ => 1, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun q hq => ?_, fun h => ?_⟩
  · simpa using (hq ()).1
  · have := (h ()).2.1; norm_num at this

end ExperimentLib.Heymann
