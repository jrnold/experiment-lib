module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Ego-cluster alter assignment and loss rates

Su and Duan [su2024egocluster] assign each alter (viewer) of an ego-cluster experiment to the
variant whose egos (creators) receive the larger total edge weight from it (their
Equation (14)), and measure spillover by the loss rate: for each ego, the share of its incoming
edge weight that comes from alters assigned to the other variant (Equation (15)), averaged over
egos (Equation (16)). Their Lemma A.1 says the rule minimizes the spillover.

The rule minimizes the total misaligned edge weight `totalLoss` over all alter assignments, but
not the loss rate `lossRate`, which weights each edge by the inverse of its ego's total weight.
The loss rate is the total loss for the normalized weights `normalize e`, so the majority rule
on normalized weights minimizes it.

## Main definitions

* `aggWeight`, `IsMajority`: the aggregated weight from an alter to the egos of a variant, and
  the rule of Equation (14) with ties broken either way.
* `egoLossRate`, `lossRate`, `totalLoss`: Equations (15) and (16), and the total loss.
* `connectedLossRate`: the loss rate described in the text before Equation (6) and in Figure 4,
  which counts alters connected to an ego of the other variant.

## Main results

* `totalLoss_le_of_isMajority`: the rule minimizes the total loss.
* `totalLoss_lt_update`: moving one alter off a strict majority raises the total loss (the
  proof's step (17)).
* `lossRate_not_minimized_by_majority`: the rule does not minimize the loss rate.
* `lossRate_le_of_isMajority_normalized`: the majority rule on normalized weights does.
* `figure3_assignment`, `figure4_connectedLossRate`, `figure4_egoLossRate`: the paper's examples.

## References

* [su2024egocluster]
-/

@[expose] public section

open Finset

namespace ExperimentLib.SuDuan

variable {A G : Type*} [Fintype A] [Fintype G]

/-- The aggregated edge weight `∑_{i : z i = b} e j i` from alter `j` to the egos of variant `b`
(the sums in Equation (14)). Variants are `Bool`, `true` for treatment. -/
noncomputable def aggWeight (e : A → G → ℝ) (z : G → Bool) (j : A) (b : Bool) : ℝ :=
  ∑ i, if z i = b then e j i else 0

/-- Equation (14), with ties broken either way: every alter is assigned a variant whose egos
receive at least as much of its weight as the other variant's. -/
def IsMajority (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) : Prop :=
  ∀ j, aggWeight e z j (!x j) ≤ aggWeight e z j (x j)

/-- The edge weight into ego `i` from alters assigned to the other variant (the numerator of
Equation (15)). -/
noncomputable def misalignedWeight (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) (i : G) : ℝ :=
  ∑ j, if x j ≠ z i then e j i else 0

/-- The total edge weight `W_i = ∑_j e j i` into ego `i` (the denominator of Equation (15)). -/
noncomputable def egoWeight (e : A → G → ℝ) (i : G) : ℝ :=
  ∑ j, e j i

/-- Equation (15): the loss rate of ego `i`, its misaligned weight over its total weight. -/
noncomputable def egoLossRate (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) (i : G) : ℝ :=
  misalignedWeight e z x i / egoWeight e i

/-- Equation (16): the loss rate of the solution, the simple average of the egos' loss rates. -/
noncomputable def lossRate (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) : ℝ :=
  (∑ i, egoLossRate e z x i) / Fintype.card G

/-- The total loss: the misaligned edge weight summed over egos. -/
noncomputable def totalLoss (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) : ℝ :=
  ∑ i, misalignedWeight e z x i

/-- Edge weights divided by the total weight of their ego. -/
noncomputable def normalize (e : A → G → ℝ) : A → G → ℝ :=
  fun j i => e j i / egoWeight e i

/-- The weight from alter `j` to egos of the other variant than ego `i`'s. -/
noncomputable def crossWeight (e : A → G → ℝ) (z : G → Bool) (j : A) (i : G) : ℝ :=
  ∑ i', if z i' ≠ z i then e j i' else 0

/-- The loss rate of ego `i` as the text before Equation (6) and Figure 4 describe it: the weight
from alters that are also connected to some ego of the other variant, over the ego's total weight.
It does not depend on the alter assignment. -/
noncomputable def connectedLossRate (e : A → G → ℝ) (z : G → Bool) (i : G) : ℝ :=
  (∑ j, if 0 < crossWeight e z j i then e j i else 0) / egoWeight e i

/-- The total loss is a sum of one term per alter: its weight to the egos of the other
variant. -/
theorem totalLoss_eq_sum_aggWeight (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) :
    totalLoss e z x = ∑ j, aggWeight e z j (!x j) := by
  unfold totalLoss misalignedWeight aggWeight
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  cases h1 : x j <;> cases h2 : z i <;> simp

/-- **Lemma A.1, total-loss reading.** The rule of Equation (14), with any tie-breaking,
minimizes the total misaligned edge weight over all alter assignments. -/
theorem totalLoss_le_of_isMajority {e : A → G → ℝ} {z : G → Bool} {x : A → Bool}
    (h : IsMajority e z x) (x' : A → Bool) : totalLoss e z x ≤ totalLoss e z x' := by
  rw [totalLoss_eq_sum_aggWeight, totalLoss_eq_sum_aggWeight]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : x' j = x j
  · rw [hj]
  · have hx : (!x' j) = x j := by
      cases h1 : x' j <;> cases h2 : x j <;> simp_all
    rw [hx]
    exact h j

/-- The step (17) of the proof of Lemma A.1: moving an alter off a strict majority strictly
raises the total loss. -/
theorem totalLoss_lt_update [DecidableEq A] {e : A → G → ℝ} {z : G → Bool} {x : A → Bool}
    {k : A} (hk : aggWeight e z k (!x k) < aggWeight e z k (x k)) :
    totalLoss e z x < totalLoss e z (Function.update x k (!x k)) := by
  rw [totalLoss_eq_sum_aggWeight, totalLoss_eq_sum_aggWeight]
  refine sum_lt_sum (fun j _ => ?_) ⟨k, mem_univ k, ?_⟩
  · by_cases hj : j = k
    · subst hj; simp only [Function.update_self, Bool.not_not]; exact hk.le
    · simp [Function.update_of_ne hj]
  · simpa using hk

/-- The loss rate (16) is the total loss for the normalized weights, over the number of egos. -/
theorem lossRate_eq_totalLoss_normalize (e : A → G → ℝ) (z : G → Bool) (x : A → Bool) :
    lossRate e z x = totalLoss (normalize e) z x / Fintype.card G := by
  unfold lossRate totalLoss egoLossRate misalignedWeight normalize
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Lemma A.1, repaired for the loss rate.** The majority rule on the normalized weights
`e j i / W_i` minimizes the loss rate (16) over all alter assignments. -/
theorem lossRate_le_of_isMajority_normalized {e : A → G → ℝ} {z : G → Bool} {x : A → Bool}
    (h : IsMajority (normalize e) z x) (x' : A → Bool) : lossRate e z x ≤ lossRate e z x' := by
  rw [lossRate_eq_totalLoss_normalize, lossRate_eq_totalLoss_normalize]
  exact div_le_div_of_nonneg_right (totalLoss_le_of_isMajority h x') (Nat.cast_nonneg _)

/-! ### The counterexample to Lemma A.1 for the loss rate -/

/-- Weights of the counterexample: alter 0 sends 2 to ego 0 and 1 to ego 1; alter 1 sends 98 to
ego 0. -/
def cexWeight : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![98, 0]]

/-- Ego 0 is in treatment, ego 1 in control. -/
def cexEgo : Fin 2 → Bool := ![true, false]

/-- The assignment of Equation (14): both alters in treatment. -/
def cexMajority : Fin 2 → Bool := fun _ => true

/-- Alter 0 moved to control. -/
def cexOther : Fin 2 → Bool := ![false, true]

/-- **Lemma A.1 fails for the loss rate (16).** With nonnegative weights, the rule of
Equation (14) holds strictly for both alters and gives loss rate `1/2`, while moving alter 0 to
control gives `1/100`. -/
theorem lossRate_not_minimized_by_majority :
    (∀ j i, 0 ≤ cexWeight j i) ∧ IsMajority cexWeight cexEgo cexMajority ∧
      (∀ j, aggWeight cexWeight cexEgo j (!cexMajority j) <
        aggWeight cexWeight cexEgo j (cexMajority j)) ∧
      lossRate cexWeight cexEgo cexMajority = 1 / 2 ∧
      lossRate cexWeight cexEgo cexOther = 1 / 100 ∧
      lossRate cexWeight cexEgo cexOther < lossRate cexWeight cexEgo cexMajority := by
  have hagg : ∀ j, aggWeight cexWeight cexEgo j (!cexMajority j) <
      aggWeight cexWeight cexEgo j (cexMajority j) := by
    intro j
    fin_cases j <;>
      simp [aggWeight, cexWeight, cexEgo, cexMajority, Fin.sum_univ_two]
  have h1 : lossRate cexWeight cexEgo cexMajority = 1 / 2 := by
    simp [lossRate, egoLossRate, misalignedWeight, egoWeight, cexWeight, cexEgo, cexMajority,
      Fin.sum_univ_two]
  have h2 : lossRate cexWeight cexEgo cexOther = 1 / 100 := by
    simp [lossRate, egoLossRate, misalignedWeight, egoWeight, cexWeight, cexEgo, cexOther,
      Fin.sum_univ_two]
    norm_num
  refine ⟨?_, fun j => (hagg j).le, hagg, h1, h2, ?_⟩
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [cexWeight]
  · rw [h1, h2]; norm_num

/-! ### Figure 3 -/

/-- Figure 3: one alter with weights 2, 2, 2 to three treatment egos and 6, 5 to two control
egos. -/
def fig3Weight : Fin 1 → Fin 5 → ℝ := fun _ => ![2, 2, 2, 6, 5]

/-- Figure 3's egos: the first three in treatment, the last two in control. -/
def fig3Ego : Fin 5 → Bool := ![true, true, true, false, false]

/-- **Figure 3.** The treatment total is 6 and the control total 11, so Equation (14) assigns
the alter to control and not to treatment; among the control egos the top one has weight 6,
more than the other's 5. -/
theorem figure3_assignment :
    aggWeight fig3Weight fig3Ego 0 true = 6 ∧ aggWeight fig3Weight fig3Ego 0 false = 11 ∧
      IsMajority fig3Weight fig3Ego (fun _ => false) ∧
      ¬ IsMajority fig3Weight fig3Ego (fun _ => true) ∧ fig3Weight 0 4 < fig3Weight 0 3 := by
  have ht : aggWeight fig3Weight fig3Ego 0 true = 6 := by
    simp [aggWeight, fig3Weight, fig3Ego, Fin.sum_univ_five]; norm_num
  have hf : aggWeight fig3Weight fig3Ego 0 false = 11 := by
    simp [aggWeight, fig3Weight, fig3Ego, Fin.sum_univ_five]; norm_num
  refine ⟨ht, hf, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    simp only [Bool.not_false]
    rw [show ((⟨0, by norm_num⟩ : Fin 1)) = 0 from rfl, ht, hf]; norm_num
  · intro h
    have := h 0
    simp only [Bool.not_true] at this
    rw [ht, hf] at this; norm_num at this
  · simp [fig3Weight]; norm_num

/-! ### Figure 4 -/

/-- Figure 4 with unit weights: alters A, B, C (0 to 2) connect to egos A and B, alters D, E,
F (3 to 5) to egos A and C, alters G, H (6, 7) to ego A only. Egos A, B, C are 0, 1, 2. -/
def fig4Weight (j : Fin 8) (i : Fin 3) : ℝ :=
  if i = 0 then 1
  else if i = 1 then (if j.val < 3 then 1 else 0)
  else (if 3 ≤ j.val ∧ j.val < 6 then 1 else 0)

/-- Figure 4's egos: A and B in treatment, C in control. -/
def fig4Ego : Fin 3 → Bool := ![true, true, false]

/-- Every alter in treatment: the ties of D, E and F broken toward treatment. -/
def fig4AllT : Fin 8 → Bool := fun _ => true

/-- The ties of D, E and F broken toward control. -/
def fig4DEFC : Fin 8 → Bool := fun j => !(3 ≤ j.val ∧ j.val < 6)

/-- **Figure 4, the text's loss rate.** Counting alters connected to an ego of the other variant
gives ego A the printed `3/8`. -/
theorem figure4_connectedLossRate : connectedLossRate fig4Weight fig4Ego 0 = 3 / 8 := by
  simp only [connectedLossRate, crossWeight, egoWeight, Fin.sum_univ_eight, Fin.sum_univ_three]
  simp [fig4Weight, fig4Ego]
  norm_num

/-- **Figure 4, Equation (15).** Both tie-breaks of D, E and F are majority assignments; with
the ties broken toward treatment, ego A's loss rate (15) is `0`, not `3/8`, and with them broken
toward control it is `3/8`. -/
theorem figure4_egoLossRate :
    IsMajority fig4Weight fig4Ego fig4AllT ∧ IsMajority fig4Weight fig4Ego fig4DEFC ∧
      egoLossRate fig4Weight fig4Ego fig4AllT 0 = 0 ∧
      egoLossRate fig4Weight fig4Ego fig4DEFC 0 = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp [aggWeight, fig4Weight, fig4Ego, fig4AllT, Fin.sum_univ_three]
  · intro j
    fin_cases j <;>
      simp [aggWeight, fig4Weight, fig4Ego, fig4DEFC, Fin.sum_univ_three]
  · simp [egoLossRate, misalignedWeight, fig4Ego, fig4AllT]
  · simp only [egoLossRate, misalignedWeight, egoWeight, Fin.sum_univ_eight]
    simp [fig4Weight, fig4Ego, fig4DEFC]
    norm_num

end ExperimentLib.SuDuan
