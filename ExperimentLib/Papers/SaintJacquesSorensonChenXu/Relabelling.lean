module

public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.PerEdge

/-!
# Saint-Jacques, Sorenson, Chen, and Xu (2019): recipient-side relabelling (section 5)

Section 5 of [saintjacques2019messaging] tests "whether control and treated members receive a
different number of messages" by redrawing the arms of the recipients and keeping the arms of the
senders, since under that null "the label of recipients should not matter". Read as a statement
about messages (no message depends on its recipient's arm), this null does not make the test
valid. A member's one real arm drives both its sending and its receiving label, and members don't
message themselves.

In the example, treated members send one message to everyone else and control members send none.
A treated recipient then misses exactly the message it would have sent to itself, so the
difference in mean messages received is `-1` at every assignment, while under a redrawn
recipient labelling `w` it is `-1` only if `w` equals the real assignment.

## Main definitions

* `recipContrast M z w`: mean messages received, arm `true` minus arm `false`, when the messages
  come from the assignment `z` and the recipients are labelled by `w`.
* `recipPval D M z`: the one-sided relabelling p-value, over labellings with both arms nonempty.
* `sendAll`: treated members send one message to everyone, control members none.

## Main results

* `recipContrast_sendAll_le_iff`: the relabelled contrast is at most `-1` only for `w = z`.
* `recipPval_sendAll`: the p-value is `1/(2^n - 2)` at every assignment with both arms nonempty.
* `sec5_rejection_prob`, `sec5_level_fails`: at any level of at least `1/(2^n - 2)` the test
  rejects with probability `1 - 2/2^n`.

## References

* [saintjacques2019messaging]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib
open ExperimentLib.Statistics.DesignBased (condE)

namespace SaintJacquesSorensonChenXu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [difference in mean messages received](goal), recipients labelled `true` minus recipients
labelled `false`, when [the messages `M`](hyp:M) are those of [the assignment `z`](hyp:z) and the
recipients carry [the labels `w`](hyp:w) (`0` when a label is unused). -/
noncomputable def recipContrast (M : U → U → (U → Bool) → ℝ) (z w : U → Bool) : ℝ :=
  dim id (fun j _ => ∑ i ∈ univ.erase j, M i j z) w

/-- The [one-sided p-value of the recipient-side test](goal) at [the assignment `z`](hyp:z): the
probability, over recipient labels `w` drawn from [the design](hyp:D) given that both labels are
used, that the relabelled contrast is at most the observed one. -/
noncomputable def recipPval (D : FiniteDesign (U → Bool)) (M : U → U → (U → Bool) → ℝ)
    (z : U → Bool) : ℝ :=
  condE D (BothArms id) (FiniteDesign.ind fun w => recipContrast M z w ≤ recipContrast M z z)

/-- [No message depends on its recipient's arm](goal): changing the arm of `j` alone leaves
[every message `i → j`](hyp:M) with `i ≠ j` unchanged. -/
def RecipientLabelIrrelevant (M : U → U → (U → Bool) → ℝ) : Prop :=
  ∀ i j z s, i ≠ j → M i j (Function.update z j s) = M i j z

/-- [Treated members send one message to every other member, control members none](goal). -/
def sendAll (i _j : U) (z : U → Bool) : ℝ := if z i then 1 else 0

omit [Fintype U] in
/-- In the example, no message depends on its recipient's arm. -/
lemma sendAll_recipientLabelIrrelevant : RecipientLabelIrrelevant (sendAll (U := U)) :=
  fun i j z s hij => by simp [sendAll, Function.update_of_ne hij]

/-- The relabelled contrast is `-1` plus two nonnegative terms: the share of controls among the
recipients labelled `true` and the share of treated among those labelled `false`. -/
lemma recipContrast_sendAll (z w : U → Bool) (hw : BothArms id w) :
    recipContrast sendAll z w
      = -1 + (∑ i, unitTreatInd id i w * (1 - unitTreatInd id i z)) / ∑ i, unitTreatInd id i w
        + (∑ i, (1 - unitTreatInd id i w) * unitTreatInd id i z)
          / ∑ i, (1 - unitTreatInd id i w) := by
  have hT := (sum_unitTreatInd_pos id w hw.1).ne'
  have hC := (sum_one_sub_unitTreatInd_pos id w hw.2).ne'
  have hrec : ∀ j, ∑ i ∈ univ.erase j, sendAll i j z
      = (∑ i, unitTreatInd id i z) - unitTreatInd id j z := fun j => by
    rw [← add_sum_erase _ _ (mem_univ j), add_sub_cancel_left]
    rfl
  simp only [recipContrast, dim, hw, ite_true, treatedMean, controlMean, hrec]
  generalize ∑ i, unitTreatInd id i z = t
  have e1 : ∑ i, unitTreatInd id i w * (t - unitTreatInd id i z)
      = (t - 1) * ∑ i, unitTreatInd id i w
        + ∑ i, unitTreatInd id i w * (1 - unitTreatInd id i z) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (1 - unitTreatInd id i w) * (t - unitTreatInd id i z)
      = t * ∑ i, (1 - unitTreatInd id i w)
        - ∑ i, (1 - unitTreatInd id i w) * unitTreatInd id i z := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, add_div, sub_div, mul_div_cancel_right₀ _ hT, mul_div_cancel_right₀ _ hC]
  ring

/-- With the real labels, the contrast is `-1`: a treated recipient misses its own message. -/
lemma recipContrast_sendAll_self (z : U → Bool) (hz : BothArms id z) :
    recipContrast sendAll z z = -1 := by
  have h : ∀ i, unitTreatInd id i z = 0 ∨ unitTreatInd id i z = 1 := fun i => by
    unfold unitTreatInd treatInd; split_ifs <;> simp
  have h1 : ∑ i, unitTreatInd id i z * (1 - unitTreatInd id i z) = 0 :=
    sum_eq_zero fun i _ => by rcases h i with h | h <;> simp [h]
  have h2 : ∑ i, (1 - unitTreatInd id i z) * unitTreatInd id i z = 0 :=
    sum_eq_zero fun i _ => by rcases h i with h | h <;> simp [h]
  rw [recipContrast_sendAll z z hz, h1, h2]
  simp

/-- **Only the real labels attain `-1`.** For [recipient labels `w` that use both arms](hyp:hw),
[the relabelled contrast is at most `-1` if and only if `w = z`](goal). -/
theorem recipContrast_sendAll_le_iff (z w : U → Bool) (hw : BothArms id w) :
    recipContrast sendAll z w ≤ -1 ↔ w = z := by
  constructor
  · intro h
    rw [recipContrast_sendAll z w hw] at h
    have hT := sum_unitTreatInd_pos id w hw.1
    have hC := sum_one_sub_unitTreatInd_pos id w hw.2
    have n1 : ∀ i ∈ univ, 0 ≤ unitTreatInd id i w * (1 - unitTreatInd id i z) := fun i _ => by
      unfold unitTreatInd treatInd; split_ifs <;> norm_num
    have n2 : ∀ i ∈ univ, 0 ≤ (1 - unitTreatInd id i w) * unitTreatInd id i z := fun i _ => by
      unfold unitTreatInd treatInd; split_ifs <;> norm_num
    have d1 := div_nonneg (sum_nonneg n1) hT.le
    have d2 := div_nonneg (sum_nonneg n2) hC.le
    have z1 := (div_eq_zero_iff.1 (by linarith : (∑ i, unitTreatInd id i w *
      (1 - unitTreatInd id i z)) / ∑ i, unitTreatInd id i w = 0)).resolve_right hT.ne'
    have z2 := (div_eq_zero_iff.1 (by linarith : (∑ i, (1 - unitTreatInd id i w) *
      unitTreatInd id i z) / ∑ i, (1 - unitTreatInd id i w) = 0)).resolve_right hC.ne'
    funext i
    have t1 := (sum_eq_zero_iff_of_nonneg n1).1 z1 i (mem_univ i)
    have t2 := (sum_eq_zero_iff_of_nonneg n2).1 z2 i (mem_univ i)
    unfold unitTreatInd treatInd at t1 t2
    cases hwi : w i <;> cases hzi : z i <;> simp_all
  · rintro rfl
    exact (recipContrast_sendAll_self w hw).le

/-- The Bernoulli(`1/2`) design. -/
noncomputable abbrev bernHalf : FiniteDesign (U → Bool) :=
  bern (1 / 2) (by norm_num) (by norm_num)

/-- Every assignment has probability `1/2^n` under Bernoulli(`1/2`). -/
lemma bernHalf_p (z : U → Bool) : (bernHalf (U := U)).p z = 1 / 2 ^ Fintype.card U := by
  have h : ∀ b, cond b (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 := fun b => by cases b <;> norm_num
  change ∏ i, cond (z i) (1 / 2 : ℝ) (1 - 1 / 2) = _
  rw [prod_congr rfl fun i _ => h (z i), prod_const, card_univ, one_div_pow]

/-- Under Bernoulli(`1/2`) on a nonempty population, both arms are nonempty with probability
`1 - 2/2^n`. -/
lemma bernHalf_Pr_bothArms [Nonempty U] :
    (bernHalf (U := U)).Pr (BothArms id) = 1 - 2 / 2 ^ Fintype.card U := by
  have hind : ∀ z : U → Bool, FiniteDesign.ind (BothArms id) z
      = 1 - ((if z = fun _ => true then 1 else 0) + if z = fun _ => false then 1 else 0) := by
    intro z
    obtain ⟨i⟩ := ‹Nonempty U›
    by_cases ht : z = fun _ => true
    · have : ¬ BothArms id z := by rintro ⟨-, j, hj⟩; simp [ht] at hj
      have hf : z ≠ fun _ => false := fun h => by simpa using congrFun (ht.symm.trans h) i
      rw [ite_eq_left ht, ite_eq_right hf, FiniteDesign.ind, ite_eq_right this]
      norm_num
    · by_cases hf : z = fun _ => false
      · have : ¬ BothArms id z := by rintro ⟨⟨j, hj⟩, -⟩; simp [hf] at hj
        rw [ite_eq_right ht, ite_eq_left hf, FiniteDesign.ind, ite_eq_right this]
        norm_num
      · have : BothArms id z := by
          constructor
          · by_contra h
            push Not at h
            exact hf (funext fun j => by simpa using h j)
          · by_contra h
            push Not at h
            exact ht (funext fun j => by simpa using h j)
        simp [FiniteDesign.ind, this, ht, hf]
  unfold FiniteDesign.Pr
  rw [FiniteDesign.E_congr _ hind, FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_add]
  simp only [FiniteDesign.E, bernHalf_p, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  ring

/-- **The p-value in the example.** At [every assignment with both arms nonempty](hyp:hz), [the
recipient-side p-value is `1/(2^n - 2)`](goal), its smallest possible value. -/
theorem recipPval_sendAll (z : U → Bool) (hz : BothArms id z) :
    recipPval bernHalf sendAll z = 1 / (2 ^ Fintype.card U - 2) := by
  have : Nonempty U := hz.1.nonempty
  have hE : (bernHalf (U := U)).E (fun w =>
      FiniteDesign.ind (BothArms id) w *
        FiniteDesign.ind (fun w => recipContrast sendAll z w ≤ recipContrast sendAll z z) w)
      = 1 / 2 ^ Fintype.card U := by
    have h : ∀ w, FiniteDesign.ind (BothArms id) w * FiniteDesign.ind
        (fun w => recipContrast sendAll z w ≤ recipContrast sendAll z z) w
        = if w = z then 1 else 0 := fun w => by
      rw [recipContrast_sendAll_self z hz]
      by_cases hw : BothArms id w
      · simp only [FiniteDesign.ind, recipContrast_sendAll_le_iff z w hw, hw, ite_true, one_mul]
      · have : w ≠ z := fun h => hw (h ▸ hz)
        simp [FiniteDesign.ind, hw, this]
    rw [FiniteDesign.E_congr _ h]
    simp only [FiniteDesign.E, bernHalf_p, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true]
  have hpow : (2 : ℝ) ^ Fintype.card U ≠ 0 := by positivity
  unfold recipPval condE
  rw [bernHalf_Pr_bothArms]
  rw [hE, one_sub_div hpow, div_div_div_cancel_right₀ hpow]

/-- **Section 5: the rejection probability.** Under Bernoulli(`1/2`) on [a nonempty
population](hyp:U), with [any level of at least `1/(2^n - 2)`](hyp:hα), [the recipient-side test
rejects with probability `1 - 2/2^n`, although no message depends on its recipient's
arm](goal). -/
theorem sec5_rejection_prob [Nonempty U] (α : ℝ) (hα : 1 / (2 ^ Fintype.card U - 2) ≤ α) :
    RecipientLabelIrrelevant (sendAll (U := U)) ∧
      (bernHalf (U := U)).Pr (fun z => BothArms id z ∧ recipPval bernHalf sendAll z ≤ α)
        = 1 - 2 / 2 ^ Fintype.card U := by
  refine ⟨sendAll_recipientLabelIrrelevant, ?_⟩
  rw [← bernHalf_Pr_bothArms]
  refine FiniteDesign.Pr_congr _ _ _ fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [recipPval_sendAll z h]
  exact hα

/-- **Section 5: the test loses its level.** With [at least three units](hyp:hn) under
Bernoulli(`1/2`), at the level `α = 1/(2^n - 2)` [no message depends on its recipient's arm, yet
the recipient-side test rejects with probability above `α`](goal). -/
theorem sec5_level_fails (hn : 3 ≤ Fintype.card U) :
    RecipientLabelIrrelevant (sendAll (U := U)) ∧
      1 / (2 ^ Fintype.card U - 2) <
        (bernHalf (U := U)).Pr fun z => BothArms id z ∧
          recipPval bernHalf sendAll z ≤ 1 / (2 ^ Fintype.card U - 2) := by
  have : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨h1, h2⟩ := sec5_rejection_prob (U := U) (1 / (2 ^ Fintype.card U - 2)) le_rfl
  refine ⟨h1, ?_⟩
  rw [h2]
  have h8 : (8 : ℝ) ≤ 2 ^ Fintype.card U := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Fintype.card U := pow_le_pow_right₀ (by norm_num) hn
  generalize (2 : ℝ) ^ Fintype.card U = N at h8
  have a1 : 1 / (N - 2) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have a2 : 2 / N ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8
  linarith

end SaintJacquesSorensonChenXu
