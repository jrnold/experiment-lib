module

public import ExperimentLib.Core.Dyadic.EdgeClasses
public import ExperimentLib.Results.DiffInMeans

/-!
# Saint-Jacques, Sorenson, Chen, and Xu (2019): edge classes under Bernoulli assignment

The design-based results of [saintjacques2019messaging], §1 to §4.2. Units are treated
independently with probability `p ∈ (0, 1)`; messages `M i j z` from `i` to `j` under the
assignment `z` are split into the classes TT, TC, CT and CC by the arms of sender and recipient
(`ExperimentLib.Dyadic.classTotal`). `E_p` below is the expectation under Bernoulli(`p`).

## Main definitions

* `stylizedOutcome`: the §1 example, a feature that doubles everyone's messages once anyone has
  it.
* `placebo m`: messages that do not depend on the assignment.
* `CCUndisturbed`, `TTRampInvariant`: equations (15) and (16), read for normalized totals.
* `alphaDef`: equation (18), the response rate as a ratio of extra CT to extra TC messages.

## Main results

* `stylized_dim_eq_zero`, `stylized_gate`: the A/B test measures `0`; the true effect is `m`.
* `eq7_placebo_half`, `eq11_placebo`: placebo class expectations, normalized.
* `eq8_printed_false`, `eq8_corrected`, `eq9_printed_false`, `eq9_corrected`: the pair counts
  are `n (n - 1) p^2`, not `n^2 p^2`.
* `eq12_no_response`, `eq13_perfect_affinity`.
* `eq17_identification`, `eq19_identification`.

## References

* [saintjacques2019messaging]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib ExperimentLib.Dyadic

namespace SaintJacquesSorensonChenXu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [Bernoulli(`p`) design](goal) with [a common probability in `(0, 1)`](hyp:hp0,hp1). -/
noncomputable abbrev bern (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FiniteDesign (U → Bool) :=
  bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)

/-- Every assignment has positive probability under Bernoulli(`p`) with `p ∈ (0, 1)`. -/
lemma bern_p_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (z : U → Bool) :
    0 < (bern p hp0 hp1).p z := by
  refine prod_pos fun i _ => ?_
  cases h : z i
  · simpa [coinDesign, h] using hp1
  · simpa [coinDesign, h] using hp0

/-- A statistic that is nowhere larger than another and is smaller at one assignment has a
strictly smaller Bernoulli expectation. -/
lemma bern_E_lt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {X Y : (U → Bool) → ℝ} (h : ∀ z, X z ≤ Y z)
    (z₀ : U → Bool) (h₀ : X z₀ < Y z₀) : (bern p hp0 hp1).E X < (bern p hp0 hp1).E Y :=
  sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (h z) ((bern p hp0 hp1).p_nonneg z))
    ⟨z₀, mem_univ _, mul_lt_mul_of_pos_left h₀ (bern_p_pos p hp0 hp1 z₀)⟩

/-! ### §1: the stylized example -/

/-- The [§1 outcome](goal): every user sends [`2m` messages](hyp:m) once anyone is treated, and
`m` otherwise. -/
def stylizedOutcome (m : ℝ) (_i : U) (z : U → Bool) : ℝ :=
  if ∃ j, z j = true then 2 * m else m

omit [DecidableEq U] in
/-- **§1.** With [both arms nonempty](hyp:hz), [the difference in means is `0`](goal). -/
theorem stylized_dim_eq_zero (m : ℝ) (z : U → Bool) (hz : BothArms id z) :
    dim id (stylizedOutcome m) z = 0 := by
  have hex : ∃ j, lift id z j = true := hz.1
  have hval : ∀ i, stylizedOutcome m i (lift id z) = 2 * m := fun i => by
    simp [stylizedOutcome, hex]
  have hT : (0 : ℝ) < ∑ i, unitTreatInd id i z := sum_unitTreatInd_pos id z hz.1
  have hC : (0 : ℝ) < ∑ i, (1 - unitTreatInd id i z) := sum_one_sub_unitTreatInd_pos id z hz.2
  simp only [dim, hz, ite_true, treatedMean, controlMean, hval, ← sum_mul]
  rw [mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hC.ne', sub_self]

omit [DecidableEq U] in
/-- **§1.** On [a nonempty population](hyp:U), [the true effect of treating everyone is
`m` per user](goal). -/
theorem stylized_gate [Nonempty U] (m : ℝ) : gate (stylizedOutcome (U := U) m) = m := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [gate, stylizedOutcome, ite_true, Bool.false_eq_true, exists_const, ite_false,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-! ### §3: placebo, no response and perfect affinity -/

/-- [Placebo messages](goal): [the count from `i` to `j`](hyp:m) does not depend on the
assignment. -/
def placebo (m : U → U → ℝ) : U → U → (U → Bool) → ℝ := fun i j _ => m i j

/-- Placebo class expectations: `E_p M_ab = w_a w_b S`. -/
theorem E_placebo (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : U → U → ℝ) (a b : Bool) :
    (bern p hp0 hp1).E (classTotal (placebo m) a b) = coinW p a * coinW p b * pairTotal m :=
  E_classTotal_common p hp0 hp1 m fun _ _ _ _ _ _ => rfl

/-- **Equation (11).** Under [a placebo](hyp:m) and [Bernoulli(`p`)](hyp:hp0,hp1), [the
normalized class expectations agree](goal):
`((1-p)^2/p^2) E M_TT = ((1-p)/p) E M_TC = ((1-p)/p) E M_CT = E M_CC`. -/
theorem eq11_placebo (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : U → U → ℝ) :
    let E := fun a b => (bern p hp0 hp1).E (classTotal (placebo m) a b)
    (1 - p) ^ 2 / p ^ 2 * E true true = (1 - p) / p * E true false ∧
      (1 - p) / p * E true false = (1 - p) / p * E false true ∧
      (1 - p) / p * E false true = E false false := by
  intro E
  simp only [E, E_placebo, coinW, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Equation (7).** Under [a placebo](hyp:m) at `p = 1/2`, [the four class expectations are
equal](goal). -/
theorem eq7_placebo_half (m : U → U → ℝ) :
    let E := fun a b => (bern (1 / 2) (by norm_num) (by norm_num)).E
      (classTotal (placebo m) a b)
    E true true = E true false ∧ E true false = E false true ∧ E false true = E false false := by
  intro E
  simp only [E, E_placebo, coinW, ite_true, Bool.false_eq_true, ite_false]
  norm_num

/-- **Equation (12).** If [messages sent by control members do not depend on the
assignment](hyp:h), [the no-response contrast holds](goal): `((1-p)/p) E M_CT = E M_CC`. -/
theorem eq12_no_response (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : U → U → (U → Bool) → ℝ)
    (m : U → U → ℝ) (h : ∀ i j z, i ≠ j → z i = false → M i j z = m i j) :
    (1 - p) / p * (bern p hp0 hp1).E (classTotal M false true)
      = (bern p hp0 hp1).E (classTotal M false false) := by
  rw [E_classTotal_common p hp0 hp1 m fun i j z hij hi _ => h i j z hij hi,
    E_classTotal_common p hp0 hp1 m fun i j z hij hi _ => h i j z hij hi]
  simp only [coinW, ite_true, Bool.false_eq_true, ite_false]
  field_simp

/-- **Equation (13).** Under perfect affinity with a positive effect, [messages](hyp:M) equal
[their baseline `m`](hyp:hM) unless sender and recipient are both treated, [never fall below it
when both are](hyp:hle), and [exceed it for some treated pair under some assignment](hyp:hpos).
Then [the normalized TT expectation exceeds the other three, which agree](goal). -/
theorem eq13_perfect_affinity (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : U → U → (U → Bool) → ℝ)
    (m : U → U → ℝ) (hM : ∀ i j z, i ≠ j → (z i = false ∨ z j = false) → M i j z = m i j)
    (hle : ∀ i j z, i ≠ j → z i = true → z j = true → m i j ≤ M i j z)
    (hpos : ∃ i j z, i ≠ j ∧ z i = true ∧ z j = true ∧ m i j < M i j z) :
    let E := fun a b => (bern p hp0 hp1).E (classTotal M a b)
    (1 - p) / p * E true false < (1 - p) ^ 2 / p ^ 2 * E true true ∧
      (1 - p) / p * E true false = (1 - p) / p * E false true ∧
      (1 - p) / p * E false true = E false false := by
  intro E
  have hTC : E true false = p * (1 - p) * pairTotal m := by
    simpa [coinW] using E_classTotal_common p hp0 hp1 (a := true) (b := false) m
      fun i j z hij _ hj => hM i j z hij (Or.inr hj)
  have hCT : E false true = (1 - p) * p * pairTotal m := by
    simpa [coinW] using E_classTotal_common p hp0 hp1 (a := false) (b := true) m
      fun i j z hij hi _ => hM i j z hij (Or.inl hi)
  have hCC : E false false = (1 - p) * (1 - p) * pairTotal m := by
    simpa [coinW] using E_classTotal_common p hp0 hp1 (a := false) (b := false) m
      fun i j z hij hi _ => hM i j z hij (Or.inl hi)
  have hTT : p * p * pairTotal m < E true true := by
    have h0 : (bern p hp0 hp1).E (classTotal (placebo m) true true) = p * p * pairTotal m := by
      simpa [coinW] using E_placebo p hp0 hp1 m true true
    have hterm : ∀ z i, ∀ j ∈ univ.erase i,
        (if z i = true ∧ z j = true then placebo m i j z else 0)
          ≤ if z i = true ∧ z j = true then M i j z else 0 := fun z i j hj => by
      split_ifs with h
      · exact hle i j z (ne_of_mem_erase hj).symm h.1 h.2
      · exact le_rfl
    obtain ⟨i, j, z, hij, hi, hj, hlt⟩ := hpos
    rw [← h0]
    refine bern_E_lt p hp0 hp1
      (fun z => sum_le_sum fun i _ => sum_le_sum fun j hj => hterm z i j hj) z ?_
    refine sum_lt_sum (fun i _ => sum_le_sum fun j hj => hterm z i j hj) ⟨i, mem_univ _, ?_⟩
    exact sum_lt_sum (hterm z i) ⟨j, mem_erase.2 ⟨hij.symm, mem_univ _⟩, by
      simpa [hi, hj, placebo] using hlt⟩
  have hq : 0 < 1 - p := by linarith
  rw [hTC, hCT, hCC]
  refine ⟨?_, by ring, by field_simp⟩
  calc (1 - p) / p * (p * (1 - p) * pairTotal m)
      = (1 - p) ^ 2 / p ^ 2 * (p * p * pairTotal m) := by field_simp
    _ < (1 - p) ^ 2 / p ^ 2 * E true true := mul_lt_mul_of_pos_left hTT (by positivity)

/-! ### Equations (8) and (9): pair counts -/

/-- **Equation (8), as printed, is false.** On [a nonempty population](hyp:U), at `p = 1/2`,
[neither the off-diagonal nor the all-pairs count of TT pairs has expectation `n^2/4`](goal). -/
theorem eq8_printed_false [Nonempty U] :
    (bern (U := U) (1 / 2) (by norm_num) (by norm_num)).E (classCount true true)
        ≠ (Fintype.card U : ℝ) ^ 2 / 4 ∧
      (bern (U := U) (1 / 2) (by norm_num) (by norm_num)).E (classCountDiag true true)
        ≠ (Fintype.card U : ℝ) ^ 2 / 4 := by
  have hn : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [E_classCount, E_classCountDiag]
  simp only [coinW, ite_true]
  constructor <;> intro h <;> nlinarith

/-- **Equation (8), corrected.** At `p = 1/2`, [every class of ordered pairs `i ≠ j` has expected
size `n (n - 1)/4`](goal). -/
theorem eq8_corrected (a b : Bool) :
    (bern (U := U) (1 / 2) (by norm_num) (by norm_num)).E (classCount a b)
      = (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) / 4 := by
  rw [E_classCount]
  cases a <;> cases b <;> (norm_num [coinW]; ring)

/-- **Equation (9), as printed, is false.** On [a nonempty population](hyp:U) and for
[`p ∈ (0, 1)`](hyp:hp0,hp1), [`E(N_TT)/n^2 ≠ p^2` with or without the diagonal](goal). -/
theorem eq9_printed_false [Nonempty U] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (bern (U := U) p hp0 hp1).E (classCount true true) / (Fintype.card U : ℝ) ^ 2 ≠ p ^ 2 ∧
      (bern (U := U) p hp0 hp1).E (classCountDiag true true) / (Fintype.card U : ℝ) ^ 2
        ≠ p ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  rw [E_classCount, E_classCountDiag]
  simp only [coinW, ite_true]
  constructor <;> intro h <;> rw [div_eq_iff (by positivity)] at h <;> nlinarith [mul_pos hp0 hn,
    mul_pos (mul_pos hp0 hn) (by linarith : (0 : ℝ) < 1 - p)]

/-- **Equation (9), corrected.** Under [Bernoulli(`p`)](hyp:hp0,hp1), [the expected class sizes
over ordered pairs `i ≠ j` are `n (n - 1)` times `p^2`, `p (1 - p)`, `p (1 - p)` and
`(1 - p)^2`](goal). -/
theorem eq9_corrected (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let N := (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)
    (bern (U := U) p hp0 hp1).E (classCount true true) = N * p ^ 2 ∧
      (bern (U := U) p hp0 hp1).E (classCount true false) = N * (p * (1 - p)) ∧
      (bern (U := U) p hp0 hp1).E (classCount false true) = N * (p * (1 - p)) ∧
      (bern (U := U) p hp0 hp1).E (classCount false false) = N * (1 - p) ^ 2 := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [E_classCount]; simp only [coinW, ite_true, Bool.false_eq_true, ite_false, N]) <;> ring

/-! ### §3.1 and §4: identification -/

/-- **Equation (15)**, first equality: [the CC total of the real world equals that of the
placebo world `m`](goal) under [every assignment](hyp:M). -/
def CCUndisturbed (M : U → U → (U → Bool) → ℝ) (m : U → U → ℝ) : Prop :=
  ∀ z, classTotal M false false z = classTotal (placebo m) false false z

/-- **Equation (15)**, the normalized second equality: under [undisturbed CC
edges](hyp:h), [`E_p M_CC = (1-p)^2 S`, `S` the all-control total](goal). -/
theorem E_ccTotal_of_undisturbed (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (M : U → U → (U → Bool) → ℝ) (m : U → U → ℝ) (h : CCUndisturbed M m) :
    (bern p hp0 hp1).E (classTotal M false false) = (1 - p) ^ 2 * pairTotal m := by
  rw [FiniteDesign.E_congr _ h, E_placebo]
  simp only [coinW, Bool.false_eq_true, ite_false]
  ring

/-- **Assumption (16)**, read for normalized totals: [at ramp `p`](hyp:p), [the expected TT total
is `p^2` times the TT total at full rollout](goal). -/
def TTRampInvariant (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : U → U → (U → Bool) → ℝ) : Prop :=
  (bern p hp0 hp1).E (classTotal M true true) = p ^ 2 * classTotal M true true fun _ => true

/-- **Equation (17).** Under [undisturbed CC edges](hyp:hcc) and [ramp invariance of the
normalized TT total](hyp:htt), [the total effect of a full rollout,
`M_TT^1(1) - M_TT^0(1)`, is `E_p M_TT / p^2 - E_p M_CC / (1-p)^2`](goal). -/
theorem eq17_identification (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (M : U → U → (U → Bool) → ℝ) (m : U → U → ℝ) (hcc : CCUndisturbed M m)
    (htt : TTRampInvariant p hp0 hp1 M) :
    classTotal M true true (fun _ => true) - classTotal (placebo m) true true (fun _ => true)
      = (bern p hp0 hp1).E (classTotal M true true) / p ^ 2
        - (bern p hp0 hp1).E (classTotal M false false) / (1 - p) ^ 2 := by
  rw [htt, E_ccTotal_of_undisturbed p hp0 hp1 M m hcc]
  have h1 : classTotal (placebo m) true true (fun _ => true) = pairTotal m := by
    simp [classTotal, placebo, pairTotal]
  have hq : (1 - p) ≠ 0 := by linarith
  rw [h1]
  field_simp

/-- **Equation (18).** The [response rate](goal): extra CT messages over extra TC messages,
in expectation, with [the placebo world `m`](hyp:m) as the counterfactual. -/
noncomputable def alphaDef (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : U → U → (U → Bool) → ℝ)
    (m : U → U → ℝ) : ℝ :=
  ((bern p hp0 hp1).E (classTotal M false true)
      - (bern p hp0 hp1).E (classTotal (placebo m) false true)) /
    ((bern p hp0 hp1).E (classTotal M true false)
      - (bern p hp0 hp1).E (classTotal (placebo m) true false))

/-- **Equation (19).** Under [undisturbed CC edges](hyp:hcc), [`α` is identified from
observed class expectations](goal):
`α = (E M_CT - (p/(1-p)) E M_CC) / (E M_TC - (p/(1-p)) E M_CC)`. -/
theorem eq19_identification (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (M : U → U → (U → Bool) → ℝ) (m : U → U → ℝ) (hcc : CCUndisturbed M m) :
    alphaDef p hp0 hp1 M m
      = ((bern p hp0 hp1).E (classTotal M false true)
          - p / (1 - p) * (bern p hp0 hp1).E (classTotal M false false)) /
        ((bern p hp0 hp1).E (classTotal M true false)
          - p / (1 - p) * (bern p hp0 hp1).E (classTotal M false false)) := by
  have hq : (1 - p) ≠ 0 := by linarith
  have hk : p / (1 - p) * ((1 - p) ^ 2 * pairTotal m) = p * (1 - p) * pairTotal m := by
    field_simp
  rw [alphaDef, E_ccTotal_of_undisturbed p hp0 hp1 M m hcc, hk, E_placebo, E_placebo]
  simp only [coinW, ite_true, Bool.false_eq_true, ite_false]
  ring_nf

end SaintJacquesSorensonChenXu
