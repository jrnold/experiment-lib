module

public import ExperimentLib.Core.Dyadic.Dyadic

/-!
# Edge classes of a Bernoulli experiment

Messages, or any outcome on ordered pairs of units, split into four classes by the arms of sender
and recipient: TT, TC, CT and CC. This file gives the class totals and class counts and their
expectations under independent (Bernoulli) assignment. It is the design-based core of
[saintjacques2019messaging], §3, and is paper-independent.

Pair outcomes are indexed by the full assignment, `M i j z` (messages from `i` to `j` under `z`),
and every sum runs over ordered pairs `i ≠ j`. A class `(a, b)` collects the pairs with `z_i = a`
and `z_j = b`.

## Main definitions

* `classTotal M a b z`: the total of `M` over the pairs of class `(a, b)` (the paper's `M_ab`).
* `classCount a b z`: the number of ordered pairs `i ≠ j` in class `(a, b)` (`N_ab`).
* `classCountDiag a b z`: the same count over all ordered pairs, the diagonal included.
* `pairTotal m`: `∑_{i ≠ j} m i j`.

## Main results

* `E_classTotal_of_eq`: if the outcomes of class `(a, b)` do not depend on the assignment beyond
  the class, their expected total is `∑_{i ≠ j} P(z_i = a) P(z_j = b) m_ij`.
* `E_classTotal_common`: at a common probability `p`, `w_a w_b ∑_{i ≠ j} m_ij`, with
  `w_true = p` and `w_false = 1 - p`; `E_classTotal_pairOut` for dyadic outcomes.
* `E_classCount`, `E_classCountDiag`: `n (n - 1) w_a w_b`, plus `n w_a` on the diagonal when
  `a = b`.

## References

* [saintjacques2019messaging]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [total of a pair outcome over class `(a, b)`](goal): `∑_{i ≠ j, z_i = a, z_j = b} M_ij(z)`
for [pair outcomes indexed by the assignment](hyp:M) and [an assignment](hyp:z). -/
def classTotal (M : U → U → (U → Bool) → ℝ) (a b : Bool) (z : U → Bool) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, if z i = a ∧ z j = b then M i j z else 0

/-- The [number of ordered pairs `i ≠ j` in class `(a, b)`](goal) under [an assignment](hyp:z). -/
def classCount (a b : Bool) (z : U → Bool) : ℝ := classTotal (fun _ _ _ => 1) a b z

/-- The [number of ordered pairs in class `(a, b)`, the diagonal `i = j` included](goal). -/
def classCountDiag (a b : Bool) (z : U → Bool) : ℝ :=
  ∑ i, ∑ j, if z i = a ∧ z j = b then (1 : ℝ) else 0

/-- The [total `∑_{i ≠ j} m_ij` over ordered pairs](goal) of [a pair array](hyp:m). -/
def pairTotal (m : U → U → ℝ) : ℝ := ∑ i, ∑ j ∈ univ.erase i, m i j

/-- The number of ordered pairs `i ≠ j` is `n (n - 1)`. -/
theorem pairTotal_one : pairTotal (fun _ _ : U => (1 : ℝ)) =
    (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) := by
  unfold pairTotal
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h | h
  · simp [h]
  · rw [Nat.cast_sub h, Nat.cast_one]

/-- A class total under an assignment that makes every pair of the class equal to `m` is the
class's total of `m`. -/
theorem classTotal_congr {M : U → U → (U → Bool) → ℝ} {m : U → U → ℝ} {a b : Bool}
    (h : ∀ i j z, i ≠ j → z i = a → z j = b → M i j z = m i j) (z : U → Bool) :
    classTotal M a b z = classTotal (fun i j _ => m i j) a b z := by
  unfold classTotal
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  by_cases hz : z i = a ∧ z j = b
  · simp only [hz, and_self, ite_true, h i j z (ne_of_mem_erase hj).symm hz.1 hz.2]
  · simp only [hz, ite_false]

/-- **Expected class total.** Under [independent assignment with probabilities
`p_i ∈ (0, 1)`](hyp:hp0,hp1), if [the outcomes of class `(a, b)` equal `m` whenever the pair is in
the class](hyp:h), then [the expected class total is `∑_{i ≠ j} P(z_i = a) P(z_j = b) m_ij`](goal).
-/
theorem E_classTotal_of_eq (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {M : U → U → (U → Bool) → ℝ} (m : U → U → ℝ) {a b : Bool}
    (h : ∀ i j z, i ≠ j → z i = a → z j = b → M i j z = m i j) :
    (bd p hp0 hp1).E (classTotal M a b)
      = ∑ i, ∑ j ∈ univ.erase i, coinW (p i) a * coinW (p j) b * m i j := by
  rw [FiniteDesign.E_congr _ (classTotal_congr h)]
  unfold classTotal
  rw [FiniteDesign.E_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (ne_of_mem_erase hj).symm
  have h2 := E_two (bd p hp0 hp1) i j (fun s t => if s = a ∧ t = b then m i j else 0)
  refine h2.trans ?_
  simp only [cell_bernoulli p _ _ hij, Fintype.sum_bool]
  cases a <;> cases b <;> simp

/-- **Expected class total at a common probability.** Under [Bernoulli(`p`)](hyp:hp0,hp1), if [the
outcomes of class `(a, b)` equal `m`](hyp:h), [the expected class total is
`w_a w_b ∑_{i ≠ j} m_ij`](goal). -/
theorem E_classTotal_common (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {M : U → U → (U → Bool) → ℝ} (m : U → U → ℝ) {a b : Bool}
    (h : ∀ i j z, i ≠ j → z i = a → z j = b → M i j z = m i j) :
    (bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)).E (classTotal M a b)
      = coinW p a * coinW p b * pairTotal m := by
  rw [E_classTotal_of_eq _ _ _ m h, pairTotal, mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_sum]

/-- **Dyadic outcomes.** For [outcomes depending on the two endpoints' treatments](hyp:Y), [the
expected total of class `(a, b)` under Bernoulli(`p`) is `w_a w_b ∑_{i ≠ j} Y_ij(a, b)`](goal). -/
theorem E_classTotal_pairOut (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (Y : PairOut U) (a b : Bool) :
    (bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)).E
        (classTotal (fun i j z => Y i j (z i) (z j)) a b)
      = coinW p a * coinW p b * pairTotal (fun i j => Y i j a b) :=
  E_classTotal_common p hp0 hp1 _ fun i j z _ hi hj => by rw [hi, hj]

/-- **Expected pair counts.** Under [Bernoulli(`p`)](hyp:hp0,hp1), [the expected number of ordered
pairs `i ≠ j` in class `(a, b)` is `n (n - 1) w_a w_b`](goal). -/
theorem E_classCount (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a b : Bool) :
    (bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)).E (classCount (U := U) a b)
      = (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * (coinW p a * coinW p b) := by
  unfold classCount
  rw [E_classTotal_common p hp0 hp1 (fun _ _ => 1) fun _ _ _ _ _ _ => rfl, pairTotal_one]
  ring

/-- **Expected pair counts with the diagonal.** Counting [all ordered pairs, `i = j`
included](goal), the expectation gains `n w_a` when `a = b`. -/
theorem E_classCountDiag (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (a b : Bool) :
    (bd (fun _ => p) (fun _ => hp0) (fun _ => hp1)).E (classCountDiag (U := U) a b)
      = (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * (coinW p a * coinW p b)
        + (if a = b then (Fintype.card U : ℝ) * coinW p a else 0) := by
  have hsplit : ∀ z : U → Bool, classCountDiag a b z
      = classCount a b z + ∑ i, (fun s : Bool => if s = a ∧ s = b then (1 : ℝ) else 0) (z i) := by
    intro z
    unfold classCountDiag classCount classTotal
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ i), add_comm]
  rw [FiniteDesign.E_congr _ hsplit, FiniteDesign.E_add, E_classCount p hp0 hp1,
    FiniteDesign.E_sum]
  congr 1
  rw [sum_congr rfl fun i _ => bernoulliDesign_E_treatInd (fun _ => p) (fun _ => hp0.le)
    (fun _ => hp1.le) i (fun s : Bool => if s = a ∧ s = b then (1 : ℝ) else 0)]
  cases a <;> cases b <;> simp [coinW]
  ring

end Dyadic
end ExperimentLib
