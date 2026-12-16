module

public import ExperimentLib.Statistics.DesignBased.SubsetAverage
public import Mathlib.Data.Fintype.BigOperators

/-!
# Difference in means when outcomes are linear in the assignment

Under simple random sampling of a treated set `A` of `r` of the `n` elements of `s`, suppose each
observed outcome is affine in the assignment indicators, `Y_i(A) = c_i + Σ_j a_ij 1{j ∈ A}`, as
in linear models of interference. Then the difference in means over `s` has expectation

    (1/n) Σ_{i ∈ s} a_ii - (1/(n(n-1))) Σ_{i ∈ s} Σ_{j ∈ s, j ≠ i} a_ij.

The first term is the direct effect; the second is the bias from interference between units of
`s`. Indicators of elements outside `s` do not contribute.

## Main definitions

* `dimWt s r A i`: the weight of unit `i` in the difference in means, `1{i ∈ A}/r - 1{i ∉ A}/(n-r)`.

## Main results

* `dimOn_self_eq`: the difference in means as a weighted sum.
* `subsetAvg_ind_mul_dimWt`: `E(1{j ∈ A} w_i(A))`.
* `subsetAvg_dimOn_linear`: the expectation of the difference in means of affine outcomes.
* `subsetAvg_comm`: averages over independent samples commute.
* `subsetAvg_sum_sum_mem`: `E Σ_{c ∈ A} Σ_{d ∈ A} H(c, d)` under simple random sampling.

## References

* [pougetabadie2019], whose Lemma 3 and Theorem 4 are instances.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Statistics.DesignBased

variable {α : Type*} [DecidableEq α] {s : Finset α} {r : ℕ}

/-- The [weight of unit `i` in the difference in means](goal) over `s` with treated set `A` of
size `r`: `1{i ∈ A}/r - 1{i ∉ A}/(n - r)`. -/
noncomputable def dimWt (s : Finset α) (r : ℕ) (A : Finset α) (i : α) : ℝ :=
  ind A i / r - (1 - ind A i) / ((s.card : ℝ) - r)

/-- The [difference in means is the weighted sum `Σ_{i ∈ s} y_i w_i(A)`](goal). -/
theorem dimOn_self_eq (y : α → ℝ) {A : Finset α} (hA : A ⊆ s) :
    dimOn s r y y A = ∑ i ∈ s, y i * dimWt s r A i := by
  unfold dimOn dimWt
  rw [sum_sdiff_eq_sub hA, sum_mem_eq_sum_ind hA]
  have h : ∀ i, y i * (ind A i / r - (1 - ind A i) / ((s.card : ℝ) - r)) =
      (ind A i * y i) * (r : ℝ)⁻¹ - (y i - ind A i * y i) * ((s.card : ℝ) - r)⁻¹ :=
    fun i => by ring
  simp_rw [h]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib]
  ring

theorem dimWt_eq (A : Finset α) (i : α) :
    dimWt s r A i = ind A i * ((r : ℝ)⁻¹ + ((s.card : ℝ) - r)⁻¹) - ((s.card : ℝ) - r)⁻¹ := by
  unfold dimWt; ring

theorem subsetAvg_ind (hrn : r ≤ s.card) {i : α} (hi : i ∈ s) :
    subsetAvg s r (fun A => ind A i) = r / s.card :=
  subsetAvg_ind_mem hrn hi

/-- Each [weight has mean zero](goal). -/
theorem subsetAvg_dimWt (hr : 0 < r) (hrn : r < s.card) {i : α} (hi : i ∈ s) :
    subsetAvg s r (fun A => dimWt s r A i) = 0 := by
  simp_rw [dimWt_eq]
  rw [subsetAvg_sub, subsetAvg_mul_const, subsetAvg_ind hrn.le hi, subsetAvg_const hrn.le]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : (r : ℝ) < s.card := by exact_mod_cast hrn
  have h1 : (s.card : ℝ) - r ≠ 0 := by linarith
  have h2 : (s.card : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- [`E(1{j ∈ A} w_i(A))`](goal) is `1/n` for `j = i`, `-1/(n(n-1))` for another `j ∈ s`, and
`0` for `j ∉ s`. -/
theorem subsetAvg_ind_mul_dimWt (hr : 0 < r) (hrn : r < s.card) {i : α} (hi : i ∈ s) (j : α) :
    subsetAvg s r (fun A => ind A j * dimWt s r A i) =
      if j ∈ s then (if j = i then (s.card : ℝ)⁻¹ else -((s.card : ℝ) * ((s.card : ℝ) - 1))⁻¹)
      else 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : (r : ℝ) < s.card := by exact_mod_cast hrn
  have h1 : (s.card : ℝ) - r ≠ 0 := by linarith
  have h2 : (s.card : ℝ) ≠ 0 := by linarith
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj]
    simp_rw [dimWt_eq, mul_sub, ← mul_assoc, ind_mul_ind]
    rw [subsetAvg_sub, subsetAvg_mul_const, subsetAvg_mul_const]
    by_cases hji : j = i
    · subst hji
      simp only [and_self, ite_true]
      rw [show (fun A : Finset α => if j ∈ A then (1 : ℝ) else 0) = fun A => ind A j from rfl,
        subsetAvg_ind hrn.le hj]
      field_simp
      ring
    · rw [ite_eq_right hji, subsetAvg_ind_mem_pair hrn.le hj hi hji,
        subsetAvg_ind hrn.le hj]
      have hn1 : (s.card : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      field_simp
      ring
  · rw [ite_eq_right hj]
    rw [subsetAvg_congr s r (G := fun _ => 0) (fun A hA => by
      have : j ∉ A := fun h => hj ((mem_powersetCard.mp hA).1 h)
      simp [ind, this])]
    exact subsetAvg_const hrn.le 0

/-- `Σ_{j ∈ s} a_j (if j = i then x else y) = x a_i + y Σ_{j ∈ s, j ≠ i} a_j`. -/
theorem sum_mul_ite_eq {i : α} (hi : i ∈ s) (a : α → ℝ) (x y : ℝ) :
    ∑ j ∈ s, a j * (if j = i then x else y) = x * a i + y * (∑ j ∈ s, a j - a i) := by
  rw [← add_sum_erase s _ hi, ← add_sum_erase s a hi, ite_eq_left rfl,
    sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj)],
    ← sum_mul]
  ring

/-- **Expected difference in means of affine outcomes.** If [`Y_i(A) = c_i + Σ_j a_ij 1{j ∈ A}`
and `A` is a uniform `r`-subset of `s`, `0 < r < n`](hyp:hr), then [the difference in means over
`s` has expectation `(1/n) Σ_{i ∈ s} a_ii - (Σ_{i,j ∈ s} a_ij - Σ_{i ∈ s} a_ii)/(n(n-1))`](goal).
-/
theorem subsetAvg_dimOn_linear [Fintype α] (hr : 0 < r) (hrn : r < s.card) (c : α → ℝ)
    (a : α → α → ℝ) :
    subsetAvg s r (fun A => dimOn s r (fun i => c i + ∑ j, a i j * ind A j)
      (fun i => c i + ∑ j, a i j * ind A j) A) =
      (∑ i ∈ s, a i i) / s.card -
        (∑ i ∈ s, ∑ j ∈ s, a i j - ∑ i ∈ s, a i i) / ((s.card : ℝ) * ((s.card : ℝ) - 1)) := by
  rw [subsetAvg_congr s r (G := fun A => ∑ i ∈ s,
      (c i * dimWt s r A i + ∑ j, a i j * (ind A j * dimWt s r A i))) (fun A hA => by
      rw [dimOn_self_eq _ (mem_powersetCard.mp hA).1]
      refine sum_congr rfl fun i _ => ?_
      rw [add_mul, sum_mul]
      simp only [mul_assoc])]
  rw [subsetAvg_sum]
  have hper : ∀ i ∈ s, subsetAvg s r (fun A =>
      c i * dimWt s r A i + ∑ j, a i j * (ind A j * dimWt s r A i)) =
      (s.card : ℝ)⁻¹ * a i i +
        -((s.card : ℝ) * ((s.card : ℝ) - 1))⁻¹ * (∑ j ∈ s, a i j - a i i) := by
    intro i hi
    rw [subsetAvg_add, subsetAvg_const_mul, subsetAvg_dimWt hr hrn hi, mul_zero, zero_add,
      subsetAvg_sum]
    rw [sum_congr rfl fun j _ => by rw [subsetAvg_const_mul, subsetAvg_ind_mul_dimWt hr hrn hi],
      ← sum_subset (subset_univ s)
        (fun j _ hj => by rw [ite_eq_right hj, mul_zero]),
      sum_congr rfl fun j hj => by rw [ite_eq_left hj], sum_mul_ite_eq hi]
  rw [sum_congr rfl hper, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]
  ring

omit [DecidableEq α] in
/-- [Averages over independent samples can be taken in either order](goal). -/
theorem subsetAvg_comm {β : Type*} (s : Finset α) (r : ℕ) (t : Finset β) (q : ℕ)
    (F : Finset α → Finset β → ℝ) :
    subsetAvg s r (fun A => subsetAvg t q (fun B => F A B)) =
      subsetAvg t q (fun B => subsetAvg s r (fun A => F A B)) := by
  simp only [subsetAvg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  ring

omit [DecidableEq α] in
theorem subsetAvg_ite_eq_pair [DecidableEq α] (hrn : r ≤ s.card) {c d : α} (hc : c ∈ s)
    (hd : d ∈ s) :
    subsetAvg s r (fun A => ind A c * ind A d) =
      if d = c then (r : ℝ) / s.card else (r * (r - 1)) / (s.card * (s.card - 1)) := by
  simp_rw [ind_mul_ind]
  split_ifs with h
  · subst h; simp only [and_self]; exact subsetAvg_ind_mem hrn hc
  · exact subsetAvg_ind_mem_pair hrn hc hd (Ne.symm h)

/-- **Expected double sum over a sample.** Under simple random sampling of `r` of the `n`
elements of `s`, [`E Σ_{c ∈ A} Σ_{d ∈ A} H(c, d) = (r/n) Σ_c H(c, c) + r(r-1)/(n(n-1))
Σ_{c ≠ d} H(c, d)`](goal). -/
theorem subsetAvg_sum_sum_mem (hrn : r ≤ s.card) (H : α → α → ℝ) :
    subsetAvg s r (fun A => ∑ c ∈ A, ∑ d ∈ A, H c d) =
      (r : ℝ) / s.card * ∑ c ∈ s, H c c +
        (r * (r - 1)) / (s.card * (s.card - 1)) *
          (∑ c ∈ s, ∑ d ∈ s, H c d - ∑ c ∈ s, H c c) := by
  rw [subsetAvg_congr s r (G := fun A => ∑ c ∈ s, ∑ d ∈ s, H c d * (ind A c * ind A d))
    (fun A hA => by
      have hA' := (mem_powersetCard.mp hA).1
      rw [sum_mem_eq_sum_ind hA']
      refine sum_congr rfl fun c _ => ?_
      rw [sum_mem_eq_sum_ind hA', mul_sum]
      refine sum_congr rfl fun d _ => ?_
      ring)]
  have hcd : ∀ c ∈ s, subsetAvg s r (fun A => ∑ d ∈ s, H c d * (ind A c * ind A d)) =
      (r : ℝ) / s.card * H c c +
        (r * (r - 1)) / (s.card * (s.card - 1)) * (∑ d ∈ s, H c d - H c c) := by
    intro c hc
    rw [subsetAvg_sum, sum_congr rfl fun d hd => by
      rw [subsetAvg_const_mul, subsetAvg_ite_eq_pair hrn hc hd]]
    exact sum_mul_ite_eq hc (H c) _ _
  rw [subsetAvg_sum, sum_congr rfl hcd, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]

end ExperimentLib.Statistics.DesignBased
