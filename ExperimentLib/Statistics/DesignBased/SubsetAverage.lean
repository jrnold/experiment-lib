module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-!
# Simple random sampling from a finite set

The uniform average of a statistic over the `r`-element subsets of a finite set `s`, written as an
explicit finite sum, and the moments of simple random sampling without replacement it gives:
first- and second-order inclusion probabilities, the mean and variance of a sample total, the
unbiasedness of the sample variance, and Neyman's mean and variance of the difference in means
[neyman1923]. The completely randomized design on a population `s` is the case where the sample
is the treated set.

These facts are in Causalean (`Var_diffInMeans_eq_neyman`, `E_Shat`) and PaperLib
(`Statistics/SurveySampling/UniformSubsetMoments.lean`) for designs on a whole type (`Fin n` or a
`Fintype`). Multi-stage designs draw the population of a later stage at random, as a `Finset` of
the unit type, so here every statement is for an arbitrary `s : Finset α`.

## Main definitions

* `subsetAvg s r F`: the average of `F A` over the `r`-subsets `A` of `s`.
* `subsetVar s r F`: the corresponding variance.
* `popMean s f`, `popVar s f`: the mean and the variance (divisor `|s| - 1`) of `f` over `s`.
* `dimOn s r y1 y0 A`: the difference in means with treated set `A ⊆ s` of size `r`.

## Main results

* `subsetAvg_ind_mem`, `subsetAvg_ind_mem_pair`: inclusion probabilities `r/n` and
  `r(r-1)/(n(n-1))`.
* `subsetAvg_sum_mem`, `subsetAvg_sq_sum_mem`: first and second moments of a sample total.
* `subsetVar_sum_mem`: `Var(Σ_{i∈A} f i) = r(n-r)/n · popVar s f`.
* `subsetAvg_popVar`: the sample variance is unbiased for `popVar s f`.
* `subsetAvg_compl`: the complement of a uniform `r`-subset is a uniform `(n-r)`-subset.
* `subsetAvg_dimOn`, `subsetVar_dimOn`: Neyman's mean and variance of the difference in means.
* `subsetAvg_subsetAvg_var_add`: the variance of `f A + g B` for independent samples.

## References

* [neyman1923]
* [cochran1977]
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Statistics.DesignBased

variable {α : Type*}

/-- The [uniform average of `F A` over the `r`-element subsets `A` of `s`](goal): the
expectation of `F` under simple random sampling of `r` elements of `s` without replacement. -/
noncomputable def subsetAvg (s : Finset α) (r : ℕ) (F : Finset α → ℝ) : ℝ :=
  (∑ A ∈ s.powersetCard r, F A) / (s.card.choose r : ℝ)

/-- The [variance of `F A` under simple random sampling of `r` elements of `s`](goal). -/
noncomputable def subsetVar (s : Finset α) (r : ℕ) (F : Finset α → ℝ) : ℝ :=
  subsetAvg s r (fun A => (F A - subsetAvg s r F) ^ 2)

/-- The [mean of `f` over the finite population `s`](goal). -/
noncomputable def popMean (s : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ s, f i) / s.card

/-- The [variance of `f` over the finite population `s`, with divisor `|s| - 1`](goal). -/
noncomputable def popVar (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ i ∈ s, (f i - popMean s f) ^ 2) / ((s.card : ℝ) - 1)

/-! ### Linearity -/

section Linearity

variable (s : Finset α) (r : ℕ)

theorem subsetAvg_congr {F G : Finset α → ℝ} (h : ∀ A ∈ s.powersetCard r, F A = G A) :
    subsetAvg s r F = subsetAvg s r G := by
  unfold subsetAvg; rw [sum_congr rfl h]

theorem subsetAvg_add (F G : Finset α → ℝ) :
    subsetAvg s r (fun A => F A + G A) = subsetAvg s r F + subsetAvg s r G := by
  unfold subsetAvg; rw [sum_add_distrib, add_div]

theorem subsetAvg_sub (F G : Finset α → ℝ) :
    subsetAvg s r (fun A => F A - G A) = subsetAvg s r F - subsetAvg s r G := by
  unfold subsetAvg; rw [sum_sub_distrib, sub_div]

theorem subsetAvg_const_mul (c : ℝ) (F : Finset α → ℝ) :
    subsetAvg s r (fun A => c * F A) = c * subsetAvg s r F := by
  unfold subsetAvg; rw [← mul_sum, mul_div_assoc]

theorem subsetAvg_mul_const (c : ℝ) (F : Finset α → ℝ) :
    subsetAvg s r (fun A => F A * c) = subsetAvg s r F * c := by
  simp_rw [mul_comm _ c]; exact subsetAvg_const_mul s r c F

theorem subsetAvg_div_const (c : ℝ) (F : Finset α → ℝ) :
    subsetAvg s r (fun A => F A / c) = subsetAvg s r F / c := by
  simp_rw [div_eq_mul_inv]; exact subsetAvg_mul_const s r c⁻¹ F

theorem subsetAvg_sum {ι : Type*} (t : Finset ι) (F : ι → Finset α → ℝ) :
    subsetAvg s r (fun A => ∑ x ∈ t, F x A) = ∑ x ∈ t, subsetAvg s r (F x) := by
  unfold subsetAvg; rw [sum_comm, sum_div]

theorem subsetAvg_neg (F : Finset α → ℝ) :
    subsetAvg s r (fun A => - F A) = - subsetAvg s r F := by
  unfold subsetAvg; rw [sum_neg_distrib, neg_div]

variable {s r}

theorem choose_card_pos (hr : r ≤ s.card) : (0 : ℝ) < (s.card.choose r : ℝ) := by
  exact_mod_cast Nat.choose_pos hr

theorem subsetAvg_const (hr : r ≤ s.card) (c : ℝ) : subsetAvg s r (fun _ => c) = c := by
  unfold subsetAvg
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  field_simp [(choose_card_pos hr).ne']

theorem subsetAvg_nonneg {F : Finset α → ℝ} (h : ∀ A ∈ s.powersetCard r, 0 ≤ F A) :
    0 ≤ subsetAvg s r F := by
  unfold subsetAvg; exact div_nonneg (sum_nonneg h) (by positivity)

theorem subsetAvg_mono {F G : Finset α → ℝ} (h : ∀ A ∈ s.powersetCard r, F A ≤ G A) :
    subsetAvg s r F ≤ subsetAvg s r G := by
  unfold subsetAvg; exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

/-- The variance is [the mean square minus the squared mean](goal). -/
theorem subsetVar_eq (hr : r ≤ s.card) (F : Finset α → ℝ) :
    subsetVar s r F = subsetAvg s r (fun A => F A ^ 2) - subsetAvg s r F ^ 2 := by
  unfold subsetVar
  have h : ∀ A, (F A - subsetAvg s r F) ^ 2 =
      F A ^ 2 + (-(2 * subsetAvg s r F) * F A + subsetAvg s r F ^ 2) := fun A => by ring
  simp_rw [h]
  rw [subsetAvg_add, subsetAvg_add, subsetAvg_const_mul, subsetAvg_const hr]
  ring

theorem subsetVar_congr {F G : Finset α → ℝ} (h : ∀ A ∈ s.powersetCard r, F A = G A) :
    subsetVar s r F = subsetVar s r G := by
  unfold subsetVar
  rw [subsetAvg_congr s r h]
  exact subsetAvg_congr s r fun A hA => by rw [h A hA]

theorem subsetVar_add_const (hr : r ≤ s.card) (F : Finset α → ℝ) (c : ℝ) :
    subsetVar s r (fun A => F A + c) = subsetVar s r F := by
  unfold subsetVar
  rw [subsetAvg_add, subsetAvg_const hr]
  congr 1; funext A; ring

theorem subsetVar_neg (F : Finset α → ℝ) :
    subsetVar s r (fun A => - F A) = subsetVar s r F := by
  unfold subsetVar
  rw [subsetAvg_neg]
  congr 1; funext A; ring

theorem subsetVar_const_mul (c : ℝ) (F : Finset α → ℝ) :
    subsetVar s r (fun A => c * F A) = c ^ 2 * subsetVar s r F := by
  unfold subsetVar
  rw [subsetAvg_const_mul, ← subsetAvg_const_mul s r (c ^ 2)]
  exact subsetAvg_congr s r fun A _ => by ring

theorem subsetVar_nonneg (F : Finset α → ℝ) : 0 ≤ subsetVar s r F :=
  subsetAvg_nonneg fun _ _ => sq_nonneg _

end Linearity

/-! ### Inclusion probabilities -/

section Inclusion

variable [DecidableEq α] {s : Finset α} {r : ℕ}

omit [DecidableEq α] in
/-- `C(n-1, r-1) / C(n, r) = r / n`. -/
theorem choose_pred_div (hr : 1 ≤ r) (hrn : r ≤ s.card) :
    ((s.card - 1).choose (r - 1) : ℝ) / (s.card.choose r : ℝ) = r / s.card := by
  have hn : 1 ≤ s.card := hr.trans hrn
  have key : s.card * (s.card - 1).choose (r - 1) = s.card.choose r * r := by
    have := Nat.add_one_mul_choose_eq (s.card - 1) (r - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr] at this
  have key' : (s.card : ℝ) * ((s.card - 1).choose (r - 1) : ℝ) = (s.card.choose r : ℝ) * r := by
    exact_mod_cast key
  have h1 : (0 : ℝ) < s.card := by exact_mod_cast hn
  rw [div_eq_div_iff (choose_card_pos hrn).ne' h1.ne']
  linarith [key']

/-- Under simple random sampling of `r` of the `n` elements of `s`, [an element `i ∈ s` is
sampled with probability `r/n`](goal). -/
theorem subsetAvg_ind_mem (hrn : r ≤ s.card) {i : α} (hi : i ∈ s) :
    subsetAvg s r (fun A => if i ∈ A then 1 else 0) = r / s.card := by
  unfold subsetAvg
  rw [sum_boole]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : ((s.powersetCard 0).filter (fun A => i ∈ A)) = ∅ := by
      ext A
      simp only [mem_filter, powersetCard_zero, mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; simp
    simp
  · have hfilter : (s.powersetCard r).filter (fun A => i ∈ A) =
        (s.powersetCard r).filter ({i} ⊆ ·) := by
      ext A; simp [Finset.singleton_subset_iff]
    rw [hfilter, card_filter_powersetCard_subset {i} s r (singleton_subset_iff.mpr hi)
      (by simp; omega), card_singleton]
    exact choose_pred_div hr hrn

omit [DecidableEq α] in
/-- `C(n-2, r-2) / C(n, r) = r(r-1) / (n(n-1))`. -/
theorem choose_pred_pred_div (hr : 2 ≤ r) (hrn : r ≤ s.card) :
    ((s.card - 2).choose (r - 2) : ℝ) / (s.card.choose r : ℝ) =
      (r * (r - 1)) / (s.card * (s.card - 1)) := by
  have hn : 2 ≤ s.card := hr.trans hrn
  have k1 : (s.card - 1) * (s.card - 2).choose (r - 2) = (s.card - 1).choose (r - 1) * (r - 1) := by
    have := Nat.add_one_mul_choose_eq (s.card - 2) (r - 2)
    rwa [show s.card - 2 + 1 = s.card - 1 by omega,
      show r - 2 + 1 = r - 1 by omega] at this
  have k2 : s.card * (s.card - 1).choose (r - 1) = s.card.choose r * r := by
    have := Nat.add_one_mul_choose_eq (s.card - 1) (r - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at this
  have k1' : ((s.card : ℝ) - 1) * ((s.card - 2).choose (r - 2) : ℝ) =
      ((s.card - 1).choose (r - 1) : ℝ) * ((r : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) k1
    push_cast [Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_sub (by omega : 1 ≤ r)] at this
    linarith
  have k2' : (s.card : ℝ) * ((s.card - 1).choose (r - 1) : ℝ) = (s.card.choose r : ℝ) * r := by
    exact_mod_cast k2
  have h1 : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hc := choose_card_pos hrn
  rw [div_eq_div_iff hc.ne' (by nlinarith)]
  have : (s.card : ℝ) * (s.card - 1) * ((s.card - 2).choose (r - 2) : ℝ) =
      (s.card.choose r : ℝ) * (r * (r - 1)) := by
    rw [mul_assoc, k1', ← mul_assoc, k2']; ring
  linarith

/-- Under simple random sampling of `r` of the `n` elements of `s`, [two distinct elements of
`s` are both sampled with probability `r(r-1)/(n(n-1))`](goal). -/
theorem subsetAvg_ind_mem_pair (hrn : r ≤ s.card) {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    subsetAvg s r (fun A => if i ∈ A ∧ j ∈ A then 1 else 0) =
      (r * (r - 1)) / (s.card * (s.card - 1)) := by
  unfold subsetAvg
  rw [sum_boole]
  rcases lt_or_ge r 2 with hr | hr
  · have : ((s.powersetCard r).filter (fun A => i ∈ A ∧ j ∈ A)) = ∅ := by
      ext A
      simp only [mem_filter, mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      intro ⟨_, hA⟩ hiA hjA
      have : ({i, j} : Finset α) ⊆ A := by simp [insert_subset_iff, hiA, hjA]
      have := card_le_card this
      rw [card_pair hij] at this; omega
    rw [this]
    interval_cases r <;> simp
  · have hfilter : (s.powersetCard r).filter (fun A => i ∈ A ∧ j ∈ A) =
        (s.powersetCard r).filter ({i, j} ⊆ ·) := by
      ext A; simp [insert_subset_iff]
    rw [hfilter, card_filter_powersetCard_subset {i, j} s r
      (by simp [insert_subset_iff, hi, hj]) (by rw [card_pair hij]; exact hr), card_pair hij]
    exact choose_pred_pred_div hr hrn

end Inclusion

/-! ### Moments of a sample total -/

section Moments

variable [DecidableEq α] {s : Finset α} {r : ℕ}

/-- The [indicator of `i ∈ A`](goal), as a real number. -/
noncomputable def ind (A : Finset α) (i : α) : ℝ := if i ∈ A then 1 else 0

theorem sum_mem_eq_sum_ind {A : Finset α} (hA : A ⊆ s) (f : α → ℝ) :
    ∑ i ∈ A, f i = ∑ i ∈ s, ind A i * f i := by
  unfold ind
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hA]

theorem ind_mul_ind (A : Finset α) (i j : α) :
    ind A i * ind A j = if i ∈ A ∧ j ∈ A then 1 else 0 := by
  unfold ind; split_ifs <;> simp_all

/-- The [expected sample total is `r/n` times the population total](goal). -/
theorem subsetAvg_sum_mem (hrn : r ≤ s.card) (f : α → ℝ) :
    subsetAvg s r (fun A => ∑ i ∈ A, f i) = r / s.card * ∑ i ∈ s, f i := by
  rw [subsetAvg_congr s r (G := fun A => ∑ i ∈ s, ind A i * f i)
    (fun A hA => sum_mem_eq_sum_ind (mem_powersetCard.mp hA).1 f), subsetAvg_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [subsetAvg_mul_const]
  exact congrArg (· * f i) (subsetAvg_ind_mem hrn hi)

theorem sum_sum_ite_eq_sq (f : α → ℝ) (a b : ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (if i = j then a else b) * (f i * f j) =
      (a - b) * ∑ i ∈ s, f i ^ 2 + b * (∑ i ∈ s, f i) ^ 2 := by
  have h : ∀ i j, (if i = j then a else b) * (f i * f j) =
      b * (f i * f j) + (if i = j then (a - b) * (f i * f j) else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [h, sum_add_distrib, sum_ite_eq, ← mul_sum, sq, sum_mul_sum]
  rw [show ∑ x ∈ s, (if x ∈ s then (a - b) * (f x * f x) else 0) =
      ∑ x ∈ s, (a - b) * (f x * f x) from sum_congr rfl fun x hx => by simp [hx], ← mul_sum]
  simp only [mul_sum]
  ring

/-- The [expected squared sample total](goal): `r/n · Σ f² + r(r-1)/(n(n-1)) ((Σ f)² - Σ f²)`. -/
theorem subsetAvg_sq_sum_mem (hrn : r ≤ s.card) (f : α → ℝ) :
    subsetAvg s r (fun A => (∑ i ∈ A, f i) ^ 2) =
      r / s.card * ∑ i ∈ s, f i ^ 2 +
        (r * (r - 1)) / (s.card * (s.card - 1)) * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  rw [subsetAvg_congr s r
    (G := fun A => ∑ i ∈ s, ∑ j ∈ s, (ind A i * ind A j) * (f i * f j)) (fun A hA => by
      rw [sum_mem_eq_sum_ind (mem_powersetCard.mp hA).1 f, sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)]
  rw [subsetAvg_sum]
  have h : ∀ i ∈ s, subsetAvg s r (fun A => ∑ j ∈ s, (ind A i * ind A j) * (f i * f j)) =
      ∑ j ∈ s, (if i = j then (r : ℝ) / s.card
        else (r * (r - 1)) / (s.card * (s.card - 1))) * (f i * f j) := by
    intro i hi
    rw [subsetAvg_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [subsetAvg_mul_const]
    congr 1
    simp_rw [ind_mul_ind]
    split_ifs with hij
    · subst hij; simp only [and_self]; exact subsetAvg_ind_mem hrn hi
    · exact subsetAvg_ind_mem_pair hrn hi hj hij
  rw [sum_congr rfl h, sum_sum_ite_eq_sq]
  ring

omit [DecidableEq α] in
theorem sum_lin (a b : ℝ) (f g : α → ℝ) :
    ∑ i ∈ s, (a * f i + b * g i) = a * ∑ i ∈ s, f i + b * ∑ i ∈ s, g i := by
  rw [sum_add_distrib, mul_sum, mul_sum]

omit [DecidableEq α] in
theorem sum_lin_sq (a b : ℝ) (f g : α → ℝ) :
    ∑ i ∈ s, (a * f i + b * g i) ^ 2 =
      a ^ 2 * ∑ i ∈ s, f i ^ 2 + 2 * a * b * ∑ i ∈ s, f i * g i + b ^ 2 * ∑ i ∈ s, g i ^ 2 := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq α] in
/-- The population variance in [raw-moment form](goal):
`popVar s f = (n Σ f² - (Σ f)²) / (n(n-1))`. -/
theorem popVar_eq_raw (hn : 2 ≤ s.card) (f : α → ℝ) :
    popVar s f = (s.card * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) /
      (s.card * (s.card - 1)) := by
  unfold popVar popMean
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have h0 : (s.card : ℝ) ≠ 0 := by positivity
  have h1 : (s.card : ℝ) - 1 ≠ 0 := by linarith
  have hsq : ∑ i ∈ s, (f i - (∑ j ∈ s, f j) / s.card) ^ 2 =
      ∑ i ∈ s, f i ^ 2 - (∑ j ∈ s, f j) ^ 2 / s.card := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      nsmul_eq_mul]
    field_simp
    ring
  rw [hsq]
  field_simp

omit [DecidableEq α] in
theorem popVar_nonneg (f : α → ℝ) (hn : 1 ≤ s.card) : 0 ≤ popVar s f := by
  unfold popVar
  have : (1 : ℝ) ≤ s.card := by exact_mod_cast hn
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by linarith)

omit [DecidableEq α] in
/-- [The population variance of a constant is zero](goal). -/
theorem popVar_const (c : ℝ) : popVar s (fun _ => c) = 0 := by
  unfold popVar popMean
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [card_eq_zero.mp h]; simp
  · have h' : (s.card : ℝ) ≠ 0 := by positivity
    simp [sum_const, nsmul_eq_mul, h']

omit [DecidableEq α] in
theorem popMean_sub (f g : α → ℝ) :
    popMean s (fun i => f i - g i) = popMean s f - popMean s g := by
  unfold popMean; rw [sum_sub_distrib, sub_div]

omit [DecidableEq α] in
/-- [`popVar (f - g) ≤ 2 popVar f + 2 popVar g`](goal), for a population of
[at least one element](hyp:hn). -/
theorem popVar_sub_le (hn : 1 ≤ s.card) (f g : α → ℝ) :
    popVar s (fun i => f i - g i) ≤ 2 * popVar s f + 2 * popVar s g := by
  unfold popVar
  rw [popMean_sub]
  have hd : (0 : ℝ) ≤ (s.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ s.card := by exact_mod_cast hn
    linarith
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (f i - popMean s f + (g i - popMean s g))]

/-- **Variance of a sample total.** Under simple random sampling of `r` of the `n ≥ 2`
elements of `s`, [`Var(Σ_{i∈A} f i) = r(n-r)/n · popVar s f`](goal). -/
theorem subsetVar_sum_mem (hn : 2 ≤ s.card) (hrn : r ≤ s.card) (f : α → ℝ) :
    subsetVar s r (fun A => ∑ i ∈ A, f i) = r * (s.card - r) / s.card * popVar s f := by
  rw [subsetVar_eq hrn, subsetAvg_sq_sum_mem hrn, subsetAvg_sum_mem hrn, popVar_eq_raw hn]
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have h0 : (s.card : ℝ) ≠ 0 := by positivity
  have h1 : (s.card : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The complement of a simple random sample is one.** [Averaging `F (s \ A)` over the
`r`-subsets `A` of `s`](goal) is [averaging `F` over the `(n-r)`-subsets](goal). -/
theorem subsetAvg_compl (hrn : r ≤ s.card) (F : Finset α → ℝ) :
    subsetAvg s r (fun A => F (s \ A)) = subsetAvg s (s.card - r) F := by
  unfold subsetAvg
  rw [Nat.choose_symm hrn]
  congr 1
  refine sum_nbij' (fun A => s \ A) (fun B => s \ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hA := mem_powersetCard.mp hA
    simp only [mem_powersetCard]
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hA.1, hA.2]⟩
  · intro B hB
    have hB := mem_powersetCard.mp hB
    simp only [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hB.1, hB.2]; omega
  · intro A hA
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hA).1
  · intro B hB
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1
  · intro A _; rfl

/-- **The sample variance is unbiased.** Under simple random sampling of `2 ≤ r ≤ n` elements
of `s`, [the expected sample variance is the population variance](goal). -/
theorem subsetAvg_popVar (hr : 2 ≤ r) (hrn : r ≤ s.card) (f : α → ℝ) :
    subsetAvg s r (fun A => popVar A f) = popVar s f := by
  have hn : 2 ≤ s.card := hr.trans hrn
  rw [subsetAvg_congr s r (G := fun A =>
      ((r : ℝ) * ∑ i ∈ A, f i ^ 2 - (∑ i ∈ A, f i) ^ 2) / (r * (r - 1))) (fun A hA => by
      have hA := mem_powersetCard.mp hA
      rw [popVar_eq_raw (hA.2 ▸ hr), hA.2])]
  rw [subsetAvg_div_const, subsetAvg_sub, subsetAvg_const_mul, subsetAvg_sum_mem hrn,
    subsetAvg_sq_sum_mem hrn, popVar_eq_raw hn]
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : (s.card : ℝ) ≠ 0 := by positivity
  have h1 : (s.card : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (r : ℝ) ≠ 0 := by positivity
  have h3 : (r : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end Moments

/-! ### Neyman's difference in means -/

section Neyman

variable [DecidableEq α] {s : Finset α} {r : ℕ}

/-- The [difference in means with treated set `A ⊆ s` of size `r`](goal): the treated mean of
`y1` minus the mean of `y0` over the controls `s \ A`. -/
noncomputable def dimOn (s : Finset α) (r : ℕ) (y1 y0 : α → ℝ) (A : Finset α) : ℝ :=
  (∑ i ∈ A, y1 i) / r - (∑ i ∈ s \ A, y0 i) / ((s.card : ℝ) - r)

theorem dimOn_eq (y1 y0 : α → ℝ) {A : Finset α} (hA : A ⊆ s) :
    dimOn s r y1 y0 A = ∑ i ∈ A, ((r : ℝ)⁻¹ * y1 i + ((s.card : ℝ) - r)⁻¹ * y0 i) -
      ((s.card : ℝ) - r)⁻¹ * ∑ i ∈ s, y0 i := by
  unfold dimOn
  have := sum_sdiff hA (f := y0)
  rw [sum_lin, ← this, div_eq_inv_mul, div_eq_inv_mul]
  ring

/-- **Neyman: the difference in means is unbiased.** Under complete randomization of
`0 < r < n` treated units of `s`, [the expected difference in means is the average effect
over `s`](goal). -/
theorem subsetAvg_dimOn (hr : 0 < r) (hrn : r < s.card) (y1 y0 : α → ℝ) :
    subsetAvg s r (dimOn s r y1 y0) = (∑ i ∈ s, y1 i - ∑ i ∈ s, y0 i) / s.card := by
  rw [subsetAvg_congr s r (G := fun A =>
      ∑ i ∈ A, ((r : ℝ)⁻¹ * y1 i + ((s.card : ℝ) - r)⁻¹ * y0 i) -
        ((s.card : ℝ) - r)⁻¹ * ∑ i ∈ s, y0 i)
      (fun A hA => dimOn_eq y1 y0 (mem_powersetCard.mp hA).1),
    subsetAvg_sub, subsetAvg_sum_mem hrn.le, subsetAvg_const hrn.le, sum_lin]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrn' : (r : ℝ) < s.card := by exact_mod_cast hrn
  have h1 : (s.card : ℝ) - r ≠ 0 := by linarith
  have h0 : (s.card : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- **Neyman's variance of the difference in means** [neyman1923]. Under complete randomization
of `0 < r < n` treated units of `s` (`n ≥ 2`), [`Var = S₁/r + S₀/(n-r) - S_τ/n`](goal), with the
population variances over `s`. -/
theorem subsetVar_dimOn (hr : 0 < r) (hrn : r < s.card) (y1 y0 : α → ℝ) :
    subsetVar s r (dimOn s r y1 y0) =
      popVar s y1 / r + popVar s y0 / ((s.card : ℝ) - r) -
        popVar s (fun i => y1 i - y0 i) / s.card := by
  have hn : 2 ≤ s.card := by omega
  rw [subsetVar_congr (G := fun A =>
      ∑ i ∈ A, ((r : ℝ)⁻¹ * y1 i + ((s.card : ℝ) - r)⁻¹ * y0 i) +
        -(((s.card : ℝ) - r)⁻¹ * ∑ i ∈ s, y0 i))
      (fun A hA => by rw [dimOn_eq y1 y0 (mem_powersetCard.mp hA).1]; ring),
    subsetVar_add_const hrn.le, subsetVar_sum_mem hn hrn.le,
    popVar_eq_raw hn, popVar_eq_raw hn, popVar_eq_raw hn, popVar_eq_raw hn]
  have e1 := sum_lin (s := s) (r : ℝ)⁻¹ ((s.card : ℝ) - r)⁻¹ y1 y0
  have e2 := sum_lin_sq (s := s) (r : ℝ)⁻¹ ((s.card : ℝ) - r)⁻¹ y1 y0
  have e3 := sum_lin (s := s) 1 (-1) y1 y0
  have e4 := sum_lin_sq (s := s) 1 (-1) y1 y0
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e3 e4
  rw [e1, e2, e3, e4]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrn' : (r : ℝ) < s.card := by exact_mod_cast hrn
  have h1 : (s.card : ℝ) - r ≠ 0 := by linarith
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have h0 : (s.card : ℝ) ≠ 0 := by positivity
  have h2 : (s.card : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

end Neyman

/-! ### Independent samples -/

/-- **Variances add over independent samples.** For simple random samples `A` of `s` and `B`
of `t` drawn independently, [the variance of `f A + g B` is the sum of the two
variances](goal). -/
theorem subsetAvg_subsetAvg_var_add {β : Type*} {s : Finset α} {r : ℕ} {t : Finset β} {q : ℕ}
    (hr : r ≤ s.card) (hq : q ≤ t.card) (f : Finset α → ℝ) (g : Finset β → ℝ) :
    subsetAvg s r (fun A => subsetAvg t q (fun B =>
      (f A + g B - (subsetAvg s r f + subsetAvg t q g)) ^ 2)) =
      subsetVar s r f + subsetVar t q g := by
  set μ := subsetAvg s r f
  set ν := subsetAvg t q g
  have hin : ∀ A, subsetAvg t q (fun B => (f A + g B - (μ + ν)) ^ 2) =
      (f A - μ) ^ 2 + subsetVar t q g := by
    intro A
    have h : ∀ B, (f A + g B - (μ + ν)) ^ 2 =
        ((f A - μ) ^ 2 + (2 * (f A - μ)) * (g B - ν)) + (g B - ν) ^ 2 := fun B => by ring
    simp_rw [h]
    rw [subsetAvg_add, subsetAvg_add, subsetAvg_const hq, subsetAvg_const_mul, subsetAvg_sub,
      subsetAvg_const hq]
    unfold subsetVar
    ring
  simp_rw [hin]
  rw [subsetAvg_add, subsetAvg_const hr]
  rfl

end ExperimentLib.Statistics.DesignBased
