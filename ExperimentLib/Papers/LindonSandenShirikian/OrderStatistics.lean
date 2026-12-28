/-
The order-statistic description of the empirical quantiles after eq. (7) (Lindon, Sanden &
Shirikian, arXiv:2205.14762v2, §3.2.2), with TauCeti's `orderStatistic` (positions counted
from `0`).

* `qUpper_ecdf_eq`: `Q_n(p)` is the `(⌊np⌋ + 1)`-th order statistic for `p ∈ [0, 1)`.
* `qLower_ecdf_eq`: `Q_n^→(p)` is the `⌈np⌉`-th order statistic for `p ∈ (0, 1]`.

Ties are allowed. Outside these ranges of `p` the index is not that of an order statistic.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Quantile
public import ExperimentLib.Papers.LindonSandenShirikian.Witness
public import TauCeti.Data.Fin.Tuple.OrderStatistic

@[expose] public section

open Set

namespace ExperimentLib
namespace LindonSandenShirikian

/-- `sup {x : x < a} = a` in the extended reals. -/
lemma sSup_coe_Iio (a : ℝ) : sSup ((↑) '' {x : ℝ | x < a}) = (a : EReal) := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (le_of_lt hx)
  · by_contra hcon
    push Not at hcon
    obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have hmem : (y : EReal) ∈ ((↑) '' {x : ℝ | x < a} : Set EReal) :=
      ⟨y, EReal.coe_lt_coe_iff.1 hy2, rfl⟩
    exact absurd (lt_of_lt_of_le hy1 (le_sSup hmem)) (lt_irrefl _)

/-- `F_n(t)` counts the entries of the sample `(xs 0, …, xs (n−1))` that are at most `t`. -/
lemma ecdf_eq_card_fin (xs : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    ecdf xs n t = ((Finset.univ.filter fun i : Fin n => xs i ≤ t).card : ℝ) / n := by
  unfold ecdf
  congr 2
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if xs i ≤ t then 1 else 0) n]

/-- **§3.2.2.** For `p ≥ 0` with `⌊np⌋ < n` (as for `p ∈ [0, 1)`),
`Q_n(p) = sup {x : F_n(x) ≤ p}` is the `(⌊np⌋ + 1)`-th order statistic of the sample. -/
theorem qUpper_ecdf_eq (xs : ℕ → ℝ) {n : ℕ} {p : ℝ} (h0 : 0 ≤ p)
    (hk : ⌊n * p⌋₊ < n) :
    qUpper (ecdf xs n) p =
      (TauCeti.orderStatistic (⟨⌊n * p⌋₊, hk⟩ : Fin n) (fun i : Fin n => xs i) : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hk
  rw [← sSup_coe_Iio]
  unfold qUpper
  congr 2
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ← not_le, TauCeti.orderStatistic_le_iff, ecdf_eq_card_fin,
    div_le_iff₀ hn, mul_comm p, ← Nat.le_floor_iff (by positivity), not_lt]

/-- The index `⌊np⌋` is below `n` for `p < 1`, as `qUpper_ecdf_eq` needs. -/
lemma floor_mul_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) : ⌊n * p⌋₊ < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_lt (by positivity)]
  nlinarith

/-- **§3.2.2.** For `p > 0` with `⌈np⌉ ≤ n` (as for `p ∈ (0, 1]`),
`Q_n^→(p) = sup {x : F_n(x) < p}` is the `⌈np⌉`-th order statistic of the sample. -/
theorem qLower_ecdf_eq (xs : ℕ → ℝ) {n : ℕ} {p : ℝ} (h0 : 0 < p) (hk : ⌈n * p⌉₊ - 1 < n) :
    qLower (ecdf xs n) p =
      (TauCeti.orderStatistic (⟨⌈n * p⌉₊ - 1, hk⟩ : Fin n) (fun i : Fin n => xs i) : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hk
  have hc : 0 < ⌈n * p⌉₊ := Nat.ceil_pos.2 (by positivity)
  rw [← sSup_coe_Iio]
  unfold qLower
  rw [ite_eq_left h0]
  congr 2
  ext x
  have key : x < TauCeti.orderStatistic (⟨⌈n * p⌉₊ - 1, hk⟩ : Fin n) (fun i : Fin n => xs i) ↔
      ¬ ⌈n * p⌉₊ - 1 < (Finset.univ.filter fun i : Fin n => xs i ≤ x).card := by
    rw [← not_le, TauCeti.orderStatistic_le_iff]
  rw [mem_ofPred_eq, mem_ofPred_eq, key, ecdf_eq_card_fin, div_lt_iff₀ hn, mul_comm p,
    ← Nat.lt_ceil]
  omega

/-- The index `⌈np⌉ − 1` is below `n` for `p ≤ 1`, as `qLower_ecdf_eq` needs. -/
lemma ceil_mul_sub_one_lt {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (h1 : p ≤ 1) : ⌈n * p⌉₊ - 1 < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ⌈n * p⌉₊ ≤ n := Nat.ceil_le.2 (by nlinarith)
  omega

/-- **§3.2.2, both identities.** For a sample of size `n ≥ 1`: `Q_n(p) = x_(⌊np⌋+1)` for
`p ∈ [0, 1)` and `Q_n^→(p) = x_(⌈np⌉)` for `p ∈ (0, 1]` (the Lean positions start at `0`). -/
theorem empirical_quantiles_eq_orderStatistic (xs : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ p, ∀ h0 : 0 ≤ p, ∀ h1 : p < 1, qUpper (ecdf xs n) p =
      (TauCeti.orderStatistic (⟨⌊n * p⌋₊, floor_mul_lt hn h0 h1⟩ : Fin n)
        (fun i : Fin n => xs i) : ℝ)) ∧
    ∀ p, 0 < p → ∀ h1 : p ≤ 1, qLower (ecdf xs n) p =
      (TauCeti.orderStatistic (⟨⌈n * p⌉₊ - 1, ceil_mul_sub_one_lt hn h1⟩ : Fin n)
        (fun i : Fin n => xs i) : ℝ) :=
  ⟨fun _ h0 _ => qUpper_ecdf_eq xs h0 _, fun _ h0 _ => qLower_ecdf_eq xs h0 _⟩

end LindonSandenShirikian
end ExperimentLib
