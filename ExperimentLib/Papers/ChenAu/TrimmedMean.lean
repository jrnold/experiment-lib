module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Chen and Au (2022): order statistics and the trimmed mean

The trimmed mean (5.1) of [chen2022]: the average of the order statistics of ranks
`m < i ≤ n - m` (1-based), and the facts about it that Section 5 and the Appendix use. The order
statistics are TauCeti's `TauCeti.orderStatistic`, with 0-based ranks.

PaperLib had this estimator as `ProbabilityTheory.trimmedMean` until its v4.37.0 release, which
dropped that module; its current `PaperLib/Statistics/Robust/TrimmedMean/` treats a different,
sample-splitting estimator. The proofs here are our own.

## Main definitions

- `trimmedMean m v`: the mean (5.1) of the order statistics of `v` after the `m` smallest and the
  `m` largest are dropped.

## Main results

- `orderStatistic_eq_of_monotone`: order statistics along any sorting permutation.
- `orderStatistic_neg`, `abs_orderStatistic_sub_le`: negation, and a Lipschitz bound.
- `trimmedMean_neg`, `trimmedMean_const_mul`, `trimmedMean_zero`: algebra of the trimmed mean.
- `trimmedMean_eq_sum_symm`: the trimmed mean as a sum over untrimmed indices.
- `abs_trimmedMean_sub_le`: the trimmed mean moves by at most the `ℓ¹` distance of the samples.
- `trimmedMean_three_eq_zero_iff`: the median of three numbers is 0, by counting signs.

## References

- [chen2022] A. Chen and T. C. Au, Ann. Appl. Stat. 16(1) (2022).
-/

@[expose] public section

open Finset
open TauCeti (orderStatistic)

namespace ExperimentLib
namespace ChenAu

variable {n : ℕ}

/-! ### Order statistics -/

/-- Along any sorting permutation `σ`, the order statistics are the sorted values. -/
theorem orderStatistic_eq_of_monotone {v : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (v ∘ σ)) (k : Fin n) : orderStatistic k v = v (σ k) := by
  have hsort : v ∘ σ = v ∘ Tuple.sort v := Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ
  simpa only [TauCeti.orderStatistic_def, Function.comp_apply] using (congrFun hsort k).symm

/-- Order statistics are monotone in the sample. -/
theorem orderStatistic_mono' (k : Fin n) {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i) :
    orderStatistic k u ≤ orderStatistic k v := by
  rw [TauCeti.orderStatistic_le_iff]
  have hv : (k : ℕ) < #{i | v i ≤ orderStatistic k v} :=
    (TauCeti.orderStatistic_le_iff k v (orderStatistic k v)).mp le_rfl
  exact lt_of_lt_of_le hv <| Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

/-- Each order statistic is `1`-Lipschitz for the `ℓ¹` distance. -/
theorem abs_orderStatistic_sub_le (k : Fin n) (u v : Fin n → ℝ) :
    |orderStatistic k u - orderStatistic k v| ≤ ∑ i, |u i - v i| := by
  set δ := ∑ i, |u i - v i|
  have hδ : ∀ i, |u i - v i| ≤ δ := fun i ↦
    Finset.single_le_sum (f := fun i ↦ |u i - v i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  have hshift : ∀ w : Fin n → ℝ, orderStatistic k (fun i ↦ w i + δ) = orderStatistic k w + δ :=
    fun w ↦ TauCeti.orderStatistic_comp_of_monotone (fun t ↦ t + δ)
      (fun _ _ h ↦ by simpa using h) k w
  have h1 : orderStatistic k u ≤ orderStatistic k v + δ := by
    rw [← hshift]
    exact orderStatistic_mono' k fun i ↦ by linarith [(abs_le.mp (hδ i)).2]
  have h2 : orderStatistic k v ≤ orderStatistic k u + δ := by
    rw [← hshift]
    exact orderStatistic_mono' k fun i ↦ by linarith [(abs_le.mp (hδ i)).1]
  rw [abs_le]
  constructor <;> linarith

/-- Negating the sample negates and reverses the order statistics. -/
theorem orderStatistic_neg (k : Fin n) (v : Fin n → ℝ) :
    orderStatistic k (-v) = -orderStatistic k.rev v := by
  have hmono : Monotone ((-v) ∘ (Fin.revPerm.trans (Tuple.sort v))) := by
    intro i j hij
    have := Tuple.monotone_sort v (Fin.rev_le_rev.mpr hij)
    simpa using this
  rw [orderStatistic_eq_of_monotone hmono]
  simp [TauCeti.orderStatistic_def]

/-! ### The trimmed mean -/

/-- **Equation (5.1).** The trimmed mean: the average of the order statistics of ranks
`m ≤ k < n - m` (0-based), so the `m` smallest and `m` largest values are dropped. It is `0` when
nothing is left (`n ≤ 2m`), a case the paper excludes. -/
noncomputable def trimmedMean (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 2 * m)⁻¹ * ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, orderStatistic k v

/-- The trimmed mean of `-v` is minus that of `v`. -/
theorem trimmedMean_neg (m : ℕ) (v : Fin n → ℝ) : trimmedMean m (-v) = -trimmedMean m v := by
  simp only [trimmedMean, orderStatistic_neg, Finset.sum_neg_distrib, mul_neg, neg_inj]
  congr 1
  refine Finset.sum_equiv Fin.revPerm (fun k ↦ ?_) fun k _ ↦ by simp
  have := k.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- The trimmed mean is homogeneous, for factors of either sign. -/
theorem trimmedMean_const_mul (m : ℕ) (c : ℝ) (v : Fin n → ℝ) :
    trimmedMean m (fun i ↦ c * v i) = c * trimmedMean m v := by
  have key : ∀ {a : ℝ}, 0 ≤ a → ∀ w : Fin n → ℝ,
      trimmedMean m (fun i ↦ a * w i) = a * trimmedMean m w := by
    intro a ha w
    have hos : ∀ k, orderStatistic k (fun i ↦ a * w i) = a * orderStatistic k w := fun k ↦
      TauCeti.orderStatistic_comp_of_monotone (fun t ↦ a * t)
        (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha) k w
    simp only [trimmedMean, hos, ← Finset.mul_sum]
    ring
  rcases le_total 0 c with hc | hc
  · exact key hc v
  · have h1 : (fun i ↦ c * v i) = -fun i ↦ (-c) * v i := by
      funext i
      simp
    rw [h1, trimmedMean_neg, key (neg_nonneg.mpr hc)]
    ring

/-- The trimmed mean along a sorting permutation `σ`, summed over ranks. -/
theorem trimmedMean_eq_sum {m : ℕ} {v : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (v ∘ σ)) :
    trimmedMean m v =
      ((n : ℝ) - 2 * m)⁻¹ * ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, v (σ k) := by
  simp only [trimmedMean, orderStatistic_eq_of_monotone hσ]

/-- The trimmed mean along a sorting permutation `σ`, summed over the untrimmed indices: those
whose rank `σ⁻¹ i` lies in `m ≤ k < n - m`. -/
theorem trimmedMean_eq_sum_symm {m : ℕ} {v : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (v ∘ σ)) :
    trimmedMean m v = ((n : ℝ) - 2 * m)⁻¹ *
      ∑ i : Fin n with m ≤ (σ.symm i).val ∧ (σ.symm i).val < n - m, v i := by
  rw [trimmedMean_eq_sum hσ]
  congr 1
  exact Finset.sum_equiv σ (fun k ↦ by simp) fun k _ ↦ rfl

/-- With `m = 0` the trimmed mean is the mean. -/
theorem trimmedMean_zero (v : Fin n → ℝ) : trimmedMean 0 v = (n : ℝ)⁻¹ * ∑ i, v i := by
  rw [trimmedMean_eq_sum_symm (Tuple.monotone_sort v)]
  simp

/-- The trimmed mean moves by at most the `ℓ¹` distance between the samples. -/
theorem abs_trimmedMean_sub_le {m : ℕ} (hm : 2 * m < n) (u v : Fin n → ℝ) :
    |trimmedMean m u - trimmedMean m v| ≤ ∑ i, |u i - v i| := by
  have hcast : ((n - m - m : ℕ) : ℝ) = (n : ℝ) - 2 * m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * m := by
    rw [← hcast]
    exact_mod_cast (by omega : 0 < n - m - m)
  have hcard : #{k : Fin n | m ≤ k.val ∧ k.val < n - m} ≤ n - m - m := by
    rw [← Nat.card_Ico m (n - m)]
    refine Finset.card_le_card_of_injOn Fin.val (fun k hk ↦ ?_) Fin.val_injective.injOn
    simpa using hk
  have hcard' : (#{k : Fin n | m ≤ k.val ∧ k.val < n - m} : ℝ) ≤ (n : ℝ) - 2 * m := by
    rw [← hcast]
    exact_mod_cast hcard
  have hδ : 0 ≤ ∑ i, |u i - v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [trimmedMean, trimmedMean, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  calc |∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, (orderStatistic k u - orderStatistic k v)|
      ≤ ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, |orderStatistic k u - orderStatistic k v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ #{k : Fin n | m ≤ k.val ∧ k.val < n - m} • ∑ i, |u i - v i| :=
        Finset.sum_le_card_nsmul _ _ _ fun k _ ↦ abs_orderStatistic_sub_le k u v
    _ ≤ ((n : ℝ) - 2 * m) * ∑ i, |u i - v i| := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard' hδ

/-! ### Three observations, one trimmed from each end -/

theorem filter_mid_three :
    (univ.filter fun k : Fin 3 ↦ 1 ≤ k.val ∧ k.val < 3 - 1) = {1} := by decide

/-- For `n = 3` and `m = 1` the trimmed mean is the median. -/
theorem trimmedMean_three (v : Fin 3 → ℝ) : trimmedMean 1 v = orderStatistic 1 v := by
  rw [trimmedMean, filter_mid_three, Finset.sum_singleton]
  norm_num

/-- The median of three numbers is 0 exactly when at least two of them are `≤ 0` and at most one
is `< 0`. -/
theorem trimmedMean_three_eq_zero_iff (v : Fin 3 → ℝ) :
    trimmedMean 1 v = 0 ↔
      1 < (if v 0 ≤ 0 then 1 else 0) + (if v 1 ≤ 0 then 1 else 0) + (if v 2 ≤ 0 then 1 else 0) ∧
      ¬ 1 < (if v 0 < 0 then 1 else 0) + (if v 1 < 0 then 1 else 0) +
        (if v 2 < 0 then 1 else 0) := by
  rw [trimmedMean_three, le_antisymm_iff, ← not_lt (a := orderStatistic 1 v),
    TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_lt_iff, Finset.card_filter,
    Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

end ChenAu
end ExperimentLib
