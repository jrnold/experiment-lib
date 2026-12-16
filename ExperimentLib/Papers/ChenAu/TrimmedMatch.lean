module

public import ExperimentLib.Papers.ChenAu.RankTests
public import PaperLib.Statistics.Robust.TrimmedMean
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Chen and Au (2022): the Trimmed Match estimator

Section 5 and the Appendix of [chen2022]. The Trimmed Match estimator solves the trimmed-mean
estimating equation (5.2), `ε̄_{nλ}(θ) = 0`, where `ε̄_{nλ}(θ)` is the mean of the residuals
`ε_i(θ) = y_i - θ x_i` after the `m` smallest and `m` largest are dropped (5.1); among several
roots it takes one minimizing the symmetric deviation `D_{nλ}` of (5.3).

The trimmed mean is PaperLib's `ProbabilityTheory.trimmedMean`, which is (5.1) exactly: it
averages the order statistics of ranks `m ≤ k < n - m` (0-based). Its `ℓ¹` Lipschitz bound and
homogeneity give Theorem 1, whose proof the paper omits: `θ ↦ ε̄_{nλ}(θ)` is continuous, and
`|ε̄_{nλ}(θ) + θ T| ≤ C` with `T` the trimmed mean of the `x_i`, so `ε̄_{nλ}` changes sign and
has a root when `T ≠ 0`. The same bound puts the roots in a compact set, so the estimate (5.4)
exists (Appendix A.3).

Two printed claims fail. Algorithm 1 never examines the values of `θ` below the first crossing
point `θ_{ij}`, and the example `algorithm1_misses_root` has its only root there. And (5.5)
needs `Σ_{i ∈ I} x_i ≠ 0`: in `eq_5_4_not_unique` a whole interval of roots attains `D = 0`.

## Main definitions

- `symDev`: the symmetric deviation `D_{nλ}` of (5.3).

## Main results

- `eq_5_2_integral`, `eq_5_2_symm`: `ε̄_{nλ}(θ*)` is symmetric about 0 and has mean 0.
- `zero_trim_root_iff`: with `m = 0`, the root is `Σ y / Σ x`.
- `eq_5_5`, `eq_5_4_not_unique`: Equation (5.5), and a continuum of minimizers.
- `lemma_2`: Lemma 2.
- `algorithm1_misses_root`: a root below every crossing point.
- `thm_1_continuous`, `thm_1_exists_root`: Theorem 1.
- `existence_trim_estimate`: the estimate (5.4) exists.

## References

- [chen2022] A. Chen and T. C. Au, Ann. Appl. Stat. 16(1) (2022).
- [tukey1963] J. W. Tukey and D. H. McLaughlin, Less vulnerable confidence and significance
  procedures for location based on a single sample, Sankhyā A 25 (1963).
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory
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

/-- Order statistics are monotone in the sample (reproved: PaperLib's version is private). -/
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

private lemma sum_abs_resid_sub (x y : Fin n → ℝ) (θ θ' : ℝ) :
    ∑ i, |resid x y θ i - resid x y θ' i| = (∑ i, |x i|) * |θ - θ'| := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show resid x y θ i - resid x y θ' i = (θ' - θ) * x i by simp [resid]; ring, abs_mul,
    abs_sub_comm]
  ring

/-- Each order statistic of the residuals is continuous in `θ`. -/
theorem continuous_orderStatistic_resid (k : Fin n) (x y : Fin n → ℝ) :
    Continuous fun θ ↦ orderStatistic k (resid x y θ) := by
  have hK : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := ⟨∑ i, |x i|, hK⟩) fun θ θ' ↦ ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ (∑ i, |x i|) * |θ - θ'|
  rw [← sum_abs_resid_sub]
  exact abs_orderStatistic_sub_le k _ _

/-! ### Equation (5.2) -/

/-- **Equation (5.2), symmetry.** Under Assumptions 0 and 1 (`ε(θ*) = d A`), the trimmed mean
`ε̄_{nλ}(θ*)` is symmetric about 0. -/
theorem eq_5_2_symm (m : ℕ) (d : Fin n → ℝ) :
    (assign n).map (fun A ↦ -trimmedMean m (effResid d A)) =
      (assign n).map (fun A ↦ trimmedMean m (effResid d A)) :=
  map_neg_eq_of_flip fun A ↦ by rw [effResid_flipOn_univ, trimmedMean_neg]

/-- **Equation (5.2).** Under Assumptions 0 and 1, `ε̄_{nλ}(θ*)` has expected value 0. -/
theorem eq_5_2_integral (m : ℕ) (d : Fin n → ℝ) :
    ∫ A, trimmedMean m (effResid d A) ∂(assign n) = 0 := by
  set f : (Fin n → Fin 2) → ℝ := fun A ↦ trimmedMean m (effResid d A)
  have hmap : ∫ A, f (flipOn univ A) ∂(assign n) = ∫ A, f A ∂(assign n) := by
    rw [← integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, map_flipOn_assign]
  have hneg : ∀ A, f (flipOn univ A) = -f A := fun A ↦ by
    simp only [f, effResid_flipOn_univ, trimmedMean_neg]
  simp only [hneg, integral_neg] at hmap
  linarith

/-! ### No trimming -/

/-- **Section 5.1, zero trim rate.** With `m = 0` the trimmed mean is the mean, and (5.2) has the
single root `Σ y / Σ x`, the empirical estimator (3.3). -/
theorem zero_trim_root_iff [NeZero n] {x y : Fin n → ℝ} (hx : ∑ i, x i ≠ 0) (θ : ℝ) :
    trimmedMean 0 (resid x y θ) = 0 ↔ θ = (∑ i, y i) / ∑ i, x i := by
  rw [trimmedMean_zero_trim, sampleMean, Fintype.card_fin, div_eq_zero_iff]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [hn, or_false, resid, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eq_div_iff hx, sub_eq_zero, eq_comm]

/-! ### Equations (5.3) to (5.5) -/

/-- The symmetric deviation (5.3):
`D_{nλ}(v) = (n - 2m)⁻¹ Σ_{m ≤ k < n - m} |v_{(k)} + v_{(n-1-k)}|` (ranks 0-based). -/
noncomputable def symDev (m : ℕ) (v : Fin n → ℝ) : ℝ :=
  ((n : ℝ) - 2 * m)⁻¹ *
    ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, |orderStatistic k v + orderStatistic k.rev v|

theorem symDev_nonneg {m : ℕ} (hm : 2 * m ≤ n) (v : Fin n → ℝ) : 0 ≤ symDev m v := by
  have : (0 : ℝ) ≤ (n : ℝ) - 2 * m := by
    have : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
    push_cast at this
    linarith
  exact mul_nonneg (inv_nonneg.mpr this) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem continuous_symDev_resid (m : ℕ) (x y : Fin n → ℝ) :
    Continuous fun θ ↦ symDev m (resid x y θ) :=
  continuous_const.mul <| continuous_finsetSum _ fun k _ ↦
    ((continuous_orderStatistic_resid k x y).add (continuous_orderStatistic_resid k.rev x y)).abs

/-- **Equation (5.5).** At a root `θ` of (5.2), with `I` the untrimmed indices (those whose rank
under a sorting permutation lies in `m ≤ k < n - m`), `θ = Σ_I y / Σ_I x`, provided
`Σ_I x ≠ 0`; the paper omits that proviso. -/
theorem eq_5_5 {m : ℕ} (hm : 2 * m < n) {x y : Fin n → ℝ} {θ : ℝ}
    (hroot : trimmedMean m (resid x y θ) = 0)
    (hI : ∑ i : Fin n with m ≤ ((Tuple.sort (resid x y θ)).symm i : ℕ) ∧
        ((Tuple.sort (resid x y θ)).symm i : ℕ) < n - m, x i ≠ 0) :
    θ = (∑ i : Fin n with m ≤ ((Tuple.sort (resid x y θ)).symm i : ℕ) ∧
          ((Tuple.sort (resid x y θ)).symm i : ℕ) < n - m, y i) /
        ∑ i : Fin n with m ≤ ((Tuple.sort (resid x y θ)).symm i : ℕ) ∧
          ((Tuple.sort (resid x y θ)).symm i : ℕ) < n - m, x i := by
  rw [trimmedMean_eq_sum_symm_of_monotone_comp hm (Tuple.monotone_sort _)] at hroot
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * m := by
    have : ((2 * m : ℕ) : ℝ) < n := by exact_mod_cast hm
    push_cast at this
    linarith
  have hsum := (mul_eq_zero.mp hroot).resolve_left (inv_ne_zero hpos.ne')
  simp only [resid, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [eq_div_iff hI]
  linarith

section Example55

/-- The data of the (5.4) example: `x = (0, 1, 2)`. -/
def ex55x : Fin 3 → ℝ := ![0, 1, 2]

/-- The data of the (5.4) example: `y = (0, 1, 4)`. -/
def ex55y : Fin 3 → ℝ := ![0, 1, 4]

private lemma filter_mid_three :
    (univ.filter fun k : Fin 3 ↦ 1 ≤ k.val ∧ k.val < 3 - 1) = {1} := by decide

private lemma ex55_monotone {θ : ℝ} (hθ : θ ∈ Set.Icc (1 : ℝ) 2) :
    Monotone (resid ex55x ex55y θ ∘ Equiv.swap 0 1) := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> simp [resid, ex55x, ex55y, Equiv.swap_apply_of_ne_of_ne] <;>
    linarith [hθ.1, hθ.2]

private lemma ex55_root {θ : ℝ} (hθ : θ ∈ Set.Icc (1 : ℝ) 2) :
    trimmedMean 1 (resid ex55x ex55y θ) = 0 ∧ symDev 1 (resid ex55x ex55y θ) = 0 := by
  have hmono := ex55_monotone hθ
  have hos : orderStatistic 1 (resid ex55x ex55y θ) = 0 := by
    rw [orderStatistic_eq_of_monotone hmono]
    simp [resid, ex55x, ex55y]
  constructor
  · rw [trimmedMean_apply_of_lt (by norm_num), filter_mid_three, Finset.sum_singleton, hos,
      mul_zero]
  · rw [symDev, filter_mid_three, Finset.sum_singleton]
    have : (1 : Fin 3).rev = 1 := rfl
    rw [this, hos]
    simp

/-- **Equations (5.4) and (5.5) fail to pin down the estimate.** For `x = (0, 1, 2)`,
`y = (0, 1, 4)` and `m = 1`, the trimmed sum of the `x_i` is nonzero (Theorem 1 applies), yet
every `θ ∈ [1, 2]` solves (5.2) with `D_{nλ}(θ) = 0`. So some minimizer in (5.4) differs from
`Σ_I y / Σ_I x` for every index set `I`. -/
theorem eq_5_4_not_unique :
    trimmedMean 1 ex55x ≠ 0 ∧
    (∀ θ ∈ Set.Icc (1 : ℝ) 2, trimmedMean 1 (resid ex55x ex55y θ) = 0 ∧
        symDev 1 (resid ex55x ex55y θ) = 0) ∧
    ∃ θ, (trimmedMean 1 (resid ex55x ex55y θ) = 0 ∧
        ∀ θ', trimmedMean 1 (resid ex55x ex55y θ') = 0 →
          symDev 1 (resid ex55x ex55y θ) ≤ symDev 1 (resid ex55x ex55y θ')) ∧
      ∀ I : Finset (Fin 3), θ ≠ (∑ i ∈ I, ex55y i) / ∑ i ∈ I, ex55x i := by
  refine ⟨?_, fun θ hθ ↦ ex55_root hθ, ?_⟩
  · have hmono : Monotone (ex55x ∘ Equiv.refl _) := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i <;> simp [ex55x]
    rw [trimmedMean_eq_sum_of_monotone_comp (by norm_num) hmono, filter_mid_three,
      Finset.sum_singleton]
    norm_num [ex55x]
  · obtain ⟨θ, hθ, hnot⟩ := (Set.Icc_infinite (show (1 : ℝ) < 2 by norm_num)).exists_notMem_finset
      ((univ : Finset (Finset (Fin 3))).image fun I ↦ (∑ i ∈ I, ex55y i) / ∑ i ∈ I, ex55x i)
    refine ⟨θ, ⟨(ex55_root hθ).1, fun θ' _ ↦ ?_⟩, fun I hI ↦ hnot ?_⟩
    · rw [(ex55_root hθ).2]
      exact symDev_nonneg (by norm_num) _
    · exact Finset.mem_image.mpr ⟨I, mem_univ _, hI.symm⟩

end Example55

/-! ### Lemma 2 and Algorithm 1 -/

/-- **Lemma 2.** If `x_i < x_j` and `θ_{ij} = (y_j - y_i)/(x_j - x_i)`, then
`ε_i(θ) < ε_j(θ)` if and only if `θ < θ_{ij}`. -/
theorem lemma_2 {x y : Fin n → ℝ} {i j : Fin n} (hx : x i < x j) (θ : ℝ) :
    resid x y θ i < resid x y θ j ↔ θ < (y j - y i) / (x j - x i) := by
  rw [lt_div_iff₀ (sub_pos.mpr hx)]
  simp only [resid]
  constructor <;> intro h <;> nlinarith

/-- The data of the Algorithm 1 example: `x = (1, 2, 3)`. -/
def exAlgX : Fin 3 → ℝ := ![1, 2, 3]

/-- The data of the Algorithm 1 example: `y = (0, 2, 10)`. -/
def exAlgY : Fin 3 → ℝ := ![0, 2, 10]

/-- **Algorithm 1 misses roots.** For `x = (1, 2, 3)`, `y = (0, 2, 10)` and `m = 1`, `θ = 1`
solves (5.2), and it lies below every crossing point `θ_{ij}` (`i < j`). Step (iv) of
Algorithm 1 outputs a candidate only if it is at least some crossing point, so Algorithm 1 does
not output this root (the crossing points are 2, 5, and 8, and the Python mirror runs the
algorithm and finds no output). -/
theorem algorithm1_misses_root :
    trimmedMean 1 (resid exAlgX exAlgY 1) = 0 ∧
      ∀ i j : Fin 3, i < j → 1 < (exAlgY j - exAlgY i) / (exAlgX j - exAlgX i) := by
  constructor
  · have hmono : Monotone (resid exAlgX exAlgY 1 ∘ Equiv.refl _) := by
      rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i <;> norm_num [resid, exAlgX, exAlgY]
    rw [trimmedMean_eq_sum_of_monotone_comp (by norm_num) hmono, filter_mid_three,
      Finset.sum_singleton]
    simp [resid, exAlgX, exAlgY]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [exAlgX, exAlgY]

/-! ### Theorem 1 and the existence of the estimate -/

/-- **Theorem 1 (1).** `θ ↦ ε̄_{nλ}(θ)` is continuous. -/
theorem thm_1_continuous (m : ℕ) (x y : Fin n → ℝ) :
    Continuous fun θ ↦ trimmedMean m (resid x y θ) := by
  by_cases hm : 2 * m < n
  · simp_rw [trimmedMean_apply_of_lt hm]
    exact continuous_const.mul <| continuous_finsetSum _ fun k _ ↦
      continuous_orderStatistic_resid k x y
  · simp_rw [trimmedMean_of_le (not_lt.mp hm)]
    exact continuous_const

/-- The trimmed mean of the residuals is within `C = (n - 2m)⁻¹ Σ |y_i|` of `-θ T`, with `T` the
trimmed mean of the `x_i`. -/
theorem abs_trimmedMean_resid_add_le {m : ℕ} (hm : 2 * m < n) (x y : Fin n → ℝ) (θ : ℝ) :
    |trimmedMean m (resid x y θ) + θ * trimmedMean m x| ≤
      ((n : ℝ) - 2 * m)⁻¹ * ∑ i, |y i| := by
  have h := abs_trimmedMean_sub_le_sum_abs hm (resid x y θ) (fun i ↦ (-θ) * x i)
  rw [trimmedMean_const_mul] at h
  have he : ∀ i, resid x y θ i - (-θ) * x i = y i := fun i ↦ by simp [resid]
  simp only [he] at h
  convert h using 2
  ring

private lemma two_mul_lt_of_sum_ne {m : ℕ} {x : Fin n → ℝ}
    (h : ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, orderStatistic k x ≠ 0) : 2 * m < n := by
  by_contra hle
  apply h
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  omega

private lemma trimmedMean_ne_of_sum_ne {m : ℕ} {x : Fin n → ℝ}
    (h : ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, orderStatistic k x ≠ 0) :
    trimmedMean m x ≠ 0 := by
  have hm := two_mul_lt_of_sum_ne h
  rw [trimmedMean_apply_of_lt hm]
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * m := by
    have : ((2 * m : ℕ) : ℝ) < n := by exact_mod_cast hm
    push_cast at this
    linarith
  exact mul_ne_zero (inv_ne_zero hpos.ne') h

/-- **Theorem 1 (2).** If the trimmed sum `Σ_{i=m+1}^{n-m} x_{(i)}` of the sorted `x_i` is
nonzero, then `ε̄_{nλ}(θ) = 0` has a root. -/
theorem thm_1_exists_root {m : ℕ} {x : Fin n → ℝ} (y : Fin n → ℝ)
    (h : ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, orderStatistic k x ≠ 0) :
    ∃ θ, trimmedMean m (resid x y θ) = 0 := by
  have hm := two_mul_lt_of_sum_ne h
  have hT := trimmedMean_ne_of_sum_ne h
  set T := trimmedMean m x
  set C := ((n : ℝ) - 2 * m)⁻¹ * ∑ i, |y i|
  set f := fun θ ↦ trimmedMean m (resid x y θ)
  have hb : ∀ θ, |f θ + θ * T| ≤ C := abs_trimmedMean_resid_add_le hm x y
  have ha : 1 ≤ f (-(C + 1) / T) := by
    have h1 := (abs_le.mp (hb (-(C + 1) / T))).1
    rw [div_mul_cancel₀ _ hT] at h1
    linarith
  have hb' : f ((C + 1) / T) ≤ -1 := by
    have h1 := (abs_le.mp (hb ((C + 1) / T))).2
    rw [div_mul_cancel₀ _ hT] at h1
    linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc (thm_1_continuous m x y).continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩) :
      (0 : ℝ) ∈ Set.uIcc (f (-(C + 1) / T)) (f ((C + 1) / T)))
  exact ⟨θ, hθ⟩

/-- **Appendix A.3, existence of the estimate.** If the trimmed sum of the sorted `x_i` is
nonzero, some root of (5.2) minimizes `D_{nλ}` over all roots: the estimate (5.4) exists. -/
theorem existence_trim_estimate {m : ℕ} {x : Fin n → ℝ} (y : Fin n → ℝ)
    (h : ∑ k : Fin n with m ≤ k.val ∧ k.val < n - m, orderStatistic k x ≠ 0) :
    ∃ θ, trimmedMean m (resid x y θ) = 0 ∧
      ∀ θ', trimmedMean m (resid x y θ') = 0 →
        symDev m (resid x y θ) ≤ symDev m (resid x y θ') := by
  have hm := two_mul_lt_of_sum_ne h
  have hT := trimmedMean_ne_of_sum_ne h
  set K := {θ : ℝ | trimmedMean m (resid x y θ) = 0}
  have hclosed : IsClosed K := isClosed_eq (thm_1_continuous m x y) continuous_const
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ))
      (r := ((n : ℝ) - 2 * m)⁻¹ * (∑ i, |y i|) / |trimmedMean m x|)).subset fun θ hθ ↦ ?_
    have hb := abs_trimmedMean_resid_add_le hm x y θ
    simp only [K, Set.mem_ofPred_eq] at hθ
    rw [hθ, zero_add, abs_mul] at hb
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, le_div_iff₀ (abs_pos.mpr hT)]
    exact hb
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨θ₀, hθ₀⟩ := thm_1_exists_root y h
  obtain ⟨θ, hθK, hmin⟩ := hcpt.exists_isMinOn ⟨θ₀, hθ₀⟩
    (continuous_symDev_resid m x y).continuousOn
  exact ⟨θ, hθK, fun θ' hθ' ↦ isMinOn_iff.mp hmin θ' hθ'⟩

end ChenAu
end ExperimentLib
