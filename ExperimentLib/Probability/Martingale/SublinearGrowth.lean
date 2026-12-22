/-
SPDX-License-Identifier: Apache-2.0

The theorems in this file are copied from PaperLib (https://github.com/google-deepmind/formal-papers),
`PaperLib/Probability/Martingale/SublinearGrowthEstimate.lean`, as of its v4.36.0 release (commit
73c76b4ba5589d4214cc55baeacc7d3984d29c86) (Apache License 2.0). Changes: the `o(b_n)` form of
Kronecker's lemma and the linear-absorption corollary, which this library does not use, are left
out. They are copied because PaperLib removed the module in v4.37.0.
-/
module

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Martingale.Convergence

/-!
# Sublinear growth of martingale-difference sums (Lai–Wei)

## Main results

* `Real.isBigO_sum_of_tendsto_sum_div`: Kronecker's lemma in `O(b_n)` form.
* `MeasureTheory.IsMartingaleDifference.ae_isBigO_sum_inner_rpow`: for a uniformly bounded
  martingale-difference sequence `(e_k)` and a predictable sequence `(X_k)` with bounded stages,
  `∑_{k < n} ⟪X_k, e_k⟫ = O((1 + ∑_{k < n} ‖X_k‖²)^{1/2 + δ})` almost surely, for `0 < δ < 1/2`.
-/

public section

open Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Real

section Kronecker

private lemma sum_by_parts_of_ne_zero {u b : ℕ → ℝ} (hb : ∀ k, b k ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, u k =
      b n * (∑ j ∈ Finset.range n, u j / b j) -
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (∑ j ∈ Finset.range (k + 1), u j / b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k ↦ (b (k + 1) - b k) * _),
      Finset.sum_range_succ (fun j ↦ u j / b j)]
    have hmul : b n * (u n / b n) = u n := mul_div_cancel₀ (u n) (hb n)
    linarith

private lemma abs_sum_range_le_of_tendsto_sum_div {u b : ℕ → ℝ} (hb_pos : 0 < b 0)
    (hb_mono : Monotone b) {L : ℝ}
    (hconv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k / b k) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |∑ k ∈ Finset.range n, u k| ≤ C * b n := by
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, u j / b j
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto T hconv).subset_closedBall (T 0)
  let M : ℝ := max (|T 0| + R) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hT_bdd : ∀ m : ℕ, |T m| ≤ M := fun m ↦ by
    have hd : dist (T m) (T 0) ≤ R := Metric.mem_closedBall.mp (hR (Set.mem_range_self m))
    rw [Real.dist_eq] at hd
    exact (by linarith [abs_sub_abs_le_abs_sub (T m) (T 0)] : |T m| ≤ |T 0| + R).trans
      (le_max_left _ _)
  have hb_all_pos : ∀ k : ℕ, 0 < b k := fun k ↦ hb_pos.trans_le (hb_mono (Nat.zero_le k))
  refine ⟨2 * M, by positivity, fun n ↦ ?_⟩
  rw [sum_by_parts_of_ne_zero (fun k ↦ (hb_all_pos k).ne') n]
  have h1 : |b n * T n| ≤ M * b n := by
    rw [abs_mul, abs_of_pos (hb_all_pos n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hT_bdd n) (hb_all_pos n).le
  have h2 : |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)| ≤ M * (b n - b 0) := by
    calc
      |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)|
          ≤ ∑ k ∈ Finset.range n, |(b (k + 1) - b k) * T (k + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, M * (b (k + 1) - b k) := Finset.sum_le_sum fun k _ ↦ by
          have hdiff : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
          rw [abs_mul, abs_of_nonneg hdiff, mul_comm]
          exact mul_le_mul_of_nonneg_right (hT_bdd (k + 1)) hdiff
      _ = M * ∑ k ∈ Finset.range n, (b (k + 1) - b k) := (Finset.mul_sum _ _ _).symm
      _ = M * (b n - b 0) := by rw [Finset.sum_range_sub b n]
  calc
    |b n * T n - ∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)|
        ≤ |b n * T n| + |∑ k ∈ Finset.range n, (b (k + 1) - b k) * T (k + 1)| := abs_sub _ _
    _ ≤ M * b n + M * (b n - b 0) := add_le_add h1 h2
    _ ≤ 2 * M * b n := by nlinarith

/-- **Kronecker's lemma (asymptotic `O(b_n)` form)**: if `b : ℕ → ℝ` is monotone with `0 < b 0`
and the partial sums `∑ k ∈ Finset.range n, u k / b k` converge in `ℝ`, then
`(fun n ↦ ∑ k ∈ Finset.range n, u k) =O[atTop] b`. -/
theorem isBigO_sum_of_tendsto_sum_div {u b : ℕ → ℝ} (hb_pos : 0 < b 0) (hb_mono : Monotone b)
    (hconv : ∃ L : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u k / b k) atTop (𝓝 L)) :
    (fun n ↦ ∑ k ∈ Finset.range n, u k) =O[atTop] b := by
  obtain ⟨L, hL⟩ := hconv
  obtain ⟨C, _, hC⟩ := abs_sum_range_le_of_tendsto_sum_div hb_pos hb_mono hL
  refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  have hb_nn : 0 ≤ b n := (hb_pos.trans_le (hb_mono (Nat.zero_le n))).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb_nn] using hC n

end Kronecker

end Real

namespace MeasureTheory

section SublinearGrowth

private lemma sub_div_rpow_le_rpow_sub {x y α : ℝ} (hα : 0 < α) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ^ (1 + α) ≤ (x ^ (-α) - y ^ (-α)) / α := by
  have hy : 0 < y := hx.trans_le hxy
  let t : ℝ := y / x
  have ht : 0 < t := div_pos hy hx
  have hα1 : 0 < α + 1 := by linarith
  have hw : 1 / (α + 1) + α / (α + 1) = 1 := by field_simp [hα1.ne']; ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
    (Real.rpow_nonneg ht.le (α + 1)) zero_le_one hw
  rw [← Real.rpow_mul ht.le, mul_one_div_cancel hα1.ne', Real.rpow_one, Real.one_rpow,
    mul_one, mul_one] at hamgm
  have hber : α * (t - 1) ≤ t ^ (α + 1) - t := by
    have hmul := mul_le_mul_of_nonneg_left hamgm hα1.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hα1.ne', one_mul,
      mul_div_cancel₀ _ hα1.ne'] at hmul
    linarith
  have ht_sub : t - 1 = (y - x) / x := by dsimp only [t]; field_simp [hx.ne']
  have ht_pow : t ^ (α + 1) - t = y ^ (α + 1) * x ^ (-(α + 1)) - y * x⁻¹ := by
    dsimp only [t]
    rw [div_eq_mul_inv, Real.mul_rpow hy.le (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le (α + 1), ← Real.rpow_neg hx.le (α + 1)]
  rw [ht_sub, ht_pow] at hber
  have hmulx := mul_le_mul_of_nonneg_right hber (Real.rpow_pos_of_pos hx (α + 1)).le
  have hlhs : α * ((y - x) / x) * x ^ (α + 1) = α * (y - x) * x ^ α := by
    rw [Real.rpow_add_one hx.ne']; field_simp [hx.ne']
  have hrhs : (y ^ (α + 1) * x ^ (-(α + 1)) - y * x⁻¹) * x ^ (α + 1) =
      y * y ^ α - y * x ^ α := by
    rw [sub_mul, mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, mul_one,
      Real.rpow_add_one hx.ne', Real.rpow_add_one hy.ne']
    field_simp [hx.ne']
  rw [hlhs, hrhs] at hmulx
  have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hya : 0 < y ^ α := Real.rpow_pos_of_pos hy α
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hy (1 + α)) hα, Real.rpow_neg hx.le,
    Real.rpow_neg hy.le, show y ^ (1 + α) = y * y ^ α by
      rw [add_comm, Real.rpow_add_one hy.ne', mul_comm]]
  have hdiv := mul_le_mul_of_nonneg_right hmulx (inv_nonneg.mpr hxa.le)
  have hlhs' : (α * (y - x) * x ^ α) * (x ^ α)⁻¹ = (y - x) * α := by field_simp [hxa.ne']
  have hrhs' : (y * y ^ α - y * x ^ α) * (x ^ α)⁻¹ = ((x ^ α)⁻¹ - (y ^ α)⁻¹) * (y * y ^ α) := by
    field_simp [hxa.ne', hya.ne']
  linarith [hdiv, hlhs', hrhs']

/-- **Sublinear martingale-difference growth estimate (Lai–Wei / Chen–Guo)**: if `(e_k)` is a
uniformly bounded martingale-difference sequence in a complete real inner product space `E` on a
probability space and `(X_k)` is a predictable `E`-valued sequence whose stages are uniformly
bounded, then for every `δ ∈ (0, 1 / 2)`,
`∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ = O((1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2) ^ (1 / 2 + δ))`
`μ`-almost everywhere. -/
theorem IsMartingaleDifference.ae_isBigO_sum_inner_rpow
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {e : ℕ → Ω → E} (he : IsMartingaleDifference e ℱ μ)
    (he_bdd : ∃ C : ℝ, ∀ k ω, ‖e k ω‖ ≤ C)
    {X : ℕ → Ω → E} (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k))
    (hX_bdd : ∀ k, ∃ B : ℝ, ∀ ω, ‖X k ω‖ ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ᵐ ω ∂μ, (fun n ↦ ∑ k ∈ Finset.range n, ⟪X k ω, e k ω⟫_ℝ) =O[atTop]
      (fun n ↦ (1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2) ^ ((1 : ℝ) / 2 + δ)) := by
  obtain ⟨C, hC⟩ := he_bdd
  let p : ℝ := (1 : ℝ) / 2 + δ
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let S : ℕ → Ω → ℝ := fun n ω ↦ 1 + ∑ k ∈ Finset.range n, ‖X k ω‖ ^ 2
  have hS_one_le : ∀ n ω, 1 ≤ S n ω := fun n ω ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hS_succ : ∀ n ω, S (n + 1) ω = S n ω + ‖X n ω‖ ^ 2 := fun n ω ↦ by
    dsimp only [S]; rw [Finset.sum_range_succ, add_assoc]
  have hS_mono : ∀ ω, Monotone (fun n ↦ S n ω) := fun ω ↦
    monotone_nat_of_le_succ fun n ↦ by linarith [hS_succ n ω, sq_nonneg ‖X n ω‖]
  have hS_meas : ∀ n, StronglyMeasurable[ℱ n] (S (n + 1)) := fun n ↦
    stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
      ((hX_meas k).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).norm.pow 2)
  let b : ℕ → Ω → ℝ := fun n ω ↦ (S (n + 1) ω) ^ p
  have hb_one_le : ∀ n ω, 1 ≤ b n ω := fun n ω ↦ Real.one_le_rpow (hS_one_le (n + 1) ω) hp_pos.le
  have hb_mono : ∀ ω, Monotone (fun n ↦ b n ω) := fun ω m n hmn ↦
    Real.rpow_le_rpow (zero_le_one.trans (hS_one_le (m + 1) ω))
      (hS_mono ω (Nat.add_le_add_right hmn 1)) hp_pos.le
  have hb_meas : ∀ n, StronglyMeasurable[ℱ n] (b n) := fun n ↦
    ((hS_meas n).measurable.pow_const p).stronglyMeasurable
  let w : ℕ → Ω → ℝ := fun n ω ↦ (b n ω)⁻¹
  have hw_meas : StronglyAdapted ℱ w := fun n ↦ ((hb_meas n).measurable.inv).stronglyMeasurable
  have hw_bdd : ∀ n, ∃ K : ℝ, ∀ ω, |w n ω| ≤ K := fun n ↦ ⟨1, fun ω ↦ by
    have hb1 := hb_one_le n ω
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hb1))]
    exact inv_le_one_of_one_le₀ hb1⟩
  have hX_L2 : ∀ k, MemLp (X k) 2 μ := fun k ↦ by
    obtain ⟨B, hB⟩ := hX_bdd k
    exact MemLp.of_bound ((hX_meas k).mono (ℱ.le k)).aestronglyMeasurable B (ae_of_all _ hB)
  have he_L2 : ∀ k, MemLp (e k) 2 μ := fun k ↦
    MemLp.of_bound ((he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      C (ae_of_all _ (hC k))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, e k ω⟫_ℝ
  have hY_md : IsMartingaleDifference Y ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
        (((hX_meas k).mono (ℱ.mono (Nat.le_succ k))).prodMk (he.stronglyMeasurable_succ k)),
      fun k ↦ he.integrable_inner_left (hX_L2 k) (he_L2 k),
      fun k ↦ he.condExp_inner_left_ae_eq_zero (hX_meas k) (hX_L2 k) (he_L2 k)⟩
  let d : ℕ → Ω → ℝ := fun k ω ↦ w k ω * Y k ω
  have hd_md : IsMartingaleDifference d ℱ μ := by
    simpa only [d, smul_eq_mul] using hY_md.smul_adapted_of_bdd hw_meas hw_bdd
  have hY_sq : ∀ k ω, (Y k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := fun k ω ↦ by
    have hCS : |Y k ω| ≤ ‖X k ω‖ * ‖e k ω‖ := abs_real_inner_le_norm (X k ω) (e k ω)
    have he_sq : ‖e k ω‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg (e k ω), hC k ω]
    have hsq : (Y k ω) ^ 2 ≤ (‖X k ω‖ * ‖e k ω‖) ^ 2 := by
      rw [← sq_abs (Y k ω)]
      refine sq_le_sq.mpr ?_
      rw [abs_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hCS
    nlinarith [sq_nonneg ‖X k ω‖]
  have hd_sq_le : ∀ k ω, (d k ω) ^ 2 ≤
      C ^ 2 * ((S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ)) := fun k ω ↦ by
    have hbk_sq : (b k ω) ^ 2 = (S (k + 1) ω) ^ (1 + 2 * δ) := by
      dsimp only [b, p]
      rw [← Real.rpow_natCast ((S (k + 1) ω) ^ ((1 : ℝ) / 2 + δ)) 2,
        ← Real.rpow_mul (zero_le_one.trans (hS_one_le (k + 1) ω))]
      congr 1; push_cast; ring
    have hX_diff : ‖X k ω‖ ^ 2 = S (k + 1) ω - S k ω := by linarith [hS_succ k ω]
    dsimp only [d, w]
    rw [mul_pow, inv_pow, hbk_sq, div_eq_inv_mul, mul_left_comm, ← hX_diff]
    exact mul_le_mul_of_nonneg_left (hY_sq k ω) (inv_nonneg.mpr (Real.rpow_nonneg
      (zero_le_one.trans (hS_one_le (k + 1) ω)) _))
  have hsum_d_sq_le : ∀ n ω, ∑ k ∈ Finset.range n, (d k ω) ^ 2 ≤ C ^ 2 / (2 * δ) := fun n ω ↦ by
    have h2δ : 0 < 2 * δ := by positivity
    calc
      ∑ k ∈ Finset.range n, (d k ω) ^ 2
          ≤ ∑ k ∈ Finset.range n,
              C ^ 2 * ((S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ)) :=
            Finset.sum_le_sum fun k _ ↦ hd_sq_le k ω
      _ = C ^ 2 * ∑ k ∈ Finset.range n,
            (S (k + 1) ω - S k ω) / (S (k + 1) ω) ^ (1 + 2 * δ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C ^ 2 * ∑ k ∈ Finset.range n,
            ((S k ω) ^ (-(2 * δ)) - (S (k + 1) ω) ^ (-(2 * δ))) / (2 * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            sub_div_rpow_le_rpow_sub h2δ (zero_lt_one.trans_le (hS_one_le k ω))
              (hS_mono ω (Nat.le_succ k))) (sq_nonneg C)
      _ = C ^ 2 * (((S 0 ω) ^ (-(2 * δ)) - (S n ω) ^ (-(2 * δ))) / (2 * δ)) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, Finset.sum_range_sub' (fun k ↦ (S k ω) ^ (-(2 * δ))) n]
      _ ≤ C ^ 2 / (2 * δ) := by
          have hS0 : (S 0 ω) ^ (-(2 * δ)) = 1 := by
            simp only [S, Finset.range_zero, Finset.sum_empty, add_zero, Real.one_rpow]
          have hSn : 0 ≤ (S n ω) ^ (-(2 * δ)) :=
            Real.rpow_nonneg (zero_le_one.trans (hS_one_le n ω)) _
          rw [hS0, div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by nlinarith [inv_pos.mpr h2δ]) (sq_nonneg C)
  have hd_L2 : ∀ k, MemLp (d k) 2 μ := fun k ↦ by
    obtain ⟨B, hB⟩ := hX_bdd k
    refine MemLp.of_bound
      ((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      (|C| * max B 0) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    have hw1 : (w k ω) ^ 2 ≤ 1 := by
      dsimp only [w]; rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (hb_one_le k ω))
    have hdk : (d k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := by
      dsimp only [d]; rw [mul_pow]; nlinarith [hY_sq k ω, sq_nonneg (w k ω), sq_nonneg (Y k ω)]
    have hXk : ‖X k ω‖ ^ 2 ≤ (max B 0) ^ 2 := by
      nlinarith [norm_nonneg (X k ω), hB ω, le_max_left B 0, le_max_right B 0]
    calc
      (d k ω) ^ 2 ≤ C ^ 2 * ‖X k ω‖ ^ 2 := hdk
      _ ≤ C ^ 2 * (max B 0) ^ 2 := mul_le_mul_of_nonneg_left hXk (sq_nonneg C)
      _ = (|C| * max B 0) ^ 2 := by rw [mul_pow, sq_abs]
  let M : ℕ → Ω → ℝ := martingaleSum d
  have hM_sub : Submartingale M ℱ μ := hd_md.martingale_martingaleSum.submartingale
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
    have hsum := memLp_weightedNoiseSum
      (w := fun _ _ ↦ (1 : ℝ)) (fun k ↦ by simpa only [one_smul] using hd_L2 k) n
    rwa [show weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d n = M n from
      funext (weightedNoiseSum_const_one d n)] at hsum
  let R : ℝ≥0∞ := (ENNReal.ofReal (C ^ 2 / (2 * δ))) ^ (1 / (2 : ℝ))
  have hR_ne_top : R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  let Rnn : ℝ≥0 := R.toNNReal
  have hM_bdd : ∀ n, eLpNorm (M n) 1 μ ≤ (Rnn : ℝ≥0∞) := fun n ↦ by
    have hint_sq : Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ := (hM_L2 n).integrable_norm_pow (by norm_num)
    have hsum_int : ∀ m : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range m, ‖d k ω‖ ^ 2) μ ∧
        ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ =
          ∫ ω, ∑ k ∈ Finset.range m, ‖d k ω‖ ^ 2 ∂μ := fun m ↦ by
      induction m with
      | zero => exact ⟨by simp, by simp⟩
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        refine ⟨ih.1.add ((hd_L2 m).integrable_norm_pow (by norm_num)), ?_⟩
        rw [ih.2, integral_add ih.1 ((hd_L2 m).integrable_norm_pow (by norm_num))]
    have hint_bound : ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ C ^ 2 / (2 * δ) := by
      rw [hd_md.integral_norm_martingaleSum_sq_eq hd_L2 n, (hsum_int n).2]
      have hmono := integral_mono (hsum_int n).1 (integrable_const (C ^ 2 / (2 * δ)))
        (fun ω ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hsum_d_sq_le n ω)
      simpa only [integral_const, probReal_univ, one_smul] using hmono
    have hL2_eq : eLpNorm (M n) 2 μ = (ENNReal.ofReal (∫ ω, ‖M n ω‖ ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (hM_L2 n).aestronglyMeasurable,
        show ∫⁻ x, ‖M n x‖ₑ ^ ENNReal.toReal 2 ∂μ = ∫⁻ x, ‖‖M n x‖ ^ 2‖ₑ ∂μ from
          lintegral_congr fun _ ↦ by simp,
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_sq]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [ENNReal.toReal_ofNat]
    calc
      eLpNorm (M n) 1 μ ≤ eLpNorm (M n) 2 μ := eLpNorm_le_eLpNorm_of_exponent_le one_le_two
      _ = (ENNReal.ofReal (∫ ω, ‖M n ω‖ ^ 2 ∂μ)) ^ (1 / (2 : ℝ)) := hL2_eq
      _ ≤ R := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_bound) (by norm_num)
      _ = (Rnn : ℝ≥0∞) := (ENNReal.coe_toNNReal hR_ne_top).symm
  filter_upwards [hM_sub.exists_ae_tendsto_of_bdd ((iSup_le hM_bdd).trans_lt ENNReal.coe_lt_top)]
    with ω ⟨L, hL⟩
  have hconv_ω : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Y k ω / b k ω) atTop (𝓝 L) :=
    hL.congr fun n ↦ by simp only [M, martingaleSum_def, d, w, div_eq_inv_mul]
  obtain ⟨K, hK0, hK⟩ := Real.abs_sum_range_le_of_tendsto_sum_div
    (zero_lt_one.trans_le (hb_one_le 0 ω)) (hb_mono ω) hconv_ω
  refine Asymptotics.IsBigO.of_bound (K + |C|) (Eventually.of_forall fun n ↦ ?_)
  have hSn_nn : 0 ≤ (S n ω) ^ p := Real.rpow_nonneg (zero_le_one.trans (hS_one_le n ω)) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSn_nn]
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, abs_zero]; positivity
  | succ m =>
    rw [Finset.sum_range_succ]
    have hXm_sq : ‖X m ω‖ ^ 2 ≤ S (m + 1) ω := by
      have hle := Finset.single_le_sum (f := fun k ↦ ‖X k ω‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))
      dsimp only [S]; linarith
    have hXm_le : ‖X m ω‖ ≤ (S (m + 1) ω) ^ p :=
      (by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hXm_sq :
        ‖X m ω‖ ≤ (S (m + 1) ω) ^ ((1 : ℝ) / 2)).trans
        (Real.rpow_le_rpow_of_exponent_le (hS_one_le (m + 1) ω) (by dsimp [p]; linarith))
    have h2 : |⟪X m ω, e m ω⟫_ℝ| ≤ |C| * (S (m + 1) ω) ^ p :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_mul hXm_le ((hC m ω).trans (le_abs_self C))
        (norm_nonneg _) hSn_nn).trans_eq (mul_comm _ _))
    calc
      |∑ k ∈ Finset.range m, ⟪X k ω, e k ω⟫_ℝ + ⟪X m ω, e m ω⟫_ℝ|
          ≤ |∑ k ∈ Finset.range m, ⟪X k ω, e k ω⟫_ℝ| + |⟪X m ω, e m ω⟫_ℝ| := abs_add_le _ _
      _ ≤ K * (S (m + 1) ω) ^ p + |C| * (S (m + 1) ω) ^ p := add_le_add (hK m) h2
      _ = (K + |C|) * (S (m + 1) ω) ^ p := by ring

end SublinearGrowth

end MeasureTheory
