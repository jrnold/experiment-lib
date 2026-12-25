module

public import ExperimentLib.Core.Exposure.ExposureCluster
public import ExperimentLib.Statistics.DesignBased.DependencyVariance

/-!
# Variance bound for outcomes of either sign

Proposition 3.3 of Ugander, Karrer, Backstrom, and Kleinberg (2013) assumes only that the
outcomes are bounded, with no sign condition. `var_htExp_cluster_le` in
`Core/Exposure/ExposureCluster.lean` assumes outcomes in `[0, Y_M]`. This file proves the same
bound, with the same constant, for `|Y| ≤ Y_M`.

## Main results

* `var_htUnit_threshExp_le`: the variance of one unit's Horvitz–Thompson term.
* `var_htExp_cluster_abs_le`: the variance bound under graph cluster randomization. The covariance
  of two dependent units is at most the average of their variances, so no sign is needed.

## References

* J. Ugander, B. Karrer, L. Backstrom, and J. Kleinberg, *Graph cluster randomization: network
  exposure to multiple universes*, KDD 2013, arXiv:1305.6979v1.
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib
namespace UganderKarrerBackstromKleinberg

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

omit [Fintype U] in
/-- **Variance of one unit's term.** Under cluster randomization with
[`p ∈ (0, 1)`](hyp:hp0,hp1), [threshold exposures with thresholds at most the
degree](hyp:ht1,ht0), [a cluster set of size at most `m`](hyp:hm), and [outcomes bounded by `Y_M`
in absolute value](hyp:hy1,hy0), [the variance of unit `i`'s Horvitz–Thompson term is at most
`Y_M²[(p^{-m} − 1) + ((1−p)^{-m} − 1) + 2]`](goal). -/
theorem var_htUnit_threshExp_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)
    (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i) (ht0 : ∀ i, t0 i ≤ G.deg i)
    (y1 y0 : U → ℝ) (YM : ℝ) (hy1 : ∀ i, |y1 i| ≤ YM) (hy0 : ∀ i, |y0 i| ≤ YM)
    (m : ℕ) (hm : ∀ i, (clusSet G clus i).card ≤ m) (i : U) :
    (design (C := C) p hp0.le hp1.le).Var
        (htUnit (design (C := C) p hp0.le hp1.le) (lift clus) (threshExp G t1 true)
          (threshExp G t0 false) y1 y0 i)
      ≤ YM ^ 2 * ((1 / p ^ m - 1) + (1 / (1 - p) ^ m - 1) + 2) := by
  set D := design (C := C) p hp0.le hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hπ1 : ∀ i, p ^ m ≤ expProb D (lift clus) (threshExp G t1 true) i := fun i =>
    (pow_le_pow_of_le_one hp0.le hp1.le (hm i)).trans
      (pow_le_expProb_threshExp_true p hp0.le hp1.le G clus t1 ht1 i)
  have hπ0 : ∀ i, (1 - p) ^ m ≤ expProb D (lift clus) (threshExp G t0 false) i := fun i =>
    (pow_le_pow_of_le_one hq0.le (by linarith) (hm i)).trans
      (pow_le_expProb_threshExp_false p hp0.le hp1.le G clus t0 ht0 i)
  have p1 : ∀ i, 0 < expProb D (lift clus) (threshExp G t1 true) i := fun i =>
    (pow_pos hp0 m).trans_le (hπ1 i)
  have p0 : ∀ i, 0 < expProb D (lift clus) (threshExp G t0 false) i := fun i =>
    (pow_pos hq0 m).trans_le (hπ0 i)
  have n1 := fun i => (p1 i).ne'
  have n0 := fun i => (p0 i).ne'
  -- a unit is never exposed to both conditions, so the cross inflations are `−1`
  have h10 : infl D (lift clus) (threshExp G t1 true) (threshExp G t0 false) i i = -1 := by
    unfold infl jointProb FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun z => by
      unfold FiniteDesign.ind
      rw [ite_eq_right fun h => Bool.noConfusion (h.1.1.symm.trans h.2.1)], D.E_const]
    simp
  have h01 : infl D (lift clus) (threshExp G t0 false) (threshExp G t1 true) i i = -1 := by
    unfold infl jointProb FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun z => by
      unfold FiniteDesign.ind
      rw [ite_eq_right fun h => Bool.noConfusion (h.1.1.symm.trans h.2.1)], D.E_const]
    simp
  rw [← FiniteDesign.Cov_self, cov_htUnit D (lift clus) _ _ y1 y0 n1 n0,
    infl_self D (lift clus) _ i (n1 i), infl_self D (lift clus) _ i (n0 i), h10, h01]
  have b1 : 1 / expProb D (lift clus) (threshExp G t1 true) i - 1 ≤ 1 / p ^ m - 1 :=
    sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hp0 m) (hπ1 i)) 1
  have b0 : 1 / expProb D (lift clus) (threshExp G t0 false) i - 1 ≤ 1 / (1 - p) ^ m - 1 :=
    sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hq0 m) (hπ0 i)) 1
  have z1 : 0 ≤ 1 / expProb D (lift clus) (threshExp G t1 true) i - 1 := by
    rw [sub_nonneg, le_div_iff₀ (p1 i), one_mul]; exact D.Pr_le_one _
  have z0 : 0 ≤ 1 / expProb D (lift clus) (threshExp G t0 false) i - 1 := by
    rw [sub_nonneg, le_div_iff₀ (p0 i), one_mul]; exact D.Pr_le_one _
  have s1 : y1 i ^ 2 ≤ YM ^ 2 := sq_le_sq' (abs_le.mp (hy1 i)).1 (abs_le.mp (hy1 i)).2
  have s0 : y0 i ^ 2 ≤ YM ^ 2 := sq_le_sq' (abs_le.mp (hy0 i)).1 (abs_le.mp (hy0 i)).2
  have e1 := mul_le_mul s1 b1 z1 (sq_nonneg YM)
  have e0 := mul_le_mul s0 b0 z0 (sq_nonneg YM)
  nlinarith [sq_nonneg (y1 i - y0 i)]

/-- **Variance bound under graph cluster randomization, outcomes of either sign.** For
[threshold exposures with thresholds at most the degree](hyp:ht1,ht0), [cluster sets of size at
most `m`](hyp:hm), [at most `Dn` other units sharing a cluster with each unit's cluster
set](hyp:hDn), [properly specified](hyp:hspec) [outcomes with `|Y| ≤ Y_M`](hyp:hy1,hy0), and
[`p ∈ (0,1)`](hyp:hp0,hp1),
[`Var τ̂ ≤ (Y_M²/n)(Dn + 1)[(p^{-m} − 1) + ((1−p)^{-m} − 1) + 2]`](goal). -/
theorem var_htExp_cluster_abs_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)
    (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i) (ht0 : ∀ i, t0 i ≤ G.deg i)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ)
    (YM : ℝ) (hy1 : ∀ i, |μ i (fun _ => true)| ≤ YM) (hy0 : ∀ i, |μ i (fun _ => false)| ≤ YM)
    (m : ℕ) (hm : ∀ i, (clusSet G clus i).card ≤ m)
    (Dn : ℝ) (hDn : ∀ i, (((depSet G clus i).erase i).card : ℝ) ≤ Dn) :
    (design (C := C) p hp0.le hp1.le).Var
        (htExp (design (C := C) p hp0.le hp1.le) (lift clus) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) *
        ((Dn + 1) * ((1 / p ^ m - 1) + (1 / (1 - p) ^ m - 1) + 2)) := by
  set D := design (C := C) p hp0.le hp1.le
  set X := htUnit D (lift clus) (threshExp G t1 true) (threshExp G t0 false)
    (fun i => μ i (fun _ => true)) (fun i => μ i (fun _ => false)) with hX
  set V := YM ^ 2 * ((1 / p ^ m - 1) + (1 / (1 - p) ^ m - 1) + 2) with hVdef
  have hV : ∀ i, D.Var (X i) ≤ V := fun i =>
    var_htUnit_threshExp_le p hp0 hp1 G clus t1 t0 ht1 ht0 _ _ YM hy1 hy0 m hm i
  have hV0 : 0 ≤ V := by
    have h1 : 1 ≤ 1 / p ^ m := by
      rw [le_div_iff₀ (pow_pos hp0 m), one_mul]; exact pow_le_one₀ hp0.le hp1.le
    have hq0 : 0 < 1 - p := by linarith
    have h0 : 1 ≤ 1 / (1 - p) ^ m := by
      rw [le_div_iff₀ (pow_pos hq0 m), one_mul]; exact pow_le_one₀ hq0.le (by linarith)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hcov : ∀ i j, j ∉ depSet G clus i → D.Cov (X i) (X j) = 0 := fun i j hj =>
    cov_htUnit_eq_zero p hp0.le hp1.le G clus _ _ (localExp_threshExp G t1 true)
      (localExp_threshExp G t0 false) _ _ i j (by
        by_contra h
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hsymm : ∀ i j, j ∈ depSet G clus i → i ∈ depSet G clus j := fun i j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hj).2 h.symm⟩
  have hsum := Var_sum_le_sum_card_mul_Var D X (depSet G clus) hsymm hcov
  have hcard : ∀ i, ((depSet G clus i).card : ℝ) ≤ Dn + 1 := fun i => by
    have h : (depSet G clus i).card ≤ ((depSet G clus i).erase i).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := depSet G clus i) (a := i)
      omega
    have h' : ((depSet G clus i).card : ℝ) ≤ ((depSet G clus i).erase i).card + 1 := by
      exact_mod_cast h
    linarith [hDn i]
  have hform : D.Var (htExp D (lift clus) (threshExp G t1 true) (threshExp G t0 false) μ)
      = (1 / (Fintype.card U : ℝ)) ^ 2 * D.Var (fun ω => ∑ i, X i ω) := by
    rw [htExp_eq_sum_htUnit D (lift clus) _ _ μ hspec, ← FiniteDesign.Var_const_mul]
    exact D.Var_congr fun ω => by rw [Finset.mul_sum]
  rw [hform]
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * D.Var (fun ω => ∑ i, X i ω)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, (Dn + 1) * V := by
        refine mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum fun i _ => ?_))
          (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left (hV i) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hcard i) hV0)
    _ = _ := by rw [inv_card_sq_mul_sum_const, hVdef]; ring

end UganderKarrerBackstromKleinberg
end ExperimentLib
