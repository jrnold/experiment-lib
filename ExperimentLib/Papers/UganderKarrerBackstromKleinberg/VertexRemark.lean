module

public import ExperimentLib.Papers.UganderKarrerBackstromKleinberg.Ugander

/-!
# The arbitrary-degree remark after Proposition 4.3

Ugander, Karrer, Backstrom, and Kleinberg (2013) say that for arbitrary degrees Proposition 4.3
becomes `Var τ̂ ≥ O(1/n) ∑ᵢ (p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)} − 2)`. The factor should be `1/n²`:
with no edges the variance is `4/n` at `p = 1/2` while `(1/n) ∑ᵢ (…)` is the constant 2. The
bound with `1/n²` is `var_fullExp_vertex_ge` in `Ugander.lean`.

## Main results

* `var_edgeless`: the variance is exactly `4/n` on the graph with no edges.
* `vertexRemark_published_false`: no positive constant makes the printed bound true for every `n`.

## References

* J. Ugander, B. Karrer, L. Backstrom, and J. Kleinberg, *Graph cluster randomization: network
  exposure to multiple universes*, KDD 2013, arXiv:1305.6979v1.
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace UganderKarrerBackstromKleinberg

/-- The [graph with no edges](goal) on [`n` units](hyp:n). -/
def edgeless (n : ℕ) : Graph (Fin n) where
  N _ := ∅
  symm := by simp
  irrefl := by simp

/-- The [variance of the Horvitz–Thompson estimator](goal) on [`n` units](hyp:n) with no edges,
under vertex randomization with `p = 1/2`, full neighborhood exposure, and every outcome equal
to one. -/
noncomputable def edgelessVar (n : ℕ) : ℝ :=
  (design (C := Fin n) (1 / 2) (by norm_num) (by norm_num)).Var
    (htExp (design (C := Fin n) (1 / 2) (by norm_num) (by norm_num)) (lift id)
      (fullExp (edgeless n) true) (fullExp (edgeless n) false) fun _ _ => 1)

/-- With no edges, `p = 1/2`, and all outcomes equal to one, [the variance is `4/n`](goal), for
[every `n`](hyp:n). -/
theorem var_edgeless (n : ℕ) : edgelessVar n = 4 / n := by
  have hdeg : ∀ i, (edgeless n).deg i = 0 := fun i => rfl
  have hspec : ExposureSpec (fullExp (edgeless n) true) (fullExp (edgeless n) false)
      (fun _ _ => (1 : ℝ)) := fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  have hS : ∀ i : Fin n, clusSet (edgeless n) (id : Fin n → Fin n) i = {i} := fun i => by
    simp [clusSet, Graph.cnbhd, edgeless]
  apply le_antisymm
  · have h1 := fun i z => fullExp_iff_threshExp (edgeless n) true i z
    have h0 := fun i z => fullExp_iff_threshExp (edgeless n) false i z
    unfold edgelessVar
    rw [htExp_congr _ _ _ _ _ _ h1 h0]
    refine (var_htExp_cluster_abs_le (1 / 2) (by norm_num) (by norm_num) (edgeless n)
      (id : Fin n → Fin n) _ _ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => 1)
      (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) 1 (by simp) (by simp) 1
      (fun i => by rw [hS]; simp) 0 (fun i => ?_)).trans (le_of_eq ?_)
    · have : (depSet (edgeless n) (id : Fin n → Fin n) i).erase i = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
        obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
        have hd := (Finset.mem_filter.mp hj).2
        rw [hS, hS] at hd
        exact hd (Finset.disjoint_singleton.mpr (Ne.symm hji))
      rw [this]; simp
    · rw [Fintype.card_fin]; ring
  · have h := le_var_htExp_fullExp (1 / 2) (by norm_num) (by norm_num) (edgeless n) 0 hdeg
      (fun _ _ => (1 : ℝ)) hspec 1 zero_le_one (fun _ => le_rfl) (fun _ => le_rfl)
    refine le_trans (le_of_eq ?_) h
    rw [Fintype.card_fin]; ring

/-- **The arbitrary-degree remark is false as printed.** Read `O(1/n)` as a positive constant
over `n`. For [every constant `c > 0`](hyp:c,hc) there is [a number of units `n ≥ 1` for which, on
the graph with no edges at `p = 1/2`, the variance is below
`(c/n) ∑ᵢ (p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)} − 2)`](goal). The variance is `4/n`, and the printed
right side is `2c` for every `n`. -/
theorem vertexRemark_published_false (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 1 ≤ n ∧ edgelessVar n <
      c / n * ∑ i : Fin n, (1 / (1 / 2 : ℝ) ^ ((edgeless n).deg i + 1)
        + 1 / (1 - 1 / 2 : ℝ) ^ ((edgeless n).deg i + 1) - 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / c)
  have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n, by exact_mod_cast hnpos, ?_⟩
  have hsum : ∑ i : Fin n, (1 / (1 / 2 : ℝ) ^ ((edgeless n).deg i + 1)
        + 1 / (1 - 1 / 2 : ℝ) ^ ((edgeless n).deg i + 1) - 2) = n * 2 := by
    have : ∀ i : Fin n, (1 / (1 / 2 : ℝ) ^ ((edgeless n).deg i + 1)
        + 1 / (1 - 1 / 2 : ℝ) ^ ((edgeless n).deg i + 1) - 2) = 2 := fun i => by
      rw [show (edgeless n).deg i = 0 from rfl]; norm_num
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  rw [var_edgeless, hsum, show c / n * (n * 2 : ℝ) = 2 * c by field_simp, div_lt_iff₀ hnpos]
  have := (div_lt_iff₀ hc).mp hn
  linarith

end UganderKarrerBackstromKleinberg
end ExperimentLib
