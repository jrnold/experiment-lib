/-
Park & Wager (arXiv:2603.25032v2): what cut-norm convergence does not give.

* `gap_witness`, `gap_sequence`: deleting the `n − 1` edges at one vertex of `Kₙ` keeps cut-norm
  convergence (Lemma 4 applies) but breaks Condition 3(b), which Theorem 1 needs.
* `halfGraph_first`: the half graph of §3.1.2 and §5 has a vertex of degree 1, so it violates
  Condition 3(b); `graphonMatrix_half`: it is Lemma 2's construction.
-/
module

public import ExperimentLib.Papers.ParkWager.CutNorm

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-! ### Gap witnesses -/

/-- The [complete graph](goal) on [the units](hyp:U). -/
def complete (U : Type*) [DecidableEq U] [Fintype U] : Graph U where
  N i := univ.erase i
  symm i j := by simp [eq_comm]
  irrefl i := by simp

/-- [The graph with every edge at `v` deleted](goal), from [a graph](hyp:G) and [a unit](hyp:v). -/
def isolate (G : Graph U) (v : U) : Graph U where
  N i := if i = v then ∅ else (G.N i).erase v
  symm i j := by
    by_cases hi : i = v <;> by_cases hj : j = v
    · simp [hi, hj]
    · subst hi; simp [hj]
    · subst hj; simp [hi]
    · simp [hi, hj, G.symm i j]
  irrefl i := by by_cases hi : i = v <;> simp [hi, G.irrefl]

lemma card_complete (i : U) : ((complete U).N i).card = Fintype.card U - 1 := by
  simp [complete, Finset.card_erase_of_mem]

/-- The complete graph minus a star differs from the complete graph on exactly `n − 1` pairs. -/
theorem numDiff_isolate_complete (v : U) :
    numDiff (complete U) (isolate (complete U) v) = Fintype.card U - 1 := by
  have hadj : ∀ i j, (diffGraph (complete U) (isolate (complete U) v)).Adj i j
      ↔ i ≠ j ∧ (i = v ∨ j = v) := by
    intro i j
    by_cases hi : i = v <;> by_cases hj : j = v <;> by_cases hij : i = j <;>
      simp_all [diffGraph, complete, isolate]
    exact fun h => hi h.symm
  have hdeg : ∀ i, (diffGraph (complete U) (isolate (complete U) v)).degree i
      = if i = v then Fintype.card U - 1 else 1 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    split_ifs with hi
    · subst hi
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i)]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj, Finset.mem_erase, and_true]
      exact ⟨fun h => Ne.symm h.1, fun h => ⟨Ne.symm h, by simp⟩⟩
    · rw [Finset.card_eq_one]
      refine ⟨v, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h | h⟩
        · exact absurd h hi
        · exact h
      · rintro rfl; exact ⟨hi, Or.inr rfl⟩
  have h2 := (diffGraph (complete U) (isolate (complete U) v)).sum_degrees_eq_twice_card_edges
  have hc : (univ.filter (fun i : U => ¬ i = v)).card = Fintype.card U - 1 := by
    have : univ.filter (fun i : U => ¬ i = v) = univ.erase v := by ext; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hs : ∑ i, (diffGraph (complete U) (isolate (complete U) v)).degree i
      = 2 * (Fintype.card U - 1) := by
    simp only [hdeg]
    rw [Finset.sum_ite, Finset.filter_eq', ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)),
      Finset.sum_singleton,
      Finset.sum_const, smul_eq_mul, mul_one, hc]
    omega
  unfold numDiff
  omega

/-- **Gap witness (finite).** The complete graph has minimum degree `n − 1 ≥ n − 2`; deleting the
`n − 1` edges at one vertex (`n − 1` differing pairs) leaves that vertex isolated while every
other vertex keeps degree `n − 2`. -/
theorem gap_witness (v : U) :
    numDiff (complete U) (isolate (complete U) v) = Fintype.card U - 1
      ∧ (∀ i, ((complete U).N i).card = Fintype.card U - 1)
      ∧ ((isolate (complete U) v).N v).card = 0
      ∧ ∀ i, i ≠ v → ((isolate (complete U) v).N i).card = Fintype.card U - 2 := by
  refine ⟨numDiff_isolate_complete v, card_complete, by simp [isolate], fun i hi => ?_⟩
  simp only [isolate, hi, ite_false, complete]
  rw [Finset.card_erase_of_mem (by simp [Ne.symm hi]),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

lemma cutNorm_complete_sub_one :
    cutNorm (fun i j => adj (complete U) i j - 1) ≤ 1 / (Fintype.card U : ℝ) := by
  refine (cutNorm_le_l1 _).trans (le_of_eq ?_)
  have hpt : ∀ i j : U, |adj (complete U) i j - 1| = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [adj, complete]
    · simp [adj, complete, Ne.symm h, h]
  simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rcases eq_or_ne (Fintype.card U : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **Gap witness (sequence).** Let `Bₙ` be the complete graph on `n + 1` units with every edge at
unit `0` deleted. Then [`‖Bₙ − 1‖_□ → 0`](goal) at `ρ = 1` (Lemma 4 applied to `Kₙ₊₁ → 1`),
yet unit `0` has degree `0` and, for every `c > 0`, eventually `d₀ = max 1 deg₀ < c (n + 1)`:
Condition 3(b) of Theorem 1 fails. -/
theorem gap_sequence :
    Tendsto (fun n : ℕ => cutNorm (fun i j : Fin (n + 1) =>
        (1 : ℝ)⁻¹ * adj (isolate (complete (Fin (n + 1))) 0) i j - 1)) atTop (𝓝 0)
      ∧ (∀ n : ℕ, ((isolate (complete (Fin (n + 1))) 0).N 0).card = 0)
      ∧ ∀ c : ℝ, 0 < c →
          ∀ᶠ n : ℕ in atTop, (isolate (complete (Fin (n + 1))) 0).degC 0 < c * ((n : ℝ) + 1) := by
  have hiso : ∀ n : ℕ, ((isolate (complete (Fin (n + 1))) 0).N 0).card = 0 := fun n => by
    simp [isolate]
  refine ⟨?_, hiso, fun c hc => ?_⟩
  · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine perturb_tendsto (ι := fun n => Fin (n + 1)) (fun n => complete (Fin (n + 1)))
      (fun n => isolate (complete (Fin (n + 1))) 0) (fun _ _ _ => 1) (fun _ => 1)
      (fun _ => one_pos) ?_ ?_
    · refine squeeze_zero (fun n => cutNorm_nonneg _) (fun n => ?_) hlim
      have h := cutNorm_complete_sub_one (U := Fin (n + 1))
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
      simpa only [inv_one, one_mul] using h
    · refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
      rw [numDiff_isolate_complete, Fintype.card_fin, Nat.add_sub_cancel, mul_one]
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      push_cast
      rw [div_le_div_iff₀ (by positivity) hn]
      nlinarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hd : (isolate (complete (Fin (n + 1))) 0).degC 0 = 1 := by
      simp [Graph.degC, hiso n]
    rw [hd]
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 < c * N := by rwa [div_lt_iff₀' hc] at hN
    nlinarith

/-- The [half graph](goal) `Hₙ(i, j) = 1{i ≠ j} 1{i + j > n}` on [`n` units](hyp:n), with units
`1, …, n` stored as `0, …, n − 1`. -/
def halfGraph (n : ℕ) : Graph (Fin n) where
  N i := univ.filter (fun j => j ≠ i ∧ n < (i : ℕ) + (j : ℕ) + 2)
  symm i j := by simp [eq_comm, Nat.add_comm (i : ℕ)]
  irrefl i := by simp

/-- **The half graph violates Condition 3(b).** With `n ≥ 2` units, unit `1` has exactly one
neighbor (unit `n`), so `minᵢ dᵢ = 1`, not `Ω(n)`. -/
theorem halfGraph_first (n : ℕ) : ((halfGraph (n + 2)).N 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Fin.last (n + 1), ?_⟩
  ext j
  have hj := j.isLt
  simp only [halfGraph]
  rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
  simp only [Finset.mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

/-- In the half graph, unit `n` is linked to every other unit. -/
theorem halfGraph_last (n : ℕ) : ((halfGraph (n + 1)).N (Fin.last n)).card = n := by
  have h : (halfGraph (n + 1)).N (Fin.last n) = univ.erase (Fin.last n) := by
    ext j
    have hj := j.isLt
    simp only [halfGraph]
    rw [Finset.mem_filter, Finset.mem_erase]
    simp only [Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff, Fin.val_last]
    omega
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- The half graph is Lemma 2's construction from the graphon `1{u ≠ v} 1{u + v > 1}`. -/
theorem graphonMatrix_half (n : ℕ) (i j : Fin n) :
    graphonMatrix (fun u v => if u ≠ v ∧ 1 < u + v then 1 else 0) n i j
      = adj (halfGraph n) i j := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i
  unfold graphonMatrix adj halfGraph
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  congr 1
  apply propext
  rw [← add_div, one_lt_div hn, Ne, div_left_inj₀ hn.ne', Ne, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    have : ((n : ℕ) : ℝ) < (((i : ℕ) + (j : ℕ) + 2 : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ?_, ?_⟩
    · have : (i : ℕ) + 1 = (j : ℕ) + 1 := by exact_mod_cast h
      omega
    · have : ((n : ℕ) : ℝ) < (((i : ℕ) + (j : ℕ) + 2 : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this ⊢; linarith

end ParkWager

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ParkWager

@[deprecated (since := "2026-12-13")] alias lemma2Matrix_half := graphonMatrix_half

end ExperimentLib.ParkWager
