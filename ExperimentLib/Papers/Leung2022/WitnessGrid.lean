/-
Vacuity sweep (M13, Theorem 1): the hypotheses of `expHat_bias_var_le` have a model with
interference. See `docs/notes/vacuity-sweep.md`.

The model has `n` units at the integer points `(i, 0)` of the plane (`ρ₀ = 1`, as in
`Witness/LeungSuperpop.lean`), grid cells of side `2r = 2`, and outcomes `Yᵢ(d) = 1[d_{σ(i)}]`:
each unit responds only to the treatment of its neighbour `σ(i) = i ± 1` (`nbr`), at distance
at most one. Assumption 3 holds with `ψ(s) = 1[s < 1]` (`Ψ₀ = 1`), and
`∑ₛ (s + 1) ψ(s/6) = 1 + ⋯ + 6 = 21`. The same model witnesses Step 1 of Theorem 3 on the grid
(`var_sum_remZ_grid_le_witness`), which shares Theorem 1's hypotheses.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungGrid
public import ExperimentLib.Papers.Leung2022.LeungGridCLT
public import ExperimentLib.Papers.Leung2022.WitnessSuperpop
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Leung

namespace ExperimentLib.Witness.LeungGrid

open ExperimentLib.Witness.LeungSuperpop (posS hsep_s dist_posS αS αS_nonneg αS_anti)

/-- The [neighbour](goal) `i + 1` of [unit `i`](hyp:i), or `i − 1` for the last unit. -/
def nbr (n : ℕ) (i : Fin n) : Fin n :=
  if h : (i : ℕ) + 1 < n then ⟨i + 1, h⟩ else ⟨(i : ℕ) - 1, by omega⟩

/-- The [outcome](goal) `Yᵢ(d) = 1[d_{σ(i)}]`: pure interference from the neighbour. -/
noncomputable def nbrμ (n : ℕ) (i : Fin n) (d : Fin n → Bool) : ℝ := if d (nbr n i) then 1 else 0

lemma dist_nbr_le (n : ℕ) (i : Fin n) : dist (posS n i) (posS n (nbr n i)) ≤ 1 := by
  rw [dist_posS]
  unfold nbr
  split_ifs with h
  · simp
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · simp [h0]
    · have : ((((i : ℕ) - 1 : ℕ)) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub h0]; simp
      simp only [this]
      norm_num

lemma hψ_nbr (n : ℕ) (i : Fin n) (s : ℝ) (d d' : Fin n → Bool)
    (h : ∀ j ∈ ballU (posS n) i s, d j = d' j) : |nbrμ n i d - nbrμ n i d'| ≤ αS s := by
  unfold αS
  split_ifs with hs
  · unfold nbrμ; split_ifs <;> norm_num
  · have hmem : nbr n i ∈ ballU (posS n) i s := by
      simp only [ballU, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dist_nbr_le n i).trans (not_lt.mp hs)
    unfold nbrμ
    rw [h _ hmem, sub_self, abs_zero]

lemma hY_nbr (n : ℕ) (k : Fin n) (d : Fin n → Bool) : |nbrμ n k d| ≤ 1 := by
  unfold nbrμ; split_ifs <;> norm_num

lemma αS_le_one (s : ℝ) : αS s ≤ 1 := by unfold αS; split_ifs <;> norm_num

/-- `∑ₛ (s + 1) ψ(s/6) ≤ 21` for `ψ(s) = 1[s < 1]`. -/
lemma hS_nbr (N : ℕ) : ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * αS (s / 6) ≤ 21 := by
  have e : ∀ s : ℕ, ((s : ℝ) + 1) * αS (s / 6) = if s < 6 then (s : ℝ) + 1 else 0 := fun s => by
    unfold αS
    have : (s : ℝ) / 6 < 1 ↔ s < 6 := by
      rw [div_lt_one (by norm_num)]; exact_mod_cast Iff.rfl
    by_cases hs : s < 6
    · rw [if_pos (this.mpr hs), if_pos hs, mul_one]
    · rw [if_neg (fun h => hs (this.mp h)), if_neg hs, mul_zero]
  simp only [e]
  rw [← Finset.sum_filter]
  calc ∑ s ∈ (Finset.range N).filter (· < 6), ((s : ℝ) + 1)
      ≤ ∑ s ∈ Finset.range 6, ((s : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
          (fun s _ _ => by positivity)
    _ = 21 := by simp [Finset.sum_range_succ]; norm_num

/-- **`expHat_bias_var_le` is not vacuous**, with interference: `n` units on the integer line,
cells of side `2`, `Yᵢ(d) = 1[d_{σ(i)}]`, `ψ(s) = 1[s < 1]`, for every [`p ∈ (0, 1)`](hyp:hp0,hp1). -/
theorem expHat_bias_var_le_witness (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    let D := design (C := cells 1 (posS n)) p hp0.le hp1.le
    |D.E (expHat p (gridClus 1 (posS n)) (gridΓ 1 (posS n)) (nbrμ n)) - gate (nbrμ n)|
        ≤ 2 * αS (1 / 2) ∧
      D.Var (expHat p (gridClus 1 (posS n)) (gridΓ 1 (posS n)) (nbrμ n))
        ≤ (1 / (Fintype.card (Fin n) : ℝ)) * (2 * (W * 1) ^ 2 * (2 * (3 * 1) / 1 + 1) ^ 2
          + 2 * W ^ 2 * (2 * 1 + 1) * (4 * (1 / 1 + 1) * (2 / 1 + 1) * 21)) :=
  expHat_bias_var_le one_pos 1 one_pos (posS n) (hsep_s n) p hp0 hp1 (nbrμ n) 1 zero_le_one
    (hY_nbr n) αS 1 αS_nonneg αS_le_one αS_anti (hψ_nbr n) 21 hS_nbr

/-- **`var_sum_remZ_grid_le` is not vacuous**: the model of `expHat_bias_var_le_witness`, for any
[`p ∈ (0, 1)`](hyp:hp0,hp1) and [scale `k`](hyp:k). -/
theorem var_sum_remZ_grid_le_witness (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℝ) :
    let W := 1 / p ^ 4 + 1 / (1 - p) ^ 4
    (design (C := cells 1 (posS n)) p hp0.le hp1.le).Var
        (fun z => k * ∑ i, remZ p hp0 hp1 (gridClus 1 (posS n)) (gridΓ 1 (posS n)) (nbrμ n) i z)
      ≤ k ^ 2 * (Fintype.card (Fin n) : ℝ) * (2 * (W * αS (1 / 2)) ^ 2 * (2 * (3 * 1) / 1 + 1) ^ 2
          + 6 * W ^ 2 * 1 * (4 * (1 / 1 + 1) * (2 / 1 + 1) * 21)) :=
  var_sum_remZ_grid_le one_pos 1 one_pos (posS n) (hsep_s n) p hp0 hp1 (nbrμ n) αS 1 αS_nonneg
    αS_le_one αS_anti (hψ_nbr n) 21 hS_nbr k

end ExperimentLib.Witness.LeungGrid

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.LeungGrid

@[deprecated (since := "2026-12-13")] alias leung_theorem1_witness := expHat_bias_var_le_witness
@[deprecated (since := "2026-12-13")] alias step1_grid_le_witness := var_sum_remZ_grid_le_witness

end ExperimentLib.Witness.LeungGrid
