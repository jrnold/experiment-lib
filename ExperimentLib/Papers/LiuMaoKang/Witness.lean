module

/-
Vacuity checks for `ExperimentLib.LiuMaoKang`: Theorem 1 and Example 2 applied to
concrete two-member markets with every hypothesis discharged.
-/
public import ExperimentLib.Papers.LiuMaoKang.Design
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

open Finset

@[expose] public section

namespace ExperimentLib.LiuMaoKang.Witness

/-- The two singletons are the 1-subsets of two members. -/
theorem powersetCard_one_fin2 :
    (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide

/-- Full-market outcomes on two members: 2 per member when all are treated, 1 under control. -/
def Y2 : Bool → Fin 2 → ℝ := fun w _ => if w then 2 else 1

/-- Restricted-campaign outcomes that depend on the bucket: restricted to member 0 alone the
campaign delivers 3 (treated) or 0 (control), to member 1 alone 1 or 2, and on the whole market
it matches `Y2`. -/
def Yr2 : Bool → Finset (Fin 2) → Fin 2 → ℝ := fun w S _ =>
  if S = {0} then (if w then 3 else 0) else if S = {1} then (if w then 1 else 2)
  else (if w then 2 else 1)

/-- `Yr2` genuinely depends on the bucket: member 0's treated outcome differs alone and in the
full market. -/
theorem Yr2_depends : Yr2 true {0} 0 ≠ Yr2 true univ 0 := by
  have : (univ : Finset (Fin 2)) ≠ {0} := by decide
  have h1 : (univ : Finset (Fin 2)) ≠ {1} := by decide
  simp [Yr2, this, h1]

/-- Assumption 3 holds for `Y2`, `Yr2` at `K = 1`. -/
theorem stable_Yr2 : StableSystem Y2 Yr2 1 := by
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  intro w
  unfold avgSub
  rw [powersetCard_one_fin2, sum_pair h01]
  cases w <;> norm_num [Yr2, Y2, h01.symm]

/-- **Theorem 1 witness.** On two members split one and one, with restricted outcomes that
depend on the bucket, the budget-split estimator has mean `τ = 2` for every `p` (general form)
and for `p = 1/2` (the paper's form). -/
theorem witness_expBS (p : ℝ) :
    expBS Yr2 1 p = 2 ∧ expBS Yr2 1 (1 / 2) = 2 := by
  have hτ : tau Y2 = 2 := by simp [tau, Y2]; norm_num
  refine ⟨?_, ?_⟩
  · rw [expBS_eq_tau Y2 Yr2 (by norm_num) (by simp) stable_Yr2 (by simpa using stable_Yr2) p, hτ]
  · rw [expBS_eq_tau_half Y2 Yr2 (by simp) (by norm_num) stable_Yr2, hτ]

/-- Outcomes with diminishing returns on two members: treated `3 − k`, control `1 − k`, with
`k` the number of other members treated. -/
def Yc2 : Bool → ℕ → Fin 2 → ℝ := fun w k _ => if w then 3 - k else 1 - k

/-- **Example 2 witness.** On two members with one treated, the chain (2.4) holds, and the naive
estimator overestimates the global effect `τ = 2` by `4`. -/
theorem witness_naive :
    tauC Yc2 < expNaive Yc2 1 ∧ expNaive Yc2 1 - tauC Yc2 = 4 := by
  have hT : ∀ i, StrictAntiOn (fun k => Yc2 true k i) (Set.Iic (Fintype.card (Fin 2) - 1)) :=
    fun i a _ b _ hab => by
      simp only [Yc2, ↓reduceIte]
      have : (a : ℝ) < b := by exact_mod_cast hab
      linarith
  have hC : ∀ i, StrictAntiOn (fun k => Yc2 false k i) (Set.Iic (Fintype.card (Fin 2) - 1)) :=
    fun i a _ b _ hab => by
      simp only [Yc2, Bool.false_eq_true, ↓reduceIte]
      have : (a : ℝ) < b := by exact_mod_cast hab
      linarith
  refine ⟨tauC_lt_expNaive_of_chain Yc2 le_rfl (by simp) hT hC, ?_⟩
  rw [expNaive_sub_tauC Yc2 le_rfl (by simp)]
  simp [Yc2]
  norm_num

end ExperimentLib.LiuMaoKang.Witness
