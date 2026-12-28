/-
Check of `TwoArmInterference.lean` on two units, each its own cluster, whose outcome is the other
unit's treatment (`B1 = B0`, `p = 1/2`). The Horvitz–Thompson estimate is `0, 2, −1, −1` over the
four assignments, so its variance is `3/2`. The no-interference formula at `Y(1) = 1`, `Y(0) = 0`
gives `1/2`, so the pair term is not vacuous.
-/
module

public import ExperimentLib.Results.TwoArmInterference
@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.TwoArmInterference

/-- Each unit is affected by the other one. -/
noncomputable def swap (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem var_swap :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
      (tauHat (1 / 2) id (linTwoArm (fun _ => 0) (fun _ => 0) swap swap)) = 3 / 2 := by
  rw [var_linTwoArm id (1 / 2) _ _ swap swap (by norm_num) (by norm_num)]
  simp [Fin.sum_univ_two, offSum, pairAgg, pairWeight, levelTotal, effectSpill, clusterTotal,
    armMean1, armMean0, cutIn, cutOut, swap, Finset.sum_filter]
  norm_num

theorem var_swap_noInterference :
    (design (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
      (tauHat (1 / 2) id (noInterference (fun _ => 1) (fun _ => 0))) = 1 / 2 := by
  rw [var_tauHat_noInterference id (1 / 2) (by norm_num) (by norm_num)]
  simp [clusterTotal, Finset.filter_eq']
  norm_num

/-- `var_linTwoArm_half` on this model: the pair term is the gap, `3/2 − 1/2 = 1`. -/
theorem pairTerm_swap :
    (1 / (Fintype.card (Fin 2) : ℝ)) ^ 2 * (1 / 32 * offSum (fun k l =>
      (pairAgg id (pairWeight (1 / 2) swap swap) k l
        + pairAgg id (pairWeight (1 / 2) swap swap) l k) ^ 2) univ) = 1 := by
  have h := var_linTwoArm_half (C := Fin 2) (id : Fin 2 → Fin 2) (fun _ => 0) (fun _ => 0) swap
  have h1 : (fun i => linTwoArm (fun _ => 0) (fun _ => 0) swap swap i (fun _ => true))
      = fun _ : Fin 2 => (1 : ℝ) := by
    funext i; fin_cases i <;> simp [linTwoArm, swap]
  have h0 : (fun i => linTwoArm (fun _ => 0) (fun _ => 0) swap swap i (fun _ => false))
      = fun _ : Fin 2 => (0 : ℝ) := by
    funext i; simp [linTwoArm]
  rw [h1, h0, var_swap, var_swap_noInterference] at h
  linarith

end ExperimentLib.Witness.TwoArmInterference
