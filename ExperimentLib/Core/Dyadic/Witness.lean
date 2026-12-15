/-
Vacuity sweep for outcomes on ordered pairs (paper-independent): the main theorems of `Dyadic.lean`,
`DyadicWeights.lean` and `DyadicVariance.lean` applied to concrete models with every hypothesis
discharged and, where the statement is a number, a nonzero one. The witnesses for Deng et al.'s and
Li & Miao's own theorems are in `Papers/DengLi/Witness.lean` and `Papers/LiMiao/WitnessDyadic.lean`;
they reuse the model here.

The main model has three units and `Y_ij = 1 + z_i + 2 z_j + 3 z_i z_j` on every ordered pair
(`Y3`), so `τ = 12` and `I = 6`, with `p = (1/4, 1/2, 1/2)` (`p3`) or a common `p`, and clusters
`{0, 1} | {2}` (`clus3`). Each number was checked by exact enumeration
(`tests/test_exact_dyadic.py::test_lean_witness_values`).
-/
module

public import ExperimentLib.Core.Dyadic.LinearPair
public import ExperimentLib.Core.Dyadic.DyadicWeights
public import ExperimentLib.Core.Dyadic.DyadicVariance
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.Dyadic

open ExperimentLib.Dyadic

/-- The [model](goal) `Y_ij = 1 + z_i + 2 z_j + 3 z_i z_j`. -/
noncomputable def Y3 : PairOut (Fin 3) :=
  linPair (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 3)

/-- The [treatment probabilities](goal) `(1/4, 1/2, 1/2)`. -/
noncomputable def p3 (i : Fin 3) : ℝ := if i = 0 then 1 / 4 else 1 / 2

lemma p3_pos : ∀ i, 0 < p3 i := fun i => by unfold p3; split_ifs <;> norm_num

lemma p3_lt_one : ∀ i, p3 i < 1 := fun i => by unfold p3; split_ifs <;> norm_num

/-- The [clustering](goal) `{0, 1} | {2}`. -/
def clus3 (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0

/-- Evaluation of a sum over pairs of three units. -/
lemma pairMean_three (f : Fin 3 → Fin 3 → ℝ) :
    pairMean f = (1 / 3) * ((f 0 1 + f 0 2) + (f 1 0 + f 1 2) + (f 2 0 + f 2 1)) := by
  unfold pairMean
  simp only [sum_erase_ite, Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

lemma Y3_eff (i j : Fin 3) : sndEff Y3 i j = 1 ∧ rcvEff Y3 i j = 2 ∧ inter Y3 i j = 3
    ∧ pairTau Y3 i j = 6 := by
  refine ⟨sndEff_linPair _ _ _ _ i j, rcvEff_linPair _ _ _ _ i j, inter_linPair _ _ _ _ i j, ?_⟩
  rw [pairTau_eq]
  simp only [Y3, sndEff_linPair, rcvEff_linPair, inter_linPair]
  norm_num

lemma Y3_totals : tauP Y3 = 12 ∧ interP Y3 = 6 ∧ sndP Y3 = 2 ∧ rcvP Y3 = 4
    ∧ interIn clus3 Y3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tauP, pairMean_three]; simp only [(Y3_eff _ _).2.2.2]; norm_num
  · rw [interP, pairMean_three]; simp only [(Y3_eff _ _).2.2.1]; norm_num
  · rw [sndP, pairMean_three]; simp only [(Y3_eff _ _).1]; norm_num
  · rw [rcvP, pairMean_three]; simp only [(Y3_eff _ _).2.1]; norm_num
  · rw [interIn, pairMean_three]; simp only [(Y3_eff _ _).2.2.1]; norm_num [clus3, Fin.ext_iff]

/-! ### Expectations and identity -/

/-- **`E_recvHT`, `E_sentHT`, `E_sumHT` are not vacuous**: [the received contrast has mean `13/2`,
the sent contrast `9/2` and the sum `11`, one less than `τ = 12`](goal). -/
theorem contrasts_witness :
    (bd p3 p3_pos p3_lt_one).E (recvHT p3 (fun i => 1 - p3 i) Y3) = 13 / 2
    ∧ (bd p3 p3_pos p3_lt_one).E (sentHT p3 (fun i => 1 - p3 i) Y3) = 9 / 2
    ∧ (bd p3 p3_pos p3_lt_one).E (sumHT p3 (fun i => 1 - p3 i) Y3) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [E_recvHT, pairMean_three]
    simp only [(Y3_eff _ _).2.1, (Y3_eff _ _).2.2.1]
    norm_num [p3, Fin.ext_iff]
  · rw [E_sentHT, pairMean_three]
    simp only [(Y3_eff _ _).1, (Y3_eff _ _).2.2.1]
    norm_num [p3, Fin.ext_iff]
  · rw [E_sumHT, pairMean_three, Y3_totals.1]
    simp only [(Y3_eff _ _).2.2.1]
    norm_num [p3, Fin.ext_iff]

/-- **The M22 route is not vacuous**: at `p = 1/4` [the sum has mean
`f′(1/4) = 12 − 6/2 = 9`](goal). -/
theorem E_sumHT_eq_deriv_witness :
    (bdc (1 / 4) (by norm_num) (by norm_num)).E (sumHT (fun _ => 1 / 4) (fun _ => 1 - 1 / 4) Y3)
      = deriv (fun s => bernPoly (fun _ : Fin 3 => s) (meanOutcome (recv Y3))) (1 / 4)
    ∧ deriv (fun s => bernPoly (fun _ : Fin 3 => s) (meanOutcome (recv Y3))) (1 / 4) = 9 := by
  refine ⟨E_sumHT_eq_deriv Y3 (1 / 4) (by norm_num) (by norm_num), ?_⟩
  rw [deriv_bernPoly_mean_recv, Y3_totals.1, Y3_totals.2.1]
  norm_num

/-- **`E_pairHT_bernoulli` is not vacuous**: [the pair estimator's mean is `12`](goal). -/
theorem E_pairHT_bernoulli_witness : (bd p3 p3_pos p3_lt_one).E (pairHTb p3 Y3) = 12 := by
  rw [E_pairHT_bernoulli, Y3_totals.1]

/-- **The identity on one assignment.** With `p = 1/4` and units 0 and 1 treated, [both sides are
`2 · 7 · 16/3 = 224/3`](goal). -/
theorem identity_witness :
    recvHT (fun _ => 1 / 4) (fun _ => 1 - 1 / 4) Y3 (fun i => decide (i ≠ 2))
      + sentHT (fun _ => 1 / 4) (fun _ => 1 - 1 / 4) Y3 (fun i => decide (i ≠ 2))
      - (2 * (1 / 4) - 1) * interHT (fun _ => 1 / 4) (fun _ _ => 1) Y3 (fun i => decide (i ≠ 2))
      = 224 / 3 := by
  rw [sumHT_sub_interHT_common (1 / 4) (by norm_num) (by norm_num)]
  simp only [sum_erase_ite, Fin.sum_univ_three]
  norm_num [bothT, bothC, treatInd, Y3, linPair, Fin.ext_iff]

/-! ### Unit-level weights -/

/-- **`completeRandomization_unbiased` is not vacuous**: two of four units treated, [weights `1/3`,
unbiased for every outcome](goal). It is also an instance of `sumHT_unbiased_iff_of_mixed` with
`c = 1/3`. -/
theorem completeRandomization_witness (Y : PairOut (Fin 4)) :
    (crUnits (U := Fin 4) 2 (by simp)).E (sumHT (fun _ => 1 / 3) (fun _ => 1 / 3) Y) = tauP Y := by
  have h := completeRandomization_unbiased (U := Fin 4) 2 (by simp) le_rfl Y
  have e : ((Fintype.card (Fin 4) : ℝ) - 2) / (2 * ((Fintype.card (Fin 4) : ℝ) - 1)) = 1 / 3 := by
    norm_num
  rw [e] at h
  exact h

/-! ### Variance -/

lemma Y3_pairS (i j : Fin 3) : pairS Y3 i j true = 14 ∧ pairS Y3 i j false = 2
    ∧ pairT Y3 i j = 12 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [pairT, pairS, Y3, linPair]

/-- **`var_pairHTb` is not vacuous**: [`Var(τ̂_HT) = σ²_HT = 5840/9`](goal) at
`p = (1/4, 1/2, 1/2)`. -/
theorem var_pairHTb_witness :
    (bd p3 p3_pos p3_lt_one).Var (pairHTb p3 Y3) = sigma2 p3 Y3 ∧ sigma2 p3 Y3 = 5840 / 9 := by
  refine ⟨var_pairHTb p3 p3_pos p3_lt_one Y3, ?_⟩
  rw [← var_pairHTb p3 p3_pos p3_lt_one, var_pairHTb_hoeffding]
  simp only [mainCoef, prodCoef, (Y3_pairS _ _).1, (Y3_pairS _ _).2.1, sum_erase_ite,
    Fin.sum_univ_three]
  norm_num [p3, Fin.ext_iff]

/-- **`bias_varHat` is not vacuous**: [the plug-in estimator overstates the variance by 144](goal).
-/
theorem bias_varHat_witness :
    (bd p3 p3_pos p3_lt_one).E (varHat p3 Y3) - (bd p3 p3_pos p3_lt_one).Var (pairHTb p3 Y3)
      = 144 := by
  rw [bias_varHat_total]
  simp only [(Y3_pairS _ _).2.2, sum_erase_ite, Fin.sum_univ_three]
  norm_num [Fin.ext_iff]

end ExperimentLib.Witness.Dyadic
