/-
M29 vacuity sweep for Li & Miao: Theorems 1(ii), 2(i) and 6 and the degree bound of §4, on the
three-unit model `Y3` of `Core/Dyadic/Witness.lean` and the four-unit ring of `LiMiaoDyadic.lean`.
-/
module

public import ExperimentLib.Core.Dyadic.Witness
public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Witness.Dyadic

open ExperimentLib.Dyadic

/-- **`sumHT_unbiased_iff_half` is not vacuous, in both directions**: three fair coins with
weights `1/2` [are unbiased for every outcome](goal), and with `p = 1/4` [no weights
are](goal). -/
theorem sumHT_unbiased_iff_half_witness :
    (∀ Y : PairOut (Fin 3), (bd (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)).E
        (sumHT (fun _ => 1 / 2) (fun _ => 1 / 2) Y) = tauP Y)
    ∧ ∀ a b : Fin 3 → ℝ, ¬ ∀ Y : PairOut (Fin 3),
        (bd (fun _ => 1 / 4) (fun _ => by norm_num) (fun _ => by norm_num)).E (sumHT a b Y)
          = tauP Y := by
  refine ⟨(sumHT_unbiased_iff_half _ _ _ (by simp) _ _).mpr fun _ => ⟨rfl, rfl, rfl⟩,
    fun a b h => ?_⟩
  have := ((sumHT_unbiased_iff_half _ _ _ (by simp) a b).mp h 0).1
  norm_num at this

/-- **`E_pairHT_crUnits_eq_tauP` is not vacuous**: two of four units treated, [pair probabilities
`1/6`](goal). -/
theorem E_pairHT_crUnits_eq_tauP_witness (Y : PairOut (Fin 4)) :
    (crUnits (U := Fin 4) 2 (by simp)).E (pairHT (fun _ _ => 1 / 6) (fun _ _ => 1 / 6) Y)
      = tauP Y := by
  have h := E_pairHT_crUnits_eq_tauP (U := Fin 4) 2 (by simp) le_rfl (by simp) Y
  have e1 : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)
      / ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1)) = 1 / 6 := by norm_num
  have e2 : ((Fintype.card (Fin 4) : ℝ) - ((2 : ℕ) : ℝ))
      * ((Fintype.card (Fin 4) : ℝ) - ((2 : ℕ) : ℝ) - 1)
      / ((Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1)) = 1 / 6 := by norm_num
  simp only [e1, e2] at h
  exact h

/-- **`bias_varHatAdj` and `var_pairHTb_le_E_varHatAdj` are not vacuous**: every unit has two
partners, so `Δ = 2` qualifies, and [the adjusted estimator overstates the variance by
`832/3`](goal). -/
theorem varHatAdj_witness :
    (bd p3 p3_pos p3_lt_one).Var (pairHTb p3 Y3) ≤ (bd p3 p3_pos p3_lt_one).E (varHatAdj p3 2 Y3)
    ∧ (bd p3 p3_pos p3_lt_one).E (varHatAdj p3 2 Y3) - (bd p3 p3_pos p3_lt_one).Var (pairHTb p3 Y3)
      = 832 / 3 := by
  constructor
  · refine var_pairHTb_le_E_varHatAdj p3 p3_pos p3_lt_one Y3 2 fun i b => ?_
    have h : nbrD Y3 i b ≤ (univ.erase i).card := Finset.card_filter_le _ _
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  · rw [bias_varHatAdj_total]
    simp only [(Y3_pairS _ _).1, (Y3_pairS _ _).2.1, (Y3_pairS _ _).2.2, sum_erase_ite,
      Fin.sum_univ_three]
    norm_num [Fin.ext_iff]

/-- **`varHatAdj_zero_conservative` is not vacuous**: on the ring with alternating signs, where the
unadjusted estimator has expectation 0 and the variance is `1/4`, [`E σ̂²(0) = 1/2`](goal). -/
theorem varHatAdj_zero_witness :
    coins4.Var (pairHTb (fun _ => 1 / 2) altRing) ≤ coins4.E (varHatAdj (fun _ => 1 / 2) 0 altRing)
    ∧ coins4.E (varHatAdj (fun _ => 1 / 2) 0 altRing) = 1 / 2 := by
  refine ⟨varHatAdj_zero_conservative _ _ _ _ fun i j _ => by simp [altRing, pairS_ring], ?_⟩
  have h : coins4.E (varHatAdj (fun _ => 1 / 2) 0 altRing)
      - coins4.Var (pairHTb (fun _ => 1 / 2) altRing) = 1 / 4 := by
    rw [bias_varHatAdj_total]
    simp only [pairT, altRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four, ring_succ, ring_ne,
      if_true, if_false, true_or, or_true, or_self]
    norm_num
  rw [varHat_anticonservative_witness.1] at h
  linarith

/-- **`lm_dHat_ge` is not vacuous**: every unit has two partners under either arm, so
[`E d̂_∞ ≥ 4`](goal). -/
theorem lm_dHat_witness : 4 ≤ (bd p3 p3_pos p3_lt_one).E (dHat p3 Y3) := by
  have h := lm_dHat_ge p3 p3_pos p3_lt_one Y3 0
  have hd : ∀ b, nbrD Y3 0 b = 2 := fun b => by
    rw [nbrD, Finset.card_filter, sum_erase_ite, Fin.sum_univ_three]
    cases b <;> norm_num [Y3, linPair, Fin.ext_iff]
  rw [hd, hd] at h
  norm_num at h
  exact h

end ExperimentLib.Witness.Dyadic

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Dyadic

@[deprecated (since := "2026-12-13")]
alias lm_theorem1_ii_witness := sumHT_unbiased_iff_half_witness
@[deprecated (since := "2026-12-13")]
alias lm_theorem2_complete_witness := E_pairHT_crUnits_eq_tauP_witness

end ExperimentLib.Witness.Dyadic
