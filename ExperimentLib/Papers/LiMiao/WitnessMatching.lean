/-
JRN-670: non-vacuity witnesses for the limits of Theorems 5 and 6 and of Section 4 of
arXiv:2505.20780v2 at the corrected scale `n/max_b d₂(b)`
(`tendsto_Pr_varHat_dev_ge_of_balance`, `tendsto_Pr_varHatAdj_le_var_sub_of_balance`,
`tendsto_Pr_varHat_le_var_sub_of_nonneg`).

The population: a perfect matching on `2(n + 1)` units, `Fin (n + 1) × Bool`, where `(k, b)` is
matched with `(k, !b)`. Every matched pair has outcome `1` in both directions under every
assignment and all other pairs have outcome `0`; probabilities are `1/2`. Every counterfactual
degree is `1`, so `d₂(b) = d_∞(b) = 1`, the corrected scale is the number of units, and the left
side of Assumption 5 is `(2(n + 1))^{-1/2}`.

`LiMiaoCounterexamples.lean` reuses `partner` for the counterexample to Theorem 5's printed scale.
-/
module

public import ExperimentLib.Papers.LiMiao.LiMiaoVarianceBound

@[expose] public section

open scoped BigOperators
open Finset Filter Topology
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Witness
namespace Dyadic

open ExperimentLib.Dyadic

variable {m : ℕ}

/-- The [partner of a unit in the matching](goal): `(k, b) ↦ (k, !b)`. -/
def partner (i : Fin m × Bool) : Fin m × Bool := (i.1, !i.2)

lemma partner_ne (i : Fin m × Bool) : partner i ≠ i := by
  rcases i with ⟨k, b⟩; cases b <;> simp [partner]

lemma eq_partner_comm (i j : Fin m × Bool) : j = partner i ↔ i = partner j := by
  rcases i with ⟨k, b⟩; rcases j with ⟨l, c⟩
  cases b <;> cases c <;> simp [partner, eq_comm]

/-- [Outcome `1` on matched pairs, `0` elsewhere](goal). -/
noncomputable def matchY : PairOut (Fin m × Bool) := fun i j _ _ => if j = partner i then 1 else 0

lemma nbrD_matchY (i : Fin m × Bool) (b : Bool) : nbrD (matchY (m := m)) i b = 1 := by
  classical
  unfold nbrD
  rw [Finset.card_eq_one]
  refine ⟨partner i, Finset.ext fun j => ?_⟩
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  simp only [matchY, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨-, h | h⟩
    · by_contra hj; exact h (if_neg hj)
    · by_contra hj; exact h (if_neg fun h' => hj ((eq_partner_comm i j).mpr h'))
  · rintro rfl; exact ⟨partner_ne i, Or.inl (by rw [if_pos rfl]; norm_num)⟩

lemma sqDeg_matchY [NeZero m] (b : Bool) : sqDeg (matchY (m := m)) b = 1 := by
  unfold sqDeg
  simp only [nbrD_matchY, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have : (Fintype.card (Fin m × Bool) : ℝ) ≠ 0 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast
    exact mul_ne_zero (NeZero.ne _ |> Nat.cast_ne_zero.mpr) two_ne_zero
  field_simp

lemma half_pos'' : ∀ _ : Fin m × Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
lemma half_lt_one'' : ∀ _ : Fin m × Bool, (1 / 2 : ℝ) < 1 := fun _ => by norm_num

/-- [Assumption 5 on the matching of `2(n + 1)` units](goal): its left side is
`(2(n + 1))^{-1/2}`. -/
lemma tendsto_varBalance_matchY :
    Tendsto (fun n => varBalance (matchY (m := n + 1))) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, varBalance (matchY (m := n + 1)) = (Real.sqrt (2 * ((n : ℝ) + 1)))⁻¹ :=
    fun n => by
      have hd : ∀ b, maxDeg (matchY (m := n + 1)) b = 1 := fun b => by
        unfold maxDeg
        simp only [nbrD_matchY]
        exact Finset.sup_const univ_nonempty 1
      have hN : (Fintype.card (Fin (n + 1) × Bool) : ℝ) = 2 * ((n : ℝ) + 1) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
      unfold varBalance
      rw [hd, hd, sqDeg_matchY, sqDeg_matchY, hN, Real.sqrt_one, Nat.cast_one, div_one, max_self,
        one_div]
  simp only [h]
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
  exact Tendsto.const_mul_atTop two_pos
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

lemma abs_matchY_le (i j : Fin m × Bool) (b : Bool) : |matchY i j b b| ≤ 1 := by
  unfold matchY; split_ifs <;> simp

/-- **Witness for Theorem 5 at the corrected scale.** The matching of `2(n + 1)` units meets every
hypothesis of `tendsto_Pr_varHat_dev_ge_of_balance` (`c = 1/2`, `K = 1`), so
[`(n/max_b d₂(b)) (σ̂² − σ² − bias) → 0` in probability](goal). -/
theorem witness_tendsto_Pr_varHat_dev_ge {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos''
        half_lt_one'').Pr (fun z => ε ≤ |corrDegScale (matchY (m := n + 1))
          * (varHat (fun _ => 1 / 2) (matchY (m := n + 1)) z
          - (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
              (pairHTb (fun _ => 1 / 2) (matchY (m := n + 1)))
              - biasVarHat (matchY (m := n + 1)))|))
      atTop (𝓝 0) :=
  tendsto_Pr_varHat_dev_ge_of_balance (U := fun n => Fin (n + 1) × Bool) (fun n _ => 1 / 2)
    (fun n => half_pos'') (fun n => half_lt_one'') (1 / 2) (by norm_num) (fun _ _ => le_refl _)
    (fun _ _ => by norm_num) (fun n => matchY (m := n + 1)) 1 (fun _ => abs_matchY_le)
    tendsto_varBalance_matchY hε

/-- **Witness for Theorem 6, corrected.** On the same matching with `Δ = 1 = d_∞`,
[`Pr{(n/max_b d₂(b)) (σ̂²(Δ) − σ²) ≤ −ε} → 0`](goal), by
`tendsto_Pr_varHatAdj_le_var_sub_of_balance`. -/
theorem witness_tendsto_Pr_varHatAdj {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos''
        half_lt_one'').Pr (fun z => corrDegScale (matchY (m := n + 1))
          * (varHatAdj (fun _ => 1 / 2) 1 (matchY (m := n + 1)) z
          - (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
              (pairHTb (fun _ => 1 / 2) (matchY (m := n + 1)))) ≤ -ε))
      atTop (𝓝 0) :=
  tendsto_Pr_varHatAdj_le_var_sub_of_balance (U := fun n => Fin (n + 1) × Bool)
    (fun n _ => 1 / 2) (fun n => half_pos'') (fun n => half_lt_one'') (1 / 2) (by norm_num)
    (fun _ _ => le_refl _) (fun _ _ => by norm_num) (fun n => matchY (m := n + 1)) 1
    (fun _ => abs_matchY_le) tendsto_varBalance_matchY (fun _ => 1)
    (fun n i b => by rw [nbrD_matchY]; norm_num) hε

/-- **Witness for Section 4, nonnegative effects.** Every pair effect on the matching is `0 ≥ 0`, so
[`Pr{(n/max_b d₂(b)) (σ̂² − σ²) ≤ −ε} → 0`](goal), by
`tendsto_Pr_varHat_le_var_sub_of_nonneg`. -/
theorem witness_tendsto_Pr_varHat_of_nonneg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos''
        half_lt_one'').Pr (fun z => corrDegScale (matchY (m := n + 1))
          * (varHat (fun _ => 1 / 2) (matchY (m := n + 1)) z
          - (bd (fun _ : Fin (n + 1) × Bool => (1 / 2 : ℝ)) half_pos'' half_lt_one'').Var
              (pairHTb (fun _ => 1 / 2) (matchY (m := n + 1)))) ≤ -ε))
      atTop (𝓝 0) :=
  tendsto_Pr_varHat_le_var_sub_of_nonneg (U := fun n => Fin (n + 1) × Bool) (fun n _ => 1 / 2)
    (fun n => half_pos'') (fun n => half_lt_one'') (1 / 2) (by norm_num) (fun _ _ => le_refl _)
    (fun _ _ => by norm_num) (fun n => matchY (m := n + 1)) 1 (fun _ => abs_matchY_le)
    tendsto_varBalance_matchY (fun n i j _ => by simp [pairTau, matchY]) hε

end Dyadic
end Witness
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Witness.Dyadic

@[deprecated (since := "2026-12-13")]
alias witness_theorem5_tendsto := witness_tendsto_Pr_varHat_dev_ge
@[deprecated (since := "2026-12-13")] alias witness_theorem6_tendsto := witness_tendsto_Pr_varHatAdj

end ExperimentLib.Witness.Dyadic
