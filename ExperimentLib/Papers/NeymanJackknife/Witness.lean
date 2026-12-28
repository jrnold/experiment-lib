/-
Park & Wager (arXiv:2604.24017v2): non-vacuity witnesses on finite designs.

Concrete instances whose hypotheses hold, for the results named below. `WitnessApplied.lean` has
the witness for Lemma S5, and `WitnessGeneral.lean` those for the theorems on general product
measures.

* `witness_seff_pos`: two fair coins and a uniformly random singleton part have Definition 6's
  `s_eff = 1 > 0` (Lemma 6).
* `witness_joint`: one model (two fair coins, two IPW units with `Nᵢ = {i}`, `pᵢ = qᵢ = 1/2`,
  singleton parts, the drop-and-recompute proxy with `|D_k| = 1 < n = 2`) runs through Theorem 5
  with `s_eff = 1` and a computable proxy, Lemma 12 (bias as printed, and variance) and Prop 15.
  Theorem 11 holds there too (it is Theorem 5 for this product rule).
* `proxyErr_sub_hetero_bounds_ipw2`: Prop 16 on the same model with zero imputations.
* `njVar_eq_nwFactor_mul_vNW_cycle`: Prop 10 on the 6-cycle with `s = M = 1` (`L = n/2`).
* `njVar_eq_halo_edgeless`: Prop S4 on the edgeless graph on two vertices with `r = M = 0`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Main
public import ExperimentLib.Papers.NeymanJackknife.BiasVariance
public import ExperimentLib.Papers.NeymanJackknife.Covariates
public import ExperimentLib.Papers.NeymanJackknife.NeweyWest
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife
namespace Witness


lemma fairCoin_nondeg : ∃ φ : Bool → ℝ, 0 < fairCoin.Var φ := by
  refine ⟨fun b => if b then 1 else 0, ?_⟩
  unfold FiniteDesign.Var FiniteDesign.E fairCoin
  simp only [Fintype.sum_bool, ite_true]
  norm_num

/-- **Lemma 6 is non-vacuous.** For the uniformly random singleton part on two fair coins,
[Definition 6's `s_eff` equals `1`](goal), so `0 < s_eff` and Theorem 5 applies. -/
theorem witness_seff_pos :
    sEff (indepRule (fun _ : Fin 2 => fairCoin) (qParts (id : Fin 2 → Fin 2))
      (qParts_nonneg id) (by
        have := sum_qParts_mul (id : Fin 2 → Fin 2) (fun _ => 1)
        simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
        rw [this]; norm_num)) = 1 := by
  rw [sEff_indepRule _ _ _ _ fun _ => fairCoin_nondeg, sEffIndep_qParts]
  norm_num

/-! ### A joint instance: two coins, two units -/

/-- Two independent fair coins. -/
noncomputable abbrev D2 : ∀ _ : Fin 2, FiniteDesign Bool := fun _ => fairCoin

/-- The singleton-part rule: `S` is `{0}` or `{1}` with probability `1/2` each, independent of
`W`. -/
noncomputable def R2 : SubsetRule (prodDesign D2) :=
  indepRule D2 (qParts (id : Fin 2 → Fin 2)) (qParts_nonneg id) (by
    have := sum_qParts_mul (id : Fin 2 → Fin 2) (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [this]; norm_num)

lemma E_coin (i : Fin 2) (F : Bool → ℝ) :
    (prodDesign D2).E (fun w => F (w i)) = (F true + F false) / 2 := by
  rw [FiniteDesign.E_prod_apply D2 i F]
  show fairCoin.E F = _
  unfold FiniteDesign.E fairCoin
  rw [Fintype.sum_bool]; ring

/-- Unit `i` is treated iff coin `i` is heads (`Tᵢ = 1{Wᵢ}`, `Cᵢ = 1{¬Wᵢ}`), `N_{i,1} = N_{i,0} =
{i}`, `Yᵢ(1) = 1`, `Yᵢ(0) = 0`; so `pᵢ = qᵢ = 1/2` and `ψᵢ = 2 Wᵢ`. -/
noncomputable def ipw2 : IPW D2 (Fin 2) where
  T i w := if w i then 1 else 0
  C i w := if w i then 0 else 1
  N1 i := {i}
  N0 i := {i}
  Y1 _ := 1
  Y0 _ := 0
  T01 i w := by by_cases h : w i <;> simp [h]
  C01 i w := by by_cases h : w i <;> simp [h]
  TC i w := by by_cases h : w i <;> simp [h]
  depT i := by
    rw [dependsOn_iff]; intro w w' h; simp only [h i (by simp)]
  depC i := by
    rw [dependsOn_iff]; intro w w' h; simp only [h i (by simp)]
  p_pos i := by
    rw [E_coin i (fun b => if b then (1 : ℝ) else 0)]; norm_num
  q_pos i := by
    rw [E_coin i (fun b => if b then (0 : ℝ) else 1)]; norm_num

lemma ipw2_N : ipw2.N = fun i => {i} := by
  funext i; simp [IPW.N, ipw2]

lemma ipw2_p (i : Fin 2) : ipw2.p i = 1 / 2 := by
  unfold IPW.p
  refine (E_coin i (fun b => if b then (1 : ℝ) else 0)).trans ?_
  norm_num

lemma ipw2_psi_bound (i : Fin 2) (w : Fin 2 → Bool) : |ipw2.psi i w| ≤ 2 := by
  unfold IPW.psi
  rw [ipw2_p]
  by_cases h : w i <;> simp [ipw2, h]

lemma ipw2_halo (k : Fin 2) : (halo ipw2.N (part (id : Fin 2 → Fin 2) k)).card = 1 := by
  rw [ipw2_N]; fin_cases k <;> decide

/-- **Theorem 5, Lemma 12, Prop 15 and Theorem 11 on one model.** Two fair coins, the IPW
structure `ipw2` (`Nᵢ = {i}`, `pᵢ = qᵢ = 1/2`, `ψᵢ = 2Wᵢ`, `|ψᵢ| ≤ 2`), singleton parts and the
drop-and-recompute proxy (`|D_k| = 1 < n = 2`). Then [`s_eff = 1 > 0` (Lemma 6); Theorem 5 gives
`Var τ̂ ≤ E V̂` with the computable proxy; Lemma 12's bias bound (as printed, `Nᵢ ≠ ∅`) and
variance bound, and Prop 15 in the IPW setting, all hold](goal). -/
theorem witness_joint :
    sEff R2 = 1
    ∧ (prodDesign D2).Var (tauHat ipw2.psi)
        ≤ (prodDesign D2).E (njVar R2 (sEff R2) (tauHat ipw2.psi) (dropProxy ipw2.N ipw2.psi))
    ∧ (0 ≤ (prodDesign D2).E (vHatParts ipw2.N id ipw2.psi)
          - (prodDesign D2).Var (tauHat ipw2.psi) - heteroP D2 ipw2.N id ipw2.psi
        ∧ (prodDesign D2).E (vHatParts ipw2.N id ipw2.psi)
          - (prodDesign D2).Var (tauHat ipw2.psi) - heteroP D2 ipw2.N id ipw2.psi
          ≤ 2 ^ 2 * hStar ipw2.N / (Fintype.card (Fin 2) : ℝ) ^ 2
            * (∑ i, ((nu ipw2.N id i : ℝ) - 1)
              + ∑ k, ((halo ipw2.N (part id k)).card : ℝ) ^ 2
                / ((Fintype.card (Fin 2) : ℝ) - (halo ipw2.N (part id k)).card)))
    ∧ (prodDesign D2).Var (vHatParts ipw2.N id ipw2.psi)
        ≤ 8 * 2 ^ 2 * hStar ipw2.N * ((NStar ipw2.N : ℝ) * nuStar ipw2.N id * dStar ipw2.N id
          / ((Fintype.card (Fin 2) : ℝ) - dStar ipw2.N id) ^ 2)
          * (prodDesign D2).E (vHatParts ipw2.N id ipw2.psi)
    ∧ (0 ≤ oracleUB D2 id (tauHat ipw2.psi) - (prodDesign D2).Var (tauHat ipw2.psi)
        ∧ oracleUB D2 id (tauHat ipw2.psi) - (prodDesign D2).Var (tauHat ipw2.psi)
          ≤ 2 ^ 2 * hStar ipw2.N / (Fintype.card (Fin 2) : ℝ) ^ 2
            * ∑ i, ((nu ipw2.N id i : ℝ) - 1)) := by
  have hs : sEff R2 = 1 := by
    unfold R2
    rw [sEff_indepRule _ _ _ _ fun _ => fairCoin_nondeg, sEffIndep_qParts]
    norm_num
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · exact nj_conservative R2 (by rw [hs]; norm_num) _ _
      (dropProxy_computable ipw2.N ipw2.psi ipw2.dependsOn_psi)
  · exact bias_var_delete_bias_paper D2 ipw2.N id ipw2.psi ipw2.dependsOn_psi 2 ipw2_psi_bound
      ipw2.N_nonempty
  · exact bias_var_delete_var D2 ipw2.N id ipw2.psi ipw2.dependsOn_psi 2 ipw2_psi_bound
      fun k => by rw [ipw2_halo]; norm_num
  · exact ipw2.oracle_bias_prop id 2 ipw2_psi_bound

/-- **Prop 16 on the same model**, with the zero imputations `μ̂ = 0` (so `|ψ̂ᵢₖ| = |ψᵢ| ≤ 2`):
[`0 ≤ PE − H_{P,μ̂} ≤ (4 h_⋆/n²) ∑ᵢ (νᵢ − 1)`](goal). -/
theorem proxyErr_sub_hetero_bounds_ipw2 :
    0 ≤ ipw2.proxyErr id (fun _ _ => 0) (fun _ _ => 0)
      - ipw2.hetero id (fun _ _ => 0) (fun _ _ => 0)
    ∧ ipw2.proxyErr id (fun _ _ => 0) (fun _ _ => 0) - ipw2.hetero id (fun _ _ => 0) (fun _ _ => 0)
      ≤ 2 ^ 2 * hStar ipw2.N / (Fintype.card (Fin 2) : ℝ) ^ 2 * ∑ i, ((nu ipw2.N id i : ℝ) - 1) :=
  ipw2.proxy_error_prop id _ _ 2 fun k i w => by
    have : ipw2.psiHat (fun _ _ => 0) (fun _ _ => 0) k i w = ipw2.psi i w := by
      simp [IPW.psiHat, IPW.psi]
    rw [this]; exact ipw2_psi_bound i w

/-! ### Props 10 and S4: the hypotheses can hold -/

/-- **Prop 10 is non-vacuous**: [on the 6-cycle with `s = M = 1` (`L = 3 = n/2`), the identity
`V̂ = (L/s)(n/(n − L))² V̂_NW` holds for any unit statistics](goal). -/
theorem njVar_eq_nwFactor_mul_vNW_cycle (ψ : Fin 6 → (Fin 6 → Bool) → ℝ) (w : Fin 6 → Bool) :
    njVar (indepRule (fun _ : Fin 6 => fairCoin) (pushLaw (fun ℓ : Fin 6 => blk ℓ 1))
        (pushLaw_nonneg _) (pushLaw_sum_one _)) (sEffIndep (pushLaw (fun ℓ : Fin 6 => blk ℓ 1)))
        (tauHat ψ) (dropProxy (cball 1) ψ) w
      = nwFactor 6 1 1 * vNW (1 + 2 * 1) (fun i => ψ i w) :=
  nw_relation (fun _ : Fin 6 => fairCoin) 1 1 le_rfl (by norm_num) ψ w

lemma ball_bot_zero (ℓ : Fin 2) : ball (⊥ : SimpleGraph (Fin 2)) (0 + 0) ℓ = {ℓ} := by
  ext j
  simp [ball]
  exact eq_comm

/-- **Prop S4 is non-vacuous**: [on the edgeless graph on two vertices with `r = M = 0`, every
`|B_{r+M}(ℓ)| = 1 < 2`, so eq. (NJ_network_weights) holds](goal). -/
theorem njVar_eq_halo_edgeless (ψ : Fin 2 → (Fin 2 → Bool) → ℝ) (w : Fin 2 → Bool) :
    njVar (indepRule (fun _ : Fin 2 => fairCoin) (pushLaw (ball (⊥ : SimpleGraph (Fin 2)) 0))
        (pushLaw_nonneg _) (pushLaw_sum_one _))
        (sEffIndep (pushLaw (ball (⊥ : SimpleGraph (Fin 2)) 0))) (tauHat ψ)
        (dropProxy (ball (⊥ : SimpleGraph (Fin 2)) 0) ψ) w
      = (1 / Finset.univ.inf' Finset.univ_nonempty
            (fun ℓ => ((ball (⊥ : SimpleGraph (Fin 2)) 0 ℓ).card : ℝ)))
        * ∑ i, ∑ j, haloKernel (ball (⊥ : SimpleGraph (Fin 2)) (0 + 0)) i j
            * centered (fun k => ψ k w) i * centered (fun k => ψ k w) j :=
  mhop_njVar (fun _ : Fin 2 => fairCoin) ⊥ 0 0 ψ (fun ℓ => by rw [ball_bot_zero]; simp) w

end Witness
end NeymanJackknife
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.NeymanJackknife.Witness

@[deprecated (since := "2026-12-13")] alias witness_prop16 := proxyErr_sub_hetero_bounds_ipw2
@[deprecated (since := "2026-12-13")] alias witness_prop10 := njVar_eq_nwFactor_mul_vNW_cycle
@[deprecated (since := "2026-12-13")] alias witness_propS4 := njVar_eq_halo_edgeless

end ExperimentLib.NeymanJackknife.Witness
