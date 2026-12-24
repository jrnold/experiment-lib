/-
Park & Wager (arXiv:2604.24017v2): satisfiability witnesses that apply each theorem to a concrete
model, with every hypothesis discharged.

The model is the joint instance of `Witness.lean`: two independent fair coins (`Witness.D2`), the
IPW structure `Witness.ipw2` (`Nᵢ = {i}`, `pᵢ = qᵢ = 1/2`), the uniformly random singleton part
(`Witness.R2`, `s_eff = 1`) and the drop-and-recompute proxy. Lemma S5's asymptotic form is
applied to `m + 1` fair coins, `m → ∞`. The theorems for general product measures have their own
model in `WitnessGeneral.lean`.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Witness
public import ExperimentLib.Papers.NeymanJackknife.Independent
public import ExperimentLib.Papers.NeymanJackknife.Robust

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife
namespace WitnessApplied

open Witness

/-- Theorem 1 on the joint instance: `Var τ̂ ≤ E V̂` with `s_eff = 1` and the computable proxy. -/
theorem var_le_E_njVar_bool_model :
    (prodDesign D2).Var (tauHat ipw2.psi) ≤
      (prodDesign D2).E (njVar R2 (sEff R2) (tauHat ipw2.psi) (dropProxy ipw2.N ipw2.psi)) :=
  var_le_E_njVar_bool R2 (by rw [witness_joint.1]; norm_num) (tauHat ipw2.psi)
    (dropProxy ipw2.N ipw2.psi) (dropProxy_computable ipw2.N ipw2.psi ipw2.dependsOn_psi)

/-- The rule of the Lemma S5 witness: `m + 1` independent fair coins, `S` a uniformly random
single coordinate. -/
noncomputable def coinRule (m : ℕ) : SubsetRule (prodDesign fun _ : Fin (m + 1) => fairCoin) :=
  indepRule (fun _ => fairCoin) (qParts (id : Fin (m + 1) → Fin (m + 1))) (qParts_nonneg id)
    (sum_qParts id (by simp))

/-- The number of heads. -/
def heads (m : ℕ) (w : Fin (m + 1) → Bool) : ℝ := ∑ i, if w i then 1 else 0

/-- The number of heads off `A`, a computable proxy. -/
def headsOff (m : ℕ) (A : Finset (Fin (m + 1))) (w : Fin (m + 1) → Bool) : ℝ :=
  ∑ i ∈ Aᶜ, if w i then 1 else 0

lemma coinRule_gap (m : ℕ) :
    poincareGap (prodDesign fun _ : Fin (m + 1) => fairCoin) (gibbsKernel (coinRule m))
      = 1 / ((m : ℝ) + 1) := by
  unfold coinRule
  rw [poincareGap_gibbs_prod _ _ _ _ fun _ => fairCoin_nondeg]
  have : inclProb (qParts (id : Fin (m + 1) → Fin (m + 1))) = fun _ => 1 / ((m : ℝ) + 1) :=
    funext fun j => by rw [inclProb_qParts]; simp
  rw [this, Finset.inf'_const]

/-- The measurability error of a computable proxy is zero. -/
lemma headsOff_error (m : ℕ) :
    (jointDesign (coinRule m)).E (fun x => (headsOff m x.1 x.2
      - fibreE (jointDesign (coinRule m)) maskOut (fun y => headsOff m y.1 y.2) x) ^ 2) = 0 := by
  refine le_antisymm ?_ ((jointDesign (coinRule m)).E_nonneg fun _ => sq_nonneg _)
  refine (E_sq_sub_fibreE_le (jointDesign (coinRule m)) maskOut (fun y => headsOff m y.1 y.2)
    (fun y => headsOff m y.1 y.2) fun x y h => ?_).trans (by simp)
  obtain ⟨h1, h2⟩ := maskOut_eq_iff.mp h
  simp only [headsOff]
  rw [← h1]
  exact Finset.sum_congr rfl fun i hi => by rw [h2 i (Finset.mem_compl.mp hi)]

/-- Lemma S5, asymptotic form, on a growing sequence: `m + 1` fair coins, a uniformly random
single coordinate (`λₘ = 1/(m + 1)`), the number of heads (positive variance), and the number of
heads off `S` as proxy (measurability error `0`). -/
theorem robust_asymptotic_model :
    (∀ m, 0 < (prodDesign fun _ : Fin (m + 1) => fairCoin).Var (heads m)) ∧
    ∀ δ > 0, ∀ᶠ m in atTop,
      (1 - δ) * (prodDesign fun _ : Fin (m + 1) => fairCoin).Var (heads m)
        ≤ (1 / poincareGap (prodDesign fun _ : Fin (m + 1) => fairCoin)
              (gibbsKernel (coinRule m)))
          * (jointDesign (coinRule m)).E (fun x => (heads m x.2 - headsOff m x.1 x.2) ^ 2) := by
  refine ⟨fun m => ?_, robust_asymptotic (fun m => prodDesign fun _ : Fin (m + 1) => fairCoin)
    coinRule heads headsOff (fun m => by rw [coinRule_gap]; positivity) ?_⟩
  · have hp : ∀ w, 0 < (prodDesign fun _ : Fin (m + 1) => fairCoin).p w := fun w =>
      show 0 < ∏ i, fairCoin.p (w i) from
        Finset.prod_pos fun i _ => by change (0 : ℝ) < 1 / 2; norm_num
    refine Statistics.DesignBased.Var_pos_of_ne _ _ (hp fun _ => true) (hp fun _ => false) ?_
    simp only [heads, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero]
    positivity
  · simp only [headsOff_error]
    exact Asymptotics.isLittleO_zero _ _

end WitnessApplied
end NeymanJackknife
end ExperimentLib
