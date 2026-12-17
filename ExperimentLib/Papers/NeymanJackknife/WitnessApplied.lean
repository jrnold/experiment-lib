/-
Park & Wager (arXiv:2604.24017v2): satisfiability witnesses that apply each theorem to a concrete
model, with every hypothesis discharged.

The model is the joint instance of `Witness.lean`: two independent fair coins (`Witness.D2`), the
IPW structure `Witness.ipw2` (`Nᵢ = {i}`, `pᵢ = qᵢ = 1/2`), the uniformly random singleton part
(`Witness.R2`, `s_eff = 1`) and the drop-and-recompute proxy. Lemma S5's asymptotic form is
applied to constant sequences.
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

/-- Theorem 11 on the joint instance, with the uniformly random singleton part. -/
theorem nj_conservative_indep_min_model :
    (prodDesign D2).Var (tauHat ipw2.psi)
      ≤ (prodDesign D2).E (fun w => (Fintype.card (Fin 2) / sEffIndep (qParts (id : Fin 2 → Fin 2)))
          * ∑ A, qParts (id : Fin 2 → Fin 2) A
            * (tauHat ipw2.psi w - dropProxy ipw2.N ipw2.psi A w) ^ 2) :=
  nj_conservative_indep_min D2 (qParts id) (qParts_nonneg id)
    (by rw [sEffIndep_qParts]; norm_num) (tauHat ipw2.psi) (dropProxy ipw2.N ipw2.psi)
    (dropProxy_computable ipw2.N ipw2.psi ipw2.dependsOn_psi)

/-- Eq. (two_stage_NJ) on the joint instance: the singleton-part estimator is conservative. -/
theorem nj_conservative_parts_model :
    (prodDesign D2).Var (tauHat ipw2.psi) ≤
      (prodDesign D2).E (vHatParts ipw2.N (id : Fin 2 → Fin 2) ipw2.psi) :=
  nj_conservative_parts D2 ipw2.N id ipw2.psi ipw2.dependsOn_psi

/-- Lemma S5, asymptotic form, for the constant sequences `λ = V = a = 1`, `e = 0`. -/
theorem robust_asymptotic_model :
    ∀ δ > 0, ∀ᶠ m in atTop, (1 - δ) * (fun _ : ℕ => (1 : ℝ)) m ≤
      (1 / (fun _ : ℕ => (1 : ℝ)) m) * (fun _ : ℕ => (1 : ℝ)) m :=
  robust_asymptotic (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => one_pos)
    (fun _ => one_pos) (fun _ => by simp) (by simp)

end WitnessApplied
end NeymanJackknife
end ExperimentLib
