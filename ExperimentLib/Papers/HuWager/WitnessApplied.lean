/-
Hu & Wager: satisfiability witnesses that apply each theorem to a concrete model, with every
hypothesis discharged.

The model is the copy chain of `Sharpness.lean` with `ρ = 1/2` (it satisfies Assumption 2 with
contraction `ρ` and `|μ| ≤ 1`), started from the point mass on `false`, under `k = 1` block of
length `l = 2` with burn-in `b = 1`. The estimand identities use the constant effect `τ ≡ 1`.
-/
module

public import ExperimentLib.Papers.HuWager.Sharpness
public import ExperimentLib.Papers.HuWager.Bias

@[expose] public section

open scoped BigOperators
open Finset

namespace HuWager
namespace WitnessApplied

open Chain

/-- The copy chain with `ρ = 1/2`. -/
noncomputable abbrev C₂ : Chain Bool := copyChain (ρ := 1 / 2) (by norm_num) (by norm_num)

lemma isProb_dirac (w : Bool) : IsProb (dirac w) :=
  ⟨fun s => by unfold dirac; split_ifs <;> norm_num, by cases w <;> simp [dirac]⟩

lemma contraction : C₂.Contraction (1 / 2) := copyChain_contraction _ _

lemma bounded : C₂.Bounded 1 := copyChain_bounded _ _

/-- §2 estimands: `τ_FATE = τ_GATE = 1` for the constant effect `τ ≡ 1`, `k = 1`, `l = 2`,
`b = 1`. -/
theorem fate_const : fate (fun _ => 1) 1 2 1 = 1 ∧ gate (fun _ => 1) 1 2 = 1 := by
  constructor <;> norm_num [fate, gate]

/-- The mixing step for the copy chain: two treated paths from `δ_false` and `δ_true`, agreeing
in the last period, have state laws within `ρ = 1/2` in total variation. -/
theorem tv_law_le_model :
    tv (C₂.law (dirac false) (fun _ => true) 1) (C₂.law (dirac true) (fun _ => true) 1) ≤
      (1 / 2 : ℝ) ^ 1 :=
  tv_law_le (by norm_num) contraction (isProb_dirac false) (isProb_dirac true) _ _ 1 1 le_rfl
    fun _ _ _ => rfl

/-- Theorem 1's burn-in bias for `τ ≡ 1` (so `Ψ = 0`), `k = 1`, `l = 2`, `b = 1`. -/
theorem abs_fate_sub_gate_le_model :
    |fate (fun _ => 1) 1 2 1 - gate (fun _ => 1) 1 2| ≤ 0 * 1 / 2 := by
  have := abs_fate_sub_gate_le (fun _ => (1 : ℝ)) (k := 1) (l := 2) (b := 1) one_pos
    (by norm_num) (Ψ := 0) fun _ _ _ _ => by simp
  simpa using this

/-- Theorem 1's mixing bias for the copy chain from `δ_false`, `k = 1`, `l = 2`, `b = 1`. -/
theorem dm_bias_le_model :
    |Ez (k := 1) (dmGiven 2 1 (mAct C₂ (dirac false) 2)) -
        fate (C₂.tau (dirac false) (dirac false)) 1 2 1|
      ≤ (1 - (1 / 2) ^ 1) * (4 * 1 * ((1 / 2 : ℝ) ^ 1 * (1 - (1 / 2) ^ (2 - 1)) / (1 - 1 / 2))) /
          ((2 : ℕ) - (1 : ℕ) : ℝ)
        + (1 / 2) ^ 1 * |fate (C₂.tau (dirac false) (dirac false)) 1 2 1| :=
  dm_bias_le C₂ (dirac false) (dirac false) (dirac false) (by norm_num) (by norm_num) contraction
    bounded (isProb_dirac false) (isProb_dirac false) (isProb_dirac false) one_pos (by norm_num)

end WitnessApplied
end HuWager
