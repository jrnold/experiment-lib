/-
Hu & Wager: satisfiability witnesses that apply each theorem to a concrete model, with every
hypothesis discharged.

The model is the copy chain of `Sharpness.lean` (it satisfies Assumption 2 with contraction `ρ` and
`|μ| ≤ 1`), started from the point mass on `false`, which is the law left by an always-control
past. The bias theorems use `ρ = 1/2` and small designs. Corollary 7 uses `k = 3` blocks of length
`l = 4`, where `(1 − ρ)² l³ = 16 = (4/3) T` holds exactly. Corollaries 3 and 8 use `ρ = e^{−1}`
(`t_mix = 1`), `k = 1`, and `b = C₁ = 1`.
-/
module

public import ExperimentLib.Papers.HuWager.Sharpness
public import ExperimentLib.Papers.HuWager.Weights
public import ExperimentLib.Papers.HuWager.Corollaries

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory

namespace HuWager
namespace WitnessApplied

open Chain

/-- The copy chain with `ρ = 1/2`. -/
noncomputable abbrev C₂ : Chain Bool := copyChain (ρ := 1 / 2) (by norm_num) (by norm_num)

/-- The law of the state after an always-control past. -/
noncomputable abbrev δ₀ : Measure Bool := Measure.dirac false

/-- The law of the state after an always-treat past. -/
noncomputable abbrev δ₁ : Measure Bool := Measure.dirac true

lemma contraction (T : ℕ) : C₂.Contraction (1 / 2) T := copyChain_contraction _ _ T

lemma bounded (k l : ℕ) : SwitchbackBounded C₂ 1 δ₀ δ₁ δ₀ k l :=
  SwitchbackBounded.of_forall (copyChain_bounded _ _) _ _ _ _ _

/-- §2 estimands: `τ_FATE = τ_GATE = 1` for the constant effect `τ ≡ 1`, `k = 1`, `l = 2`,
`b = 1`. -/
theorem fate_const : fate (fun _ => 1) 1 2 1 = 1 ∧ gate (fun _ => 1) 1 2 = 1 := by
  constructor <;> norm_num [fate, gate]

/-- The mixing step for the copy chain: two treated paths from `δ_false` and `δ_true`, agreeing
in the last period, have state laws within `ρ = 1/2` in total variation. -/
theorem tv_law_le_model :
    tv (C₂.law δ₀ (fun _ => true) 1) (C₂.law δ₁ (fun _ => true) 1) ≤ (1 / 2 : ℝ) ^ 1 :=
  tv_law_le (T := 1) (by norm_num) (contraction 1) δ₀ δ₁ _ _ 1 1 le_rfl le_rfl fun _ _ _ => rfl

/-- The burn-in step for the copy chain with two treated blocks of length 2. -/
theorem burnin_model :
    |mAct C₂ δ₀ 2 (fun _ : Fin 2 => true) ((1 : Fin 2) * 2 + 0)
        - mPure C₂ δ₁ δ₀ 2 (fun _ : Fin 2 => true) ((1 : Fin 2) * 2 + 0)|
      ≤ 2 * 1 * (1 / 2 : ℝ) ^ (2 + 0) :=
  abs_mAct_sub_mPure_burnin (k := 2) (by norm_num) (contraction _) (bounded 2 2) _ 1 true
    ⟨by decide, rfl, by simp [zz]⟩ (by norm_num)

/-- Theorem 1's burn-in bias for `τ ≡ 1` (so `Ψ = 0`), `k = 1`, `l = 2`, `b = 1`. -/
theorem abs_fate_sub_gate_le_model :
    |fate (fun _ => 1) 1 2 1 - gate (fun _ => 1) 1 2| ≤ 0 * 1 / 2 := by
  have := abs_fate_sub_gate_le (fun _ => (1 : ℝ)) (k := 1) (l := 2) (b := 1) one_pos
    (by norm_num) (Ψ := 0) fun _ _ _ _ => by simp
  simpa using this

/-- Theorem 1's mixing bias for the copy chain from `δ_false`, `k = 1`, `l = 2`, `b = 1`. -/
theorem dm_bias_le_model :
    |Ez (k := 1) (dmGiven 2 1 (mAct C₂ δ₀ 2)) - fate (C₂.tau δ₁ δ₀) 1 2 1|
      ≤ (1 - (1 / 2) ^ 1) * (4 * 1 * ((1 / 2 : ℝ) ^ 1 * (1 - (1 / 2) ^ (2 - 1)) / (1 - 1 / 2))) /
          ((2 : ℕ) - (1 : ℕ) : ℝ)
        + (1 / 2) ^ 1 * |fate (C₂.tau δ₁ δ₀) 1 2 1| :=
  dm_bias_le C₂ δ₀ δ₁ δ₀ (by norm_num) (by norm_num) (contraction _) (bounded 1 2) one_pos
    (by norm_num)

/-- Theorem 5's bias for the copy chain from `δ_false`, `k = 2`, `l = 2`, `b = 1`. -/
theorem bc_bias_le_paper_model :
    |Ez (k := 2) (bcGiven 2 1 (mAct C₂ δ₀ 2)) - gate (C₂.tau δ₁ δ₀) 2 2|
      ≤ 4 * 1 * (1 / 2 : ℝ) ^ 1 / ((1 - 1 / 2) * (2 : ℕ)) + 78 * 1 / (2 : ℕ) :=
  bc_bias_le_paper C₂ δ₀ δ₁ δ₀ (by norm_num) (by norm_num) (contraction _) (bounded 2 2)
    two_pos (by norm_num)

/-- Corollary 2's squared bias for the copy chain with `k = l = 1` and `a = A = 1`. -/
theorem sq_bias_gate_le_rate_model :
    (Ez (k := 1) (dmGiven 1 0 (mAct C₂ δ₀ 1)) - gate (C₂.tau δ₁ δ₀) 1 1) ^ 2
      ≤ (4 * 1 / ((1 - 1 / 2 : ℝ) * 1) + 2 * 1 * 1) ^ 2
        * (((1 : ℕ) : ℝ) * (1 : ℕ)) ^ (-(2 : ℝ) / 3) :=
  sq_bias_gate_le_rate C₂ δ₀ δ₁ δ₀ (by norm_num) (by norm_num) (contraction _) (bounded 1 1)
    one_pos one_pos one_pos (by norm_num) (by norm_num)

/-- Corollary 7's squared bias for the copy chain with `k = 3` and the printed `l = 4`. -/
theorem sq_bias_gate_le_printed_model :
    (Ez (k := 3) (dmGiven 4 0 (mAct C₂ δ₀ 4)) - gate (C₂.tau δ₁ δ₀) 3 4) ^ 2
      ≤ (√((48 : ℝ) ^ ((2 : ℝ) / 3) * 1 ^ 2 / (1 - 1 / 2) ^ ((2 : ℝ) / 3)
            * (((3 : ℕ) : ℝ) * (4 : ℕ)) ^ (-(2 : ℝ) / 3)) + 2 * 1 * (1 / 2) ^ 3) ^ 2 :=
  sq_bias_gate_le_printed C₂ δ₀ δ₁ δ₀ (by norm_num) (by norm_num) (contraction _) (bounded 3 4)
    (by norm_num) (by norm_num) (by norm_num)

/-- `ρ = e^{−1}`, i.e. `t_mix = 1`. -/
noncomputable abbrev ρe : ℝ := Real.exp (-1 / 1)

/-- The copy chain with `t_mix = 1`. -/
noncomputable abbrev Ce : Chain Bool :=
  copyChain (ρ := ρe) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))

lemma log_block : (1 : ℝ) / 2 * Real.log (((1 : ℕ) : ℝ) * ((1 : ℕ) + (1 : ℕ))) ≤ (1 : ℕ) ∧
    ((1 : ℕ) : ℝ) ≤ 1 / 2 * Real.log (((1 : ℕ) : ℝ) * ((1 : ℕ) + (1 : ℕ))) + 1 := by
  have h2 : ((1 : ℕ) : ℝ) * ((1 : ℕ) + (1 : ℕ)) = 2 := by norm_num
  rw [h2, Nat.cast_one]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h0 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  constructor <;> linarith

/-- Corollary 8's squared bias for the copy chain with `t_mix = 1`, `k = 1`, `b = C₁ = 1`. -/
theorem sq_bias_fate_le_log_block_model :
    (Ez (k := 1) (dmGiven (1 + 1) 1 (mAct Ce δ₀ (1 + 1)))
        - fate (Ce.tau δ₁ δ₀) 1 (1 + 1) 1) ^ 2
      ≤ (4 * 1 / ((1 - ρe) * (1 : ℕ)) + 2 * 1 * (1 + (1 : ℕ) + 1)) ^ 2
        / (((1 : ℕ) : ℝ) * ((1 : ℕ) + (1 : ℕ))) :=
  sq_bias_fate_le_log_block Ce δ₀ δ₁ δ₀ one_pos rfl (copyChain_contraction _ _ _)
    (SwitchbackBounded.of_forall (copyChain_bounded _ _) _ _ _ _ _) one_pos one_pos log_block.1
    log_block.2

/-- Corollary 3's squared bias for the same chain and design. -/
theorem sq_bias_gate_le_log_block_model :
    (Ez (k := 1) (dmGiven (1 + 1) 1 (mAct Ce δ₀ (1 + 1))) - gate (Ce.tau δ₁ δ₀) 1 (1 + 1)) ^ 2
      ≤ ((4 * 1 / ((1 - ρe) * (1 : ℕ)) + 2 * 1 * (1 + (1 : ℕ) + 1))
            / √(((1 : ℕ) : ℝ) * ((1 : ℕ) + (1 : ℕ)))
          + |fate (Ce.tau δ₁ δ₀) 1 (1 + 1) 1 - gate (Ce.tau δ₁ δ₀) 1 (1 + 1)|) ^ 2 :=
  sq_bias_gate_le_log_block Ce δ₀ δ₁ δ₀ one_pos rfl (copyChain_contraction _ _ _)
    (SwitchbackBounded.of_forall (copyChain_bounded _ _) _ _ _ _ _) one_pos one_pos log_block.1
    log_block.2

end WitnessApplied
end HuWager
