/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): the per-period
mixing step in the proof of Lemma 11 is attained at every position of a block.

The proof bounds `|E[Y_{(i−1)l+t} | Z_i = 1, Z_{−i}] − E_{L_1} Y_{(i−1)l+t}| ≤ 2Λ e^{−(t−1)/t_mix}`
for `t = 1, …, l` (1-indexed); Lean's `abs_mAct_sub_mPure_block` proves it as `2Λρ^s` at the
0-indexed position `s = t − 1`. Neither the constant `2Λ` nor the exponent `s` can be improved.

* `copyChain ρ`: state space `Bool`, `P^w(x, ·) = ρ δ_x + (1 − ρ) δ_w` (keep the state with
  probability `ρ`, else move to the current treatment) and `μ(s) = ±1`. `copyChain_contraction`:
  every kernel contracts total variation by exactly `ρ`, so Assumption 2 holds with rate `ρ`.
* `copyChain_law`: along a treated path, the law of `S_s` puts mass `ρ^s a` on `false` when `S_0`
  puts mass `a` there.
* `per_period_bound_attained`: block 0 treated after an always-control past. At every position
  `s < l`, `|m_act − m_pure| = 2ρ^s = 2Λρ^s` with `Λ = 1`.
-/
module

public import ExperimentLib.Papers.HuWager.Bias

@[expose] public section

open scoped BigOperators
open Finset

namespace HuWager

/-- The [copy chain](goal): with probability `ρ` the state is kept, otherwise it becomes the
current treatment; `μ(s) = 1` if `s` else `−1`. Needs [`0 ≤ ρ ≤ 1`](hyp:hρ,hρ1). -/
noncomputable def copyChain {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Chain Bool where
  P _ w x y := ρ * (if y = x then 1 else 0) + (1 - ρ) * (if y = w then 1 else 0)
  P_nonneg _ _ _ _ := by
    have : 0 ≤ 1 - ρ := by linarith
    split_ifs <;> positivity
  P_sum _ w x := by cases x <;> cases w <;> simp
  μ _ s _ := if s then 1 else -1

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)

lemma copyChain_push (f : Bool → ℝ) (n : ℕ) (w y : Bool) :
    push f ((copyChain hρ hρ1).P n w) y = ρ * f y + (1 - ρ) * (if y = w then 1 else 0) * ∑ x,
      f x := by
  cases y <;> cases w <;> simp [push, copyChain] <;> ring

/-- [The copy chain satisfies Assumption 2 with rate `ρ`](goal). -/
theorem copyChain_contraction : (copyChain hρ hρ1).Contraction ρ := by
  intro n v f g hf hg
  have e : ∀ y, push f ((copyChain hρ hρ1).P n v) y - push g ((copyChain hρ hρ1).P n v) y
      = ρ * (f y - g y) := by
    intro y
    rw [copyChain_push, copyChain_push, hf.2, hg.2]
    ring
  unfold tv
  simp only [e, abs_mul, abs_of_nonneg hρ, ← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem copyChain_bounded : (copyChain hρ hρ1).Bounded 1 := by
  intro t s v
  unfold copyChain
  cases s <;> norm_num

/-- [Along a treated path the mass on `false` decays as `ρ^s`](goal): if [`w j = true` for
`j < s`](hyp:hw) and `S_0` has mass `a` on `false`, then `S_s` has mass `ρ^s a` on `false`. -/
lemma copyChain_law (a : ℝ) (w : ℕ → Bool) :
    ∀ s, (∀ j < s, w j = true) →
      (copyChain hρ hρ1).law (fun y => if y then 1 - a else a) w s
        = fun y => if y then 1 - ρ ^ s * a else ρ ^ s * a
  | 0, _ => by funext y; simp [Chain.law]
  | s + 1, hw => by
    have ih := copyChain_law a w s fun j hj => hw j (by omega)
    funext y
    simp only [Chain.law]
    rw [copyChain_push, ih, hw s (by omega)]
    cases y <;> simp <;> ring

/-- The [law of `S_0` after an always-`w` past](goal): `δ_w`. -/
def dirac (w : Bool) : Bool → ℝ := fun s => if s = w then 1 else 0

lemma dirac_eq (w : Bool) :
    dirac w = fun y => if y then 1 - (if w then 0 else 1) else (if w then 0 else 1) := by
  funext y; cases y <;> cases w <;> simp [dirac]

lemma copyChain_mean (a : ℝ) (w : ℕ → Bool) (s : ℕ) (hw : ∀ j < s, w j = true) :
    (copyChain hρ hρ1).mean (fun y => if y then 1 - a else a) w s = 1 - 2 * ρ ^ s * a := by
  unfold Chain.mean
  rw [copyChain_law hρ hρ1 a w s hw]
  simp [copyChain]
  ring

/-- **The per-period bound in the proof of Lemma 11 is attained.** For [`0 ≤ ρ ≤ 1`](hyp:hρ,hρ1)
the copy chain [contracts with rate `ρ`](goal) and has [`|μ| ≤ 1`](goal). After an
always-control past, under any [assignment treating block 0](hyp:hz), at [every position
`s < l`](hyp:hs) the experiment's mean is [exactly `2 · 1 · ρ^s` away from the no-carryover
mean](goal), which is `abs_mAct_sub_mPure_block`'s bound `2Λρ^s` with equality. -/
theorem per_period_bound_attained {k : ℕ} {l s : ℕ} (z : Fin k → Bool) (hk : 0 < k)
    (hz : z ⟨0, hk⟩ = true) (hs : s < l) :
    (copyChain hρ hρ1).Contraction ρ ∧ (copyChain hρ hρ1).Bounded 1 ∧
      |mAct (copyChain hρ hρ1) (dirac false) l z s
          - mPure (copyChain hρ hρ1) (dirac true) (dirac false) l z s| = 2 * 1 * ρ ^ s := by
  refine ⟨copyChain_contraction hρ hρ1, copyChain_bounded hρ hρ1, ?_⟩
  have hp : ∀ j < l, path l z j = true := by
    intro j hj
    unfold path zz
    simp [Nat.div_eq_of_lt hj, hk, hz]
  have hps : ∀ j < s, path l z j = true := fun j hj => hp j (by omega)
  unfold mAct mPure Chain.mu1
  rw [hp s hs, dirac_eq, dirac_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [copyChain_mean hρ hρ1 1 _ s hps, copyChain_mean hρ hρ1 0 _ s (fun _ _ => rfl)]
  have : 0 ≤ ρ ^ s := pow_nonneg hρ s
  rw [show 1 - 2 * ρ ^ s * 1 - (1 - 2 * ρ ^ s * 0) = -(2 * ρ ^ s) by ring, abs_neg,
    abs_of_nonneg (by positivity)]
  ring

end HuWager
