/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5), §2: the
Markov model for temporal carryovers (Assumptions 1 and 2), the estimands (Definition 1 and
eq. (lbfate) of Theorem 1) and the burn-in part of Theorem 1 (Lemma 11).

Periods are 0-indexed, as are blocks and positions in a block: block `i < k` holds the periods
`i l + s`, `s < l`. The paper's period `(i − 1) l + s` with `s ∈ {1, …, l}` is our `(i − 1, s − 1)`;
its burn-in `s ≤ b` is our `s < b`.

* `IsProb`, `push`, `tv`: probability vectors on a finite state space, one transition `fP` and the
  total variation distance `½ Σ |f − g|`.
* `Chain`: kernels `P n w` for the transition from period `n` to `n + 1` under treatment `w` and
  mean outcomes `μ t s w = μ_t(s, w)` (Assumption 1, `S_{t+1} ~ P_t^{W_t}(S_t)`, `Y_t = μ_t(S_t,
  W_t) + ε_t`). `law D w n` is the law of `S_n` given the treatment path `w` and the law `D` of
  `S_0`; `mean D w t = E[Y_t | W = w]`. The pre-experiment history enters only through `D`.
* `Contraction ρ` is Assumption 2 with `ρ = e^{−1/t_mix}`; `Bounded Λ` is `|μ_t| ≤ Λ`.
* `tv_law_le`, `abs_mean_sub_le`: paths that agree on periods `t − m, …, t` give means within
  `2Λρ^m`, from any two initial laws. This is the mixing step in the proofs of Lemmas 11 and 16.
* `mu1`, `mu0`, `tau`: the means under always-treat and always-control histories (`E_{L_1^t} Y_t`,
  `E_{L_0^t} Y_t`) and `τ_t`. `fate`, `gate`: `τ_FATE^{(l,b)}` (eq. (lbfate)) and `τ_GATE`.
* `fate_sub_gate`, `abs_fate_sub_gate_le` (Theorem 1 and Lemma 11, second part):
  `|τ_FATE − τ_GATE| ≤ Ψ b / l`.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace HuWager

/-! ### Laws, kernels and total variation -/

section TV

variable {St : Type*} [Fintype St]

/-- [`f` is a probability vector](goal). -/
def IsProb (f : St → ℝ) : Prop := (∀ s, 0 ≤ f s) ∧ ∑ s, f s = 1

/-- The [law after one transition](goal) `fP`. -/
def push (f : St → ℝ) (P : St → St → ℝ) : St → ℝ := fun s' => ∑ s, f s * P s s'

/-- The [total variation distance](goal) `½ Σ |f − g|`. -/
noncomputable def tv (f g : St → ℝ) : ℝ := (1 / 2) * ∑ s, |f s - g s|

lemma tv_nonneg (f g : St → ℝ) : 0 ≤ tv f g := by
  unfold tv; positivity

lemma tv_le_one {f g : St → ℝ} (hf : IsProb f) (hg : IsProb g) : tv f g ≤ 1 := by
  unfold tv
  have : ∑ s, |f s - g s| ≤ ∑ s, (f s + g s) :=
    Finset.sum_le_sum fun s _ => by
      rw [abs_le]; constructor <;> linarith [hf.1 s, hg.1 s]
  rw [Finset.sum_add_distrib, hf.2, hg.2] at this
  linarith

lemma push_isProb {f : St → ℝ} (hf : IsProb f) {P : St → St → ℝ} (hP0 : ∀ s s', 0 ≤ P s s')
    (hP1 : ∀ s, ∑ s', P s s' = 1) : IsProb (push f P) := by
  refine ⟨fun s' => Finset.sum_nonneg fun s _ => mul_nonneg (hf.1 s) (hP0 s s'), ?_⟩
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP1, mul_one]
  exact hf.2

/-- **Means move by at most `2Λ` times the total variation.** For [a function bounded by
`Λ`](hyp:hμ), [`|Σ f μ − Σ g μ| ≤ 2Λ d_TV(f, g)`](goal). -/
lemma abs_sum_sub_le {f g μ : St → ℝ} {Λ : ℝ} (hμ : ∀ s, |μ s| ≤ Λ) :
    |∑ s, f s * μ s - ∑ s, g s * μ s| ≤ 2 * Λ * tv f g := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold tv
  rw [show 2 * Λ * ((1 / 2) * ∑ s, |f s - g s|) = ∑ s, |f s - g s| * Λ by
    rw [← Finset.sum_mul]; ring]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hμ s) (abs_nonneg _)

/-- [Means of a probability vector are bounded by `Λ`](goal) when [`|μ| ≤ Λ`](hyp:hμ). -/
lemma abs_sum_le {f μ : St → ℝ} {Λ : ℝ} (hf : IsProb f) (hμ : ∀ s, |μ s| ≤ Λ) :
    |∑ s, f s * μ s| ≤ Λ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s, |f s * μ s| ≤ ∑ s, f s * Λ :=
        Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (hf.1 s)]
          exact mul_le_mul_of_nonneg_left (hμ s) (hf.1 s)
    _ = Λ := by rw [← Finset.sum_mul, hf.2, one_mul]

end TV

/-! ### The Markov model -/

/-- A [time-inhomogeneous finite-state Markov decision process](goal) (Assumption 1):
[kernels](hyp:P) `P n w` for the transition out of period `n` under treatment `w`, and [mean
outcomes](hyp:μ) `μ t s w = μ_t(s, w)`. -/
structure Chain (St : Type*) [Fintype St] where
  /-- The transition kernel `P n w s s'` at step `n` under treatment `w`. -/
  P : ℕ → Bool → St → St → ℝ
  P_nonneg : ∀ n w s s', 0 ≤ P n w s s'
  P_sum : ∀ n w s, ∑ s', P n w s s' = 1
  /-- The mean outcome `μ t s w` at step `t` in state `s` under treatment `w`. -/
  μ : ℕ → St → Bool → ℝ

namespace Chain

variable {St : Type*} [Fintype St] (C : Chain St)

/-- The [law of `S_n`](goal) given [the treatment path `w`](hyp:w) and [the law `D` of
`S_0`](hyp:D). -/
noncomputable def law (D : St → ℝ) (w : ℕ → Bool) : ℕ → St → ℝ
  | 0 => D
  | n + 1 => push (law D w n) (C.P n (w n))

/-- The [conditional mean outcome](goal) `E[Y_t | W = w] = Σ_s P(S_t = s) μ_t(s, w_t)`. -/
noncomputable def mean (D : St → ℝ) (w : ℕ → Bool) (t : ℕ) : ℝ :=
  ∑ s, C.law D w t s * C.μ t s (w t)

/-- **Geometric mixing** (Assumption 2) with [rate `ρ = e^{−1/t_mix}`](hyp:ρ): every kernel
contracts total variation by `ρ`. -/
def Contraction (ρ : ℝ) : Prop :=
  ∀ n v (f g : St → ℝ), IsProb f → IsProb g → tv (push f (C.P n v)) (push g (C.P n v))
    ≤ ρ * tv f g

/-- [Mean outcomes are bounded by `Λ`](goal) (Theorem 1's `|μ_t(S_t, W_t)| ≤ Λ`). -/
def Bounded (Λ : ℝ) : Prop := ∀ t s v, |C.μ t s v| ≤ Λ

variable {C}

lemma law_isProb {D : St → ℝ} (hD : IsProb D) (w : ℕ → Bool) : ∀ n, IsProb (C.law D w n)
  | 0 => hD
  | n + 1 => push_isProb (law_isProb hD w n) (C.P_nonneg n _) (C.P_sum n _)

/-- **Mixing for state laws.** Under [geometric mixing with rate `ρ ≥ 0`](hyp:hρ,hc), if
[`w`, `w'` use the same kernels in periods `n − m, …, n − 1`](hyp:hw) then [`d_TV(law_n(w),
law'_n(w')) ≤ ρ^m`](goal), whatever [the two initial laws](hyp:hD,hD'). -/
theorem tv_law_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : C.Contraction ρ) {D D' : St → ℝ} (hD : IsProb D)
    (hD' : IsProb D') (w w' : ℕ → Bool) :
    ∀ m n, m ≤ n → (∀ j, n - m ≤ j → j < n → w j = w' j) →
      tv (C.law D w n) (C.law D' w' n) ≤ ρ ^ m
  | 0, n, _, _ => by
      rw [pow_zero]; exact tv_le_one (law_isProb hD w n) (law_isProb hD' w' n)
  | m + 1, 0, h, _ => absurd h (by omega)
  | m + 1, n + 1, h, hw => by
      simp only [law]
      rw [hw n (by omega) (by omega)]
      calc _ ≤ ρ * tv (C.law D w n) (C.law D' w' n) :=
            hc _ _ _ _ (law_isProb hD w n) (law_isProb hD' w' n)
        _ ≤ ρ * ρ ^ m := mul_le_mul_of_nonneg_left
            (tv_law_le hρ hc hD hD' w w' m n (by omega) fun j hj1 hj2 =>
              hw j (by omega) (by omega)) hρ
        _ = ρ ^ (m + 1) := by ring

/-- **Mixing for means.** Under [geometric mixing with rate `ρ ≥ 0`](hyp:hρ,hc) and [`|μ| ≤
Λ`](hyp:hΛ), if [`w`, `w'` agree on periods `t − m, …, t`](hyp:hm,hw) then [`|E[Y_t | w] − E[Y_t
| w']| ≤ 2Λρ^m`](goal), whatever [the two initial laws](hyp:hD,hD'). -/
theorem abs_mean_sub_le {ρ Λ : ℝ} (hρ : 0 ≤ ρ) (hc : C.Contraction ρ) (hΛ : C.Bounded Λ)
    {D D' : St → ℝ} (hD : IsProb D) (hD' : IsProb D') (w w' : ℕ → Bool) (t m : ℕ) (hm : m ≤ t)
    (hw : ∀ j, t - m ≤ j → j ≤ t → w j = w' j) :
    |C.mean D w t - C.mean D' w' t| ≤ 2 * Λ * ρ ^ m := by
  unfold mean
  rw [hw t (by omega) le_rfl]
  refine (abs_sum_sub_le fun s => hΛ t s _).trans ?_
  obtain ⟨s0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := D)
    (by rw [hD.2]; exact one_ne_zero)
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 s0 true)
  exact mul_le_mul_of_nonneg_left
    (tv_law_le hρ hc hD hD' w w' m t hm fun j hj1 hj2 => hw j hj1 hj2.le) (by positivity)

/-- [`|E[Y_t | w]| ≤ Λ`](goal) for [`|μ| ≤ Λ`](hyp:hΛ). -/
lemma abs_mean_le {Λ : ℝ} (hΛ : C.Bounded Λ) {D : St → ℝ} (hD : IsProb D) (w : ℕ → Bool)
    (t : ℕ) : |C.mean D w t| ≤ Λ :=
  abs_sum_le (law_isProb hD w t) fun s => hΛ t s _

/-! ### Estimands -/

variable (C)

/-- The [mean outcome under the always-treat history](goal) `E_{L_1^t}[Y_t]`, from [the law of
`S_0` after an always-treat past](hyp:D1). -/
noncomputable def mu1 (D1 : St → ℝ) (t : ℕ) : ℝ := C.mean D1 (fun _ => true) t

/-- The [mean outcome under the always-control history](goal) `E_{L_0^t}[Y_t]`. -/
noncomputable def mu0 (D0 : St → ℝ) (t : ℕ) : ℝ := C.mean D0 (fun _ => false) t

/-- The [stable treatment effect](goal) `τ_t` (Definition 1). -/
noncomputable def tau (D1 D0 : St → ℝ) (t : ℕ) : ℝ := C.mu1 D1 t - C.mu0 D0 t

end Chain

/-- The [filtered average treatment effect](goal) `τ_FATE^{(l,b)}` over [`k` blocks of length
`l` with burn-in `b`](hyp:k,l,b): the average of `τ` over positions `b, …, l − 1` of each block. -/
noncomputable def fate (τ : ℕ → ℝ) (k l b : ℕ) : ℝ :=
  (∑ i ∈ range k, ∑ s ∈ Ico b l, τ (i * l + s)) / (k * ((l : ℝ) - b))

/-- The [global average treatment effect](goal) `τ_GATE` over the horizon `T = k l`. -/
noncomputable def gate (τ : ℕ → ℝ) (k l : ℕ) : ℝ :=
  (∑ i ∈ range k, ∑ s ∈ range l, τ (i * l + s)) / (k * (l : ℝ))

/-- **GATE splits into FATE and the burn-in average.** For [`0 < k`, `b < l`](hyp:hk,hbl),
[`τ_GATE = ((l − b)/l) τ_FATE + (1/(kl)) Σ_i Σ_{s<b} τ_{il+s}`](goal). -/
lemma gate_eq (τ : ℕ → ℝ) {k l b : ℕ} (hk : 0 < k) (hbl : b < l) :
    gate τ k l = ((l : ℝ) - b) / l * fate τ k l b
      + (∑ i ∈ range k, ∑ s ∈ range b, τ (i * l + s)) / (k * (l : ℝ)) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsplit : ∀ i, ∑ s ∈ range l, τ (i * l + s)
      = ∑ s ∈ range b, τ (i * l + s) + ∑ s ∈ Ico b l, τ (i * l + s) := fun i =>
    (Finset.sum_range_add_sum_Ico _ hbl.le).symm
  unfold gate fate
  simp_rw [hsplit, Finset.sum_add_distrib]
  field_simp
  ring

/-- **Burn-in bias identity** (proof of Lemma 11). For [`0 < k`, `b < l`](hyp:hk,hbl),
[`τ_FATE − τ_GATE = Σ_i Σ_{s<b} Σ_{b≤s'<l} (τ_{il+s'} − τ_{il+s}) / (k l (l − b))`](goal): each
burn-in period is compared with each focal period of its own block. -/
lemma fate_sub_gate (τ : ℕ → ℝ) {k l b : ℕ} (hk : 0 < k) (hbl : b < l) :
    fate τ k l b - gate τ k l
      = (∑ i ∈ range k, ∑ s ∈ range b, ∑ s' ∈ Ico b l, (τ (i * l + s') - τ (i * l + s)))
        / (k * (l : ℝ) * ((l : ℝ) - b)) := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : ((Ico b l).card : ℝ) = (l : ℝ) - b := by
    rw [Nat.card_Ico, Nat.cast_sub hbl.le]
  have hinner : ∀ i, ∑ s ∈ range b, ∑ s' ∈ Ico b l, (τ (i * l + s') - τ (i * l + s))
      = (b : ℝ) * ∑ s' ∈ Ico b l, τ (i * l + s') - ((l : ℝ) - b) * ∑ s ∈ range b,
      τ (i * l + s) := by
    intro i
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, card_range,
      Finset.mul_sum]
  rw [gate_eq τ hk hbl]
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold fate
  field_simp
  ring

/-- **Theorem 1 / Lemma 11, burn-in bias.** If [`τ` varies by at most `Ψ` over the horizon](hyp:hΨ)
then [`|τ_FATE^{(l,b)} − τ_GATE| ≤ Ψ b / l`](goal), for [`0 < k`, `b < l`](hyp:hk,hbl). -/
theorem abs_fate_sub_gate_le (τ : ℕ → ℝ) {k l b : ℕ} (hk : 0 < k) (hbl : b < l) {Ψ : ℝ}
    (hΨ : ∀ t t', t < k * l → t' < k * l → |τ t - τ t'| ≤ Ψ) :
    |fate τ k l b - gate τ k l| ≤ Ψ * b / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : ((Ico b l).card : ℝ) = (l : ℝ) - b := by
    rw [Nat.card_Ico, Nat.cast_sub hbl.le]
  have hin : ∀ i ∈ range k, ∀ s, s < l → i * l + s < k * l := fun i hi s hs => by
    have := mem_range.mp hi
    nlinarith
  have hden : (0 : ℝ) < k * l * ((l : ℝ) - b) := by positivity
  rw [fate_sub_gate τ hk hbl, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∑ i ∈ range k, ∑ s ∈ range b, ∑ s' ∈ Ico b l, (τ (i * l + s') - τ (i * l + s))|
      ≤ ∑ i ∈ range k, ∑ s ∈ range b, ∑ s' ∈ Ico b l, Ψ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' hs' => ?_)
        exact hΨ _ _ (hin i hi s' (mem_Ico.mp hs').2)
          (hin i hi s (by have := mem_range.mp hs; omega))
    _ = Ψ * b / l * (k * l * ((l : ℝ) - b)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, card_range]
        field_simp

end HuWager
