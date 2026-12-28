/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5), §2: the
Markov model for temporal carryovers (Assumptions 1 and 2), the estimands (Definition 1 and
eq. (lbfate) of Theorem 1) and the burn-in part of Theorem 1 (Lemma 11).

Periods are 0-indexed, as are blocks and positions in a block: block `i < k` holds the periods
`i l + s`, `s < l`. The paper's period `(i − 1) l + s` with `s ∈ {1, …, l}` is our `(i − 1, s − 1)`;
its burn-in `s ≤ b` is our `s < b`. The state space is an arbitrary measurable space, as in the
paper.

* `tv`: the total variation distance `sup_A |f(A) − g(A)|` of two probability measures, half of
  Mathlib's `tvDist` (which takes values in `[0, 2]`). `abs_integral_sub_le`: means of a function
  bounded by `Λ` differ by at most `2Λ tv f g`.
* `Chain`: Markov kernels `P n w` for the transition from period `n` to `n + 1` under treatment `w`
  and mean outcomes `μ t s w = μ_t(s, w)` (Assumption 1, `S_{t+1} ~ P_t^{W_t}(S_t)`, `Y_t = μ_t(S_t,
  W_t) + ε_t`). `law D w n` is the law of `S_n` given the treatment path `w` and the law `D` of
  `S_0`; `mean D w t = E[Y_t | W = w]`. The pre-experiment history enters only through `D`.
* `Contraction ρ T` is Assumption 2 with `ρ = e^{−1/t_mix}` over a horizon of `T` periods.
* `tv_law_le`, `abs_mean_sub_le`: paths that agree on periods `t − m, …, t` give means within
  `2Λρ^m`, from any two initial laws. This is the mixing step in the proofs of Lemmas 11 and 16.
  The bound `|μ_t(S_t, W_t)| ≤ Λ` is needed only almost surely, under the two state laws.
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
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import PaperLib.Probability.Moments.TvCovariance

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace HuWager

/-! ### Total variation -/

section TV

variable {St : Type*} [MeasurableSpace St]

/-- The [total variation distance](goal) `sup_A |f(A) − g(A)|` of [two laws](hyp:f,g), which is
half of Mathlib's `tvDist`. Probability measures are at distance at most 1 (`tv_le_one`). -/
noncomputable def tv (f g : Measure St) : ℝ := tvDist f g / 2

lemma tv_nonneg (f g : Measure St) : 0 ≤ tv f g :=
  div_nonneg tvDist_nonneg zero_le_two

lemma tv_le_one (f g : Measure St) [IsProbabilityMeasure f] [IsProbabilityMeasure g] :
    tv f g ≤ 1 := by
  have h : tvDist f g ≤ f.real Set.univ + g.real Set.univ := tvDist_le_add
  rw [probReal_univ, probReal_univ] at h
  unfold tv
  linarith

/-- **Means move by at most `2Λ` times the total variation.** For [a function bounded by `Λ` almost
surely under both laws](hyp:hf,hg), [`|∫ φ df − ∫ φ dg| ≤ 2Λ d_TV(f, g)`](goal). -/
lemma abs_integral_sub_le {f g : Measure St} [IsFiniteMeasure f] [IsFiniteMeasure g]
    {φ : St → ℝ} (hφ : Measurable φ) {Λ : ℝ} (hf : ∀ᵐ s ∂f, |φ s| ≤ Λ)
    (hg : ∀ᵐ s ∂g, |φ s| ≤ Λ) :
    |∫ s, φ s ∂f - ∫ s, φ s ∂g| ≤ 2 * Λ * tv f g := by
  have h := abs_integral_sub_le_bound_mul_tvDist_of_aestronglyMeasurable
    hφ.aestronglyMeasurable hf hg
  unfold tv
  linarith

end TV

/-! ### The Markov model -/

/-- A [time-inhomogeneous Markov decision process](goal) (Assumption 1) on an arbitrary measurable
state space: [Markov kernels](hyp:P) `P n w` for the transition out of period `n` under treatment
`w`, and [measurable mean outcomes](hyp:μ) `μ t s w = μ_t(s, w)`. -/
structure Chain (St : Type*) [MeasurableSpace St] where
  /-- The transition kernel at step `n` under treatment `w`. -/
  P : ℕ → Bool → Kernel St St
  isMarkov : ∀ n w, IsMarkovKernel (P n w)
  /-- The mean outcome `μ t s w` at step `t` in state `s` under treatment `w`. -/
  μ : ℕ → St → Bool → ℝ
  measurable_μ : ∀ t w, Measurable fun s => μ t s w

namespace Chain

variable {St : Type*} [MeasurableSpace St] (C : Chain St)

instance (n : ℕ) (w : Bool) : IsMarkovKernel (C.P n w) := C.isMarkov n w

/-- The [law of `S_n`](goal) given [the treatment path `w`](hyp:w) and [the law `D` of
`S_0`](hyp:D). -/
noncomputable def law (D : Measure St) (w : ℕ → Bool) : ℕ → Measure St
  | 0 => D
  | n + 1 => C.P n (w n) ∘ₘ law D w n

/-- The [conditional mean outcome](goal) `E[Y_t | W = w] = ∫ μ_t(s, w_t) P(S_t ∈ ds)`. -/
noncomputable def mean (D : Measure St) (w : ℕ → Bool) (t : ℕ) : ℝ :=
  ∫ s, C.μ t s (w t) ∂(C.law D w t)

/-- **Geometric mixing** (Assumption 2) with [rate `ρ = e^{−1/t_mix}`](hyp:ρ) over [a horizon of
`T` periods](hyp:T): every kernel of the experiment contracts total variation by `ρ`. -/
def Contraction (ρ : ℝ) (T : ℕ) : Prop :=
  ∀ n < T, ∀ (v : Bool) (f g : Measure St), IsProbabilityMeasure f → IsProbabilityMeasure g →
    tv (C.P n v ∘ₘ f) (C.P n v ∘ₘ g) ≤ ρ * tv f g

variable {C}

instance law_isProb (D : Measure St) [IsProbabilityMeasure D] (w : ℕ → Bool) (n : ℕ) :
    IsProbabilityMeasure (C.law D w n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure D›
  | succ n ih => unfold law; infer_instance

/-- **Mixing for state laws.** Under [geometric mixing with rate `ρ ≥ 0`](hyp:hρ,hc), if
[`w`, `w'` use the same kernels in periods `n − m, …, n − 1`](hyp:hw) then [`d_TV(law_n(w),
law'_n(w')) ≤ ρ^m`](goal), whatever [the two initial laws](hyp:D,D'). -/
theorem tv_law_le {ρ : ℝ} {T : ℕ} (hρ : 0 ≤ ρ) (hc : C.Contraction ρ T) (D D' : Measure St)
    [IsProbabilityMeasure D] [IsProbabilityMeasure D'] (w w' : ℕ → Bool) :
    ∀ m n, m ≤ n → n ≤ T → (∀ j, n - m ≤ j → j < n → w j = w' j) →
      tv (C.law D w n) (C.law D' w' n) ≤ ρ ^ m
  | 0, n, _, _, _ => by rw [pow_zero]; exact tv_le_one _ _
  | m + 1, 0, h, _, _ => absurd h (by omega)
  | m + 1, n + 1, h, hn, hw => by
      simp only [law]
      rw [hw n (by omega) (by omega)]
      calc _ ≤ ρ * tv (C.law D w n) (C.law D' w' n) :=
            hc n (by omega) _ _ _ inferInstance inferInstance
        _ ≤ ρ * ρ ^ m := mul_le_mul_of_nonneg_left
            (tv_law_le hρ hc D D' w w' m n (by omega) (by omega) fun j hj1 hj2 =>
              hw j (by omega) (by omega)) hρ
        _ = ρ ^ (m + 1) := by ring

/-- An almost sure bound on a function under a probability law is nonnegative. -/
lemma nonneg_of_ae_abs_le {f : Measure St} [IsProbabilityMeasure f] {φ : St → ℝ} {Λ : ℝ}
    (h : ∀ᵐ s ∂f, |φ s| ≤ Λ) : 0 ≤ Λ := by
  obtain ⟨s, hs⟩ := h.exists
  exact (abs_nonneg _).trans hs

/-- **Mixing for means.** Under [geometric mixing with rate `ρ ≥ 0`](hyp:hρ,hc) and [`|μ_t(S_t,
W_t)| ≤ Λ` almost surely under both laws](hyp:hb,hb'), if [`w`, `w'` agree on periods `t − m, …,
t`](hyp:hm,hw) then [`|E[Y_t | w] − E[Y_t | w']| ≤ 2Λρ^m`](goal), whatever [the two initial
laws](hyp:D,D'). -/
theorem abs_mean_sub_le {ρ Λ : ℝ} {T : ℕ} (hρ : 0 ≤ ρ) (hc : C.Contraction ρ T)
    (D D' : Measure St) [IsProbabilityMeasure D] [IsProbabilityMeasure D'] (w w' : ℕ → Bool)
    (t m : ℕ) (hm : m ≤ t) (ht : t ≤ T) (hw : ∀ j, t - m ≤ j → j ≤ t → w j = w' j)
    (hb : ∀ᵐ s ∂(C.law D w t), |C.μ t s (w t)| ≤ Λ)
    (hb' : ∀ᵐ s ∂(C.law D' w' t), |C.μ t s (w' t)| ≤ Λ) :
    |C.mean D w t - C.mean D' w' t| ≤ 2 * Λ * ρ ^ m := by
  have hΛ0 : 0 ≤ Λ := nonneg_of_ae_abs_le hb
  unfold mean
  rw [hw t (by omega) le_rfl] at hb ⊢
  refine (abs_integral_sub_le (C.measurable_μ t _) hb hb').trans ?_
  exact mul_le_mul_of_nonneg_left
    (tv_law_le hρ hc D D' w w' m t hm ht fun j hj1 hj2 => hw j hj1 hj2.le) (by positivity)

/-- [`|E[Y_t | w]| ≤ Λ`](goal) when [`|μ_t(S_t, W_t)| ≤ Λ` almost surely](hyp:hb). -/
lemma abs_mean_le {Λ : ℝ} {D : Measure St} [IsProbabilityMeasure D] {w : ℕ → Bool} {t : ℕ}
    (hb : ∀ᵐ s ∂(C.law D w t), |C.μ t s (w t)| ≤ Λ) : |C.mean D w t| ≤ Λ := by
  have hb2 : ∀ᵐ s ∂(C.law D w t), ‖C.μ t s (w t)‖ ≤ Λ := hb
  have h := norm_integral_le_of_norm_le_const hb2
  rw [probReal_univ, mul_one] at h
  exact h

/-! ### Estimands -/

variable (C)

/-- The [mean outcome under the always-treat history](goal) `E_{L_1^t}[Y_t]`, from [the law of
`S_0` after an always-treat past](hyp:D1). -/
noncomputable def mu1 (D1 : Measure St) (t : ℕ) : ℝ := C.mean D1 (fun _ => true) t

/-- The [mean outcome under the always-control history](goal) `E_{L_0^t}[Y_t]`. -/
noncomputable def mu0 (D0 : Measure St) (t : ℕ) : ℝ := C.mean D0 (fun _ => false) t

/-- The [stable treatment effect](goal) `τ_t` (Definition 1). -/
noncomputable def tau (D1 D0 : Measure St) (t : ℕ) : ℝ := C.mu1 D1 t - C.mu0 D0 t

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
