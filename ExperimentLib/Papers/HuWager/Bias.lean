/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): the bias of the
regular switchback (difference-in-means) estimator (Theorem 1, Lemma 11) and of the bias-corrected
estimator (Theorem 5, Lemma 16), with explicit constants and no `O(·)` terms.

An estimator linear in the outcomes has expectation `E_z[Σ_t c_t(z) E[Y_t | W = path(z)]]`: the
noise has conditional mean zero and the state law given the assignment is `law D (path z)`. So
each estimator is represented by its conditional mean given `z`, as a function of a mean profile
`m z t`. Two profiles are used:

* `mAct`: the experiment's means `E[Y_t | W = path z]`, from the law `D` of `S_0`;
* `mPure`: the no-carryover profile `μ_t^{(W_t)}` (the pure-history means at the assigned arm).

Results:

* `dmGiven`, `Ez_dm_pure`: with no carryover, `E[τ̂_DM] = (1 − 2^{−k}) τ_FATE` exactly; the
  paper's `O(2^{−k})` is the event `k_1 ∈ {0, k}`.
* `dm_carry_le`: `|E τ̂_DM(mAct) − E τ̂_DM(mPure)| ≤ (1 − 2^{−k}) 4Λ Σ_{s=b}^{l−1} ρ^s / (l − b)`.
* `dm_bias_le` (Theorem 1 / Lemma 11, bias): `|E τ̂_DM − τ_FATE| ≤ (1 − 2^{−k}) 4Λ ρ^b (1 −
  ρ^{l−b})/((1 − ρ)(l − b)) + 2^{−k} |τ_FATE|`; `dm_bias_le_paper`: the paper's form
  `4Λρ^b/((1 − ρ)(l − b)) + 2Λ 2^{−k}`.
* `bcGiven`, `bc_carry_le`, `bc_bias_le` (Theorem 5 / Lemma 16, mixing part):
  `|E τ̂_BC − τ_GATE − design| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)`, where `design = E τ̂_BC(mPure) −
  τ_GATE` is the estimator's bias without carryover.
* `bc_design_eq`: `design = −((l − b)/l) 2^{−k} τ_FATE + (1/l) Σ_i (A_i − 1/k) Σ_{s<b} τ_{il+s}`
  with `A_i = E[1{Z_i = Z_{i−1} = 1}/k_{11}]` (`A_0 = 0`). `Weights.lean` proves
  `Σ_i |A_i − 1/k| ≤ 38/k`, which gives Theorem 5's `O(1/k)`. The weights are not uniform, and in an
  example the term is of exact order `1/k` (Python), so it is not `O(2^{−k})`.
-/
module

public import ExperimentLib.Papers.HuWager.Design
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace HuWager

open Chain

variable {St : Type*} [MeasurableSpace St] {k : ℕ}

/-! ### Estimators as functions of a mean profile -/

/-- The [difference-in-means weight of block `i`](goal): `1{Z_i = 1}/k_1 − 1{Z_i = 0}/k_0`
(`0/0 = 0`). -/
noncomputable def wDM (z : Fin k → Bool) (i : Fin k) : ℝ :=
  (if z i then 1 / k1 z else 0) - (if z i then 0 else 1 / k0 z)

/-- The [regular switchback estimator's conditional mean](goal) given [`Z = z`](hyp:z), for [a
mean profile `m`](hyp:m): eq. (DM) with `Y_t` replaced by `m z t`. -/
noncomputable def dmGiven (l b : ℕ) (m : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) : ℝ :=
  (∑ i : Fin k, ∑ s ∈ Ico b l, wDM z i * m z (i * l + s)) / ((l : ℝ) - b)

/-- The [burn-in part of the bias-corrected estimator](goal): the burn-in periods of blocks
`i ≥ 1` without a switch, weighted by `±1/(l k_{ww})`. -/
noncomputable def burnGiven (l b : ℕ) (m : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) : ℝ :=
  (∑ i : Fin k, ∑ s ∈ range b, (wb true z i - wb false z i) * m z (i * l + s)) / l

/-- The [bias-corrected estimator's conditional mean](goal), eq. (IPW):
`((l − b)/l) τ̂_DM + burnGiven`. -/
noncomputable def bcGiven (l b : ℕ) (m : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) : ℝ :=
  ((l : ℝ) - b) / l * dmGiven l b m z + burnGiven l b m z

/-- The [experiment's mean profile](goal) `E[Y_t | W = path z]`. -/
noncomputable def mAct (C : Chain St) (D : Measure St) (l : ℕ) (z : Fin k → Bool) (t : ℕ) : ℝ :=
  C.mean D (path l z) t

/-- The [no-carryover mean profile](goal): the pure-history mean at the assigned arm. -/
noncomputable def mPure (C : Chain St) (D1 D0 : Measure St) (l : ℕ) (z : Fin k → Bool)
    (t : ℕ) : ℝ :=
  if path l z t then C.mu1 D1 t else C.mu0 D0 t

/-- [Mean outcomes are bounded by `Λ` almost surely](goal) (Theorem 1's `|μ_t(S_t, W_t)| ≤ Λ`
a.s.) over the horizon `T = k l`: under every assignment of the experiment, started from [the law
`D` of `S_0`](hyp:D), and under the always-treat and always-control histories that define the
estimands, started from [`D1` and `D0`](hyp:D1,D0). -/
def SwitchbackBounded (C : Chain St) (Λ : ℝ) (D D1 D0 : Measure St) (k l : ℕ) : Prop :=
  (∀ (z : Fin k → Bool), ∀ t < k * l, ∀ᵐ s ∂(C.law D (path l z) t), |C.μ t s (path l z t)| ≤ Λ) ∧
    (∀ t < k * l, ∀ᵐ s ∂(C.law D1 (fun _ => true) t), |C.μ t s true| ≤ Λ) ∧
    ∀ t < k * l, ∀ᵐ s ∂(C.law D0 (fun _ => false) t), |C.μ t s false| ≤ Λ

/-- [A bound at every state, period and arm](hyp:h) implies [the almost sure bound](goal). -/
lemma SwitchbackBounded.of_forall {C : Chain St} {Λ : ℝ} (h : ∀ t s v, |C.μ t s v| ≤ Λ)
    (D D1 D0 : Measure St) (k l : ℕ) : SwitchbackBounded C Λ D D1 D0 k l :=
  ⟨fun _ _ _ => ae_of_all _ fun _ => h _ _ _, fun _ _ => ae_of_all _ fun _ => h _ _ _,
    fun _ _ => ae_of_all _ fun _ => h _ _ _⟩

lemma SwitchbackBounded.nonneg {C : Chain St} {Λ : ℝ} {D D1 D0 : Measure St}
    [IsProbabilityMeasure D1] {k l : ℕ} (h : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hl : 0 < l) : 0 ≤ Λ :=
  nonneg_of_ae_abs_le (h.2.1 0 (Nat.mul_pos hk hl))

/-- [`|τ_t| ≤ 2Λ`](goal) over the horizon. -/
lemma SwitchbackBounded.abs_tau_le {C : Chain St} {Λ : ℝ} {D D1 D0 : Measure St}
    [IsProbabilityMeasure D1] [IsProbabilityMeasure D0] {k l : ℕ}
    (h : SwitchbackBounded C Λ D D1 D0 k l) : ∀ t < k * l, |C.tau D1 D0 t| ≤ 2 * Λ := by
  intro t ht
  unfold tau mu1 mu0
  refine (abs_sub _ _).trans ?_
  have h1 := abs_mean_le (w := fun _ => true) (h.2.1 t ht)
  have h0 := abs_mean_le (w := fun _ => false) (h.2.2 t ht)
  linarith

/-- Period `i l + s` lies in the horizon. -/
lemma block_lt (i : Fin k) {l s : ℕ} (hs : s < l) : (i : ℕ) * l + s < k * l :=
  calc (i : ℕ) * l + s < (i : ℕ) * l + l := by omega
    _ = ((i : ℕ) + 1) * l := by ring
    _ ≤ k * l := Nat.mul_le_mul_right l i.isLt

/-! ### Mixing applied to the switchback -/

section Mixing

variable {C : Chain St} {D D1 D0 : Measure St} [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
  [IsProbabilityMeasure D0] {ρ Λ : ℝ}

/-- If [the path is constant `w` on periods `t − m, …, t`](hyp:hw) then [`|m_act − m_pure| ≤
2Λρ^m` at `t`](goal). -/
lemma abs_mAct_sub_mPure {l : ℕ} (hρ : 0 ≤ ρ) (hc : C.Contraction ρ (k * l))
    (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (z : Fin k → Bool) (w : Bool) (t m : ℕ)
    (hm : m ≤ t) (ht : t < k * l) (hw : ∀ j, t - m ≤ j → j ≤ t → path l z j = w) :
    |mAct C D l z t - mPure C D1 D0 l z t| ≤ 2 * Λ * ρ ^ m := by
  unfold mAct mPure
  have hb := hΛ.1 z t ht
  rw [hw t (by omega) le_rfl]
  cases w
  · exact abs_mean_sub_le hρ hc D D0 _ _ t m hm ht.le (fun j h1 h2 => hw j h1 h2) hb
      (hΛ.2.2 t ht)
  · exact abs_mean_sub_le hρ hc D D1 _ _ t m hm ht.le (fun j h1 h2 => hw j h1 h2) hb
      (hΛ.2.1 t ht)

/-- **Focal periods.** At [position `s < l`](hyp:hs) of [block `i`](hyp:i), `|m_act − m_pure| ≤
2Λρ^s` ([`s` transitions since the block started](goal)): the proof of Lemma 11's
`2Λ e^{−(t−1)/t_mix}` for the 1-indexed `t = s + 1`. -/
lemma abs_mAct_sub_mPure_block {l : ℕ} (hρ : 0 ≤ ρ)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (z : Fin k → Bool)
    (i : Fin k)
    {s : ℕ} (hs : s < l) :
    |mAct C D l z (i * l + s) - mPure C D1 D0 l z (i * l + s)| ≤ 2 * Λ * ρ ^ s := by
  refine abs_mAct_sub_mPure hρ hc hΛ z (z i) _ s (by omega) (block_lt i hs) fun j h1 h2 => ?_
  have hj : j = (i : ℕ) * l + (j - i * l) := by omega
  rw [hj, path_block z i (by omega), zz_fin]

/-- **Burn-in periods without a switch.** If [`Z_i = Z_{i−1} = w`](hyp:hp) then at [position
`s < l`](hyp:hs) of block `i`, [`|m_act − m_pure| ≤ 2Λρ^{l+s}`](goal). -/
lemma abs_mAct_sub_mPure_burnin {l : ℕ} (hρ : 0 ≤ ρ)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (z : Fin k → Bool)
    (i : Fin k)
    (w : Bool) (hp : prw w z i) {s : ℕ} (hs : s < l) :
    |mAct C D l z (i * l + s) - mPure C D1 D0 l z (i * l + s)| ≤ 2 * Λ * ρ ^ (l + s) := by
  obtain ⟨hi, hzi, hzp⟩ := hp
  refine abs_mAct_sub_mPure hρ hc hΛ z w _ (l + s) (by nlinarith) (block_lt i hs) fun j h1 h2 => ?_
  by_cases hj : j < (i : ℕ) * l
  · have he : j = ((i : ℕ) - 1) * l + (j - ((i : ℕ) - 1) * l) := by
      have : ((i : ℕ) - 1) * l ≤ j := by
        have e : (i : ℕ) * l + s - (l + s) = ((i : ℕ) - 1) * l := by
          rw [Nat.sub_mul, one_mul]; omega
        omega
      omega
    have hlt : j - ((i : ℕ) - 1) * l < l := by
      have : (i : ℕ) * l = ((i : ℕ) - 1) * l + l := by
        rw [Nat.sub_mul, one_mul]
        have : l ≤ (i : ℕ) * l := Nat.le_mul_of_pos_left l hi
        omega
      omega
    rw [he, path_block z _ hlt, hzp]
  · have he : j = (i : ℕ) * l + (j - i * l) := by omega
    rw [he, path_block z i (by omega), zz_fin, hzi]

end Mixing

/-! ### Expectation over the design -/

lemma Ez_sub (f g : (Fin k → Bool) → ℝ) : Ez f - Ez g = Ez (fun z => f z - g z) := by
  unfold Ez; rw [← sub_div, ← Finset.sum_sub_distrib]

lemma abs_Ez_le (f : (Fin k → Bool) → ℝ) : |Ez f| ≤ Ez (fun z => |f z|) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  unfold Ez
  rw [abs_div, abs_of_pos h2k]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) h2k.le

lemma Ez_add (f g : (Fin k → Bool) → ℝ) : Ez f + Ez g = Ez (fun z => f z + g z) := by
  unfold Ez; rw [← add_div, ← Finset.sum_add_distrib]

lemma Ez_const_mul (c : ℝ) (f : (Fin k → Bool) → ℝ) : c * Ez f = Ez (fun z => c * f z) := by
  unfold Ez; rw [mul_div_assoc', Finset.mul_sum]

lemma Ez_mono {f g : (Fin k → Bool) → ℝ} (h : ∀ z, f z ≤ g z) : Ez f ≤ Ez g := by
  unfold Ez
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (by positivity)

/-! ### Difference in means -/

section DM

variable (C : Chain St) (D D1 D0 : Measure St)

lemma wDM_mul_ite (z : Fin k → Bool) (i : Fin k) (a c : ℝ) :
    wDM z i * (if z i then a else c)
      = (if z i then 1 / k1 z else 0) * a - (if z i then 0 else 1 / k0 z) * c := by
  unfold wDM; cases z i <;> simp

lemma abs_wDM (z : Fin k → Bool) (i : Fin k) :
    |wDM z i| = (if z i then 1 / k1 z else 0) + (if z i then 0 else 1 / k0 z) := by
  have h1 : 0 ≤ k1 z := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have h0 : 0 ≤ k0 z := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  unfold wDM
  cases z i
  · simp only [Bool.false_eq_true, ite_false, zero_sub, zero_add, abs_neg]
    exact abs_of_nonneg (div_nonneg zero_le_one h0)
  · simp only [ite_true, sub_zero, add_zero]
    exact abs_of_nonneg (div_nonneg zero_le_one h1)

lemma sum_wDM_mul_ite (hk : 0 < k) (i : Fin k) (a c : ℝ) :
    ∑ z : Fin k → Bool, wDM z i * (if z i then a else c) = (2 ^ k - 1) / k * (a - c) := by
  simp_rw [wDM_mul_ite, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_ind_div_k1 hk,
    sum_ind_div_k0 hk]
  ring

lemma sum_abs_wDM (hk : 0 < k) (i : Fin k) :
    ∑ z : Fin k → Bool, |wDM z i| = 2 * ((2 ^ k - 1) / k) := by
  simp_rw [abs_wDM, Finset.sum_add_distrib, sum_ind_div_k1 hk, sum_ind_div_k0 hk]
  ring

lemma mPure_block (l : ℕ) (z : Fin k → Bool) (i : Fin k) {s : ℕ} (hs : s < l) :
    mPure C D1 D0 l z (i * l + s)
      = if z i then C.mu1 D1 (i * l + s) else C.mu0 D0 (i * l + s) := by
  unfold mPure; rw [path_block z i hs, zz_fin]

lemma pow_half_eq (k : ℕ) : (2 ^ k - 1 : ℝ) / k / 2 ^ k = (1 - (1 / 2) ^ k) / k := by
  have : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [one_div_pow]
  field_simp

/-- **No carryover: the difference in means has mean `(1 − 2^{−k}) τ_FATE`.** For [`0 < k`, `b <
l`](hyp:hk,hbl), [`E τ̂_DM(mPure) = (1 − 2^{−k}) τ_FATE^{(l,b)}`](goal). -/
theorem Ez_dm_pure {l b : ℕ} (hk : 0 < k) (hbl : b < l) :
    Ez (k := k) (dmGiven l b (mPure C D1 D0 l)) = (1 - (1 / 2) ^ k) * fate (C.tau D1 D0) k l b := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Ez dmGiven fate
  rw [← Finset.sum_div]
  have hsum : ∑ z : Fin k → Bool, ∑ i : Fin k, ∑ s ∈ Ico b l,
      wDM z i * mPure C D1 D0 l z (i * l + s)
      = (2 ^ k - 1) / k * ∑ i ∈ range k, ∑ s ∈ Ico b l, C.tau D1 D0 (i * l + s) := by
    rw [Finset.sum_comm]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ s ∈ Ico b l, C.tau D1 D0 (i * l + s)) k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp_rw [mPure_block C D1 D0 l _ i (mem_Ico.mp hs).2]
    rw [sum_wDM_mul_ite hk]
    rfl
  rw [hsum]
  have := pow_half_eq k
  field_simp
  field_simp at this
  linear_combination ((∑ i ∈ range k, ∑ s ∈ Ico b l, C.tau D1 D0 (i * l + s))) * this

lemma dmGiven_sub (l b : ℕ) (m m' : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) :
    dmGiven l b m z - dmGiven l b m' z = dmGiven l b (fun z t => m z t - m' z t) z := by
  unfold dmGiven
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

/-- [`|τ̂_DM(e)| ≤ Σ_i Σ_s |w_i| B_s/(l − b)`](goal) for [a profile bounded by `B_s` at focal
position `s`](hyp:he). -/
lemma abs_dmGiven_le {l b : ℕ} (hbl : b < l) (e : (Fin k → Bool) → ℕ → ℝ) (B : ℕ → ℝ)
    (z : Fin k → Bool) (he : ∀ (i : Fin k) s, s < l → |e z (i * l + s)| ≤ B s) :
    |dmGiven l b e z| ≤ (∑ i : Fin k, ∑ s ∈ Ico b l, |wDM z i| * B s) / ((l : ℝ) - b) := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  unfold dmGiven
  rw [abs_div, abs_of_pos hlb]
  refine div_le_div_of_nonneg_right ?_ hlb.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i s (mem_Ico.mp hs).2) (abs_nonneg _)

/-- [The design average of `|τ̂_DM(m_act − m_pure)|` is at most `(1 − 2^{−k}) 4Λ Σ_{s=b}^{l−1}
ρ^s/(l − b)`](goal), under [geometric mixing](hyp:hρ,hc) and [`|μ_t(S_t, W_t)| ≤ Λ`
a.s.](hyp:hΛ). -/
lemma Ez_abs_dm_carry_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    Ez (k := k) (fun z => |dmGiven l b (fun z t => mAct C D l z t - mPure C D1 D0 l z t) z|)
      ≤ (1 - (1 / 2) ^ k) * (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s) / ((l : ℝ) - b) := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  refine (Ez_mono fun z => abs_dmGiven_le hbl _ (fun s => 2 * Λ * ρ ^ s) z
    fun i s hs => abs_mAct_sub_mPure_block hρ hc hΛ z i hs).trans (le_of_eq ?_)
  unfold Ez
  rw [← Finset.sum_div, Finset.sum_comm]
  have hin : ∀ i : Fin k, ∑ z : Fin k → Bool, ∑ s ∈ Ico b l, |wDM z i| * (2 * Λ * ρ ^ s)
      = 2 * ((2 ^ k - 1) / k) * (2 * Λ * ∑ s ∈ Ico b l, ρ ^ s) := by
    intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_abs_wDM hk, Finset.mul_sum]
  simp_rw [hin, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := pow_half_eq k
  field_simp
  field_simp at this
  linear_combination (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s) * this

/-- **Carryover part of the difference-in-means bias.** Under [geometric mixing with rate
`ρ ≥ 0`](hyp:hρ,hc) and [`|μ_t(S_t, W_t)| ≤ Λ` a.s.](hyp:hΛ), for [`0 < k`, `b < l`](hyp:hk,hbl),
[`|E τ̂_DM − E τ̂_DM(mPure)| ≤ (1 − 2^{−k}) 4Λ Σ_{s=b}^{l−1} ρ^s/(l − b)`](goal). -/
theorem dm_carry_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (dmGiven l b (mAct C D l)) - Ez (k := k) (dmGiven l b (mPure C D1 D0 l))|
      ≤ (1 - (1 / 2) ^ k) * (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s) / ((l : ℝ) - b) := by
  rw [Ez_sub]
  simp_rw [dmGiven_sub]
  exact (abs_Ez_le _).trans (Ez_abs_dm_carry_le C D D1 D0 hρ hc hΛ hk hbl)

lemma abs_fate_le {τ : ℕ → ℝ} {k l b : ℕ} (hk : 0 < k) (hbl : b < l) {B : ℝ}
    (hτ : ∀ t < k * l, |τ t| ≤ B) : |fate τ k l b| ≤ B := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : ((Ico b l).card : ℝ) = (l : ℝ) - b := by
    rw [Nat.card_Ico, Nat.cast_sub hbl.le]
  have hden : (0 : ℝ) < k * ((l : ℝ) - b) := by positivity
  unfold fate
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∑ i ∈ range k, ∑ s ∈ Ico b l, τ (i * l + s)|
      ≤ ∑ i ∈ range k, ∑ s ∈ Ico b l, B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs =>
          hτ _ (block_lt ⟨i, mem_range.mp hi⟩ (mem_Ico.mp hs).2))
    _ = B * (k * ((l : ℝ) - b)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, card_range]; ring

lemma geom_Ico_eq {ρ : ℝ} (hρ1 : ρ < 1) {b l : ℕ} (hbl : b ≤ l) :
    ∑ s ∈ Ico b l, ρ ^ s = ρ ^ b * (1 - ρ ^ (l - b)) / (1 - ρ) := by
  rw [geom_sum_Ico hρ1.ne hbl]
  have : ρ ^ l = ρ ^ b * ρ ^ (l - b) := by rw [← pow_add]; congr 1; omega
  rw [this]
  have h1 : (1 : ℝ) - ρ ≠ 0 := by linarith
  have h2 : ρ - 1 ≠ 0 := by intro h; apply h1; linarith
  field_simp
  ring

/-- **Theorem 1 / Lemma 11, bias of the regular switchback estimator (explicit).** Under
[geometric mixing with rate `0 ≤ ρ < 1`](hyp:hρ,hρ1,hc) and [`|μ_t(S_t, W_t)| ≤ Λ`
a.s.](hyp:hΛ), for [`0 < k`, `b < l`](hyp:hk,hbl),
[`|E τ̂_DM − τ_FATE| ≤ (1 − 2^{−k}) 4Λρ^b(1 − ρ^{l−b})/((1 − ρ)(l − b)) + 2^{−k}|τ_FATE|`](goal). -/
theorem dm_bias_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (dmGiven l b (mAct C D l)) - fate (C.tau D1 D0) k l b|
      ≤ (1 - (1 / 2) ^ k) * (4 * Λ * (ρ ^ b * (1 - ρ ^ (l - b)) / (1 - ρ))) / ((l : ℝ) - b)
        + (1 / 2) ^ k * |fate (C.tau D1 D0) k l b| := by
  have hcar := dm_carry_le C D D1 D0 hρ hc hΛ hk hbl
  rw [geom_Ico_eq hρ1 hbl.le] at hcar
  have hpure := Ez_dm_pure C D1 D0 hk hbl
  have e : Ez (k := k) (dmGiven l b (mAct C D l)) - fate (C.tau D1 D0) k l b
      = (Ez (k := k) (dmGiven l b (mAct C D l)) - Ez (k := k) (dmGiven l b (mPure C D1 D0 l)))
        - (1 / 2) ^ k * fate (C.tau D1 D0) k l b := by rw [hpure]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add hcar (le_of_eq ?_))
  rw [abs_mul, abs_of_pos (by positivity)]

/-- **Theorem 1, bias, in the paper's form.** Under the same hypotheses,
[`|E τ̂_DM − τ_FATE| ≤ 4Λρ^b/((1 − ρ)(l − b)) + 2Λ 2^{−k}`](goal): the paper's `O(2^{−k})` is at
most `2Λ 2^{−k}`. -/
theorem dm_bias_le_paper [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (dmGiven l b (mAct C D l)) - fate (C.tau D1 D0) k l b|
      ≤ 4 * Λ * ρ ^ b / ((1 - ρ) * ((l : ℝ) - b)) + 2 * Λ * (1 / 2) ^ k := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk (by omega)
  have hf := abs_fate_le (b := b) (l := l) hk hbl hΛ.abs_tau_le (k := k)
  refine (dm_bias_le C D D1 D0 hρ hρ1 hc hΛ hk hbl).trans (add_le_add ?_ ?_)
  · have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h2 : (1 / 2 : ℝ) ^ k ≥ 0 := by positivity
    have hq : 0 ≤ ρ ^ (l - b) := pow_nonneg hρ _
    have hq1 : ρ ^ (l - b) ≤ 1 := pow_le_one₀ hρ hρ1.le
    have h1ρ : 0 < 1 - ρ := by linarith
    rw [div_le_div_iff₀ hlb (by positivity)]
    have hb0 : 0 ≤ ρ ^ b := pow_nonneg hρ _
    have key : (1 - (1 / 2 : ℝ) ^ k) * (4 * Λ * (ρ ^ b * (1 - ρ ^ (l - b)) / (1 - ρ)))
        ≤ 4 * Λ * ρ ^ b / (1 - ρ) := by
      rw [show 4 * Λ * (ρ ^ b * (1 - ρ ^ (l - b)) / (1 - ρ))
          = 4 * Λ * ρ ^ b / (1 - ρ) * (1 - ρ ^ (l - b)) by ring]
      have hA : 0 ≤ 4 * Λ * ρ ^ b / (1 - ρ) := by positivity
      nlinarith [mul_nonneg hA hq, mul_nonneg (mul_nonneg hA h2)
        (by linarith : 0 ≤ 1 - ρ ^ (l - b))]
    calc (1 - (1 / 2 : ℝ) ^ k) * (4 * Λ * (ρ ^ b * (1 - ρ ^ (l - b)) / (1 - ρ)))
           * ((1 - ρ) * ((l : ℝ) - b))
        ≤ 4 * Λ * ρ ^ b / (1 - ρ) * ((1 - ρ) * ((l : ℝ) - b)) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = 4 * Λ * ρ ^ b * ((l : ℝ) - b) := by field_simp
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hf (by positivity)

end DM

/-! ### The bias-corrected estimator -/

section BC

variable (C : Chain St) (D D1 D0 : Measure St)

lemma burnGiven_sub (l b : ℕ) (m m' : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) :
    burnGiven l b m z - burnGiven l b m' z = burnGiven l b (fun z t => m z t - m' z t) z := by
  unfold burnGiven
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

lemma bcGiven_sub (l b : ℕ) (m m' : (Fin k → Bool) → ℕ → ℝ) (z : Fin k → Bool) :
    bcGiven l b m z - bcGiven l b m' z = bcGiven l b (fun z t => m z t - m' z t) z := by
  unfold bcGiven
  rw [← dmGiven_sub, ← burnGiven_sub]
  ring

lemma not_prw_false_of_true {z : Fin k → Bool} {i : Fin k} (h : prw true z i) :
    ¬ prw false z i := fun h' => by
  have a := h.2.1; have b := h'.2.1; rw [a] at b; exact Bool.noConfusion b

lemma abs_wb_sub_mul_le (z : Fin k → Bool) (i : Fin k) (e B : ℝ) (h1 : prw true z i → |e| ≤ B)
    (h0 : prw false z i → |e| ≤ B) :
    |(wb true z i - wb false z i) * e| ≤ (wb true z i + wb false z i) * B := by
  by_cases p1 : prw true z i
  · have p0 := not_prw_false_of_true p1
    have hw : wb false z i = 0 := by simp [wb, p0]
    rw [hw, sub_zero, add_zero, abs_mul, abs_of_nonneg (wb_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (h1 p1) (wb_nonneg _ _ _)
  · have hw1 : wb true z i = 0 := by simp [wb, p1]
    by_cases p0 : prw false z i
    · rw [hw1, zero_sub, zero_add, neg_mul, abs_neg, abs_mul, abs_of_nonneg (wb_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (h0 p0) (wb_nonneg _ _ _)
    · have hw0 : wb false z i = 0 := by simp [wb, p0]
      rw [hw1, hw0]; simp

/-- **Carryover part of the bias-corrected estimator's bias.** Under [geometric mixing with rate
`ρ ≥ 0`](hyp:hρ,hc) and [`|μ_t(S_t, W_t)| ≤ Λ` a.s.](hyp:hΛ), for [`0 < k`, `b < l`](hyp:hk,hbl),
[`|E τ̂_BC − E τ̂_BC(mPure)| ≤ 4Λ(Σ_{s=b}^{l−1} ρ^s + Σ_{s<b} ρ^{l+s})/l`](goal). -/
theorem bc_carry_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (bcGiven l b (mAct C D l)) - Ez (k := k) (bcGiven l b (mPure C D1 D0 l))|
      ≤ 4 * Λ * (∑ s ∈ Ico b l, ρ ^ s + ∑ s ∈ range b, ρ ^ (l + s)) / l := by
  have hlb : (0 : ℝ) < (l : ℝ) - b := by
    have : (b : ℝ) < l := by exact_mod_cast hbl
    linarith
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk (by omega)
  set e : (Fin k → Bool) → ℕ → ℝ := fun z t => mAct C D l z t - mPure C D1 D0 l z t with he
  rw [Ez_sub]
  simp_rw [bcGiven_sub]
  refine (abs_Ez_le _).trans ?_
  -- split into the focal and burn-in parts
  have hsplit : ∀ z, |bcGiven l b e z|
      ≤ ((l : ℝ) - b) / l * |dmGiven l b e z| + |burnGiven l b e z| := fun z => by
    unfold bcGiven
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
  refine (Ez_mono hsplit).trans ?_
  rw [← Ez_add, ← Ez_const_mul]
  have hdm := Ez_abs_dm_carry_le C D D1 D0 hρ hc hΛ hk hbl
  -- burn-in part
  have hburn : Ez (k := k) (fun z => |burnGiven l b e z|)
      ≤ 4 * Λ * (∑ s ∈ range b, ρ ^ (l + s)) / l := by
    have hpt : ∀ z, |burnGiven l b e z|
        ≤ (∑ i : Fin k, ∑ s ∈ range b, (wb true z i + wb false z i) * (2 * Λ * ρ ^ (l + s)))
          / l := fun z => by
      unfold burnGiven
      rw [abs_div, abs_of_pos hl]
      refine div_le_div_of_nonneg_right ?_ hl.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      have hsl : s < l := by have := mem_range.mp hs; omega
      exact abs_wb_sub_mul_le z i _ _
        (fun p => abs_mAct_sub_mPure_burnin hρ hc hΛ z i true p hsl)
        (fun p => abs_mAct_sub_mPure_burnin hρ hc hΛ z i false p hsl)
    refine (Ez_mono hpt).trans ?_
    unfold Ez
    rw [← Finset.sum_div, div_div, div_le_div_iff₀ (by positivity) hl]
    have hre : ∑ z : Fin k → Bool, ∑ i : Fin k, ∑ s ∈ range b,
        (wb true z i + wb false z i) * (2 * Λ * ρ ^ (l + s))
        = ∑ z : Fin k → Bool, (∑ i : Fin k, (wb true z i + wb false z i))
            * (2 * Λ * ∑ s ∈ range b, ρ ^ (l + s)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hre]
    have hG : 0 ≤ 2 * Λ * ∑ s ∈ range b, ρ ^ (l + s) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => pow_nonneg hρ _)
    have hz : ∀ z : Fin k → Bool, (∑ i : Fin k, (wb true z i + wb false z i))
        * (2 * Λ * ∑ s ∈ range b, ρ ^ (l + s)) ≤ 2 * (2 * Λ * ∑ s ∈ range b, ρ ^ (l + s)) :=
      fun z => by
        rw [Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_right (by linarith [sum_wb_le true z, sum_wb_le false z]) hG
    calc (∑ z : Fin k → Bool, (∑ i : Fin k, (wb true z i + wb false z i))
            * (2 * Λ * ∑ s ∈ range b, ρ ^ (l + s))) * l
        ≤ (∑ z : Fin k → Bool, 2 * (2 * Λ * ∑ s ∈ range b, ρ ^ (l + s))) * l :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun z _ => hz z) hl.le
      _ = 4 * Λ * (∑ s ∈ range b, ρ ^ (l + s)) * (l * 2 ^ k) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul]
          simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
  have hS : 0 ≤ ∑ s ∈ Ico b l, ρ ^ s := Finset.sum_nonneg fun s _ => pow_nonneg hρ _
  have hfac : ((l : ℝ) - b) / l * ((1 - (1 / 2) ^ k) * (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s)
      / ((l : ℝ) - b)) ≤ 4 * Λ * (∑ s ∈ Ico b l, ρ ^ s) / l := by
    have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h2 : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      linarith
    rw [show ((l : ℝ) - b) / l * ((1 - (1 / 2) ^ k) * (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s)
        / ((l : ℝ) - b)) = (1 - (1 / 2) ^ k) * (4 * Λ * (∑ s ∈ Ico b l, ρ ^ s) / l) by
      field_simp]
    have : 0 ≤ 4 * Λ * (∑ s ∈ Ico b l, ρ ^ s) / l := by positivity
    nlinarith
  calc ((l : ℝ) - b) / l * Ez (k := k) (fun z => |dmGiven l b e z|)
        + Ez (k := k) (fun z => |burnGiven l b e z|)
      ≤ ((l : ℝ) - b) / l * ((1 - (1 / 2) ^ k) * (4 * Λ * ∑ s ∈ Ico b l, ρ ^ s)
          / ((l : ℝ) - b)) + 4 * Λ * (∑ s ∈ range b, ρ ^ (l + s)) / l :=
        add_le_add (mul_le_mul_of_nonneg_left hdm (by positivity)) hburn
    _ ≤ 4 * Λ * (∑ s ∈ Ico b l, ρ ^ s) / l + 4 * Λ * (∑ s ∈ range b, ρ ^ (l + s)) / l :=
        add_le_add hfac le_rfl
    _ = 4 * Λ * (∑ s ∈ Ico b l, ρ ^ s + ∑ s ∈ range b, ρ ^ (l + s)) / l := by ring

lemma geom_focal_burnin {ρ : ℝ} (hρ1 : ρ < 1) {b l : ℕ} (hbl : b ≤ l) :
    ∑ s ∈ Ico b l, ρ ^ s + ∑ s ∈ range b, ρ ^ (l + s) = ρ ^ b * (1 - ρ ^ l) / (1 - ρ) := by
  rw [geom_Ico_eq hρ1 hbl]
  have hr : ∑ s ∈ range b, ρ ^ (l + s) = ρ ^ l * ((ρ ^ b - 1) / (ρ - 1)) := by
    rw [← geom_sum_eq hρ1.ne, Finset.mul_sum]
    simp_rw [pow_add]
  rw [hr]
  have : ρ ^ l = ρ ^ b * ρ ^ (l - b) := by rw [← pow_add]; congr 1; omega
  have h1 : (1 : ℝ) - ρ ≠ 0 := by linarith
  have h2 : ρ - 1 ≠ 0 := by intro h; apply h1; linarith
  rw [this]
  field_simp
  ring

/-- **Theorem 5 / Lemma 16, mixing bias of the bias-corrected estimator.** Under [geometric
mixing with rate `0 ≤ ρ < 1`](hyp:hρ,hρ1,hc) and [`|μ_t(S_t, W_t)| ≤ Λ` a.s.](hyp:hΛ), for [`0 < k`,
`b < l`](hyp:hk,hbl), [`|(E τ̂_BC − τ_GATE) − design| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)`](goal), where
`design = E τ̂_BC(mPure) − τ_GATE` is the bias the estimator would have without carryover. -/
theorem bc_bias_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |(Ez (k := k) (bcGiven l b (mAct C D l)) - gate (C.tau D1 D0) k l)
        - (Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l)|
      ≤ 4 * Λ * (ρ ^ b * (1 - ρ ^ l) / (1 - ρ)) / l := by
  rw [sub_sub_sub_cancel_right, ← geom_focal_burnin hρ1 hbl.le]
  exact bc_carry_le C D D1 D0 hρ hc hΛ hk hbl

/-- [`|E τ̂_BC − τ_GATE| ≤ 4Λρ^b/((1 − ρ) l) + |design|`](goal), under the hypotheses of
`bc_bias_le`. -/
theorem bc_bias_le_design [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l b : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hbl : b < l) :
    |Ez (k := k) (bcGiven l b (mAct C D l)) - gate (C.tau D1 D0) k l|
      ≤ 4 * Λ * ρ ^ b / ((1 - ρ) * l)
        + |Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l| := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk (by omega)
  have h := bc_bias_le C D D1 D0 hρ hρ1 hc hΛ hk hbl
  have h1ρ : 0 < 1 - ρ := by linarith
  have hle : 4 * Λ * (ρ ^ b * (1 - ρ ^ l) / (1 - ρ)) / l ≤ 4 * Λ * ρ ^ b / ((1 - ρ) * l) := by
    rw [show 4 * Λ * (ρ ^ b * (1 - ρ ^ l) / (1 - ρ)) / l
        = 4 * Λ * ρ ^ b / ((1 - ρ) * l) * (1 - ρ ^ l) by field_simp]
    have hA : 0 ≤ 4 * Λ * ρ ^ b / ((1 - ρ) * l) :=
      div_nonneg (mul_nonneg (by positivity) (pow_nonneg hρ b)) (mul_pos h1ρ hl).le
    nlinarith [pow_nonneg hρ l]
  calc _ = |((Ez (k := k) (bcGiven l b (mAct C D l)) - gate (C.tau D1 D0) k l)
            - (Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l))
          + (Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l)| := by
          ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h.trans hle) le_rfl)

/-! ### The design term of the bias-corrected estimator -/

lemma prw_flip (z : Fin k → Bool) (i : Fin k) : prw false (flipAssign z) i ↔ prw true z i := by
  unfold prw
  have hzz : (1 ≤ (i : ℕ)) → zz (flipAssign z) ((i : ℕ) - 1) = !zz z ((i : ℕ) - 1) := fun h => by
    have hlt : (i : ℕ) - 1 < k := by omega
    simp [zz, hlt, flipAssign]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · simpa [flipAssign] using h2
    · rw [hzz h1] at h3; simpa using h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · simp [flipAssign, h2]
    · rw [hzz h1, h3]; rfl

lemma kww_flip (z : Fin k → Bool) : kww false (flipAssign z) = kww true z := by
  unfold kww
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [prw_flip]

/-- [Treated and control burn-in weights have the same design average](goal) (label symmetry). -/
lemma sum_wb_flip (i : Fin k) :
    ∑ z : Fin k → Bool, wb false z i = ∑ z : Fin k → Bool, wb true z i := by
  rw [← Equiv.sum_comp flipAssign]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold wb
  rw [kww_flip]
  simp only [prw_flip]

/-- [Block 0 has no burn-in weight](goal): it has no predecessor. -/
lemma wb_zero (hk : 0 < k) (w : Bool) (z : Fin k → Bool) : wb w z ⟨0, hk⟩ = 0 := by
  simp [wb, prw]

/-- The [design average of the burn-in weight of block `i`](goal):
`A_i = E[1{Z_i = Z_{i−1} = 1}/k_{11}]`. -/
noncomputable def bcWeight (k : ℕ) (i : Fin k) : ℝ := Ez (fun z => wb true z i)

lemma burn_mul_mPure (l : ℕ) (z : Fin k → Bool) (i : Fin k) {s : ℕ} (hs : s < l) :
    (wb true z i - wb false z i) * mPure C D1 D0 l z (i * l + s)
      = wb true z i * C.mu1 D1 (i * l + s) - wb false z i * C.mu0 D0 (i * l + s) := by
  rw [mPure_block C D1 D0 l z i hs]
  by_cases p1 : prw true z i
  · have p0 := not_prw_false_of_true p1
    rw [p1.2.1]; simp [wb, p0]
  · by_cases p0 : prw false z i
    · rw [p0.2.1]; simp [wb, p1]
    · simp [wb, p0, p1]

lemma Ez_burn_pure {l b : ℕ} (hbl : b < l) :
    Ez (k := k) (burnGiven l b (mPure C D1 D0 l))
      = (∑ i : Fin k, bcWeight k i * ∑ s ∈ range b, C.tau D1 D0 (i * l + s)) / l := by
  have hin : ∀ i : Fin k, ∑ z : Fin k → Bool, ∑ s ∈ range b,
      (wb true z i - wb false z i) * mPure C D1 D0 l z (i * l + s)
      = (∑ z : Fin k → Bool, wb true z i) * ∑ s ∈ range b, C.tau D1 D0 (i * l + s) := by
    intro i
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsl : s < l := by have := mem_range.mp hs; omega
    simp_rw [burn_mul_mPure C D1 D0 l _ i hsl]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_wb_flip]
    unfold tau
    ring
  unfold Ez burnGiven bcWeight
  unfold Ez
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [hin]
  rw [div_div, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The bias-corrected estimator without carryover.** For [`0 < k`, `b < l`](hyp:hk,hbl),
[`E τ̂_BC(mPure) = ((l − b)/l)(1 − 2^{−k}) τ_FATE + (1/l) Σ_i A_i Σ_{s<b} τ_{il+s}`](goal). -/
theorem Ez_bc_pure {l b : ℕ} (hk : 0 < k) (hbl : b < l) :
    Ez (k := k) (bcGiven l b (mPure C D1 D0 l))
      = ((l : ℝ) - b) / l * ((1 - (1 / 2) ^ k) * fate (C.tau D1 D0) k l b)
        + (∑ i : Fin k, bcWeight k i * ∑ s ∈ range b, C.tau D1 D0 (i * l + s)) / l := by
  rw [← Ez_dm_pure C D1 D0 hk hbl, ← Ez_burn_pure C D1 D0 hbl]
  unfold bcGiven Ez
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **The design bias of the bias-corrected estimator.** For [`0 < k`, `b < l`](hyp:hk,hbl),
[`E τ̂_BC(mPure) − τ_GATE = −((l − b)/l) 2^{−k} τ_FATE + (1/l) Σ_i (A_i − 1/k) Σ_{s<b}
τ_{il+s}`](goal). Block 0 has `A_0 = 0` (`wb_zero`) and the other `A_i` are not all `1/k`, so
the last sum need not vanish at rate `2^{−k}` (Python: `test_bc_design_bias_order_one_over_k`);
`Weights.lean` bounds it by a multiple of `1/k`. -/
theorem bc_design_eq {l b : ℕ} (hk : 0 < k) (hbl : b < l) :
    Ez (k := k) (bcGiven l b (mPure C D1 D0 l)) - gate (C.tau D1 D0) k l
      = -(((l : ℝ) - b) / l * ((1 / 2) ^ k * fate (C.tau D1 D0) k l b))
        + (∑ i : Fin k, (bcWeight k i - 1 / k) * ∑ s ∈ range b, C.tau D1 D0 (i * l + s)) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Ez_bc_pure C D1 D0 hk hbl, gate_eq _ hk hbl,
    ← Fin.sum_univ_eq_sum_range (fun i => ∑ s ∈ range b, C.tau D1 D0 (i * l + s)) k]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp
  ring

end BC

end HuWager
