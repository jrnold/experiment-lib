/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5): Corollaries 2, 3,
7, and 8, the squared-bias part of each mean squared error claim, for the chain and at the
corollary's block length and burn-in.

The mean squared error is the squared bias plus the variance. The variance bound (Lemma 12) is not
formalized, so these theorems prove only that the squared bias meets the printed rate or constant.
`T = k l` throughout.

* `sq_bias_gate_le_rate` (Corollary 2): with `b = 0` and `a T^{1/3} ≤ l ≤ A T^{1/3}`, the squared
  bias for `τ_GATE` is at most a constant times `T^{−2/3}`.
* `sq_bias_gate_le_printed` (Corollary 7): with `b = 0` and `l ≥ (4/3)^{1/3} (1 − ρ)^{−2/3}
  T^{1/3}`, the squared bias is at most `(√(48^{2/3} Λ² (1 − ρ)^{−2/3} T^{−2/3}) + 2Λ 2^{−k})²`, so
  it alone meets the printed constant.
* `abs_bias_fate_le_log_block` and `sq_bias_fate_le_log_block` (Corollary 8): with `l = b + C` and
  `(t_mix/2) log T ≤ b ≤ (t_mix/2) log T + 1`, the squared bias for `τ_FATE` is at most a constant
  times `1/T`, which is of smaller order than `log T/T`.
* `sq_bias_gate_le_log_block` (Corollary 3): the same for `τ_GATE`, with `|τ_FATE − τ_GATE|` added
  inside the square.
-/
module

public import ExperimentLib.Papers.HuWager.Bias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace HuWager

open Chain

variable {St : Type*} [MeasurableSpace St] {k : ℕ} (C : Chain St) (D D1 D0 : Measure St)

lemma half_pow_le_inv {k : ℕ} (hk : 0 < k) : (1 / 2 : ℝ) ^ k ≤ 1 / k := by
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast Nat.lt_two_pow_self.le)

/-- [Without burn-in, `τ_FATE = τ_GATE`](goal). -/
lemma fate_zero (τ : ℕ → ℝ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : fate τ k l 0 = gate τ k l := by
  have h := gate_eq τ hk hl
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Nat.cast_zero, sub_zero, div_self hl', one_mul, range_zero, sum_empty,
    sum_const_zero, zero_div, add_zero] at h
  exact h.symm

/-- [Theorem 1's bias bound for `τ_GATE` at `b = 0`](goal). -/
lemma abs_bias_gate_zero_le [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hl : 0 < l) :
    |Ez (k := k) (dmGiven l 0 (mAct C D l)) - gate (C.tau D1 D0) k l|
      ≤ 4 * Λ / ((1 - ρ) * l) + 2 * Λ * (1 / 2) ^ k := by
  have h := dm_bias_le_paper C D D1 D0 hρ hρ1 hc hΛ hk hl
  rw [fate_zero _ hk hl] at h
  simpa using h

/-- **Corollary 2, squared bias.** With [`b = 0`, and `a T^{1/3} ≤ l ≤ A T^{1/3}` for `T = k l` and
`a > 0`](hyp:ha,hla,hlA), under the hypotheses of Theorem 1, the squared bias for `τ_GATE` is [at
most `(4Λ/((1 − ρ) a) + 2ΛA)² T^{−2/3}`](goal). -/
theorem sq_bias_gate_le_rate [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ a A : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hl : 0 < l) (ha : 0 < a) (hla : a * ((k : ℝ) * l) ^ ((1 : ℝ) / 3) ≤ l)
    (hlA : (l : ℝ) ≤ A * ((k : ℝ) * l) ^ ((1 : ℝ) / 3)) :
    (Ez (k := k) (dmGiven l 0 (mAct C D l)) - gate (C.tau D1 D0) k l) ^ 2
      ≤ (4 * Λ / ((1 - ρ) * a) + 2 * Λ * A) ^ 2 * ((k : ℝ) * l) ^ (-(2 : ℝ) / 3) := by
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have h1ρ : 0 < 1 - ρ := by linarith
  set T : ℝ := (k : ℝ) * l with hT
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by
    have : 1 ≤ k * l := Nat.mul_pos hk hl
    rw [hT]
    exact_mod_cast this
  set u : ℝ := T ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0 _
  have hu1 : 1 ≤ u := Real.one_le_rpow hT1 (by norm_num)
  have hu3 : u ^ 3 = T := by
    rw [hu, ← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hpow : T ^ (-(2 : ℝ) / 3) = (1 / u) ^ 2 := by
    rw [one_div_pow, hu, ← Real.rpow_mul_natCast hT0.le, one_div, ← Real.rpow_neg hT0.le]
    norm_num
  have hA0 : 0 < A := by
    by_contra h
    have : A * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hu0.le
    linarith
  have hb1 : 4 * Λ / ((1 - ρ) * l) ≤ 4 * Λ / ((1 - ρ) * a) * (1 / u) := by
    rw [div_mul_div_comm, mul_one, mul_assoc (1 - ρ) a u]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hla h1ρ.le)
  have hb2 : (1 / 2 : ℝ) ^ k ≤ A * (1 / u) := by
    refine (half_pow_le_inv hk).trans ?_
    rw [mul_one_div, div_le_div_iff₀ hk' hu0]
    -- `u² ≤ u³ = k l ≤ k A u`
    have h1 : u ^ 3 ≤ k * (A * u) := by
      rw [hu3, hT]
      exact mul_le_mul_of_nonneg_left hlA hk'.le
    have h2 : u ^ 2 ≤ k * A := by
      have : u * u ^ 2 ≤ u * (k * A) := by nlinarith
      exact le_of_mul_le_mul_left this hu0
    nlinarith
  have hbias := abs_bias_gate_zero_le C D D1 D0 hρ hρ1 hc hΛ hk hl
  have hfin : |Ez (k := k) (dmGiven l 0 (mAct C D l)) - gate (C.tau D1 D0) k l|
      ≤ (4 * Λ / ((1 - ρ) * a) + 2 * Λ * A) * (1 / u) := by
    refine hbias.trans ?_
    have := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 2 * Λ)
    calc _ ≤ 4 * Λ / ((1 - ρ) * a) * (1 / u) + 2 * Λ * (A * (1 / u)) := add_le_add hb1 this
      _ = _ := by ring
  rw [hpow, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hfin 2

/-- **Corollary 7, squared bias.** With [`b = 0` and `(1 − ρ)² l³ ≥ (4/3) T` for `T = k l`, i.e. `l`
at least the printed `(4/3)^{1/3} (1 − ρ)^{−2/3} T^{1/3}`](hyp:hpap), under the hypotheses of
Theorem 1, the squared bias for `τ_GATE` is [at most `(√(48^{2/3} Λ² (1 − ρ)^{−2/3} T^{−2/3}) +
2Λ 2^{−k})²`](goal). The variance, which the printed bound also covers, is not included. -/
theorem sq_bias_gate_le_printed [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {ρ Λ : ℝ} {l : ℕ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : C.Contraction ρ (k * l)) (hΛ : SwitchbackBounded C Λ D D1 D0 k l) (hk : 0 < k)
    (hl : 0 < l) (hpap : 4 / 3 * ((k : ℝ) * l) ≤ (1 - ρ) ^ 2 * (l : ℝ) ^ 3) :
    (Ez (k := k) (dmGiven l 0 (mAct C D l)) - gate (C.tau D1 D0) k l) ^ 2
      ≤ (√((48 : ℝ) ^ ((2 : ℝ) / 3) * Λ ^ 2 / (1 - ρ) ^ ((2 : ℝ) / 3)
            * ((k : ℝ) * l) ^ (-(2 : ℝ) / 3)) + 2 * Λ * (1 / 2) ^ k) ^ 2 := by
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk hl
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hc0 : 0 < 1 - ρ := by linarith
  have hbias := abs_bias_gate_zero_le C D D1 D0 hρ hρ1 hc hΛ hk hl
  set c : ℝ := 1 - ρ with hcdef
  set T : ℝ := (k : ℝ) * l with hT
  have hT0 : 0 < T := by positivity
  set X : ℝ := (48 : ℝ) ^ ((2 : ℝ) / 3) * Λ ^ 2 / c ^ ((2 : ℝ) / 3) * T ^ (-(2 : ℝ) / 3) with hX
  have hX0 : 0 ≤ X := by positivity
  have h48 : ((48 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 2304 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hc3 : (c ^ ((2 : ℝ) / 3)) ^ 3 = c ^ 2 := by
    rw [← Real.rpow_mul_natCast hc0.le]
    norm_num
  have hT3 : (T ^ (-(2 : ℝ) / 3)) ^ 3 = (T ^ 2)⁻¹ := by
    rw [← Real.rpow_mul_natCast hT0.le, ← Real.rpow_natCast T 2, ← Real.rpow_neg hT0.le]
    norm_num
  have hXc : X ^ 3 = 2304 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
    rw [hX, mul_pow, div_pow, mul_pow, h48, hc3, hT3]
    field_simp
  have hB : (4 * Λ / (c * l)) ^ 2 ≤ X := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hX0 ?_
    rw [hXc, ← pow_mul, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (4 / 3 * T) ^ 2 ≤ (c ^ 2 * (l : ℝ) ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpap 2
    have hfac : 0 ≤ 2304 * Λ ^ 6 * c ^ 2 := by positivity
    calc (4 * Λ) ^ (2 * 3) * (c ^ 2 * T ^ 2)
        = 2304 * Λ ^ 6 * c ^ 2 * (4 / 3 * T) ^ 2 := by ring
      _ ≤ 2304 * Λ ^ 6 * c ^ 2 * (c ^ 2 * (l : ℝ) ^ 3) ^ 2 := mul_le_mul_of_nonneg_left hsq hfac
      _ = 2304 * Λ ^ 6 * (c * l) ^ (2 * 3) := by ring
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (hbias.trans (add_le_add (Real.le_sqrt_of_sq_le hB) le_rfl)) 2

/-- **Corollary 8, bias.** With [`ρ = e^{−1/t_mix}`](hyp:ht,hρ), [`l = b + C₁` for an integer `C₁ ≥
1`](hyp:hC), `T = k l`, and [`b` equal to `(t_mix/2) log T` rounded up](hyp:hb,hb1), under the
hypotheses of Theorem 1, [`|E τ̂_DM − τ_FATE| ≤ (4Λ/((1 − ρ) C₁) + 2Λ(t_mix + C₁ + 1))/√T`](goal).
-/
theorem abs_bias_fate_le_log_block [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {t ρ Λ : ℝ} {b C₁ : ℕ} (ht : 0 < t) (hρ : ρ = Real.exp (-1 / t))
    (hc : C.Contraction ρ (k * (b + C₁))) (hΛ : SwitchbackBounded C Λ D D1 D0 k (b + C₁))
    (hk : 0 < k) (hC : 0 < C₁) (hb : t / 2 * Real.log (k * (b + C₁)) ≤ b)
    (hb1 : (b : ℝ) ≤ t / 2 * Real.log (k * (b + C₁)) + 1) :
    |Ez (k := k) (dmGiven (b + C₁) b (mAct C D (b + C₁))) - fate (C.tau D1 D0) k (b + C₁) b|
      ≤ (4 * Λ / ((1 - ρ) * C₁) + 2 * Λ * (t + C₁ + 1)) / √((k : ℝ) * (b + C₁)) := by
  have hΛ0 : 0 ≤ Λ := hΛ.nonneg hk (by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hC' : (0 : ℝ) < C₁ := by exact_mod_cast hC
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hρ0 : 0 ≤ ρ := hρ ▸ (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) ht
  have h1ρ : 0 < 1 - ρ := by linarith
  have h := dm_bias_le_paper C D D1 D0 hρ0 hρ1 hc hΛ hk (show b < b + C₁ by omega)
  have hcast : (((b + C₁ : ℕ) : ℝ) - b) = C₁ := by push_cast; ring
  rw [hcast] at h
  refine h.trans ?_
  set T : ℝ := (k : ℝ) * (b + C₁) with hT
  have hT0 : 0 < T := by positivity
  set r : ℝ := √T with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hT0
  have hr2 : r ^ 2 = T := Real.sq_sqrt hT0.le
  -- `ρ^b ≤ T^{−1/2}`
  have hpow : ρ ^ b ≤ 1 / r := by
    have h1 : ρ ^ b = Real.exp (-(b / t)) := by
      rw [hρ, ← Real.exp_natCast_mul]
      congr 1
      ring
    have h2 : 1 / r = Real.exp (-(Real.log T / 2)) := by
      rw [Real.exp_neg, ← Real.log_sqrt hT0.le, Real.exp_log hr0, one_div]
    rw [h1, h2]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    rw [le_div_iff₀ ht]
    linarith
  -- `log T ≤ 2 √T`, so `2^{−k} ≤ l/T ≤ (t + C₁ + 1)/√T`
  have hlog : Real.log T ≤ 2 * r := by
    have h1 : Real.log T = 2 * Real.log r := by rw [hr, Real.log_sqrt hT0.le]; ring
    have h2 := Real.log_le_sub_one_of_pos hr0
    linarith
  have hr1 : 1 ≤ r := by
    rw [hr, Real.one_le_sqrt]
    have : 1 ≤ k * (b + C₁) := Nat.mul_pos hk (by omega)
    rw [hT]
    exact_mod_cast this
  have hhalf : (1 / 2 : ℝ) ^ k ≤ (t + C₁ + 1) / r := by
    refine (half_pow_le_inv hk).trans ?_
    have hl : (b : ℝ) + C₁ ≤ (t + C₁ + 1) * r := by nlinarith
    rw [div_le_div_iff₀ hk' hr0]
    have h1 : k * ((b : ℝ) + C₁) ≤ k * ((t + C₁ + 1) * r) := mul_le_mul_of_nonneg_left hl hk'.le
    rw [← hT, ← hr2] at h1
    have h2 : r * r ≤ r * ((t + C₁ + 1) * k) := by nlinarith
    have h3 := le_of_mul_le_mul_left h2 hr0
    linarith
  have e1 : 4 * Λ * ρ ^ b / ((1 - ρ) * C₁) ≤ 4 * Λ / ((1 - ρ) * C₁) * (1 / r) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have e2 : 2 * Λ * (1 / 2) ^ k ≤ 2 * Λ * ((t + C₁ + 1) / r) :=
    mul_le_mul_of_nonneg_left hhalf (by positivity)
  calc _ ≤ 4 * Λ / ((1 - ρ) * C₁) * (1 / r) + 2 * Λ * ((t + C₁ + 1) / r) := add_le_add e1 e2
    _ = _ := by ring

/-- **Corollary 8, squared bias.** At the corollary's design (`abs_bias_fate_le_log_block`), the
squared bias for `τ_FATE` is [at most `(4Λ/((1 − ρ) C₁) + 2Λ(t_mix + C₁ + 1))²/T`](goal). The
variance, which gives the printed leading term, is not included. -/
theorem sq_bias_fate_le_log_block [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {t ρ Λ : ℝ} {b C₁ : ℕ} (ht : 0 < t) (hρ : ρ = Real.exp (-1 / t))
    (hc : C.Contraction ρ (k * (b + C₁))) (hΛ : SwitchbackBounded C Λ D D1 D0 k (b + C₁))
    (hk : 0 < k) (hC : 0 < C₁) (hb : t / 2 * Real.log (k * (b + C₁)) ≤ b)
    (hb1 : (b : ℝ) ≤ t / 2 * Real.log (k * (b + C₁)) + 1) :
    (Ez (k := k) (dmGiven (b + C₁) b (mAct C D (b + C₁)))
        - fate (C.tau D1 D0) k (b + C₁) b) ^ 2
      ≤ (4 * Λ / ((1 - ρ) * C₁) + 2 * Λ * (t + C₁ + 1)) ^ 2 / ((k : ℝ) * (b + C₁)) := by
  have h := abs_bias_fate_le_log_block C D D1 D0 ht hρ hc hΛ hk hC hb hb1
  have hT0 : (0 : ℝ) ≤ (k : ℝ) * (b + C₁) := by positivity
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, div_pow, Real.sq_sqrt hT0] at h2

/-- **Corollary 3, squared bias.** At the same design, the squared bias for `τ_GATE` is [at most
`(K/√T + |τ_FATE − τ_GATE|)²`](goal) with `K = 4Λ/((1 − ρ) C₁) + 2Λ(t_mix + C₁ + 1)`. So it is of
smaller order than `log T/T` when `|τ_FATE − τ_GATE|` is of smaller order than `√(log T/T)`, the
corollary's condition. -/
theorem sq_bias_gate_le_log_block [IsProbabilityMeasure D] [IsProbabilityMeasure D1]
    [IsProbabilityMeasure D0] {t ρ Λ : ℝ} {b C₁ : ℕ} (ht : 0 < t) (hρ : ρ = Real.exp (-1 / t))
    (hc : C.Contraction ρ (k * (b + C₁))) (hΛ : SwitchbackBounded C Λ D D1 D0 k (b + C₁))
    (hk : 0 < k) (hC : 0 < C₁) (hb : t / 2 * Real.log (k * (b + C₁)) ≤ b)
    (hb1 : (b : ℝ) ≤ t / 2 * Real.log (k * (b + C₁)) + 1) :
    (Ez (k := k) (dmGiven (b + C₁) b (mAct C D (b + C₁))) - gate (C.tau D1 D0) k (b + C₁)) ^ 2
      ≤ ((4 * Λ / ((1 - ρ) * C₁) + 2 * Λ * (t + C₁ + 1)) / √((k : ℝ) * (b + C₁))
          + |fate (C.tau D1 D0) k (b + C₁) b - gate (C.tau D1 D0) k (b + C₁)|) ^ 2 := by
  have h := abs_bias_fate_le_log_block C D D1 D0 ht hρ hc hΛ hk hC hb hb1
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (abs_sub_le _ (fate (C.tau D1 D0) k (b + C₁) b) _).trans (add_le_add h le_rfl)

end HuWager
