/-
Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5), Supplement A: the
explicit design corollaries (Corollaries 7 and 8, the detailed forms of Corollaries 2 and 3) as
inequalities on Theorem 1's leading terms, and the constant of Theorem 5's rate.

Write `c = 1 − e^{−1/t_mix} = 1 − ρ`. With `b = 0` and `T = k l`, Theorem 1 bounds the mean squared
error for `τ_GATE` by the squared mixing bias plus the clustered-assignment variance,
`lead(l) = 16Λ²/(c² l²) + 16Λ² l/T`, up to terms of smaller order.

* `lead_cube_ge`: `lead(l)³ ≥ 27648 Λ⁶/(c² T²)` for every `l > 0` (AM–GM), with equality at
  `c² l³ = 2T` (`lead_cube_eq_of_opt`). So the best constant Theorem 1 yields is
  `27648^{1/3} = 24 · 2^{1/3} ≈ 30.24`.
* `mse_constant_lt_lead`: Corollary 7 states `48^{2/3} Λ² c^{−2/3} T^{−2/3}` (about
  `13.21`), and `lead(l) > 48^{2/3} Λ² (c² T²)^{−1/3}` for every `l > 0` and `Λ ≠ 0`: the stated
  constant does not follow from Theorem 1.
* `bias_lead_eq_of_four_thirds`, `lead_cube_eq_of_four_thirds`: at Corollary 7's `l` (`c² l³ = (4/3)
  T`) the squared bias is `12Λ² l/T`, `lead(l) = 28 Λ² l/T` and `lead(l)³ = (87808/3) Λ⁶/(c² T²)`,
  about `30.82 Λ² c^{−2/3} T^{−2/3}`.
* `bias_cube_eq_of_four_thirds`: at that `l` the squared bias alone is exactly
  `48^{2/3} Λ² c^{−2/3} T^{−2/3}` (cube `2304 Λ⁶/(c² T²)`), so the variance
  term appears to have been dropped.
* `leadTerms_le_of_mixing`: Corollary 8's choice `l = b + C`, `ρ^{2b} T ≤ 1` (i.e. `b ≥ (t_mix/2)
  log T`) makes Theorem 1's leading terms at most
  `(16Λ² + 4σ²/C) l/T + 16Λ²/(c² C² T) + 16Λ²ρ^b l/(c C T)`.
* `leading_at_log_block` (a ring identity; the asymptotic step is informal): with
  `l = (t_mix/2) log T + C`, a variance term `aΛ²/k = aΛ² l/T` is
  `(a/2) Λ² t_mix log T/T + O(1/T)`. For Corollary 8 (`a = 16`) this is `8Λ² t_mix log T/T`, where
  the paper states `6Λ²`; the `σ²` part, `2σ²/C`, matches. For Theorem 5 (`a = 88`) it is the
  stated `44Λ²`.

These statements are about Theorem 1's bounds, transcribed as expressions, not about an estimator's
mean squared error. They show what does and does not follow from Theorem 1, not that a printed
constant is false; the note gives a sharper hand argument under which both printed bounds hold. The
squared-bias parts are proved for the chain in `Corollaries.lean`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HuWager

/-- [Theorem 1's leading terms at `b = 0`](goal): squared mixing bias `16Λ²/(c² l²)` plus the
clustered-assignment variance `16Λ² l/T`, for [`c = 1 − ρ`, horizon `T`, block length
`l`](hyp:c,T,l). The expression is transcribed from the paper's bounds: the bias term is proved
for the chain (`abs_bias_gate_zero_le`), the variance term is not formalized. -/
noncomputable def lead (c Λ T l : ℝ) : ℝ :=
  16 * Λ ^ 2 / (c ^ 2 * l ^ 2) + 16 * Λ ^ 2 * l / T

lemma amgm3 {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : 27 * a * x ^ 2 ≤ (a + 2 * x) ^ 3 := by
  nlinarith [mul_nonneg (sq_nonneg (a - x)) (by linarith : 0 ≤ a + 8 * x)]

/-- **The best constant Theorem 1 gives for Corollary 7.** For [`c, T, l > 0`](hyp:hc,hT,hl),
[`lead(l)³ ≥ 27648 Λ⁶/(c² T²)`](goal). -/
theorem lead_cube_ge {c T l : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l) (Λ : ℝ) :
    27648 * Λ ^ 6 / (c ^ 2 * T ^ 2) ≤ lead c Λ T l ^ 3 := by
  have ha : 0 ≤ 16 * Λ ^ 2 / (c ^ 2 * l ^ 2) := by positivity
  have hx : 0 ≤ 8 * Λ ^ 2 * l / T := by positivity
  have h := amgm3 ha hx
  have e1 : lead c Λ T l = 16 * Λ ^ 2 / (c ^ 2 * l ^ 2) + 2 * (8 * Λ ^ 2 * l / T) := by
    unfold lead; ring
  have e2 : 27 * (16 * Λ ^ 2 / (c ^ 2 * l ^ 2)) * (8 * Λ ^ 2 * l / T) ^ 2
      = 27648 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
    field_simp; ring
  rw [e1, ← e2]
  exact h

/-- [The bound is attained](goal) at [`c² l³ = 2T`](hyp:hopt), where `lead(l) = 24Λ² l/T`. -/
theorem lead_cube_eq_of_opt {c T l : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l) (Λ : ℝ)
    (hopt : c ^ 2 * l ^ 3 = 2 * T) :
    lead c Λ T l = 24 * Λ ^ 2 * l / T ∧ lead c Λ T l ^ 3 = 27648 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
  have hv : lead c Λ T l = 24 * Λ ^ 2 * l / T := by
    unfold lead
    have : 16 * Λ ^ 2 / (c ^ 2 * l ^ 2) = 8 * Λ ^ 2 * l / T := by
      rw [div_eq_div_iff (by positivity) hT.ne']
      linear_combination (-8 * Λ ^ 2) * hopt
    rw [this]; ring
  refine ⟨hv, ?_⟩
  rw [hv, div_pow, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (13824 * Λ ^ 6 * T ^ 2) * hopt

/-- **Corollary 7's choice of `l`.** At [Corollary 7's `l`, `c² l³ = (4/3) T`](hyp:hpap), the
squared bias is [`16Λ²/(c² l²) = 12 Λ² l/T` and `lead(l) = 28 Λ² l/T`](goal). -/
theorem bias_lead_eq_of_four_thirds {c T l : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l) (Λ : ℝ)
    (hpap : c ^ 2 * l ^ 3 = 4 / 3 * T) :
    16 * Λ ^ 2 / (c ^ 2 * l ^ 2) = 12 * Λ ^ 2 * l / T ∧ lead c Λ T l = 28 * Λ ^ 2 * l / T := by
  have h : 16 * Λ ^ 2 / (c ^ 2 * l ^ 2) = 12 * Λ ^ 2 * l / T := by
    rw [div_eq_div_iff (by positivity) hT.ne']
    linear_combination (-12 * Λ ^ 2) * hpap
  refine ⟨h, ?_⟩
  unfold lead; rw [h]; ring

/-- [At Corollary 7's `l`, `lead(l)³ = (87808/3) Λ⁶/(c² T²)`](goal), i.e. `lead(l) ≈ 30.82 Λ²
c^{−2/3} T^{−2/3}`. -/
theorem lead_cube_eq_of_four_thirds {c T l : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l) (Λ : ℝ)
    (hpap : c ^ 2 * l ^ 3 = 4 / 3 * T) :
    lead c Λ T l ^ 3 = 87808 / 3 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
  rw [(bias_lead_eq_of_four_thirds hc hT hl Λ hpap).2, div_pow,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (21952 * Λ ^ 6 * T ^ 2) * hpap

/-- **Corollary 7's constant is the squared bias alone.** At [Corollary 7's `l`, `c² l³ = (4/3)
T`](hyp:hpap), [the squared mixing bias `16Λ²/(c² l²)` cubed is `2304 Λ⁶/(c² T²) = (48^{2/3})³
Λ⁶/(c² T²)`](goal): the stated constant `48^{2/3} = 12 (4/3)^{1/3}` omits the variance term. -/
theorem bias_cube_eq_of_four_thirds {c T l : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l)
    (Λ : ℝ) (hpap : c ^ 2 * l ^ 3 = 4 / 3 * T) :
    (16 * Λ ^ 2 / (c ^ 2 * l ^ 2)) ^ 3 = 2304 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
  rw [(bias_lead_eq_of_four_thirds hc hT hl Λ hpap).1, div_pow,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (1728 * Λ ^ 6 * T ^ 2) * hpap

/-- **Corollary 7's constant does not follow from Theorem 1.** For [`c, T, l > 0`](hyp:hc,hT,hl)
and [`Λ ≠ 0`](hyp:hΛ), [`48^{2/3} Λ² (c² T²)^{−1/3} < lead(l)`](goal): Theorem 1's leading terms
exceed the stated MSE constant at every block length. -/
theorem mse_constant_lt_lead {c T l Λ : ℝ} (hc : 0 < c) (hT : 0 < T) (hl : 0 < l)
    (hΛ : Λ ≠ 0) :
    (48 : ℝ) ^ ((2 : ℝ) / 3) * Λ ^ 2 * (c ^ 2 * T ^ 2) ^ (-(1 : ℝ) / 3) < lead c Λ T l := by
  have hL : 0 < lead c Λ T l := by unfold lead; positivity
  have hct : 0 < c ^ 2 * T ^ 2 := by positivity
  have hP : 0 ≤ (48 : ℝ) ^ ((2 : ℝ) / 3) * Λ ^ 2 * (c ^ 2 * T ^ 2) ^ (-(1 : ℝ) / 3) := by positivity
  have hcube : ((48 : ℝ) ^ ((2 : ℝ) / 3) * Λ ^ 2 * (c ^ 2 * T ^ 2) ^ (-(1 : ℝ) / 3)) ^ 3
      = 2304 * Λ ^ 6 / (c ^ 2 * T ^ 2) := by
    have h1 : ((48 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 2304 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    have h2 : ((c ^ 2 * T ^ 2) ^ (-(1 : ℝ) / 3)) ^ 3 = (c ^ 2 * T ^ 2)⁻¹ := by
      rw [← Real.rpow_mul_natCast hct.le]
      norm_num
      rw [Real.rpow_neg_one, mul_inv]
      ring
    rw [mul_pow, mul_pow, h1, h2]
    field_simp
  have hlt : 2304 * Λ ^ 6 / (c ^ 2 * T ^ 2) < lead c Λ T l ^ 3 := by
    refine lt_of_lt_of_le ?_ (lead_cube_ge hc hT hl Λ)
    have : 0 < Λ ^ 6 := by positivity
    rw [div_lt_div_iff_of_pos_right hct]
    linarith
  rw [← hcube] at hlt
  exact lt_of_pow_lt_pow_left₀ 3 hL.le hlt

/-- **Corollary 8, explicit.** With [`ρ < 1`](hyp:hρ1), [`k ≥ 1` blocks](hyp:hk) of length
`l = b + C` with [focal length `C > 0`](hyp:hC) (in the paper `l` and `b` are integers, so `C` is a
positive integer; the bound holds for every real `C > 0`), `T = k l` and [`ρ^{2b} T ≤ 1`](hyp:hb)
(i.e. `b ≥ (t_mix/2) log T`), [Theorem 1's leading terms (squared mixing bias and the three variance
terms) are at most `(16Λ² + 4σ²/C) l/T + 16Λ²/((1 − ρ)² C² T) + 16Λ² ρ^b l/((1 − ρ) C T)`](goal). -/
theorem leadTerms_le_of_mixing {ρ C Λ σ : ℝ} (hρ1 : ρ < 1) (hC : 0 < C) {k b : ℕ} (hk : 0 < k)
    (hb : ρ ^ (2 * b) * (k * (b + C)) ≤ 1) :
    (4 * Λ * ρ ^ b / ((1 - ρ) * C)) ^ 2 + 16 * Λ ^ 2 / k + 4 * σ ^ 2 / (k * C)
        + 16 * Λ ^ 2 * ρ ^ b / (k * C * (1 - ρ))
      ≤ (16 * Λ ^ 2 + 4 * σ ^ 2 / C) * (b + C) / (k * (b + C))
        + 16 * Λ ^ 2 / ((1 - ρ) ^ 2 * C ^ 2 * (k * (b + C)))
        + 16 * Λ ^ 2 * ρ ^ b * (b + C) / ((1 - ρ) * C * (k * (b + C))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : (0 : ℝ) < b + C := by positivity
  have h1ρ : 0 < 1 - ρ := by linarith
  have hbias : (4 * Λ * ρ ^ b / ((1 - ρ) * C)) ^ 2
      ≤ 16 * Λ ^ 2 / ((1 - ρ) ^ 2 * C ^ 2 * (k * (b + C))) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (4 * Λ * ρ ^ b) ^ 2 = 16 * Λ ^ 2 * ρ ^ (2 * b) := by rw [pow_mul]; ring
    rw [e]
    have hq : 0 ≤ 16 * Λ ^ 2 * ((1 - ρ) * C) ^ 2 := by positivity
    have : 16 * Λ ^ 2 * ρ ^ (2 * b) * ((1 - ρ) ^ 2 * C ^ 2 * (k * (b + C)))
        = (16 * Λ ^ 2 * ((1 - ρ) * C) ^ 2) * (ρ ^ (2 * b) * (k * (b + C))) := by ring
    rw [this]
    calc (16 * Λ ^ 2 * ((1 - ρ) * C) ^ 2) * (ρ ^ (2 * b) * (k * (b + C)))
        ≤ (16 * Λ ^ 2 * ((1 - ρ) * C) ^ 2) * 1 := mul_le_mul_of_nonneg_left hb hq
      _ = 16 * Λ ^ 2 * ((1 - ρ) * C) ^ 2 := mul_one _
  have e2 : 16 * Λ ^ 2 / k + 4 * σ ^ 2 / (k * C)
      = (16 * Λ ^ 2 + 4 * σ ^ 2 / C) * (b + C) / (k * (b + C)) := by
    field_simp
  have e3 : 16 * Λ ^ 2 * ρ ^ b / (k * C * (1 - ρ))
      = 16 * Λ ^ 2 * ρ ^ b * (b + C) / ((1 - ρ) * C * (k * (b + C))) := by
    field_simp
  linarith

/-- **The constant in front of `t_mix log T / T`.** With [block length `l = (t/2) L + C`](hyp:t,L,C)
(`t = t_mix`, `L = log T`), [a variance term `aΛ² l/T` equals `(a/2) Λ² t L/T + aΛ² C/T`](goal).
Corollary 8 (`a = 16`, Theorem 1) gives `8Λ²`; Theorem 5 (`a = 88`) gives `44Λ²`. -/
theorem leading_at_log_block (a Λ t L C T : ℝ) :
    a * Λ ^ 2 * (t / 2 * L + C) / T = a / 2 * Λ ^ 2 * t * L / T + a * Λ ^ 2 * C / T := by
  ring

end HuWager

/-! ### Deprecated paper-numbered names -/

namespace HuWager

@[deprecated (since := "2026-12-13")] alias cor7_lead_cube_ge := lead_cube_ge
@[deprecated (since := "2026-12-13")] alias cor7_lead_cube_opt := lead_cube_eq_of_opt
@[deprecated (since := "2026-12-13")] alias cor7_at_paper_l := bias_lead_eq_of_four_thirds
@[deprecated (since := "2026-12-13")] alias cor7_at_paper_l_cube := lead_cube_eq_of_four_thirds
@[deprecated (since := "2026-12-13")] alias cor7_paper_constant_is_bias_only
:= bias_cube_eq_of_four_thirds
@[deprecated (since := "2026-12-13")] alias cor7_constant_below_theorem1 := mse_constant_lt_lead
@[deprecated (since := "2026-12-13")] alias cor8_bound := leadTerms_le_of_mixing

end HuWager
