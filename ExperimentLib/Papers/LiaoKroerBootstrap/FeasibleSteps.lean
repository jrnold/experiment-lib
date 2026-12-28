module

public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem

/-!
# Theorem 5 and Section 4.4 of Liao and Kroer for the feasible Hessian estimate

`stepMarket_printed_rate_fails` and `stepMarket_ratio_tendsto_zero` refute the printed rate and the
printed step for the oracle estimate `Ȟ`, which is evaluated at the limit multipliers. This file
does so for the feasible estimate `Ĥ`, evaluated at the equilibrium multipliers of the sample.

## Main results

* `feasible_printed_rate_pacing`, `feasible_printed_rate_fisher`: in every smooth market, steps with
  `t η³ → ∞` and `√t η³ → 0` give an error of smaller order than the printed rate
  `η² + 1 / (√t η)`.
* `stepMarket_feasible_printed_rate_fails`: the step `t^(-1/4)` in the step market.
* `stepMarket_feasible_bias`: in the step market, steps longer than `t^(-1/5)` give an error of
  exact order `η²`.
* `stepMarket_feasible_step`: the step `t^(-1/5)` beats `t^(-1/6)`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 5 and Section 4.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Statistics.Asymptotics

/-! ### The printed rate -/

/-- For [steps that tend to zero](hyp:he,he0) with [`√t η³ → 0`](hyp:h3), [the rate `η² + 1 / √(t
η)` is of smaller order than the printed rate `η² + 1 / (√t η)`](goal). -/
theorem tendsto_rate_ratio {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (h3 : Tendsto (fun t : ℕ => √(t : ℝ) * e t ^ 3) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ * (e t ^ 2 + 1 / √(t * e t))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun t => √(e t)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp he
    rwa [Real.sqrt_zero] at this
  have h2 := h3.add h1
  rw [add_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [he0] with t ht
    positivity
  filter_upwards [he0, eventually_gt_atTop 0] with t ht ht0
  have hq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht0)
  have hs : 0 < √(e t) := Real.sqrt_pos.mpr ht
  have h4 : (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ ≤ √(t : ℝ) * e t := by
    have h5 : (√(t : ℝ) * e t)⁻¹ ≤ e t ^ 2 + 1 / (√(t : ℝ) * e t) := by
      rw [one_div]
      exact le_add_of_nonneg_left (by positivity)
    have h6 := inv_anti₀ (by positivity) h5
    rwa [inv_inv] at h6
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
  have h5 : e t = √(e t) * √(e t) := (Real.mul_self_sqrt ht.le).symm
  rw [Real.sqrt_mul (Nat.cast_nonneg t)]
  have h6 : √(t : ℝ) * e t * (1 / (√(t : ℝ) * √(e t))) = √(e t) := by
    rw [mul_one_div, div_eq_iff (by positivity)]
    nth_rw 1 [h5]
    ring
  rw [mul_add, h6]
  ring

section General

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {e : ℕ → ℝ}

/-- **The printed rate of Theorem 5 is too large, in every pacing market.** In a market with [a `C⁴`
objective](hyp:hc), take [steps with `t η³ → ∞`](hyp:het) and [`√t η³ → 0`](hyp:h3), such as `η =
t^(-1/4)`. Then [the error of the feasible estimate `Ĥ`, divided by the printed rate `η² + 1 / (√t
η)`, tends to zero in probability](goal), so the error is not of that exact order. -/
theorem feasible_printed_rate_pacing (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop)
    (h3 : Tendsto (fun t : ℕ => √(t : ℝ) * e t ^ 3) atTop (𝓝 0)) (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k - hessianMatrix μ v b β i k)) atTop
      fun _ => 0 := by
  refine ((feasible_hessian_rate_pacing hθ hv hb h h' hc he he0 het i k).tendstoInMeasure_smul
    (tendsto_rate_ratio he he0 h3)).congr' ?_ .rfl
  filter_upwards [he0] with t ht
  refine .of_forall fun ω => ?_
  have h4 : e t ^ 2 + 1 / √(t * e t) ≠ 0 := by positivity
  simp only [smul_eq_mul]
  rw [mul_assoc, mul_inv_cancel_left₀ h4]

/-- **The printed rate of Theorem 5 is too large, in every linear Fisher market.** The statement is
that of `feasible_printed_rate_pacing`, for the Fisher multipliers: [the error of `Ĥ` divided by the
printed rate tends to zero in probability](goal). -/
theorem feasible_printed_rate_fisher (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop)
    (h3 : Tendsto (fun t : ℕ => √(t : ℝ) * e t ^ 3) atTop (𝓝 0)) (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k - hessianMatrix μ v b β i k)) atTop
      fun _ => 0 := by
  refine ((feasible_hessian_rate_fisher hθ hv hb h h' hc he he0 het i k).tendstoInMeasure_smul
    (tendsto_rate_ratio he he0 h3)).congr' ?_ .rfl
  filter_upwards [he0] with t ht
  refine .of_forall fun ω => ?_
  have h4 : e t ^ 2 + 1 / √(t * e t) ≠ 0 := by positivity
  simp only [smul_eq_mul]
  rw [mul_assoc, mul_inv_cancel_left₀ h4]

end General

/-! ### Powers of the sample size -/

theorem tendsto_natCast_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

theorem tendsto_natCast_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

theorem eventually_natCast_rpow_pos (p : ℝ) : ∀ᶠ t : ℕ in atTop, 0 < (t : ℝ) ^ p :=
  (eventually_gt_atTop 0).mono fun _ ht => Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _

theorem rpow_mul_rpow_pow {t : ℝ} (ht : 0 < t) (a p : ℝ) (n : ℕ) :
    t ^ a * (t ^ p) ^ n = t ^ (a + p * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]

/-! ### The step market -/

section StepMarket

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → Ω → ℝ}
  {β' β'' : ℕ → Ω → Fin 2 → ℝ} {x' x'' : (t : ℕ) → Ω → Fin 2 → Fin t → ℝ}

/-- **Theorem 5 fails as printed.** In the step market, whose supply is atomless and whose mean
values and budgets are normalized, the step `η = t^(-1/4)` satisfies the conditions of the theorem:
[`η → 0` and `√t η → ∞`](goal). But [for the pacing and for the Fisher multipliers, the error of
every entry of the feasible estimate `Ĥ`, divided by the printed rate `η² + 1 / (√t η)`, tends to
zero in probability](goal). -/
theorem stepMarket_feasible_printed_rate_fails (hθ : IsIIDSample P unitSupply θ)
    (h' : IsPacingSequence P stepValue stepBudget θ β' x')
    (h'' : IsFisherSequence P stepValue stepBudget θ β'' x'') :
    let e : ℕ → ℝ := fun t => (t : ℝ) ^ (-(1 / 4) : ℝ)
    let H := hessianMatrix unitSupply stepValue stepBudget stepBeta
    Tendsto e atTop (𝓝 0) ∧ Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop ∧
      (∀ i k, TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ *
        (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (β' t ω) (e t) i k - H i k)) atTop
          fun _ => 0) ∧
      ∀ i k, TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2 + 1 / (√(t : ℝ) * e t))⁻¹ *
        (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (β'' t ω) (e t) i k - H i k)) atTop
          fun _ => 0 := by
  intro e H
  have hv := isBoundedValuation_stepValue
  have hb := stepBudget_pos
  have h1 : Tendsto e atTop (𝓝 0) := tendsto_natCast_rpow_neg (by norm_num)
  have h0 : ∀ᶠ t in atTop, 0 < e t := eventually_natCast_rpow_pos _
  have h3 : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop := by
    refine (tendsto_natCast_rpow (show (0 : ℝ) < 1 / 4 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := rpow_mul_rpow_pow (Nat.cast_pos (α := ℝ) |>.mpr ht) 1 (-(1 / 4)) 3
    rw [Real.rpow_one] at this
    rw [this]; norm_num
  have h4 : Tendsto (fun t : ℕ => √(t : ℝ) * e t ^ 3) atTop (𝓝 0) := by
    refine (tendsto_natCast_rpow_neg (show (0 : ℝ) < 1 / 4 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.sqrt_eq_rpow, rpow_mul_rpow_pow (Nat.cast_pos.mpr ht)]; norm_num
  have h5 : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop := by
    refine (tendsto_natCast_rpow (show (0 : ℝ) < 1 / 4 by norm_num)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := rpow_mul_rpow_pow (Nat.cast_pos (α := ℝ) |>.mpr ht) (1 / 2) (-(1 / 4)) 1
    rw [pow_one] at this
    rw [Real.sqrt_eq_rpow, this]; norm_num
  exact ⟨h1, h5, feasible_printed_rate_pacing hθ hv hb isLimitFPPE_stepMarket h'
    (contDiffAt_stepMarket 4) h1 h0 h3 h4, feasible_printed_rate_fisher hθ hv hb
      isLimitLFM_stepMarket h'' (contDiffAt_stepMarket 4) h1 h0 h3 h4⟩

/-- **Steps longer than `t^(-1/5)` are dominated by the bias.** Let [`β'` be within `O_p(1/√t)` of
the limit multipliers](hyp:hβ'), and let [`η → 0`](hyp:he,he0) with [`t η⁵ → ∞`](hyp:h5). In the
step market [the error of the off-diagonal entry of `Ĥ`, divided by `η²`, converges in probability
to `-125/128`](goal), so the error is of exact order `η²`. -/
theorem stepMarket_feasible_bias (hθ : IsIIDSample P unitSupply θ)
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - stepBeta)) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    (h5 : Tendsto (fun t : ℕ => t * e t ^ 5) atTop atTop) :
    TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2)⁻¹ *
      (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (β' t ω) (e t) 0 1 -
        hessianMatrix unitSupply stepValue stepBudget stepBeta 0 1)) atTop
      fun _ => -(125 / 128) := by
  have := hθ.isProbabilityMeasure
  have hv := isBoundedValuation_stepValue
  have hinv := tendsto_inv_atTop_zero.comp h5
  have h4 : Tendsto (fun t : ℕ => (e t ^ 2)⁻¹ / (t * e t ^ 2)) atTop (𝓝 0) := by
    have := hinv.mul he
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [he0, eventually_gt_atTop 0] with t ht ht0
    have : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht0).ne'
    simp only [Function.comp_apply]
    field_simp
  have h2 : Tendsto (fun t : ℕ => (e t ^ 2)⁻¹ / √(t : ℝ)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at this
    refine this.congr' ?_
    filter_upwards [he0] with t ht
    have e1 : (e t ^ 2)⁻¹ / (t * e t ^ 2) = ((e t ^ 2)⁻¹) ^ 2 / t := by
      rw [inv_pow]; field_simp
    rw [Function.comp_apply, e1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- the feasible estimate and the oracle
  have k1 := tendstoInMeasure_secondDifference_sub (b := stepBudget) hθ hv stepBeta_pos
    (contDiffAt_stepMarket 3) hβ' he he0 (a := fun t => (e t ^ 2)⁻¹) (fun t => by positivity) h2 h4
    0 1
  -- the noise of the oracle
  have k2 : TendstoInMeasure P (fun (t : ℕ) ω => (e t ^ 2)⁻¹ *
      (secondDifference (dualObjective (sampleSupply t) (sampleValue stepValue
        (firstItems (θ · ω) t)) stepBudget) stepBeta (e t) 0 1 -
          secondDifference (dualObjective unitSupply stepValue stepBudget) stepBeta (e t) 0 1))
      atTop fun _ => 0 := by
    refine tendstoInMeasure_of_integral_sq_le (m := fun t : ℕ => (t * e t ^ 5)⁻¹) hinv ?_
    filter_upwards [he0, he.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num),
      eventually_ne_atTop 0] with t ht ht1 ht0
    have : NeZero t := ⟨ht0⟩
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    obtain ⟨m1, m2⟩ := (hθ.first t).integral_secondDifference_sub_sq_le (b := stepBudget) hv
      stepBeta ht 0 1
    simp only [mul_pow]
    refine ⟨m1.const_mul _, ?_⟩
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left m2 (by positivity)).trans ?_
    rw [secondDifference_stepMarket ht ht1]
    have hd : 1 / 2 ≤ 16 / 25 - e t ^ 2 := by nlinarith
    have h6 : |-(2 / 5) / (16 / 25 - e t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 16 / 25 - e t ^ 2), abs_neg,
        abs_of_pos (by norm_num), div_le_one (by linarith)]
      linarith
    calc ((e t ^ 2)⁻¹) ^ 2 * (2 * |-(2 / 5) / (16 / 25 - e t ^ 2)| / (2 * e t * t)) ≤
        ((e t ^ 2)⁻¹) ^ 2 * (2 * 1 / (2 * e t * t)) := by gcongr
      _ = _ := by field_simp
  -- the bias
  have k3 : Tendsto (fun t => (e t ^ 2)⁻¹ * (secondDifference (dualObjective unitSupply stepValue
      stepBudget) stepBeta (e t) 0 1 -
        hessianMatrix unitSupply stepValue stepBudget stepBeta 0 1)) atTop (𝓝 (-(125 / 128))) := by
    have m1 : Tendsto (fun t => -(5 / 8) / (16 / 25 - e t ^ 2)) atTop (𝓝 (-(125 / 128))) := by
      have := (tendsto_const_nhds (x := (-(5 / 8) : ℝ))).div
        ((tendsto_const_nhds (x := (16 / 25 : ℝ))).sub (he.pow 2)) (by norm_num)
      convert this using 2
      norm_num
    refine m1.congr' ?_
    filter_upwards [he0, he.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num)] with t ht ht1
    have hd : 16 / 25 - e t ^ 2 ≠ 0 := by nlinarith
    have hH : hessianMatrix unitSupply stepValue stepBudget stepBeta 0 1 = -(5 / 8) :=
      dualHessian_stepMarket
    rw [secondDifference_dualObjective_stepMarket, secondDifference_stepMarket ht ht1, hH,
      eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 2 ht.ne'), div_eq_mul_inv, div_eq_mul_inv]
    linear_combination 5 / 8 * mul_inv_cancel₀ hd
  have k4 := (k1.add k2).add (Statistics.Asymptotics.tendstoInMeasure_const (P := P) k3)
  rw [show (fun _ : Ω => (0 : ℝ) + 0 + -(125 / 128)) = fun _ => -(125 / 128) by simp] at k4
  refine k4.congr_left fun t => .of_forall fun ω => ?_
  simp only [hessianHat, Matrix.of_apply]
  ring

/-- **The step `t^(-1/5)` beats `t^(-1/6)`, for multipliers near the limit.** For [`β'` within
`O_p(1/√t)` of the limit multipliers](hyp:hβ') of the step market, [`t^(1/3)` times the error of the
off-diagonal entry of `Ĥ` converges to `-125/128` with the recommended step](goal), so that error is
of exact order `t^(-1/3)`. With [errors of order `η² + 1 / √(t η)`](hyp:h5), [`t^(1/3)` times the
error of every entry tends to zero with the step `t^(-1/5)`](goal). -/
theorem stepMarket_feasible_step_of (hθ : IsIIDSample P unitSupply θ)
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - stepBeta))
    (h5 : ∀ i k, BoundedInProbability P fun (t : ℕ) ω => (((t : ℝ) ^ (-(1 / 5) : ℝ)) ^ 2 +
      1 / √(t * (t : ℝ) ^ (-(1 / 5) : ℝ)))⁻¹ * (hessianHat stepValue stepBudget (firstItems
        (θ · ω) t) (β' t ω) ((t : ℝ) ^ (-(1 / 5) : ℝ)) i k -
          hessianMatrix unitSupply stepValue stepBudget stepBeta i k)) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ) ^ (1 / 3 : ℝ) *
        (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (β' t ω)
          ((t : ℝ) ^ (-(1 / 6) : ℝ)) 0 1 -
            hessianMatrix unitSupply stepValue stepBudget stepBeta 0 1)) atTop
        (fun _ => -(125 / 128)) ∧
      ∀ i k, TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ) ^ (1 / 3 : ℝ) *
        (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (β' t ω)
          ((t : ℝ) ^ (-(1 / 5) : ℝ)) i k -
            hessianMatrix unitSupply stepValue stepBudget stepBeta i k)) atTop fun _ => 0 := by
  refine ⟨?_, fun i k => ?_⟩
  · refine (stepMarket_feasible_bias hθ hβ' (e := fun t : ℕ => (t : ℝ) ^ (-(1 / 6) : ℝ))
      (tendsto_natCast_rpow_neg (by norm_num)) (eventually_natCast_rpow_pos _) ?_).congr' ?_ .rfl
    · refine (tendsto_natCast_rpow (show (0 : ℝ) < 1 / 6 by norm_num)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      have := rpow_mul_rpow_pow (Nat.cast_pos (α := ℝ) |>.mpr ht) 1 (-(1 / 6)) 5
      rw [Real.rpow_one] at this
      rw [this]; norm_num
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have e1 : (((t : ℝ) ^ (-(1 / 6) : ℝ)) ^ 2)⁻¹ = (t : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le, ← Real.rpow_neg ht'.le]; norm_num
      exact .of_forall fun ω => by rw [e1]
  · have h1 : Tendsto (fun t : ℕ => 2 * (t : ℝ) ^ (-(1 / 15) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_natCast_rpow_neg (show (0 : ℝ) < 1 / 15 by norm_num)).const_mul 2
    refine ((h5 i k).tendstoInMeasure_smul h1).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    refine .of_forall fun ω => ?_
    have e1 : ((t : ℝ) ^ (-(1 / 5) : ℝ)) ^ 2 = (t : ℝ) ^ (-(2 / 5) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht'.le]; norm_num
    have e2 : 1 / √(t * (t : ℝ) ^ (-(1 / 5) : ℝ)) = (t : ℝ) ^ (-(2 / 5) : ℝ) := by
      have : t * (t : ℝ) ^ (-(1 / 5) : ℝ) = (t : ℝ) ^ (4 / 5 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (t : ℝ)]
        rw [← Real.rpow_add ht']; norm_num
      rw [this, Real.sqrt_eq_rpow, ← Real.rpow_mul ht'.le, one_div, ← Real.rpow_neg ht'.le]
      norm_num
    have e3 : 2 * (t : ℝ) ^ (-(1 / 15) : ℝ) * ((t : ℝ) ^ (-(2 / 5) : ℝ) +
        (t : ℝ) ^ (-(2 / 5) : ℝ))⁻¹ = (t : ℝ) ^ (1 / 3 : ℝ) := by
      have h3 : (t : ℝ) ^ (-(1 / 15) : ℝ) =
          (t : ℝ) ^ (1 / 3 : ℝ) * (t : ℝ) ^ (-(2 / 5) : ℝ) := by
        rw [← Real.rpow_add ht']; norm_num
      have h4 : (t : ℝ) ^ (-(2 / 5) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht' _).ne'
      rw [h3]
      field_simp
      ring
    simp only [smul_eq_mul, e1, e2]
    rw [← mul_assoc, e3]

/-- **Section 4.4 recommends too long a step, for the feasible estimate.** In the step market, whose
supply is atomless and whose mean values and budgets are normalized, take the equilibrium
multipliers of the sample, for [pacing](hyp:h') and for [Fisher](hyp:h'') markets. With the
recommended step `t^(-1/6)`, [`t^(1/3)` times the error of the off-diagonal entry of `Ĥ` converges
in probability to `-125/128`](goal). With the step `t^(-1/5)`, [`t^(1/3)` times the error of every
entry tends to zero](goal). -/
theorem stepMarket_feasible_step (hθ : IsIIDSample P unitSupply θ)
    (h' : IsPacingSequence P stepValue stepBudget θ β' x')
    (h'' : IsFisherSequence P stepValue stepBudget θ β'' x'') :
    let H := hessianMatrix unitSupply stepValue stepBudget stepBeta
    let E : (ℕ → Ω → Fin 2 → ℝ) → ℝ → Fin 2 → Fin 2 → ℕ → Ω → ℝ := fun y p i k t ω =>
      (t : ℝ) ^ (1 / 3 : ℝ) * (hessianHat stepValue stepBudget (firstItems (θ · ω) t) (y t ω)
        ((t : ℝ) ^ (-p)) i k - H i k)
    (TendstoInMeasure P (E β' (1 / 6) 0 1) atTop (fun _ => -(125 / 128)) ∧
        ∀ i k, TendstoInMeasure P (E β' (1 / 5) i k) atTop fun _ => 0) ∧
      TendstoInMeasure P (E β'' (1 / 6) 0 1) atTop (fun _ => -(125 / 128)) ∧
        ∀ i k, TendstoInMeasure P (E β'' (1 / 5) i k) atTop fun _ => 0 := by
  intro H E
  have hv := isBoundedValuation_stepValue
  have hb := stepBudget_pos
  obtain ⟨h1, h2, -, h4⟩ := fifthStep_conditions
  exact ⟨stepMarket_feasible_step_of hθ (isLimitFPPE_stepMarket.boundedInProbability hθ hv hb h')
      (feasible_hessian_rate_pacing hθ hv hb isLimitFPPE_stepMarket h' (contDiffAt_stepMarket 4) h1
        h2 h4),
    stepMarket_feasible_step_of hθ (isLimitLFM_stepMarket.boundedInProbability hθ hv hb h'')
      (feasible_hessian_rate_fisher hθ hv hb isLimitLFM_stepMarket h'' (contDiffAt_stepMarket 4) h1
        h2 h4)⟩

end StepMarket

/-- **The feasible counterexamples have samples.** For independent uniform items, [there are pacing
and Fisher equilibria of the sampled step markets, the error of `Ĥ` at the step `t^(-1/4)` is of
smaller order than the printed rate, and the step `t^(-1/5)` beats `t^(-1/6)`](goal). -/
theorem stepMarket_feasible_witness :
    let H := hessianMatrix unitSupply stepValue stepBudget stepBeta
    ∃ β' x' β'' x'', IsPacingSequence unitItems stepValue stepBudget (fun τ s => s τ) β' x' ∧
      IsFisherSequence unitItems stepValue stepBudget (fun τ s => s τ) β'' x'' ∧
      ∀ y ∈ ({β', β''} : Set (ℕ → (ℕ → ℝ) → Fin 2 → ℝ)),
        (∀ i k, TendstoInMeasure unitItems (fun (t : ℕ) s => (((t : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2 +
          1 / (√(t : ℝ) * (t : ℝ) ^ (-(1 / 4) : ℝ)))⁻¹ * (hessianHat stepValue stepBudget
            (firstItems s t) (y t s) ((t : ℝ) ^ (-(1 / 4) : ℝ)) i k - H i k)) atTop fun _ => 0) ∧
        TendstoInMeasure unitItems (fun (t : ℕ) s => (t : ℝ) ^ (1 / 3 : ℝ) * (hessianHat stepValue
          stepBudget (firstItems s t) (y t s) ((t : ℝ) ^ (-(1 / 6) : ℝ)) 0 1 - H 0 1)) atTop
            (fun _ => -(125 / 128)) ∧
        ∀ i k, TendstoInMeasure unitItems (fun (t : ℕ) s => (t : ℝ) ^ (1 / 3 : ℝ) * (hessianHat
          stepValue stepBudget (firstItems s t) (y t s) ((t : ℝ) ^ (-(1 / 5) : ℝ)) i k - H i k))
            atTop fun _ => 0 := by
  intro H
  have hv := isBoundedValuation_stepValue
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv stepBudget_pos unitItems fun τ s => s τ
  obtain ⟨β'', x'', h''⟩ := exists_isFisherSequence hθ hv
    (fun i => by rw [stepMarket_normalized.1 i]; exact one_pos) stepBudget_pos
  obtain ⟨-, -, h1, h2⟩ := stepMarket_feasible_printed_rate_fails hθ h' h''
  obtain ⟨h3, h4⟩ := stepMarket_feasible_step hθ h' h''
  refine ⟨β', x', β'', x'', h', h'', fun y hy => ?_⟩
  rcases hy with rfl | rfl
  · exact ⟨h1, h3⟩
  · exact ⟨h2, h4⟩

end ExperimentLib.LiaoKroerBootstrap
