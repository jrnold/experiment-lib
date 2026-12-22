module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bright, Delarue & Lobel, Corollary 2: the expected bias of the SP estimator

Corollary 2 of [bright2024] bounds the expected bias of the shadow-price estimator in the
finite-sample model: if the finite-sample partial-treatment value function `Ψ_τ` is twice
differentiable on `[0, 1]` with `|Ψ''_τ| ≤ M`, then `|E[Δ̂^τ_SP] − Δ^τ| ≤ M/2`, where
`Δ^τ = Ψ_τ(1) − Ψ_τ(0)`. The paper derives it from Theorem 6, `E[Δ̂^τ_SP] = Ψ'_τ(ρ)`.

Theorem 6 and the finite-sample model (Definition 6) are not formalized, so `Ψ` here is any real
function on `[0, 1]`, and the estimator's mean enters through Theorem 6's conclusion as a
hypothesis. The proof writes the treatment effect as an integral of the derivative,
`Δ = ∫₀¹ Ψ'(t) dt` (fundamental theorem of calculus, one-sided derivatives at the endpoints), so
`Ψ'(ρ) − Δ = ∫₀¹ (Ψ'(ρ) − Ψ'(t)) dt`; the mean value theorem gives
`|Ψ'(ρ) − Ψ'(t)| ≤ M |t − ρ|`, and `∫₀¹ |t − ρ| dt ≤ 1/2` for `ρ ∈ [0, 1]`.

## Main results

* `ExperimentLib.BrightDelarueLobel.integral_abs_sub_le_half`: `∫₀¹ |t − ρ| dt ≤ 1/2`.
* `ExperimentLib.BrightDelarueLobel.abs_deriv_sub_le_of_second`: `|Ψ''| ≤ M` on `[0, 1]` makes
  `Ψ'` `M`-Lipschitz there.
* `ExperimentLib.BrightDelarueLobel.abs_deriv_sub_delta_le`: if `Ψ'` is integrable and
  `M`-Lipschitz at `ρ`, then `|Ψ'(ρ) − Δ| ≤ M/2`.
* `ExperimentLib.BrightDelarueLobel.abs_deriv_sub_delta_le_of_second`: the analytic step of
  Corollary 2, with `|Ψ''| ≤ M`.
* `ExperimentLib.BrightDelarueLobel.abs_spMean_sub_delta_le`: Corollary 2's bound for an abstract
  `Ψ` and a number `spMean`, assuming Theorem 6's identity `spMean = Ψ'(ρ)`.

## References

* [bright2024] I. Bright, A. Delarue and I. Lobel, *Reducing Marketplace Interference Bias Via
  Shadow Prices*, arXiv:2205.02274v4, Management Science (2025), Corollary 2.
-/

open Set MeasureTheory

@[expose] public section

namespace ExperimentLib.BrightDelarueLobel

/-- For [`ρ ∈ [0, 1]`](hyp:hρ), [`∫₀¹ |t − ρ| dt ≤ 1/2`](goal). (The integral is
`(ρ² + (1 − ρ)²)/2`.) -/
theorem integral_abs_sub_le_half {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, |t - ρ| ≤ 1 / 2 := by
  obtain ⟨h0, h1⟩ := hρ
  have hc : Continuous fun t : ℝ => |t - ρ| := (continuous_id.sub continuous_const).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ρ) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hL : ∫ t in (0 : ℝ)..ρ, |t - ρ| = ∫ t in (0 : ℝ)..ρ, (ρ - t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h0] at ht
      rw [abs_of_nonpos (by linarith [ht.2])]; ring
  have hR : ∫ t in ρ..(1 : ℝ), |t - ρ| = ∫ t in ρ..(1 : ℝ), (t - ρ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le h1] at ht
      rw [abs_of_nonneg (by linarith [ht.1])]
  rw [hL, hR, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  nlinarith

/-- **A bounded second derivative makes `Ψ'` Lipschitz.** If [`Ψ'` has derivative `Ψ''` within
`[0, 1]`](hyp:h') and [`|Ψ''| ≤ M` there](hyp:hM), then for [`ρ ∈ [0, 1]`](hyp:hρ),
[`|Ψ'(t) − Ψ'(ρ)| ≤ M |t − ρ|` on `[0, 1]`](goal) (mean value theorem). -/
theorem abs_deriv_sub_le_of_second {Ψ' Ψ'' : ℝ → ℝ} {M ρ : ℝ}
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ' (Ψ'' t) (Icc 0 1) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |Ψ'' t| ≤ M) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, |Ψ' t - Ψ' ρ| ≤ M * |t - ρ| := by
  intro t ht
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ψ') (f' := Ψ'')
    (s := Icc 0 1) h' (fun x hx => by simpa using hM x hx) (convex_Icc 0 1) hρ ht
  simpa [Real.norm_eq_abs] using this

/-- **The treatment effect is the integral of the derivative.** If [`Ψ` has derivative `Ψ'`
within `[0, 1]`](hyp:hΨ) and [`Ψ'` is integrable on `[0, 1]`](hyp:hint), then
[`∫₀¹ Ψ'(t) dt = Ψ(1) − Ψ(0)`](goal). -/
theorem integral_deriv_eq_delta {Ψ Ψ' : ℝ → ℝ}
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t)
    (hint : IntervalIntegrable Ψ' volume 0 1) :
    ∫ t in (0 : ℝ)..1, Ψ' t = Ψ 1 - Ψ 0 :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    (fun t ht => (hΨ t ht).continuousWithinAt)
    (fun t ht => ((hΨ t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hint

/-- **The analytic step of Corollary 2, Lipschitz form.** If
[`Ψ` has derivative `Ψ'` within `[0, 1]`](hyp:hΨ),
[`Ψ'` is integrable on `[0, 1]`](hyp:hint) and [`M`-Lipschitz at `ρ`](hyp:hL), with
[`ρ ∈ [0, 1]`](hyp:hρ) and [`M ≥ 0`](hyp:hM), then [`|Ψ'(ρ) − (Ψ(1) − Ψ(0))| ≤ M/2`](goal).
The proof uses `Δ = ∫₀¹ Ψ'`. -/
theorem abs_deriv_sub_delta_le {Ψ Ψ' : ℝ → ℝ} {M ρ : ℝ}
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t)
    (hint : IntervalIntegrable Ψ' volume 0 1)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, |Ψ' t - Ψ' ρ| ≤ M * |t - ρ|) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) : |Ψ' ρ - (Ψ 1 - Ψ 0)| ≤ M / 2 := by
  have heq : Ψ' ρ - (Ψ 1 - Ψ 0) = ∫ t in (0 : ℝ)..1, (Ψ' ρ - Ψ' t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      integral_deriv_eq_delta hΨ hint]
    simp
  have hg : IntervalIntegrable (fun t : ℝ => M * |t - ρ|) volume 0 1 :=
    (continuous_const.mul (continuous_id.sub continuous_const).abs).intervalIntegrable _ _
  have hle : ‖∫ t in (0 : ℝ)..1, (Ψ' ρ - Ψ' t)‖ ≤ ∫ t in (0 : ℝ)..1, M * |t - ρ| :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hL t (Ioc_subset_Icc_self ht)) hg
  rw [heq, ← Real.norm_eq_abs]
  calc _ ≤ ∫ t in (0 : ℝ)..1, M * |t - ρ| := hle
    _ = M * ∫ t in (0 : ℝ)..1, |t - ρ| := intervalIntegral.integral_const_mul _ _
    _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left (integral_abs_sub_le_half hρ) hM
    _ = M / 2 := by ring

/-- **The analytic step of Corollary 2.** If [`Ψ` has derivative `Ψ'`](hyp:hΨ) and
[`Ψ'` has derivative `Ψ''` within `[0, 1]`](hyp:hΨ') with [`|Ψ''| ≤ M` there](hyp:hM), then
[`|Ψ'(ρ) − (Ψ(1) − Ψ(0))| ≤ M/2`](goal) for every [`ρ ∈ [0, 1]`](hyp:hρ). -/
theorem abs_deriv_sub_delta_le_of_second {Ψ Ψ' Ψ'' : ℝ → ℝ} {M ρ : ℝ}
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t)
    (hΨ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ' (Ψ'' t) (Icc 0 1) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |Ψ'' t| ≤ M) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    |Ψ' ρ - (Ψ 1 - Ψ 0)| ≤ M / 2 := by
  have hcont : ContinuousOn Ψ' (Icc 0 1) := fun t ht => (hΨ' t ht).continuousWithinAt
  exact abs_deriv_sub_delta_le hΨ (hcont.intervalIntegrable_of_Icc zero_le_one)
    (abs_deriv_sub_le_of_second hΨ' hM hρ) hρ
    ((abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩))

/-- **Corollary 2, given Theorem 6.** Let `Ψ` stand for the finite-sample partial-treatment value
function (any real function here), with [derivative `Ψ'`](hyp:hΨ) and [second derivative `Ψ''`
within `[0, 1]`](hyp:hΨ'), and [`|Ψ''| ≤ M` there](hyp:hM). If
[the SP estimator's mean is `Ψ'(ρ)`](hyp:hSP) (Theorem 6, not formalized) at the experiment state
[`ρ ∈ [0, 1]`](hyp:hρ), then its expected bias satisfies
[`|E[Δ̂_SP] − Δ| ≤ M/2`](goal), with `Δ = Ψ(1) − Ψ(0)`. -/
theorem abs_spMean_sub_delta_le {Ψ Ψ' Ψ'' : ℝ → ℝ} {M ρ spMean : ℝ}
    (hΨ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ (Ψ' t) (Icc 0 1) t)
    (hΨ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Ψ' (Ψ'' t) (Icc 0 1) t)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |Ψ'' t| ≤ M) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hSP : spMean = Ψ' ρ) :
    |spMean - (Ψ 1 - Ψ 0)| ≤ M / 2 :=
  hSP ▸ abs_deriv_sub_delta_le_of_second hΨ hΨ' hM hρ

end ExperimentLib.BrightDelarueLobel
