/-
M6: the Gaussian facts behind `docs/notes/bias-aware-power.md`.

With `Φ` the standard normal CDF and a critical value `z > 0` (so `α = 2(1 − Φ(z))`):

- the coverage of the nominal CI for the GATE, `cover(r) = Φ(z − r) − Φ(−z − r)` with
  `r` = bias/SE, is even, equals `1 − α` at `r = 0`, is strictly decreasing for `r ≥ 0`, and
  tends to `0`;
- the two-sided rejection probability `Φ(t − z) + Φ(−t − z)` (with `t = δ/s`) is
  `1 − cover(t)`: it is `α` at `t = 0` and strictly greater than `α` for every `t ≠ 0`;
- correct-sign power `Φ(t − z)` is strictly increasing in `t`;
- with a fixed bias `b ≠ 0` and `s = c/√n`, coverage tends to `0` as `n → ∞` ("confidently
  wrong").

The strict decrease of `cover` compares the Gaussian density on two intervals of equal
length, one reflected towards the origin.
-/
module

public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace ExperimentLib

/-- The [coverage of the nominal CI](goal) `Φ(z − r) − Φ(−z − r)` for [a critical
value](hyp:z) at [bias over standard error](hyp:r). -/
noncomputable def cover (z r : ℝ) : ℝ := stdNormalCDF (z - r) - stdNormalCDF (-z - r)

/-- The [two-sided rejection probability](goal) `Φ(t − z) + Φ(−t − z)` of a z-test with
[critical value](hyp:z) when the estimate is centered at [`t` standard errors](hyp:t). -/
noncomputable def rejectProb (z t : ℝ) : ℝ := stdNormalCDF (t - z) + stdNormalCDF (-t - z)

/-- The [nominal size](goal) `α = 2(1 − Φ(z))` of [a critical value](hyp:z). -/
noncomputable def sizeOf (z : ℝ) : ℝ := 2 * (1 - stdNormalCDF z)

/-- The standard normal density is larger closer to the origin: `φ(y) < φ(x)` iff `x² < y²`. -/
lemma gaussianPDFReal_lt_iff (x y : ℝ) :
    gaussianPDFReal 0 1 y < gaussianPDFReal 0 1 x ↔ x ^ 2 < y ^ 2 := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have hc : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  rw [mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

section Proofs

variable (z : ℝ)

/-- Coverage is even in `r`. -/
theorem cover_neg (r : ℝ) : cover z (-r) = cover z r := by
  unfold cover
  have h1 : stdNormalCDF (z - -r) = 1 - stdNormalCDF (-z - r) := by
    rw [← stdNormalCDF_neg]; ring_nf
  have h2 : stdNormalCDF (-z - -r) = 1 - stdNormalCDF (z - r) := by
    rw [← stdNormalCDF_neg]; ring_nf
  rw [h1, h2]
  ring

/-- With no bias, coverage is nominal: `cover(0) = 1 − α`. -/
theorem cover_zero : cover z 0 = 1 - sizeOf z := by
  unfold cover sizeOf
  rw [sub_zero, sub_zero, stdNormalCDF_neg]
  ring

/-- The rejection probability is one minus the coverage. -/
theorem rejectProb_eq (t : ℝ) : rejectProb z t = 1 - cover z t := by
  unfold rejectProb cover
  have h1 : stdNormalCDF (t - z) = 1 - stdNormalCDF (z - t) := by
    rw [← stdNormalCDF_neg]; ring_nf
  have h2 : stdNormalCDF (-t - z) = 1 - stdNormalCDF (z + t) := by
    rw [← stdNormalCDF_neg]; ring_nf
  have h3 : stdNormalCDF (-z - t) = 1 - stdNormalCDF (z + t) := by
    rw [← stdNormalCDF_neg]; ring_nf
  rw [h1, h2, h3]
  ring

/-- **Coverage falls as bias grows.** For [a positive critical value](hyp:hz), `cover` is
strictly decreasing on `r ≥ 0`. -/
theorem cover_strictAntiOn (hz : 0 < z) : StrictAntiOn (cover z) (Set.Ici 0) := by
  intro r hr r' hr' hlt
  simp only [Set.mem_Ici] at hr hr'
  have hcont0 : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal; fun_prop
  set f : ℝ → ℝ := gaussianPDFReal 0 1
  have hcont : Continuous f := hcont0
  have hint2 : IntervalIntegrable (fun x => f (x - 2 * z)) volume (z - r') (z - r) :=
    (hcont.comp (continuous_sub_right _)).intervalIntegrable _ _
  -- the two pieces as integrals over intervals of length `r' − r`
  have hpdf : stdNormalPDF = f := funext stdNormalPDF_def
  have hA : stdNormalCDF (z - r) - stdNormalCDF (z - r') = ∫ x in (z - r')..(z - r), f x := by
    rw [← intervalIntegral_stdNormalPDF, hpdf]
  have hB : stdNormalCDF (-z - r) - stdNormalCDF (-z - r')
      = ∫ x in (z - r')..(z - r), f (x - 2 * z) := by
    rw [← intervalIntegral_stdNormalPDF, hpdf, intervalIntegral.integral_comp_sub_right]
    ring_nf
  have hpos : 0 < ∫ x in (z - r')..(z - r), (f x - f (x - 2 * z)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hcont.intervalIntegrable _ _).sub hint2
    · intro x hx
      rw [sub_pos, gaussianPDFReal_lt_iff]
      have : x < z := by linarith [hx.2]
      nlinarith
    · linarith
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) hint2, ← hA, ← hB] at hpos
  unfold cover
  linarith

/-- Coverage tends to `0` as bias over SE grows. -/
theorem cover_tendsto_zero : Tendsto (cover z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => stdNormalCDF (z - r)) atTop (𝓝 0) :=
    tendsto_stdNormalCDF_atBot.comp (tendsto_atBot_add_const_left _ z tendsto_neg_atTop_atBot
      |>.congr fun r => by ring)
  have h2 : Tendsto (fun r => stdNormalCDF (-z - r)) atTop (𝓝 0) :=
    tendsto_stdNormalCDF_atBot.comp (tendsto_atBot_add_const_left _ (-z) tendsto_neg_atTop_atBot
      |>.congr fun r => by ring)
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h.congr fun r => rfl

/-- With the estimate centered at zero, the rejection probability is the nominal size `α`. -/
theorem rejectProb_zero : rejectProb z 0 = sizeOf z := by
  rw [rejectProb_eq, cover_zero]; ring

/-- **Any bias inflates the rejection rate.** For [a positive critical value](hyp:hz), the
rejection probability is strictly greater than `α` for [every nonzero center](hyp:ht). -/
theorem rejectProb_gt_size (hz : 0 < z) {t : ℝ} (ht : t ≠ 0) : sizeOf z < rejectProb z t := by
  rw [rejectProb_eq, ← rejectProb_zero, rejectProb_eq]
  have key : cover z |t| < cover z 0 :=
    cover_strictAntiOn z hz (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg t))
      (abs_pos.mpr ht)
  have heven : cover z |t| = cover z t := by
    rcases abs_choice t with h | h <;> rw [h]
    exact cover_neg z t
  rw [heven] at key
  linarith

/-- Correct-sign power `Φ(t − z)` is strictly increasing in `t = δ/s`. -/
theorem correctSign_strictMono : StrictMono (fun t => stdNormalCDF (t - z)) :=
  fun _ _ h => strictMono_stdNormalCDF (by linarith)

/-- **Confidently wrong.** With [a fixed nonzero bias](hyp:hb) and a standard error
`c/√n` for [a positive constant](hyp:hc), the coverage of the nominal CI for the GATE tends to
`0` as the experiment grows. -/
theorem cover_tendsto_zero_of_bias (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    Tendsto (fun n : ℕ => cover z (|b| / (c / Real.sqrt n))) atTop (𝓝 0) := by
  have hk : 0 < |b| / c := div_pos (abs_pos.mpr hb) hc
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => |b| / (c / Real.sqrt n)) atTop atTop := by
    refine (hsqrt.const_mul_atTop hk).congr fun n => ?_
    rw [div_div_eq_mul_div]; ring
  exact (cover_tendsto_zero z).comp hr

end Proofs

end ExperimentLib
