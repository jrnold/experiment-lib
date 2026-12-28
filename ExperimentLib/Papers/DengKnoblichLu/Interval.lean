/-
Coverage of the Delta-method interval for a percent change, eq. (4) and Algorithm 1 of Deng,
Knoblich & Lu (arXiv:1803.06336v4), Section 2.2, with the variance estimated from the sample.

* `sampleCov_ae_tendsto`: the sample covariance (divisor `n − 1`) of iid pairs is strongly
  consistent.
* `delta_interval_coverage`: the interval `pest ± z √(vest/n)` covers `Δ% = (μy − μx)/μx` with
  probability tending to `P(|N(0, 1)| ≤ z)`, whatever multiple `s` of the bias correction `bc` is
  added to `Ȳ/X̄ − 1`. So the sign error of Algorithm 1 has no first-order effect.
* `eq4_interval_coverage`: the case `s = 0`, with the half-width written as in eq. (4).
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.Coverage

@[expose] public section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Finset Filter

namespace ExperimentLib
namespace DengKnoblichLu

/-- Algorithm 1's `vest`, with `s_xy` for the undefined `s_xt`. -/
noncomputable def vestAlg {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  let xb := (∑ i, x i) / n
  let yb := (∑ i, y i) / n
  sampleCov y y / xb ^ 2 - 2 * (yb / xb ^ 3) * sampleCov x y + yb ^ 2 / xb ^ 4 * sampleCov x x

lemma sampleCov_eq (a b : ℕ → ℝ) {n : ℕ} (hn : 1 < n) :
    sampleCov (fun i : Fin n => a i) (fun i : Fin n => b i) =
      (1 - (n : ℝ)⁻¹)⁻¹ * ((∑ k ∈ range n, a k * b k) / n -
        (∑ k ∈ range n, a k) / n * ((∑ k ∈ range n, b k) / n)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hd : (1 - (n : ℝ)⁻¹)⁻¹ = n / (n - 1) := by field_simp
  unfold sampleCov
  rw [Fin.sum_univ_eq_sum_range (fun k => a k) n, Fin.sum_univ_eq_sum_range (fun k => b k) n,
    Fin.sum_univ_eq_sum_range (fun k => (a k - (∑ k ∈ range n, a k) / n) *
      (b k - (∑ k ∈ range n, b k) / n)) n, hd]
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul]
  field_simp
  ring

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Consistency of the sample covariance** for iid pairs. -/
lemma sampleCov_ae_tendsto {A B : ℕ → Ω → ℝ} (hA0 : MemLp (A 0) 2 P) (hB0 : MemLp (B 0) 2 P)
    (hindep : iIndepFun (fun k ω => (A k ω, B k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (A k ω, B k ω)) (fun ω => (A 0 ω, B 0 ω)) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleCov (fun i : Fin n => A i ω) (fun i : Fin n => B i ω)) atTop
      (𝓝 cov[A 0, B 0; P]) := by
  have hg : Measurable fun p : ℝ × ℝ => p.1 * p.2 := by fun_prop
  have hind : iIndepFun (fun k ω => A k ω * B k ω) P :=
    hindep.comp (fun _ p => p.1 * p.2) fun _ => hg
  have hAB := strong_law_ae_real (fun k ω => A k ω * B k ω) (hA0.integrable_mul hB0)
    (fun i j hij => hind.indepFun hij) (fun k => (hident k).comp hg)
  filter_upwards [hAB, smean_X_ae_tendsto hA0 hindep hident, smean_Y_ae_tendsto hB0 hindep hident]
    with ω h1 h2 h3
  have hc : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by simp)
    simpa using this
  have h := hc.mul (h1.sub (h2.mul h3))
  rw [one_mul] at h
  have hcov : cov[A 0, B 0; P] = (∫ ω, A 0 ω * B 0 ω ∂P) - (∫ ω, A 0 ω ∂P) * ∫ ω, B 0 ω ∂P := by
    rw [covariance_eq_sub hA0 hB0]
    rfl
  rw [hcov]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact (sampleCov_eq (fun k => A k ω) (fun k => B k ω) hn).symm

variable {X Y : ℕ → Ω → ℝ} (hXm : ∀ k, Measurable (X k)) (hYm : ∀ k, Measurable (Y k))
  (hX0 : MemLp (X 0) 2 P) (hY0 : MemLp (Y 0) 2 P)
  (hindep : iIndepFun (fun k ω => (X k ω, Y k ω)) P)
  (hident : ∀ k, IdentDistrib (fun ω => (X k ω, Y k ω)) (fun ω => (X 0 ω, Y 0 ω)) P P)

lemma measurable_sampleCov {A B : ℕ → Ω → ℝ} (hA : ∀ k, Measurable (A k))
    (hB : ∀ k, Measurable (B k)) (n : ℕ) :
    Measurable fun ω => sampleCov (fun i : Fin n => A i ω) (fun i : Fin n => B i ω) := by
  unfold sampleCov
  fun_prop

include hXm hYm hX0 hY0 hindep hident in
/-- **Asymptotic coverage of Algorithm 1's interval** (Section 2.2). For iid pairs with `μx ≠ 0` and
`Var W > 0`, the interval `Ȳ/X̄ − 1 + s bc ± z √(vest/n)` covers `Δ% = (μy − μx)/μx` with
probability tending to `P(|N(0, 1)| ≤ z)`, for every `s`: `s = 1` is Algorithm 1 as printed,
`s = 0` is eq. (4), and `s = −1` subtracts the correction. -/
theorem delta_interval_coverage (hμ : ∫ ω, X 0 ω ∂P ≠ 0) (z s : ℝ)
    (hv : 0 < Var[Y 0; P] - 2 * ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) * cov[X 0, Y 0; P]
      + ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]) :
    Tendsto (fun n : ℕ => P {ω | |pestWith biasAlg s (fun i : Fin n => X i ω) (fun i => Y i ω) -
        ((∫ ω, Y 0 ω ∂P) - ∫ ω, X 0 ω ∂P) / ∫ ω, X 0 ω ∂P| ≤
          z * Real.sqrt (vestAlg (fun i : Fin n => X i ω) (fun i => Y i ω) / n)}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  set μx := ∫ ω, X 0 ω ∂P with hμx
  set μy := ∫ ω, Y 0 ω ∂P with hμy
  set v := (Var[Y 0; P] - 2 * (μy / μx) * cov[X 0, Y 0; P] + (μy / μx) ^ 2 * Var[X 0; P]) / μx ^ 2
    with hvdef
  have hv0 : 0 < v := div_pos hv (by positivity)
  have hclt := pct_change_clt hXm hYm hX0 hY0 hindep hident (P' := gaussianReal 0 1)
    (Z := fun g : ℝ => Real.sqrt v * g) hμ (hasLaw_const_mul_gaussian (Real.sq_sqrt hv0.le).symm)
  have hsw : Measurable fun p : ℝ × ℝ => (p.1, p.1) := by fun_prop
  have hsw' : Measurable fun p : ℝ × ℝ => (p.2, p.2) := by fun_prop
  have cXX := sampleCov_ae_tendsto hX0 hX0 (hindep.comp (fun _ p => (p.1, p.1)) fun _ => hsw)
    fun k => (hident k).comp hsw
  have cYY := sampleCov_ae_tendsto hY0 hY0 (hindep.comp (fun _ p => (p.2, p.2)) fun _ => hsw')
    fun k => (hident k).comp hsw'
  have cXY := sampleCov_ae_tendsto hX0 hY0 hindep hident
  rw [covariance_self hX0.aemeasurable] at cXX
  rw [covariance_self hY0.aemeasurable] at cYY
  have hmX := smean_X_ae_tendsto hX0 hindep hident
  have hmY := smean_Y_ae_tendsto hY0 hindep hident
  have hfs : ∀ (Z : ℕ → Ω → ℝ) (n : ℕ) ω, (∑ i : Fin n, Z i ω) / n = smean Z n ω := fun Z n ω => by
    rw [Fin.sum_univ_eq_sum_range (fun k => Z k ω) n, smean]
  have hsmm : ∀ {Z : ℕ → Ω → ℝ}, (∀ k, Measurable (Z k)) → ∀ n, Measurable (smean Z n) := by
    intro Z hZ n
    exact (Finset.measurable_fun_sum _ fun k _ => hZ k).div_const _
  -- the estimated standard deviation is consistent
  set V : ℕ → Ω → ℝ := fun n ω => vestAlg (fun i : Fin n => X i ω) (fun i => Y i ω) with hV
  have hVeq : ∀ n ω, V n ω = sampleCov (fun i : Fin n => Y i ω) (fun i => Y i ω) / smean X n ω ^ 2
      - 2 * (smean Y n ω / smean X n ω ^ 3) * sampleCov (fun i : Fin n => X i ω) (fun i => Y i ω)
      + smean Y n ω ^ 2 / smean X n ω ^ 4 *
        sampleCov (fun i : Fin n => X i ω) (fun i => X i ω) := fun n ω => by
    simp only [hV, vestAlg, hfs]
  have hVm : ∀ n, Measurable (V n) := fun n => by
    have h1 := measurable_sampleCov hYm hYm n
    have h2 := measurable_sampleCov hXm hYm n
    have h3 := measurable_sampleCov hXm hXm n
    have h4 := hsmm hXm n
    have h5 := hsmm hYm n
    rw [show V n = _ from funext (hVeq n)]
    fun_prop
  have hVc : ∀ᵐ ω ∂P, Tendsto (fun n => Real.sqrt (V n ω)) atTop (𝓝 (Real.sqrt v)) := by
    filter_upwards [cXX, cYY, cXY, hmX, hmY] with ω h1 h2 h3 h4 h5
    refine (Real.continuous_sqrt.tendsto v).comp ?_
    have h := ((h2.div (h4.pow 2) (pow_ne_zero 2 hμ)).sub
      (((h5.div (h4.pow 3) (pow_ne_zero 3 hμ)).const_mul 2).mul h3)).add
      (((h5.pow 2).div (h4.pow 4) (pow_ne_zero 4 hμ)).mul h1)
    rw [vestAlg_eq_ratio_variance _ _ _ _ _ hμ] at h
    exact h.congr fun n => (hVeq n ω).symm
  -- the bias correction is `o(1/√n)`
  set B : ℕ → Ω → ℝ := fun n ω => Real.sqrt n * (s * biasAlg n (smean X n ω) (smean Y n ω)
    (sampleCov (fun i : Fin n => X i ω) (fun i => X i ω))
    (sampleCov (fun i : Fin n => X i ω) (fun i => Y i ω))) with hB
  have hBm : ∀ n, Measurable (B n) := fun n => by
    have h2 := measurable_sampleCov hXm hYm n
    have h3 := measurable_sampleCov hXm hXm n
    have h4 := hsmm hXm n
    have h5 := hsmm hYm n
    simp only [hB, biasAlg]
    fun_prop
  have hBc : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω) atTop (𝓝 0) := by
    filter_upwards [cXX, cXY, hmX, hmY] with ω h1 h3 h4 h5
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h := hinv.mul (((((h5.div (h4.pow 3) (pow_ne_zero 3 hμ)).mul h1).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).div (h4.pow 2) (pow_ne_zero 2 hμ)).mul
        h3))).const_mul s)
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr : Real.sqrt n * (1 / n) = (Real.sqrt n)⁻¹ := by
      rw [mul_one_div, Real.sqrt_div_self', one_div]
    simp only [hB, biasAlg, Pi.div_apply]
    rw [← hr]
    ring
  have hT := hclt.add_of_tendstoInMeasure_const (c := (0 : ℝ))
    (tendstoInMeasure_of_tendsto_ae (fun n => (hBm n).aestronglyMeasurable) hBc)
    (fun n => (hBm n).aemeasurable)
  simp only [add_zero] at hT
  have h := Statistics.Asymptotics.tendsto_measure_abs_le (z := z) (Real.sqrt_pos.mpr hv0) hT
    (fun n => (hVm n).sqrt.aemeasurable)
    (tendstoInMeasure_of_tendsto_ae (fun n => (hVm n).sqrt.aestronglyMeasurable) hVc)
  -- the events agree when `X̄ₙ ≠ 0`
  have hbad := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae
    (fun n => (hsmm hXm n).aestronglyMeasurable) hmX)) |μx| (abs_pos.mpr hμ)
  refine Statistics.Asymptotics.tendsto_measure_of_agree h hbad ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω hω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := Real.sqrt_pos.mpr hn'
  have hx : smean X n ω ≠ 0 := fun h0 => hω (by simp [h0, hμx])
  change |_| ≤ _ ↔ |_| ≤ _
  simp only [Pi.add_apply, pestWith, hfs, hB, hV]
  have e : ∀ b : ℝ, Real.sqrt n * ((smean Y n ω - smean X n ω) / smean X n ω - (μy - μx) / μx)
      + Real.sqrt n * b =
      Real.sqrt n * (smean Y n ω / smean X n ω - 1 + b - (μy - μx) / μx) := fun b => by
    rw [sub_div (smean Y n ω), div_self hx]
    ring
  rw [Real.sqrt_div' _ hn'.le, ← mul_div_assoc, le_div_iff₀ hsq, e, abs_mul, abs_of_pos hsq,
    mul_comm (Real.sqrt n) |_|]

include hXm hYm hX0 hY0 hindep hident in
/-- **Asymptotic coverage of eq. (4)**: the interval
`Ȳ/X̄ − 1 ± z/(√n |X̄|) √(s_y² − 2 (Ȳ/X̄) s_xy + (Ȳ/X̄)² s_x²)`, with the moments estimated from the
sample, covers `Δ%` with probability tending to `P(|N(0, 1)| ≤ z)`. -/
theorem eq4_interval_coverage (hμ : ∫ ω, X 0 ω ∂P ≠ 0) (z : ℝ)
    (hv : 0 < Var[Y 0; P] - 2 * ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) * cov[X 0, Y 0; P]
      + ((∫ ω, Y 0 ω ∂P) / ∫ ω, X 0 ω ∂P) ^ 2 * Var[X 0; P]) :
    Tendsto (fun n : ℕ => P {ω | |(smean Y n ω / smean X n ω - 1) -
        ((∫ ω, Y 0 ω ∂P) - ∫ ω, X 0 ω ∂P) / ∫ ω, X 0 ω ∂P| ≤
          z / (Real.sqrt n * |smean X n ω|) *
            Real.sqrt (sampleCov (fun i : Fin n => Y i ω) (fun i => Y i ω)
              - 2 * (smean Y n ω / smean X n ω) *
                sampleCov (fun i : Fin n => X i ω) (fun i => Y i ω)
              + (smean Y n ω / smean X n ω) ^ 2 *
                sampleCov (fun i : Fin n => X i ω) (fun i => X i ω))}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have h := delta_interval_coverage hXm hYm hX0 hY0 hindep hident hμ z 0 hv
  have hmX := smean_X_ae_tendsto hX0 hindep hident
  have hbad := (tendstoInMeasure_iff_norm.mp (tendstoInMeasure_of_tendsto_ae
    (fun n => ((Finset.measurable_fun_sum _ fun k _ => hXm k).div_const _).aestronglyMeasurable)
      hmX)) |∫ ω, X 0 ω ∂P| (abs_pos.mpr hμ)
  refine Statistics.Asymptotics.tendsto_measure_of_agree h hbad
    (Eventually.of_forall fun n ω hω => ?_)
  have hx : smean X n ω ≠ 0 := fun h0 => hω (by
    change _ ≤ ‖smean X n ω - _‖
    simp [h0])
  have hfs : ∀ (Z : ℕ → Ω → ℝ), (∑ i : Fin n, Z i ω) / n = smean Z n ω := fun Z => by
    rw [Fin.sum_univ_eq_sum_range (fun k => Z k ω) n, smean]
  change |_| ≤ _ ↔ |_| ≤ _
  simp only [pestWith, vestAlg, hfs, zero_mul, add_zero]
  rw [vestAlg_eq_ratio_variance _ _ _ _ _ hx, Real.sqrt_div' _ (Nat.cast_nonneg n),
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, div_div, mul_comm |_| (Real.sqrt n),
    div_mul_eq_mul_div, mul_div_assoc]

end Limit

end DengKnoblichLu
end ExperimentLib
