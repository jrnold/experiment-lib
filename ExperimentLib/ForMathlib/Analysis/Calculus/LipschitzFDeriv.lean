module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Lipschitz functions whose derivative is bounded where it exists

A real function that is Lipschitz on an open convex set, with some constant, and whose derivative
has norm at most `C` at every point of the set where it exists, is `C`-Lipschitz there. By
Rademacher's theorem and Fubini's theorem, almost every parallel shift of a segment has the
derivative bound almost everywhere, and the fundamental theorem of calculus applies on it.

PaperLib's `lipschitzWith_of_ae_norm_fderiv_le` is the version for a function that is Lipschitz on
the whole space.

## Main results

* `LipschitzOnWith.abs_sub_le_of_norm_fderiv_le`
-/

open MeasureTheory Measure Filter Topology Set
open scoped NNReal

@[expose] public section

/-- Let [`U` be open](hyp:hU) and [convex](hyp:hc), [`g` Lipschitz on `U`](hyp:hg), and [the
derivative of `g` at most `C` in norm wherever it exists in `U`](hyp:hd). Then [`g` changes by at
most `C ‖z - y‖`](goal) between [two points of `U`](hyp:hy,hz). -/
theorem LipschitzOnWith.abs_sub_le_of_norm_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U)
    {g : E → ℝ} {K : ℝ≥0} (hg : LipschitzOnWith K g U) {C : ℝ}
    (hd : ∀ w ∈ U, DifferentiableAt ℝ g w → ‖fderiv ℝ g w‖ ≤ C) {y z : E} (hy : y ∈ U)
    (hz : z ∈ U) : |g z - g y| ≤ C * ‖z - y‖ := by
  borelize E
  let μ : Measure E := addHaar
  set d := z - y with hdef
  -- the points of `U` where `g` is not differentiable
  have hN : μ {w | ¬ (w ∈ U → DifferentiableAt ℝ g w)} = 0 := by
    refine (hg.ae_differentiableWithinAt_of_mem (μ := μ)).mono fun w hw hwU => ?_
    exact (hw hwU).differentiableAt (hU.mem_nhds hwU)
  set T := toMeasurable μ {w | ¬ (w ∈ U → DifferentiableAt ℝ g w)} with hT
  have hT0 : μ T = 0 := by rw [hT, measure_toMeasurable, hN]
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hTd : ∀ w ∈ U, w ∉ T → DifferentiableAt ℝ g w := fun w hwU hw => by
    by_contra hcon
    exact hw (subset_toMeasurable _ _ fun h => hcon (h hwU))
  -- almost every shift of the segment avoids them almost everywhere
  have h1 : ∀ᵐ w ∂μ, ∀ᵐ s : ℝ, y + s • d + w ∉ T := by
    rw [ae_ae_comm (p := fun w (s : ℝ) => y + s • d + w ∉ T)
      ((by fun_prop : Measurable fun p : E × ℝ => y + p.2 • d + p.1) hTm).compl]
    refine .of_forall fun s => ?_
    have := (measurePreserving_add_left μ (y + s • d)).quasiMeasurePreserving.preimage_null hT0
    exact compl_mem_ae_iff.mpr this
  have h2 : ∃ᶠ w in 𝓝 (0 : E), ∀ᵐ s : ℝ, y + s • d + w ∉ T :=
    mem_closure_iff_frequently.mp (dense_of_ae h1 0)
  have hyc : Tendsto (fun w => y + w) (𝓝 (0 : E)) (𝓝 y) := by
    simpa using (continuous_const_add y).tendsto 0
  have hzc : Tendsto (fun w => z + w) (𝓝 (0 : E)) (𝓝 z) := by
    simpa using (continuous_const_add z).tendsto 0
  have h3 : ∀ᶠ w in 𝓝 (0 : E), y + w ∈ U ∧ z + w ∈ U :=
    (hyc.eventually (hU.mem_nhds hy)).and (hzc.eventually (hU.mem_nhds hz))
  have hcont : ∀ {a}, a ∈ U → ContinuousAt g a := fun ha =>
    hg.continuousOn.continuousAt (hU.mem_nhds ha)
  have hlim : Tendsto (fun w => |g (z + w) - g (y + w)|) (𝓝 (0 : E)) (𝓝 |g z - g y|) :=
    (((hcont hz).tendsto.comp hzc).sub ((hcont hy).tendsto.comp hyc)).abs
  refine le_of_tendsto_of_frequently hlim ((h2.and_eventually h3).mono ?_)
  rintro w ⟨h4, hyw, hzw⟩
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • d + w ∈ U := fun s hs => by
    have e : y + s • d + w = (y + w) + s • ((z + w) - (y + w)) := by rw [hdef]; module
    rw [e]
    exact hc.add_smul_sub_mem hyw hzw hs
  have hlin : LipschitzWith ‖d‖₊ fun s : ℝ => y + s • d + w :=
    LipschitzWith.of_dist_le_mul fun s r => by
      rw [dist_eq_norm, dist_eq_norm, coe_nnNorm, mul_comm ‖d‖, ← norm_smul]
      exact le_of_eq (congrArg _ (by module))
  have hLip : LipschitzOnWith (K * ‖d‖₊) (fun s : ℝ => g (y + s • d + w)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hg.comp hlin.lipschitzOnWith hseg
  have h5 := hLip.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have h6 : ‖∫ s in (0 : ℝ)..1, deriv (fun s : ℝ => g (y + s • d + w)) s‖ ≤
      C * ‖d‖ * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [h4] with s hs hsI
    rw [uIoc_of_le zero_le_one] at hsI
    have k1 := hseg s ⟨hsI.1.le, hsI.2⟩
    have k2 := hTd _ k1 hs
    have k3 : HasDerivAt (fun s : ℝ => y + s • d + w) d s := by
      simpa using (((hasDerivAt_id s).smul_const d).const_add y).add_const w
    have k4 : HasDerivAt (fun s : ℝ => g (y + s • d + w)) (fderiv ℝ g (y + s • d + w) d) s :=
      k2.hasFDerivAt.comp_hasDerivAt s k3
    rw [k4.deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hd _ k1 k2) (norm_nonneg d))
  rw [h5, sub_zero, abs_one, mul_one, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at h6
  rwa [show y + d + w = z + w by rw [hdef]; abel] at h6
