/-
The right-Haar argument behind Theorem 4.1 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5),
for one tested coefficient, on the orthogonal complement of the nuisance columns.

`U` is a finite-dimensional inner product space of dimension `ν + 1` (the residual space
`C(X)^⊥`), `r ∈ U` is the residual column `Z̃`, and `u ∈ U` is the residual of the outcomes. The
nuisance scale acts by `u ↦ c u`, `c > 0`.

* `dirStat φ ν r u`: eq. (9) (`d = 1`) as a function of the residual `u`.
* `scale_average`: for scale-invariant `h ≥ 0` and any density `q ≥ 0`,
  `κ ∫ h q = ∫ h w (∫_{t>0} t^{-N/2} q(u/√t) dt/t) du` with a fixed weight `w`. This is the step
  that turns a density into its right-Haar average.
* `lintegral_mul_dirStat`: for every scale-invariant `h ≥ 0`,
  `E_{u ~ N(0, I)}[h(u) T(u)] = E_{δ ~ N(0, 1/φ)} E_{u ~ N(0, I)}[h(δ r + u)]` with `T = dirStat`.
  So the Bayes factor is the likelihood ratio on every scale-invariant event: Wijsman's
  representation (Lemma 3.3) for this model, proved directly.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.ConfSeq
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

/-! ### The integrals over `σ²` as lower integrals -/

/-- The `σ²`-integral as a lower integral. -/
lemma lintegral_sigmaInt {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (-a) * Real.exp (-B / (2 * t)) * t⁻¹) =
      ENNReal.ofReal (sigmaInt a B) := by
  have hpos : 0 < sigmaInt a B := by
    rw [sigmaInt_scale a hB]
    exact mul_pos (Real.rpow_pos_of_pos hB _) (sigmaInt_one_pos ha)
  refine (ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hpos.ne') ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 < t := ht
  positivity

/-- The `δ`-integral against the prior `N(0, 1/φ)` of `δ/σ`, as a lower integral, at `σ² = t`. -/
lemma lintegral_delta {φ m t : ℝ} (hφ : 0 < φ) (hm : 0 < m) (ht : 0 < t) (δh rss : ℝ) :
    ∫⁻ δ, ENNReal.ofReal (Real.exp (-(m * (δh - √t * δ) ^ 2 + rss) / (2 * t)))
        ∂gaussianReal 0 (Real.toNNReal (1 / φ)) =
      ENNReal.ofReal (√(φ / (φ + m)) *
        Real.exp (-(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t))) := by
  have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  have hv : (Real.toNNReal (t / φ)) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    positivity
  have hmap : (gaussianReal 0 (Real.toNNReal (1 / φ))).map (√t * ·) =
      gaussianReal 0 (Real.toNNReal (t / φ)) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.sq_sqrt ht.le, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  have hg : Measurable fun d : ℝ =>
      ENNReal.ofReal (Real.exp (-(m * (δh - d) ^ 2 + rss) / (2 * t))) := by fun_prop
  calc _ = ∫⁻ d, ENNReal.ofReal (Real.exp (-(m * (δh - d) ^ 2 + rss) / (2 * t)))
        ∂((gaussianReal 0 (Real.toNNReal (1 / φ))).map (√t * ·)) :=
        (lintegral_map hg (by fun_prop)).symm
    _ = ∫⁻ d, ENNReal.ofReal
          (Real.exp (-(m * (δh - d) ^ 2 + rss) / (2 * t)) * priorDens φ t d) := by
        rw [hmap, gaussianReal_of_var_ne_zero _ hv,
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
        refine lintegral_congr fun d => ?_
        rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
          mul_comm]
        congr 2
        simp only [gaussianPDFReal_def, sub_zero]
        rw [priorDens, Real.coe_toNNReal _ (by positivity), ← Real.sqrt_inv]
        congr 2
        · field_simp
        · field_simp
    _ = _ := by
        have hpos : 0 < √(φ / (φ + m)) *
            Real.exp (-(rss + (m - m * m / (φ + m)) * δh ^ 2) / (2 * t)) := by positivity
        rw [← integral_delta hφ hm ht] at hpos ⊢
        refine (ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero hpos.ne')
          (Filter.Eventually.of_forall fun d => ?_)).symm
        unfold priorDens
        positivity

/-! ### The scale average -/

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]

/-- The weight of `scale_average`; its integral over every scale orbit is the same constant. -/
noncomputable def scaleWeight (u : U) : ℝ≥0∞ :=
  ENNReal.ofReal (‖u‖⁻¹ ^ 2 * Real.exp (-‖u‖⁻¹ ^ 2 / 2))

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] in
@[fun_prop]
lemma measurable_scaleWeight : Measurable (scaleWeight : U → ℝ≥0∞) := by
  unfold scaleWeight
  fun_prop

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/-- The weight integrates to the same constant along every scale orbit. -/
lemma lintegral_scaleWeight {u : U} (hu : u ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t⁻¹ * scaleWeight (√t • u) =
      ENNReal.ofReal (sigmaInt 1 1) := by
  have hn : 0 < ‖u‖⁻¹ ^ 2 := by
    have := norm_pos_iff.2 hu
    positivity
  have hC : sigmaInt 1 1 = ‖u‖⁻¹ ^ 2 * sigmaInt 1 (‖u‖⁻¹ ^ 2) := by
    rw [sigmaInt_scale 1 hn, Real.rpow_neg_one]
    field_simp
  rw [hC, ENNReal.ofReal_mul hn.le, ← lintegral_sigmaInt one_pos hn,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  have hs : ‖√t • u‖⁻¹ ^ 2 = t⁻¹ * ‖u‖⁻¹ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_inv, mul_pow, inv_pow,
      Real.sq_sqrt ht.le]
  simp only [scaleWeight, hs]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg_one]
  congr 1
  rw [show -(t⁻¹ * ‖u‖⁻¹ ^ 2) / 2 = -‖u‖⁻¹ ^ 2 / (2 * t) by field_simp]
  ring

/-- The change of variables `v = √t u` for the lower integral. -/
lemma lintegral_comp_sqrt_smul {t : ℝ} (ht : 0 < t) (F : U → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ u, F (√t • u) = ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2)) * ∫⁻ v, F v := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  rw [← lintegral_map hF (measurable_const_smul (√t)), Measure.map_addHaar_smul _ hst.ne',
    lintegral_smul_measure, smul_eq_mul]
  congr 2
  rw [abs_of_pos (by positivity), ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le,
    ← Real.rpow_neg ht.le]
  congr 1
  ring

/-- **The right-Haar average of a density.** For `h ≥ 0` invariant under `u ↦ c u` (`c > 0`), the
integral of `h q` depends on `q` only through its average over the scale orbits. -/
theorem scale_average [Nontrivial U] {h q : U → ℝ≥0∞} (hh : Measurable h) (hq : Measurable q)
    (hinv : ∀ c : ℝ, 0 < c → ∀ u, h (c • u) = h u) :
    ENNReal.ofReal (sigmaInt 1 1) * ∫⁻ u, h u * q u =
      ∫⁻ v, h v * scaleWeight v * ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) * q ((√t)⁻¹ • v) := by
  have hm1 : Measurable (Function.uncurry fun (u : U) (t : ℝ) =>
      h u * q u * (ENNReal.ofReal t⁻¹ * scaleWeight (√t • u))) := by
    unfold Function.uncurry
    fun_prop
  have hm2 : Measurable (Function.uncurry fun (v : U) (t : ℝ) =>
      h v * scaleWeight v *
        (ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) * q ((√t)⁻¹ • v))) := by
    unfold Function.uncurry
    fun_prop
  calc _ = ∫⁻ u : U, ∫⁻ t in Ioi (0 : ℝ),
        h u * q u * (ENNReal.ofReal t⁻¹ * scaleWeight (√t • u)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        have h0 : ∀ᵐ u : U ∂volume, u ≠ 0 := by
          rw [ae_iff]
          simp
        refine lintegral_congr_ae ?_
        filter_upwards [h0] with u hu
        rw [lintegral_const_mul _ (by fun_prop), lintegral_scaleWeight hu, mul_comm]
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u : U,
        h u * q u * (ENNReal.ofReal t⁻¹ * scaleWeight (√t • u)) :=
        lintegral_lintegral_swap hm1.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v : U, h v * scaleWeight v *
        (ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) * q ((√t)⁻¹ • v)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        have hst : 0 < √t := Real.sqrt_pos.2 ht
        have hc := lintegral_comp_sqrt_smul ht (fun v : U =>
          h v * q ((√t)⁻¹ • v) * (ENNReal.ofReal t⁻¹ * scaleWeight v)) (by fun_prop)
        simp only [hinv _ hst, inv_smul_smul₀ hst.ne'] at hc
        rw [hc, ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun v => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ∫⁻ v : U, ∫⁻ t in Ioi (0 : ℝ), h v * scaleWeight v *
        (ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) * q ((√t)⁻¹ • v)) :=
        (lintegral_lintegral_swap hm2.aemeasurable).symm
    _ = _ := lintegral_congr fun v => lintegral_const_mul _ (by fun_prop)

/-! ### The Bayes factor is the likelihood ratio on invariant events -/

/-- Eq. (9) (`d = 1`) as a function of the residual `u` of the outcomes: `m = ‖r‖²`,
`δ̂ = ⟪r, u⟫/m`, `s² = ‖u - δ̂ r‖²/ν`. -/
noncomputable def dirStat (φ ν : ℝ) (r u : U) : ℝ :=
  bayesFactor φ (‖r‖ ^ 2) ν
    (⟪r, u⟫_ℝ / ‖r‖ ^ 2 / √(‖u - (⟪r, u⟫_ℝ / ‖r‖ ^ 2) • r‖ ^ 2 / ν))

@[fun_prop]
lemma measurable_dirStat (φ ν : ℝ) (r : U) : Measurable (dirStat φ ν r) := by
  unfold dirStat bayesFactor
  fun_prop

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/-- The statistic does not change when the residual is rescaled. -/
lemma dirStat_smul (φ ν : ℝ) (r : U) {c : ℝ} (hc : 0 < c) (u : U) :
    dirStat φ ν r (c • u) = dirStat φ ν r u := by
  unfold dirStat
  congr 1
  have h1 : c • u - (⟪r, c • u⟫_ℝ / ‖r‖ ^ 2) • r = c • (u - (⟪r, u⟫_ℝ / ‖r‖ ^ 2) • r) := by
    rw [real_inner_smul_right, smul_sub, smul_smul]
    congr 2
    ring
  rw [h1, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_div_assoc (c ^ 2),
    Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le, real_inner_smul_right]
  field_simp

omit [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U] in
/-- The squared distance to `d r`, split at the least squares coefficient. -/
lemma norm_sub_smul_sq {r : U} (hr : r ≠ 0) (u : U) (d : ℝ) :
    ‖u - d • r‖ ^ 2 = ‖r‖ ^ 2 * (⟪r, u⟫_ℝ / ‖r‖ ^ 2 - d) ^ 2 +
      ‖u - (⟪r, u⟫_ℝ / ‖r‖ ^ 2) • r‖ ^ 2 := by
  have hn : ‖r‖ ^ 2 ≠ 0 := by
    have := norm_pos_iff.2 hr
    positivity
  simp only [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm r u]
  field_simp
  ring

/-- **The Bayes factor is the likelihood ratio on every scale-invariant function.** -/
theorem lintegral_mul_dirStat {φ ν : ℝ} (hφ : 0 < φ) (hν : 0 < ν)
    (hdim : (Module.finrank ℝ U : ℝ) = ν + 1) {r : U} (hr : r ≠ 0) {h : U → ℝ≥0∞}
    (hh : Measurable h) (hinv : ∀ c : ℝ, 0 < c → ∀ u, h (c • u) = h u) :
    ∫⁻ u, h u * ENNReal.ofReal (dirStat φ ν r u) ∂stdGaussian U =
      ∫⁻ δ, ∫⁻ u, h (δ • r + u) ∂stdGaussian U ∂gaussianReal 0 (Real.toNNReal (1 / φ)) := by
  have : Nontrivial U := ⟨r, 0, hr⟩
  have hm : 0 < ‖r‖ ^ 2 := by
    have := norm_pos_iff.2 hr
    positivity
  have ha : 0 < (ν + 1) / 2 := by positivity
  set W := gaussianReal 0 (Real.toNNReal (1 / φ)) with hW
  set C := ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ U : ℝ) / 2)) with hC
  set κ := ENNReal.ofReal (sigmaInt 1 1) with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact sigmaInt_one_pos one_pos
  have hκt : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : ℝ → U → ℝ≥0∞ := fun δ u => ENNReal.ofReal (Real.exp (-‖u - δ • r‖ ^ 2 / 2))
  have hqm : Measurable (Function.uncurry q) := by
    unfold Function.uncurry
    fun_prop
  have hqm' : ∀ δ, Measurable (q δ) := fun δ => by fun_prop
  -- expectations under the shifted Gaussian
  have hshift : ∀ (δ : ℝ) (f : U → ℝ≥0∞), Measurable f →
      ∫⁻ u, f (δ • r + u) ∂stdGaussian U = C * ∫⁻ u, f u * q δ u := by
    intro δ f hf
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm U,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_add_left_eq_self (μ := (volume : Measure U)) (fun u => f u * q δ u) (δ • r),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun u => ?_
    simp only [Pi.mul_apply, q, add_sub_cancel_left]
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  -- the scale average of each density
  let M : (U → ℝ≥0∞) → U → ℝ≥0∞ := fun p v => ∫⁻ t in Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) * p ((√t)⁻¹ • v)
  -- the density of the shifted Gaussian on the orbit of `v`
  have horb : ∀ (v : U) (δ t : ℝ), 0 < t → q δ ((√t)⁻¹ • v) = ENNReal.ofReal
      (Real.exp (-(‖r‖ ^ 2 * (⟪r, v⟫_ℝ / ‖r‖ ^ 2 - √t * δ) ^ 2 +
        ‖v - (⟪r, v⟫_ℝ / ‖r‖ ^ 2) • r‖ ^ 2) / (2 * t))) := by
    intro v δ t ht
    have hst : 0 < √t := Real.sqrt_pos.2 ht
    have e : (√t)⁻¹ • v - δ • r = (√t)⁻¹ • (v - (√t * δ) • r) := by
      rw [smul_sub, smul_smul, inv_mul_cancel_left₀ hst.ne']
    simp only [q]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt ht.le,
      norm_sub_smul_sq hr]
    congr 2
    field_simp
  -- the ratio of the averages is the Bayes factor
  have hratio : ∀ v : U, v - (⟪r, v⟫_ℝ / ‖r‖ ^ 2) • r ≠ 0 →
      ENNReal.ofReal (dirStat φ ν r v) * M (q 0) v = ∫⁻ δ, M (q δ) v ∂W := by
    intro v hv
    have hrss : 0 < ‖v - (⟪r, v⟫_ℝ / ‖r‖ ^ 2) • r‖ ^ 2 := by
      have := norm_pos_iff.2 hv
      positivity
    have hk := shrink_pos hφ hm
    set δh := ⟪r, v⟫_ℝ / ‖r‖ ^ 2 with hδh
    set rss := ‖v - δh • r‖ ^ 2 with hrssd
    have hexp : -(ν + 1) / 2 = -((ν + 1) / 2) := by ring
    have hB0 : 0 < ‖r‖ ^ 2 * δh ^ 2 + rss := by positivity
    have hB1 : 0 < rss + (‖r‖ ^ 2 - ‖r‖ ^ 2 * ‖r‖ ^ 2 / (φ + ‖r‖ ^ 2)) * δh ^ 2 := by positivity
    have hden : M (q 0) v = ENNReal.ofReal (bfDen (‖r‖ ^ 2) ν δh rss) := by
      rw [bfDen_eq_sigmaInt, ← lintegral_sigmaInt ha hB0]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : 0 < t := ht
      rw [horb v 0 t ht, ← ENNReal.ofReal_mul (by positivity), hdim, hexp, mul_zero, sub_zero]
      congr 1
      ring
    have hnum : ∫⁻ δ, M (q δ) v ∂W = ENNReal.ofReal (bfNum φ (‖r‖ ^ 2) ν δh rss) := by
      rw [bfNum_eq_sigmaInt hφ hm, ENNReal.ofReal_mul (by positivity), ← lintegral_sigmaInt ha hB1,
        ← lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        rw [lintegral_const_mul _ (by fun_prop)]
        simp only [horb v _ t ht]
        rw [lintegral_delta hφ hm ht, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hdim, hexp]
        congr 1
        ring
      · refine Measurable.aemeasurable ?_
        unfold Function.uncurry
        simp only [q]
        fun_prop
    have hJ := sigmaInt_one_pos ha
    have hdenpos : 0 < bfDen (‖r‖ ^ 2) ν δh rss := by
      rw [bfDen_eq_sigmaInt, sigmaInt_scale _ hB0]
      positivity
    rw [hden, hnum, dirStat, ← hδh, ← hrssd, ← bf_closedForm hφ hm hν hrss,
      ← ENNReal.ofReal_mul (by
        rw [bf_closedForm hφ hm hν hrss]
        exact (bayesFactor_pos hφ hm hν _).le), div_mul_cancel₀ _ hdenpos.ne']
  -- the residual vanishes only on the line spanned by `r`
  have hne0 : ∀ᵐ v : U ∂volume, v - (⟪r, v⟫_ℝ / ‖r‖ ^ 2) • r ≠ 0 := by
    have hlt : Submodule.span ℝ {r} ≠ ⊤ := by
      intro htop
      have h1 := finrank_span_singleton (K := ℝ) hr
      rw [htop, finrank_top] at h1
      rw [h1] at hdim
      norm_num at hdim
      linarith
    have h0 := Measure.addHaar_submodule (volume : Measure U) _ hlt
    refine measure_mono_null (fun v hv => ?_) h0
    simp only [ne_eq, mem_compl_iff, mem_ofPred_eq, not_not] at hv
    exact Submodule.mem_span_singleton.2 ⟨_, (sub_eq_zero.1 hv).symm⟩
  have hTm : Measurable fun u : U => ENNReal.ofReal (dirStat φ ν r u) := by fun_prop
  have hTinv : ∀ c : ℝ, 0 < c → ∀ u, h (c • u) * ENNReal.ofReal (dirStat φ ν r (c • u)) =
      h u * ENNReal.ofReal (dirStat φ ν r u) := fun c hc u => by
    rw [hinv c hc, dirStat_smul φ ν r hc]
  have hMm : Measurable (Function.uncurry fun (v : U) (δ : ℝ) => M (q δ) v) := by
    have : Measurable (Function.uncurry fun (p : U × ℝ) (t : ℝ) =>
        ENNReal.ofReal (t ^ (-(Module.finrank ℝ U : ℝ) / 2) * t⁻¹) *
          q p.2 ((√t)⁻¹ • p.1)) := by
      unfold Function.uncurry
      simp only [q]
      fun_prop
    exact this.lintegral_prod_right'
  have hL := scale_average (U := U) (hh.mul hTm) (hqm' 0) hTinv
  have hR := fun δ => scale_average (U := U) hh (hqm' δ) hinv
  have h0 := hshift 0 (fun u => h u * ENNReal.ofReal (dirStat φ ν r u)) (hh.mul hTm)
  simp only [zero_smul, zero_add] at h0
  rw [h0]
  simp_rw [hshift _ h hh]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine (ENNReal.mul_right_inj hκ0 hκt).1 ?_
  refine Eq.trans ?_ ((lintegral_congr hR).symm.trans (lintegral_const_mul' _ _ hκt))
  refine hL.trans ?_
  rw [← lintegral_lintegral_swap]
  · refine lintegral_congr_ae ?_
    filter_upwards [hne0] with v hv
    have := hratio v hv
    have hMv : Measurable fun δ => M (q δ) v := Measurable.of_uncurry_left hMm
    refine Eq.trans ?_ (lintegral_const_mul (h v * scaleWeight v) hMv).symm
    rw [← this, Pi.mul_apply]
    change h v * ENNReal.ofReal (dirStat φ ν r v) * scaleWeight v * M (q 0) v = _
    ring
  · exact (((hh.mul measurable_scaleWeight).comp measurable_fst).mul hMm).aemeasurable

end LindonHamTingley
end ExperimentLib
