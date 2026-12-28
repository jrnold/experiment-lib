module

public import ExperimentLib.Economics.Market.LocalExpansion
public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import ExperimentLib.Statistics.Asymptotics.TaylorExpansion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Quadratic expansion of the sampled dual objective and its minimizers

The dual objective of a sampled market is locally quadratic at the population multipliers, with the
Hessian `𝓗` of the population dual. Minimizers that are within `O_P(1/√t)` of `β`, and that agree
with `β` outside a set `J` of buyers, are therefore asymptotically linear: `√t (β^γ - β)` is minus
the inverse of `𝓗` on `J`, applied to the centered average gradient. The set `J` is everybody in a
Fisher market and the paced buyers in a pacing equilibrium.

## Main definitions

* `localDual`: the remainder of the linear approximation of the dual objective, rescaled by `e⁻²`.
* `dualHessian`: the Hessian `𝓗` of the dual objective.
* `avgGrad`, `scaledGrad`: the average gradient of the highest bid in a sample, and `√t` times its
  error.

## Main results

* `sum_sq_le_dualHessian`: `𝓗` is at least `Diag(bᵢ / βᵢ²)`.
* `tendstoInMeasure_localDual_eval`: the quadratic expansion at random directions.
* `tendstoInMeasure_of_minimizer`: the expansion of the minimizers.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorems 5 and 10.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {θ : ℕ → Ω → Θ}

/-- The [Hessian of the dual objective](goal), as a bilinear form. -/
noncomputable def dualHessian (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (dualObjective μ v b)) β

omit [MeasurableSpace Θ] in
/-- The [average gradient of the highest bid](goal) over a sample. -/
noncomputable def avgGrad (v : ι → Θ → ℝ) (β : ι → ℝ) {t : ℕ} (s : Fin t → Θ) (i : ι) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, topBidGrad β (v · (s τ)) i

/-- The [centered average gradient times `√t`](goal). -/
noncomputable def scaledGrad (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) {t : ℕ} (s : Fin t → Θ) :
    ι → ℝ :=
  √(t : ℝ) • fun i => avgGrad v β s i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ

/-- The [error of the linear approximation of the dual objective at `β + e h`, divided by
`e²`](goal). -/
noncomputable def localDual (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (e : ℝ) (h : ι → ℝ) :
    ℝ :=
  (e ^ 2)⁻¹ * (dualObjective μ v b (β + e • h) - dualObjective μ v b β -
    ∑ i, ((∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) * (e * h i))

omit [Nonempty ι] in
theorem contDiffAt_sum_mul_log (hβ : ∀ i, 0 < β i) :
    ContDiffAt ℝ 2 (fun β' : ι → ℝ => ∑ i, b i * Real.log (β' i)) β :=
  ContDiffAt.sum fun i _ => contDiffAt_const.mul
    ((by fun_prop : ContDiffAt ℝ 2 (fun f : ι → ℝ => f i) β).log (hβ i).ne')

theorem contDiffAt_dualObjective (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    ContDiffAt ℝ 2 (dualObjective μ v b) β := hc.sub (contDiffAt_sum_mul_log hβ)

/-- [The Hessian of the dual is that of the mean highest bid plus `Diag(bᵢ / βᵢ²)`](goal). -/
theorem dualHessian_apply (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (y z : ι → ℝ) : dualHessian μ v b β y z =
      fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β y z + ∑ i, b i / β i ^ 2 * y i * z i := by
  have hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β' :=
    (hc.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have h2 := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  rw [dualHessian, (hasFDerivAt_fderiv_dualObjective_of (b := b) hβ hd h2).fderiv]
  simp

theorem dualHessian_symm (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (y z : ι → ℝ) : dualHessian μ v b β y z = dualHessian μ v b β z y :=
  ContDiffAt.isSymmSndFDerivAt (contDiffAt_dualObjective hβ hc) (by simp) y z

theorem ae_untied_of_contDiffAt [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ) :=
  ((tfae_differentiableAt_meanTopBid hv hβ).out 1 2).mp (hc.differentiableAt (by norm_num))

/-- [The Hessian of the mean highest bid is positive semidefinite](goal). -/
theorem hessian_meanTopBid_nonneg [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (h : ι → ℝ) :
    0 ≤ fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h := by
  have h0 := ae_untied_of_contDiffAt hv hβ hc
  have he : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tendsto_localBid hv h0 hc he (.of_forall fun t => by positivity) h
  have h2 : ∀ t : ℕ, 0 ≤ localBid μ v β (1 / ((t : ℝ) + 1)) h := fun t => by
    rw [localBid_eq_integral hv]
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [h0] with ξ hξ
    by_cases hz : (v · ξ) = 0
    · simp only [hz, bidRemainder_zero_right, Pi.zero_apply, le_refl]
    · have := isTopBidSubgradient_topBidGrad hβ (hv.nonneg · ξ) (hξ hz)
        (β + (1 / ((t : ℝ) + 1)) • h)
      simp only [add_sub_cancel_left, Pi.add_apply] at this
      simp only [Pi.zero_apply, bidRemainder]
      linarith
  linarith [ge_of_tendsto' h1 h2]

/-- **Curvature.** [`∑ᵢ bᵢ / βᵢ² hᵢ² ≤ 𝓗 h h`](goal). -/
theorem sum_sq_le_dualHessian [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (h : ι → ℝ) :
    ∑ i, b i / β i ^ 2 * h i ^ 2 ≤ dualHessian μ v b β h h := by
  rw [dualHessian_apply hβ hc]
  have := hessian_meanTopBid_nonneg hv hβ hc h
  simp only [pow_two (h _), ← mul_assoc]
  linarith

/-- **The sampled dual objective is locally quadratic.** Let [items be independent
draws](hyp:hθ), [the mean highest bid be `C²` at `β > 0`](hyp:hβ,hc), [`e → 0` through positive
values](hyp:he,he0) with [`t e² ≥ c > 0`](hyp:hc0,hce), and [the directions `y t` be bounded in
probability](hyp:hy). Then [the rescaled remainder of the sampled dual objective at `y t` is
`½ 𝓗 y y`, up to a term that converges to zero in probability](goal). -/
theorem tendstoInMeasure_localDual_eval (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {c : ℝ} (hc0 : 0 < c)
    (hce : ∀ᶠ t : ℕ in atTop, c ≤ t * e t ^ 2) {y : ℕ → Ω → ι → ℝ}
    (hy : BoundedInProbability P y) :
    TendstoInMeasure P (fun t ω => localDual (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
      b β (e t) (y t ω) - 2⁻¹ * dualHessian μ v b β (y t ω) (y t ω)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have h1 := tendstoInMeasure_localBid_eval hθ hv (ae_untied_of_contDiffAt hv hβ hc) hc he he0 hc0
    hce hy
  have h2 := tendstoInMeasure_taylor_two (contDiffAt_sum_mul_log (b := b) hβ) he he0 hy
  have h3 := tendstoInMeasure_sub h1 h2
  rw [sub_zero] at h3
  have e2 : ∀ z, fderiv ℝ (fderiv ℝ fun β' : ι → ℝ => ∑ i, b i * Real.log (β' i)) β z z =
      -∑ i, b i / β i ^ 2 * z i * z i := fun z => by
    have k1 : HasFDerivAt (fderiv ℝ fun β' : ι → ℝ => ∑ i, b i * Real.log (β' i)) _ β :=
      (dotCLM.hasFDerivAt.comp β (hasFDerivAt_div b hβ)).congr_of_eventuallyEq <| by
        filter_upwards [eventually_forall_pos hβ] with β' hpos
        exact (hasFDerivAt_sum_mul_log b hpos).fderiv
    rw [k1.fderiv]
    simp
  refine h3.congr_left fun t => .of_forall fun ω => ?_
  simp only [e2, dualHessian_apply hβ hc, localDual, localBid, dualObjective,
    (hasFDerivAt_sum_mul_log b hβ).fderiv, dotCLM_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    sum_sub_distrib]
  ring

/-- **Sample averages are bounded in probability at the root-`t` scale.** -/
theorem IsIIDSample.boundedInProbability_average (hθ : IsIIDSample P μ θ) {g : Θ → ℝ}
    (hg : MemLp g 2 μ) :
    BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) * ((t : ℝ)⁻¹ * ∑ τ : Fin t, g (θ τ ω) -
      ∫ ξ, g ξ ∂μ) := by
  have := hθ.isProbabilityMeasure
  intro δ hδ
  set I := ∫ ξ, g ξ ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  refine ⟨√((I + 1) / δ), by positivity, ?_⟩
  filter_upwards [eventually_ne_atTop 0] with t ht
  have : NeZero t := ⟨ht⟩
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  obtain ⟨k1, k2⟩ := (hθ.first t).integral_average_sub_sq_le hg
  have k3 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) k1
    ((I + 1) / δ / t)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have k4 : 0 < (I + 1) / δ / t := by positivity
  rw [mul_comm, ← le_div_iff₀ k4] at k3
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans (k3.trans ?_)
  · rw [Set.mem_ofPred_eq] at hω
    rw [Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hω), Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt ht'.le] at hω
    rw [Set.mem_ofPred_eq, div_le_iff₀' ht']
    exact hω.le
  · rw [div_le_iff₀ k4]
    refine k2.trans ?_
    rw [← hI, show δ * ((I + 1) / δ / t) = (I + 1) / t by field_simp]
    gcongr
    linarith

omit [Nonempty ι] in
theorem memLp_topBidGrad [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (i : ι) :
    MemLp (fun ξ => topBidGrad β (v · ξ) i) 2 μ :=
  .of_bound (measurable_topBidGrad hv β i).aestronglyMeasurable V
    (.of_forall fun ξ => abs_topBidGrad_le hv β i ξ)

omit [Nonempty ι] in
/-- `√t` times [the centered average gradient is bounded in probability](goal). -/
theorem boundedInProbability_scaledGrad (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) :
    BoundedInProbability P fun (t : ℕ) ω => scaledGrad μ v β (firstItems (θ · ω) t) := by
  have := hθ.isProbabilityMeasure'
  have := BoundedInProbability.pi fun i =>
    hθ.boundedInProbability_average (memLp_topBidGrad (β := β) hv i)
  exact this

/-- **Two nearly minimal points of a quadratic are close.** Let [`H` be symmetric with
`c ‖z‖² ≤ H z z`](hyp:hs,hc,hcurv), and let [`d` minimize `½ H z z + w z` in the sense that
`w h = -H d h` and `w d = -H d d`](hyp:hh,hd). If [`L₁ + w h ≤ L₂ + w d`](hyp:hle), then
[`‖h - d‖² ≤ (2 / c) (|L₁ - ½ H h h| + |L₂ - ½ H d d|)`](goal). -/
theorem norm_sub_le_of_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ y z, H y z = H z y) {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ z, c * ‖z‖ ^ 2 ≤ H z z) {h d : E} {L₁ L₂ wh wd : ℝ} (hh : wh = -H d h)
    (hd : wd = -H d d) (hle : L₁ + wh ≤ L₂ + wd) :
    ‖h - d‖ ≤ √(2 / c * (|L₁ - 2⁻¹ * H h h| + |L₂ - 2⁻¹ * H d d|)) := by
  subst hh hd
  have g7 : H (h - d) (h - d) = H h h - 2 * H d h + H d d := by
    simp only [map_sub, _root_.sub_apply]
    rw [hs h d]
    ring
  have g9 := hcurv (h - d)
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  linarith [neg_abs_le (L₁ - 2⁻¹ * H h h), le_abs_self (L₂ - 2⁻¹ * H d d)]

/-- The sampled dual objective [in terms of its rescaled remainder](goal), at a displacement
supported on [the buyers `J` whose first-order condition holds](hyp:hJ). -/
theorem dualObjective_sample_eq {J : Set ι}
    (hJ : ∀ i ∈ J, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i) {t : ℕ} (ht : 0 < t)
    (s : Fin t → Θ) {z : ι → ℝ} (hz : ∀ i ∉ J, z i = 0) :
    dualObjective (sampleSupply t) (sampleValue v s) b (β + (√(t : ℝ))⁻¹ • z) =
      dualObjective (sampleSupply t) (sampleValue v s) b β + ((√(t : ℝ))⁻¹) ^ 2 *
        (localDual (sampleSupply t) (sampleValue v s) b β (√(t : ℝ))⁻¹ z +
          ∑ i, scaledGrad μ v β s i * z i) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have k1 : ∑ i, ((∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t)) - b i / β i) *
      ((√(t : ℝ))⁻¹ * z i) = ((√(t : ℝ))⁻¹) ^ 2 *
        ∑ i, scaledGrad μ v β s i * z i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ J
    · rw [integral_sampleSupply, ← hJ i hi]
      simp only [scaledGrad, Pi.smul_apply, smul_eq_mul, avgGrad, sampleValue]
      field_simp
    · rw [hz i hi]; ring
  rw [localDual, k1]
  field_simp
  ring

/-- With [positive budgets](hyp:hb), [the Hessian of the dual is bounded below by a positive
multiple of the squared norm](goal). -/
theorem exists_curvature [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    ∃ c > 0, ∀ z : ι → ℝ, c * ‖z‖ ^ 2 ≤ dualHessian μ v b β z z := by
  obtain ⟨j, -, hj⟩ := exists_min_image univ (fun i => b i / β i ^ 2) univ_nonempty
  have h0 : 0 < b j / β j ^ 2 := div_pos (hb j) (pow_pos (hβ j) 2)
  refine ⟨_, h0, fun z => le_trans ?_ (sum_sq_le_dualHessian hv hβ hc z)⟩
  refine (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq z) h0.le).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i (mem_univ i)) (sq_nonneg _)

/-- The expansion of a minimizer, for one sample. With [`K` the inverse of the Hessian on
`J`](hyp:hKJ,hK) and [curvature `c`](hyp:hc0,hcurv), let [`y` agree with `β` off `J`](hyp:h1) and
[have a dual objective no larger than at the point that the expansion suggests](hyp:h2). Then [the
distance between `√t (y - β)` and `-K (√t (avg ∇ - E ∇))` is controlled by the remainders of the
quadratic expansion at the two points](goal). -/
theorem norm_add_le_of_minimizer (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    {J : Set ι} (hJ : ∀ i ∈ J, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i)
    {K : (ι → ℝ) →L[ℝ] ι → ℝ} (hKJ : ∀ w, ∀ i ∉ J, K w i = 0)
    (hK : ∀ w h : ι → ℝ, (∀ i ∉ J, h i = 0) → dualHessian μ v b β (K w) h = ∑ i, w i * h i)
    {c : ℝ} (hc0 : 0 < c) (hcurv : ∀ z : ι → ℝ, c * ‖z‖ ^ 2 ≤ dualHessian μ v b β z z) {t : ℕ}
    (ht : 0 < t) (s : Fin t → Θ) {y : ι → ℝ} (h1 : ∀ i ∉ J, y i = β i)
    (h2 : dualObjective (sampleSupply t) (sampleValue v s) b y ≤
      dualObjective (sampleSupply t) (sampleValue v s) b
        (β + (√(t : ℝ))⁻¹ • -K (scaledGrad μ v β s))) :
    ‖√(t : ℝ) • (y - β) + K (scaledGrad μ v β s)‖ ≤
      √(2 / c * (|localDual (sampleSupply t) (sampleValue v s) b β (√(t : ℝ))⁻¹
            (√(t : ℝ) • (y - β)) -
          2⁻¹ * dualHessian μ v b β (√(t : ℝ) • (y - β)) (√(t : ℝ) • (y - β))| +
        |localDual (sampleSupply t) (sampleValue v s) b β (√(t : ℝ))⁻¹ (-K (scaledGrad μ v β s)) -
          2⁻¹ * dualHessian μ v b β (-K (scaledGrad μ v β s)) (-K (scaledGrad μ v β s))|)) := by
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hS : ∀ i ∉ J, (√(t : ℝ) • (y - β)) i = 0 := fun i hi => by simp [h1 i hi]
  have hD : ∀ i ∉ J, (-K (scaledGrad μ v β s)) i = 0 := fun i hi => by simp [hKJ _ i hi]
  have hβe : y = β + (√(t : ℝ))⁻¹ • √(t : ℝ) • (y - β) := by
    rw [smul_smul, inv_mul_cancel₀ hsq.ne', one_smul, add_sub_cancel]
  nth_rw 1 [hβe] at h2
  rw [dualObjective_sample_eq hJ ht _ hS, dualObjective_sample_eq hJ ht _ hD] at h2
  have g5 := le_of_mul_le_mul_left ((add_le_add_iff_left _).mp h2)
    (by positivity : 0 < ((√(t : ℝ))⁻¹) ^ 2)
  have g6 : ∀ z : ι → ℝ, (∀ i ∉ J, z i = 0) → ∑ i, scaledGrad μ v β s i * z i =
      -dualHessian μ v b β (-K (scaledGrad μ v β s)) z := fun z hz0 => by
    rw [← hK _ z hz0]; simp
  have := norm_sub_le_of_quadratic (dualHessian_symm hβ hc) hc0 hcurv (g6 _ hS) (g6 _ hD) g5
  rwa [sub_neg_eq_add] at this

/-- **Expansion of the minimizers.** Let [items be independent draws](hyp:hθ), [the mean highest
bid be `C²` at `β > 0`](hyp:hβ,hc) with [positive budgets](hyp:hb), and let [the first-order
condition `E ∇ᵢ = bᵢ / βᵢ` hold for the buyers in `J`](hyp:hJ). Let [`K` map into the vectors
supported on `J` and invert the Hessian there](hyp:hKJ,hK). Suppose that [`√t (β^γ - β)` is bounded
in probability](hyp:hβ') and that, [with probability tending to one, `β^γ` agrees with `β` off `J`
and minimizes the sampled dual among the nearby vectors that do](hyp:hU,hmin). Then
[`√t (β^γ - β) + K (√t (avg ∇ - E ∇)) → 0` in probability](goal). -/
theorem tendstoInMeasure_of_minimizer (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    {J : Set ι} (hJ : ∀ i ∈ J, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i)
    (K : (ι → ℝ) →L[ℝ] ι → ℝ) (hKJ : ∀ w, ∀ i ∉ J, K w i = 0)
    (hK : ∀ w h : ι → ℝ, (∀ i ∉ J, h i = 0) → dualHessian μ v b β (K w) h = ∑ i, w i * h i)
    {β' : ℕ → Ω → ι → ℝ} (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
    {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 β)
    (hmin : Tendsto (fun t => P {ω | ¬ ((∀ i ∉ J, β' t ω i = β i) ∧ ∀ y ∈ U, (∀ i ∉ J, y i = β i) →
      dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) ≤
        dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b y)}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) + K (scaledGrad μ v β
      (firstItems (θ · ω) t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have he1 : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have he0 : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))
  have hce : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * (√(t : ℝ))⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [inv_pow, Real.sq_sqrt ht'.le, mul_inv_cancel₀ ht'.ne']
  have hdb : BoundedInProbability P fun t ω => (-K) (scaledGrad μ v β (firstItems (θ · ω) t)) :=
    (boundedInProbability_scaledGrad (β := β) hθ hv).clm (-K)
  have r1 := tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc he1 he0 one_pos hce hβ'
  have r2 := tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc he1 he0 one_pos hce hdb
  obtain ⟨c, hc0, hcurv⟩ := exists_curvature hv hb hβ hc
  have hR0 := tendstoInMeasure_comp (g := fun x => √(2 / c * x)) (tendstoInMeasure_add
    (tendstoInMeasure_comp r1 continuous_abs.continuousAt)
    (tendstoInMeasure_comp r2 continuous_abs.continuousAt))
    (by fun_prop : Continuous fun x : ℝ => √(2 / c * x)).continuousAt
  simp only [abs_zero, add_zero, mul_zero, Real.sqrt_zero] at hR0
  -- the comparison point lies in `U`
  have hin : Tendsto (fun t : ℕ => P {ω | ¬ (β + (√(t : ℝ))⁻¹ •
      (-K) (scaledGrad μ v β (firstItems (θ · ω) t)) ∈ U)}) atTop (𝓝 0) := by
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
    have k1 := tendstoInMeasure_iff_dist.mp (hdb.tendstoInMeasure_smul he1) ρ hρ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k1 (fun _ => bot_le)
      fun t => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    refine hω (hρU ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
    exact not_le.mp hcon
  refine tendstoInMeasure_zero_of_norm_le hR0 ?_
  have hbad := hmin.add hin
  rw [add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨g1, g2⟩, g3⟩ := hcon
  refine hω ?_
  exact norm_add_le_of_minimizer hβ hc hJ hKJ hK hc0 hcurv ht _ g1
    (g2 _ g3 fun i hi => by simp [hKJ _ i hi])

end ExperimentLib.Economics
