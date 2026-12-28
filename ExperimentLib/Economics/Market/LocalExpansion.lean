module

public import ExperimentLib.Economics.Market.SubgradientAverages
public import ExperimentLib.Economics.Market.DualCurvature
public import ExperimentLib.Statistics.Asymptotics.BoundedInProbability
public import PaperLib.Statistics.Estimation.QuantileRegression.ConvexArgminLimit
public import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Local quadratic expansion of a sampled market

The mean highest bid `f̄(β) = ∫ max_i βᵢ vᵢ dμ` of a sampled market is piecewise linear, so it has
no useful second derivative. At a scale `e t → 0` with `t (e t)²` bounded below it still looks like
the quadratic form of the Hessian of the population `f̄`: the rescaled remainder of its linear
approximation converges in probability to `½ hᵀ ∇²f̄ h`, also at random directions `h t` that are
bounded in probability. The pointwise statement is Chebyshev's inequality, because the remainder of
an item is zero unless its bid gap is of order `e t`; the convexity lemma of PaperLib makes it
uniform on balls. The scale `1/√t` gives the central limit theorem for the multipliers, and larger
scales give the consistency of numerical second differences.

## Main definitions

* `bidRemainder`: the remainder of the linear approximation of the highest bid on an item.
* `localBid`: the mean remainder, rescaled by `e⁻²`.

## Main results

* `bidRemainder_sq_le`: the remainder vanishes away from ties.
* `tendsto_localBid`: the population version, by Taylor's theorem.
* `tendstoInMeasure_localBid`: the sampled market at a fixed direction.
* `tendstoInMeasure_localBid_eval`: the sampled market at random bounded directions.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), E-Companion E.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι]

/-- The [error of the linear approximation at `β` of the highest bid at multipliers `β + d`](goal),
on an item with values `w`. -/
noncomputable def bidRemainder (β d w : ι → ℝ) : ℝ :=
  topBid (β + d) w - topBid β w - ∑ i, topBidGrad β w i * d i

theorem bidRemainder_eq_zero {β d w : ι → ℝ} {V : ℝ} (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h : 2 * V * ‖d‖ < bidGap β w) : bidRemainder β d w = 0 := by
  classical
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have hV0 : 0 ≤ V := (hw j).trans (hV j)
  have h0 : 0 < bidGap β w := (by positivity : 0 ≤ 2 * V * ‖d‖).trans_lt h
  have h1 : topBid (β + d) w = (β + d) j * w j := topBid_eq_of_forall_lt fun k hk =>
    bid_lt_of_dist_lt hw hV hj (by simpa using h) hk
  have h2 : topBidGrad β w = Pi.single j (w j) := topBidGrad_eq_single fun k hk => by
    linarith [bid_add_bidGap_le hj hk]
  rw [bidRemainder, h1, ← hj, h2]
  simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Pi.add_apply]
  ring

theorem abs_bidRemainder_le {β d w : ι → ℝ} {V : ℝ} (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V) :
    |bidRemainder β d w| ≤ 2 * V * ‖d‖ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hV0 : 0 ≤ V := (hw j).trans (hV j)
  have h1 := abs_topBid_sub_le hw hV β (β + d)
  rw [add_sub_cancel_left] at h1
  have h2 : |∑ i, topBidGrad β w i * d i| ≤ V * ‖d‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |topBidGrad β w i * d i| ≤ ∑ i, topBidGrad β w i * ‖d‖ := sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (topBidGrad_nonneg hw i)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d i) (topBidGrad_nonneg hw i)
      _ ≤ V * ‖d‖ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_topBidGrad_le hV0 hV) (norm_nonneg _)
  rw [bidRemainder]
  linarith [abs_sub (topBid (β + d) w - topBid β w) (∑ i, topBidGrad β w i * d i)]

theorem bidRemainder_zero_right (β d : ι → ℝ) : bidRemainder β d 0 = 0 := by
  simp [bidRemainder, topBid, topBidGrad]

variable [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω}
  {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {θ : ℕ → Ω → Θ}

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] in
theorem nearTies_mono [Fintype ι] [Nonempty ι] {r s : ℝ} (h : r ≤ s) :
    nearTies v β r ⊆ nearTies v β s :=
  fun _ hξ => ⟨hξ.1, hξ.2.trans h⟩

/-- **The remainder vanishes away from ties**: [its square is at most `(2 V ‖d‖)²` on items whose
bid gap is at most `2 V ‖d‖`, and zero on the others](goal). -/
theorem bidRemainder_sq_le (hv : IsBoundedValuation v V) (d : ι → ℝ) (ξ : Θ) :
    bidRemainder β d (v · ξ) ^ 2 ≤
      (2 * V * ‖d‖) ^ 2 * (nearTies v β (2 * V * ‖d‖)).indicator 1 ξ := by
  by_cases h : ξ ∈ nearTies v β (2 * V * ‖d‖)
  · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
    exact sq_le_sq' (abs_le.mp (abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))).1
      (abs_le.mp (abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))).2
  · rw [Set.indicator_of_notMem h, mul_zero]
    have : bidRemainder β d (v · ξ) = 0 := by
      by_cases h0 : (v · ξ) = 0
      · rw [h0, bidRemainder_zero_right]
      · exact bidRemainder_eq_zero (hv.nonneg · ξ) (hv.le · ξ) (not_le.mp fun hc => h ⟨h0, hc⟩)
    rw [this]; norm_num

theorem measurable_bidRemainder (hv : IsBoundedValuation v V) (β d : ι → ℝ) :
    Measurable fun ξ => bidRemainder β d (v · ξ) :=
  ((measurable_topBid hv _).sub (measurable_topBid hv _)).sub
    (Finset.measurable_fun_sum _ fun i _ => (measurable_topBidGrad hv β i).mul_const _)

/-- The mean [remainder of the linear approximation of the highest bid at `β + e h`, divided by
`e²`](goal). -/
noncomputable def localBid (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) (e : ℝ) (h : ι → ℝ) : ℝ :=
  (e ^ 2)⁻¹ * (meanTopBid μ v (β + e • h) - meanTopBid μ v β -
    ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * (e * h i))

theorem localBid_eq_integral [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (e : ℝ)
    (h : ι → ℝ) :
    localBid μ v β e h = (e ^ 2)⁻¹ * ∫ ξ, bidRemainder β (e • h) (v · ξ) ∂μ := by
  have h1 : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i * (e • h) i) μ := fun i =>
    (integrable_topBidGrad hv β i).mul_const _
  simp only [bidRemainder]
  have h2 : Integrable (fun ξ => topBid (β + e • h) (v · ξ) - topBid β (v · ξ)) μ :=
    (integrable_topBid hv _).sub (integrable_topBid hv _)
  rw [integral_sub h2 (integrable_finsetSum _ fun i _ => h1 i),
    integral_sub (integrable_topBid hv _) (integrable_topBid hv _),
    integral_finsetSum _ fun i _ => h1 i]
  simp only [integral_mul_const, Pi.smul_apply, smul_eq_mul]
  rfl

/-- [The rescaled remainder is convex in the direction](goal). -/
theorem convexOn_localBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (e : ℝ) :
    ConvexOn ℝ Set.univ (localBid μ v β e) := by
  refine ⟨convex_univ, fun y _ z _ s r hs hr hsr => ?_⟩
  have h1 : meanTopBid μ v (β + e • (s • y + r • z)) ≤
      s * meanTopBid μ v (β + e • y) + r * meanTopBid μ v (β + e • z) := by
    have e1 : β + e • (s • y + r • z) = s • (β + e • y) + r • (β + e • z) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-β i) * hsr
    rw [e1]
    unfold meanTopBid
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_topBid hv _).const_mul _) ((integrable_topBid hv _).const_mul _)]
    exact integral_mono (integrable_topBid hv _)
      (((integrable_topBid hv _).const_mul _).add ((integrable_topBid hv _).const_mul _))
      fun ξ => topBid_convexComb_le hs hr _ _
  have h2 : ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * (e * (s • y + r • z) i) =
      s * ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * (e * y i) +
        r * ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * (e * z i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [localBid, h2, smul_eq_mul]
  have h3 : 0 ≤ (e ^ 2)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  linear_combination h4 + (e ^ 2)⁻¹ * meanTopBid μ v β * hsr

/-- **Taylor's theorem for the population.** If [the mean highest bid is `C²` at `β`](hyp:hc) and
[`e → 0` through positive values](hyp:he,he0), then [the rescaled remainder converges to half the
Hessian form](goal). -/
theorem tendsto_localBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (h : ι → ℝ) :
    Tendsto (fun t => localBid μ v β (e t) h) atTop
      (𝓝 (2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h)) := by
  have hg : fderiv ℝ (meanTopBid μ v) β = dotCLM fun i => ∫ ξ, topBidGrad β (v · ξ) i ∂μ :=
    (hasFDerivAt_meanTopBid hv (h0.mono fun ξ hξ => by
      by_cases hz : (v · ξ) = 0
      · exact .inr hz
      · exact .inl (hξ hz))).fderiv
  have h1 := hc.isLittleO_sub_taylor_two
  have h2 : Tendsto (fun t => β + e t • h) atTop (𝓝 β) := by
    simpa using tendsto_const_nhds.add (he.smul_const h)
  have h3 := h1.comp_tendsto h2
  have h4 : (fun t => ‖(β + e t • h) - β‖ ^ 2) =O[atTop] fun t => e t ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖h‖ ^ 2) (.of_forall fun t => ?_)
    rw [add_sub_cancel_left, norm_smul, mul_pow, norm_mul, norm_pow, norm_pow, norm_pow,
      norm_norm, norm_norm, mul_comm]
  have h5 := (h3.trans_isBigO h4).tendsto_div_nhds_zero
  have h6 := h5.add_const (2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h)
  rw [zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [he0] with t ht
  simp only [Function.comp_apply, add_sub_cancel_left, map_smul, _root_.smul_apply,
    Pi.smul_apply, smul_eq_mul, hg, dotCLM_apply, localBid]
  have e1 : ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * (e t * h i) =
      e t * ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * h i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1]
  have := ht.ne'
  field_simp
  ring

/-- **The sampled market at a fixed direction.** Let [items be independent draws](hyp:hθ), [the mean
highest bid be `C²` at `β`](hyp:hc) with [almost no tied item](hyp:h0), and let [`e → 0` through
positive values](hyp:he,he0) with [`t e² ≥ c > 0`](hyp:hc0,hce). Then [the rescaled remainder of the
sampled market converges in probability to half the population's Hessian form](goal). -/
theorem tendstoInMeasure_localBid (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) {c : ℝ} (hc0 : 0 < c) (hce : ∀ᶠ t : ℕ in atTop, c ≤ t * e t ^ 2)
    (h : ι → ℝ) :
    TendstoInMeasure P (fun t ω => localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
      β (e t) h) atTop fun _ => 2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hε2 := half_pos hε
  -- the share of near ties at the scale `e t`
  set m : ℕ → ℝ := fun t => μ.real (nearTies v β (2 * V * ‖e t • h‖)) with hm
  have hm0 : Tendsto m atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r, hr, hr'⟩ := exists_measureReal_nearTies_lt hv h0 hη
    have h1 : Tendsto (fun t => 2 * V * ‖e t • h‖) atTop (𝓝 0) := by
      simpa using ((he.smul_const h).norm.const_mul (2 * V))
    filter_upwards [h1.eventually_lt_const hr] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (nearTies_mono ht.le) (measure_ne_top _ _)).trans_lt hr'
  have hb : Tendsto (fun t => ENNReal.ofReal ((2 * V * ‖h‖) ^ 2 / c * m t / (ε / 2) ^ 2)) atTop
      (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((hm0.const_mul ((2 * V * ‖h‖) ^ 2 / c)).div_const ((ε / 2) ^ 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => bot_le) ?_
  have hpop := (Metric.tendsto_nhds.mp (tendsto_localBid hv h0 hc he he0 h)) (ε / 2) hε2
  filter_upwards [hpop, he0, hce, eventually_ne_atTop 0] with t h1 h2 h3 h4
  have : NeZero t := ⟨h4⟩
  set R : Θ → ℝ := fun ξ => bidRemainder β (e t • h) (v · ξ) with hR
  have hRm : Measurable R := measurable_bidRemainder hv _ _
  have hR2 : MemLp R 2 μ := MemLp.of_bound hRm.aestronglyMeasurable (2 * V * ‖e t • h‖)
    (.of_forall fun ξ => abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))
  obtain ⟨k1, k2⟩ := (hθ.first t).integral_average_sub_sq_le hR2
  have k3 : ∫ ξ, R ξ ^ 2 ∂μ ≤ (2 * V * ‖e t • h‖) ^ 2 * m t := by
    change _ ≤ _ * μ.real _
    rw [← integral_indicator_one (measurableSet_nearTies hv β _), ← integral_const_mul]
    exact integral_mono hR2.integrable_sq (((integrable_const (1 : ℝ)).indicator
      (measurableSet_nearTies hv β _)).const_mul _) fun ξ => bidRemainder_sq_le hv _ ξ
  -- the sampled remainder is an average
  have k4 : ∀ ω, localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (e t) h =
      (e t ^ 2)⁻¹ * ((t : ℝ)⁻¹ * ∑ τ : Fin t, R (θ τ ω)) := fun ω => by
    have : IsFiniteMeasure (sampleSupply t) := inferInstance
    rw [localBid_eq_integral (hv.sample _), integral_sampleSupply]
    rfl
  have k5 : {ω | ε ≤ dist (localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (e t)
        h) (2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h)} ⊆
      {ω | (ε / 2 * e t ^ 2) ^ 2 ≤
        ((t : ℝ)⁻¹ * ∑ τ : Fin t, R (θ τ ω) - ∫ ξ, R ξ ∂μ) ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω ⊢
    have k6 : ε / 2 ≤ |(e t ^ 2)⁻¹ * ((t : ℝ)⁻¹ * ∑ τ : Fin t, R (θ τ ω) - ∫ ξ, R ξ ∂μ)| := by
      rw [mul_sub, ← k4, ← localBid_eq_integral hv, ← Real.dist_eq]
      linarith [dist_triangle (localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β
        (e t) h) (localBid μ v β (e t) h) (2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h)]
    rw [abs_mul, abs_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)] at k6
    rw [← sq_abs ((t : ℝ)⁻¹ * _ - _)]
    exact pow_le_pow_left₀ (by positivity) k6 2
  refine (measure_mono k5).trans ?_
  have k7 := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => sq_nonneg _) k1
    ((ε / 2 * e t ^ 2) ^ 2)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have k8 : 0 < (ε / 2 * e t ^ 2) ^ 2 := by positivity
  rw [mul_comm, ← le_div_iff₀ k8] at k7
  refine k7.trans ?_
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h4)
  have k9 : 0 ≤ m t := measureReal_nonneg
  calc _ ≤ ((2 * V * ‖e t • h‖) ^ 2 * m t / t) / (ε / 2 * e t ^ 2) ^ 2 := by
        gcongr; exact k2.trans (by gcongr)
    _ = (2 * V * ‖h‖) ^ 2 / (t * e t ^ 2) * m t / (ε / 2) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg h2.le]; field_simp
    _ ≤ _ := by gcongr

/-- **The sampled market at random directions.** In the setting of `tendstoInMeasure_localBid`, let
[the directions `y t` be bounded in probability](hyp:hy). Then [the rescaled remainder at `y t` is
half the population's Hessian form at `y t`, up to a term that converges to zero in
probability](goal). -/
theorem tendstoInMeasure_localBid_eval (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) {c : ℝ} (hc0 : 0 < c) (hce : ∀ᶠ t : ℕ in atTop, c ≤ t * e t ^ 2)
    {y : ℕ → Ω → ι → ℝ} (hy : BoundedInProbability P y) :
    TendstoInMeasure P (fun t ω => localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
      β (e t) (y t ω) - 2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β (y t ω) (y t ω)) atTop
      fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  let q := Fintype.equivFin ι
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) q).trans
      (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm
  let L₀ : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)) := L
  set A := fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β
  set F : ℕ → Ω → EuclideanSpace ℝ (Fin (Fintype.card ι)) → ℝ := fun t ω z =>
    localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (e t) (L.symm z) with hF
  set g : EuclideanSpace ℝ (Fin (Fintype.card ι)) → ℝ := fun z =>
    2⁻¹ * A (L.symm z) (L.symm z) with hg
  have hconv : ∀ t ω, ConvexOn ℝ Set.univ (F t ω) := fun t ω =>
    (convexOn_localBid (hv.sample _) (e t)).comp_linearMap L.symm.toLinearMap
  have hgc : Continuous g := by fun_prop
  have hpt : ∀ x, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun t => P.real {ω | ε < |F t ω x - g x|}) atTop (𝓝 0) := by
    intro x ε hε
    have h1 := (tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_localBid hθ hv h0 hc he he0 hc0 hce (L.symm x))) ε hε
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun t => ?_) h2
    exact measureReal_mono (fun ω (hω : ε < |F t ω x - g x|) => hω.le) (measure_ne_top _ _)
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ', hδδ⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' + ENNReal.ofReal δ' ≤ δ := by
    obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    refine ⟨r / 2, half_pos (ENNReal.ofReal_pos.mp hr'.1), ?_⟩
    rw [← ENNReal.ofReal_add (half_pos (ENNReal.ofReal_pos.mp hr'.1)).le
      (half_pos (ENNReal.ofReal_pos.mp hr'.1)).le, add_halves]
    exact hr'.2.le
  obtain ⟨M, hM, hMy⟩ := hy δ' hδ'
  have hu := PaperLib.Statistics.convex_tendstoInMeasure_uniform_on_closedBall (P := P) hconv hgc
    hpt
    (M := ‖L₀‖ * M) (by positivity) (half_pos hε)
  filter_upwards [hMy, hu.eventually_lt_const hδ'] with t h1 h2
  refine le_trans ?_ hδδ
  have h3 : P {ω | ∃ x, ‖x‖ ≤ ‖L₀‖ * M ∧ ε / 2 < |F t ω x - g x|} ≤
      ENNReal.ofReal δ' := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2.le
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h3))
  by_cases hb : M < ‖y t ω‖
  · exact .inl hb
  · refine .inr ⟨L (y t ω), (L₀.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (not_lt.mp hb) (norm_nonneg _)), ?_⟩
    rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
    simp only [hF, hg, L.symm_apply_apply]
    linarith

end ExperimentLib.Economics
