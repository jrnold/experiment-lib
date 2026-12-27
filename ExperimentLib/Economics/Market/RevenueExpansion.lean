module

public import ExperimentLib.Economics.Market.PacingExpansion

/-!
# First-order expansions of revenue, utilities, and leftover budgets

Given an expansion of the sampled multipliers, these are the expansions of the functionals of the
sampled market that depend on them. Revenue is the average price at the sampled multipliers. The
leftover budgets are minus the gradient of the dual objective, so they need an expansion of the
subgradient of the sampled objective, which follows from its quadratic expansion by convexity.

## Main results

* `isAsymptoticallyLinear_meanTopBid`: average prices at estimated multipliers.
* `tendstoInMeasure_subgradient`: subgradients of the sampled mean highest bid.
* `IsLimitFPPE.isAsymptoticallyLinear_revenue`, `IsLimitFPPE.isAsymptoticallyLinear_utility`,
  `IsLimitFPPE.isAsymptoticallyLinear_leftover`, `IsLimitFPPE.isAsymptoticallyLinear_nsw`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 10 and Corollary EC.1.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

theorem tendsto_inv_sqrt : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop

theorem eventually_inv_sqrt_pos : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))

theorem eventually_one_le_mul_inv_sqrt : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * (√(t : ℝ))⁻¹ ^ 2 := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [inv_pow, Real.sq_sqrt ht'.le, mul_inv_cancel₀ ht'.ne']

/-- [A continuous quadratic form of a sequence bounded in probability is bounded in
probability](goal). -/
theorem boundedInProbability_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) {y : ℕ → Ω → E} (hy : BoundedInProbability P y) :
    BoundedInProbability P fun t ω => A (y t ω) (y t ω) := by
  intro δ hδ
  obtain ⟨M, hM, h1⟩ := hy δ hδ
  refine ⟨(‖A‖ + 1) * M ^ 2, by positivity, h1.mono fun t ht => (measure_mono ?_).trans ht⟩
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  have h2 := A.le_opNorm₂ (y t ω) (y t ω)
  have h3 : ‖A‖ * ‖y t ω‖ * ‖y t ω‖ ≤ (‖A‖ + 1) * M ^ 2 := by
    rw [mul_assoc, ← pow_two]
    have := pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hcon) 2
    exact mul_le_mul (by linarith) this (sq_nonneg _) (by positivity)
  linarith

omit [MeasurableSpace Θ] in
/-- The [remainder of the linear approximation of a sampled mean](goal) in terms of `localBid`. -/
theorem meanTopBid_sample_eq {t : ℕ} (ht : 0 < t) (s : Fin t → Θ) (z : ι → ℝ) :
    meanTopBid (sampleSupply t) (sampleValue v s) (β + (√(t : ℝ))⁻¹ • z) =
      meanTopBid (sampleSupply t) (sampleValue v s) β +
        (√(t : ℝ))⁻¹ * ∑ i, avgGrad v β s i * z i +
        (√(t : ℝ))⁻¹ ^ 2 * localBid (sampleSupply t) (sampleValue v s) β (√(t : ℝ))⁻¹ z := by
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have h1 : ∑ i, (∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t)) *
      ((√(t : ℝ))⁻¹ * z i) = (√(t : ℝ))⁻¹ * ∑ i, avgGrad v β s i * z i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [integral_sampleSupply, avgGrad, sampleValue]
    ring
  rw [localBid, h1, mul_inv_cancel_left₀ (by positivity)]
  ring

/-- **Average prices at estimated multipliers.** Let [items be independent draws](hyp:hθ) and [the
mean highest bid be `C²` at `β > 0`](hyp:hβ,hc). If [`β^γ` is asymptotically linear with terms
`X`](hyp:h) and [root-`t` consistent](hyp:hβ'), then [the average price
`(1/t) ∑ max_i β^γ_i v_i(θ^τ)` is asymptotically linear with terms
`p(θ^τ) - E p + ∑_i E[μ_i] X_i`](goal). -/
theorem isAsymptoticallyLinear_meanTopBid (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {X : ℕ → Ω → ι → ℝ}
    (h : IsAsymptoticallyLinear P β' β X)
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) :
    IsAsymptoticallyLinear P (fun t ω => meanTopBid (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (β' t ω)) (meanTopBid μ v β) fun τ ω =>
        topBid β (v · (θ τ ω)) - meanTopBid μ v β +
          ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * X τ ω i := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  -- the second-order remainder
  have r1 := tendstoInMeasure_localBid_eval hθ hv (ae_untied_of_contDiffAt hv hβ hc) hc
    tendsto_inv_sqrt eventually_inv_sqrt_pos one_pos eventually_one_le_mul_inv_sqrt hβ'
  have r2 : BoundedInProbability P fun (t : ℕ) ω => localBid (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) β (√(t : ℝ))⁻¹ (√(t : ℝ) • (β' t ω - β)) := by
    have := (BoundedInProbability.of_tendstoInMeasure r1).add
      (boundedInProbability_quadratic ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β) hβ')
    refine this.of_norm_le (C := 1) fun t ω => ?_
    rw [one_mul]
    refine le_of_eq (congrArg _ ?_)
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  have r3 := r2.tendstoInMeasure_smul tendsto_inv_sqrt
  -- the average gradient converges
  have r4 : ∀ i, TendstoInMeasure P (fun (t : ℕ) ω => (√(t : ℝ) • (β' t ω - β)) i •
      (avgGrad v β (firstItems (θ · ω) t) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ)) atTop
      fun _ => 0 := fun i => by
    refine BoundedInProbability.smul_tendstoInMeasure_zero
      (hβ'.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) ?_
    have k1 := tendstoInMeasure_of_boundedInProbability
      (hθ.boundedInProbability_average (memLp_topBidGrad (β := β) hv i))
    simpa [avgGrad, firstItems] using tendstoInMeasure_sub k1
      (tendstoInMeasure_const (P := P) (tendsto_const_nhds
      (x := ∫ ξ, topBidGrad β (v · ξ) i ∂μ)))
  -- the expansion of the multipliers
  have r5 : ∀ i, TendstoInMeasure P (fun (t : ℕ) ω => (∫ ξ, topBidGrad β (v · ξ) i ∂μ) *
      (√(t : ℝ) • (β' t ω - β) - (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, X τ ω) i) atTop
      fun _ => 0 := fun i => by
    have := tendstoInMeasure_comp (tendstoInMeasure_pi_iff.mp h i)
      (g := fun z => (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * z) (by fun_prop)
    simpa using this
  have r6 := tendstoInMeasure_add r3 (tendstoInMeasure_add (tendstoInMeasure_sum r4)
    (tendstoInMeasure_sum r5))
  simp only [sum_const_zero, add_zero] at r6
  refine r6.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine .of_forall fun ω => ?_
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have hsq2 : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  beta_reduce
  set z := √(t : ℝ) • (β' t ω - β) with hz
  have hβe : β' t ω = β + (√(t : ℝ))⁻¹ • z := by
    rw [hz, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul, add_sub_cancel]
  have e1 := meanTopBid_sample_eq (v := v) (β := β) ht (firstItems (θ · ω) t) z
  rw [← hβe] at e1
  clear_value z
  have e2 : √(t : ℝ) * meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β =
      (√(t : ℝ))⁻¹ * ∑ τ ∈ range t, topBid β (v · (θ τ ω)) := by
    rw [meanTopBid_sample, ← Fin.sum_univ_eq_sum_range fun τ => topBid β (v · (θ τ ω)),
      ← mul_assoc]
    congr 1
    field_simp
    rw [pow_two, hsq2]
  simp only [smul_eq_mul, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    e1, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.sum_comm (s := range t)]
  simp only [mul_sub, mul_add, sum_sub_distrib, ← mul_sum, e2]
  have e3 : √(t : ℝ) * ((√(t : ℝ))⁻¹ * ∑ i, avgGrad v β (firstItems (θ · ω) t) i * z i) =
      ∑ i, z i * avgGrad v β (firstItems (θ · ω) t) i := by
    rw [mul_inv_cancel_left₀ hsq.ne']
    exact sum_congr rfl fun i _ => mul_comm _ _
  have e4 : ∑ i, z i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ =
      ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * z i := sum_congr rfl fun i _ => mul_comm _ _
  have e5 : ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * ((√(t : ℝ))⁻¹ * ∑ τ ∈ range t, X τ ω i) =
      (√(t : ℝ))⁻¹ * ∑ i, (∫ ξ, topBidGrad β (v · ξ) i ∂μ) * ∑ τ ∈ range t, X τ ω i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [e3, e4, e5]
  have e6 : (√(t : ℝ))⁻¹ * (t * meanTopBid μ v β) = √(t : ℝ) * meanTopBid μ v β := by
    nth_rw 2 [← hsq2]
    field_simp
  rw [e6]
  field_simp
  ring

/-- **Subgradients of the sampled mean highest bid.** Let [`m t` be a subgradient of the sampled
mean highest bid at `β^γ`](hyp:hm), up to events of vanishing probability, where [`β^γ` is root-`t`
consistent](hyp:hβ'). Then [`√t (m t - avg ∇(β)) = ∇²f̄(β) √t (β^γ - β) + o_P(1)`](goal). This is
the stochastic equicontinuity of the subgradients, by convexity. -/
theorem tendstoInMeasure_subgradient (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hβ' : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {m : ℕ → Ω → ι → ℝ}
    (hm : Tendsto (fun t => P {ω | ¬ IsMeanSubgradient (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (β' t ω) (m t ω)}) atTop (𝓝 0)) (d : ι → ℝ) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) *
        ∑ i, (m t ω i - avgGrad v β (firstItems (θ · ω) t) i) * d i -
      fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β (√(t : ℝ) • (β' t ω - β)) d) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  set A := fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β with hA
  have hsymm : ∀ y z, A y z = A z y := hc.isSymmSndFDerivAt (by simp)
  have hd : ∀ s : ℝ, BoundedInProbability P fun (t : ℕ) ω =>
      √(t : ℝ) • (β' t ω - β) + s • d := fun s =>
    hβ'.add (BoundedInProbability.of_tendstoInMeasure (tendstoInMeasure_const (P := P)
      (tendsto_const_nhds (x := s • d))))
  have r := fun s : ℝ => tendstoInMeasure_localBid_eval hθ hv (ae_untied_of_contDiffAt hv hβ hc) hc
    tendsto_inv_sqrt eventually_inv_sqrt_pos one_pos eventually_one_le_mul_inv_sqrt (hd s)
  have r0 := tendstoInMeasure_localBid_eval hθ hv (ae_untied_of_contDiffAt hv hβ hc) hc
    tendsto_inv_sqrt eventually_inv_sqrt_pos one_pos eventually_one_le_mul_inv_sqrt hβ'
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  -- the step size
  obtain ⟨s, hs0, hs⟩ : ∃ s > 0, s * |A d d| ≤ ε :=
    ⟨ε / (|A d d| + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le⟩
  have hη : 0 < s * ε / 4 := by positivity
  have hbad := (((tendstoInMeasure_iff_dist.mp (r s) _ hη).add
    (tendstoInMeasure_iff_dist.mp (r (-s)) _ hη)).add
    (tendstoInMeasure_iff_dist.mp r0 _ hη)).add hm
  simp only [add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le, Real.dist_eq,
    sub_zero] at hcon hω
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hcon
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  set z := √(t : ℝ) • (β' t ω - β) with hz
  have hβe : β' t ω = β + (√(t : ℝ))⁻¹ • z := by
    rw [hz, smul_smul, inv_mul_cancel₀ hsq.ne', one_smul, add_sub_cancel]
  set S := ∑ i, (m t ω i - avgGrad v β (firstItems (θ · ω) t) i) * d i with hS
  -- the subgradient inequality in rescaled coordinates
  have key : ∀ q : ℝ, q * (√(t : ℝ) * S) ≤
      localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (√(t : ℝ))⁻¹ (z + q • d) -
        localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (√(t : ℝ))⁻¹ z := by
    intro q
    have h1 := k4 (β + (√(t : ℝ))⁻¹ • (z + q • d))
    rw [meanTopBid_sample_eq ht] at h1
    nth_rw 1 [hβe] at h1
    rw [meanTopBid_sample_eq ht] at h1
    have h2 : ∑ i, m t ω i * ((β + (√(t : ℝ))⁻¹ • (z + q • d)) i - β' t ω i) =
        (√(t : ℝ))⁻¹ * q * ∑ i, m t ω i * d i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hβe]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h3 : ∑ i, avgGrad v β (firstItems (θ · ω) t) i * (z + q • d) i =
        ∑ i, avgGrad v β (firstItems (θ · ω) t) i * z i +
          q * ∑ i, avgGrad v β (firstItems (θ · ω) t) i * d i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h4 : S = ∑ i, m t ω i * d i - ∑ i, avgGrad v β (firstItems (θ · ω) t) i * d i := by
      rw [hS, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sub_mul _ _ _
    rw [h2, h3] at h1
    have h5 : (√(t : ℝ))⁻¹ * q * S ≤ (√(t : ℝ))⁻¹ ^ 2 *
        (localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (√(t : ℝ))⁻¹
          (z + q • d) -
        localBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β (√(t : ℝ))⁻¹ z) := by
      rw [h4]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg √(t : ℝ))
    have h7 : √(t : ℝ) ^ 2 * ((√(t : ℝ))⁻¹ * q * S) = q * (√(t : ℝ) * S) := by field_simp
    have h8 : ∀ L : ℝ, √(t : ℝ) ^ 2 * ((√(t : ℝ))⁻¹ ^ 2 * L) = L := fun L => by field_simp
    rwa [h7, h8] at h6
  have quad : ∀ q : ℝ, A (z + q • d) (z + q • d) = A z z + 2 * q * A z d + q ^ 2 * A d d := by
    intro q
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hsymm d z]
    ring
  have h1 := key s
  have h2 := key (-s)
  rw [quad] at k1 k2
  have a1 := abs_lt.mp k1
  have a2 := abs_lt.mp k2
  have a3 := abs_lt.mp k3
  have a4 : s ^ 2 * |A d d| ≤ s * ε := by
    rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left hs hs0.le
  have a5 := mul_le_mul_of_nonneg_left (le_abs_self (A d d)) (sq_nonneg s)
  have up : s * (√(t : ℝ) * S - A z d) < s * ε := by linarith [a1.2, a3.1]
  have lo : s * -(√(t : ℝ) * S - A z d) < s * ε := by
    rw [neg_sq] at a2
    linarith [a2.2, a3.1]
  have := lt_of_mul_lt_mul_left up hs0.le
  have := lt_of_mul_lt_mul_left lo hs0.le
  exact absurd hω (not_le.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))

/-! ### Functionals of a sampled pacing equilibrium -/

section Pacing

variable [DecidableEq ι]

/-- The influence function `D_REV` of revenue, [`p*(ξ) - REV* + E[μ*]' D_β(ξ)`](goal). -/
noncomputable def revenueInfluence (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (J : Set ι)
    (ξ : Θ) : ℝ :=
  topBid β (v · ξ) - meanTopBid μ v β +
    ∑ i, (∫ ξ', topBidGrad β (v · ξ') i ∂μ) * influence μ v b β J ξ i

/-- **Theorem 10 of Liao and Kroer, revenue.** Under the hypotheses of
`IsLimitFPPE.isAsymptoticallyLinear`, [`√t (REV^γ - REV*) = t^{-1/2} ∑ D_REV(θ^τ) + o_P(1)`](goal).
-/
theorem IsLimitFPPE.isAsymptoticallyLinear_revenue (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω => meanTopBid (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (β' t ω)) (meanTopBid μ v β) fun τ ω =>
        revenueInfluence μ v b β (pacedBuyers β) (θ τ ω) :=
  isAsymptoticallyLinear_meanTopBid hθ hv (h.beta_pos hb) hc
    (h.isAsymptoticallyLinear hθ hv hb hc hs h') (h.boundedInProbability hθ hv hb h')

omit [Nonempty ι] [DecidableEq ι] in
theorem hasFDerivAt_budget_div (b : ι → ℝ) (hβ : ∀ i, 0 < β i) :
    HasFDerivAt (fun β' : ι → ℝ => fun i => b i / β' i)
      (ContinuousLinearMap.pi fun i => (-(b i / β i ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) β :=
  hasFDerivAt_pi.mpr fun i => by
    have h1 := (hasDerivAt_inv (hβ i).ne').const_mul (b i)
    have h2 := h1.comp_hasFDerivAt β
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt)
    rw [show -(b i / β i ^ 2) = b i * -(β i ^ 2)⁻¹ by ring]
    exact h2

/-- **Corollary EC.1 of Liao and Kroer, utilities.** The quasi-linear utilities `u_i = b_i / β_i`
(value won plus leftover budget) [are asymptotically linear with terms `-b_i / β_i² D_β,i`](goal).
-/
theorem IsLimitFPPE.isAsymptoticallyLinear_utility (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω i => b i / β' t ω i) (fun i => b i / β i) fun τ ω i =>
      -(b i / β i ^ 2) * influence μ v b β (pacedBuyers β) (θ τ ω) i := by
  have h1 := (h.isAsymptoticallyLinear hθ hv hb hc hs h').comp_hasFDerivAt
    (h.boundedInProbability hθ hv hb h') (g := fun β' : ι → ℝ => fun i => b i / β' i)
    (hasFDerivAt_budget_div b (h.beta_pos hb))
  exact h1

/-- **Corollary EC.1 of Liao and Kroer, Nash social welfare.** [`∑ b_i log u_i` is asymptotically
linear with terms `-∑ b_i / β_i D_β,i`](goal). -/
theorem IsLimitFPPE.isAsymptoticallyLinear_nsw (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω => ∑ i, b i * Real.log (b i / β' t ω i))
      (∑ i, b i * Real.log (b i / β i)) fun τ ω =>
        -∑ i, b i / β i * influence μ v b β (pacedBuyers β) (θ τ ω) i := by
  have hβ := h.beta_pos hb
  have h1 : HasFDerivAt (fun β' : ι → ℝ => ∑ i, b i * Real.log (b i / β' i))
      (-dotCLM fun i => b i / β i) β := by
    refine ((hasFDerivAt_sum_mul_log b hβ).const_sub
      (∑ i, b i * Real.log (b i))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_forall_pos hβ] with y hy
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Real.log_div (hb i).ne' (hy i).ne']; ring
  have h2 := (h.isAsymptoticallyLinear hθ hv hb hc hs h').comp_hasFDerivAt
    (h.boundedInProbability hθ hv hb h') h1
  simpa using h2

/-- **Corollary EC.1 of Liao and Kroer, leftover budgets.** [The leftover budgets are
asymptotically linear with terms `-(μ* - E μ*) - 𝓗 D_β`, which is
`-(I - 𝓗 (𝓗_B)⁺)(μ* - E μ*)`](goal). -/
theorem IsLimitFPPE.isAsymptoticallyLinear_leftover (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω => meanLeftover (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) (x' t ω)) (meanLeftover μ v b β x)
      fun τ ω => -((1 - hessianMatrix μ v b β * projInv (pacedBuyers β) (hessianMatrix μ v b β)) *ᵥ
        fun i => topBidGrad β (v · (θ τ ω)) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) := by
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hbd := h.boundedInProbability hθ hv hb h'
  have hAL := h.isAsymptoticallyLinear hθ hv hb hc hs h'
  have hu := h.isAsymptoticallyLinear_utility hθ hv hb hc hs h'
  have hm : Tendsto (fun t => P {ω | ¬ IsMeanSubgradient (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (β' t ω) (meanUtility (sampleSupply t)
        (sampleValue v (firstItems (θ · ω) t)) (x' t ω))}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    refine (ae_iff.mp ?_).symm
    filter_upwards [h' t ht] with ω hω
    exact hω.isMeanSubgradient (hv.sample _) (hω.beta_pos hb)
  refine tendstoInMeasure_pi_iff.mpr fun i => ?_
  have r1 := tendstoInMeasure_subgradient hθ hv hβ hc hbd hm (Pi.single i 1)
  have r2 := tendstoInMeasure_pi_iff.mp hu i
  -- the Hessian applied to the error of the expansion of the multipliers
  have r3 := tendstoInMeasure_comp hAL (g := fun z =>
    fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β z (Pi.single i 1)) (by fun_prop)
  have r4 := tendstoInMeasure_sub r2 (tendstoInMeasure_add r1 r3)
  simp only [map_zero, _root_.zero_apply, Pi.zero_apply, add_zero, sub_zero] at r4
  have hsample : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, IsLimitFPPE (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) (x' t ω) := by
    filter_upwards [eventually_ne_atTop 0] with t ht
    exact h' t ht
  refine r4.congr' ?_ .rfl
  filter_upwards [hsample, eventually_gt_atTop 0] with t hsam ht
  filter_upwards [hsam] with ω hω
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have e1 := hω.utility_eq_div hb i
  have e2 := h.utility_eq_div hb i
  have e3 := congrFun (scaledGrad_eq_sum (μ := μ) (v := v) (β := β) ht (θ · ω)) i
  have e4 := (h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc i
  set K := projInv (pacedBuyers β) (hessianMatrix μ v b β) with hK
  set G : ℕ → ι → ℝ := fun τ i => topBidGrad β (v · (θ τ ω)) i -
    ∫ ξ, topBidGrad β (v · ξ) i ∂μ with hG
  set W : ι → ℝ := (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, G τ with hW
  have hlin : ∀ M : Matrix ι ι ℝ, (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, -(M *ᵥ G τ) = -(M *ᵥ W) :=
    fun M => by
      rw [hW, mulVec_smul, sum_neg_distrib, smul_neg]
      exact congrArg (fun z => -((√(t : ℝ))⁻¹ • z)) (map_sum M.mulVecLin G (range t)).symm
  have hD : (√(t : ℝ))⁻¹ • ∑ τ ∈ range t, influence μ v b β (pacedBuyers β) (θ τ ω) =
      -(K *ᵥ W) := hlin K
  have hH : dualHessian μ v b β (-(K *ᵥ W)) (Pi.single i 1) =
      -((hessianMatrix μ v b β * K) *ᵥ W) i := by
    rw [dualHessian_symm hβ hc, dualHessian_eq_dotProduct, single_one_dotProduct, mulVec_neg,
      mulVec_mulVec, Pi.neg_apply]
  have hT : ((√(t : ℝ))⁻¹ • ∑ τ ∈ range t, -((1 - hessianMatrix μ v b β * K) *ᵥ fun i =>
      topBidGrad β (v · (θ τ ω)) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ)) i =
      -(W i - ((hessianMatrix μ v b β * K) *ᵥ W) i) := by
    change ((√(t : ℝ))⁻¹ • ∑ τ ∈ range t, -((1 - hessianMatrix μ v b β * K) *ᵥ G τ)) i = _
    rw [hlin, sub_mulVec, one_mulVec]; rfl
  rw [dualHessian_apply hβ hc] at hH
  have hsum : ∑ k, b k / β k ^ 2 * (-(K *ᵥ W)) k * (Pi.single i (1 : ℝ) : ι → ℝ) k =
      b i / β i ^ 2 * (-(K *ᵥ W)) i := by simp [Pi.single_apply]
  rw [hsum] at hH
  have hDi := congrFun hD i
  have hX : ((√(t : ℝ))⁻¹ • ∑ τ ∈ range t, fun k => -(b k / β k ^ 2) *
      influence μ v b β (pacedBuyers β) (θ τ ω) k) i = -(b i / β i ^ 2) * (-(K *ᵥ W)) i := by
    rw [← hDi]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sum]
    ring
  have hS : ∑ k, (meanUtility (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (x' t ω) k -
      avgGrad v β (firstItems (θ · ω) t) k) * (Pi.single i (1 : ℝ) : ι → ℝ) k =
      meanUtility (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i -
        avgGrad v β (firstItems (θ · ω) t) i := by simp [Pi.single_apply]
  simp only [scaledGrad, Pi.smul_apply, smul_eq_mul] at e3
  rw [e4] at e3
  have e5 : √(t : ℝ) * (avgGrad v β (firstItems (θ · ω) t) i - meanUtility μ v x i) = W i := by
    rw [e3]
  simp only [Pi.sub_apply, hT, hX, hS, hD, map_sub, _root_.sub_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← e1, ← e2]
  linear_combination hH + e5

end Pacing

end ExperimentLib.Economics
