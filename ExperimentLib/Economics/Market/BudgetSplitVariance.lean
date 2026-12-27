module

public import ExperimentLib.Economics.Market.BudgetSplitCLT
public import ExperimentLib.Economics.Market.PluginVariance

/-!
# Plug-in variances in the arms of a budget-split experiment

The plug-in variance of revenue, computed from the items, the multipliers, and the allocation of one
arm, is consistent for the asymptotic variance of revenue in that arm's market. The interval for the
revenue effect with these estimates is asymptotically exact.

The arm's allocation need not be a measurable function of its items: buyers tied on an item can
share it in several ways. The proof bounds the worst allocation. Consistency holds for every
selection of equilibria on the space of item sequences, so also for the least favorable one, and the
event that this one misses has a measurable cover there.

## Main results

* `IsBudgetSplitSample.tendsto_prob_arm`: events of vanishing outer probability for a sequence of
  items have vanishing probability at the random size of an arm.
* `exists_isBudgetSplitOutcome`: every experiment has an outcome.
* `IsBudgetSplitOutcome.tendstoInMeasure_armVarHat`: consistency in each arm.
* `IsBudgetSplitOutcome.tendsto_coverage_effect_plugin`: Equation (29), corrected.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.4.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {π : ℝ} {D : ℕ → Ω → Bool} {θ : Bool → ℕ → Ω → Θ}

/-- Let [the sets `A n` of item sequences have outer probability tending to zero](hyp:hA). Then
[the items of an arm lie in `A N`, for the random size `N` of the arm, with probability tending to
zero](goal). -/
theorem IsBudgetSplitSample.tendsto_prob_arm (h : IsBudgetSplitSample P μ π D θ) (w : Bool)
    {A : ℕ → Set (ℕ → Θ)}
    (hA : Tendsto (fun n => Measure.infinitePi (fun _ : ℕ => μ) (A n)) atTop (𝓝 0)) :
    Tendsto (fun t => P {ω | (θ w · ω) ∈ A (armCount D w t ω)}) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have := (h.items w).isProbabilityMeasure'
  set Q := Measure.infinitePi (fun _ : ℕ => μ)
  have hY : Measurable fun ω => (θ w · ω) := Measurable.of_eval (h.items w).measurable
  have hmap : P.map (fun ω => (θ w · ω)) = Q := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (h.items w).measurable).mp (h.items w).indep]
    congr
    funext τ
    exact (h.items w).law τ
  rw [ENNReal.tendsto_nhds_zero] at hA ⊢
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hA _ hδ2)
  have h1 := tendsto_prob_le_of_div (armShare_pos h.share_pos h.share_lt_one w)
    (h.tendstoInMeasure_armCount_div w) n₀
  filter_upwards [ENNReal.tendsto_nhds_zero.mp h1 _ hδ2] with t ht
  have h2 := measure_randomIndex_le (Y := fun ω => (θ w · ω))
    (measurable_armCount h.assign_measurable w t) (h.indepFun_armCount w t)
    (A := fun n => (fun ω => (θ w · ω)) ⁻¹' toMeasurable Q (A n))
    (fun n => ⟨toMeasurable Q (A n), measurableSet_toMeasurable _ _, .rfl⟩) (K := Set.Ioi n₀)
    (δ := δ / 2) fun n hn => by
      rw [← Measure.map_apply hY (measurableSet_toMeasurable _ _), hmap, measure_toMeasurable]
      exact hn₀ n (Set.mem_Ioi.mp hn).le
  have hsub : {ω | (θ w · ω) ∈ A (armCount D w t ω)} ⊆
      {ω | ω ∈ (fun ω => (θ w · ω)) ⁻¹' toMeasurable Q (A (armCount D w t ω))} :=
    fun ω hω => subset_toMeasurable Q _ hω
  refine (measure_mono hsub).trans (h2.trans ?_)
  have e : {ω | armCount D w t ω ∉ Set.Ioi n₀} = {ω | armCount D w t ω ≤ n₀} := by
    ext ω; simp
  rw [e]
  exact (add_le_add_left ht _).trans (ENNReal.add_halves δ).le

variable [Fintype ι] [Nonempty ι] [DecidableEq ι] {v : Bool → ι → Θ → ℝ} {V : ℝ} {b : ι → ℝ}
  {β : Bool → ι → ℝ} {x : Bool → ι → Θ → ℝ} {β' : Bool → ℕ → Ω → ι → ℝ}
  {p : (w : Bool) → (t : ℕ) → (ω : Ω) → Fin (armCount D w t ω) → ℝ}
  {x' : (w : Bool) → (t : ℕ) → (ω : Ω) → ι → Fin (armCount D w t ω) → ℝ}

/-- The [plug-in variance of revenue in arm `w`](goal): Equation (25) computed from the `N` items of
the arm, with supply `1 / N` per item, budgets `b`, and tuning constants `ε₁ N` and `ε₂ N`. -/
noncomputable def armVarHat (v : Bool → ι → Θ → ℝ) (b : ι → ℝ) (D : ℕ → Ω → Bool)
    (θ : Bool → ℕ → Ω → Θ) (β' : Bool → ℕ → Ω → ι → ℝ)
    (x' : (w : Bool) → (t : ℕ) → (ω : Ω) → ι → Fin (armCount D w t ω) → ℝ) (ε₁ ε₂ : ℕ → ℝ)
    (w : Bool) (t : ℕ) (ω : Ω) : ℝ :=
  revenueVarHat (v w) (firstItems (θ w · ω) (armCount D w t ω)) (β' w t ω) (x' w t ω)
    (pinvHat (v w) b (firstItems (θ w · ω) (armCount D w t ω)) (β' w t ω)
      (ε₁ (armCount D w t ω)) (ε₂ (armCount D w t ω)))

omit [DecidableEq ι] in
/-- [Every experiment has an outcome](goal): the arms have equilibria for all realizations. -/
theorem exists_isBudgetSplitOutcome (hD : IsBudgetSplitSample P μ π D θ)
    (hv : ∀ w, IsBoundedValuation (v w) V) (hb : ∀ i, 0 < b i) :
    ∃ (β' : Bool → ℕ → Ω → ι → ℝ) (p : (w : Bool) → (t : ℕ) → (ω : Ω) → Fin (armCount D w t ω) → ℝ)
      (x' : (w : Bool) → (t : ℕ) → (ω : Ω) → ι → Fin (armCount D w t ω) → ℝ),
      IsBudgetSplitOutcome P v b π D θ β' p x' := by
  have key : ∀ w t ω, ∃ q : (ι → ℝ) × (Fin (armCount D w t ω) → ℝ) ×
      (ι → Fin (armCount D w t ω) → ℝ), armCount D w t ω ≠ 0 →
        IsObservedFPPE (fun i => armShare π w * b i) (sampleValue (v w) fun k => θ w k ω)
          (armShare π w / armCount D w t ω) q.1 q.2.1 q.2.2 := fun w t ω => by
    have hr := armShare_pos hD.share_pos hD.share_lt_one w
    by_cases h0 : armCount D w t ω = 0
    · exact ⟨(0, 0, 0), fun h => absurd h0 h⟩
    · have hN : (0 : ℝ) < armCount D w t ω := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have : IsFiniteMeasure (ENNReal.ofReal (armShare π w / armCount D w t ω) •
          (Measure.count : Measure (Fin (armCount D w t ω)))) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      obtain ⟨y, z, hyz⟩ := exists_isLimitFPPE
        (μ := ENNReal.ofReal (armShare π w / armCount D w t ω) •
          (Measure.count : Measure (Fin (armCount D w t ω))))
        ((hv w).sample fun k => θ w k ω) fun i => mul_pos hr (hb i)
      exact ⟨(y, auctionPrice (sampleValue (v w) fun k => θ w k ω) y, z), fun _ =>
        (isObservedFPPE_iff_isLimitFPPE (div_pos hr hN)).mpr ⟨hyz, fun _ => rfl⟩⟩
  choose q hq using key
  exact ⟨fun w t ω => (q w t ω).1, fun w t ω => (q w t ω).2.1, fun w t ω => (q w t ω).2.2,
    fun w t => .of_forall fun ω => hq w t ω⟩

variable (hD : IsBudgetSplitSample P μ π D θ) (hv : ∀ w, IsBoundedValuation (v w) V)
  (hb : ∀ i, 0 < b i) (h : ∀ w, IsLimitFPPE μ (v w) b (β w) (x w))
  (hc : ∀ w, ContDiffAt ℝ 2 (meanTopBid μ (v w)) (β w))
  (hs : ∀ w i, β w i = 1 → 0 < meanLeftover μ (v w) b (β w) (x w) i)
  (h' : IsBudgetSplitOutcome P v b π D θ β' p x') {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
  (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
  (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t)

include hD hv hb h hc hs h' h1 h10 h1t h2 h20

/-- **The plug-in variance in an arm.** Under the hypotheses of Theorem 14, and with [a Hessian step
`ε₁ → 0` with `√n ε₁ n → ∞`](hyp:h1,h10,h1t) and [a threshold `0 ≤ ε₂ → 0`](hyp:h2,h20), [the
plug-in variance computed in arm `w` converges in probability to `σ²_REV(w)`](goal), for any
equilibrium allocation of the arm. -/
theorem IsBudgetSplitOutcome.tendstoInMeasure_armVarHat (w : Bool) :
    TendstoInMeasure P (armVarHat v b D θ β' x' ε₁ ε₂ w) atTop
      fun _ => revenueVar μ (v w) b (β w) (pacedBuyers (β w)) := by
  classical
  have := hD.isProbabilityMeasure
  have := (hD.items w).isProbabilityMeasure'
  have hr := armShare_pos hD.share_pos hD.share_lt_one w
  set S := revenueVar μ (v w) b (β w) (pacedBuyers (β w)) with hS
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  -- the item sequences for which some equilibrium misses by `η`
  let bad : (n : ℕ) → (ℕ → Θ) → (ι → ℝ) → (ι → Fin n → ℝ) → Prop := fun n s y z =>
    IsLimitFPPE (sampleSupply n) (sampleValue (v w) (firstItems s n)) b y z ∧
      η ≤ dist (revenueVarHat (v w) (firstItems s n) y z
        (pinvHat (v w) b (firstItems s n) y (ε₁ n) (ε₂ n))) S
  have hsel : ∀ n (s : ℕ → Θ), ∃ q : (ι → ℝ) × (ι → Fin n → ℝ), n ≠ 0 →
      IsLimitFPPE (sampleSupply n) (sampleValue (v w) (firstItems s n)) b q.1 q.2 ∧
        ((∃ y z, bad n s y z) → bad n s q.1 q.2) := fun n s => by
    by_cases hn : n = 0
    · exact ⟨(0, 0), fun h0 => absurd hn h0⟩
    · by_cases hex : ∃ y z, bad n s y z
      · obtain ⟨y, z, hyz⟩ := hex
        exact ⟨(y, z), fun _ => ⟨hyz.1, fun _ => hyz⟩⟩
      · have : NeZero n := ⟨hn⟩
        obtain ⟨y, z, hyz⟩ := exists_isLimitFPPE (μ := sampleSupply n)
          ((hv w).sample (firstItems s n)) hb
        exact ⟨(y, z), fun _ => ⟨hyz, fun h0 => absurd h0 hex⟩⟩
  choose q hq using hsel
  have hcons := (h w).tendstoInMeasure_revenueVarHat isIIDSample_infinitePi (hv w) hb (hc w) (hs w)
    (β' := fun n s => (q n s).1) (x' := fun n s => (q n s).2)
    (fun n hn => .of_forall fun s => (hq n s hn).1) h1 h10 h1t h2 h20
  have hbad : Tendsto (fun n => Measure.infinitePi (fun _ : ℕ => μ) {s | ∃ y z, bad n s y z}) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp hcons η hη) (.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact measure_mono fun s hs => ((hq n s hn).2 hs).2
  have h3 := (hD.tendsto_prob_arm w hbad).add
    (tendsto_prob_le_of_div hr (hD.tendstoInMeasure_armCount_div w) 0)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun t => le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [h' w t] with ω hω h4
  by_cases h0 : armCount D w t ω = 0
  · exact Or.inr h0.le
  · exact Or.inl ⟨β' w t ω, x' w t ω, ((hω h0).arm hr h0).1, h4⟩

/-- **Equation (29) of Liao and Kroer, corrected, with the plug-in variances.** Under the hypotheses
of `IsBudgetSplitOutcome.tendstoInMeasure_armVarHat`, let [the combined variance be
positive](hyp:hpos). For [the `1 - α/2` standard normal quantile `z`](hyp:hα,hz), [the interval with
half-width `z √((σ̂²(1) / π + σ̂²(0) / (1 - π)) / t)` around `REV^γ(1) / π - REV^γ(0) / (1 - π)`
covers the effect with probability tending to `1 - α`](goal). -/
theorem IsBudgetSplitOutcome.tendsto_coverage_effect_plugin
    (hpos : 0 < revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π))
    {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) -
          z * √(armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)) / √t)
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) +
          z * √(armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)) / √t)}) atTop (𝓝 (1 - α)) :=
  h'.tendsto_coverage_effect hD hv hb h hc hs hpos
    (h'.tendstoInMeasure_armVarHat hD hv hb h hc hs h1 h10 h1t h2 h20) hα hz

/-- **Equation (29) of Liao and Kroer, the printed half-width around the corrected estimator, with
the plug-in variances.** The half-width
`z (σ̂²(1) / π + σ̂²(0) / (1 - π))` has neither the square root nor `1/√t`. For [a positive combined
variance](hyp:hpos) and [`z > 0`](hyp:hz) [the interval centered at `REV^γ(1) / π - REV^γ(0) / (1 -
π)` covers the effect with probability tending to one](goal). The paper's own center is treated in
`IsBudgetSplitOutcome.tendsto_coverage_printed_center_plugin`. -/
theorem IsBudgetSplitOutcome.tendsto_coverage_printed_plugin
    (hpos : 0 < revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π)) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) -
          z * (armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)))
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) +
          z * (armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)))}) atTop (𝓝 1) :=
  h'.tendsto_coverage_printed hD hv hb h hc hs hpos
    (h'.tendstoInMeasure_armVarHat hD hv hb h hc hs h1 h10 h1t h2 h20) hz

/-- **Equation (29) of Liao and Kroer, exactly as printed, with the plug-in variances**: center
`REV^γ(1) - REV^γ(0)` and half-width `z (σ̂²(1) / π + σ̂²(0) / (1 - π))`. [The coverage of the
effect tends to one if the asymptotic bias of the center is smaller than the limit
half-width](goal:1), and [to zero if it is larger](goal:2). -/
theorem IsBudgetSplitOutcome.tendsto_coverage_printed_center_plugin (z : ℝ) :
    let bias := |π * meanTopBid μ (v true) (β true) - (1 - π) * meanTopBid μ (v false) (β false) -
      (meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false))|
    let halfWidth := z * (revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π))
    let coverage := fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω - armRevenue π D p false t ω -
          z * (armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)))
        (armRevenue π D p true t ω - armRevenue π D p false t ω +
          z * (armVarHat v b D θ β' x' ε₁ ε₂ true t ω / π +
            armVarHat v b D θ β' x' ε₁ ε₂ false t ω / (1 - π)))}
    (bias < halfWidth → Tendsto coverage atTop (𝓝 1)) ∧
      (halfWidth < bias → Tendsto coverage atTop (𝓝 0)) :=
  h'.tendsto_coverage_printed_center hD hv hb h hc hs
    (h'.tendstoInMeasure_armVarHat hD hv hb h hc hs h1 h10 h1t h2 h20) z

end ExperimentLib.Economics
