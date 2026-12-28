module

public import ExperimentLib.Economics.Market.RevenueExpansion
public import ExperimentLib.Economics.Market.MarketScaling

/-!
# First-order expansions of sampled Fisher markets

In a linear Fisher market every buyer spends their budget, so the multipliers minimize the dual
objective without constraints, and they are asymptotically linear with influence function
`-𝓗⁻¹ (μ* - E μ*)`. Nash social welfare is the minimum of the dual objective up to a constant, so
its influence function is `p* - E p*`, and that expansion needs no smoothness.

The root-`t` rate is taken from pacing equilibria: after multiplying values by a number larger than
every multiplier, the Fisher market and the pacing market have the same equilibrium.

## Main definitions

* `IsFisherSequence`: equilibria of the sampled Fisher markets, up to events of vanishing
  probability.

## Main results

* `IsLimitLFM.boundedInProbability`: the root-`t` rate, without smoothness.
* `IsLimitLFM.isAsymptoticallyLinear`: the expansion of the multipliers.
* `IsLimitLFM.isAsymptoticallyLinear_nsw`: the expansion of Nash social welfare.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorems 4 and 5.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-- [A Fisher market equilibrium with multipliers at most one](hyp:h,h1) [is a first-price pacing
equilibrium](goal). -/
theorem IsLimitLFM.isLimitFPPE (h : IsLimitLFM μ v b β x) (h1 : ∀ i, β i ≤ 1) :
    IsLimitFPPE μ v b β x :=
  { h.toIsPricedAllocation with
    beta_nonneg := fun i => (h.beta_pos i).le
    beta_le_one := h1
    spend_le := fun i => (h.spend_eq i).le
    beta_eq_one := fun i hi => absurd (h.spend_eq i) hi.ne }

/-- [A pacing equilibrium in which every buyer is paced](hyp:h,h1) [is a Fisher market
equilibrium](goal). -/
theorem IsLimitFPPE.isLimitLFM (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (h1 : ∀ i, β i < 1) : IsLimitLFM μ v b β x :=
  { h.toIsPricedAllocation with
    beta_pos := h.beta_pos hb
    spend_eq := fun i => (h.spend_le i).eq_of_not_lt fun hi => (h1 i).ne (h.beta_eq_one i hi) }

/-- **The equilibria of the sampled Fisher markets.** [With probability tending to one, `(β' t, x'
t)` is an equilibrium of the linear Fisher market made of the first `t` items](goal), each with
supply `1 / t`. An equilibrium need not exist in small samples: a buyer may value no item. -/
def IsFisherSequence (P : Measure Ω) (v : ι → Θ → ℝ) (b : ι → ℝ) (θ : ℕ → Ω → Θ)
    (β' : ℕ → Ω → ι → ℝ) (x' : (t : ℕ) → Ω → ι → Fin t → ℝ) : Prop :=
  Tendsto (fun t => P {ω | ¬ IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
    (β' t ω) (x' t ω)}) atTop (𝓝 0)

/-- **Root-`t` rate in the Fisher market.** [`√t (β^γ - β)` is bounded in probability](goal). No
smoothness is needed. -/
theorem IsLimitLFM.boundedInProbability (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x') :
    BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) := by
  classical
  -- values scaled so that every multiplier is below one
  set M : ℝ := ∑ i, β i + 1 with hM
  have hM0 : 0 < M := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (h.beta_pos i).le) one_pos
  have hβM : ∀ i, β i / M < 1 := fun i => by
    rw [div_lt_one hM0, hM]
    linarith [single_le_sum (f := β) (fun k _ => (h.beta_pos k).le) (mem_univ i)]
  set w : ι → Θ → ℝ := fun i ξ => M * v i ξ with hw
  have hwv : IsBoundedValuation w (M * V) :=
    { measurable := fun i => (hv.measurable i).const_mul M
      nonneg := fun i ξ => mul_nonneg hM0.le (hv.nonneg i ξ)
      le := fun i ξ => mul_le_mul_of_nonneg_left (hv.le i ξ) hM0.le }
  have hw1 : IsLimitFPPE μ w b (fun i => β i / M) x :=
    (h.scale_value (α := fun _ => M) fun _ => hM0).1.isLimitFPPE fun i => (hβM i).le
  -- the pacing equilibria of the scaled samples
  have hex : ∀ t : ℕ, ∃ B : (Fin t → Θ) → ι → ℝ, t ≠ 0 →
      ∀ s, ∃ y, IsLimitFPPE (sampleSupply t) (sampleValue w s) b (B s) y := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨fun _ _ => 0, fun h0 => absurd rfl h0⟩
    · have : NeZero t := ⟨ht⟩
      obtain ⟨B, -, hB⟩ := exists_measurable_pacing (b := b) hwv hb t
      exact ⟨B, fun _ => hB⟩
  choose B hB using hex
  have hY : ∀ t (s : Fin t → Θ), ∃ y : ι → Fin t → ℝ, t ≠ 0 →
      IsLimitFPPE (sampleSupply t) (sampleValue w s) b (B t s) y := fun t s => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact ⟨fun _ _ => 0, fun h0 => absurd rfl h0⟩
    · obtain ⟨y, hy⟩ := hB t ht s
      exact ⟨y, fun _ => hy⟩
  choose Y hY using hY
  have hseq : IsPacingSequence P w b θ (fun t ω => B t (firstItems (θ · ω) t))
      fun t ω => Y t (firstItems (θ · ω) t) := fun t ht => .of_forall fun ω => hY t _ ht
  have hbd := hw1.boundedInProbability hθ hwv hb hseq
  have hcons := hw1.tendstoInMeasure_pacing hθ hwv hb hseq
  -- with probability tending to one they are paced, and give the Fisher equilibrium
  have hpaced : Tendsto (fun t => ∑ i, P {ω | ¬ B t (firstItems (θ · ω) t) i < 1}) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => (by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendstoInMeasure_iff_dist.mp (tendstoInMeasure_pi_iff.mp hcons i) _
          (sub_pos.mpr (hβM i))) (fun _ => bot_le) fun t => measure_mono fun ω hω => ?_
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [Real.dist_eq]
      exact le_trans (by linarith) (le_abs_self _) :
        Tendsto (fun t => P {ω | ¬ B t (firstItems (θ · ω) t) i < 1}) atTop (𝓝 0))
  have hbad := hpaced.add h'
  rw [add_zero] at hbad
  refine (hbd.clm (M • ContinuousLinearMap.id ℝ (ι → ℝ))).congr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_biUnion_finset_le _ _) le_rfl))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not,
    mem_univ, true_implies] at hcon
  refine hω ?_
  have k1 := ((hY t (firstItems (θ · ω) t) ht).isLimitLFM hb hcon.1).scale_value
    (α := fun _ => M⁻¹) (fun _ => inv_pos.mpr hM0) |>.1
  have k2 : (fun i τ => M⁻¹ * sampleValue w (firstItems (θ · ω) t) i τ) =
      sampleValue v (firstItems (θ · ω) t) := by
    funext i τ
    simp only [sampleValue, hw]
    rw [inv_mul_cancel_left₀ hM0.ne']
  rw [k2] at k1
  have k3 := k1.beta_unique (hv.sample _) hb hcon.2
  funext i
  simp only [k3, Pi.smul_apply, Pi.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, div_inv_eq_mul]
  field_simp

/-- [The sampled Fisher multipliers minimize the sampled dual objective](goal). -/
theorem IsLimitLFM.dualObjective_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) {y : ι → ℝ} (hy : ∀ i, 0 < y i) :
    dualObjective μ v b β ≤ dualObjective μ v b y := by
  have h1 := h.dualObjective_sub_ge hv hy
  have h2 : 0 ≤ ∑ i, b i * (y i / β i - 1 - Real.log (y i / β i)) :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (sub_one_sub_log_nonneg
      (div_pos (hy i) (h.beta_pos i)))
  linarith

/-- **Theorem 5 of Liao and Kroer, multipliers.** Let [items be independent draws](hyp:hθ),
[values bounded](hyp:hv), [budgets positive](hyp:hb), [`(β, x)` the limit equilibrium](hyp:h), and
[the mean highest bid `C²` at `β` (SMO)](hyp:hc). For [equilibria of the sampled
markets](hyp:h'), [`√t (β^γ - β) = -𝓗⁻¹ t^{-1/2} ∑ (μ*(θ^τ) - E μ*) + o_P(1)`](goal). -/
theorem IsLimitLFM.isAsymptoticallyLinear [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (h' : IsFisherSequence P v b θ β' x') :
    IsAsymptoticallyLinear P β' β fun τ ω => influence μ v b β Set.univ (θ τ ω) := by
  have := hθ.isProbabilityMeasure'
  refine isAsymptoticallyLinear_of_minimizer hθ hv hb h.beta_pos hc (fun i _ => ?_)
    (h.boundedInProbability hθ hv hb h') (eventually_forall_pos h.beta_pos) ?_
  · rw [(h.isMeanSubgradient hv h.beta_pos).integral_topBidGrad hv h.beta_pos hc,
      h.utility_eq_div i]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) fun t => measure_mono fun ω hω h1 => hω ⟨fun i hi => absurd trivial hi,
      fun y hy _ => IsLimitLFM.dualObjective_le (hv.sample _) hb h1 hy⟩

/-- **Theorem 5 of Liao and Kroer, utilities.** [`u_i = b_i / β_i` is asymptotically linear with
terms `-b_i / β_i²` times those of the multipliers](goal). -/
theorem IsLimitLFM.isAsymptoticallyLinear_utility [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (h' : IsFisherSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω => meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω)) (meanUtility μ v x) fun τ ω i =>
      -(b i / β i ^ 2) * influence μ v b β Set.univ (θ τ ω) i := by
  have h1 := (h.isAsymptoticallyLinear hθ hv hb hc h').comp_hasFDerivAt
    (h.boundedInProbability hθ hv hb h') (g := fun β' : ι → ℝ => fun i => b i / β' i)
    (hasFDerivAt_budget_div b h.beta_pos)
  have h2 : (fun i => b i / β i) = meanUtility μ v x := funext fun i => (h.utility_eq_div i).symm
  rw [h2] at h1
  refine IsAsymptoticallyLinear.congr h1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) fun t => measure_mono fun ω hω h3 => hω (funext fun i => h3.utility_eq_div i)

theorem memLp_mul_value [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsPricedAllocation μ v β x) (i : ι) : MemLp (fun ξ => x i ξ * v i ξ) 2 μ := by
  refine MemLp.of_bound ((h.aesm i).mul (hv.measurable i).aestronglyMeasurable) V ?_
  filter_upwards [ae_le_one_of_sum_le h.x_nonneg h.x_sum_le i] with ξ hξ
  rw [norm_mul, Real.norm_of_nonneg (hv.nonneg i ξ)]
  exact (mul_le_mul hξ (hv.le i ξ) (hv.nonneg i ξ) zero_le_one).trans_eq (one_mul V)

/-- **Theorem 4 of Liao and Kroer.** Let [items be independent draws](hyp:hθ), [values
bounded](hyp:hv), [budgets positive](hyp:hb), and [`(β, x)` the limit equilibrium](hyp:h). For
[equilibria of the sampled markets](hyp:h'), [Nash social welfare `∑ b_i log u_i` is asymptotically
linear with terms `p*(θ^τ) - E p*`](goal). No smoothness of the dual objective is needed. -/
theorem IsLimitLFM.isAsymptoticallyLinear_nsw (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x)
    (h' : IsFisherSequence P v b θ β' x') :
    IsAsymptoticallyLinear P (fun t ω => ∑ i, b i * Real.log (meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i))
      (∑ i, b i * Real.log (meanUtility μ v x i)) fun τ ω =>
        topBid β (v · (θ τ ω)) - meanTopBid μ v β := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hbd := h.boundedInProbability hθ hv hb h'
  -- the error is at most the sampling error of a subgradient times the error of the multipliers
  have r1 : ∀ i, TendstoInMeasure P (fun (t : ℕ) ω => |(√(t : ℝ) • (β' t ω - β)) i •
      ((t : ℝ)⁻¹ * ∑ τ : Fin t, x i (θ τ ω) * v i (θ τ ω) - meanUtility μ v x i)|) atTop
      fun _ => 0 := fun i => by
    have k1 := tendstoInMeasure_of_boundedInProbability
      (hθ.boundedInProbability_average (memLp_mul_value hv h.toIsPricedAllocation i))
    have k2 := tendstoInMeasure_sub k1 (tendstoInMeasure_const (P := P) (tendsto_const_nhds
      (x := meanUtility μ v x i)))
    have k3 : (∫ ξ, x i ξ * v i ξ ∂μ) - meanUtility μ v x i = 0 := sub_self _
    rw [k3] at k2
    have k4 := BoundedInProbability.smul_tendstoInMeasure_zero
      (hbd.clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) k2
    simpa using tendstoInMeasure_comp k4 continuous_abs.continuousAt
  have r2 := tendstoInMeasure_sum r1
  simp only [sum_const_zero] at r2
  refine tendstoInMeasure_zero_of_norm_le r2 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hne : NeZero t := ⟨ht.ne'⟩
  refine measure_mono_ae ?_
  filter_upwards [(hθ.first t).ae_all (h.ae_isTopBidSubgradient hv h.beta_pos)] with ω hω h1 h2
  refine h1 ?_
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have hsq2 : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  have hs := isMeanSubgradient_integral (μ := sampleSupply t) (β := β)
    (hv.sample (firstItems (θ · ω) t))
    (g := fun i τ => x i (θ τ ω) * v i (θ τ ω)) (fun i => .of_finite) (.of_forall hω)
  simp only [integral_sampleSupply] at hs
  have a1 := ExperimentLib.Economics.dualObjective_sub_ge (b := b) hs h.beta_pos h2.beta_pos
  have a2 : 0 ≤ ∑ i, b i * (β' t ω i / β i - 1 - Real.log (β' t ω i / β i)) :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (sub_one_sub_log_nonneg
      (div_pos (h2.beta_pos i) (h.beta_pos i)))
  have a3 := IsLimitLFM.dualObjective_le (hv.sample _) hb h2 h.beta_pos
  have a4 := h2.sum_mul_log_utility (hv.sample _) hb
  have a5 := h.sum_mul_log_utility hv hb
  have a6 : √(t : ℝ) * meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) β =
      (√(t : ℝ))⁻¹ * ∑ τ ∈ range t, topBid β (v · (θ τ ω)) := by
    rw [meanTopBid_sample, ← Fin.sum_univ_eq_sum_range fun τ => topBid β (v · (θ τ ω)),
      ← mul_assoc]
    congr 1
    field_simp
    rw [pow_two, hsq2]
  have a7 : (√(t : ℝ))⁻¹ * (t * meanTopBid μ v β) = √(t : ℝ) * meanTopBid μ v β := by
    nth_rw 2 [← hsq2]
    field_simp
  have a8 : √(t : ℝ) * (∑ i, b i * Real.log (meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i) -
        ∑ i, b i * Real.log (meanUtility μ v x i)) -
      (√(t : ℝ))⁻¹ * ∑ τ ∈ range t, (topBid β (v · (θ τ ω)) - meanTopBid μ v β) =
      -(√(t : ℝ) * (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β -
        dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω))) := by
    have a10 : ∑ τ ∈ range t, (topBid β (v · (θ τ ω)) - meanTopBid μ v β) =
        ∑ τ ∈ range t, topBid β (v · (θ τ ω)) - t * meanTopBid μ v β := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [a4, a5, a10, mul_sub (√(t : ℝ))⁻¹, a7, ← a6]
    simp only [dualObjective]
    ring
  have a9 : √(t : ℝ) * (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β -
      dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω)) ≤
      ∑ i, |(√(t : ℝ) • (β' t ω - β)) i • ((t : ℝ)⁻¹ * ∑ τ : Fin t, x i (θ τ ω) * v i (θ τ ω) -
        meanUtility μ v x i)| := by
    calc _ ≤ √(t : ℝ) * -∑ i, ((t : ℝ)⁻¹ * ∑ τ : Fin t, x i (θ τ ω) * v i (θ τ ω) - b i / β i) *
          (β' t ω i - β i) := mul_le_mul_of_nonneg_left (by linarith) hsq.le
      _ = ∑ i, -((√(t : ℝ) • (β' t ω - β)) i • ((t : ℝ)⁻¹ * ∑ τ : Fin t,
          x i (θ τ ω) * v i (θ τ ω) - meanUtility μ v x i)) := by
          rw [← sum_neg_distrib, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [h.utility_eq_div i]
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
      _ ≤ _ := sum_le_sum fun i _ => neg_le_abs _
  simp only [smul_eq_mul]
  rw [a8, norm_neg, Real.norm_of_nonneg (mul_nonneg hsq.le (sub_nonneg.mpr a3))]
  simpa only [smul_eq_mul] using a9

end ExperimentLib.Economics
