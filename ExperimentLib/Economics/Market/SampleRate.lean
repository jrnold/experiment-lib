module

public import ExperimentLib.Economics.Market.Sample
public import ExperimentLib.Economics.Market.Sensitivity

/-!
# The rate of convergence of sampled pacing equilibria

For `t` independent items, the pacing multipliers of the sampled market are within
`V / (c √t)` of the population ones in mean square, where `V` bounds the values and `c` the budgets
from below. No smoothness, normalization, or logarithmic factor is needed.

## Main results

* `IsLimitFPPE.sum_sq_sub_sample_le`: the bound for one sample.
* `IsLimitFPPE.exists_integrable_sum_sq_sub_le`, `IsLimitFPPE.exists_integrable_revenue_sub_sq_le`:
  an integrable bound on the squared errors of every sampled equilibrium.
* `IsLimitFPPE.lintegral_sum_sq_sub_le`: the mean squared error of the multipliers.
* `IsLimitFPPE.lintegral_revenue_sub_sq_le`: the mean squared error of revenue.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 9.
-/

open Finset MeasureTheory ProbabilityTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V c : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {t : ℕ} {θ : Fin t → Ω → Θ}

/-- Every equilibrium multiplier is at most one, so [prices lie in `[0, V]`](goal). -/
theorem IsLimitFPPE.topBid_mem_Icc (hv : IsBoundedValuation v V) (h : IsLimitFPPE μ v b β x)
    (ξ : Θ) : topBid β (v · ξ) ∈ Set.Icc 0 V :=
  ⟨topBid_nonneg h.beta_nonneg fun i => hv.nonneg i ξ, topBid_le fun i =>
    (mul_le_mul (h.beta_le_one i) (hv.le i ξ) (hv.nonneg i ξ) zero_le_one).trans_eq (one_mul V)⟩

/-- **Theorem 9 of Liao and Kroer, for one sample.** Let [`(β, x)` be the FPPE of the
population](hyp:h) with [budgets at least `c > 0`](hyp:hc,hb). For almost every sample, [every
FPPE of the sampled market has `c² ‖β^γ - β‖₂² ≤ ‖avg (x i v i) - ū‖₂²`](goal). -/
theorem IsLimitFPPE.sum_sq_sub_sample_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x) :
    ∀ᵐ ω ∂P, ∀ β' x', IsLimitFPPE (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
      c ^ 2 * ∑ i, (β' i - β i) ^ 2 ≤
        ∑ i, ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) - meanUtility μ v x i) ^ 2 := by
  have hb0 : ∀ i, 0 < b i := fun i => hc.trans_le (hb i)
  filter_upwards [hθ.ae_all (h.ae_isTopBidSubgradient hv (h.beta_pos hb0))] with ω hω β' x' h'
  have hs := isMeanSubgradient_integral (μ := sampleSupply t) (β := β) (hv.sample (θ · ω))
    (g := fun i τ => x i (θ τ ω) * v i (θ τ ω)) (fun i => .of_finite) (.of_forall hω)
  simp only [integral_sampleSupply] at hs
  have key := h.mul_norm_sub_le (hv.sample (θ · ω)) hc hb h' hs
  have h0 := pow_le_pow_left₀ (by positivity) key 2
  rwa [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)] at h0

/-- [The mean squared error of the sample subgradient is at most `V² / t`](goal), whatever the
number of buyers. -/
theorem IsPricedAllocation.integral_sum_sq_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (h : IsPricedAllocation μ v β x) :
    Integrable (fun ω => ∑ i, ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) -
        meanUtility μ v x i) ^ 2) P ∧
      ∫ ω, ∑ i, ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) - meanUtility μ v x i) ^ 2 ∂P ≤
        V ^ 2 / t := by
  have := hθ.isProbabilityMeasure'
  have hb1 := ae_le_one_of_sum_le h.x_nonneg h.x_sum_le
  have hm : ∀ i, MemLp (fun ξ => x i ξ * v i ξ) 2 μ := fun i => by
    refine MemLp.of_bound ((h.aesm i).mul (hv.measurable i).aestronglyMeasurable) V ?_
    filter_upwards [hb1 i] with ξ hξ
    rw [norm_mul, Real.norm_of_nonneg (hv.nonneg i ξ)]
    exact (mul_le_mul hξ (hv.le i ξ) (hv.nonneg i ξ) zero_le_one).trans_eq (one_mul V)
  have k := fun i => hθ.integral_average_sub_sq_le (hm i)
  change ∀ i, Integrable (fun ω => ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) -
    meanUtility μ v x i) ^ 2) P ∧ ∫ ω, ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) -
    meanUtility μ v x i) ^ 2 ∂P ≤ _ at k
  refine ⟨integrable_finsetSum _ fun i _ => (k i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (k i).1]
  refine (sum_le_sum fun i _ => (k i).2).trans ?_
  rw [← sum_div, ← integral_finsetSum _ fun i _ => (hm i).integrable_sq]
  gcongr
  have hle : ∀ᵐ ξ ∂μ, ∑ i, (x i ξ * v i ξ) ^ 2 ≤ V ^ 2 := by
    filter_upwards [ae_all_iff.mpr h.x_nonneg, h.x_sum_le, ae_all_iff.mpr hb1] with ξ h0 h1 h2
    calc ∑ i, (x i ξ * v i ξ) ^ 2 ≤ ∑ i, x i ξ * V ^ 2 := sum_le_sum fun i _ => by
          have a1 : x i ξ ≤ 1 := (le_abs_self _).trans (h2 i)
          have a2 : x i ξ ^ 2 ≤ x i ξ := by nlinarith [h0 i]
          rw [mul_pow]
          exact mul_le_mul a2 (pow_le_pow_left₀ (hv.nonneg i ξ) (hv.le i ξ) 2) (sq_nonneg _) (h0 i)
      _ = (∑ i, x i ξ) * V ^ 2 := (sum_mul _ _ _).symm
      _ ≤ V ^ 2 := mul_le_of_le_one_left (sq_nonneg V) h1
  refine (integral_mono_ae (integrable_finsetSum _ fun i _ => (hm i).integrable_sq)
    (integrable_const _) hle).trans_eq ?_
  simp

/-- **Theorem 9 of Liao and Kroer, the multipliers, by domination.** Let [items be independent
draws](hyp:hθ), [values lie in `[0, V]`](hyp:hv), [budgets be at least `c > 0`](hyp:hc,hb), and
[`(β, x)` be the FPPE of the population](hyp:h). Then [one integrable random variable with mean at
most `V² / (c² t)` bounds `‖β^γ - β‖₂²` for every FPPE of the sampled market, in almost every
sample](goal). Nothing is assumed about the measurability of a selection of equilibria. -/
theorem IsLimitFPPE.exists_integrable_sum_sq_sub_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x) :
    ∃ G : Ω → ℝ, Integrable G P ∧ (∀ ω, 0 ≤ G ω) ∧ ∫ ω, G ω ∂P ≤ V ^ 2 / (c ^ 2 * t) ∧
      ∀ᵐ ω ∂P, ∀ β' x', IsLimitFPPE (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
        ∑ i, (β' i - β i) ^ 2 ≤ G ω := by
  obtain ⟨k1, k2⟩ := h.integral_sum_sq_le hθ hv
  refine ⟨_, k1.const_mul (c ^ 2)⁻¹, fun ω => by positivity, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ (c ^ 2)⁻¹ * (V ^ 2 / t) := by gcongr
      _ = _ := by field_simp
  · filter_upwards [h.sum_sq_sub_sample_le hθ hv hc hb] with ω h1 β' x' h2
    rw [le_inv_mul_iff₀ (by positivity)]
    exact h1 _ x' h2

/-- **Theorem 9 of Liao and Kroer, revenue, by domination.** Under the hypotheses of
`IsLimitFPPE.exists_integrable_sum_sq_sub_le`, [one integrable random variable with mean at most
`2 V² (V²/c² + 1) / t` bounds `(REV^γ - REV)²` for every FPPE of the sampled market, in almost every
sample](goal). -/
theorem IsLimitFPPE.exists_integrable_revenue_sub_sq_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x) :
    ∃ G : Ω → ℝ, Integrable G P ∧ (∀ ω, 0 ≤ G ω) ∧
      ∫ ω, G ω ∂P ≤ 2 * V ^ 2 * (V ^ 2 / c ^ 2 + 1) / t ∧
      ∀ᵐ ω ∂P, ∀ β' x', IsLimitFPPE (sampleSupply t) (sampleValue v (θ · ω)) b β' x' →
        (meanTopBid (sampleSupply t) (sampleValue v (θ · ω)) β' - meanTopBid μ v β) ^ 2 ≤
          G ω := by
  have := hθ.isProbabilityMeasure'
  obtain ⟨k1, k2⟩ := h.integral_sum_sq_le hθ hv
  have hp : MemLp (fun ξ => topBid β (v · ξ)) 2 μ :=
    .of_bound (measurable_topBid hv β).aestronglyMeasurable V <| .of_forall fun ξ => by
      rw [Real.norm_of_nonneg (h.topBid_mem_Icc hv ξ).1]; exact (h.topBid_mem_Icc hv ξ).2
  obtain ⟨p1, p2⟩ := hθ.integral_average_sub_sq_le hp
  have p3 : ∫ ξ, topBid β (v · ξ) ^ 2 ∂μ ≤ V ^ 2 := by
    refine (integral_mono hp.integrable_sq (integrable_const (V ^ 2)) fun ξ =>
      pow_le_pow_left₀ (h.topBid_mem_Icc hv ξ).1 (h.topBid_mem_Icc hv ξ).2 2).trans_eq ?_
    simp
  have h1 := h.sum_sq_sub_sample_le hθ hv hc hb
  set S : Ω → ℝ := fun ω => ∑ i, ((t : ℝ)⁻¹ * ∑ τ, x i (θ τ ω) * v i (θ τ ω) -
        meanUtility μ v x i) ^ 2
  set Q : Ω → ℝ := fun ω => ((t : ℝ)⁻¹ * ∑ τ, topBid β (v · (θ τ ω)) -
        ∫ ξ, topBid β (v · ξ) ∂μ) ^ 2
  have hint : Integrable (fun ω => 2 * (V ^ 2 / c ^ 2) * S ω + 2 * Q ω) P :=
    (k1.const_mul _).add (p1.const_mul _)
  have hS0 : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun i _ => sq_nonneg _
  refine ⟨_, hint, fun ω => ?_, ?_, ?_⟩
  · have := hS0 ω
    have : 0 ≤ Q ω := sq_nonneg _
    positivity
  · rw [integral_add (k1.const_mul _) (p1.const_mul _), integral_const_mul, integral_const_mul]
    calc _ ≤ 2 * (V ^ 2 / c ^ 2) * (V ^ 2 / t) + 2 * (V ^ 2 / t) := by
          gcongr
          exact p2.trans (by gcongr)
      _ = _ := by ring
  · filter_upwards [h1] with ω h1 β' x' h2
    have a1 := abs_revenue_sub_le (μ' := sampleSupply t) (μ := μ) (v := v)
      (hv.sample (θ · ω)) β β'
    rw [meanTopBid_sample (β := β)] at a1
    have a2 : ‖β' - β‖ ^ 2 ≤ S ω / c ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq (β' - β)) (sq_nonneg c)).trans
        (h1 _ x' h2)
    calc _ = |meanTopBid (sampleSupply t) (sampleValue v (θ · ω)) β' - meanTopBid μ v β| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (V * ‖β' - β‖ + |(t : ℝ)⁻¹ * ∑ τ, topBid β (v · (θ τ ω)) - meanTopBid μ v β|) ^ 2 := by
          gcongr
      _ ≤ 2 * (V ^ 2 * ‖β' - β‖ ^ 2) + 2 * Q ω := by
          have e : Q ω = |(t : ℝ)⁻¹ * ∑ τ, topBid β (v · (θ τ ω)) - meanTopBid μ v β| ^ 2 :=
            (sq_abs _).symm
          rw [← mul_pow, e, ← mul_add]
          exact add_sq_le
      _ ≤ 2 * (V ^ 2 * (S ω / c ^ 2)) + 2 * Q ω := by gcongr
      _ = _ := by ring

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] in
/-- [The lower integral of an error dominated by `G`](goal). -/
private theorem lintegral_ofReal_le_of_dominated {f G : Ω → ℝ} {B : ℝ} (hG : Integrable G P)
    (h0 : ∀ ω, 0 ≤ G ω) (hB : ∫ ω, G ω ∂P ≤ B) (h : ∀ᵐ ω ∂P, f ω ≤ G ω) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal B :=
  (lintegral_mono_ae (h.mono fun _ => ENNReal.ofReal_le_ofReal)).trans <|
    (ofReal_integral_eq_lintegral_ofReal hG (.of_forall h0)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hB)

/-- **Theorem 9 of Liao and Kroer, the multipliers.** Let [items be independent draws](hyp:hθ),
[values lie in `[0, V]`](hyp:hv), [budgets be at least `c > 0`](hyp:hc,hb), [`(β, x)` be the FPPE of
the population](hyp:h), and [`β' ω` the multipliers of an FPPE of the sampled market](hyp:h'). Then
[`E ‖β^γ - β‖₂² ≤ V² / (c² t)`](goal).

The mean is Mathlib's `∫⁻`: the expectation when `β'` is measurable, and only a lower integral when
it is not. `IsLimitFPPE.exists_integrable_sum_sq_sub_le` is the form without this caveat. -/
theorem IsLimitFPPE.lintegral_sum_sq_sub_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i)
    (h : IsLimitFPPE μ v b β x) {β' : Ω → ι → ℝ}
    (h' : ∀ᵐ ω ∂P, ∃ x', IsLimitFPPE (sampleSupply t) (sampleValue v (θ · ω)) b (β' ω) x') :
    ∫⁻ ω, ENNReal.ofReal (∑ i, (β' ω i - β i) ^ 2) ∂P ≤ ENNReal.ofReal (V ^ 2 / (c ^ 2 * t)) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h.exists_integrable_sum_sq_sub_le hθ hv hc hb
  refine lintegral_ofReal_le_of_dominated h1 h2 h3 ?_
  filter_upwards [h4, h'] with ω h5 ⟨x', h6⟩ using h5 _ x' h6

/-- **Theorem 9 of Liao and Kroer, revenue.** Under the hypotheses of
`IsLimitFPPE.lintegral_sum_sq_sub_le`, [`E (REV^γ - REV)² ≤ 2 V² (V²/c² + 1) / t`](goal).

The mean is a lower integral if `β'` is not measurable;
`IsLimitFPPE.exists_integrable_revenue_sub_sq_le` is the form without this caveat. -/
theorem IsLimitFPPE.lintegral_revenue_sub_sq_le [NeZero t] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hc : 0 < c) (hb : ∀ i, c ≤ b i)
    (h : IsLimitFPPE μ v b β x) {β' : Ω → ι → ℝ}
    (h' : ∀ᵐ ω ∂P, ∃ x', IsLimitFPPE (sampleSupply t) (sampleValue v (θ · ω)) b (β' ω) x') :
    ∫⁻ ω, ENNReal.ofReal ((meanTopBid (sampleSupply t) (sampleValue v (θ · ω)) (β' ω) -
      meanTopBid μ v β) ^ 2) ∂P ≤ ENNReal.ofReal (2 * V ^ 2 * (V ^ 2 / c ^ 2 + 1) / t) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h.exists_integrable_revenue_sub_sq_le hθ hv hc hb
  refine lintegral_ofReal_le_of_dominated h1 h2 h3 ?_
  filter_upwards [h4, h'] with ω h5 ⟨x', h6⟩ using h5 _ x' h6

end ExperimentLib.Economics
