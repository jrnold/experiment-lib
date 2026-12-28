module

public import ExperimentLib.Economics.Market.BootstrapGradient
public import ExperimentLib.Economics.Market.WeightedSample
public import ExperimentLib.Statistics.Asymptotics.QuadraticArgmin

/-!
# The limit law of pacing multipliers without strict complementary slackness

The multipliers of a sampled first-price pacing market solve a program over `(0, 1]ⁿ`. A buyer at
the bound with budget left over stays there with probability tending to one. A buyer at the bound
who spends the whole budget (a degenerate buyer) can move in one direction only. So the limit law
is that of the minimizer of a random quadratic over a sign cone, and it is not normal if there are
degenerate buyers.

## Main definitions

* `leftoverBuyers`, `degenerateBuyers`: the strongly and the weakly active constraints.

## Main results

* `IsLimitFPPE.tendstoInMeasure_sub_coneArgmin`: the multipliers follow the quadratic program.
* `IsLimitFPPE.tendstoInDistribution_coneArgmin`: the limit law.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Section 4.1.
-/

@[expose] public section

open ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics Finset MeasureTheory
  ProbabilityTheory Filter Topology
open scoped Matrix

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-- The [unpaced buyers with budget left over](goal), `I_{=>}`. -/
def leftoverBuyers (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Set ι :=
  {i | β i = 1 ∧ 0 < meanLeftover μ v b β x i}

/-- The [unpaced buyers who spend their whole budget](goal), `I_{==}`. -/
def degenerateBuyers (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Set ι :=
  {i | β i = 1 ∧ meanLeftover μ v b β x i = 0}

/-- [The Hessian matrix is positive definite](goal), for [positive budgets](hyp:hb) and
[multipliers](hyp:hβ) and [a `C²` mean highest bid](hyp:hc). -/
theorem matrixPosDef_hessianMatrix [DecidableEq ι] [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) : (hessianMatrix μ v b β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, hessianMatrix, Matrix.of_apply]
    exact dualHessian_symm hβ hc _ _
  · rw [star_trivial]
    exact posDef_hessianMatrix hv hb hβ hc hz

/-- **First-order conditions.** [The mean gradient of the highest bid is `b i / β i` less the budget
left over](goal). -/
theorem IsLimitFPPE.integral_topBidGrad [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (i : ι) : ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i - meanLeftover μ v b β x i := by
  rw [(h.isMeanSubgradient hv (h.beta_pos hb)).integral_topBidGrad hv (h.beta_pos hb) hc,
    ← h.utility_eq_div hb i, add_sub_cancel_right]

theorem IsLimitFPPE.leftover_eq_zero (h : IsLimitFPPE μ v b β x) {i : ι}
    (hi : i ∉ leftoverBuyers μ v b β x) : meanLeftover μ v b β x i = 0 := by
  rcases (h.beta_le_one i).lt_or_eq with h1 | h1
  · exact (h.leftover i).2 h1
  · exact le_antisymm (not_lt.mp fun h2 => hi ⟨h1, h2⟩) (h.leftover i).1

omit [Nonempty ι] in
/-- **The scaled gradient is asymptotically normal**: [`√t (P_t - P) ∇F(·, β) ⇒ N(0, Cov)`](goal).
-/
theorem tendstoInDistribution_scaledGrad [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => (WithLp.toLp 2 (scaledGrad μ v β
      (firstItems (θ · ω) t)) : EuclideanSpace ℝ ι)) atTop id (fun _ => P)
      (multivariateGaussian 0 (limitWinCov μ v β)) := by
  intro _
  have := hθ.isProbabilityMeasure'
  have hm := measurable_topBidGrad hv β
  refine hθ.tendstoInDistribution_multivariate (A := fun t ω i => avgGrad v β
    (firstItems (θ · ω) t) i) (a := fun i => ∫ ξ, topBidGrad β (v · ξ) i ∂μ)
    (F := fun ξ i => topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ) ?_ ?_
    (Measurable.of_eval fun i => (hm i).sub_const _)
    (fun i => (memLp_topBidGrad hv i).sub (memLp_const _)) (fun i => ?_) fun i k => rfl
  · refine (MeasureTheory.tendstoInMeasure_const (l := atTop) fun _ : Ω => (0 : ι → ℝ)).congr' ?_
      (.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine .of_forall fun ω => ?_
    have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, avgGrad, firstItems,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Pi.zero_apply]
    rw [← Fin.sum_univ_eq_sum_range (fun τ => topBidGrad β (v · (θ τ ω)) i)]
    have h1 : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt h0.le
    have h2 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    have h3 : (t : ℝ)⁻¹ = (√(t : ℝ))⁻¹ * (√(t : ℝ))⁻¹ := by rw [← mul_inv, h1]
    rw [h3]
    nth_rewrite 5 [← h1]
    field_simp
    ring
  · refine fun t _ => (Measurable.of_eval fun i => ?_).aemeasurable
    exact (Finset.measurable_fun_sum _ fun τ _ => (hm i).comp (hθ.measurable _)).const_mul _
  · rw [integral_sub ((memLp_topBidGrad hv i).integrable one_le_two) (integrable_const _)]
    simp

section Pacing

variable [DecidableEq ι] (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (h' : IsPacingSequence P v b θ β' x')

include hθ hv hb h hc h'

/-- **The sampled multipliers follow a quadratic program over a cone.** Let [items be independent
draws](hyp:hθ), [values bounded](hyp:hv), [budgets positive](hyp:hb), [`(β, x)` the limit
FPPE](hyp:h), and [the mean highest bid `C²` at `β` (SMO)](hyp:hc). For [the equilibria of the
sampled markets](hyp:h'), [`√t (β^γ - β)` is the minimizer of `G_t · h + (1/2) h · 𝓗 h` over
`{h : h = 0 on I_{=>}, h ≤ 0 on I_{==}}`, up to a term that converges to zero in
probability](goal), where `G_t` is the scaled gradient. Degenerate buyers are allowed. -/
theorem IsLimitFPPE.tendstoInMeasure_sub_coneArgmin :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) -
      coneArgmin (hessianMatrix μ v b β) (leftoverBuyers μ v b β x) (degenerateBuyers μ v b β x)
        (scaledGrad μ v β (firstItems (θ · ω) t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  set H := hessianMatrix μ v b β with hHdef
  set A := leftoverBuyers μ v b β x with hA
  set B := degenerateBuyers μ v b β x with hB
  set G : ℕ → Ω → ι → ℝ := fun t ω => scaledGrad μ v β (firstItems (θ · ω) t) with hG
  set z : ℕ → Ω → ι → ℝ := fun t ω => coneArgmin H A B (G t ω) with hz
  have hGb : BoundedInProbability P G := boundedInProbability_scaledGrad hθ hv
  have hzb : BoundedInProbability P z := hGb.comp_continuous (continuous_coneArgmin hH A B)
  have hyb := h.boundedInProbability hθ hv hb h'
  have he : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have he0 : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  have hea : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * (√(t : ℝ))⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [inv_pow, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne']
  have hexp : ∀ y : ℕ → Ω → ι → ℝ, BoundedInProbability P y → TendstoInMeasure P (fun t ω =>
      (localDual (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β (√(t : ℝ))⁻¹ (y t ω) +
        ∑ i, G t ω i * y t ω i) - coneQuad H (G t ω) (y t ω)) atTop fun _ => 0 := fun y hy => by
    refine (tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc he he0 one_pos hea hy).congr_left
      fun t => .of_forall fun ω => ?_
    simp only [coneQuad, dualHessian_eq_dotProduct, dotProduct, ← hHdef]
    ring
  have hJ : ∀ i ∈ Aᶜ, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i := fun i hi => by
    rw [h.integral_topBidGrad hv hb hc, h.leftover_eq_zero hi, sub_zero]
  refine tendstoInMeasure_sub_coneArgmin_of_expansion (r := fun _ _ => 0) (Z := fun t ω y =>
    localDual (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β (√(t : ℝ))⁻¹ y +
      ∑ i, G t ω i * y i) hH (hexp _ hyb) (hexp _ hzb) (MeasureTheory.tendstoInMeasure_const _) ?_
  -- buyers with budget left over are unpaced in the sample
  have k1 : Tendsto (fun t => P {ω | ¬ ∀ i ∈ A, β' t ω i = 1}) atTop (𝓝 0) := by
    have k2 : Tendsto (fun t => ∑ i, P {ω | ¬ (i ∈ A → β' t ω i = 1)}) atTop (𝓝 0) := by
      rw [← sum_const_zero (s := (univ : Finset ι))]
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : i ∈ A
      · simpa [hi] using h.tendsto_prob_unpaced hθ hv hb hc h' hi.1 hi.2
      · simp [hi]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k2 (fun _ => zero_le)
      fun t => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
    simpa using hω
  -- the point suggested by the quadratic program is feasible
  have k3 : Tendsto (fun t : ℕ => P {ω | ¬ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • z t ω) i ∧
      (β i < 1 → (β + (√(t : ℝ))⁻¹ • z t ω) i < 1)}) atTop (𝓝 0) := by
    have k4 := hzb.tendstoInMeasure_smul he
    have hU : {d : ι → ℝ | ∀ i, 0 < (β + d) i ∧ (β i < 1 → (β + d) i < 1)} ∈ 𝓝 (0 : ι → ℝ) := by
      refine (Filter.eventually_all).mpr fun i => ?_
      have hci : Tendsto (fun d : ι → ℝ => (β + d) i) (𝓝 0) (𝓝 (β i)) := by
        have : Continuous fun d : ι → ℝ => (β + d) i := by fun_prop
        simpa using this.tendsto 0
      refine (hci.eventually_const_lt (hβ i)).and ?_
      by_cases h1 : β i < 1
      · exact (hci.eventually_lt_const h1).mono fun _ hd _ => hd
      · exact .of_forall fun _ hd => absurd hd h1
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp k4 r hr) (fun _ => zero_le) fun t =>
        measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra h1
    exact hω (hrU (Metric.mem_ball.mpr (not_le.mp h1)))
  have k5 := k1.add k3
  rw [add_zero] at k5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k5
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [h' t ht.ne'] with ω hω hbad
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hcon
  obtain ⟨m1, m2⟩ := hcon
  refine hbad ?_
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hzc : z t ω ∈ signCone A B := (isConeArgmin_coneArgmin hH A B _).1
  have hmem : √(t : ℝ) • (β' t ω - β) ∈ signCone A B :=
    ⟨fun i hi => by simp [m1 i hi, hi.1], fun i hi => by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi.1]
      exact mul_nonpos_of_nonneg_of_nonpos hsq.le (sub_nonpos.mpr (hω.beta_le_one i))⟩
  refine ⟨hmem, ?_⟩
  have e1 : β + (√(t : ℝ))⁻¹ • √(t : ℝ) • (β' t ω - β) = β' t ω := by
    rw [smul_smul, inv_mul_cancel₀ hsq.ne', one_smul, add_sub_cancel]
  have e2 := dualObjective_sample_eq (b := b) hJ ht (firstItems (θ · ω) t) (z := z t ω)
    fun i hi => hzc.1 i (not_not.mp hi)
  have e3 := dualObjective_sample_eq (b := b) hJ ht (firstItems (θ · ω) t)
    (z := √(t : ℝ) • (β' t ω - β)) fun i hi => hmem.1 i (not_not.mp hi)
  rw [e1] at e3
  have e4 : dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) ≤
      dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
        (β + (√(t : ℝ))⁻¹ • z t ω) := by
    refine (hω.isBoxMin (hv.sample _) hb).2 _ fun i => ⟨(m2 i).1, ?_⟩
    by_cases h1 : β i < 1
    · exact ((m2 i).2 h1).le
    · have h2 : β i = 1 := le_antisymm (h.beta_le_one i) (not_lt.mp h1)
      have h3 : z t ω i ≤ 0 := by
        by_cases h4 : i ∈ A
        · exact (hzc.1 i h4).le
        · exact hzc.2 i ⟨h2, h.leftover_eq_zero h4⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
      have := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsq.le) h3
      linarith
  rw [e2, e3] at e4
  have h5 := le_of_mul_le_mul_left (le_of_add_le_add_left e4) (by positivity)
  rw [add_zero]
  exact h5

/-- **The limit law of pacing multipliers.** Under the hypotheses of
`IsLimitFPPE.tendstoInMeasure_sub_coneArgmin`, [`√t (β^γ - β) ⇒ h(G)`](goal) with
`G ~ N(0, Cov ∇F(·, β))` and `h(g)` the minimizer of `g · h + (1/2) h · 𝓗 h` over
`{h : h = 0 on I_{=>}, h ≤ 0 on I_{==}}`. Strict complementary slackness is not assumed. -/
theorem IsLimitFPPE.tendstoInDistribution_coneArgmin :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) atTop
      (fun g : EuclideanSpace ℝ ι => coneArgmin (hessianMatrix μ v b β) (leftoverBuyers μ v b β x)
        (degenerateBuyers μ v b β x) (WithLp.ofLp g)) (fun _ => P)
      (multivariateGaussian 0 (limitWinCov μ v β)) := by
  intro _
  have := hθ.isProbabilityMeasure'
  have hH := matrixPosDef_hessianMatrix hv hb (h.beta_pos hb) hc
  have hcont : Continuous fun g : EuclideanSpace ℝ ι => coneArgmin (hessianMatrix μ v b β)
      (leftoverBuyers μ v b β x) (degenerateBuyers μ v b β x) (WithLp.ofLp g) :=
    (continuous_coneArgmin hH _ _).comp (PiLp.continuous_ofLp 2 _)
  have h1 := TendstoInDistribution.continuous_comp (g := fun g : EuclideanSpace ℝ ι =>
    coneArgmin (hessianMatrix μ v b β) (leftoverBuyers μ v b β x) (degenerateBuyers μ v b β x)
      (WithLp.ofLp g)) hcont (tendstoInDistribution_scaledGrad hθ hv β)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1
    (h.tendstoInMeasure_sub_coneArgmin hθ hv hb hc h') fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h2 : AEMeasurable (fun ω => β' t ω - β) P :=
      (h'.aemeasurable hθ hv hb ht).sub aemeasurable_const
    exact h2.const_smul (√(t : ℝ))

end Pacing

end ExperimentLib.Economics
