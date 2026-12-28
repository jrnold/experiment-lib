module

public import ExperimentLib.Economics.Market.WeightedExpansion
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Papers.LiaoKroerBootstrap.OneBuyerBootstrap
public import ExperimentLib.Papers.LiaoKroerBootstrap.Proximal
public import ExperimentLib.Papers.LiaoKroerBootstrap.ProximalWitness

/-!
# Theorem 1 of Liao and Kroer: the exchangeable bootstrap in Fisher markets

The bootstrap multipliers minimize the dual objective of the reweighted market. In a linear Fisher
market the limit multipliers are interior, so the bootstrap error and the sampling error have the
same linear expansion, and the bootstrap is consistent.

## Main definitions

* `SolvesWeighted`: the bootstrap multipliers approximately minimize the weighted dual objective
  over the positive orthant, with probability tending to one.

## Main results

* `tendstoInMeasure_weighted_sub_coneArgmin`: the expansion of the bootstrap multipliers.
* `exchangeable_bootstrap` (Theorem 1) and `exchangeable_bootstrap_approx`, for an approximate
  equilibrium.
* `oneBuyer_exchangeable_witness`: Theorem 1 applies to a market with one buyer and multinomial
  weights.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorem 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

section Bootstrap

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ} {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ}

/-- The multipliers `βb` [minimize the dual objective of the reweighted market over positive
multipliers up to an error `r` with `t r → 0` in probability, with probability tending to
one](goal). Exact minimizers have `r = 0`; they need not exist for every draw of the weights, since
a buyer may lose all the items of positive value. -/
def SolvesWeighted (P : Measure Ω) (Q : ∀ t : ℕ, Measure (Fin t → ℝ))
    [∀ t, IsProbabilityMeasure (Q t)] (v : ι → Θ → ℝ) (θ : ℕ → Ω → Θ) (b : ι → ℝ)
    (βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ) : Prop :=
  ∃ r : ∀ t : ℕ, Ω → (Fin t → ℝ) → ℝ,
    TendstoInMeasure (jointLaw P Q) (fun (t : ℕ) q => (t : ℝ) * r t q.1 (q.2 t)) atTop
      (fun _ => 0) ∧
    Tendsto (fun t => jointLaw P Q {q | ¬ ((∀ i, 0 < βb t q.1 (q.2 t) i) ∧
      ∀ y : ι → ℝ, (∀ i, 0 < y i) →
        weightedDual (q.2 t) (sampleValue v (firstItems (θ · q.1) t)) b (βb t q.1 (q.2 t)) ≤
          weightedDual (q.2 t) (sampleValue v (firstItems (θ · q.1) t)) b y + r t q.1 (q.2 t))})
      atTop (𝓝 0)

/-- The multipliers `β'` [minimize the dual objective of the sampled market over positive
multipliers up to an error `r` with `t r → 0` in probability, with probability tending to
one](goal). -/
def SolvesSample (P : Measure Ω) (v : ι → Θ → ℝ) (θ : ℕ → Ω → Θ) (b : ι → ℝ)
    (β' : ℕ → Ω → ι → ℝ) : Prop :=
  ∃ r : ℕ → Ω → ℝ, TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ) * r t ω) atTop (fun _ => 0) ∧
    Tendsto (fun t => P {ω | ¬ ((∀ i, 0 < β' t ω i) ∧ ∀ y : ι → ℝ, (∀ i, 0 < y i) →
      dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) ≤
        dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b y + r t ω)})
      atTop (𝓝 0)

/-- [Boundedness in probability under the law of the data](hyp:h) gives [boundedness under the joint
law of data and weights](goal). -/
theorem boundedInProbability_jointLaw_fst {E : Type*} [NormedAddCommGroup E]
    [IsProbabilityMeasure P] [∀ t, IsProbabilityMeasure (Q t)] {U : ℕ → Ω → E}
    (h : BoundedInProbability P U) : BoundedInProbability (jointLaw P Q) fun t q => U t q.1 := by
  intro δ hδ
  obtain ⟨K, hK, h1⟩ := h δ hδ
  exact ⟨K, hK, h1.mono fun t ht => (jointLaw_fst_le {ω | K < ‖U t ω‖}).trans ht⟩

variable [DecidableEq ι]

omit [Nonempty ι] in
/-- With [a positive definite Hessian](hyp:hH), [the unconstrained quadratic program has the
solution `-H⁻¹ g`](goal). -/
theorem coneArgmin_empty_empty {H : Matrix ι ι ℝ} (hH : H.PosDef) (g : ι → ℝ) :
    coneArgmin H ∅ ∅ g = -(H⁻¹ *ᵥ g) := by
  rw [coneArgmin_empty_right hH, Matrix.moorePenrose_coordProj
    (Matrix.isUnit_projected fun z hz _ =>
    quad_pos hH hz), Set.compl_empty, Matrix.projInv_univ]

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitLFM μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)

include hθ hv hb h hc

/-- [The sampling error of the Fisher multipliers is `-𝓗⁻¹` times the scaled average gradient, up to
a term that tends to zero in probability](goal). -/
theorem tendstoInMeasure_fisher_add (h' : IsFisherSequence P v b θ β' x') :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) + (hessianMatrix μ v b β)⁻¹ *ᵥ
      scaledGrad μ v β (firstItems (θ · ω) t)) atTop fun _ => 0 := by
  have h1 := h.isAsymptoticallyLinear hθ hv hb hc h'
  refine h1.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine .of_forall fun ω => ?_
  simp only
  rw [scaledGrad_eq_sum ht, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [influence, Matrix.projInv_univ, sum_neg_distrib, smul_neg, sub_neg_eq_add]

/-- [The expansion of the equilibrium multipliers holds for approximate minimizers](goal) of the
sampled dual objective, [with an error `o_p(1/t)`](hyp:hsol'). -/
theorem tendstoInMeasure_approx_fisher_add (hsol' : SolvesSample P v θ b β') :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β) + (hessianMatrix μ v b β)⁻¹ *ᵥ
      scaledGrad μ v β (firstItems (θ · ω) t)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have hJ : ∀ i ∈ (Set.univ : Set ι), ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i := fun i _ => by
    rw [(h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc, h.utility_eq_div i]
  obtain ⟨r, hr, hr1⟩ := hsol'
  have hG := boundedInProbability_scaledGrad (β := β) hθ hv
  -- the local objective, as a market with unit weights
  have hloc : ∀ᶠ t : ℕ in atTop, ∀ (ω : Ω) (z : ι → ℝ),
      weightedLocal v b β (fun _ => 1) (firstItems (θ · ω) t) z =
        localDual (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β (√(t : ℝ))⁻¹ z +
          scaledGrad μ v β (firstItems (θ · ω) t) ⬝ᵥ z := by
    filter_upwards [eventually_gt_atTop 0] with t ht ω z
    have h1 := dualObjective_sample_eq hJ ht (firstItems (θ · ω) t) (z := z)
      fun i hi => absurd trivial hi
    have h2 : (t : ℝ) * ((√(t : ℝ))⁻¹) ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg t),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht.ne')]
    rw [weightedLocal, weightedDual_one, weightedDual_one, h1, add_sub_cancel_left, ← mul_assoc, h2,
      one_mul]
    rfl
  have h1 : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have h2 : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := (eventually_gt_atTop 0).mono fun t ht =>
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht))
  have h3 : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * ((√(t : ℝ))⁻¹) ^ 2 :=
    (eventually_gt_atTop 0).mono fun t ht => by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg t),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ht.ne')]
  have hZ : ∀ z : ℕ → Ω → ι → ℝ, BoundedInProbability P z →
      TendstoInMeasure P (fun t ω => weightedLocal v b β (fun _ => 1) (firstItems (θ · ω) t)
        (z t ω) - coneQuad (hessianMatrix μ v b β) (scaledGrad μ v β (firstItems (θ · ω) t))
          (z t ω)) atTop fun _ => 0 := fun z hz => by
    refine (tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc h1 h2 one_pos h3 hz).congr' ?_
      .rfl
    filter_upwards [hloc] with t ht
    refine .of_forall fun ω => ?_
    beta_reduce
    rw [ht, coneQuad, dualHessian_eq_dotProduct]
    ring
  have e1 : ∀ᶠ t : ℕ in atTop, ∀ y : ι → ℝ,
      β + (√(t : ℝ))⁻¹ • √(t : ℝ) • (y - β) = y := by
    filter_upwards [eventually_gt_atTop 0] with t ht y
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne', one_smul,
      add_sub_cancel]
  have hy : BoundedInProbability P fun t ω => √(t : ℝ) • (β' t ω - β) := by
    refine boundedInProbability_of_expansion hH hG hZ (r := fun (t : ℕ) ω => |(t : ℝ) * r t ω|)
      ?_ ?_
    · have := tendstoInMeasure_comp hr (g := fun y => |y|) (by fun_prop)
      simpa using this
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr1
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [e1] with t ht
      refine measure_mono fun ω hω h4 => hω ?_
      refine fun s hs hs1 => weightedLocal_smul_le (fun _ => zero_le_one) hb hβ _
        (by rw [ht]; exact h4.1) ?_ s hs hs1
      have h5 := mul_le_mul_of_nonneg_left (h4.2 β hβ) (Nat.cast_nonneg (α := ℝ) t)
      rw [weightedLocal, ht, mul_sub, weightedDual_one, weightedDual_one]
      linarith
  have hA := hG.comp_continuous (continuous_coneArgmin hH ∅ ∅)
  have hpos : Tendsto (fun t : ℕ => P {ω | ¬ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ •
      coneArgmin (hessianMatrix μ v b β) ∅ ∅ (scaledGrad μ v β (firstItems (θ · ω) t))) i}) atTop
      (𝓝 0) := by
    obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ β univ_nonempty
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp (hA.tendstoInMeasure_smul h1) (β i₀) (hβ i₀))
      (fun _ => zero_le) fun t => measure_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra hcon
    rw [not_le, dist_zero_right] at hcon
    refine hω fun i => ?_
    have h4 := (abs_lt.mp ((norm_le_pi_norm _ i).trans_lt hcon)).1
    have h5 := hi₀ i (mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h4 ⊢
    linarith
  have key := tendstoInMeasure_sub_coneArgmin_of_expansion hH (hZ _ hy) (hZ _ hA) hr ?_
  · refine key.congr_left fun t => .of_forall fun ω => ?_
    simp only [coneArgmin_empty_empty hH, sub_neg_eq_add]
  have h4 := hr1.add hpos
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [e1] with t ht
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨-, k2⟩, k3⟩ := hcon
  refine hω ⟨⟨fun i hi => absurd hi (Set.notMem_empty i), fun i hi =>
    absurd hi (Set.notMem_empty i)⟩, ?_⟩
  have k5 := mul_le_mul_of_nonneg_left (k2 _ k3) (Nat.cast_nonneg (α := ℝ) t)
  simp only [weightedLocal, ht, weightedDual_one]
  linarith

variable [∀ t, IsProbabilityMeasure (Q t)] (hQ : IsExchangeableWeights Q c)
  (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)

include hQ hQp hp

/-- **The expansion of the bootstrap multipliers.** For [approximate minimizers of the weighted dual
objective](hyp:hsol), [`√t (β^b - β)` is the solution of the unconstrained quadratic program with
the gradient of the reweighted market, up to a term that tends to zero in probability](goal). -/
theorem tendstoInMeasure_weighted_sub_coneArgmin (hsol : SolvesWeighted P Q v θ b βb) :
    TendstoInMeasure (jointLaw P Q) (fun (t : ℕ) q => √(t : ℝ) • (βb t q.1 (q.2 t) - β) -
      coneArgmin (hessianMatrix μ v b β) ∅ ∅
        (weightedGrad μ v β (q.2 t) (firstItems (θ · q.1) t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have : IsProbabilityMeasure (jointLaw P Q) := by unfold jointLaw; infer_instance
  have hβ := h.beta_pos
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have hJ : ∀ i ∈ (Set.univ : Set ι), ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i := fun i _ => by
    rw [(h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc, h.utility_eq_div i]
  obtain ⟨r, hr, hr1⟩ := hsol
  -- the gradient of the reweighted market is bounded in probability
  have hG : BoundedInProbability (jointLaw P Q) fun t q =>
      weightedGrad μ v β (q.2 t) (firstItems (θ · q.1) t) := by
    have h1 := boundedInProbability_jointLaw_fst (Q := Q)
      (boundedInProbability_scaledGrad (β := β) hθ hv)
    have h2 := (condLawTendsto_weightedSum_topBidGrad hθ hv β hQ hQp hp).boundedInProbability
      (.of_forall fun t => ((WithLp.measurable_toLp 2 _).comp (measurable_weightedSum_comp hθ
        (fun i => measurable_topBidGrad hv β i) t)).aemeasurable)
    exact h1.add (h2.comp_continuous (PiLp.continuous_ofLp 2 _))
  have hZ : ∀ z : ℕ → Ω × (∀ t : ℕ, Fin t → ℝ) → ι → ℝ, BoundedInProbability (jointLaw P Q) z →
      TendstoInMeasure (jointLaw P Q) (fun t q => weightedLocal v b β (q.2 t)
        (firstItems (θ · q.1) t) (z t q) - coneQuad (hessianMatrix μ v b β)
          (weightedGrad μ v β (q.2 t) (firstItems (θ · q.1) t)) (z t q)) atTop fun _ => 0 :=
    fun z hz => tendstoInMeasure_weightedLocal_eval hθ hv hQ hQp hp hβ hc hJ hz
      fun _ _ i hi => absurd trivial hi
  -- the local parametrization
  have e1 : ∀ᶠ t : ℕ in atTop, ∀ y : ι → ℝ,
      β + (√(t : ℝ))⁻¹ • √(t : ℝ) • (y - β) = y := by
    filter_upwards [eventually_gt_atTop 0] with t ht y
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne', one_smul,
      add_sub_cancel]
  -- nonnegative weights, almost surely
  have hW : ∀ t, jointLaw P Q {q | ¬ ∀ τ, 0 ≤ q.2 t τ} = 0 := fun t =>
    ae_iff.mp ((measurePreserving_snd.comp (measurePreserving_jointLaw t)).quasiMeasurePreserving.ae
      (hQ.nonneg t))
  have hy : BoundedInProbability (jointLaw P Q) fun t q => √(t : ℝ) • (βb t q.1 (q.2 t) - β) := by
    refine boundedInProbability_of_expansion hH hG hZ
      (r := fun (t : ℕ) q => |(t : ℝ) * r t q.1 (q.2 t)|) ?_ ?_
    · have := tendstoInMeasure_comp hr (g := fun y => |y|) (by fun_prop)
      simpa using this
    · have h6 := hr1.add (tendsto_const_nhds.congr fun t => (hW t).symm)
      rw [add_zero] at h6
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [e1] with t ht
      refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
      refine hq fun s hs hs1 => weightedLocal_smul_le h3 hb hβ _ (by rw [ht]; exact h1) ?_ s hs hs1
      have h4 := h2 β hβ
      rw [weightedLocal, ht, mul_sub]
      have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) t)
      linarith
  have hA := hG.comp_continuous (continuous_coneArgmin hH ∅ ∅)
  refine tendstoInMeasure_sub_coneArgmin_of_expansion hH (hZ _ hy) (hZ _ hA) hr ?_
  -- the solution of the quadratic program gives positive multipliers
  have hpos : Tendsto (fun t : ℕ => jointLaw P Q {q | ¬ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ •
      coneArgmin (hessianMatrix μ v b β) ∅ ∅
        (weightedGrad μ v β (q.2 t) (firstItems (θ · q.1) t))) i}) atTop (𝓝 0) := by
    have h1 := hA.tendstoInMeasure_smul (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop)
    obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ β univ_nonempty
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp h1 (β i₀) (hβ i₀)) (fun _ => zero_le) fun t =>
        measure_mono fun q hq => ?_
    rw [Set.mem_ofPred_eq] at hq ⊢
    by_contra hcon
    rw [not_le, dist_zero_right] at hcon
    refine hq fun i => ?_
    have h2 := (abs_lt.mp ((norm_le_pi_norm _ i).trans_lt hcon)).1
    have h3 := hi₀ i (mem_univ i)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h2 ⊢
    linarith
  have h1 := hr1.add hpos
  rw [add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [e1] with t ht
  refine (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨-, h2⟩, h3⟩ := hcon
  refine hq ⟨⟨fun i hi => absurd hi (Set.notMem_empty i), fun i hi =>
    absurd hi (Set.notMem_empty i)⟩, ?_⟩
  have h5 := mul_le_mul_of_nonneg_left (h2 _ h3) (Nat.cast_nonneg (α := ℝ) t)
  simp only [weightedLocal, ht]
  linarith

/-- **Theorem 1 from the expansion of the multipliers.** The conclusion of Theorem 1 holds for [any
multipliers `β'` with the linear expansion of the equilibrium multipliers](hyp:hexp): [`√t (β^b -
β')` converges, conditionally on the data, to `c · J_LFM`](goal). -/
theorem exchangeable_bootstrap_of_expansion (hexp : TendstoInMeasure P (fun (t : ℕ) ω =>
      √(t : ℝ) • (β' t ω - β) + (hessianMatrix μ v b β)⁻¹ *ᵥ
        scaledGrad μ v β (firstItems (θ · ω) t)) atTop fun _ => 0)
    (hbm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t)) (hsol : SolvesWeighted P Q v θ b βb) :
    CondLawTendsto P Q (fun t ω W => √(t : ℝ) • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  rw [limitLawLFM_eq hv hb hβ hc, ← map_coneArgmin_smul hH (posSemidef_limitWinCov hv β) hQ.pos]
  have hcont : Continuous fun g : EuclideanSpace ℝ ι =>
      coneArgmin (hessianMatrix μ v b β) ∅ ∅ (WithLp.ofLp g) :=
    (continuous_coneArgmin hH ∅ ∅).comp (PiLp.continuous_ofLp 2 _)
  have hm : ∀ t ω, Measurable fun W : Fin t → ℝ => (WithLp.toLp 2 fun i => weightedSum W
      fun τ : Fin t => topBidGrad β (v · (θ τ ω)) i : EuclideanSpace ℝ ι) := fun t ω =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => measurable_weightedSum _)
  refine ((condLawTendsto_weightedSum_topBidGrad hθ hv β hQ hQp hp).comp_continuous
    (fun t => .of_forall fun ω => (hm t ω).aemeasurable) hcont).of_tendstoInMeasure_sub
    (fun t => .of_forall fun ω => (hcont.measurable.comp (hm t ω)).aemeasurable)
    (fun t => (hbm t).mono fun ω hω => ?_) ?_
  · have h1 : AEMeasurable (fun W => βb t ω W - β' t ω) (Q t) := hω.sub aemeasurable_const
    exact h1.const_smul √(t : ℝ)
  have h1 := tendstoInMeasure_weighted_sub_coneArgmin hθ hv hb h hc hQ hQp hp hsol
  have h2 := tendstoInMeasure_jointLaw_fst (Q := Q) hexp
  have h3 := h1.sub h2
  rw [show (fun _ : Ω × (∀ t : ℕ, Fin t → ℝ) => (0 : ι → ℝ) - 0) = fun _ => 0 by simp] at h3
  refine h3.congr_left fun t => .of_forall fun q => ?_
  simp only [coneArgmin_empty_empty hH, weightedGrad, firstItems, Matrix.mulVec_add, smul_sub]
  abel

/-- **Theorem 1.** In a linear Fisher market with [a smooth objective](hyp:hc), let [`β^γ` be the
equilibrium multipliers of the sampled markets](hyp:h'), and let [`β^b` minimize the dual objective
of the market with exchangeable weights](hyp:hQ,hsol), up to an error `o(1/t)`. Then [`√t (β^b -
β^γ)` converges, conditionally on the data, to `c · J_LFM`](goal). The [moment of order above two of
the weights is bounded over `t`](hyp:hQp,hp), and [`β^b` is measurable in the weights](hyp:hbm). -/
theorem exchangeable_bootstrap (h' : IsFisherSequence P v b θ β' x')
    (hbm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t)) (hsol : SolvesWeighted P Q v θ b βb) :
    CondLawTendsto P Q (fun t ω W => √(t : ℝ) • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) := by
  exact exchangeable_bootstrap_of_expansion hθ hv hb h hc hQ hQp hp
    (tendstoInMeasure_fisher_add hθ hv hb h hc h') hbm hsol

/-- **Theorem 1 for an approximate equilibrium.** The conclusion of Theorem 1 holds when [`β^γ`
only minimizes the dual objective of the sampled market up to an error `o_p(1/t)`](hyp:hsol'), as
the paper remarks after the theorem. -/
theorem exchangeable_bootstrap_approx (hsol' : SolvesSample P v θ b β')
    (hbm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t)) (hsol : SolvesWeighted P Q v θ b βb) :
    CondLawTendsto P Q (fun t ω W => √(t : ℝ) • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) :=
  exchangeable_bootstrap_of_expansion hθ hv hb h hc hQ hQp hp
    (tendstoInMeasure_approx_fisher_add hθ hv hb h hc hsol') hbm hsol

end Bootstrap

/-- **Theorem 1 in a market with one buyer.** The buyer has value `2 u` for `u` uniform on `[0, 1]`
and budget `1`. With multinomial weights, `β^b` is the inverse of the weighted mean value, and [`√t
(β^b - β^γ)` converges, conditionally on the data, to a normal law with variance `1/3`](goal). -/
theorem oneBuyer_exchangeable_witness : ∃ β' x',
    IsFisherSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
    CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => √(t : ℝ) •
        ((fun _ => (weightedMean (rampValue ()) s W)⁻¹) - β' t s))
      ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => -(1 * z)) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have := hθ.isProbabilityMeasure
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  obtain ⟨-, h', -, -⟩ := oneBuyer_limit_witness
  have hL := rampMarket_isLimitLFM one_pos
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue (fun _ => 1) 2
  refine ⟨_, _, h', ?_⟩
  -- the weighted mean is positive, almost surely
  have h1 : ∀ᵐ s ∂unitItems, ∀ τ : ℕ, 0 < rampValue () (s τ) := ae_all_iff.mpr fun τ => by
    have h2 : ∀ᵐ u ∂unitSupply, 0 < rampValue () u := by
      have h3 : ∀ᵐ u : ℝ ∂volume.restrict (Set.Icc 0 1), u ≠ 0 :=
        ae_restrict_of_ae (Measure.ae_ne volume 0)
      filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with u h4 h5
      have h6 : 0 < u := lt_of_le_of_ne h5.1 h4.symm
      simp [rampValue, stepValue, h6]
    exact (⟨hθ.measurable τ, hθ.law τ⟩ : MeasurePreserving (fun s : ℕ → ℝ => s τ) unitItems
      unitSupply).quasiMeasurePreserving.ae h2
  have h2 : ∀ᶠ t : ℕ in atTop, jointLaw unitItems multinomialWeights
      {q | ¬ 0 < weightedMean (rampValue ()) q.1 (q.2 t)} = 0 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h3 := (measurePreserving_snd.comp (measurePreserving_jointLaw (P := unitItems)
      (Q := multinomialWeights) t)).quasiMeasurePreserving.ae ((hQ.nonneg t).and (hQ.sum_eq t))
    have h4 := (measurePreserving_fst_jointLaw (P := unitItems)
      (Q := multinomialWeights)).quasiMeasurePreserving.ae h1
    refine ae_iff.mp ?_
    filter_upwards [h3, h4] with q h5 h6
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    refine mul_pos (inv_pos.mpr ht') (sum_pos' (fun τ _ => mul_nonneg (h5.1 τ) (h6 τ).le) ?_)
    by_contra hcon
    have h7 : ∀ τ, q.2 t τ = 0 := fun τ => by
      by_contra h8
      exact hcon ⟨τ, mem_univ τ, mul_pos (lt_of_le_of_ne (h5.1 τ) (Ne.symm h8)) (h6 τ)⟩
    have h8 : ∑ τ, q.2 t τ = (t : ℝ) := h5.2
    rw [sum_eq_zero fun τ _ => h7 τ] at h8
    exact ht'.ne h8
  have key := exchangeable_bootstrap (βb := fun t s W _ => (weightedMean (rampValue ()) s W)⁻¹)
    hθ hv hb hL hc hQ hQp (by norm_num) h' (fun t => .of_forall fun s =>
      (Measurable.of_eval fun _ => ((measurable_weightedMean (hv.measurable ()) t).comp
        measurable_prodMk_left).inv).aemeasurable)
    ⟨fun _ _ _ => 0, by
      simp only [mul_zero]; exact MeasureTheory.tendstoInMeasure_const _, ?_⟩
  · simpa only [one_smul, Measure.map_id', limitLawLFM_ramp one_pos] using key
  · refine tendsto_const_nhds.congr' (h2.mono fun t ht =>
      (measure_mono_null (fun q hq => ?_) ht).symm)
    rw [Set.mem_ofPred_eq] at hq ⊢
    refine fun hm => hq ⟨fun _ => inv_pos.mpr hm, fun y hy => ?_⟩
    have h3 : ∀ y : Unit → ℝ, weightedDual (q.2 t) (sampleValue rampValue (firstItems q.1 t))
        (fun _ => 1) y = y () * weightedMean (rampValue ()) q.1 (q.2 t) - Real.log (y ()) :=
      fun y => by
        have h : ∀ τ : Fin t, q.2 t τ * (y () * rampValue () (q.1 τ)) =
          y () * (q.2 t τ * rampValue () (q.1 τ)) := fun τ => by ring
        rw [weightedDual]
        simp only [oneBuyer_topBid, sampleValue, firstItems, weightedMean, univ_unique,
          sum_singleton, one_mul, h, ← mul_sum]
        ring_nf
    have h4 := Real.log_le_sub_one_of_pos (mul_pos (hy ()) hm)
    rw [Real.log_mul (hy ()).ne' hm.ne'] at h4
    simp only [add_zero]
    refine (h3 _).trans_le (le_of_le_of_eq ?_ (h3 y).symm)
    rw [inv_mul_cancel₀ hm.ne', Real.log_inv]
    linarith

end ExperimentLib.LiaoKroerBootstrap
