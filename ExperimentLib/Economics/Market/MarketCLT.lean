module

public import ExperimentLib.Economics.Market.FisherExpansion
public import ExperimentLib.Economics.Market.PriceVariance

/-!
# Central limit theorems and confidence intervals for sampled markets

The estimators of a sampled market are asymptotically linear in independent items, so they are
asymptotically normal, and a consistent variance estimator gives an asymptotically exact interval.

## Main definitions

* `multiplierVar`, `revenueVar`: the asymptotic covariance of the multipliers and the asymptotic
  variance of revenue.

## Main results

* `IsLimitFPPE.tendstoInDistribution_pacing`, `IsLimitFPPE.tendstoInDistribution_revenue`:
  Theorem 10.
* `IsLimitFPPE.tendsto_coverage_revenue`: the revenue interval of Equation (26).
* `IsLimitLFM.tendstoInDistribution_multipliers`, `IsLimitLFM.tendstoInDistribution_utility`:
  Theorem 5.
* `IsLimitLFM.tendstoInDistribution_nsw`, `IsLimitLFM.tendsto_coverage_nsw`: Theorems 4 and 7.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Sections 3.2, 3.3, 4.2, and 4.3.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-! ### Measurability of sampled means -/

/-- [The average highest bid of the sample at measurable multipliers is measurable](goal). -/
theorem aemeasurable_meanTopBid_sample (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    {t : ℕ} {B : Ω → ι → ℝ} (hB : AEMeasurable B P) :
    AEMeasurable (fun ω => meanTopBid (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (B ω)) P := by
  have h1 : ∀ ω, meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (B ω) =
      (t : ℝ)⁻¹ * ∑ τ : Fin t, univ.sup' univ_nonempty fun i => B ω i * v i (θ τ ω) := fun ω => by
    rw [meanTopBid, integral_sampleSupply]; rfl
  simp only [h1]
  refine (Finset.aemeasurable_fun_sum _ fun τ _ => ?_).const_mul _
  have h2 : Measurable fun y : ι → ℝ => univ.sup' univ_nonempty fun i => y i := by
    have e : (fun y : ι → ℝ => univ.sup' univ_nonempty fun i => y i) =
        univ.sup' univ_nonempty fun i (y : ι → ℝ) => y i := by
      funext y; rw [Finset.sup'_apply]
    rw [e]
    exact Finset.measurable_sup' _ fun i _ => measurable_pi_apply i
  exact h2.comp_aemeasurable (AEMeasurable.of_eval fun i =>
    ((measurable_pi_apply i).comp_aemeasurable hB).mul
      ((hv.measurable i).comp (hθ.measurable τ)).aemeasurable)

/-! ### Influence functions -/

section Influence

variable [DecidableEq ι]

/-- The [asymptotic covariance `E[D_β D_β']` of the multipliers](goal), for the buyers in `J`. -/
noncomputable def multiplierVar (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (J : Set ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun i k => ∫ ξ, influence μ v b β J ξ i * influence μ v b β J ξ k ∂μ

/-- The [asymptotic variance `E[D_REV²]` of revenue](goal), for the buyers in `J`. -/
noncomputable def revenueVar (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (J : Set ι) : ℝ :=
  ∫ ξ, revenueInfluence μ v b β J ξ ^ 2 ∂μ

theorem measurable_influence (hv : IsBoundedValuation v V) (b β : ι → ℝ) (J : Set ι) :
    Measurable (influence μ v b β J) := by
  refine Measurable.of_eval fun i => ?_
  simp only [influence, Pi.neg_apply, mulVec, dotProduct]
  exact (Finset.measurable_fun_sum _ fun k _ =>
    ((measurable_topBidGrad hv β k).sub_const _).const_mul _).neg

theorem memLp_influence [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (b β : ι → ℝ)
    (J : Set ι) (i : ι) : MemLp (influence μ v b β J · i) 2 μ := by
  simp only [influence, Pi.neg_apply, mulVec, dotProduct]
  exact (memLp_finsetSum _ fun k _ =>
    ((memLp_topBidGrad (β := β) hv k).sub (memLp_const _)).const_mul _).neg

theorem integral_influence [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V) (b β : ι → ℝ)
    (J : Set ι) (i : ι) : ∫ ξ, influence μ v b β J ξ i ∂μ = 0 := by
  have hi : ∀ k, Integrable (fun ξ => topBidGrad β (v · ξ) k) μ := integrable_topBidGrad hv β
  have h1 : ∀ k, Integrable (fun ξ => topBidGrad β (v · ξ) k -
      ∫ ξ', topBidGrad β (v · ξ') k ∂μ) μ := fun k => (hi k).sub (integrable_const _)
  have h2 : ∀ k, ∫ ξ, (topBidGrad β (v · ξ) k - ∫ ξ', topBidGrad β (v · ξ') k ∂μ) ∂μ = 0 :=
    fun k => by rw [integral_sub (hi k) (integrable_const _)]; simp
  simp only [influence, Pi.neg_apply, mulVec, dotProduct]
  rw [integral_neg, integral_finsetSum _ fun k _ => (h1 k).const_mul _]
  simp only [integral_const_mul, h2, mul_zero, sum_const_zero, neg_zero]

theorem measurable_revenueInfluence (hv : IsBoundedValuation v V) (b β : ι → ℝ) (J : Set ι) :
    Measurable (revenueInfluence μ v b β J) :=
  ((measurable_topBid hv β).sub_const _).add (Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp (measurable_influence hv b β J)).const_mul _)

theorem memLp_revenueInfluence [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (b β : ι → ℝ)
    (J : Set ι) : MemLp (revenueInfluence μ v b β J) 2 μ :=
  ((memLp_two_of_bound (measurable_topBid hv β) (abs_topBid_le hv β)).1.sub (memLp_const _)).add
    (memLp_finsetSum _ fun i _ => (memLp_influence hv b β J i).const_mul _)

theorem integral_revenueInfluence [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (b β : ι → ℝ) (J : Set ι) : ∫ ξ, revenueInfluence μ v b β J ξ ∂μ = 0 := by
  have hi : ∀ i, Integrable (influence μ v b β J · i) μ := fun i =>
    (memLp_influence hv b β J i).integrable one_le_two
  have hp := integrable_topBid (μ := μ) hv β
  have h1 : Integrable (fun ξ => topBid β (v · ξ) - meanTopBid μ v β) μ :=
    hp.sub (integrable_const _)
  simp only [revenueInfluence]
  rw [integral_add h1 (integrable_finsetSum _ fun i _ => (hi i).const_mul _),
    integral_sub hp (integrable_const _), integral_finsetSum _ fun i _ => (hi i).const_mul _]
  simp only [integral_const_mul, integral_influence hv, mul_zero, sum_const_zero, integral_const,
    probReal_univ, one_smul, add_zero, meanTopBid, sub_self]

end Influence

/-! ### First-price pacing equilibria -/

theorem IsPacingSequence.aemeasurable (h' : IsPacingSequence P v b θ β' x')
    (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) {t : ℕ}
    (ht : t ≠ 0) : AEMeasurable (β' t) P :=
  have : NeZero t := ⟨ht⟩
  aemeasurable_pacing hθ hv hb ((h' t ht).mono fun ω hω => ⟨x' t ω, hω⟩)

section Pacing

variable [DecidableEq ι] (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i) (h' : IsPacingSequence P v b θ β' x')

include hθ hv hb h hc hs h'

/-- **Theorem 10 of Liao and Kroer, multipliers.** Let [items be independent draws](hyp:hθ), [values
bounded](hyp:hv), [budgets positive](hyp:hb), and [`(β, x)` the limit FPPE](hyp:h), with [the mean
highest bid `C²` at `β` (SMO)](hyp:hc) and [budget left over for every unpaced buyer
(SCS)](hyp:hs). For [the equilibria of the sampled markets](hyp:h'),
[`√t (β^γ - β) ⇒ N(0, E[D_β D_β'])`](goal). -/
theorem IsLimitFPPE.tendstoInDistribution_pacing :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (β' t ω - β))) atTop id
      (fun _ => P) (multivariateGaussian 0 (multiplierVar μ v b β (pacedBuyers β))) :=
  have := hθ.isProbabilityMeasure'
  hθ.tendstoInDistribution_multivariate (h.isAsymptoticallyLinear hθ hv hb hc hs h')
    (fun _ ht => h'.aemeasurable hθ hv hb ht) (measurable_influence hv b β _)
    (memLp_influence hv b β _) (integral_influence hv b β _) fun _ _ => rfl

/-- **Theorem 10 of Liao and Kroer, revenue.** Under the hypotheses of
`IsLimitFPPE.tendstoInDistribution_pacing`, [`√t (REV^γ - REV*) ⇒ N(0, E[D_REV²])`](goal), where
`REV^γ` is the average price of the sampled market. -/
theorem IsLimitFPPE.tendstoInDistribution_revenue :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) * (meanTopBid (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (β' t ω) - meanTopBid μ v β)) atTop id (fun _ => P)
      (gaussianReal 0 (revenueVar μ v b β (pacedBuyers β)).toNNReal) :=
  have := hθ.isProbabilityMeasure'
  hθ.tendstoInDistribution (h.isAsymptoticallyLinear_revenue hθ hv hb hc hs h')
    (fun _ ht => aemeasurable_meanTopBid_sample hθ hv (h'.aemeasurable hθ hv hb ht))
    (measurable_revenueInfluence hv b β _) (memLp_revenueInfluence hv b β _)
    (integral_revenueInfluence hv b β _)

/-- **Equation (26) of Liao and Kroer, the revenue interval.** Let [the asymptotic variance of
revenue be positive](hyp:hpos) and [`σ̂²` a consistent estimator of it](hyp:hvar). For [the `1 -
α/2` standard normal quantile `z`](hyp:hα,hz), [`REV^γ ± z σ̂ / √t` covers `REV*` with probability
tending to `1 - α`](goal). -/
theorem IsLimitFPPE.tendsto_coverage_revenue (hpos : 0 < revenueVar μ v b β (pacedBuyers β))
    {vhat : ℕ → Ω → ℝ}
    (hvar : TendstoInMeasure P vhat atTop fun _ => revenueVar μ v b β (pacedBuyers β))
    {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω | meanTopBid μ v β ∈ Set.Icc
      (meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (β' t ω) -
        z * √(vhat t ω) / √t)
      (meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (β' t ω) +
        z * √(vhat t ω) / √t)}) atTop (𝓝 (1 - α)) := by
  have := hθ.isProbabilityMeasure
  have e := Real.sq_sqrt hpos.le
  refine tendsto_coverage (s := √(revenueVar μ v b β (pacedBuyers β))) (Real.sqrt_pos.mpr hpos)
    ?_ ?_ hα hz
  · rw [e]; exact h.tendstoInDistribution_revenue hθ hv hb hc hs h'
  · rwa [e]

end Pacing

/-! ### Linear Fisher markets -/

section Fisher

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')

include hθ hv hb h h'

/-- **Theorem 5 of Liao and Kroer, multipliers.** Under [smoothness of the dual objective
(SMO)](hyp:hc), [`√t (β^γ - β) ⇒ N(0, 𝓗⁻¹ Ω 𝓗⁻¹)`](goal), with the limit covariance written as
`E[D_β D_β']`. The sampled multipliers are [assumed measurable](hyp:hm), since the sampled market
need not have an equilibrium at every realization. -/
theorem IsLimitLFM.tendstoInDistribution_multipliers [DecidableEq ι]
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hm : ∀ t ≠ 0, AEMeasurable (β' t) P) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (β' t ω - β))) atTop id
      (fun _ => P) (multivariateGaussian 0 (multiplierVar μ v b β Set.univ)) :=
  have := hθ.isProbabilityMeasure'
  hθ.tendstoInDistribution_multivariate (h.isAsymptoticallyLinear hθ hv hb hc h') hm
    (measurable_influence hv b β _) (memLp_influence hv b β _) (integral_influence hv b β _)
    fun _ _ => rfl

/-- **Theorem 5 of Liao and Kroer, utilities.** [The utilities are asymptotically normal, with the
covariance of `b_i / β_i² D_β,i`](goal). -/
theorem IsLimitLFM.tendstoInDistribution_utility [DecidableEq ι]
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hm : ∀ t ≠ 0, AEMeasurable (fun ω => meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω)) P) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) - meanUtility μ v x))) atTop id
      (fun _ => P) (multivariateGaussian 0 (diagonal (fun i => b i / β i ^ 2) *
        multiplierVar μ v b β Set.univ * diagonal fun i => b i / β i ^ 2)) := by
  have := hθ.isProbabilityMeasure'
  have hi := fun i => (measurable_pi_apply i).comp (measurable_influence (μ := μ) hv b β Set.univ)
  refine hθ.tendstoInDistribution_multivariate (h.isAsymptoticallyLinear_utility hθ hv hb hc h') hm
    (F := fun ξ i => -(b i / β i ^ 2) * influence μ v b β Set.univ ξ i)
    (Measurable.of_eval fun i => (hi i).const_mul _)
    (fun i => (memLp_influence hv b β _ i).const_mul _)
    (fun i => by rw [integral_const_mul, integral_influence hv, mul_zero]) fun i k => ?_
  rw [mul_diagonal, diagonal_mul, multiplierVar, Matrix.of_apply, ← integral_const_mul,
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun ξ => by ring)

/-- **Theorem 4 of Liao and Kroer.** [`√t (NSW^γ - NSW*) ⇒ N(0, Var p*)`](goal), without a
smoothness condition. -/
theorem IsLimitLFM.tendstoInDistribution_nsw
    (hm : ∀ t ≠ 0, AEMeasurable (fun ω => ∑ i, b i * Real.log (meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i)) P) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) * (∑ i, b i * Real.log (meanUtility
      (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i) -
        ∑ i, b i * Real.log (meanUtility μ v x i))) atTop id (fun _ => P)
      (gaussianReal 0 Var[fun ξ => topBid β (v · ξ); μ].toNNReal) := by
  have := hθ.isProbabilityMeasure'
  have h1 := hθ.tendstoInDistribution (F := fun ξ => topBid β (v · ξ) - meanTopBid μ v β)
    (h.isAsymptoticallyLinear_nsw hθ hv hb h') hm
    ((measurable_topBid hv β).sub_const _)
    ((memLp_two_of_bound (measurable_topBid hv β) (abs_topBid_le hv β)).1.sub (memLp_const _))
    (by rw [integral_sub (integrable_topBid hv β) (integrable_const _)]; simp [meanTopBid])
  rwa [variance_eq_integral (measurable_topBid hv β).aemeasurable]

/-- **Theorem 7 of Liao and Kroer, the variance estimator.** Let [items be independent
draws](hyp:hθ), [values bounded](hyp:hv), [budgets positive](hyp:hb), and [`(β, x)` the limit
equilibrium](hyp:h). For [the equilibria of the sampled markets](hyp:h'), [the sample variance of
the equilibrium prices converges in probability to the variance of the limit price](goal). No
smoothness is needed. -/
theorem IsLimitLFM.tendstoInMeasure_priceVarHat :
    TendstoInMeasure P (fun t ω => priceVarHat v (firstItems (θ · ω) t) (β' t ω)) atTop
      fun _ => Var[fun ξ => topBid β (v · ξ); μ] :=
  have := hθ.isProbabilityMeasure
  Economics.tendstoInMeasure_priceVarHat hθ hv
    (tendstoInMeasure_of_boundedInProbability (h.boundedInProbability hθ hv hb h'))

/-- **Theorem 7 of Liao and Kroer.** Let [the limit price not be almost surely constant](hyp:hpos).
For [the `1 - α/2` standard normal quantile `z`](hyp:hα,hz), [`NSW^γ ± z σ̂_NSW / √t` covers `NSW*`
with probability tending to `1 - α`](goal), where `σ̂²_NSW` is the sample variance of prices. -/
theorem IsLimitLFM.tendsto_coverage_nsw (hpos : 0 < Var[fun ξ => topBid β (v · ξ); μ])
    (hm : ∀ t ≠ 0, AEMeasurable (fun ω => ∑ i, b i * Real.log (meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t ω) i)) P)
    {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω | ∑ i, b i * Real.log (meanUtility μ v x i) ∈ Set.Icc
      (∑ i, b i * Real.log (meanUtility (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
        (x' t ω) i) - z * √(priceVarHat v (firstItems (θ · ω) t) (β' t ω)) / √t)
      (∑ i, b i * Real.log (meanUtility (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))
        (x' t ω) i) + z * √(priceVarHat v (firstItems (θ · ω) t) (β' t ω)) / √t)})
      atTop (𝓝 (1 - α)) := by
  have := hθ.isProbabilityMeasure
  have e := Real.sq_sqrt hpos.le
  refine tendsto_coverage (s := √Var[fun ξ => topBid β (v · ξ); μ]) (Real.sqrt_pos.mpr hpos)
    ?_ ?_ hα hz
  · rw [e]; exact h.tendstoInDistribution_nsw hθ hv hb h' hm
  · rw [e]
    exact h.tendstoInMeasure_priceVarHat hθ hv hb h'

end Fisher

end ExperimentLib.Economics
