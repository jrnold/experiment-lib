module

public import ExperimentLib.Economics.Market.VarianceEstimation

/-!
# Consistency of the plug-in variance estimators

The set of paced buyers is identified with probability tending to one, because an unpaced buyer has
multiplier exactly one in the sample. Given that set, the estimate of `(𝓗_B)⁺` is a continuous
function of the numerical Hessian, although the Moore–Penrose inverse is not continuous.

## Main results

* `IsLimitFPPE.tendsto_prob_pacedHat`: the paced buyers are identified (Corollary 3).
* `IsLimitFPPE.tendstoInMeasure_pinvHat`: `(P̂ 𝓗̂ P̂)⁺ → (P 𝓗 P)⁺`.
* `IsLimitFPPE.tendstoInMeasure_multiplierVarHat`, `IsLimitFPPE.tendstoInMeasure_revenueVarHat`:
  Theorem 12.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Corollary 3 and Theorem 12.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-- **Corollary 3 of Liao and Kroer.** Let [the mean highest bid be `C²`](hyp:hc) and [unpaced
buyers have budget left over](hyp:hs). For [thresholds `ε t ≥ 0` that tend to zero](hyp:hε0,hε),
[the buyers with `β^γ_i < 1 - ε t` are exactly the paced buyers, with probability tending to
one](goal). The lower bound on the rate of `ε t` in the paper is not needed. -/
theorem IsLimitFPPE.tendsto_prob_pacedHat (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i) (h' : IsPacingSequence P v b θ β' x')
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ᶠ t in atTop, 0 ≤ ε t) :
    Tendsto (fun t => P {ω | pacedHat (β' t ω) (ε t) ≠ pacedBuyers β}) atTop (𝓝 0) := by
  classical
  have key : ∀ i, Tendsto (fun t => P {ω | ¬ (i ∈ pacedHat (β' t ω) (ε t) ↔ i ∈ pacedBuyers β)})
      atTop (𝓝 0) := fun i => by
    by_cases hi : β i < 1
    · -- a paced buyer stays below the threshold
      have h1 := tendsto_prob_notMem (tendstoInMeasure_pi_iff.mp
        (h.tendstoInMeasure_pacing hθ hv hb h') i) (Iio_mem_nhds
          (by linarith : β i < (1 + β i) / 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (.of_forall fun _ => bot_le) ?_
      filter_upwards [hε.eventually_lt_const (by linarith : 0 < (1 - β i) / 2)] with t ht
      refine measure_mono fun ω hω h2 => hω ⟨fun _ => hi, fun _ => ?_⟩
      have h3 : β' t ω i < (1 + β i) / 2 := h2
      change β' t ω i < 1 - ε t
      linarith
    · have h1 : β i = 1 := le_antisymm (h.beta_le_one i) (not_lt.mp hi)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h.tendsto_prob_unpaced hθ hv hb hc h' h1 (hs i h1)) (.of_forall fun _ => bot_le) ?_
      filter_upwards [hε0] with t ht
      refine measure_mono fun ω hω h2 => hω ⟨fun h3 => ?_, fun h3 => absurd h3 hi⟩
      have h4 : β' t ω i < 1 - ε t := h3
      linarith
  have h1 : Tendsto (fun t => ∑ i, P {ω | ¬ (i ∈ pacedHat (β' t ω) (ε t) ↔ i ∈ pacedBuyers β)})
      atTop (𝓝 0) := by simpa using tendsto_finsetSum univ fun i _ => key i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
    fun t => le_trans (measure_mono fun ω hω => ?_) (measure_biUnion_finset_le _ _)
  by_contra hcon
  simp only [Set.mem_iUnion, mem_univ, exists_prop, true_and, not_exists, Set.mem_ofPred_eq,
    not_not] at hcon
  exact hω (Set.ext hcon)

variable [DecidableEq ι]

/-- **Consistency of `(𝓗̂_B)⁺`.** Let `ε₁` be [the step of the numerical Hessian, with `ε₁ → 0` and
`√t ε₁ → ∞`](hyp:h1,h10,h1t), and `ε₂` [the threshold for paced buyers, `0 ≤ ε₂ → 0`](hyp:h2,h20).
Then [`(P̂ 𝓗̂ P̂)⁺ → (P 𝓗 P)⁺`](goal), entry by entry. -/
theorem IsLimitFPPE.tendstoInMeasure_pinvHat (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
    (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
    (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t) (i k : ι) :
    TendstoInMeasure P (fun t ω => pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t) i k)
      atTop fun _ => projInv (pacedBuyers β) (hessianMatrix μ v b β) i k := by
  have := hθ.isProbabilityMeasure'
  set J := pacedBuyers β with hJ
  set H := hessianMatrix μ v b β with hH
  have hunit : IsUnit (coordProj J * H * coordProj J + (1 - coordProj J)) :=
    isUnit_projected_hessian hv hb (h.beta_pos hb) hc J
  have hHat : TendstoInMeasure P (fun t ω => fun i k =>
      hessianHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) i k) atTop fun _ => fun i k => H i k :=
    tendstoInMeasure_pi_iff.mpr fun i => tendstoInMeasure_pi_iff.mpr fun k =>
      h.tendstoInMeasure_hessianHat hθ hv hb hc h' h1 h10 h1t i k
  have hg : ContinuousAt (fun G : ι → ι → ℝ => projInv J (Matrix.of G) i k) fun i k => H i k := by
    have k1 : ContinuousAt (projInv J) H := continuousAt_projInv hunit
    have k2 : Continuous fun G : Matrix ι ι ℝ => G i k := continuous_id.matrix_elem i k
    exact k2.continuousAt.comp k1
  have hU : {G : ι → ι → ℝ | IsUnit (coordProj J * Matrix.of G * coordProj J +
      (1 - coordProj J))} ∈ 𝓝 fun i k => H i k := by
    have k1 : Continuous fun G : Matrix ι ι ℝ =>
        (coordProj J * G * coordProj J + (1 - coordProj J)).det :=
      Continuous.matrix_det (by fun_prop)
    have k2 : {G : Matrix ι ι ℝ | (coordProj J * G * coordProj J + (1 - coordProj J)).det ≠ 0} ∈
        𝓝 H := k1.continuousAt.eventually_ne
      (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hunit))
    filter_upwards [k2] with G hG
    exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG)
  have k3 := tendstoInMeasure_comp hHat hg
  refine tendstoInMeasure_congr_of_tendsto_measure k3 ?_
  have hbad := (h.tendsto_prob_pacedHat hθ hv hb hc hs h' h2 h20).add
    (tendsto_prob_notMem hHat hU)
  rw [add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => bot_le)
    fun t => le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  refine hω ?_
  have k4 : pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t) =
      projInv J (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t)) := by
    rw [pinvHat, hcon.1]
    exact moorePenrose_coordProj hcon.2
  exact congrFun (congrFun k4 i) k

/-- **Theorem 12 of Liao and Kroer, multipliers.** Under the conditions of
`IsLimitFPPE.tendstoInMeasure_pinvHat`, [`Σ̂_β → E[D_β D_β']` in probability](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_multiplierVarHat (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
    (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
    (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t) (i k : ι) :
    TendstoInMeasure P (fun t ω => multiplierVarHat v (firstItems (θ · ω) t) (x' t ω)
      (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t)) i k) atTop fun _ =>
        ∫ ξ, influence μ v b β (pacedBuyers β) ξ i * influence μ v b β (pacedBuyers β) ξ k ∂μ := by
  have := hθ.isProbabilityMeasure'
  rw [integral_influence_mul hv]
  exact h.tendstoInMeasure_multiplierVarHat_of hθ hv hb hc h'
    (h.tendstoInMeasure_pinvHat hθ hv hb hc hs h' h1 h10 h1t h2 h20) i k

/-- **Theorem 12 of Liao and Kroer, revenue.** Under the conditions of
`IsLimitFPPE.tendstoInMeasure_pinvHat`, [`σ̂²_REV → E[D_REV²]` in probability](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_revenueVarHat (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
    (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
    (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t) :
    TendstoInMeasure P (fun t ω => revenueVarHat v (firstItems (θ · ω) t) (β' t ω) (x' t ω)
      (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) atTop fun _ =>
        ∫ ξ, revenueInfluence μ v b β (pacedBuyers β) ξ ^ 2 ∂μ := by
  have := hθ.isProbabilityMeasure'
  rw [integral_revenueInfluence_sq hv (h.beta_pos hb) hc]
  exact h.tendstoInMeasure_revenueVarHat_of hθ hv hb hc h'
    (h.tendstoInMeasure_pinvHat hθ hv hb hc hs h' h1 h10 h1t h2 h20)

end ExperimentLib.Economics
