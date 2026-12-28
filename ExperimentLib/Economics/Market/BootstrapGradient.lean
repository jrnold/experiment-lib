module

public import ExperimentLib.Economics.Market.MarketCovariance
public import ExperimentLib.Economics.Market.MarketCLT
public import ExperimentLib.Economics.Market.SubgradientAverages
public import ExperimentLib.Statistics.Resampling.ExchangeableVariance

/-!
# The bootstrap gradient of the dual objective

The bootstrap gradient `G^b = √t (P^b - P_t) D(·, β^γ)` of a sampled market is a weighted sum of
subgradients at the sampled multipliers. Given the data it is asymptotically normal, with the
covariance of the gradient at the population multipliers.

## Main definitions

* `bootGrad b β g W`: the bootstrap gradient for subgradients `g` of the highest bids.

## Main results

* `IsIIDSample.ae_tendsto_dataVar`: sample variances converge.
* `condLawTendsto_weightedSum_topBidGrad`: the conditional limit at the population multipliers.
* `tendstoInMeasure_bootGrad_sub`: estimating the multipliers does not matter.
* `condLawTendsto_bootGrad`: the conditional limit of the bootstrap gradient.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Appendix C.
-/

@[expose] public section

open ExperimentLib.Statistics.Asymptotics ExperimentLib.Statistics.Resampling Finset MeasureTheory
  ProbabilityTheory Filter Topology
open scoped Matrix BoundedContinuousFunction

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {θ : ℕ → Ω → Θ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}

omit [Nonempty ι] in
/-- [The covariance of the gradient of the highest bid is positive semidefinite](goal). -/
theorem posSemidef_limitWinCov [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    (limitWinCov μ v β).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i k; simp only [limitWinCov, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact integral_congr_ae (.of_forall fun ξ => mul_comm _ _)) fun z => ?_
  have h1 := integral_dotProduct_mul_dotProduct (ν := μ)
    (fun i k => integrable_centered_mul (β := β) hv i k) z z
  have h2 : star z ⬝ᵥ limitWinCov μ v β *ᵥ z = bilin (limitWinCov μ v β) z z := by
    simp only [bilin, dotProduct, Matrix.mulVec, mul_sum, star_trivial]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h3 : bilin (limitWinCov μ v β) z z = _ := h1.symm
  rw [h2, h3]
  exact integral_nonneg fun ξ => mul_self_nonneg _

omit [Nonempty ι] in
/-- [The variance of a linear function of the gradient is the quadratic form of the
covariance](goal). -/
theorem variance_dotProduct_topBidGrad [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (β a : ι → ℝ) : Var[fun ξ => a ⬝ᵥ topBidGrad β (v · ξ); μ] = a ⬝ᵥ limitWinCov μ v β *ᵥ a := by
  have hi : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i) μ := fun i =>
    (memLp_topBidGrad hv i).integrable one_le_two
  have hmem : MemLp (fun ξ => a ⬝ᵥ topBidGrad β (v · ξ)) 2 μ :=
    memLp_finsetSum _ fun i _ => (memLp_topBidGrad hv i).const_mul _
  have h1 := integral_dotProduct_mul_dotProduct (ν := μ)
    (fun i k => integrable_centered_mul (β := β) hv i k) a a
  have h2 : ∫ ξ, a ⬝ᵥ topBidGrad β (v · ξ) ∂μ = ∑ i, a i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  have h3 : a ⬝ᵥ limitWinCov μ v β *ᵥ a = ∑ i, ∑ k, a i * a k * limitWinCov μ v β i k := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [variance_eq_integral hmem.aestronglyMeasurable.aemeasurable, h3]
  refine Eq.trans (integral_congr_ae (.of_forall fun ξ => ?_)) h1
  have h4 : a ⬝ᵥ (fun i => topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ) =
      a ⬝ᵥ topBidGrad β (v · ξ) - ∫ ξ, a ⬝ᵥ topBidGrad β (v · ξ) ∂μ := by
    rw [h2]
    simp only [dotProduct, mul_sub, sum_sub_distrib]
  simp only [pow_two]
  rw [← h4]

/-- [A sample variance converges when the averages of the data and of their squares do](goal). -/
theorem tendsto_dataVar {x : ∀ t : ℕ, Fin t → ℝ} {m s : ℝ}
    (h1 : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ τ, x t τ) atTop (𝓝 m))
    (h2 : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * ∑ τ, x t τ ^ 2) atTop (𝓝 s)) :
    Tendsto (fun t => dataVar (x t)) atTop (𝓝 (s - m ^ 2)) := by
  refine (h2.sub (h1.pow 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h0 : (t : ℝ) ≠ 0 := by positivity
  simp only [dataVar, dataMean]
  set m := (t : ℝ)⁻¹ * ∑ τ, x t τ with hm
  have h4 : ∑ τ, x t τ = t * m := by rw [hm, mul_inv_cancel_left₀ h0]
  have h5 : ∑ τ, (x t τ - m) ^ 2 = ∑ τ, x t τ ^ 2 - 2 * m * ∑ τ, x t τ + t * m ^ 2 := by
    have : (t : ℝ) * m ^ 2 = ∑ _τ : Fin t, m ^ 2 := by simp
    rw [mul_sum, ← sum_sub_distrib, this, ← sum_add_distrib]
    exact sum_congr rfl fun τ _ => by ring
  rw [h5, h4]
  field_simp
  ring

omit [Nonempty ι] in
/-- For almost all data, [the sample variances of all linear functions of the gradient converge at
once](goal). -/
theorem IsIIDSample.ae_tendsto_dataVar_topBidGrad (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ a : ι → ℝ, Tendsto (fun t => dataVar fun τ : Fin t =>
      a ⬝ᵥ topBidGrad β (v · (θ τ ω))) atTop (𝓝 (a ⬝ᵥ limitWinCov μ v β *ᵥ a)) := by
  have := hθ.isProbabilityMeasure'
  have hi : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i) μ := fun i =>
    (memLp_topBidGrad hv i).integrable one_le_two
  have hii : ∀ i k, Integrable (fun ξ => topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k) μ :=
    fun i k => (memLp_topBidGrad hv i).integrable_mul (memLp_topBidGrad hv k)
  filter_upwards [ae_all_iff.mpr fun i => hθ.ae_tendsto_average (hi i), ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun k => hθ.ae_tendsto_average (hii i k)] with ω h1 h2 a
  have hmem : MemLp (fun ξ => a ⬝ᵥ topBidGrad β (v · ξ)) 2 μ :=
    memLp_finsetSum _ fun i _ => (memLp_topBidGrad hv i).const_mul _
  rw [← variance_dotProduct_topBidGrad hv, variance_eq_sub hmem]
  refine tendsto_dataVar ?_ ?_
  · have e : ∫ ξ, a ⬝ᵥ topBidGrad β (v · ξ) ∂μ = ∑ i, a i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
      simp only [dotProduct]
      rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
      exact sum_congr rfl fun i _ => integral_const_mul _ _
    rw [e]
    refine (tendsto_finsetSum _ fun i _ => (h1 i).const_mul (a i)).congr fun t => ?_
    simp only [dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun i _ => by ring
  · have e0 : ∀ ξ, (a ⬝ᵥ topBidGrad β (v · ξ)) ^ 2 =
        ∑ i, ∑ k, a i * a k * (topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k) := fun ξ => by
      rw [pow_two, dotProduct, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    have e : ∫ ξ, ((fun ξ => a ⬝ᵥ topBidGrad β (v · ξ)) ^ 2) ξ ∂μ = ∑ i, ∑ k, a i * a k *
        ∫ ξ, topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k ∂μ := by
      simp only [Pi.pow_apply, e0]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hii i k).const_mul _]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => (hii i k).const_mul _]
      exact sum_congr rfl fun k _ => integral_const_mul _ _
    rw [e]
    refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      (h2 i k).const_mul (a i * a k)).congr fun t => ?_
    simp only [e0, mul_sum]
    rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun k _ => by ring

omit [Fintype ι] [Nonempty ι] in
theorem measurable_weightedSum_comp (hθ : IsIIDSample P μ θ) {f : Θ → ι → ℝ}
    (hf : ∀ i, Measurable fun ξ => f ξ i) (t : ℕ) :
    Measurable fun q : Ω × (Fin t → ℝ) => fun i => weightedSum q.2 fun τ : Fin t =>
      f (θ τ q.1) i :=
  Measurable.of_eval fun i => (measurable_weightedSum_uncurry t).comp
    ((Measurable.of_eval fun τ : Fin t =>
      (hf i).comp ((hθ.measurable τ).comp measurable_fst)).prodMk measurable_snd)

omit [Nonempty ι] in
/-- **The bootstrap gradient at the population multipliers.** For [independent items](hyp:hθ) and
[exchangeable weights](hyp:hQ) with [moments of an order above two bounded over the sample
size](hyp:hQp,hp), [`√t (P^b - P_t) μ*` converges, given the data, to `N(0, c² Cov μ*)`, in
probability](goal). -/
theorem condLawTendsto_weightedSum_topBidGrad [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (β : ι → ℝ) (hQ : IsExchangeableWeights Q c)
    (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) :
    CondLawTendsto P Q (fun t ω W => (WithLp.toLp 2 fun i => weightedSum W fun τ : Fin t =>
      topBidGrad β (v · (θ τ ω)) i : EuclideanSpace ℝ ι))
      (multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have := hQ.prob
  refine condLawTendsto_of_ae (fun t => (WithLp.measurable_toLp 2 _).comp
    (measurable_weightedSum_comp hθ (measurable_topBidGrad hv β) t)) ?_
  filter_upwards [hθ.ae_tendsto_dataVar_topBidGrad hv β] with ω hω f
  exact hQ.tendsto_integral_multivariate hQp hp (M := V) (posSemidef_limitWinCov hv β)
    (fun t τ i => abs_topBidGrad_le hv β i _) hω f

/-! ### Subgradients at the sampled multipliers -/

/-- [`g t ω τ` is a subgradient of the highest bid for item `τ` at the multipliers `β' t ω`](goal).
-/
def IsSubgradientArray (P : Measure Ω) (v : ι → Θ → ℝ) (θ : ℕ → Ω → Θ) (β' : ℕ → Ω → ι → ℝ)
    (g : ∀ t : ℕ, Ω → Fin t → ι → ℝ) : Prop :=
  ∀ t, ∀ᵐ ω ∂P, ∀ τ : Fin t, IsTopBidSubgradient (β' t ω) (v · (θ τ ω)) (g t ω τ)

/-- The [bootstrap gradient `G^b = √t (P^b - P_t) D(·, β)`](goal), where `D = g - b / β` is a
subgradient of the dual objective of an item. -/
noncomputable def bootGrad (b β : ι → ℝ) {t : ℕ} (g : Fin t → ι → ℝ) (W : Fin t → ℝ) (i : ι) : ℝ :=
  √(t : ℝ) * ((t : ℝ)⁻¹ * ∑ τ, W τ * (g τ i - b i / β i) - (t : ℝ)⁻¹ * ∑ τ, (g τ i - b i / β i))

omit [Fintype ι] [Nonempty ι] in
theorem measurable_bootGrad (b β : ι → ℝ) {t : ℕ} (g : Fin t → ι → ℝ) :
    Measurable (bootGrad b β g) := by
  unfold bootGrad
  exact Measurable.of_eval fun i => by fun_prop

omit [Fintype ι] [Nonempty ι] in
/-- [The budget terms cancel](goal) when [the weights sum to the sample size](hyp:hW). -/
theorem bootGrad_eq {t : ℕ} (g : Fin t → ι → ℝ) {W : Fin t → ℝ} (hW : ∑ τ, W τ = t) :
    bootGrad b β g W = fun i => weightedSum W (g · i) := by
  funext i
  have e1 : ∑ τ, W τ * (g τ i - b i / β i) - ∑ τ, (g τ i - b i / β i) =
      ∑ τ, (W τ - 1) * g τ i := by
    have e2 : ∑ τ, (W τ - 1) = 0 := by rw [sum_sub_distrib, hW]; simp
    calc _ = ∑ τ, (W τ - 1) * g τ i - (∑ τ, (W τ - 1)) * (b i / β i) := by
          rw [sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun τ _ => by ring
      _ = _ := by rw [e2, zero_mul, sub_zero]
  rw [bootGrad, ← mul_sub, e1, weightedSum, ← mul_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [← div_eq_mul_inv, eq_comm, inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.mpr h0).ne' h0.ne',
      one_mul, Real.mul_self_sqrt h0.le]

/-- **Estimated multipliers do not matter.** Let [items be independent draws](hyp:hθ), [almost no
item be tied at `β`](hyp:h0), and [the sampled multipliers converge to `β` in probability](hyp:hβ').
For [subgradients `g` at the sampled multipliers](hyp:hg) and [exchangeable weights](hyp:hQ) with
[moments of an order above two bounded over the sample size](hyp:hQp,hp), [the bootstrap sums of `g`
and of the gradient at `β` differ by a term that vanishes under the joint law of data and
weights](goal). -/
theorem tendstoInMeasure_weightedSum_sub (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) {β' : ℕ → Ω → ι → ℝ}
    (hβ' : TendstoInMeasure P β' atTop fun _ => β) {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ}
    (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) (i : ι) :
    have := hQ.prob
    TendstoInMeasure (jointLaw P Q) (fun t q => weightedSum (q.2 t) (g t q.1 · i) -
      weightedSum (q.2 t) fun τ : Fin t => topBidGrad β (v · (θ τ q.1)) i) atTop fun _ => 0 := by
  classical
  intro _
  have := hθ.isProbabilityMeasure
  have h1 := hQ.tendstoInMeasure_weightedSum (P := P) hQp hp
    (x := fun t ω τ => g t ω τ i - topBidGrad β (v · (θ τ ω)) i) ?_ ?_
  · refine h1.congr_left fun t => .of_forall fun q => ?_
    simp only [weightedSum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun τ _ => by ring
  · filter_upwards [hgm] with t ht
    refine AEMeasurable.of_eval fun τ => AEMeasurable.sub ?_
      ((measurable_topBidGrad hv β i).comp (hθ.measurable τ)).aemeasurable
    exact (aemeasurable_pi_iff.mp (aemeasurable_pi_iff.mp ht τ) i)
  · have h2 := tendstoInMeasure_const_mul_zero
      (tendstoInMeasure_nearTies hθ hv h0 hβ') ((2 * V) ^ 2)
    refine tendstoInMeasure_of_dist_le (Y := fun _ _ => (0 : ℝ))
      (MeasureTheory.tendstoInMeasure_const _) h2
      fun t => ?_
    filter_upwards [hg t] with ω hω
    have hnn : 0 ≤ (t : ℝ)⁻¹ * ∑ τ, (g t ω τ i - topBidGrad β (v · (θ τ ω)) i) ^ 2 := by positivity
    have key : ∀ τ : Fin t, (g t ω τ i - topBidGrad β (v · (θ τ ω)) i) ^ 2 ≤ (2 * V) ^ 2 *
        if θ τ ω ∈ nearTies v β (2 * V * ‖β' t ω - β‖) then 1 else 0 := fun τ => by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_topBidGrad_le hv (hω τ) i) 2).trans_eq ?_
      split_ifs <;> simp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => key τ)
      (inv_nonneg.mpr (Nat.cast_nonneg t))).trans_eq ?_
    rw [nearTieShare, ← mul_sum]
    ring

/-- **The bootstrap gradient.** Let [items be independent draws](hyp:hθ), [almost no item be tied at
`β`](hyp:h0), and [the sampled multipliers converge to `β` in probability](hyp:hβ'). For
[subgradients `g` at the sampled multipliers](hyp:hg) and [exchangeable weights](hyp:hQ) with
[moments of an order above two bounded over the sample size](hyp:hQp,hp), [`G^b = √t (P^b - P_t)
D(·, β^γ)` converges, given the data, to `N(0, c² Cov ∇F(·, β))`, in probability](goal). -/
theorem condLawTendsto_bootGrad [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) {β' : ℕ → Ω → ι → ℝ}
    (hβ' : TendstoInMeasure P β' atTop fun _ => β) {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ}
    (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) :
    CondLawTendsto P Q (fun t ω W => (WithLp.toLp 2 (bootGrad b (β' t ω) (g t ω) W) :
      EuclideanSpace ℝ ι)) (multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)) := by
  have := hθ.isProbabilityMeasure
  have := hQ.prob
  refine (condLawTendsto_weightedSum_topBidGrad hθ hv β hQ hQp hp).of_tendstoInMeasure_sub
    (fun t => .of_forall fun ω => ((WithLp.measurable_toLp 2 _).comp
      ((measurable_weightedSum_comp hθ (measurable_topBidGrad hv β) t).comp
        measurable_prodMk_left)).aemeasurable)
    (fun t => .of_forall fun ω => ((WithLp.measurable_toLp 2 _).comp
      (measurable_bootGrad b (β' t ω) (g t ω))).aemeasurable) ?_
  have h1 := tendstoInMeasure_pi_iff.mpr fun i =>
    tendstoInMeasure_weightedSum_sub hθ hv h0 hβ' hg hgm hQ hQp hp i
  have h2 := tendstoInMeasure_comp h1 (g := fun x : ι → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ ι))
    (PiLp.continuous_toLp 2 _).continuousAt
  refine (h2.congr_left fun t => ?_).congr_right (.of_forall fun _ => by ext; simp)
  filter_upwards [(measurePreserving_jointLaw (P := P) (Q := Q) t).quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (hQ.sum_eq t))] with q hq
  rw [bootGrad_eq _ hq, ← WithLp.toLp_sub]
  rfl

end ExperimentLib.Economics
