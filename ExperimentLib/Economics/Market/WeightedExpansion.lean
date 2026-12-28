module

public import ExperimentLib.Economics.Market.BootstrapGradient
public import ExperimentLib.Economics.Market.WeightedSample
public import ExperimentLib.Optimization.ConeQuadratic
public import ExperimentLib.Statistics.Asymptotics.ConvexProcess

/-!
# Local quadratic expansion of a bootstrap market

The dual objective of a sampled market with exchangeable weights has the same local quadratic form
as that of the sampled market. Given the data, the weighted remainder of the linear approximation
is a bootstrap sum of terms that vanish away from ties, so its conditional second moment is small.
Convexity makes the expansion hold at random directions. No empirical process theory is needed.

## Main definitions

* `weightedGrad`: `√t` times the centered weighted average gradient.
* `weightedLocal`: the weighted dual objective at the scale `1 / √t`.

## Main results

* `tendstoInMeasure_weightedSum_bidRemainder`: the bootstrap remainder at a fixed direction.
* `weightedLocal_smul_le`: convexity, for boundedness of minimizers.
* `tendstoInMeasure_weightedLocal_eval`: the expansion at random bounded directions.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Claims 1 to 3.
-/

@[expose] public section

open ExperimentLib.Statistics.Asymptotics ExperimentLib.Statistics.Resampling Finset MeasureTheory
  ProbabilityTheory Filter Topology
open scoped Matrix

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {θ : ℕ → Ω → Θ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}

/-- **The bootstrap remainder at a fixed direction.** Let [items be independent draws](hyp:hθ),
[almost no item be tied at `β`](hyp:h0), and [the weights be exchangeable](hyp:hQ) with [moments of
an order above two bounded over the sample size](hyp:hQp,hp). For [any steps `e → 0`, positive for
large `t`](hyp:he,he0), [`√t (P^b - P_t)` of the remainder of the linear approximation at `β + e h`,
divided by `e`, converges to zero in probability](goal). -/
theorem tendstoInMeasure_weightedSum_bidRemainder (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) (h : ι → ℝ) :
    have := hQ.prob
    TendstoInMeasure (jointLaw P Q) (fun t q => weightedSum (q.2 t) fun τ : Fin t =>
      (e t)⁻¹ * bidRemainder β (e t • h) (v · (θ τ q.1))) atTop fun _ => 0 := by
  classical
  intro _
  have := hθ.isProbabilityMeasure
  refine hQ.tendstoInMeasure_weightedSum (P := P) hQp hp
    (x := fun t ω τ => (e t)⁻¹ * bidRemainder β (e t • h) (v · (θ τ ω))) (.of_forall fun t => ?_) ?_
  · exact AEMeasurable.of_eval fun τ => (((measurable_bidRemainder hv β _).comp
      (hθ.measurable τ)).const_mul _).aemeasurable
  have hβ' : TendstoInMeasure P (fun t (_ : Ω) => β + e t • h) atTop fun _ => β := by
    refine Statistics.Asymptotics.tendstoInMeasure_const ?_
    simpa using tendsto_const_nhds.add (he.smul_const h)
  have h2 := tendstoInMeasure_const_mul_zero (tendstoInMeasure_nearTies hθ hv h0 hβ')
    ((2 * V * ‖h‖) ^ 2)
  refine tendstoInMeasure_of_dist_le' (Y := fun _ _ => (0 : ℝ))
    (MeasureTheory.tendstoInMeasure_const _) h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [he0] with t ht
  rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty (μ := P)]
  refine measure_mono fun ω hω => hω ?_
  have key : ∀ τ : Fin t, ((e t)⁻¹ * bidRemainder β (e t • h) (v · (θ τ ω))) ^ 2 ≤
      (2 * V * ‖h‖) ^ 2 *
        if θ τ ω ∈ nearTies v β (2 * V * ‖β + e t • h - β‖) then 1 else 0 := fun τ => by
    have h3 := bidRemainder_sq_le (β := β) hv (e t • h) (θ τ ω)
    rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    refine h3.trans_eq ?_
    rw [add_sub_cancel_left, Set.indicator_apply, norm_smul, Real.norm_of_nonneg ht.le,
      Pi.one_apply]
    ring
  have hnn : 0 ≤ (t : ℝ)⁻¹ * ∑ τ : Fin t,
    ((e t)⁻¹ * bidRemainder β (e t • h) (v · (θ τ ω))) ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => key τ)
    (inv_nonneg.mpr (Nat.cast_nonneg t))).trans_eq ?_
  rw [nearTieShare, ← mul_sum]
  ring

/-- The [weighted average of the remainders, divided by `e²`](goal). -/
noncomputable def weightedBid (v : ι → Θ → ℝ) (β : ι → ℝ) {t : ℕ} (w : Fin t → ℝ) (s : Fin t → Θ)
    (e : ℝ) (h : ι → ℝ) : ℝ :=
  (e ^ 2)⁻¹ * ((t : ℝ)⁻¹ * ∑ τ, w τ * bidRemainder β (e • h) (v · (s τ)))

omit [MeasurableSpace Θ] in
/-- [The weighted remainder is convex in the direction](goal) for [nonnegative weights](hyp:hw). -/
theorem convexOn_weightedBid {t : ℕ} {w : Fin t → ℝ} (hw : ∀ τ, 0 ≤ w τ) (s : Fin t → Θ) (e : ℝ) :
    ConvexOn ℝ Set.univ (weightedBid v β w s e) := by
  have h1 : ∀ u : ι → ℝ, ConvexOn ℝ Set.univ fun h : ι → ℝ => bidRemainder β (e • h) u :=
    fun u => by
    refine ⟨convex_univ, fun y _ z _ r q hr hq hrq => ?_⟩
    have e1 : β + e • (r • y + q • z) = r • (β + e • y) + q • (β + e • z) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-β i) * hrq
    have e2 := topBid_convexComb_le (w := u) hr hq (β + e • y) (β + e • z)
    have e3 : ∑ i, topBidGrad β u i * (e • (r • y + q • z)) i =
        r * ∑ i, topBidGrad β u i * (e • y) i + q * ∑ i, topBidGrad β u i * (e • z) i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [bidRemainder, e3, smul_eq_mul]
    rw [e1]
    linear_combination e2 + topBid β u * hrq
  have h2 : ConvexOn ℝ Set.univ fun h : ι → ℝ =>
      ∑ τ, w τ * bidRemainder β (e • h) (v · (s τ)) := by
    have key : ∀ A : Finset (Fin t), ConvexOn ℝ Set.univ fun h : ι → ℝ =>
        ∑ τ ∈ A, w τ * bidRemainder β (e • h) (v · (s τ)) := fun A => by
      classical
      induction A using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert τ A hτ ih =>
        simp only [sum_insert hτ]
        exact ((h1 (v · (s τ))).smul (hw τ)).add ih
    exact key univ
  have h3 := (h2.smul (by positivity : 0 ≤ (t : ℝ)⁻¹)).smul (by positivity : 0 ≤ (e ^ 2)⁻¹)
  exact h3

omit [MeasurableSpace Θ] in
theorem weightedBid_sub {t : ℕ} (ht : 0 < t) (w : Fin t → ℝ) (s : Fin t → Θ) {e : ℝ} (he : 0 < e)
    (h : ι → ℝ) : weightedBid v β w s e h - weightedBid v β (fun _ => 1) s e h =
      (e * √(t : ℝ))⁻¹ * weightedSum w fun τ => e⁻¹ * bidRemainder β (e • h) (v · (s τ)) := by
  have hsq : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  have h2 : (t : ℝ)⁻¹ = (√(t : ℝ))⁻¹ * (√(t : ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg t)]
  have h3 : ∑ τ, w τ * bidRemainder β (e • h) (v · (s τ)) -
      ∑ τ, 1 * bidRemainder β (e • h) (v · (s τ)) =
      e * ∑ τ, (w τ - 1) * (e⁻¹ * bidRemainder β (e • h) (v · (s τ))) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    field_simp
  rw [weightedBid, weightedBid, ← mul_sub, ← mul_sub, h3, weightedSum, h2]
  field_simp

/-- [With unit weights it is the rescaled remainder of the sampled market](goal). -/
theorem weightedBid_one (hv : IsBoundedValuation v V) {t : ℕ} (s : Fin t → Θ) (e : ℝ)
    (h : ι → ℝ) : weightedBid v β (fun _ => 1) s e h =
      localBid (sampleSupply t) (sampleValue v s) β e h := by
  rw [localBid_eq_integral (hv.sample _), integral_sampleSupply]
  simp only [weightedBid, one_mul]
  rfl

section Expansion

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)

include hθ hv hQ hQp hp

/-- **Bootstrap markets have the same curvature.** Let [the mean highest bid be `C²` at `β`](hyp:hc)
with [almost no tied item](hyp:h0), and let [`e → 0` through positive values](hyp:he,he0) with [`t
e² ≥ a > 0`](hyp:ha,hea). For [directions `y t` bounded in probability](hyp:hy), [the weighted
remainder of the bootstrap market and the remainder of the sampled market agree up to a term that
converges to zero in probability](goal). -/
theorem tendstoInMeasure_weightedBid_sub [∀ t, IsProbabilityMeasure (Q t)]
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {a : ℝ} (ha : 0 < a)
    (hea : ∀ᶠ t : ℕ in atTop, a ≤ t * e t ^ 2)
    {y : ℕ → Ω × (∀ t : ℕ, Fin t → ℝ) → ι → ℝ} (hy : BoundedInProbability (jointLaw P Q) y) :
    TendstoInMeasure (jointLaw P Q) (fun t q => weightedBid v β (q.2 t) (firstItems (θ · q.1) t)
      (e t) (y t q) - localBid (sampleSupply t) (sampleValue v (firstItems (θ · q.1) t)) β (e t)
        (y t q)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have hθ' : IsIIDSample (jointLaw P Q) μ fun τ q => θ τ q.1 :=
    hθ.comp_measurePreserving measurePreserving_fst_jointLaw
  -- nonnegative weights, so that the remainder is convex for every outcome
  set F : ℕ → Ω × (∀ t : ℕ, Fin t → ℝ) → (ι → ℝ) → ℝ := fun t q h =>
    weightedBid v β (fun τ => max (q.2 t τ) 0) (firstItems (θ · q.1) t) (e t) h with hF
  have hW : ∀ t, ∀ᵐ q ∂jointLaw P Q, (fun τ => max (q.2 t τ) 0) = q.2 t := fun t => by
    filter_upwards [(measurePreserving_jointLaw (P := P) (Q := Q) t).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.ae (hQ.nonneg t))] with q hq
    exact funext fun τ => max_eq_left (hq τ)
  have hpt : ∀ h, TendstoInMeasure (jointLaw P Q) (fun t q => F t q h) atTop fun _ =>
      2⁻¹ * fderiv ℝ (fderiv ℝ (meanTopBid μ v)) β h h := fun h => by
    have h1 := tendstoInMeasure_localBid hθ' hv h0 hc he he0 ha hea h
    have h2 := tendstoInMeasure_weightedSum_bidRemainder hθ hv h0 hQ hQp hp he he0 h
    have h3 := tendstoInMeasure_const_mul_zero (tendstoInMeasure_comp h2 (g := fun x : ℝ => |x|)
      continuous_abs.continuousAt |>.congr_right (.of_forall fun _ => abs_zero)) (√a)⁻¹
    refine tendstoInMeasure_of_dist_le' h1 h3 (tendsto_const_nhds.congr' ?_)
    filter_upwards [he0, hea, eventually_gt_atTop 0] with t h4 h5 h6
    refine (ae_iff.mp ?_).symm
    filter_upwards [hW t] with q hq
    have h7 : √a ≤ e t * √(t : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t), mul_comm]
      exact h5
    have h8 : 0 < √a := Real.sqrt_pos.mpr ha
    simp only [hF]
    rw [hq, ← weightedBid_one hv, Real.dist_eq, weightedBid_sub h6 _ _ h4, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h8 h7) (abs_nonneg _)
  have h1 := tendstoInMeasure_convex_eval
    (fun t q => convexOn_weightedBid (fun τ => le_max_right _ _) _ _) (by fun_prop) hpt hy
  have h2 := tendstoInMeasure_localBid_eval hθ' hv h0 hc he he0 ha hea hy
  have h3 := tendstoInMeasure_sub h1 h2
  rw [sub_zero] at h3
  refine h3.congr_left fun t => ?_
  filter_upwards [hW t] with q hq
  simp only [hq]
  ring

end Expansion

/-- The [weighted dual objective near `β`, at the scale `1 / √t`](goal). -/
noncomputable def weightedLocal (v : ι → Θ → ℝ) (b β : ι → ℝ) {t : ℕ} (w : Fin t → ℝ)
    (s : Fin t → Θ) (h : ι → ℝ) : ℝ :=
  t * (weightedDual w (sampleValue v s) b (β + (√(t : ℝ))⁻¹ • h) -
    weightedDual w (sampleValue v s) b β)

/-- `√t` times [the centered gradient of the weighted highest bids](goal): the centered sample
average plus the bootstrap sum. -/
noncomputable def weightedGrad (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) {t : ℕ} (w : Fin t → ℝ)
    (s : Fin t → Θ) : ι → ℝ :=
  scaledGrad μ v β s + fun i => weightedSum w fun τ => topBidGrad β (v · (s τ)) i

/-- The weighted dual objective near `β` [in terms of its remainders](goal). -/
theorem weightedLocal_eq (hv : IsBoundedValuation v V) {t : ℕ} (ht : 0 < t) (w : Fin t → ℝ)
    (s : Fin t → Θ) (h : ι → ℝ) :
    weightedLocal v b β w s h =
      localDual (sampleSupply t) (sampleValue v s) b β (√(t : ℝ))⁻¹ h +
      (weightedBid v β w s (√(t : ℝ))⁻¹ h -
        localBid (sampleSupply t) (sampleValue v s) β (√(t : ℝ))⁻¹ h) +
      weightedGrad μ v β w s ⬝ᵥ h +
      √(t : ℝ) * ∑ i, ((∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) * h i := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set q := √(t : ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr ht'
  have hqt : q ^ 2 = t := Real.sq_sqrt ht'.le
  have e1 : ∀ β' : ι → ℝ, weightedDual w (sampleValue v s) b β' =
      dualObjective (sampleSupply t) (sampleValue v s) b β' +
        (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) * topBid β' (v · (s τ)) := fun β' => by
    simp only [weightedDual, dualObjective, meanTopBid, integral_sampleSupply, sub_mul, one_mul,
      sum_sub_distrib, sampleValue]
    ring
  have e2 : ∑ τ, (w τ - 1) * topBid (β + q⁻¹ • h) (v · (s τ)) -
      ∑ τ, (w τ - 1) * topBid β (v · (s τ)) =
      ∑ τ, (w τ - 1) * bidRemainder β (q⁻¹ • h) (v · (s τ)) +
        ∑ i, (∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i) * (q⁻¹ * h i) := by
    simp only [sum_mul]
    rw [sum_comm, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun τ _ => ?_
    simp only [bidRemainder, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    ring
  have e3 : weightedBid v β w s q⁻¹ h - localBid (sampleSupply t) (sampleValue v s) β q⁻¹ h =
      ∑ τ, (w τ - 1) * bidRemainder β (q⁻¹ • h) (v · (s τ)) := by
    rw [← weightedBid_one hv, weightedBid, weightedBid, ← mul_sub, ← mul_sub, ← sum_sub_distrib,
      ← mul_assoc, ← hqt, inv_pow, inv_inv, mul_inv_cancel₀ (by positivity), one_mul]
    exact sum_congr rfl fun τ _ => by ring
  have e4 : ∀ i, weightedGrad μ v β w s i = q * (avgGrad v β s i -
      ∫ ξ, topBidGrad β (v · ξ) i ∂μ) + q⁻¹ * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i :=
    fun i => rfl
  have e5 : ∀ i, ∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t) = avgGrad v β s i :=
    fun i => by rw [integral_sampleSupply]; rfl
  obtain ⟨W, hW⟩ : ∃ W : ι → ℝ, ∀ i, ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i = W i :=
    ⟨_, fun _ => rfl⟩
  simp only [hW] at e2 e4
  have k1 : ∑ i, (avgGrad v β s i - b i / β i) * (q⁻¹ * h i) =
      q⁻¹ * ∑ i, (avgGrad v β s i - b i / β i) * h i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have k2 : ∑ i, W i * (q⁻¹ * h i) = q⁻¹ * ∑ i, W i * h i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have k3 : weightedGrad μ v β w s ⬝ᵥ h = q * ∑ i, (avgGrad v β s i - b i / β i) * h i -
      q * ∑ i, ((∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) * h i + q⁻¹ * ∑ i, W i * h i := by
    simp only [dotProduct, e4, mul_sum]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [weightedLocal, ← hq, e1, e1, e3, localDual, add_sub_add_comm, ← mul_sub, e2, k2, k3]
  simp only [e5]
  rw [k1, ← hqt]
  generalize ∑ τ, (w τ - 1) * bidRemainder β (q⁻¹ • h) (v · (s τ)) = S
  field_simp
  ring

omit [MeasurableSpace Θ] in
/-- **Convexity along segments.** For [nonnegative weights](hyp:hw) and [a point with positive
multipliers](hyp:hy), [the local objective at `a y` is at most `a` times its value at `y`](goal). -/
theorem weightedLocal_smul_le_mul {t : ℕ} {w : Fin t → ℝ} (hw : ∀ τ, 0 ≤ w τ) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (s : Fin t → Θ) {y : ι → ℝ} (hy : ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • y) i)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    weightedLocal v b β w s (a • y) ≤ a * weightedLocal v b β w s y := by
  set β' := β + (√(t : ℝ))⁻¹ • y with hβ'
  have e1 : β + (√(t : ℝ))⁻¹ • a • y = (1 - a) • β + a • β' := by
    ext i; simp only [hβ', Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 : ∑ τ, w τ * topBid ((1 - a) • β + a • β') (sampleValue v s · τ) ≤
      (1 - a) * ∑ τ, w τ * topBid β (sampleValue v s · τ) +
        a * ∑ τ, w τ * topBid β' (sampleValue v s · τ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun τ _ => ?_
    have := mul_le_mul_of_nonneg_left (topBid_convexComb_le (w := (sampleValue v s · τ))
      (sub_nonneg.mpr ha1) ha β β') (hw τ)
    linarith
  have h2 : (1 - a) * ∑ i, b i * Real.log (β i) + a * ∑ i, b i * Real.log (β' i) ≤
      ∑ i, b i * Real.log (((1 - a) • β + a • β') i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (hβ i)) (Set.mem_Ioi.mpr (hy i))
      (sub_nonneg.mpr ha1) ha (by ring)
    simp only [smul_eq_mul] at this
    have := mul_le_mul_of_nonneg_left this (hb i).le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  simp only [weightedLocal, e1, ← hβ']
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) t))
  simp only [weightedDual]
  linarith

omit [MeasurableSpace Θ] in
/-- The weighted dual objective [does not increase from `β` to a point where it is at most `r / t`
larger](goal), along the segment that joins them. The point is written as `β + y / √t`. -/
theorem weightedLocal_smul_le {t : ℕ} {w : Fin t → ℝ} (hw : ∀ τ, 0 ≤ w τ) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (s : Fin t → Θ) {y : ι → ℝ} (hy : ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • y) i)
    {r : ℝ} (h : weightedLocal v b β w s y ≤ r) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    weightedLocal v b β w s (a • y) ≤ |r| := by
  calc _ ≤ a * r := (weightedLocal_smul_le_mul hw hb hβ s hy a ha ha1).trans
        (mul_le_mul_of_nonneg_left h ha)
    _ ≤ a * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) ha
    _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg r) ha1

section Expansion

variable [DecidableEq ι] (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)

include hθ hv hQ hQp hp

/-- **The bootstrap market is locally quadratic.** Let [the mean highest bid be `C²` at
`β > 0`](hyp:hβ,hc), and let [the first-order condition hold at `β` for the buyers in `J`](hyp:hJ).
For [random directions that are bounded in probability](hyp:hy) and [zero off `J`](hyp:hyJ), [the
bootstrap objective at `β + y / √t`, centered and multiplied by `t`, equals
`G · y + (1/2) y · 𝓗 y` up to a term that converges to zero in probability](goal), where `G` is
`√t` times the centered gradient of the bootstrap objective. -/
theorem tendstoInMeasure_weightedLocal_eval [∀ t, IsProbabilityMeasure (Q t)]
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {J : Set ι}
    (hJ : ∀ i ∈ J, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i)
    {y : ℕ → Ω × (∀ t : ℕ, Fin t → ℝ) → ι → ℝ} (hy : BoundedInProbability (jointLaw P Q) y)
    (hyJ : ∀ t q, ∀ i ∉ J, y t q i = 0) :
    TendstoInMeasure (jointLaw P Q) (fun t q =>
      weightedLocal v b β (q.2 t) (firstItems (θ · q.1) t) (y t q) -
        Optimization.coneQuad (hessianMatrix μ v b β)
          (weightedGrad μ v β (q.2 t) (firstItems (θ · q.1) t)) (y t q)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hθ' : IsIIDSample (jointLaw P Q) μ fun τ q => θ τ q.1 :=
    hθ.comp_measurePreserving measurePreserving_fst_jointLaw
  have he : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have he0 : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  have hea : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * (√(t : ℝ))⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [inv_pow, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne']
  have h1 := tendstoInMeasure_localDual_eval (b := b) hθ' hv hβ hc he he0 one_pos hea hy
  have h2 := tendstoInMeasure_weightedBid_sub hθ hv hQ hQp hp (ae_untied_of_contDiffAt hv hβ hc) hc
    he he0 one_pos hea hy
  have h3 := (tendstoInMeasure_add h1 h2)
  rw [add_zero] at h3
  refine tendstoInMeasure_congr_of_tendsto_measure h3 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty (μ := jointLaw P Q)]
  refine measure_mono fun q hq => hq ?_
  have h4 : ∑ i, ((∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) * y t q i = 0 :=
    sum_eq_zero fun i _ => by
      by_cases hi : i ∈ J
      · rw [hJ i hi, sub_self, zero_mul]
      · rw [hyJ t q i hi, mul_zero]
  simp only [weightedLocal_eq (μ := μ) hv ht, h4, Optimization.coneQuad, dualHessian_eq_dotProduct]
  ring

end Expansion

end ExperimentLib.Economics
