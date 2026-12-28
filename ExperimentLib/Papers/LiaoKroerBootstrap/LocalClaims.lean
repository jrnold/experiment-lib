module

public import ExperimentLib.Economics.Market.BidProcess
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Papers.LiaoKroerBootstrap.Setting

/-!
# Claims 1 to 3 of Liao and Kroer: local expansions of the dual objective

Claims 1 and 2 bound the empirical process and the bootstrap process of the local remainders,
uniformly over directions in a bounded set. The proofs use a chaining bound for weighted sums of
Lipschitz functions, applied given the weights. Claim 3, with the factor `1/2` that the paper leaves
out, follows from Claim 1 and the expansion of the population objective.

## Main definitions

* `sampleDiff`: `(P_t - P) F(·, y)`.
* `bootDiff`: `(P^b - P_t) F(·, y)`.

## Main results

* `claim_1_sample`, `claim_1_bootstrap`: Claim 1.
* `claim_2_sample`, `claim_2_bootstrap`: Claim 2.
* `claim_3_uniform`: Claim 3 with the factor `1/2`, uniformly over a bounded set.
* `localClaims_witness`: the claims apply to a market with two competing buyers.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Claims 1 to 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Probability.EmpiricalProcess
  ExperimentLib.Statistics.Asymptotics ExperimentLib.Statistics.Resampling

/-! ### Claims 1 and 2 -/

section Claims

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {θ : ℕ → Ω → Θ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ} {e : ℕ → ℝ}

/-- The [empirical process of the dual integrand](goal), `(P_t - P) F(·, y)`. -/
noncomputable def sampleDiff (μ : Measure Θ) (v : ι → Θ → ℝ) (b : ι → ℝ) {t : ℕ} (s : Fin t → Θ)
    (y : ι → ℝ) : ℝ :=
  dualObjective (sampleSupply t) (sampleValue v s) b y - dualObjective μ v b y

/-- The [bootstrap process of the dual integrand](goal), `(P^b - P_t) F(·, y)`, for weights that sum
to `t`. -/
noncomputable def bootDiff (v : ι → Θ → ℝ) (b : ι → ℝ) {t : ℕ} (w : Fin t → ℝ) (s : Fin t → Θ)
    (y : ι → ℝ) : ℝ :=
  weightedDual w (sampleValue v s) b y - dualObjective (sampleSupply t) (sampleValue v s) b y

theorem sampleDiff_sub [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) {t : ℕ} (s : Fin t → Θ)
    (y z : ι → ℝ) : sampleDiff μ v b s y - sampleDiff μ v b s z =
      (t : ℝ)⁻¹ * ∑ τ, (topBid y (v · (s τ)) - topBid z (v · (s τ))) -
        ∫ ξ, (topBid y (v · ξ) - topBid z (v · ξ)) ∂μ := by
  rw [integral_sub (integrable_topBid hv _) (integrable_topBid hv _), sum_sub_distrib]
  simp only [sampleDiff, dualObjective, meanTopBid, integral_sampleSupply, sampleValue]
  ring

omit [MeasurableSpace Θ] in
theorem bootDiff_sub {t : ℕ} (w : Fin t → ℝ) (s : Fin t → Θ) (y z : ι → ℝ) :
    bootDiff v b w s y - bootDiff v b w s z =
      (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) * (topBid y (v · (s τ)) - topBid z (v · (s τ))) := by
  have h1 : ∀ τ, (w τ - 1) * (topBid y (v · (s τ)) - topBid z (v · (s τ))) =
      w τ * topBid y (v · (s τ)) - w τ * topBid z (v · (s τ)) - topBid y (v · (s τ)) +
        topBid z (v · (s τ)) := fun τ => by ring
  simp only [h1, sum_add_distrib, sum_sub_distrib]
  simp only [bootDiff, weightedDual, dualObjective, meanTopBid, integral_sampleSupply, sampleValue]
  ring

theorem sampleDiff_expansion_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) {t : ℕ}
    (ht : 0 < t) (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (h : ι → ℝ) :
    sampleDiff μ v b s (β + e • h) - sampleDiff μ v b s β - e * ∑ i, h i *
      (avgGrad v β s i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) =
    e / √(t : ℝ) * centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledRemainder v β e) s h := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h1 : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i * (e • h) i) μ := fun i =>
    (integrable_topBidGrad hv β i).mul_const _
  have h2 : ∫ ξ, bidRemainder β (e • h) (v · ξ) ∂μ =
      ∫ ξ, (topBid (β + e • h) (v · ξ) - topBid β (v · ξ)) ∂μ -
        e * ∑ i, h i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    simp only [bidRemainder]
    have h5 : Integrable (fun ξ => topBid (β + e • h) (v · ξ) - topBid β (v · ξ)) μ :=
      (integrable_topBid hv _).sub (integrable_topBid hv _)
    rw [integral_sub h5 (integrable_finsetSum _ fun i _ => h1 i),
      integral_finsetSum _ fun i _ => h1 i, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, Pi.smul_apply, smul_eq_mul]; ring
  have h3 : ∑ τ, bidRemainder β (e • h) (v · (s τ)) =
      ∑ τ, (topBid (β + e • h) (v · (s τ)) - topBid β (v · (s τ))) -
        e * ∑ i, h i * ∑ τ, topBidGrad β (v · (s τ)) i := by
    simp only [bidRemainder]
    rw [sum_sub_distrib, sum_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, Pi.smul_apply, smul_eq_mul]; ring
  have h4 : ∑ i, h i * (avgGrad v β s i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) =
      (t : ℝ)⁻¹ * ∑ i, h i * ∑ τ, topBidGrad β (v · (s τ)) i -
        ∑ i, h i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [avgGrad]; ring
  have h5 : centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledRemainder v β e) s h =
      e⁻¹ * √(t : ℝ) * ((t : ℝ)⁻¹ * ∑ τ, bidRemainder β (e • h) (v · (s τ)) -
        ∫ ξ, bidRemainder β (e • h) (v · ξ) ∂μ) := by
    have hq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
    have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
    simp only [centeredSum, scaledRemainder, integral_const_mul]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    generalize √(t : ℝ) = q at hq hq0
    rw [← hq]
    field_simp
  rw [h5, sampleDiff_sub hv, h4, h2, h3]
  have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  field_simp
  ring

omit [Fintype ι] [Nonempty ι] in
/-- With weights that sum to `t`, [the bootstrap average of a function is a centered
process](goal). -/
theorem shiftedProcess_zero {t : ℕ} {w : Fin t → ℝ} (hw : ∑ τ, w τ = (t : ℝ))
    (g : (ι → ℝ) → Θ → ℝ) (s : Fin t → Θ) (h : ι → ℝ) :
    shiftedProcess μ g 0 w s h = (√(t : ℝ))⁻¹ * ∑ τ, (w τ - 1) * g h (s τ) := by
  have h1 : ∑ τ, (w τ - 1) * ∫ ξ, g h ξ ∂μ = 0 := by
    rw [← sum_mul, sum_sub_distrib, hw]; simp
  simp only [shiftedProcess, centeredSum, add_zero, mul_assoc]
  rw [← mul_sum]
  simp only [mul_sub, sum_sub_distrib]
  rw [h1, mul_zero, sub_zero]

theorem bootDiff_expansion_eq {t : ℕ} (ht : 0 < t) {w : Fin t → ℝ} (hw : ∑ τ, w τ = (t : ℝ))
    (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (h : ι → ℝ) :
    bootDiff v b w s (β + e • h) - bootDiff v b w s β - e * ∑ i, h i *
      ((t : ℝ)⁻¹ * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i) =
    e / √(t : ℝ) * shiftedProcess μ (scaledRemainder v β e) 0 w s h := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h3 : ∑ τ, (w τ - 1) * scaledRemainder v β e h (s τ) =
      e⁻¹ * (∑ τ, (w τ - 1) * (topBid (β + e • h) (v · (s τ)) - topBid β (v · (s τ))) -
          e * ∑ i, h i * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i) := by
    have h5 : e * ∑ i, h i * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i =
        ∑ τ, (w τ - 1) * ∑ i, topBidGrad β (v · (s τ)) i * (e • h) i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h5, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [scaledRemainder, bidRemainder]; ring
  have h4 : ∑ i, h i * ((t : ℝ)⁻¹ * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i) =
      (t : ℝ)⁻¹ * ∑ i, h i * ∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h6 : (√(t : ℝ))⁻¹ * (√(t : ℝ))⁻¹ = (t : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt ht'.le]
  have h7 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
  rw [shiftedProcess_zero hw, bootDiff_sub, h4, h3, div_eq_mul_inv, ← h6]
  linear_combination (-((√(t : ℝ))⁻¹ * (√(t : ℝ))⁻¹ * (∑ τ, (w τ - 1) * (topBid (β + e • h)
    (v · (s τ)) - topBid β (v · (s τ))) - e * ∑ i, h i * ∑ τ, (w τ - 1) *
      topBidGrad β (v · (s τ)) i))) * h7

/-- The [rescaled increments of the highest bid](goal), `(max_i (β + e y)_i v_i - max_i β_i v_i) /
e`. -/
noncomputable def scaledBid (v : ι → Θ → ℝ) (β : ι → ℝ) (e : ℝ) (y : ι → ℝ) (ξ : Θ) : ℝ :=
  e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid β (v · ξ))

omit [MeasurableSpace Ω] in
/-- [The rescaled increments are a Lipschitz class](goal), with a constant that does not depend on
the scale. -/
theorem isLipschitzClass_scaledBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (e : ℝ) :
    IsLipschitzClass μ (scaledBid v β e) (2 * |V| + 1) where
  measurable _ := ((measurable_topBid hv _).sub (measurable_topBid hv _)).const_mul _
  integrable _ := ((integrable_topBid hv _).sub (integrable_topBid hv _)).const_mul _
  lipschitz y z ξ := by
    have h2 : 0 ≤ (2 * |V| + 1) * ‖y - z‖ := by positivity
    rcases eq_or_ne e 0 with rfl | he
    · simpa [scaledBid] using h2
    have h1 := abs_topBid_sub_le (hv.nonneg · ξ) (hv.le · ξ) (β + e • z) (β + e • y)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h1
    rw [scaledBid, scaledBid, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr he)]
    refine h1.trans ?_
    have h3 : V * (|e| * ‖y - z‖) ≤ (2 * |V| + 1) * (|e| * ‖y - z‖) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self V, abs_nonneg V]) (by positivity)
    linarith

theorem sampleDiff_sub_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) {t : ℕ} (ht : 0 < t)
    (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (y z : ι → ℝ) :
    sampleDiff μ v b s (β + e • y) - sampleDiff μ v b s (β + e • z) =
      e / √(t : ℝ) * (centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledBid v β e) s y -
        centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledBid v β e) s z) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  have h1 : ∀ y, centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledBid v β e) s y =
      √(t : ℝ) / e * (sampleDiff μ v b s (β + e • y) - sampleDiff μ v b s β) := fun y => by
    rw [sampleDiff_sub hv]
    simp only [centeredSum, scaledBid, integral_const_mul]
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    generalize √(t : ℝ) = q at hq hq0
    rw [← hq]
    field_simp
  rw [h1, h1]
  field_simp
  ring

theorem bootDiff_sub_eq {t : ℕ} (ht : 0 < t) {w : Fin t → ℝ} (hw : ∑ τ, w τ = (t : ℝ))
    (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (y z : ι → ℝ) :
    bootDiff v b w s (β + e • y) - bootDiff v b w s (β + e • z) =
      e / √(t : ℝ) * (shiftedProcess μ (scaledBid v β e) 0 w s y -
        shiftedProcess μ (scaledBid v β e) 0 w s z) := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  have h1 : ∀ y, shiftedProcess μ (scaledBid v β e) 0 w s y =
      √(t : ℝ) / e * (bootDiff v b w s (β + e • y) - bootDiff v b w s β) := fun y => by
    rw [bootDiff_sub, shiftedProcess_zero hw]
    simp only [scaledBid, mul_left_comm _ e⁻¹]
    rw [← mul_sum]
    generalize √(t : ℝ) = q at hq hq0
    rw [← hq]
    field_simp
  rw [h1, h1]
  field_simp
  ring

section Uniform

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)

include hθ hv

/-- **Claim 1 for the sample.** Let [almost no item be tied at `β`](hyp:h0) and [`ε →
0`](hyp:he,he0). Over a [bounded set `K` of directions](hyp:hK), [`sup |(P_t - P)(F(β + ε h) - F(β)
- ε h · D_F)| = o_p(ε / √t)`](goal). The budget part of `D_F` is constant, so it drops out. -/
theorem claim_1_sample (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {K : Set (ι → ℝ)}
    (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => P {ω | ∃ h ∈ K, δ * (e t / √(t : ℝ)) ≤
      |sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • h) -
        sampleDiff μ v b (firstItems (θ · ω) t) β - e t * ∑ i, h i *
          (avgGrad v β (firstItems (θ · ω) t) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ)|}) atTop
      (𝓝 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have key := tendsto_prob_centeredSum_gt hθ.measurable hθ.indep hθ.law (L := 2 * |V| + 1)
    (by positivity) (fun t => isLipschitzClass_scaledRemainder (β := β) hv (e t))
    (show 0 < |R| + 1 by positivity)
    (fun ρ hρ => eventually_scaledRemainder_sq_le hv h0 he he0 hρ) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0] with t h1 h2
  refine measure_mono fun ω => ?_
  rintro ⟨h, hh, h3⟩
  refine ⟨h, (hR h hh).trans (by linarith [le_abs_self R]), ?_⟩
  have h4 : 0 < e t / √(t : ℝ) := div_pos h1 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))
  rw [sampleDiff_expansion_eq hv h2 _ h1.ne', abs_mul, abs_of_pos h4, mul_comm δ] at h3
  exact (half_lt_self hδ).trans_le (le_of_mul_le_mul_left h3 h4)

/-- **Claim 1 for the bootstrap.** For [exchangeable weights](hyp:hQ), over a [bounded set `K` of
directions](hyp:hK), [`sup |(P^b - P_t)(F(β + ε h) - F(β) - ε h · D_F)| = o_p(ε / √t)`](goal). The
weights need no moments beyond those in the definition. -/
theorem claim_1_bootstrap (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hQ : IsExchangeableWeights Q c) (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t)
    {K : Set (ι → ℝ)} (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    have := hQ.prob
    Tendsto (fun t : ℕ => jointLaw P Q {q | ∃ h ∈ K, δ * (e t / √(t : ℝ)) ≤
      |bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • h) -
        bootDiff v b (q.2 t) (firstItems (θ · q.1) t) β - e t * ∑ i, h i *
          ((t : ℝ)⁻¹ * ∑ τ, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i)|}) atTop
      (𝓝 0) := by
  intro _
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have key := tendsto_prob_shiftedProcess_gt hθ.measurable hθ.indep hθ.law hQ
    (L := 2 * |V| + 1) (by positivity)
    (fun t => isLipschitzClass_scaledRemainder (β := β) hv (e t)) (d := fun _ => 0) (by simp)
    (show 0 < |R| + 1 by positivity)
    (fun ρ hρ => eventually_scaledRemainder_sq_le hv h0 he he0 hρ) (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0] with t h1 h2
  refine measure_mono_ae ?_
  filter_upwards [(measurePreserving_snd.comp (measurePreserving_jointLaw (P := P) (Q := Q)
    t)).quasiMeasurePreserving.ae (hQ.sum_eq t)] with q hq'
  have hq : ∑ τ, q.2 t τ = (t : ℝ) := hq'
  rintro ⟨h, hh, h3⟩
  refine ⟨h, (hR h hh).trans (by linarith [le_abs_self R]), ?_⟩
  have h4 : 0 < e t / √(t : ℝ) := div_pos h1 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))
  have h5 := bootDiff_expansion_eq (μ := μ) (v := v) (b := b) (β := β) h2 hq
    (firstItems (θ · q.1) t) h1.ne' h
  simp only [firstItems] at h3 h5
  rw [h5, abs_mul, abs_of_pos h4, mul_comm δ] at h3
  exact (half_lt_self hδ).trans_le (le_of_mul_le_mul_left h3 h4)

/-- **Claim 2 for the sample.** Over [pairs of directions in a bounded set](hyp:hK) at distance at
most [`r → 0`](hyp:hr), [`sup |(P_t - P)(F(β + ε h) - F(β + ε s))| = o_p(ε / √t)`](goal). No
smoothness is needed. -/
theorem claim_2_sample (he0 : ∀ᶠ t in atTop, 0 < e t) {K : Set (ι → ℝ)}
    (hK : Bornology.IsBounded K) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => P {ω | ∃ h ∈ K, ∃ s ∈ K, ‖h - s‖ ≤ r t ∧ δ * (e t / √(t : ℝ)) ≤
      |sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • h) -
        sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • s)|}) atTop (𝓝 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have key := tendsto_prob_centeredSum_sub_gt hθ.measurable hθ.indep hθ.law (L := 2 * |V| + 1)
    (by positivity) (fun t => isLipschitzClass_scaledBid (β := β) hv (e t))
    (show 0 < |R| + 1 by positivity) hr (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0] with t h1 h2
  refine measure_mono fun ω => ?_
  rintro ⟨h, hh, s, -, h5, h3⟩
  refine ⟨h, s, (hR h hh).trans (by linarith [le_abs_self R]), by rwa [norm_sub_rev], ?_⟩
  have h4 : 0 < e t / √(t : ℝ) := div_pos h1 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))
  rw [sampleDiff_sub_eq hv h2 _ h1.ne', abs_mul, abs_of_pos h4, mul_comm δ] at h3
  exact (half_lt_self hδ).trans_le (le_of_mul_le_mul_left h3 h4)

/-- **Claim 2 for the bootstrap.** For [exchangeable weights](hyp:hQ), over [pairs of directions in
a bounded set](hyp:hK) at distance at most [`r → 0`](hyp:hr), [`sup |(P^b - P_t)(F(β + ε h) - F(β +
ε s))| = o_p(ε / √t)`](goal). -/
theorem claim_2_bootstrap (hQ : IsExchangeableWeights Q c) (he0 : ∀ᶠ t in atTop, 0 < e t)
    {K : Set (ι → ℝ)} (hK : Bornology.IsBounded K) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    have := hQ.prob
    Tendsto (fun t : ℕ => jointLaw P Q {q | ∃ h ∈ K, ∃ s ∈ K, ‖h - s‖ ≤ r t ∧
      δ * (e t / √(t : ℝ)) ≤ |bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • h) -
        bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • s)|}) atTop (𝓝 0) := by
  intro _
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have key := tendsto_prob_shiftedProcess_sub_gt hθ.measurable hθ.indep hθ.law hQ
    (L := 2 * |V| + 1) (by positivity) (fun t => isLipschitzClass_scaledBid (β := β) hv (e t))
    (d := fun _ => 0) (by simp) (show 0 < |R| + 1 by positivity) hr (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0] with t h1 h2
  refine measure_mono_ae ?_
  filter_upwards [(measurePreserving_snd.comp (measurePreserving_jointLaw (P := P) (Q := Q)
    t)).quasiMeasurePreserving.ae (hQ.sum_eq t)] with q hq'
  have hq : ∑ τ, q.2 t τ = (t : ℝ) := hq'
  rintro ⟨h, hh, s, -, h5, h3⟩
  refine ⟨h, s, (hR h hh).trans (by linarith [le_abs_self R]), by rwa [norm_sub_rev], ?_⟩
  have h4 : 0 < e t / √(t : ℝ) := div_pos h1 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))
  rw [bootDiff_sub_eq (μ := μ) h2 hq _ h1.ne', abs_mul, abs_of_pos h4, mul_comm δ] at h3
  exact (half_lt_self hδ).trans_le (le_of_mul_le_mul_left h3 h4)

end Uniform

/-! ### Claim 3 -/

/-- [The error of Claim 3 with the factor `1/2` is `ε²` times that of the local dual
objective](goal). -/
theorem localError_half_eq {t : ℕ} (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (h : ι → ℝ) :
    localError μ v b β 2⁻¹ s e h = e ^ 2 *
      (localDual (sampleSupply t) (sampleValue v s) b β e h - 2⁻¹ * dualHessian μ v b β h h) := by
  have h1 : ∑ i, ((∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t)) - b i / β i) *
      (e * h i) = e * ∑ i, h i * (avgGrad v β s i - b i / β i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_sampleSupply]
    simp only [avgGrad, sampleValue]; ring
  rw [localError, localDual, h1, mul_sub, mul_inv_cancel_left₀ (pow_ne_zero 2 he)]
  ring

/-- The sampled dual objective near `β` is [the population one plus a centered process](goal). -/
theorem localDual_sample_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) {t : ℕ} (ht : 0 < t)
    (s : Fin t → Θ) {e : ℝ} (he : e ≠ 0) (h : ι → ℝ) :
    localDual (sampleSupply t) (sampleValue v s) b β e h = localDual μ v b β e h +
      (e * √(t : ℝ))⁻¹ * centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledRemainder v β e) s h := by
  have h1 := sampleDiff_expansion_eq (μ := μ) (b := b) (β := β) hv ht s he h
  have h2 : ∀ i, ∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t) = avgGrad v β s i :=
    fun i => by rw [integral_sampleSupply]; rfl
  have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  have h3 : ∀ a : ι → ℝ, ∑ i, (a i - b i / β i) * (e * h i) =
      e * ∑ i, h i * a i - e * ∑ i, h i * (b i / β i) := fun a => by
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, h i * (avgGrad v β s i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) =
      ∑ i, h i * avgGrad v β s i - ∑ i, h i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have h5 : (e * √(t : ℝ))⁻¹ * centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledRemainder v β e) s h =
      (e ^ 2)⁻¹ * (e / √(t : ℝ) * centeredSum μ (fun _ => (√(t : ℝ))⁻¹)
        (scaledRemainder v β e) s h) := by
    field_simp
  rw [h5, ← h1, h4, localDual, localDual]
  simp only [h2, h3, sampleDiff]
  ring

/-- **Claim 3 with the factor `1/2`.** Let [the mean highest bid be `C²` at `β`](hyp:hβ,hc), and let
[`ε → 0`](hyp:he,he0). Over a [bounded set `K` of directions](hyp:hK), [`sup |P_t (F(β + ε h) -
F(β) - ε h · D_F - (ε²/2) h · 𝓗 h)| = o_p(ε / √t + ε²)`](goal). -/
theorem claim_3_uniform (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {K : Set (ι → ℝ)}
    (hK : Bornology.IsBounded K) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => P {ω | ∃ h ∈ K, δ * (e t / √(t : ℝ) + e t ^ 2) ≤
      |localError μ v b β 2⁻¹ (firstItems (θ · ω) t) (e t) h|}) atTop (𝓝 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  have hR0 : 0 < |R| + 1 := by positivity
  have key := tendsto_prob_centeredSum_gt hθ.measurable hθ.indep hθ.law (L := 2 * |V| + 1)
    (by positivity) (fun t => isLipschitzClass_scaledRemainder (β := β) hv (e t)) hR0
    (fun ρ hρ => eventually_scaledRemainder_sq_le hv (ae_untied_of_contDiffAt hv hβ hc) he he0 hρ)
    (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0,
    eventually_abs_localDual_sub_le (b := b) hv hβ hc he he0 hR0 (half_pos hδ)] with t h1 h2 h6
  refine measure_mono fun ω => ?_
  rintro ⟨h, hh, h3⟩
  have h7 : ‖h‖ ≤ |R| + 1 := (hR h hh).trans (by linarith [le_abs_self R])
  refine ⟨h, h7, ?_⟩
  have hq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2)
  by_contra hcon
  rw [not_lt] at hcon
  rw [localError_half_eq _ h1.ne', localDual_sample_eq (μ := μ) hv h2 _ h1.ne'] at h3
  have h8 := h6 h h7
  set X := centeredSum μ (fun _ => (√(t : ℝ))⁻¹) (scaledRemainder v β (e t))
    (firstItems (θ · ω) t) h
  have h9 : e t ^ 2 * (localDual μ v b β (e t) h + (e t * √(t : ℝ))⁻¹ * X -
      2⁻¹ * dualHessian μ v b β h h) = e t ^ 2 * (localDual μ v b β (e t) h -
        2⁻¹ * dualHessian μ v b β h h) + e t / √(t : ℝ) * X := by
    field_simp
    ring
  rw [h9] at h3
  have h10 := h3.trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos h1 2), abs_of_pos (div_pos h1 hq)] at h10
  have h11 := mul_le_mul_of_nonneg_left h8 (pow_pos h1 2).le
  have h12 : e t / √(t : ℝ) * |X| ≤ e t / √(t : ℝ) * (δ / 2) :=
    mul_le_mul_of_nonneg_left hcon (div_pos h1 hq).le
  have h13 := mul_pos (pow_pos h1 2) hδ
  have h14 := mul_pos (div_pos h1 hq) hδ
  linarith

end Claims

/-- **Claims 1 to 3 in a market with two competing buyers.** Buyer 1 values every item at `1` and
buyer 2 values item `u` in `[0, 1]` at `2 u`. With multinomial weights, steps `t ^ (-1/5)`,
directions in the unit ball, and pairs of directions at distance at most `1 / t`, [the four
processes of Claims 1 and 2 and the error of Claim 3 are uniformly negligible](goal). -/
theorem localClaims_witness (b : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let e : ℕ → ℝ := fun t => (t : ℝ) ^ (-(1 / 5) : ℝ)
    let K : Set (Fin 2 → ℝ) := Metric.closedBall 0 1
    Tendsto (fun t : ℕ => unitItems {s | ∃ h ∈ K, δ * (e t / √(t : ℝ)) ≤
      |sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • h) -
        sampleDiff unitSupply stepValue b (firstItems s t) stepBeta - e t * ∑ i, h i *
          (avgGrad stepValue stepBeta (firstItems s t) i -
            ∫ u, topBidGrad stepBeta (stepValue · u) i ∂unitSupply)|}) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => jointLaw unitItems multinomialWeights {q | ∃ h ∈ K,
      δ * (e t / √(t : ℝ)) ≤
      |bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • h) -
        bootDiff stepValue b (q.2 t) (firstItems q.1 t) stepBeta - e t * ∑ i, h i * ((t : ℝ)⁻¹ *
          ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad stepBeta (stepValue · (q.1 τ)) i)|}) atTop
      (𝓝 0) ∧
    Tendsto (fun t : ℕ => unitItems {s | ∃ h ∈ K, ∃ y ∈ K, ‖h - y‖ ≤ (t : ℝ)⁻¹ ∧
      δ * (e t / √(t : ℝ)) ≤
      |sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • h) -
        sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • y)|}) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => jointLaw unitItems multinomialWeights {q | ∃ h ∈ K, ∃ y ∈ K,
      ‖h - y‖ ≤ (t : ℝ)⁻¹ ∧ δ * (e t / √(t : ℝ)) ≤
      |bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • h) -
        bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • y)|}) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => unitItems {s | ∃ y ∈ K,
      δ * (e t / √(t : ℝ) + e t ^ 2) ≤ |localError unitSupply stepValue b stepBeta 2⁻¹
        (firstItems s t) (e t) y|}) atTop (𝓝 0) := by
  intro e K
  have hv := isBoundedValuation_stepValue
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, -⟩ := isExchangeableWeights_multinomial
  obtain ⟨h1, h2, -, -⟩ := fifthStep_conditions
  have hc := contDiffAt_stepMarket 2
  have h0 := ae_untied_of_contDiffAt hv stepBeta_pos hc
  have hK : Bornology.IsBounded K := Metric.isBounded_closedBall
  have hr := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨claim_1_sample hθ hv h0 h1 h2 hK hδ, claim_1_bootstrap hθ hv h0 hQ h1 h2 hK hδ,
    claim_2_sample hθ hv h2 hK hr hδ, claim_2_bootstrap hθ hv hQ h2 hK hr hδ,
    claim_3_uniform hθ hv stepBeta_pos hc h1 h2 hK hδ⟩

end ExperimentLib.LiaoKroerBootstrap
