module

public import ExperimentLib.Economics.Market.WeightedExpansion
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Papers.LiaoKroerBootstrap.Setting

/-!
# Claims 1 to 3 of Liao and Kroer: local expansions of the dual objective

Claims 1 and 2 bound the empirical process and the bootstrap process of the local remainders. The
paper states them uniformly over directions in a compact set. This file proves them at fixed
directions (Claim 1) and along deterministic pairs of directions that approach each other
(Claim 2). Claim 3, with the factor `1/2` that the paper leaves out, holds uniformly.

## Main definitions

* `sampleDiff`: `(P_t - P) F(·, y)`.
* `bootDiff`: `(P^b - P_t) F(·, y)`.

## Main results

* `claim_1_sample`, `claim_1_bootstrap`: Claim 1 at a fixed direction.
* `claim_2_sample`, `claim_2_bootstrap`: Claim 2 along deterministic directions.
* `claim_3_uniform`: Claim 3 with the factor `1/2`, uniformly over a bounded set.
* `localClaims_witness`: the claims apply to a market with two competing buyers.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Claims 1 to 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

/-! ### Averages of functions with vanishing second moment -/

section Averages

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω}
  {θ : ℕ → Ω → Θ} {f : ℕ → Θ → ℝ} {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}

/-- For [functions with a second moment that tends to zero](hyp:hf,h0), [`√t` times the centered
average over the first `t` items tends to zero in probability](goal). -/
theorem tendstoInMeasure_scaled_average (hθ : IsIIDSample P μ θ) (hf : ∀ t, MemLp (f t) 2 μ)
    (h0 : Tendsto (fun t => ∫ ξ, f t ξ ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * ((t : ℝ)⁻¹ * ∑ τ : Fin t, f t (θ τ ω) -
      ∫ ξ, f t ξ ∂μ)) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  refine tendstoInMeasure_of_integral_sq_le h0 ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  have : NeZero t := ⟨ht⟩
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  obtain ⟨k1, k2⟩ := (hθ.first t).integral_average_sub_sq_le (hf t)
  simp only [mul_pow, Real.sq_sqrt ht'.le]
  refine ⟨k1.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left k2 ht'.le).trans_eq (by field_simp)

/-- For [functions with a second moment that tends to zero](hyp:hf,h0) and [exchangeable
weights](hyp:hQ) with [bounded moments of an order above two](hyp:hQp,hp), [`√t` times the
difference between the weighted and the plain average tends to zero in probability](goal). -/
theorem tendstoInMeasure_weightedSum_of_sq (hθ : IsIIDSample P μ θ) (hf : ∀ t, MemLp (f t) 2 μ)
    (hfm : ∀ t, Measurable (f t)) (h0 : Tendsto (fun t => ∫ ξ, f t ξ ^ 2 ∂μ) atTop (𝓝 0))
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) :
    have := hQ.prob
    TendstoInMeasure (jointLaw P Q) (fun t q => weightedSum (q.2 t) fun τ : Fin t =>
      f t (θ τ q.1)) atTop fun _ => 0 := by
  intro _
  have := hθ.isProbabilityMeasure
  refine hQ.tendstoInMeasure_weightedSum (P := P) hQp hp (x := fun t ω τ => f t (θ τ ω))
    (.of_forall fun t => (Measurable.of_eval fun τ : Fin t =>
      (hfm t).comp (hθ.measurable τ)).aemeasurable) ?_
  have hnn : ∀ (t : ℕ) ω, 0 ≤ (t : ℝ)⁻¹ * ∑ τ : Fin t, f t (θ τ ω) ^ 2 := fun t ω => by positivity
  have h1 : TendstoInMeasure P (fun (t : ℕ) ω => √((t : ℝ)⁻¹ * ∑ τ : Fin t, f t (θ τ ω) ^ 2)) atTop
      fun _ => 0 := by
    refine tendstoInMeasure_of_integral_sq_le h0 ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    have h2 : ∀ τ : Fin t, Integrable (fun ω => f t (θ τ ω) ^ 2) P ∧
        ∫ ω, f t (θ τ ω) ^ 2 ∂P = ∫ ξ, f t ξ ^ 2 ∂μ := fun τ => by
      have h3 : MeasurePreserving (θ τ) P μ := ⟨hθ.measurable τ, hθ.law τ⟩
      refine ⟨h3.integrable_comp_of_integrable (hf t).integrable_sq, ?_⟩
      rw [← hθ.law τ, integral_map (hθ.measurable τ).aemeasurable
        ((hfm t).pow_const 2).aestronglyMeasurable]
    simp only [Real.sq_sqrt (hnn t _)]
    refine ⟨(integrable_finsetSum _ fun τ _ => (h2 τ).1).const_mul _, le_of_eq ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun τ _ => (h2 τ).1,
      sum_congr rfl fun τ _ => (h2 τ).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ ht']
  have h2 := tendstoInMeasure_comp h1 (g := fun y => y ^ 2) (by fun_prop)
  rw [zero_pow two_ne_zero] at h2
  exact h2.congr_left fun t => .of_forall fun ω => Real.sq_sqrt (hnn t ω)

end Averages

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

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)

include hv

/-- The second moment of the remainders, divided by `e²`, [tends to zero](goal) when [almost no item
is tied](hyp:h0) and [`e → 0`](hyp:he,he0). -/
theorem tendsto_integral_bidRemainder_sq [IsProbabilityMeasure μ]
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (h : ι → ℝ) :
    Tendsto (fun t => ∫ ξ, ((e t)⁻¹ * bidRemainder β (e t • h) (v · ξ)) ^ 2 ∂μ) atTop (𝓝 0) := by
  set m : ℕ → ℝ := fun t => μ.real (nearTies v β (2 * V * ‖e t • h‖)) with hm
  have hm0 : Tendsto m atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨r, hr, hr'⟩ := exists_measureReal_nearTies_lt hv h0 hη
    have h1 : Tendsto (fun t => 2 * V * ‖e t • h‖) atTop (𝓝 0) := by
      simpa using ((he.smul_const h).norm.const_mul (2 * V))
    filter_upwards [h1.eventually_lt_const hr] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (nearTies_mono ht.le) (measure_ne_top _ _)).trans_lt hr'
  have h1 := hm0.const_mul ((2 * V * ‖h‖) ^ 2)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun t => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [he0] with t ht
  have h2 : ∀ ξ, ((e t)⁻¹ * bidRemainder β (e t • h) (v · ξ)) ^ 2 ≤
      (2 * V * ‖h‖) ^ 2 * (nearTies v β (2 * V * ‖e t • h‖)).indicator 1 ξ := fun ξ => by
    have h3 := bidRemainder_sq_le (β := β) hv (e t • h) ξ
    rw [mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    refine h3.trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    ring
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((integrable_const (1 : ℝ)).indicator (measurableSet_nearTies hv β _)).const_mul _)
      (.of_forall h2)).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  exact integral_indicator_one (measurableSet_nearTies hv β _)

theorem memLp_scaled_bidRemainder [IsFiniteMeasure μ] (e : ℝ) (h : ι → ℝ) :
    MemLp (fun ξ => e⁻¹ * bidRemainder β (e • h) (v · ξ)) 2 μ :=
  (MemLp.of_bound (measurable_bidRemainder hv _ _).aestronglyMeasurable (2 * V * ‖e • h‖)
    (.of_forall fun ξ => abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))).const_mul _

include hθ

/-- **Claim 1 at a fixed direction, for the sample.** With [almost no item tied at `β`](hyp:h0) and
[`ε → 0`](hyp:he,he0), [`(P_t - P)(F(β + ε h) - F(β) - ε h · D_F) = o_p(ε / √t)`](goal). The budget
part of `D_F` is constant, so it drops out. -/
theorem claim_1_sample (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) (h : ι → ℝ) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) / e t *
      (sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • h) -
        sampleDiff μ v b (firstItems (θ · ω) t) β - e t * ∑ i, h i *
          (avgGrad v β (firstItems (θ · ω) t) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ))) atTop
      fun _ => 0 := by
  have := hθ.isProbabilityMeasure'
  refine (tendstoInMeasure_scaled_average hθ (fun t =>
    memLp_scaled_bidRemainder (β := β) hv (e t) h)
    (tendsto_integral_bidRemainder_sq hv h0 he he0 h)).congr_left fun t => .of_forall fun ω => ?_
  have h1 : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i * (e t • h) i) μ := fun i =>
    (integrable_topBidGrad hv β i).mul_const _
  have h2 : ∫ ξ, bidRemainder β (e t • h) (v · ξ) ∂μ =
      ∫ ξ, (topBid (β + e t • h) (v · ξ) - topBid β (v · ξ)) ∂μ -
        e t * ∑ i, h i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    simp only [bidRemainder]
    have h5 : Integrable (fun ξ => topBid (β + e t • h) (v · ξ) - topBid β (v · ξ)) μ :=
      (integrable_topBid hv _).sub (integrable_topBid hv _)
    rw [integral_sub h5 (integrable_finsetSum _ fun i _ => h1 i),
      integral_finsetSum _ fun i _ => h1 i, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, Pi.smul_apply, smul_eq_mul]; ring
  have h3 : ∑ τ : Fin t, bidRemainder β (e t • h) (v · (θ τ ω)) =
      ∑ τ : Fin t, (topBid (β + e t • h) (v · (θ τ ω)) - topBid β (v · (θ τ ω))) -
        e t * ∑ i, h i * ∑ τ : Fin t, topBidGrad β (v · (θ τ ω)) i := by
    simp only [bidRemainder]
    rw [sum_sub_distrib, sum_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, Pi.smul_apply, smul_eq_mul]; ring
  have h4 : ∑ i, h i * (avgGrad v β (firstItems (θ · ω) t) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) =
      (t : ℝ)⁻¹ * ∑ i, h i * ∑ τ : Fin t, topBidGrad β (v · (θ τ ω)) i -
        ∑ i, h i * ∫ ξ, topBidGrad β (v · ξ) i ∂μ := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [avgGrad, firstItems]; ring
  beta_reduce
  rw [sampleDiff_sub hv, h4, integral_const_mul, ← mul_sum, h2, h3]
  simp only [firstItems]
  ring

/-- **Claim 1 at a fixed direction, for the bootstrap.** For [exchangeable weights](hyp:hQ) with
[bounded moments of an order above two](hyp:hQp,hp), [`(P^b - P_t)(F(β + ε h) - F(β) - ε h · D_F) =
o_p(ε / √t)`](goal). -/
theorem claim_1_bootstrap (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ))
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) (h : ι → ℝ) :
    have := hQ.prob
    TendstoInMeasure (jointLaw P Q) (fun (t : ℕ) q => √(t : ℝ) / e t *
      (bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • h) -
        bootDiff v b (q.2 t) (firstItems (θ · q.1) t) β - e t * ∑ i, h i *
          ((t : ℝ)⁻¹ * ∑ τ, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i))) atTop
      fun _ => 0 := by
  intro _
  refine (tendstoInMeasure_weightedSum_bidRemainder hθ hv h0 hQ hQp hp he he0 h).congr_left
    fun t => .of_forall fun q => ?_
  have h3 : ∑ τ : Fin t, (q.2 t τ - 1) * ((e t)⁻¹ * bidRemainder β (e t • h) (v · (θ τ q.1))) =
      (e t)⁻¹ * (∑ τ : Fin t, (q.2 t τ - 1) *
        (topBid (β + e t • h) (v · (θ τ q.1)) - topBid β (v · (θ τ q.1))) -
          e t * ∑ i, h i * ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i) := by
    have h5 : e t * ∑ i, h i * ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i =
        ∑ τ : Fin t, (q.2 t τ - 1) * ∑ i, topBidGrad β (v · (θ τ q.1)) i * (e t • h) i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [h5, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [bidRemainder]; ring
  have h4 : ∑ i, h i * ((t : ℝ)⁻¹ * ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i) =
      (t : ℝ)⁻¹ * ∑ i, h i * ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad β (v · (θ τ q.1)) i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h6 : √(t : ℝ) * (t : ℝ)⁻¹ = (√(t : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  beta_reduce
  rw [bootDiff_sub, h4, weightedSum, h3, ← h6]
  simp only [firstItems]
  ring

omit [MeasurableSpace Ω] hθ in
theorem scaled_topBid_diff_le (e : ℝ) (y z : ι → ℝ) (ξ : Θ) :
    |e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid (β + e • z) (v · ξ))| ≤ V * ‖y - z‖ := by
  rcases eq_or_ne e 0 with rfl | he
  · obtain ⟨j⟩ := ‹Nonempty ι›
    simpa using mul_nonneg ((hv.nonneg j ξ).trans (hv.le j ξ)) (norm_nonneg (y - z))
  have h1 := abs_topBid_sub_le (hv.nonneg · ξ) (hv.le · ξ) (β + e • z) (β + e • y)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h1
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr he)]
  linarith

omit [MeasurableSpace Ω] hθ in
/-- Differences at nearby directions have [a vanishing second moment](goal). -/
theorem tendsto_integral_topBid_diff_sq [IsProbabilityMeasure μ] {y z : ℕ → ι → ℝ}
    (hyz : Tendsto (fun t => ‖y t - z t‖) atTop (𝓝 0)) :
    Tendsto (fun t => ∫ ξ, ((e t)⁻¹ * (topBid (β + e t • y t) (v · ξ) -
      topBid (β + e t • z t) (v · ξ))) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := (hyz.const_mul V).pow 2
  rw [mul_zero, zero_pow two_ne_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun t => integral_nonneg fun _ => sq_nonneg _) fun t => ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const
    ((V * ‖y t - z t‖) ^ 2)) (.of_forall fun ξ => ?_)).trans_eq (by simp)
  exact sq_le_sq' (abs_le.mp (scaled_topBid_diff_le hv (e t) (y t) (z t) ξ)).1
    (abs_le.mp (scaled_topBid_diff_le hv (e t) (y t) (z t) ξ)).2

omit [MeasurableSpace Ω] hθ in
theorem measurable_topBid_diff (e : ℝ) (y z : ι → ℝ) : Measurable fun ξ =>
    e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid (β + e • z) (v · ξ)) :=
  ((measurable_topBid hv _).sub (measurable_topBid hv _)).const_mul _

omit [MeasurableSpace Ω] hθ in
theorem memLp_topBid_diff [IsFiniteMeasure μ] (e : ℝ) (y z : ι → ℝ) : MemLp (fun ξ =>
    e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid (β + e • z) (v · ξ))) 2 μ :=
  MemLp.of_bound (measurable_topBid_diff hv e y z).aestronglyMeasurable (V * ‖y - z‖)
    (.of_forall fun ξ => scaled_topBid_diff_le hv e y z ξ)

/-- **Claim 2 along deterministic directions, for the sample.** For [directions with `‖h - s‖ →
0`](hyp:hyz), [`(P_t - P)(F(β + ε h) - F(β + ε s)) = o_p(ε / √t)`](goal). No smoothness is
needed. -/
theorem claim_2_sample {y z : ℕ → ι → ℝ} (hyz : Tendsto (fun t => ‖y t - z t‖) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) / e t *
      (sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • y t) -
        sampleDiff μ v b (firstItems (θ · ω) t) (β + e t • z t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure'
  refine (tendstoInMeasure_scaled_average hθ (fun t => memLp_topBid_diff (β := β) hv (e t) (y t)
    (z t)) (tendsto_integral_topBid_diff_sq hv hyz)).congr_left fun t => .of_forall fun ω => ?_
  beta_reduce
  rw [sampleDiff_sub hv, integral_const_mul, ← mul_sum]
  simp only [firstItems]
  ring

/-- **Claim 2 along deterministic directions, for the bootstrap.** For [exchangeable
weights](hyp:hQ) with [bounded moments of an order above two](hyp:hQp,hp) and [directions with
`‖h - s‖ → 0`](hyp:hyz), [`(P^b - P_t)(F(β + ε h) - F(β + ε s)) = o_p(ε / √t)`](goal). -/
theorem claim_2_bootstrap (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p)
    (hp : 2 < p) {y z : ℕ → ι → ℝ} (hyz : Tendsto (fun t => ‖y t - z t‖) atTop (𝓝 0)) :
    have := hQ.prob
    TendstoInMeasure (jointLaw P Q) (fun (t : ℕ) q => √(t : ℝ) / e t *
      (bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • y t) -
        bootDiff v b (q.2 t) (firstItems (θ · q.1) t) (β + e t • z t))) atTop fun _ => 0 := by
  intro _
  have := hθ.isProbabilityMeasure'
  refine (tendstoInMeasure_weightedSum_of_sq hθ (fun t => memLp_topBid_diff (β := β) hv (e t) (y t)
    (z t)) (fun t => measurable_topBid_diff hv _ _ _) (tendsto_integral_topBid_diff_sq hv hyz) hQ
      hQp hp).congr_left fun t => .of_forall fun q => ?_
  have h6 : √(t : ℝ) * (t : ℝ)⁻¹ = (√(t : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  beta_reduce
  rw [bootDiff_sub, weightedSum, ← h6]
  simp only [firstItems, mul_left_comm _ (e t)⁻¹, ← mul_sum]
  ring

/-! ### Claim 3 -/

omit [MeasurableSpace Ω] hθ hv in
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

/-- **Claim 3 with the factor `1/2`.** Let [the mean highest bid be `C²` at `β`](hyp:hβ,hc), and let
[`ε → 0`](hyp:he,he0) with [`t ε²` bounded away from zero](hyp:ha,hea). Over a [bounded set `K` of
directions](hyp:hK), [`sup |P_t (F(β + ε h) - F(β) - ε h · D_F - (ε²/2) h · 𝓗 h)| = o_p(ε / √t +
ε²)`](goal). -/
theorem claim_3_uniform (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {a : ℝ} (ha : 0 < a)
    (hea : ∀ᶠ t : ℕ in atTop, a ≤ t * e t ^ 2) {K : Set (ι → ℝ)} (hK : Bornology.IsBounded K)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℕ => P {ω | ∃ h ∈ K, δ * (e t / √(t : ℝ) + e t ^ 2) ≤
      |localError μ v b β 2⁻¹ (firstItems (θ · ω) t) (e t) h|}) atTop (𝓝 0) := by
  classical
  have := hθ.isProbabilityMeasure
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  -- choose a bad direction whenever there is one
  set A : ℕ → Ω → Prop := fun t ω => ∃ h ∈ K, δ * (e t / √(t : ℝ) + e t ^ 2) ≤
    |localError μ v b β 2⁻¹ (firstItems (θ · ω) t) (e t) h| with hA
  set y : ℕ → Ω → ι → ℝ := fun t ω => if h : A t ω then h.choose else 0 with hy
  have hyb : BoundedInProbability P y := by
    intro η hη
    refine ⟨|R| + 1, by positivity, .of_forall fun t => ?_⟩
    refine (measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty).trans_le zero_le
    rw [Set.mem_ofPred_eq] at hω
    refine absurd hω (not_lt.mpr ?_)
    by_cases h : A t ω
    · simp only [hy, h, dite_true]
      exact (hR _ h.choose_spec.1).trans ((le_abs_self R).trans (by linarith))
    · simp only [hy, h, dite_false, norm_zero]
      positivity
  have h1 := tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc he he0 ha hea hyb) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0] with t ht
  refine measure_mono fun ω hω => ?_
  have h2 : A t ω := hω
  have h3 := h2.choose_spec.2
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero]
  have h4 : y t ω = h2.choose := by simp only [hy, h2, dite_true]
  rw [h4]
  rw [localError_half_eq _ ht.ne', abs_mul, abs_of_pos (pow_pos ht 2)] at h3
  have h5 : 0 ≤ e t / √(t : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos ht 2)
  nlinarith

end Claims

/-- **Claims 1 to 3 in a market with two competing buyers.** Buyer 1 values every item at `1` and
buyer 2 values item `u` in `[0, 1]` at `2 u`. With multinomial weights, steps `t ^ (-1/5)`, the
direction `(1, -1)`, and directions that approach it at the rate `1 / t`, [the four processes of
Claims 1 and 2 are negligible, and the error of Claim 3 is negligible uniformly over the unit
ball](goal). -/
theorem localClaims_witness (b : Fin 2 → ℝ) :
    let e : ℕ → ℝ := fun t => (t : ℝ) ^ (-(1 / 5) : ℝ)
    let h : Fin 2 → ℝ := ![1, -1]
    let z : ℕ → Fin 2 → ℝ := fun t => (1 - (t : ℝ)⁻¹) • h
    TendstoInMeasure unitItems (fun (t : ℕ) s => √(t : ℝ) / e t *
      (sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • h) -
        sampleDiff unitSupply stepValue b (firstItems s t) stepBeta - e t * ∑ i, h i *
          (avgGrad stepValue stepBeta (firstItems s t) i -
            ∫ u, topBidGrad stepBeta (stepValue · u) i ∂unitSupply))) atTop (fun _ => 0) ∧
    TendstoInMeasure (jointLaw unitItems multinomialWeights) (fun (t : ℕ) q => √(t : ℝ) / e t *
      (bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • h) -
        bootDiff stepValue b (q.2 t) (firstItems q.1 t) stepBeta - e t * ∑ i, h i *
          ((t : ℝ)⁻¹ * ∑ τ : Fin t, (q.2 t τ - 1) * topBidGrad stepBeta (stepValue · (q.1 τ)) i)))
      atTop (fun _ => 0) ∧
    TendstoInMeasure unitItems (fun (t : ℕ) s => √(t : ℝ) / e t *
      (sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • h) -
        sampleDiff unitSupply stepValue b (firstItems s t) (stepBeta + e t • z t))) atTop
      (fun _ => 0) ∧
    TendstoInMeasure (jointLaw unitItems multinomialWeights) (fun (t : ℕ) q => √(t : ℝ) / e t *
      (bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • h) -
        bootDiff stepValue b (q.2 t) (firstItems q.1 t) (stepBeta + e t • z t))) atTop
      (fun _ => 0) ∧
    ∀ δ > 0, Tendsto (fun t : ℕ => unitItems {s | ∃ y ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1,
      δ * (e t / √(t : ℝ) + e t ^ 2) ≤ |localError unitSupply stepValue b stepBeta 2⁻¹
        (firstItems s t) (e t) y|}) atTop (𝓝 0) := by
  intro e h z
  have hv := isBoundedValuation_stepValue
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  have hc := contDiffAt_stepMarket 2
  have h0 := ae_untied_of_contDiffAt hv stepBeta_pos hc
  have hyz : Tendsto (fun t => ‖(fun _ : ℕ => h) t - z t‖) atTop (𝓝 0) := by
    have h4 : ∀ t : ℕ, h - z t = (t : ℝ)⁻¹ • h := fun t => by
      simp only [z, sub_smul, one_smul, sub_sub_cancel]
    simp only [h4]
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const h).norm
  have hea : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * e t ^ 2 := by
    filter_upwards [h3.eventually_ge_atTop 1] with t ht
    have h5 := pow_le_pow_left₀ zero_le_one ht 2
    rwa [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)] at h5
  exact ⟨claim_1_sample hθ hv h0 h1 h2 h,
    claim_1_bootstrap hθ hv h0 hQ hQp (by norm_num) h1 h2 h, claim_2_sample hθ hv hyz,
    claim_2_bootstrap hθ hv hQ hQp (by norm_num) hyz, fun δ hδ =>
      claim_3_uniform hθ hv stepBeta_pos hc h1 h2 one_pos hea Metric.isBounded_closedBall hδ⟩

end ExperimentLib.LiaoKroerBootstrap
