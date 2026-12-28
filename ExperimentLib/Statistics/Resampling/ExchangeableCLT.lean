module

public import ExperimentLib.ForMathlib.Probability.CramerWold
public import ExperimentLib.Statistics.Resampling.ExchangeableWeights
public import ExperimentLib.Statistics.Resampling.PermutationCLT

/-!
# The central limit theorem for exchangeable bootstrap weights

For exchangeable weights with limiting variance `c²` and moments of an order above two that are
bounded over the sample size, and for bounded data whose sample covariances converge to `S`, the sum
`t^(-1/2) ∑ (W τ - 1) x τ` converges in distribution to `N(0, c² S)`. The data are fixed here, so
this is the conditional limit theorem of the exchangeable bootstrap. Præstgaard and Wellner prove
the result for general empirical processes; the proof here conditions on the values of the weights
and uses the combinatorial central limit theorem for their random order.

## Main results

* `HasUniformWeightMoment.tendsto_prob_max`: no weight is of order `√t`.
* `IsExchangeableWeights.tendsto_integral`: the theorem for scalar data.
* `IsExchangeableWeights.tendsto_integral_multivariate`: the theorem for vectors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BoundedContinuousFunction ENNReal

namespace ExperimentLib.Statistics.Resampling

variable {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}

/-- [The scaled sum of the data with centered weights](goal), `t^(-1/2) ∑ (w τ - 1) x τ`. -/
noncomputable def weightedSum {t : ℕ} (w x : Fin t → ℝ) : ℝ :=
  (√(t : ℝ))⁻¹ * ∑ τ, (w τ - 1) * x τ

theorem measurable_weightedSum {t : ℕ} (x : Fin t → ℝ) : Measurable (weightedSum · x) := by
  unfold weightedSum; fun_prop

/-- [Averaging over the order of the weights does not change means](goal). -/
theorem IsExchangeableWeights.integral_eq_permAverage (h : IsExchangeableWeights Q c) {t : ℕ}
    (x : Fin t → ℝ) (g : ℝ →ᵇ ℝ) : ∫ w, g (weightedSum w x) ∂Q t =
      ∫ w, permAverage (fun π => g (permSum (fun τ => w τ - 1) x π)) ∂Q t := by
  have := h.prob t
  have hm : ∀ π : Equiv.Perm (Fin t), Measurable fun w : Fin t → ℝ => w ∘ π := fun π => by
    unfold Function.comp; fun_prop
  have hgm : Measurable fun w => g (weightedSum w x) :=
    g.continuous.measurable.comp (measurable_weightedSum x)
  have h1 : ∀ π : Equiv.Perm (Fin t),
      ∫ w, g (permSum (fun τ => w τ - 1) x π) ∂Q t = ∫ w, g (weightedSum w x) ∂Q t := fun π => by
    conv_rhs => rw [← h.exchangeable t π]
    rw [integral_map (hm π).aemeasurable hgm.aestronglyMeasurable]
    rfl
  have h2 : ∀ π : Equiv.Perm (Fin t),
      Integrable (fun w => g (permSum (fun τ => w τ - 1) x π)) (Q t) := fun π =>
    .of_bound (hgm.comp (hm π)).aestronglyMeasurable ‖g‖ (.of_forall fun w => g.norm_coe_le_norm _)
  simp only [permAverage]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => h2 π]
  simp only [h1, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr t.factorial_ne_zero)]

/-- [With moments of order `p > 2`](hyp:hp) [that are bounded over the sample
size](hyp:hQ), [the largest weight is of smaller order than `√t` in probability](goal). -/
theorem HasUniformWeightMoment.tendsto_prob_max (hQ : HasUniformWeightMoment Q p) (hp : 2 < p)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => Q t {w | δ ≤ ‖fun τ => w τ - 1‖ / √(t : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hQ
  set r : ℕ → ℝ := fun t => δ * √(t : ℝ) / 2 with hr
  have hsqrt : Tendsto (fun t : ℕ => √(t : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr1 : ∀ᶠ t in atTop, 1 ≤ r t := by
    filter_upwards [hsqrt.eventually_ge_atTop (2 / δ)] with t ht
    rw [div_le_iff₀ hδ] at ht
    simp only [hr]; linarith
  have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal (t * (|C| / r t ^ p))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ => |C| * (2 / δ) ^ p * (t : ℝ) ^ (-(p / 2 - 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < p / 2 - 1)).comp
        tendsto_natCast_atTop_atTop).const_mul (|C| * (2 / δ) ^ p)
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    congr 1
    have h3 : r t ^ p = (δ / 2) ^ p * (t : ℝ) ^ (p / 2) := by
      have h5 : r t = δ / 2 * √(t : ℝ) := by simp only [hr]; ring
      rw [h5, Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
        ← Real.rpow_mul h0.le]
      congr 2; ring
    have h4 : (2 / δ) ^ p = ((δ / 2) ^ p)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [h3, h4, neg_sub, Real.rpow_sub h0, Real.rpow_one]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hr1, eventually_gt_atTop 0] with t h1 ht
  have h0 : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr h0
  have hrp : 0 < r t ^ p := Real.rpow_pos_of_pos (by linarith) _
  have hsub : {w : Fin t → ℝ | δ ≤ ‖fun τ => w τ - 1‖ / √(t : ℝ)} ⊆
      ⋃ τ ∈ (univ : Finset (Fin t)),
        {w | ENNReal.ofReal (r t ^ p) ≤ ENNReal.ofReal (|w τ| ^ p)} := by
    intro w hw
    rw [Set.mem_ofPred_eq, le_div_iff₀ hs] at hw
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    have h2 : ∀ τ, |w τ| < r t := fun τ => by
      by_contra h3
      exact absurd (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) (not_lt.mp h3)
        (by linarith : 0 ≤ p))) (not_le.mpr (hne τ (mem_univ τ)))
    have h3 : ‖fun τ => w τ - 1‖ < δ * √(t : ℝ) := by
      refine (pi_norm_lt_iff (by positivity)).mpr fun τ => ?_
      rw [Real.norm_eq_abs]
      have h4 := abs_sub (w τ) 1
      have h5 := h2 τ
      simp only [hr] at h1 h5
      rw [abs_one] at h4
      linarith
    exact absurd hw (not_le.mpr h3)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have habs : ∀ τ : Fin t, Measurable fun w : Fin t → ℝ => ENNReal.ofReal (|w τ| ^ p) := fun τ => by
    have h3 : Measurable fun w : Fin t → ℝ => |w τ| :=
      continuous_abs.measurable.comp (measurable_pi_apply τ)
    exact (h3.pow_const p).ennreal_ofReal
  have h2 : ∀ τ : Fin t, Q t {w | ENNReal.ofReal (r t ^ p) ≤ ENNReal.ofReal (|w τ| ^ p)} ≤
      ENNReal.ofReal (|C| / r t ^ p) := fun τ => by
    rw [ENNReal.ofReal_div_of_pos hrp]
    refine (meas_ge_le_lintegral_div (habs τ).aemeasurable (ENNReal.ofReal_pos.mpr hrp).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right ((hC t τ).trans
        (ENNReal.ofReal_le_ofReal (le_abs_self C))) _)
  refine (sum_le_sum fun τ _ => h2 τ).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul h0.le,
    ENNReal.ofReal_natCast]

/-- **The exchangeable bootstrap, scalar data.** Let the weights be [exchangeable with limiting
variance `c²`](hyp:h) and [moments of an order above two bounded over the sample size](hyp:hQ,hp).
For fixed data that are [bounded](hyp:hx) with [sample variances that converge to `s`](hyp:hs),
[`t^(-1/2) ∑ (W τ - 1) x τ` converges in distribution to `N(0, c² s)`](goal). -/
theorem IsExchangeableWeights.tendsto_integral (h : IsExchangeableWeights Q c)
    (hQ : HasUniformWeightMoment Q p) (hp : 2 < p) {x : ∀ t, Fin t → ℝ} {M s : ℝ}
    (hx : ∀ t τ, |x t τ| ≤ M) (hs : Tendsto (fun t => dataVar (x t)) atTop (𝓝 s)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ w, g (weightedSum w (x t)) ∂Q t) atTop
      (𝓝 (∫ y, g y ∂gaussianReal 0 (c ^ 2 * s).toNNReal)) := by
  have := h.prob
  set G := ∫ y, g y ∂gaussianReal 0 (c ^ 2 * s).toNNReal
  -- the mean over the order of the weights, as a function of the weights
  let H : ∀ t, (Fin t → ℝ) → ℝ := fun t w =>
    permAverage fun π => g (permSum (fun τ => w τ - 1) (x t) π)
  let A : ∀ t, (Fin t → ℝ) → ℝ := fun t w => (t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2
  let B : ∀ t, (Fin t → ℝ) → ℝ := fun t w => ‖fun τ => w τ - 1‖ / √(t : ℝ)
  -- centered weights with a small largest weight and mean square near `c²` give means near `G`
  have key : ∀ ε > 0, ∃ δ > 0, ∀ᶠ t in atTop, ∀ w : Fin t → ℝ, ∑ τ, w τ = (t : ℝ) →
      |A t w - c ^ 2| < δ → B t w < δ → |H t w - G| < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have h1 : ∀ k : ℕ, ∃ t ≥ k, ∃ w : Fin t → ℝ, ∑ τ, w τ = (t : ℝ) ∧
        |A t w - c ^ 2| < 1 / ((k : ℝ) + 1) ∧ B t w < 1 / ((k : ℝ) + 1) ∧ ε ≤ |H t w - G| :=
      fun k => frequently_atTop.mp (hcon (1 / ((k : ℝ) + 1)) (by positivity)) k
    choose n hn w hw1 hw2 hw3 hw4 using h1
    have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
    have h2 := tendsto_permAverage hnt (u := fun k τ => w k τ - 1) (x := fun k => x (n k))
      (V := c ^ 2) (s := s) (fun k => by rw [sum_sub_distrib, hw1]; simp) (fun k => hx (n k))
      (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun k => (hw2 k).le) tendsto_one_div_add_atTop_nhds_zero_nat))
      (hs.comp hnt) (squeeze_zero (fun _ => by positivity) (fun k => (hw3 k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat) g
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp h2 ε hε).exists
    exact absurd (hw4 k) (not_le.mpr hk)
  have hHm : ∀ t, Measurable (H t) := fun t => by
    refine (Finset.measurable_fun_sum _ fun π _ => g.continuous.measurable.comp ?_).const_mul _
    unfold permSum; fun_prop
  have hHb : ∀ t w, |H t w| ≤ ‖g‖ := fun t w => by
    have h0 : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr t.factorial_pos
    simp only [H, permAverage]
    rw [abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun π _ => g.norm_coe_le_norm _).trans_eq ?_)
    simp [Fintype.card_perm]
  have hGb : |G| ≤ ‖g‖ := by
    have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 (c ^ 2 * s).toNNReal)
      (.of_forall g.norm_coe_le_norm)
    simpa using this
  have hHi : ∀ t, Integrable (H t) (Q t) := fun t =>
    .of_bound (hHm t).aestronglyMeasurable ‖g‖ (.of_forall (hHb t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := key (ε / 2) (half_pos hε)
  have h2 := (h.tendsto_var δ hδ).add (hQ.tendsto_prob_max hp hδ)
  rw [add_zero] at h2
  have h3 : Tendsto (fun t => 2 * ‖g‖ * (Q t {w | δ ≤ |A t w - c ^ 2|} +
      Q t {w | δ ≤ B t w}).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).const_mul (2 * ‖g‖)
  filter_upwards [h1, h3.eventually_lt_const (half_pos hε)] with t h4 h5
  rw [Real.dist_eq, h.integral_eq_permAverage]
  change |∫ w, H t w ∂Q t - G| < ε
  set D : Set (Fin t → ℝ) := {w | δ ≤ |A t w - c ^ 2|} ∪ {w | δ ≤ B t w} with hD
  have hDm : MeasurableSet D := by
    refine (measurableSet_le measurable_const ?_).union (measurableSet_le measurable_const ?_)
    · simp only [A]; fun_prop
    · simp only [B]; fun_prop
  have h6 : ∫ w, H t w ∂Q t - G = ∫ w, (H t w - G) ∂Q t := by
    rw [integral_sub (hHi t) (integrable_const _)]; simp
  have h7 : ∀ᵐ w ∂Q t, |H t w - G| ≤ ε / 2 + D.indicator (fun _ => 2 * ‖g‖) w := by
    filter_upwards [h.sum_eq t] with w hw
    by_cases hwD : w ∈ D
    · rw [Set.indicator_of_mem hwD]
      have := abs_sub (H t w) G
      linarith [hHb t w]
    · rw [Set.indicator_of_notMem hwD, add_zero]
      simp only [hD, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hwD
      exact (h4 w hw hwD.1 hwD.2).le
  rw [h6]
  refine abs_integral_le_integral_abs.trans_lt ((integral_mono_ae
    ((hHi t).sub (integrable_const _)).abs ((integrable_const _).add
      ((integrable_const _).indicator hDm)) h7).trans_lt ?_)
  rw [integral_add' (integrable_const _) ((integrable_const _).indicator hDm),
    integral_indicator_const _ hDm]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h8 : (Q t).real D ≤ (Q t {w | δ ≤ |A t w - c ^ 2|} + Q t {w | δ ≤ B t w}).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_union_le _ _)
  have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 2 * ‖g‖)
  linarith

/-- **The exchangeable bootstrap, vectors.** Let the weights be [exchangeable with limiting variance
`c²`](hyp:h) and [moments of an order above two bounded over the sample size](hyp:hQ,hp). For fixed
vectors that are [bounded](hyp:hx), and whose [sample covariances converge to `S`](hyp:hs), [the
vector `t^(-1/2) ∑ (W τ - 1) x τ` converges in distribution to `N(0, c² S)`](goal). -/
theorem IsExchangeableWeights.tendsto_integral_multivariate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : IsExchangeableWeights Q c) (hQ : HasUniformWeightMoment Q p) (hp : 2 < p)
    {x : ∀ t, Fin t → ι → ℝ} {M : ℝ} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hx : ∀ t τ i, |x t τ i| ≤ M)
    (hs : ∀ a : ι → ℝ, Tendsto (fun t => dataVar fun τ => a ⬝ᵥ x t τ) atTop (𝓝 (a ⬝ᵥ S *ᵥ a)))
    (g : EuclideanSpace ℝ ι →ᵇ ℝ) :
    Tendsto (fun t => ∫ w, g (WithLp.toLp 2 fun i => weightedSum w (x t · i)) ∂Q t) atTop
      (𝓝 (∫ y, g y ∂multivariateGaussian 0 (c ^ 2 • S))) := by
  have := h.prob
  have hm : ∀ t, Measurable fun w : Fin t → ℝ =>
      (WithLp.toLp 2 fun i => weightedSum w (x t · i) : EuclideanSpace ℝ ι) := fun t =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => measurable_weightedSum _)
  have h1 : TendstoInDistribution (fun (t : ℕ) (w : Fin t → ℝ) =>
      (WithLp.toLp 2 fun i => weightedSum w (x t · i) : EuclideanSpace ℝ ι)) atTop id Q
      (multivariateGaussian 0 (c ^ 2 • S)) := by
    refine TendstoInDistribution.multivariateGaussian_of_linear (hS.smul (sq_nonneg c))
      (fun t => (hm t).aemeasurable) fun a => ?_
    have h2 : ∀ t (w : Fin t → ℝ), ∑ k, a k * weightedSum w (x t · k) =
        weightedSum w fun τ => a ⬝ᵥ x t τ := fun t w => by
      simp only [weightedSum, dotProduct, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun τ _ => sum_congr rfl fun k _ => by ring
    simp only [h2]
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun t => (measurable_weightedSum _).aemeasurable) aemeasurable_id).mpr fun g => ?_
    have h3 : a ⬝ᵥ (c ^ 2 • S) *ᵥ a = c ^ 2 * (a ⬝ᵥ S *ᵥ a) := by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [h3]
    refine h.tendsto_integral hQ hp (M := ∑ i, |a i| * M) (fun t τ => ?_) (hs a) g
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hx t τ i) (abs_nonneg _)
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun t => (hm t).aemeasurable) aemeasurable_id).mp h1 g

end ExperimentLib.Statistics.Resampling
