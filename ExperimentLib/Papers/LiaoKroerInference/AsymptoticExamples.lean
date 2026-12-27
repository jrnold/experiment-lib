module

public import ExperimentLib.Economics.Market.BudgetSplitVariance
public import ExperimentLib.Economics.Market.HessianFree
public import ExperimentLib.Economics.Market.MarketCovariance
public import ExperimentLib.Economics.Market.MultiplierRegion
public import ExperimentLib.Papers.LiaoKroerInference.Consistency
public import ExperimentLib.Papers.LiaoKroerInference.SampleExamples
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Limit laws of Liao and Kroer in small markets

One buyer values the items at `1/2` and `3/2` with equal probability. With budget `1/2` the buyer is
paced, with limit multiplier `1/2`; with budget `2` the buyer is not paced, and revenue is the mean
value. These markets witness that the hypotheses of the limit theorems can hold, and refute the
printed forms of Equation (26), Theorem 14, and Equation (29).

## Main results

* `region_counterexample`: Equation (26) as printed has the wrong coverage.
* `effect_counterexample`: the estimator of Theorem 14 as printed has no limit law.
* `effect_interval_counterexample`: Equation (29) as printed has limiting coverage zero or one.
* `pacing_limit_witness`, `revenue_interval_witness`, `fisher_limit_witness`,
  `effect_limit_witness`: the theorems apply.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Statistics.Asymptotics TauCeti.Probability

/-- The value `3/2` or `1/2` of an item. -/
noncomputable def spreadValue (x : Bool) : ℝ := if x then 3 / 2 else 1 / 2

/-- The law of a sequence of independent items, each `true` or `false` with probability one half. -/
noncomputable abbrev coinSequence : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => fairCoin

theorem spreadValue_bounded : IsBoundedValuation (fun _ : Unit => spreadValue) (3 / 2) :=
  ⟨fun _ => .of_discrete, fun _ x => by cases x <;> norm_num [spreadValue],
    fun _ x => by cases x <;> norm_num [spreadValue]⟩

theorem integral_spreadValue : ∫ x, spreadValue x ∂fairCoin = 1 := by
  rw [integral_fairCoin]; norm_num [spreadValue]

@[simp] theorem oneBuyer_topBidGrad (β w : Unit → ℝ) (i : Unit) : topBidGrad β w i = w i := by
  simp [topBidGrad]

/-- The paced market: budget `1/2` and [limit multiplier `1/2`](goal). -/
theorem spread_isLimitLFM (B : ℝ) (hB : 0 < B) :
    IsLimitLFM fairCoin (fun _ : Unit => spreadValue) (fun _ => B) (fun _ => B) fun _ _ => 1 := by
  have := oneBuyer_isLimitLFM (μ := fairCoin) (w := spreadValue) (B := B)
    (by rw [integral_spreadValue]; exact one_pos) hB
  simpa only [integral_spreadValue, div_one] using this

theorem spread_isLimitFPPE : IsLimitFPPE fairCoin (fun _ : Unit => spreadValue) (fun _ => 1 / 2)
    (fun _ => 1 / 2) fun _ _ => 1 :=
  (spread_isLimitLFM (1 / 2) (by norm_num)).isLimitFPPE fun _ => by norm_num

/-- [The multiplier of the paced buyer has a positive asymptotic variance](goal). -/
theorem spread_isUnit : IsUnit (multiplierVar fairCoin (fun _ : Unit => spreadValue)
    (fun _ => 1 / 2) (fun _ => 1 / 2) (pacedBuyers fun _ => 1 / 2) +
      (1 - coordProj (pacedBuyers fun _ : Unit => (1 / 2 : ℝ)))) := by
  have hJ : pacedBuyers (fun _ : Unit => (1 / 2 : ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => by
      change (1 / 2 : ℝ) < 1
      norm_num
  have h1 : coordProj (Set.univ : Set Unit) = 1 := by
    simp only [coordProj, Set.mem_univ, ↓reduceIte, diagonal_one]
  have hc := oneBuyer_SMO (μ := fairCoin) (w := spreadValue) fun _ => 1 / 2
  have hH := isUnit_projected_hessian (b := fun _ => 1 / 2) spreadValue_bounded
    (fun _ => by norm_num) (fun _ : Unit => (by norm_num : (0 : ℝ) < 1 / 2)) hc Set.univ
  rw [h1, one_mul, mul_one, sub_self, add_zero] at hH
  have hΩ : IsUnit (limitWinCov fairCoin (fun _ : Unit => spreadValue) fun _ => 1 / 2) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_unique]
    simp only [limitWinCov, of_apply, oneBuyer_topBidGrad, integral_spreadValue]
    rw [integral_fairCoin]
    norm_num [spreadValue]
  rw [hJ, h1, sub_self, add_zero, multiplierVar_univ spreadValue_bounded
    (fun _ => by norm_num) hc]
  have hH' : IsUnit (hessianMatrix fairCoin (fun _ : Unit => spreadValue) (fun _ => 1 / 2)
      fun _ => 1 / 2)⁻¹ := isUnit_nonsing_inv_iff.mpr hH
  exact (hH'.mul hΩ).mul hH'

/-- [The `39/40` quantile of the standard normal law](goal). -/
theorem cdf_quantile_stdNormal :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - 1 / 20 / 2)) = 1 - 1 / 20 / 2 :=
  cdf_quantile_gaussianReal 0 one_ne_zero ⟨by norm_num, by norm_num⟩

/-- [Equilibria of all sampled markets can be selected](goal). -/
theorem exists_isPacingSequence {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
    {v : ι → Θ → ℝ} {V : ℝ} (hv : IsBoundedValuation v V) {b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (P : Measure (ℕ → Θ)) : ∃ β' x', IsPacingSequence P v b (fun τ s => s τ) β' x' := by
  have key : ∀ (t : ℕ) (s : ℕ → Θ), ∃ q : (ι → ℝ) × (ι → Fin t → ℝ), t ≠ 0 →
      IsLimitFPPE (sampleSupply t) (sampleValue v (firstItems s t)) b q.1 q.2 := fun t s => by
    by_cases ht : t = 0
    · exact ⟨(0, 0), fun h => absurd ht h⟩
    · have : NeZero t := ⟨ht⟩
      obtain ⟨y, z, h⟩ := exists_isLimitFPPE (μ := sampleSupply t) (hv.sample (firstItems s t)) hb
      exact ⟨(y, z), fun _ => h⟩
  choose q hq using key
  exact ⟨fun t s => (q t s).1, fun t s => (q t s).2, fun t ht => .of_forall fun s => hq t s ht⟩

/-- The step `(t + 1)^{-1/4}` satisfies [the rate conditions](goal). -/
noncomputable def quarterStep (t : ℕ) : ℝ := (√√((t : ℝ) + 1))⁻¹

theorem quarterStep_pos (t : ℕ) : 0 < quarterStep t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

theorem tendsto_sqrt_natCast_add_one : Tendsto (fun t : ℕ => √((t : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem tendsto_quarterStep : Tendsto quarterStep atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_sqrt_natCast_add_one)

theorem tendsto_sqrt_mul_quarterStep :
    Tendsto (fun t : ℕ => √(t : ℝ) * quarterStep t) atTop atTop := by
  have h1 : Tendsto (fun t : ℕ => √√((t : ℝ) + 1) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (Real.tendsto_sqrt_atTop.comp tendsto_sqrt_natCast_add_one)
  refine tendsto_atTop_mono (fun t => ?_) h1
  set r := √√((t : ℝ) + 1) with hr
  have h2 : r ^ 2 = √((t : ℝ) + 1) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : 1 ≤ r := by
    rw [hr, Real.one_le_sqrt, Real.one_le_sqrt]
    exact le_add_of_nonneg_left (Nat.cast_nonneg t)
  have h4 : √((t : ℝ) + 1) ≤ √(t : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t), Real.sqrt_nonneg (t : ℝ)]
  rw [quarterStep, ← hr, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The region of Equation (26) as printed has the wrong coverage.** One paced buyer has budget
`1/2` and values the items at `1/2` or `3/2`. For some level `α` strictly between 0 and 1, with [`q`
the `1 - α` quantile of `χ²_1`](goal:1), [the region with radius `q` covers the multiplier with
probability tending to a limit other than `1 - α`](goal:2), and [the region with radius `√q` has
limiting coverage `1 - α`](goal:3). -/
theorem region_counterexample :
    ∃ α q c : ℝ, 0 < α ∧ α < 1 ∧
      (chiSquaredMeasure (Fintype.card Unit)).real (Set.Iic q) = 1 - α ∧ c ≠ 1 - α ∧
      ∃ β' x', IsPacingSequence coinSequence (fun _ : Unit => spreadValue) (fun _ => 1 / 2)
          (fun τ s => s τ) β' x' ∧
        (Tendsto (fun t : ℕ => coinSequence.real {s | (fun _ => 1 / 2) ∈ confidenceEllipsoid
          (β' t s) (multiplierVarHat (fun _ => spreadValue) (firstItems s t) (x' t s)
            (pinvHat (fun _ => spreadValue) (fun _ => 1 / 2) (firstItems s t) (β' t s)
              (quarterStep t) (quarterStep t))) (q / √t)}) atTop (𝓝 c)) ∧
        Tendsto (fun t : ℕ => coinSequence.real {s | (fun _ => 1 / 2) ∈ confidenceEllipsoid
          (β' t s) (multiplierVarHat (fun _ => spreadValue) (firstItems s t) (x' t s)
            (pinvHat (fun _ => spreadValue) (fun _ => 1 / 2) (firstItems s t) (β' t s)
              (quarterStep t) (quarterStep t))) (√q / √t)}) atTop (𝓝 (1 - α)) := by
  have hk : (0 : ℝ) < Fintype.card Unit := by simp
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  set F : ℝ → ℝ := fun y => (chiSquaredMeasure (Fintype.card Unit)).real (Set.Iic y) with hF
  have h0 : 0 < F 4 := measureReal_nonneg.trans_lt
    (chiSquared_Iic_strictMono hk le_rfl (by norm_num : (0 : ℝ) < 4))
  have h1 : F 4 < 1 := (chiSquared_Iic_strictMono hk (by norm_num)
    (by norm_num : (4 : ℝ) < 5)).trans_le measureReal_le_one
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence spreadValue_bounded
    (fun _ : Unit => (by norm_num : (0 : ℝ) < 1 / 2)) coinSequence
  have hp : ∀ _ : Unit, (1 / 2 : ℝ) < 1 := fun _ => by norm_num
  have hs : ∀ i : Unit, (1 / 2 : ℝ) = 1 → 0 < meanLeftover fairCoin (fun _ : Unit => spreadValue)
      (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => 1) i := fun _ h => by norm_num at h
  have hJ : (pacedBuyers fun _ : Unit => (1 / 2 : ℝ)).Nonempty := ⟨(), hp ()⟩
  have hq : F 4 = 1 - (1 - F 4) := by ring
  have key := spread_isLimitFPPE.tendsto_coverage_region_quantile isIIDSample_infinitePi
    spreadValue_bounded (fun _ => by norm_num) (oneBuyer_SMO _) hs h' spread_isUnit hJ
    tendsto_quarterStep (.of_forall quarterStep_pos) tendsto_sqrt_mul_quarterStep
    tendsto_quarterStep (.of_forall fun t => (quarterStep_pos t).le)
    (by linarith : 1 - F 4 < 1) hp hq
  have hcard : (pacedBuyers fun _ : Unit => (1 / 2 : ℝ)).ncard = Fintype.card Unit := by
    rw [show pacedBuyers (fun _ : Unit => (1 / 2 : ℝ)) = Set.univ from Set.eq_univ_of_forall hp,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have key2 := spread_isLimitFPPE.tendsto_coverage_region_sqrt isIIDSample_infinitePi
    spreadValue_bounded (fun _ => by norm_num) (oneBuyer_SMO _) hs h' spread_isUnit hJ
    tendsto_quarterStep (.of_forall quarterStep_pos) tendsto_sqrt_mul_quarterStep
    tendsto_quarterStep (.of_forall fun t => (quarterStep_pos t).le)
    (by linarith : 1 - F 4 < 1) (q := 4) (by rw [hcard]; exact hq)
  exact ⟨1 - F 4, 4, F (4 ^ 2), by linarith, by linarith, hq, key.2 (by norm_num), β', x', h',
    key.1, key2⟩

/-- **The limit theorems for pacing equilibria apply** to the buyer with budget `1/2`: [the
multipliers](goal:2) and [revenue](goal:3) are asymptotically normal (Theorem 10), [the plug-in
variances are consistent](goal:4) (Theorem 12), as are [the Hessian-free ones](goal:5) (Theorem 13),
[the buyer is classified as paced](goal:6) (Corollary 3), [the leftover budget is zero with
probability tending to one](goal:7) (Lemma EC.23), and [the utility and Nash social welfare are
asymptotically normal](goal:8) (Corollary EC.1). -/
theorem pacing_limit_witness :
    let v : Unit → Bool → ℝ := fun _ => spreadValue
    let b : Unit → ℝ := fun _ => 1 / 2
    let J := pacedBuyers b
    ∃ β' x', IsPacingSequence coinSequence v b (fun τ s => s τ) β' x' ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (β' t s - b))) atTop id
        (fun _ => coinSequence) (multivariateGaussian 0 (multiplierVar fairCoin v b b J)) ∧
      TendstoInDistribution (fun (t : ℕ) s => √(t : ℝ) * (meanTopBid (sampleSupply t)
        (sampleValue v (firstItems s t)) (β' t s) - meanTopBid fairCoin v b)) atTop id
          (fun _ => coinSequence) (gaussianReal 0 (revenueVar fairCoin v b b J).toNNReal) ∧
      TendstoInMeasure coinSequence (fun t s => revenueVarHat v (firstItems s t) (β' t s) (x' t s)
        (pinvHat v b (firstItems s t) (β' t s) (quarterStep t) (quarterStep t))) atTop
          (fun _ => revenueVar fairCoin v b b J) ∧
      TendstoInMeasure coinSequence (fun t s => simpleRevenueVarHat v (firstItems s t) (β' t s)
        (pacedHat (β' t s) (quarterStep t))) atTop
          (fun _ => Var[fun ξ => unpacedPrice b J (v · ξ); fairCoin]) ∧
      Tendsto (fun t => coinSequence {s | pacedHat (β' t s) (quarterStep t) ≠ J}) atTop (𝓝 0) ∧
      Tendsto (fun t => coinSequence {s | meanLeftover (sampleSupply t)
        (sampleValue v (firstItems s t)) b (β' t s) (x' t s) () ≠ 0}) atTop (𝓝 0) ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) •
        ((fun i => b i / β' t s i) - fun i => b i / b i))) atTop id (fun _ => coinSequence)
          (multivariateGaussian 0 (diagonal (fun i => b i / b i ^ 2) *
            multiplierVar fairCoin v b b J * diagonal fun i => b i / b i ^ 2)) ∧
      TendstoInDistribution (fun (t : ℕ) s => √(t : ℝ) * (∑ i, b i * Real.log (b i / β' t s i) -
        ∑ i, b i * Real.log (b i / b i))) atTop id (fun _ => coinSequence)
          (gaussianReal 0 ((fun i => b i / b i) ⬝ᵥ multiplierVar fairCoin v b b J *ᵥ
            fun i => b i / b i).toNNReal) := by
  intro v b J
  have hb : ∀ i, 0 < b i := fun _ => by norm_num [b]
  have hθ := isIIDSample_infinitePi (μ := fairCoin)
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence spreadValue_bounded hb coinSequence
  have h : IsLimitFPPE fairCoin v b b fun _ _ => 1 := spread_isLimitFPPE
  have hs : ∀ i, b i = 1 → 0 < meanLeftover fairCoin v b b (fun _ _ => 1) i := fun _ h => by
    norm_num [b] at h
  have hv : IsBoundedValuation v (3 / 2) := spreadValue_bounded
  have hc : ContDiffAt ℝ 2 (meanTopBid fairCoin v) b := oneBuyer_SMO _
  have q0 : ∀ᶠ t in atTop, 0 ≤ quarterStep t := .of_forall fun t => (quarterStep_pos t).le
  exact ⟨β', x', h', h.tendstoInDistribution_pacing hθ hv hb hc hs h',
    h.tendstoInDistribution_revenue hθ hv hb hc hs h',
    h.tendstoInMeasure_revenueVarHat hθ hv hb hc hs h' tendsto_quarterStep
      (.of_forall quarterStep_pos) tendsto_sqrt_mul_quarterStep tendsto_quarterStep q0,
    h.tendstoInMeasure_simpleRevenueVarHat hθ hv hb hc hs h' tendsto_quarterStep q0,
    h.tendsto_prob_pacedHat hθ hv hb hc hs h' tendsto_quarterStep q0,
    h.tendsto_prob_leftover hθ hv hb h' (by norm_num [b]),
    h.tendstoInDistribution_utility hθ hv hb hc hs h',
    h.tendstoInDistribution_nsw hθ hv hb hc hs h'⟩

/-- **The limit theorems for Fisher markets apply** to the buyer with budget `1`, whose sampled
multiplier is the inverse of the mean sampled value: [the multiplier and the utility](goal:1,goal:2)
are asymptotically normal (Theorem 5), and [the interval for Nash social welfare has limiting
coverage `19/20`](goal:3) (Theorems 4 and 7). -/
theorem fisher_limit_witness :
    let v : Unit → Bool → ℝ := fun _ => spreadValue
    let β' : ℕ → (ℕ → Bool) → Unit → ℝ := fun t s _ =>
      1 / ∫ τ, spreadValue (firstItems s t τ) ∂(sampleSupply t)
    let x' : (t : ℕ) → (ℕ → Bool) → Unit → Fin t → ℝ := fun _ _ _ _ => 1
    TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (β' t s - fun _ => 1))) atTop
        id (fun _ => coinSequence)
          (multivariateGaussian 0 (multiplierVar fairCoin v (fun _ => 1) (fun _ => 1) Set.univ)) ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (meanUtility
        (sampleSupply t) (sampleValue v (firstItems s t)) (x' t s) -
          meanUtility fairCoin v fun _ _ => 1))) atTop id (fun _ => coinSequence)
            (multivariateGaussian 0 (diagonal (fun _ => 1 / 1 ^ 2) *
              multiplierVar fairCoin v (fun _ => 1) (fun _ => 1) Set.univ *
                diagonal fun _ => 1 / 1 ^ 2)) ∧
      ∃ z : ℝ, Tendsto (fun t : ℕ => coinSequence.real {s |
        ∑ i : Unit, 1 * Real.log (meanUtility fairCoin v (fun _ _ => 1) i) ∈ Set.Icc
          (∑ i, 1 * Real.log (meanUtility (sampleSupply t) (sampleValue v (firstItems s t))
            (x' t s) i) - z * √(priceVarHat v (firstItems s t) (β' t s)) / √t)
          (∑ i, 1 * Real.log (meanUtility (sampleSupply t) (sampleValue v (firstItems s t))
            (x' t s) i) + z * √(priceVarHat v (firstItems s t) (β' t s)) / √t)}) atTop
              (𝓝 (1 - 1 / 20)) := by
  intro v β' x'
  have hθ := isIIDSample_infinitePi (μ := fairCoin)
  have hv : IsBoundedValuation v (3 / 2) := spreadValue_bounded
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have h : IsLimitLFM fairCoin v (fun _ => 1) (fun _ => 1) fun _ _ => 1 :=
    spread_isLimitLFM 1 one_pos
  have hpos : ∀ x, 1 / 2 ≤ spreadValue x := fun x => by cases x <;> norm_num [spreadValue]
  have hF : ∀ t ≠ 0, ∀ s, IsLimitLFM (sampleSupply t) (sampleValue v (firstItems s t)) (fun _ => 1)
      (β' t s) (x' t s) := fun t ht s => by
    refine oneBuyer_isLimitLFM (w := fun τ => spreadValue (firstItems s t τ)) ?_ one_pos
    have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    have : NeZero t := ⟨ht⟩
    rw [integral_sampleSupply]
    exact mul_pos (inv_pos.mpr ht') (sum_pos (fun τ _ => by linarith [hpos (firstItems s t τ)])
      univ_nonempty)
  have h' : IsFisherSequence coinSequence v (fun _ => 1) (fun τ s => s τ) β' x' := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    have e : {s | ¬ IsLimitLFM (sampleSupply t) (sampleValue v (firstItems s t)) (fun _ => 1)
        (β' t s) (x' t s)} = ∅ := Set.eq_empty_of_forall_notMem fun s hs => hs (hF t ht s)
    exact (e ▸ measure_empty).symm
  have hm : ∀ t : ℕ, Measurable fun s : ℕ → Bool =>
      ∫ τ, spreadValue (firstItems s t τ) ∂(sampleSupply t) := fun t => by
    simp only [integral_sampleSupply]
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun τ _ => ?_) _
    exact (Measurable.of_discrete (f := spreadValue)).comp (measurable_pi_apply (τ : ℕ))
  have hu : ∀ t, Measurable fun s : ℕ → Bool => meanUtility (sampleSupply t)
      (sampleValue v (firstItems s t)) (x' t s) := fun t => Measurable.of_eval fun i => by
    have e : (fun s : ℕ → Bool => meanUtility (sampleSupply t) (sampleValue v (firstItems s t))
        (x' t s) i) = fun s => ∫ τ, spreadValue (firstItems s t τ) ∂(sampleSupply t) := by
      funext s
      simp only [meanUtility, x', one_mul]
      rfl
    rw [e]
    exact hm t
  have hc : ContDiffAt ℝ 2 (meanTopBid fairCoin v) fun _ => 1 := oneBuyer_SMO _
  have hvar : 0 < Var[fun ξ => topBid (fun _ => 1) (v · ξ); fairCoin] := by
    rw [variance_eq_integral (measurable_topBid hv _).aemeasurable]
    simp only [oneBuyer_topBid, one_mul, v, integral_spreadValue]
    rw [integral_fairCoin]
    norm_num [spreadValue]
  have hz : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - 1 / 20 / 2)) =
      1 - 1 / 20 / 2 := cdf_quantile_stdNormal
  refine ⟨h.tendstoInDistribution_multipliers hθ hv hb h' hc fun t _ => ?_,
    h.tendstoInDistribution_utility hθ hv hb h' hc fun t _ => (hu t).aemeasurable, _,
    h.tendsto_coverage_nsw hθ hv hb h' hvar (fun t _ => ?_) (by norm_num) hz⟩
  · exact (Measurable.of_eval fun _ => (hm t).const_div _).aemeasurable
  · exact (Finset.measurable_fun_sum _ fun i _ => (Real.measurable_log.comp
      ((measurable_pi_apply i).comp (hu t))).const_mul _).aemeasurable

/-! ### The A/B test -/

/-- The space of the experiment: fair coin flips and two sequences of items. -/
noncomputable abbrev fairDesign : Measure ((ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) :=
  coinSequence.prod (coinSequence.prod coinSequence)

/-- The assignment of the items. -/
abbrev fairAssign (τ : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) : Bool := ω.1 τ

/-- The items of the two arms. -/
abbrev fairItems (w : Bool) (k : ℕ) (ω : (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)) : Bool :=
  if w then ω.2.1 k else ω.2.2 k

/-- Treatment changes the value of every item from `1/2` to a random one with mean `1`. -/
noncomputable def treatedValue (w : Bool) : Unit → Bool → ℝ :=
  fun _ x => if w then spreadValue x else 1 / 2

theorem fair_isBudgetSplitSample :
    IsBudgetSplitSample fairDesign fairCoin (1 / 2) fairAssign fairItems := by
  refine isBudgetSplitSample_prod (by norm_num) (by norm_num) ?_
  rw [fairCoin_real]
  simp [measureReal_def]

theorem treatedValue_bounded (w : Bool) : IsBoundedValuation (treatedValue w) (3 / 2) :=
  ⟨fun _ => .of_discrete,
    fun _ x => by cases w <;> cases x <;> norm_num [treatedValue, spreadValue],
    fun _ x => by cases w <;> cases x <;> norm_num [treatedValue, spreadValue]⟩

theorem integral_treatedValue (w : Bool) :
    ∫ x, treatedValue w () x ∂fairCoin = if w then 1 else 1 / 2 := by
  rw [integral_fairCoin]
  cases w <;> norm_num [treatedValue, spreadValue]

theorem treated_isLimitFPPE (w : Bool) :
    IsLimitFPPE fairCoin (treatedValue w) (fun _ => 2) 1 fun _ _ => 1 :=
  oneBuyer_isLimitFPPE (w := treatedValue w ())
    (by rw [integral_treatedValue]; cases w <;> norm_num)

theorem treated_SCS (w : Bool) (i : Unit) (_ : (1 : Unit → ℝ) i = 1) :
    0 < meanLeftover fairCoin (treatedValue w) (fun _ => 2) 1 (fun _ _ => 1) i := by
  have e : meanSpend fairCoin (treatedValue w) 1 (fun _ _ => 1) i =
      ∫ x, treatedValue w () x ∂fairCoin := by
    simpa using oneBuyer_meanSpend (μ := fairCoin) (w := treatedValue w ()) 1 i
  rw [meanLeftover, e, integral_treatedValue]
  cases w <;> norm_num

theorem treated_meanTopBid (w : Bool) :
    meanTopBid fairCoin (treatedValue w) 1 = if w then 1 else 1 / 2 := by
  have := oneBuyer_meanTopBid (μ := fairCoin) (w := treatedValue w ()) 1
  rw [integral_treatedValue] at this
  simpa using this

/-- An unpaced buyer's market has [revenue variance equal to the variance of the value](goal). -/
theorem treated_revenueVar (w : Bool) :
    revenueVar fairCoin (treatedValue w) (fun _ => 2) 1 (pacedBuyers 1) =
      if w then 1 / 4 else 0 := by
  have hJ : () ∉ pacedBuyers (1 : Unit → ℝ) := by
    change ¬ ((1 : Unit → ℝ) () < 1)
    simp
  have h1 : ∀ ξ i, influence fairCoin (treatedValue w) (fun _ => 2) 1 (pacedBuyers 1) ξ i = 0 :=
    fun ξ i => by
      rw [influence, Pi.neg_apply, neg_eq_zero]
      exact (projInv_hessian_spec (treatedValue_bounded w) (fun _ => two_pos)
        (fun _ => one_pos) (oneBuyer_SMO (w := treatedValue w ()) 1) _).1 _ i hJ
  simp only [revenueVar, revenueInfluence, h1, mul_zero, sum_const_zero, add_zero,
    treated_meanTopBid, oneBuyer_topBid, Pi.one_apply, one_mul]
  rw [integral_fairCoin]
  cases w <;> norm_num [treatedValue, spreadValue]

/-- **The limit law and the interval for revenue apply with a positive variance** (Theorem 10 and
Equation (26)). One buyer has budget `2`, is not paced, and values items at `1/2` or `3/2`. [Revenue
is asymptotically normal with variance `1/4`](goal:3), and [the interval with the plug-in variance,
with steps `(t + 1)^{-1/4}`, covers the limit revenue `1` with probability tending to
`19/20`](goal:4). -/
theorem revenue_interval_witness :
    let v := treatedValue true
    ∃ (z : ℝ) (β' : ℕ → (ℕ → Bool) → Unit → ℝ) (x' : (t : ℕ) → (ℕ → Bool) → Unit → Fin t → ℝ),
      cdf (gaussianReal 0 1) z = 1 - 1 / 20 / 2 ∧
      IsPacingSequence coinSequence v (fun _ => 2) (fun τ s => s τ) β' x' ∧
      TendstoInDistribution (fun (t : ℕ) s => √(t : ℝ) * (meanTopBid (sampleSupply t)
        (sampleValue v (firstItems s t)) (β' t s) - 1)) atTop id (fun _ => coinSequence)
          (gaussianReal 0 (1 / 4 : ℝ).toNNReal) ∧
      Tendsto (fun t : ℕ => coinSequence.real {s | (1 : ℝ) ∈ Set.Icc
        (meanTopBid (sampleSupply t) (sampleValue v (firstItems s t)) (β' t s) -
          z * √(revenueVarHat v (firstItems s t) (β' t s) (x' t s) (pinvHat v (fun _ => 2)
            (firstItems s t) (β' t s) (quarterStep t) (quarterStep t))) / √t)
        (meanTopBid (sampleSupply t) (sampleValue v (firstItems s t)) (β' t s) +
          z * √(revenueVarHat v (firstItems s t) (β' t s) (x' t s) (pinvHat v (fun _ => 2)
            (firstItems s t) (β' t s) (quarterStep t) (quarterStep t))) / √t)}) atTop
              (𝓝 (1 - 1 / 20)) := by
  intro v
  have hθ := isIIDSample_infinitePi (μ := fairCoin)
  have hb : ∀ _ : Unit, (0 : ℝ) < 2 := fun _ => two_pos
  have hv := treatedValue_bounded true
  have hc : ContDiffAt ℝ 2 (meanTopBid fairCoin v) 1 := oneBuyer_SMO _
  have h := treated_isLimitFPPE true
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence hv hb coinSequence
  have q0 : ∀ᶠ t in atTop, 0 ≤ quarterStep t := .of_forall fun t => (quarterStep_pos t).le
  have k1 := h.tendstoInDistribution_revenue hθ hv hb hc (treated_SCS true) h'
  have k2 := h.tendsto_coverage_revenue_plugin hθ hv hb hc (treated_SCS true) h'
    tendsto_quarterStep (.of_forall quarterStep_pos) tendsto_sqrt_mul_quarterStep
    tendsto_quarterStep q0 (by rw [treated_revenueVar]; norm_num) (α := 1 / 20) (by norm_num)
    cdf_quantile_stdNormal
  rw [treated_revenueVar] at k1
  simp only [treated_meanTopBid, ite_true] at k1 k2
  exact ⟨_, β', x', cdf_quantile_stdNormal, h', k1, k2⟩

/-- **The estimator of Theorem 14 as printed has no limit law.** One buyer has budget `2`, each item
is treated with probability `1/2`, and treatment raises revenue from `1/2` to `1`. For any
equilibria of the arms, [`√t (REV^γ(1) - REV^γ(0) - τ_REV)` is not bounded in
probability](goal:1), so [it does not converge to a normal law](goal:2): the printed estimator
converges to half of the effect. -/
theorem effect_counterexample {β' : Bool → ℕ → _ → Unit → ℝ}
    {p : (w : Bool) → (t : ℕ) → (ω : _) → Fin (armCount fairAssign w t ω) → ℝ}
    {x' : (w : Bool) → (t : ℕ) → (ω : _) → Unit → Fin (armCount fairAssign w t ω) → ℝ}
    (h' : IsBudgetSplitOutcome fairDesign treatedValue (fun _ => 2) (1 / 2) fairAssign fairItems β'
      p x') :
    (¬ BoundedInProbability fairDesign fun (t : ℕ) ω => √(t : ℝ) •
      (armRevenue (1 / 2) fairAssign p true t ω - armRevenue (1 / 2) fairAssign p false t ω -
        (meanTopBid fairCoin (treatedValue true) 1 -
          meanTopBid fairCoin (treatedValue false) 1))) ∧
    ∀ σ, ¬ TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) •
      (armRevenue (1 / 2) fairAssign p true t ω - armRevenue (1 / 2) fairAssign p false t ω -
        (meanTopBid fairCoin (treatedValue true) 1 -
          meanTopBid fairCoin (treatedValue false) 1))) atTop id (fun _ => fairDesign)
            (gaussianReal 0 σ) := by
  have key := h'.not_boundedInProbability_printed fair_isBudgetSplitSample treatedValue_bounded
    (fun _ => two_pos) (β := fun _ => 1) treated_isLimitFPPE
    (fun w => oneBuyer_SMO (w := treatedValue w ()) 1) treated_SCS
    (by simp only [treated_meanTopBid]; norm_num)
  exact ⟨key, fun σ hσ => key (BoundedInProbability.of_tendstoInDistribution hσ)⟩

/-- **The printed half-width of Equation (29), around the corrected estimator, has limiting coverage
one**, and the corrected interval `19/20`, in the same experiment, which has outcomes. This holds
for the plug-in variances with steps `(n + 1)^{-1/4}` and for the `39/40` standard normal quantile.
The rescaled estimator is [asymptotically normal](goal). -/
theorem effect_limit_witness :
    ∃ (z : ℝ) (β' : Bool → ℕ → _ → Unit → ℝ)
      (p : (w : Bool) → (t : ℕ) → (ω : _) → Fin (armCount fairAssign w t ω) → ℝ)
      (x' : (w : Bool) → (t : ℕ) → (ω : _) → Unit → Fin (armCount fairAssign w t ω) → ℝ),
      cdf (gaussianReal 0 1) z = 1 - 1 / 20 / 2 ∧
      IsBudgetSplitOutcome fairDesign treatedValue (fun _ => 2) (1 / 2) fairAssign fairItems β' p
        x' ∧
      TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) *
        (armRevenue (1 / 2) fairAssign p true t ω / (1 / 2) -
          armRevenue (1 / 2) fairAssign p false t ω / (1 - 1 / 2) - (1 - 1 / 2))) atTop id
            (fun _ => fairDesign) (gaussianReal 0 (1 / 2 : ℝ).toNNReal) ∧
      Tendsto (fun t : ℕ => fairDesign.real {ω | (1 - 1 / 2 : ℝ) ∈ Set.Icc
        (armRevenue (1 / 2) fairAssign p true t ω / (1 / 2) -
          armRevenue (1 / 2) fairAssign p false t ω / (1 - 1 / 2) -
            z * √(armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)) / √t)
        (armRevenue (1 / 2) fairAssign p true t ω / (1 / 2) -
          armRevenue (1 / 2) fairAssign p false t ω / (1 - 1 / 2) +
            z * √(armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)) / √t)}) atTop
        (𝓝 (1 - 1 / 20)) ∧
      Tendsto (fun t : ℕ => fairDesign.real {ω | (1 - 1 / 2 : ℝ) ∈ Set.Icc
        (armRevenue (1 / 2) fairAssign p true t ω / (1 / 2) -
          armRevenue (1 / 2) fairAssign p false t ω / (1 - 1 / 2) -
            z * (armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)))
        (armRevenue (1 / 2) fairAssign p true t ω / (1 / 2) -
          armRevenue (1 / 2) fairAssign p false t ω / (1 - 1 / 2) +
            z * (armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)))}) atTop (𝓝 1) ∧
      ∀ w, TendstoInMeasure fairDesign (fun (t : ℕ) ω => √(t : ℝ) • (β' w t ω -
        linearPacing fairCoin (treatedValue w) (fun _ => 2) 1 (fairItems w · ω)
          (armCount fairAssign w t ω))) atTop fun _ => 0 := by
  have hD := fair_isBudgetSplitSample
  obtain ⟨β', p, x', h'⟩ := exists_isBudgetSplitOutcome hD treatedValue_bounded
    (b := fun _ : Unit => 2) fun _ => two_pos
  have hz : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (1 - 1 / 20 / 2)) =
      1 - 1 / 20 / 2 := cdf_quantile_stdNormal
  set z := (gaussianReal 0 1).quantile (1 - 1 / 20 / 2) with hzdef
  have hz0 : 0 < z := by
    by_contra hcon
    have h2 := monotone_cdf (gaussianReal 0 1) (not_lt.mp hcon)
    have h3 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    rw [hz] at h2
    rw [neg_zero] at h3
    linarith
  have hc := fun w => oneBuyer_SMO (μ := fairCoin) (w := treatedValue w ()) 1
  have hb : ∀ _ : Unit, (0 : ℝ) < 2 := fun _ => two_pos
  have hvar : revenueVar fairCoin (treatedValue true) (fun _ => 2) 1 (pacedBuyers 1) / (1 / 2) +
      revenueVar fairCoin (treatedValue false) (fun _ => 2) 1 (pacedBuyers 1) / (1 - 1 / 2) =
        1 / 2 := by
    simp only [treated_revenueVar]; norm_num
  have q0 : ∀ᶠ t in atTop, 0 ≤ quarterStep t := .of_forall fun t => (quarterStep_pos t).le
  have k1 := h'.tendstoInDistribution_effect hD treatedValue_bounded hb (β := fun _ => 1)
    treated_isLimitFPPE hc treated_SCS
  have k2 := h'.tendsto_coverage_effect_plugin hD treatedValue_bounded hb (β := fun _ => 1)
    treated_isLimitFPPE hc treated_SCS tendsto_quarterStep (.of_forall quarterStep_pos)
    tendsto_sqrt_mul_quarterStep tendsto_quarterStep q0 (by rw [hvar]; norm_num)
    (by norm_num) hz
  have k3 := h'.tendsto_coverage_printed_plugin hD treatedValue_bounded hb (β := fun _ => 1)
    treated_isLimitFPPE hc treated_SCS tendsto_quarterStep (.of_forall quarterStep_pos)
    tendsto_sqrt_mul_quarterStep tendsto_quarterStep q0 (by rw [hvar]; norm_num) hz0
  rw [hvar] at k1
  simp only [treated_meanTopBid, ite_true, Bool.false_eq_true, ite_false] at k1 k2 k3
  exact ⟨z, β', p, x', hz, h', k1, k2, k3, fun w =>
    tendstoInMeasure_linearPacing_arm hD (treatedValue_bounded w) hb (β := fun _ => 1)
      (x := fun _ _ _ => 1) (treated_isLimitFPPE w) (hc w) (treated_SCS w) (h' w)⟩

/-- **Equation (29) exactly as printed has limiting coverage zero or one here.** In the experiment
of `effect_counterexample`, the center `REV^γ(1) - REV^γ(0)` converges to `1/4`, which misses the
effect `1/2` by `1/4`, and the printed half-width converges to `z/2`. For any equilibria of the
arms, which exist by `effect_limit_witness`, [the coverage of the effect tends to one if
`z > 1/2`](goal:1) and [to zero if `z < 1/2`](goal:2). The case `z = 1/2` is not covered. -/
theorem effect_interval_counterexample {β' : Bool → ℕ → _ → Unit → ℝ}
    {p : (w : Bool) → (t : ℕ) → (ω : _) → Fin (armCount fairAssign w t ω) → ℝ}
    {x' : (w : Bool) → (t : ℕ) → (ω : _) → Unit → Fin (armCount fairAssign w t ω) → ℝ}
    (h' : IsBudgetSplitOutcome fairDesign treatedValue (fun _ => 2) (1 / 2) fairAssign fairItems β'
      p x') (z : ℝ) :
    let coverage := fun t : ℕ => fairDesign.real {ω | (1 / 2 : ℝ) ∈ Set.Icc
        (armRevenue (1 / 2) fairAssign p true t ω - armRevenue (1 / 2) fairAssign p false t ω -
            z * (armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)))
        (armRevenue (1 / 2) fairAssign p true t ω - armRevenue (1 / 2) fairAssign p false t ω +
            z * (armVarHat treatedValue (fun _ => 2) fairAssign fairItems β' x' quarterStep
              quarterStep true t ω / (1 / 2) + armVarHat treatedValue (fun _ => 2) fairAssign
                fairItems β' x' quarterStep quarterStep false t ω / (1 - 1 / 2)))}
    (1 / 2 < z → Tendsto coverage atTop (𝓝 1)) ∧ (z < 1 / 2 → Tendsto coverage atTop (𝓝 0)) := by
  have q0 : ∀ᶠ t in atTop, 0 ≤ quarterStep t := .of_forall fun t => (quarterStep_pos t).le
  have k := h'.tendsto_coverage_printed_center_plugin fair_isBudgetSplitSample
    treatedValue_bounded (fun _ => two_pos) (β := fun _ => 1) treated_isLimitFPPE
    (fun w => oneBuyer_SMO (w := treatedValue w ()) 1) treated_SCS tendsto_quarterStep
    (.of_forall quarterStep_pos) tendsto_sqrt_mul_quarterStep tendsto_quarterStep q0 z
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hbias : |(1 / 2 : ℝ) * 1 - 1 / 2 * (1 / 2) - 1 / 2| = 1 / 4 := by
    rw [abs_of_neg] <;> norm_num
  have hwidth : z * ((1 / 4 : ℝ) / (1 / 2) + 0 / (1 / 2)) = z / 2 := by ring
  simp only [treated_meanTopBid, treated_revenueVar, ite_true, Bool.false_eq_true, ite_false, e,
    hbias, hwidth] at k ⊢
  exact ⟨fun hz => k.1 (by linarith), fun hz => k.2 (by linarith)⟩

end ExperimentLib.LiaoKroerInference
