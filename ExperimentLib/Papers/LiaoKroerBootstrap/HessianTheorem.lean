module

public import ExperimentLib.Economics.Market.MarketCLT
public import ExperimentLib.Economics.Market.SequenceExistence
public import ExperimentLib.Papers.LiaoKroerBootstrap.Setting

/-!
# Theorem 9 of Liao and Kroer, corrected, and the limit laws of the plug-in estimators

The numerical Hessian `Ĥ` takes second differences of the sampled dual objective at the sampled
multipliers `β^γ`, and `Ȟ` takes them at the population multipliers `β*`. The mean squared error of
`Ȟ` is at most of order `η⁴ + 1 / (t η)`, not of exact order `η⁴ + 1 / (t η²)` as printed, and `Ĥ`
inherits the rate. The theorems hold for both markets, and are applied here to the market of
`HessianExample`.

## Main results

* `feasible_sub_oracle_pacing`, `feasible_sub_oracle_fisher`: `Ĥ - Ȟ = o_P(1 / (√t η))`.
* `feasible_hessian_rate_pacing`, `feasible_hessian_rate_fisher`: `Ĥ - 𝓗 = O_P(η² + 1 / √(t η))`.
* `posDef_hessian`: the Hessian is positive definite (Section 2.3).
* `stepMarket_hessian_witness`, `stepMarket_limit_witness`, `oneBuyer_limit_witness`: the theorems
  apply, with limits that are not degenerate.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorems 5 and 9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Statistics.Asymptotics

section General

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {e : ℕ → ℝ}

/-- **Theorem 9, first display, in the pacing market.** Let [the items be independent
draws](hyp:hθ), [the values bounded](hyp:hv), [`β` the limit equilibrium](hyp:h) for [positive
budgets](hyp:hb), and [`β^γ` the equilibria of the sampled markets](hyp:h'). Let [the mean highest
bid be `C³` near `β`](hyp:hc), and let [the steps tend to zero](hyp:he,he0) with [`√t η →
∞`](hyp:het). Then [`√t η (Ĥ - Ȟ) → 0` in probability](goal). -/
theorem feasible_sub_oracle_pacing (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 3 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
    (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * e t *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k -
        hessianHat v b (firstItems (θ · ω) t) β (e t) i k)) atTop fun _ => 0 :=
  tendstoInMeasure_secondDifference_sub_sqrt hθ hv (h.beta_pos hb) hc
    (h.boundedInProbability hθ hv hb h') he he0 het i k

/-- **Theorem 9, first display, in the Fisher market.** As `feasible_sub_oracle_pacing`, for [the
limit equilibrium](hyp:h) and [the sampled equilibria](hyp:h') of the linear Fisher market: [`√t η
(Ĥ - Ȟ) → 0` in probability](goal). -/
theorem feasible_sub_oracle_fisher (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 3 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
    (i k : ι) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) * e t *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k -
        hessianHat v b (firstItems (θ · ω) t) β (e t) i k)) atTop fun _ => 0 :=
  tendstoInMeasure_secondDifference_sub_sqrt hθ hv h.beta_pos hc
    (h.boundedInProbability hθ hv hb h') he he0 het i k

/-- **Theorem 9, second display, corrected.** [The mean squared error of `Ȟ` is at most `C (η⁴ + 1 /
(t η))`, for every sample size and all small steps](goal). -/
theorem oracle_hessian_mse (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β) (i k : ι) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ t : ℕ, t ≠ 0 → ∀ e, 0 < e → e ≤ r →
      ∫ ω, (hessianHat v b (firstItems (θ · ω) t) β e i k - hessianMatrix μ v b β i k) ^ 2 ∂P ≤
        C * (e ^ 4 + 1 / (t * e)) :=
  exists_integral_secondDifference_sub_sq_le hθ hv hβ hc i k

/-- **Theorem 5, corrected, in the pacing market.** In the setting of `feasible_sub_oracle_pacing`
with [a `C⁴` mean highest bid](hyp:hc) and [steps with `t η³ → ∞`](hyp:het), such as `t^(-1/5)`,
[`Ĥ - 𝓗` is of order `η² + 1 / √(t η)` in probability](goal). -/
theorem feasible_hessian_rate_pacing (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop)
    (i k : ι) :
    BoundedInProbability P fun (t : ℕ) ω => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k - hessianMatrix μ v b β i k) :=
  boundedInProbability_secondDifference_sub hθ hv (h.beta_pos hb) hc
    (h.boundedInProbability hθ hv hb h') he he0 het i k

/-- **Theorem 5, corrected, in the Fisher market.** [`Ĥ - 𝓗` is of order `η² + 1 / √(t η)` in
probability](goal). -/
theorem feasible_hessian_rate_fisher (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')
    (hc : ContDiffAt ℝ 4 (meanTopBid μ v) β) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (het : Tendsto (fun t : ℕ => t * e t ^ 3) atTop atTop)
    (i k : ι) :
    BoundedInProbability P fun (t : ℕ) ω => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
      (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (e t) i k - hessianMatrix μ v b β i k) :=
  boundedInProbability_secondDifference_sub hθ hv h.beta_pos hc
    (h.boundedInProbability hθ hv hb h') he he0 het i k

/-- **Section 2.3.** Under [smoothness](hyp:hc) at [positive multipliers](hyp:hβ), with [bounded
values](hyp:hv) and [positive budgets](hyp:hb), [the Hessian of the dual objective is positive
definite](goal). -/
theorem posDef_hessian [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (hc : SmoothDual μ v b β) : (hessianMatrix μ v b β).PosDef := by
  have hc' := (smoothDual_iff hβ).mp hc
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · ext i k
    simp only [Matrix.conjTranspose_apply, star_trivial, hessianMatrix, Matrix.of_apply]
    exact dualHessian_symm hβ hc' _ _
  · rw [star_trivial]
    exact posDef_hessianMatrix hv hb hβ hc' hz

end General

/-! ### The theorems apply -/

/-- The step `t^(-1/5)`, or `1` at `t = 0`, satisfies [the conditions on the step](goal). -/
theorem fifthStep_conditions :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ t : ℕ in atTop, 0 < (t : ℝ) ^ (-(1 / 5) : ℝ)) ∧
      Tendsto (fun t : ℕ => √(t : ℝ) * (t : ℝ) ^ (-(1 / 5) : ℝ)) atTop atTop ∧
      Tendsto (fun t : ℕ => t * ((t : ℝ) ^ (-(1 / 5) : ℝ)) ^ 3) atTop atTop := by
  have hpos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < t :=
    (eventually_gt_atTop 0).mono fun t ht => Nat.cast_pos.mpr ht
  have hp : ∀ p : ℝ, 0 < p → Tendsto (fun t : ℕ => (t : ℝ) ^ p) atTop atTop := fun p hp =>
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop,
    hpos.mono fun t ht => Real.rpow_pos_of_pos ht _, ?_, ?_⟩
  · refine (hp (3 / 10) (by norm_num)).congr' ?_
    filter_upwards [hpos] with t ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]; norm_num
  · refine (hp (2 / 5) (by norm_num)).congr' ?_
    filter_upwards [hpos] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    nth_rw 2 [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add ht]; norm_num

/-- The law of [independent uniform items](goal). -/
noncomputable abbrev unitItems : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => unitSupply

theorem isLimitLFM_stepMarket :
    IsLimitLFM unitSupply stepValue stepBudget stepBeta stepAllocation :=
  isLimitFPPE_stepMarket.isLimitLFM (fun i => by fin_cases i <;> norm_num [stepBudget])
    fun i => by fin_cases i <;> norm_num [stepBeta]

theorem stepBudget_pos (i : Fin 2) : 0 < stepBudget i := by
  fin_cases i <;> norm_num [stepBudget]

/-- **Theorems 5 and 9 apply** to the market of `HessianExample` with independent uniform items and
the step `t^(-1/5)`: [equilibria of the sampled pacing and Fisher markets exist, `Ĥ - Ȟ` is
`o_P(1 / (√t η))`, and `Ĥ - 𝓗` is `O_P(η² + 1 / √(t η))` in both](goal). -/
theorem stepMarket_hessian_witness :
    let e : ℕ → ℝ := fun t => (t : ℝ) ^ (-(1 / 5) : ℝ)
    let H := hessianMatrix unitSupply stepValue stepBudget stepBeta
    ∃ β' x' β'' x'', IsPacingSequence unitItems stepValue stepBudget (fun τ s => s τ) β' x' ∧
      IsFisherSequence unitItems stepValue stepBudget (fun τ s => s τ) β'' x'' ∧
      (∀ i k, TendstoInMeasure unitItems (fun (t : ℕ) s => √(t : ℝ) * e t *
        (hessianHat stepValue stepBudget (firstItems s t) (β' t s) (e t) i k -
          hessianHat stepValue stepBudget (firstItems s t) stepBeta (e t) i k)) atTop fun _ => 0) ∧
      (∀ i k, TendstoInMeasure unitItems (fun (t : ℕ) s => √(t : ℝ) * e t *
        (hessianHat stepValue stepBudget (firstItems s t) (β'' t s) (e t) i k -
          hessianHat stepValue stepBudget (firstItems s t) stepBeta (e t) i k)) atTop fun _ => 0) ∧
      (∀ i k, BoundedInProbability unitItems fun (t : ℕ) s => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
        (hessianHat stepValue stepBudget (firstItems s t) (β' t s) (e t) i k - H i k)) ∧
      ∀ i k, BoundedInProbability unitItems fun (t : ℕ) s => (e t ^ 2 + 1 / √(t * e t))⁻¹ *
        (hessianHat stepValue stepBudget (firstItems s t) (β'' t s) (e t) i k - H i k) := by
  intro e H
  have hv := isBoundedValuation_stepValue
  have hb := stepBudget_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  obtain ⟨β'', x'', h''⟩ := exists_isFisherSequence hθ hv
    (fun i => by rw [stepMarket_normalized.1 i]; exact one_pos) hb
  obtain ⟨h1, h2, h3, h4⟩ := fifthStep_conditions
  exact ⟨β', x', β'', x'', h', h'',
    feasible_sub_oracle_pacing hθ hv hb isLimitFPPE_stepMarket h' (contDiffAt_stepMarket 3) h1 h2
      h3,
    feasible_sub_oracle_fisher hθ hv hb isLimitLFM_stepMarket h'' (contDiffAt_stepMarket 3) h1 h2
      h3,
    feasible_hessian_rate_pacing hθ hv hb isLimitFPPE_stepMarket h' (contDiffAt_stepMarket 4) h1 h2
      h4,
    feasible_hessian_rate_fisher hθ hv hb isLimitLFM_stepMarket h'' (contDiffAt_stepMarket 4) h1 h2
      h4⟩

/-- **The counterexamples have samples.** For independent uniform items, [the mean squared error of
`Ȟ` is of exact order `η⁴ + 1 / (t η)`, the printed rate fails at `t^(-1/4)`, and the step
`t^(-1/5)` beats `t^(-1/6)`](goal). -/
theorem stepMarket_step_witness :
    (∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ ∀ t : ℕ, t ≠ 0 → ∀ e, 0 < e → e ≤ r →
      c * (e ^ 4 + 1 / (t * e)) ≤ stepError unitItems (fun τ s => s τ) t e ∧
        stepError unitItems (fun τ s => s τ) t e ≤ C * (e ^ 4 + 1 / (t * e))) ∧
    Tendsto (fun t : ℕ => stepError unitItems (fun τ s => s τ) t ((t : ℝ) ^ (-(1 / 4) : ℝ)) /
      (((t : ℝ) ^ (-(1 / 4) : ℝ)) ^ 4 + 1 / (t * ((t : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2))) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => stepError unitItems (fun τ s => s τ) t ((t : ℝ) ^ (-(1 / 5) : ℝ)) /
      stepError unitItems (fun τ s => s τ) t ((t : ℝ) ^ (-(1 / 6) : ℝ))) atTop (𝓝 0) :=
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  ⟨stepMarket_mse_bounds hθ, (stepMarket_printed_rate_fails hθ).2.2,
    stepMarket_ratio_tendsto_zero hθ⟩

/-- [The covariance of the gradient in the market of `HessianExample` has the entry `1/4` for buyer
1](goal): the buyer wins half of the items, at value one. -/
theorem limitWinCov_stepMarket : limitWinCov unitSupply stepValue stepBeta 0 0 = 1 / 4 := by
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, topBidGrad stepBeta (stepValue · u) 0 =
      (Set.Iio (1 / 2)).indicator (fun _ => (1 : ℝ)) u := fun u hu => by
    have h2 : (∀ k, k ≠ (0 : Fin 2) → stepBeta k * stepValue k u < stepBeta 0 * stepValue 0 u) ↔
        u < 1 / 2 := by
      simp only [Fin.forall_fin_two, ne_eq, not_true_eq_false, false_implies, true_and,
        one_ne_zero, not_false_eq_true, true_implies]
      simp only [stepBeta, stepValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, min_eq_right hu.2, max_eq_right hu.1]
      constructor <;> intro h <;> linarith
    rw [topBidGrad]
    by_cases hu2 : u < 1 / 2
    · rw [ite_eq_left (h2.mpr hu2), Set.indicator_of_mem (Set.mem_Iio.mpr hu2)]
      simp [stepValue]
    · rw [ite_eq_right (mt h2.mp hu2), Set.indicator_of_notMem (by simpa using hu2)]
  have hmem : ∀ᵐ u ∂unitSupply, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h3 : ∫ u, (Set.Iio (1 / 2 : ℝ)).indicator (fun _ => (1 : ℝ)) u ∂unitSupply = 1 / 2 := by
    rw [integral_indicator_const _ measurableSet_Iio, unitSupply, measureReal_restrict_apply
      measurableSet_Iio, show Set.Iio (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩]
    norm_num
  have h4 : limitAvgWin unitSupply stepValue stepBeta 0 = 1 / 2 := by
    rw [limitAvgWin, integral_congr_ae (hmem.mono h1), h3]
  rw [limitWinCov_apply isBoundedValuation_stepValue, h4]
  have h5 : ∫ u, topBidGrad stepBeta (stepValue · u) 0 * topBidGrad stepBeta (stepValue · u) 0
      ∂unitSupply = 1 / 2 := by
    rw [← h3]
    refine integral_congr_ae (hmem.mono fun u hu => ?_)
    simp only [h1 u hu]
    by_cases hu2 : u ∈ Set.Iio (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem hu2, one_mul]
    · rw [Set.indicator_of_notMem hu2, zero_mul]
  rw [h5]; norm_num

/-- With [a nonzero entry of the covariance of the gradient](hyp:hij) and [a smooth
objective](hyp:hc), [the asymptotic covariance of the multipliers of the Fisher market is not
zero](goal). -/
theorem multiplierVar_ne_zero {ι Θ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {i k : ι} (hij : limitWinCov μ v β i k ≠ 0) :
    multiplierVar μ v b β Set.univ ≠ 0 := fun h0 => by
  have hH : IsUnit (hessianMatrix μ v b β).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_hessian hv hb hβ ((smoothDual_iff hβ).mpr hc)).isUnit
  rw [multiplierVar_univ hv hβ hc] at h0
  refine hij ?_
  have h1 : limitWinCov μ v β = hessianMatrix μ v b β * ((hessianMatrix μ v b β)⁻¹ *
      limitWinCov μ v β * (hessianMatrix μ v b β)⁻¹) * hessianMatrix μ v b β := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH, Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left _ _ hH]
  rw [h1, h0]
  simp

/-- **Equation (8) applies** to the market of `HessianExample`: [the multipliers of the sampled
pacing markets are asymptotically normal, with a covariance that is not zero](goal). -/
theorem stepMarket_limit_witness :
    ∃ β' x', IsPacingSequence unitItems stepValue stepBudget (fun τ s => s τ) β' x' ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (β' t s - stepBeta))) atTop
        id (fun _ => unitItems) (multivariateGaussian 0
          (multiplierVar unitSupply stepValue stepBudget stepBeta (pacedBuyers stepBeta))) ∧
      multiplierVar unitSupply stepValue stepBudget stepBeta (pacedBuyers stepBeta) ≠ 0 := by
  have hv := isBoundedValuation_stepValue
  have hb := stepBudget_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
  have h1 : ∀ i, stepBeta i < 1 := fun i => by fin_cases i <;> norm_num [stepBeta]
  have h2 : pacedBuyers stepBeta = Set.univ := Set.eq_univ_of_forall h1
  refine ⟨β', x', h', isLimitFPPE_stepMarket.tendstoInDistribution_pacing hθ hv hb
    (contDiffAt_stepMarket 2) (fun i hi => absurd hi (h1 i).ne) h', ?_⟩
  rw [h2]
  exact multiplierVar_ne_zero hv hb stepBeta_pos (contDiffAt_stepMarket 2) (i := 0) (k := 0)
    (by rw [limitWinCov_stepMarket]; norm_num)

/-- The [value `2 u` of a single buyer](goal) for the item `u ∈ [0, 1]`. -/
noncomputable def rampValue : Unit → ℝ → ℝ := fun _ => stepValue 1

theorem isBoundedValuation_rampValue : IsBoundedValuation rampValue 2 where
  measurable _ := isBoundedValuation_stepValue.measurable 1
  nonneg _ := isBoundedValuation_stepValue.nonneg 1
  le _ := isBoundedValuation_stepValue.le 1

theorem contDiffAt_oneBuyer {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} (w : Unit → Θ → ℝ)
    (β : Unit → ℝ) (n : ℕ) : ContDiffAt ℝ n (meanTopBid μ w) β := by
  have : meanTopBid μ w = fun β => β () * ∫ u, w () u ∂μ := funext fun β => oneBuyer_meanTopBid β
  rw [this]; fun_prop

theorem limitWinCov_rampValue : limitWinCov unitSupply rampValue 1 () () = 1 / 3 := by
  have h1 : ∀ u, topBidGrad 1 (rampValue · u) () = stepValue 1 u := fun u => by
    simp [topBidGrad, rampValue]
  have hsq : ∫ u, stepValue 1 u * stepValue 1 u ∂unitSupply = 4 / 3 := by
    rw [integral_unitSupply]
    have : ∫ u in (0 : ℝ)..1, stepValue 1 u * stepValue 1 u = ∫ u in (0 : ℝ)..1, 4 * u ^ 2 :=
      intervalIntegral.integral_congr fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        simp only [stepValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, min_eq_right hu.2,
          max_eq_right hu.1]
        ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [limitWinCov_apply isBoundedValuation_rampValue, limitAvgWin]
  simp only [h1, hsq, stepMarket_normalized.1 1]
  norm_num

/-- **Equation (5) applies** to one buyer with budget `1` and value `2 u`: [the multipliers of the
sampled Fisher markets are asymptotically normal, with a covariance that is not zero](goal). -/
theorem oneBuyer_limit_witness :
    let β' : ℕ → (ℕ → ℝ) → Unit → ℝ := fun t s _ =>
      1 / ∫ τ, sampleValue rampValue (firstItems s t) () τ ∂(sampleSupply t)
    IsLimitLFM unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) ∧
      IsFisherSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' (fun _ _ _ _ => 1) ∧
      TendstoInDistribution (fun (t : ℕ) s => WithLp.toLp 2 (√(t : ℝ) • (β' t s - 1))) atTop
        id (fun _ => unitItems) (multivariateGaussian 0
          (multiplierVar unitSupply rampValue (fun _ => 1) 1 Set.univ)) ∧
      multiplierVar unitSupply rampValue (fun _ => 1) 1 Set.univ ≠ 0 := by
  intro β'
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have hmean : ∫ u, rampValue () u ∂unitSupply = 1 := stepMarket_normalized.1 1
  have hL : IsLimitLFM unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) := by
    have := oneBuyer_isLimitLFM (μ := unitSupply) (w := rampValue ()) (B := 1)
      (by rw [hmean]; exact one_pos) one_pos
    rw [hmean, div_one] at this
    exact this
  have h' : IsFisherSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β'
      (fun _ _ _ _ => 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_worthless_sample hθ hv fun _ => by rw [hmean]; exact one_pos)
      (fun _ => zero_le) fun t => measure_mono fun s hs => ⟨(), not_lt.mp fun h => hs ?_⟩
    exact oneBuyer_isLimitLFM (μ := sampleSupply t)
      (w := sampleValue rampValue (firstItems s t) ()) (by rw [integral_sampleSupply]; exact h)
      one_pos
  refine ⟨hL, h', hL.tendstoInDistribution_multipliers hθ hv hb h' (contDiffAt_oneBuyer _ _ 2)
    fun t _ => Measurable.aemeasurable (Measurable.of_eval fun _ => ?_),
    multiplierVar_ne_zero hv hb hL.beta_pos (contDiffAt_oneBuyer _ _ 2) (i := ()) (k := ())
      (by rw [limitWinCov_rampValue]; norm_num)⟩
  have h1 : ∀ τ : Fin t, Measurable fun s : ℕ → ℝ => rampValue () (s τ) := fun τ =>
    (hv.measurable ()).comp (measurable_pi_apply _)
  simp only [β', integral_sampleSupply]
  exact ((Finset.measurable_fun_sum _ fun τ _ => h1 τ).const_mul _).const_div _

end ExperimentLib.LiaoKroerBootstrap
