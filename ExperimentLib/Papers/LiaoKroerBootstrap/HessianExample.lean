module

public import ExperimentLib.Economics.Market.HessianRate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum

/-!
# Liao and Kroer (2024): the step size of the numerical Hessian

Items are points `u` of `[0, 1]` with the uniform supply. Buyer 1 values every item at `1`, buyer 2
values item `u` at `2 u`, and the budgets are `2/5` and `3/5`. The mean values are `1`, the budgets
sum to `1`, the supply has no atoms, and the pacing equilibrium is `β = (4/5, 4/5)`, where both
buyers are paced. Near `β` the mean highest bid is `β₂ + β₁² / (4 β₂)`, so the dual objective is
smooth there.

In this market the mean squared error of the numerical cross derivative is of exact order
`e⁴ + 1 / (t e)`. The best steps are of order `t^(-1/5)`, with error `t^(-4/5)`; the steps
`t^(-1/6)` that the paper recommends have an error of exact order `t^(-2/3)`.

## Main results

* `isLimitFPPE_stepMarket`: the equilibrium.
* `meanTopBid_stepMarket`: the mean highest bid.
* `stepMarket_mse_bounds`: the mean squared error from both sides.
* `stepMarket_ratio_tendsto_zero`: the step `t^(-1/5)` beats `t^(-1/6)`.
* `stepMarket_mse_lower_bound`: no step does better than order `t^(-4/5)`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorems 5 and 9, and Section 4.4.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

@[expose] public section

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Statistics.Asymptotics

/-- The uniform supply on `[0, 1]`. -/
noncomputable def unitSupply : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitSupply := ⟨by simp [unitSupply]⟩

/-- Buyer 1 values every item at `1` and buyer 2 values item `u ∈ [0, 1]` at `2 u`. -/
noncomputable def stepValue : Fin 2 → ℝ → ℝ := fun i u => ![1, 2 * max 0 (min 1 u)] i

/-- The budgets `2/5` and `3/5`. -/
noncomputable def stepBudget : Fin 2 → ℝ := ![2 / 5, 3 / 5]

/-- The equilibrium multipliers `4/5` and `4/5`. -/
noncomputable def stepBeta : Fin 2 → ℝ := ![4 / 5, 4 / 5]

/-- Buyer 1 gets the items below `1/2` and buyer 2 the others. -/
noncomputable def stepAllocation : Fin 2 → ℝ → ℝ :=
  fun i u => ![(Iio (1 / 2 : ℝ)).indicator 1 u, (Ici (1 / 2 : ℝ)).indicator 1 u] i

theorem isBoundedValuation_stepValue : IsBoundedValuation stepValue 2 where
  measurable i := by
    fin_cases i
    · exact measurable_const
    · exact (measurable_const.max (measurable_const.min measurable_id)).const_mul 2
  nonneg i u := by fin_cases i <;> simp [stepValue]
  le i u := by
    fin_cases i
    · simp [stepValue]
    · simp only [stepValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      linarith

theorem topBid_fin_two (y w : Fin 2 → ℝ) : topBid y w = max (y 0 * w 0) (y 1 * w 1) := by
  refine le_antisymm (topBid_le fun i => ?_) (max_le (le_topBid y w 0) (le_topBid y w 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem topBid_stepValue (y : Fin 2 → ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    topBid y (stepValue · u) = max (y 0) (2 * y 1 * u) := by
  rw [topBid_fin_two]
  simp only [stepValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    min_eq_right hu.2, max_eq_right hu.1]
  ring_nf

/-- Integrals over the supply are interval integrals. -/
theorem integral_unitSupply (f : ℝ → ℝ) : ∫ u, f u ∂unitSupply = ∫ u in (0 : ℝ)..1, f u := by
  rw [unitSupply, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- **The mean highest bid.** For [`0 ≤ β₁ ≤ 2 β₂` and `β₂ > 0`](hyp:h0,h1,h2) it is
[`β₂ + β₁² / (4 β₂)`](goal). -/
theorem meanTopBid_stepMarket {y : Fin 2 → ℝ} (h0 : 0 ≤ y 0) (h1 : y 0 ≤ 2 * y 1)
    (h2 : 0 < y 1) : meanTopBid unitSupply stepValue y = y 1 + y 0 ^ 2 / (4 * y 1) := by
  set s := y 0 / (2 * y 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact h1
  have hc : Continuous fun u : ℝ => max (y 0) (2 * y 1 * u) := by fun_prop
  rw [meanTopBid, integral_unitSupply]
  have e0 : ∫ u in (0 : ℝ)..1, topBid y (stepValue · u) =
      ∫ u in (0 : ℝ)..1, max (y 0) (2 * y 1 * u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu; exact topBid_stepValue y hu
  have e1 : ∫ u in (0 : ℝ)..s, max (y 0) (2 * y 1 * u) = ∫ _u in (0 : ℝ)..s, y 0 :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hs0] at hu
      refine max_eq_left ?_
      have := hu.2
      rw [hs, le_div_iff₀ (by positivity)] at this
      linarith
  have e2 : ∫ u in s..1, max (y 0) (2 * y 1 * u) = ∫ u in s..1, 2 * y 1 * u :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le hs1] at hu
      refine max_eq_right ?_
      have := hu.1
      rw [hs, div_le_iff₀ (by positivity)] at this
      linarith
  rw [e0, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s 1), e1, e2]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul, hs]
  field_simp
  ring

theorem eventually_stepRegion : ∀ᶠ y : Fin 2 → ℝ in 𝓝 stepBeta,
    0 ≤ y 0 ∧ y 0 ≤ 2 * y 1 ∧ 0 < y 1 := by
  have h0 : Tendsto (fun y : Fin 2 → ℝ => y 0) (𝓝 stepBeta) (𝓝 (4 / 5)) :=
    (continuous_apply 0).tendsto' _ _ (by simp [stepBeta])
  have h1 : Tendsto (fun y : Fin 2 → ℝ => y 1) (𝓝 stepBeta) (𝓝 (4 / 5)) :=
    (continuous_apply 1).tendsto' _ _ (by simp [stepBeta])
  filter_upwards [h0.eventually (Ioo_mem_nhds (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)),
    h1.eventually (Ioo_mem_nhds (a := 1 / 2) (b := 1) (by norm_num) (by norm_num))] with y k0 k1
  exact ⟨by linarith [k0.1], by linarith [k0.2, k1.1], by linarith [k1.1]⟩

/-- [The mean highest bid is smooth near `β`](goal), so the smoothness assumption and the
neighborhood condition of Theorem 9 hold. -/
theorem contDiffAt_stepMarket (n : ℕ) :
    ContDiffAt ℝ n (meanTopBid unitSupply stepValue) stepBeta := by
  have h : ContDiffAt ℝ n (fun y : Fin 2 → ℝ => y 1 + y 0 ^ 2 / (4 * y 1)) stepBeta := by
    refine ContDiffAt.add (by fun_prop) (ContDiffAt.div (by fun_prop) (by fun_prop) ?_)
    norm_num [stepBeta]
  exact h.congr_of_eventuallyEq
    (eventually_stepRegion.mono fun y hy => meanTopBid_stepMarket hy.1 hy.2.1 hy.2.2)

/-- [The market satisfies the normalizations](goal): mean values `1` and budgets that sum to `1`. -/
theorem stepMarket_normalized :
    (∀ i, ∫ u, stepValue i u ∂unitSupply = 1) ∧ ∑ i, stepBudget i = 1 ∧
      NullSingletonClass unitSupply := by
  refine ⟨fun i => ?_, by norm_num [stepBudget, Fin.sum_univ_two], by
    unfold unitSupply; infer_instance⟩
  rw [integral_unitSupply]
  fin_cases i
  · simp [stepValue]
  · have : ∫ u in (0 : ℝ)..1, stepValue 1 u = ∫ u in (0 : ℝ)..1, 2 * u :=
      intervalIntegral.integral_congr fun u hu => by
        rw [uIcc_of_le zero_le_one] at hu
        simp [stepValue, min_eq_right hu.2, max_eq_right hu.1]
    refine this.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num

/-- [`β = (4/5, 4/5)` is the pacing equilibrium](goal), with buyer 1 winning the items below `1/2`.
Both buyers are paced, so strict complementary slackness holds. -/
theorem isLimitFPPE_stepMarket :
    IsLimitFPPE unitSupply stepValue stepBudget stepBeta stepAllocation := by
  have hmem : ∀ᵐ u ∂unitSupply, u ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have htop : ∀ u ∈ Icc (0 : ℝ) 1, topBid stepBeta (stepValue · u) = max (4 / 5) (8 / 5 * u) :=
    fun u hu => by rw [topBid_stepValue _ hu]; norm_num [stepBeta]
  have hsum : ∀ u, ∑ i, stepAllocation i u = 1 := fun u => by
    rw [Fin.sum_univ_two]
    by_cases hu : u < 1 / 2
    · simp only [stepAllocation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, indicator_of_mem (mem_Iio.mpr hu),
        indicator_of_notMem (show u ∉ Ici (1 / 2 : ℝ) from not_le.mpr hu), Pi.one_apply, add_zero]
    · simp only [stepAllocation, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, indicator_of_notMem (show u ∉ Iio (1 / 2 : ℝ) from hu),
        indicator_of_mem (mem_Ici.mpr (not_lt.mp hu)), Pi.one_apply, zero_add]
  have hspend : ∀ i, meanSpend unitSupply stepValue stepBeta stepAllocation i = stepBudget i := by
    have hi : ∀ {a c : ℝ} (r s : ℝ), IntervalIntegrable (fun u => r + s * u) volume a c :=
      fun r s => (by fun_prop : Continuous fun u : ℝ => r + s * u).intervalIntegrable _ _
    intro i
    rw [meanSpend, integral_unitSupply]
    fin_cases i
    · have e1 : ∫ u in (0 : ℝ)..1, stepAllocation 0 u * topBid stepBeta (stepValue · u) =
          ∫ u in (0 : ℝ)..1, (Iio (1 / 2 : ℝ)).indicator (fun _ => 4 / 5) u :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          rw [htop u hu]
          by_cases h : u < 1 / 2
          · simp only [stepAllocation, Matrix.cons_val_zero, indicator_of_mem (mem_Iio.mpr h),
              Pi.one_apply, one_mul]
            exact max_eq_left (by linarith)
          · simp only [stepAllocation, Matrix.cons_val_zero,
              indicator_of_notMem (show u ∉ Iio (1 / 2 : ℝ) from h), zero_mul]
      refine e1.trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iio,
        setIntegral_const]
      have : Ioc (0 : ℝ) 1 ∩ Iio (1 / 2) = Ioo 0 (1 / 2) := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨a, -⟩, c⟩; exact ⟨a, c⟩
        · rintro ⟨a, c⟩; exact ⟨⟨a, by linarith⟩, c⟩
      rw [this]
      norm_num [stepBudget]
    · have e1 : ∫ u in (0 : ℝ)..1, stepAllocation 1 u * topBid stepBeta (stepValue · u) =
          ∫ u in (0 : ℝ)..1, (Ici (1 / 2 : ℝ)).indicator (fun u => 8 / 5 * u) u :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          rw [htop u hu]
          by_cases h : 1 / 2 ≤ u
          · simp only [stepAllocation, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              indicator_of_mem (mem_Ici.mpr h), Pi.one_apply, one_mul]
            exact max_eq_right (by linarith)
          · simp only [stepAllocation, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              indicator_of_notMem (show u ∉ Ici (1 / 2 : ℝ) from h), zero_mul]
      refine e1.trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici]
      have : Ioc (0 : ℝ) 1 ∩ Ici (1 / 2) = Icc (1 / 2) 1 := by
        ext u; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨⟨-, a⟩, c⟩; exact ⟨c, a⟩
        · rintro ⟨a, c⟩; exact ⟨⟨by linarith, c⟩, a⟩
      rw [this, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_const_mul, integral_id]
      norm_num [stepBudget]
  exact
    { aesm := fun i => by
        fin_cases i
        · exact (measurable_one.indicator measurableSet_Iio).aestronglyMeasurable
        · exact (measurable_one.indicator measurableSet_Ici).aestronglyMeasurable
      x_nonneg := fun i => .of_forall fun u => by
        fin_cases i
        · exact indicator_nonneg (fun _ _ => zero_le_one) _
        · exact indicator_nonneg (fun _ _ => zero_le_one) _
      win_bid := fun i => by
        filter_upwards [hmem] with u hu hx
        rw [htop u hu]
        fin_cases i
        · have h : u < 1 / 2 := by
            by_contra h
            simp only [Fin.zero_eta, stepAllocation, Matrix.cons_val_zero,
              indicator_of_notMem (show u ∉ Iio (1 / 2 : ℝ) from h), lt_irrefl] at hx
          rw [max_eq_left (by linarith)]
          simp [stepBeta, stepValue]
        · have h : 1 / 2 ≤ u := by
            by_contra h
            simp only [Fin.mk_one, stepAllocation, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              indicator_of_notMem (show u ∉ Ici (1 / 2 : ℝ) from h), lt_irrefl] at hx
          rw [max_eq_right (by linarith)]
          simp only [Fin.mk_one, stepBeta, stepValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            min_eq_right hu.2, max_eq_right hu.1]
          ring
      x_sum_le := .of_forall fun u => (hsum u).le
      x_sum_eq := .of_forall fun u _ => hsum u
      beta_nonneg := fun i => by fin_cases i <;> norm_num [stepBeta]
      beta_le_one := fun i => by fin_cases i <;> norm_num [stepBeta]
      spend_le := fun i => (hspend i).le
      beta_eq_one := fun i h => absurd h (hspend i).not_lt }

theorem stepBeta_pos (i : Fin 2) : 0 < stepBeta i := by fin_cases i <;> norm_num [stepBeta]

/-! ### The second difference -/

/-- [The population's second difference](goal) at a step [`0 < e ≤ 1/10`](hyp:he,he1). -/
theorem secondDifference_stepMarket {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 10) :
    secondDifference (meanTopBid unitSupply stepValue) stepBeta e 0 1 =
      -(2 / 5) / (16 / 25 - e ^ 2) := by
  have h1 : (4 / 5 + e : ℝ) ≠ 0 := by positivity
  have h2 : (4 / 5 - e : ℝ) ≠ 0 := by linarith
  have h3 : (16 / 25 - e ^ 2 : ℝ) ≠ 0 := by
    have : (16 / 25 - e ^ 2 : ℝ) = (4 / 5 + e) * (4 / 5 - e) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  rw [secondDifference, meanTopBid_stepMarket, meanTopBid_stepMarket, meanTopBid_stepMarket,
    meanTopBid_stepMarket]
  · simp only [stepBeta, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), Pi.single_eq_of_ne (one_ne_zero' (Fin 2)),
      mul_zero, mul_one, add_zero, sub_zero]
    have h4 := he.ne'
    have h5 : (4 / 5 + e) * (4 / 5 - e) = 16 / 25 - e ^ 2 := by ring
    rw [div_eq_div_iff (by positivity) h3]
    have h6 : ∀ x y : ℝ, x / (4 * y) = x * y⁻¹ / 4 := fun x y => by
      rw [div_eq_mul_inv, mul_inv]; ring
    simp only [h6]
    have h7 : (4 / 5 + e) * (4 / 5 + e)⁻¹ = 1 := mul_inv_cancel₀ h1
    have h8 : (4 / 5 - e) * (4 / 5 - e)⁻¹ = 1 := mul_inv_cancel₀ h2
    linear_combination (16 / 5 * e / 4) * (4 / 5 - e) * h7 - (16 / 5 * e / 4) * (4 / 5 + e) * h8
  all_goals
    simp only [stepBeta, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), Pi.single_eq_of_ne (one_ne_zero' (Fin 2)),
      mul_zero, mul_one, add_zero, sub_zero]
    linarith

/-- [The cross derivative of the dual objective at `β` is `-5/8`](goal). -/
theorem dualHessian_stepMarket :
    dualHessian unitSupply stepValue stepBudget stepBeta (Pi.single 0 1) (Pi.single 1 1) =
      -(5 / 8) := by
  obtain ⟨C, r, hC, hr, h⟩ := exists_abs_secondDifference_sub_le (contDiffAt_stepMarket 4) 0 1
  rw [dualHessian_apply stepBeta_pos (contDiffAt_stepMarket 2), Fin.sum_univ_two]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (zero_ne_one' (Fin 2)),
    Pi.single_eq_of_ne (one_ne_zero' (Fin 2)), mul_zero, zero_mul, add_zero]
  set Q := fderiv ℝ (fderiv ℝ (meanTopBid unitSupply stepValue)) stepBeta (Pi.single 0 1)
    (Pi.single 1 1)
  have hw : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun e : ℝ => -(2 / 5) / (16 / 25 - e ^ 2)) (𝓝[>] 0) (𝓝 Q) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun e : ℝ => C * e ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hw.pow 2).const_mul C
    refine squeeze_zero' (.of_forall fun e => dist_nonneg) ?_ hlim
    filter_upwards [self_mem_nhdsWithin, hw.eventually_le_const hr,
      hw.eventually_le_const (show (0 : ℝ) < 1 / 10 by norm_num)] with e k1 k2 k3
    rw [Real.dist_eq, ← secondDifference_stepMarket k1 k3]
    exact h e k1 k2
  have h2 : Tendsto (fun e : ℝ => -(2 / 5) / (16 / 25 - e ^ 2)) (𝓝[>] 0) (𝓝 (-(5 / 8))) := by
    have := (tendsto_const_nhds (x := (-(2 / 5) : ℝ)) (f := 𝓝[>] (0 : ℝ))).div
      ((hw.pow 2).const_sub (16 / 25)) (by norm_num)
    convert this using 2
    norm_num
  exact tendsto_nhds_unique h1 h2

/-- [Bids at `β` are within `8 e` of each other only on a share of at most `10 e`](goal) of the
items. -/
theorem measureReal_nearTies_stepMarket {e : ℝ} (he : 0 < e) :
    unitSupply.real {u | bidGap stepBeta (stepValue · u) ≤ 4 * 2 * e} ≤ 10 * e := by
  have hsub : {u | bidGap stepBeta (stepValue · u) ≤ 4 * 2 * e} ∩ Icc 0 1 ⊆
      Icc (1 / 2 - 5 * e) (1 / 2 + 5 * e) := by
    rintro u ⟨h1, hu⟩
    rw [mem_ofPred_eq] at h1
    have b0 : stepBeta 0 * stepValue 0 u = 4 / 5 := by simp [stepBeta, stepValue]
    have b1 : stepBeta 1 * stepValue 1 u = 8 / 5 * u := by
      simp only [stepBeta, stepValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        min_eq_right hu.2, max_eq_right hu.1]
      ring
    rcases le_total (8 / 5 * u) (4 / 5) with h | h
    · have := le_bidGap (β := stepBeta) (w := (stepValue · u)) (j := 0) (c := 4 / 5 - 8 / 5 * u)
        (by rw [b0]; linarith [hu.1]) fun k hk => by
          obtain rfl : k = 1 := by omega
          rw [b0, b1]; linarith
      constructor <;> linarith
    · have := le_bidGap (β := stepBeta) (w := (stepValue · u)) (j := 1) (c := 8 / 5 * u - 4 / 5)
        (by rw [b1]; linarith) fun k hk => by
          obtain rfl : k = 0 := by omega
          rw [b0, b1]; linarith
      constructor <;> linarith
  rw [unitSupply, measureReal_restrict_apply' measurableSet_Icc]
  refine (measureReal_mono hsub (by simp)).trans ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith

/-! ### The mean squared error -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℕ → Ω → ℝ}

/-- [The mean squared error of the numerical cross derivative of the sampled dual objective at
`β`](goal), from the first `t` items and with step `e`. -/
noncomputable def stepError (P : Measure Ω) (θ : ℕ → Ω → ℝ) (t : ℕ) (e : ℝ) : ℝ :=
  ∫ ω, (secondDifference (dualObjective (sampleSupply t)
      (sampleValue stepValue (firstItems (θ · ω) t)) stepBudget) stepBeta e 0 1 -
    dualHessian unitSupply stepValue stepBudget stepBeta (Pi.single 0 1) (Pi.single 1 1)) ^ 2 ∂P

theorem secondDifference_dualObjective_stepMarket (e : ℝ) :
    secondDifference (dualObjective unitSupply stepValue stepBudget) stepBeta e 0 1 =
      secondDifference (meanTopBid unitSupply stepValue) stepBeta e 0 1 := by
  simp only [secondDifference, dualObjective, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (zero_ne_one' (Fin 2)),
    Pi.single_eq_of_ne (one_ne_zero' (Fin 2)), mul_zero, mul_one, add_zero, sub_zero]
  ring

/-- **The lower bound.** For [an independent sample](hyp:hθ) of any size [`t ≥ 1`](hyp:ht) and [any
step `0 < e ≤ 1/20`](hyp:he,he1), [the mean squared error is at least `(e⁴ + 1 / (t e)) /
60`](goal). -/
theorem stepError_ge (hθ : IsIIDSample P unitSupply θ) {t : ℕ} (ht : t ≠ 0) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1 / 20) : 1 / 60 * (e ^ 4 + 1 / (t * e)) ≤ stepError P θ t e := by
  have : NeZero t := ⟨ht⟩
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have hv := isBoundedValuation_stepValue
  have hd : 0 < 16 / 25 - e ^ 2 := by nlinarith
  have hm := secondDifference_stepMarket he (he1.trans (by norm_num))
  have e1 := (hθ.first t).integral_secondDifference_sub_const_sq (b := stepBudget) hv stepBeta he 0
    1 (dualHessian unitSupply stepValue stepBudget stepBeta (Pi.single 0 1) (Pi.single 1 1))
  have e2 : stepError P θ t e = _ := e1
  rw [e2, secondDifference_dualObjective_stepMarket, hm, dualHessian_stepMarket]
  set D := fun u => secondDifference (topBid · (stepValue · u)) stepBeta e 0 1 with hD
  have hDm := measurable_secondDifference_topBid hv stepBeta e 0 1
  have hL : MemLp D 2 unitSupply := MemLp.of_bound hDm.aestronglyMeasurable (2 / (2 * e))
    (ae_of_all _ fun u => abs_secondDifference_topBid_le (fun i => hv.nonneg i u)
      (fun i => hv.le i u) stepBeta he 0 1)
  have hvar := variance_eq_sub hL
  have hmean : ∫ u, D u ∂unitSupply = -(2 / 5) / (16 / 25 - e ^ 2) := by
    rw [← hm, secondDifference_meanTopBid hv]
  have hcs := sq_secondDifference_meanTopBid_le (μ := unitSupply) hv stepBeta he 0 1
  have hnear := measureReal_nearTies_stepMarket he
  rw [hm] at hcs
  rw [hmean] at hvar
  simp only [Pi.pow_apply] at hvar
  set A := ∫ u, D u ^ 2 ∂unitSupply with hA
  have hA0 : 0 ≤ A := integral_nonneg fun u => sq_nonneg _
  set q := (-(2 / 5) / (16 / 25 - e ^ 2)) ^ 2 with hq
  have hq1 : 25 / 64 ≤ q := by
    rw [hq, div_pow, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg e]
  have h1 : q ≤ A * (10 * e) := hcs.trans (mul_le_mul_of_nonneg_left hnear hA0)
  have h2 : 1 / 60 / e ≤ Var[D; unitSupply] := by
    rw [hvar, div_le_iff₀ he]
    nlinarith
  have h3 : 1 / 60 * e ^ 4 ≤ (-(2 / 5) / (16 / 25 - e ^ 2) - -(5 / 8)) ^ 2 := by
    have : -(2 / 5) / (16 / 25 - e ^ 2) - -(5 / 8) = -(5 / 8 * e ^ 2) / (16 / 25 - e ^ 2) := by
      rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
      ring
    rw [this, div_pow, le_div_iff₀ (by positivity)]
    have h4 : (16 / 25 - e ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hd.le (by nlinarith [sq_nonneg e])
    have h5 : 0 ≤ e ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5]
  have h6 := div_le_div_of_nonneg_right h2 ht0.le
  have h7 : 1 / 60 / e / t = 1 / 60 * (1 / (t * e)) := by field_simp
  rw [h7] at h6
  change _ ≤ Var[D; unitSupply] / t + _
  linarith

/-- **The rate.** For [an independent sample](hyp:hθ), [the mean squared error is of exact order
`e⁴ + 1 / (t e)`, uniformly in the sample size and in small steps](goal). -/
theorem stepMarket_mse_bounds (hθ : IsIIDSample P unitSupply θ) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ 0 < r ∧ ∀ t : ℕ, t ≠ 0 → ∀ e, 0 < e → e ≤ r →
      c * (e ^ 4 + 1 / (t * e)) ≤ stepError P θ t e ∧
        stepError P θ t e ≤ C * (e ^ 4 + 1 / (t * e)) := by
  obtain ⟨C, r, hC, hr, h⟩ := exists_integral_secondDifference_sub_sq_le (b := stepBudget) hθ
    isBoundedValuation_stepValue stepBeta_pos (contDiffAt_stepMarket 4) 0 1
  refine ⟨1 / 60, C + 1, min r (1 / 20), by norm_num, by positivity, lt_min hr (by norm_num),
    fun t ht e he her => ⟨stepError_ge hθ ht he (her.trans (min_le_right _ _)),
      (h t ht e he (her.trans (min_le_left _ _))).trans ?_⟩⟩
  have : 0 ≤ e ^ 4 + 1 / (t * e) := by positivity
  nlinarith

/-- **No step beats `t^(-4/5)`.** [For every sample size and every step `0 < e ≤ 1/20`, the mean
squared error is at least `t^(-4/5) / 60`](goal). -/
theorem stepMarket_mse_lower_bound (hθ : IsIIDSample P unitSupply θ) {t : ℕ} (ht : t ≠ 0) {e : ℝ}
    (he : 0 < e) (he1 : e ≤ 1 / 20) :
    1 / 60 * (t : ℝ) ^ (-(4 / 5) : ℝ) ≤ stepError P θ t e := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  refine le_trans ?_ (stepError_ge hθ ht he he1)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set s := (t : ℝ) ^ (-(1 / 5) : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos ht0 _
  have hs4 : (t : ℝ) ^ (-(4 / 5) : ℝ) = s ^ 4 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hs5 : t * s ^ 5 = 1 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ ht0.ne']
  rw [hs4]
  rcases le_total s e with h | h
  · exact (pow_le_pow_left₀ hs0.le h 4).trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (by positivity)]
    calc s ^ 4 * (t * e) ≤ s ^ 4 * (t * s) := by gcongr
      _ = 1 := by rw [← hs5]; ring

/-- **The step `t^(-1/5)` attains the order `t^(-4/5)`.** [For large samples the mean squared error
at that step is at most a constant times `t^(-4/5)`](goal). With `stepMarket_mse_lower_bound`, no
step has an error of smaller order. -/
theorem stepMarket_mse_optimal_step (hθ : IsIIDSample P unitSupply θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      stepError P θ t ((t : ℝ) ^ (-(1 / 5) : ℝ)) ≤ C * (t : ℝ) ^ (-(4 / 5) : ℝ) := by
  obtain ⟨c, C, r, hc, hC, hr, h⟩ := stepMarket_mse_bounds hθ
  have hz : Tendsto (fun t : ℕ => (t : ℝ) ^ (-(1 / 5) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hz.eventually_le_const hr, eventually_ne_atTop 0] with t h1 h2
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
  refine (h t h2 _ (Real.rpow_pos_of_pos ht0 _) h1).2.trans (le_of_eq ?_)
  have h3 : ((t : ℝ) ^ (-(1 / 5) : ℝ)) ^ 4 = (t : ℝ) ^ (-(4 / 5) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have h4 : (t : ℝ) * (t : ℝ) ^ (-(1 / 5) : ℝ) = (t : ℝ) ^ (4 / 5 : ℝ) := by
    calc (t : ℝ) * (t : ℝ) ^ (-(1 / 5) : ℝ)
        = (t : ℝ) ^ (1 : ℝ) * (t : ℝ) ^ (-(1 / 5) : ℝ) := by rw [Real.rpow_one]
      _ = (t : ℝ) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
  rw [h3, h4, one_div, ← Real.rpow_neg ht0.le]
  ring

/-- **The recommended step is too long.** [The mean squared error with the step `t^(-1/5)`, divided
by that with the step `t^(-1/6)`, tends to zero](goal). -/
theorem stepMarket_ratio_tendsto_zero (hθ : IsIIDSample P unitSupply θ) :
    Tendsto (fun t : ℕ => stepError P θ t ((t : ℝ) ^ (-(1 / 5) : ℝ)) /
      stepError P θ t ((t : ℝ) ^ (-(1 / 6) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨c, C, r, hc, hC, hr, h⟩ := stepMarket_mse_bounds hθ
  have hz : ∀ p : ℝ, 0 < p → Tendsto (fun t : ℕ => (t : ℝ) ^ (-p)) atTop (𝓝 0) := fun p hp =>
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun t : ℕ => 2 * C / c * (t : ℝ) ^ (-(2 / 15) : ℝ)) atTop (𝓝 0) := by
    simpa using (hz (2 / 15) (by norm_num)).const_mul (2 * C / c)
  refine squeeze_zero' (.of_forall fun t => div_nonneg (integral_nonneg fun ω => sq_nonneg _)
    (integral_nonneg fun ω => sq_nonneg _)) ?_ hlim
  filter_upwards [(hz (1 / 5) (by norm_num)).eventually_le_const hr,
    (hz (1 / 6) (by norm_num)).eventually_le_const hr, eventually_ne_atTop 0] with t h1 h2 h3
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
  have hp : ∀ p : ℝ, 0 < (t : ℝ) ^ p := fun p => Real.rpow_pos_of_pos ht0 p
  have k1 := (h t h3 _ (hp _) h1).2
  have k2 := (h t h3 _ (hp _) h2).1
  have e1 : ((t : ℝ) ^ (-(1 / 5) : ℝ)) ^ 4 = (t : ℝ) ^ (-(4 / 5) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have e2 : 1 / (t * (t : ℝ) ^ (-(1 / 5) : ℝ)) = (t : ℝ) ^ (-(4 / 5) : ℝ) := by
    rw [one_div, inv_eq_iff_eq_inv, ← Real.rpow_neg ht0.le]
    nth_rw 1 [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add ht0]; norm_num
  have e3 : ((t : ℝ) ^ (-(1 / 6) : ℝ)) ^ 4 = (t : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have e4 : (t : ℝ) ^ (-(4 / 5) : ℝ) = (t : ℝ) ^ (-(2 / 15) : ℝ) * (t : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_add ht0]; norm_num
  rw [e1, e2] at k1
  rw [e3] at k2
  have k3 : c * (t : ℝ) ^ (-(2 / 3) : ℝ) ≤ stepError P θ t ((t : ℝ) ^ (-(1 / 6) : ℝ)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) k2
    exact le_add_of_nonneg_right (one_div_nonneg.mpr (mul_nonneg ht0.le (hp _).le))
  have k4 : 0 < c * (t : ℝ) ^ (-(2 / 3) : ℝ) := mul_pos hc (hp _)
  rw [div_le_iff₀ (k4.trans_le k3)]
  refine k1.trans ?_
  calc C * ((t : ℝ) ^ (-(4 / 5) : ℝ) + (t : ℝ) ^ (-(4 / 5) : ℝ))
      = 2 * C / c * (t : ℝ) ^ (-(2 / 15) : ℝ) * (c * (t : ℝ) ^ (-(2 / 3) : ℝ)) := by
        rw [e4]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k3 (mul_nonneg (by positivity) (hp _).le)

/-- **The printed rate fails.** The step `t^(-1/4)` satisfies the conditions of Theorem 9: [it tends
to zero, and `√t` times it tends to infinity](goal). But [the mean squared error divided by the
printed rate `e⁴ + 1 / (t e²)` tends to zero](goal), so it is not of that order. -/
theorem stepMarket_printed_rate_fails (hθ : IsIIDSample P unitSupply θ) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ => √(t : ℝ) * (t : ℝ) ^ (-(1 / 4) : ℝ)) atTop atTop ∧
      Tendsto (fun t : ℕ => stepError P θ t ((t : ℝ) ^ (-(1 / 4) : ℝ)) /
        (((t : ℝ) ^ (-(1 / 4) : ℝ)) ^ 4 + 1 / (t * ((t : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2))) atTop
        (𝓝 0) := by
  have hz : ∀ p : ℝ, 0 < p → Tendsto (fun t : ℕ => (t : ℝ) ^ (-p)) atTop (𝓝 0) := fun p hp =>
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ t : ℕ in atTop, (0 : ℝ) < t :=
    (eventually_gt_atTop 0).mono fun t ht => Nat.cast_pos.mpr ht
  refine ⟨hz (1 / 4) (by norm_num), ?_, ?_⟩
  · refine ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [hpos] with t ht
    rw [Function.comp_apply, Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  · refine tendsto_div_of_small_step hθ isBoundedValuation_stepValue stepBeta_pos
      (contDiffAt_stepMarket 4) (hz (1 / 4) (by norm_num))
      (hpos.mono fun t ht => Real.rpow_pos_of_pos ht _) ?_ 0 1
    refine (hz (1 / 2) (by norm_num)).congr' ?_
    filter_upwards [hpos] with t ht
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    nth_rw 2 [← Real.rpow_one (t : ℝ)]
    rw [← Real.rpow_add ht]
    norm_num

end ExperimentLib.LiaoKroerBootstrap
