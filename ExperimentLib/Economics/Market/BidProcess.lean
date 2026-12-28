module

public import ExperimentLib.Economics.Market.HessianRate
public import ExperimentLib.Economics.Market.WeightedExpansion
public import ExperimentLib.Statistics.Resampling.ExchangeableProcess

/-!
# The highest bid as a Lipschitz class, and the growth of the dual objective

The highest bid `max_i β_i v_i(θ)` is Lipschitz in the multipliers, uniformly over items, and so are
its remainders after a linear approximation. Bootstrap processes indexed by the multipliers can
therefore be bounded uniformly with `ExperimentLib.Statistics.Resampling.ExchangeableProcess`. For
the numerical bootstrap, which gives item `τ` the weight `1 + ε √t (W_τ - 1)`, the objective is the
population dual plus `ε` times such a process.

## Main definitions

* `scaledRemainder`: the remainder of the highest bid at `β + e y`, divided by `e`.
* `numericalWeights`: the weights of the numerical bootstrap.

## Main results

* `isLipschitzClass_topBid`, `isLipschitzClass_scaledRemainder`: the classes are Lipschitz.
* `eventually_scaledRemainder_sq_le`: the remainders are small in mean square, uniformly.
* `eventually_abs_localDual_sub_le`: the expansion of the population dual, uniformly over a ball.
* `exists_dual_growth`: at a stationary point, the dual grows at least quadratically nearby and
  linearly further away.
* `weightedDual_numericalWeights`: the objective of the numerical bootstrap.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Claims 1 to 3 and Appendix A.5.
-/

@[expose] public section

open ExperimentLib.Probability.EmpiricalProcess ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling Finset MeasureTheory ProbabilityTheory Filter Topology

namespace ExperimentLib.Economics

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ}
  {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}

/-! ### Lipschitz classes -/

/-- [The highest bids are a Lipschitz class](goal), indexed by the multipliers. -/
theorem isLipschitzClass_topBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) :
    IsLipschitzClass μ (fun y ξ => topBid y (v · ξ)) (2 * |V| + 1) where
  measurable _ := measurable_topBid hv _
  integrable _ := integrable_topBid hv _
  lipschitz y z ξ := (abs_topBid_sub_le (hv.nonneg · ξ) (hv.le · ξ) z y).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self V, abs_nonneg V]) (norm_nonneg _))

/-- The [remainder of the highest bid at `β + e y`, divided by `e`](goal). -/
noncomputable def scaledRemainder (v : ι → Θ → ℝ) (β : ι → ℝ) (e : ℝ) (y : ι → ℝ) (ξ : Θ) : ℝ :=
  e⁻¹ * bidRemainder β (e • y) (v · ξ)

omit [MeasurableSpace Θ] in
theorem bidRemainder_smul (e : ℝ) (y : ι → ℝ) (w : ι → ℝ) : bidRemainder β (e • y) w =
    topBid (β + e • y) w - topBid β w - e * ∑ i, topBidGrad β w i * y i := by
  rw [bidRemainder, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- [The scaled remainders are a Lipschitz class](goal), with a constant that does not depend on the
scale. -/
theorem isLipschitzClass_scaledRemainder [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (e : ℝ) : IsLipschitzClass μ (scaledRemainder v β e) (2 * |V| + 1) where
  measurable _ := (measurable_bidRemainder hv _ _).const_mul _
  integrable y := (Integrable.of_bound (measurable_bidRemainder hv _ _).aestronglyMeasurable
    (2 * V * ‖e • y‖) (.of_forall fun ξ =>
      abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))).const_mul _
  lipschitz y z ξ := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hV : 0 ≤ V := (hv.nonneg j ξ).trans (hv.le j ξ)
    have hR : 0 ≤ (2 * |V| + 1) * ‖y - z‖ := by positivity
    rcases eq_or_ne e 0 with rfl | he
    · simpa [scaledRemainder] using hR
    have h1 := abs_topBid_sub_le (hv.nonneg · ξ) (hv.le · ξ) (β + e • z) (β + e • y)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs] at h1
    have h2 : |∑ i, topBidGrad β (v · ξ) i * (y i - z i)| ≤ V * ‖y - z‖ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |topBidGrad β (v · ξ) i * (y i - z i)| ≤
          ∑ i, topBidGrad β (v · ξ) i * ‖y - z‖ := sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (topBidGrad_nonneg (hv.nonneg · ξ) i)]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) i)
              (topBidGrad_nonneg (hv.nonneg · ξ) i)
        _ = (∑ i, topBidGrad β (v · ξ) i) * ‖y - z‖ := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_topBidGrad_le hV (hv.le · ξ)) (norm_nonneg _)
    have h3 : scaledRemainder v β e y ξ - scaledRemainder v β e z ξ =
        e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid (β + e • z) (v · ξ)) -
          ∑ i, topBidGrad β (v · ξ) i * (y i - z i) := by
      simp only [scaledRemainder, bidRemainder_smul, mul_sub, sum_sub_distrib]
      field_simp
      ring
    rw [h3]
    refine (abs_sub _ _).trans ?_
    have h4 : |e⁻¹ * (topBid (β + e • y) (v · ξ) - topBid (β + e • z) (v · ξ))| ≤
        V * ‖y - z‖ := by
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr he)]
      linarith
    rw [abs_of_nonneg hV]
    nlinarith [norm_nonneg (y - z)]

/-- When [almost no item is tied at `β`](hyp:h0) and [`e → 0`](hyp:he,he0), [the second moments of
the scaled remainders tend to zero uniformly over the ball of radius `R`](goal). -/
theorem eventually_scaledRemainder_sq_le [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (h0 : ∀ᵐ ξ ∂μ, (v · ξ) ≠ 0 → 0 < bidGap β (v · ξ)) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) {R ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ t in atTop, ∀ y : ι → ℝ, ‖y‖ ≤ R → MemLp (scaledRemainder v β (e t) y) 2 μ ∧
      ∫ ξ, scaledRemainder v β (e t) y ξ ^ 2 ∂μ ≤ ρ := by
  obtain ⟨ξ₀⟩ : Nonempty Θ := nonempty_of_isProbabilityMeasure μ
  have hV : 0 ≤ V := (hv.nonneg (Classical.arbitrary ι) ξ₀).trans (hv.le _ ξ₀)
  set D : ℝ := (2 * V * R) ^ 2 + 1
  obtain ⟨r, hr, hr'⟩ := exists_measureReal_nearTies_lt hv h0 (show 0 < ρ / D by positivity)
  have h1 : Tendsto (fun t => 2 * V * (e t * R)) atTop (𝓝 0) := by
    simpa using (he.mul_const R).const_mul (2 * V)
  filter_upwards [he0, h1.eventually_lt_const hr] with t ht ht1 y hy
  refine ⟨(MemLp.of_bound (measurable_bidRemainder hv _ _).aestronglyMeasurable
    (2 * V * ‖e t • y‖) (.of_forall fun ξ =>
      abs_bidRemainder_le (hv.nonneg · ξ) (hv.le · ξ))).const_mul _, ?_⟩
  have hn : ‖e t • y‖ ≤ e t * R := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]; gcongr
  have h2 : ∀ ξ, scaledRemainder v β (e t) y ξ ^ 2 ≤
      (2 * V * R) ^ 2 * (nearTies v β r).indicator 1 ξ := fun ξ => by
    have h3 := bidRemainder_sq_le (β := β) hv (e t • y) ξ
    have h4 : (nearTies v β (2 * V * ‖e t • y‖)).indicator (1 : Θ → ℝ) ξ ≤
        (nearTies v β r).indicator 1 ξ :=
      Set.indicator_le_indicator_of_subset (nearTies_mono
        ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ht1.le)) (fun _ => zero_le_one) ξ
    have h5 : 0 ≤ (nearTies v β (2 * V * ‖e t • y‖)).indicator (1 : Θ → ℝ) ξ :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) ξ
    rw [scaledRemainder, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := h3
      _ ≤ (2 * V * (e t * R)) ^ 2 * (nearTies v β r).indicator 1 ξ := by gcongr
      _ = _ := by ring
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((integrable_const (1 : ℝ)).indicator (measurableSet_nearTies hv β _)).const_mul _)
      (.of_forall h2)).trans ?_
  rw [integral_const_mul]
  have h6 : ∫ ξ, (nearTies v β r).indicator (1 : Θ → ℝ) ξ ∂μ = μ.real (nearTies v β r) :=
    integral_indicator_one (measurableSet_nearTies hv β _)
  calc _ = (2 * V * R) ^ 2 * μ.real (nearTies v β r) := congrArg _ h6
    _ ≤ D * (ρ / D) := by
        refine mul_le_mul (by simp only [D]; linarith) hr'.le measureReal_nonneg (by positivity)
    _ = ρ := mul_div_cancel₀ _ (by positivity)

/-! ### The population dual -/

/-- The [gradient of the dual objective](goal). -/
theorem hasFDerivAt_dualObjective [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    HasFDerivAt (dualObjective μ v b)
      (dotCLM fun i => (∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) β := by
  have h1 := (hasFDerivAt_meanTopBid hv ((ae_untied_of_contDiffAt hv hβ hc).mono fun ξ h => by
    by_cases h0 : (v · ξ) = 0
    · exact .inr h0
    · exact .inl (h h0))).sub (hasFDerivAt_sum_mul_log b hβ)
  rw [← map_sub] at h1
  exact h1

/-- **The expansion of the population dual, uniformly.** Where [the mean highest bid is
`C²`](hyp:hβ,hc) and [`e → 0`](hyp:he,he0), [the rescaled remainder of the dual objective is within
`ε` of `½ 𝓗 y y` for all `y` in the ball of radius `R`](goal). -/
theorem eventually_abs_localDual_sub_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ᶠ t in atTop, 0 < e t) {R : ℝ} (hR : 0 < R) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ y : ι → ℝ, ‖y‖ ≤ R →
      |localDual μ v b β (e t) y - 2⁻¹ * dualHessian μ v b β y y| ≤ ε := by
  have h1 := (contDiffAt_dualObjective (b := b) hβ hc).isLittleO_sub_taylor_two.def
    (c := ε / R ^ 2) (by positivity)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  filter_upwards [he0, he.eventually_lt_const (div_pos hρ hR)] with t h4 h5 y hy
  have h6 : ‖e t • y‖ < ρ := by
    rw [norm_smul, Real.norm_of_nonneg h4.le]
    exact (mul_le_mul_of_nonneg_left hy h4.le).trans_lt ((lt_div_iff₀ hR).mp h5)
  have h7 := h2 (y := β + e t • y) (by simpa [dist_eq_norm] using h6)
  simp only [add_sub_cancel_left] at h7
  rw [(hasFDerivAt_dualObjective hv hβ hc).fderiv] at h7
  have h8 : dualObjective μ v b (β + e t • y) - dualObjective μ v b β -
      dotCLM (fun i => (∫ ξ, topBidGrad β (v · ξ) i ∂μ) - b i / β i) (e t • y) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (dualObjective μ v b)) β (e t • y) (e t • y) =
      e t ^ 2 * (localDual μ v b β (e t) y - 2⁻¹ * dualHessian μ v b β y y) := by
    have h9 : fderiv ℝ (fderiv ℝ (dualObjective μ v b)) β (e t • y) (e t • y) =
        e t ^ 2 * dualHessian μ v b β y y := by
      simp only [dualHessian, map_smul, _root_.smul_apply, smul_eq_mul]; ring
    rw [h9, dotCLM_apply, localDual, mul_sub, mul_inv_cancel_left₀ (pow_ne_zero 2 h4.ne')]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h8, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ e t ^ 2), norm_pow, norm_norm,
    norm_smul, Real.norm_of_nonneg h4.le, mul_pow, mul_left_comm] at h7
  have h9 := le_of_mul_le_mul_left h7 (by positivity)
  rw [Real.norm_eq_abs] at h9
  refine h9.trans ?_
  calc ε / R ^ 2 * ‖y‖ ^ 2 ≤ ε / R ^ 2 * R ^ 2 := by gcongr
    _ = ε := by field_simp

/-- **Growth of the dual objective.** At [a point where the gradient of the dual
vanishes](hyp:hJ), [the dual exceeds its minimum by at least `c ‖y - β‖²` within a distance `r`, and
by at least `c ‖y - β‖` further away, over all positive multipliers](goal). -/
theorem exists_dual_growth [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i) :
    ∃ c > 0, ∃ r > 0, r ≤ 1 ∧ ∀ y : ι → ℝ, (∀ i, 0 < y i) →
      (‖y - β‖ ≤ r → c * ‖y - β‖ ^ 2 ≤ dualObjective μ v b y - dualObjective μ v b β) ∧
      (r ≤ ‖y - β‖ → c * ‖y - β‖ ≤ dualObjective μ v b y - dualObjective μ v b β) := by
  obtain ⟨c, hc0, hcurv⟩ := exists_curvature hv hb hβ hc
  have h1 := (contDiffAt_dualObjective (b := b) hβ hc).isLittleO_sub_taylor_two.def
    (c := c / 4) (by positivity)
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  set r : ℝ := min 1 (ρ / 2)
  have hr : 0 < r := by positivity
  have h3 : ∀ y, ‖y - β‖ ≤ r →
      c / 4 * ‖y - β‖ ^ 2 ≤ dualObjective μ v b y - dualObjective μ v b β := fun y hy => by
    have h4 := h2 (y := y) (by
      rw [dist_eq_norm]; exact hy.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
    rw [(hasFDerivAt_dualObjective hv hβ hc).fderiv, dotCLM_apply,
      sum_eq_zero fun i _ => by rw [hJ i, sub_self, zero_mul], sub_zero, norm_pow, norm_norm,
      Real.norm_eq_abs, smul_eq_mul] at h4
    have h5 := (abs_le.mp h4).1
    have h6 := hcurv (y - β)
    rw [dualHessian] at h6
    linarith
  refine ⟨c / 4 * r, by positivity, r, hr, min_le_left _ _, fun y hy =>
    ⟨fun h4 => ?_, fun h4 => ?_⟩⟩
  · refine le_trans ?_ (h3 y h4)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  · -- move along the segment to distance `r`
    set N := ‖y - β‖
    have hN : 0 < N := hr.trans_le h4
    set a := r / N
    have ha : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := (div_le_one hN).mpr h4
    set z : ι → ℝ := (1 - a) • β + a • y with hz
    have hzβ : z - β = a • (y - β) := by rw [hz]; module
    have h5 : ‖z - β‖ = r := by
      rw [hzβ, norm_smul, Real.norm_of_nonneg ha]; exact div_mul_cancel₀ _ hN.ne'
    have h6 := h3 z h5.le
    have h7 : meanTopBid μ v z ≤ (1 - a) * meanTopBid μ v β + a * meanTopBid μ v y :=
      (convexOn_meanTopBid hv).2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr ha1) ha
        (by ring)
    have h8 : (1 - a) * ∑ i, b i * Real.log (β i) + a * ∑ i, b i * Real.log (y i) ≤
        ∑ i, b i * Real.log (z i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (hβ i)) (Set.mem_Ioi.mpr (hy i))
        (sub_nonneg.mpr ha1) ha (by ring)
      simp only [smul_eq_mul] at this
      have := mul_le_mul_of_nonneg_left this (hb i).le
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h9 : c / 4 * r ^ 2 ≤ a * (dualObjective μ v b y - dualObjective μ v b β) := by
      rw [h5] at h6
      simp only [dualObjective] at h6 ⊢
      linarith
    have h10 : a * (dualObjective μ v b y - dualObjective μ v b β) * N =
        r * (dualObjective μ v b y - dualObjective μ v b β) := by
      simp only [a]; field_simp
    have h11 := mul_le_mul_of_nonneg_right h9 hN.le
    rw [h10] at h11
    refine le_of_mul_le_mul_left ?_ hr
    linarith

/-! ### The numerical bootstrap -/

/-- The [weights `1 + e √t (w_τ - 1)`](goal) of the numerical bootstrap. They can be negative. -/
noncomputable def numericalWeights (e : ℝ) {t : ℕ} (w : Fin t → ℝ) : Fin t → ℝ :=
  fun τ => 1 + e * √(t : ℝ) * (w τ - 1)

/-- **The objective of the numerical bootstrap** is [the population dual plus `e` times a centered
process with weights `(w_τ - 1 + (e √t)⁻¹) / √t`](goal), when [the weights `w` sum to `t`](hyp:hw).
-/
theorem weightedDual_numericalWeights {t : ℕ} (ht : 0 < t) {e : ℝ} (he : 0 < e) {w : Fin t → ℝ}
    (hw : ∑ τ, w τ = (t : ℝ)) (s : Fin t → Θ) (y : ι → ℝ) :
    weightedDual (numericalWeights e w) (sampleValue v s) b y = dualObjective μ v b y +
      e * shiftedProcess μ (fun y ξ => topBid y (v · ξ)) (e * √(t : ℝ))⁻¹ w s y := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set q := √(t : ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr ht'
  have hqt : (t : ℝ) = q * q := (Real.mul_self_sqrt ht'.le).symm
  set m := ∫ ξ, topBid y (v · ξ) ∂μ
  have h1 : ∑ τ, q⁻¹ * (w τ - 1 + (e * q)⁻¹) * (topBid y (v · (s τ)) - m) =
      q⁻¹ * ∑ τ, (w τ - 1 + (e * q)⁻¹) * topBid y (v · (s τ)) - e⁻¹ * m := by
    have h2 : ∑ τ, (w τ - 1 + (e * q)⁻¹) = q * e⁻¹ := by
      rw [sum_add_distrib, sum_sub_distrib, hw]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self, zero_add]
      rw [hqt]; field_simp
    calc _ = q⁻¹ * ∑ τ, (w τ - 1 + (e * q)⁻¹) * topBid y (v · (s τ)) -
          q⁻¹ * (∑ τ, (w τ - 1 + (e * q)⁻¹)) * m := by
            rw [mul_assoc, sum_mul, ← mul_sub, ← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun τ _ => by ring
      _ = _ := by rw [h2]; linear_combination (-(e⁻¹ * m)) * mul_inv_cancel₀ hq0.ne'
  have h3 : (t : ℝ)⁻¹ * ∑ τ, numericalWeights e w τ * topBid y (v · (s τ)) =
      e * (q⁻¹ * ∑ τ, (w τ - 1 + (e * q)⁻¹) * topBid y (v · (s τ))) := by
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    simp only [numericalWeights, ← hq]
    rw [hqt]
    have h5 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
    have h6 : e * e⁻¹ = 1 := mul_inv_cancel₀ he.ne'
    rw [mul_inv, mul_inv]
    linear_combination ((q⁻¹ * e * (w τ - 1) * topBid y (v · (s τ)))) * h5 -
      q⁻¹ * q⁻¹ * topBid y (v · (s τ)) * h6
  have h4 : (t : ℝ)⁻¹ * ∑ τ, numericalWeights e w τ * topBid y (sampleValue v s · τ) =
      (t : ℝ)⁻¹ * ∑ τ, numericalWeights e w τ * topBid y (v · (s τ)) := rfl
  simp only [weightedDual, dualObjective, meanTopBid, shiftedProcess, centeredSum, ← hq]
  rw [h4, h1, h3]
  linear_combination m * mul_inv_cancel₀ he.ne'

end ExperimentLib.Economics
