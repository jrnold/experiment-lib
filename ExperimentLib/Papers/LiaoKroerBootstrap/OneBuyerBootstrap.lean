module

public import ExperimentLib.Economics.Market.OneBuyer
public import ExperimentLib.Economics.Market.SampleLimit
public import ExperimentLib.Economics.Market.WeightedSample
public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianTheorem
public import ExperimentLib.Statistics.Resampling.ConditionalLaw
public import ExperimentLib.Statistics.Resampling.ExchangeableCLT
public import Mathlib.Probability.CentralLimitTheorem

/-!
# The standard bootstrap fails for pacing equilibria

One buyer has budget `1` and mean value `1`, so the buyer is unpaced and spends exactly the budget.
The multiplier of a sample is `min(1, 1 / mean)`, and that of a bootstrap sample is `min(1, 1 /
weighted mean)`. The statistic `√t (β^b - β^γ)` depends on the data through `√t (1 - mean)` even in
the limit, so its conditional law converges to no fixed law.

## Main results

* `tendstoInDistribution_multiplier`: `√t (β^γ - 1)` converges to `min(Z₁, 0)`.
* `tendstoInDistribution_joint`: `(√t (1 - mean), √t (β^b - β^γ))` converges to
  `(Z₁, min(Z₁ + Z₂, 0) - min(Z₁, 0))` for independent `Z₁` and `Z₂`.
* `not_condLawTendsto`: no law is the limit of the conditional laws (Theorem 2, and the second
  display of Section 4.2 is false).
* `multinomial_bootstrap_fails`: Theorem 2.
* `oneBuyer_bootstrap_witness`: the results applied to values `2 u` with uniform `u`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Section 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BoundedContinuousFunction ENNReal

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Statistics.Resampling

/-! ### The multiplier of one buyer -/

/-- The [multiplier `min(1, 1/m)` of a buyer with budget `1` and mean value `m`](goal). -/
noncomputable def pacedMultiplier (m : ℝ) : ℝ := (max 1 m)⁻¹

/-- [Minimizers over `(0, 1]` of the dual objective of one buyer](goal) with budget `1` and [mean
value `m`](hyp:hf). -/
theorem isBoxMin_iff_pacedMultiplier {f : (Unit → ℝ) → ℝ} {m c : ℝ}
    (hf : ∀ y, f y = y () * m - Real.log (y ()) + c) (β : Unit → ℝ) :
    IsBoxMin f β ↔ β = fun _ => pacedMultiplier m := by
  have h0 : 0 < max 1 m := lt_max_of_lt_left one_pos
  have hmem : 0 < pacedMultiplier m ∧ pacedMultiplier m ≤ 1 :=
    ⟨inv_pos.mpr h0, inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  have key : ∀ y, 0 < y → y ≤ 1 → y ≠ pacedMultiplier m →
      pacedMultiplier m * m - Real.log (pacedMultiplier m) < y * m - Real.log y := by
    intro y hy hy1 hne
    rcases le_total m 1 with hm | hm
    · have h1 : pacedMultiplier m = 1 := by rw [pacedMultiplier, max_eq_left hm, inv_one]
      rw [h1] at hne ⊢
      have h2 := Real.log_lt_sub_one_of_pos hy hne
      rw [Real.log_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hm)]
    · have h1 : pacedMultiplier m = m⁻¹ := by rw [pacedMultiplier, max_eq_right hm]
      have hm0 : 0 < m := by linarith
      rw [h1] at hne ⊢
      have h2 := Real.log_lt_sub_one_of_pos (mul_pos hy hm0) fun h =>
        hne (eq_inv_of_mul_eq_one_left h)
      rw [Real.log_mul hy.ne' hm0.ne'] at h2
      rw [Real.log_inv, inv_mul_cancel₀ hm0.ne']
      linarith
  constructor
  · rintro ⟨h1, h2⟩
    funext u
    by_contra hne
    have h3 := key (β ()) (h1 ()).1 (h1 ()).2 hne
    have h4 := h2 (fun _ => pacedMultiplier m) fun _ => hmem
    rw [hf, hf] at h4
    linarith
  · rintro rfl
    refine ⟨fun _ => hmem, fun y hy => ?_⟩
    rw [hf, hf]
    by_cases hne : y () = pacedMultiplier m
    · rw [hne]
    · linarith [key (y ()) (hy ()).1 (hy ()).2 hne]

/-- The scaled error of the multiplier as a function of `z = √t (1 - mean)` and `s = 1 / √t`. -/
noncomputable def scaledError (z s : ℝ) : ℝ := min z 0 / max 1 (1 - s * z)

theorem continuous_scaledError : Continuous fun p : ℝ × ℝ => scaledError p.1 p.2 := by
  unfold scaledError
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => min p.1 0).div (by fun_prop)
    fun p => (lt_max_of_lt_left one_pos).ne'

theorem scaledError_zero (z : ℝ) : scaledError z 0 = min z 0 := by simp [scaledError]

theorem mul_pacedMultiplier_sub_one {r : ℝ} (hr : 0 < r) (m : ℝ) :
    r * (pacedMultiplier m - 1) = scaledError (r * (1 - m)) r⁻¹ := by
  have h0 : 0 < max 1 m := lt_max_of_lt_left one_pos
  rw [scaledError, inv_mul_cancel_left₀ hr.ne', sub_sub_cancel, pacedMultiplier, eq_div_iff h0.ne',
    mul_assoc, sub_mul, inv_mul_cancel₀ h0.ne', one_mul]
  rcases le_total m 1 with hm | hm
  · rw [max_eq_left hm, min_eq_right (mul_nonneg hr.le (by linarith))]; ring
  · rw [max_eq_right hm, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hr.le (by linarith))]

/-! ### The limits -/

section Limits

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω}
  {θ : ℕ → Ω → Θ} {w : Θ → ℝ} {V c p : ℝ} {Q : ∀ t : ℕ, Measure (Fin t → ℝ)}

/-- The [average value of the first `t` items with weights `W`](goal). -/
noncomputable def weightedMean (w : Θ → ℝ) (s : ℕ → Θ) {t : ℕ} (W : Fin t → ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ : Fin t, W τ * w (s τ)

/-- The [average value of the first `t` items](goal). -/
noncomputable def itemMean (w : Θ → ℝ) (s : ℕ → Θ) (t : ℕ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ : Fin t, w (s τ)

omit [MeasurableSpace Θ] in
/-- [The equilibrium multiplier of a sample with one buyer](goal), a minimizer of the sampled dual
program (6). -/
theorem isBoxMin_sample (w : Θ → ℝ) (s : ℕ → Θ) (t : ℕ) (β : Unit → ℝ) :
    IsBoxMin (dualObjective (sampleSupply t) (sampleValue (fun _ => w) (firstItems s t))
      fun _ => 1) β ↔ β = fun _ => pacedMultiplier (itemMean w s t) :=
  isBoxMin_iff_pacedMultiplier (c := 0) (fun y => by
    rw [← weightedDual_one, weightedDual]
    simp only [oneBuyer_topBid, sampleValue, firstItems, itemMean, univ_unique, sum_singleton,
      one_mul, ← mul_sum]
    ring_nf) β

omit [MeasurableSpace Θ] in
/-- [The multiplier of a bootstrap sample with one buyer](goal), a minimizer of the weighted
program (12). -/
theorem isBoxMin_weighted (w : Θ → ℝ) (s : ℕ → Θ) {t : ℕ} (W : Fin t → ℝ) (β : Unit → ℝ) :
    IsBoxMin (weightedDual W (sampleValue (fun _ => w) (firstItems s t)) fun _ => 1) β ↔
      β = fun _ => pacedMultiplier (weightedMean w s W) :=
  isBoxMin_iff_pacedMultiplier (c := 0) (fun y => by
    have h : ∀ τ : Fin t, W τ * (y () * w (s τ)) = y () * (W τ * w (s τ)) := fun τ => by ring
    rw [weightedDual]
    simp only [oneBuyer_topBid, sampleValue, firstItems, weightedMean, univ_unique, sum_singleton,
      one_mul, h, ← mul_sum]
    ring_nf) β

theorem measurable_weightedMean (hw : Measurable w) (t : ℕ) : Measurable fun p : (ℕ → Θ) ×
    (Fin t → ℝ) => weightedMean w p.1 p.2 := by
  have : ∀ τ : Fin t, Measurable fun p : (ℕ → Θ) × (Fin t → ℝ) => p.2 τ * w (p.1 τ) := fun τ =>
    ((measurable_pi_apply τ).comp measurable_snd).mul
      (hw.comp ((measurable_pi_apply (τ : ℕ)).comp measurable_fst))
  exact (Finset.measurable_fun_sum _ fun τ _ => this τ).const_mul _

theorem measurable_itemMean (hw : Measurable w) (t : ℕ) : Measurable fun s => itemMean w s t := by
  have : ∀ τ : Fin t, Measurable fun s : ℕ → Θ => w (s τ) := fun τ =>
    hw.comp (measurable_pi_apply (τ : ℕ))
  exact (Finset.measurable_fun_sum _ fun τ _ => this τ).const_mul _

omit [MeasurableSpace Θ] in
/-- [The scaled difference of the two averages is a centered weighted sum](goal). -/
theorem weightedSum_neg (w : Θ → ℝ) (s : ℕ → Θ) {t : ℕ} (W : Fin t → ℝ) :
    weightedSum W (fun τ : Fin t => -w (s τ)) =
      √(t : ℝ) * (itemMean w s t - weightedMean w s W) := by
  have h : √(t : ℝ) * (t : ℝ)⁻¹ = (√(t : ℝ))⁻¹ := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h0 : (0 : ℝ) < t := by positivity
      rw [← div_eq_mul_inv, Real.sqrt_div_self]
  rw [itemMean, weightedMean, ← mul_sub, ← mul_assoc, h, weightedSum, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun τ _ => by ring

variable (hθ : IsIIDSample P μ θ) (hw : Measurable w) (hb : ∀ ξ, |w ξ| ≤ V)
  (hm : ∫ ξ, w ξ ∂μ = 1)

include hθ hw hb

theorem memLp_value (q : ℝ≥0∞) : MemLp w q μ := by
  have := hθ.isProbabilityMeasure'
  exact .of_bound hw.aestronglyMeasurable V (.of_forall fun ξ => by simpa using hb ξ)

include hm in
/-- [`√t (1 - mean)` converges in distribution to a normal law](goal). -/
theorem tendstoInDistribution_itemMean : have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) * (1 - itemMean w (θ · ω) t)) atTop id
      (fun _ => P) (gaussianReal 0 Var[w; μ].toNNReal) := by
  intro _
  have := hθ.isProbabilityMeasure'
  have hneg : Measurable fun ξ => -w ξ := hw.neg
  have hid : ∀ τ, IdentDistrib (fun ω => -w (θ τ ω)) (fun ω => -w (θ 0 ω)) P P := fun τ => by
    have h0 : IdentDistrib (θ τ) (θ 0) P P :=
      ⟨(hθ.measurable τ).aemeasurable, (hθ.measurable 0).aemeasurable, by rw [hθ.law, hθ.law]⟩
    exact h0.comp hneg
  have hE : ∫ ω, -w (θ 0 ω) ∂P = -1 := by
    rw [integral_neg, ← hm, ← hθ.law 0,
      integral_map (hθ.measurable 0).aemeasurable hw.aestronglyMeasurable]
  have hV : Var[fun ω => -w (θ 0 ω); P] = Var[w; μ] := by
    rw [variance_fun_neg, ← hθ.law 0, variance_map hw.aemeasurable (hθ.measurable 0).aemeasurable]
    rfl
  have hL : MemLp (fun ω => -w (θ 0 ω)) 2 P :=
    .of_bound (hneg.comp (hθ.measurable 0)).aestronglyMeasurable V
      (.of_forall fun ω => by simpa using hb (θ 0 ω))
  have key := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := P)
    (X := fun τ ω => -w (θ τ ω)) (Y := id) (P' := gaussianReal 0 Var[w; μ].toNNReal)
    (by rw [hV]; exact ⟨aemeasurable_id, Measure.map_id⟩) hL
    (hθ.indep.comp (fun _ ξ => -w ξ) fun _ => hneg) hid
  rw [hE] at key
  convert key using 3 with t ω
  rw [itemMean, Fin.sum_univ_eq_sum_range fun τ => w (θ τ ω), sum_neg_distrib]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have h0 : (0 : ℝ) < t := by positivity
    have h1 := Real.sq_sqrt h0.le
    have h2 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
    generalize √(t : ℝ) = r at h1 h2
    rw [← h1]
    field_simp
    ring

/-- [Conditionally on the data, `√t (mean - weighted mean)` converges to a normal law](goal), for
[exchangeable weights](hyp:hQ) with [bounded moments of an order above two](hyp:hQp,hp). -/
theorem condLawTendsto_weightedMean (hQ : IsExchangeableWeights Q c)
    (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) :
    CondLawTendsto P Q (fun t ω W => √(t : ℝ) * (itemMean w (θ · ω) t - weightedMean w (θ · ω) W))
      (gaussianReal 0 (c ^ 2 * Var[w; μ]).toNNReal) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have := hQ.prob
  have hθm : Measurable fun ω => (θ · ω) := Measurable.of_eval hθ.measurable
  refine condLawTendsto_of_ae (fun t => ?_) ?_
  · exact (((measurable_itemMean hw t).comp (hθm.comp measurable_fst)).sub
      ((measurable_weightedMean hw t).comp ((hθm.comp measurable_fst).prodMk
        measurable_snd))).const_mul _
  have h1 := memLp_value hθ hw hb 2
  filter_upwards [hθ.ae_tendsto_average (memLp_one_iff_integrable.mp (memLp_value hθ hw hb 1)),
    hθ.ae_tendsto_average h1.integrable_sq] with ω h2 h3 f
  simp only [← weightedSum_neg]
  refine hQ.tendsto_integral hQp hp (x := fun t τ => -w (θ τ ω)) (M := V)
    (fun t τ => by rw [abs_neg]; exact hb _) ?_ f
  rw [variance_eq_sub h1]
  refine (h3.sub (h2.pow 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h0 : (t : ℝ) ≠ 0 := by positivity
  simp only [dataVar, dataMean, sum_neg_distrib, mul_neg, sub_neg_eq_add]
  set m := (t : ℝ)⁻¹ * ∑ τ : Fin t, w (θ τ ω) with hmdef
  have h4 : ∑ τ : Fin t, w (θ τ ω) = t * m := by rw [hmdef, mul_inv_cancel_left₀ h0]
  have h5 : ∑ τ : Fin t, (-w (θ τ ω) + m) ^ 2 =
      ∑ τ : Fin t, w (θ τ ω) ^ 2 - 2 * m * ∑ τ : Fin t, w (θ τ ω) + t * m ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    have : (t : ℝ) * m ^ 2 = ∑ _τ : Fin t, m ^ 2 := by simp
    rw [this, ← sum_add_distrib]
    exact sum_congr rfl fun τ _ => by ring
  rw [h5, h4]
  field_simp
  ring

include hm

/-- **Section 4.2, first limit.** [`√t (β^γ - 1)` converges in distribution to `min(Z₁, 0)` with
`Z₁ ~ N(0, Var v)`](goal), for one buyer with budget `1` and [mean value `1`](hyp:hm). -/
theorem tendstoInDistribution_multiplier {βγ : ℕ → Ω → Unit → ℝ}
    (h1 : ∀ t ω, IsBoxMin (dualObjective (sampleSupply t)
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βγ t ω)) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) • (βγ t ω - 1)) atTop
      (fun z _ => min z 0) (fun _ => P) (gaussianReal 0 Var[w; μ].toNNReal) := by
  intro _
  have k0 := tendstoInDistribution_itemMean hθ hw hb hm
  have k1 := k0.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : ℝ × ℝ => fun _ : Unit => scaledError q.1 q.2)
    (continuous_pi fun _ => continuous_scaledError) (Y := fun (t : ℕ) _ => (√(t : ℝ))⁻¹) (c := 0)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ =>
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    fun _ => aemeasurable_const
  simp only [scaledError_zero, id] at k1
  convert k1 using 3 with t ω
  funext u
  rw [(isBoxMin_sample w (θ · ω) t _).mp (h1 t ω)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [scaledError]
  · exact mul_pacedMultiplier_sub_one (Real.sqrt_pos.mpr (by positivity)) _

/-- **Section 4.2, corrected.** Let [the bootstrap weights be exchangeable](hyp:hQ) with [bounded
moments of an order above two](hyp:hQp,hp); multinomial weights are the case `c = 1`. Under the
joint law of data and weights, [`(√t (1 - mean), √t (β^b - β^γ))` converges in distribution to
`(Z₁, min(Z₁ + Z₂, 0) - min(Z₁, 0))` with independent `Z₁ ~ N(0, Var v)` and
`Z₂ ~ N(0, c² Var v)`](goal). -/
theorem tendstoInDistribution_joint (hQ : IsExchangeableWeights Q c)
    (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) {βγ : ℕ → Ω → Unit → ℝ}
    {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → Unit → ℝ}
    (h1 : ∀ t ω, IsBoxMin (dualObjective (sampleSupply t)
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βγ t ω))
    (h2 : ∀ t ω W, IsBoxMin (weightedDual W
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βb t ω W)) :
    have := hθ.isProbabilityMeasure
    have := hQ.prob
    TendstoInDistribution (fun (t : ℕ) (q : Ω × (Fin t → ℝ)) =>
        (√(t : ℝ) * (1 - itemMean w (θ · q.1) t), √(t : ℝ) • (βb t q.1 q.2 - βγ t q.1))) atTop
      (fun z : ℝ × ℝ => (z.1, fun _ : Unit => min (z.1 + z.2) 0 - min z.1 0))
      (fun t => P.prod (Q t))
      ((gaussianReal 0 Var[w; μ].toNNReal).prod (gaussianReal 0 (c ^ 2 * Var[w; μ]).toNNReal)) := by
  intro _ _
  have hθm : Measurable fun ω => (θ · ω) := Measurable.of_eval hθ.measurable
  have k1 := (tendstoInDistribution_itemMean hθ hw hb hm).prodMk_of_tendstoInMeasure_const
    _ (fun (t : ℕ) _ => (√(t : ℝ))⁻¹) _ (c := 0)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ =>
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
    fun _ => aemeasurable_const
  have k2 := (condLawTendsto_weightedMean hθ hw hb hQ hQp hp).tendstoInDistribution_prodMk
    (fun t => (((measurable_itemMean hw t).comp (hθm.comp measurable_fst)).sub
      ((measurable_weightedMean hw t).comp ((hθm.comp measurable_fst).prodMk
        measurable_snd))).const_mul _) k1
  have hg : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, fun _ : Unit =>
      scaledError (q.1.1 + q.2) q.1.2 - scaledError q.1.1 q.1.2) := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun _ => ?_)
    exact (continuous_scaledError.comp (g := fun p : ℝ × ℝ => scaledError p.1 p.2)
      (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1 + q.2, q.1.2)) (by fun_prop)).sub
      (continuous_scaledError.comp continuous_fst)
  have k3 := k2.continuous_comp hg
  simp only [Function.comp_def, scaledError_zero, id] at k3
  convert k3 using 3 with t q
  refine Prod.ext rfl (funext fun u => ?_)
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [(isBoxMin_sample w (θ · q.1) t _).mp (h1 t q.1),
    (isBoxMin_weighted w (θ · q.1) q.2 _).mp (h2 t q.1 q.2), ← mul_add, sub_add_sub_cancel]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [scaledError]
  · have h0 : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [← mul_pacedMultiplier_sub_one h0, ← mul_pacedMultiplier_sub_one h0]
    ring

/-- **The standard bootstrap has no conditional limit** (Theorem 2, and the second display of
Section 4.2). Let one buyer have budget `1`, [mean value `1`](hyp:hm), and [a value that is not
constant](hyp:hvar), and let [the bootstrap weights be exchangeable](hyp:hQ) with [bounded moments
of an order above two](hyp:hQp,hp) and [positive limiting variance](hyp:hc). Then [the conditional
laws of `√t (β^b - β^γ)` given the data converge in probability to no probability law `ν`](goal).
In particular they don't converge to the limit law of `√t (β^γ - β*)`, or to the law of
`min(Z₁ + Z₂, 0) - min(Z₁, 0)`. -/
theorem not_condLawTendsto (hvar : Var[w; μ] ≠ 0) (hQ : IsExchangeableWeights Q c)
    (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) (hc : c ≠ 0) {βγ : ℕ → Ω → Unit → ℝ}
    {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → Unit → ℝ}
    (h1 : ∀ t ω, IsBoxMin (dualObjective (sampleSupply t)
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βγ t ω))
    (h2 : ∀ t ω W, IsBoxMin (weightedDual W
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βb t ω W))
    (ν : Measure (Unit → ℝ)) [IsProbabilityMeasure ν] :
    ¬ CondLawTendsto P Q (fun t ω W => √(t : ℝ) • (βb t ω W - βγ t ω)) ν := by
  intro h
  have := hθ.isProbabilityMeasure
  have := hQ.prob
  have hθm : Measurable fun ω => (θ · ω) := Measurable.of_eval hθ.measurable
  have hpm : Measurable pacedMultiplier := (measurable_const.max measurable_id).inv
  have hTm : ∀ t : ℕ, Measurable (Function.uncurry fun ω (W : Fin t → ℝ) =>
      √(t : ℝ) • (βb t ω W - βγ t ω)) := fun t => by
    have : (Function.uncurry fun ω (W : Fin t → ℝ) => √(t : ℝ) • (βb t ω W - βγ t ω)) =
        fun q _ => √(t : ℝ) * (pacedMultiplier (weightedMean w (θ · q.1) q.2) -
          pacedMultiplier (itemMean w (θ · q.1) t)) := by
      funext q u
      simp only [Function.uncurry, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [(isBoxMin_sample w (θ · q.1) t _).mp (h1 t q.1),
        (isBoxMin_weighted w (θ · q.1) q.2 _).mp (h2 t q.1 q.2)]
    rw [this]
    exact Measurable.of_eval fun _ => ((hpm.comp ((measurable_weightedMean hw t).comp
      ((hθm.comp measurable_fst).prodMk measurable_snd))).sub
        (hpm.comp ((measurable_itemMean hw t).comp (hθm.comp measurable_fst)))).const_mul _
  -- the pair would converge to a product law
  have k1 := h.tendstoInDistribution_prodMk hTm (tendstoInDistribution_itemMean hθ hw hb hm)
  have k2 := tendstoInDistribution_joint hθ hw hb hm hQ hQp hp h1 h2
  have k3 := tendstoInDistribution_unique _ k1 k2
  have hV0 : 0 < Var[w; μ] := lt_of_le_of_ne (variance_nonneg _ _) hvar.symm
  have hn1 : Var[w; μ].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hV0).ne'
  have hn2 : (c ^ 2 * Var[w; μ]).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  set N₁ := gaussianReal 0 Var[w; μ].toNNReal
  set N₂ := gaussianReal 0 (c ^ 2 * Var[w; μ]).toNNReal
  have : N₁.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 hn1).isOpenPosMeasure
  have : N₂.IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 hn2).isOpenPosMeasure
  have hU : MeasurableSet {y : Unit → ℝ | 0 < y ()} :=
    measurableSet_lt measurable_const (measurable_pi_apply ())
  have hD : Measurable fun z : ℝ × ℝ =>
      (z.1, fun _ : Unit => min (z.1 + z.2) 0 - min z.1 0) := by
    refine measurable_fst.prodMk (Measurable.of_eval fun _ => ?_)
    fun_prop
  have key : ∀ A : Set ℝ, MeasurableSet A → N₁ A * ν {y | 0 < y ()} =
      (N₁.prod N₂) {z | z.1 ∈ A ∧ 0 < min (z.1 + z.2) 0 - min z.1 0} := fun A hA => by
    have := congrArg (fun m => m (A ×ˢ {y : Unit → ℝ | 0 < y ()})) k3
    rw [Measure.map_apply hD (hA.prod hU)] at this
    simp only [id, Prod.mk.eta, Measure.map_id', Measure.prod_prod] at this
    exact this
  have h3 : ν {y | 0 < y ()} = 0 := by
    have h4 := key (Set.Ioi 0) measurableSet_Ioi
    have h5 : {z : ℝ × ℝ | z.1 ∈ Set.Ioi 0 ∧ 0 < min (z.1 + z.2) 0 - min z.1 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro hz
      rw [min_eq_right hz.le, sub_zero]
      exact min_le_right _ _
    rw [h5, measure_empty] at h4
    exact (mul_eq_zero.mp h4).resolve_left (isOpen_Ioi.measure_pos _ ⟨1, one_pos⟩).ne'
  have h6 := key (Set.Iio 0) measurableSet_Iio
  rw [h3, mul_zero] at h6
  have h7 : (N₁.prod N₂) (Set.Iio 0 ×ˢ Set.Ioi 0) ≤ 0 := by
    rw [h6]
    refine measure_mono fun z ⟨hz1, hz2⟩ => ⟨hz1, ?_⟩
    rw [Set.mem_Iio] at hz1
    rw [Set.mem_Ioi] at hz2
    rw [min_eq_left hz1.le, sub_pos]
    exact lt_min (by linarith) hz1
  rw [Measure.prod_prod] at h7
  exact absurd h7 (not_le.mpr (ENNReal.mul_pos (isOpen_Iio.measure_pos _ ⟨-1, by simp⟩).ne'
    (isOpen_Ioi.measure_pos _ ⟨1, one_pos⟩).ne'))

/-- **Theorem 2.** One buyer has budget `1`, [mean value `1`](hyp:hm), and [a value that is not
constant](hyp:hvar), which the paper does not state. For the standard multinomial bootstrap of
program (12), [`√t (β^γ - 1)` converges in distribution to `min(Z₁, 0)`, and the conditional laws of
`√t (β^b - β^γ)` do not converge in probability to that law](goal). -/
theorem multinomial_bootstrap_fails (hvar : Var[w; μ] ≠ 0) {βγ : ℕ → Ω → Unit → ℝ}
    {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → Unit → ℝ}
    (h1 : ∀ t ω, IsBoxMin (dualObjective (sampleSupply t)
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βγ t ω))
    (h2 : ∀ t ω W, IsBoxMin (weightedDual W
      (sampleValue (fun _ => w) (firstItems (θ · ω) t)) fun _ => 1) (βb t ω W)) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) • (βγ t ω - 1)) atTop
        (fun z _ => min z 0) (fun _ => P) (gaussianReal 0 Var[w; μ].toNNReal) ∧
      ¬ CondLawTendsto P multinomialWeights (fun t ω W => √(t : ℝ) • (βb t ω W - βγ t ω))
        ((gaussianReal 0 Var[w; μ].toNNReal).map fun z (_ : Unit) => min z 0) := by
  have : IsProbabilityMeasure
      ((gaussianReal 0 Var[w; μ].toNNReal).map fun z (_ : Unit) => min z 0) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact ⟨tendstoInDistribution_multiplier hθ hw hb hm h1,
    not_condLawTendsto hθ hw hb hm hvar isExchangeableWeights_multinomial.1
      isExchangeableWeights_multinomial.2 (by norm_num) one_ne_zero h1 h2 _⟩

end Limits

/-- [The variance of the value `2 u` for uniform `u` is `1/3`](goal). -/
theorem variance_rampValue : Var[rampValue (); unitSupply] = 1 / 3 := by
  have h1 : ∀ u, topBidGrad 1 (rampValue · u) () = rampValue () u := fun u => by
    simp [topBidGrad]
  rw [← limitWinCov_rampValue, limitWinCov, Matrix.of_apply,
    variance_eq_integral (isBoundedValuation_rampValue.measurable ()).aemeasurable]
  simp only [h1, sq]

/-- **Theorem 2 and Section 4.2 apply** to values `2 u` with uniform `u`, an atomless supply. [The
limit market has the multiplier `1`. The multipliers of samples and of multinomial bootstrap samples
solve programs (6) and (12). The limit of Section 4.2 holds jointly, and the conditional laws
converge to no law, in particular not to that of `min(Z₁, 0)`](goal). -/
theorem oneBuyer_bootstrap_witness :
    let βγ : ℕ → (ℕ → ℝ) → Unit → ℝ := fun t s _ => pacedMultiplier (itemMean (rampValue ()) s t)
    let βb : ∀ t : ℕ, (ℕ → ℝ) → (Fin t → ℝ) → Unit → ℝ := fun _ s W _ =>
      pacedMultiplier (weightedMean (rampValue ()) s W)
    let N := gaussianReal 0 (1 / 3 : ℝ).toNNReal
    have := isExchangeableWeights_multinomial.1.prob
    IsLimitFPPE unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) ∧
      TendstoInDistribution (fun (t : ℕ) s => √(t : ℝ) • (βγ t s - 1)) atTop
        (fun z _ => min z 0) (fun _ => unitItems) N ∧
      TendstoInDistribution (fun (t : ℕ) (q : (ℕ → ℝ) × (Fin t → ℝ)) =>
          (√(t : ℝ) * (1 - itemMean (rampValue ()) q.1 t), √(t : ℝ) • (βb t q.1 q.2 - βγ t q.1)))
        atTop (fun z : ℝ × ℝ => (z.1, fun _ : Unit => min (z.1 + z.2) 0 - min z.1 0))
        (fun t => unitItems.prod (multinomialWeights t)) (N.prod N) ∧
      ¬ CondLawTendsto unitItems multinomialWeights (fun t s W => √(t : ℝ) • (βb t s W - βγ t s))
        (N.map fun z (_ : Unit) => min z 0) ∧
      ∀ ν : Measure (Unit → ℝ), IsProbabilityMeasure ν → ¬ CondLawTendsto unitItems
        multinomialWeights (fun t s W => √(t : ℝ) • (βb t s W - βγ t s)) ν := by
  intro βγ βb N _
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have hv := isBoundedValuation_rampValue
  have hw := hv.measurable ()
  have hb : ∀ ξ, |rampValue () ξ| ≤ 2 := fun ξ => by
    rw [abs_of_nonneg (hv.nonneg () ξ)]; exact hv.le () ξ
  have hm : ∫ u, rampValue () u ∂unitSupply = 1 := stepMarket_normalized.1 1
  have hvar : Var[rampValue (); unitSupply] ≠ 0 := by rw [variance_rampValue]; norm_num
  have h1 : ∀ t s, IsBoxMin (dualObjective (sampleSupply t)
      (sampleValue (fun _ => rampValue ()) (firstItems s t)) fun _ => 1) (βγ t s) := fun t s =>
    (isBoxMin_sample _ s t _).mpr rfl
  have h2 : ∀ (t : ℕ) s (W : Fin t → ℝ), IsBoxMin (weightedDual W
      (sampleValue (fun _ => rampValue ()) (firstItems s t)) fun _ => 1) (βb t s W) := fun t s W =>
    (isBoxMin_weighted _ s W _).mpr rfl
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  have k1 := multinomial_bootstrap_fails hθ hw hb hm hvar h1 h2
  have k2 := tendstoInDistribution_joint hθ hw hb hm hQ hQp (by norm_num) h1 h2
  rw [variance_rampValue] at k1 k2
  rw [one_pow, one_mul] at k2
  exact ⟨oneBuyer_isLimitFPPE (w := rampValue ()) hm.le, k1.1, k2, k1.2, fun ν _ =>
    not_condLawTendsto hθ hw hb hm hvar hQ hQp (by norm_num) one_ne_zero h1 h2 ν⟩

end ExperimentLib.LiaoKroerBootstrap
