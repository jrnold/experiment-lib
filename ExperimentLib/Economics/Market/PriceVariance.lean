module

public import ExperimentLib.Economics.Market.PluginVariance
public import ExperimentLib.Statistics.Asymptotics.Coverage

/-!
# Limit laws and price variances in sampled markets

Central limit theorems for estimators whose influence function is evaluated at independent items,
and the consistency of variance estimators built from prices alone.

## Main definitions

* `priceVarHat`: the sample variance of prices, `σ̂²_NSW`.

## Main results

* `IsIIDSample.tendstoInDistribution`, `IsIIDSample.tendstoInDistribution_multivariate`.
* `tendstoInMeasure_average_of_close`: averages of terms that are close on average to a
  function of the items.
* `tendstoInMeasure_priceVarHat`: consistency of `σ̂²_NSW`, without smoothness.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 7.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-! ### Limit laws -/

omit [Fintype ι] in
theorem IsIIDSample.identDistrib {T : Type*} [MeasurableSpace T] (hθ : IsIIDSample P μ θ)
    {F : Θ → T} (hF : Measurable F) (τ : ℕ) :
    IdentDistrib (fun ω => F (θ τ ω)) (fun ω => F (θ 0 ω)) P P :=
  IdentDistrib.comp ⟨(hθ.measurable τ).aemeasurable, (hθ.measurable 0).aemeasurable, by
    rw [hθ.law τ, hθ.law 0]⟩ hF

omit [Fintype ι] in
theorem IsIIDSample.memLp_comp (hθ : IsIIDSample P μ θ) {F : Θ → ℝ} (h : MemLp F 2 μ) :
    MemLp (fun ω => F (θ 0 ω)) 2 P :=
  MemLp.comp_of_map (g := F) (by rwa [hθ.law 0]) (hθ.measurable 0).aemeasurable

/-- **Central limit theorem for a real influence function `F`** with [mean zero and a finite second
moment](hyp:h2,h0): [`√t (A t - a) ⇒ N(0, E F²)`](goal). -/
theorem IsIIDSample.tendstoInDistribution (hθ : IsIIDSample P μ θ) {A : ℕ → Ω → ℝ} {a : ℝ}
    {F : Θ → ℝ} (h : IsAsymptoticallyLinear P A a fun τ ω => F (θ τ ω))
    (hA : ∀ t ≠ 0, AEMeasurable (A t) P) (hF : Measurable F) (h2 : MemLp F 2 μ)
    (h0 : ∫ ξ, F ξ ∂μ = 0) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √t * (A t ω - a)) atTop id (fun _ => P)
      (gaussianReal 0 (∫ ξ, F ξ ^ 2 ∂μ).toNNReal) := by
  have := hθ.isProbabilityMeasure
  have h3 : MemLp (fun ω => F (θ 0 ω)) 2 P := by
    rw [← hθ.law 0] at h2
    exact h2.comp_of_map (hθ.measurable 0).aemeasurable
  have h4 : ∫ ω, F (θ 0 ω) ∂P = 0 := (hθ.integral_comp hF 0).trans h0
  have h5 : Var[fun ω => F (θ 0 ω); P] = ∫ ξ, F ξ ^ 2 ∂μ := by
    rw [variance_of_integral_eq_zero h3.aemeasurable h4]
    exact hθ.integral_comp (hF.pow_const 2) 0
  have h6 := h.tendstoInDistribution hA h3 (hθ.indep.comp (fun _ => F) fun _ => hF)
    (hθ.identDistrib hF) h4
  rwa [h5] at h6

/-- **Central limit theorem for a vector influence function `F`** with [mean zero and finite
second moments](hyp:h2,h0): [`√t (A t - a) ⇒ N(0, E F F')`](goal). -/
theorem IsIIDSample.tendstoInDistribution_multivariate [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    {A : ℕ → Ω → ι → ℝ} {a : ι → ℝ} {F : Θ → ι → ℝ}
    (h : IsAsymptoticallyLinear P A a fun τ ω => F (θ τ ω)) (hA : ∀ t ≠ 0, AEMeasurable (A t) P)
    (hF : Measurable F) (h2 : ∀ i, MemLp (F · i) 2 μ) (h0 : ∀ i, ∫ ξ, F ξ i ∂μ = 0)
    {S : Matrix ι ι ℝ} (hS : ∀ i k, ∫ ξ, F ξ i * F ξ k ∂μ = S i k) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (A t ω - a))) atTop id
      (fun _ => P) (multivariateGaussian 0 S) := by
  have := hθ.isProbabilityMeasure
  have hFi : ∀ i, Measurable (F · i) := fun i => (measurable_pi_apply i).comp hF
  refine h.tendstoInDistribution_multivariate hA (fun i => ?_)
    (hθ.indep.comp (fun _ => F) fun _ => hF) (hθ.identDistrib hF)
    (fun i => (hθ.integral_comp (hFi i) 0).trans (h0 i)) fun i k =>
      (hθ.integral_comp ((hFi i).mul (hFi k)) 0).trans (hS i k)
  have h3 := h2 i
  rw [← hθ.law 0] at h3
  exact h3.comp_of_map (hθ.measurable 0).aemeasurable

/-! ### Averages of nearby terms -/

/-- Let [the average of `|a_τ - h(θ^τ)|` over the sample be at most `R_t`](hyp:ha) with [`R_t → 0`
in probability](hyp:hR). Then [the averages of `a_τ` converge to `E h`](goal). -/
theorem tendstoInMeasure_average_of_close (hθ : IsIIDSample P μ θ) {h : Θ → ℝ}
    (hh : MemLp h 2 μ) {a : (t : ℕ) → Ω → Fin t → ℝ} {R : ℕ → Ω → ℝ}
    (hR : TendstoInMeasure P R atTop fun _ => 0)
    (ha : Tendsto (fun t : ℕ => P {ω | ¬ (t : ℝ)⁻¹ * ∑ τ : Fin t, |a t ω τ - h (θ τ ω)| ≤ R t ω})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, a t ω τ) atTop fun _ => ∫ ξ, h ξ ∂μ := by
  have h1 := tendstoInMeasure_of_boundedInProbability (hθ.boundedInProbability_average hh)
  have h2 : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, a t ω τ -
      (t : ℝ)⁻¹ * ∑ τ : Fin t, h (θ τ ω)) atTop fun _ => 0 := by
    refine tendstoInMeasure_zero_of_norm_le hR ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun _ => bot_le) fun t => measure_mono fun ω hω h3 => hω (le_trans ?_ h3)
    rw [← mul_sub, ← sum_sub_distrib, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  have h3 := tendstoInMeasure_add h2 h1
  rw [zero_add] at h3
  refine h3.congr_left fun t => .of_forall fun ω => ?_
  simp only [sub_add_cancel]

omit [Fintype ι] [MeasurableSpace Θ] in
/-- [A bound on every term](hyp:h) with `R ≥ 0` [bounds the average](goal). -/
theorem average_le_of_forall_le {t : ℕ} {a : Fin t → ℝ} {R : ℝ} (hR : 0 ≤ R) (h : ∀ τ, a τ ≤ R) :
    (t : ℝ)⁻¹ * ∑ τ, a τ ≤ R := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hR
  · have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    rw [inv_mul_le_iff₀ ht']
    exact (sum_le_sum fun τ _ => h τ).trans_eq (by simp)

/-! ### The variance of prices -/

section Prices

variable [Nonempty ι]

omit [MeasurableSpace Θ] in
/-- The [sample variance of prices](goal), `(1/t) ∑ (p^τ - p̄)²`. -/
noncomputable def priceVarHat {t : ℕ} (v : ι → Θ → ℝ) (s : Fin t → Θ) (β : ι → ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, (topBid β (v · (s τ)) - (t : ℝ)⁻¹ * ∑ τ', topBid β (v · (s τ'))) ^ 2

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] in
/-- [The variance of `t ≥ 1` numbers is the mean square minus the squared mean](goal). -/
theorem average_sub_sq {t : ℕ} (ht : 0 < t) (a : Fin t → ℝ) :
    (t : ℝ)⁻¹ * ∑ τ, (a τ - (t : ℝ)⁻¹ * ∑ τ', a τ') ^ 2 =
      (t : ℝ)⁻¹ * ∑ τ, a τ ^ 2 - ((t : ℝ)⁻¹ * ∑ τ, a τ) ^ 2 := by
  have ht' : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  set m := (t : ℝ)⁻¹ * ∑ τ, a τ with hm
  have e1 : ∑ τ, a τ = t * m := by rw [hm, mul_inv_cancel_left₀ ht']
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, ← mul_sum, e1]
  field_simp
  ring

omit [Fintype ι] [Nonempty ι] in
/-- [If the averages of `a_τ` and of `a_τ²` converge to those of `h` and `h²`](hyp:h1,h2), then [the
sample variance of the `a_τ` converges to the variance of `h`](goal). -/
theorem tendstoInMeasure_average_sub_sq [IsProbabilityMeasure μ] {h : Θ → ℝ} (hL : MemLp h 2 μ)
    {a : (t : ℕ) → Ω → Fin t → ℝ}
    (h1 : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, a t ω τ) atTop
      fun _ => ∫ ξ, h ξ ∂μ)
    (h2 : TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, a t ω τ ^ 2) atTop
      fun _ => ∫ ξ, h ξ ^ 2 ∂μ) :
    TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ,
      (a t ω τ - (t : ℝ)⁻¹ * ∑ τ', a t ω τ') ^ 2) atTop fun _ => Var[h; μ] := by
  have h3 := tendstoInMeasure_sub h2 (tendstoInMeasure_comp h1 (g := fun y => y ^ 2)
    (by fun_prop))
  have e : Var[h; μ] = ∫ ξ, h ξ ^ 2 ∂μ - (∫ ξ, h ξ ∂μ) ^ 2 := variance_eq_sub hL
  rw [e]
  refine h3.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact .of_forall fun ω => (average_sub_sq ht _).symm

omit [Fintype ι] [Nonempty ι] in
theorem memLp_two_of_bound [IsFiniteMeasure μ] {h : Θ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ ξ, |h ξ| ≤ C) : MemLp h 2 μ ∧ MemLp (fun ξ => h ξ ^ 2) 2 μ :=
  ⟨.of_bound hm.aestronglyMeasurable C (.of_forall hC),
    .of_bound (hm.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall fun ξ => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC ξ) 2)⟩

/-- **Theorem 7 of Liao and Kroer, the variance estimator.** For [multipliers that converge to
`β` in probability](hyp:hβ'), [the sample variance of prices converges to the variance of the limit
price](goal). No smoothness is needed. -/
theorem tendstoInMeasure_priceVarHat (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ' : TendstoInMeasure P β' atTop fun _ => β) :
    TendstoInMeasure P (fun t ω => priceVarHat v (firstItems (θ · ω) t) (β' t ω)) atTop
      fun _ => Var[fun ξ => topBid β (v · ξ); μ] := by
  have := hθ.isProbabilityMeasure'
  obtain ⟨hL, hL2⟩ := memLp_two_of_bound (μ := μ) (measurable_topBid hv β) (abs_topBid_le hv β)
  have hd : ∀ t ω (τ : Fin t), |topBid (β' t ω) (v · (θ τ ω)) - topBid β (v · (θ τ ω))| ≤
      V * ‖β' t ω - β‖ := fun t ω τ =>
    abs_topBid_sub_le (hv.nonneg · _) (hv.le · _) β (β' t ω)
  have hV0 : Ω → 0 ≤ V := fun ω =>
    (hv.nonneg (Classical.arbitrary ι) (θ 0 ω)).trans (hv.le _ _)
  have hzero : ∀ {p : ℕ → Ω → Prop}, (∀ t ω, p t ω) →
      Tendsto (fun t => P {ω | ¬ p t ω}) atTop (𝓝 0) := fun {p} hp => by simp [hp]
  have h1 : TendstoInMeasure P (fun t ω => V * ‖β' t ω - β‖) atTop fun _ => 0 := by
    simpa using tendstoInMeasure_comp hβ' (g := fun y : ι → ℝ => V * ‖y - β‖) (by fun_prop)
  have h2 : TendstoInMeasure P (fun t ω => V * ‖β' t ω - β‖ *
      (V * ‖β' t ω - β‖ + 2 * (V * ‖β‖))) atTop fun _ => 0 := by
    simpa using tendstoInMeasure_comp h1 (g := fun r : ℝ => r * (r + 2 * (V * ‖β‖)))
      (by fun_prop)
  refine tendstoInMeasure_average_sub_sq hL
    (tendstoInMeasure_average_of_close hθ hL h1 (hzero fun t ω => ?_))
    (tendstoInMeasure_average_of_close hθ hL2 h2 (hzero fun t ω => ?_))
  · exact average_le_of_forall_le (mul_nonneg (hV0 ω) (norm_nonneg _)) (hd t ω)
  · have h3 : 0 ≤ V * ‖β' t ω - β‖ := mul_nonneg (hV0 ω) (norm_nonneg _)
    have h4 : 0 ≤ V * ‖β‖ := mul_nonneg (hV0 ω) (norm_nonneg _)
    refine average_le_of_forall_le (mul_nonneg h3 (by positivity)) fun τ => ?_
    have k3 : |topBid (β' t ω) (v · (θ τ ω)) + topBid β (v · (θ τ ω))| ≤
        V * ‖β' t ω - β‖ + 2 * (V * ‖β‖) := by
      have e : topBid (β' t ω) (v · (θ τ ω)) + topBid β (v · (θ τ ω)) =
          (topBid (β' t ω) (v · (θ τ ω)) - topBid β (v · (θ τ ω))) +
            2 * topBid β (v · (θ τ ω)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add (hd t ω τ) ?_)
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_topBid_le hv β _) zero_le_two
    rw [sq_sub_sq, abs_mul, mul_comm]
    exact mul_le_mul (hd t ω τ) k3 (abs_nonneg _) h3

end Prices

end ExperimentLib.Economics
