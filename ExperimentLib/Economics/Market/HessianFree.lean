module

public import ExperimentLib.Economics.Market.PriceVariance

/-!
# Hessian-free inference in sampled pacing equilibria

When the inverse of the bid gap has a finite mean at the limit multipliers, the mean highest bid has
zero Hessian there, so the Hessian of the dual objective is `Diag(b_i / β_i²)`. The influence
functions then need no Hessian estimate. That of revenue is the centered price of the items that
unpaced buyers win: a paced buyer spends their whole budget, whatever the sample.

## Main definitions

* `unpacedPrice`: the price of an item if an unpaced buyer has the highest bid, and zero otherwise.
* `simpleRevenueVarHat`, `simpleMultiplierVarHat`: the Hessian-free estimators.

## Main results

* `hessianMatrix_eq_diagonal`: the Hessian under the gap condition.
* `integral_influence_mul_of_gap`, `IsLimitFPPE.integral_revenueInfluence_sq_of_gap`: the asymptotic
  variances under the gap condition.
* `IsLimitFPPE.tendstoInMeasure_simpleRevenueVarHat`,
  `IsLimitFPPE.tendstoInMeasure_simpleMultiplierVarHat`: consistency.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.3.1 and Theorem 13.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-! ### Definitions -/

open Classical in
/-- [The highest bid if a buyer outside `J` places it, and zero otherwise](goal). With `J` the paced
buyers this is `p̃`. -/
noncomputable def unpacedPrice (β : ι → ℝ) (J : Set ι) (w : ι → ℝ) : ℝ :=
  if ∃ i ∉ J, β i * w i = topBid β w then topBid β w else 0

/-- The [simplified variance estimator of revenue](goal): the sample variance of `p̃`. -/
noncomputable def simpleRevenueVarHat {t : ℕ} (v : ι → Θ → ℝ) (s : Fin t → Θ) (β : ι → ℝ)
    (J : Set ι) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, (unpacedPrice β J (v · (s τ)) -
    (t : ℝ)⁻¹ * ∑ τ', unpacedPrice β J (v · (s τ'))) ^ 2

/-- The [simplified covariance estimator of the multipliers](goal),
`P̂ Diag(β_i² / b_i) Ω̂ Diag(β_i² / b_i) P̂`. -/
noncomputable def simpleMultiplierVarHat [DecidableEq ι] {t : ℕ} (v : ι → Θ → ℝ) (b : ι → ℝ)
    (s : Fin t → Θ) (β : ι → ℝ) (y : ι → Fin t → ℝ) (J : Set ι) : Matrix ι ι ℝ :=
  coordProj J * diagonal (fun i => β i ^ 2 / b i) * winCov v s y *
    diagonal (fun i => β i ^ 2 / b i) * coordProj J

/-! ### The Hessian under the gap condition -/

section Population

variable [DecidableEq ι]

/-- **The Hessian under the gap condition.** If [the inverse bid gap has a finite mean](hyp:hint),
then [`𝓗 = Diag(b_i / β_i²)`](goal). -/
theorem hessianMatrix_eq_diagonal [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hint : ∫⁻ ξ, (ENNReal.ofReal (bidGap β (v · ξ)))⁻¹ ∂μ ≠ ⊤) :
    hessianMatrix μ v b β = diagonal fun i => b i / β i ^ 2 := by
  have hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β' :=
    (hc.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  ext i k
  rw [hessianMatrix, Matrix.of_apply, dualHessian_apply hβ hc,
    (hasFDerivAt_fderiv_meanTopBid hv hβ hd hint).fderiv, diagonal_apply]
  simp only [_root_.zero_apply, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  by_cases hik : i = k
  · simp [hik]
  · simp [hik, Ne.symm hik]

omit [Nonempty ι] in
open Classical in
/-- [`(P Diag(d) P)⁺ = P Diag(1/d)`](goal) for [positive `d`](hyp:hd). -/
theorem projInv_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i) (J : Set ι) :
    projInv J (diagonal d) = diagonal fun i => if i ∈ J then (d i)⁻¹ else 0 := by
  have h1 : IsUnit (coordProj J * diagonal d * coordProj J + (1 - coordProj J)) := by
    refine isUnit_projected fun z hz _ => ?_
    simp only [mulVec_diagonal, dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    refine sum_pos' (fun k _ => ?_) ⟨i, mem_univ i, ?_⟩
    · nlinarith [mul_nonneg (hd k).le (sq_nonneg (z k))]
    · have : 0 < z i ^ 2 := by have : z i ≠ 0 := hi; positivity
      nlinarith [mul_pos (hd i) this]
  rw [← moorePenrose_coordProj h1, coordProj, diagonal_mul_diagonal, diagonal_mul_diagonal,
    moorePenrose_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

open Classical in
/-- **Theorem 13 of Liao and Kroer, `Σ_β`.** Under [the gap condition](hyp:hint), [the asymptotic
covariance of the multipliers is `P Diag(β_i² / b_i) Ω Diag(β_i² / b_i) P`](goal). -/
theorem integral_influence_mul_of_gap [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hint : ∫⁻ ξ, (ENNReal.ofReal (bidGap β (v · ξ)))⁻¹ ∂μ ≠ ⊤) (J : Set ι) (i k : ι) :
    ∫ ξ, influence μ v b β J ξ i * influence μ v b β J ξ k ∂μ =
      (coordProj J * diagonal (fun i => β i ^ 2 / b i) * limitWinCov μ v β *
        diagonal (fun i => β i ^ 2 / b i) * coordProj J) i k := by
  rw [integral_influence_mul hv, hessianMatrix_eq_diagonal hv hβ hc hint,
    projInv_diagonal fun i => div_pos (hb i) (pow_pos (hβ i) 2)]
  rw [coordProj, diagonal_mul_diagonal, mul_diagonal, mul_diagonal, diagonal_mul, bilin]
  rw [sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => by simp [Ne.symm hj])
    (fun h => absurd (mem_univ i) h), sum_eq_single k (fun l _ hl => by simp [Ne.symm hl])
    (fun h => absurd (mem_univ k) h)]
  simp only [diagonal_apply_eq, inv_div]
  split_ifs <;> ring

omit [DecidableEq ι] in
/-- [At an item without ties, `p̃` is what the unpaced buyers pay](goal). -/
theorem unpacedPrice_eq_sum {w : ι → ℝ}
    (h : w ≠ 0 → 0 < bidGap β w) (J : Set ι) :
    open Classical in unpacedPrice β J w = ∑ i, if i ∈ J then 0 else β i * topBidGrad β w i := by
  classical
  by_cases h0 : w = 0
  · simp [h0, unpacedPrice, topBidGrad]
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have hlt : ∀ k, k ≠ j → β k * w k < β j * w j := fun k hk => by
    have := bid_add_bidGap_le hj hk
    linarith [h h0]
  have h1 : (∃ i ∉ J, β i * w i = topBid β w) ↔ j ∉ J := by
    refine ⟨fun ⟨i, hi, h2⟩ => ?_, fun h2 => ⟨j, h2, hj⟩⟩
    have : i = j := by_contra fun h3 => (hlt i h3).ne (h2.trans hj.symm)
    rwa [← this]
  rw [unpacedPrice, topBidGrad_eq_single hlt, sum_eq_single j (fun k _ hk => by simp [hk])
    (fun h => absurd (mem_univ j) h)]
  simp only [h1, Pi.single_eq_same, hj]
  split_ifs <;> rfl

/-- **`D_REV` under the gap condition.** [`D_REV = p̃ - E p̃`](goal) almost surely. A buyer in `J`
has zero weight: [their first-order condition is `E μ*_i = b_i / β_i`](hyp:hJ), and the
[others have multiplier one](hyp:hJ1). -/
theorem revenueInfluence_ae_eq_of_gap [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hint : ∫⁻ ξ, (ENNReal.ofReal (bidGap β (v · ξ)))⁻¹ ∂μ ≠ ⊤) {J : Set ι}
    (hJ : ∀ i ∈ J, limitAvgWin μ v β i = b i / β i) :
    ∀ᵐ ξ ∂μ, revenueInfluence μ v b β J ξ =
      unpacedPrice β J (v · ξ) - ∫ ξ', unpacedPrice β J (v · ξ') ∂μ := by
  classical
  have hap : ∀ᵐ ξ ∂μ, unpacedPrice β J (v · ξ) =
      ∑ i, if i ∈ J then 0 else β i * topBidGrad β (v · ξ) i :=
    (ae_untied_of_contDiffAt hv hβ hc).mono fun ξ hξ =>
      unpacedPrice_eq_sum hξ J
  have hE : ∫ ξ', unpacedPrice β J (v · ξ') ∂μ =
      ∑ i, if i ∈ J then 0 else β i * limitAvgWin μ v β i := by
    rw [integral_congr_ae hap, integral_finsetSum _ fun i _ => ?_]
    · refine sum_congr rfl fun i _ => ?_
      split_ifs
      · simp
      · exact integral_const_mul _ _
    · split_ifs
      · exact integrable_zero _ _ _
      · exact (integrable_topBidGrad hv β i).const_mul _
  filter_upwards [revenueInfluence_ae_eq (b := b) hv hβ hc J, hap] with ξ h1 h2
  rw [h1, h2, hE, hessianMatrix_eq_diagonal hv hβ hc hint,
    projInv_diagonal fun i => div_pos (hb i) (pow_pos (hβ i) 2), ← sum_sub_distrib, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, vecMul_diagonal]
  have hbi := (hb i).ne'
  have hβi := (hβ i).ne'
  split_ifs with hi
  · rw [hJ i hi]
    field_simp
    ring
  · simp only [mul_zero, sub_zero, limitAvgWin]
    ring

omit [DecidableEq ι] in
theorem measurable_unpacedPrice (hv : IsBoundedValuation v V) (β : ι → ℝ) (J : Set ι) :
    Measurable fun ξ => unpacedPrice β J (v · ξ) := by
  classical
  refine Measurable.ite ?_ (measurable_topBid hv β) measurable_const
  have e : {ξ | ∃ i ∉ J, β i * v i ξ = topBid β (v · ξ)} =
      ⋃ i ∈ {i | i ∉ J}, {ξ | β i * v i ξ = topBid β (v · ξ)} := by
    ext ξ; simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
    measurableSet_eq_fun ((hv.measurable i).const_mul _) (measurable_topBid hv β)

omit [DecidableEq ι] in
theorem abs_unpacedPrice_le (hv : IsBoundedValuation v V) (β : ι → ℝ) (J : Set ι) (ξ : Θ) :
    |unpacedPrice β J (v · ξ)| ≤ V * ‖β‖ := by
  rw [unpacedPrice]
  split_ifs
  · exact abs_topBid_le hv β ξ
  · rw [abs_zero]
    exact (abs_nonneg _).trans (abs_topBid_le hv β ξ)

/-- **Theorem 13 of Liao and Kroer, `σ²_REV`.** Under [the gap condition](hyp:hint), [the asymptotic
variance of revenue is the variance of `p̃`](goal). -/
theorem IsLimitFPPE.integral_revenueInfluence_sq_of_gap [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hint : ∫⁻ ξ, (ENNReal.ofReal (bidGap β (v · ξ)))⁻¹ ∂μ ≠ ⊤) :
    ∫ ξ, revenueInfluence μ v b β (pacedBuyers β) ξ ^ 2 ∂μ =
      Var[fun ξ => unpacedPrice β (pacedBuyers β) (v · ξ); μ] := by
  have hβ := h.beta_pos hb
  rw [variance_eq_integral (measurable_unpacedPrice hv β _).aemeasurable]
  have h1 := revenueInfluence_ae_eq_of_gap hv hb hβ hc hint (J := pacedBuyers β) fun i hi => ?_
  · refine integral_congr_ae ?_
    filter_upwards [h1] with ξ hξ
    rw [hξ]
  rw [limitAvgWin, (h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc,
    ← h.utility_eq_div hb i, (h.leftover i).2 hi, add_zero]

end Population

/-! ### Consistency -/

omit [MeasurableSpace Θ] in
/-- [Away from near ties, `p̃` moves by at most `V ‖β' - β‖`; at a near tie it moves by at most
`2 V`](goal), for multipliers in `[0, 1]`. -/
theorem abs_unpacedPrice_sub_le [MeasurableSpace Θ] (hv : IsBoundedValuation v V)
    {β β' : ι → ℝ} (h0 : ∀ i, 0 ≤ β i) (h1 : ∀ i, β i ≤ 1) (h0' : ∀ i, 0 ≤ β' i)
    (h1' : ∀ i, β' i ≤ 1) (J : Set ι) (ξ : Θ) :
    open Classical in |unpacedPrice β' J (v · ξ) - unpacedPrice β J (v · ξ)| ≤
      V * ‖β' - β‖ + 2 * V * if ξ ∈ nearTies v β (2 * V * ‖β' - β‖) then 1 else 0 := by
  classical
  have hw := fun i => hv.nonneg i ξ
  have hV := fun i => hv.le i ξ
  have hV0 : 0 ≤ V := (hw (Classical.arbitrary ι)).trans (hV _)
  have hbd : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) →
      0 ≤ unpacedPrice y J (v · ξ) ∧ unpacedPrice y J (v · ξ) ≤ V := fun y k0 k1 => by
    have k2 := topBid_nonneg k0 hw
    have k3 : topBid y (v · ξ) ≤ V := topBid_le fun i =>
      (mul_le_mul (k1 i) (hV i) (hw i) zero_le_one).trans_eq (one_mul V)
    rw [unpacedPrice]
    split_ifs
    exacts [⟨k2, k3⟩, ⟨le_rfl, hV0⟩]
  by_cases hn : ξ ∈ nearTies v β (2 * V * ‖β' - β‖)
  · rw [ite_eq_left hn, mul_one]
    have k1 := hbd β h0 h1
    have k2 := hbd β' h0' h1'
    have k3 : 0 ≤ V * ‖β' - β‖ := by positivity
    rw [abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  · rw [ite_eq_right hn, mul_zero, add_zero]
    by_cases hz : (v · ξ) = 0
    · simp only [hz, unpacedPrice, topBid_zero_right, ite_self, sub_self, abs_zero]
      positivity
    have hgap : 2 * V * ‖β' - β‖ < bidGap β (v · ξ) := by
      by_contra h2
      exact hn ⟨hz, not_lt.mp h2⟩
    obtain ⟨j, hj⟩ := exists_topBid_eq β (v · ξ)
    have hpos : 0 < bidGap β (v · ξ) := lt_of_le_of_lt (by positivity) hgap
    have hlt : ∀ k, k ≠ j → β k * v k ξ < β j * v j ξ := fun k hk => by
      have := bid_add_bidGap_le (β := β) (w := fun i => v i ξ) hj hk
      linarith
    have hlt' : ∀ k, k ≠ j → β' k * v k ξ < β' j * v j ξ := fun k hk =>
      bid_lt_of_dist_lt (β := β) (β' := β') (w := (v · ξ)) hw hV hj hgap hk
    have hwin : ∀ {y : ι → ℝ}, (∀ k, k ≠ j → y k * v k ξ < y j * v j ξ) →
        ((∃ i ∉ J, y i * v i ξ = topBid y (v · ξ)) ↔ j ∉ J) := fun {y} hy => by
      have h3 := topBid_eq_of_forall_lt (β := y) (w := (v · ξ)) hy
      refine ⟨fun ⟨i, hi, h2⟩ => ?_, fun h2 => ⟨j, h2, h3.symm⟩⟩
      have : i = j := by_contra fun h4 => (hy i h4).ne (h2.trans h3)
      rwa [← this]
    simp only [unpacedPrice, hwin hlt, hwin hlt']
    split_ifs
    · rw [sub_self, abs_zero]; positivity
    · exact abs_topBid_sub_le hw hV β β'

theorem tendstoInMeasure_sandwich {A B M : ℕ → Ω → ℝ} {a c m : ℝ}
    (hA : TendstoInMeasure P A atTop fun _ => a) (hB : TendstoInMeasure P B atTop fun _ => c)
    (hM : TendstoInMeasure P M atTop fun _ => m) (p q u w : ℝ) :
    TendstoInMeasure P (fun t ω => p * (A t ω ^ 2 / u) * M t ω * (B t ω ^ 2 / w) * q) atTop
      fun _ => p * (a ^ 2 / u) * m * (c ^ 2 / w) * q := by
  have h1 := tendstoInMeasure_prodMk (tendstoInMeasure_prodMk hA hB) hM
  exact tendstoInMeasure_comp h1
    (g := fun y : (ℝ × ℝ) × ℝ => p * (y.1.1 ^ 2 / u) * y.2 * (y.1.2 ^ 2 / w) * q)
    (Continuous.continuousAt (by fun_prop))

omit [Nonempty ι] in
theorem coordProj_diagonal_apply [DecidableEq ι] (J : Set ι) (d : ι → ℝ) (M : Matrix ι ι ℝ)
    (i k : ι) : (coordProj J * diagonal d * M * diagonal d * coordProj J) i k =
      coordProj J i i * d i * M i k * d k * coordProj J k k := by
  rw [coordProj, diagonal_mul_diagonal, mul_diagonal, mul_diagonal, diagonal_mul,
    diagonal_apply_eq, diagonal_apply_eq]

section Consistency

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
  (h' : IsPacingSequence P v b θ β' x') {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
  (hε0 : ∀ᶠ t in atTop, 0 ≤ ε t)

include hθ hv hb h hc hs h' hε hε0

/-- **Theorem 13 of Liao and Kroer, the revenue estimator.** [The sample variance of `p̃^τ`
converges to the variance of `p̃`](goal). This step does not use the gap condition. -/
theorem IsLimitFPPE.tendstoInMeasure_simpleRevenueVarHat :
    TendstoInMeasure P (fun t ω => simpleRevenueVarHat v (firstItems (θ · ω) t) (β' t ω)
      (pacedHat (β' t ω) (ε t))) atTop
      fun _ => Var[fun ξ => unpacedPrice β (pacedBuyers β) (v · ξ); μ] := by
  classical
  have := hθ.isProbabilityMeasure'
  set J := pacedBuyers β with hJ
  obtain ⟨hL, hL2⟩ := memLp_two_of_bound (μ := μ) (measurable_unpacedPrice hv β J)
    (abs_unpacedPrice_le hv β J)
  have hcons := h.tendstoInMeasure_pacing hθ hv hb h'
  -- the bound on the average difference
  have hR : TendstoInMeasure P (fun t ω => V * ‖β' t ω - β‖ +
      2 * V * nearTieShare v V β (β' t ω) fun τ : Fin t => θ τ ω) atTop fun _ => 0 := by
    have k1 := tendstoInMeasure_comp hcons (g := fun y : ι → ℝ => V * ‖y - β‖) (by fun_prop)
    have k2 := tendstoInMeasure_comp (tendstoInMeasure_nearTies hθ hv
      (ae_untied_of_contDiffAt hv (h.beta_pos hb) hc) hcons)
      (g := fun y : ℝ => 2 * V * y) (by fun_prop)
    simpa using tendstoInMeasure_add k1 k2
  have hR2 : TendstoInMeasure P (fun t ω => 2 * V * (V * ‖β' t ω - β‖ +
      2 * V * nearTieShare v V β (β' t ω) fun τ : Fin t => θ τ ω)) atTop fun _ => 0 := by
    simpa using tendstoInMeasure_comp hR (g := fun y : ℝ => 2 * V * y) (by fun_prop)
  have hgood : ∀ {p : ℕ → Ω → Prop}, (∀ t ≠ 0, ∀ᵐ ω ∂P, p t ω) →
      Tendsto (fun t => P {ω | ¬ p t ω}) atTop (𝓝 0) := fun {p} hp => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    exact (ae_iff.mp (hp t ht)).symm
  have havg : ∀ t : ℕ, t ≠ 0 → ∀ᵐ ω ∂P, (t : ℝ)⁻¹ * ∑ τ : Fin t,
      |unpacedPrice (β' t ω) J (v · (θ τ ω)) - unpacedPrice β J (v · (θ τ ω))| ≤
      V * ‖β' t ω - β‖ + 2 * V * nearTieShare v V β (β' t ω) fun τ : Fin t => θ τ ω := by
    intro t ht
    filter_upwards [h' t ht] with ω hω
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    have k1 := fun τ : Fin t => abs_unpacedPrice_sub_le hv h.beta_nonneg h.beta_le_one
      hω.beta_nonneg hω.beta_le_one J (θ τ ω)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => k1 τ)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) t))).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_add, nearTieShare, ← mul_assoc _ V, mul_comm _ V, mul_assoc V,
      inv_mul_cancel_left₀ ht']
    ring
  have key := tendstoInMeasure_average_sub_sq hL
    (tendstoInMeasure_average_of_close hθ hL hR (hgood havg))
    (tendstoInMeasure_average_of_close hθ hL2 (a := fun t ω τ =>
      unpacedPrice (β' t ω) J (v · (θ τ ω)) ^ 2) hR2 (hgood fun t ht => ?_))
  · -- the estimated set of paced buyers is the true one
    refine tendstoInMeasure_congr_of_tendsto_measure key ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tendsto_prob_pacedHat hθ hv hb hc hs h' hε hε0) (fun _ => bot_le)
      fun t => measure_mono fun ω hω h1 => hω ?_
    simp only [simpleRevenueVarHat, h1]
    rfl
  · filter_upwards [havg t ht, h' t ht] with ω h1 hω
    have hV0 : 0 ≤ V := (hv.nonneg (Classical.arbitrary ι) (θ 0 ω)).trans (hv.le _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * V))
    have e : 2 * V * ((t : ℝ)⁻¹ * ∑ τ : Fin t,
        |unpacedPrice (β' t ω) J (v · (θ τ ω)) - unpacedPrice β J (v · (θ τ ω))|) =
        (t : ℝ)⁻¹ * ∑ τ : Fin t, 2 * V *
          |unpacedPrice (β' t ω) J (v · (θ τ ω)) - unpacedPrice β J (v · (θ τ ω))| := by
      rw [← mul_sum]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg t))
    have hbd : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) →
        |unpacedPrice y J (v · (θ τ ω))| ≤ V := fun y k0 k1 =>
      (abs_unpacedPrice_le hv y J _).trans (mul_le_of_le_one_right hV0
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
          rw [Real.norm_of_nonneg (k0 i)]; exact k1 i))
    rw [sq_sub_sq, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    linarith [hbd _ hω.beta_nonneg hω.beta_le_one, hbd _ h.beta_nonneg h.beta_le_one]

/-- **Theorem 13 of Liao and Kroer, the multiplier estimator.** [The simplified covariance estimator
converges to `P Diag(β_i² / b_i) Ω Diag(β_i² / b_i) P`](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_simpleMultiplierVarHat [DecidableEq ι] (i k : ι) :
    TendstoInMeasure P (fun t ω => simpleMultiplierVarHat v b (firstItems (θ · ω) t) (β' t ω)
      (x' t ω) (pacedHat (β' t ω) (ε t)) i k) atTop fun _ =>
        (coordProj (pacedBuyers β) * diagonal (fun i => β i ^ 2 / b i) * limitWinCov μ v β *
          diagonal (fun i => β i ^ 2 / b i) * coordProj (pacedBuyers β)) i k := by
  have hpaced := h.tendsto_prob_pacedHat hθ hv hb hc hs h' hε hε0
  generalize pacedBuyers β = J at hpaced ⊢
  have hcons := tendstoInMeasure_pi_iff.mp (h.tendstoInMeasure_pacing hθ hv hb h')
  have h1 := tendstoInMeasure_sandwich (hcons i) (hcons k)
    (h.tendstoInMeasure_winCov hθ hv hb hc h' i k) (coordProj J i i) (coordProj J k k) (b i) (b k)
  rw [coordProj_diagonal_apply]
  refine tendstoInMeasure_congr_of_tendsto_measure h1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpaced (fun _ => bot_le)
    fun t => measure_mono fun ω hω h3 => hω ?_
  rw [simpleMultiplierVarHat, h3, coordProj_diagonal_apply]

end Consistency

end ExperimentLib.Economics
