module

public import ExperimentLib.Economics.Market.LimitMarket
public import ExperimentLib.Economics.Market.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Derivatives of the dual objective of a pacing or Fisher market

The dual objective `H(β) = ∫ max_i β i v i dμ - ∑ i, b i log β i` of a market on a measure space of
items is differentiable at `β` exactly when almost no item has a tie for its highest bid. If the
inverse of the bid gap is integrable, and `H` is differentiable near `β`, then `H` is twice
differentiable at `β` and its Hessian is `Diag(b i / β i ^ 2)`.

## Main definitions

* `dotCLM`: a vector as the linear form `d ↦ ∑ i, g i * d i`.

## Main results

* `tfae_differentiableAt_meanTopBid`: differentiability, a positive bid gap, and no ties for the
  highest bid agree, on items that somebody wants.
* `hasFDerivAt_meanTopBid`: the gradient is the mean of the gradients of the highest bid.
* `IsMeanSubgradient.hasFDerivAt`: at a point of differentiability a subgradient is the gradient.
* `IsLimitFPPE.hasFDerivAt_dualObjective`: `∇H = -δ` at an FPPE.
* `hessian_dualObjective_apply_self`: `∇²H(β) β = (b i / β i)ᵢ`, by Euler's identity.
* `hasFDerivAt_fderiv_meanTopBid`, `hasFDerivAt_fderiv_dualObjective`: the Hessians under an
  integrable inverse gap.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma 1, Theorem 15, and Theorem EC.1.
-/

open Finset MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ : Type*} [Fintype ι]

/-- [The vector `g` as the linear form `d ↦ ∑ i, g i * d i`](goal), linear in `g`. -/
noncomputable def dotCLM : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)

@[simp] theorem dotCLM_apply (g d : ι → ℝ) : dotCLM g d = ∑ i, g i * d i := by
  simp [dotCLM]

/-! ### The logarithmic term -/

/-- For [positive multipliers](hyp:hβ), [the gradient of `∑ i, b i log β i` is
`(b i / β i)ᵢ`](goal). -/
theorem hasFDerivAt_sum_mul_log (b : ι → ℝ) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    HasFDerivAt (fun β' : ι → ℝ => ∑ i, b i * Real.log (β' i))
      (dotCLM fun i => b i / β i) β := by
  have h : ∀ i ∈ (univ : Finset ι), HasFDerivAt (fun β' : ι → ℝ => b i * Real.log (β' i))
      (b i • (β i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) β :=
    fun i _ => ((hasFDerivAt_apply i β).log (hβ i).ne').const_mul (b i)
  convert HasFDerivAt.fun_sum h using 1
  ext d
  simp [div_eq_mul_inv, mul_assoc]

/-- For [positive multipliers](hyp:hβ), [the derivative of `β ↦ (b i / β i)ᵢ` is
`-Diag(b i / β i ^ 2)`](goal). -/
theorem hasFDerivAt_div (b : ι → ℝ) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    HasFDerivAt (fun β' : ι → ℝ => fun i => b i / β' i)
      (ContinuousLinearMap.pi fun i => (-(b i / β i ^ 2)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) β := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  have h := ((hasDerivAt_inv (hβ i).ne').const_mul (b i)).comp_hasFDerivAt β
    (hasFDerivAt_apply (𝕜 := ℝ) i β)
  have e : -(b i / β i ^ 2) = b i * -(β i ^ 2)⁻¹ := by rw [mul_neg, div_eq_mul_inv]
  rw [e]
  exact h

theorem eventually_forall_pos {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    ∀ᶠ β' in 𝓝 β, ∀ i, 0 < β' i :=
  eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hβ i))

variable [Nonempty ι]

/-! ### One item -/

/-- With [a positive gap](hyp:h), or on an item that nobody wants, [the highest bid is
differentiable in the multipliers, with gradient `topBidGrad`](goal). -/
theorem hasFDerivAt_topBid {β w : ι → ℝ} (h : 0 < bidGap β w ∨ w = 0) :
    HasFDerivAt (fun β' => topBid β' w) (dotCLM (topBidGrad β w)) β := by
  classical
  rcases h with h | h
  · obtain ⟨j, hj⟩ := exists_topBid_eq β w
    have h0 : ∀ k, k ≠ j → β k * w k < β j * w j := fun k hk => by
      linarith [bid_add_bidGap_le hj hk]
    have hd := hasFDerivAt_auctionPrice (v := fun i (_ : Unit) => w i) (β := β) (j := ()) (w := j)
      hj fun k hk => (h0 k hk).trans_eq hj
    have e : dotCLM (topBidGrad β w) =
        w j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j := by
      ext d
      rw [topBidGrad_eq_single h0, dotCLM_apply, sum_eq_single j
        (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (by simp)]
      simp
    rw [e]
    exact hd
  · subst h
    have e : dotCLM (topBidGrad β (0 : ι → ℝ)) = 0 := by
      ext d
      simp [topBidGrad]
    rw [e]
    simpa using hasFDerivAt_const (0 : ℝ) β

/-- **The gradient moves by at most `4 V² / bidGap` times the distance**, coordinate by coordinate.
At a tie `topBidGrad` is `0`; the bound still holds there. -/
theorem abs_topBidGrad_sub_le {β β' w : ι → ℝ} {V : ℝ} (hw : ∀ i, 0 ≤ w i) (hV : ∀ i, w i ≤ V)
    (h0 : 0 < bidGap β w) (i : ι) :
    |topBidGrad β' w i - topBidGrad β w i| ≤ 4 * V ^ 2 / bidGap β w * ‖β' - β‖ := by
  classical
  have hV0 : 0 ≤ V := (hw i).trans (hV i)
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  by_cases h : 2 * V * ‖β' - β‖ < bidGap β w
  · rw [topBidGrad_eq_single (β := β') (j := j) fun k hk => bid_lt_of_dist_lt hw hV hj h hk,
      topBidGrad_eq_single (j := j) fun k hk => by linarith [bid_add_bidGap_le hj hk],
      sub_self, abs_zero]
    positivity
  · have h1 : ∀ γ : ι → ℝ, topBidGrad γ w i ≤ V := fun γ =>
      (single_le_sum (fun k _ => topBidGrad_nonneg hw k) (mem_univ i)).trans
        (sum_topBidGrad_le hV0 hV)
    have h2 : |topBidGrad β' w i - topBidGrad β w i| ≤ 2 * V := by
      rw [abs_le]
      constructor <;> linarith [h1 β, h1 β', topBidGrad_nonneg (β := β) hw i,
        topBidGrad_nonneg (β := β') hw i]
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]
    nlinarith [not_lt.mp h]

/-- With [a positive gap](hyp:h0), [the gradient is constant near `β`](goal). -/
theorem topBidGrad_eventually_eq {β w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h0 : 0 < bidGap β w) :
    ∀ᶠ β' in 𝓝 β, topBidGrad β' w = topBidGrad β w := by
  classical
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have hc : Tendsto (fun β' : ι → ℝ => 2 * (∑ i, w i) * ‖β' - β‖) (𝓝 β) (𝓝 0) := by
    have : Continuous fun β' : ι → ℝ => 2 * (∑ i, w i) * ‖β' - β‖ := by fun_prop
    simpa using this.tendsto β
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with β' h
  have hV : ∀ i, w i ≤ ∑ i, w i := fun i => single_le_sum (fun k _ => hw k) (mem_univ i)
  rw [topBidGrad_eq_single (β := β') (j := j) fun k hk => bid_lt_of_dist_lt hw hV hj h hk,
    topBidGrad_eq_single (j := j) fun k hk => by linarith [bid_add_bidGap_le hj hk]]

/-! ### Differentiability of the mean highest bid -/

variable [MeasurableSpace Θ] {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ} {b β m : ι → ℝ}
  {x : ι → Θ → ℝ}

omit [Nonempty ι] in
theorem measurable_topBidGrad (hv : IsBoundedValuation v V) (β : ι → ℝ) (i : ι) :
    Measurable fun θ => topBidGrad β (v · θ) i := by
  classical
  refine Measurable.ite ?_ (hv.measurable i) measurable_const
  have : {θ | ∀ k, k ≠ i → β k * v k θ < β i * v i θ} =
      ⋂ k, ⋂ (_ : k ≠ i), {θ | β k * v k θ < β i * v i θ} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((hv.measurable k).const_mul _) ((hv.measurable i).const_mul _)

theorem measurable_bidGap (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    Measurable fun θ => bidGap β (v · θ) :=
  (measurable_topBid hv β).sub (Measurable.iSup fun _ =>
    ((hv.measurable _).const_mul _).min ((hv.measurable _).const_mul _))

omit [Nonempty ι] in
theorem abs_topBidGrad_le (hv : IsBoundedValuation v V) (β : ι → ℝ) (i : ι) (θ : Θ) :
    ‖topBidGrad β (v · θ) i‖ ≤ V := by
  have h0 : ∀ k, 0 ≤ topBidGrad β (v · θ) k := topBidGrad_nonneg fun k => hv.nonneg k θ
  rw [Real.norm_of_nonneg (h0 i)]
  exact (single_le_sum (fun k _ => h0 k) (mem_univ i)).trans
    (sum_topBidGrad_le ((hv.nonneg i θ).trans (hv.le i θ)) fun k => hv.le k θ)

omit [Nonempty ι] in
theorem integrable_topBidGrad [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (β : ι → ℝ)
    (i : ι) : Integrable (fun θ => topBidGrad β (v · θ) i) μ :=
  Integrable.of_bound (measurable_topBidGrad hv β i).aestronglyMeasurable V
    (ae_of_all _ (abs_topBidGrad_le hv β i))

/-- **The gradient of the mean highest bid (Theorem 15).** If [almost every item has a positive gap
or is worth nothing to everybody](hyp:h), [the mean highest bid is differentiable at `β`, with
gradient the mean of the gradients `topBidGrad`](goal). -/
theorem hasFDerivAt_meanTopBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : ∀ᵐ θ ∂μ, 0 < bidGap β (v · θ) ∨ (v · θ) = 0) :
    HasFDerivAt (meanTopBid μ v) (dotCLM fun i => ∫ θ, topBidGrad β (v · θ) i ∂μ) β := by
  have hg : Integrable (fun θ => (topBidGrad β (v · θ) : ι → ℝ)) μ :=
    Integrable.of_eval fun i => integrable_topBidGrad hv β i
  have := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ) (x₀ := β) (s := Set.univ)
    (F := fun β' θ => topBid β' (v · θ)) (F' := fun θ => dotCLM (topBidGrad β (v · θ)))
    (bound := fun _ => V) univ_mem (fun β' _ => (measurable_topBid hv β').aestronglyMeasurable)
    (integrable_topBid hv β) (dotCLM.integrable_comp hg).aestronglyMeasurable
    (ae_of_all _ fun θ β' _ => by
      exact abs_topBid_sub_le (fun i => hv.nonneg i θ) (fun i => hv.le i θ) β β')
    (integrable_const V) (h.mono fun θ hθ => hasFDerivAt_topBid hθ)).2
  rw [ContinuousLinearMap.integral_comp_comm _ hg] at this
  have e : (fun i => ∫ θ, topBidGrad β (v · θ) i ∂μ) = ∫ θ, (topBidGrad β (v · θ) : ι → ℝ) ∂μ := by
    funext i
    exact (eval_integral (fun i => integrable_topBidGrad hv β i) i).symm
  rw [e]
  exact this

private theorem two_mul_topBid_le (β d w : ι → ℝ) :
    2 * topBid β w ≤ topBid (β + d) w + topBid (β - d) w := by
  obtain ⟨j, hj⟩ := exists_topBid_eq β w
  have h1 := le_topBid (β + d) w j
  have h2 := le_topBid (β - d) w j
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  linarith

/-- **Differentiability rules out ties for the highest bid (Theorem 15).** For [bounded
valuations](hyp:hv), if [the mean highest bid is differentiable at `β`](hyp:hd), then [almost no
item with a positive price has two highest bidders `i ≠ k`](goal). -/
theorem ae_not_tie_of_differentiableAt [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hd : DifferentiableAt ℝ (meanTopBid μ v) β) {i k : ι} (hik : i ≠ k) :
    ∀ᵐ θ ∂μ, 0 < topBid β (v · θ) →
      ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ)) := by
  classical
  set T : Set Θ := {θ | 0 < topBid β (v · θ) ∧ β i * v i θ = topBid β (v · θ) ∧
    β k * v k θ = topBid β (v · θ)} with hT
  have hTm : MeasurableSet T := by
    exact (measurableSet_lt measurable_const (measurable_topBid hv β)).inter
      ((measurableSet_eq_fun ((hv.measurable i).const_mul _) (measurable_topBid hv β)).inter
        (measurableSet_eq_fun ((hv.measurable k).const_mul _) (measurable_topBid hv β)))
  have hvi : Integrable (T.indicator (v i)) μ :=
    (Integrable.of_bound (hv.measurable i).aestronglyMeasurable V (ae_of_all _ fun θ => by
      rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ)).indicator hTm
  -- the second difference in coordinate `i` is at least `t ∫_T v i`
  have key : ∀ t : ℝ, 0 < t → t * ∫ θ, T.indicator (v i) θ ∂μ ≤
      meanTopBid μ v (β + t • Pi.single i 1) + meanTopBid μ v (β - t • Pi.single i 1) -
        2 * meanTopBid μ v β := by
    intro t ht
    simp only [meanTopBid]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (integrable_topBid hv _)
      (integrable_topBid hv _), ← integral_sub (by
        exact (integrable_topBid hv _).add (integrable_topBid hv _))
      ((integrable_topBid hv _).const_mul 2)]
    refine integral_mono (hvi.const_mul t) (((integrable_topBid hv _).add
      (integrable_topBid hv _)).sub ((integrable_topBid hv _).const_mul 2)) fun θ => ?_
    by_cases hθ : θ ∈ T
    · rw [Set.indicator_of_mem hθ]
      obtain ⟨-, hi, hk⟩ := hθ
      have h1 := le_topBid (β + t • Pi.single i 1) (v · θ) i
      have h2 := le_topBid (β - t • Pi.single i 1) (v · θ) k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, Pi.single_eq_of_ne hik.symm, mul_zero, sub_zero] at h1 h2
      linarith
    · rw [Set.indicator_of_notMem hθ, mul_zero]
      linarith [two_mul_topBid_le β (t • Pi.single i 1) (v · θ)]
  -- but the second difference is `o(t)`
  have hle : ∫ θ, T.indicator (v i) θ ∂μ ≤ 0 := by
    obtain ⟨L, hL⟩ := hd
    have hline : ∀ e : ι → ℝ, HasDerivAt (fun t : ℝ => meanTopBid μ v (β + t • e)) (L e) 0 := by
      intro e
      have h1 : HasDerivAt (fun t : ℝ => β + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add β
      have h2 : HasFDerivAt (meanTopBid μ v) L (β + (0 : ℝ) • e) := by simpa using hL
      exact h2.comp_hasDerivAt 0 h1
    have h1 := (hline (Pi.single i 1)).add (hline (-Pi.single i 1))
    rw [map_neg, add_neg_cancel] at h1
    have h2 := h1.tendsto_slope_zero_right
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    have := key t ht'
    simp only [Pi.add_apply, zero_add, zero_smul, add_zero, smul_eq_mul, smul_neg,
      neg_zero]
    rw [← sub_eq_add_neg, inv_mul_eq_div, le_div_iff₀ ht']
    linarith
  have h0 : 0 ≤ᵐ[μ] T.indicator (v i) := ae_of_all _ fun θ =>
    Set.indicator_nonneg (fun θ _ => hv.nonneg i θ) θ
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hvi).mp
    (le_antisymm hle (integral_nonneg_of_ae h0))
  filter_upwards [hz] with θ hθ hpos htie
  have hmem : θ ∈ T := ⟨hpos, htie⟩
  rw [Set.indicator_of_mem hmem, Pi.zero_apply] at hθ
  rw [← htie.1, hθ, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- **First-order differentiability (Theorem 15, corrected).** For [bounded valuations](hyp:hv) and
[positive multipliers](hyp:hβ), [these are equivalent: the mean highest bid is differentiable at
`β`; almost every item that somebody wants has a positive bid gap; almost no such item has two
highest bidders](goal). The paper's third condition counts ties between any two buyers, which is
strictly stronger. -/
theorem tfae_differentiableAt_meanTopBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) :
    List.TFAE [DifferentiableAt ℝ (meanTopBid μ v) β,
      ∀ᵐ θ ∂μ, (v · θ) ≠ 0 → 0 < bidGap β (v · θ),
      ∀ᵐ θ ∂μ, (v · θ) ≠ 0 → ∀ i k, i ≠ k →
        ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ))] := by
  have hpos : ∀ θ, (v · θ) ≠ 0 → 0 < topBid β (v · θ) := fun θ hθ => by
    by_contra h
    exact hθ (eq_zero_of_topBid_nonpos hβ (fun i => hv.nonneg i θ) (not_lt.mp h))
  tfae_have 1 → 3 := fun hd => by
    have : ∀ᵐ θ ∂μ, ∀ i k, i ≠ k → 0 < topBid β (v · θ) →
        ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ)) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => by
        by_cases hik : i = k
        · exact ae_of_all _ fun θ h => absurd hik h
        · filter_upwards [ae_not_tie_of_differentiableAt hv hd hik] with θ h _ using h
    filter_upwards [this] with θ h hθ i k hik using h i k hik (hpos θ hθ)
  tfae_have 3 → 2 := fun h => by
    filter_upwards [h] with θ h hθ
    exact (bidGap_pos_iff (fun i => (hβ i).le) fun i => hv.nonneg i θ).mpr ⟨hpos θ hθ, h hθ⟩
  tfae_have 2 → 1 := fun h => (hasFDerivAt_meanTopBid hv (h.mono fun θ hθ => by
    by_cases h0 : (v · θ) = 0
    · exact Or.inr h0
    · exact Or.inl (hθ h0))).differentiableAt
  tfae_finish

/-- [The dual objective is differentiable exactly when the mean highest bid is](goal), at [positive
multipliers](hyp:hβ). -/
theorem differentiableAt_dualObjective_iff (hβ : ∀ i, 0 < β i) :
    DifferentiableAt ℝ (dualObjective μ v b) β ↔ DifferentiableAt ℝ (meanTopBid μ v) β := by
  have h := (hasFDerivAt_sum_mul_log b hβ).differentiableAt
  constructor
  · intro hd
    refine (hd.add h).congr_of_eventuallyEq (Eventually.of_forall fun β' => ?_)
    simp [dualObjective]
  · exact fun hd => hd.sub h

/-! ### The gradient at an equilibrium -/

/-- [A subgradient](hyp:hm) of the mean highest bid [is its gradient](goal) at [a point of
differentiability](hyp:hd). -/
theorem IsMeanSubgradient.hasFDerivAt (hm : IsMeanSubgradient μ v β m)
    (hd : DifferentiableAt ℝ (meanTopBid μ v) β) :
    HasFDerivAt (meanTopBid μ v) (dotCLM m) β := by
  have hmin : IsLocalMin (fun β' => meanTopBid μ v β' - dotCLM m β') β :=
    Eventually.of_forall fun β' => by
      have := hm β'
      simp only [mul_sub, sum_sub_distrib] at this
      simp only [dotCLM_apply]
      linarith
  have h := hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (dotCLM m).hasFDerivAt)
  rw [← sub_eq_zero.mp h]
  exact hd.hasFDerivAt

/-- **Lemma 1, first claim.** At [an FPPE](hyp:h) with [bounded valuations](hyp:hv), [positive
budgets](hyp:hb), and [a dual objective differentiable at `β`](hyp:hd), [`∇H(β) = -δ`](goal). -/
theorem IsLimitFPPE.hasFDerivAt_dualObjective [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hd : DifferentiableAt ℝ (meanTopBid μ v) β) :
    HasFDerivAt (dualObjective μ v b) (dotCLM fun i => -meanLeftover μ v b β x i) β := by
  have hβ := h.beta_pos hb
  have h1 := ((h.isMeanSubgradient hv hβ).hasFDerivAt hd).sub (hasFDerivAt_sum_mul_log b hβ)
  rw [← map_sub] at h1
  have e : (fun i => -meanLeftover μ v b β x i) = meanUtility μ v x - fun i => b i / β i := by
    funext i
    rw [Pi.sub_apply, ← h.utility_eq_div hb i]
    ring
  rw [e]
  exact h1

/-- At [an equilibrium of the linear Fisher market](hyp:h) [the gradient of the dual objective is
zero](goal). -/
theorem IsLimitLFM.hasFDerivAt_dualObjective [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsLimitLFM μ v b β x) (hd : DifferentiableAt ℝ (meanTopBid μ v) β) :
    HasFDerivAt (dualObjective μ v b) (0 : (ι → ℝ) →L[ℝ] ℝ) β := by
  have h1 := ((h.isMeanSubgradient hv h.beta_pos).hasFDerivAt hd).sub
    (hasFDerivAt_sum_mul_log b h.beta_pos)
  rw [← map_sub] at h1
  have e : meanUtility μ v x - (fun i => b i / β i) = 0 := by
    funext i
    rw [Pi.sub_apply, h.utility_eq_div i, sub_self, Pi.zero_apply]
  rw [e, map_zero] at h1
  exact h1

omit [Nonempty ι] in
theorem meanTopBid_smul [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (β : ι → ℝ) :
    meanTopBid μ v (c • β) = c * meanTopBid μ v β := by
  simp only [meanTopBid, topBid_smul hc]
  exact integral_const_mul _ _

/-- The mean highest bid is homogeneous of degree one, so [its gradient is constant along
rays](goal). -/
theorem fderiv_meanTopBid_smul {c : ℝ} (hc : 0 < c)
    (hd : DifferentiableAt ℝ (meanTopBid μ v) β) :
    fderiv ℝ (meanTopBid μ v) (c • β) = fderiv ℝ (meanTopBid μ v) β := by
  have h1 : HasFDerivAt (fun y : ι → ℝ => c * meanTopBid μ v (c⁻¹ • y))
      (c • (fderiv ℝ (meanTopBid μ v) β).comp (c⁻¹ • ContinuousLinearMap.id ℝ (ι → ℝ)))
      (c • β) := by
    have h2 : HasFDerivAt (meanTopBid μ v) (fderiv ℝ (meanTopBid μ v) β) (c⁻¹ • c • β) := by
      rw [inv_smul_smul₀ hc.ne']; exact hd.hasFDerivAt
    exact (h2.comp (c • β) ((hasFDerivAt_id (c • β)).const_smul c⁻¹)).const_mul c
  have h3 : (fun y : ι → ℝ => c * meanTopBid μ v (c⁻¹ • y)) = meanTopBid μ v := by
    funext y
    rw [← meanTopBid_smul hc.le, smul_inv_smul₀ hc.ne']
  rw [h3] at h1
  rw [h1.fderiv]
  ext d
  simp [hc.ne']

/-- [The Hessian of the mean highest bid annihilates `β`](goal), where it [exists](hyp:hd2) and
[the gradient exists nearby](hyp:hd). -/
theorem hessian_meanTopBid_apply_self {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
    (hd : DifferentiableAt ℝ (meanTopBid μ v) β)
    (hd2 : HasFDerivAt (fderiv ℝ (meanTopBid μ v)) A β) : A β = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • β) β 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const β
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ (meanTopBid μ v) (t • β)) (A β) 1 := by
    have : HasFDerivAt (fderiv ℝ (meanTopBid μ v)) A ((1 : ℝ) • β) := by rwa [one_smul]
    exact this.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ (meanTopBid μ v) (t • β)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (fderiv ℝ (meanTopBid μ v) β)).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with t ht
      exact fderiv_meanTopBid_smul ht hd
  exact h2.unique h3

/-- [The Hessian of the dual objective is the Hessian of the mean highest bid plus
`Diag(b i / β i ^ 2)`](goal), at [positive multipliers](hyp:hβ) with [a mean highest bid that is
differentiable nearby](hyp:hd). -/
theorem hasFDerivAt_fderiv_dualObjective_of {A : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ}
    (hβ : ∀ i, 0 < β i) (hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β')
    (hd2 : HasFDerivAt (fderiv ℝ (meanTopBid μ v)) A β) :
    HasFDerivAt (fderiv ℝ (dualObjective μ v b))
      (A + dotCLM.comp (ContinuousLinearMap.pi fun i => (b i / β i ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) β := by
  have h1 := hd2.sub (dotCLM.hasFDerivAt.comp β (hasFDerivAt_div b hβ))
  have h2 : HasFDerivAt (fderiv ℝ (dualObjective μ v b)) _ β := h1.congr_of_eventuallyEq <| by
    filter_upwards [hd, eventually_forall_pos hβ] with β' hβ' hpos
    exact (hβ'.hasFDerivAt.sub (hasFDerivAt_sum_mul_log b hpos)).fderiv
  convert h2 using 1
  ext d e
  simp [sub_eq_add_neg, sum_neg_distrib]

/-- **Lemma 1, second claim.** If [the mean highest bid is `C²` at `β > 0`](hyp:hc,hβ), then [`H`
has a Hessian at `β`, and it maps `β` to `(b i / β i)ᵢ`](goal). -/
theorem hessian_dualObjective_apply_self (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    DifferentiableAt ℝ (fderiv ℝ (dualObjective μ v b)) β ∧
      fderiv ℝ (fderiv ℝ (dualObjective μ v b)) β β = dotCLM fun i => b i / β i := by
  have hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β' :=
    (hc.eventually (by simp)).mono fun β' h => h.differentiableAt (by simp)
  have hd2 : HasFDerivAt (fderiv ℝ (meanTopBid μ v)) _ β :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h := hasFDerivAt_fderiv_dualObjective_of (b := b) hβ hd hd2
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, _root_.add_apply, hessian_meanTopBid_apply_self hd.self_of_nhds hd2,
    zero_add]
  ext d
  simp only [ContinuousLinearMap.comp_apply, dotCLM_apply, ContinuousLinearMap.coe_pi',
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have := (hβ i).ne'
  field_simp

/-! ### An integrable inverse gap -/

/-- If [the inverse gap has a finite integral](hyp:hint), with `1/0 = ∞`, then [almost every gap is
positive and the real inverse gap is integrable](goal). -/
theorem ae_pos_and_integrable_of_lintegral_inv (hv : IsBoundedValuation v V)
    (hint : ∫⁻ θ, (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ ∂μ ≠ ⊤) :
    (∀ᵐ θ ∂μ, 0 < bidGap β (v · θ)) ∧ Integrable (fun θ => (bidGap β (v · θ))⁻¹) μ := by
  have hm : Measurable fun θ => (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ :=
    (measurable_bidGap hv β).ennreal_ofReal.inv
  have h0 : ∀ᵐ θ ∂μ, 0 < bidGap β (v · θ) := by
    filter_upwards [ae_lt_top hm hint] with θ h
    exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (ENNReal.inv_ne_top.mp h.ne))
  refine ⟨h0, (measurable_bidGap hv β).inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr hint)
  filter_upwards [h0] with θ h
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h.le), ENNReal.ofReal_inv_of_pos h]

/-- **Second-order differentiability (Theorem EC.1).** Let [the mean highest bid be differentiable
near `β`](hyp:hd), with [positive multipliers](hyp:hβ), and let [the inverse bid gap at `β` have a
finite mean](hyp:hint). Then [the mean highest bid is twice differentiable at `β` with Hessian
zero](goal). -/
theorem hasFDerivAt_fderiv_meanTopBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β')
    (hint : ∫⁻ θ, (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ ∂μ ≠ ⊤) :
    HasFDerivAt (fderiv ℝ (meanTopBid μ v)) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) β := by
  obtain ⟨h0, hi⟩ := ae_pos_and_integrable_of_lintegral_inv hv hint
  have hF : HasFDerivAt (fun β' : ι → ℝ => fun i => ∫ θ, topBidGrad β' (v · θ) i ∂μ)
      (0 : (ι → ℝ) →L[ℝ] ι → ℝ) β := by
    refine hasFDerivAt_pi'.mpr fun i => ?_
    have := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ) (x₀ := β) (s := Set.univ)
      (F := fun β' θ => topBidGrad β' (v · θ) i) (F' := fun _ => (0 : (ι → ℝ) →L[ℝ] ℝ))
      (bound := fun θ => 4 * V ^ 2 * (bidGap β (v · θ))⁻¹) univ_mem
      (fun β' _ => (measurable_topBidGrad hv β' i).aestronglyMeasurable)
      (integrable_topBidGrad hv β i) aestronglyMeasurable_const
      (h0.mono fun θ hθ β' _ => by
        rw [← div_eq_mul_inv]
        exact abs_topBidGrad_sub_le (fun i => hv.nonneg i θ) (fun i => hv.le i θ) hθ i)
      (hi.const_mul _)
      (h0.mono fun θ hθ => (hasFDerivAt_const (topBidGrad β (v · θ) i) β).congr_of_eventuallyEq
        ((topBidGrad_eventually_eq (fun i => hv.nonneg i θ) hθ).mono fun β' h => congrFun h i))).2
    simpa using this
  have h1 := dotCLM.hasFDerivAt.comp β hF
  rw [ContinuousLinearMap.comp_zero] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hd, eventually_forall_pos hβ] with β' hβ' hpos
  have h2 := ((tfae_differentiableAt_meanTopBid hv hpos).out 1 2).mp hβ'
  exact (hasFDerivAt_meanTopBid hv (h2.mono fun θ hθ => by
    by_cases h0 : (v · θ) = 0
    · exact Or.inr h0
    · exact Or.inl (hθ h0))).fderiv

/-- **Theorem EC.1, the dual objective.** Under the hypotheses of `hasFDerivAt_fderiv_meanTopBid`,
[`H` is twice differentiable at `β` with Hessian `Diag(b i / β i ^ 2)`](goal). -/
theorem hasFDerivAt_fderiv_dualObjective [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β')
    (hint : ∫⁻ θ, (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ ∂μ ≠ ⊤) :
    HasFDerivAt (fderiv ℝ (dualObjective μ v b))
      (dotCLM.comp (ContinuousLinearMap.pi fun i => (b i / β i ^ 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) β := by
  have h := hasFDerivAt_fderiv_dualObjective_of (b := b) hβ hd
    (hasFDerivAt_fderiv_meanTopBid hv hβ hd hint)
  exact h.congr_fderiv (by ext d e; simp)

end ExperimentLib.Economics
