module

public import ExperimentLib.Economics.Market.DualCurvature
public import ExperimentLib.Economics.Market.DualSmoothness
public import ExperimentLib.Economics.Market.MarketScaling
public import ExperimentLib.Economics.Market.Sensitivity
public import ExperimentLib.Optimization.ApproximateMinimizers

/-!
# Liao and Kroer (2024): setting and deterministic results

The paper's assumptions, and its deterministic results in the paper's form. The general market
theory is in `ExperimentLib/Economics/Market/`.

## Main definitions

* `SMO`, `SCS`: Assumptions 1 and 2. `IsNormalized`: the normalization of E-Companion B.

## Main results

* `gradient_and_hessian`: Lemma 1.
* `tfae_differentiableAt`: Theorem 15, corrected, with the formula for the gradient.
* `twice_differentiable`: Theorem EC.1.
* `IsLimitLFM.mem_lfmBox`: the multipliers of a normalized market lie in the box `C`.
* `inclusion_of_net`, `inclusion_of_sublevel`: Claims EC.1 and EC.2.
* `isObservedFPPE_scale_budget_supply`: Section E.1 for the observed market.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory Filter Topology

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Optimization

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ}
  {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}

/-! ### Assumptions -/

/-- **Assumption 1 (SMO).** [The mean highest bid is twice continuously differentiable near
`β`](goal). -/
def SMO (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) : Prop := ContDiffAt ℝ 2 (meanTopBid μ v) β

/-- **Assumption 2 (SCS).** [Every unpaced buyer has budget left over](goal). -/
def SCS (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Prop :=
  ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i

omit [Nonempty ι] in
/-- **The normalization of E-Companion B.** [Budgets are positive and sum to one, and every buyer
has mean value one](goal). -/
structure IsNormalized (μ : Measure Θ) (v : ι → Θ → ℝ) (b : ι → ℝ) : Prop where
  budget_pos : ∀ i, 0 < b i
  budget_sum : ∑ i, b i = 1
  mean_value : ∀ i, ∫ θ, v i θ ∂μ = 1

theorem SMO.eventually_differentiableAt (h : SMO μ v β) :
    ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β' :=
  (ContDiffAt.eventually h (by simp)).mono fun _ h => h.differentiableAt (by simp)

/-! ### Lemma 1, Theorem 15, and Theorem EC.1 -/

/-- **Lemma 1.** Let [the dual objective be `C²` near the pacing multipliers](hyp:hc) of [an
FPPE](hyp:h) with [positive budgets](hyp:hb). Then [its gradient there is `-δ`, and its Hessian maps
`β` to `(b i / β i)ᵢ`](goal). -/
theorem gradient_and_hessian [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (dualObjective μ v b) β) :
    HasFDerivAt (dualObjective μ v b) (dotCLM fun i => -meanLeftover μ v b β x i) β ∧
      DifferentiableAt ℝ (fderiv ℝ (dualObjective μ v b)) β ∧
      fderiv ℝ (fderiv ℝ (dualObjective μ v b)) β β = dotCLM fun i => b i / β i := by
  have hβ := h.beta_pos hb
  have hs : SMO μ v β := by
    have hl : ContDiffAt ℝ 2 (fun β' : ι → ℝ => ∑ i, b i * Real.log (β' i)) β :=
      ContDiffAt.sum fun i _ =>
        contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ 2 (fun f : ι → ℝ => f i) β).log
          (hβ i).ne')
    refine (hc.add hl).congr_of_eventuallyEq (.of_forall fun β' => ?_)
    simp [dualObjective]
  exact ⟨h.hasFDerivAt_dualObjective hv hb hs.eventually_differentiableAt.self_of_nhds,
    hessian_dualObjective_apply_self hβ hs⟩

/-- **Theorem 15, corrected.** For [positive multipliers](hyp:hβ) and [items that almost surely have
value to somebody](hyp:h0), [these are equivalent: `H` is differentiable at `β`; the bid gap is
positive almost surely; almost no item has two highest bidders. If they hold, the gradient of the
mean highest bid is the mean of the gradients](goal). -/
theorem tfae_differentiableAt [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (h0 : ∀ᵐ θ ∂μ, (v · θ) ≠ 0) :
    List.TFAE [DifferentiableAt ℝ (dualObjective μ v b) β,
        ∀ᵐ θ ∂μ, 0 < bidGap β (v · θ),
        ∀ᵐ θ ∂μ, ∀ i k, i ≠ k →
          ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ))] ∧
      ((∀ᵐ θ ∂μ, 0 < bidGap β (v · θ)) →
        (∀ᵐ θ ∂μ, HasFDerivAt (fun β' => topBid β' (v · θ)) (dotCLM (topBidGrad β (v · θ))) β) ∧
        HasFDerivAt (meanTopBid μ v) (dotCLM fun i => ∫ θ, topBidGrad β (v · θ) i ∂μ) β) := by
  have ht := tfae_differentiableAt_meanTopBid (μ := μ) hv hβ
  have e1 : (∀ᵐ θ ∂μ, (v · θ) ≠ 0 → 0 < bidGap β (v · θ)) ↔ ∀ᵐ θ ∂μ, 0 < bidGap β (v · θ) :=
    ⟨fun h => by filter_upwards [h, h0] with θ h1 h2 using h1 h2, fun h => h.mono fun θ h _ => h⟩
  have e2 : (∀ᵐ θ ∂μ, (v · θ) ≠ 0 → ∀ i k, i ≠ k →
        ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ))) ↔
      ∀ᵐ θ ∂μ, ∀ i k, i ≠ k →
        ¬ (β i * v i θ = topBid β (v · θ) ∧ β k * v k θ = topBid β (v · θ)) :=
    ⟨fun h => by filter_upwards [h, h0] with θ h1 h2 using h1 h2, fun h => h.mono fun θ h _ => h⟩
  rw [e1, e2, ← differentiableAt_dualObjective_iff (b := b) hβ] at ht
  exact ⟨ht, fun h => ⟨h.mono fun θ hθ => hasFDerivAt_topBid (Or.inl hθ),
    hasFDerivAt_meanTopBid hv (h.mono fun θ hθ => Or.inl hθ)⟩⟩

/-- **Theorem EC.1.** Let [`H` be differentiable near `β > 0`](hyp:hd,hβ) and [the inverse bid gap
have a finite mean at `β`](hyp:hint). Then [the mean highest bid is twice differentiable at `β` with
Hessian zero, and `H` with Hessian `Diag(b i / β i ^ 2)`](goal). -/
theorem twice_differentiable [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hd : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (dualObjective μ v b) β')
    (hint : ∫⁻ θ, (ENNReal.ofReal (bidGap β (v · θ)))⁻¹ ∂μ ≠ ⊤) :
    HasFDerivAt (fderiv ℝ (meanTopBid μ v)) (0 : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) β ∧
      HasFDerivAt (fderiv ℝ (dualObjective μ v b))
        (dotCLM.comp (ContinuousLinearMap.pi fun i => (b i / β i ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)) β := by
  have hd' : ∀ᶠ β' in 𝓝 β, DifferentiableAt ℝ (meanTopBid μ v) β' := by
    filter_upwards [hd, eventually_forall_pos hβ] with β' h1 h2
    exact (differentiableAt_dualObjective_iff h2).mp h1
  exact ⟨hasFDerivAt_fderiv_meanTopBid hv hβ hd' hint,
    hasFDerivAt_fderiv_dualObjective hv hβ hd' hint⟩

/-! ### The box and Claims EC.1 and EC.2 -/

/-- [In equilibrium a buyer's utility is at most the value of all items](goal). -/
theorem _root_.ExperimentLib.Economics.IsLimitLFM.meanUtility_le_mean_value [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (h : IsLimitLFM μ v b β x) (i : ι) :
    meanUtility μ v x i ≤ ∫ θ, v i θ ∂μ := by
  have hint : Integrable (v i) μ :=
    .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun θ => by
      rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ
  refine integral_mono_ae (h.toIsPricedAllocation.integrable_mul_value hv i) hint ?_
  filter_upwards [h.x_sum_le, ae_all_iff.2 h.x_nonneg] with θ h2 h3
  exact mul_le_of_le_one_left (hv.nonneg i θ)
    ((single_le_sum (fun j _ => h3 j) (mem_univ i)).trans h2)

/-- **Bounds on the multipliers of any market.** If [buyer `i`'s mean value is between
`m > 0` and `M`](hyp:hm,hlo,hhi), then [the equilibrium multiplier of buyer `i` is between `b i / M`
and `(∑ b) / m`](goal). -/
theorem _root_.ExperimentLib.Economics.IsLimitLFM.beta_bounds [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (h : IsLimitLFM μ v b β x) {i : ι} {m M : ℝ}
    (hm : 0 < m) (hlo : m ≤ ∫ θ, v i θ ∂μ) (hhi : ∫ θ, v i θ ∂μ ≤ M) :
    b i / M ≤ β i ∧ β i ≤ (∑ k, b k) / m := by
  have hM : 0 < M := hm.trans_le (hlo.trans hhi)
  have hint : Integrable (v i) μ :=
    .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun θ => by
      rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ
  constructor
  · have h1 := (h.meanUtility_le_mean_value hv i).trans hhi
    rw [h.utility_eq_div i, div_le_iff₀ (h.beta_pos i)] at h1
    rw [div_le_iff₀ hM]
    linarith
  · -- total spend is the total budget, and the price is at least `β i v i`
    have h2 : β i * ∫ θ, v i θ ∂μ ≤ ∑ k, b k := by
      rw [← h.meanTopBid_eq hv, ← integral_const_mul]
      exact integral_mono (hint.const_mul _) (integrable_topBid hv β) fun θ =>
        le_topBid β (v · θ) i
    rw [le_div_iff₀ hm]
    exact (mul_le_mul_of_nonneg_left hlo (h.beta_pos i).le).trans h2

/-- **The multipliers lie in the box.** Let [budgets sum to one](hyp:hb1), and let [every buyer's
mean value be between `1/2` and `2`](hyp:hlo,hhi). Then [the equilibrium multipliers lie
in `C = ∏ [b i / 2, 2]`](goal). -/
theorem _root_.ExperimentLib.Economics.IsLimitLFM.mem_lfmBox [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) (hb1 : ∑ i, b i = 1)
    (hlo : ∀ i, 1 / 2 ≤ ∫ θ, v i θ ∂μ) (hhi : ∀ i, ∫ θ, v i θ ∂μ ≤ 2)
    (h : IsLimitLFM μ v b β x) : β ∈ lfmBox b := by
  intro i
  obtain ⟨h1, h2⟩ := h.beta_bounds hv (by norm_num) (hlo i) (hhi i)
  rw [hb1] at h2
  exact ⟨h1, h2.trans (by norm_num)⟩

variable {Θ' : Type*} [MeasurableSpace Θ'] {μ' : Measure Θ'} {v' : ι → Θ' → ℝ}
  {S X : Set (ι → ℝ)} {δ ε ν a : ℝ}

/-- **Claim EC.1.** Let `H` and `H'` be the dual objectives of [the population](hyp:hv) and [the
sample](hyp:hv'), with [positive budgets](hyp:hb), and let `L = 2 n + V`. Let [`X ⊆ S ⊆
C`](hyp:hXS,hSC) be [within `ν` of every point of `S`](hyp:hnet) and [contain the equilibrium
multipliers `β`](hyp:h,hβX). If [the `(δ + L ν)`-minimizers of `H'` on `X` are `(ε - L
ν)`-minimizers of `H` on `X`](hyp:hinc), then [the `δ`-minimizers of `H'` on `S` are `ε`-minimizers
of `H` on `S`](goal). -/
theorem inclusion_of_net [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hv : IsBoundedValuation v V) (hv' : IsBoundedValuation v' V) (hb : ∀ i, 0 < b i)
    (h : IsLimitLFM μ v b β x) (hXS : X ⊆ S) (hSC : S ⊆ lfmBox b)
    (hnet : ∀ y ∈ S, ∃ z ∈ X, dist y z ≤ ν) (hβX : β ∈ X)
    (hinc : approxMin (dualObjective μ' v' b) X (δ + (2 * Fintype.card ι + V) * ν) ⊆
      approxMin (dualObjective μ v b) X (ε - (2 * Fintype.card ι + V) * ν)) :
    approxMin (dualObjective μ' v' b) S δ ⊆ approxMin (dualObjective μ v b) S ε := by
  have hV : 0 ≤ V := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨θ⟩ := μ.nonempty_of_neZero
    exact (hv.nonneg i θ).trans (hv.le i θ)
  have hmin : ∀ y ∈ lfmBox b, dualObjective μ v b β ≤ dualObjective μ v b y := fun y hy => by
    refine sub_nonneg.mp (le_trans ?_ (h.dualObjective_sub_ge hv (pos_of_mem_lfmBox hb hy)))
    exact sum_nonneg fun i _ => mul_nonneg (hb i).le
      (sub_one_sub_log_nonneg (div_pos (pos_of_mem_lfmBox hb hy i) (h.beta_pos i)))
  have key := approxMin_subset_of_net (f := dualObjective μ v b) (C := lfmBox b)
    (L := 2 * Fintype.card ι + V) (by positivity)
    (fun y hy z hz => by rw [dist_eq_norm]; exact abs_dualObjective_sub_le hv hb hz hy)
    (fun y hy z hz => by rw [dist_eq_norm]; exact abs_dualObjective_sub_le hv' hb hz hy)
    hXS hSC hnet hβX hmin hinc
  exact fun y hy => ⟨hy.1, fun z hz => (key hy).2 z (hSC hz)⟩

/-- **Claim EC.2.** With `H`, `H'`, and `C` as in Claim EC.1 and [`β` the equilibrium
multipliers](hyp:hβ), let [`S` be the part of `C` where `H ≤ H(β) + a`](hyp:hS), with [`0 ≤ ε <
a`](hyp:hε0,hε) and [`δ ≥ 0`](hyp:hδ). If [the `δ`-minimizers of `H'` on `S` are `ε`-minimizers of
`H` on `S`](hyp:hinc), then [every `δ`-minimizer of `H'` on `C` is one on `S`](goal). -/
theorem inclusion_of_sublevel [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hv : IsBoundedValuation v V) (hv' : IsBoundedValuation v' V) (hb : ∀ i, 0 < b i)
    (hβ : β ∈ lfmBox b)
    (hS : S = {y ∈ lfmBox b | dualObjective μ v b y ≤ dualObjective μ v b β + a})
    (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε : ε < a)
    (hinc : approxMin (dualObjective μ' v' b) S δ ⊆ approxMin (dualObjective μ v b) S ε) :
    approxMin (dualObjective μ' v' b) (lfmBox b) δ ⊆ approxMin (dualObjective μ' v' b) S δ := by
  obtain ⟨c, hc, hcb⟩ : ∃ c > 0, ∀ i, c ≤ b i :=
    ⟨univ.inf' univ_nonempty b, by simpa [lt_inf'_iff] using hb, fun i => inf'_le _ (mem_univ i)⟩
  have hconv : ConvexOn ℝ (lfmBox b) (dualObjective μ' v' b) :=
    (strongConvexOn_dualObjective hv' hc hcb).convexOn (fun r => by positivity)
  have hcont := continuousOn_dualObjective (μ := μ) hv hb
  have hβS : β ∈ S := hS ▸ ⟨hβ, by linarith⟩
  -- the sample objective attains its minimum on the compact set `S`
  have hScpt : IsCompact S := by
    have : S = lfmBox b ∩ dualObjective μ v b ⁻¹' Set.Iic (dualObjective μ v b β + a) := hS
    rw [this]
    exact (isCompact_lfmBox b).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isCompact_lfmBox b).isClosed isClosed_Iic)
      Set.inter_subset_left
  obtain ⟨z, hzS, hz⟩ := hScpt.exists_isMinOn ⟨β, hβS⟩
    ((continuousOn_dualObjective (μ := μ') hv' hb).mono (hS ▸ fun _ h => h.1))
  exact approxMin_subset_of_sublevel hconv hcont hS hε
    ⟨z, hzS, fun y hy => (hz hy).trans (by linarith)⟩ fun y hy => (hinc hy).2 β hβS

/-! ### Section E.1, observed market -/

/-- **Section E.1 for the observed market.** For [`α, σ > 0`](hyp:hα,hσ), [an observed
FPPE](hyp:h) [stays one when budgets and supply are multiplied by `α`](goal). -/
theorem isObservedFPPE_scale_budget_supply {J : Type*} [Fintype J] {v : ι → J → ℝ} {σ α : ℝ}
    {p : J → ℝ} {x : ι → J → ℝ} (hα : 0 < α) (h : IsObservedFPPE b v σ β p x) :
    IsObservedFPPE (fun i => α * b i) v (α * σ) β p x := by
  simpa using h.scale one_pos hα

end ExperimentLib.LiaoKroerInference
