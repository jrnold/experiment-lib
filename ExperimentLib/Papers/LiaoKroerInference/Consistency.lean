module

public import ExperimentLib.Economics.Market.RandomizedBudgetSplit
public import ExperimentLib.Economics.Market.SubgradientAverages
public import ExperimentLib.Papers.LiaoKroerInference.Concentration
public import ExperimentLib.Papers.LiaoKroerInference.SampleExamples
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Liao and Kroer (2024): strong consistency

Lemma EC.4(ii), Theorem EC.4 (the precise form of Theorem 1), and Lemma EC.6, with markets in which
they and Theorem 8 apply. The general statements are in `Economics/Market/SampleLimit.lean`,
`Economics/Market/SubgradientAverages.lean`, and `Economics/Market/RandomizedBudgetSplit.lean`.

## Main results

* `ae_eventually_mem_lfmBox`: Lemma EC.4(ii).
* `ae_tendsto_fisher`: Theorem EC.4(i) and (ii).
* `ae_outerLimit_approxMin`: Theorem EC.4(iii).
* `average_subgradient`: Lemma EC.6.
* `isBudgetSplitSample_prod`: the randomized design of Section 4.4 exists.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics Optimization

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ}

/-- **Lemma EC.4(ii).** For [independent items](hyp:h) from [a normalized market](hyp:hN) with
[bounded values](hyp:hv), [almost surely, for all large `t` the sampled market has an equilibrium
and all its multipliers lie in the box `C`](goal). -/
theorem ae_eventually_mem_lfmBox (h : IsIIDSample P μ θ) (hN : IsNormalized μ v b)
    (hv : IsBoundedValuation v V) :
    ∀ᵐ ω ∂P, ∀ᶠ t in atTop,
      (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β' x' →
        β' ∈ lfmBox b := by
  have := h.isProbabilityMeasure'
  have hvi : ∀ i, Integrable (v i) μ := fun i =>
    .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hv.nonneg i ξ)]; exact hv.le i ξ
  filter_upwards [ae_all_iff.mpr fun i => h.ae_tendsto_average (hvi i)]
    with ω hω
  have h1 : ∀ᶠ t : ℕ in atTop, ∀ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ∈ Set.Icc (1 / 2) 2 :=
    eventually_all.mpr fun i => (hω i).eventually_mem <| by
      rw [hN.mean_value i]; exact Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [h1, eventually_ne_atTop 0] with t h2 ht
  have : NeZero t := ⟨ht⟩
  exact sample_mem_lfmBox hv hN.budget_pos hN.budget_sum h2

/-- [Almost surely, for all large `t` the sampled market has an equilibrium and all its multipliers
lie in one compact set of positive vectors](goal), for [any positive budgets](hyp:hb) and [positive
mean values](hyp:hm). No normalization is needed. -/
theorem exists_isCompact_ae_eventually_mem (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hm : ∀ i, 0 < ∫ ξ, v i ξ ∂μ) :
    ∃ K : Set (ι → ℝ), IsCompact K ∧ (∀ z ∈ K, ∀ i, 0 < z i) ∧ ∀ᵐ ω ∂P, ∀ᶠ t in atTop,
      (∃ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β' x') ∧
      ∀ β' x', IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b β' x' →
        β' ∈ K := by
  have := h.isProbabilityMeasure'
  have hvi : ∀ i, Integrable (v i) μ := fun i =>
    .of_bound (hv.measurable i).aestronglyMeasurable V <| .of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hv.nonneg i ξ)]; exact hv.le i ξ
  refine ⟨Set.Icc (fun i => b i / (2 * ∫ ξ, v i ξ ∂μ))
    (fun i => (∑ k, b k) / ((∫ ξ, v i ξ ∂μ) / 2)), isCompact_Icc, fun z hz i =>
      (div_pos (hb i) (by linarith [hm i])).trans_le (hz.1 i), ?_⟩
  filter_upwards [ae_all_iff.mpr fun i => h.ae_tendsto_average (hvi i)] with ω hω
  have h1 : ∀ᶠ t : ℕ in atTop, ∀ i, (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) ∈
      Set.Icc ((∫ ξ, v i ξ ∂μ) / 2) (2 * ∫ ξ, v i ξ ∂μ) :=
    eventually_all.mpr fun i => (hω i).eventually_mem <|
      Icc_mem_nhds (by linarith [hm i]) (by linarith [hm i])
  filter_upwards [h1, eventually_ne_atTop 0] with t h2 ht
  have : NeZero t := ⟨ht⟩
  have e : ∀ i, ∫ τ, sampleValue v (firstItems (θ · ω) t) i τ ∂(sampleSupply t) =
      (t : ℝ)⁻¹ * ∑ τ : Fin t, v i (θ τ ω) := fun i => integral_sampleSupply _
  refine ⟨exists_isLimitLFM (hv.sample _) (fun i => ?_) hb, fun β' x' h' => ?_⟩
  · rw [e]; linarith [(h2 i).1, hm i]
  · have k := fun i => h'.beta_bounds (hv.sample _) (half_pos (hm i))
      ((e i).symm ▸ (h2 i).1) ((e i).symm ▸ (h2 i).2)
    exact ⟨fun i => (k i).1, fun i => (k i).2⟩

/-- **Theorem EC.4(i) and (ii): strong consistency in the linear Fisher market.** For [independent
items](hyp:h) with [bounded values](hyp:hv), [positive budgets](hyp:hb), and [equilibrium
`(β, x)`](hyp:hβ), without the normalization of E-Companion B, almost surely [the sampled markets
have equilibria for all large `t`](goal:1), and along any choice of them [the multipliers](goal:2),
[the utilities](goal:3), and [log Nash welfare](goal:4) converge to their population values. -/
theorem ae_tendsto_fisher (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : IsLimitLFM μ v b β x) :
    ∀ᵐ ω ∂P, (∀ᶠ t in atTop, ∃ β' x', IsLimitLFM (sampleSupply t)
        (sampleValue v (firstItems (θ · ω) t)) b β' x') ∧
      ∀ (β' : ℕ → ι → ℝ) (x' : (t : ℕ) → ι → Fin t → ℝ),
        (∀ᶠ t in atTop, IsLimitLFM (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
          (β' t) (x' t)) →
        Tendsto β' atTop (𝓝 β) ∧
        (∀ i, Tendsto (fun t => meanUtility (sampleSupply t)
          (sampleValue v (firstItems (θ · ω) t)) (x' t) i) atTop (𝓝 (meanUtility μ v x i))) ∧
        Tendsto (fun t => logNashWelfare b (meanUtility (sampleSupply t)
          (sampleValue v (firstItems (θ · ω) t)) (x' t))) atTop
          (𝓝 (logNashWelfare b (meanUtility μ v x))) := by
  have := h.isProbabilityMeasure'
  -- in equilibrium every buyer has positive utility, and so a positive mean value
  have hm : ∀ i, 0 < ∫ ξ, v i ξ ∂μ := fun i => by
    refine lt_of_lt_of_le ?_ (hβ.meanUtility_le_mean_value hv i)
    rw [hβ.utility_eq_div i]
    exact div_pos (hb i) (hβ.beta_pos i)
  obtain ⟨K, hK, hK0, hKt⟩ := exists_isCompact_ae_eventually_mem h hv hb hm
  filter_upwards [hKt, h.ae_isTypicalSequence hv] with ω h1 h2
  refine ⟨h1.mono fun t ht => ht.1, fun β' x' h' => ?_⟩
  have k1 : Tendsto β' atTop (𝓝 β) :=
    h2.tendsto_of_dualObjective_le (b := b) (e := fun _ => 0) hv tendsto_id hK hK0 hβ.beta_pos
      (fun z hz => hβ.eq_of_dualObjective_le hv hb (hK0 z hz)) tendsto_const_nhds
      (by filter_upwards [h1, h'] with t ht ht'; exact ht.2 _ _ ht')
      (by filter_upwards [h'] with t ht
          rw [add_zero]
          exact ht.dualObjective_le (hv.sample _) hb hβ.beta_pos)
  have k2 : ∀ i, Tendsto (fun t => meanUtility (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) (x' t) i) atTop (𝓝 (meanUtility μ v x i)) := by
    intro i
    rw [hβ.utility_eq_div i]
    refine (tendsto_const_nhds.div (tendsto_pi_nhds.mp k1 i) (hβ.beta_pos i).ne').congr' ?_
    filter_upwards [h'] with t ht using (ht.utility_eq_div i).symm
  refine ⟨k1, k2, tendsto_finsetSum _ fun i _ => ((k2 i).log ?_).const_mul (b i)⟩
  rw [hβ.utility_eq_div i]
  exact (div_pos (hb i) (hβ.beta_pos i)).ne'

/-- **Theorem EC.4(iii): approximate equilibria.** Under the same hypotheses, almost surely, for
all [sample sizes `T k → ∞`](hyp:T) and tolerances `e k → ε`: [every limit point of `e k`-minimizers
of `H_t` is an `ε`-minimizer of `H`](goal:1), and [it is the equilibrium `β` when `ε = 0`](goal:2).
This is the outer limit of the sets `B^γ(e k)`, over all of the positive orthant. -/
theorem ae_outerLimit_approxMin (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : IsLimitLFM μ v b β x) :
    ∀ᵐ ω ∂P, ∀ (T : ℕ → ℕ) (e : ℕ → ℝ) (y : ℕ → ι → ℝ) (ε : ℝ) (z : ι → ℝ),
      Tendsto T atTop atTop → Tendsto e atTop (𝓝 ε) →
      (∀ᶠ k in atTop, y k ∈ approxMin (sampleDual v b (firstItems (θ · ω) (T k)))
        (posOrthant ι) (e k)) →
      Tendsto y atTop (𝓝 z) →
        z ∈ approxMin (dualObjective μ v b) (posOrthant ι) ε ∧ (ε = 0 → z = β) := by
  have := h.isProbabilityMeasure'
  filter_upwards [h.ae_isTypicalSequence hv] with ω h2 T e y ε z hT he hy hz
  have h3 := h2.mem_approxMin_of_tendsto hv hb hT he hy hz
  refine ⟨h3, fun hε => hβ.eq_of_dualObjective_le hv hb h3.1 ?_⟩
  simpa [hε] using h3.2 β hβ.beta_pos

/-- **Lemma EC.6.** Let [`β` be positive](hyp:hβ) and [`H` differentiable at `β`](hyp:hd) (the paper
assumes it near `β`), let [`β^γ → β` in probability](hyp:hβ'), and let [`g t ω τ` be any subgradient
of `β ↦ max_i βᵢ vᵢ(θ^τ)` at `β^γ`](hyp:hg). Then [the averages of `g` and of `g gᵀ` converge in
probability to `E ∇f(θ, β)` and `E ∇f(θ, β) ∇f(θ, β)ᵀ`](goal). -/
theorem average_subgradient (h : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hd : DifferentiableAt ℝ (dualObjective μ v b) β)
    {β' : ℕ → Ω → ι → ℝ} (hβ' : TendstoInMeasure P β' atTop fun _ => β)
    {g : (t : ℕ) → Ω → Fin t → ι → ℝ}
    (hg : ∀ t, ∀ᵐ ω ∂P, ∀ τ : Fin t, IsTopBidSubgradient (β' t ω) (v · (θ τ ω)) (g t ω τ)) :
    (∀ i, TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, g t ω τ i) atTop
      fun _ => ∫ ξ, topBidGrad β (v · ξ) i ∂μ) ∧
    ∀ i k, TendstoInMeasure P (fun (t : ℕ) ω => (t : ℝ)⁻¹ * ∑ τ, g t ω τ i * g t ω τ k) atTop
      fun _ => ∫ ξ, topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k ∂μ := by
  have := h.isProbabilityMeasure'
  have hd' := (differentiableAt_dualObjective_iff (b := b) hβ).mp hd
  have h0 := ((tfae_differentiableAt_meanTopBid hv hβ).out 1 2).mp hd'
  exact ⟨tendstoInMeasure_average_subgradient h hv h0 hβ' hg,
    tendstoInMeasure_average_subgradient_mul h hv h0 hβ' hg⟩

/-! ### Examples -/

/-- [Two independent sequences of items and independent coin flips form the design of Section
4.4](goal). -/
theorem isBudgetSplitSample_prod [IsProbabilityMeasure μ] {ν : Measure Bool}
    [IsProbabilityMeasure ν] {π : ℝ} (h0 : 0 < π) (h1 : π < 1) (hν : ν.real {true} = π) :
    IsBudgetSplitSample ((Measure.infinitePi fun _ : ℕ => ν).prod
        ((Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => μ)))
      μ π (fun τ ω => ω.1 τ) (fun w k ω => if w then ω.2.1 k else ω.2.2 k) := by
  set A := Measure.infinitePi fun _ : ℕ => ν
  set B := Measure.infinitePi fun _ : ℕ => μ
  have m2 : MeasurePreserving Prod.snd (A.prod (B.prod B)) (B.prod B) := measurePreserving_snd
  have ha : IsIIDSample (A.prod (B.prod B)) ν fun τ ω => ω.1 τ :=
    isIIDSample_infinitePi.comp_measurePreserving measurePreserving_fst
  have hi : ∀ w, IsIIDSample (A.prod (B.prod B)) μ
      fun k ω => if w = true then ω.2.1 k else ω.2.2 k := by
    intro w
    cases w
    · simpa using isIIDSample_infinitePi.comp_measurePreserving (measurePreserving_snd.comp m2)
    · simpa using isIIDSample_infinitePi.comp_measurePreserving (measurePreserving_fst.comp m2)
  refine ⟨h0, h1, hi, ha.measurable, ha.indep, fun τ => ?_, ?_, ?_⟩
  · rw [← hν, ← ha.law τ, map_measureReal_apply (ha.measurable τ) (measurableSet_singleton _)]
    rfl
  · have k1 : (A.prod (B.prod B)).map (fun ω => ω.2.1) = B :=
      (measurePreserving_fst.comp m2).map_eq
    have k2 : (A.prod (B.prod B)).map (fun ω => ω.2.2) = B :=
      (measurePreserving_snd.comp m2).map_eq
    simp only [ite_true, Bool.false_eq_true, ite_false]
    refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mpr ?_
    change (A.prod (B.prod B)).map (fun ω => ω.2) = ((A.prod (B.prod B)).map fun ω => ω.2.1).prod
      ((A.prod (B.prod B)).map fun ω => ω.2.2)
    rw [k1, k2]
    exact m2.map_eq
  · simpa using indepFun_prod (μ := A) (ν := B.prod B) (X := id) (Y := id) measurable_id
      measurable_id

/-- **Theorems 1, 8, and EC.4 and Lemma EC.4 apply** to one buyer with budget `1` and values `1/2`
and `3/2` with equal probability: [the Fisher multipliers and the pacing multipliers of the sampled
markets converge almost surely to `1`, and revenue to its mean](goal). -/
theorem consistency_witness :
    let w : Unit → Bool → ℝ := fun _ x => if x then 3 / 2 else 1 / 2
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => fairCoin),
      (∀ᶠ t in atTop, ∀ β x, IsLimitLFM (sampleSupply t) (sampleValue w (firstItems s t))
        (fun _ => 1) β x → β ∈ lfmBox fun _ => 1) ∧
      (∀ (β : ℕ → Unit → ℝ) (x : (t : ℕ) → Unit → Fin t → ℝ),
        (∀ᶠ t in atTop, IsLimitLFM (sampleSupply t) (sampleValue w (firstItems s t))
          (fun _ => 1) (β t) (x t)) → Tendsto β atTop (𝓝 fun _ => 1)) ∧
      (∀ β : ℕ → Unit → ℝ, (∀ᶠ t in atTop, ∃ x, IsLimitFPPE (sampleSupply t)
          (sampleValue w (firstItems s t)) (fun _ => 1) (β t) x) →
        Tendsto (fun t => meanTopBid (sampleSupply t) (sampleValue w (firstItems s t)) (β t)) atTop
          (𝓝 (meanTopBid fairCoin w 1))) ∧
      ∀ y : ℕ → Unit → ℝ, (∀ᶠ t in atTop, y t ∈ approxMin (sampleDual w (fun _ => 1)
          (firstItems s t)) (posOrthant Unit) 0) → ∀ z, Tendsto y atTop (𝓝 z) → z = fun _ => 1 := by
  intro w
  have hv : IsBoundedValuation w (3 / 2) :=
    ⟨fun _ => .of_discrete, fun _ x => by cases x <;> norm_num [w],
      fun _ x => by cases x <;> norm_num [w]⟩
  have hm : ∀ i, ∫ x, w i x ∂fairCoin = 1 := fun i => by
    rw [integral_fairCoin]; norm_num [w]
  have hN : IsNormalized fairCoin w fun _ => 1 := ⟨fun _ => one_pos, by simp, hm⟩
  have hβ : IsLimitLFM fairCoin w (fun _ => 1) (fun _ => 1) fun _ _ => 1 := by
    have := oneBuyer_isLimitLFM (μ := fairCoin) (w := w ()) (B := 1) (by rw [hm ()]; norm_num)
      one_pos
    simpa only [hm, div_one] using this
  have hF : IsLimitFPPE fairCoin w (fun _ => 1) 1 fun _ _ => 1 :=
    oneBuyer_isLimitFPPE (w := w ()) (hm ()).le
  have hθ := isIIDSample_infinitePi (μ := fairCoin)
  filter_upwards [ae_eventually_mem_lfmBox hθ hN hv, ae_tendsto_fisher hθ hv hN.budget_pos hβ,
    hF.ae_tendsto hθ hv fun _ => one_pos,
    ae_outerLimit_approxMin hθ hv hN.budget_pos hβ] with s h1 h2 h3 h4
  exact ⟨h1.mono fun t ht => ht.2, fun β x h => (h2.2 β x h).1,
    fun β h => (h3 tendsto_id β h).2, fun y hy z hz =>
      (h4 id (fun _ => 0) y 0 z tendsto_id tendsto_const_nhds hy hz).2 rfl⟩

/-- **Lemma EC.6 applies** in the same market, at `β^γ = β = 1`, where the only bidder's value is
the subgradient: [the second moment of the value is estimated consistently](goal). -/
theorem average_subgradient_witness :
    let w : Unit → Bool → ℝ := fun _ x => if x then 3 / 2 else 1 / 2
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairCoin)
      (fun (t : ℕ) s => (t : ℝ)⁻¹ * ∑ τ : Fin t, w () (s τ) * w () (s τ)) atTop
      fun _ => ∫ ξ, topBidGrad (fun _ => 1) (w · ξ) () * topBidGrad (fun _ => 1) (w · ξ) ()
        ∂fairCoin := by
  intro w
  have hv : IsBoundedValuation w (3 / 2) :=
    ⟨fun _ => .of_discrete, fun _ x => by cases x <;> norm_num [w],
      fun _ x => by cases x <;> norm_num [w]⟩
  have hd : DifferentiableAt ℝ (dualObjective fairCoin w fun _ => 1) fun _ => 1 :=
    (differentiableAt_dualObjective_iff fun _ => one_pos).mpr
      ((oneBuyer_SMO (w := w ()) fun _ => 1).differentiableAt two_ne_zero)
  have h0 : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairCoin)
      (fun (_ : ℕ) (_ : ℕ → Bool) (_ : Unit) => (1 : ℝ)) atTop fun _ _ => 1 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [hε.not_ge]
  refine (average_subgradient (b := fun _ => 1) (g := fun t s τ i => w i (s τ))
    isIIDSample_infinitePi hv (fun _ => one_pos) hd h0 fun t => .of_forall fun s τ β' => ?_).2 () ()
  simp only [oneBuyer_topBid, Fintype.sum_unique]
  exact (by ring : _ = _).le

/-- **The A/B test of Section 4.4 with a treatment effect of zero.** One buyer has budget `2` and
values every item at `1` in both arms, and items are treated with probability `π`. Then the effect
is `0` and [the printed estimator converges to `2 π - 1` almost surely, and the repaired one to
`0`](goal). -/
theorem budgetSplit_witness {π : ℝ} (h0 : 0 < π) (h1 : π < 1) {ν : Measure Bool}
    [IsProbabilityMeasure ν] (hν : ν.real {true} = π) :
    let v : Unit → Unit → ℝ := fun _ _ => 1
    let P := (Measure.infinitePi fun _ : ℕ => ν).prod
      ((Measure.infinitePi fun _ : ℕ => Measure.dirac ()).prod
        (Measure.infinitePi fun _ : ℕ => Measure.dirac ()))
    ∀ᵐ ω ∂P, ∀ (β : Bool → ℕ → Unit → ℝ)
      (p : (w : Bool) → (t : ℕ) → Fin (armCount (fun τ ω => ω.1 τ) w t ω) → ℝ),
      (∀ w, ∀ᶠ t in atTop, ∃ x, IsObservedFPPE (fun _ => armShare π w * 2)
        (sampleValue v fun _ => ()) (armShare π w / armCount (fun τ ω => ω.1 τ) w t ω) (β w t)
          (p w t) x) →
      Tendsto (fun t => π / armCount (fun τ ω => ω.1 τ) true t ω * ∑ k, p true t k -
        (1 - π) / armCount (fun τ ω => ω.1 τ) false t ω * ∑ k, p false t k) atTop
          (𝓝 (2 * π - 1)) ∧
      Tendsto (fun t => (π / armCount (fun τ ω => ω.1 τ) true t ω * ∑ k, p true t k) / π -
        ((1 - π) / armCount (fun τ ω => ω.1 τ) false t ω * ∑ k, p false t k) / (1 - π)) atTop
          (𝓝 0) := by
  intro v P
  have hF : IsLimitFPPE (Measure.dirac ()) v (fun _ => 2) 1 fun _ _ => 1 :=
    oneBuyer_isLimitFPPE (by simp)
  have e : meanTopBid (Measure.dirac ()) v 1 = 1 := by
    rw [oneBuyer_meanTopBid]; simp
  have key := (isBudgetSplitSample_prod (μ := Measure.dirac ()) h0 h1 hν).ae_tendsto_estimators
    (v := fun _ => v) (b := fun _ => 2) (β := fun _ => 1) (x := fun _ _ _ => 1)
    (fun _ => unitValue_bounded) (fun _ => two_pos) fun _ => hF
  filter_upwards [key] with ω hω β p hp
  have := hω β p hp
  rw [e] at this
  convert this using 3 <;> ring

end ExperimentLib.LiaoKroerInference
