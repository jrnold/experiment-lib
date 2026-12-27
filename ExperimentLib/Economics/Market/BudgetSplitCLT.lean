module

public import ExperimentLib.Economics.Market.MarketCLT
public import ExperimentLib.Economics.Market.RandomizedBudgetSplit
public import ExperimentLib.Statistics.Asymptotics.RandomArms

/-!
# Limit laws for budget splitting with item randomization

The arms of a budget-split experiment are sampled markets of random sizes. Their multipliers and
their revenues, divided by each arm's share of the budget, are asymptotically linear in the arm's
items, so the difference in revenue is asymptotically normal.

## Main definitions

* `IsBudgetSplitOutcome`: the equilibria of the two arms.
* `armRevenue`: the observed revenue of an arm, supply times the sum of prices.
* `linearPacing`: the linear approximation of the multipliers at a given number of items.

## Main results

* `tendstoInMeasure_linearPacing_arm`, `tendstoInMeasure_linearPacing_floor`: Lemma EC.24.
* `IsBudgetSplitOutcome.tendstoInDistribution_effect`: Theorem 14, for the rescaled estimator.
* `IsBudgetSplitOutcome.not_boundedInProbability_printed`: the unscaled estimator.
* `IsBudgetSplitOutcome.tendsto_coverage_effect`: Equation (29), corrected.
* `IsBudgetSplitOutcome.tendsto_coverage_printed`: the printed half-width of Equation (29) around
  the corrected estimator.
* `IsBudgetSplitOutcome.tendsto_coverage_printed_center`: Equation (29), exactly as printed.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.4.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {π : ℝ} {D : ℕ → Ω → Bool} {θ : Bool → ℕ → Ω → Θ}

/-! ### Arm sizes -/

theorem measurable_armCount (hD : ∀ τ, Measurable (D τ)) (w : Bool) (t : ℕ) :
    Measurable (armCount D w t) := by
  have e : armCount D w t = fun ω => ∑ τ ∈ range t, if D τ ω = w then 1 else 0 := by
    funext ω; rw [armCount, card_filter]
  rw [e]
  exact Finset.measurable_fun_sum _ fun τ _ =>
    Measurable.ite (hD τ (measurableSet_singleton w)) measurable_const measurable_const

namespace IsBudgetSplitSample

/-- [Arm sizes are independent of the items](goal). -/
theorem indepFun_armCount (h : IsBudgetSplitSample P μ π D θ) (w : Bool) (t : ℕ) :
    IndepFun (armCount D w t) (fun ω k => θ w k ω) P := by
  have h1 : Measurable fun d : ℕ → Bool => armCount (fun τ d => d τ) w t d :=
    measurable_armCount (fun τ => measurable_pi_apply τ) w t
  have h2 : Measurable fun q : (ℕ → Θ) × (ℕ → Θ) => if w = true then q.1 else q.2 := by
    cases w
    · simpa using measurable_snd
    · simpa using measurable_fst
  have h3 := h.assign_items_indep.comp h1 h2
  have e : (fun ω k => θ w k ω) = (fun q : (ℕ → Θ) × (ℕ → Θ) => if w = true then q.1 else q.2) ∘
      fun ω => ((fun k => θ true k ω), fun k => θ false k ω) := by
    funext ω; cases w <;> simp
  rw [e]
  exact h3

/-- [The share of items in arm `w` converges in probability](goal). -/
theorem tendstoInMeasure_armCount_div (h : IsBudgetSplitSample P μ π D θ) (w : Bool) :
    TendstoInMeasure P (fun (t : ℕ) ω => (armCount D w t ω : ℝ) / t) atTop
      fun _ => armShare π w := by
  have := h.isProbabilityMeasure
  refine tendstoInMeasure_of_tendsto_ae (fun t => ?_) (h.ae_tendsto_armCount_div w)
  exact ((measurable_from_nat.comp (measurable_armCount h.assign_measurable w t)).div_const
    _).aestronglyMeasurable

/-- **Consistency carries over to an arm.** If [`S n → s` in probability](hyp:hS) as the number of
items grows, where [`S n` is a measurable function of the items of arm `w`](hyp:hm), then [`S`
evaluated at the random size of the arm converges to `s`](goal). -/
theorem tendstoInMeasure_arm (h : IsBudgetSplitSample P μ π D θ) (w : Bool) {S : ℕ → Ω → ℝ} {s : ℝ}
    (hm : ∀ n, ∃ F : (ℕ → Θ) → ℝ, Measurable F ∧ S n =ᵐ[P] F ∘ fun ω k => θ w k ω)
    (hS : TendstoInMeasure P S atTop fun _ => s) :
    TendstoInMeasure P (fun t ω => S (armCount D w t ω) ω) atTop fun _ => s :=
  have := h.isProbabilityMeasure
  tendstoInMeasure_randomIndex hm hS (measurable_armCount h.assign_measurable w)
    (h.indepFun_armCount w) (tendsto_prob_le_of_div (armShare_pos h.share_pos h.share_lt_one w)
      (h.tendstoInMeasure_armCount_div w))

end IsBudgetSplitSample

variable [Fintype ι] [Nonempty ι] {v : Bool → ι → Θ → ℝ} {V : ℝ} {b : ι → ℝ}
  {β : Bool → ι → ℝ} {x : Bool → ι → Θ → ℝ} {β' : Bool → ℕ → Ω → ι → ℝ}
  {p : (w : Bool) → (t : ℕ) → (ω : Ω) → Fin (armCount D w t ω) → ℝ}
  {x' : (w : Bool) → (t : ℕ) → (ω : Ω) → ι → Fin (armCount D w t ω) → ℝ}

/-! ### The experiment -/

omit [Nonempty ι] in
/-- **The equilibria of the two arms.** [For every horizon `t`, almost surely, each arm that holds
an item is in a first-price pacing equilibrium with budgets `r b` and supply `r / N` per
item](goal), where `r` is the arm's share and `N` its number of items. -/
def IsBudgetSplitOutcome (P : Measure Ω) (v : Bool → ι → Θ → ℝ) (b : ι → ℝ) (π : ℝ)
    (D : ℕ → Ω → Bool) (θ : Bool → ℕ → Ω → Θ) (β' : Bool → ℕ → Ω → ι → ℝ)
    (p : (w : Bool) → (t : ℕ) → (ω : Ω) → Fin (armCount D w t ω) → ℝ)
    (x' : (w : Bool) → (t : ℕ) → (ω : Ω) → ι → Fin (armCount D w t ω) → ℝ) : Prop :=
  ∀ w t, ∀ᵐ ω ∂P, armCount D w t ω ≠ 0 → IsObservedFPPE (fun i => armShare π w * b i)
    (sampleValue (v w) fun k => θ w k ω) (armShare π w / armCount D w t ω) (β' w t ω) (p w t ω)
      (x' w t ω)

/-- The [observed revenue of an arm](goal), `REV^γ(w)`: its supply per item times the sum of its
prices. -/
noncomputable def armRevenue (π : ℝ) (D : ℕ → Ω → Bool)
    (p : (w : Bool) → (t : ℕ) → (ω : Ω) → Fin (armCount D w t ω) → ℝ) (w : Bool) (t : ℕ)
    (ω : Ω) : ℝ :=
  armShare π w / armCount D w t ω * ∑ k, p w t ω k

/-- [Equilibrium multipliers of the first `n` items can be chosen as a measurable function of the
sequence of items](goal). -/
theorem exists_measurable_pacing_seq {v : ι → Θ → ℝ} (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) : ∃ B : ℕ → (ℕ → Θ) → ι → ℝ, (∀ n, Measurable (B n)) ∧
      ∀ n ≠ 0, ∀ s, ∃ x, IsLimitFPPE (sampleSupply n) (sampleValue v (firstItems s n)) b (B n s)
        x := by
  have h1 : ∀ n : ℕ, ∃ B : (ℕ → Θ) → ι → ℝ, Measurable B ∧ (n ≠ 0 → ∀ s, ∃ x,
      IsLimitFPPE (sampleSupply n) (sampleValue v (firstItems s n)) b (B s) x) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd rfl h⟩
    · have : NeZero n := ⟨hn⟩
      obtain ⟨B, hB, hB'⟩ := exists_measurable_pacing (b := b) hv hb n
      have hf : Measurable fun s : ℕ → Θ => firstItems s n :=
        Measurable.of_eval fun τ => measurable_pi_apply _
      exact ⟨fun s => B (firstItems s n), hB.comp hf, fun _ s => hB' _⟩
  choose B hB hB' using h1
  exact ⟨B, hB, hB'⟩

/-- [When arm `w` is in equilibrium](hyp:h'), [it has the multipliers of its unsplit market, and its
revenue divided by its share is the average highest bid](goal). -/
theorem arm_ae_eq (hD : IsBudgetSplitSample P μ π D θ) {w : Bool}
    (hv : IsBoundedValuation (v w) V) (hb : ∀ i, 0 < b i)
    (h' : ∀ t, ∀ᵐ ω ∂P, armCount D w t ω ≠ 0 → IsObservedFPPE (fun i => armShare π w * b i)
      (sampleValue (v w) fun k => θ w k ω) (armShare π w / armCount D w t ω) (β' w t ω) (p w t ω)
        (x' w t ω)) {B : ℕ → (ℕ → Θ) → ι → ℝ}
    (hB : ∀ n ≠ 0, ∀ s, ∃ x, IsLimitFPPE (sampleSupply n) (sampleValue (v w) (firstItems s n)) b
      (B n s) x) (t : ℕ) :
    ∀ᵐ ω ∂P, (armCount D w t ω ≠ 0 → β' w t ω = B (armCount D w t ω) (θ w · ω)) ∧
      armRevenue π D p w t ω / armShare π w = meanTopBid (sampleSupply (armCount D w t ω))
        (sampleValue (v w) (firstItems (θ w · ω) (armCount D w t ω)))
          (B (armCount D w t ω) (θ w · ω)) := by
  have hr := armShare_pos hD.share_pos hD.share_lt_one w
  filter_upwards [h' t] with ω hω
  by_cases h0 : armCount D w t ω = 0
  · refine ⟨fun h => absurd h0 h, ?_⟩
    have e : (armCount D w t ω : ℝ) = 0 := by rw [h0, Nat.cast_zero]
    rw [armRevenue, meanTopBid, integral_sampleSupply, e, div_zero, zero_mul, zero_div, inv_zero,
      zero_mul]
  · obtain ⟨h1, h2⟩ := (hω h0).arm hr h0
    obtain ⟨y, h3⟩ := hB _ h0 (θ w · ω)
    have h4 : β' w t ω = B (armCount D w t ω) (θ w · ω) :=
      h3.beta_unique (hv.sample _) hb h1
    refine ⟨fun _ => h4, ?_⟩
    rw [armRevenue, h2, mul_div_cancel_left₀ _ hr.ne', ← h4]
    rfl

section Limits

variable [DecidableEq ι]

/-- The [linear approximation `β + (1/k) ∑_{τ < k} D_β(θ^τ)`](goal) of the multipliers after `k`
items. -/
noncomputable def linearPacing (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (s : ℕ → Θ) (k : ℕ) :
    ι → ℝ := fun i => β i + (k : ℝ)⁻¹ * ∑ τ ∈ range k, influence μ v b β (pacedBuyers β) (s τ) i

/-- **Lemma EC.24 of Liao and Kroer, first part.** Let [the limit market of arm `w` be in
equilibrium](hyp:h) with [a `C²` mean highest bid (SMO)](hyp:hc) and [budget left over for every
unpaced buyer (SCS)](hyp:hs), and let [arm `w` be in equilibrium almost surely whenever it holds an
item](hyp:h'). Then [`√t (β^γ(w) - β^{lin, N}) → 0` in probability](goal), where `N` is the random
number of items of the arm. Nothing is assumed about the values or equilibria of the other arm. -/
theorem tendstoInMeasure_linearPacing_arm (hD : IsBudgetSplitSample P μ π D θ) {w : Bool}
    (hv : IsBoundedValuation (v w) V) (hb : ∀ i, 0 < b i)
    (h : IsLimitFPPE μ (v w) b (β w) (x w)) (hc : ContDiffAt ℝ 2 (meanTopBid μ (v w)) (β w))
    (hs : ∀ i, β w i = 1 → 0 < meanLeftover μ (v w) b (β w) (x w) i)
    (h' : ∀ t, ∀ᵐ ω ∂P, armCount D w t ω ≠ 0 → IsObservedFPPE (fun i => armShare π w * b i)
      (sampleValue (v w) fun k => θ w k ω) (armShare π w / armCount D w t ω) (β' w t ω) (p w t ω)
        (x' w t ω)) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) • (β' w t ω -
      linearPacing μ (v w) b (β w) (θ w · ω) (armCount D w t ω))) atTop fun _ => 0 := by
  have := hD.isProbabilityMeasure
  have hr := armShare_pos hD.share_pos hD.share_lt_one w
  obtain ⟨B, hBm, hB⟩ := exists_measurable_pacing_seq hv hb
  have hB' := hB
  choose! X hX using hB'
  have hlin := h.isAsymptoticallyLinear (hD.items w) hv hb hc hs
    (β' := fun n ω => B n (θ w · ω)) (x' := fun n ω => X n (θ w · ω))
    fun n hn => .of_forall fun ω => hX n hn _
  have hinf := measurable_influence (μ := μ) hv b (β w) (pacedBuyers (β w))
  refine tendstoInMeasure_pi_iff.mpr fun i => ?_
  have hi : IsAsymptoticallyLinear P (fun n ω => B n (θ w · ω) i) (β w i) fun τ ω =>
      influence μ (v w) b (β w) (pacedBuyers (β w)) (θ w τ ω) i := by
    refine (tendstoInMeasure_pi_iff.mp hlin i).congr_left fun t => .of_forall fun ω => ?_
    simp [Finset.sum_apply]
  have key := tendstoInMeasure_linear_randomIndex (Y := fun ω k => θ w k ω) hi
    (fun n => ⟨fun s => B n s i, (measurable_pi_apply i).comp (hBm n), .rfl⟩)
    (fun k => ⟨fun s => influence μ (v w) b (β w) (pacedBuyers (β w)) (s k) i,
      (measurable_pi_apply i).comp (hinf.comp (measurable_pi_apply k)), rfl⟩)
    (measurable_armCount hD.assign_measurable w) (hD.indepFun_armCount w) hr
    (hD.tendstoInMeasure_armCount_div w)
  refine tendstoInMeasure_congr_of_tendsto_measure key ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_prob_le_of_div hr (hD.tendstoInMeasure_armCount_div w) 0) (fun _ => bot_le) fun t => ?_
  refine measure_mono_ae ?_
  filter_upwards [arm_ae_eq hD hv hb h' hB t] with ω hω h1
  by_contra h2
  have h3 : armCount D w t ω ≠ 0 := fun h4 => h2 (le_of_eq h4)
  refine h1 ?_
  simp only [hω.1 h3, Pi.smul_apply, Pi.sub_apply, linearPacing, smul_eq_mul]

variable (hD : IsBudgetSplitSample P μ π D θ) (hv : ∀ w, IsBoundedValuation (v w) V)
  (hb : ∀ i, 0 < b i) (h : ∀ w, IsLimitFPPE μ (v w) b (β w) (x w))
  (hc : ∀ w, ContDiffAt ℝ 2 (meanTopBid μ (v w)) (β w))
  (hs : ∀ w i, β w i = 1 → 0 < meanLeftover μ (v w) b (β w) (x w) i)
  (h' : IsBudgetSplitOutcome P v b π D θ β' p x')

include hD hv hb h hc hs h'

omit hb h hc hs h' [Nonempty ι] in
/-- **Lemma EC.24 of Liao and Kroer, second part.** [The linear approximations at the random arm
size and at `⌊π t⌋` (for the treated arm; `⌊(1 - π) t⌋` for the control arm) differ by
`o_P(1/√t)`](goal). -/
theorem tendstoInMeasure_linearPacing_floor [Nonempty ι] (w : Bool) (b β : ι → ℝ) :
    TendstoInMeasure P (fun (t : ℕ) ω => √(t : ℝ) •
      (linearPacing μ (v w) b β (θ w · ω) (armCount D w t ω) -
        linearPacing μ (v w) b β (θ w · ω) ⌊armShare π w * t⌋₊)) atTop fun _ => 0 := by
  have := hD.isProbabilityMeasure
  have := (hD.items w).isProbabilityMeasure'
  have hr := armShare_pos hD.share_pos hD.share_lt_one w
  have hinf := measurable_influence (μ := μ) (hv w) b β (pacedBuyers β)
  refine tendstoInMeasure_pi_iff.mpr fun i => ?_
  have hfi := (measurable_pi_apply i).comp hinf
  have hL : MemLp (fun ω => influence μ (v w) b β (pacedBuyers β) (θ w 0 ω) i) 2 P :=
    (hD.items w).memLp_comp (memLp_influence (hv w) b β _ i)
  have key := tendstoInMeasure_mean_randomIndex (Y := fun ω k => θ w k ω)
    (X := fun k ω => influence μ (v w) b β (pacedBuyers β) (θ w k ω) i) hL
    ((hD.items w).indep.comp (fun _ ξ => influence μ (v w) b β (pacedBuyers β) ξ i)
      fun _ => hfi) ((hD.items w).identDistrib hfi)
    (((hD.items w).integral_comp hfi 0).trans (integral_influence (hv w) b β _ i))
    (fun k => ⟨fun s => influence μ (v w) b β (pacedBuyers β) (s k) i,
      hfi.comp (measurable_pi_apply k), rfl⟩)
    (measurable_armCount hD.assign_measurable w) (hD.indepFun_armCount w) hr
    (hD.tendstoInMeasure_armCount_div w) (m := fun t => ⌊armShare π w * t⌋₊)
    ((tendsto_nat_floor_mul_div_atTop hr.le).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine key.congr_left fun t => .of_forall fun ω => ?_
  simp only [Pi.smul_apply, Pi.sub_apply, linearPacing, smul_eq_mul]
  ring

/-- **The revenue of an arm.** [The observed revenue divided by the arm's share is an asymptotically
linear function of the arm's items, evaluated at the random number of items](goal). -/
theorem IsBudgetSplitOutcome.exists_armEstimator (w : Bool) :
    ∃ A : ℕ → (ℕ → Θ) → ℝ, (∀ n, Measurable (A n)) ∧
      IsAsymptoticallyLinear P (fun n ω => A n (θ w · ω)) (meanTopBid μ (v w) (β w))
        (fun k ω => revenueInfluence μ (v w) b (β w) (pacedBuyers (β w)) (θ w k ω)) ∧
      ∀ t, ∀ᵐ ω ∂P, armRevenue π D p w t ω / armShare π w = A (armCount D w t ω) (θ w · ω) := by
  obtain ⟨B, hBm, hB⟩ := exists_measurable_pacing_seq (hv w) hb
  have hB' := hB
  choose! X hX using hB'
  refine ⟨fun n s => meanTopBid (sampleSupply n) (sampleValue (v w) (firstItems s n)) (B n s),
    fun n => ?_, (h w).isAsymptoticallyLinear_revenue (hD.items w) (hv w) hb (hc w) (hs w)
      (β' := fun n ω => B n (θ w · ω)) (x' := fun n ω => X n (θ w · ω))
      fun n hn => .of_forall fun ω => hX n hn _, fun t =>
        (arm_ae_eq hD (hv w) hb (h' w) hB t).mono fun ω hω => hω.2⟩
  have e : ∀ s : ℕ → Θ, meanTopBid (sampleSupply n) (sampleValue (v w) (firstItems s n)) (B n s) =
      (n : ℝ)⁻¹ * ∑ τ : Fin n, univ.sup' univ_nonempty fun i => B n s i * v w i (s τ) := fun s => by
    simp only [meanTopBid]; rw [integral_sampleSupply]; rfl
  simp only [e]
  refine (Finset.measurable_fun_sum _ fun τ _ => ?_).const_mul _
  have e2 : (fun s : ℕ → Θ => univ.sup' univ_nonempty fun i => B n s i * v w i (s τ)) =
      univ.sup' univ_nonempty fun i s => B n s i * v w i (s τ) := by
    funext s; rw [Finset.sup'_apply]
  rw [e2]
  exact Finset.measurable_sup' _ fun i _ => ((measurable_pi_apply i).comp (hBm n)).mul
    (((hv w).measurable i).comp (measurable_pi_apply _))

/-- [Each arm's revenue, divided by its share, is consistent for the revenue of its unsplit
market](goal). -/
theorem IsBudgetSplitOutcome.tendstoInMeasure_armRevenue (w : Bool) :
    TendstoInMeasure P (fun t ω => armRevenue π D p w t ω / armShare π w) atTop fun _ =>
      meanTopBid μ (v w) (β w) := by
  have := hD.isProbabilityMeasure
  have := (hD.items w).isProbabilityMeasure'
  obtain ⟨A, hA, hlin, hAe⟩ := h'.exists_armEstimator hD hv hb h hc hs w
  have hY : Measurable fun ω k => θ w k ω := Measurable.of_eval fun k => (hD.items w).measurable k
  have h1 := (hD.items w).tendstoInDistribution hlin (fun n _ => ((hA n).comp hY).aemeasurable)
    (measurable_revenueInfluence (hv w) b (β w) _) (memLp_revenueInfluence (hv w) b (β w) _)
    (integral_revenueInfluence (hv w) b (β w) _)
  have h2 := tendstoInMeasure_of_boundedInProbability (P := P) (E := ℝ)
    (BoundedInProbability.of_tendstoInDistribution h1)
  refine (hD.tendstoInMeasure_arm w (fun n => ⟨A n, hA n, .rfl⟩) h2).congr_left
    fun t => (hAe t).mono fun ω hω => hω.symm

/-- **Theorem 14 of Liao and Kroer, corrected.** Let [items and budgets be split at random](hyp:hD),
and let [the limit market of each arm be in equilibrium](hyp:h) with [a `C²` mean highest bid
(SMO)](hyp:hc) and [budget left over for every unpaced buyer (SCS)](hyp:hs). For [the equilibria of
the arms](hyp:h'), [`√t (REV^γ(1) / π - REV^γ(0) / (1 - π) - τ_REV) ⇒ N(0, σ²_REV(1) / π +
σ²_REV(0) / (1 - π))`](goal). The paper omits the division by `π` and `1 - π`. -/
theorem IsBudgetSplitOutcome.tendstoInDistribution_effect :
    have := hD.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) *
      (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) -
        (meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false)))) atTop id (fun _ => P)
      (gaussianReal 0 (revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
        revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π)).toNNReal) := by
  have := hD.isProbabilityMeasure
  have := (hD.items true).isProbabilityMeasure'
  choose A hA hlin hAe using h'.exists_armEstimator hD hv hb h hc hs
  have hinf := fun w => measurable_revenueInfluence (μ := μ) (hv w) b (β w) (pacedBuyers (β w))
  have hL := fun w => (hD.items w).memLp_comp
    (memLp_revenueInfluence (hv w) b (β w) (pacedBuyers (β w)))
  have h0 : ∀ w, ∫ ω, revenueInfluence μ (v w) b (β w) (pacedBuyers (β w)) (θ w 0 ω) ∂P = 0 :=
    fun w => ((hD.items w).integral_comp (hinf w) 0).trans
      (integral_revenueInfluence (hv w) b (β w) _)
  have key := tendstoInDistribution_arms (P := P) (r := armShare π) (N := armCount D)
    (Y := fun w ω k => θ w k ω) hlin (fun w n => ⟨A w n, hA w n, .rfl⟩)
    (fun w k => ⟨fun s => revenueInfluence μ (v w) b (β w) (pacedBuyers (β w)) (s k),
      (hinf w).comp (measurable_pi_apply k), rfl⟩)
    (fun w => Measurable.of_eval fun k => (hD.items w).measurable k) hL
    (fun w => (hD.items w).indep.comp (fun _ => revenueInfluence μ (v w) b (β w)
      (pacedBuyers (β w))) fun _ => hinf w) (fun w => (hD.items w).identDistrib (hinf w)) h0
    hD.arms_indep (measurable_armCount hD.assign_measurable) hD.indepFun_armCount
    (armShare_pos hD.share_pos hD.share_lt_one) hD.tendstoInMeasure_armCount_div
  have hvar : ∀ w, Var[fun ω => revenueInfluence μ (v w) b (β w) (pacedBuyers (β w)) (θ w 0 ω);
      P] = revenueVar μ (v w) b (β w) (pacedBuyers (β w)) := fun w => by
    rw [variance_of_integral_eq_zero (hL w).aemeasurable (h0 w)]
    exact (hD.items w).integral_comp ((hinf w).pow_const 2) 0
  rw [hvar, hvar] at key
  simp only [armShare, ite_true, Bool.false_eq_true, ite_false] at key
  refine key.congr (fun t => ?_) .rfl
  filter_upwards [hAe true t, hAe false t] with ω e1 e2
  simp only [armShare, ite_true, Bool.false_eq_true, ite_false] at e1 e2
  rw [e1, e2]

/-- [The rescaled difference in revenue is consistent for the effect](goal). -/
theorem IsBudgetSplitOutcome.tendstoInMeasure_effect :
    TendstoInMeasure P (fun (t : ℕ) ω => armRevenue π D p true t ω / π -
      armRevenue π D p false t ω / (1 - π)) atTop fun _ =>
        meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) := by
  have := hD.isProbabilityMeasure
  refine tendstoInMeasure_of_boundedInProbability ?_
  exact BoundedInProbability.of_tendstoInDistribution
    (h'.tendstoInDistribution_effect hD hv hb h hc hs)

/-- **Equation (29) of Liao and Kroer, corrected.** Let [`σ̂²(w)` be consistent for the variance of
revenue in arm `w`](hyp:hvar), with [a positive combined variance](hyp:hpos). For [the `1 - α/2`
standard normal quantile `z`](hyp:hα,hz), [the interval with half-width
`z √((σ̂²(1) / π + σ̂²(0) / (1 - π)) / t)` around the rescaled difference covers the effect with
probability tending to `1 - α`](goal). -/
theorem IsBudgetSplitOutcome.tendsto_coverage_effect
    (hpos : 0 < revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π))
    {vhat : Bool → ℕ → Ω → ℝ} (hvar : ∀ w, TendstoInMeasure P (vhat w) atTop
      fun _ => revenueVar μ (v w) b (β w) (pacedBuyers (β w)))
    {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) -
          z * √(vhat true t ω / π + vhat false t ω / (1 - π)) / √t)
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) +
          z * √(vhat true t ω / π + vhat false t ω / (1 - π)) / √t)}) atTop (𝓝 (1 - α)) := by
  have := hD.isProbabilityMeasure
  have e := Real.sq_sqrt hpos.le
  refine tendsto_coverage (Real.sqrt_pos.mpr hpos) ?_ ?_ hα hz
  · rw [e]; exact h'.tendstoInDistribution_effect hD hv hb h hc hs
  · rw [e]
    exact tendstoInMeasure_add
      (tendstoInMeasure_comp (hvar true) (g := fun y => y / π) (by fun_prop))
      (tendstoInMeasure_comp (hvar false) (g := fun y => y / (1 - π)) (by fun_prop))

/-- **Equation (29) of Liao and Kroer, the printed half-width around the corrected estimator.** The
printed half-width `z (σ̂²(1) / π + σ̂²(0)
/ (1 - π))` has neither the square root nor the factor `1/√t`. For [a positive combined
variance](hyp:hpos) and [`z > 0`](hyp:hz) [the interval centered at `REV^γ(1) / π - REV^γ(0) / (1 -
π)` covers the effect with probability tending to one](goal), whatever the level. The paper centers
the interval at `REV^γ(1) - REV^γ(0)`; see
`IsBudgetSplitOutcome.tendsto_coverage_printed_center`. -/
theorem IsBudgetSplitOutcome.tendsto_coverage_printed
    (hpos : 0 < revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π))
    {vhat : Bool → ℕ → Ω → ℝ} (hvar : ∀ w, TendstoInMeasure P (vhat w) atTop
      fun _ => revenueVar μ (v w) b (β w) (pacedBuyers (β w))) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) -
          z * (vhat true t ω / π + vhat false t ω / (1 - π)))
        (armRevenue π D p true t ω / π - armRevenue π D p false t ω / (1 - π) +
          z * (vhat true t ω / π + vhat false t ω / (1 - π)))}) atTop (𝓝 1) := by
  have := hD.isProbabilityMeasure
  refine tendsto_coverage_of_halfWidth_pos (mul_pos hz hpos)
    (h'.tendstoInMeasure_effect hD hv hb h hc hs) ?_
  have h1 := tendstoInMeasure_add
    (tendstoInMeasure_comp (hvar true) (g := fun y => y / π) (by fun_prop))
    (tendstoInMeasure_comp (hvar false) (g := fun y => y / (1 - π)) (by fun_prop))
  exact tendstoInMeasure_comp h1 (g := fun y => z * y) (by fun_prop)

/-- [The unscaled difference in revenue converges to `π REV(1) - (1 - π) REV(0)`](goal). -/
theorem IsBudgetSplitOutcome.tendstoInMeasure_unscaled :
    TendstoInMeasure P (fun (t : ℕ) ω => armRevenue π D p true t ω - armRevenue π D p false t ω)
      atTop fun _ => π * meanTopBid μ (v true) (β true) -
        (1 - π) * meanTopBid μ (v false) (β false) := by
  have h2 := fun w => tendstoInMeasure_comp (h'.tendstoInMeasure_armRevenue hD hv hb h hc hs w)
    (g := fun y => armShare π w * y) (by fun_prop)
  have h3 := tendstoInMeasure_sub (h2 true) (h2 false)
  simp only [mul_div_cancel₀ _ (armShare_pos hD.share_pos hD.share_lt_one _).ne'] at h3
  simpa only [armShare, ite_true, Bool.false_eq_true, ite_false] using h3

/-- **Equation (29) of Liao and Kroer, exactly as printed**: center `REV^γ(1) - REV^γ(0)` and
half-width `z (σ̂²(1) / π + σ̂²(0) / (1 - π))`. The center converges to `π REV(1) - (1 - π) REV(0)`
and the half-width to a constant. So [the coverage of the effect tends to one if the asymptotic bias
of the center is smaller than the limit half-width](goal:1), and [to zero if it is
larger](goal:2). -/
theorem IsBudgetSplitOutcome.tendsto_coverage_printed_center {vhat : Bool → ℕ → Ω → ℝ}
    (hvar : ∀ w, TendstoInMeasure P (vhat w) atTop
      fun _ => revenueVar μ (v w) b (β w) (pacedBuyers (β w))) (z : ℝ) :
    let bias := |π * meanTopBid μ (v true) (β true) - (1 - π) * meanTopBid μ (v false) (β false) -
      (meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false))|
    let halfWidth := z * (revenueVar μ (v true) b (β true) (pacedBuyers (β true)) / π +
      revenueVar μ (v false) b (β false) (pacedBuyers (β false)) / (1 - π))
    let coverage := fun t : ℕ => P.real {ω |
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false) ∈ Set.Icc
        (armRevenue π D p true t ω - armRevenue π D p false t ω -
          z * (vhat true t ω / π + vhat false t ω / (1 - π)))
        (armRevenue π D p true t ω - armRevenue π D p false t ω +
          z * (vhat true t ω / π + vhat false t ω / (1 - π)))}
    (bias < halfWidth → Tendsto coverage atTop (𝓝 1)) ∧
      (halfWidth < bias → Tendsto coverage atTop (𝓝 0)) := by
  have := hD.isProbabilityMeasure
  have h1 := tendstoInMeasure_add
    (tendstoInMeasure_comp (hvar true) (g := fun y => y / π) (by fun_prop))
    (tendstoInMeasure_comp (hvar false) (g := fun y => y / (1 - π)) (by fun_prop))
  exact tendsto_coverage_of_tendstoInMeasure (h'.tendstoInMeasure_unscaled hD hv hb h hc hs)
    (tendstoInMeasure_comp h1 (g := fun y => z * y) (by fun_prop)) _

/-- **The estimator of Theorem 14 of Liao and Kroer, as printed.** The difference of the observed
arm revenues converges to `π REV(1) - (1 - π) REV(0)`. When [this is not the effect](hyp:hne), [the
centered estimator is not bounded in probability at the root-`t` scale](goal), so it has no limit
law. -/
theorem IsBudgetSplitOutcome.not_boundedInProbability_printed
    (hne : π * meanTopBid μ (v true) (β true) - (1 - π) * meanTopBid μ (v false) (β false) ≠
      meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false)) :
    ¬ BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (armRevenue π D p true t ω -
      armRevenue π D p false t ω -
        (meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false))) := by
  have := hD.isProbabilityMeasure
  intro hcon
  have h1 := tendstoInMeasure_of_boundedInProbability hcon
  have h4 := tendstoInMeasure_ae_unique (h'.tendstoInMeasure_unscaled hD hv hb h hc hs) h1
  obtain ⟨ω, hω⟩ := h4.exists
  exact hne hω

end Limits

end ExperimentLib.Economics
