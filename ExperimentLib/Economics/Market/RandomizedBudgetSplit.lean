module

public import ExperimentLib.Economics.Market.MarketScaling
public import ExperimentLib.Economics.Market.SampleLimit

/-!
# Budget splitting with item randomization

Each of `t` items goes to the treated market with probability `π` and to the control market
otherwise. Every budget is split in the same proportions, and an item in an arm with `t₁` items has
supply `π / t₁`. The treated arm then has the multipliers of the unsplit treated market and `π`
times its revenue, so the difference of arm revenues estimates `π REV(1) - (1 - π) REV(0)`; dividing
each arm's revenue by its share gives the treatment effect `REV(1) - REV(0)`.

## Main definitions

* `IsBudgetSplitSample`: the randomized design.
* `armCount`: the number of items in an arm.
* `armShare`: `π` for the treated arm and `1 - π` for the control arm.

## Main results

* `IsObservedFPPE.arm`: an arm is a rescaled sampled market.
* `IsBudgetSplitSample.ae_tendsto_armCount_div`: arm sizes follow the law of large numbers.
* `IsBudgetSplitSample.ae_tendsto_estimators`: the almost sure limits of the two estimators.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.4.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {π : ℝ} {D : ℕ → Ω → Bool} {θ : Bool → ℕ → Ω → Θ}

/-- [**Budget splitting with item randomization.**](goal) Item `τ` is treated when `D τ`, with
probability `π`, independently across items. The `k`-th item of arm `w` is `θ w k`; the items are
independent draws from `μ`, and the two arms and the assignments are independent. -/
structure IsBudgetSplitSample (P : Measure Ω) (μ : Measure Θ) (π : ℝ) (D : ℕ → Ω → Bool)
    (θ : Bool → ℕ → Ω → Θ) : Prop where
  share_pos : 0 < π
  share_lt_one : π < 1
  items : ∀ w, IsIIDSample P μ (θ w)
  assign_measurable : ∀ τ, Measurable (D τ)
  assign_indep : iIndepFun D P
  assign_prob : ∀ τ, P.real {ω | D τ ω = true} = π
  arms_indep : IndepFun (fun ω k => θ true k ω) (fun ω k => θ false k ω) P
  assign_items_indep : IndepFun (fun ω τ => D τ ω)
    (fun ω => ((fun k => θ true k ω), fun k => θ false k ω)) P

/-- The [number of the first `t` items that go to arm `w`](goal). -/
def armCount (D : ℕ → Ω → Bool) (w : Bool) (t : ℕ) (ω : Ω) : ℕ :=
  #{τ ∈ range t | D τ ω = w}

/-- The [share of budgets and items of arm `w`](goal): `π` if treated, `1 - π` otherwise. -/
def armShare (π : ℝ) (w : Bool) : ℝ := if w then π else 1 - π

theorem armShare_pos (h0 : 0 < π) (h1 : π < 1) (w : Bool) : 0 < armShare π w := by
  cases w <;> simp [armShare, h0, h1]

namespace IsBudgetSplitSample

theorem isProbabilityMeasure (h : IsBudgetSplitSample P μ π D θ) : IsProbabilityMeasure P :=
  h.assign_indep.isProbabilityMeasure

theorem assign_real (h : IsBudgetSplitSample P μ π D θ) (w : Bool) (τ : ℕ) :
    P.real {ω | D τ ω = w} = armShare π w := by
  have := h.isProbabilityMeasure
  cases w
  · have hm : MeasurableSet {ω | D τ ω = true} := h.assign_measurable τ (measurableSet_singleton _)
    have := probReal_compl_eq_one_sub (μ := P) hm
    rw [h.assign_prob] at this
    rw [armShare, ite_eq_right Bool.false_ne_true, ← this]
    congr 1
    ext ω
    simp
  · exact (h.assign_prob τ).trans (by simp [armShare])

/-- **Arm sizes.** [The share of items in arm `w` converges to its probability, almost
surely](goal). -/
theorem ae_tendsto_armCount_div (h : IsBudgetSplitSample P μ π D θ) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (armCount D w t ω : ℝ) / t) atTop (𝓝 (armShare π w)) := by
  have := h.isProbabilityMeasure
  set f : Bool → ℝ := fun d => if d = w then 1 else 0 with hf
  have hs : ∀ τ, MeasurableSet {ω | D τ ω = w} := fun τ =>
    h.assign_measurable τ (measurableSet_singleton _)
  have he : ∀ τ, (fun ω => f (D τ ω)) = {ω | D τ ω = w}.indicator 1 := fun τ => by
    funext ω; simp [hf, Set.indicator_apply]
  have hmean : ∀ τ, ∫ ω, f (D τ ω) ∂P = armShare π w := fun τ => by
    rw [he, integral_indicator_one (hs τ), h.assign_real]
  have hid : ∀ τ, IdentDistrib (D τ) (D 0) P P := fun τ => by
    refine ⟨(h.assign_measurable τ).aemeasurable, (h.assign_measurable 0).aemeasurable, ?_⟩
    refine Measure.ext_of_singleton fun d => ?_
    rw [Measure.map_apply (h.assign_measurable τ) (measurableSet_singleton _),
      Measure.map_apply (h.assign_measurable 0) (measurableSet_singleton _)]
    exact (measureReal_eq_measureReal_iff).mp
      ((h.assign_real d τ).trans (h.assign_real d 0).symm)
  have key := strong_law_ae_real (fun τ ω => f (D τ ω))
    (by
      rw [he]; exact (integrable_const (1 : ℝ)).indicator (hs 0))
    (fun σ τ hst => (h.assign_indep.indepFun hst).comp (φ := f) (ψ := f) .of_discrete .of_discrete)
    fun τ => (hid τ).comp (u := f) .of_discrete
  filter_upwards [key] with ω hω
  rw [hmean] at hω
  refine hω.congr fun t => ?_
  simp [armCount, hf, Finset.sum_boole]

/-- [Arm sizes tend to infinity almost surely](goal). -/
theorem ae_tendsto_armCount (h : IsBudgetSplitSample P μ π D θ) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun t => armCount D w t ω) atTop atTop := by
  filter_upwards [h.ae_tendsto_armCount_div w] with ω hω
  have h1 := hω.pos_mul_atTop (armShare_pos h.share_pos h.share_lt_one w)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_natCast_atTop_iff.mp (h1.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with t ht
  field_simp

end IsBudgetSplitSample

variable [Fintype ι] [Nonempty ι] {v : Bool → ι → Θ → ℝ} {V : ℝ} {b : ι → ℝ}

omit [MeasurableSpace Θ] in
/-- **An arm is a rescaled sampled market.** For [a positive share `r`](hyp:hr) and [an FPPE of an
arm with `T > 0` items of supply `r / T` and budgets `r b`](hyp:h), [the multipliers are those of
the sampled market with budgets `b`, and the revenue is `r` times as large](goal). -/
theorem IsObservedFPPE.arm {v : ι → Θ → ℝ} {r : ℝ} (hr : 0 < r) {T : ℕ} (hT : T ≠ 0)
    {s : Fin T → Θ} {β : ι → ℝ} {p : Fin T → ℝ} {x : ι → Fin T → ℝ}
    (h : IsObservedFPPE (fun i => r * b i) (sampleValue v s) (r / T) β p x) :
    IsLimitFPPE (sampleSupply T) (sampleValue v s) b β x ∧
      r / T * ∑ k, p k = r * meanTopBid (sampleSupply T) (sampleValue v s) β := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  obtain ⟨h1, h2⟩ := (isObservedFPPE_iff_isLimitFPPE (div_pos hr hT')).mp h
  have e : ENNReal.ofReal (r / T) • (Measure.count : Measure (Fin T)) =
      ENNReal.ofReal r • sampleSupply T := by
    rw [sampleSupply, smul_smul, ← ENNReal.ofReal_mul hr.le, mul_one_div]
  rw [e, isLimitFPPE_scale_iff hr] at h1
  refine ⟨h1, ?_⟩
  rw [meanTopBid, integral_sampleSupply, div_eq_mul_inv, mul_assoc]
  exact congrArg _ (congrArg _ (sum_congr rfl fun k _ => h2 k))

/-- **What the two revenue estimators converge to.** Let [items and budgets be split at
random](hyp:h), [values be bounded](hyp:hv), [budgets positive](hyp:hb), and [`(β w, x w)` be the
FPPE of the population under treatment `w`](hyp:hw). For almost every realization and any FPPEs of
the arms, with supplies `π / t₁` and `(1 - π) / t₀`, [the difference of arm revenues converges to `π
REV(1) - (1 - π) REV(0)`, and the difference after dividing each by its share converges to `REV(1) -
REV(0)`](goal). -/
theorem IsBudgetSplitSample.ae_tendsto_estimators (h : IsBudgetSplitSample P μ π D θ)
    (hv : ∀ w, IsBoundedValuation (v w) V) (hb : ∀ i, 0 < b i) {β : Bool → ι → ℝ}
    {x : Bool → ι → Θ → ℝ} (hw : ∀ w, IsLimitFPPE μ (v w) b (β w) (x w)) :
    ∀ᵐ ω ∂P, ∀ (β' : Bool → ℕ → ι → ℝ) (p : (w : Bool) → (t : ℕ) → Fin (armCount D w t ω) → ℝ),
      (∀ w, ∀ᶠ t in atTop, ∃ x', IsObservedFPPE (fun i => armShare π w * b i)
        (sampleValue (v w) fun k => θ w k ω) (armShare π w / armCount D w t ω) (β' w t) (p w t)
          x') →
      Tendsto (fun t => π / armCount D true t ω * ∑ k, p true t k -
          (1 - π) / armCount D false t ω * ∑ k, p false t k) atTop
        (𝓝 (π * meanTopBid μ (v true) (β true) - (1 - π) * meanTopBid μ (v false) (β false))) ∧
      Tendsto (fun t => (π / armCount D true t ω * ∑ k, p true t k) / π -
          ((1 - π) / armCount D false t ω * ∑ k, p false t k) / (1 - π)) atTop
        (𝓝 (meanTopBid μ (v true) (β true) - meanTopBid μ (v false) (β false))) := by
  have harm : ∀ w, ∀ᵐ ω ∂P, ∀ (β' : ℕ → ι → ℝ) (p : (t : ℕ) → Fin (armCount D w t ω) → ℝ),
      (∀ᶠ t in atTop, ∃ x', IsObservedFPPE (fun i => armShare π w * b i)
        (sampleValue (v w) fun k => θ w k ω) (armShare π w / armCount D w t ω) (β' t) (p t) x') →
      Tendsto (fun t => armShare π w / armCount D w t ω * ∑ k, p t k) atTop
        (𝓝 (armShare π w * meanTopBid μ (v w) (β w))) := by
    intro w
    filter_upwards [(hw w).ae_tendsto (h.items w) (hv w) hb, h.ae_tendsto_armCount w]
      with ω h1 h2 β' p h3
    have hr := armShare_pos h.share_pos h.share_lt_one w
    have h4 : ∀ᶠ t in atTop, (∃ x', IsLimitFPPE (sampleSupply (armCount D w t ω))
        (sampleValue (v w) (firstItems (θ w · ω) _)) b (β' t) x') ∧
        armShare π w / armCount D w t ω * ∑ k, p t k = armShare π w *
          meanTopBid (sampleSupply (armCount D w t ω))
            (sampleValue (v w) (firstItems (θ w · ω) _)) (β' t) := by
      filter_upwards [h3, h2.eventually (eventually_ne_atTop 0)] with t ⟨x', h5⟩ h6
      obtain ⟨h7, h8⟩ := h5.arm hr h6
      exact ⟨⟨x', h7⟩, h8⟩
    refine ((h1 h2 β' (h4.mono fun t ht => ht.1)).2.const_mul (armShare π w)).congr' ?_
    exact h4.mono fun t ht => ht.2.symm
  filter_upwards [harm true, harm false] with ω h1 h0 β' p hp
  have k1 := h1 (β' true) (p true) (hp true)
  have k0 := h0 (β' false) (p false) (hp false)
  simp only [armShare, ite_true, Bool.false_eq_true, ite_false] at k1 k0
  refine ⟨k1.sub k0, ?_⟩
  have e := (k1.div_const π).sub (k0.div_const (1 - π))
  rwa [mul_div_cancel_left₀ _ h.share_pos.ne',
    mul_div_cancel_left₀ _ (sub_pos.mpr h.share_lt_one).ne'] at e

end ExperimentLib.Economics
