module

public import ExperimentLib.Economics.Market.BidGap
public import ExperimentLib.Economics.Market.Observed
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fisher markets and first-price pacing equilibria on a measure space of items

Items are points `θ` of a measure space whose measure `μ` is the supply. Buyer `i` values item `θ`
at `v i θ`, a measurable function with values in `[0, V]`, and has budget `b i`. With a probability
measure `μ` this is the limit market of Liao and Kroer; with `σ` times the counting measure on a
finite set it is their observed market, so one proof serves both (`isObservedFPPE_iff_isLimitFPPE`).

In both the linear Fisher market and the first-price pacing market the multipliers `β` minimize the
dual objective `H(β) = ∫ max_i β i v i dμ - ∑ i, b i log β i`, over the positive orthant in the
first and over `(0, 1]ⁿ` in the second. The equilibrium allocation gives a subgradient of the first
term. All results here follow from that subgradient and the strict convexity of the second term.

## Main definitions

* `IsBoundedValuation`: measurable valuations with values in `[0, V]`.
* `meanTopBid`, `dualObjective`: `∫ max_i β i v i dμ`, and the dual objective `H`.
* `IsPricedAllocation`: an allocation to highest bidders that uses up every item with a price.
* `IsLimitFPPE`: the first-price pacing equilibrium.
* `IsLimitLFM`: the linear Fisher market equilibrium, by its first-order conditions.
* `meanUtility`, `meanSpend`, `meanLeftover`: `∫ x i v i`, `∫ x i p`, and `b i - ∫ x i p`.

## Main results

* `IsLimitFPPE.beta_pos`: with positive budgets the multipliers are positive.
* `IsLimitFPPE.utility_eq_div`: `∫ x i v i + δ i = b i / β i`.
* `IsPricedAllocation.isMeanSubgradient`: `(∫ x i v i)ᵢ` is a subgradient of `meanTopBid`.
* `dualObjective_sub_ge`: the dual objective exceeds its minimum by at least
  `∑ i, b i (r i - 1 - log (r i))`, where `r i` is the ratio of the multipliers.
* `IsLimitFPPE.beta_unique`, `IsLimitLFM.beta_unique`: the multipliers are unique.
* `sum_mul_sq_sub_le`: how far the multipliers move when the market changes.
* `isObservedFPPE_iff_isLimitFPPE`: the observed market is an instance.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 2.
* [gao2021infinite] Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair
  Division" (2022): the limit markets.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ : Type*} [MeasurableSpace Θ]

/-- [Valuations `v` that are measurable with values in `[0, V]`](goal). -/
structure IsBoundedValuation (v : ι → Θ → ℝ) (V : ℝ) : Prop where
  measurable : ∀ i, Measurable (v i)
  nonneg : ∀ i θ, 0 ≤ v i θ
  le : ∀ i θ, v i θ ≤ V

/-- Buyer `i`'s [mean utility from items](goal), `∫ x i v i dμ`. -/
noncomputable def meanUtility (μ : Measure Θ) (v x : ι → Θ → ℝ) (i : ι) : ℝ :=
  ∫ θ, x i θ * v i θ ∂μ

variable [Fintype ι] [Nonempty ι]

/-- The [mean highest bid](goal) `∫ max_i β i v i dμ`: the revenue at [multipliers `β`](hyp:β). -/
noncomputable def meanTopBid (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) : ℝ :=
  ∫ θ, topBid β (v · θ) ∂μ

/-- The [dual objective](goal) `H(β) = ∫ max_i β i v i dμ - ∑ i, b i log β i`. -/
noncomputable def dualObjective (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) : ℝ :=
  meanTopBid μ v β - ∑ i, b i * Real.log (β i)

/-- Buyer `i`'s [spend](goal), `∫ x i p dμ` at the first-price prices `p`. -/
noncomputable def meanSpend (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) (x : ι → Θ → ℝ)
    (i : ι) : ℝ := ∫ θ, x i θ * topBid β (v · θ) ∂μ

/-- Buyer `i`'s [leftover budget](goal) `δ i = b i - ∫ x i p dμ`. -/
noncomputable def meanLeftover (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ)
    (i : ι) : ℝ := b i - meanSpend μ v β x i

/-- [`x` allocates at most one unit of almost every item, only to its highest bidders at
multipliers `β`, and all of it if its price is positive](goal). -/
structure IsPricedAllocation (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) (x : ι → Θ → ℝ) :
    Prop where
  aesm : ∀ i, AEStronglyMeasurable (x i) μ
  x_nonneg : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ x i θ
  win_bid : ∀ i, ∀ᵐ θ ∂μ, 0 < x i θ → β i * v i θ = topBid β (v · θ)
  x_sum_le : ∀ᵐ θ ∂μ, ∑ i, x i θ ≤ 1
  x_sum_eq : ∀ᵐ θ ∂μ, 0 < topBid β (v · θ) → ∑ i, x i θ = 1

/-- [`(β, x)` is a first-price pacing equilibrium](goal) of the market with [supply `μ`](hyp:μ),
[values `v`](hyp:v), and [budgets `b`](hyp:b). The price of item `θ` is `max_i β i v i θ`. -/
structure IsLimitFPPE (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Prop
    extends IsPricedAllocation μ v β x where
  beta_nonneg : ∀ i, 0 ≤ β i
  beta_le_one : ∀ i, β i ≤ 1
  spend_le : ∀ i, meanSpend μ v β x i ≤ b i
  beta_eq_one : ∀ i, meanSpend μ v β x i < b i → β i = 1

/-- [`(β, x)` is an equilibrium of the linear Fisher market](goal), by its first-order conditions:
items go to buyers with the largest `β i v i`, which is the price, and every buyer spends their
budget. `β i` is the price per unit of utility that buyer `i` pays. -/
structure IsLimitLFM (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) (x : ι → Θ → ℝ) : Prop
    extends IsPricedAllocation μ v β x where
  beta_pos : ∀ i, 0 < β i
  spend_eq : ∀ i, meanSpend μ v β x i = b i

/-- [`m` is a subgradient of `β ↦ ∫ max_i β i v i dμ` at `β`](goal). -/
def IsMeanSubgradient (μ : Measure Θ) (v : ι → Θ → ℝ) (β m : ι → ℝ) : Prop :=
  ∀ β' : ι → ℝ, meanTopBid μ v β + ∑ i, m i * (β' i - β i) ≤ meanTopBid μ v β'

variable {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ} {b β β' m m' h : ι → ℝ} {x x' : ι → Θ → ℝ}

/-! ### Measurability and integrability -/

theorem measurable_topBid (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    Measurable fun θ => topBid β (v · θ) := by
  have : (fun θ => topBid β (v · θ)) = univ.sup' univ_nonempty fun i θ => β i * v i θ := by
    funext θ; rw [topBid, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ fun i _ => (hv.measurable i).const_mul _

theorem abs_topBid_le (hv : IsBoundedValuation v V) (β : ι → ℝ) (θ : Θ) :
    |topBid β (v · θ)| ≤ V * ‖β‖ := by
  have h0 : topBid (0 : ι → ℝ) (v · θ) = 0 := by simp [topBid]
  have := abs_topBid_sub_le (fun i => hv.nonneg i θ) (fun i => hv.le i θ) 0 β
  rwa [h0, sub_zero, sub_zero] at this

theorem integrable_topBid [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (β : ι → ℝ) :
    Integrable (fun θ => topBid β (v · θ)) μ :=
  Integrable.of_bound (measurable_topBid hv β).aestronglyMeasurable (V * ‖β‖)
    (ae_of_all _ fun θ => abs_topBid_le hv β θ)

omit [Nonempty ι] in
theorem ae_le_one_of_sum_le (h0 : ∀ i, ∀ᵐ θ ∂μ, 0 ≤ x i θ) (h1 : ∀ᵐ θ ∂μ, ∑ i, x i θ ≤ 1)
    (i : ι) : ∀ᵐ θ ∂μ, ‖x i θ‖ ≤ 1 := by
  filter_upwards [ae_all_iff.mpr h0, h1] with θ h0 h1
  rw [Real.norm_of_nonneg (h0 i)]
  exact (single_le_sum (fun k _ => h0 k) (mem_univ i)).trans h1

theorem IsPricedAllocation.integrable_mul_value [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsPricedAllocation μ v β x) (i : ι) : Integrable (fun θ => x i θ * v i θ) μ :=
  (Integrable.of_bound (hv.measurable i).aestronglyMeasurable V (ae_of_all _ fun θ => by
    rw [Real.norm_of_nonneg (hv.nonneg i θ)]; exact hv.le i θ)).bdd_mul (h.aesm i)
    (ae_le_one_of_sum_le h.x_nonneg h.x_sum_le i)

theorem IsPricedAllocation.integrable_mul_topBid [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (h : IsPricedAllocation μ v β x) (i : ι) :
    Integrable (fun θ => x i θ * topBid β (v · θ)) μ :=
  (integrable_topBid hv β).bdd_mul (h.aesm i) (ae_le_one_of_sum_le h.x_nonneg h.x_sum_le i)

/-! ### Identities at an equilibrium -/

/-- **Winners pay their bid.** For [an allocation to highest bidders](hyp:h), [buyer `i` spends
`β i` per unit of utility](goal). -/
theorem IsPricedAllocation.spend_eq_mul (h : IsPricedAllocation μ v β x) (i : ι) :
    meanSpend μ v β x i = β i * meanUtility μ v x i := by
  rw [meanSpend, meanUtility, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.win_bid i, h.x_nonneg i] with θ hw h0
  rcases h0.eq_or_lt with hx | hx
  · simp [← hx]
  · rw [← hw hx]; ring

/-- **Revenue is total spend.** For [bounded valuations](hyp:hv), [nonnegative
multipliers](hyp:hβ), and [an allocation to highest bidders](hyp:h), [`∫ p dμ = ∑ i, ∫ x i p
dμ`](goal). -/
theorem IsPricedAllocation.meanTopBid_eq_sum_spend [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 ≤ β i) (h : IsPricedAllocation μ v β x) :
    meanTopBid μ v β = ∑ i, meanSpend μ v β x i := by
  simp only [meanTopBid, meanSpend]
  rw [← integral_finsetSum _ fun i _ => h.integrable_mul_topBid hv i]
  refine integral_congr_ae ?_
  filter_upwards [h.x_sum_eq] with θ hs
  rw [← sum_mul]
  rcases (topBid_nonneg hβ fun i => hv.nonneg i θ).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
  · rw [hs h0, one_mul]

/-- With [positive budgets](hyp:hb), [an FPPE](hyp:h) has [positive multipliers](goal): a buyer with
`β i = 0` would spend nothing, and so would not be paced. -/
theorem IsLimitFPPE.beta_pos (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (i : ι) :
    0 < β i := by
  refine lt_of_le_of_ne (h.beta_nonneg i) fun h0 => ?_
  have h1 := h.beta_eq_one i (by rw [h.spend_eq_mul, ← h0, zero_mul]; exact hb i)
  rw [h1] at h0
  exact zero_ne_one h0

/-- [Leftover budgets are nonnegative, and zero for paced buyers](goal), at [an FPPE](hyp:h). -/
theorem IsLimitFPPE.leftover (h : IsLimitFPPE μ v b β x) (i : ι) :
    0 ≤ meanLeftover μ v b β x i ∧ (β i < 1 → meanLeftover μ v b β x i = 0) := by
  refine ⟨sub_nonneg.mpr (h.spend_le i), fun hi => sub_eq_zero.mpr ?_⟩
  exact (le_antisymm (h.spend_le i) (not_lt.mp fun hlt => hi.ne (h.beta_eq_one i hlt))).symm

/-- **Equation (17).** With [positive budgets](hyp:hb), at [an FPPE](hyp:h) [the utility from items
plus the leftover budget is `b i / β i`](goal). -/
theorem IsLimitFPPE.utility_eq_div (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (i : ι) :
    meanUtility μ v x i + meanLeftover μ v b β x i = b i / β i := by
  have hβ := h.beta_pos hb i
  have hs := h.spend_eq_mul i
  rw [eq_div_iff hβ.ne']
  rcases (h.beta_le_one i).lt_or_eq with hi | hi
  · have h0 := (h.leftover i).2 hi
    rw [h0, add_zero]
    rw [meanLeftover, hs] at h0
    linarith
  · rw [hi, one_mul] at hs
    rw [meanLeftover, hs, hi]; ring

/-- In the linear Fisher market [the utility is `b i / β i`](goal). -/
theorem IsLimitLFM.utility_eq_div (h : IsLimitLFM μ v b β x) (i : ι) :
    meanUtility μ v x i = b i / β i := by
  rw [eq_div_iff (h.beta_pos i).ne', mul_comm, ← h.spend_eq_mul, h.spend_eq]

/-- **Revenue is budgets less leftovers.** -/
theorem IsLimitFPPE.meanTopBid_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsLimitFPPE μ v b β x) :
    meanTopBid μ v β = ∑ i, b i - ∑ i, meanLeftover μ v b β x i := by
  rw [h.meanTopBid_eq_sum_spend hv h.beta_nonneg, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [meanLeftover]; ring

/-- In the linear Fisher market [the prices integrate to the total budget](goal). -/
theorem IsLimitLFM.meanTopBid_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsLimitLFM μ v b β x) : meanTopBid μ v β = ∑ i, b i := by
  rw [h.meanTopBid_eq_sum_spend hv fun i => (h.beta_pos i).le]
  exact sum_congr rfl fun i _ => h.spend_eq i

/-- **Nash social welfare is a dual value.** At [an equilibrium of the linear Fisher
market](hyp:h) with [positive budgets](hyp:hb), [`∑ i, b i log u i` equals
`H(β) + ∑ i, (b i log b i - b i)`](goal), where `u i = ∫ x i v i dμ`. -/
theorem IsLimitLFM.sum_mul_log_utility [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) :
    ∑ i, b i * Real.log (meanUtility μ v x i) =
      dualObjective μ v b β + ∑ i, (b i * Real.log (b i) - b i) := by
  rw [dualObjective, h.meanTopBid_eq hv, sum_sub_distrib]
  have : ∑ i, b i * Real.log (meanUtility μ v x i) =
      ∑ i, b i * Real.log (b i) - ∑ i, b i * Real.log (β i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h.utility_eq_div i, Real.log_div (hb i).ne' (h.beta_pos i).ne']; ring
  rw [this]; ring

/-! ### Subgradients and the dual objective -/

/-- With [positive multipliers](hyp:hβ), [an allocation to highest bidders](hyp:h) gives [at almost
every item the subgradient `(x i θ v i θ)ᵢ` of the highest bid](goal). -/
theorem IsPricedAllocation.ae_isTopBidSubgradient (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (h : IsPricedAllocation μ v β x) :
    ∀ᵐ θ ∂μ, IsTopBidSubgradient β (v · θ) fun i => x i θ * v i θ := by
  filter_upwards [ae_all_iff.mpr h.x_nonneg, ae_all_iff.mpr h.win_bid, h.x_sum_eq]
    with θ h0 hw hs
  exact isTopBidSubgradient_of_allocation hβ (fun i => hv.nonneg i θ) h0 hw hs

/-- [Integrating subgradients](hyp:hg) with [integrable coordinates](hyp:hi) [gives a subgradient of
the mean highest bid](goal). -/
theorem isMeanSubgradient_integral [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    {g : ι → Θ → ℝ} (hi : ∀ i, Integrable (g i) μ)
    (hg : ∀ᵐ θ ∂μ, IsTopBidSubgradient β (v · θ) (g · θ)) :
    IsMeanSubgradient μ v β fun i => ∫ θ, g i θ ∂μ := by
  intro β'
  have e : ∑ i, (∫ θ, g i θ ∂μ) * (β' i - β i) = ∫ θ, ∑ i, g i θ * (β' i - β i) ∂μ := by
    rw [integral_finsetSum _ fun i _ => (hi i).mul_const _]
    exact sum_congr rfl fun i _ => (integral_mul_const _ _).symm
  have hint : Integrable (fun θ => ∑ i, g i θ * (β' i - β i)) μ :=
    integrable_finsetSum _ fun i _ => (hi i).mul_const _
  rw [e, meanTopBid, meanTopBid, ← integral_add (integrable_topBid hv β) hint]
  refine integral_mono_ae ((integrable_topBid hv β).add hint) (integrable_topBid hv β') ?_
  filter_upwards [hg] with θ h
  exact h β'

/-- [The equilibrium utilities `(∫ x i v i dμ)ᵢ` are a subgradient of the mean highest
bid](goal). -/
theorem IsPricedAllocation.isMeanSubgradient [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (h : IsPricedAllocation μ v β x) :
    IsMeanSubgradient μ v β (meanUtility μ v x) :=
  isMeanSubgradient_integral hv (h.integrable_mul_value hv) (h.ae_isTopBidSubgradient hv hβ)

omit [Nonempty ι] in
/-- **First-order condition of the pacing market.** For [an FPPE](hyp:h) with [positive
budgets](hyp:hb), [`⟨ū - b/β, β' - β⟩ ≥ 0` for every `β' ≤ 1`](goal). -/
theorem IsLimitFPPE.first_order [Nonempty ι] (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hβ' : ∀ i, β' i ≤ 1) :
    0 ≤ ∑ i, (meanUtility μ v x i - b i / β i) * (β' i - β i) := by
  refine sum_nonneg fun i _ => ?_
  rw [← h.utility_eq_div hb i, sub_add_cancel_left]
  rcases (h.beta_le_one i).lt_or_eq with hi | hi
  · rw [(h.leftover i).2 hi, neg_zero, zero_mul]
  · rw [hi]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (h.leftover i).1)
      (sub_nonpos.mpr (hβ' i))

/-- **Growth of the dual objective.** Let [`m` be a subgradient of the mean highest bid at
`β`](hyp:hm), with [nonnegative budgets](hyp:hb) and [positive multipliers](hyp:hβ,hβ'). Then
[`H(β') - H(β)` is at least `⟨m - b/β, β' - β⟩ + ∑ i, b i (r i - 1 - log (r i))` with
`r i = β' i / β i`](goal). -/
theorem dualObjective_sub_ge (hm : IsMeanSubgradient μ v β m) (hβ : ∀ i, 0 < β i)
    (hβ' : ∀ i, 0 < β' i) :
    ∑ i, (m i - b i / β i) * (β' i - β i) +
        ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤
      dualObjective μ v b β' - dualObjective μ v b β := by
  have h1 := hm β'
  have e : ∑ i, (m i - b i / β i) * (β' i - β i) +
      ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) =
      ∑ i, m i * (β' i - β i) - (∑ i, b i * Real.log (β' i) - ∑ i, b i * Real.log (β i)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hβ' i).ne' (hβ i).ne']
    have := (hβ i).ne'
    field_simp
    ring
  rw [e, dualObjective, dualObjective]
  linarith

/-- The excess `r - 1 - log r` is nonnegative for [`r > 0`](hyp:hr), and zero only at `1`. -/
theorem sub_one_sub_log_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ r - 1 - Real.log r := by
  linarith [Real.log_le_sub_one_of_pos hr]

omit [Nonempty ι] in
theorem eq_of_sum_excess_nonpos (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hβ' : ∀ i, 0 < β' i)
    (h : ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤ 0) : β' = β := by
  have hn : ∀ i ∈ univ, 0 ≤ b i * (β' i / β i - 1 - Real.log (β' i / β i)) := fun i _ =>
    mul_nonneg (hb i).le (sub_one_sub_log_nonneg (div_pos (hβ' i) (hβ i)))
  have h0 := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm h (sum_nonneg hn))
  funext i
  have h1 := (mul_eq_zero.mp (h0 i (mem_univ i))).resolve_left (hb i).ne'
  by_contra hne
  have hr : β' i / β i ≠ 1 := fun e => hne ((div_eq_one_iff_eq (hβ i).ne').mp e)
  linarith [Real.log_lt_sub_one_of_pos (div_pos (hβ' i) (hβ i)) hr]

/-- **An FPPE minimizes the dual objective over `(0, 1]ⁿ`, with a margin.** -/
theorem IsLimitFPPE.dualObjective_sub_ge [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h0 : ∀ i, 0 < β' i) (h1 : ∀ i, β' i ≤ 1) :
    ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤
      dualObjective μ v b β' - dualObjective μ v b β := by
  have := Economics.dualObjective_sub_ge (b := b) (h.isMeanSubgradient hv (h.beta_pos hb))
    (h.beta_pos hb) h0
  linarith [h.first_order hb h1]

/-- **A linear Fisher market equilibrium minimizes the dual objective over the positive orthant,
with a margin.** -/
theorem IsLimitLFM.dualObjective_sub_ge [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (h : IsLimitLFM μ v b β x) (h0 : ∀ i, 0 < β' i) :
    ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤
      dualObjective μ v b β' - dualObjective μ v b β := by
  have := Economics.dualObjective_sub_ge (b := b) (h.isMeanSubgradient hv h.beta_pos)
    h.beta_pos h0
  simpa only [h.utility_eq_div, sub_self, zero_mul, sum_const_zero, zero_add] using this

/-- **The FPPE multipliers are unique.** Any minimizer of the dual objective over `(0, 1]ⁿ` is the
equilibrium `β`; in particular [the multipliers of two FPPEs agree](goal). -/
theorem IsLimitFPPE.eq_of_dualObjective_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h0 : ∀ i, 0 < β' i) (h1 : ∀ i, β' i ≤ 1)
    (hle : dualObjective μ v b β' ≤ dualObjective μ v b β) : β' = β :=
  eq_of_sum_excess_nonpos hb (h.beta_pos hb) h0 <|
    (h.dualObjective_sub_ge hv hb h0 h1).trans (by linarith)

theorem IsLimitFPPE.beta_unique [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsLimitFPPE μ v b β' x') : β' = β := by
  refine h.eq_of_dualObjective_le hv hb (h'.beta_pos hb) h'.beta_le_one ?_
  have := h'.dualObjective_sub_ge hv hb (h.beta_pos hb) h.beta_le_one
  have h2 : 0 ≤ ∑ i, b i * (β i / β' i - 1 - Real.log (β i / β' i)) := sum_nonneg fun i _ =>
    mul_nonneg (hb i).le (sub_one_sub_log_nonneg (div_pos (h.beta_pos hb i) (h'.beta_pos hb i)))
  linarith

theorem IsLimitLFM.eq_of_dualObjective_le [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h0 : ∀ i, 0 < β' i)
    (hle : dualObjective μ v b β' ≤ dualObjective μ v b β) : β' = β :=
  eq_of_sum_excess_nonpos hb h.beta_pos h0 <|
    (h.dualObjective_sub_ge hv h0).trans (by linarith)

theorem IsLimitLFM.beta_unique [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x) (h' : IsLimitLFM μ v b β' x') : β' = β := by
  refine h.eq_of_dualObjective_le hv hb h'.beta_pos ?_
  have := h'.dualObjective_sub_ge hv h.beta_pos
  have h2 : 0 ≤ ∑ i, b i * (β i / β' i - 1 - Real.log (β i / β' i)) := sum_nonneg fun i _ =>
    mul_nonneg (hb i).le (sub_one_sub_log_nonneg (div_pos (h.beta_pos i) (h'.beta_pos i)))
  linarith

/-! ### Sensitivity of the multipliers -/

omit [Nonempty ι] in
/-- **Sensitivity of the pacing multipliers.** Take [multipliers in `(0, 1]`](hyp:hβ,hβ1,hβ',hβ1')
and [nonnegative budgets](hyp:hb). Suppose [`(β, m)`](hyp:h) and [`(β', m')`](hyp:h') both satisfy
the first-order condition against each other, and [`h` is monotone against `m'`](hyp:hmono), as when
`h` and `m'` are subgradients of the second market's mean highest bid at `β` and `β'`. Then
[`∑ i, b i (β' i - β i)² ≤ ⟨m - h, β' - β⟩`](goal). -/
theorem sum_mul_sq_sub_le (hb : ∀ i, 0 ≤ b i) (hβ : ∀ i, 0 < β i) (hβ1 : ∀ i, β i ≤ 1)
    (hβ' : ∀ i, 0 < β' i) (hβ1' : ∀ i, β' i ≤ 1)
    (hm : 0 ≤ ∑ i, (m i - b i / β i) * (β' i - β i))
    (hm' : 0 ≤ ∑ i, (m' i - b i / β' i) * (β i - β' i))
    (hmono : 0 ≤ ∑ i, (m' i - h i) * (β' i - β i)) :
    ∑ i, b i * (β' i - β i) ^ 2 ≤ ∑ i, (m i - h i) * (β' i - β i) := by
  have key : ∑ i, b i * (β' i - β i) ^ 2 ≤ ∑ i, (b i / β i - b i / β' i) * (β' i - β i) := by
    refine sum_le_sum fun i _ => ?_
    have h1 : 1 ≤ 1 / (β i * β' i) := by
      rw [le_div_iff₀ (mul_pos (hβ i) (hβ' i)), one_mul]
      exact (mul_le_of_le_one_left (hβ' i).le (hβ1 i)).trans (hβ1' i)
    have e : (b i / β i - b i / β' i) * (β' i - β i) =
        b i * (β' i - β i) ^ 2 * (1 / (β i * β' i)) := by
      have := (hβ i).ne'; have := (hβ' i).ne'
      field_simp
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (hb i) (sq_nonneg _)) h1
  have e : ∑ i, (m i - h i) * (β' i - β i) =
      ∑ i, (m i - b i / β i) * (β' i - β i) + ∑ i, (m' i - b i / β' i) * (β i - β' i) +
        ∑ i, (m' i - h i) * (β' i - β i) + ∑ i, (b i / β i - b i / β' i) * (β' i - β i) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-! ### The observed market -/

section Observed

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] in
/-- [Integrals against `σ` times the counting measure are `σ` times sums](goal). -/
theorem integral_smul_count {σ : ℝ} (hσ : 0 ≤ σ) (f : J → ℝ) :
    ∫ j, f j ∂(ENNReal.ofReal σ • Measure.count) = σ * ∑ j, f j := by
  rw [integral_smul_measure, integral_count, ENNReal.toReal_ofReal hσ, smul_eq_mul]

omit [MeasurableSpace Θ] [Fintype ι] [Nonempty ι] [Fintype J] [MeasurableSingletonClass J] in
theorem ae_smul_count_iff {σ : ℝ} (hσ : 0 < σ) {P : J → Prop} :
    (∀ᵐ j ∂(ENNReal.ofReal σ • (Measure.count : Measure J)), P j) ↔ ∀ j, P j := by
  rw [Measure.ae_ennreal_smul_measure_iff (by simpa using hσ), Measure.ae_count_iff]

omit [MeasurableSpace Θ] in
/-- **The observed market is a market on a measure space.** For [supply `σ > 0` per item](hyp:hσ),
[`(β, p, x)` is an observed FPPE exactly when `(β, x)` is an FPPE for `σ` times the counting measure
and `p` is the first price](goal). -/
theorem isObservedFPPE_iff_isLimitFPPE {v : ι → J → ℝ} {σ : ℝ} (hσ : 0 < σ) {p : J → ℝ}
    {x : ι → J → ℝ} :
    IsObservedFPPE b v σ β p x ↔
      IsLimitFPPE (ENNReal.ofReal σ • Measure.count) v b β x ∧ ∀ j, p j = auctionPrice v β j := by
  have hs : (∀ j, p j = auctionPrice v β j) → ∀ i,
      meanSpend (ENNReal.ofReal σ • Measure.count) v β x i = σ * ∑ j, x i j * p j := by
    intro hp i
    rw [meanSpend, integral_smul_count hσ.le]
    simp only [hp]
    rfl
  constructor
  · intro h
    refine ⟨?_, h.price_eq⟩
    exact
      { aesm := fun i => (Measurable.of_discrete).aestronglyMeasurable
        x_nonneg := fun i => (ae_smul_count_iff hσ).mpr (h.x_nonneg i)
        win_bid := fun i => (ae_smul_count_iff hσ).mpr (h.win_bid i)
        x_sum_le := (ae_smul_count_iff hσ).mpr h.x_sum_le
        x_sum_eq := (ae_smul_count_iff hσ).mpr fun j hj =>
          h.x_sum_eq j (by rw [h.price_eq j]; exact hj)
        beta_nonneg := h.beta_nonneg
        beta_le_one := h.beta_le_one
        spend_le := fun i => by rw [hs h.price_eq]; exact h.spend_le i
        beta_eq_one := fun i => by rw [hs h.price_eq]; exact h.beta_eq_one i }
  · rintro ⟨h, hp⟩
    have h0 := fun i => (ae_smul_count_iff hσ).mp (h.x_nonneg i)
    have h1 := (ae_smul_count_iff hσ).mp h.x_sum_le
    exact
      { beta_nonneg := h.beta_nonneg
        beta_le_one := h.beta_le_one
        x_nonneg := h0
        x_le_one := fun i j => (single_le_sum (fun k _ => h0 k j) (mem_univ i)).trans (h1 j)
        price_eq := hp
        win_bid := fun i => (ae_smul_count_iff hσ).mp (h.win_bid i)
        spend_le := fun i => by rw [← hs hp]; exact h.spend_le i
        x_sum_le := h1
        beta_eq_one := fun i => by rw [← hs hp]; exact h.beta_eq_one i
        x_sum_eq := fun j hj => (ae_smul_count_iff hσ).mp h.x_sum_eq j (by
          rw [hp j] at hj; exact hj) }

end Observed

end ExperimentLib.Economics
