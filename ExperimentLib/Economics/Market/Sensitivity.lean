module

public import ExperimentLib.Economics.Market.DualCurvature

/-!
# Sensitivity of pacing multipliers and revenue to the supply

Two pacing markets with the same budgets differ in their items, for example a sample and the
population it was drawn from. The distance between their multipliers is at most the distance between
two subgradients taken at the first market's multipliers, divided by the smallest budget. No
smoothness, normalization, or dimension enters.

## Main results

* `IsMeanSubgradient.monotone`: subgradients of the mean highest bid are monotone.
* `IsLimitFPPE.sum_mul_sq_sub_le`, `IsLimitFPPE.mul_norm_sub_le`: the bound on the multipliers.
* `abs_revenue_sub_le`: the bound on revenue.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorem 9; the deterministic bound is new here.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Θ' : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Θ']
  {μ : Measure Θ} {μ' : Measure Θ'} {v : ι → Θ → ℝ} {v' : ι → Θ' → ℝ} {V c : ℝ}
  {b β β' m m' s : ι → ℝ} {x : ι → Θ → ℝ} {x' : ι → Θ' → ℝ}

/-- [Subgradients of the mean highest bid are monotone](goal). -/
theorem IsMeanSubgradient.monotone (h : IsMeanSubgradient μ v β m)
    (h' : IsMeanSubgradient μ v β' m') : 0 ≤ ∑ i, (m' i - m i) * (β' i - β i) := by
  have h1 := h β'
  have h2 := h' β
  have e : ∑ i, (m' i - m i) * (β' i - β i) =
      -(∑ i, m i * (β' i - β i)) - ∑ i, m' i * (β i - β' i) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- **Sensitivity of the pacing multipliers.** Let [`(β, x)` be an FPPE of the market `(μ,
v)`](hyp:h) and [`(β', x')` one of the market `(μ', v')`](hyp:h') with the same [positive
budgets](hyp:hb), and let [`s` be a subgradient of the second market's mean highest bid at the first
market's multipliers `β`](hyp:hs). Then [`∑ i, b i (β' i - β i)² ≤ ⟨ū - s, β' - β⟩`](goal), where
`ū` is the vector of utilities in the first market. -/
theorem IsLimitFPPE.sum_mul_sq_sub_le [IsFiniteMeasure μ'] (hv' : IsBoundedValuation v' V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (h' : IsLimitFPPE μ' v' b β' x')
    (hs : IsMeanSubgradient μ' v' β s) :
    ∑ i, b i * (β' i - β i) ^ 2 ≤ ∑ i, (meanUtility μ v x i - s i) * (β' i - β i) :=
  Economics.sum_mul_sq_sub_le (fun i => (hb i).le) (h.beta_pos hb) h.beta_le_one (h'.beta_pos hb)
    h'.beta_le_one (h.first_order hb h'.beta_le_one) (h'.first_order hb h.beta_le_one)
    (hs.monotone (h'.toIsPricedAllocation.isMeanSubgradient hv' (h'.beta_pos hb)))

/-- **Theorem 9 of Liao and Kroer, deterministic form.** With [budgets at least `c > 0`](hyp:hc,hb)
and `s` as in `IsLimitFPPE.sum_mul_sq_sub_le`, [`c ‖β' - β‖₂ ≤ ‖s - ū‖₂`](goal). -/
theorem IsLimitFPPE.mul_norm_sub_le [IsFiniteMeasure μ'] (hv' : IsBoundedValuation v' V)
    (hc : 0 < c) (hb : ∀ i, c ≤ b i) (h : IsLimitFPPE μ v b β x) (h' : IsLimitFPPE μ' v' b β' x')
    (hs : IsMeanSubgradient μ' v' β s) :
    c * √(∑ i, (β' i - β i) ^ 2) ≤ √(∑ i, (s i - meanUtility μ v x i) ^ 2) := by
  have h1 := h.sum_mul_sq_sub_le hv' (fun i => hc.trans_le (hb i)) h' hs
  have h2 : c * ∑ i, (β' i - β i) ^ 2 ≤ ∑ i, b i * (β' i - β i) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => meanUtility μ v x i - s i)
    fun i => β' i - β i
  have e : ∑ i, (meanUtility μ v x i - s i) ^ 2 = ∑ i, (s i - meanUtility μ v x i) ^ 2 :=
    sum_congr rfl fun i _ => by ring
  rw [e] at h3
  set D := ∑ i, (β' i - β i) ^ 2
  have hD : 0 ≤ D := sum_nonneg fun i _ => sq_nonneg _
  rcases (Real.sqrt_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    calc c * √D * √D = c * D := by rw [mul_assoc, Real.mul_self_sqrt hD]
      _ ≤ _ := (h2.trans h1).trans h3

/-- **Sensitivity of revenue.** For [a probability measure `μ'`](hyp:hv'), [revenue in the second
market differs from revenue in the first by at most `V ‖β' - β‖` plus the change in the mean price
at fixed multipliers](goal). -/
theorem abs_revenue_sub_le [IsProbabilityMeasure μ'] (hv' : IsBoundedValuation v' V)
    (β β' : ι → ℝ) :
    |meanTopBid μ' v' β' - meanTopBid μ v β| ≤
      V * ‖β' - β‖ + |meanTopBid μ' v' β - meanTopBid μ v β| :=
  (abs_sub_le _ (meanTopBid μ' v' β) _).trans
    (add_le_add_left (abs_meanTopBid_sub_le hv' β β') _)

end ExperimentLib.Economics
