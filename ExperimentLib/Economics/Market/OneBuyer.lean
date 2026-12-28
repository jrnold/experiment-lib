module

public import ExperimentLib.Economics.Market.LimitMarket

/-!
# The market with one buyer

With one buyer the highest bid is `β w`, so the equilibria are explicit. The market serves as a
witness that the hypotheses of results on markets can hold, and as a source of counterexamples.

## Main results

* `oneBuyer_dualObjective`: the dual objective is `β E w - b log β`.
* `oneBuyer_isLimitLFM`: with budget `b`, the Fisher market multiplier is `b / E w`.
* `oneBuyer_isLimitFPPE`: with `E w ≤ b`, the pacing multiplier is `1`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522).
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {w : Θ → ℝ} {B : ℝ}

@[simp] theorem oneBuyer_topBid (β w : Unit → ℝ) : topBid β w = β () * w () := by
  simp [topBid]

theorem oneBuyer_meanTopBid (β : Unit → ℝ) :
    meanTopBid μ (fun _ => w) β = β () * ∫ θ, w θ ∂μ := by
  simp only [meanTopBid, oneBuyer_topBid]
  exact integral_const_mul _ _

theorem oneBuyer_dualObjective (b β : Unit → ℝ) :
    dualObjective μ (fun _ => w) b β = β () * ∫ θ, w θ ∂μ - b () * Real.log (β ()) := by
  rw [dualObjective, oneBuyer_meanTopBid]
  simp

theorem oneBuyer_isPricedAllocation (β : Unit → ℝ) :
    IsPricedAllocation μ (fun _ => w) β (fun _ _ => 1) where
  aesm _ := aestronglyMeasurable_const
  x_nonneg _ := .of_forall fun _ => zero_le_one
  win_bid _ := .of_forall fun θ _ => by simp
  x_sum_le := .of_forall fun θ => by simp
  x_sum_eq := .of_forall fun θ _ => by simp

theorem oneBuyer_meanSpend (β : Unit → ℝ) (i : Unit) :
    meanSpend μ (fun _ => w) β (fun _ _ => 1) i = β () * ∫ θ, w θ ∂μ := by
  simp only [meanSpend, oneBuyer_topBid, one_mul]
  exact integral_const_mul _ _

/-- For [a positive mean value](hyp:hw) and [a positive budget](hyp:hB), [`β = B / E w` with the
whole supply sold to the buyer is the Fisher market equilibrium](goal). -/
theorem oneBuyer_isLimitLFM (hw : 0 < ∫ θ, w θ ∂μ) (hB : 0 < B) :
    IsLimitLFM μ (fun _ => w) (fun _ => B) (fun _ => B / ∫ θ, w θ ∂μ) (fun (_ : Unit) _ => 1) where
  toIsPricedAllocation := oneBuyer_isPricedAllocation _
  beta_pos _ := div_pos hB hw
  spend_eq _ := by rw [oneBuyer_meanSpend, div_mul_cancel₀ _ hw.ne']

/-- When [the buyer can afford everything](hyp:hB), [`β = 1` is the pacing equilibrium](goal). -/
theorem oneBuyer_isLimitFPPE (hB : ∫ θ, w θ ∂μ ≤ B) :
    IsLimitFPPE μ (fun _ => w) (fun _ => B) 1 (fun (_ : Unit) _ => 1) where
  toIsPricedAllocation := oneBuyer_isPricedAllocation _
  beta_nonneg _ := zero_le_one
  beta_le_one _ := le_rfl
  spend_le _ := by rw [oneBuyer_meanSpend]; simpa using hB
  beta_eq_one _ _ := rfl

end ExperimentLib.Economics
