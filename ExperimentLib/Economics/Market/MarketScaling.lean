module

public import ExperimentLib.Economics.Market.LimitMarket

/-!
# Scale invariance of Fisher and pacing markets on a measure space of items

Rescaling a buyer's values does not change a linear Fisher market's allocation or prices. Scaling
all budgets and the supply by the same factor changes neither market. The multipliers of the Fisher
market absorb the scale of the values, so one may assume that the budgets sum to one and that every
buyer has mean value one.

## Main results

* `IsLimitLFM.scale_value`: scaling buyer `i`'s values by `α i` divides `β i` by `α i` and leaves
  prices and allocation alone.
* `IsLimitLFM.scale_budget_supply`: budgets times `α₁` and supply times `α₂` scale prices by
  `α₁ / α₂`.
* `isLimitFPPE_scale_iff`: budgets and supply times `α` leave the pacing equilibrium alone.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Sections B.1 and E.1.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] {μ : Measure Θ}
  {v : ι → Θ → ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}

omit [MeasurableSpace Θ] in
/-- [Dividing the multipliers by the scale of the values leaves the highest bid alone](goal). -/
theorem topBid_div_mul {α : ι → ℝ} (hα : ∀ i, 0 < α i) (β w : ι → ℝ) :
    topBid (fun i => β i / α i) (fun i => α i * w i) = topBid β w := by
  unfold topBid
  congr 1
  funext i
  have := (hα i).ne'
  field_simp

omit [Fintype ι] [Nonempty ι] in
theorem ae_smul_iff {α : ℝ} (hα : 0 < α) {P : Θ → Prop} :
    (∀ᵐ θ ∂(ENNReal.ofReal α • μ), P θ) ↔ ∀ᵐ θ ∂μ, P θ :=
  Measure.ae_ennreal_smul_measure_iff (by simpa using hα)

/-- **Values can be rescaled buyer by buyer (Section B.1).** For [`α i > 0`](hyp:hα) and [an
equilibrium of the linear Fisher market with values `v i`](hyp:h), [the same allocation is an
equilibrium with values `α i v i`, at multipliers `β i / α i` and the same prices](goal). -/
theorem IsLimitLFM.scale_value {α : ι → ℝ} (hα : ∀ i, 0 < α i) (h : IsLimitLFM μ v b β x) :
    IsLimitLFM μ (fun i θ => α i * v i θ) b (fun i => β i / α i) x ∧
      ∀ θ, topBid (fun i => β i / α i) (fun i => α i * v i θ) = topBid β (v · θ) := by
  have ht := fun θ => topBid_div_mul hα β (v · θ)
  refine ⟨?_, ht⟩
  exact
    { aesm := h.aesm
      x_nonneg := h.x_nonneg
      win_bid := fun i => (h.win_bid i).mono fun θ hθ hx => by
        have := (hα i).ne'
        rw [ht θ, ← hθ hx]; field_simp
      x_sum_le := h.x_sum_le
      x_sum_eq := h.x_sum_eq.mono fun θ hθ => by rwa [ht θ]
      beta_pos := fun i => div_pos (h.beta_pos i) (hα i)
      spend_eq := fun i => by simp only [meanSpend, ht]; exact h.spend_eq i }

theorem meanSpend_smul_measure {α : ℝ} (hα : 0 ≤ α) (i : ι) :
    meanSpend (ENNReal.ofReal α • μ) v β x i = α * meanSpend μ v β x i := by
  rw [meanSpend, integral_smul_measure, ENNReal.toReal_ofReal hα, smul_eq_mul, meanSpend]

/-- **Budgets and supply can be rescaled (Section B.1).** For [`α₁, α₂ > 0`](hyp:h₁,h₂) and [an
equilibrium](hyp:h), [the same allocation is an equilibrium with budgets `α₁ b` and supply `α₂ μ`,
at multipliers and prices `α₁ / α₂` times as large](goal). -/
theorem IsLimitLFM.scale_budget_supply {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (h : IsLimitLFM μ v b β x) :
    IsLimitLFM (ENNReal.ofReal α₂ • μ) v (fun i => α₁ * b i) ((α₁ / α₂) • β) x ∧
      ∀ θ, topBid ((α₁ / α₂) • β) (v · θ) = α₁ / α₂ * topBid β (v · θ) := by
  have hr := div_pos h₁ h₂
  have ht := fun θ => topBid_smul hr.le β (v · θ)
  refine ⟨?_, ht⟩
  exact
    { aesm := fun i => (h.aesm i).smul_measure _
      x_nonneg := fun i => (ae_smul_iff h₂).mpr (h.x_nonneg i)
      win_bid := fun i => (ae_smul_iff h₂).mpr <| (h.win_bid i).mono fun θ hθ hx => by
        rw [ht θ, ← hθ hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
      x_sum_le := (ae_smul_iff h₂).mpr h.x_sum_le
      x_sum_eq := (ae_smul_iff h₂).mpr <| h.x_sum_eq.mono fun θ hθ hp => by
        rw [ht θ] at hp
        exact hθ (pos_of_mul_pos_right hp hr.le)
      beta_pos := fun i => mul_pos hr (h.beta_pos i)
      spend_eq := fun i => by
        rw [meanSpend_smul_measure h₂.le, ← h.spend_eq i]
        simp only [meanSpend, ht]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ => ?_)
        have := h₂.ne'
        field_simp }

private theorem IsLimitFPPE.scale {α : ℝ} (hα : 0 < α) (h : IsLimitFPPE μ v b β x) :
    IsLimitFPPE (ENNReal.ofReal α • μ) v (fun i => α * b i) β x where
  aesm i := (h.aesm i).smul_measure _
  x_nonneg i := (ae_smul_iff hα).mpr (h.x_nonneg i)
  win_bid i := (ae_smul_iff hα).mpr (h.win_bid i)
  x_sum_le := (ae_smul_iff hα).mpr h.x_sum_le
  x_sum_eq := (ae_smul_iff hα).mpr h.x_sum_eq
  beta_nonneg := h.beta_nonneg
  beta_le_one := h.beta_le_one
  spend_le i := by
    rw [meanSpend_smul_measure hα.le]
    exact mul_le_mul_of_nonneg_left (h.spend_le i) hα.le
  beta_eq_one i hi := by
    rw [meanSpend_smul_measure hα.le] at hi
    exact h.beta_eq_one i (lt_of_mul_lt_mul_left hi hα.le)

/-- **Scale invariance of the pacing equilibrium (Section E.1).** For [`α > 0`](hyp:hα), [`(β, x)`
is an FPPE with budgets `α b` and supply `α μ` exactly when it is one with budgets `b` and supply
`μ`](goal). Prices `max_i β i v i` are the same function of `β`. -/
theorem isLimitFPPE_scale_iff {α : ℝ} (hα : 0 < α) :
    IsLimitFPPE (ENNReal.ofReal α • μ) v (fun i => α * b i) β x ↔ IsLimitFPPE μ v b β x := by
  refine ⟨fun h => ?_, fun h => h.scale hα⟩
  have := h.scale (inv_pos.mpr hα)
  rwa [smul_smul, ← ENNReal.ofReal_mul (inv_pos.mpr hα).le, inv_mul_cancel₀ hα.ne',
    ENNReal.ofReal_one, one_smul, funext fun i => inv_mul_cancel_left₀ hα.ne' (b i)] at this

end ExperimentLib.Economics
