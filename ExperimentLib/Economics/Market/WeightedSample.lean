module

public import ExperimentLib.Economics.Market.FisherExpansion

/-!
# Sampled markets with weighted items

A bootstrap market gives item `τ` of the sample the weight `w τ`. Its dual objective weights the
highest bids. The weights may be negative.

## Main definitions

* `weightedDual w u b β`: the dual objective with weighted items.
* `IsBoxMin f β`: `β` minimizes `f` over `(0, 1]ⁿ`, the dual program of a pacing market.
* `IsOrthantMin f β`: `β` minimizes `f` over the positive orthant, that of a linear Fisher market.
-/

@[expose] public section

open Finset MeasureTheory

namespace ExperimentLib.Economics

variable {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℕ}

/-- The [dual objective of the market in which the supply of item `τ` is `w τ / t`](goal):
`(1/t) ∑ w τ max_i βᵢ uᵢ τ - ∑ bᵢ log βᵢ`. -/
noncomputable def weightedDual (w : Fin t → ℝ) (u : ι → Fin t → ℝ) (b β : ι → ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, w τ * topBid β (u · τ) - ∑ i, b i * Real.log (β i)

/-- [With unit weights it is the dual objective of the sampled market](goal). -/
theorem weightedDual_one (u : ι → Fin t → ℝ) (b β : ι → ℝ) :
    weightedDual (fun _ => 1) u b β = dualObjective (sampleSupply t) u b β := by
  simp only [weightedDual, dualObjective, meanTopBid, integral_sampleSupply, one_mul]

/-- [`β` minimizes `f` over `(0, 1]ⁿ`](goal). -/
def IsBoxMin (f : (ι → ℝ) → ℝ) (β : ι → ℝ) : Prop :=
  (∀ i, 0 < β i ∧ β i ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, 0 < y i ∧ y i ≤ 1) → f β ≤ f y

/-- [`β` minimizes `f` over the positive orthant](goal). -/
def IsOrthantMin (f : (ι → ℝ) → ℝ) (β : ι → ℝ) : Prop :=
  (∀ i, 0 < β i) ∧ ∀ y : ι → ℝ, (∀ i, 0 < y i) → f β ≤ f y

/-- [The multipliers of a pacing equilibrium of the sample minimize the dual over `(0, 1]ⁿ`](goal),
for [positive budgets](hyp:hb). -/
theorem IsLimitFPPE.isBoxMin {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    {v : ι → Θ → ℝ} {V : ℝ} (hv : IsBoundedValuation v V) {b β : ι → ℝ} (hb : ∀ i, 0 < b i)
    {x : ι → Θ → ℝ} (h : IsLimitFPPE μ v b β x) : IsBoxMin (dualObjective μ v b) β := by
  refine ⟨fun i => ⟨h.beta_pos hb i, h.beta_le_one i⟩, fun y hy => ?_⟩
  have h1 := h.dualObjective_sub_ge hv hb (fun i => (hy i).1) fun i => (hy i).2
  have h2 : 0 ≤ ∑ i, b i * (y i / β i - 1 - Real.log (y i / β i)) :=
    sum_nonneg fun i _ => mul_nonneg (hb i).le (sub_one_sub_log_nonneg
      (div_pos (hy i).1 (h.beta_pos hb i)))
  linarith

/-- [The multipliers of a Fisher market equilibrium minimize the dual over the positive
orthant](goal), for [positive budgets](hyp:hb). -/
theorem IsLimitLFM.isOrthantMin {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]
    {v : ι → Θ → ℝ} {V : ℝ} (hv : IsBoundedValuation v V) {b β : ι → ℝ} (hb : ∀ i, 0 < b i)
    {x : ι → Θ → ℝ} (h : IsLimitLFM μ v b β x) : IsOrthantMin (dualObjective μ v b) β :=
  ⟨h.beta_pos, fun _ hy => h.dualObjective_le hv hb hy⟩

end ExperimentLib.Economics
