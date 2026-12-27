module

public import ExperimentLib.Economics.Market.LimitEquilibrium

/-!
# The observed linear Fisher market

`t` items with supply `σ` each are sold to buyers with budgets `b i` and linear values `v i j`.
Buyers demand the best bundle they can afford, ignoring the supply. This file states the equilibrium
by demands and shows that it is a market on a measure space, for `σ` times the counting measure, so
the results on markets over a measure space apply to it.

## Main definitions

* `IsObservedLFM`: equilibrium allocations and prices, by demands.

## Main results

* `isObservedLFM_iff_isEquilibrium`, `isObservedLFM_iff_isLimitLFM`: the observed market is a market
  on a measure space, by demands and by first-order conditions.
* `IsObservedLFM.scale_value`, `IsObservedLFM.scale_budget_supply`: scale invariance.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Definition 2 and Section B.1.
-/

open Finset MeasureTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- [`(x, p)` is an equilibrium of the observed linear Fisher market](goal) with [budgets
`b`](hyp:b), [values `v`](hyp:v), and [supply `σ` per item](hyp:σ). Item `j` is sold in shares `x i
j`, at most one in total, and has price zero if some of it is unsold; each buyer's bundle is the
best nonnegative one that costs at most `b i`. -/
structure IsObservedLFM (b : ι → ℝ) (v : ι → J → ℝ) (σ : ℝ) (x : ι → J → ℝ) (p : J → ℝ) :
    Prop where
  price_nonneg : ∀ j, 0 ≤ p j
  x_nonneg : ∀ i j, 0 ≤ x i j
  x_sum_le : ∀ j, ∑ i, x i j ≤ 1
  clears : ∑ j, p j * (1 - ∑ i, x i j) = 0
  spend_le : ∀ i, σ * ∑ j, x i j * p j ≤ b i
  opt : ∀ i (z : J → ℝ), (∀ j, 0 ≤ z j) → σ * ∑ j, z j * p j ≤ b i →
    ∑ j, z j * v i j ≤ ∑ j, x i j * v i j

variable {b : ι → ℝ} {v : ι → J → ℝ} {σ : ℝ} {x : ι → J → ℝ} {p : J → ℝ}

/-- **Values can be rescaled buyer by buyer (Section B.1).** -/
theorem IsObservedLFM.scale_value {α : ι → ℝ} (hα : ∀ i, 0 < α i) (h : IsObservedLFM b v σ x p) :
    IsObservedLFM b (fun i j => α i * v i j) σ x p where
  price_nonneg := h.price_nonneg
  x_nonneg := h.x_nonneg
  x_sum_le := h.x_sum_le
  clears := h.clears
  spend_le := h.spend_le
  opt i z hz hs := by
    have := mul_le_mul_of_nonneg_left (h.opt i z hz hs) (hα i).le
    simpa only [mul_sum, mul_left_comm] using this

/-- **Budgets and supply can be rescaled (Section B.1).** With budgets `α₁ b` and supply `α₂ σ` the
allocation stays and the prices are multiplied by `α₁ / α₂`. -/
theorem IsObservedLFM.scale_budget_supply {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (h : IsObservedLFM b v σ x p) :
    IsObservedLFM (fun i => α₁ * b i) v (α₂ * σ) x fun j => α₁ / α₂ * p j := by
  have key : ∀ z : J → ℝ, α₂ * σ * ∑ j, z j * (α₁ / α₂ * p j) = α₁ * (σ * ∑ j, z j * p j) := by
    intro z
    have : ∑ j, z j * (α₁ / α₂ * p j) = α₁ / α₂ * ∑ j, z j * p j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    field_simp
  exact
    { price_nonneg := fun j => mul_nonneg (div_pos h₁ h₂).le (h.price_nonneg j)
      x_nonneg := h.x_nonneg
      x_sum_le := h.x_sum_le
      clears := by simp only [mul_assoc, ← mul_sum, h.clears, mul_zero]
      spend_le := fun i => by
        rw [key]; exact mul_le_mul_of_nonneg_left (h.spend_le i) h₁.le
      opt := fun i z hz hs => by
        rw [key] at hs
        exact h.opt i z hz (le_of_mul_le_mul_left hs h₁) }

/-! ### The observed market as a market on a measure space -/

variable [Nonempty ι] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Fintype ι] [Nonempty ι] in
private theorem pair_smul_count (hσ : 0 ≤ σ) (w y : J → ℝ) :
    Continuum.pair (ENNReal.ofReal σ • Measure.count) w y = σ * ∑ j, y j * w j := by
  rw [Continuum.pair, integral_smul_count hσ]
  simp only [mul_comm]

omit [Fintype ι] [Nonempty ι] in
private theorem isBundle_smul_count_iff (hσ : 0 < σ) {y : J → ℝ} :
    Continuum.IsBundle (ENNReal.ofReal σ • Measure.count) y ↔ ∀ j, 0 ≤ y j := by
  refine ⟨fun h => (ae_smul_count_iff hσ).mp h.nonneg, fun h =>
    ⟨(Measurable.of_discrete).aestronglyMeasurable, (ae_smul_count_iff hσ).mpr h,
      ∑ j, y j, (ae_smul_count_iff hσ).mpr fun j => single_le_sum (fun k _ => h k) (mem_univ j)⟩⟩

omit [Fintype ι] [Nonempty ι] [MeasurableSingletonClass J] in
theorem isFiniteMeasure_smul_count (σ : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal σ • (Measure.count : Measure J)) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

omit [Nonempty ι] in
/-- [The observed market is an equilibrium by demands for `σ` times the counting measure](goal). -/
theorem isObservedLFM_iff_isEquilibrium (hσ : 0 < σ) :
    IsObservedLFM b v σ x p ↔
      Continuum.IsEquilibrium (ENNReal.ofReal σ • Measure.count) v b x p := by
  have hd : ∀ i, x i ∈ Continuum.demand (ENNReal.ofReal σ • Measure.count) (v i) p (b i) ↔
      (∀ j, 0 ≤ x i j) ∧ σ * ∑ j, x i j * p j ≤ b i ∧ ∀ z : J → ℝ, (∀ j, 0 ≤ z j) →
        σ * ∑ j, z j * p j ≤ b i → ∑ j, z j * v i j ≤ ∑ j, x i j * v i j := fun i => by
    simp only [Continuum.demand, Set.mem_ofPred_eq, isBundle_smul_count_iff hσ,
      pair_smul_count hσ.le, mul_le_mul_iff_right₀ hσ]
  have := isFiniteMeasure_smul_count (J := J) σ
  constructor
  · intro h
    refine ⟨.of_finite, (ae_smul_count_iff hσ).mpr h.price_nonneg,
      ⟨fun i => (Measurable.of_discrete).aestronglyMeasurable, fun i =>
        (ae_smul_count_iff hσ).mpr (h.x_nonneg i), (ae_smul_count_iff hσ).mpr h.x_sum_le⟩,
      fun i => (hd i).mpr ⟨h.x_nonneg i, h.spend_le i, h.opt i⟩, ?_⟩
    rw [integral_smul_count hσ.le, h.clears, mul_zero]
  · intro h
    have hc := h.clears
    rw [integral_smul_count hσ.le] at hc
    exact ⟨(ae_smul_count_iff hσ).mp h.price_nonneg, fun i => ((hd i).mp (h.mem_demand i)).1,
      (ae_smul_count_iff hσ).mp h.feasible.sum_le, (mul_eq_zero.mp hc).resolve_left hσ.ne',
      fun i => ((hd i).mp (h.mem_demand i)).2.1, fun i => ((hd i).mp (h.mem_demand i)).2.2⟩

/-- **The observed market by first-order conditions.** For [`σ > 0`](hyp:hσ), [positive
budgets](hyp:hb), [values in `[0, V]`](hyp:hv), and [buyers who each want some item](hyp:hv'), [`(x,
p)` is an equilibrium of the observed Fisher market exactly when `x` satisfies `IsLimitLFM` at some
multipliers `β` and `p j = max_i β i v i j`](goal). -/
theorem isObservedLFM_iff_isLimitLFM {V : ℝ} (hσ : 0 < σ) (hb : ∀ i, 0 < b i)
    (hv : IsBoundedValuation v V) (hv' : ∀ i, ∃ j, 0 < v i j) :
    IsObservedLFM b v σ x p ↔ ∃ β, IsLimitLFM (ENNReal.ofReal σ • Measure.count) v b β x ∧
      ∀ j, p j = topBid β (v · j) := by
  have := isFiniteMeasure_smul_count (J := J) σ
  have hpos : ∀ i, 0 < ∫ j, v i j ∂(ENNReal.ofReal σ • Measure.count) := fun i => by
    rw [integral_smul_count hσ.le]
    obtain ⟨j, hj⟩ := hv' i
    exact mul_pos hσ (sum_pos' (fun j _ => hv.nonneg i j) ⟨j, mem_univ j, hj⟩)
  rw [isObservedLFM_iff_isEquilibrium hσ, isEquilibrium_iff_isLimitLFM hv hpos hb]
  simp only [Filter.EventuallyEq, ae_smul_count_iff hσ]

end ExperimentLib.Economics
