module

public import ExperimentLib.Economics.Market.LimitMarket

/-!
# The observed linear Fisher market

`t` items with supply `σ` each are sold to buyers with budgets `b i` and linear values `v i j`.
Buyers demand the best bundle they can afford, ignoring the supply. This file states the equilibrium
by demands and shows that it satisfies the first-order conditions `IsLimitLFM` for `σ` times the
counting measure, so the results on markets over a measure space apply to it.

## Main definitions

* `IsObservedLFM`: equilibrium allocations and prices, by demands.

## Main results

* `IsObservedLFM.exists_isLimitLFM`: the first-order conditions, with multipliers
  `β i = b i / (σ ∑ j, x i j v i j)`.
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

omit [Fintype ι] in
private theorem sum_single_mul [DecidableEq J] (j : J) (c : ℝ) (q : J → ℝ) :
    ∑ k, (Pi.single j c : J → ℝ) k * q k = c * q j := by
  rw [sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) (by simp),
    Pi.single_eq_same]

/-- **Equilibrium by demands implies the first-order conditions.** For [`σ > 0`](hyp:hσ), [positive
budgets](hyp:hb), [nonnegative values](hyp:hv), and [buyers who each want some item](hyp:hv'), [an
equilibrium of the observed Fisher market](hyp:h) [has multipliers `β` that satisfy `IsLimitLFM`,
and its prices are `max_i β i v i j`](goal). -/
theorem IsObservedLFM.exists_isLimitLFM [Nonempty ι] [MeasurableSpace J]
    [MeasurableSingletonClass J] (hσ : 0 < σ) (hb : ∀ i, 0 < b i) (hv : ∀ i j, 0 ≤ v i j)
    (hv' : ∀ i, ∃ j, 0 < v i j) (h : IsObservedLFM b v σ x p) :
    ∃ β, IsLimitLFM (ENNReal.ofReal σ • Measure.count) v b β x ∧
      (∀ i, β i = b i / (σ * ∑ j, x i j * v i j)) ∧ ∀ j, p j = topBid β (v · j) := by
  classical
  set u : ι → ℝ := fun i => ∑ j, x i j * v i j with hu
  -- free items are worthless to everybody
  have hfree : ∀ i j, p j = 0 → v i j = 0 := by
    intro i j hj
    have := h.opt i (fun k => x i k + (Pi.single j 1 : J → ℝ) k) (fun k =>
      add_nonneg (h.x_nonneg i k) (by by_cases hk : k = j <;> simp [hk])) (by
        simp only [add_mul, sum_add_distrib, sum_single_mul, hj, mul_zero, add_zero]
        exact h.spend_le i)
    simp only [add_mul, sum_add_distrib, sum_single_mul, one_mul] at this
    exact le_antisymm (by linarith) (hv i j)
  have hone : ∀ i j, 0 < p j → b i * v i j ≤ σ * u i * p j := by
    intro i j hj
    have hc : 0 < σ * p j := mul_pos hσ hj
    have := h.opt i (Pi.single j (b i / (σ * p j))) (fun k => by
      by_cases hk : k = j
      · subst hk; simpa using (div_pos (hb i) hc).le
      · simp [hk]) (by
        rw [sum_single_mul]
        have := hσ.ne'; have := hj.ne'
        exact (by field_simp : σ * (b i / (σ * p j) * p j) = b i).le)
    rw [sum_single_mul, div_mul_eq_mul_div, div_le_iff₀ hc] at this
    calc b i * v i j ≤ u i * (σ * p j) := this
      _ = _ := by ring
  have hbest : ∀ i j, b i * v i j ≤ σ * u i * p j := fun i j => by
    rcases (h.price_nonneg j).eq_or_lt with hj | hj
    · rw [← hj, hfree i j hj.symm, mul_zero, mul_zero]
    · exact hone i j hj
  have hupos : ∀ i, 0 < u i := by
    intro i
    obtain ⟨j, hj⟩ := hv' i
    have hp : 0 < p j := (h.price_nonneg j).lt_of_ne fun h0 => hj.ne' (hfree i j h0.symm)
    have h1 := (mul_pos (hb i) hj).trans_le (hone i j hp)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h1 hp.le) hσ.le
  have hswap : ∀ (i : ι) (c : ℝ), ∑ j, x i j * (c * p j) = c * ∑ j, x i j * p j := fun i c => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hspend : ∀ i, σ * ∑ j, x i j * p j = b i := by
    intro i
    refine le_antisymm (h.spend_le i) (le_of_mul_le_mul_right ?_ (hupos i))
    calc b i * u i = ∑ j, x i j * (b i * v i j) := by
          rw [hu, mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, x i j * (σ * u i * p j) :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbest i j) (h.x_nonneg i j)
      _ = σ * (∑ j, x i j * p j) * u i := by rw [hswap]; ring
  have htight : ∀ i j, 0 < x i j → b i * v i j = σ * u i * p j := by
    intro i j hx
    have h0 : ∑ j, x i j * (σ * u i * p j - b i * v i j) = 0 := by
      have e : ∑ j, x i j * (σ * u i * p j - b i * v i j) =
          (σ * ∑ j, x i j * p j) * u i - b i * u i := by
        have e' : ∑ j, x i j * (b i * v i j) = b i * u i := by
          rw [hu, mul_sum]; exact sum_congr rfl fun j _ => by ring
        simp only [mul_sub, sum_sub_distrib]
        rw [hswap, e']
        ring
      rw [e, hspend, sub_self]
    have h1 := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (h.x_nonneg i j) (sub_nonneg.mpr (hbest i j))).mp h0 j (mem_univ j)
    linarith [(mul_eq_zero.mp h1).resolve_left hx.ne']
  set β : ι → ℝ := fun i => b i / (σ * u i) with hβ
  have hσu : ∀ i, 0 < σ * u i := fun i => mul_pos hσ (hupos i)
  have hle : ∀ i j, β i * v i j ≤ p j := fun i j => by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ (hσu i)]
    linarith [hbest i j]
  have heq : ∀ i j, 0 < x i j → β i * v i j = p j := fun i j hx => by
    rw [hβ, div_mul_eq_mul_div, div_eq_iff (hσu i).ne']
    linarith [htight i j hx]
  have hβ0 : ∀ i, 0 < β i := fun i => div_pos (hb i) (hσu i)
  have hsum : ∀ j, 0 < p j → ∑ i, x i j = 1 := by
    intro j hj
    have h1 := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (h.price_nonneg j) (sub_nonneg.mpr (h.x_sum_le j))).mp h.clears j (mem_univ j)
    linarith [(mul_eq_zero.mp h1).resolve_left hj.ne']
  have hp : ∀ j, p j = topBid β (v · j) := by
    intro j
    refine le_antisymm ?_ (topBid_le fun i => hle i j)
    rcases (h.price_nonneg j).eq_or_lt with hj | hj
    · rw [← hj]
      exact topBid_nonneg (fun i => (hβ0 i).le) fun i => hv i j
    · obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < x i j := by
        by_contra hcon
        push Not at hcon
        linarith [hsum j hj, sum_nonpos hcon]
      rw [← heq i j hi]
      exact le_topBid β (v · j) i
  refine ⟨β, ?_, fun i => rfl, hp⟩
  exact
    { aesm := fun i => (Measurable.of_discrete).aestronglyMeasurable
      x_nonneg := fun i => (ae_smul_count_iff hσ).mpr (h.x_nonneg i)
      win_bid := fun i => (ae_smul_count_iff hσ).mpr fun j hx => by rw [heq i j hx, hp j]
      x_sum_le := (ae_smul_count_iff hσ).mpr h.x_sum_le
      x_sum_eq := (ae_smul_count_iff hσ).mpr fun j hj => hsum j (by rwa [hp j])
      beta_pos := hβ0
      spend_eq := fun i => by
        rw [meanSpend, integral_smul_count hσ.le]
        simp only [← hp]
        exact hspend i }

end ExperimentLib.Economics
