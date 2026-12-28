module

public import ExperimentLib.Economics.Market.EisenbergGale

/-!
# The observed first-price pacing equilibrium with the supply kept separate

`ExperimentLib.Economics.IsFPPE` folds each item's supply into the values, which hides how prices
and revenue scale with the supply. This file states the observed (finite) FPPE with the supply per
item `σ` and the price `p` as separate arguments, shows that it is the folded definition, and
proves how it scales in budgets, values, and supply.

Older PaperLib releases had the same definition, `GameTheory.IsFiniteFPPE`, with a
budget-and-supply scaling theorem but no value scaling. The pinned release does not have it.

## Main definitions

* `IsObservedFPPE`: the observed FPPE of budgets `b`, values `v`, and supply `σ` per item.

## Main results

* `isObservedFPPE_iff`: for `σ > 0` and positive budgets it is `IsFPPE` at values `σ v`.
* `isObservedFPPE_scale_budget_value`: scaling budgets and values by `α` scales prices by `α`.
* `isObservedFPPE_scale_value_supply`: scaling values by `α` and supply by `1/α` scales prices by
  `α`.
* `not_isObservedFPPE_scale_value_supply_printed`: the prices do change when `α ≠ 1` and some price
  is nonzero.

## References

* [conitzer2022pacing] Conitzer et al., "Pacing Equilibrium in First Price Auction Markets"
  (Management Science 2022): the definition.
* [liao2023statistical] Liao and Kroer, "Statistical Inference and A/B Testing for First-Price
  Pacing Equilibria" (ICML 2023): Definition 3 and Lemma 5.
-/

open Finset

@[expose] public section

namespace ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]

/-- [`(β, p, x)` is an observed FPPE](goal) of the finite item set `J` with
[budgets `b`](hyp:b), [values `v`](hyp:v) and [supply `σ` per item](hyp:σ). The price `p j` is per
unit of supply. (Definition 3 of Liao and Kroer 2023, which prints `x` for `v` on the right of the
first-price condition.) -/
structure IsObservedFPPE (b : ι → ℝ) (v : ι → J → ℝ) (σ : ℝ) (β : ι → ℝ) (p : J → ℝ)
    (x : ι → J → ℝ) : Prop where
  beta_nonneg : ∀ i, 0 ≤ β i
  beta_le_one : ∀ i, β i ≤ 1
  x_nonneg : ∀ i j, 0 ≤ x i j
  x_le_one : ∀ i j, x i j ≤ 1
  price_eq : ∀ j, p j = auctionPrice v β j
  win_bid : ∀ i j, 0 < x i j → β i * v i j = auctionPrice v β j
  spend_le : ∀ i, σ * ∑ j, x i j * p j ≤ b i
  x_sum_le : ∀ j, ∑ i, x i j ≤ 1
  beta_eq_one : ∀ i, σ * ∑ j, x i j * p j < b i → β i = 1
  x_sum_eq : ∀ j, 0 < p j → ∑ i, x i j = 1

variable {b : ι → ℝ} {v : ι → J → ℝ} {σ : ℝ} {β : ι → ℝ} {p : J → ℝ} {x : ι → J → ℝ}

/-- With [positive budgets](hyp:hb), [an observed FPPE](hyp:h) has [positive
multipliers](goal): a buyer with `βᵢ = 0` would spend nothing, and so would not be paced. -/
theorem IsObservedFPPE.beta_pos (hb : ∀ i, 0 < b i) (h : IsObservedFPPE b v σ β p x) (i : ι) :
    0 < β i := by
  refine lt_of_le_of_ne (h.beta_nonneg i) fun h0 => ?_
  have hs : ∑ j, x i j * p j = 0 := sum_eq_zero fun j _ => by
    rcases (h.x_nonneg i j).eq_or_lt with hx | hx
    · rw [← hx, zero_mul]
    · rw [h.price_eq j, ← h.win_bid i j hx, ← h0, zero_mul, mul_zero]
  have h1 := h.beta_eq_one i (by rw [hs, mul_zero]; exact hb i)
  rw [h1] at h0
  exact zero_ne_one h0

/-- **The two forms of the observed FPPE agree.** For [`σ > 0`](hyp:hσ) and [positive
budgets](hyp:hb), [`(β, p, x)` is an observed FPPE of `(b, v, σ)` iff `(β, x)` is an `IsFPPE` of
the folded values `σ v` and `p` is the first price](goal). -/
theorem isObservedFPPE_iff (hσ : 0 < σ) (hb : ∀ i, 0 < b i) :
    IsObservedFPPE b v σ β p x ↔
      IsFPPE (fun i j => σ * v i j) b β x ∧ ∀ j, p j = auctionPrice v β j := by
  constructor
  · intro h
    have hs : ∀ i, auctionSpend (fun i j => σ * v i j) β x i = σ * ∑ j, x i j * p j := fun i => by
      rw [auctionSpend_scale hσ.le, auctionSpend]
      simp only [h.price_eq]
    refine ⟨?_, h.price_eq⟩
    exact
      { pos := h.beta_pos hb
        le_one := h.beta_le_one
        x_nonneg := h.x_nonneg
        x_sum_le := h.x_sum_le
        win_bid := fun i j hx => by
          rw [auctionPrice_scale hσ.le, ← h.win_bid i j hx]; ring
        x_sum_eq := fun j hp => by
          rw [auctionPrice_scale hσ.le, ← h.price_eq j] at hp
          exact h.x_sum_eq j (pos_of_mul_pos_right hp hσ.le)
        spend_le := fun i => by rw [hs]; exact h.spend_le i
        spend_eq := fun i hi => by
          rw [hs]
          refine le_antisymm (h.spend_le i) (not_lt.mp fun hlt => ?_)
          exact hi.ne (h.beta_eq_one i hlt) }
  · rintro ⟨h, hp⟩
    have hs : ∀ i, auctionSpend (fun i j => σ * v i j) β x i = σ * ∑ j, x i j * p j := fun i => by
      rw [auctionSpend_scale hσ.le, auctionSpend]
      simp only [hp]
    exact
      { beta_nonneg := fun i => (h.pos i).le
        beta_le_one := h.le_one
        x_nonneg := h.x_nonneg
        x_le_one := fun i j =>
          (single_le_sum (fun i' _ => h.x_nonneg i' j) (mem_univ i)).trans (h.x_sum_le j)
        price_eq := hp
        win_bid := fun i j hx => by
          have hw := h.win_bid i j hx
          rw [auctionPrice_scale hσ.le] at hw
          exact mul_left_cancel₀ hσ.ne' (by linarith)
        spend_le := fun i => by rw [← hs]; exact h.spend_le i
        x_sum_le := h.x_sum_le
        beta_eq_one := fun i hlt => by
          rw [← hs] at hlt
          refine le_antisymm (h.le_one i) (not_lt.mp fun hi => ?_)
          exact hlt.ne (h.spend_eq i hi)
        x_sum_eq := fun j hpj => h.x_sum_eq j (by
          rw [auctionPrice_scale hσ.le, ← hp j]; exact mul_pos hσ hpj) }

/-- Scaling values by [`α > 0`](hyp:hα), supply by [`c > 0`](hyp:hc) and budgets by `c α` sends
[an observed FPPE](hyp:h) `(β, p, x)` to [the observed FPPE `(β, α p, x)`](goal). -/
theorem IsObservedFPPE.scale {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (h : IsObservedFPPE b v σ β p x) :
    IsObservedFPPE (fun i => c * α * b i) (fun i j => α * v i j) (c * σ) β
      (fun j => α * p j) x := by
  have hs : ∀ i, c * σ * ∑ j, x i j * (α * p j) = c * α * (σ * ∑ j, x i j * p j) := fun i => by
    have : ∑ j, x i j * (α * p j) = α * ∑ j, x i j * p j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hcα : 0 < c * α := mul_pos hc hα
  exact
    { beta_nonneg := h.beta_nonneg
      beta_le_one := h.beta_le_one
      x_nonneg := h.x_nonneg
      x_le_one := h.x_le_one
      price_eq := fun j => by rw [auctionPrice_scale hα.le, h.price_eq j]
      win_bid := fun i j hx => by
        rw [auctionPrice_scale hα.le, ← h.win_bid i j hx]; ring
      spend_le := fun i => by
        rw [hs]; exact mul_le_mul_of_nonneg_left (h.spend_le i) hcα.le
      x_sum_le := h.x_sum_le
      beta_eq_one := fun i hlt => by
        rw [hs] at hlt
        exact h.beta_eq_one i (lt_of_mul_lt_mul_left hlt hcα.le)
      x_sum_eq := fun j hp => h.x_sum_eq j (pos_of_mul_pos_right hp hα.le) }

/-- **Scaling budgets and values (Liao and Kroer 2023, Lemma 5, first display).** For
[`α > 0`](hyp:hα) and [an observed FPPE `(β, p, x)` of `(b, v, σ)`](hyp:h), [`(β, α p, x)` is an
observed FPPE of `(α b, α v, σ)`](goal). -/
theorem isObservedFPPE_scale_budget_value {α : ℝ} (hα : 0 < α)
    (h : IsObservedFPPE b v σ β p x) :
    IsObservedFPPE (fun i => α * b i) (fun i j => α * v i j) σ β (fun j => α * p j) x := by
  simpa only [one_mul] using h.scale hα one_pos

/-- **Scaling values and supply (Liao and Kroer 2023, Lemma 5, second display, with the price
corrected).** For
[`α > 0`](hyp:hα) and [an observed FPPE `(β, p, x)` of `(b, v, σ)`](hyp:h), [`(β, α p, x)` is an
observed FPPE of `(b, α v, σ/α)`](goal). The paper prints the price as `p`. -/
theorem isObservedFPPE_scale_value_supply {α : ℝ} (hα : 0 < α)
    (h : IsObservedFPPE b v σ β p x) :
    IsObservedFPPE b (fun i j => α * v i j) (1 / α * σ) β (fun j => α * p j) x := by
  have h' := h.scale hα (one_div_pos.mpr hα)
  simpa only [one_div_mul_cancel hα.ne', one_mul] using h'

/-- **The prices change when values and supply are rescaled** (Lemma 5 of Liao and Kroer 2023 prints
them as unchanged). For [`α > 0`](hyp:hα), [`α ≠ 1`](hyp:hα1) and
[an observed FPPE](hyp:h) with [a nonzero price](hyp:hp), [`(β, p, x)` is not an observed FPPE of
`(b, α v, σ/α)`](goal): the first price there is `α p`. -/
theorem not_isObservedFPPE_scale_value_supply_printed {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (h : IsObservedFPPE b v σ β p x) {j : J} (hp : p j ≠ 0) :
    ¬ IsObservedFPPE b (fun i j => α * v i j) (1 / α * σ) β p x := by
  intro h'
  have e := h'.price_eq j
  rw [auctionPrice_scale hα.le, ← h.price_eq j] at e
  exact hα1 (mul_right_cancel₀ hp (by linarith))

end ExperimentLib.Economics
