/-
# First-price pacing equilibria in a finite market

A first-price auction market has buyers `ι` and items `J`, with values `v i j ≥ 0` (each item's
supply weight folded in). At multipliers `β` the price of item `j` is `max_i β_i v_ij`, and revenue
is the sum of prices. `IsPacedAllocation` says who won at those prices; `IsFPPE` adds budget
feasibility and that paced buyers exhaust their budgets. cslib-frontier's
`CslibFrontier.GameTheory.Market` covers linear Fisher markets and the Eisenberg–Gale program, not
quasi-linear buyers or pacing, so the market is defined here.

## Main definitions

* `auctionPrice`, `auctionRevenue`, `auctionSpend`: prices, revenue and spend at multipliers `β`.
* `IsPacedAllocation`, `IsFPPE`: paced allocations and first-price pacing equilibria.

## Main results

* `revenue_eq_sum_spend`: revenue is total spend in a paced allocation.

## References

* Conitzer, Kroer, Panigrahi, Schrijvers, Stier-Moses, Sodomka and Wilkens, "Pacing Equilibrium
  in First Price Auction Markets" (Management Science 2022).
* Liao and Kroer, "Statistical Inference and A/B Testing for First-Price Pacing Equilibria"
  (ICML 2023).
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

open Finset

@[expose] public section

namespace ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]

/-- The [first-price price of item `j`](goal) at [multipliers `β`](hyp:β) and
[values `v`](hyp:v): `max_i β_i v_ij`. -/
noncomputable def auctionPrice (v : ι → J → ℝ) (β : ι → ℝ) (j : J) : ℝ :=
  univ.sup' univ_nonempty fun i => β i * v i j

/-- The [revenue](goal) `R(β) = ∑_j max_i β_i v_ij` for [values `v`](hyp:v) at
[multipliers `β`](hyp:β). -/
noncomputable def auctionRevenue (v : ι → J → ℝ) (β : ι → ℝ) : ℝ :=
  ∑ j, auctionPrice v β j

/-- The [spend of campaign `i`](goal), `∑_j x_ij p_j`, for [values](hyp:v),
[multipliers](hyp:β) and [allocation](hyp:x). -/
noncomputable def auctionSpend (v : ι → J → ℝ) (β : ι → ℝ) (x : ι → J → ℝ) (i : ι) : ℝ :=
  ∑ j, x i j * auctionPrice v β j

/-- [`(β, x)` is a paced allocation](goal) for [values `v`](hyp:v): multipliers in `(0, 1]`, a
nonnegative allocation of at most one unit of each item, winners pay their bid at the highest
bid, and every item with a positive price is fully allocated. -/
structure IsPacedAllocation (v : ι → J → ℝ) (β : ι → ℝ) (x : ι → J → ℝ) : Prop where
  pos : ∀ i, 0 < β i
  le_one : ∀ i, β i ≤ 1
  x_nonneg : ∀ i j, 0 ≤ x i j
  x_sum_le : ∀ j, ∑ i, x i j ≤ 1
  win_bid : ∀ i j, 0 < x i j → β i * v i j = auctionPrice v β j
  x_sum_eq : ∀ j, 0 < auctionPrice v β j → ∑ i, x i j = 1

/-- [`(β, x)` is a first-price pacing equilibrium](goal) for [values `v`](hyp:v) and
[budgets `b`](hyp:b): a paced allocation, budget feasible, in which a paced campaign exhausts its
budget. -/
structure IsFPPE (v : ι → J → ℝ) (b : ι → ℝ) (β : ι → ℝ) (x : ι → J → ℝ) : Prop
    extends IsPacedAllocation v β x where
  spend_le : ∀ i, auctionSpend v β x i ≤ b i
  spend_eq : ∀ i, β i < 1 → auctionSpend v β x i = b i

variable {v : ι → J → ℝ} {β β' : ι → ℝ} {x x' : ι → J → ℝ}

omit [Fintype J] in
theorem le_auctionPrice (v : ι → J → ℝ) (β : ι → ℝ) (i : ι) (j : J) :
    β i * v i j ≤ auctionPrice v β j :=
  le_sup' (fun i => β i * v i j) (mem_univ i)

omit [Fintype J] in
theorem auctionPrice_nonneg (hv : ∀ i j, 0 ≤ v i j) (hβ : ∀ i, 0 < β i) (j : J) :
    0 ≤ auctionPrice v β j := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (mul_nonneg (hβ i).le (hv i j)).trans (le_auctionPrice v β i j)

/-- **Revenue is total spend.** For [nonnegative values](hyp:hv) and [a paced
allocation](hyp:h), [`R(β) = ∑ᵢ sᵢ`](goal). -/
theorem revenue_eq_sum_spend (hv : ∀ i j, 0 ≤ v i j) (h : IsPacedAllocation v β x) :
    auctionRevenue v β = ∑ i, auctionSpend v β x i := by
  simp only [auctionRevenue, auctionSpend]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  rcases (auctionPrice_nonneg hv h.pos j).eq_or_lt with hp | hp
  · rw [← hp, mul_zero]
  · rw [h.x_sum_eq j hp, one_mul]

end ExperimentLib.Economics
