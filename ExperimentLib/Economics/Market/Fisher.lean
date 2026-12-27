module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Linear Fisher markets

Buyers `ι` with budgets `B` and values `v` share divisible items `J` with supplies `s`. A market
equilibrium is a price vector and an allocation of the whole supply in which every buyer holds a
best affordable bundle. In `IsEquilibrium` buyers are supply-aware: they only consider bundles
`y ≤ s`. `IsWalrasian` drops that cap. `IsEquilibriumOn` restricts bundles to a set `D` (for
indivisible items) and values leftover money at the rate `q` (`q = 1` is the quasi-linear market).

cslib-frontier (`CslibFrontier.GameTheory.Market.EisenbergGale` and `.Welfare`) has the theory of
equilibria without supply caps for nondegenerate linear markets, but not the supply-aware ones. That
library is searched, not imported, here, so the few facts about the Eisenberg–Gale program needed
below are proved again, from the variational inequality `IsEGOptimal.sum_ratio_le`.

## Main definitions

* `value`, `cost`, `util`: the value and the cost of a bundle; utility with leftover money.
* `IsFeasible`, `budgetSet`, `demand`, `IsEquilibrium`, `IsWalrasian`, `IsEquilibriumOn`.
* `IsEGOptimal`: solutions of the Eisenberg–Gale program with positive utilities.

## Main results

* `IsEquilibriumOn.exists_util_le`: no feasible allocation is strictly better for every buyer.
* `IsEquilibriumOn.util_le_of_budget_le`: no envy toward buyers with smaller budgets.
* `IsEquilibrium.share_le`: every buyer gets the value of a budget-proportional share.
* `IsEGOptimal.sum_ratio_le`: `∑ Bᵢ uᵢ(yᵢ)/uᵢ(xᵢ) ≤ ∑ Bᵢ` for every feasible `y`.
* `IsEGOptimal.isWalrasian`, `IsWalrasian.isEGOptimal`: the program computes the equilibria without
  supply caps. `IsEGOptimal.value_eq`, `IsWalrasian.price_eq`: unique utilities and prices.
* `exists_isEGOptimal`: existence. `exists_isWalrasian_iff_prod_max`: with equal budgets, these
  equilibria are the maximizers of Nash welfare.

## References

* Eisenberg and Gale, "Consensus of subjective probabilities: the pari-mutuel method" (1959).
* Kroer, Peysakhovich, Sodomka, and Stier-Moses, "Computing Large Market Equilibria Using
  Abstractions" (2021) [kroer2021computing].
-/

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Economics.Fisher

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-! ### Definitions -/

/-- The linear [value](goal) `∑_j v_ij y_j` of [bundle `y`](hyp:y) to buyer `i`. -/
def value (v : ι → J → ℝ) (i : ι) (y : J → ℝ) : ℝ := ∑ j, v i j * y j

/-- The [cost](goal) `∑_j p_j y_j` of [bundle `y`](hyp:y) at [prices `p`](hyp:p). -/
def cost (p y : J → ℝ) : ℝ := ∑ j, p j * y j

/-- [Utility when leftover money is worth `q` per unit](goal): `∑_j v_ij y_j + q (Bᵢ − p · y)`.
The linear market has `q = 0`, the quasi-linear market `q = 1`. -/
def util (v : ι → J → ℝ) (B : ι → ℝ) (p : J → ℝ) (q : ℝ) (i : ι) (y : J → ℝ) : ℝ :=
  value v i y + q * (B i - cost p y)

/-- [Supply-feasible allocations](goal): nonnegative, with at most `s_j` of each item. -/
structure IsFeasible (s : J → ℝ) (x : ι → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  sum_le : ∀ j, ∑ i, x i j ≤ s j

/-- [The bundles `0 ≤ y ≤ s` that cost at most `b`](goal). -/
def budgetSet (s p : J → ℝ) (b : ℝ) : Set (J → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ cost p y ≤ b ∧ ∀ j, y j ≤ s j}

/-- [The supply-aware demand of buyer `i`](goal): the best bundles in the budget set. -/
def demand (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (i : ι) : Set (J → ℝ) :=
  {y | y ∈ budgetSet s p (B i) ∧ ∀ z ∈ budgetSet s p (B i), value v i z ≤ value v i y}

/-- [Market equilibrium](goal): nonnegative prices, demanded bundles, and a full allocation. -/
structure IsEquilibrium (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (x : ι → J → ℝ) : Prop where
  price_nonneg : ∀ j, 0 ≤ p j
  mem_demand : ∀ i, x i ∈ demand v B s p i
  full : ∀ j, ∑ i, x i j = s j

/-- [Market equilibrium without supply caps in the demand](goal): bundles compete with every
affordable bundle, also those larger than the supply. -/
structure IsWalrasian (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ) (x : ι → J → ℝ) : Prop where
  price_nonneg : ∀ j, 0 ≤ p j
  nonneg : ∀ i j, 0 ≤ x i j
  cost_le : ∀ i, cost p (x i) ≤ B i
  opt : ∀ i (z : J → ℝ), (∀ j, 0 ≤ z j) → cost p z ≤ B i → value v i z ≤ value v i (x i)
  full : ∀ j, ∑ i, x i j = s j

/-- [Supply-aware equilibrium with bundles in `D` and leftover money worth `q`](goal). -/
structure IsEquilibriumOn (D : Set (J → ℝ)) (q : ℝ) (v : ι → J → ℝ) (B : ι → ℝ) (s p : J → ℝ)
    (x : ι → J → ℝ) : Prop where
  price_nonneg : ∀ j, 0 ≤ p j
  mem : ∀ i, x i ∈ D
  mem_budget : ∀ i, x i ∈ budgetSet s p (B i)
  opt : ∀ i, ∀ z ∈ D, z ∈ budgetSet s p (B i) → util v B p q i z ≤ util v B p q i (x i)
  full : ∀ j, ∑ i, x i j = s j

/-- [Solutions of the Eisenberg–Gale program](goal) `max ∑ᵢ Bᵢ log(vᵢ · xᵢ)` over feasible
allocations, where the maximum is over allocations with positive utilities (at zero utility the
objective is `−∞`, which `Real.log` does not see). -/
structure IsEGOptimal (v : ι → J → ℝ) (B : ι → ℝ) (s : J → ℝ) (x : ι → J → ℝ) : Prop
    extends IsFeasible s x where
  pos : ∀ i, 0 < value v i (x i)
  max : ∀ y : ι → J → ℝ, IsFeasible s y → (∀ i, 0 < value v i (y i)) →
    ∑ i, B i * Real.log (value v i (y i)) ≤ ∑ i, B i * Real.log (value v i (x i))

variable {v : ι → J → ℝ} {B : ι → ℝ} {s p p' : J → ℝ} {x x' y : ι → J → ℝ} {q : ℝ}
  {D : Set (J → ℝ)}

/-! ### Basic facts -/

omit [Fintype ι] in
theorem util_zero (i : ι) (z : J → ℝ) : util v B p 0 i z = value v i z := by simp [util]

omit [Fintype ι] in
theorem value_nonneg (hv : ∀ i j, 0 ≤ v i j) (i : ι) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 ≤ value v i z := sum_nonneg fun j _ => mul_nonneg (hv i j) (hz j)

omit [Fintype ι] in
theorem value_mono (hv : ∀ i j, 0 ≤ v i j) (i : ι) {z w : J → ℝ} (hz : ∀ j, z j ≤ w j) :
    value v i z ≤ value v i w :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (hv i j)

omit [Fintype ι] in
theorem value_smul (i : ι) (c : ℝ) (z : J → ℝ) :
    value v i (fun j => c * z j) = c * value v i z := by
  rw [value, value, mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem cost_smul (c : ℝ) (z : J → ℝ) : cost p (fun j => c * z j) = c * cost p z := by
  rw [cost, cost, mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem cost_mono (hp : ∀ j, 0 ≤ p j) {z w : J → ℝ} (hz : ∀ j, z j ≤ w j) :
    cost p z ≤ cost p w := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (hp j)

theorem sum_cost (p : J → ℝ) (y : ι → J → ℝ) :
    ∑ i, cost p (y i) = cost p (fun j => ∑ i, y i j) := by
  simp only [cost, mul_sum]; exact sum_comm

omit [Fintype J] in
theorem IsFeasible.le (h : IsFeasible s x) (i : ι) (j : J) : x i j ≤ s j :=
  (single_le_sum (f := fun i => x i j) (fun i' _ => h.nonneg i' j) (mem_univ i)).trans (h.sum_le j)

theorem isEquilibrium_iff_on :
    IsEquilibrium v B s p x ↔ IsEquilibriumOn Set.univ 0 v B s p x := by
  constructor
  · intro h
    exact ⟨h.price_nonneg, fun _ => Set.mem_univ _, fun i => (h.mem_demand i).1,
      fun i z _ hz => by simpa only [util_zero] using (h.mem_demand i).2 z hz, h.full⟩
  · intro h
    exact ⟨h.price_nonneg, fun i => ⟨h.mem_budget i, fun z hz => by
      simpa only [util_zero] using h.opt i z (Set.mem_univ _) hz⟩, h.full⟩

theorem IsEquilibriumOn.isFeasible (h : IsEquilibriumOn D q v B s p x) : IsFeasible s x :=
  ⟨fun i => (h.mem_budget i).1, fun j => (h.full j).le⟩

theorem IsEquilibrium.isFeasible (h : IsEquilibrium v B s p x) : IsFeasible s x :=
  (isEquilibrium_iff_on.mp h).isFeasible

theorem IsWalrasian.isFeasible (h : IsWalrasian v B s p x) : IsFeasible s x :=
  ⟨h.nonneg, fun j => (h.full j).le⟩

/-- [An equilibrium without supply caps](hyp:h) [is an equilibrium](goal) for supply-aware
buyers. The converse fails. -/
theorem IsWalrasian.isEquilibrium (h : IsWalrasian v B s p x) : IsEquilibrium v B s p x :=
  ⟨h.price_nonneg, fun i => ⟨⟨h.nonneg i, h.cost_le i, h.isFeasible.le i⟩,
    fun z hz => h.opt i z hz.1 hz.2.1⟩, h.full⟩

/-! ### Welfare and fairness of supply-aware equilibria -/

/-- [The whole supply costs at most the sum of the budgets](goal) in equilibrium. -/
theorem IsEquilibriumOn.cost_supply_le (h : IsEquilibriumOn D q v B s p x) :
    cost p s ≤ ∑ i, B i := by
  have : cost p s = ∑ i, cost p (x i) := by
    rw [sum_cost]; congr 1; funext j; exact (h.full j).symm
  rw [this]
  exact sum_le_sum fun i _ => (h.mem_budget i).2.1

/-- In [any feasible allocation `y`](hyp:hy), [some buyer can afford their bundle at the
equilibrium prices](goal). -/
theorem IsEquilibriumOn.exists_cost_le [Nonempty ι] (h : IsEquilibriumOn D q v B s p x)
    (hy : IsFeasible s y) : ∃ i, cost p (y i) ≤ B i := by
  by_contra hne
  push Not at hne
  have h1 : ∑ i, B i < ∑ i, cost p (y i) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => hne i
  rw [sum_cost] at h1
  linarith [cost_mono h.price_nonneg hy.sum_le, h.cost_supply_le]

/-- **No strong Pareto improvement.** For [an equilibrium](hyp:h) and [a feasible
allocation](hyp:hy) [of allowed bundles](hyp:hD), [some buyer does not gain](goal). -/
theorem IsEquilibriumOn.exists_util_le [Nonempty ι] (h : IsEquilibriumOn D q v B s p x)
    (hy : IsFeasible s y) (hD : ∀ i, y i ∈ D) :
    ∃ i, util v B p q i (y i) ≤ util v B p q i (x i) := by
  obtain ⟨i, hi⟩ := h.exists_cost_le hy
  exact ⟨i, h.opt i _ (hD i) ⟨hy.nonneg i, hi, hy.le i⟩⟩

/-- **No envy toward a poorer buyer.** At [an equilibrium](hyp:h), [buyer `i` does not prefer the
bundle of buyer `k`](goal) if [`B_k ≤ Bᵢ`](hyp:hB). -/
theorem IsEquilibriumOn.util_le_of_budget_le (h : IsEquilibriumOn D q v B s p x) {i k : ι}
    (hB : B k ≤ B i) : util v B p q i (x k) ≤ util v B p q i (x i) :=
  h.opt i _ (h.mem k) ⟨(h.mem_budget k).1, (h.mem_budget k).2.1.trans hB, (h.mem_budget k).2.2⟩

/-- **Maximin share.** At [an equilibrium](hyp:h) with [equal budgets](hyp:hB), [every feasible
allocation has a bundle that buyer `i` does not prefer to their own](goal). -/
theorem IsEquilibriumOn.exists_util_le_of_budget_eq [Nonempty ι]
    (h : IsEquilibriumOn D q v B s p x) (hB : ∀ i k, B i = B k) (hy : IsFeasible s y)
    (hD : ∀ i, y i ∈ D) (i : ι) : ∃ k, util v B p q i (y k) ≤ util v B p q i (x i) := by
  obtain ⟨k, hk⟩ := h.exists_cost_le hy
  exact ⟨k, h.opt i _ (hD k) ⟨hy.nonneg k, hk.trans (hB k i).le, hy.le k⟩⟩

/-- **Budget-proportional share.** At [an equilibrium](hyp:h) with [nonnegative
budgets](hyp:hB) and [supplies](hyp:hs), [`Bᵢ · uᵢ(s) ≤ (∑ B) · uᵢ(xᵢ)`](goal). -/
theorem IsEquilibrium.share_le (h : IsEquilibrium v B s p x) (hB : ∀ i, 0 ≤ B i)
    (hs : ∀ j, 0 ≤ s j) (i : ι) : B i * value v i s ≤ (∑ k, B k) * value v i (x i) := by
  have hle : B i ≤ ∑ k, B k := single_le_sum (fun k _ => hB k) (mem_univ i)
  rcases (sum_nonneg fun k _ => hB k : 0 ≤ ∑ k, B k).eq_or_lt with h0 | h0
  · have : B i = 0 := le_antisymm (by rw [h0]; exact hle) (hB i)
    rw [← h0, this, zero_mul, zero_mul]
  have hc0 : 0 ≤ B i / ∑ k, B k := div_nonneg (hB i) h0.le
  have hc1 : B i / ∑ k, B k ≤ 1 := (div_le_one h0).mpr hle
  have hcost := (isEquilibrium_iff_on.mp h).cost_supply_le
  have := (h.mem_demand i).2 (fun j => B i / (∑ k, B k) * s j)
    ⟨fun j => mul_nonneg hc0 (hs j), by
      rw [cost_smul]
      calc B i / (∑ k, B k) * cost p s ≤ B i / (∑ k, B k) * ∑ k, B k :=
            mul_le_mul_of_nonneg_left hcost hc0
        _ = B i := div_mul_cancel₀ _ h0.ne',
      fun j => mul_le_of_le_one_left (hs j) hc1⟩
  rw [value_smul, div_mul_eq_mul_div, div_le_iff₀ h0] at this
  linarith

/-! ### The Eisenberg–Gale program -/

/-- **Variational inequality.** For [a solution `x`](hyp:h) of the Eisenberg–Gale program with
[nonnegative values](hyp:hv) and [budgets](hyp:hB), and [any feasible `y`](hyp:hy),
[`∑ᵢ Bᵢ uᵢ(yᵢ)/uᵢ(xᵢ) ≤ ∑ᵢ Bᵢ`](goal). -/
theorem IsEGOptimal.sum_ratio_le (h : IsEGOptimal v B s x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) (hy : IsFeasible s y) :
    ∑ i, B i * (value v i (y i) / value v i (x i)) ≤ ∑ i, B i := by
  set r : ι → ℝ := fun i => value v i (y i) / value v i (x i) with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => div_nonneg (value_nonneg hv i (hy.nonneg i)) (h.pos i).le
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ i, B i * ((r i - 1) / (1 + t * (r i - 1))) ≤ 0 := by
    intro t ht
    have hw : ∀ i, 0 < 1 + t * (r i - 1) := fun i => by nlinarith [ht.1, ht.2, hr0 i]
    have hz : ∀ i, value v i (fun j => (1 - t) * x i j + t * y i j) =
        value v i (x i) * (1 + t * (r i - 1)) := fun i => by
      have e : value v i (fun j => (1 - t) * x i j + t * y i j) =
          (1 - t) * value v i (x i) + t * value v i (y i) := by
        simp only [value, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have := (h.pos i).ne'
      rw [e, hr]; field_simp; ring
    have hmax := h.max (fun i j => (1 - t) * x i j + t * y i j)
      ⟨fun i j => add_nonneg (mul_nonneg (by linarith [ht.2]) (h.nonneg i j))
        (mul_nonneg ht.1.le (hy.nonneg i j)), fun j => by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          nlinarith [h.sum_le j, hy.sum_le j, ht.1, ht.2]⟩
      fun i => by rw [hz]; exact mul_pos (h.pos i) (hw i)
    have hlog : ∀ i, B i * Real.log (value v i (x i) * (1 + t * (r i - 1))) =
        B i * Real.log (value v i (x i)) + B i * Real.log (1 + t * (r i - 1)) := fun i => by
      rw [Real.log_mul (h.pos i).ne' (hw i).ne', mul_add]
    simp only [hz, hlog, sum_add_distrib] at hmax
    have h1 : ∑ i, B i * Real.log (1 + t * (r i - 1)) ≤ 0 := by linarith
    have h2 : ∑ i, t * (B i * ((r i - 1) / (1 + t * (r i - 1)))) ≤ 0 := by
      refine (sum_le_sum fun i _ => ?_).trans h1
      have := Real.one_sub_inv_le_log_of_pos (hw i)
      have e : t * (B i * ((r i - 1) / (1 + t * (r i - 1)))) =
          B i * (1 - (1 + t * (r i - 1))⁻¹) := by
        have := (hw i).ne'
        field_simp; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this (hB i)
    rw [← mul_sum] at h2
    exact nonpos_of_mul_nonpos_right h2 ht.1
  have hlim : Tendsto (fun t : ℝ => ∑ i, B i * ((r i - 1) / (1 + t * (r i - 1)))) (𝓝[>] 0)
      (𝓝 (∑ i, B i * ((r i - 1) / (1 + 0 * (r i - 1))))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_finsetSum _ fun i _ => ?_)
    refine ((tendsto_const_nhds.div (tendsto_const_nhds.add
      (tendsto_id.mul tendsto_const_nhds)) (by simp)).const_mul _)
  have := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht)
  simp only [zero_mul, add_zero, div_one] at this
  simp only [mul_sub, mul_one, sum_sub_distrib] at this
  linarith

/-- [The solution gives every buyer the value of a budget-proportional share](goal). -/
theorem IsEGOptimal.share_le (h : IsEGOptimal v B s x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) (hs : ∀ j, 0 ≤ s j) (i : ι) :
    B i * value v i s ≤ (∑ k, B k) * value v i (x i) := by
  classical
  have := h.sum_ratio_le hv hB (y := fun k j => if k = i then s j else 0)
    ⟨fun k j => by split_ifs <;> [exact hs j; exact le_rfl], fun j => by simp⟩
  have h1 : B i * (value v i s / value v i (x i)) ≤ ∑ k, B k := by
    refine le_trans ?_ this
    refine le_trans (le_of_eq (by simp)) (single_le_sum (f := fun k => B k *
      (value v k (fun j => if k = i then s j else 0) / value v k (x k))) (fun k _ =>
        mul_nonneg (hB k) (div_nonneg (value_nonneg hv k fun j => by
          split_ifs <;> [exact hs j; exact le_rfl]) (h.pos k).le)) (mem_univ i))
  rwa [← mul_div_assoc, div_le_iff₀ (h.pos i)] at h1

/-- **Weighted welfare.** [A solution `x`](hyp:h) [maximizes `∑ᵢ βᵢ uᵢ` over feasible
allocations, with the weights `βᵢ = Bᵢ/uᵢ(xᵢ)`](goal), the inverse of utility per unit of money. -/
theorem IsEGOptimal.negishi (h : IsEGOptimal v B s x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) (hy : IsFeasible s y) :
    ∑ i, B i / value v i (x i) * value v i (y i) ≤
      ∑ i, B i / value v i (x i) * value v i (x i) := by
  have h1 := h.sum_ratio_le hv hB hy
  have e : ∀ i, B i / value v i (x i) * value v i (x i) = B i := fun i =>
    div_mul_cancel₀ _ (h.pos i).ne'
  simp only [e]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h1
  ring

/-- **Unique utilities.** [Two solutions](hyp:h,h') with [positive budgets](hyp:hB) [give every
buyer the same utility](goal). -/
theorem IsEGOptimal.value_eq (h : IsEGOptimal v B s x) (h' : IsEGOptimal v B s x')
    (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i) (i : ι) :
    value v i (x i) = value v i (x' i) := by
  have h1 := h.sum_ratio_le hv (fun i => (hB i).le) h'.toIsFeasible
  have h2 := h'.sum_ratio_le hv (fun i => (hB i).le) h.toIsFeasible
  have hsq : ∀ k, B k * (value v k (x' k) / value v k (x k)) +
      B k * (value v k (x k) / value v k (x' k)) - 2 * B k =
      B k * (value v k (x k) - value v k (x' k)) ^ 2 /
        (value v k (x k) * value v k (x' k)) := fun k => by
    have := (h.pos k).ne'; have := (h'.pos k).ne'
    field_simp; ring
  have hnn : ∀ k ∈ univ, 0 ≤ B k * (value v k (x k) - value v k (x' k)) ^ 2 /
      (value v k (x k) * value v k (x' k)) := fun k _ =>
    div_nonneg (mul_nonneg (hB k).le (sq_nonneg _)) (mul_pos (h.pos k) (h'.pos k)).le
  have hsum : ∑ k, B k * (value v k (x k) - value v k (x' k)) ^ 2 /
      (value v k (x k) * value v k (x' k)) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hnn)
    simp only [← hsq, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  have hi := (sum_eq_zero_iff_of_nonneg hnn).mp hsum i (mem_univ i)
  rw [div_eq_zero_iff, or_iff_left (mul_pos (h.pos i) (h'.pos i)).ne', mul_eq_zero,
    or_iff_right (hB i).ne', sq_eq_zero_iff, sub_eq_zero] at hi
  exact hi

/-- **The Eisenberg–Gale program computes an equilibrium.** For [a solution](hyp:h) with
[nonnegative values](hyp:hv), [positive budgets](hyp:hB), and [every item valued by some
buyer or in zero supply](hyp:hv'), [the prices `p_j = max_i Bᵢ v_ij/uᵢ(xᵢ)` support it](goal). -/
theorem IsEGOptimal.isWalrasian [Nonempty ι] (h : IsEGOptimal v B s x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv' : ∀ j, (∃ i, 0 < v i j) ∨ s j = 0) (hs : ∀ j, 0 ≤ s j) :
    IsWalrasian v B s (fun j => univ.sup' univ_nonempty fun i => B i * v i j / value v i (x i))
      x := by
  classical
  set p : J → ℝ := fun j => univ.sup' univ_nonempty fun i => B i * v i j / value v i (x i) with hp
  have hle : ∀ i j, B i * v i j / value v i (x i) ≤ p j := fun i j =>
    le_sup' (fun i => B i * v i j / value v i (x i)) (mem_univ i)
  have hp0 : ∀ j, 0 ≤ p j := fun j =>
    (div_nonneg (mul_nonneg (hB (Classical.arbitrary ι)).le (hv _ j)) (h.pos _).le).trans (hle _ j)
  choose w hw using fun j => (exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty
    fun i => B i * v i j / value v i (x i))
  -- giving every item to a highest bidder shows that the supply costs at most `∑ B`
  have hratio : ∀ z : ι → J → ℝ, ∑ i, B i * (value v i (z i) / value v i (x i)) =
      ∑ j, ∑ i, B i * v i j / value v i (x i) * z i j := fun z => by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [value, sum_div, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hup : ∑ j, p j * s j ≤ ∑ i, B i := by
    have := h.sum_ratio_le hv (fun i => (hB i).le) (y := fun i j => if i = w j then s j else 0)
      ⟨fun i j => by split_ifs <;> [exact hs j; exact le_rfl], fun j => by simp⟩
    rw [hratio] at this
    refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) this
    rw [show p j = B (w j) * v (w j) j / value v (w j) (x (w j)) from (hw j).2]
    simp
  have hself : ∑ i, B i = ∑ j, ∑ i, B i * v i j / value v i (x i) * x i j := by
    rw [← hratio]
    exact sum_congr rfl fun i _ => by rw [div_self (h.pos i).ne', mul_one]
  have hmid : ∀ j, ∑ i, B i * v i j / value v i (x i) * x i j ≤ p j * ∑ i, x i j := fun j => by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i j) (h.nonneg i j)
  have hcap : ∀ j, p j * ∑ i, x i j ≤ p j * s j := fun j =>
    mul_le_mul_of_nonneg_left (h.sum_le j) (hp0 j)
  have heq1 : ∀ j, ∑ i, B i * v i j / value v i (x i) * x i j = p j * s j := fun j =>
    (sum_eq_sum_iff_of_le fun j _ => (hmid j).trans (hcap j)).mp
      (le_antisymm (sum_le_sum fun j _ => (hmid j).trans (hcap j)) (hself ▸ hup)) j (mem_univ j)
  have hfull : ∀ j, ∑ i, x i j = s j := fun j => by
    rcases hv' j with ⟨i, hi⟩ | h0
    · have hpj : 0 < p j := (div_pos (mul_pos (hB i) hi) (h.pos i)).trans_le (hle i j)
      exact mul_left_cancel₀ hpj.ne' (le_antisymm (hcap j) ((heq1 j).symm.le.trans (hmid j)))
    · exact le_antisymm (h.sum_le j) (h0.le.trans (sum_nonneg fun i _ => h.nonneg i j))
  have hbid : ∀ i j, B i * v i j / value v i (x i) * x i j = p j * x i j := fun i j => by
    have : ∑ i, B i * v i j / value v i (x i) * x i j = ∑ i, p j * x i j := by
      rw [heq1, ← mul_sum, hfull]
    exact (sum_eq_sum_iff_of_le fun i _ =>
      mul_le_mul_of_nonneg_right (hle i j) (h.nonneg i j)).mp this i (mem_univ i)
  refine ⟨hp0, h.nonneg, fun i => le_of_eq ?_, fun i z hz hc => ?_, hfull⟩
  · calc cost p (x i) = ∑ j, B i / value v i (x i) * (v i j * x i j) :=
          sum_congr rfl fun j _ => by rw [← hbid]; ring
      _ = B i := by rw [← mul_sum]; exact div_mul_cancel₀ _ (h.pos i).ne'
  · have h1 : B i / value v i (x i) * value v i z ≤ cost p z := by
      rw [show value v i z = ∑ j, v i j * z j from rfl, mul_sum]
      refine sum_le_sum fun j _ => ?_
      calc B i / value v i (x i) * (v i j * z j) = B i * v i j / value v i (x i) * z j := by ring
        _ ≤ p j * z j := mul_le_mul_of_nonneg_right (hle i j) (hz j)
    have h2 := h1.trans hc
    rw [div_mul_eq_mul_div, div_le_iff₀ (h.pos i)] at h2
    exact le_of_mul_le_mul_left h2 (hB i)

/-! ### Equilibria without supply caps -/

/-- At [an equilibrium without supply caps](hyp:h), [a bid never exceeds the price](goal):
`Bᵢ v_ij ≤ uᵢ(xᵢ) p_j`. -/
theorem IsWalrasian.bid_le (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) (i : ι) (j : J) : B i * v i j ≤ value v i (x i) * p j := by
  classical
  have hval : ∀ c, value v i (Pi.single j c) = v i j * c := fun c => by
    simp [value, Pi.single_apply]
  have hcst : ∀ c, cost p (Pi.single j c) = p j * c := fun c => by
    simp [cost, Pi.single_apply]
  have hnn : ∀ c : ℝ, 0 ≤ c → ∀ k, 0 ≤ (Pi.single j c : J → ℝ) k := fun c hc k => by
    rw [Pi.single_apply]; split_ifs <;> [exact hc; exact le_rfl]
  rcases (h.price_nonneg j).eq_or_lt with h0 | h0
  · -- a free item is worthless, or demand would be unbounded
    have hvz : v i j = 0 := by
      by_contra hne
      have hpos : 0 < v i j := lt_of_le_of_ne (hv i j) (Ne.symm hne)
      have hu := value_nonneg hv i (h.nonneg i)
      have := h.opt i (Pi.single j ((value v i (x i) + 1) / v i j))
        (hnn _ (div_nonneg (by linarith) hpos.le)) (by rw [hcst, ← h0, zero_mul]; exact hB i)
      rw [hval, mul_div_cancel₀ _ hne] at this
      linarith
    rw [hvz, ← h0, mul_zero, mul_zero]
  · have := h.opt i (Pi.single j (B i / p j)) (hnn _ (div_nonneg (hB i) h0.le))
      (by rw [hcst, mul_div_cancel₀ _ h0.ne'])
    rw [hval, ← mul_div_assoc, div_le_iff₀ h0] at this
    linarith

/-- [Every buyer who values some item has positive utility](goal). -/
theorem IsWalrasian.value_pos (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv' : ∀ i, ∃ j, 0 < v i j) (i : ι) : 0 < value v i (x i) := by
  obtain ⟨j, hj⟩ := hv' i
  have h1 := h.bid_le hv (fun i => (hB i).le) i j
  refine lt_of_le_of_ne (value_nonneg hv i (h.nonneg i)) fun h0 => ?_
  rw [← h0, zero_mul] at h1
  exact absurd h1 (not_le.mpr (mul_pos (hB i) hj))

/-- **Equilibria without supply caps solve the Eisenberg–Gale program**, for [nonnegative
values](hyp:hv), [positive budgets](hyp:hB), and [buyers who each value some item](hyp:hv'). -/
theorem IsWalrasian.isEGOptimal (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv' : ∀ i, ∃ j, 0 < v i j) : IsEGOptimal v B s x := by
  have hpos := h.value_pos hv hB hv'
  refine ⟨h.isFeasible, hpos, fun y hy hypos => ?_⟩
  have h1 : ∑ i, B i * (value v i (y i) / value v i (x i)) ≤ ∑ i, B i := by
    calc ∑ i, B i * (value v i (y i) / value v i (x i)) ≤ ∑ i, cost p (y i) := by
          refine sum_le_sum fun i _ => ?_
          rw [← mul_div_assoc, div_le_iff₀ (hpos i), value, cost, mul_sum, sum_mul]
          refine sum_le_sum fun j _ => ?_
          nlinarith [mul_le_mul_of_nonneg_right (h.bid_le hv (fun i => (hB i).le) i j)
            (hy.nonneg i j)]
      _ ≤ cost p s := by rw [sum_cost]; exact cost_mono h.price_nonneg hy.sum_le
      _ ≤ ∑ i, B i := (isEquilibrium_iff_on.mp h.isEquilibrium).cost_supply_le
  have h2 : ∀ i, B i * Real.log (value v i (y i)) - B i * Real.log (value v i (x i)) ≤
      B i * (value v i (y i) / value v i (x i)) - B i := fun i => by
    have := Real.log_le_sub_one_of_pos (div_pos (hypos i) (hpos i))
    rw [Real.log_div (hypos i).ne' (hpos i).ne'] at this
    nlinarith [hB i]
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  simp only [sum_sub_distrib] at h3
  linarith

/-- **Equal bang per buck.** At [an equilibrium without supply caps](hyp:h), [a buyer pays
`p_j = Bᵢ v_ij/uᵢ(xᵢ)` for every item they hold](goal), stated without division. -/
theorem IsWalrasian.bid_eq (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) {i : ι} {j : J} (hx : 0 < x i j) :
    B i * v i j = value v i (x i) * p j := by
  have hle : ∀ k ∈ univ, B i * v i k * x i k ≤ value v i (x i) * p k * x i k := fun k _ =>
    mul_le_mul_of_nonneg_right (h.bid_le hv hB i k) (h.nonneg i k)
  have h1 : ∑ k, B i * v i k * x i k = B i * value v i (x i) := by
    rw [value, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, value v i (x i) * p k * x i k = value v i (x i) * cost p (x i) := by
    rw [cost, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have h3 : ∑ k, B i * v i k * x i k = ∑ k, value v i (x i) * p k * x i k := by
    refine le_antisymm (sum_le_sum hle) ?_
    rw [h1, h2]
    nlinarith [h.cost_le i, value_nonneg hv i (h.nonneg i)]
  exact mul_right_cancel₀ hx.ne' ((sum_eq_sum_iff_of_le hle).mp h3 j (mem_univ j))

/-- [A buyer gets the same value per unit of money from every item they hold](goal), for [positive
budgets](hyp:hB) and [buyers and items with some positive value](hyp:hv₁,hv₂). -/
theorem IsWalrasian.value_div_price_eq (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv₁ : ∀ i, ∃ j, 0 < v i j) (hv₂ : ∀ j, ∃ i, 0 < v i j) {i : ι} {j k : J}
    (hj : 0 < x i j) (hk : 0 < x i k) : v i j / p j = v i k / p k := by
  have hp : ∀ j, 0 < p j := fun j => by
    obtain ⟨i, hi⟩ := hv₂ j
    exact pos_of_mul_pos_right ((mul_pos (hB i) hi).trans_le
      (h.bid_le hv (fun i => (hB i).le) i j)) (h.value_pos hv hB hv₁ i).le
  have e : ∀ {l}, 0 < x i l → v i l / p l = value v i (x i) / B i := fun {l} hl => by
    rw [div_eq_div_iff (hp l).ne' (hB i).ne', ← h.bid_eq hv (fun i => (hB i).le) hl]; ring
  rw [e hj, e hk]

/-- **Unique prices.** [Two equilibria without supply caps](hyp:h,h') of a market with [positive
budgets](hyp:hB) and [supplies](hyp:hs) where [every buyer values some item](hyp:hv') [have the
same prices](goal). -/
theorem IsWalrasian.price_eq (h : IsWalrasian v B s p x) (h' : IsWalrasian v B s p' x')
    (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i) (hv' : ∀ i, ∃ j, 0 < v i j)
    (hs : ∀ j, 0 < s j) : p = p' := by
  have hu := (h.isEGOptimal hv hB hv').value_eq (h'.isEGOptimal hv hB hv') hv hB
  have hle : ∀ {p₁ p₂ : J → ℝ} {x₁ x₂ : ι → J → ℝ}, IsWalrasian v B s p₁ x₁ →
      IsWalrasian v B s p₂ x₂ → (∀ i, value v i (x₁ i) = value v i (x₂ i)) →
      ∀ j, p₁ j ≤ p₂ j := by
    intro p₁ p₂ x₁ x₂ h₁ h₂ hu j
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := (univ : Finset ι)) (f := fun _ => (0 : ℝ))
      (g := fun i => x₁ i j) (by rw [sum_const_zero, h₁.full]; exact hs j)
    have e1 := h₁.bid_eq hv (fun i => (hB i).le) hi
    have e2 := h₂.bid_le hv (fun i => (hB i).le) i j
    rw [e1, ← hu i] at e2
    exact le_of_mul_le_mul_left e2 (h₁.value_pos hv hB hv' i)
  funext j
  exact le_antisymm (hle h h' hu j) (hle h' h (fun i => (hu i).symm) j)

/-! ### Existence and Nash welfare -/

omit [Fintype J] in
theorem isCompact_isFeasible (s : J → ℝ) : IsCompact {x : ι → J → ℝ | IsFeasible s x} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → J → ℝ)) (b := fun _ => s)) ?_
    fun x hx => ⟨hx.nonneg, fun i j => hx.le i j⟩
  have : {x : ι → J → ℝ | IsFeasible s x} =
      (⋂ i, ⋂ j, {x | 0 ≤ x i j}) ∩ ⋂ j, {x | ∑ i, x i j ≤ s j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.nonneg, h.sum_le⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop)
    (by fun_prop)).inter (isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop))

omit [Fintype J] in
theorem isFeasible_equalShare [Nonempty ι] (hs : ∀ j, 0 ≤ s j) :
    IsFeasible s (fun (_ : ι) j => (Fintype.card ι : ℝ)⁻¹ * s j) := by
  refine ⟨fun _ j => mul_nonneg (by positivity) (hs j), fun j => ?_⟩
  simp

omit [Fintype ι] in
theorem value_supply_pos (hv : ∀ i j, 0 ≤ v i j) (hs : ∀ j, 0 < s j) {i : ι}
    (h : ∃ j, 0 < v i j) : 0 < value v i s := by
  obtain ⟨j, hj⟩ := h
  exact (mul_pos hj (hs j)).trans_le
    (single_le_sum (f := fun j => v i j * s j) (fun j _ => mul_nonneg (hv i j) (hs j).le)
      (mem_univ j))

theorem value_equalShare_pos [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j) (hs : ∀ j, 0 < s j) {i : ι}
    (h : ∃ j, 0 < v i j) : 0 < value v i (fun j => (Fintype.card ι : ℝ)⁻¹ * s j) := by
  rw [value_smul]
  exact mul_pos (by positivity) (value_supply_pos hv hs h)

/-- **Existence.** With [nonnegative values](hyp:hv), [budgets](hyp:hB), [positive
supplies](hyp:hs), and [buyers who each value some item](hyp:hv'), [the Eisenberg–Gale program has a
solution](goal). -/
theorem exists_isEGOptimal [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j) (hB : ∀ i, 0 < B i)
    (hs : ∀ j, 0 < s j) (hv' : ∀ i, ∃ j, 0 < v i j) : ∃ x, IsEGOptimal v B s x := by
  have hcont : Continuous fun x : ι → J → ℝ => ∏ i, value v i (x i) ^ B i := by
    refine continuous_finsetProd _ fun i _ => Continuous.rpow_const ?_ fun x => Or.inr (hB i).le
    unfold value; fun_prop
  have hfe := isFeasible_equalShare (ι := ι) fun j => (hs j).le
  obtain ⟨x, hx, hmax⟩ := (isCompact_isFeasible (ι := ι) s).exists_isMaxOn ⟨_, hfe⟩
    hcont.continuousOn
  have hprod : 0 < ∏ i, value v i (x i) ^ B i :=
    (prod_pos fun i _ => Real.rpow_pos_of_pos (value_equalShare_pos hv hs (hv' i)) _).trans_le
      (hmax hfe)
  have hpos : ∀ i, 0 < value v i (x i) := fun i => by
    refine lt_of_le_of_ne (value_nonneg hv i (hx.nonneg i)) fun h0 => hprod.ne' ?_
    exact prod_eq_zero (mem_univ i) (by rw [← h0, Real.zero_rpow (hB i).ne'])
  refine ⟨x, hx, hpos, fun y hy hypos => ?_⟩
  have := Real.log_le_log (prod_pos fun i _ => Real.rpow_pos_of_pos (hypos i) (B i)) (hmax hy)
  rwa [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hypos i) _).ne',
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne',
    sum_congr rfl fun i _ => Real.log_rpow (hypos i) (B i),
    sum_congr rfl fun i _ => Real.log_rpow (hpos i) (B i)] at this

/-- **Equilibria maximize Nash welfare.** With [equal budgets](hyp:hB), [an allocation is an
equilibrium allocation without supply caps iff it maximizes the product of utilities](goal). -/
theorem exists_isWalrasian_iff_prod_max [Nonempty ι] {b : ℝ} (hb : 0 < b) (hB : ∀ i, B i = b)
    (hv : ∀ i j, 0 ≤ v i j) (hs : ∀ j, 0 < s j) (hv₁ : ∀ i, ∃ j, 0 < v i j)
    (hv₂ : ∀ j, ∃ i, 0 < v i j) :
    (∃ p, IsWalrasian v B s p x) ↔ IsFeasible s x ∧ ∀ y : ι → J → ℝ, IsFeasible s y →
      ∏ i, value v i (y i) ≤ ∏ i, value v i (x i) := by
  have hB0 : ∀ i, 0 < B i := fun i => by rw [hB]; exact hb
  have hlog : ∀ y : ι → J → ℝ, (∀ i, 0 < value v i (y i)) →
      ∑ i, B i * Real.log (value v i (y i)) = b * Real.log (∏ i, value v i (y i)) := fun y hy => by
    rw [Real.log_prod fun i _ => (hy i).ne', mul_sum]
    exact sum_congr rfl fun i _ => by rw [hB]
  constructor
  · rintro ⟨p, hp⟩
    have h := hp.isEGOptimal hv hB0 hv₁
    refine ⟨h.toIsFeasible, fun y hy => ?_⟩
    by_cases hy0 : ∀ i, 0 < value v i (y i)
    · have := h.max y hy hy0
      rw [hlog y hy0, hlog x h.pos] at this
      exact (Real.log_le_log_iff (prod_pos fun i _ => hy0 i) (prod_pos fun i _ => h.pos i)).mp
        (le_of_mul_le_mul_left this hb)
    · push Not at hy0
      obtain ⟨i, hi⟩ := hy0
      rw [prod_eq_zero (mem_univ i) (le_antisymm hi (value_nonneg hv i (hy.nonneg i)))]
      exact prod_nonneg fun i _ => (h.pos i).le
  · rintro ⟨hx, hmax⟩
    have hprod : 0 < ∏ i, value v i (x i) :=
      (prod_pos fun i _ => value_equalShare_pos hv hs (hv₁ i)).trans_le
        (hmax _ (isFeasible_equalShare fun j => (hs j).le))
    have hpos : ∀ i, 0 < value v i (x i) := fun i =>
      lt_of_le_of_ne (value_nonneg hv i (hx.nonneg i)) fun h0 =>
        hprod.ne' (prod_eq_zero (mem_univ i) h0.symm)
    have h : IsEGOptimal v B s x := ⟨hx, hpos, fun y hy hy0 => by
      rw [hlog y hy0, hlog x hpos]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (prod_pos fun i _ => hy0 i) (hmax y hy)) hb.le⟩
    exact ⟨_, h.isWalrasian hv hB0 (fun j => Or.inl (hv₂ j)) fun j => (hs j).le⟩

/-- **Pareto optimality.** At [an equilibrium without supply caps](hyp:h), [a feasible allocation
that leaves no buyer worse off](hyp:hy,hle) [leaves every buyer indifferent](goal). -/
theorem IsWalrasian.value_eq_of_le (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv' : ∀ i, ∃ j, 0 < v i j) (hy : IsFeasible s y)
    (hle : ∀ i, value v i (x i) ≤ value v i (y i)) (i : ι) :
    value v i (y i) = value v i (x i) := by
  have hE := h.isEGOptimal hv hB hv'
  have hterm : ∀ k ∈ univ, B k / value v k (x k) * value v k (x k) ≤
      B k / value v k (x k) * value v k (y k) := fun k _ =>
    mul_le_mul_of_nonneg_left (hle k) (div_pos (hB k) (hE.pos k)).le
  have := (sum_eq_sum_iff_of_le hterm).mp
    (le_antisymm (sum_le_sum hterm) (hE.negishi hv (fun i => (hB i).le) hy)) i (mem_univ i)
  exact (mul_left_cancel₀ (div_pos (hB i) (hE.pos i)).ne' this).symm

end ExperimentLib.Economics.Fisher
