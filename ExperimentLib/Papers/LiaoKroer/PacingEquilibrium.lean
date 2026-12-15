module

/-
The finite, non-asymptotic results of Liao and Kroer, "Statistical Inference and A/B Testing for
First-Price Pacing Equilibria" (ICML 2023, PMLR 202), for the observed FPPE of a finite market.

The market is the one of `ExperimentLib.Economics.Market.FPPE`: buyers `ι`, items `J`,
values `v i j ≥ 0` with each item's supply weight `σ` already folded in, so `IsFPPE v b β x` is
exactly the paper's observed FPPE (Def. 1 with the empirical supply `σ ∑ δ_θτ`). Writing
`µ̄ᵢ = ∑_j x_ij v_ij` (item utility), `δᵢ = bᵢ − spendᵢ` (leftover budget) and
`uᵢ = µ̄ᵢ + δᵢ` (eq. (1)):

* `spend_eq_mul_itemUtility`, `utility_eq_div`, `sub_one_mul_leftover`: eq. (2),
  `spendᵢ = βᵢ µ̄ᵢ`, `uᵢ = bᵢ/βᵢ` and `(βᵢ − 1) δᵢ = 0`.
* `revenue_eq_sum_budget_sub_leftover`, `revenue_eq_sum_budget_of_paced`,
  `revenue_eq_sum_mul_itemUtility`, `auctionRevenue_mul`: `REV = ∑ b − ∑ δ` (`= ∑ b` when every
  buyer is paced), `REV = ∑ βᵢ µ̄ᵢ`, and positive homogeneity of `β ↦ ∑_j max_i βᵢ v_ij`.
* `buyer_satisfaction`: Fact 1 (Conitzer et al. Thm. 2).
* `egObjective_sub_ge`, `egObjective_le`: Lemma 2, FPPE ⇒ EG: an FPPE's `β` minimizes
  `H(β) = ∑_j max_i βᵢ v_ij − ∑ᵢ bᵢ log βᵢ` over `(0, 1]ⁿ`, with a strict-convexity margin.
  `beta_unique`, `auctionPrice_unique`, `revenue_unique`, `utility_unique`: `(β, p, u)` are unique.
* `isFPPE_scale`, `isFPPE_scale_iff`, `auctionRevenue_scale`: Lemma 5, scale invariance.
  `budgetSplit_estimator_eq`, `budgetSplit_estimator_eq_global`: the §4 budget-split design in the
  proportional (limit) market.
* `NoTies`, `egObjective_eventuallyEq`, `hasDerivAt_egObjective_line`, `partialDeriv_egObjective`:
  App. C, `∇H(β*) = µ̄ − b/β = −δ` without ties. `SCS`, `first_order_condition`: SCS and eq. (6).
* `hasDerivAt_partialDeriv_egObjective`: the Hessian of `H` at `β*` is `diag(bᵢ/βᵢ²)`.

Not formalized: Thm. 1–5 (consistency, the CLTs for `β`, `REV`, `u`, `δ`, local asymptotic
minimaxity, the A/B-testing CLT Thm. 4), Lemma 1 (SMO ⇒ no ties almost surely), Lemmas 8–14
(Shapiro's M-estimation, Donsker and VC-class arguments), existence of an FPPE (Conitzer et al.),
the converse EG ⇒ FPPE direction of Lemma 2 (an EG minimizer yields an FPPE), and the
continuum-item limit FPPE itself.
-/
public import ExperimentLib.Economics.Market.FPPE
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.LiaoKroer

open ExperimentLib.Economics

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J]

/-! ### Equilibrium quantities, eq. (1) -/

/-- The [item utility](goal) `µ̄ᵢ = ∑_j x_ij v_ij` of buyer `i` under [allocation `x`](hyp:x) and
[values `v`](hyp:v). -/
noncomputable def itemUtility (v x : ι → J → ℝ) (i : ι) : ℝ := ∑ j, x i j * v i j

/-- The [leftover budget](goal) `δᵢ = bᵢ − spendᵢ` for [values](hyp:v), [budgets](hyp:b),
[multipliers](hyp:β) and [allocation](hyp:x). -/
noncomputable def leftover (v : ι → J → ℝ) (b β : ι → ℝ) (x : ι → J → ℝ) (i : ι) : ℝ :=
  b i - auctionSpend v β x i

/-- The [total utility](goal) `uᵢ = µ̄ᵢ + δᵢ` (eq. (1)). -/
noncomputable def utility (v : ι → J → ℝ) (b β : ι → ℝ) (x : ι → J → ℝ) (i : ι) : ℝ :=
  itemUtility v x i + leftover v b β x i

/-- The [quasi-linear utility of bundle `y`](goal) to buyer `i` at [prices `p`](hyp:p):
`∑_j y_j v_ij + (bᵢ − ∑_j y_j p_j)` (Fact 1). -/
noncomputable def bundleUtility (v : ι → J → ℝ) (b : ι → ℝ) (p : J → ℝ) (i : ι) (y : J → ℝ) : ℝ :=
  ∑ j, y j * v i j + (b i - ∑ j, y j * p j)

/-- The [Eisenberg–Gale dual objective](goal) `H(β) = ∑_j max_i βᵢ v_ij − ∑ᵢ bᵢ log βᵢ`
(P-DualEG / S-DualEG with the supply folded into [`v`](hyp:v)). -/
noncomputable def egObjective (v : ι → J → ℝ) (b β : ι → ℝ) : ℝ :=
  auctionRevenue v β - ∑ i, b i * Real.log (β i)

variable {v : ι → J → ℝ} {b β β' : ι → ℝ} {x x' : ι → J → ℝ}

/-! ### Eq. (2) -/

/-- **Winners pay their bid.** For [a paced allocation](hyp:h), [`spendᵢ = βᵢ µ̄ᵢ`](goal). -/
theorem spend_eq_mul_itemUtility (h : IsPacedAllocation v β x) (i : ι) :
    auctionSpend v β x i = β i * itemUtility v x i := by
  rw [auctionSpend, itemUtility, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rcases (h.x_nonneg i j).eq_or_lt with hx | hx
  · rw [← hx]; ring
  · rw [← h.win_bid i j hx]; ring

/-- **Eq. (2), utility.** At [an FPPE](hyp:h), [`uᵢ = bᵢ/βᵢ`](goal). -/
theorem utility_eq_div (h : IsFPPE v b β x) (i : ι) : utility v b β x i = b i / β i := by
  have hs := spend_eq_mul_itemUtility h.toIsPacedAllocation i
  have hβ := h.pos i
  by_cases hi : β i < 1
  · rw [eq_div_iff hβ.ne', utility, leftover, h.spend_eq i hi]
    rw [h.spend_eq i hi] at hs
    linear_combination -hs
  · have h1 : β i = 1 := le_antisymm (h.le_one i) (not_lt.mp hi)
    rw [utility, leftover, hs, h1, div_one]
    ring

/-- **Eq. (2), complementary slackness.** At [an FPPE](hyp:h), [`(βᵢ − 1) δᵢ = 0`](goal). -/
theorem sub_one_mul_leftover (h : IsFPPE v b β x) (i : ι) :
    (β i - 1) * leftover v b β x i = 0 := by
  by_cases hi : β i < 1
  · rw [leftover, h.spend_eq i hi, sub_self, mul_zero]
  · rw [le_antisymm (h.le_one i) (not_lt.mp hi), sub_self, zero_mul]

/-- **First-order condition (6).** At [an FPPE](hyp:h), [`βᵢ < 1 ⇒ δᵢ = 0` and
`βᵢ = 1 ⇒ δᵢ ≥ 0`](goal). -/
theorem first_order_condition (h : IsFPPE v b β x) (i : ι) :
    (β i < 1 → leftover v b β x i = 0) ∧ (β i = 1 → 0 ≤ leftover v b β x i) :=
  ⟨fun hi => by rw [leftover, h.spend_eq i hi, sub_self],
    fun _ => sub_nonneg.mpr (h.spend_le i)⟩

/-- [Strict complementary slackness (SCS)](goal): every unpaced buyer has budget left over. -/
def SCS (v : ι → J → ℝ) (b β : ι → ℝ) (x : ι → J → ℝ) : Prop :=
  ∀ i, β i = 1 → 0 < leftover v b β x i

/-! ### Revenue -/

/-- **Revenue is budgets less leftovers.** For [nonnegative values](hyp:hv) and [an
FPPE](hyp:h), [`REV = ∑ᵢ bᵢ − ∑ᵢ δᵢ`](goal). -/
theorem revenue_eq_sum_budget_sub_leftover (hv : ∀ i j, 0 ≤ v i j) (h : IsFPPE v b β x) :
    auctionRevenue v β = ∑ i, b i - ∑ i, leftover v b β x i := by
  rw [revenue_eq_sum_spend hv h.toIsPacedAllocation]
  simp only [leftover, sum_sub_distrib]
  ring

/-- **All paced, all spent.** For [nonnegative values](hyp:hv), [an FPPE](hyp:h) and [every
buyer paced](hyp:hP), [`REV = ∑ᵢ bᵢ`](goal) (remark after Thm. 1). -/
theorem revenue_eq_sum_budget_of_paced (hv : ∀ i j, 0 ≤ v i j) (h : IsFPPE v b β x)
    (hP : ∀ i, β i < 1) : auctionRevenue v β = ∑ i, b i := by
  rw [revenue_eq_sum_budget_sub_leftover hv h,
    sum_eq_zero fun i _ => (first_order_condition h i).1 (hP i), sub_zero]

/-- **Euler identity.** For [nonnegative values](hyp:hv) and [a paced allocation](hyp:h),
[`REV = ∑ᵢ βᵢ µ̄ᵢ`](goal). -/
theorem revenue_eq_sum_mul_itemUtility (hv : ∀ i j, 0 ≤ v i j) (h : IsPacedAllocation v β x) :
    auctionRevenue v β = ∑ i, β i * itemUtility v x i := by
  rw [revenue_eq_sum_spend hv h]
  exact sum_congr rfl fun i _ => spend_eq_mul_itemUtility h i

omit [Fintype J] in
/-- [Prices are positively homogeneous in `β`](goal) for [`c ≥ 0`](hyp:hc). -/
theorem auctionPrice_mul {c : ℝ} (hc : 0 ≤ c) (j : J) :
    auctionPrice v (fun i => c * β i) j = c * auctionPrice v β j := by
  rw [auctionPrice, auctionPrice, mul₀_sup' hc]
  congr 1
  funext i
  ring

/-- **Positive homogeneity.** [`f(cβ) = c f(β)`](goal) for `f(β) = ∑_j max_i βᵢ v_ij` and
[`c ≥ 0`](hyp:hc). -/
theorem auctionRevenue_mul {c : ℝ} (hc : 0 ≤ c) :
    auctionRevenue v (fun i => c * β i) = c * auctionRevenue v β := by
  rw [auctionRevenue, auctionRevenue, mul_sum]
  exact sum_congr rfl fun j _ => auctionPrice_mul hc j

/-! ### Fact 1: buyer satisfaction -/

/-- **Fact 1 (Conitzer et al. Thm. 2).** At [an FPPE](hyp:h), [buyer `i`'s allocation is
feasible (`0 ≤ xᵢ ≤ 1`, within budget at prices `p`) and maximizes `bundleUtility` over every
nonnegative bundle within budget](goal). The bound `y ≤ 1` is not needed for optimality. -/
theorem buyer_satisfaction (h : IsFPPE v b β x) (i : ι) :
    (∀ j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∑ j, x i j * auctionPrice v β j ≤ b i) ∧
      bundleUtility v b (auctionPrice v β) i (x i) = utility v b β x i ∧
      ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → ∑ j, y j * auctionPrice v β j ≤ b i →
        bundleUtility v b (auctionPrice v β) i y ≤
          bundleUtility v b (auctionPrice v β) i (x i) := by
  have hbu : bundleUtility v b (auctionPrice v β) i (x i) = utility v b β x i := rfl
  refine ⟨fun j => ⟨h.x_nonneg i j, ?_⟩, h.spend_le i, hbu, fun y hy hyb => ?_⟩
  · exact (single_le_sum (fun i' _ => h.x_nonneg i' j) (mem_univ i)).trans (h.x_sum_le j)
  rw [hbu, utility_eq_div h i]
  have hβ := h.pos i
  set S := ∑ j, y j * auctionPrice v β j with hS
  have hA : ∑ j, y j * v i j ≤ S * (1 / β i) := by
    rw [hS, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hy j)
    rw [mul_one_div, le_div_iff₀ hβ, mul_comm]
    exact le_auctionPrice v β i j
  have hinv : 0 ≤ 1 / β i - 1 := by
    rw [sub_nonneg, le_div_iff₀ hβ, one_mul]; exact h.le_one i
  have key : 0 ≤ (b i - S) * (1 / β i - 1) := mul_nonneg (sub_nonneg.mpr hyb) hinv
  have e : b i / β i - (S * (1 / β i) + b i - S) = (b i - S) * (1 / β i - 1) := by
    rw [div_eq_mul_one_div (b i)]; ring
  simp only [bundleUtility]
  linarith

/-! ### Lemma 2: FPPE ⇒ EG, and uniqueness -/

omit [Nonempty ι] in
/-- The Euler bound for any other multipliers: for [a feasible allocation](hyp:h), [nonnegative
values](hyp:hv) and [positive multipliers `β'`](hyp:hβ'), [`∑ᵢ β'ᵢ µ̄ᵢ ≤ f(β')`](goal). -/
theorem sum_mul_itemUtility_le_revenue [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j)
    (h : IsPacedAllocation v β x) (hβ' : ∀ i, 0 < β' i) :
    ∑ i, β' i * itemUtility v x i ≤ auctionRevenue v β' := by
  have hp0 := auctionPrice_nonneg hv hβ'
  calc ∑ i, β' i * itemUtility v x i = ∑ j, ∑ i, x i j * (β' i * v i j) := by
        simp only [itemUtility, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, ∑ i, x i j * auctionPrice v β' j :=
        sum_le_sum fun j _ => sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_auctionPrice v β' i j) (h.x_nonneg i j)
    _ ≤ ∑ j, auctionPrice v β' j := sum_le_sum fun j _ => by
        rw [← sum_mul]; exact mul_le_of_le_one_left (hp0 j) (h.x_sum_le j)
    _ = auctionRevenue v β' := rfl

/-- **Lemma 2 with a margin.** For [nonnegative values](hyp:hv), [an FPPE `β`](hyp:h) and [any
`β' ∈ (0, 1]ⁿ`](hyp:hβ'0,hβ'1), [`H(β') − H(β) ≥ ∑ᵢ bᵢ (rᵢ − 1 − log rᵢ)` with
`rᵢ = β'ᵢ/βᵢ`](goal). -/
theorem egObjective_sub_ge (hv : ∀ i j, 0 ≤ v i j) (h : IsFPPE v b β x)
    (hβ'0 : ∀ i, 0 < β' i) (hβ'1 : ∀ i, β' i ≤ 1) :
    ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤
      egObjective v b β' - egObjective v b β := by
  have hR' := sum_mul_itemUtility_le_revenue hv h.toIsPacedAllocation hβ'0
  have hR := revenue_eq_sum_mul_itemUtility hv h.toIsPacedAllocation
  have hterm : ∀ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) ≤
      (β' i * itemUtility v x i - β i * itemUtility v x i) -
        (b i * Real.log (β' i) - b i * Real.log (β i)) := fun i => by
    have hβ := h.pos i
    rw [Real.log_div (hβ'0 i).ne' hβ.ne']
    have hu := utility_eq_div h i
    rw [utility] at hu
    have hr : b i * (β' i / β i - 1) = (β' i - β i) * (b i / β i) := by
      field_simp
    have hδ : 0 ≤ -((β' i - β i) * leftover v b β x i) := by
      obtain ⟨h1, h2⟩ := first_order_condition h i
      by_cases hi : β i < 1
      · rw [h1 hi, mul_zero, neg_zero]
      · have he : β i = 1 := le_antisymm (h.le_one i) (not_lt.mp hi)
        have := h2 he
        have : β' i - β i ≤ 0 := by rw [he]; linarith [hβ'1 i]
        nlinarith
    rw [← hu] at hr
    nlinarith [hr, hδ]
  calc ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i))
      ≤ ∑ i, ((β' i * itemUtility v x i - β i * itemUtility v x i) -
          (b i * Real.log (β' i) - b i * Real.log (β i))) := sum_le_sum fun i _ => hterm i
    _ = (∑ i, β' i * itemUtility v x i - ∑ i, β i * itemUtility v x i) -
          (∑ i, b i * Real.log (β' i) - ∑ i, b i * Real.log (β i)) := by
        simp only [sum_sub_distrib]
    _ ≤ egObjective v b β' - egObjective v b β := by
        rw [egObjective, egObjective]; linarith

/-- **Lemma 2 (FPPE ⇒ EG).** For [nonnegative values](hyp:hv), [nonnegative budgets](hyp:hb) and
[an FPPE `β`](hyp:h), [`H(β) ≤ H(β')` for every `β' ∈ (0, 1]ⁿ`](goal). -/
theorem egObjective_le (hv : ∀ i j, 0 ≤ v i j) (hb : ∀ i, 0 ≤ b i) (h : IsFPPE v b β x)
    (hβ'0 : ∀ i, 0 < β' i) (hβ'1 : ∀ i, β' i ≤ 1) :
    egObjective v b β ≤ egObjective v b β' := by
  have := egObjective_sub_ge hv h hβ'0 hβ'1
  have hnn : 0 ≤ ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) :=
    sum_nonneg fun i _ => mul_nonneg (hb i) (sub_nonneg.mpr
      (Real.log_le_sub_one_of_pos (div_pos (hβ'0 i) (h.pos i))))
  linarith

/-- **Uniqueness of `β`.** For [nonnegative values](hyp:hv), [positive budgets](hyp:hb) and [two
FPPEs](hyp:h,h'), [the multipliers agree](goal). -/
theorem beta_unique (hv : ∀ i j, 0 ≤ v i j) (hb : ∀ i, 0 < b i) (h : IsFPPE v b β x)
    (h' : IsFPPE v b β' x') : β = β' := by
  have h1 := egObjective_sub_ge hv h h'.pos h'.le_one
  have h2 := egObjective_le hv (fun i => (hb i).le) h' h.pos h.le_one
  have hg : ∀ i, 0 ≤ b i * (β' i / β i - 1 - Real.log (β' i / β i)) := fun i =>
    mul_nonneg (hb i).le (sub_nonneg.mpr
      (Real.log_le_sub_one_of_pos (div_pos (h'.pos i) (h.pos i))))
  have hsum : ∑ i, b i * (β' i / β i - 1 - Real.log (β' i / β i)) = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun i _ => hg i)
  rw [sum_eq_zero_iff_of_nonneg fun i _ => hg i] at hsum
  funext i
  have hz := hsum i (mem_univ i)
  have hr : β' i / β i = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (div_pos (h'.pos i) (h.pos i)) hne
    have : 0 < b i * (β' i / β i - 1 - Real.log (β' i / β i)) :=
      mul_pos (hb i) (by linarith)
    linarith
  rw [div_eq_one_iff_eq (h.pos i).ne'] at hr
  exact hr.symm

/-- **Unique prices.** Under the hypotheses of `beta_unique`, [the prices agree](goal). -/
theorem auctionPrice_unique (hv : ∀ i j, 0 ≤ v i j) (hb : ∀ i, 0 < b i) (h : IsFPPE v b β x)
    (h' : IsFPPE v b β' x') : auctionPrice v β = auctionPrice v β' := by
  rw [beta_unique hv hb h h']

/-- **Unique revenue.** Under the hypotheses of `beta_unique`, [the revenues agree](goal). -/
theorem revenue_unique (hv : ∀ i j, 0 ≤ v i j) (hb : ∀ i, 0 < b i) (h : IsFPPE v b β x)
    (h' : IsFPPE v b β' x') : auctionRevenue v β = auctionRevenue v β' := by
  rw [beta_unique hv hb h h']

/-- **Unique utilities.** Under the hypotheses of `beta_unique`, [each buyer's utility `uᵢ`
agrees across the two FPPEs](goal), even though the allocations, item utilities and leftovers may
differ. -/
theorem utility_unique (hv : ∀ i j, 0 ≤ v i j) (hb : ∀ i, 0 < b i) (h : IsFPPE v b β x)
    (h' : IsFPPE v b β' x') (i : ι) : utility v b β x i = utility v b β' x' i := by
  rw [utility_eq_div h, utility_eq_div h', beta_unique hv hb h h']

/-! ### Lemma 5: scale invariance and the budget-split design -/

omit [Fintype J] in
/-- [Scaling values by `c ≥ 0` scales prices by `c`](goal) ([`c ≥ 0`](hyp:hc)). -/
theorem auctionPrice_scale {c : ℝ} (hc : 0 ≤ c) (j : J) :
    auctionPrice (fun i j => c * v i j) β j = c * auctionPrice v β j := by
  rw [auctionPrice, auctionPrice, mul₀_sup' hc]
  congr 1
  funext i
  ring

/-- [Scaling values by `c ≥ 0` scales spends by `c`](goal). -/
theorem auctionSpend_scale {c : ℝ} (hc : 0 ≤ c) (i : ι) :
    auctionSpend (fun i j => c * v i j) β x i = c * auctionSpend v β x i := by
  rw [auctionSpend, auctionSpend, mul_sum]
  exact sum_congr rfl fun j _ => by rw [auctionPrice_scale hc]; ring

/-- [Scaling values by `c ≥ 0` scales revenue by `c`](goal). -/
theorem auctionRevenue_scale {c : ℝ} (hc : 0 ≤ c) :
    auctionRevenue (fun i j => c * v i j) β = c * auctionRevenue v β := by
  rw [auctionRevenue, auctionRevenue, mul_sum]
  exact sum_congr rfl fun j _ => auctionPrice_scale hc j

/-- **Lemma 5 (scale invariance).** For [`c > 0`](hyp:hc) and [an FPPE of `(b, v)`](hyp:h),
[`(β, x)` is an FPPE of `(cb, cv)`](goal). -/
theorem isFPPE_scale {c : ℝ} (hc : 0 < c) (h : IsFPPE v b β x) :
    IsFPPE (fun i j => c * v i j) (fun i => c * b i) β x where
  pos := h.pos
  le_one := h.le_one
  x_nonneg := h.x_nonneg
  x_sum_le := h.x_sum_le
  win_bid i j hx := by
    rw [auctionPrice_scale hc.le, ← h.win_bid i j hx]; ring
  x_sum_eq j hp := by
    rw [auctionPrice_scale hc.le] at hp
    exact h.x_sum_eq j (pos_of_mul_pos_right hp hc.le)
  spend_le i := by
    rw [auctionSpend_scale hc.le]; exact mul_le_mul_of_nonneg_left (h.spend_le i) hc.le
  spend_eq i hi := by rw [auctionSpend_scale hc.le, h.spend_eq i hi]

/-- **Lemma 5, both directions.** For [`c > 0`](hyp:hc), [`(β, x)` is an FPPE of `(cb, cv)` iff
it is one of `(b, v)`](goal). -/
theorem isFPPE_scale_iff {c : ℝ} (hc : 0 < c) :
    IsFPPE (fun i j => c * v i j) (fun i => c * b i) β x ↔ IsFPPE v b β x := by
  refine ⟨fun h => ?_, isFPPE_scale hc⟩
  have h' := isFPPE_scale (inv_pos.mpr hc) h
  have ev : (fun i j => c⁻¹ * (c * v i j)) = v := by
    funext i j; field_simp
  have eb : (fun i => c⁻¹ * (c * b i)) = b := by
    funext i; field_simp
  rwa [ev, eb] at h'

/-- **Budget split in the proportional market (§4).** Arm 1 gets share [`π ∈ (0, 1)`](hyp:hπ0,hπ1)
of every item's supply, so its values are `π v₁`, and share `π` of every budget; arm 0 gets the
rest, with values `(1 − π) v₀` and budgets `(1 − π) b`. Given [an FPPE of each
arm](hyp:h₁,h₀), [each arm's `(β, x)` is an FPPE of the full market `(b, v_w)`, and the
budget-split estimator `REV₁/π − REV₀/(1 − π)` equals `REV(b, v₁) − REV(b, v₀)`](goal).

This is the limit-market identity: each arm's supply is an exact proportional copy of the whole
market. In the paper the arms are random item samples, and the sampling error of the arm
revenues is what Thm. 4 (the A/B CLT) controls; that is not formalized here. -/
theorem budgetSplit_estimator_eq {v₁ v₀ : ι → J → ℝ} {β₁ β₀ : ι → ℝ} {x₁ x₀ : ι → J → ℝ}
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀) :
    IsFPPE v₁ b β₁ x₁ ∧ IsFPPE v₀ b β₀ x₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ β₁ - auctionRevenue v₀ β₀ := by
  have hπ0' : 0 < 1 - π := sub_pos.mpr hπ1
  refine ⟨(isFPPE_scale_iff hπ0).mp h₁, (isFPPE_scale_iff hπ0').mp h₀, ?_⟩
  rw [auctionRevenue_scale hπ0.le, auctionRevenue_scale hπ0'.le,
    mul_div_cancel_left₀ _ hπ0.ne', mul_div_cancel_left₀ _ hπ0'.ne']

/-- **Budget split recovers the global effect (proportional market).** Under the hypotheses of
`budgetSplit_estimator_eq`, with [nonnegative values](hyp:hv₁,hv₀), [positive budgets](hyp:hb)
and [an FPPE of each full market](hyp:g₁,g₀), [each arm runs at the global multipliers and the
budget-split estimator equals the global treatment effect `REV*(1) − REV*(0)`](goal). -/
theorem budgetSplit_estimator_eq_global {v₁ v₀ : ι → J → ℝ} {β₁ β₀ γ₁ γ₀ : ι → ℝ}
    {x₁ x₀ y₁ y₀ : ι → J → ℝ} {π : ℝ} (hv₁ : ∀ i j, 0 ≤ v₁ i j) (hv₀ : ∀ i j, 0 ≤ v₀ i j)
    (hb : ∀ i, 0 < b i) (hπ0 : 0 < π) (hπ1 : π < 1)
    (h₁ : IsFPPE (fun i j => π * v₁ i j) (fun i => π * b i) β₁ x₁)
    (h₀ : IsFPPE (fun i j => (1 - π) * v₀ i j) (fun i => (1 - π) * b i) β₀ x₀)
    (g₁ : IsFPPE v₁ b γ₁ y₁) (g₀ : IsFPPE v₀ b γ₀ y₀) :
    β₁ = γ₁ ∧ β₀ = γ₀ ∧
      auctionRevenue (fun i j => π * v₁ i j) β₁ / π -
          auctionRevenue (fun i j => (1 - π) * v₀ i j) β₀ / (1 - π) =
        auctionRevenue v₁ γ₁ - auctionRevenue v₀ γ₀ := by
  obtain ⟨f₁, f₀, he⟩ := budgetSplit_estimator_eq hπ0 hπ1 h₁ h₀
  have e₁ := beta_unique hv₁ hb f₁ g₁
  have e₀ := beta_unique hv₀ hb f₀ g₀
  exact ⟨e₁, e₀, by rw [he, e₁, e₀]⟩

/-! ### App. C: gradient and Hessian of `H` without ties -/

/-- [No ties at `β`](goal): every item with a positive price has a single highest bidder. This is
the finite analogue of the conclusion of Lemma 1 (SMO ⇒ no ties almost surely). -/
def NoTies (v : ι → J → ℝ) (β : ι → ℝ) : Prop :=
  ∀ j, 0 < auctionPrice v β j → ∀ i i', i ≠ i' → β i * v i j = auctionPrice v β j →
    β i' * v i' j < auctionPrice v β j

/-- **Local linearity of prices.** For [nonnegative values](hyp:hv), [a paced allocation at
`β`](hyp:h) and [no ties](hyp:hnt), [for `β'` near `β`, every price is
`p_j(β') = ∑ᵢ x_ij β'ᵢ v_ij`](goal): the winner of each item does not change. -/
theorem auctionPrice_eventually (hv : ∀ i j, 0 ≤ v i j) (h : IsPacedAllocation v β x)
    (hnt : NoTies v β) :
    ∀ᶠ β' in 𝓝 β, ∀ j, auctionPrice v β' j = ∑ i, x i j * (β' i * v i j) := by
  rw [eventually_all]
  intro j
  rcases (auctionPrice_nonneg hv h.pos j).eq_or_lt with hp | hp
  · -- price zero: every value of the item is zero
    have hv0 : ∀ i, v i j = 0 := fun i => by
      have h1 := le_auctionPrice v β i j
      rw [← hp] at h1
      have h2 := mul_nonneg (h.pos i).le (hv i j)
      have h3 : β i * v i j = 0 := le_antisymm h1 h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 (h.pos i).ne'
      · exact h4
    refine Eventually.of_forall fun β' => ?_
    have hf : (fun i => β' i * v i j) = fun _ => 0 := funext fun i => by rw [hv0 i, mul_zero]
    rw [auctionPrice, hf, sup'_const]
    simp [hv0]
  · obtain ⟨w, -, hw⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty
      (fun i => β i * v i j)
    have hw' : β w * v w j = auctionPrice v β j := hw.symm
    have hx0 : ∀ i, i ≠ w → x i j = 0 := fun i hi => by
      by_contra hne
      have hpos : 0 < x i j := lt_of_le_of_ne (h.x_nonneg i j) (Ne.symm hne)
      have := hnt j hp w i (Ne.symm hi) hw'
      rw [h.win_bid i j hpos] at this
      exact lt_irrefl _ this
    have hxw : x w j = 1 := by
      have := h.x_sum_eq j hp
      rwa [sum_eq_single w (fun i _ hi => hx0 i hi) (by simp)] at this
    have hev : ∀ᶠ β' in 𝓝 β, ∀ i, i ≠ w → β' i * v i j < β' w * v w j := by
      rw [eventually_all]
      intro i
      by_cases hi : i = w
      · exact Eventually.of_forall fun _ h' => absurd hi h'
      · have hlt : β i * v i j < β w * v w j := by
          rw [hw']; exact hnt j hp w i (Ne.symm hi) hw'
        have c1 : ContinuousAt (fun β' : ι → ℝ => β' i * v i j) β :=
          ((continuous_apply i).mul continuous_const).continuousAt
        have c2 : ContinuousAt (fun β' : ι → ℝ => β' w * v w j) β :=
          ((continuous_apply w).mul continuous_const).continuousAt
        exact (c1.eventually_lt c2 hlt).mono fun _ h' _ => h'
    refine hev.mono fun β' hβ' => ?_
    have hrhs : ∑ i, x i j * (β' i * v i j) = β' w * v w j := by
      rw [sum_eq_single w (fun i _ hi => by rw [hx0 i hi, zero_mul]) (by simp), hxw, one_mul]
    rw [hrhs]
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) (le_auctionPrice v β' w j)
    by_cases hi : i = w
    · rw [hi]
    · exact (hβ' i hi).le

/-- **Local separability of `H`.** Under [nonnegative values](hyp:hv), [a paced allocation at
`β`](hyp:h) and [no ties](hyp:hnt), [near `β`,
`H(β') = ∑ᵢ (β'ᵢ µ̄ᵢ − bᵢ log β'ᵢ)`](goal). -/
theorem egObjective_eventuallyEq (hv : ∀ i j, 0 ≤ v i j) (h : IsPacedAllocation v β x)
    (hnt : NoTies v β) :
    egObjective v b =ᶠ[𝓝 β]
      fun β' => ∑ i, (β' i * itemUtility v x i - b i * Real.log (β' i)) := by
  refine (auctionPrice_eventually hv h hnt).mono fun β' hβ' => ?_
  simp only [egObjective, auctionRevenue, hβ', sum_sub_distrib, itemUtility, mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

/-- The [partial derivative of `f` in coordinate `k` at `γ`](goal): the derivative of
`t ↦ f(γ with γₖ := t)` at `t = γₖ`. -/
noncomputable def partialDeriv (f : (ι → ℝ) → ℝ) (k : ι) (γ : ι → ℝ) : ℝ :=
  deriv (fun t => f (Function.update γ k t)) (γ k)

omit [Fintype ι] [Nonempty ι] in
theorem tendsto_update (γ : ι → ℝ) (k : ι) :
    Tendsto (fun t => Function.update γ k t) (𝓝 (γ k)) (𝓝 γ) := by
  have hc : Continuous fun t : ℝ => Function.update γ k t :=
    continuous_const.update k continuous_id
  simpa [Function.update_eq_self] using hc.tendsto (γ k)

omit [Nonempty ι] in
/-- The coordinate-line derivative of the separable function: for [`γₖ > 0`](hyp:hγ),
[`d/dt ∑ᵢ (γᵢ cᵢ − bᵢ log γᵢ)` along coordinate `k` is `cₖ − bₖ/γₖ`](goal). -/
theorem hasDerivAt_separable_line (γ c : ι → ℝ) (k : ι) (hγ : 0 < γ k) :
    HasDerivAt
      (fun t => ∑ i, (Function.update γ k t i * c i - b i * Real.log (Function.update γ k t i)))
      (c k - b k / γ k) (γ k) := by
  have hper : ∀ i ∈ (univ : Finset ι), HasDerivAt
      (fun t => Function.update γ k t i * c i - b i * Real.log (Function.update γ k t i))
      (if i = k then c k - b k / γ k else 0) (γ k) := by
    intro i _
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self, ite_true]
      have := ((hasDerivAt_id (γ i)).mul_const (c i)).sub
        ((Real.hasDerivAt_log hγ.ne').const_mul (b i))
      refine this.congr_deriv ?_
      rw [div_eq_mul_inv, one_mul]
    · simp only [Function.update_of_ne hi, ite_eq_right hi]
      exact hasDerivAt_const _ _
  refine (HasDerivAt.fun_sum hper).congr_deriv ?_
  simp

/-- **Gradient of `H` (App. C).** Under [nonnegative values](hyp:hv), [a paced allocation at
`β`](hyp:h) and [no ties](hyp:hnt), [the partial derivative of `H` in coordinate `k` at `β` exists
and equals `µ̄ₖ − bₖ/βₖ`](goal). -/
theorem hasDerivAt_egObjective_line (hv : ∀ i j, 0 ≤ v i j) (h : IsPacedAllocation v β x)
    (hnt : NoTies v β) (k : ι) :
    HasDerivAt (fun t => egObjective v b (Function.update β k t))
      (itemUtility v x k - b k / β k) (β k) :=
  (hasDerivAt_separable_line β (itemUtility v x) k (h.pos k)).congr_of_eventuallyEq
    ((tendsto_update β k).eventually (egObjective_eventuallyEq hv h hnt))

/-- **`∇H(β*) = −δ*` (App. C).** At [an FPPE](hyp:h) with [nonnegative values](hyp:hv) and [no
ties](hyp:hnt), [`∂H/∂βₖ (β) = µ̄ₖ − bₖ/βₖ = −δₖ`](goal). -/
theorem partialDeriv_egObjective (hv : ∀ i j, 0 ≤ v i j) (h : IsFPPE v b β x)
    (hnt : NoTies v β) (k : ι) :
    HasDerivAt (fun t => egObjective v b (Function.update β k t)) (-leftover v b β x k) (β k) ∧
      partialDeriv (egObjective v b) k β = itemUtility v x k - b k / β k ∧
      partialDeriv (egObjective v b) k β = -leftover v b β x k := by
  have hd := hasDerivAt_egObjective_line (b := b) hv h.toIsPacedAllocation hnt k
  have he : itemUtility v x k - b k / β k = -leftover v b β x k := by
    rw [← utility_eq_div h k, utility]; ring
  rw [he] at hd
  exact ⟨hd, hd.deriv.trans he.symm, hd.deriv⟩

omit [Nonempty ι] in
theorem partialDeriv_eventually [Nonempty ι] (hv : ∀ i j, 0 ≤ v i j)
    (h : IsPacedAllocation v β x) (hnt : NoTies v β) (k : ι) :
    ∀ᶠ γ in 𝓝 β, partialDeriv (egObjective v b) k γ = itemUtility v x k - b k / γ k := by
  have hpos : ∀ᶠ γ in 𝓝 β, 0 < γ k :=
    continuousAt_const.eventually_lt (continuous_apply k).continuousAt (h.pos k)
  filter_upwards [(egObjective_eventuallyEq (b := b) hv h hnt).eventually_nhds, hpos]
    with γ hγ hγk
  exact ((hasDerivAt_separable_line γ (itemUtility v x) k hγk).congr_of_eventuallyEq
    ((tendsto_update γ k).eventually hγ)).deriv

/-- **Hessian of `H` (bid-gap formula).** Under [nonnegative values](hyp:hv), [a paced allocation
at `β`](hyp:h) and [no ties](hyp:hnt), [the derivative in coordinate `l` of the `k`-th partial
derivative of `H` at `β` is `bₖ/βₖ²` if `k = l` and `0` otherwise](goal): the Hessian is
`diag(b/β²)`. -/
theorem hasDerivAt_partialDeriv_egObjective (hv : ∀ i j, 0 ≤ v i j)
    (h : IsPacedAllocation v β x) (hnt : NoTies v β) (k l : ι) :
    HasDerivAt (fun s => partialDeriv (egObjective v b) k (Function.update β l s))
      (if k = l then b k / β k ^ 2 else 0) (β l) := by
  have hE := (tendsto_update β l).eventually (partialDeriv_eventually (b := b) hv h hnt k)
  by_cases hkl : k = l
  · subst hkl
    simp only [Function.update_self, ite_true] at hE ⊢
    have hβ := (h.pos k).ne'
    have hd := ((hasDerivAt_inv hβ).const_mul (b k)).const_sub (itemUtility v x k)
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq (hE.mono fun s hs => ?_)
    · rw [div_eq_mul_inv]; ring
    · simp only [hs, div_eq_mul_inv]
  · simp only [Function.update_of_ne hkl, ite_eq_right hkl] at hE ⊢
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq hE

end ExperimentLib.LiaoKroer
