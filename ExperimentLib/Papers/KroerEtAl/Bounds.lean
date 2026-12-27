module

public import ExperimentLib.Papers.KroerEtAl.LQFS

/-!
# Equilibria of the approximate market under the true values

An equilibrium computed with approximate values `v'` is judged by the true values `v`. The bounds
are per buyer, by `‖Δvᵢ‖₁`, hence at most `‖ΔV‖_{1,∞}`. Envy and the maximin share need equal
budgets, which the paper does not say; `Counterexamples.lean` shows that they fail without.

## Main results

* `metric_bounds`: regret, envy, MMS gap, and strong Pareto improvement (Theorems 3 and 7).
* `welfare_bound`: weighted welfare (Theorems 4 and 7).
* `nsw_le_approx`, `nsw_le_true`: Nash welfare (Theorem 5), with approximate and with true values.
* `indivisible_bounds`: the bounds when bundles are restricted to a set `D`.

## References

* [kroer2021computing]
-/

open Finset ExperimentLib.Economics.Fisher

@[expose] public section

namespace ExperimentLib.KroerEtAl

variable {ι J : Type*} [Fintype ι] [Fintype J] {v v' : ι → J → ℝ} {B : ι → ℝ} {p : J → ℝ}
  {x xs : ι → J → ℝ} {q : ℝ}

/-- **Bounds for restricted bundles.** Let [`(p, x)` be an equilibrium under `v'` with bundles in
`D`](hyp:h). Under `v`, [no allowed affordable bundle beats a buyer's own by more than `‖Δvᵢ‖₁`; the
same holds for the bundles of buyers with no larger budget; with equal budgets every feasible
allocation of allowed bundles has one that buyer `i` prefers by at most `‖Δvᵢ‖₁`; and every such
allocation has a buyer whose gain is at most `‖Δvᵢ‖₁`](goal). -/
theorem indivisible_bounds [Nonempty ι] {D : Set (J → ℝ)} (h : IsEquilibriumOn D q v' B 1 p x) :
    (∀ i, ∀ z ∈ D, z ∈ budgetSet 1 p (B i) →
      util v B p q i z ≤ util v B p q i (x i) + rowError v v' i) ∧
    (∀ i k, B k ≤ B i → util v B p q i (x k) ≤ util v B p q i (x i) + rowError v v' i) ∧
    ((∀ i k, B i = B k) → ∀ y : ι → J → ℝ, IsFeasible 1 y → (∀ i, y i ∈ D) →
      ∀ i, ∃ k, util v B p q i (y k) ≤ util v B p q i (x i) + rowError v v' i) ∧
    (∀ y : ι → J → ℝ, IsFeasible 1 y → (∀ i, y i ∈ D) →
      ∃ i, util v B p q i (y i) ≤ util v B p q i (x i) + rowError v v' i) := by
  have hx := h.isFeasible
  refine ⟨fun i z hD hz => ?_, fun i k hB => ?_, fun hB y hy hD i => ?_, fun y hy hD => ?_⟩
  · exact util_le_add_rowError (fun j => ⟨hz.1 j, hz.2.2 j⟩) (hx.mem_unit i) (h.opt i z hD hz)
  · exact util_le_add_rowError (hx.mem_unit k) (hx.mem_unit i) (h.util_le_of_budget_le hB)
  · obtain ⟨k, hk⟩ := h.exists_util_le_of_budget_eq hB hy hD i
    exact ⟨k, util_le_add_rowError (hy.mem_unit k) (hx.mem_unit i) hk⟩
  · obtain ⟨i, hi⟩ := h.exists_util_le hy hD
    exact ⟨i, util_le_add_rowError (hy.mem_unit i) (hx.mem_unit i) hi⟩

/-- **Theorems 3 and 7, corrected.** Let [`(p, x)` be an equilibrium under `v'`](hyp:h) with
[nonnegative budgets](hyp:hB). Under `v`, [the regret of every buyer is at most `‖ΔV‖_{1,∞}`; if
budgets are equal, so are their envy, their MMS gap, and their shortfall from the value of `1/n` of
every item; and for every feasible allocation the buyer who gains least gains at most
`‖ΔV‖_{1,∞}`](goal). Regret compares with bundles `y ≤ 1`, as in Section 4.2 of the paper. -/
theorem metric_bounds [Nonempty ι] (h : IsEquilibriumOn Set.univ q v' B 1 p x)
    (hB : ∀ i, 0 ≤ B i) :
    (∀ i, regret v B 1 p q x i ≤ normError v v') ∧
    ((∀ i k, B i = B k) → ∀ i, envy v B p q x i ≤ normError v v' ∧
      mmsGap v B 1 p q x i ≤ normError v v' ∧
      util v B p q i (fun _ => 1 / (Fintype.card ι : ℝ)) ≤
        util v B p q i (x i) + normError v v') ∧
    ∀ y, IsFeasible 1 y → weakestGain v B p q x y ≤ normError v v' := by
  obtain ⟨h1, h2, h3, h4⟩ := indivisible_bounds (v := v) h
  have hle := rowError_le v v'
  have h1' : ∀ j : J, (0 : ℝ) ≤ (1 : J → ℝ) j := fun _ => zero_le_one
  refine ⟨fun i => ?_, fun hBe i => ⟨?_, ?_, ?_⟩, fun y hy => ?_⟩
  · rw [regret_le_iff h1' (hB i)]
    intro z hz
    linarith [h1 i z (Set.mem_univ _) hz, hle i]
  · rw [envy_le_iff]
    intro k
    linarith [h2 i k (hBe k i).le, hle i]
  · rw [mmsGap_le_iff h1' i ((rowError_nonneg v v' i).trans (hle i))]
    intro y hy
    obtain ⟨k, hk⟩ := h3 hBe y hy (fun _ => Set.mem_univ _) i
    exact ⟨k, by linarith [hle i]⟩
  · obtain ⟨k, hk⟩ := h3 hBe _ isFeasible_share (fun _ => Set.mem_univ _) i
    linarith [hle i]
  · rw [weakestGain_le_iff]
    obtain ⟨i, hi⟩ := h4 y hy fun _ => Set.mem_univ _
    exact ⟨i, by linarith [hle i]⟩

/-- **Theorem 3, corrected**: `metric_bounds` for [a linear market](hyp:h), with [nonnegative
budgets](hyp:hB). [Envy and the MMS gap are bounded when budgets are equal](goal). -/
theorem metric_bounds_linear [Nonempty ι] (h : IsEquilibrium v' B 1 p x) (hB : ∀ i, 0 ≤ B i) :
    (∀ i, regret v B 1 p 0 x i ≤ normError v v') ∧
    ((∀ i k, B i = B k) → ∀ i, envy v B p 0 x i ≤ normError v v' ∧
      mmsGap v B 1 p 0 x i ≤ normError v v') ∧
    ∀ y, IsFeasible 1 y → weakestGain v B p 0 x y ≤ normError v v' :=
  let ⟨h1, h2, h3⟩ := metric_bounds (isEquilibrium_iff_on.mp h) hB
  ⟨h1, fun hBe i => ⟨(h2 hBe i).1, (h2 hBe i).2.1⟩, h3⟩

/-- **Theorem 4.** If [`x` maximizes welfare under `v'`](hyp:h) with [nonnegative
weights](hyp:hβ), then [it maximizes welfare under `v` up to `∑ᵢ βᵢ ‖Δvᵢ‖₁`, and this error is at
most `‖β‖₁ ‖ΔV‖_{1,∞}`](goal). -/
theorem welfare_bound [Nonempty ι] {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) (hx : IsFeasible 1 x)
    (h : ∀ y, IsFeasible 1 y →
      ∑ i, β i * util v' B p q i (y i) ≤ ∑ i, β i * util v' B p q i (x i)) :
    (∀ y, IsFeasible 1 y → ∑ i, β i * util v B p q i (y i) - ∑ i, β i * rowError v v' i ≤
      ∑ i, β i * util v B p q i (x i)) ∧
    ∑ i, β i * rowError v v' i ≤ (∑ i, |β i|) * normError v v' := by
  constructor
  · exact Global.holds_of_holds (v := v) (v' := v') (p := p) (B := B) (q := q)
      ⟨fun _ _ => {y | IsFeasible 1 y}, β, hβ⟩ hx (fun _ hy => hy)
      (fun y hy => by simpa using h y hy)
  · rw [sum_mul]
    exact sum_le_sum fun i _ => by
      rw [abs_of_nonneg (hβ i)]
      exact mul_le_mul_of_nonneg_left (rowError_le v v' i) (hβ i)

/-- Theorem 4 for the linear market, where [`β` are the inverse bang-per-buck weights](goal) of [an
Eisenberg–Gale solution under `v'`](hyp:h). -/
theorem welfare_bound_eg [Nonempty ι] (h : IsEGOptimal v' B 1 x) (hv' : ∀ i j, 0 ≤ v' i j)
    (hB : ∀ i, 0 ≤ B i) {y : ι → J → ℝ} (hy : IsFeasible 1 y) :
    ∑ i, B i / value v' i (x i) * value v i (y i) -
        ∑ i, B i / value v' i (x i) * rowError v v' i ≤
      ∑ i, B i / value v' i (x i) * value v i (x i) := by
  have := (welfare_bound (v := v) (v' := v') (B := B) (p := 0) (q := 0)
    (β := fun i => B i / value v' i (x i)) (fun i => div_nonneg (hB i) (h.pos i).le)
    h.toIsFeasible fun y hy => by simpa only [util_zero] using h.negishi hv' hB hy).1 y hy
  simpa only [util_zero] using this

/-- **Welfare weights of an equilibrium, corrected.** At [an equilibrium without supply
caps](hyp:h) the weights `βᵢ = Bᵢ/uᵢ(xᵢ)`, the inverse of utility per unit of money, [are positive,
and the allocation maximizes `∑ βᵢ uᵢ` over feasible allocations](goal). -/
theorem walrasian_negishi {s : J → ℝ} (h : IsWalrasian v B s p x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 < B i) (hv' : ∀ i, ∃ j, 0 < v i j) :
    (∀ i, 0 < B i / value v i (x i)) ∧ ∀ y, IsFeasible s y →
      ∑ i, B i / value v i (x i) * value v i (y i) ≤
        ∑ i, B i / value v i (x i) * value v i (x i) :=
  ⟨fun i => div_pos (hB i) (h.value_pos hv hB hv' i), fun _ hy =>
    (h.isEGOptimal hv hB hv').negishi hv (fun i => (hB i).le) hy⟩

/-! ### Nash social welfare -/

/-- [Nash social welfare](goal), the product of the utilities. -/
def nsw (v : ι → J → ℝ) (x : ι → J → ℝ) : ℝ := ∏ i, value v i (x i)

omit [Fintype ι] in
theorem value_le_add_rowError {i : ι} {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    value v i z ≤ value v' i z + rowError v v' i := by
  have h1 := neg_mul_rowError_le v v' i (z := fun j => -z j) (M := 1) fun j => by
    rw [abs_neg, abs_of_nonneg (hz j).1]; exact (hz j).2
  simp only [mul_neg, sum_neg_distrib, one_mul, neg_le_neg_iff, sub_mul, sum_sub_distrib] at h1
  simp only [value]; linarith

omit [Fintype ι] in
theorem rowError_comm (i : ι) : rowError v v' i = rowError v' v i := by
  simp only [rowError, abs_sub_comm]

omit [Fintype ι] in
theorem value_le_mul {i : ι} {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1)
    (hpos : 0 < value v' i z) :
    value v i z ≤ (1 + rowError v v' i / value v' i z) * value v' i z := by
  rw [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  exact value_le_add_rowError hz

/-- **Theorem 5 with budget weights.** For [an Eisenberg–Gale solution `x` under `v'`](hyp:h) and
[any feasible `xs`](hyp:hxs) [with positive approximate utilities](hyp:hpos), [the budget-weighted
Nash welfare of `xs` under `v` is at most `∏ (1 + ‖Δvᵢ‖₁/v'ᵢ·xsᵢ)^Bᵢ` times that of `x` under
`v'`](goal). -/
theorem nsw_le_approx_budget (h : IsEGOptimal v' B 1 x) (hv : ∀ i j, 0 ≤ v i j)
    (hB : ∀ i, 0 ≤ B i) (hxs : IsFeasible 1 xs) (hpos : ∀ i, 0 < value v' i (xs i)) :
    ∏ i, value v i (xs i) ^ B i ≤
      (∏ i, (1 + rowError v v' i / value v' i (xs i)) ^ B i) * ∏ i, value v' i (x i) ^ B i := by
  have hfac : ∀ i, 0 ≤ 1 + rowError v v' i / value v' i (xs i) := fun i =>
    add_nonneg zero_le_one (div_nonneg (rowError_nonneg v v' i) (hpos i).le)
  have h1 : ∏ i, value v' i (xs i) ^ B i ≤ ∏ i, value v' i (x i) ^ B i := by
    have h2 := h.max xs hxs hpos
    rw [← Real.log_le_log_iff (prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _)
      (prod_pos fun i _ => Real.rpow_pos_of_pos (h.pos i) _),
      Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne',
      Real.log_prod fun i _ => (Real.rpow_pos_of_pos (h.pos i) _).ne',
      sum_congr rfl fun i _ => Real.log_rpow (hpos i) (B i),
      sum_congr rfl fun i _ => Real.log_rpow (h.pos i) (B i)]
    exact h2
  calc ∏ i, value v i (xs i) ^ B i
      ≤ ∏ i, ((1 + rowError v v' i / value v' i (xs i)) * value v' i (xs i)) ^ B i :=
        prod_le_prod₀ (fun i _ => Real.rpow_nonneg (value_nonneg hv i (hxs.nonneg i)) _)
          fun i _ => Real.rpow_le_rpow (value_nonneg hv i (hxs.nonneg i))
            (value_le_mul (hxs.mem_unit i) (hpos i)) (hB i)
    _ = (∏ i, (1 + rowError v v' i / value v' i (xs i)) ^ B i) *
          ∏ i, value v' i (xs i) ^ B i := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => Real.mul_rpow (hfac i) (hpos i).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (prod_nonneg fun i _ => Real.rpow_nonneg (hfac i) _)

/-- **Theorem 5 as its proof reads it**, with [equal budgets](hyp:hb,hB): the Nash welfare of the
approximate solution is [measured with the approximate values](goal). -/
theorem nsw_le_approx {b : ℝ} (hb : 0 < b) (hB : ∀ i, B i = b) (h : IsEGOptimal v' B 1 x)
    (hv : ∀ i j, 0 ≤ v i j) (hxs : IsFeasible 1 xs) (hpos : ∀ i, 0 < value v' i (xs i)) :
    nsw v xs ≤ (∏ i, (1 + rowError v v' i / value v' i (xs i))) * nsw v' x := by
  have h1 := nsw_le_approx_budget h hv (fun i => by rw [hB]; exact hb.le) hxs hpos
  simp only [hB] at h1
  have hfac : ∀ i, 0 ≤ 1 + rowError v v' i / value v' i (xs i) := fun i =>
    add_nonneg zero_le_one (div_nonneg (rowError_nonneg v v' i) (hpos i).le)
  rw [Real.finsetProd_rpow _ _ fun i _ => value_nonneg hv i (hxs.nonneg i),
    Real.finsetProd_rpow _ _ fun i _ => hfac i,
    Real.finsetProd_rpow _ _ fun i _ => (h.pos i).le,
    ← Real.mul_rpow (prod_nonneg fun i _ => hfac i) (prod_nonneg fun i _ => (h.pos i).le)] at h1
  exact (Real.rpow_le_rpow_iff (prod_nonneg fun i _ => value_nonneg hv i (hxs.nonneg i))
    (mul_nonneg (prod_nonneg fun i _ => hfac i) (prod_nonneg fun i _ => (h.pos i).le)) hb).mp h1

/-- **Theorem 5, corrected**, with [equal budgets](hyp:hb,hB) and Nash welfare under the true values
on both sides. If [the approximate solution has positive true utilities](hyp:hpos'), [the bound
holds with the second factor `∏ (1 + ‖Δvᵢ‖₁/vᵢ·xᵢ)`](goal). -/
theorem nsw_le_true {b : ℝ} (hb : 0 < b) (hB : ∀ i, B i = b) (h : IsEGOptimal v' B 1 x)
    (hv : ∀ i j, 0 ≤ v i j) (hxs : IsFeasible 1 xs) (hpos : ∀ i, 0 < value v' i (xs i))
    (hpos' : ∀ i, 0 < value v i (x i)) :
    nsw v xs ≤ (∏ i, (1 + rowError v v' i / value v' i (xs i))) *
      (∏ i, (1 + rowError v v' i / value v i (x i))) * nsw v x := by
  refine (nsw_le_approx hb hB h hv hxs hpos).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ =>
    add_nonneg zero_le_one (div_nonneg (rowError_nonneg v v' i) (hpos i).le))
  rw [nsw, nsw, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => (h.pos i).le) fun i _ => ?_
  rw [rowError_comm]
  exact value_le_mul (h.mem_unit i) (hpos' i)

end ExperimentLib.KroerEtAl
