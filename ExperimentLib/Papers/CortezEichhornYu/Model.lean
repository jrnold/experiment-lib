/-
Cortez, Eichhorn & Yu, "Staggered Rollout Designs Enable Causal Inference Under Interference
Without Network Knowledge" (arXiv:2205.14552v4, NeurIPS 2022), §2: the low-degree polynomial
potential-outcomes model.

* `mono S z`: the treatment monomial `∏_{j ∈ S} z_j` as a real number.
* `Model`: coefficients `c i S`, one per unit and subset of units; the outcome is
  `Y_i(z) = Σ_S c_{i,S} ∏_{j ∈ S} z_j` (eq. `eq:ppom`). Every subset is allowed; the degree and
  neighbourhood restrictions are separate predicates.
* `Model.HasDegree β` (Assumption "Low Polynomial Degree"): `c_{i,S} = 0` when `|S| > β`.
* `Model.Supported N`: `c_{i,S} ≠ 0` only for `S ⊆ N_i`, with `N_i` the in-neighbourhood
  (self-loops allowed, directed). `Y_depends_only` is Assumption "Neighborhood Interference".
* `Model.tte`: `TTE = (1/n) Σ_i (Y_i(1) − Y_i(0))`; `tte_eq_coef` is the paper's
  `TTE = (1/n) Σ_i Σ_{S ≠ ∅} c_{i,S}`.
* `Model.absSum i = Σ_S |c_{i,S}|` (the paper's per-unit `Y_max`), with `abs_Y_le`; and
  `Model.influence j = L_j = Σ_i Σ_{S ∋ j} |c_{i,S}|`.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [treatment monomial](goal) `∏_{j ∈ S} z_j` of [a set of units](hyp:S) under [an
assignment](hyp:z): one if every unit of `S` is treated, zero otherwise. -/
def mono (S : Finset U) (z : U → Bool) : ℝ := ∏ j ∈ S, if z j then 1 else 0

omit [Fintype U] [DecidableEq U] in
lemma mono_nonneg (S : Finset U) (z : U → Bool) : 0 ≤ mono S z :=
  Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num

omit [Fintype U] [DecidableEq U] in
lemma mono_le_one (S : Finset U) (z : U → Bool) : mono S z ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => by split_ifs <;> norm_num) (fun j _ => by split_ifs <;> norm_num)

omit [Fintype U] [DecidableEq U] in
@[simp] lemma mono_true (S : Finset U) : mono S (fun _ => true) = 1 := by simp [mono]

omit [Fintype U] in
@[simp] lemma mono_false (S : Finset U) : mono S (fun _ => false) = if S = ∅ then 1 else 0 := by
  unfold mono
  by_cases h : S = ∅
  · simp [h]
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero hj (by simp)

omit [Fintype U] [DecidableEq U] in
/-- A monomial reads only the treatments of its own units. -/
lemma mono_congr (S : Finset U) {z z' : U → Bool} (h : ∀ j ∈ S, z j = z' j) :
    mono S z = mono S z' :=
  Finset.prod_congr rfl fun j hj => by rw [h j hj]

/-- The [low-degree polynomial potential-outcomes model](goal): [one coefficient
`c_{i,S}`](hyp:c) per unit and set of units. -/
structure Model (U : Type*) where
  /-- The coefficient `c_{i,S}`: the effect on unit `i` of treating every unit of `S`. -/
  c : U → Finset U → ℝ

namespace Model

variable (M : Model U)

/-- The [potential outcome](goal) `Y_i(z) = Σ_S c_{i,S} ∏_{j ∈ S} z_j` of [a unit](hyp:i)
under [an assignment](hyp:z) (eq. `eq:ppom`). -/
noncomputable def Y (i : U) (z : U → Bool) : ℝ := ∑ S, M.c i S * mono S z

/-- [Degree at most `β`](goal): [every coefficient on a set of more than `β`
units](hyp:β) is zero (Assumption "Low Polynomial Degree"). -/
def HasDegree (β : ℕ) : Prop := ∀ i S, β < S.card → M.c i S = 0

/-- [Supported on the in-neighbourhoods](goal) [`N`](hyp:N): a nonzero coefficient
`c_{i,S}` has `S ⊆ N_i`. -/
def Supported (N : U → Finset U) : Prop := ∀ i S, M.c i S ≠ 0 → S ⊆ N i

/-- The [total treatment effect](goal) `TTE = (1/n) Σ_i (Y_i(1) − Y_i(0))` (eq.
`eq:TTE_Ydefn`). -/
noncomputable def tte : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (M.Y i (fun _ => true) - M.Y i (fun _ => false))

/-- The [absolute coefficient mass](goal) `Σ_S |c_{i,S}|` of [a unit](hyp:i); the paper's
`Y_max` is its maximum over units. -/
noncomputable def absSum (i : U) : ℝ := ∑ S, |M.c i S|

/-- The [influence](goal) `L_j = Σ_i Σ_{S ∋ j} |c_{i,S}|` of [a unit](hyp:j). -/
noncomputable def influence (j : U) : ℝ := ∑ i, ∑ S, if j ∈ S then |M.c i S| else 0

/-- [`TTE = (1/n) Σ_i Σ_{S ≠ ∅} c_{i,S}`](goal). -/
theorem tte_eq_coef :
    M.tte = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ S, (if S = ∅ then 0 else M.c i S) := by
  unfold tte Y
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [mono_true, mono_false]
  split_ifs <;> ring

omit [DecidableEq U] in
/-- [`|Y_i(z)| ≤ Σ_S |c_{i,S}|`](goal) for [every assignment](hyp:z). -/
theorem abs_Y_le (i : U) (z : U → Bool) : |M.Y i z| ≤ M.absSum i := by
  unfold Y absSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul, abs_of_nonneg (mono_nonneg S z)]
  exact mul_le_of_le_one_right (abs_nonneg _) (mono_le_one S z)

omit [DecidableEq U] in
/-- **Neighbourhood interference.** If [the coefficients are supported on the
in-neighbourhoods](hyp:hN), then [`Y_i(z)` depends only on the treatments in `N_i`](goal). -/
theorem Y_depends_only {N : U → Finset U} (hN : M.Supported N) (i : U) {z z' : U → Bool}
    (h : ∀ j ∈ N i, z j = z' j) : M.Y i z = M.Y i z' := by
  unfold Y
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hc : M.c i S = 0
  · simp [hc]
  · rw [mono_congr S fun j hj => h j (hN i S hc hj)]

end Model

end CortezEichhornYu
