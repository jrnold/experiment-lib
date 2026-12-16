module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-!
# Geo experiments: ad spend differentials and the rank-and-group assignment

In a geo experiment [vaver2011] a region is partitioned into geographic areas ("geos"), a set `T`
of treatment geos has its ad spend changed during a test period, and the return on ad spend is
estimated from a geo-level regression. This file holds the definitions that describe the design
and the spend side, shared by the geo-experiment papers.

## Main definitions

* `spendDifferential T γ₀ γ₁ s₁ s₀`: the ad spend differential of a geo, test spend minus the
  counterfactual `γ₀ + γ₁ s₀` in treatment geos and zero in control geos.
* `propAllocation T Δ y₀`: an aggregate differential `Δ` split over the treatment geos in
  proportion to their pretest response `y₀`.
* `rankGroupTreated c`: the treatment set of the rank-and-group assignment, where geos are
  indexed by (group, rank within the group) and `c k` is the geo chosen in group `k`.

## Main results

* `sum_propAllocation`: the proportional allocation adds up to `Δ` over the treatment geos.
* `card_rankGroupTreated`: one geo per group is treated, so `N / M` geos in all.
* `card_rankGroup_choices_mem`: under the uniform choice in each group, each geo is treated in a
  fraction `1/M` of the assignments.

## References

* [vaver2011]
-/

@[expose] public section

open Finset

namespace ExperimentLib.Statistics.GeoExperiments

section Spend

variable {ι : Type*} [DecidableEq ι]

/-- The ad spend differential of geo `i`: the test-period spend `s₁ i` minus the
counterfactual `γ₀ + γ₁ s₀ i` predicted from the pretest spend, for treatment geos, and zero for
control geos. -/
def spendDifferential (T : Finset ι) (γ₀ γ₁ : ℝ) (s₁ s₀ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ T then s₁ i - (γ₀ + γ₁ * s₀ i) else 0

theorem spendDifferential_of_mem {T : Finset ι} {i : ι} (h : i ∈ T) (γ₀ γ₁ : ℝ)
    (s₁ s₀ : ι → ℝ) : spendDifferential T γ₀ γ₁ s₁ s₀ i = s₁ i - (γ₀ + γ₁ * s₀ i) := by
  simp [spendDifferential, h]

/-- Control geos have zero ad spend differential. -/
theorem spendDifferential_of_not_mem {T : Finset ι} {i : ι} (h : i ∉ T) (γ₀ γ₁ : ℝ)
    (s₁ s₀ : ι → ℝ) : spendDifferential T γ₀ γ₁ s₁ s₀ i = 0 := by
  simp [spendDifferential, h]

/-- An aggregate ad spend differential `Δ` allocated to the treatment geos in proportion to their
pretest response `y₀`; zero for control geos. -/
noncomputable def propAllocation (T : Finset ι) (Δ : ℝ) (y₀ : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ T then Δ * (y₀ i / ∑ j ∈ T, y₀ j) else 0

theorem propAllocation_of_not_mem {T : Finset ι} {i : ι} (h : i ∉ T) (Δ : ℝ) (y₀ : ι → ℝ) :
    propAllocation T Δ y₀ i = 0 := by
  simp [propAllocation, h]

/-- The proportional allocation adds up to the aggregate `Δ` over the treatment geos. -/
theorem sum_propAllocation (T : Finset ι) (Δ : ℝ) (y₀ : ι → ℝ) (h : ∑ j ∈ T, y₀ j ≠ 0) :
    ∑ i ∈ T, propAllocation T Δ y₀ i = Δ := by
  have hT : ∀ i ∈ T, propAllocation T Δ y₀ i = Δ * (y₀ i / ∑ j ∈ T, y₀ j) :=
    fun i hi ↦ by simp [propAllocation, hi]
  rw [Finset.sum_congr rfl hT, ← Finset.mul_sum, ← Finset.sum_div, div_self h, mul_one]

end Spend

section RankGroup

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {M : ℕ}

/-- The treatment set of the rank-and-group assignment. Geos are indexed by `(k, r)`: group `k`
(consecutive geos in the ranking by pretest response) and rank `r < M` within the group. The
choice `c` treats geo `(k, c k)` in each group `k`. -/
def rankGroupTreated (c : κ → Fin M) : Finset (κ × Fin M) :=
  univ.image fun k ↦ (k, c k)

theorem mem_rankGroupTreated (c : κ → Fin M) (k : κ) (r : Fin M) :
    (k, r) ∈ rankGroupTreated c ↔ c k = r := by
  simp [rankGroupTreated, eq_comm]

/-- One geo per group is treated: with `N = (number of groups) * M` geos, `N / M` are treated,
a test fraction of `1/M`. -/
theorem card_rankGroupTreated (c : κ → Fin M) :
    (rankGroupTreated c).card = Fintype.card κ ∧
      (rankGroupTreated c).card * M = Fintype.card (κ × Fin M) := by
  have h : (rankGroupTreated c).card = Fintype.card κ := by
    rw [rankGroupTreated, card_image_of_injective _ fun a b hab ↦ (Prod.ext_iff.mp hab).1,
      card_univ]
  refine ⟨h, ?_⟩
  rw [h, Fintype.card_prod, Fintype.card_fin]

/-- Under the uniform choice of one geo in each group, each geo is treated in exactly a fraction
`1/M` of the `M ^ (number of groups)` equally likely assignments. -/
theorem card_rankGroup_choices_mem (k : κ) (r : Fin M) :
    #{c : κ → Fin M | (k, r) ∈ rankGroupTreated c} * M = Fintype.card (κ → Fin M) := by
  have hfilter : ({c : κ → Fin M | (k, r) ∈ rankGroupTreated c} : Finset (κ → Fin M)) =
      {c ∈ Fintype.piFinset fun _ : κ ↦ (univ : Finset (Fin M)) | c k = r} := by
    rw [Fintype.piFinset_univ]
    simp [mem_rankGroupTreated]
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff (α := κ) |>.mpr ⟨k⟩
  rw [hfilter, Fintype.card_filter_piFinset_const_eq_of_mem _ _ (mem_univ r), card_univ,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ← pow_succ,
    Nat.sub_add_cancel hpos]

end RankGroup

end ExperimentLib.Statistics.GeoExperiments
