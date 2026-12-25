module

public import ExperimentLib.Core.Exposure.Exposure

/-!
# Core and component exposure

Section 2 of Ugander, Karrer, Backstrom, and Kleinberg (2013): the heterogeneous core, component
exposure, and how both compare with neighborhood exposure.

`coreExp` (`Core/Exposure/Exposure.lean`) says that a unit lies in *some* set of units with enough
neighbors inside the set. `exists_max_core` shows that these sets have a largest member and that
`coreExp` is membership in it, which is the paper's "maximal subgraph".

## Main definitions

* `componentExp`: a unit and every unit it can reach receive the condition.

## Main results

* `exists_max_core`: the heterogeneous core of the units with condition `x` exists.
* `coreExp_deg_iff_componentExp`: fractional `q`-core exposure at `q = 1` is component exposure.
* `threshExp_of_componentExp`: component exposure implies every neighborhood exposure.
* `fullExp_not_componentExp_path`: the converse fails on the path with three units.
* `coreExp_one_iff_threshExp_one`: absolute 1-core exposure is the same condition as absolute
  1-neighborhood exposure on every graph, so core exposure is not always strictly stronger.
* `coreExp_contained_strict_path`: what holds instead is containment, strict in some cases.
* `not_coreExp_max_of_deg_lt`, `coreExp_min_of_all`: with thresholds `max(dᵢ, k)` a unit of degree
  below `k` is never exposed; with `min(dᵢ, k)` everyone is exposed when everyone has the condition.

## References

* J. Ugander, B. Karrer, L. Backstrom, and J. Kleinberg, *Graph cluster randomization: network
  exposure to multiple universes*, KDD 2013, arXiv:1305.6979v1.
-/

@[expose] public section

open Finset

namespace ExperimentLib
namespace UganderKarrerBackstromKleinberg

variable {U : Type*} [DecidableEq U]

/-- **The heterogeneous core.** For [a finite graph](hyp:G), [per-unit thresholds](hyp:t), [a
condition](hyp:x), and [an assignment](hyp:z), [there is a largest set `W` of units that all
receive `x` and each have at least `t v` neighbors in `W`, and core exposure is membership in
it](goal). -/
theorem exists_max_core [Fintype U] (G : Graph U) (t : U → ℝ) (x : Bool) (z : U → Bool) :
    ∃ W : Finset U,
      (∀ v ∈ W, z v = x ∧ t v ≤ (((G.N v).filter (· ∈ W)).card : ℝ)) ∧
      (∀ W' : Finset U, (∀ v ∈ W', z v = x ∧ t v ≤ (((G.N v).filter (· ∈ W')).card : ℝ)) →
        W' ⊆ W) ∧
      ∀ i, coreExp G t x i z ↔ i ∈ W := by
  classical
  have hmem : ∀ i, coreExp G t x i z ↔ i ∈ Finset.univ.filter fun i => coreExp G t x i z :=
    fun i => by simp
  refine ⟨Finset.univ.filter fun i => coreExp G t x i z, fun v hv => ?_, fun W' hW' v hv => ?_,
    hmem⟩
  · obtain ⟨W, hvW, hW⟩ := (hmem v).mpr hv
    refine ⟨(hW v hvW).1, (hW v hvW).2.trans ?_⟩
    exact_mod_cast Finset.card_le_card fun j hj => by
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, (hmem j).mp ⟨W, hj.2, hW⟩⟩
  · exact (hmem v).mp ⟨W', hv, hW'⟩

/-- **Component exposure** (§2). For [a graph](hyp:G), [a condition](hyp:x), and [an
assignment](hyp:z), [unit `i`](hyp:i) is [component exposed](goal) when `i` and every unit
connected to it by a path receive `x`. -/
def componentExp (G : Graph U) (x : Bool) (i : U) (z : U → Bool) : Prop :=
  ∀ j, Relation.ReflTransGen (fun a b => b ∈ G.N a) i j → z j = x

/-- Component exposure of [a unit](hyp:i) in [a graph](hyp:G) [implies full neighborhood
exposure](goal). -/
theorem fullExp_of_componentExp (G : Graph U) (x : Bool) (i : U) (z : U → Bool)
    (h : componentExp G x i z) : fullExp G x i z := by
  intro j hj
  rcases G.mem_cnbhd.mp hj with rfl | hj
  · exact h _ Relation.ReflTransGen.refl
  · exact h _ (Relation.ReflTransGen.single hj)

/-- **Component exposure implies neighborhood exposure** (§2). [Component exposure](hyp:h) of a
unit implies [threshold neighborhood exposure](goal) for all [thresholds at most the
degree](hyp:ht): full, absolute-`k`, and fractional-`q` with `q ≤ 1`. -/
theorem threshExp_of_componentExp (G : Graph U) {t : U → ℝ} (ht : ∀ i, t i ≤ G.deg i) (x : Bool)
    (i : U) (z : U → Bool) (h : componentExp G x i z) : threshExp G t x i z :=
  threshExp_of_fullExp G ht x i z (fullExp_of_componentExp G x i z h)

/-- **Fractional `q`-core exposure at `q = 1` is component exposure** (§2). On [a finite
graph](hyp:G), core exposure at the thresholds `1 · dᵥ` [holds exactly when the unit is component
exposed](goal). -/
theorem coreExp_deg_iff_componentExp [Fintype U] (G : Graph U) (x : Bool) (i : U)
    (z : U → Bool) :
    coreExp G (fun v => 1 * (G.deg v : ℝ)) x i z ↔ componentExp G x i z := by
  classical
  constructor
  · rintro ⟨W, hiW, hW⟩ j hj
    have hclosed : ∀ v ∈ W, ∀ u ∈ G.N v, u ∈ W := by
      intro v hv u hu
      have h := (hW v hv).2
      simp only [one_mul, Nat.cast_le] at h
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (· ∈ W) (G.N v)) h
      rw [← heq] at hu
      exact (Finset.mem_filter.mp hu).2
    have hjW : j ∈ W := by
      induction hj with
      | refl => exact hiW
      | tail _ hbc ih => exact hclosed _ ih _ hbc
    exact (hW j hjW).1
  · intro h
    refine ⟨Finset.univ.filter fun j => Relation.ReflTransGen (fun a b => b ∈ G.N a) i j,
      by simp [Relation.ReflTransGen.refl], fun v hv => ?_⟩
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨h v hv', ?_⟩
    simp only [one_mul, Nat.cast_le]
    rw [Finset.filter_true_of_mem fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.tail hu⟩]
    exact le_rfl

/-- The [path `0 – 1 – 2`](goal) on three units. -/
def pathGraph : Graph (Fin 3) where
  N i := if i = 1 then {0, 2} else {1}
  symm := by decide
  irrefl := by decide

/-- **"But not vice versa"** (§2). On the path `0 – 1 – 2` with units 0 and 1 treated and unit 2 in
control, [unit 0 is fully neighborhood exposed to treatment but neither component exposed nor
fractional 1-core exposed](goal). -/
theorem fullExp_not_componentExp_path :
    fullExp pathGraph true 0 ![true, true, false] ∧
      ¬ componentExp pathGraph true 0 ![true, true, false] ∧
      ¬ coreExp pathGraph (fun v => 1 * (pathGraph.deg v : ℝ)) true 0 ![true, true, false] := by
  have hc : ¬ componentExp pathGraph true 0 ![true, true, false] := by
    intro h
    have h2 := h 2 ((Relation.ReflTransGen.single
      (show (1 : Fin 3) ∈ pathGraph.N 0 by decide)).tail (show (2 : Fin 3) ∈ pathGraph.N 1 by
        decide))
    exact absurd h2 (by decide)
  exact ⟨by decide, hc, fun h => hc ((coreExp_deg_iff_componentExp _ _ _ _).mp h)⟩

/-- **Core exposure is not always strictly stronger.** On [every graph](hyp:G), [absolute 1-core
exposure and absolute 1-neighborhood exposure are the same condition](goal): a unit and one
neighbor with the same condition already form a subgraph of minimum degree one. -/
theorem coreExp_one_iff_threshExp_one (G : Graph U) (x : Bool) (i : U) (z : U → Bool) :
    coreExp G (fun _ => 1) x i z ↔ threshExp G (fun _ => 1) x i z := by
  refine ⟨threshExp_of_coreExp G _ x i z, ?_⟩
  rintro ⟨hi, hc⟩
  have hpos : 0 < nbrCount G x z i := by exact_mod_cast lt_of_lt_of_le one_pos hc
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hj
  refine ⟨{i, j}, by simp, fun v hv => ?_⟩
  have key : ∀ u w : U, w ∈ G.N u → w ∈ ({i, j} : Finset U) →
      (1 : ℝ) ≤ (((G.N u).filter (· ∈ ({i, j} : Finset U))).card : ℝ) := fun u w hw hW => by
    exact_mod_cast Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hW⟩⟩
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨hi, key _ j hj.1 (by simp)⟩
  · rw [Finset.mem_singleton] at hv
    subst hv
    exact ⟨hj.2, key _ i ((G.symm _ _).mp hj.1) (by simp)⟩

/-- **What "strictly stronger" can mean.** For [every graph](hyp:G), [thresholds](hyp:t), and
[condition](hyp:x), [core exposure implies the associated neighborhood exposure; and on the path
`0 – 1 – 2` at `q = 1` some unit and assignment have fractional neighborhood exposure without core
exposure](goal). -/
theorem coreExp_contained_strict_path (G : Graph U) (t : U → ℝ) (x : Bool) :
    (∀ i z, coreExp G t x i z → threshExp G t x i z) ∧
      ∃ i z, fracExp pathGraph 1 true i z ∧
        ¬ coreExp pathGraph (fun v => 1 * (pathGraph.deg v : ℝ)) true i z :=
  ⟨fun i z => threshExp_of_coreExp G t x i z, 0, ![true, true, false],
    (fracExp_one _ _ _ _).mpr fullExp_not_componentExp_path.1, fullExp_not_componentExp_path.2.2⟩

/-- **`max(degree, k)`-core exposure is infeasible for low-degree units.** In [any graph](hyp:G), [a
unit of degree below `k`](hyp:hk) is [core exposed at the thresholds `max(dᵥ, k)` under no
assignment](goal). -/
theorem not_coreExp_max_of_deg_lt (G : Graph U) (k : ℕ) (x : Bool) (i : U) (hk : G.deg i < k)
    (z : U → Bool) : ¬ coreExp G (fun v => ((max (G.deg v) k : ℕ) : ℝ)) x i z := by
  rintro ⟨W, hiW, hW⟩
  have h := (hW i hiW).2
  simp only [Nat.cast_le] at h
  have h1 : ((G.N i).filter (· ∈ W)).card ≤ G.deg i := Finset.card_filter_le _ _
  have h2 := le_max_right (G.deg i) k
  omega

/-- **`min(degree, k)` repairs it.** On [a finite graph](hyp:G), for [every `k`](hyp:k), [every unit
is core exposed at the thresholds `min(dᵥ, k)` when every unit receives the condition](goal). -/
theorem coreExp_min_of_all [Fintype U] (G : Graph U) (k : ℕ) (x : Bool) (i : U) :
    coreExp G (fun v => ((min (G.deg v) k : ℕ) : ℝ)) x i (fun _ => x) := by
  refine ⟨Finset.univ, Finset.mem_univ i, fun v _ => ⟨rfl, ?_⟩⟩
  simp only [Nat.cast_le, Finset.mem_univ, Finset.filter_true]
  exact min_le_left _ _

end UganderKarrerBackstromKleinberg
end ExperimentLib
