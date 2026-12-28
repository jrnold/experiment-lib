module

public import ExperimentLib.Core.Exposure.ClusterIndicators
public import ExperimentLib.Results.LinearExposure
public import Causalean.Experimentation.DesignBased.EdgeVarianceBound
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Worst-case cluster Horvitz–Thompson bias under decaying interference

Leung's interference condition (Assumption 3 of [leung2025]) lets every unit affect every other
one, with an effect that decays
in distance: changing treatments only outside a unit's `r`-ball moves its outcome by at most
`ψ(r)`. This file computes the largest bias of the Horvitz–Thompson estimator over that whole
class, exactly, for any number of clusters and any treatment probability.

## Main definitions

* `DecayClass δ g μ`: outcomes that move by at most `g s` when treatments change only at distance
  at least `s` from the unit.
* `BallDecayClass δ ψ μ`: the same condition in Leung's form, with balls `{j | δ i j ≤ r}`.
* `oppositeReach`: `g` at the distance of the nearest unit in the other arm.
* `clusterDist`: the distance from a unit to a cluster.
* `otherClusters`: the number of other clusters among a unit's neighbors.

## Main results

* `decayClass_iff_ballDecayClass`: the two forms agree when `ψ` is continuous and
  non-increasing and distinct units are at positive distance.
* `isGreatest_abs_bias_decay`: the worst case is the mean of `oppositeReach`, and is attained.
* `isGreatest_abs_bias_decay_sorted`: the closed form
  `(1/n) ∑ᵢ ∑ⱼ g(s_{ij}) ((1 − p) pʲ + p (1 − p)ʲ)`, with the other clusters sorted by distance
  from `i` and `j` counted from zero.
* `isGreatest_abs_bias_oneHop`: when only graph neighbors matter, the worst case is
  `(φ/n) ∑ᵢ (2 − p^{mᵢ} − (1 − p)^{mᵢ})`, with `mᵢ` the number of other clusters among `i`'s
  neighbors.
* `phi_mul_bn_le_oneHop`: that is at least `φ · b_n`, the worst case when spillovers are
  proportional to the share of neighbors treated.

## References

* [leung2025]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### The class -/

/-- [Outcomes](hyp:μ) whose [dependence on other units decays](goal) with [distance](hyp:δ): if
two assignments give the unit the same treatment and differ only at units at distance at least
`s`, the outcome moves by at most [`g s`](hyp:g). The unit's own effect is unrestricted. -/
def DecayClass (δ : U → U → ℝ) (g : ℝ → ℝ) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i d d' s, d i = d' i → (∀ j, δ i j < s → d j = d' j) → |μ i d - μ i d'| ≤ g s

/-- [Leung's form of the condition](goal): if two assignments agree on the ball
`{j | δ i j ≤ r}`, `r ≥ 0`, the outcome moves by at most `ψ r`. -/
def BallDecayClass (δ : U → U → ℝ) (ψ : ℝ → ℝ) (μ : U → (U → Bool) → ℝ) : Prop :=
  ∀ i d d' r, 0 ≤ r → (∀ j, δ i j ≤ r → d j = d' j) → |μ i d - μ i d'| ≤ ψ r

omit [DecidableEq U] in
/-- For [a distance that vanishes only at the unit itself](hyp:h0,hpos) and [a continuous,
non-increasing `ψ`](hyp:hc,hψ), the two forms define the same class. -/
theorem decayClass_iff_ballDecayClass (δ : U → U → ℝ) (ψ : ℝ → ℝ) (μ : U → (U → Bool) → ℝ)
    (h0 : ∀ i, δ i i = 0) (hpos : ∀ i j, j ≠ i → 0 < δ i j) (hc : Continuous ψ)
    (hψ : Antitone ψ) : DecayClass δ ψ μ ↔ BallDecayClass δ ψ μ := by
  classical
  constructor
  · intro h i d d' r hr hag
    have hi : d i = d' i := hag i ((h0 i).trans_le hr)
    by_cases hne : (univ.filter fun j => d j ≠ d' j).Nonempty
    · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (δ i) hne
      have hk' : d k ≠ d' k := (Finset.mem_filter.mp hk).2
      refine (h i d d' (δ i k) hi fun j hj => ?_).trans (hψ ?_)
      · by_contra hd
        exact absurd (hmin j (Finset.mem_filter.mpr ⟨mem_univ _, hd⟩)) (not_le.mpr hj)
      · by_contra hlt
        exact hk' (hag k (not_le.mp hlt).le)
    · refine h i d d' r hi fun j _ => ?_
      by_contra hd
      exact hne ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, hd⟩⟩
  · intro h i d d' s hi hag
    rcases le_or_gt s 0 with hs | hs
    · refine (h i d d' 0 le_rfl fun j hj => ?_).trans (hψ hs)
      by_cases hji : j = i
      · rw [hji, hi]
      · exact absurd (hpos i j hji) (not_lt.mpr hj)
    · have hev : ∀ᶠ r in nhdsWithin s (Set.Iio s), |μ i d - μ i d'| ≤ ψ r := by
        filter_upwards [Ioo_mem_nhdsLT hs] with r hr
        exact h i d d' r hr.1.le fun j hj => hag j (hj.trans_lt hr.2)
      exact ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio s) (x := s)) hev

/-! ### The nearest unit in the other arm -/

/-- The [largest `g (δ i j)` over units `j` not in arm `b`](goal), zero when there are none. For
non-increasing `g` it is `g` at the distance of the nearest unit in the other arm. -/
noncomputable def oppositeReach (δ : U → U → ℝ) (g : ℝ → ℝ) (i : U) (b : Bool) (d : U → Bool) :
    ℝ := ⨆ j, if d j = b then 0 else g (δ i j)

section Reach

variable (δ : U → U → ℝ) (g : ℝ → ℝ)

omit [DecidableEq U] in
lemma le_oppositeReach (i : U) (b : Bool) (d : U → Bool) (j : U) :
    (if d j = b then 0 else g (δ i j)) ≤ oppositeReach δ g i b d :=
  le_ciSup (f := fun j => if d j = b then 0 else g (δ i j)) (Set.finite_range _).bddAbove j

omit [Fintype U] [DecidableEq U] in
lemma oppositeReach_le (i : U) (b : Bool) (d : U → Bool) (x : ℝ)
    (h : ∀ j, (if d j = b then 0 else g (δ i j)) ≤ x) : oppositeReach δ g i b d ≤ x :=
  have : Nonempty U := ⟨i⟩
  ciSup_le h

omit [DecidableEq U] in
lemma oppositeReach_nonneg (hg0 : ∀ s, 0 ≤ g s) (i : U) (b : Bool) (d : U → Bool) :
    0 ≤ oppositeReach δ g i b d :=
  le_trans (by split_ifs; exacts [le_rfl, hg0 _]) (le_oppositeReach δ g i b d i)

omit [Fintype U] [DecidableEq U] in
@[simp] lemma oppositeReach_const (i : U) (b : Bool) :
    oppositeReach δ g i b (fun _ => b) = 0 := by
  have : Nonempty U := ⟨i⟩
  simp [oppositeReach]

omit [DecidableEq U] in
/-- Changing treatments at distance at least `s` moves the reach by at most `g s`. -/
lemma oppositeReach_le_add (hg0 : ∀ s, 0 ≤ g s) (hg : Antitone g) (i : U) (b : Bool)
    (d d' : U → Bool) (s : ℝ) (hag : ∀ j, δ i j < s → d j = d' j) :
    oppositeReach δ g i b d ≤ oppositeReach δ g i b d' + g s := by
  refine oppositeReach_le δ g i b d _ fun j => ?_
  rcases lt_or_ge (δ i j) s with hj | hj
  · rw [hag j hj]
    exact (le_oppositeReach δ g i b d' j).trans (le_add_of_nonneg_right (hg0 s))
  · refine le_trans ?_ (le_add_of_nonneg_left (oppositeReach_nonneg δ g hg0 i b d'))
    split_ifs
    exacts [hg0 s, hg hj]

omit [DecidableEq U] in
/-- **Pointwise bound.** An outcome in the class differs from its value when everyone is in the
unit's arm by at most the reach. -/
lemma abs_sub_const_le (μ : U → (U → Bool) → ℝ) (hμ : DecayClass δ g μ) (i : U) (b : Bool)
    (d : U → Bool) (hi : d i = b) :
    |μ i d - μ i (fun _ => b)| ≤ oppositeReach δ g i b d := by
  classical
  by_cases hne : (univ.filter fun j => d j ≠ b).Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (δ i) hne
    have hk' : d k ≠ b := (Finset.mem_filter.mp hk).2
    refine (hμ i d (fun _ => b) (δ i k) hi fun j hj => ?_).trans ?_
    · by_contra hd
      exact absurd (hmin j (Finset.mem_filter.mpr ⟨mem_univ _, hd⟩)) (not_le.mpr hj)
    · have := le_oppositeReach δ g i b d k
      rwa [ite_eq_right hk'] at this
  · have hd : d = fun _ => b := by
      funext j
      by_contra hd
      exact hne ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    rw [hd]; simp

/-- The [least favorable outcome](goal): minus the reach when treated, plus the reach when in
control. Both arms then pull the estimate down. -/
noncomputable def nearestOutcome : U → (U → Bool) → ℝ := fun i d =>
  if d i then -oppositeReach δ g i true d else oppositeReach δ g i false d

omit [DecidableEq U] in
lemma nearestOutcome_decayClass (hg0 : ∀ s, 0 ≤ g s) (hg : Antitone g) :
    DecayClass δ g (nearestOutcome δ g) := by
  intro i d d' s hi hag
  have key : ∀ b, |oppositeReach δ g i b d - oppositeReach δ g i b d'| ≤ g s := fun b => by
    have h1 := oppositeReach_le_add δ g hg0 hg i b d d' s hag
    have h2 := oppositeReach_le_add δ g hg0 hg i b d' d s fun j hj => (hag j hj).symm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold nearestOutcome
  rw [← hi]
  split_ifs
  · rw [neg_sub_neg, abs_sub_comm]; exact key true
  · exact key false

omit [DecidableEq U] in
lemma gate_nearestOutcome : gate (nearestOutcome δ g) = 0 := by
  simp [gate, nearestOutcome]

end Reach

/-! ### The worst case -/

section Worst

variable (δ : U → U → ℝ) (g : ℝ → ℝ) (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- A unit's [weighted reach](goal) at an assignment: `T/p` times the treated reach plus
`(1 − T)/(1 − p)` times the control reach. -/
noncomputable def weightedReach (i : U) (z : C → Bool) : ℝ :=
  unitTreatInd clus i z / p * oppositeReach δ g i true (lift clus z)
    + (1 - unitTreatInd clus i z) / (1 - p) * oppositeReach δ g i false (lift clus z)

omit [DecidableEq U] in
include hp0 hp1 in
lemma abs_E_unit_sub_le_reach (μ : U → (U → Bool) → ℝ) (hμ : DecayClass δ g μ) (i : U) :
    |(design (C := C) p hp0.le hp1.le).E
        (fun z => (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
          μ i (lift clus z))
      - (μ i (fun _ => true) - μ i (fun _ => false))|
      ≤ (design (C := C) p hp0.le hp1.le).E (weightedReach δ g clus p i) := by
  set D := design (C := C) p hp0.le hp1.le with hD
  have hq : 0 < 1 - p := by linarith
  have hT : D.E (unitTreatInd clus i) = p := E_unitTreatInd_design clus p hp0 hp1 i
  have hcenter : D.E (fun z => unitTreatInd clus i z / p * μ i (fun _ => true)
      - (1 - unitTreatInd clus i z) / (1 - p) * μ i (fun _ => false))
      = μ i (fun _ => true) - μ i (fun _ => false) := by
    have e : (fun z => unitTreatInd clus i z / p * μ i (fun _ => true)
        - (1 - unitTreatInd clus i z) / (1 - p) * μ i (fun _ => false))
        = fun z => (μ i (fun _ => true) / p + μ i (fun _ => false) / (1 - p))
            * unitTreatInd clus i z - μ i (fun _ => false) / (1 - p) := by
      funext z; ring
    rw [e, FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const, hT]
    field_simp
    ring
  rw [← hcenter, ← FiniteDesign.E_sub]
  have hb : ∀ z, |(unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
          μ i (lift clus z) - (unitTreatInd clus i z / p * μ i (fun _ => true)
          - (1 - unitTreatInd clus i z) / (1 - p) * μ i (fun _ => false))|
      ≤ weightedReach δ g clus p i z := by
    intro z
    unfold weightedReach
    cases hz : z (clus i)
    · have h := abs_sub_const_le δ g μ hμ i false (lift clus z) hz
      have hu : unitTreatInd clus i z = 0 := by simp [unitTreatInd, treatInd, hz]
      rw [hu]
      have : (0 / p - (1 - 0) / (1 - p)) * μ i (lift clus z)
          - (0 / p * μ i (fun _ => true) - (1 - 0) / (1 - p) * μ i (fun _ => false))
          = -((1 / (1 - p)) * (μ i (lift clus z) - μ i (fun _ => false))) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 1 / (1 - p) * oppositeReach δ g i false (lift clus z) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    · have h := abs_sub_const_le δ g μ hμ i true (lift clus z) hz
      have hu : unitTreatInd clus i z = 1 := by simp [unitTreatInd, treatInd, hz]
      rw [hu]
      have : (1 / p - (1 - 1) / (1 - p)) * μ i (lift clus z)
          - (1 / p * μ i (fun _ => true) - (1 - 1) / (1 - p) * μ i (fun _ => false))
          = (1 / p) * (μ i (lift clus z) - μ i (fun _ => true)) := by ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ 1 / p * oppositeReach δ g i true (lift clus z) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
  refine abs_le.mpr ⟨?_, FiniteDesign.E_mono _ fun z => (abs_le.mp (hb z)).2⟩
  have h := FiniteDesign.E_mono D fun z => (abs_le.mp (hb z)).1
  have hneg : D.E (fun z => -weightedReach δ g clus p i z)
      = -D.E (weightedReach δ g clus p i) := by
    have := FiniteDesign.E_const_mul D (-1) (weightedReach δ g clus p i)
    simpa using this
  rw [hneg] at h
  exact h

omit [DecidableEq U] in
include hp0 hp1 in
/-- **Exact worst case.** For [a nonnegative, non-increasing `g`](hyp:hg0,hg), the largest
absolute Horvitz–Thompson bias over the class is the average over units of the expected weighted
reach, and an outcome in the class attains it. -/
theorem isGreatest_abs_bias_decay (hg0 : ∀ s, 0 ≤ g s) (hg : Antitone g) :
    IsGreatest {x | ∃ μ : U → (U → Bool) → ℝ, DecayClass δ g μ ∧
        x = |(design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) - gate μ|}
      ((1 / (Fintype.card U : ℝ)) *
        ∑ i, (design (C := C) p hp0.le hp1.le).E (weightedReach δ g clus p i)) := by
  have hq : 0 < 1 - p := by linarith
  have hEt : ∀ μ : U → (U → Bool) → ℝ, (design (C := C) p hp0.le hp1.le).E (tauHat p clus μ)
      = (1 / (Fintype.card U : ℝ)) * ∑ i, (design (C := C) p hp0.le hp1.le).E
          (fun z => (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
            μ i (lift clus z)) := fun μ => by
    unfold tauHat
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  constructor
  · refine ⟨nearestOutcome δ g, nearestOutcome_decayClass δ g hg0 hg, ?_⟩
    rw [gate_nearestOutcome, sub_zero, hEt]
    have hterm : ∀ i, (design (C := C) p hp0.le hp1.le).E
        (fun z => (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
          nearestOutcome δ g i (lift clus z))
        = -(design (C := C) p hp0.le hp1.le).E (weightedReach δ g clus p i) := fun i => by
      rw [← neg_one_mul, ← FiniteDesign.E_const_mul]
      refine FiniteDesign.E_congr _ fun z => ?_
      unfold weightedReach nearestOutcome
      cases hz : z (clus i) <;> simp [unitTreatInd, treatInd, lift, hz]
    have hnn : ∀ i, 0 ≤ (design (C := C) p hp0.le hp1.le).E (weightedReach δ g clus p i) :=
      fun i => FiniteDesign.E_nonneg _ fun z => by
        unfold weightedReach
        have h1 := oppositeReach_nonneg δ g hg0 i true (lift clus z)
        have h0 := oppositeReach_nonneg δ g hg0 i false (lift clus z)
        rcases unitTreatInd_cases clus i z with h | h <;> rw [h]
        · simp only [zero_div, zero_mul, zero_add, sub_zero]; positivity
        · simp only [sub_self, zero_div, zero_mul, add_zero]; positivity
    simp only [hterm, Finset.sum_neg_distrib]
    rw [mul_neg, abs_neg, abs_of_nonneg]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hnn i)
  · rintro x ⟨μ, hμ, rfl⟩
    rw [hEt]
    unfold gate
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_E_unit_sub_le_reach δ g clus p hp0 hp1 μ hμ i))
      (by positivity)

end Worst

/-! ### The closed form -/

/-- The [distance from a unit to a cluster](goal): the smallest distance to a member. -/
noncomputable def clusterDist (δ : U → U → ℝ) (clus : U → C) (i : U) (c : C) : ℝ :=
  ⨅ j : {j // clus j = c}, δ i j

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma clusterDist_le (δ : U → U → ℝ) (clus : U → C) (i j : U) :
    clusterDist δ clus i (clus j) ≤ δ i j :=
  ciInf_le (f := fun k : {k // clus k = clus j} => δ i k) (Set.finite_range _).bddBelow ⟨j, rfl⟩

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma exists_clusterDist_eq (δ : U → U → ℝ) (clus : U → C) (hs : Function.Surjective clus)
    (i : U) (c : C) : ∃ j, clus j = c ∧ δ i j = clusterDist δ clus i c := by
  obtain ⟨j0, hj0⟩ := hs c
  have : Nonempty {j // clus j = c} := ⟨⟨j0, hj0⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k : {k // clus k = c} => δ i k)
  exact ⟨j, j.2, hj⟩

omit [Fintype U] [DecidableEq U] in
/-- The other clusters can always be [listed in order of distance](goal), so the hypotheses of
`isGreatest_abs_bias_decay_sorted` can be met for every clustering. -/
theorem exists_sorted_clusters (δ : U → U → ℝ) (clus : U → C) (i : U) :
    ∃ e : Fin (Fintype.card {c // c ≠ clus i}) ≃ {c // c ≠ clus i},
      Monotone fun k => clusterDist δ clus i (e k) := by
  let e0 := (Fintype.equivFin {c // c ≠ clus i}).symm
  let f : Fin (Fintype.card {c // c ≠ clus i}) → ℝ := fun k => clusterDist δ clus i (e0 k)
  exact ⟨(Tuple.sort f).trans e0, Tuple.monotone_sort f⟩

section Sorted

variable (δ : U → U → ℝ) (g : ℝ → ℝ) (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

omit [DecidableEq U] [Fintype C] in
/-- With the other clusters sorted by distance, the reach is `g` at the first one in the other
arm. -/
lemma oppositeReach_sorted (hs : Function.Surjective clus) (hg0 : ∀ s, 0 ≤ g s)
    (hg : Antitone g) (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i})
    (he : Monotone fun k => clusterDist δ clus i (e k)) (b : Bool) (z : C → Bool)
    (hz : z (clus i) = b) :
    oppositeReach δ g i b (lift clus z)
      = ∑ k, g (clusterDist δ clus i (e k)) *
          ((∏ l ∈ univ.filter (· < k), if z (e l) = b then (1 : ℝ) else 0)
            * (if z (e k) = b then 0 else 1)) := by
  by_cases hne : (univ.filter fun k => z (e k) ≠ b).Nonempty
  · obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ id hne
    have hk' : z (e k) ≠ b := (Finset.mem_filter.mp hk).2
    have hlt : ∀ l, l < k → z (e l) = b := fun l hl => by
      by_contra h
      exact absurd (hmin l (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)) (not_le.mpr hl)
    rw [Finset.sum_eq_single k]
    · rw [Finset.prod_eq_one fun l hl => ite_eq_left (hlt l (Finset.mem_filter.mp hl).2),
      ite_eq_right hk',
        one_mul, mul_one]
      refine le_antisymm (oppositeReach_le δ g i b _ _ fun j => ?_) ?_
      · split_ifs with hj
        · exact hg0 _
        · have hjc : clus j ≠ clus i := fun h => hj (by simp only [lift, h, hz])
          obtain ⟨l, hl⟩ := e.surjective ⟨clus j, hjc⟩
          have hl' : (e l : C) = clus j := by rw [hl]
          have hkl : k ≤ l := by
            by_contra h
            exact hj (by simpa only [lift, hl'] using hlt l (not_le.mp h))
          refine hg ((he hkl).trans ?_)
          simp only [hl']
          exact clusterDist_le δ clus i j
      · obtain ⟨j, hj, hd⟩ := exists_clusterDist_eq δ clus hs i (e k)
        have h := le_oppositeReach δ g i b (lift clus z) j
        rwa [ite_eq_right (by simpa only [lift, hj] using hk'), hd] at h
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [ite_eq_left (hlt l h), mul_zero, mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨mem_univ k, h⟩) (ite_eq_right hk'),
        zero_mul,
          mul_zero]
    · exact fun h => absurd (mem_univ k) h
  · have hall : ∀ k, z (e k) = b := fun k => by
      by_contra h
      exact hne ⟨k, Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩
    have hd : lift clus z = fun _ => b := by
      funext j
      by_cases hjc : clus j = clus i
      · simp only [lift, hjc, hz]
      · obtain ⟨l, hl⟩ := e.surjective ⟨clus j, hjc⟩
        have := hall l
        rw [hl] at this
        exact this
    rw [hd, oppositeReach_const]
    exact (Finset.sum_eq_zero fun k _ => by rw [ite_eq_left (hall k), mul_zero, mul_zero]).symm

/-- The clusters that must share the unit's arm for the `k`-th nearest to be the first in the
other arm: the unit's own cluster and the `k` nearer ones. -/
def nearerClusters (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i}) (k : Fin m) : Finset C :=
  insert (clus i) ((univ.filter (· < k)).image fun l => (e l : C))

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma image_injOn (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i}) :
    Function.Injective fun l => (e l : C) := Subtype.val_injective.comp e.injective

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma own_notMem (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i}) (S : Finset (Fin m)) :
    clus i ∉ S.image fun l => (e l : C) := fun h => by
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
  exact (e l).2 hl

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma card_nearerClusters (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i}) (k : Fin m) :
    (nearerClusters clus i e k).card = k + 1 := by
  unfold nearerClusters
  rw [Finset.card_insert_of_notMem (own_notMem clus i e _),
    Finset.card_image_of_injective _ (image_injOn clus i e),
    show univ.filter (· < k) = Finset.Iio k by ext; simp, Fin.card_Iio]

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma notMem_nearerClusters (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i}) (k : Fin m) :
    (e k : C) ∉ nearerClusters clus i e k := fun h => by
  rcases Finset.mem_insert.mp h with h | h
  · exact (e k).2 h
  · obtain ⟨l, hl, hlk⟩ := Finset.mem_image.mp h
    exact absurd (image_injOn clus i e hlk) (Finset.mem_filter.mp hl).2.ne

omit [DecidableEq U] in
include hp0 hp1 in
/-- A unit's expected weighted reach, in closed form. -/
theorem E_weightedReach_sorted (hs : Function.Surjective clus) (hg0 : ∀ s, 0 ≤ g s)
    (hg : Antitone g) (i : U) {m : ℕ} (e : Fin m ≃ {c // c ≠ clus i})
    (he : Monotone fun k => clusterDist δ clus i (e k)) :
    (design (C := C) p hp0.le hp1.le).E (weightedReach δ g clus p i)
      = ∑ k : Fin m, g (clusterDist δ clus i (e k)) *
          ((1 - p) * p ^ (k : ℕ) + p * (1 - p) ^ (k : ℕ)) := by
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hpt : ∀ z : C → Bool, weightedReach δ g clus p i z
      = ∑ k : Fin m, g (clusterDist δ clus i (e k)) *
          ((1 / p) * (T1 (nearerClusters clus i e k) z
              - T1 (nearerClusters clus i e k) z * (if z (e k) then (1 : ℝ) else 0))
            + (1 / (1 - p)) *
              (T0 (nearerClusters clus i e k) z * (if z (e k) then (1 : ℝ) else 0))) := by
    intro z
    have h1 : ∀ k : Fin m, T1 (nearerClusters clus i e k) z
        = (if z (clus i) then (1 : ℝ) else 0)
          * ∏ l ∈ univ.filter (· < k), if z (e l) then (1 : ℝ) else 0 := fun k => by
      unfold T1 nearerClusters
      rw [Finset.prod_insert (own_notMem clus i e _),
        Finset.prod_image fun a _ b _ h => image_injOn clus i e h]
    have h0 : ∀ k : Fin m, T0 (nearerClusters clus i e k) z
        = (if z (clus i) then (0 : ℝ) else 1)
          * ∏ l ∈ univ.filter (· < k), if z (e l) then (0 : ℝ) else 1 := fun k => by
      unfold T0 nearerClusters
      rw [Finset.prod_insert (own_notMem clus i e _),
        Finset.prod_image fun a _ b _ h => image_injOn clus i e h]
    simp only [h1, h0]
    unfold weightedReach
    cases hz : z (clus i)
    · rw [oppositeReach_sorted δ g clus hs hg0 hg i e he false z hz]
      have hu : unitTreatInd clus i z = 0 := by simp [unitTreatInd, treatInd, hz]
      rw [hu, zero_div, zero_mul, zero_add, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod : (∏ l ∈ univ.filter (· < k), if z (e l) = false then (1 : ℝ) else 0)
          = ∏ l ∈ univ.filter (· < k), if z (e l) then (0 : ℝ) else 1 :=
        Finset.prod_congr rfl fun l _ => by cases z (e l) <;> simp
      rw [hprod]
      cases z (e k) <;> simp
      ring
    · rw [oppositeReach_sorted δ g clus hs hg0 hg i e he true z hz]
      have hu : unitTreatInd clus i z = 1 := by simp [unitTreatInd, treatInd, hz]
      rw [hu, sub_self, zero_div, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      cases z (e k) <;> simp
      ring
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_sub, E_T1, E_T1_mul_ind, E_T0_mul_ind,
    ite_eq_right (notMem_nearerClusters clus i e k),
      ite_eq_right (notMem_nearerClusters clus i e k),
    card_nearerClusters]
  congr 1
  rw [pow_succ, pow_succ]
  field_simp

omit [DecidableEq U] in
include hp0 hp1 in
/-- **Closed form.** Suppose [every cluster is nonempty](hyp:hs) and [`g` is nonnegative and
non-increasing](hyp:hg0,hg). List [the other clusters in order of distance from each
unit](hyp:e,he), counting from zero. The largest absolute bias over the class is
`(1/n) ∑ᵢ ∑ₖ g(s_{ik}) ((1 − p) pᵏ + p (1 − p)ᵏ)`: the `k`-th weight is the conditional
chance, given the unit's arm, that the `k`-th cluster is the nearest one in the other arm, summed
over the two arms. -/
theorem isGreatest_abs_bias_decay_sorted (hs : Function.Surjective clus) (hg0 : ∀ s, 0 ≤ g s)
    (hg : Antitone g) (m : U → ℕ) (e : ∀ i, Fin (m i) ≃ {c // c ≠ clus i})
    (he : ∀ i, Monotone fun k => clusterDist δ clus i (e i k)) :
    IsGreatest {x | ∃ μ : U → (U → Bool) → ℝ, DecayClass δ g μ ∧
        x = |(design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) - gate μ|}
      ((1 / (Fintype.card U : ℝ)) * ∑ i, ∑ k : Fin (m i), g (clusterDist δ clus i (e i k)) *
        ((1 - p) * p ^ (k : ℕ) + p * (1 - p) ^ (k : ℕ))) := by
  have h := isGreatest_abs_bias_decay δ g clus p hp0 hp1 hg0 hg
  simp only [fun i => E_weightedReach_sorted δ g clus p hp0 hp1 hs hg0 hg i (e i) (he i)] at h
  exact h

end Sorted

/-! ### Interference between graph neighbors only -/

section OneHop

variable (G : Graph U) (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)

/-- [Outcomes that depend only on the unit's own and its neighbors' treatments, and that move by
at most `φ` when neighbors' treatments change](goal). -/
def OneHopClass (φ : ℝ) (μ : U → (U → Bool) → ℝ) : Prop :=
  (∀ i d d', (∀ j, (j = i ∨ j ∈ G.N i) → d j = d' j) → μ i d = μ i d') ∧
    ∀ i d d', d i = d' i → |μ i d - μ i d'| ≤ φ

/-- The [distance](goal) that puts neighbors at one and everyone else at two. -/
noncomputable def hopDist (i j : U) : ℝ := if j ∈ G.N i then 1 else 2

/-- The [step](goal) equal to `φ` up to distance one and zero beyond. -/
noncomputable def hopStep (φ s : ℝ) : ℝ := if s ≤ 1 then φ else 0

omit [Fintype U] in
/-- Neighbor-only interference is the decay class with a step function. -/
theorem oneHopClass_iff (φ : ℝ) (μ : U → (U → Bool) → ℝ) :
    OneHopClass G φ μ ↔ DecayClass (hopDist G) (hopStep φ) μ := by
  constructor
  · rintro ⟨hloc, hb⟩ i d d' s hi hag
    unfold hopStep
    split_ifs with hs
    · exact hb i d d' hi
    · rw [hloc i d d' fun j hj => ?_]
      · simp
      · rcases hj with rfl | hj
        · exact hi
        · exact hag j (by rw [hopDist, ite_eq_left hj]; exact not_le.mp hs)
  · intro h
    refine ⟨fun i d d' hag => ?_, fun i d d' hi => ?_⟩
    · have := h i d d' 2 (hag i (Or.inl rfl)) fun j hj => hag j (Or.inr ?_)
      · rw [hopStep, ite_eq_right (by norm_num)] at this
        exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
      · by_contra hN
        rw [hopDist, ite_eq_right hN] at hj
        exact lt_irrefl _ hj
    · have := h i d d' 1 hi fun j hj => absurd hj (not_lt.mpr ?_)
      · rwa [hopStep, ite_eq_left le_rfl] at this
      · unfold hopDist; split_ifs <;> norm_num

/-- The [other clusters among a unit's neighbors](goal). -/
def otherClusters (i : U) : Finset C := ((G.N i).filter fun j => clus j ≠ clus i).image clus

omit [Fintype C] in
/-- The one-hop reach is `φ` as soon as one neighbor is in the other arm. -/
lemma oppositeReach_oneHop (φ : ℝ) (hφ : 0 ≤ φ) (i : U) (b : Bool) (z : C → Bool)
    (hz : z (clus i) = b) :
    oppositeReach (hopDist G) (hopStep φ) i b (lift clus z)
      = φ * (1 - ∏ c ∈ insert (clus i) (otherClusters G clus i),
          if z c = b then (1 : ℝ) else 0) := by
  have hval : ∀ j, hopStep φ (hopDist G i j) = if j ∈ G.N i then φ else 0 := fun j => by
    unfold hopStep hopDist
    split_ifs <;> first | rfl | (exfalso; linarith)
  by_cases hall : ∀ j ∈ G.N i, z (clus j) = b
  · have h1 : (∏ c ∈ insert (clus i) (otherClusters G clus i), if z c = b then (1 : ℝ) else 0)
        = 1 := Finset.prod_eq_one fun c hc => by
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ite_eq_left hz
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        exact ite_eq_left (hall j (Finset.mem_filter.mp hj).1)
    rw [h1, sub_self, mul_zero]
    refine le_antisymm (oppositeReach_le _ _ i b _ _ fun j => ?_)
      (oppositeReach_nonneg _ _ (fun s => by unfold hopStep; split_ifs; exacts [hφ, le_rfl]) i b _)
    split_ifs with hj
    · exact le_rfl
    · rw [hval, ite_eq_right fun hN => hj (hall j hN)]
  · push Not at hall
    obtain ⟨j, hjN, hjb⟩ := hall
    have hjc : clus j ≠ clus i := fun h => hjb (by rw [h, hz])
    have h0 : (∏ c ∈ insert (clus i) (otherClusters G clus i), if z c = b then (1 : ℝ) else 0)
        = 0 := Finset.prod_eq_zero (i := clus j)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨hjN, hjc⟩, rfl⟩)) (ite_eq_right hjb)
    rw [h0, sub_zero, mul_one]
    refine le_antisymm (oppositeReach_le _ _ i b _ _ fun k => ?_) ?_
    · rw [hval]; split_ifs <;> first | exact hφ | exact le_rfl
    · have h := le_oppositeReach (hopDist G) (hopStep φ) i b (lift clus z) j
      rwa [ite_eq_right (show lift clus z j ≠ b from hjb), hval, ite_eq_left hjN] at h

include hp0 hp1 in
/-- A unit's expected weighted reach when only neighbors matter. -/
lemma E_weightedReach_oneHop (φ : ℝ) (hφ : 0 ≤ φ) (i : U) :
    (design (C := C) p hp0.le hp1.le).E (weightedReach (hopDist G) (hopStep φ) clus p i)
      = φ * (2 - p ^ (otherClusters G clus i).card - (1 - p) ^ (otherClusters G clus i).card) := by
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hnot : clus i ∉ otherClusters G clus i := fun h => by
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2 hji
  set S := insert (clus i) (otherClusters G clus i) with hS
  have hcard : S.card = (otherClusters G clus i).card + 1 := Finset.card_insert_of_notMem hnot
  have hpt : ∀ z : C → Bool, weightedReach (hopDist G) (hopStep φ) clus p i z
      = φ / p * (unitTreatInd clus i z - T1 S z)
        + φ / (1 - p) * ((1 - unitTreatInd clus i z) - T0 S z) := by
    intro z
    unfold weightedReach
    cases hz : z (clus i)
    · have hu : unitTreatInd clus i z = 0 := by simp [unitTreatInd, treatInd, hz]
      have hT : T1 S z = 0 := Finset.prod_eq_zero (Finset.mem_insert_self _ _) (by simp [hz])
      have hT0 : T0 S z = ∏ c ∈ S, if z c = false then (1 : ℝ) else 0 :=
        Finset.prod_congr rfl fun c _ => by cases z c <;> simp
      rw [oppositeReach_oneHop G clus φ hφ i false z hz, hu, hT, hT0]
      ring
    · have hu : unitTreatInd clus i z = 1 := by simp [unitTreatInd, treatInd, hz]
      have hT : T0 S z = 0 := Finset.prod_eq_zero (Finset.mem_insert_self _ _) (by simp [hz])
      have hT1 : T1 S z = ∏ c ∈ S, if z c = true then (1 : ℝ) else 0 := rfl
      rw [oppositeReach_oneHop G clus φ hφ i true z hz, hu, hT, hT1]
      ring
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_sub,
    FiniteDesign.E_const, E_T1, E_T0, E_unitTreatInd_design clus p hp0 hp1, hcard, pow_succ,
    pow_succ]
  field_simp
  ring

include hp0 hp1 in
/-- **Neighbor-only interference.** The largest absolute bias over outcomes that depend only on
neighbors and move by at most `φ` is `(φ/n) ∑ᵢ (2 − p^{mᵢ} − (1 − p)^{mᵢ})`, where `mᵢ` counts
the other clusters among `i`'s neighbors. Units with no neighbor in another cluster contribute
zero. -/
theorem isGreatest_abs_bias_oneHop (φ : ℝ) (hφ : 0 ≤ φ) :
    IsGreatest {x | ∃ μ : U → (U → Bool) → ℝ, OneHopClass G φ μ ∧
        x = |(design (C := C) p hp0.le hp1.le).E (tauHat p clus μ) - gate μ|}
      ((1 / (Fintype.card U : ℝ)) * ∑ i, φ *
        (2 - p ^ (otherClusters G clus i).card - (1 - p) ^ (otherClusters G clus i).card)) := by
  have h := isGreatest_abs_bias_decay (hopDist G) (hopStep φ) clus p hp0 hp1
    (fun s => by unfold hopStep; split_ifs; exacts [hφ, le_rfl])
    (fun s t hst => by
      unfold hopStep
      split_ifs <;> first | exact le_rfl | exact hφ | (exfalso; linarith))
  simp only [E_weightedReach_oneHop G clus p hp0 hp1 φ hφ, ← oneHopClass_iff] at h
  exact h

omit [Fintype C] in
include hp0 hp1 in
/-- **The neighbor-only worst case is at least the cut-share worst case.** That is, it is at least
`φ · b_n`, the worst case when spillovers are bounded by `φ` times the share of
neighbors treated. -/
theorem phi_mul_bn_le_oneHop (φ : ℝ) (hφ : 0 ≤ φ) :
    φ * G.bn clus ≤ (1 / (Fintype.card U : ℝ)) * ∑ i, φ *
      (2 - p ^ (otherClusters G clus i).card - (1 - p) ^ (otherClusters G clus i).card) := by
  unfold Graph.bn
  rw [mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ hφ) (by positivity)
  have hq0 : 0 < 1 - p := by linarith
  rcases Nat.eq_zero_or_pos (G.cut clus i) with h | h
  · rw [h, Nat.cast_zero, zero_div]
    have h1 : p ^ (otherClusters G clus i).card ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have h2 : (1 - p) ^ (otherClusters G clus i).card ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    linarith
  · have hne : (otherClusters G clus i).card ≠ 0 := by
      have : ((G.N i).filter fun j => clus j ≠ clus i).Nonempty := Finset.card_pos.mp h
      exact (this.image clus).card_pos.ne'
    have h1 : p ^ (otherClusters G clus i).card ≤ p := pow_le_of_le_one hp0.le hp1.le hne
    have h2 : (1 - p) ^ (otherClusters G clus i).card ≤ 1 - p :=
      pow_le_of_le_one hq0.le (by linarith) hne
    have h3 : (G.cut clus i : ℝ) / G.degC i ≤ 1 := by
      rw [div_le_one (G.degC_pos i)]
      exact (by exact_mod_cast Finset.card_filter_le _ _ : (G.cut clus i : ℝ) ≤ (G.N i).card).trans
        (le_max_right _ _)
    linarith

end OneHop

end ExperimentLib
