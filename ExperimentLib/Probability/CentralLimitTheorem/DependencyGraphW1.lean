/-
SPDX-License-Identifier: Apache-2.0

The definitions and theorems in this file are copied from PaperLib
(https://github.com/jrnold/formal-papers),
`PaperLib/Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean`, sections 1 and 2,
as last changed at commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86 (checked out at 8542796)
(Apache License 2.0), with namespace and porting changes only. The covariance step uses
PaperLib's `ProbabilityTheory.abs_covariance_le_sqrt_variance_mul`
(`PaperLib.Statistics.Dependence.Correlation`, which builds here), as upstream does. They are
copied because that module does not build on this repository's Lean: several of its transitive
imports (`PaperLib.Combinatorics.SimpleGraph.LabeledConnected`,
`PaperLib.Probability.Concentration.SubGamma`, and others) fail with "Numeric projections are
disallowed". Remove this file in favour of the upstream module once it builds.
-/
module

public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Probability.SteinMethod.LocalDependence
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration

/-!
# The dependency-graph `W₁` normal approximation (Chen–Shao, Baldi–Rinott)

For centered `X_i` with finite fourth moments on a finite dependency graph `G` whose closed
neighbourhoods have at most `D` elements, with `E[(∑ X_i)²] = 1`,
`W₁(Law(∑ X_i), N(0, 1)) ≤ 2 √(2/π) D^{3/2} √(∑ E X_i⁴) + D² ∑ E|X_i|³`.

## Main definitions

* `dependencyNeighborhood`: the closed neighbourhood `insert i (G.neighborFinset i)`.
* `IsDependencyGraph`: PaperLib's strong dependency graph predicate.

## Main results

* `w1_stdNormal_of_dependencyGraph_fourthMoment`: the bound above.

## Implementation notes

Copied from PaperLib (see the header); the proofs are PaperLib's.

## References

* [ross2011], Theorem 3.5.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace ExperimentLib.Probability.DependencyGraph


section DependencyGraphDefs

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Closed dependency neighborhood `N_G[i] := insert i (G.neighborFinset i)` of `i : V` in a
simple graph `G`. -/
def dependencyNeighborhood (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) : Finset V :=
  insert i (G.neighborFinset i)

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.dependencyNeighborhood`. -/
lemma dependencyNeighborhood_def (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    dependencyNeighborhood G i = insert i (G.neighborFinset i) := rfl

/-- Membership characterization for `dependencyNeighborhood G i`. -/
@[simp, grind =]
theorem dependencyNeighborhood_mem_iff (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i j : V) :
    j ∈ dependencyNeighborhood G i ↔ j = i ∨ G.Adj i j := by
  simp [dependencyNeighborhood]

/-- Every vertex `i` belongs to its own closed neighborhood `dependencyNeighborhood G i`. -/
theorem dependencyNeighborhood_self (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    i ∈ dependencyNeighborhood G i :=
  Finset.mem_insert_self i _

/-- Cardinality bound `(dependencyNeighborhood G i).card ≤ G.degree i + 1`. -/
theorem dependencyNeighborhood_card_le (G : SimpleGraph V) [DecidableEq V] [Fintype V]
    [DecidableRel G.Adj] (i : V) :
    (dependencyNeighborhood G i).card ≤ G.degree i + 1 := by
  rw [dependencyNeighborhood_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_insert_le i (G.neighborFinset i)

/-- A simple graph `G` on a vertex set `V` is a dependency graph for `X : V → Ω → ℝ` under `P` if
every `X i` is measurable and, for every disjoint pair of finite subsets `A, B ⊆ V` with no edges
between `A` and `B`, the restricted families `(X a)_{a ∈ A}` and `(X b)_{b ∈ B}` are independent
under `P`. -/
abbrev IsDependencyGraph (G : SimpleGraph V) (P : Measure Ω) (X : V → Ω → ℝ) : Prop :=
  ProbabilityTheory.IsStrongDependencyGraph G X P

/-- Definitional unfolding of `ProbabilityTheory.NormalStein.IsDependencyGraph`. -/
lemma isDependencyGraph_def (G : SimpleGraph V) (P : Measure Ω) (X : V → Ω → ℝ) :
    IsDependencyGraph G P X =
      ((∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun x (a : A) ↦ X a.1 x) (fun x (b : B) ↦ X b.1 x) P) :=
  ProbabilityTheory.isStrongDependencyGraph_def G X P

/-- Logical equivalence characterizing `IsDependencyGraph G P X`. -/
theorem isDependencyGraph_iff {G : SimpleGraph V} {P : Measure Ω} {X : V → Ω → ℝ} :
    IsDependencyGraph G P X ↔
      (∀ v, Measurable (X v)) ∧
        ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
          IndepFun (fun x (a : A) ↦ X a.1 x) (fun x (b : B) ↦ X b.1 x) P :=
  ProbabilityTheory.isStrongDependencyGraph_iff

/-- Every `IsDependencyGraph G P X` induces local-dependence neighborhoods
`A i := dependencyNeighborhood G i` (`ProbabilityTheory.IsLocalDependencyNeighborhood`). -/
theorem IsDependencyGraph.isLocalDependencyNeighborhood [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Measure Ω} {X : V → Ω → ℝ}
    (h : IsDependencyGraph G P X) :
    ProbabilityTheory.IsLocalDependencyNeighborhood P X (dependencyNeighborhood G) := by
  rw [ProbabilityTheory.isLocalDependencyNeighborhood_iff_compl]
  refine ⟨h.measurable, fun i ↦ ?_⟩
  let A : Finset V := {i}
  let B : Finset V := (dependencyNeighborhood G i)ᶜ
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    rw [Finset.mem_singleton] at ha
    rw [ha] at hb
    exact (Finset.mem_compl.mp hb) (dependencyNeighborhood_self G i)
  have hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj_ab ↦ by
    rw [Finset.mem_singleton] at ha
    rw [ha] at hadj_ab
    exact (Finset.mem_compl.mp hb) ((dependencyNeighborhood_mem_iff G i b).mpr (Or.inr hadj_ab))
  have hind := h.indepFun_finset hAB hadj
  let φ₁ : (A → ℝ) → ℝ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  let φ₂ : (B → ℝ) → ℝ := fun f ↦ ∑ b : B, f b
  have hφ₂ : Measurable φ₂ := Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _
  refine (hind.comp hφ₁ hφ₂).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply, φ₂]
  exact Finset.sum_attach B (fun b ↦ X b x)

end DependencyGraphDefs

/-! ### 2. Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation -/

section DependencyGraphBound

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : Integrable (fun u ↦ f a u + ∑ i ∈ t, f i u) P :=
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (ae_of_all _ fun u ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma abs_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, |f i| ^ 2 := by
  have h : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := sq_sum_le_card_mul_sum_sq
  simp_rw [sq_abs]
  exact h

private lemma integral_abs_mul_neighborhood_sq_le {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] [Nonempty V] {P : Measure Ω} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : V → Ω → ℝ} {D : ℝ}
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (h3 : ∀ i : V, MemLp (X i) 3 P) (hmeas : ∀ i : V, Measurable (X i)) :
    ∑ i : V, ∫ x, |X i x * (∑ j ∈ dependencyNeighborhood G i, X j x) ^ 2| ∂P ≤
      D ^ 2 * ∑ i : V, ∫ x, |X i x| ^ 3 ∂P := by
  let N : V → Finset V := dependencyNeighborhood G
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hX3_int : ∀ i : V, Integrable (fun x ↦ |X i x| ^ 3) P := fun i ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      (h3 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hpt : ∀ (i : V) (x : Ω),
      |X i x * (∑ j ∈ N i, X j x) ^ 2| ≤
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) := by
    intro i x
    have hsq1 : |∑ j ∈ N i, X j x| ^ 2 ≤ ((N i).card : ℝ) * ∑ j ∈ N i, |X j x| ^ 2 :=
      abs_sum_sq_le_card_mul_sum_sq (N i) (fun j ↦ X j x)
    have hsq2 : (∑ j ∈ N i, X j x) ^ 2 ≤ D * ∑ j ∈ N i, |X j x| ^ 2 := by
      rw [← sq_abs]
      exact hsq1.trans (mul_le_mul_of_nonneg_right (hD i)
        (Finset.sum_nonneg fun j _ ↦ sq_nonneg |X j x|))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ j ∈ N i, X j x))]
    calc |X i x| * (∑ j ∈ N i, X j x) ^ 2
        ≤ |X i x| * (D * ∑ j ∈ N i, |X j x| ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (abs_nonneg _)
      _ = D * ∑ j ∈ N i, |X i x| * |X j x| ^ 2 := by
          rw [← mul_assoc, mul_comm |X i x| D, mul_assoc, Finset.mul_sum]
      _ ≤ D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hD_nn
          have ha : 0 ≤ |X i x| := abs_nonneg _
          have hb : 0 ≤ |X j x| := abs_nonneg _
          have hfac : (1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3 -
              |X i x| * |X j x| ^ 2 =
              (1 / 3 : ℝ) * (|X i x| - |X j x|) ^ 2 * (|X i x| + 2 * |X j x|) := by ring
          linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 3)
            (sq_nonneg (|X i x| - |X j x|))) (by linarith : 0 ≤ |X i x| + 2 * |X j x|)]
  have hmem_symm : ∀ i j : V, j ∈ N i ↔ i ∈ N j := fun i j ↦ by
    simp only [N, dependencyNeighborhood_mem_iff]
    exact ⟨fun h ↦ h.elim (fun hji ↦ Or.inl hji.symm) (fun hij ↦ Or.inr hij.symm),
      fun h ↦ h.elim (fun hij ↦ Or.inl hij.symm) (fun hji ↦ Or.inr hji.symm)⟩
  have hterm_le : ∀ i : V,
      ∫ x, |X i x * (∑ j ∈ N i, X j x) ^ 2| ∂P ≤
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * (∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∫ x, |X j x| ^ 3 ∂P)) := fun i ↦ by
    have hint_j : ∀ j ∈ N i,
        Integrable (fun x ↦ (1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3) P :=
      fun j _ ↦ ((hX3_int i).const_mul (1 / 3 : ℝ)).add ((hX3_int j).const_mul (2 / 3 : ℝ))
    have hR_int : Integrable (fun x ↦
        D * ∑ j ∈ N i, ((1 / 3 : ℝ) * |X i x| ^ 3 + (2 / 3 : ℝ) * |X j x| ^ 3)) P :=
      (integrable_sum_finset (N i) hint_j).const_mul D
    have hL_int : Integrable (fun x ↦ |X i x * (∑ j ∈ N i, X j x) ^ 2|) P := by
      refine Integrable.mono' hR_int
        ((hmeas i).mul ((Finset.measurable_sum (N i) fun j _ ↦
          hmeas j).pow_const 2)).norm.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hpt i x
    refine (integral_mono hL_int hR_int (hpt i)).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (N i) hint_j]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_add ((hX3_int i).const_mul _) ((hX3_int j).const_mul _),
      integral_const_mul, integral_const_mul]
  calc ∑ i : V, ∫ x, |X i x * (∑ j ∈ N i, X j x) ^ 2| ∂P
      ≤ ∑ i : V, D * ∑ j ∈ N i, ((1 / 3 : ℝ) * (∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∫ x, |X j x| ^ 3 ∂P)) := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = D * ((1 / 3 : ℝ) * (∑ i : V, ((N i).card : ℝ) * ∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∑ j : V, ((N j).card : ℝ) * ∫ x, |X j x| ^ 3 ∂P)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        · simp_rw [← Finset.mul_sum]
          congr 1
          let f : V → V → ℝ := fun i j ↦ if j ∈ N i then ∫ x, |X j x| ^ 3 ∂P else 0
          have hL : (∑ i : V, ∑ j ∈ N i, ∫ x, |X j x| ^ 3 ∂P) = ∑ i : V, ∑ j : V, f i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
          have hR : (∑ j : V, ((N j).card : ℝ) * ∫ x, |X j x| ^ 3 ∂P) =
              ∑ j : V, ∑ i : V, f i j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcard : (N j).card = (Finset.univ.filter fun i : V ↦ j ∈ N i).card := by
              congr 1; ext i; simp [hmem_symm i j]
            rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
          rw [hL, hR, Finset.sum_comm]
    _ ≤ D * ((1 / 3 : ℝ) * (∑ i : V, D * ∫ x, |X i x| ^ 3 ∂P) +
          (2 / 3 : ℝ) * (∑ j : V, D * ∫ x, |X j x| ^ 3 ∂P)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hD i)
              (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hD j)
              (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)) (by positivity))) hD_nn
    _ = D ^ 2 * ∑ i : V, ∫ x, |X i x| ^ 3 ∂P := by
        simp_rw [← Finset.mul_sum]; ring

private def depEdgeSet {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun p : V × V ↦ p.2 ∈ dependencyNeighborhood G p.1

private lemma mem_dependencyNeighborhood_symm {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) :
    b ∈ dependencyNeighborhood G a ↔ a ∈ dependencyNeighborhood G b := by
  simp only [dependencyNeighborhood_mem_iff]
  exact ⟨fun h ↦ h.elim (fun hba ↦ Or.inl hba.symm) (fun hab ↦ Or.inr hab.symm),
    fun h ↦ h.elim (fun hab ↦ Or.inl hab.symm) (fun hba ↦ Or.inr hba.symm)⟩

private abbrev depPairAdj {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p q : V × V) : Prop :=
  q.1 ∈ dependencyNeighborhood G p.1 ∨ q.1 ∈ dependencyNeighborhood G p.2 ∨
    q.2 ∈ dependencyNeighborhood G p.1 ∨ q.2 ∈ dependencyNeighborhood G p.2

private lemma depPairAdj_symm {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p q : V × V) : depPairAdj G p q ↔ depPairAdj G q p := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)
    · exact Or.inr (Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)))
    · exact Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h))
    · exact Or.inr (Or.inr (Or.inr ((mem_dependencyNeighborhood_symm G _ _).mp h)))
  · rintro (h | h | h | h)
    · exact Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)
    · exact Or.inr (Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h)))
    · exact Or.inr (Or.inl ((mem_dependencyNeighborhood_symm G _ _).mp h))
    · exact Or.inr (Or.inr (Or.inr ((mem_dependencyNeighborhood_symm G _ _).mp h)))

private lemma depEdgeSet_filter_card_le {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D) (p : V × V) :
    (((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card : ℝ) ≤ 4 * D ^ 2 := by
  classical
  have hcard_fst : ∀ v : V,
      (((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        D ^ 2 := by
    intro v
    have hsub : (depEdgeSet G).filter (fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v) ⊆
        (dependencyNeighborhood G v).biUnion fun a ↦
          (dependencyNeighborhood G a).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      intro q hq
      simp only [Finset.mem_filter, depEdgeSet, Finset.mem_univ, true_and] at hq
      exact Finset.mem_biUnion.mpr ⟨q.1, hq.2, Finset.mem_map.mpr ⟨q.2, hq.1, rfl⟩⟩
    have hle : ((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card ≤
        ∑ a ∈ dependencyNeighborhood G v, (dependencyNeighborhood G a).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _))
    have hleR : (((depEdgeSet G).filter fun q : V × V ↦
        q.1 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        ∑ a ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G a).card : ℝ) := by
      exact_mod_cast hle
    calc (((depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G v).card : ℝ)
        ≤ ∑ a ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G a).card : ℝ) := hleR
      _ ≤ ∑ _a ∈ dependencyNeighborhood G v, D := Finset.sum_le_sum fun a _ ↦ hD a
      _ = ((dependencyNeighborhood G v).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * D := mul_le_mul_of_nonneg_right (hD v) hD_nn
      _ = D ^ 2 := (sq D).symm
  have hcard_snd : ∀ v : V,
      (((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        D ^ 2 := by
    intro v
    have hsub : (depEdgeSet G).filter (fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v) ⊆
        (dependencyNeighborhood G v).biUnion fun b ↦
          (dependencyNeighborhood G b).map ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      intro q hq
      simp only [Finset.mem_filter, depEdgeSet, Finset.mem_univ, true_and] at hq
      exact Finset.mem_biUnion.mpr ⟨q.2, hq.2, Finset.mem_map.mpr
        ⟨q.1, (mem_dependencyNeighborhood_symm G q.1 q.2).mp hq.1, rfl⟩⟩
    have hle : ((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card ≤
        ∑ b ∈ dependencyNeighborhood G v, (dependencyNeighborhood G b).card :=
      (Finset.card_le_card hsub).trans
        (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _))
    have hleR : (((depEdgeSet G).filter fun q : V × V ↦
        q.2 ∈ dependencyNeighborhood G v).card : ℝ) ≤
        ∑ b ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G b).card : ℝ) := by
      exact_mod_cast hle
    calc (((depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G v).card : ℝ)
        ≤ ∑ b ∈ dependencyNeighborhood G v, ((dependencyNeighborhood G b).card : ℝ) := hleR
      _ ≤ ∑ _b ∈ dependencyNeighborhood G v, D := Finset.sum_le_sum fun b _ ↦ hD b
      _ = ((dependencyNeighborhood G v).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D * D := mul_le_mul_of_nonneg_right (hD v) hD_nn
      _ = D ^ 2 := (sq D).symm
  let U1 := (depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G p.1
  let U2 := (depEdgeSet G).filter fun q : V × V ↦ q.1 ∈ dependencyNeighborhood G p.2
  let U3 := (depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G p.1
  let U4 := (depEdgeSet G).filter fun q : V × V ↦ q.2 ∈ dependencyNeighborhood G p.2
  have hsub : (depEdgeSet G).filter (fun q : V × V ↦ depPairAdj G p q) ⊆ U1 ∪ U2 ∪ U3 ∪ U4 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqE, hdep_q⟩
    simp only [U1, U2, U3, U4, Finset.mem_union, Finset.mem_filter]
    rcases hdep_q with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨hqE, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hqE, h2⟩))
    · exact Or.inl (Or.inr ⟨hqE, h3⟩)
    · exact Or.inr ⟨hqE, h4⟩
  have hle_nat : ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card ≤
      U1.card + U2.card + U3.card + U4.card := by
    calc ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card
        ≤ (U1 ∪ U2 ∪ U3 ∪ U4).card := Finset.card_le_card hsub
      _ ≤ (U1 ∪ U2 ∪ U3).card + U4.card := Finset.card_union_le _ _
      _ ≤ ((U1 ∪ U2).card + U3.card) + U4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ ((U1.card + U2.card) + U3.card) + U4.card := by gcongr; exact Finset.card_union_le _ _
  have hle_real : (((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p q).card : ℝ) ≤
      (U1.card : ℝ) + (U2.card : ℝ) + (U3.card : ℝ) + (U4.card : ℝ) := by exact_mod_cast hle_nat
  linarith [hcard_fst p.1, hcard_fst p.2, hcard_snd p.1, hcard_snd p.2]

private lemma cov_pair_prod_eq_zero {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype V]
    {P : Measure Ω} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} (hdep : IsDependencyGraph G P X)
    {p q : V × V} (hZ2p : MemLp (fun u ↦ X p.1 u * X p.2 u) 2 P)
    (hZ2q : MemLp (fun u ↦ X q.1 u * X q.2 u) 2 P) (hndep : ¬ depPairAdj G p q) :
    cov[fun u ↦ X p.1 u * X p.2 u, fun u ↦ X q.1 u * X q.2 u; P] = 0 := by
  let A : Finset V := {p.1, p.2}
  let B : Finset V := {q.1, q.2}
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact hndep (Or.inl (h ▸ dependencyNeighborhood_self G _))
    · exact hndep (Or.inr (Or.inr (Or.inl (h ▸ dependencyNeighborhood_self G _))))
    · exact hndep (Or.inr (Or.inl (h ▸ dependencyNeighborhood_self G _)))
    · exact hndep (Or.inr (Or.inr (Or.inr (h ▸ dependencyNeighborhood_self G _))))
  have hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj_ab ↦ by
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hndep (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))
    · exact hndep
        (Or.inr (Or.inr (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))))
    · exact hndep (Or.inr (Or.inl ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab))))
    · exact hndep
        (Or.inr (Or.inr (Or.inr ((dependencyNeighborhood_mem_iff G _ _).mpr (Or.inr hadj_ab)))))
  have hind := hdep.indepFun_finset hdisj hadj
  let φ₁ : (A → ℝ) → ℝ := fun f ↦
    f ⟨p.1, Finset.mem_insert_self _ _⟩ *
      f ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hφ₁ : Measurable φ₁ := (measurable_pi_apply _).mul (measurable_pi_apply _)
  let φ₂ : (B → ℝ) → ℝ := fun f ↦
    f ⟨q.1, Finset.mem_insert_self _ _⟩ *
      f ⟨q.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply _).mul (measurable_pi_apply _)
  exact (hind.comp hφ₁ hφ₂).covariance_eq_zero hZ2p hZ2q

private lemma variance_sum_neighborhood_prod_le {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] [Nonempty V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : V → Ω → ℝ} {D : ℝ}
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (hdep : IsDependencyGraph G P X) (h4 : ∀ i : V, MemLp (X i) 4 P) :
    variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P ≤
      4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by
  classical
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hX4_int : ∀ i : V, Integrable (fun u ↦ X i u ^ 4) P := fun i ↦ by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, abs_pow,
      sq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using
      (h4 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hX4_nonneg : ∀ i : V, 0 ≤ ∫ u, X i u ^ 4 ∂P := fun i ↦
    integral_nonneg fun u ↦ by positivity
  let Z : depEdgeSet G → Ω → ℝ := fun p u ↦ X p.1.1 u * X p.1.2 u
  have hZ_meas : ∀ p : depEdgeSet G, Measurable (Z p) := fun p ↦
    (hdep.measurable p.1.1).mul (hdep.measurable p.1.2)
  have hZ2 : ∀ p : depEdgeSet G, MemLp (Z p) 2 P := fun p ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hZ_meas p).aestronglyMeasurable).mpr ?_
    refine (((hX4_int p.1.1).add (hX4_int p.1.2)).const_mul (1 / 2 : ℝ)).mono'
      ((hZ_meas p).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply, Z]
    have h1 : (X p.1.1 u * X p.1.2 u) ^ 2 ≤ (1 / 2 : ℝ) * (X p.1.1 u ^ 4 + X p.1.2 u ^ 4) := by
      nlinarith [sq_nonneg (X p.1.1 u ^ 2 - X p.1.2 u ^ 2)]
    rwa [abs_of_nonneg (sq_nonneg _)]
  have hsum_eq : (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) =
      ∑ p : depEdgeSet G, Z p := by
    ext u
    simp only [Finset.sum_apply, Z]
    have h1 : (∑ i : V, X i u * ∑ j ∈ dependencyNeighborhood G i, X j u) =
        ∑ p : V × V, if p.2 ∈ dependencyNeighborhood G p.1 then X p.1 u * X p.2 u else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun j _ ↦ rfl
    rw [h1, ← Finset.sum_filter]
    exact (Finset.sum_coe_sort (depEdgeSet G) (fun p : V × V ↦ X p.1 u * X p.2 u)).symm
  let S : depEdgeSet G → Finset (depEdgeSet G) :=
    fun p ↦ Finset.univ.filter fun q ↦ depPairAdj G p.1 q.1
  have hS_symm : ∀ p q : depEdgeSet G, q ∈ S p ↔ p ∈ S q := fun p q ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact depPairAdj_symm G p.1 q.1
  have hS_card : ∀ p : depEdgeSet G, ((S p).card : ℝ) ≤ 4 * D ^ 2 := fun p ↦ by
    have hcard_eq : (S p).card =
        ((depEdgeSet G).filter fun q : V × V ↦ depPairAdj G p.1 q).card := by
      rw [← Finset.card_image_of_injective (S p) Subtype.val_injective]
      congr 1
      ext q
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, hadj, hqa⟩ ↦ hqa ▸ ⟨ha, hadj⟩, fun ⟨hq, hadj⟩ ↦ ⟨q, hq, hadj, rfl⟩⟩
    rw [hcard_eq]
    exact depEdgeSet_filter_card_le G hD_nn hD p.1
  have hvar_diag : variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P ≤
      ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := by
    rw [hsum_eq, variance_sum hZ2]
    have hsplit : ∀ p : depEdgeSet G,
        (∑ q : depEdgeSet G, cov[Z p, Z q; P]) = ∑ q ∈ S p, cov[Z p, Z q; P] := by
      intro p
      symm
      refine Finset.sum_subset (Finset.subset_univ (S p)) fun q _ hq ↦ ?_
      have hndep : ¬ depPairAdj G p.1 q.1 :=
        fun h ↦ hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
      exact cov_pair_prod_eq_zero hdep (hZ2 p) (hZ2 q) hndep
    simp_rw [hsplit]
    have hcs : ∀ p q : depEdgeSet G, cov[Z p, Z q; P] ≤
        (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P) := fun p q ↦ by
      have h1 := (ProbabilityTheory.abs_covariance_le_sqrt_variance_mul (hZ2 p) (hZ2 q)).trans'
        (le_abs_self _)
      have h2 := sq_nonneg (√(variance (Z p) P) - √(variance (Z q) P))
      have h3 : 2 * (√(variance (Z p) P) * √(variance (Z q) P)) ≤
          variance (Z p) P + variance (Z q) P := by
        nlinarith [sq_sqrt (variance_nonneg (Z p) P), sq_sqrt (variance_nonneg (Z q) P)]
      linarith
    calc ∑ p : depEdgeSet G, ∑ q ∈ S p, cov[Z p, Z q; P]
        ≤ ∑ p : depEdgeSet G, ∑ q ∈ S p, (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hcs p q
      _ = ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := by
          have hdist : (∑ p : depEdgeSet G, ∑ q ∈ S p,
              (1 / 2 : ℝ) * (variance (Z p) P + variance (Z q) P)) =
              (1 / 2 : ℝ) * (∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P) +
              (1 / 2 : ℝ) * (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) := by
            simp_rw [← Finset.mul_sum]
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          let f : depEdgeSet G → depEdgeSet G → ℝ :=
            fun p q ↦ if q ∈ S p then variance (Z q) P else 0
          have hcomm : (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) =
              ∑ q : depEdgeSet G, ((S q).card : ℝ) * variance (Z q) P := by
            have hL : (∑ p : depEdgeSet G, ∑ q ∈ S p, variance (Z q) P) =
                ∑ p : depEdgeSet G, ∑ q : depEdgeSet G, f p q := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext q; simp) fun q _ ↦ rfl
            have hR : (∑ q : depEdgeSet G, ((S q).card : ℝ) * variance (Z q) P) =
                ∑ q : depEdgeSet G, ∑ p : depEdgeSet G, f p q := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              have hcard : (S q).card = (Finset.univ.filter fun p : depEdgeSet G ↦ q ∈ S p).card :=
                by congr 1; ext p; simp [hS_symm p q]
              rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_filter]
            rw [hL, hR, Finset.sum_comm]
          rw [hdist, hcomm]
          ring
  have hvarZ_le : ∀ p : depEdgeSet G, variance (Z p) P ≤
      (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) := fun p ↦ by
    have hvar_le_sq : variance (Z p) P ≤ ∫ u, Z p u ^ 2 ∂P := by
      rw [variance_eq_sub (hZ2 p)]
      dsimp only [Pi.pow_apply]
      linarith [sq_nonneg (∫ u, Z p u ∂P)]
    have hZsq_int : Integrable (fun u ↦ Z p u ^ 2) P := by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs] using
        (hZ2 p).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    have hZsq_le : ∫ u, Z p u ^ 2 ∂P ≤
        (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) := by
      rw [← integral_add (hX4_int p.1.1) (hX4_int p.1.2), ← integral_const_mul]
      refine integral_mono hZsq_int (((hX4_int p.1.1).add (hX4_int p.1.2)).const_mul _) fun u ↦ ?_
      dsimp only [Z]
      nlinarith [sq_nonneg (X p.1.1 u ^ 2 - X p.1.2 u ^ 2)]
    linarith
  have hsum_varZ : ∑ p : depEdgeSet G, variance (Z p) P ≤ D * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by
    have hsum_EN : (∑ p : depEdgeSet G,
        (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P)) =
        ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := by
      have h1 : (∑ p : depEdgeSet G,
          (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P)) =
          ∑ p ∈ depEdgeSet G, (1 / 2 : ℝ) * (∫ u, X p.1 u ^ 4 ∂P + ∫ u, X p.2 u ^ 4 ∂P) :=
        Finset.sum_coe_sort (depEdgeSet G) (fun p : V × V ↦
          (1 / 2 : ℝ) * (∫ u, X p.1 u ^ 4 ∂P + ∫ u, X p.2 u ^ 4 ∂P))
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hfst : (∑ p ∈ depEdgeSet G, ∫ u, X p.1 u ^ 4 ∂P) =
          ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := by
        rw [depEdgeSet, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun j : V ↦ j ∈ dependencyNeighborhood G i) =
            dependencyNeighborhood G i := by ext j; simp
        rw [hfilt]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsnd : (∑ p ∈ depEdgeSet G, ∫ u, X p.2 u ^ 4 ∂P) =
          ∑ j : V, ((dependencyNeighborhood G j).card : ℝ) * ∫ u, X j u ^ 4 ∂P := by
        rw [depEdgeSet, Finset.sum_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : V ↦ j ∈ dependencyNeighborhood G i) =
            dependencyNeighborhood G j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact mem_dependencyNeighborhood_symm G i j
        rw [hfilt]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hfst, hsnd]
      ring
    calc ∑ p : depEdgeSet G, variance (Z p) P
        ≤ ∑ p : depEdgeSet G, (1 / 2 : ℝ) * (∫ u, X p.1.1 u ^ 4 ∂P + ∫ u, X p.1.2 u ^ 4 ∂P) :=
          Finset.sum_le_sum fun p _ ↦ hvarZ_le p
      _ = ∑ i : V, ((dependencyNeighborhood G i).card : ℝ) * ∫ u, X i u ^ 4 ∂P := hsum_EN
      _ ≤ ∑ i : V, D * ∫ u, X i u ^ 4 ∂P :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hD i) (hX4_nonneg i)
      _ = D * ∑ i : V, ∫ u, X i u ^ 4 ∂P := (Finset.mul_sum _ _ _).symm
  calc variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P
      ≤ ∑ p : depEdgeSet G, ((S p).card : ℝ) * variance (Z p) P := hvar_diag
    _ ≤ ∑ p : depEdgeSet G, (4 * D ^ 2) * variance (Z p) P :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hS_card p) (variance_nonneg _ _)
    _ = (4 * D ^ 2) * ∑ p : depEdgeSet G, variance (Z p) P := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * D ^ 2) * (D * ∑ i : V, ∫ u, X i u ^ 4 ∂P) :=
        mul_le_mul_of_nonneg_left hsum_varZ (by positivity)
    _ = 4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P := by ring

/-- **Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation Theorem
(Fourth-Moment Form)**: let `(X i)_{i : V}` be centered random variables (`E[X i] = 0`,
`MemLp (X i) 4 P`) on a finite dependency graph `G : SimpleGraph V` (`IsDependencyGraph G P X`)
whose closed neighborhood sizes satisfy `(dependencyNeighborhood G i).card ≤ D`, and suppose
`W := ∑ i, X i` has unit variance `∫ u, W u ^ 2 ∂P = 1`. Then
`W₁(P.map W, N(0, 1)) ≤ 2 * √(2 / π) * D^{3/2} * √(∑ i, ∫ u, X i u ^ 4 ∂P) +
D² * ∑ i, ∫ u, |X i u| ^ 3 ∂P`. -/
theorem w1_stdNormal_of_dependencyGraph_fourthMoment {Ω V : Type*} [MeasurableSpace Ω]
    [DecidableEq V]
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} {D : ℝ} (hdep : IsDependencyGraph G P X)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (h4 : ∀ i : V, MemLp (X i) 4 P) (hm : ∀ i : V, ∫ u, X i u ∂P = 0)
    (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) +
        D ^ 2 * ∑ i : V, ∫ u, |X i u| ^ 3 ∂P) := by
  by_cases hV : IsEmpty V
  · exfalso
    have hvar0 : ∫ u, (∑ i : V, X i u) ^ 2 ∂P = 0 := by simp
    linarith
  have : Nonempty V := not_isEmpty_iff.mp hV
  have hD_nn : 0 ≤ D := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have hLD := hdep.isLocalDependencyNeighborhood
  have hbase := ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le hLD h4 hm hvar
  refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvar_le := variance_sum_neighborhood_prod_le hD hdep h4
  have hsqrt_D3 : √(D ^ 3) = D ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast D 3, ← Real.rpow_mul hD_nn]
    norm_num
  have hsqrt_le : √(variance (fun u ↦ ∑ i, X i u * localDepNeighborhoodSum
      (dependencyNeighborhood G) X i u) P) ≤
      2 * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
    have hvar_eq : variance (fun u ↦ ∑ i, X i u * localDepNeighborhoodSum
        (dependencyNeighborhood G) X i u) P =
        variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P := rfl
    rw [hvar_eq]
    calc √(variance (fun u ↦ ∑ i : V, X i u * (∑ j ∈ dependencyNeighborhood G i, X j u)) P)
        ≤ √(4 * D ^ 3 * ∑ i : V, ∫ u, X i u ^ 4 ∂P) := sqrt_le_sqrt hvar_le
      _ = √4 * √(D ^ 3) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
          rw [sqrt_mul (by positivity), sqrt_mul (by norm_num)]
      _ = 2 * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) := by
          rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
            hsqrt_D3]
  have hcube_le := integral_abs_mul_neighborhood_sq_le hD
    (fun i ↦ (h4 i).mono_exponent (by norm_num)) hdep.measurable
  have hcube_eq : (∑ i : V, ∫ u, |X i u * localDepNeighborhoodSum
      (dependencyNeighborhood G) X i u ^ 2| ∂P) =
      ∑ i : V, ∫ u, |X i u * (∑ j ∈ dependencyNeighborhood G i, X j u) ^ 2| ∂P := rfl
  rw [hcube_eq]
  nlinarith [sqrt_nonneg (2 / π)]

/-- **Chen–Shao / Baldi–Rinott Local Dependency Graph `W₁` Normal Approximation Theorem
(Bounded-Summand Form)**: for uniformly bounded centered random variables `|X i u| ≤ B` on a
finite dependency graph `G : SimpleGraph V` with closed neighborhood sizes `≤ D` and unit total
variance, `W₁(Law(∑ i, X i), N(0, 1)) ≤ 2 * √(2 / π) * D^{3/2} * √(|V| * B⁴) + D² * |V| * B³`. -/
theorem w1_stdNormal_of_dependencyGraph {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : V → Ω → ℝ} {D B : ℝ} (hdep : IsDependencyGraph G P X)
    (hD : ∀ i : V, ((dependencyNeighborhood G i).card : ℝ) ≤ D)
    (hbdd : ∀ (i : V) (u : Ω), |X i u| ≤ B)
    (hm : ∀ i : V, ∫ u, X i u ∂P = 0) (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √((Fintype.card V : ℝ) * B ^ 4) +
        D ^ 2 * (Fintype.card V : ℝ) * B ^ 3) := by
  have h4 : ∀ i : V, MemLp (X i) 4 P := fun i ↦
    MemLp.of_bound (hdep.measurable i).aestronglyMeasurable B
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hbdd i u)
  refine (w1_stdNormal_of_dependencyGraph_fourthMoment hdep hD h4 hm hvar).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hsum4 : ∑ i : V, ∫ u, X i u ^ 4 ∂P ≤ (Fintype.card V : ℝ) * B ^ 4 := by
    calc ∑ i : V, ∫ u, X i u ^ 4 ∂P
        ≤ ∑ _i : V, B ^ 4 := Finset.sum_le_sum fun i _ ↦ by
          have hint4 : Integrable (fun u ↦ X i u ^ 4) P := by
            simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, abs_pow,
              show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
              (h4 i).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
          refine (integral_mono hint4 (integrable_const (B ^ 4)) fun u ↦ ?_).trans_eq
            (by simp [probReal_univ])
          rw [← Even.pow_abs (by decide : Even 4) (X i u)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbdd i u) 4
      _ = (Fintype.card V : ℝ) * B ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum3 : ∑ i : V, ∫ u, |X i u| ^ 3 ∂P ≤ (Fintype.card V : ℝ) * B ^ 3 := by
    calc ∑ i : V, ∫ u, |X i u| ^ 3 ∂P
        ≤ ∑ _i : V, B ^ 3 := Finset.sum_le_sum fun i _ ↦ by
          have hint3 : Integrable (fun u ↦ |X i u| ^ 3) P := by
            simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
              ((h4 i).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_rpow
                (by norm_num) ENNReal.ofNat_ne_top
          refine (integral_mono hint3 (integrable_const (B ^ 3)) fun u ↦
            pow_le_pow_left₀ (abs_nonneg _) (hbdd i u) 3).trans_eq (by simp [probReal_univ])
      _ = (Fintype.card V : ℝ) * B ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hD_nn : 0 ≤ D := by
    by_cases hV : IsEmpty V
    · exfalso
      have hvar0 : ∫ u, (∑ i : V, X i u) ^ 2 ∂P = 0 := by simp
      linarith
    have : Nonempty V := not_isEmpty_iff.mp hV
    exact (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V))
  have h1 : 2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) ≤
      2 * sqrt (2 / π) * D ^ ((3 : ℝ) / 2) * √((Fintype.card V : ℝ) * B ^ 4) :=
    mul_le_mul_of_nonneg_left (sqrt_le_sqrt hsum4)
      (mul_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) (Real.rpow_nonneg hD_nn _))
  have h2 : D ^ 2 * ∑ i : V, ∫ u, |X i u| ^ 3 ∂P ≤ D ^ 2 * (Fintype.card V : ℝ) * B ^ 3 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum3 (sq_nonneg D)
  linarith

end DependencyGraphBound

end ExperimentLib.Probability.DependencyGraph
