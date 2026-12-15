/-
The dependency graph of a family of statistics under a Bernoulli design (paper-independent; first
used for the differences-in-neighbors CLT, `Papers/DifferencesInNeighbors`, and by Wang, Samii,
Chang & Aronow's CLT).

* `bernDepGraph Γ`: if each `Xᵢ` depends only on the coins of a nonempty set `Γᵢ`, then `i ~ j`
  iff `Γᵢ` and `Γⱼ` meet is a dependency graph of `X` under Bernoulli(`p`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure

@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

variable {U : Type*} [Fintype U] [DecidableEq U] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

open MeasureTheory ProbabilityTheory in
/-- The [dependency graph](goal) of [a family](hyp:X') in which [each member depends only on the
coins of `Γᵢ`](hyp:hX), [each `Γᵢ` nonempty](hyp:hne), under Bernoulli(`p`): `i` and `j` are
adjacent iff `Γᵢ` and `Γⱼ` meet. -/
noncomputable def bernDepGraph (Γ : U → Finset U) (hne : ∀ i, (Γ i).Nonempty)
    (X' : U → (U → Bool) → ℝ)
    (hX : ∀ i (ω ω' : U → Bool), (∀ s ∈ Γ i, ω s = ω' s) → X' i ω = X' i ω') :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X' (bernUniform U p hp0 hp1).toMeasure where
  G i j := ¬ Disjoint (Γ i) (Γ j)
  decG := Classical.decRel _
  refl i := by
    obtain ⟨x, hx⟩ := hne i
    exact Finset.not_disjoint_iff.mpr ⟨x, hx, hx⟩
  symm i j h := fun hd => h hd.symm
  meas i := measurable_of_countable _
  indep A B hAB := by
    classical
    have hdisj : Disjoint (A.biUnion Γ) (B.biUnion Γ) := by
      rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have := hAB a ha b hb
      push Not at this
      exact this
    unfold bernUniform bernoulliDesign
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

end ExperimentLib.Statistics.DesignBased
