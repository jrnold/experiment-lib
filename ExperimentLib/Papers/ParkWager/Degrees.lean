/-
Park & Wager (arXiv:2603.25032v2), Appendix B and the proof of Lemma `move`: degree facts that
need relabeling.

* The minimum degree `minDeg` and Li & Wager's remainder `lwRemainder`, with `lwRemainder_le`.
* Relabeling invariance: `minDeg_relabel`, `sum_gamma_relabel`, `lwRemainder_relabel`.

Eq. (`useful`) (`sum_gamma_eq`, `sum_gamma_le`) and Lemma 10 (c) ⇒ (d), (e) are in
`Statistics/DesignBased/AnonymousInterference/Degrees.lean`.
-/
module

public import ExperimentLib.Papers.ParkWager.Relabel
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Degrees

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- [The minimum degree](goal) `δ = minᵢ degᵢ` of [a graph](hyp:G) on a nonempty set of units. -/
def minDeg (G : Graph U) [Nonempty U] : ℕ := univ.inf' univ_nonempty fun i => (G.N i).card

/-- The minimum degree is invariant under relabeling. -/
theorem minDeg_relabel [Nonempty U] [Nonempty V] (G : Graph U) (e : V ≃ U) :
    minDeg (relabel G e) = minDeg G := by
  unfold minDeg
  simp only [card_relabel]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun u _ => ?_
    exact (Finset.inf'_le (fun i => (G.N (e i)).card) (Finset.mem_univ (e.symm u))).trans_eq
      (by simp)
  · exact Finset.le_inf' _ _ fun v _ => Finset.inf'_le _ (Finset.mem_univ _)

/-- `∑ᵢⱼ γᵢⱼ` is invariant under relabeling. -/
theorem sum_gamma_relabel (G : Graph U) (e : V ≃ U) :
    ∑ i, ∑ j, gamma (relabel G e) i j = ∑ i, ∑ j, gamma G i j := by
  rw [sum_gamma_eq, sum_gamma_eq, ← e.sum_comp]
  simp [card_relabel]

/-- [Li & Wager's linearization remainder](goal)
`R(A) = C (1/√(n δ) + √(∑ γᵢⱼ)/(n δ^{3/2}))` for [a constant](hyp:C) and [a graph](hyp:G). -/
noncomputable def lwRemainder (C : ℝ) (G : Graph U) [Nonempty U] : ℝ :=
  C * (1 / Real.sqrt ((Fintype.card U : ℝ) * minDeg G)
    + Real.sqrt ((∑ i, ∑ j, gamma G i j : ℕ) : ℝ)
      / ((Fintype.card U : ℝ) * ((minDeg G : ℝ) * Real.sqrt (minDeg G))))

/-- `R(A)` is invariant under relabeling (the claim in the proof of Lemma `move`). -/
theorem lwRemainder_relabel [Nonempty U] [Nonempty V] (C : ℝ) (G : Graph U) (e : V ≃ U) :
    lwRemainder C (relabel G e) = lwRemainder C G := by
  unfold lwRemainder
  rw [minDeg_relabel, sum_gamma_relabel, Fintype.card_congr e]

/-- The bound `R(A) ≤ C (1/√(n δ) + √(∑ₖ dₖ²)/(n δ^{3/2}))` used for `R(Gₙ)` and `R(Lₙ)`,
from Eq. (`useful`). -/
theorem lwRemainder_le [Nonempty U] (C : ℝ) (hC : 0 ≤ C) (G : Graph U) :
    lwRemainder C G ≤ C * (1 / Real.sqrt ((Fintype.card U : ℝ) * minDeg G)
      + Real.sqrt (∑ k, G.degC k ^ 2)
        / ((Fintype.card U : ℝ) * ((minDeg G : ℝ) * Real.sqrt (minDeg G)))) := by
  unfold lwRemainder
  gcongr
  exact sum_gamma_le G

end ParkWager

end ExperimentLib
