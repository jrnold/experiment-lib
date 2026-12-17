/-
Satisfiability witness for Berger & Hsu (1996), Theorem 2, that applies
`isSize_iut_of_tendsto` to a concrete model with every hypothesis discharged.

The parameter space is a point, the data are a fair coin, and the single test rejects on heads,
so it has size `1/2`; the constant sequence attains the limit `1/2`.
-/
module

public import ExperimentLib.Papers.BergerHsu.IUT

@[expose] public section

open MeasureTheory Filter
open scoped Topology
open ExperimentLib.Statistics.Testing ExperimentLib.Probability

namespace ExperimentLib
namespace BergerHsu
namespace WitnessApplied

/-- **Theorem 2 on a fair coin.** One test, rejecting on heads, of the null `Θ = {()}`: it is
size `1/2`, so the intersection–union test is size `1/2`. -/
theorem theorem_2_model :
    IsSize (fun _ : Unit => fairCoin) (⋃ _ : Unit, Set.univ) (⋂ _ : Unit, {true})
      (1 / 2 : ℝ) := by
  have hsize : IsSize (fun _ : Unit => fairCoin) (Set.univ : Set Unit) {true} (1 / 2 : ℝ) := by
    unfold IsSize
    rw [Set.image_univ, Set.range_const, fairCoin_real_singleton]
    exact isLUB_singleton
  exact isSize_iut_of_tendsto (P := fun _ : Unit => fairCoin) (fun _ : Unit => Set.univ)
    (fun _ : Unit => ({true} : Set Bool)) (fun _ => MeasurableSet.singleton true) ()
    hsize (fun j hj => absurd (Subsingleton.elim j ()) hj) (fun _ => ())
    (fun _ => Set.mem_univ _) (by simp only [fairCoin_real_singleton]; exact tendsto_const_nhds)
    (fun j hj => absurd (Subsingleton.elim j ()) hj)

end WitnessApplied
end BergerHsu
end ExperimentLib
