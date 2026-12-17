module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator

/-!
# Dimmery, Bakshy and Sekhon: applied witnesses

The consistency theorem `tendstoInMeasure_js` applied to a concrete model: three arms, a
one-point sample space, observed means all equal to `0`, and squared standard errors
`1 / (n + 1)`. Every hypothesis is discharged on this model.

## Main results

* `witness_tendstoInMeasure_js`: the shrinkage estimate converges in probability to `0`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-- `tendstoInMeasure_js` on three arms with equal means `0` and squared standard errors
`1 / (n + 1)`, under the point mass on a one-point space. -/
theorem witness_tendstoInMeasure_js :
    TendstoInMeasure (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) => js (fun (_ : Fin 3) => 1 / ((n : ℝ) + 1)) (fun _ => 0) 0) atTop
      (fun _ => 0) :=
  tendstoInMeasure_js (ι := Fin 3) (Measure.dirac ()) (fun _ _ _ => 0)
    (fun n _ => 1 / ((n : ℝ) + 1)) 0 0 (by simp) (fun _ _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds))

end DimmeryBakshySekhon
end ExperimentLib
