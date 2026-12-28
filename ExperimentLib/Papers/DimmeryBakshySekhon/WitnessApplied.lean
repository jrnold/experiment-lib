module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator

/-!
# Dimmery, Bakshy and Sekhon: applied witnesses

The consistency theorem `tendstoInMeasure_js` applied to a concrete model: four arms with distinct
means `0, 1, 2, 3`, a one-point sample space, sample means equal to the true means, and squared
standard errors `1 / (n + 1)`, so Eq. (1) shrinks at every `n`. Every hypothesis is discharged.

## Main results

* `witness_tendstoInMeasure_js`: the shrinkage estimate for the arm with mean `3` converges in
  probability to `3`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace ExperimentLib
namespace DimmeryBakshySekhon

/-- `tendstoInMeasure_js` on four arms with means `0, 1, 2, 3` and squared standard errors
`1 / (n + 1)`, under the point mass on a one-point space. -/
theorem witness_tendstoInMeasure_js :
    TendstoInMeasure (Measure.dirac ())
      (fun (n : ℕ) (_ : Unit) =>
        js (fun (_ : Fin 4) => 1 / ((n : ℝ) + 1)) (fun j => ((j : ℕ) : ℝ)) 3) atTop
      (fun _ => 3) :=
  tendstoInMeasure_js (ι := Fin 4) (Measure.dirac ()) (fun _ _ j => ((j : ℕ) : ℝ))
    (fun n _ => 1 / ((n : ℝ) + 1)) 3 3 (by simp) (fun _ _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => by simp))

end DimmeryBakshySekhon
end ExperimentLib
