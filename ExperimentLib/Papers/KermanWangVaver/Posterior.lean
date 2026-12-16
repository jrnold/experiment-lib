module

public import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Kerman, Wang, and Vaver (2017): moments of the t posterior

Section 9.1 of [kerman2017] uses the t distribution with `n - 2` degrees of freedom as the
marginal posterior, and says "Standard deviation is also undefined for the case of `n ≤ 4`".
This file checks that claim against TauCeti's Student t law: the second moment is finite exactly
when `n - 2 > 2`.

## Main results

* `sq_integrable_studentT_iff`: for `n > 2`, `x²` is integrable under the t law with `n - 2`
  degrees of freedom if and only if `n > 4`.

## References

* [kerman2017], Appendix 9.1.
-/

@[expose] public section

open MeasureTheory TauCeti.Probability

namespace ExperimentLib.KermanWangVaver

/-- **Section 9.1.** For `n > 2` pretest points, the t law with `n - 2` degrees of freedom has a
finite second moment (so a standard deviation) exactly when `n > 4`. A location shift and a
nonzero scale do not change this. -/
theorem sq_integrable_studentT_iff (n : ℕ) (hn : 2 < n) :
    Integrable (fun x : ℝ ↦ x ^ 2) (studentTMeasure ((n : ℝ) - 2)) ↔ 4 < n := by
  have hν : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  rw [integrable_sq_studentTMeasure_iff hν]
  constructor
  · intro h
    have : (4 : ℝ) < n := by linarith
    exact_mod_cast this
  · intro h
    have : (4 : ℝ) < n := by exact_mod_cast h
    linarith

end ExperimentLib.KermanWangVaver
