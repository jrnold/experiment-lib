/-
Satisfiability witness for Bibaut, Chou, Ejdemyr & Kallus (arXiv:2402.17637v2), Proposition 2:
the exact jackknife expectation applied to the constant-outcome model with `c = 1`, and the
repaired bound applied to the centred constant model `c = 0`, one experiment of two units.
-/
module

public import ExperimentLib.Papers.BibautChouEjdemyrKallus.Estimators

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace ExperimentLib.BibautChouEjdemyrKallus.WitnessApplied

/-- Proposition 2, exact, on the constant-outcome model `X = Y = 1` with `K = m = 1`. -/
theorem integral_jkHat_model :
    ∫ ω, (constModel 1 1 1).jkHat ω ∂(Measure.dirac ()) = (constModel 1 1 1).LamK
      - (1 / ((1 : ℕ) : ℝ)) * (1 / ((1 : ℕ) : ℝ)) * ∑ t, (constModel 1 1 1).V t
      - (1 / ((1 : ℕ) : ℝ)) * ∑ t, ((constModel 1 1 1).μX t true + (constModel 1 1 1).μX t false)
          * ((constModel 1 1 1).μY t true + (constModel 1 1 1).μY t false)
          / (2 * ((1 : ℕ) : ℝ) - 1) :=
  (constModel 1 1 1).integral_jkHat (by norm_num) (by norm_num)

/-- Proposition 2, repaired, on the centred constant model `X = Y = 0` with `K = m = 1` and
`B = 0`: every hypothesis, including centring, holds. -/
theorem abs_integral_jkHat_sub_le_model :
    |∫ ω, (constModel 1 1 0).jkHat ω ∂(Measure.dirac ()) - (constModel 1 1 0).LamK|
      ≤ 4 * 0 / (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ))) :=
  (constModel 1 1 0).abs_integral_jkHat_sub_le (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by simp [constModel]) 0 (fun _ _ => by simp [constModel])

end ExperimentLib.BibautChouEjdemyrKallus.WitnessApplied
