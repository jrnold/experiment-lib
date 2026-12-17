module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# A bound on the covariance by the variances

`|Cov(X, Y)| ≤ (Var X + Var Y)/2` for square-integrable `X, Y` (the arithmetic-mean form of the
Cauchy–Schwarz bound on a covariance).

## Main results

* `ProbabilityTheory.abs_covariance_le_half_add`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `|Cov(X, Y)| ≤ (Var X + Var Y)/2` for `X, Y ∈ L²`. -/
lemma abs_covariance_le_half_add {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ (Var[X; P] + Var[Y; P]) / 2 := by
  have hX' : MemLp (fun ω => X ω - ∫ x, X x ∂P) 2 P := hX.sub (memLp_const _)
  have hY' : MemLp (fun ω => Y ω - ∫ x, Y x ∂P) 2 P := hY.sub (memLp_const _)
  rw [covariance, variance_eq_integral hX.aemeasurable, variance_eq_integral hY.aemeasurable]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_add hX'.integrable_sq hY'.integrable_sq, ← integral_div]
  refine integral_mono (hX'.integrable_mul hY').abs
    ((hX'.integrable_sq.add hY'.integrable_sq).div_const _) fun ω => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|X ω - ∫ x, X x ∂P| - |Y ω - ∫ x, Y x ∂P|),
    sq_abs (X ω - ∫ x, X x ∂P), sq_abs (Y ω - ∫ x, Y x ∂P)]

end ProbabilityTheory
