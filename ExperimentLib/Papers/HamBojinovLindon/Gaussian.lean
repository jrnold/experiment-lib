/-
Step 1 of the proof of Theorem 4.1 of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4,
Appendix E): the Gaussian-mixture boundary.

* The last display of Step 1, with `V = Σ_j σ²_{j|j−1}` and the `N(0, η²)` mixing density,
  `∫ exp(λL − λ²V/2) dN(0, η²)(λ) = (1 + η²V)^{−1/2} exp(η²L²/(2(1 + η²V)))`, is
  `Statistics.Sequential.gauss_mixture_closed_form`.
* `gauss_boundary_iff`: the algebra in eq. (14) and the half-width of Theorem 4.1. The mixture is
  below `1/α` iff `(L/t)² < ((1 + η²V)/(t²η²)) log((1 + η²V)/α²)`.

`GaussianCoverage.lean` proves the probability statement of eq. (14), and
`RelativeConsistency.lean` the switch from the true to the estimated variance (Step 3, repaired).
Step 2's strong approximation is not proved; as printed, eq. (15) is false
(`StrongApprox.lean`).
-/
module

public import ExperimentLib.Statistics.Sequential.NormalMixture

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace ExperimentLib
namespace HamBojinovLindon

/-- **The algebra in eq. (14).** For `t > 0`, `η² > 0`, `V ≥ 0` and `α > 0`, the mixture is
below `1/α` iff `(L/t)² < ((1 + η²V)/(t²η²)) log((1 + η²V)/α²)`, the squared half-width of
Theorem 4.1. -/
theorem gauss_boundary_iff {V η2 α L t : ℝ} (hV : 0 ≤ V) (hη : 0 < η2) (hα : 0 < α)
    (ht : 0 < t) :
    √(1 / (1 + η2 * V)) * Real.exp (η2 * L ^ 2 / (2 * (1 + η2 * V))) < 1 / α ↔
      (L / t) ^ 2 < (1 + η2 * V) / (t ^ 2 * η2) * Real.log ((1 + η2 * V) / α ^ 2) := by
  set a := 1 + η2 * V with ha
  have ha0 : 0 < a := by positivity
  have hsqrt : √(1 / a) = Real.exp (-(Real.log a / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero ha0.ne',
      Real.log_one]
    congr 1
    ring
  have h1a : 1 / α = Real.exp (-Real.log α) := by
    rw [Real.exp_neg, Real.exp_log hα, one_div]
  rw [hsqrt, ← Real.exp_add, h1a, Real.exp_lt_exp, Real.log_div ha0.ne' (by positivity),
    Real.log_pow]
  have key1 : -(Real.log a / 2) + η2 * L ^ 2 / (2 * a) < -Real.log α ↔
      η2 * L ^ 2 < a * (Real.log a - 2 * Real.log α) := by
    have e : -(Real.log a / 2) + η2 * L ^ 2 / (2 * a) =
        (η2 * L ^ 2 - a * Real.log a) / (2 * a) := by
      field_simp
      ring
    rw [e, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have key2 : (L / t) ^ 2 < a / (t ^ 2 * η2) * (Real.log a - ((2 : ℕ) : ℝ) * Real.log α) ↔
      η2 * L ^ 2 < a * (Real.log a - 2 * Real.log α) := by
    have e : a / (t ^ 2 * η2) * (Real.log a - ((2 : ℕ) : ℝ) * Real.log α) =
        a * (Real.log a - 2 * Real.log α) / η2 / t ^ 2 := by
      push_cast
      field_simp
    rw [e, div_pow, div_lt_div_iff_of_pos_right (by positivity), lt_div_iff₀ hη]
    constructor <;> intro h <;> linarith
  rw [key1, key2]

end HamBojinovLindon
end ExperimentLib
