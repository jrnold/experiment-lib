module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Kerman, Wang, and Vaver (2017): the TBR-OR slope

Section 9.7 of [kerman2017] replaces least squares by Deming regression (orthogonal regression
with a known ratio `d` of the error variances of `y` and `x`), and estimates `d` by
`Var(y)/Var(x)` over the pretest period. It says that the estimates are extremely unstable when
there is little seasonality, because the slope "has the point estimate of the correlation between
`y` and `x` in the denominator".

With that choice of `d` the correlation cancels: the slope is `±(Var(y)/Var(x))^{1/2}`, with the
sign of the sample covariance (`demingSlope_varRatio`). Its size does not depend on the
covariance (`abs_demingSlope_varRatio`); only its sign is unstable when the correlation is near 0.

## Main definitions

* `demingSlope`: the Deming slope, which the paper cites as Fuller 1987, Equation 1.3.7 (not
  consulted).

## Main results

* `demingSlope_varRatio`, `abs_demingSlope_varRatio`: the slope and its size at `d = s_yy/s_xx`.

## References

* [kerman2017], Appendix 9.7.
-/

@[expose] public section

namespace ExperimentLib.KermanWangVaver

/-- The Deming regression slope for the sample variances `sxx`, `syy`, the sample covariance
`sxy`, and the ratio `d` of the error variance of `y` to that of `x`:
`(s_yy - d s_xx + ((s_yy - d s_xx)² + 4 d s_xy²)^{1/2}) / (2 s_xy)`. -/
noncomputable def demingSlope (sxx syy sxy d : ℝ) : ℝ :=
  (syy - d * sxx + Real.sqrt ((syy - d * sxx) ^ 2 + 4 * d * sxy ^ 2)) / (2 * sxy)

/-- **Section 9.7.** With `d` estimated by `s_yy/s_xx`, as the paper does, the Deming slope is
`sign(s_xy) (s_yy/s_xx)^{1/2}`. -/
theorem demingSlope_varRatio {sxx syy sxy : ℝ} (hx : 0 < sxx) (h : sxy ≠ 0) :
    demingSlope sxx syy sxy (syy / sxx) = |sxy| / sxy * Real.sqrt (syy / sxx) := by
  have h0 : syy - syy / sxx * sxx = 0 := by
    rw [div_mul_cancel₀ _ hx.ne', sub_self]
  have hsq : (0 : ℝ) ^ 2 + 4 * (syy / sxx) * sxy ^ 2 = (2 * sxy) ^ 2 * (syy / sxx) := by ring
  rw [demingSlope, h0, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  field_simp
  ring

/-- **Section 9.7, the size of the slope.** With `d = s_yy/s_xx` the size of the Deming slope is
the ratio of standard deviations `(s_yy/s_xx)^{1/2}`, whatever the covariance `s_xy ≠ 0`. A
correlation near 0 does not make it large. -/
theorem abs_demingSlope_varRatio {sxx syy sxy : ℝ} (hx : 0 < sxx) (h : sxy ≠ 0) :
    |demingSlope sxx syy sxy (syy / sxx)| = Real.sqrt (syy / sxx) := by
  rw [demingSlope_varRatio hx h, abs_mul, abs_div, abs_abs,
    div_self (abs_ne_zero.mpr h), one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

end ExperimentLib.KermanWangVaver
