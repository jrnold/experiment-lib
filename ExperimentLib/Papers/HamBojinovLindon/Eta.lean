/-
Appendix F of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4): choosing `η`.

The squared width at time `t` with unit variances is proportional to
`f(x) = ((tx + 1)/(t²x)) log((tx + 1)/α²)` with `x = η²`.

* `hasDerivAt_etaObj`: the printed derivative `f'(x) = −log((tx + 1)/α²)/(t²x²) + 1/(tx)` is
  right.
* `etaObj_crit_iff`: `f'(x) = 0` iff `(tx + 1)e^{−(tx+1)} = α²e^{−1}`.
* `etaObj_lambertW_isMin`: for `0 < α < 1`, `x* = (−W_{−1}(−α²e^{−1}) − 1)/t` is positive, solves
  `f'(x*) = 0`, and is the unique minimizer of `f` on `x > 0`. `W_{−1}` is PaperLib's
  `Real.lambertWNeg`.
* `etaObj_deriv_at_printed`: the paper prints `−α² exp(1) = −(tx + 1) exp(−(tx + 1))` and the
  argument `W_{−1}(−α² exp(1))`. At any solution of the printed equation, `f'(x) = −2/(t²x²)`,
  which is never zero. `etaObj_printed_witness`: for `α = √(2e^{−3}) < 1`, `t = x = 1` solves the
  printed equation and `f'(1) = −2`. The validity of the confidence sequences does not depend on
  `η`, so only the recommended `η` is off.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

@[expose] public section

open Real

namespace ExperimentLib
namespace HamBojinovLindon

/-- Appendix F's objective `f(x) = ((tx + 1)/(t²x)) log((tx + 1)/α²)`. -/
noncomputable def etaObj (t α x : ℝ) : ℝ :=
  (t * x + 1) / (t ^ 2 * x) * Real.log ((t * x + 1) / α ^ 2)

/-- The derivative printed in Appendix F. -/
noncomputable def etaObjDeriv (t α x : ℝ) : ℝ :=
  -(1 / (t ^ 2 * x ^ 2)) * Real.log ((t * x + 1) / α ^ 2) + 1 / (t * x)

/-- **The printed derivative is right.** -/
theorem hasDerivAt_etaObj {t α x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (etaObj t α) (etaObjDeriv t α x) x := by
  have hu : 0 < t * x + 1 := by positivity
  have h1 : HasDerivAt (fun y => (t * y + 1) / (t ^ 2 * y))
      ((t * 1 * (t ^ 2 * x) - (t * x + 1) * (t ^ 2 * 1)) / (t ^ 2 * x) ^ 2) x :=
    (((hasDerivAt_id' x).const_mul t).add_const 1).div ((hasDerivAt_id' x).const_mul (t ^ 2))
      (by positivity)
  have h2 : HasDerivAt (fun y => Real.log ((t * y + 1) / α ^ 2))
      ((t * 1 / α ^ 2) / ((t * x + 1) / α ^ 2)) x :=
    ((((hasDerivAt_id' x).const_mul t).add_const 1).div_const (α ^ 2)).log (by positivity)
  have h := h1.mul h2
  unfold etaObj etaObjDeriv
  convert h using 1
  field_simp
  ring

/-- **The critical point.** `f'(x) = 0` iff `(tx + 1)e^{−(tx+1)} = α²e^{−1}`. -/
theorem etaObj_crit_iff {t α x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : 0 < x) :
    etaObjDeriv t α x = 0 ↔ (t * x + 1) * Real.exp (-(t * x + 1)) = α ^ 2 * Real.exp (-1) := by
  have hu : 0 < t * x + 1 := by positivity
  have hα2 : 0 < α ^ 2 := by positivity
  have e1 : etaObjDeriv t α x =
      (t * x - Real.log ((t * x + 1) / α ^ 2)) / (t ^ 2 * x ^ 2) := by
    unfold etaObjDeriv
    field_simp
    ring
  rw [e1, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]
  constructor
  · intro h
    have hexp : Real.exp (t * x) = (t * x + 1) / α ^ 2 := by
      have := Real.exp_log (show 0 < (t * x + 1) / α ^ 2 by positivity)
      rw [← h] at this
      exact this
    have hu' : t * x + 1 = α ^ 2 * Real.exp (t * x) := by
      rw [hexp]
      field_simp
    calc (t * x + 1) * Real.exp (-(t * x + 1))
        = α ^ 2 * Real.exp (t * x) * Real.exp (-(t * x + 1)) := by rw [← hu']
      _ = α ^ 2 * Real.exp (-1) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  · intro h
    have hexp : (t * x + 1) / α ^ 2 = Real.exp (t * x) := by
      have h2 : t * x + 1 = α ^ 2 * Real.exp (-1) * Real.exp (t * x + 1) := by
        rw [← h, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have e : Real.exp (-1) * Real.exp (t * x + 1) = Real.exp (t * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h2, mul_assoc, e]
      field_simp
    rw [hexp, Real.log_exp]

lemma etaObjDeriv_eq {t α x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    etaObjDeriv t α x = (t * x - Real.log ((t * x + 1) / α ^ 2)) / (t ^ 2 * x ^ 2) := by
  unfold etaObjDeriv
  field_simp
  ring

/-- `tx − log((tx + 1)/α²)`, which has the sign of `f'`, is strictly increasing on `x > 0`. -/
lemma etaObj_sign_strictMono {t α x y : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : 0 < x) (hxy : x < y) :
    t * x - Real.log ((t * x + 1) / α ^ 2) < t * y - Real.log ((t * y + 1) / α ^ 2) := by
  have hu : 0 < t * x + 1 := by positivity
  have hv : 0 < t * y + 1 := by have := hx.trans hxy; positivity
  have hα2 : α ^ 2 ≠ 0 := by positivity
  rw [Real.log_div hu.ne' hα2, Real.log_div hv.ne' hα2]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at h1
  have h2 : (t * y + 1) / (t * x + 1) - 1 < t * y - t * x := by
    have hd : 0 < t * y - t * x := by nlinarith
    rw [div_sub_one hu.ne', div_lt_iff₀ hu]
    nlinarith [mul_pos hd (mul_pos ht hx)]
  linarith

/-- **Appendix F corrected.** For `0 < α < 1`, `x* = (−W_{−1}(−α²e^{−1}) − 1)/t` is positive, is a
critical point of `f`, and is the unique minimizer of `f` on `x > 0`. The width-minimizing choice
at time `t` is `η = √x*`. -/
theorem etaObj_lambertW_isMin {t α : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (-Real.lambertWNeg (-(α ^ 2 * Real.exp (-1))) - 1) / t ∧
    etaObjDeriv t α ((-Real.lambertWNeg (-(α ^ 2 * Real.exp (-1))) - 1) / t) = 0 ∧
    ∀ x, 0 < x → x ≠ (-Real.lambertWNeg (-(α ^ 2 * Real.exp (-1))) - 1) / t →
      etaObj t α ((-Real.lambertWNeg (-(α ^ 2 * Real.exp (-1))) - 1) / t) < etaObj t α x := by
  have he := Real.exp_pos (-1)
  have hα2 : α ^ 2 < 1 := by nlinarith
  have hz1 : -Real.exp (-1) < -(α ^ 2 * Real.exp (-1)) := by nlinarith
  have hz2 : -(α ^ 2 * Real.exp (-1)) < 0 := by have := pow_pos hα0 2; nlinarith
  have hw := Real.lambertWNeg_lt_neg_one hz1 hz2
  have hwe := (Real.lambertWNeg_eq_iff hz1.le hz2 hw.le).1 rfl
  set w := Real.lambertWNeg (-(α ^ 2 * Real.exp (-1)))
  set x₀ := (-w - 1) / t with hx₀
  have hx₀pos : 0 < x₀ := div_pos (by linarith) ht
  have hu : t * x₀ + 1 = -w := by rw [hx₀]; field_simp; ring
  have hcrit : etaObjDeriv t α x₀ = 0 := by
    rw [etaObj_crit_iff ht hα0 hx₀pos, hu, neg_neg]
    linarith
  have hsign : t * x₀ - Real.log ((t * x₀ + 1) / α ^ 2) = 0 := by
    rw [etaObjDeriv_eq ht hx₀pos, div_eq_zero_iff] at hcrit
    exact hcrit.resolve_right (by positivity)
  refine ⟨hx₀pos, hcrit, fun x hx hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (etaObj t α) (Set.Icc x x₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y hy =>
        (hasDerivAt_etaObj ht hα0 (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
        fun y hy => ?_
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hx.trans hy.1
      rw [(hasDerivAt_etaObj ht hα0 hy0).deriv, etaObjDeriv_eq ht hy0]
      exact div_neg_of_neg_of_pos
        (by linarith [etaObj_sign_strictMono ht hα0 hy0 hy.2]) (by positivity)
    exact hanti (Set.left_mem_Icc.2 hlt.le) (Set.right_mem_Icc.2 hlt.le) hlt
  · have hmono : StrictMonoOn (etaObj t α) (Set.Icc x₀ x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy =>
        (hasDerivAt_etaObj ht hα0 (hx₀pos.trans_le hy.1)).continuousAt.continuousWithinAt)
        fun y hy => ?_
      rw [interior_Icc] at hy
      have hy0 : 0 < y := hx₀pos.trans hy.1
      rw [(hasDerivAt_etaObj ht hα0 hy0).deriv, etaObjDeriv_eq ht hy0]
      exact div_pos (by linarith [etaObj_sign_strictMono ht hα0 hx₀pos hy.1]) (by positivity)
    exact hmono (Set.left_mem_Icc.2 hgt.le) (Set.right_mem_Icc.2 hgt.le) hgt

/-- **The printed equation has no critical point.** If `(tx + 1)e^{−(tx+1)} = α²e` (Appendix F
as printed), then `f'(x) = −2/(t²x²) ≠ 0`. -/
theorem etaObj_deriv_at_printed {t α x : ℝ} (ht : 0 < t) (hα : 0 < α) (hx : 0 < x)
    (h : (t * x + 1) * Real.exp (-(t * x + 1)) = α ^ 2 * Real.exp 1) :
    etaObjDeriv t α x = -(2 / (t ^ 2 * x ^ 2)) := by
  have hα2 : 0 < α ^ 2 := by positivity
  have hlog : Real.log ((t * x + 1) / α ^ 2) = t * x + 2 := by
    have h2 : t * x + 1 = α ^ 2 * Real.exp 1 * Real.exp (t * x + 1) := by
      rw [← h, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e : Real.exp 1 * Real.exp (t * x + 1) = Real.exp (t * x + 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : (t * x + 1) / α ^ 2 = Real.exp (t * x + 2) := by
      rw [h2, mul_assoc, e]
      field_simp
    rw [h3, Real.log_exp]
  unfold etaObjDeriv
  rw [hlog]
  field_simp
  ring

/-- Non-vacuity: for `α = √(2e^{−3}) ∈ (0, 1)`, `t = x = 1` solves the printed equation, and
there `f'(1) = −2`. -/
theorem etaObj_printed_witness :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (1 * 1 + 1) * Real.exp (-(1 * 1 + 1)) = α ^ 2 * Real.exp 1 ∧
      etaObjDeriv 1 α 1 = -2 := by
  set α := √(2 * Real.exp (-3)) with hαdef
  have hpos : 0 < 2 * Real.exp (-3) := by positivity
  have hα : 0 < α := Real.sqrt_pos.2 hpos
  have hα2 : α ^ 2 = 2 * Real.exp (-3) := Real.sq_sqrt hpos.le
  have hlt : 2 * Real.exp (-3) < 1 := by
    have h3 := Real.add_one_le_exp 3
    have : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
    rw [this]
    have h4 : 0 < Real.exp 3 := Real.exp_pos 3
    rw [← div_eq_mul_inv, div_lt_one h4]
    linarith
  have heq : (1 * 1 + 1) * Real.exp (-(1 * 1 + 1)) = α ^ 2 * Real.exp 1 := by
    rw [hα2, mul_assoc, ← Real.exp_add]
    norm_num
  refine ⟨α, hα, ?_, heq, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hpos.le hlt
  · rw [etaObj_deriv_at_printed one_pos hα one_pos heq]
    norm_num

end HamBojinovLindon
end ExperimentLib
