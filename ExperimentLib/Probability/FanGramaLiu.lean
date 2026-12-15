module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Fan, Grama and Liu's exponential inequality

The inequality `exp(lκ + κ²ψ(l)) ≤ 1 + lκ` of [fan2015], with `ψ(l) = l + log(1 − l)`, and a
two-point bound derived from it. It drives the exact confidence sequences of [ham2022].

## Main definitions

* `fanPsi l = l + log(1 − l)`, which is `≤ 0` on `[0, 1)` (`fanPsi_nonpos`).

## Main results

* `fan_inequality`: `exp(lκ + κ²ψ(l)) ≤ 1 + lκ` for `κ ≥ −1` and `l ∈ [0, 1)`. Proof:
  `G(l) = log(1 + lκ) − lκ − κ²ψ(l)` has `G(0) = 0` and
  `G'(l) = l²κ²(1 + κ)/((1 − l)(1 + lκ)) ≥ 0`.
* `fan_two_point`: for a two-point variable taking `x₁` with probability `p` and `x₀` otherwise,
  both `≥ −m`, with mean `τ = p x₁ + (1 − p) x₀`,
  `p e^{l(x₁ − τ)/m + ψ x₁²/m²} + (1 − p) e^{l(x₀ − τ)/m + ψ x₀²/m²} ≤ 1`.
  [ham2022] use it as the conditional step of Theorem C.1, with `x₁ = Y(1)/p` and
  `x₀ = −Y(0)/(1−p)`.

## Implementation notes

Moved from `Papers/HamBojinovLindon/Fan.lean`. PaperLib's `fanGramaLiuHoeffdingBound`
(`Probability/LargeDeviations/HoeffdingSupermartingale.lean`) is a different result (a
Hoeffding-type maximal bound), so this inequality is not upstream.

## References

* [fan2015]
* [ham2022]
-/

@[expose] public section

open Real Set

namespace ExperimentLib
namespace Probability

/-- `ψ(l) = l + log(1 − l)`, the multiplier of `κ²` in Fan's inequality. -/
noncomputable def fanPsi (l : ℝ) : ℝ := l + Real.log (1 - l)

lemma fanPsi_nonpos {l : ℝ} (hl1 : l < 1) : fanPsi l ≤ 0 := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - l)
  unfold fanPsi
  linarith

lemma fanPsi_zero : fanPsi 0 = 0 := by simp [fanPsi]

/-- The derivative of `G(l) = log(1 + lκ) − lκ − κ²(l + log(1 − l))` on `[0, 1)`. -/
lemma hasDerivAt_fanGap {κ x : ℝ} (h1 : 0 < 1 + x * κ) (h2 : 0 < 1 - x) :
    HasDerivAt (fun y => Real.log (1 + y * κ) - y * κ - κ ^ 2 * (y + Real.log (1 - y)))
      (x ^ 2 * κ ^ 2 * (1 + κ) / ((1 - x) * (1 + x * κ))) x := by
  have hd1 : HasDerivAt (fun y => Real.log (1 + y * κ)) (1 * κ / (1 + x * κ)) x :=
    (((hasDerivAt_id' x).mul_const κ).const_add 1).log h1.ne'
  have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x :=
    ((hasDerivAt_id' x).const_sub 1).log h2.ne'
  have hd := (hd1.sub ((hasDerivAt_id' x).mul_const κ)).sub
    (((hasDerivAt_id' x).add hd2).const_mul (κ ^ 2))
  convert hd using 1
  field_simp
  ring

/-- **Fan's inequality** (Fan, Grama and Liu 2015): `exp(lκ + κ²(l + log(1 − l))) ≤ 1 + lκ` for
`κ ≥ −1` and `0 ≤ l < 1`. -/
theorem fan_inequality {κ l : ℝ} (hκ : -1 ≤ κ) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    Real.exp (l * κ + κ ^ 2 * fanPsi l) ≤ 1 + l * κ := by
  have hpos : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 < 1 + x * κ := fun x hx0 hx1 => by nlinarith
  set G : ℝ → ℝ := fun y => Real.log (1 + y * κ) - y * κ - κ ^ 2 * (y + Real.log (1 - y))
    with hG
  have hderiv : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt G (x ^ 2 * κ ^ 2 * (1 + κ) / ((1 - x) * (1 + x * κ))) x := fun x hx =>
    hasDerivAt_fanGap (hpos x hx.1 hx.2) (by linarith [hx.2])
  have hmono : MonotoneOn G (Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (f' := fun x => x ^ 2 * κ ^ 2 * (1 + κ) / ((1 - x) * (1 + x * κ)))
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx
      exact (hderiv x (Ioo_subset_Ico_self hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 := hpos x hx.1.le hx.2
      have h2 : 0 < 1 - x := by linarith [hx.2]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith))
        (mul_pos h2 h1).le
  have hG0 : G 0 = 0 := by simp [hG]
  have hGl : 0 ≤ G l := hG0 ▸ hmono ⟨le_rfl, by norm_num⟩ ⟨hl0, hl1⟩ hl0
  have hid : l * κ + κ ^ 2 * fanPsi l = Real.log (1 + l * κ) - G l := by
    simp only [hG, fanPsi]
    ring
  have h1 := hpos l hl0 hl1
  rw [hid, Real.exp_sub, Real.exp_log h1]
  exact div_le_self h1.le (Real.one_le_exp hGl)

/-- **Two-point Fan bound.** If a variable takes `x₁` with probability `p` and `x₀` otherwise,
`x₁, x₀ ≥ −m`, and `τ = p x₁ + (1 − p) x₀` is its mean, then for `0 ≤ l < 1`
`p exp(l(x₁ − τ)/m + ψ(l)x₁²/m²) + (1 − p) exp(l(x₀ − τ)/m + ψ(l)x₀²/m²) ≤ 1`. -/
theorem fan_two_point {p m x1 x0 l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm : 0 < m)
    (h1 : -m ≤ x1) (h0 : -m ≤ x0) (hl0 : 0 ≤ l) (hl1 : l < 1) :
    p * Real.exp (l * (x1 - (p * x1 + (1 - p) * x0)) / m + fanPsi l * x1 ^ 2 / m ^ 2) +
      (1 - p) * Real.exp (l * (x0 - (p * x1 + (1 - p) * x0)) / m + fanPsi l * x0 ^ 2 / m ^ 2)
      ≤ 1 := by
  set τ := p * x1 + (1 - p) * x0 with hτ
  have hk1 : -1 ≤ x1 / m := by rw [le_div_iff₀ hm]; linarith
  have hk0 : -1 ≤ x0 / m := by rw [le_div_iff₀ hm]; linarith
  have e1 : l * (x1 - τ) / m + fanPsi l * x1 ^ 2 / m ^ 2 =
      -(l * τ / m) + (l * (x1 / m) + (x1 / m) ^ 2 * fanPsi l) := by
    field_simp
    ring
  have e0 : l * (x0 - τ) / m + fanPsi l * x0 ^ 2 / m ^ 2 =
      -(l * τ / m) + (l * (x0 / m) + (x0 / m) ^ 2 * fanPsi l) := by
    field_simp
    ring
  rw [e1, e0, Real.exp_add (-(l * τ / m)), Real.exp_add (-(l * τ / m))]
  have f1 := fan_inequality hk1 hl0 hl1
  have f0 := fan_inequality hk0 hl0 hl1
  have hE : 0 < Real.exp (-(l * τ / m)) := Real.exp_pos _
  calc p * (Real.exp (-(l * τ / m)) * Real.exp (l * (x1 / m) + (x1 / m) ^ 2 * fanPsi l)) +
        (1 - p) * (Real.exp (-(l * τ / m)) * Real.exp (l * (x0 / m) + (x0 / m) ^ 2 * fanPsi l))
      ≤ p * (Real.exp (-(l * τ / m)) * (1 + l * (x1 / m))) +
        (1 - p) * (Real.exp (-(l * τ / m)) * (1 + l * (x0 / m))) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hE.le) hp0)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f0 hE.le) (by linarith))
    _ = Real.exp (-(l * τ / m)) * (l * τ / m + 1) := by
        rw [hτ]
        field_simp
        ring
    _ ≤ Real.exp (-(l * τ / m)) * Real.exp (l * τ / m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hE.le
    _ = 1 := by rw [← Real.exp_add]; simp

end Probability
end ExperimentLib


/-! ### Deprecated names from the former `Foundations/` folder -/

namespace ExperimentLib.Foundations.Probability

@[deprecated (since := "2026-12-13")]
alias fanPsi := ExperimentLib.Probability.fanPsi
@[deprecated (since := "2026-12-13")]
alias fanPsi_nonpos := ExperimentLib.Probability.fanPsi_nonpos
@[deprecated (since := "2026-12-13")]
alias fanPsi_zero := ExperimentLib.Probability.fanPsi_zero
@[deprecated (since := "2026-12-13")]
alias hasDerivAt_fanGap := ExperimentLib.Probability.hasDerivAt_fanGap
@[deprecated (since := "2026-12-13")]
alias fan_inequality := ExperimentLib.Probability.fan_inequality
@[deprecated (since := "2026-12-13")]
alias fan_two_point := ExperimentLib.Probability.fan_two_point

end ExperimentLib.Foundations.Probability
