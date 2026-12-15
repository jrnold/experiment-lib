/-
Berger & Hsu (1996), Section 4.2: the threshold `α* = 1 − F(3π/4)` of the new test.

The angle `B` has density `f(b) ∝ sin(b)^(r−1)` on `(0, π)`, so
`α*(r) = ∫_{3π/4}^π sin^(r−1) / ∫_0^π sin^(r−1)`. The paper says, citing Brown, Hwang and Munk
(1995, Table 1), that `α = 0.05 > α*` when `r ≥ 4`.

* `alphaStar_four`: `α*(4) = 1/2 − 5√2/16 ≈ 0.058`, and `alphaStar_four_gt` shows it exceeds
  `0.05`, so the claim fails at `r = 4`.
* `alphaStar_five`: `α*(5) = 1/4 − 2/(3π) ≈ 0.038 < 0.05` (`alphaStar_five_lt`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Real

namespace ExperimentLib
namespace BergerHsu

/-- `α*(r) = 1 − F(3π/4)`, with `F` the distribution function of the density `∝ sin(b)^(r−1)` on
`(0, π)`. -/
noncomputable def alphaStar (r : ℕ) : ℝ :=
  (∫ x in (3 * π / 4)..π, sin x ^ (r - 1)) / ∫ x in (0 : ℝ)..π, sin x ^ (r - 1)

lemma sin_three_pi_div_four : sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]

lemma cos_three_pi_div_four : cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]

/-- `α*(4) = 1/2 − 5√2/16`. -/
theorem alphaStar_four : alphaStar 4 = 1 / 2 - 5 * √2 / 16 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (-(√2 / 2)) ^ 3 = -(√2 / 4) := by
    rw [Odd.neg_pow (by decide), div_pow, pow_succ, h2]; ring
  rw [alphaStar, show (4 : ℕ) - 1 = 3 from rfl, integral_sin_pow_three, integral_sin_pow_three,
    cos_three_pi_div_four, cos_pi, cos_zero, h3]
  ring

/-- `α*(4) > 0.05`: the paper's "if `r ≥ 4` then `α = 0.05 > α*`" fails at `r = 4`. -/
theorem alphaStar_four_gt : (1 : ℝ) / 20 < alphaStar 4 := by
  rw [alphaStar_four]
  have h : √2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- `α*(5) = 1/4 − 2/(3π)`. -/
theorem alphaStar_five : alphaStar 5 = 1 / 4 - 2 / (3 * π) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hπ : 0 < π := pi_pos
  have h4 : ∫ x in (3 * π / 4)..π, sin x ^ 4 = -1 / 4 + 3 * π / 32 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_sin_pow, integral_sin_sq, sin_three_pi_div_four,
      cos_three_pi_div_four, sin_pi, cos_pi]
    have h3 : (√2 / 2) ^ (2 + 1) = √2 / 4 := by
      rw [show 2 + 1 = 3 from rfl, div_pow, pow_succ, h2]; ring
    rw [h3]
    have : √2 / 4 * -(√2 / 2) = -1 / 4 := by nlinarith
    have h5 : √2 / 2 * -(√2 / 2) = -1 / 2 := by nlinarith
    push_cast
    rw [this, h5]
    ring
  have h0 : ∫ x in (0 : ℝ)..π, sin x ^ 4 = 3 * π / 8 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, integral_sin_pow, integral_sin_sq]
    simp
    ring
  simp only [alphaStar, show (5 : ℕ) - 1 = 4 from rfl, h4, h0]
  field_simp
  ring

/-- `α*(5) < 0.05`. -/
theorem alphaStar_five_lt : alphaStar 5 < 1 / 20 := by
  rw [alphaStar_five]
  have hπ : π < 3.15 := pi_lt_d2
  have hπ0 : 0 < π := pi_pos
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
  nlinarith

end BergerHsu
end ExperimentLib
