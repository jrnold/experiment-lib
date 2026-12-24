/-
Berger & Hsu (1996), Appendix A.1: the equal-angle condition and equation (27).

On the semicircle `{V = v}`, `v² = (d − Δ)² + s²` with `s ≥ 0`, the construction of the new test
pairs a point with `d_u ≤ 0` with the point with `d_l ≥ 0` whose line through the origin makes the
same angle with the `s`-axis: `d_u/s_u = −d_l/s_l`. The paper prints the solution without the minus
sign.

* `printedDl_neg_and_not_equalAngle`: for `d_u < 0` the printed (27) is negative and fails the
  equal-angle condition.
* `equalAngle_neg_printedDl`: the printed quotient with a minus sign is the unique solution.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ExperimentLib
namespace BergerHsu

/-- The squared height `s² = v² − (d − Δ)²` of the point of `{V = v}` above `d`. -/
def arcHeightSq (Δ v d : ℝ) : ℝ := v ^ 2 - (d - Δ) ^ 2

/-- The displayed condition before (27): `d_u/√(v² − (d_u − Δ)²) = −d_l/√(v² − (d_l − Δ)²)`. -/
def EqualAngle (Δ v du dl : ℝ) : Prop :=
  du / √(arcHeightSq Δ v du) = -(dl / √(arcHeightSq Δ v dl))

/-- **Equation (27)** as printed: `d_l = d_u (v² − Δ²)/(v² + 2 d_u Δ − Δ²)`. -/
noncomputable def printedDl (Δ v du : ℝ) : ℝ :=
  du * (v ^ 2 - Δ ^ 2) / (v ^ 2 + 2 * du * Δ - Δ ^ 2)

lemma arc_num_pos {Δ v du : ℝ} (hΔ : 0 < Δ) (hdu : du ≤ 0) (hu : 0 < arcHeightSq Δ v du) :
    0 < v ^ 2 - Δ ^ 2 := by
  unfold arcHeightSq at hu
  nlinarith [mul_nonneg hΔ.le (neg_nonneg.2 hdu), sq_nonneg du]

lemma arc_den_pos {Δ v du : ℝ} (hu : 0 < arcHeightSq Δ v du) :
    0 < v ^ 2 + 2 * du * Δ - Δ ^ 2 := by
  unfold arcHeightSq at hu
  nlinarith [sq_nonneg du]

/-- **Equation (27) fails as printed.** For every point of the semicircle with `d_u < 0`, the
printed value is negative, although the text asks for `d_l ≥ 0`, and it does not satisfy the
displayed equal-angle condition. -/
theorem printedDl_neg_and_not_equalAngle {Δ v du : ℝ} (hΔ : 0 < Δ) (hdu : du < 0)
    (hu : 0 < arcHeightSq Δ v du) :
    printedDl Δ v du < 0 ∧ ¬ EqualAngle Δ v du (printedDl Δ v du) := by
  have hneg : printedDl Δ v du < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdu (arc_num_pos hΔ hdu.le hu)) (arc_den_pos hu)
  refine ⟨hneg, fun h => ?_⟩
  have h1 : du / √(arcHeightSq Δ v du) < 0 := div_neg_of_neg_of_pos hdu (Real.sqrt_pos.2 hu)
  have h2 : printedDl Δ v du / √(arcHeightSq Δ v (printedDl Δ v du)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _)
  unfold EqualAngle at h
  linarith

/-- **Equation (27), corrected.** For `d_u ≤ 0` on the semicircle, `d_l = −d_u (v² − Δ²)/(v² +
2 d_u Δ − Δ²)` is nonnegative, lies above the `d`-axis on the semicircle, satisfies the equal-angle
condition, and is the only point of the semicircle that does. -/
theorem equalAngle_neg_printedDl {Δ v du : ℝ} (hΔ : 0 < Δ) (hdu : du ≤ 0)
    (hu : 0 < arcHeightSq Δ v du) :
    (0 ≤ -printedDl Δ v du ∧ 0 < arcHeightSq Δ v (-printedDl Δ v du) ∧
      EqualAngle Δ v du (-printedDl Δ v du)) ∧
    ∀ dl, 0 < arcHeightSq Δ v dl → EqualAngle Δ v du dl → dl = -printedDl Δ v du := by
  have hK := arc_num_pos hΔ hdu hu
  have hD := arc_den_pos hu
  set K := v ^ 2 - Δ ^ 2 with hKdef
  set D := v ^ 2 + 2 * du * Δ - Δ ^ 2 with hDdef
  have ha : 0 < √(arcHeightSq Δ v du) := Real.sqrt_pos.2 hu
  have ha2 : √(arcHeightSq Δ v du) ^ 2 = arcHeightSq Δ v du := Real.sq_sqrt hu.le
  have hsD : arcHeightSq Δ v du = D - du ^ 2 := by rw [hDdef]; unfold arcHeightSq; ring
  have hDK : D = K + 2 * du * Δ := by rw [hDdef, hKdef]; ring
  have hlam : 0 < K / D := div_pos hK hD
  have hval : -printedDl Δ v du = -du * (K / D) := by
    unfold printedDl; rw [← hKdef, ← hDdef]; ring
  have hh : ∀ d, arcHeightSq Δ v d = K + 2 * d * Δ - d ^ 2 := fun d => by
    rw [hKdef]; unfold arcHeightSq; ring
  have hscale : arcHeightSq Δ v (-printedDl Δ v du) = (K / D) ^ 2 * arcHeightSq Δ v du := by
    rw [hval, hh, hsD]
    have : (K / D) * D = K := div_mul_cancel₀ _ hD.ne'
    have h2 : 2 * du * Δ = D - K := by rw [hDK]; ring
    linear_combination (-(K / D) - 1) * this - (K / D) * h2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hval]; exact mul_nonneg (neg_nonneg.2 hdu) hlam.le
  · rw [hscale]; positivity
  · unfold EqualAngle
    rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le, hval]
    field_simp
  · intro dl hl h
    unfold EqualAngle at h
    have hb : 0 < √(arcHeightSq Δ v dl) := Real.sqrt_pos.2 hl
    have hb2 : √(arcHeightSq Δ v dl) ^ 2 = arcHeightSq Δ v dl := Real.sq_sqrt hl.le
    set a := √(arcHeightSq Δ v du)
    set b := √(arcHeightSq Δ v dl)
    -- the two points are proportional, with factor `m = b / a`
    obtain ⟨m, hm⟩ : ∃ m, m = b / a := ⟨_, rfl⟩
    have hmpos : 0 < m := hm ▸ div_pos hb ha
    have hbm : b = m * a := by rw [hm]; field_simp
    have hdl : dl = -du * m := by
      rw [hm]; field_simp at h ⊢; linarith
    have h0 : (m + 1) * (D * m - K) = 0 := by
      have e1 : m ^ 2 * (D - du ^ 2) = K + 2 * dl * Δ - dl ^ 2 := by
        rw [← hsD, ← ha2, ← hh, ← hb2, hbm]; ring
      rw [hdl] at e1
      linear_combination e1 + m * hDK
    have hmK : D * m = K := by
      rcases mul_eq_zero.1 h0 with h' | h' <;> linarith
    rw [hval, hdl, ← hmK]
    field_simp

end BergerHsu
end ExperimentLib
