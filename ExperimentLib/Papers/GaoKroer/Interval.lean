module

public import ExperimentLib.Economics.Market.Continuum.Fairness
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FinCases

/-!
# Linear values on an interval of items

## Main definitions

* `interval l h`: Lebesgue measure on `[l, h]`.

## Main results

* `setIntegral_linear`: the value of a subinterval (the "Eval" operation).
* `cut_formula`: the right endpoint of a subinterval of given value (the "Cut" operation), with the
  sign of the discriminant corrected.
* `example_one`: the integrals of Example 1, one of them corrected.

## References

* [gao2021infinite]
-/

open MeasureTheory Finset Filter ExperimentLib.Economics.Continuum

@[expose] public section

namespace ExperimentLib.GaoKroer

/-- [Lebesgue measure on `[l, h]`](goal). -/
noncomputable abbrev interval (l h : ℝ) : Measure ℝ := volume.restrict (Set.Icc l h)

/-- A property that holds almost everywhere on `[l, h]` holds somewhere in [each open
subinterval](hyp:hab,ha,hb). -/
theorem exists_mem_Ioo_of_ae {l h a b : ℝ} (hab : a < b) (ha : l ≤ a) (hb : b ≤ h) {P : ℝ → Prop}
    (hP : ∀ᵐ θ ∂interval l h, P θ) : ∃ θ ∈ Set.Ioo a b, P θ := by
  have h1 : ∀ᵐ θ ∂volume.restrict (Set.Ioo a b), P θ :=
    ae_restrict_of_ae_restrict_of_subset (show Set.Ioo a b ⊆ Set.Icc l h from
      fun θ hθ => ⟨ha.trans hθ.1.le, hθ.2.le.trans hb⟩) hP
  have : (ae (volume.restrict (Set.Ioo a b))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    simp [hab]
  exact ((ae_restrict_mem measurableSet_Ioo).and h1).exists

theorem integrable_linear (c d l h : ℝ) : Integrable (fun θ => c * θ + d) (interval l h) :=
  (by fun_prop : Continuous fun θ : ℝ => c * θ + d).integrableOn_Icc

/-- **Eval.** [The value of `[a, b]` to a buyer with values `c θ + d`](goal). -/
theorem setIntegral_linear {a b : ℝ} (hab : a ≤ b) (c d : ℝ) :
    ∫ θ in Set.Icc a b, (c * θ + d) = c / 2 * (b ^ 2 - a ^ 2) + d * (b - a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Cut.** For values `c θ + d` that are [nonnegative at `a` and at `b`](hyp:ha,hb) with
[`c ≠ 0`](hyp:hc), [a subinterval `[a, b]` of value `u` has
`b = (-d + √(d² + c (c a² + 2 d a + 2 u))) / c`](goal). The paper prints
`d² - c (c a² + 2 d a + 2 u)`. -/
theorem cut_formula {a b c d u : ℝ} (hc : c ≠ 0) (hb : 0 ≤ c * b + d)
    (hu : c / 2 * (b ^ 2 - a ^ 2) + d * (b - a) = u) :
    b = (-d + √(d ^ 2 + c * (c * a ^ 2 + 2 * d * a + 2 * u))) / c := by
  have : d ^ 2 + c * (c * a ^ 2 + 2 * d * a + 2 * u) = (c * b + d) ^ 2 := by
    rw [← hu]; ring
  rw [this, Real.sqrt_sq hb]
  field_simp
  ring

/-- The printed cut formula fails: [for `v = θ` on `[0, 1]`, `a = 0`, and `u = 1/2`, the cut is
`b = 1`, and the printed discriminant is negative, so the printed expression is not `1`](goal). -/
theorem cut_formula_printed_counterexample :
    (1 : ℝ) / 2 * (1 ^ 2 - 0 ^ 2) + 0 * (1 - 0) = 1 / 2 ∧
      (0 : ℝ) ^ 2 - 1 * (1 * 0 ^ 2 + 2 * 0 * 0 + 2 * (1 / 2)) < 0 ∧
      (1 : ℝ) ≠ (-0 + √(0 ^ 2 - 1 * (1 * 0 ^ 2 + 2 * 0 * 0 + 2 * (1 / 2)))) / 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Real.sqrt_eq_zero_of_nonpos (by norm_num)]
  norm_num

/-! ### Example 1 -/

theorem setIntegral_pow_add (a b : ℝ) (n k : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    ∫ θ in Set.Icc 0 q, (a * θ ^ n + b * θ ^ k) =
      a * (q ^ (n + 1) / (n + 1)) + b * (q ^ (k + 1) / (k + 1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hq,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp

/-- **Example 1, corrected.** With values `θ²`, [the left half is worth `1/24`, and the mixed
allocation `0.5 + 0.1 θ²` is worth `14/75`](goal). The paper prints `23/120`, which is the value of
`0.5 + 0.1 θ` (`example_one_printed`). -/
theorem example_one :
    ∫ θ in Set.Icc (0 : ℝ) (1 / 2), θ ^ 2 = 1 / 24 ∧
      pair (interval 0 1) (fun θ => θ ^ 2) (fun θ => 0.5 + 0.1 * θ ^ 2) = 14 / 75 := by
  constructor
  · have := setIntegral_pow_add 1 0 2 0 (q := 1 / 2) (by norm_num)
    simp only [one_mul, zero_mul, add_zero] at this
    rw [this]
    norm_num
  · have := setIntegral_pow_add 0.5 0.1 2 4 (q := 1) zero_le_one
    rw [pair, show (fun θ : ℝ => θ ^ 2 * (0.5 + 0.1 * θ ^ 2)) =
      fun θ => 0.5 * θ ^ 2 + 0.1 * θ ^ 4 by ext θ; ring, this]
    norm_num

/-- [The printed value `23/120` of Example 1 belongs to `0.5 + 0.1 θ`, and is not the value of
`0.5 + 0.1 θ²`](goal). -/
theorem example_one_printed :
    pair (interval 0 1) (fun θ => θ ^ 2) (fun θ => 0.5 + 0.1 * θ) = 23 / 120 ∧
      pair (interval 0 1) (fun θ => θ ^ 2) (fun θ => 0.5 + 0.1 * θ ^ 2) ≠ 23 / 120 := by
  constructor
  · have := setIntegral_pow_add 0.5 0.1 2 3 (q := 1) zero_le_one
    rw [pair, show (fun θ : ℝ => θ ^ 2 * (0.5 + 0.1 * θ)) =
      fun θ => 0.5 * θ ^ 2 + 0.1 * θ ^ 3 by ext θ; ring, this]
    norm_num
  · rw [example_one.2]
    norm_num

end ExperimentLib.GaoKroer
