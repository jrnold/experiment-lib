/-
Bohle, Marynych & Meiners (arXiv:2006.05786v1): the ranking experiment, Examples 2.1, 3.2, 3.6
and 3.8, in exact arithmetic.

* `alg0_tree_probs`, `alg1_tree_probs`, `ranking_rates` (**Example 2.1**): the arithmetic behind
  `μ₀ = (948, 4, 48)/1000` on `(0,0), (0,1), (1,0)`, `μ₁ = (91, 8, 1)/100`, `p₀ = 52/1000`,
  `p₁ = 9/100`, `m^η = 42/1000`. The branch probabilities are typed in from the paper's decision
  trees; no tree or law is formalized.
* `not_forall_mu0_pos_and_mu1_pos`: neither `mu0` nor `mu1` is positive at every point of
  `{0,1}²`, so the running example violates (A2) as printed.
* `ranking_drift_eq` (**Eq. (3.2)**): the drift is `−5√19/21`.
* `drift_ratios_eq_half` (**Example 3.6**): `(p₀ − p_θ)/m₀^η = 1/2 = (p₁ − p_θ)/m₁^η`.
* `picky_drift_ratios` (**Example 3.8**):
  `d_∞(p₀ − p_θ)/m₀^η = 349/896 > 223/842 = d_∞(p₁ − p_θ)/m₁^η`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace ExperimentLib
namespace BohleMarynychMeiners
namespace Ranking

/-- The products along Algorithm 0's decision tree (Figure 1): `48/1000` for buying good 1, `4/1000`
for good 2, and `948/1000` left for neither. Arithmetic on the printed branch probabilities. -/
theorem alg0_tree_probs :
    (95 / 100 : ℚ) * (5 / 100) + 5 / 100 * (20 / 100) * (5 / 100) = 48 / 1000 ∧
    (5 / 100 : ℚ) * (80 / 100) * (10 / 100) = 4 / 1000 ∧
    (1 : ℚ) - 48 / 1000 - 4 / 1000 = 948 / 1000 := by norm_num

/-- The products along Algorithm 1's decision tree (Figure 2): `1/100` for buying good 1, `8/100`
for good 2, and `91/100` left for neither. Arithmetic on the printed branch probabilities. -/
theorem alg1_tree_probs :
    (20 / 100 : ℚ) * (5 / 100) = 1 / 100 ∧ (80 / 100 : ℚ) * (10 / 100) = 8 / 100 ∧
    (1 : ℚ) - 1 / 100 - 8 / 100 = 91 / 100 := by norm_num

/-- **Example 2.1**, the arithmetic of the rates: `p₀ = 48/1000 + 4/1000 = 52/1000`,
`p₁ = 1/100 + 8/100 = 9/100`, `m^η = ½ · 8/100 + ½ · 4/1000 = 42/1000`. -/
theorem ranking_rates :
    (48 / 1000 + 4 / 1000 : ℚ) = 52 / 1000 ∧ (1 / 100 + 8 / 100 : ℚ) = 9 / 100 ∧
    (1 / 2 * (8 / 100) + 1 / 2 * (4 / 1000) : ℚ) = 42 / 1000 := by norm_num

/-- Example 2.1's `μ₀` on `{0,1}²` (indexed `(buys 1, buys 2)`). -/
def mu0 (ab : Bool × Bool) : ℚ :=
  match ab with
  | (false, false) => 948 / 1000
  | (false, true) => 4 / 1000
  | (true, false) => 48 / 1000
  | (true, true) => 0

/-- Example 2.1's `μ₁`. -/
def mu1 (ab : Bool × Bool) : ℚ :=
  match ab with
  | (false, false) => 91 / 100
  | (false, true) => 8 / 100
  | (true, false) => 1 / 100
  | (true, true) => 0

/-- **Example 2.1 against (A2)**: neither `mu0` nor `mu1` is positive at every point of `{0,1}²`
(both are defined as `0` at `(1,1)`), so (A2)'s positivity fails for the running example. -/
theorem not_forall_mu0_pos_and_mu1_pos : ¬ (∀ ab, 0 < mu0 ab) ∧ ¬ (∀ ab, 0 < mu1 ab) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (true, true); simp [mu0] at this
  · have := h (true, true); simp [mu1] at this

/-- **Eq. (3.2).** `(½ · (−38/1000) · ½)/((42/1000)√(19/400)) = −5√19/21`. -/
theorem ranking_drift_eq :
    (1 / 2 * (-38 / 1000) * (1 / 2) : ℝ) / (42 / 1000 * Real.sqrt (19 / 400))
      = -(Real.sqrt 19 * 5 / 21) := by
  have h400 : Real.sqrt (19 / 400) = Real.sqrt 19 / 20 := by
    rw [Real.sqrt_div (by norm_num), show (400 : ℝ) = 20 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h19 : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 19 := Real.sqrt_pos.2 (by norm_num)
  rw [h400]
  field_simp
  nlinarith [h19]

/-- **Example 3.6.** `(52/1000 − 1/20)/(4/1000) = 1/2 = (9/100 − 1/20)/(8/100)`. -/
theorem drift_ratios_eq_half :
    ((52 / 1000 - 1 / 20) / (4 / 1000) : ℚ) = 1 / 2 ∧
    ((9 / 100 - 1 / 20) / (8 / 100) : ℚ) = 1 / 2 := by norm_num

/-- **Example 3.8.** With picky customers: `p_θ = 0.99/20`, `p₀ = 0.99 · 52/1000 + 1/200`,
`p₁ = 0.99 · 9/100 + 1/200`, `m₀^η = 0.99 · 4/1000 + 1/200`, `m₁^η = 0.99 · 8/100 + 1/200`; then
`½(p₀ − p_θ)/m₀^η = 349/896 > 223/842 = ½(p₁ − p_θ)/m₁^η`. -/
theorem picky_drift_ratios :
    let pθ : ℚ := 99 / 100 * (1 / 20)
    let p₀ : ℚ := 99 / 100 * (52 / 1000) + 1 / 100 * (1 / 2)
    let p₁ : ℚ := 99 / 100 * (9 / 100) + 1 / 100 * (1 / 2)
    let m₀ : ℚ := 99 / 100 * (4 / 1000) + 1 / 100 * (1 / 2)
    let m₁ : ℚ := 99 / 100 * (8 / 100) + 1 / 100 * (1 / 2)
    1 / 2 * ((p₀ - pθ) / m₀) = 349 / 896 ∧ 1 / 2 * ((p₁ - pθ) / m₁) = 223 / 842 ∧
      (223 / 842 : ℚ) < 349 / 896 := by
  norm_num

end Ranking
end BohleMarynychMeiners
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.BohleMarynychMeiners.Ranking

@[deprecated (since := "2026-12-13")] alias ex21_mu0 := alg0_tree_probs
@[deprecated (since := "2026-12-13")] alias ex21_mu1 := alg1_tree_probs
@[deprecated (since := "2026-12-13")] alias ex21_rates := ranking_rates
@[deprecated (since := "2026-12-13")] alias ex21_violates_A2 := not_forall_mu0_pos_and_mu1_pos
@[deprecated (since := "2026-12-13")] alias eq_3_2 := ranking_drift_eq
@[deprecated (since := "2026-12-13")] alias ex36 := drift_ratios_eq_half
@[deprecated (since := "2026-12-13")] alias ex38_rates := picky_drift_ratios

end ExperimentLib.BohleMarynychMeiners.Ranking
