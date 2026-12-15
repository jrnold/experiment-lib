module

public import ExperimentLib.Papers.Wald1945.Model
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Wald (1945): the binomial and normal examples

The exact computations behind Wald's binomial and normal examples ([wald1945] §3.5, §4.2,
§4.4, §5.2, §5.4 and §6.1).

## Main results

* `bernoulli_lintegral_exp`, `bernoulli_lintegral_exp_one`: the moment generating function of
  the binomial `z`, and its root `h = 1` under `H₀` (the hypothesis of `oc_identity`).
* `bernoulliLLR_pos_iff`: for `p₁ > p₀`, `z > 0` exactly on a success, so the overshoot over
  `log A` is at most `log(p₁/p₀)` and the undershoot below `log B` at most `log(q₀/q₁)`
  ((4.15), (4.16)).
* `binomial_reject_iff`, `binomial_accept_iff`: Wald's acceptance and rejection numbers,
  (5.6)–(5.10).
* `binomial_oc_param`: the parametric form (5.13) of the binomial OC curve.
* `doubleDichotomy_lt_half_iff`, `doubleDichotomy_eq_half_iff`: the reduction of the double
  dichotomy to a binomial test of `p = 1/2` ((5.17), (5.18)).
* `integral_exp_normalLLR`: the moment generating function of the normal `z` ((3.56)).
* `integral_exp_normalLLR_root`: its root `h = (θ₁ + θ₀ - 2θ)/(θ₁ - θ₀)` ((3.57), (5.37)).
* `normal_mgf_root`: for normal `z`, `E e^{hz} = 1` at `h = -2 E z / var z` ((4.39)).
* `twoPoint_ratio_eq`, `twoPoint_ratio_lt_iff`: the `k = 1` case of Wald's §6.1 test, the
  ratio `exp(-n d²/2) cosh(d S)` and its strict monotonicity in `|S|` ((6.15), (6.12)).

## References

* [wald1945]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExperimentLib
namespace Wald1945

/-! ### Binomial -/

/-- The binomial moment generating function: `∫⁻ e^{t z} d(bernoulli p) = p e^{t z(1)} +
(1 - p) e^{t z(0)}` (the function `φ(t)` of §3.5). -/
theorem bernoulli_lintegral_exp (p t : ℝ) (z : Bool → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * z x)) ∂bernoulli p =
      ENNReal.ofReal p * ENNReal.ofReal (Real.exp (t * z true)) +
        ENNReal.ofReal (1 - p) * ENNReal.ofReal (Real.exp (t * z false)) := by
  rw [bernoulli, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  rfl

/-- `φ(1) = 1` under `H₀`: `p₀ · (p₁/p₀) + q₀ · (q₁/q₀) = 1`, so `h = 1` is the nonzero root
of `φ(h) = 1` when the true law is `H₀` (and `h = -1` under `H₁`, by symmetry). -/
theorem bernoulli_lintegral_exp_one {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (1 * bernoulliLLR p₀ p₁ x)) ∂bernoulli p₀ = 1 := by
  rw [bernoulli_lintegral_exp]
  simp only [one_mul, bernoulliLLR]
  rw [Real.exp_log (div_pos h1 h0), Real.exp_log (div_pos (by linarith) (by linarith)),
    ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by linarith),
    mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ (by linarith : (1 - p₀) ≠ 0),
    ← ENNReal.ofReal_add h1.le (by linarith)]
  simp

/-- `φ(-1) = 1` under `H₁`. -/
theorem bernoulli_lintegral_exp_neg_one {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h0' : p₀ < 1) (h1 : 0 < p₁)
    (h1' : p₁ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-1 * bernoulliLLR p₀ p₁ x)) ∂bernoulli p₁ = 1 := by
  rw [bernoulli_lintegral_exp]
  simp only [neg_one_mul, bernoulliLLR, Real.exp_neg]
  rw [Real.exp_log (div_pos h1 h0), Real.exp_log (div_pos (by linarith) (by linarith)),
    inv_div, inv_div, ← ENNReal.ofReal_mul h1.le, ← ENNReal.ofReal_mul (by linarith),
    mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ (by linarith : (1 - p₁) ≠ 0),
    ← ENNReal.ofReal_add h0.le (by linarith)]
  simp

/-- (4.15), (4.16): for `p₀ < p₁`, `z > 0` exactly on a success, where `z = log(p₁/p₀)`;
otherwise `z = log(q₁/q₀) < 0`. Hence `ξ = log(p₁/p₀)` and `ξ' = log(q₁/q₀)`. -/
theorem bernoulliLLR_pos_iff {p₀ p₁ : ℝ} (h0 : 0 < p₀) (h01 : p₀ < p₁) (h1' : p₁ < 1)
    (x : Bool) : 0 < bernoulliLLR p₀ p₁ x ↔ x = true := by
  cases x
  · simp only [bernoulliLLR, Bool.false_eq_true, iff_false, not_lt]
    exact (Real.log_nonpos (div_nonneg (by linarith) (by linarith))
      ((div_le_one (by linarith)).2 (by linarith)))
  · simp only [bernoulliLLR, iff_true]
    exact Real.log_pos ((one_lt_div h0).2 h01)

/-- **Wald's rejection numbers** (5.6), (5.10): with `g₁ = log(p₁/p₀) > 0` and
`g₂ = log(q₀/q₁) > 0`, `d g₁ - (m - d) g₂ ≥ log A` iff `d ≥ log A/(g₁+g₂) + m g₂/(g₁+g₂)`. -/
theorem binomial_reject_iff {g₁ g₂ c d m : ℝ} (hg : 0 < g₁ + g₂) :
    c ≤ d * g₁ - (m - d) * g₂ ↔ c / (g₁ + g₂) + m * g₂ / (g₁ + g₂) ≤ d := by
  rw [← add_div, div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- **Wald's acceptance numbers** (5.7), (5.9): `d g₁ - (m - d) g₂ ≤ log B` iff
`d ≤ log B/(g₁+g₂) + m g₂/(g₁+g₂)`. -/
theorem binomial_accept_iff {g₁ g₂ c d m : ℝ} (hg : 0 < g₁ + g₂) :
    d * g₁ - (m - d) * g₂ ≤ c ↔ d ≤ c / (g₁ + g₂) + m * g₂ / (g₁ + g₂) := by
  rw [← add_div, le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- **(5.12), (5.13)**: Wald's parametrization of the binomial OC curve. With
`δ = (p₁/p₀)^h ≠ η = (q₁/q₀)^h`, the value `p = (1 - η)/(δ - η)` solves
`p δ + (1 - p) η = 1`, so `h` is the nonzero root of (5.12) at this `p`. -/
theorem binomial_oc_param {δ η : ℝ} (h : δ ≠ η) :
    (1 - η) / (δ - η) * δ + (1 - (1 - η) / (δ - η)) * η = 1 := by
  have : δ - η ≠ 0 := sub_ne_zero.2 h
  field_simp
  ring

/-- **(5.17), (5.18)**: for the double dichotomy, the conditional probability of the pair
`(0, 1)` given a discordant pair is `p = (1-p₁)p₂ / (p₁(1-p₂) + (1-p₁)p₂)`; `p < 1/2` exactly
when `p₁ > p₂`. -/
theorem doubleDichotomy_lt_half_iff {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h1' : p₁ < 1) (h2 : 0 < p₂)
    (h2' : p₂ < 1) :
    (1 - p₁) * p₂ / (p₁ * (1 - p₂) + (1 - p₁) * p₂) < 1 / 2 ↔ p₂ < p₁ := by
  have hd : 0 < p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
    have := mul_pos h1 (sub_pos.2 h2'); nlinarith [mul_pos (sub_pos.2 h1') h2]
  rw [div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith

/-- **(5.17)**: `p = 1/2` exactly when `p₁ = p₂`. -/
theorem doubleDichotomy_eq_half_iff {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h1' : p₁ < 1) (h2 : 0 < p₂)
    (h2' : p₂ < 1) :
    (1 - p₁) * p₂ / (p₁ * (1 - p₂) + (1 - p₁) * p₂) = 1 / 2 ↔ p₁ = p₂ := by
  have hd : 0 < p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
    have := mul_pos h1 (sub_pos.2 h2'); nlinarith [mul_pos (sub_pos.2 h1') h2]
  rw [div_eq_iff hd.ne']
  constructor <;> intro h <;> linarith

/-! ### Normal -/

/-- The normal log-likelihood ratio of `N(θ₁, v)` against `N(θ₀, v)`. -/
noncomputable def normalLLR (θ₀ θ₁ v : ℝ) (x : ℝ) : ℝ :=
  ((θ₁ - θ₀) * x - (θ₁ ^ 2 - θ₀ ^ 2) / 2) / v

/-- **(3.56)**: the moment generating function of the normal `z` under `N(θ, v)`. -/
theorem integral_exp_normalLLR (θ θ₀ θ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    ∫ x, Real.exp (t * normalLLR θ₀ θ₁ v x) ∂gaussianReal θ v =
      Real.exp (t * ((θ₁ - θ₀) * θ - (θ₁ ^ 2 - θ₀ ^ 2) / 2) / v +
        t ^ 2 * (θ₁ - θ₀) ^ 2 / (2 * v)) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  set s := t * (θ₁ - θ₀) / v
  have hpt : ∀ x, Real.exp (t * normalLLR θ₀ θ₁ v x) =
      Real.exp (-(t * (θ₁ ^ 2 - θ₀ ^ 2) / (2 * v))) * Real.exp (s * x) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    simp only [normalLLR, s]
    field_simp
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := θ) (v := v)) s
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  congr 1
  simp only [s]
  field_simp
  ring

/-- **(3.57), (5.37)**: under `N(θ, v)` the nonzero root of `E e^{hz} = 1` is
`h = (θ₁ + θ₀ - 2θ)/(θ₁ - θ₀)`. -/
theorem integral_exp_normalLLR_root (θ θ₀ θ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hθ : θ₀ ≠ θ₁) :
    ∫ x, Real.exp ((θ₁ + θ₀ - 2 * θ) / (θ₁ - θ₀) * normalLLR θ₀ θ₁ v x) ∂gaussianReal θ v =
      1 := by
  rw [integral_exp_normalLLR θ θ₀ θ₁ hv, ← Real.exp_zero]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hd : θ₁ - θ₀ ≠ 0 := sub_ne_zero.2 hθ.symm
  congr 1
  field_simp
  ring

/-- **(4.39)**: if `z ~ N(μ, v)` with `v ≠ 0`, `E e^{hz} = 1` at `h = -2μ/v`. -/
theorem normal_mgf_root (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    mgf id (gaussianReal μ v) (-2 * μ / v) = 1 := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [mgf_id_gaussianReal]
  simp only
  rw [show μ * (-2 * μ / v) + v * (-2 * μ / v) ^ 2 / 2 = 0 by field_simp; ring, Real.exp_zero]

/-! ### §6.1, one coordinate -/

/-- **(6.15)**: with `n` observations, `S = ∑ xᵢ` and `Q = ∑ xᵢ²`, the ratio of the
two-point mixture `½[N(d,1)ⁿ + N(-d,1)ⁿ]` to `N(0,1)ⁿ` is `exp(-n d²/2) cosh(d S)`. -/
theorem twoPoint_ratio_eq (n d S Q : ℝ) :
    (Real.exp (-(Q - 2 * d * S + n * d ^ 2) / 2) + Real.exp (-(Q + 2 * d * S + n * d ^ 2) / 2)) /
        (2 * Real.exp (-Q / 2)) = Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S) := by
  rw [Real.cosh_eq, div_eq_iff (by positivity)]
  have e1 : Real.exp (-(Q - 2 * d * S + n * d ^ 2) / 2) =
      Real.exp (-(n * d ^ 2) / 2) * Real.exp (d * S) * Real.exp (-Q / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(Q + 2 * d * S + n * d ^ 2) / 2) =
      Real.exp (-(n * d ^ 2) / 2) * Real.exp (-(d * S)) * Real.exp (-Q / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  ring

/-- **(6.12)** for `k = 1`: the ratio (6.15) is strictly increasing in `|S|` when `d ≠ 0`. -/
theorem twoPoint_ratio_lt_iff {n d S S' : ℝ} (hd : d ≠ 0) :
    Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S) <
        Real.exp (-(n * d ^ 2) / 2) * Real.cosh (d * S') ↔ |S| < |S'| := by
  rw [mul_lt_mul_iff_right₀ (Real.exp_pos _), Real.cosh_lt_cosh, abs_mul, abs_mul,
    mul_lt_mul_iff_right₀ (abs_pos.2 hd)]

end Wald1945
end ExperimentLib
