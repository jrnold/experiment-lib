/-
Deng, Lu & Chen (arXiv:1602.05549v1): the normal-mean Bayes factors of Sections 3 and 6 and the
two-sample reduction of Appendix A.

* `eq_bf1` (**Eq. (bf1)**): for `x̄ ~ N(μ, 1/N)`, `H₀ : μ = 0` against `H₁ : μ = δ`,
  `BF = exp(N δ(2x̄ − δ)/2)`.
* `bf1_boundary` (**Eq. (boundary)**, Bayesian line, corrected): for `δ > 0`,
  `BF > K ⇔ √N x̄ > (δ/2)√N + log K/(δ√N)`. The rule is one-sided; the printed `|√N x̄|`
  (`bf1_boundary_abs_false`) would reject `H₀` for large negative `x̄`, where `BF → 0`.
* `bfComp_eq` (**Eq. (composite)**): with `μ ~ N(0, s²)` under `H₁`,
  `N(x̄; 0, s² + 1/N)/N(x̄; 0, 1/N) = exp(z² a/(2(1 + a)))/√(1 + a)`, `a = N s²`, `z = √N x̄`.
  `bfComp_boundary`: `BF > K ⇔ z² > (1 + a)/a · (2 log K + log(1 + a))`, the exact boundary behind
  Section 6. `bfComp_threshold_bounds`: for `K ≥ 1` and `a ≥ 1` that threshold lies between
  `log a` and `2(2 log K + log 2 + log a)`, so it is of order `log n` in `z²` (`√log n` in `|z|`),
  as Section 6 says. No limit statement is proved.
* `z_formula` (**Eq. (zformula)**, corrected): with `Δ = δσ`, `Z = Δ/√(σ²/N_E) = δ√N_E`. The
  printed `Z = δ/√(σ²/N_E)` equals `Z/σ` (`z_formula_printed`), wrong unless `σ = 1`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Real

namespace ExperimentLib
namespace DengLuChen

/-- The [normal density](goal) `N(x; 0, v)`. -/
noncomputable def gauss (x v : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * Real.pi * v)

/-- **Eq. (bf1).** `exp(−(x̄ − δ)²/(2/N))/exp(−x̄²/(2/N)) = exp(N δ(2x̄ − δ)/2)`. -/
theorem eq_bf1 (N x δ : ℝ) (hN : N ≠ 0) :
    Real.exp (-(x - δ) ^ 2 / (2 / N)) / Real.exp (-x ^ 2 / (2 / N))
      = Real.exp (N / 2 * δ * (2 * x - δ)) := by
  rw [← Real.exp_sub]; congr 1; field_simp; ring

/-- **Eq. (boundary)**, Bayesian line, for `δ > 0`: `BF > K` iff
`√N x̄ > (δ/2)√N + log K/(δ√N)`. -/
theorem bf1_boundary {N x δ K : ℝ} (hN : 0 < N) (hδ : 0 < δ) (hK : 0 < K) :
    K < Real.exp (N / 2 * δ * (2 * x - δ))
      ↔ δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N) < Real.sqrt N * x := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  rw [← Real.log_lt_iff_lt_exp hK]
  have hds : 0 < δ * Real.sqrt N := mul_pos hδ hs
  rw [← sub_pos, ← sub_pos (b := δ / 2 * Real.sqrt N + _)]
  have : Real.sqrt N * x - (δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N))
      = (N / 2 * δ * (2 * x - δ) - Real.log K) / (δ * Real.sqrt N) := by
    field_simp
    have hN2 : N = Real.sqrt N * Real.sqrt N := hss.symm
    set r := Real.sqrt N
    rw [hN2]; ring
  rw [this, div_pos_iff_of_pos_right hds]

/-- **Eq. (boundary)**: the printed two-sided form `|√N x̄| > (δ/2)√N + log K/(δ√N)` does not give
`BF > K`: with `N = δ = K = 1` and `x̄ = −1` it holds while `BF = e^{−3/2} < 1`. -/
theorem bf1_boundary_abs_false :
    ∃ N x δ K : ℝ, 0 < N ∧ 0 < δ ∧ 0 < K ∧
      δ / 2 * Real.sqrt N + Real.log K / (δ * Real.sqrt N) < |Real.sqrt N * x| ∧
      Real.exp (N / 2 * δ * (2 * x - δ)) < K := by
  refine ⟨1, -1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_⟩
  · simp; norm_num
  · rw [Real.exp_lt_one_iff]; norm_num

/-- **Eq. (composite).** With `a = N s²`:
`N(x̄; 0, s² + 1/N)/N(x̄; 0, 1/N) = exp(N x̄² a/(2(1 + a)))/√(1 + a)`. -/
theorem bfComp_eq {N s2 x : ℝ} (hN : 0 < N) (hs : 0 ≤ s2) :
    gauss x (s2 + 1 / N) / gauss x (1 / N)
      = Real.exp (N * x ^ 2 * (N * s2) / (2 * (1 + N * s2))) / Real.sqrt (1 + N * s2) := by
  have ha : 0 < 1 + N * s2 := by positivity
  have hv1 : 0 < s2 + 1 / N := by positivity
  have hp : 0 < Real.pi := Real.pi_pos
  unfold gauss
  have hsq1 : 0 < Real.sqrt (2 * Real.pi * (s2 + 1 / N)) := Real.sqrt_pos.2 (by positivity)
  have hsq0 : 0 < Real.sqrt (2 * Real.pi * (1 / N)) := Real.sqrt_pos.2 (by positivity)
  have hsqa : 0 < Real.sqrt (1 + N * s2) := Real.sqrt_pos.2 ha
  -- the square-root factor
  have hroot : Real.sqrt (2 * Real.pi * (s2 + 1 / N))
      = Real.sqrt (2 * Real.pi * (1 / N)) * Real.sqrt (1 + N * s2) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  -- the exponent
  have hexp : Real.exp (-x ^ 2 / (2 * (s2 + 1 / N))) / Real.exp (-x ^ 2 / (2 * (1 / N)))
      = Real.exp (N * x ^ 2 * (N * s2) / (2 * (1 + N * s2))) := by
    rw [← Real.exp_sub]; congr 1; field_simp; ring
  rw [hroot, ← hexp]
  field_simp

/-- **Section 6.** With `a = N s² > 0` and `z² = N x̄²`, `BF > K` iff
`z² > (1 + a)/a · (2 log K + log(1 + a))`. -/
theorem bfComp_boundary {a z2 K : ℝ} (ha : 0 < a) (hK : 0 < K) :
    K < Real.exp (z2 * a / (2 * (1 + a))) / Real.sqrt (1 + a)
      ↔ (1 + a) / a * (2 * Real.log K + Real.log (1 + a)) < z2 := by
  have h1a : 0 < 1 + a := by linarith
  have hsq : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.2 h1a
  rw [lt_div_iff₀ hsq, ← Real.log_lt_iff_lt_exp (mul_pos hK hsq),
    Real.log_mul hK.ne' hsq.ne', Real.log_sqrt h1a.le]
  have hc : 0 < (1 + a) / a := div_pos h1a ha
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (show 0 < 2 * ((1 + a) / a) by positivity)
    have e : 2 * ((1 + a) / a) * (z2 * a / (2 * (1 + a))) = z2 := by field_simp
    rw [e] at this; linarith
  · intro h
    have := mul_lt_mul_of_pos_left h (show 0 < a / (2 * (1 + a)) by positivity)
    have e1 : a / (2 * (1 + a)) * z2 = z2 * a / (2 * (1 + a)) := by ring
    have e2 : a / (2 * (1 + a)) * ((1 + a) / a * (2 * Real.log K + Real.log (1 + a)))
        = Real.log K + Real.log (1 + a) / 2 := by field_simp
    rw [e1, e2] at this; exact this

/-- **Section 6, order of the composite boundary.** For `K ≥ 1` and `a = N s² ≥ 1`, the threshold
on `z²` in `bfComp_boundary` lies between `log a` and `2(2 log K + log 2 + log a)`. Since
`log a = log N + log s²`, the boundary is of order `log N` in `z²`, that is `√log N` in `|z|`. -/
theorem bfComp_threshold_bounds {a K : ℝ} (ha : 1 ≤ a) (hK : 1 ≤ K) :
    Real.log a ≤ (1 + a) / a * (2 * Real.log K + Real.log (1 + a)) ∧
    (1 + a) / a * (2 * Real.log K + Real.log (1 + a))
      ≤ 2 * (2 * Real.log K + Real.log 2 + Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hl1 : Real.log a ≤ Real.log (1 + a) := Real.log_le_log ha0 (by linarith)
  have hl2 : Real.log (1 + a) ≤ Real.log 2 + Real.log a := by
    rw [← Real.log_mul (by norm_num) ha0.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hX : 0 ≤ 2 * Real.log K + Real.log (1 + a) := by linarith
  have hc1 : 1 ≤ (1 + a) / a := by rw [le_div_iff₀ ha0]; linarith
  have hc2 : (1 + a) / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
  constructor
  · calc Real.log a ≤ 1 * (2 * Real.log K + Real.log (1 + a)) := by linarith
      _ ≤ (1 + a) / a * (2 * Real.log K + Real.log (1 + a)) :=
        mul_le_mul_of_nonneg_right hc1 hX
  · calc (1 + a) / a * (2 * Real.log K + Real.log (1 + a))
        ≤ 2 * (2 * Real.log K + Real.log (1 + a)) := mul_le_mul_of_nonneg_right hc2 hX
      _ ≤ 2 * (2 * Real.log K + Real.log 2 + Real.log a) := by linarith

/-- **Eq. (zformula), corrected.** With `Δ = δσ`, `σ, N_E > 0`: `Δ/√(σ²/N_E) = δ√N_E`. -/
theorem z_formula {δ σ NE : ℝ} (hσ : 0 < σ) (hN : 0 < NE) :
    δ * σ / Real.sqrt (σ ^ 2 / NE) = δ * Real.sqrt NE := by
  have hsN : 0 < Real.sqrt NE := Real.sqrt_pos.2 hN
  rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  field_simp

/-- **Eq. (zformula)** as printed, `δ/√(σ²/N_E)`, is `Z/σ`, not `Z`. -/
theorem z_formula_printed {δ σ NE : ℝ} (hσ : 0 < σ) (hN : 0 < NE) :
    δ / Real.sqrt (σ ^ 2 / NE) = (δ * σ / Real.sqrt (σ ^ 2 / NE)) / σ := by
  field_simp

/-- **Eq. (zformula)**: the printed form differs from `Z` at `δ = 1`, `σ = 2`, `N_E = 1`. -/
theorem z_formula_counterexample :
    (1 : ℝ) / Real.sqrt (2 ^ 2 / 1) ≠ 1 * 2 / Real.sqrt (2 ^ 2 / 1) := by
  rw [div_one, Real.sqrt_sq (by norm_num)]; norm_num

end DengLuChen
end ExperimentLib
