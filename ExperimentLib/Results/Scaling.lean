/-
The planning formula for how many clusters to use, and why only the size of the planned
spillover matters when picking `φ_max`.

**Optimal cluster size.** With `m = ∑ n_k²/n`, a cut share `b(m) = c·m^(−a)` and a
random-effects variance with design effect `1 + ρ(m − 1)`, the approximate MSE is

  `mseApprox m = φ² (c m^(−a))² + σ²/(n p(1−p)) · (1 + ρ(m − 1))`,

which is `objective A B V a m = A m^(−2a) + B m + V` with `A = φ²c²`, `B = σ²ρ/(n p(1−p))`
(`mseApprox_eq_objective`). For `A, B, a > 0`:
* `hasDerivAt_objective`, `deriv_objective_optSize`: the derivative vanishes at
  `m* = (2aA/B)^(1/(2a+1))` (`optSize`);
* `objective_optSize_le`: `m*` is a global minimizer on `m > 0`. The proof is weighted AM–GM
  (`one_add_two_mul_le`): with `t = m/m*`, `F(m) − F(m*) = A m*^(−2a) (t^(−2a) + 2a t − (1 + 2a))`;
* `mseApprox_optimal`: the same in the post's parameters;
* `optK_eq`: `K* = n/m* = (2aA/β)^(−1/(2a+1)) · n^(2a/(2a+1))` when `B = β/n`, so
  `optK_double`: doubling `n` multiplies `K*` by `2^(2a/(2a+1))`.

These are statements about the planning formula, not about the experiment: the design effect
`1 + ρ(m − 1)` is the random-effects approximation, exact only for equal cluster sizes.

**Planned spillover.** When the bias is linear in `φ` (`φ·β` for some `β`: `−u_n` for HT and
SNIPE at any `p`, scaled by the bias calibration, or the asymmetric form for treated-only
spillovers) and the variance doesn't depend on `φ` (the default; not with
`select(spillover_variance=True)`):
* `planMSE_neg`, `abs_planBias_neg`: `+x` and `−x` score the same MSE and `|bias|/SE`;
* `planMSE_le_of_abs_le`, `planMSE_le_max`: the worst MSE over `|φ| ≤ x`, or over any
  interval, is at an endpoint;
* `min_endpoint_le`: any criterion monotone in the bias (correct-sign power) is worst at an
  endpoint;
* `min_plus_minus`: if `β ≤ 0` (bias toward zero for `φ > 0`, as for HT with a positive
  effect), the worst of `±x` is `+x`.
-/
module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Set

namespace ExperimentLib.Scaling

/-! ## The optimal cluster size -/

/-- The planning objective `A m^(−2a) + B m + V`. -/
noncomputable def objective (A B V a m : ℝ) : ℝ := A * m ^ (-(2 * a)) + B * m + V

/-- The post's approximate MSE at size-weighted mean cluster size `m`:
squared bias `φ² b(m)²` with `b(m) = c m^(−a)`, plus the random-effects variance. -/
noncomputable def mseApprox (φ c a σ2 ρ n p m : ℝ) : ℝ :=
  φ ^ 2 * (c * m ^ (-a)) ^ 2 + σ2 / (n * p * (1 - p)) * (1 + ρ * (m - 1))

theorem mseApprox_eq_objective (φ c a σ2 ρ n p : ℝ) {m : ℝ} (hm : 0 < m) :
    mseApprox φ c a σ2 ρ n p m =
      objective (φ ^ 2 * c ^ 2) (σ2 * ρ / (n * p * (1 - p))) (σ2 * (1 - ρ) / (n * p * (1 - p)))
        a m := by
  have h : (m ^ (-a)) ^ 2 = m ^ (-(2 * a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    congr 1
    push_cast
    ring
  unfold mseApprox objective
  rw [mul_pow, h]
  ring

/-- The minimizer `m* = (2aA/B)^(1/(2a+1))`. -/
noncomputable def optSize (A B a : ℝ) : ℝ := (2 * a * A / B) ^ (1 / (2 * a + 1))

theorem hasDerivAt_objective (A B V a : ℝ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (objective A B V a) (A * (-(2 * a) * m ^ (-(2 * a) - 1)) + B) m := by
  have h1 := (Real.hasDerivAt_rpow_const (p := -(2 * a)) (Or.inl hm.ne')).const_mul A
  have h2 := (hasDerivAt_id' m).const_mul B
  have h := (h1.add h2).add_const V
  rw [mul_one] at h
  exact h

section optimum

variable {A B a : ℝ}

theorem optSize_pos (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) : 0 < optSize A B a :=
  Real.rpow_pos_of_pos (by positivity) _

theorem optSize_rpow (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    optSize A B a ^ (2 * a + 1) = 2 * a * A / B := by
  unfold optSize
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]

/-- The first-order condition: `B m* = 2a A m*^(−2a)`. -/
theorem stationary (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    B * optSize A B a = 2 * a * A * optSize A B a ^ (-(2 * a)) := by
  have hs := optSize_pos hA hB ha
  have hpow : optSize A B a ^ (-(2 * a)) = optSize A B a / optSize A B a ^ (2 * a + 1) := by
    rw [show -(2 * a) = 1 - (2 * a + 1) by ring, Real.rpow_sub hs, Real.rpow_one]
  rw [hpow, optSize_rpow hA hB ha]
  field_simp

/-- The derivative of the objective is zero at `m*`. -/
theorem deriv_objective_optSize (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) :
    A * (-(2 * a) * optSize A B a ^ (-(2 * a) - 1)) + B = 0 := by
  have hs := optSize_pos hA hB ha
  have hpow : optSize A B a ^ (-(2 * a) - 1) = optSize A B a ^ (-(2 * a)) / optSize A B a := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  have hst := stationary hA hB ha
  rw [hpow]
  field_simp
  linarith

/-- Weighted AM–GM: `1 + 2a ≤ t^(−2a) + 2a t` for `t > 0`. -/
theorem one_add_two_mul_le {t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    1 + 2 * a ≤ t ^ (-(2 * a)) + 2 * a * t := by
  have hq : 0 < 2 * a + 1 := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * a / (2 * a + 1))
    (w₂ := 1 / (2 * a + 1)) (p₁ := t) (p₂ := t ^ (-(2 * a))) (by positivity) (by positivity)
    ht.le (by positivity) (by field_simp)
  have hprod : t ^ (2 * a / (2 * a + 1)) * (t ^ (-(2 * a))) ^ (1 / (2 * a + 1)) = 1 := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have h0 : 2 * a / (2 * a + 1) + -(2 * a) * (1 / (2 * a + 1)) = 0 := by
      field_simp
      ring
    rw [h0, Real.rpow_zero]
  rw [hprod] at h
  have h2 := mul_le_mul_of_nonneg_left h hq.le
  have e : (2 * a + 1) * (2 * a / (2 * a + 1) * t + 1 / (2 * a + 1) * t ^ (-(2 * a)))
      = 2 * a * t + t ^ (-(2 * a)) := by
    field_simp
  linarith

/-- **`m*` minimizes the planning objective** over all `m > 0`. -/
theorem objective_optSize_le (V : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) {m : ℝ}
    (hm : 0 < m) : objective A B V a (optSize A B a) ≤ objective A B V a m := by
  set s := optSize A B a with hs_def
  have hs : 0 < s := optSize_pos hA hB ha
  have hst : B * s = 2 * a * A * s ^ (-(2 * a)) := stationary hA hB ha
  set t := m / s with ht_def
  have ht : 0 < t := div_pos hm hs
  have hmst : m = s * t := by rw [ht_def]; field_simp
  have hmpow : m ^ (-(2 * a)) = s ^ (-(2 * a)) * t ^ (-(2 * a)) := by
    rw [hmst, Real.mul_rpow hs.le ht.le]
  set u := s ^ (-(2 * a))
  have hu : 0 < u := Real.rpow_pos_of_pos hs _
  have hBm : B * m = 2 * a * A * u * t := by rw [hmst, ← mul_assoc, hst]
  have key := mul_le_mul_of_nonneg_left (one_add_two_mul_le ha ht) (by positivity : 0 ≤ A * u)
  unfold objective
  rw [hmpow, hBm, hst]
  nlinarith [key]

/-- **The optimum in the post's parameters**: `m* = (2a c²φ² · n p(1−p) / (ρσ²))^(1/(2a+1))`
minimizes `mseApprox` over `m > 0`. -/
theorem mseApprox_optimal {φ c σ2 ρ n p : ℝ} (hφ : φ ≠ 0) (hc : c ≠ 0) (ha : 0 < a)
    (hσ : 0 < σ2) (hρ : 0 < ρ) (hn : 0 < n) (hp0 : 0 < p) (hp1 : p < 1) {m : ℝ} (hm : 0 < m) :
    mseApprox φ c a σ2 ρ n p
        ((2 * a * c ^ 2 * φ ^ 2 * (n * p * (1 - p)) / (ρ * σ2)) ^ (1 / (2 * a + 1)))
      ≤ mseApprox φ c a σ2 ρ n p m := by
  have hq : 0 < 1 - p := by linarith
  have hA : 0 < φ ^ 2 * c ^ 2 := by positivity
  have hB : 0 < σ2 * ρ / (n * p * (1 - p)) := by positivity
  have hm' : (2 * a * c ^ 2 * φ ^ 2 * (n * p * (1 - p)) / (ρ * σ2)) ^ (1 / (2 * a + 1))
      = optSize (φ ^ 2 * c ^ 2) (σ2 * ρ / (n * p * (1 - p))) a := by
    unfold optSize
    congr 1
    field_simp
  rw [hm', mseApprox_eq_objective _ _ _ _ _ _ _ (optSize_pos hA hB ha),
    mseApprox_eq_objective _ _ _ _ _ _ _ hm]
  exact objective_optSize_le _ hA hB ha hm

end optimum

/-! ## How `K*` scales with `n` -/

/-- **`K* = n/m* = (2aA/β)^(−1/(2a+1)) · n^(2a/(2a+1))`** when the variance slope is
`B = β/n` (`β = σ²ρ/(p(1−p))`). -/
theorem optK_eq {A β a n : ℝ} (hA : 0 < A) (hβ : 0 < β) (ha : 0 < a) (hn : 0 < n) :
    n / optSize A (β / n) a
      = (2 * a * A / β) ^ (-(1 / (2 * a + 1))) * n ^ (2 * a / (2 * a + 1)) := by
  have hc : 0 < 2 * a * A / β := by positivity
  have hq : 0 < 2 * a + 1 := by linarith
  have hc' : 0 < (2 * a * A / β) ^ (1 / (2 * a + 1)) := Real.rpow_pos_of_pos hc _
  have hn' : 0 < n ^ (1 / (2 * a + 1)) := Real.rpow_pos_of_pos hn _
  have hexp : n ^ (2 * a / (2 * a + 1)) = n / n ^ (1 / (2 * a + 1)) := by
    rw [show 2 * a / (2 * a + 1) = 1 - 1 / (2 * a + 1) by field_simp; ring,
      Real.rpow_sub hn, Real.rpow_one]
  unfold optSize
  rw [show 2 * a * A / (β / n) = 2 * a * A / β * n by field_simp,
    Real.mul_rpow hc.le hn.le, Real.rpow_neg hc.le, hexp]
  field_simp

/-- **Doubling `n` multiplies `K*` by `2^(2a/(2a+1))`**, at a fixed cut-share curve, `φ`, `ρ`
and `σ`: about 2% at `a = 0.017`, 5% at `a = 0.042` and 29% at `a = 0.29`. -/
theorem optK_double {A β a n : ℝ} (hA : 0 < A) (hβ : 0 < β) (ha : 0 < a) (hn : 0 < n) :
    2 * n / optSize A (β / (2 * n)) a
      = 2 ^ (2 * a / (2 * a + 1)) * (n / optSize A (β / n) a) := by
  rw [optK_eq hA hβ ha (by positivity), optK_eq hA hβ ha hn,
    Real.mul_rpow (by norm_num) hn.le]
  ring

/-! ## Only the size of the planned spillover matters -/

/-- Planned MSE at spillover `φ` when the bias is `φ β` and the variance `V`. -/
def planMSE (β V φ : ℝ) : ℝ := (φ * β) ^ 2 + V

theorem planMSE_neg (β V φ : ℝ) : planMSE β V (-φ) = planMSE β V φ := by
  unfold planMSE
  ring

theorem abs_planBias_neg (β φ : ℝ) : |(-φ) * β| = |φ * β| := by
  rw [neg_mul, abs_neg]

/-- The worst MSE over `|φ| ≤ x` is at `φ = x` (equivalently `−x`). -/
theorem planMSE_le_of_abs_le (β V : ℝ) {φ x : ℝ} (h : |φ| ≤ x) :
    planMSE β V φ ≤ planMSE β V x := by
  unfold planMSE
  have hx : 0 ≤ x := le_trans (abs_nonneg φ) h
  have hsq : φ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs φ]
    exact pow_le_pow_left₀ (abs_nonneg φ) h 2
  nlinarith [sq_nonneg β]

theorem planMSE_abs (β V x : ℝ) : planMSE β V |x| = planMSE β V x := by
  unfold planMSE
  rw [mul_pow, mul_pow, sq_abs]

/-- The worst MSE over any interval of planned spillovers is at an endpoint. -/
theorem planMSE_le_max (β V : ℝ) {φ l u : ℝ} (h : φ ∈ Icc l u) :
    planMSE β V φ ≤ max (planMSE β V l) (planMSE β V u) := by
  have habs := abs_le_max_abs_abs h.1 h.2
  rcases le_total |l| |u| with hlu | hlu
  · rw [max_eq_right hlu] at habs
    have := planMSE_le_of_abs_le β V habs
    rw [planMSE_abs] at this
    exact le_max_of_le_right this
  · rw [max_eq_left hlu] at habs
    have := planMSE_le_of_abs_le β V habs
    rw [planMSE_abs] at this
    exact le_max_of_le_left this

/-- A criterion monotone in the bias (such as correct-sign power, which increases with the
bias when the effect is positive) is worst at an endpoint of the planned range. -/
theorem min_endpoint_le {g : ℝ → ℝ} (hg : Monotone g) (β : ℝ) {φ l u : ℝ} (h : φ ∈ Icc l u) :
    min (g (l * β)) (g (u * β)) ≤ g (φ * β) := by
  rcases le_total 0 β with hβ | hβ
  · exact min_le_of_left_le (hg (mul_le_mul_of_nonneg_right h.1 hβ))
  · exact min_le_of_right_le (hg (mul_le_mul_of_nonpos_right h.2 hβ))

/-- **Planning `+x` is planning `±x`** for a criterion monotone in the bias, when the bias
`φβ` has `β ≤ 0` (HT and SNIPE: `β = −u_n`, a positive effect). -/
theorem min_plus_minus {g : ℝ → ℝ} (hg : Monotone g) {β x : ℝ} (hβ : β ≤ 0) (hx : 0 ≤ x) :
    min (g (x * β)) (g ((-x) * β)) = g (x * β) := by
  apply min_eq_left
  apply hg
  nlinarith

end ExperimentLib.Scaling
