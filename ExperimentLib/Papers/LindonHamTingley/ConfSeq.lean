/-
Confidence sequences and the g-prior statistic of Lindon, Ham, Tingley & Bojinov
(arXiv:2210.08589v5), for one tested coefficient (`d = 1`).

* `bayesFactor_le_iff`, `bayesFactor_le_inv_iff` (**Corollary 4.3**, `d = 1`): the set
  `{δ : E^δ_n ≤ 1/α}` is `{δ : (δ - δ̂)² A_n ≤ ν s² (1 - c)}` with
  `c = (α² φ/(φ+m))^{1/(ν+1)}` and `A_n = (c - 1)m + m²/(φ+m)`.
* `gPriorBF_eq_bayesFactor` (**eq. (17)**, `d = 1`): `G_n` is the Bayes factor of Theorem 4.1
  with the data-dependent prior precision `Φ_n = (g/n) Z̃'Z̃`.
* `gPrior_cs_iff`, `gPrior_cs_all` (**eq. (18)**, `d = 1`): `G_n ≤ 1/α` iff `F_n ≤ R(g, n, α)`
  when `c > g/(n+g)`, and always otherwise (the delayed start).
* `log_bayesFactor_sub_gPriorBF_zero` (**Theorem 4.6**, exact part): at `ξ̂ = 0` the approximation
  error of `G_n` is exactly `-½ log(1 - x)` with `x = nR/((g+n)ω)`, which exceeds the paper's
  leading term `½x` by at least `x²/4`: the second-order log-determinant term that the printed error
  bound `O(R_n/n)` omits.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.ClosedForm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Real

namespace ExperimentLib
namespace LindonHamTingley

/-- The level `c = (α² φ/(φ+m))^{1/(ν+1)}` of Corollary 4.3 (`d = 1`). -/
noncomputable def csLevel (α φ m ν : ℝ) : ℝ := (α ^ 2 * φ / (φ + m)) ^ (1 / (ν + 1))

lemma bayesFactor_pos {φ m ν : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (ξ : ℝ) :
    0 < bayesFactor φ m ν ξ := by
  have hk := shrink_pos hφ hm
  unfold bayesFactor
  have hA1 : 0 < 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by positivity
  have hA0 : 0 < 1 + ξ ^ 2 * m / ν := by positivity
  have := rpow_pos_of_pos hA1 (-(ν + 1) / 2)
  have := rpow_pos_of_pos hA0 (-(ν + 1) / 2)
  have : 0 < √(φ / (φ + m)) := sqrt_pos.2 (by positivity)
  positivity

/-- `E ≤ 1/α` iff `c · (1 + ξ²m/ν) ≤ 1 + ξ²(m - m²/(φ+m))/ν`. -/
lemma bayesFactor_le_iff_level {φ m ν α : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν)
    (hα : 0 < α) (ξ : ℝ) :
    bayesFactor φ m ν ξ ≤ 1 / α ↔
      csLevel α φ m ν * (1 + ξ ^ 2 * m / ν) ≤ 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by
  have hk := shrink_pos hφ hm
  have hA1 : 0 < 1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν := by positivity
  have hA0 : 0 < 1 + ξ ^ 2 * m / ν := by positivity
  have hr : 0 < φ / (φ + m) := by positivity
  have hc : 0 < csLevel α φ m ν := rpow_pos_of_pos (by positivity) _
  rw [← log_le_log_iff (bayesFactor_pos hφ hm hν ξ) (by positivity),
    ← log_le_log_iff (by positivity) hA1, log_mul hc.ne' hA0.ne']
  unfold bayesFactor csLevel
  rw [log_div (by positivity) (rpow_pos_of_pos hA0 _).ne', log_mul (sqrt_pos.2 hr).ne'
    (rpow_pos_of_pos hA1 _).ne', log_sqrt hr.le, log_rpow hA1, log_rpow hA0,
    log_rpow (by positivity), one_div α, log_inv,
    show α ^ 2 * φ / (φ + m) = α ^ 2 * (φ / (φ + m)) by ring,
    log_mul (by positivity) hr.ne', log_pow]
  have hν1 : 0 < ν + 1 := by linarith
  constructor
  · intro h
    have : (2 * log α + log (φ / (φ + m))) ≤
        (ν + 1) * (log (1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) - log (1 + ξ ^ 2 * m / ν)) := by
      nlinarith
    have h2 : 1 / (ν + 1) * (↑2 * log α + log (φ / (φ + m))) ≤
        log (1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) - log (1 + ξ ^ 2 * m / ν) := by
      rw [one_div, inv_mul_le_iff₀ hν1]
      linarith
    push_cast at h2 ⊢
    linarith
  · intro h
    have h2 : 1 / (ν + 1) * (↑2 * log α + log (φ / (φ + m))) ≤
        log (1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) - log (1 + ξ ^ 2 * m / ν) := by
      push_cast at h ⊢
      linarith
    rw [one_div, inv_mul_le_iff₀ hν1] at h2
    nlinarith

/-- **Corollary 4.3, `d = 1`, in terms of `ξ`.** `E ≤ 1/α` iff
`ξ² ((c - 1)m + m²/(φ+m)) ≤ ν (1 - c)`. -/
theorem bayesFactor_le_iff {φ m ν α : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν) (hα : 0 < α)
    (ξ : ℝ) :
    bayesFactor φ m ν ξ ≤ 1 / α ↔
      ξ ^ 2 * ((csLevel α φ m ν - 1) * m + m * m / (φ + m)) ≤ ν * (1 - csLevel α φ m ν) := by
  rw [bayesFactor_le_iff_level hφ hm hν hα]
  have key : ν * ((1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) -
      csLevel α φ m ν * (1 + ξ ^ 2 * m / ν)) = ν * (1 - csLevel α φ m ν) -
        ξ ^ 2 * ((csLevel α φ m ν - 1) * m + m * m / (φ + m)) := by
    field_simp
    ring
  constructor
  · intro h
    have : 0 ≤ ν * ((1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) -
        csLevel α φ m ν * (1 + ξ ^ 2 * m / ν)) := mul_nonneg hν.le (by linarith)
    linarith
  · intro h
    have h' : 0 ≤ ν * ((1 + ξ ^ 2 * (m - m * m / (φ + m)) / ν) -
        csLevel α φ m ν * (1 + ξ ^ 2 * m / ν)) := by linarith
    have := (mul_nonneg_iff_of_pos_left hν).1 h'
    linarith

/-- **Corollary 4.3, `d = 1`.** With `ξ = (δ̂ - δ)/s`, the confidence set
`{δ : E^δ ≤ 1/α}` is `{δ : (δ - δ̂)² A ≤ ν s² (1 - c)}`. -/
theorem bayesFactor_le_inv_iff {φ m ν α s : ℝ} (hφ : 0 < φ) (hm : 0 < m) (hν : 0 < ν)
    (hα : 0 < α) (hs : 0 < s) (δh δ : ℝ) :
    bayesFactor φ m ν ((δh - δ) / s) ≤ 1 / α ↔
      (δ - δh) ^ 2 * ((csLevel α φ m ν - 1) * m + m * m / (φ + m)) ≤
        ν * s ^ 2 * (1 - csLevel α φ m ν) := by
  rw [bayesFactor_le_iff hφ hm hν hα, div_pow]
  have hs2 : 0 < s ^ 2 := by positivity
  set A := (csLevel α φ m ν - 1) * m + m * m / (φ + m)
  rw [show (δh - δ) ^ 2 / s ^ 2 * A = ((δ - δh) ^ 2 * A) / s ^ 2 by ring,
    div_le_iff₀ hs2]
  constructor <;> intro h <;> linarith

/-- **Eq. (17), `d = 1`**: `G_n = (g/(g+n))^{1/2} ((1 + (g/(g+n)) F/ν)/(1 + F/ν))^{-(ν+1)/2}`. -/
noncomputable def gPriorBF (g n ν F : ℝ) : ℝ :=
  (g / (g + n)) ^ ((1 : ℝ) / 2) * ((1 + g / (g + n) * F / ν) / (1 + F / ν)) ^ (-(ν + 1) / 2)

/-- **`G_n` is the Bayes factor with the g-prior** `Φ_n = (g/n) Z̃'Z̃` (`d = 1`, `F = ξ² m`). -/
theorem gPriorBF_eq_bayesFactor {g n m ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m)
    (hν : 0 < ν) (ξ : ℝ) :
    gPriorBF g n ν (ξ ^ 2 * m) = bayesFactor (g / n * m) m ν ξ := by
  have hφ : 0 < g / n * m := by positivity
  have hk := shrink_pos hφ hm
  have hA1 : 0 < 1 + ξ ^ 2 * (m - m * m / (g / n * m + m)) / ν := by positivity
  have hA0 : 0 < 1 + ξ ^ 2 * m / ν := by positivity
  unfold gPriorBF bayesFactor
  have h1 : 1 + g / (g + n) * (ξ ^ 2 * m) / ν = 1 + ξ ^ 2 * (m - m * m / (g / n * m + m)) / ν := by
    field_simp
    ring
  have h0 : 1 + ξ ^ 2 * m / ν = 1 + ξ ^ 2 * m / ν := rfl
  have hr : g / (g + n) = g / n * m / (g / n * m + m) := by
    field_simp
  rw [h1, div_rpow hA1.le hA0.le, ← sqrt_eq_rpow, hr]
  ring

/-- The radius `R(g, n, α)` of eq. (18) for `d = 1`. -/
noncomputable def radius (g n α ν : ℝ) : ℝ :=
  ν * (1 - (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1))) /
    max 0 ((α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) - g / (n + g))

lemma gPrior_level {g n m α ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m) :
    csLevel α (g / n * m) m ν = (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) := by
  unfold csLevel
  congr 1
  field_simp
  ring

/-- `G_n ≤ 1/α` iff `F (c - g/(n+g)) ≤ ν (1 - c)` (`d = 1`). -/
lemma gPriorBF_le_iff {g n m α ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m) (hν : 0 < ν)
    (hα : 0 < α) (ξ : ℝ) :
    gPriorBF g n ν (ξ ^ 2 * m) ≤ 1 / α ↔
      ξ ^ 2 * m * ((α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) - g / (n + g)) ≤
        ν * (1 - (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1))) := by
  rw [gPriorBF_eq_bayesFactor hg hn hm hν, bayesFactor_le_iff (by positivity) hm hν hα,
    gPrior_level hg hn hm]
  have : (((α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) - 1) * m + m * m / (g / n * m + m)) =
      m * ((α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) - g / (n + g)) := by
    field_simp
    ring
  rw [this, ← mul_assoc]

/-- **Eq. (18), `d = 1`**: when `c > g/(n+g)`, `G_n ≤ 1/α` iff `F_n ≤ R(g, n, α)`. -/
theorem gPrior_cs_iff {g n m α ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m) (hν : 0 < ν)
    (hα : 0 < α) (ξ : ℝ) (hc : g / (n + g) < (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1))) :
    gPriorBF g n ν (ξ ^ 2 * m) ≤ 1 / α ↔ ξ ^ 2 * m ≤ radius g n α ν := by
  rw [gPriorBF_le_iff hg hn hm hν hα, radius, max_eq_right (by linarith),
    le_div_iff₀ (by linarith)]

/-- **The delayed start of eq. (18)**: when `c ≤ g/(n+g)` the confidence set is the whole line. -/
theorem gPrior_cs_all {g n m α ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hm : 0 < m) (hν : 0 < ν)
    (hα : 0 < α) (hα1 : α ≤ 1) (ξ : ℝ)
    (hc : (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) ≤ g / (n + g)) :
    gPriorBF g n ν (ξ ^ 2 * m) ≤ 1 / α := by
  rw [gPriorBF_le_iff hg hn hm hν hα]
  have hle : (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) ≤ 1 := by
    refine rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg α, mul_le_mul_of_nonneg_left hα1 hα.le]
  have h1 : ξ ^ 2 * m * ((α ^ 2 * g / (n + g)) ^ (1 / (ν + 1)) - g / (n + g)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : 0 ≤ ν * (1 - (α ^ 2 * g / (n + g)) ^ (1 / (ν + 1))) :=
    mul_nonneg hν.le (by linarith)
  linarith

/-- `x + x²/2 ≤ -log(1 - x)` for `0 ≤ x < 1`. -/
lemma add_sq_half_le_neg_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x + x ^ 2 / 2 ≤ -log (1 - x) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; exact hx1)
  have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  norm_num [Finset.sum_range_succ] at this
  linarith

/-- **Theorem 4.6, exact part at `ξ̂ = 0`.** With `Φ = gω`, `Z̃'Z̃ = n(ω - R)` and `ξ̂ = 0`,
`log E_n - log G_n = -½ log(1 - x)` with `x = nR/((g+n)ω)`, and this exceeds `½x` by at least
`x²/4`. The paper's error bound keeps `½ Tr(Ω⁻¹R_n)` and claims the rest is `O(R_n/n)`; the
`x²/4` term is of order `R_n²`. -/
theorem log_bayesFactor_sub_gPriorBF_zero {g n ω R ν : ℝ} (hg : 0 < g) (hn : 0 < n) (hω : 0 < ω)
    (hR0 : 0 ≤ R)
    (hRω : R < ω) :
    log (bayesFactor (g * ω) (n * (ω - R)) ν 0) - log (gPriorBF g n ν 0) =
        -(1 / 2) * log (1 - n * R / ((g + n) * ω)) ∧
      1 / 2 * (n * R / ((g + n) * ω)) + (n * R / ((g + n) * ω)) ^ 2 / 4 ≤
        -(1 / 2) * log (1 - n * R / ((g + n) * ω)) := by
  have hm : 0 < n * (ω - R) := mul_pos hn (by linarith)
  have hx0 : 0 ≤ n * R / ((g + n) * ω) := by positivity
  have hx1 : n * R / ((g + n) * ω) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hE : bayesFactor (g * ω) (n * (ω - R)) ν 0 = √(g * ω / (g * ω + n * (ω - R))) := by
    unfold bayesFactor
    simp
  have hG : gPriorBF g n ν 0 = √(g / (g + n)) := by
    unfold gPriorBF
    rw [sqrt_eq_rpow]
    simp
  have hratio : g * ω / (g * ω + n * (ω - R)) = g / (g + n) / (1 - n * R / ((g + n) * ω)) := by
    have h1 : g * ω + n * (ω - R) ≠ 0 := (add_pos (mul_pos hg hω) hm).ne'
    have h2 : 1 - n * R / ((g + n) * ω) ≠ 0 := (by linarith : 0 < 1 - n * R / ((g + n) * ω)).ne'
    rw [eq_div_iff h2, div_mul_eq_mul_div, div_eq_div_iff h1 (by positivity)]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [hE, hG, hratio, log_sqrt (by positivity), log_sqrt (by positivity),
      log_div (by positivity) (by linarith)]
    ring
  · have := add_sq_half_le_neg_log hx0 hx1
    linarith

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias cor_4_3_closedForm := bayesFactor_le_inv_iff
@[deprecated (since := "2026-12-13")] alias thm_4_6_xi_zero := log_bayesFactor_sub_gPriorBF_zero

end ExperimentLib.LindonHamTingley
