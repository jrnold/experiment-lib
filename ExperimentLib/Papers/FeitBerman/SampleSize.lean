/-
Closed-form algebra of Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests"
(arXiv:1811.00457v2), Sections 3–4 and Appendices A and C: the symmetric expected profit, the
profit-maximizing sample size, its regret, the regret of hypothesis-test sample sizes, the
relative-regret corollary and the incumbent/challenger sample sizes.

Notation. `info σ s n = σ⁴ n/(n σ² + s²)` is the prior variance of an arm's posterior mean after
`n` test units (`σ⁴/(σ² + s²/n)` for `n > 0`, and `0` at `n = 0`). By Proposition A.1
(`Gaussian.lean`) the roll stage earns `μ + √(info n₁ + info n₂) φ(0)` per customer under
symmetric priors, so the total expected profit is `profitSym`. The sample sizes are real numbers,
as in the paper (a continuous relaxation).

* `rollGainPrinted_lt`: the paper's Eq. (9) is the roll-stage gain only when `n₁ = n₂`; for
  `n₁ ≠ n₂` it is strictly below `√(info n₁ + info n₂)/√(2π)`, the gain of the posterior-mean rule
  (`RollStage.lean` states this about expected profit, and that Eq. (9) is the gain of "pick the
  winner").
* `profitSym_le_avg`, `profitSym_le_nStar`: Proposition A.2 in full. Equalizing the arms never
  lowers profit (the step "because the priors are symmetric, the optimal sample sizes will be
  equal" that the paper asserts), and `n* = n₁* = n₂*` of Eq. (10) is the global maximizer over
  `n₁, n₂ ≥ 0`, `n₁ + n₂ ≤ N`, not only a root of the first-order condition.
* `nStar_foc`, `nStar_le`, `six_nStar_lt`: `4n*²σ² + 6n*s² = Ns²`, `n* ≤ √N s/(2σ)` and the
  sharper `6 n* < N` (the test never uses a third of the population).
* `regret_eq`, `regret_nStar_le`: Eq. (14) and the bound `3 s √N/√π`, for every `N > 0` (the
  appendix proof assumes `N > 4 s²/σ²`).
* `regret_gt`, `regret_HT_gt`, `regret_FPC_gt`: Proposition A.4 part 3, the `Ω(N)` regret of the
  hypothesis-test sample size, with and without the finite-population correction.
* `corA5_no_max`: Corollary A.5 fails at `μ = 0`: the relative regret is below 1, tends to 1 as
  `σ → 0`, and has no maximizer (`Optimality.lean` proves the corollary for `μ > 0`).
* `incumbent_*`: Proposition C.1 (incumbent/challenger): the printed sample sizes solve both
  first-order conditions, `n₂* − n₁* = (c² − 1)s²/(c² σ₁²)`, `n₂* > 0`, and the threshold for
  `n₁* > 0` (optimality is in `Optimality.lean`).
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace ExperimentLib
namespace FeitBerman

open Real

noncomputable section

/-! ### The symmetric profit -/

/-- Prior variance of an arm's posterior mean after `n` test units, `σ⁴/(σ² + s²/n)`, written
`σ⁴ n/(n σ² + s²)` so that it is `0` at `n = 0`. -/
def info (σ s n : ℝ) : ℝ := σ ^ 4 * n / (n * σ ^ 2 + s ^ 2)

lemma info_eq {σ s n : ℝ} (hs : 0 < s) (hn : 0 < n) :
    info σ s n = σ ^ 4 / (σ ^ 2 + s ^ 2 / n) := by
  unfold info
  have h1 : 0 < n * σ ^ 2 + s ^ 2 := by positivity
  have h2 : 0 < σ ^ 2 + s ^ 2 / n := by positivity
  rw [div_eq_div_iff h1.ne' h2.ne']
  field_simp

lemma info_nonneg (σ s : ℝ) {n : ℝ} (hn : 0 ≤ n) : 0 ≤ info σ s n := by
  unfold info; positivity

/-- Total expected profit of a symmetric test & roll (Eqs. (7) and (9) with Proposition A.1):
`N μ + (N − n₁ − n₂) √(info n₁ + info n₂) φ(0)`, with `φ(0) = 1/√(2π)`. -/
def profitSym (μ σ s N n₁ n₂ : ℝ) : ℝ :=
  N * μ + (N - n₁ - n₂) * √(info σ s n₁ + info σ s n₂) / √(2 * π)

/-- The roll-stage gain per customer as printed in Eq. (9):
`√2 σ²/(√π √(2σ² + (n₁ + n₂)/(n₁ n₂) s²))`. -/
def rollGainPrinted (σ s n₁ n₂ : ℝ) : ℝ :=
  √2 * σ ^ 2 / (√π * √(2 * σ ^ 2 + (n₁ + n₂) / (n₁ * n₂) * s ^ 2))

/-- Eq. (9) is exact when `n₁ = n₂`. -/
theorem rollGainPrinted_diag {σ s n : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hn : 0 < n) :
    rollGainPrinted σ s n n = √(info σ s n + info σ s n) / √(2 * π) := by
  unfold rollGainPrinted
  rw [info_eq hs hn]
  have ha : 0 < σ ^ 2 + s ^ 2 / n := by positivity
  have e1 : 2 * σ ^ 2 + (n + n) / (n * n) * s ^ 2 = 2 * (σ ^ 2 + s ^ 2 / n) := by
    field_simp; ring
  have e2 : σ ^ 4 / (σ ^ 2 + s ^ 2 / n) + σ ^ 4 / (σ ^ 2 + s ^ 2 / n) =
      (σ ^ 2) ^ 2 * (2 / (σ ^ 2 + s ^ 2 / n)) := by ring
  have r1 : √((σ ^ 2) ^ 2 * (2 / (σ ^ 2 + s ^ 2 / n))) = σ ^ 2 * (√2 / √(σ ^ 2 + s ^ 2 / n)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_div (by norm_num)]
  have r2 : √(2 * (σ ^ 2 + s ^ 2 / n)) = √2 * √(σ ^ 2 + s ^ 2 / n) := Real.sqrt_mul (by norm_num) _
  have r3 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  rw [e1, e2, r1, r2, r3]
  have h2 : 0 < √2 := by positivity
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hA : 0 < √(σ ^ 2 + s ^ 2 / n) := Real.sqrt_pos.2 ha
  field_simp

/-- **Eq. (9) is wrong for unequal arms.** Under the posterior-mean rule (8) the roll-stage gain is
`√(info n₁ + info n₂)/√(2π)`; the printed Eq. (9) is strictly smaller whenever `n₁ ≠ n₂` (AM–HM:
`4/(a + b) < 1/a + 1/b` for `a ≠ b`). This compares two formulas; `printed_eq9_lt`
and `pickWinner_roll` (`RollStage.lean`) are about expected profit under the two rules. -/
theorem rollGainPrinted_lt {σ s n₁ n₂ : ℝ} (hσ : 0 < σ) (hs : 0 < s) (h₁ : 0 < n₁)
    (h₂ : 0 < n₂) (hne : n₁ ≠ n₂) :
    rollGainPrinted σ s n₁ n₂ < √(info σ s n₁ + info σ s n₂) / √(2 * π) := by
  unfold rollGainPrinted
  rw [info_eq hs h₁, info_eq hs h₂]
  set a := σ ^ 2 + s ^ 2 / n₁ with ha_def
  set b := σ ^ 2 + s ^ 2 / n₂ with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a ≠ b := by
    intro h
    apply hne
    have : s ^ 2 / n₁ = s ^ 2 / n₂ := by linarith
    have hs2 : s ^ 2 ≠ 0 := by positivity
    field_simp at this
    nlinarith [this]
  have e1 : 2 * σ ^ 2 + (n₁ + n₂) / (n₁ * n₂) * s ^ 2 = a + b := by
    rw [ha_def, hb_def]; field_simp; ring
  rw [e1]
  have hπ : 0 < π := Real.pi_pos
  have hL : 0 ≤ √2 * σ ^ 2 / (√π * √(a + b)) := by positivity
  have hR : 0 ≤ √(σ ^ 4 / a + σ ^ 4 / b) / √(2 * π) := by positivity
  rw [← sq_lt_sq₀ hL hR]
  simp only [div_pow, mul_pow]
  rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_sqrt hπ.le, sq_sqrt (by positivity : 0 ≤ a + b),
    sq_sqrt (by positivity : 0 ≤ σ ^ 4 / a + σ ^ 4 / b), sq_sqrt (by positivity : 0 ≤ 2 * π)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 < (a - b) ^ 2 := by
    have : a - b ≠ 0 := sub_ne_zero.2 hab
    positivity
  have key : 4 * a * b < (a + b) ^ 2 := by nlinarith [hsq]
  have e2 : σ ^ 4 / a + σ ^ 4 / b = σ ^ 4 * (a + b) / (a * b) := by field_simp; ring
  rw [e2]
  have hσ4 : 0 < σ ^ 4 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left key (mul_pos hσ4 hπ)
  nlinarith [this]

/-- A numerical instance of `rollGainPrinted_lt`: `σ = s = 1`, `n₁ = 1`, `n₂ = 3`. -/
theorem rollGainPrinted_counterexample :
    rollGainPrinted 1 1 1 3 < √(info 1 1 1 + info 1 1 3) / √(2 * π) :=
  rollGainPrinted_lt one_pos one_pos one_pos (by norm_num) (by norm_num)

/-! ### Proposition A.2: the profit-maximizing sample size -/

/-- `info` is midpoint concave: `info n₁ + info n₂ ≤ 2 info ((n₁ + n₂)/2)`. -/
theorem info_add_le {σ s n₁ n₂ : ℝ} (hs : 0 < s) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) :
    info σ s n₁ + info σ s n₂ ≤ 2 * info σ s ((n₁ + n₂) / 2) := by
  unfold info
  have hA : 0 < n₁ * σ ^ 2 + s ^ 2 := by positivity
  have hB : 0 < n₂ * σ ^ 2 + s ^ 2 := by positivity
  have hM : 0 < (n₁ + n₂) / 2 * σ ^ 2 + s ^ 2 := by positivity
  rw [div_add_div _ _ hA.ne' hB.ne', mul_div_assoc', div_le_div_iff₀ (by positivity) hM]
  have key : 2 * σ ^ 4 * ((n₁ + n₂) / 2) * (n₁ * σ ^ 2 + s ^ 2) * (n₂ * σ ^ 2 + s ^ 2) -
      (σ ^ 4 * n₁ * (n₂ * σ ^ 2 + s ^ 2) + (n₁ * σ ^ 2 + s ^ 2) * (σ ^ 4 * n₂)) *
        ((n₁ + n₂) / 2 * σ ^ 2 + s ^ 2) = s ^ 2 * σ ^ 6 * (n₁ - n₂) ^ 2 / 2 := by ring
  have : 0 ≤ s ^ 2 * σ ^ 6 * (n₁ - n₂) ^ 2 / 2 := by
    have : 0 ≤ σ ^ 6 := by
      rw [show σ ^ 6 = (σ ^ 3) ^ 2 by ring]; positivity
    positivity
  nlinarith [key, this]

/-- **Equal arms are optimal** (the unproved first step of Proposition A.2): replacing
`(n₁, n₂)` by their average never lowers the symmetric profit. -/
theorem profitSym_le_avg (μ : ℝ) {σ s N n₁ n₂ : ℝ} (hs : 0 < s) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (hN : n₁ + n₂ ≤ N) :
    profitSym μ σ s N n₁ n₂ ≤ profitSym μ σ s N ((n₁ + n₂) / 2) ((n₁ + n₂) / 2) := by
  unfold profitSym
  rw [show N - (n₁ + n₂) / 2 - (n₁ + n₂) / 2 = N - n₁ - n₂ by ring]
  have hc : 0 ≤ N - n₁ - n₂ := by linarith
  have hle := info_add_le (σ := σ) hs h₁ h₂
  have hsq : √(info σ s n₁ + info σ s n₂) ≤
      √(info σ s ((n₁ + n₂) / 2) + info σ s ((n₁ + n₂) / 2)) := Real.sqrt_le_sqrt (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hsq hc
  have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg (2 * π))
  linarith

/-- Eq. (10): `n* = √((N/4)(s/σ)² + ((3/4)(s/σ)²)²) − (3/4)(s/σ)²`. -/
def nStar (σ s N : ℝ) : ℝ :=
  √(N / 4 * (s / σ) ^ 2 + (3 / 4 * (s / σ) ^ 2) ^ 2) - 3 / 4 * (s / σ) ^ 2

/-- `n*` solves the paper's first-order condition `4n²σ² + 6ns² − Ns² = 0`. -/
theorem nStar_foc {σ s N : ℝ} (hσ : σ ≠ 0) (hN : 0 ≤ N) :
    4 * nStar σ s N ^ 2 * σ ^ 2 + 6 * nStar σ s N * s ^ 2 = N * s ^ 2 := by
  unfold nStar
  set r := (s / σ) ^ 2 with hr
  have hs2 : s ^ 2 = r * σ ^ 2 := by rw [hr]; field_simp
  have hQ : √(N / 4 * r + (3 / 4 * r) ^ 2) ^ 2 = N / 4 * r + (3 / 4 * r) ^ 2 :=
    sq_sqrt (by positivity)
  rw [hs2]
  linear_combination 4 * σ ^ 2 * hQ

theorem nStar_pos {σ s N : ℝ} (hσ : σ ≠ 0) (hs : s ≠ 0) (hN : 0 < N) : 0 < nStar σ s N := by
  unfold nStar
  have hr : 0 < (s / σ) ^ 2 := by positivity
  rw [sub_pos, Real.lt_sqrt (by positivity)]
  nlinarith

/-- **Sharpening:** `6 n* < N`, so the whole test `2n*` uses less than a third of the population. -/
theorem six_nStar_lt {σ s N : ℝ} (hσ : σ ≠ 0) (hs : s ≠ 0) (hN : 0 < N) :
    6 * nStar σ s N < N := by
  have h := nStar_foc (s := s) hσ hN.le
  have hk := nStar_pos hσ hs hN
  have hs2 : 0 < s ^ 2 := by positivity
  have hσ2 : 0 < σ ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos hk hk) hσ2]

/-- The main-text bound after Eq. (10): `n* ≤ √N s/(2σ)`. -/
theorem nStar_le {σ s N : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) (hN : 0 ≤ N) :
    nStar σ s N ≤ √N * s / (2 * σ) := by
  unfold nStar
  have hr : 0 ≤ (s / σ) ^ 2 := by positivity
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (√N * s / (2 * σ)) ^ 2 = N / 4 * (s / σ) ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt hN, div_pow]; field_simp; ring
  have h0 : 0 ≤ √N * s / (2 * σ) * (3 / 4 * (s / σ) ^ 2) := by positivity
  nlinarith [e, h0]

/-- On the diagonal, `(N − 2n) √(info n)` is maximized at `n*` over `0 ≤ n ≤ N/2`. The proof is
the identity `s² [(N − 2k)² k (nσ² + s²) − (N − 2n)² n (kσ² + s²)]
= 4 (k − n)² (kσ² + s²)(4k²σ² + 4ks² − ns²)` at the root `k = n*` of the first-order
condition. -/
theorem sq_mul_info_le {σ s N n : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N) (hn : 0 ≤ n)
    (hnN : 2 * n ≤ N) :
    (N - 2 * n) ^ 2 * info σ s n ≤ (N - 2 * nStar σ s N) ^ 2 * info σ s (nStar σ s N) := by
  set k := nStar σ s N with hk_def
  have hk : 0 < k := nStar_pos hσ.ne' hs.ne' hN
  have hfoc : 4 * k ^ 2 * σ ^ 2 + 6 * k * s ^ 2 = N * s ^ 2 := nStar_foc hσ.ne' hN.le
  unfold info
  have hA : 0 < n * σ ^ 2 + s ^ 2 := by positivity
  have hB : 0 < k * σ ^ 2 + s ^ 2 := by positivity
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hA hB]
  have hid : s ^ 2 * ((N - 2 * k) ^ 2 * k * (n * σ ^ 2 + s ^ 2) -
      (N - 2 * n) ^ 2 * n * (k * σ ^ 2 + s ^ 2)) =
      4 * (k - n) ^ 2 * (k * σ ^ 2 + s ^ 2) * (4 * k ^ 2 * σ ^ 2 + 4 * k * s ^ 2 - n * s ^ 2) := by
    linear_combination (-(k - n) * (N * s ^ 2 + 4 * k ^ 2 * σ ^ 2 - 4 * k * n * σ ^ 2 +
      2 * k * s ^ 2 - 4 * n * s ^ 2)) * hfoc
  have hpos : 0 ≤ 4 * k ^ 2 * σ ^ 2 + 4 * k * s ^ 2 - n * s ^ 2 := by
    have : n * s ^ 2 ≤ N * s ^ 2 / 2 := by nlinarith [hs]
    nlinarith [mul_pos hk hk, sq_nonneg σ]
  have hR : 0 ≤ 4 * (k - n) ^ 2 * (k * σ ^ 2 + s ^ 2) *
      (4 * k ^ 2 * σ ^ 2 + 4 * k * s ^ 2 - n * s ^ 2) := by positivity
  have hD : 0 ≤ (N - 2 * k) ^ 2 * k * (n * σ ^ 2 + s ^ 2) -
      (N - 2 * n) ^ 2 * n * (k * σ ^ 2 + s ^ 2) := by
    have hs2 : 0 < s ^ 2 := by positivity
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hs2 h]
  have hσ4 : 0 ≤ σ ^ 4 := by positivity
  nlinarith [mul_nonneg hσ4 hD]

/-- **Proposition A.2, global form.** For all `n₁, n₂ ≥ 0` with `n₁ + n₂ ≤ N`, the symmetric
profit is at most its value at `n₁ = n₂ = n*`. -/
theorem profitSym_le_nStar (μ : ℝ) {σ s N n₁ n₂ : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N)
    (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (hsum : n₁ + n₂ ≤ N) :
    profitSym μ σ s N n₁ n₂ ≤ profitSym μ σ s N (nStar σ s N) (nStar σ s N) := by
  refine (profitSym_le_avg μ hs h₁ h₂ hsum).trans ?_
  set m := (n₁ + n₂) / 2
  set k := nStar σ s N
  have hm : 0 ≤ m := by positivity
  have hmN : 2 * m ≤ N := by simp only [m]; linarith
  have hk : 0 < k := nStar_pos hσ.ne' hs.ne' hN
  have hkN : 2 * k ≤ N := by have := six_nStar_lt hσ.ne' hs.ne' hN; linarith
  unfold profitSym
  rw [show N - m - m = N - 2 * m by ring, show N - k - k = N - 2 * k by ring]
  have key := sq_mul_info_le hσ hs hN hm hmN
  have h1 : (N - 2 * m) * √(info σ s m + info σ s m) =
      √2 * √((N - 2 * m) ^ 2 * info σ s m) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith),
      show info σ s m + info σ s m = 2 * info σ s m by ring, Real.sqrt_mul (by norm_num)]
    ring
  have h2 : (N - 2 * k) * √(info σ s k + info σ s k) =
      √2 * √((N - 2 * k) ^ 2 * info σ s k) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith),
      show info σ s k + info σ s k = 2 * info σ s k by ring, Real.sqrt_mul (by norm_num)]
    ring
  rw [h1, h2]
  gcongr

/-! ### Regret (Proposition A.4) -/

/-- Symmetric profit on the diagonal in the paper's form:
`N μ + (N − 2n) σ²/(√π √(σ² + s²/n))`. -/
theorem profitSym_diag (μ : ℝ) {σ s N n : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hn : 0 < n) :
    profitSym μ σ s N n n = N * μ + (N - 2 * n) * σ ^ 2 / (√π * √(σ ^ 2 + s ^ 2 / n)) := by
  unfold profitSym
  rw [info_eq hs hn]
  have ha : 0 < σ ^ 2 + s ^ 2 / n := by positivity
  have e2 : σ ^ 4 / (σ ^ 2 + s ^ 2 / n) + σ ^ 4 / (σ ^ 2 + s ^ 2 / n) =
      (σ ^ 2) ^ 2 * (2 / (σ ^ 2 + s ^ 2 / n)) := by ring
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num)]
  have h2 : 0 < √2 := by positivity
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hA : 0 < √(σ ^ 2 + s ^ 2 / n) := Real.sqrt_pos.2 ha
  field_simp
  ring

/-- Regret against perfect information `N (μ + σ/√π)` (Eq. (13)) of a symmetric test with `n`
units per arm. -/
def regret (μ σ s N n : ℝ) : ℝ := N * (μ + σ / √π) - profitSym μ σ s N n n

/-- Eq. (14) and display (43): the regret in the paper's form. -/
theorem regret_eq (μ : ℝ) {σ s N n : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hn : 0 < n) :
    regret μ σ s N n = N * σ / √π * (1 - σ / √(σ ^ 2 + s ^ 2 / n)) +
      2 * n * σ ^ 2 / (√π * √(σ ^ 2 + s ^ 2 / n)) := by
  unfold regret
  rw [profitSym_diag μ hσ hs hn]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hA : 0 < √(σ ^ 2 + s ^ 2 / n) := Real.sqrt_pos.2 (by positivity)
  field_simp
  ring

/-- **Proposition A.4, part 2 and Eq. (14):** the regret of the profit-maximizing design is at most
`3 s √N/√π`, for every `N > 0`. The paper's proof covers `N > 4 s²/σ²`; for smaller `N` the
bound follows from `regret ≤ N σ/√π` (no test). -/
theorem regret_nStar_le (μ : ℝ) {σ s N : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N) :
    regret μ σ s N (nStar σ s N) ≤ 3 * s * √N / √π := by
  set k := nStar σ s N with hk_def
  have hk : 0 < k := nStar_pos hσ.ne' hs.ne' hN
  have hfoc : 4 * k ^ 2 * σ ^ 2 + 6 * k * s ^ 2 = N * s ^ 2 := nStar_foc hσ.ne' hN.le
  have hkN : 6 * k < N := six_nStar_lt hσ.ne' hs.ne' hN
  have hkle : k ≤ √N * s / (2 * σ) := nStar_le hσ hs.le hN.le
  unfold regret
  rw [profitSym_diag μ hσ hs hk]
  set r := √(σ ^ 2 + s ^ 2 / k) with hr_def
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hr2 : r ^ 2 = σ ^ 2 + s ^ 2 / k := sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hσr : σ ≤ r := by
    rw [hr_def]; apply Real.le_sqrt_of_sq_le; have : 0 ≤ s ^ 2 / k := by positivity
    linarith
  have hkr : k * r ^ 2 = k * σ ^ 2 + s ^ 2 := by rw [hr2]; field_simp
  set u := √N with hu_def
  have hu : 0 < u := Real.sqrt_pos.2 hN
  have hu2 : u ^ 2 = N := sq_sqrt hN.le
  -- reduce to `N σ (r − σ) + 2kσ² ≤ 3 s u r`
  suffices h : N * σ * (r - σ) + 2 * k * σ ^ 2 ≤ 3 * s * u * r by
    rw [show N * (μ + σ / √π) - (N * μ + (N - 2 * k) * σ ^ 2 / (√π * r)) =
      (N * σ * (r - σ) + 2 * k * σ ^ 2) / (√π * r) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) hπ]
    calc (N * σ * (r - σ) + 2 * k * σ ^ 2) * √π ≤ 3 * s * u * r * √π := by gcongr
      _ = 3 * s * u * (√π * r) := by ring
  have h2k : 2 * k * σ ≤ s * u := by
    have := hkle; rw [le_div_iff₀ (by positivity)] at this; nlinarith
  by_cases hcase : u * σ ≤ 2 * s
  · -- small population: regret ≤ N σ/√π
    have h1 : N * σ * (r - σ) + 2 * k * σ ^ 2 ≤ N * σ * r := by nlinarith
    have h2 : N * σ ≤ 3 * s * u := by
      rw [← hu2]; nlinarith
    nlinarith
  · push Not at hcase
    -- large population: `4kσ ≥ s u`
    have h4 : s * u ≤ 4 * k * σ := by
      by_contra h
      push Not at h
      have hsq : 16 * k ^ 2 * σ ^ 2 < s ^ 2 * u ^ 2 := by
        have := mul_self_lt_mul_self (by positivity) h
        nlinarith [this]
      rw [hu2] at hsq
      have hk2 : 2 * k * σ ^ 2 < s ^ 2 := by nlinarith
      have hu8 : u ^ 2 < 8 * k := by nlinarith
      have : u ^ 2 * σ ^ 2 < 4 * s ^ 2 := by nlinarith
      nlinarith
    -- `N σ (r − σ) ≤ 2 s u r`: `r − σ = s²/(k (r + σ))` and `r (r + σ) ≥ 2σ²`
    have hdiff : k * (r - σ) * (r + σ) = s ^ 2 := by linear_combination hkr
    have hA : N * σ * (r - σ) ≤ 2 * s * u * r := by
      have hrs : 0 ≤ r - σ := by linarith
      -- multiply by `k (r + σ) > 0`
      have hpos : 0 < k * (r + σ) := by positivity
      have lhs : N * σ * (r - σ) * (k * (r + σ)) = N * σ * s ^ 2 := by
        rw [← hdiff]; ring
      have rhs : N * σ * s ^ 2 ≤ 2 * s * u * r * (k * (r + σ)) := by
        have e1 : N * σ * s ^ 2 = u * s * (u * σ * s) := by rw [← hu2]; ring
        have e2 : u * σ * s ≤ 4 * k * σ ^ 2 := by nlinarith
        have e3 : 2 * σ ^ 2 ≤ r * (r + σ) := by nlinarith
        rw [e1]
        calc u * s * (u * σ * s) ≤ u * s * (4 * k * σ ^ 2) := by gcongr
          _ = 2 * s * u * k * (2 * σ ^ 2) := by ring
          _ ≤ 2 * s * u * k * (r * (r + σ)) := by gcongr
          _ = 2 * s * u * r * (k * (r + σ)) := by ring
      rw [← lhs] at rhs
      exact le_of_mul_le_mul_right rhs hpos
    have hB : 2 * k * σ ^ 2 ≤ s * u * r := by
      calc 2 * k * σ ^ 2 = (2 * k * σ) * σ := by ring
        _ ≤ (s * u) * r := by gcongr
    linarith

/-- The first addend of the regret alone: for every `n > 0`, the regret exceeds
`N σ/√π · s²/(2(n̄σ² + s²))` for any `n̄ ≥ n` (the inequality `1 − √(x/(x+1)) ≥ 1/(2(x+1))`). -/
theorem regret_gt (μ : ℝ) {σ s N n nbar : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N)
    (hn : 0 < n) (hle : n ≤ nbar) :
    N * σ / √π * (s ^ 2 / (2 * (nbar * σ ^ 2 + s ^ 2))) < regret μ σ s N n := by
  rw [regret_eq μ hσ hs hn]
  set r := √(σ ^ 2 + s ^ 2 / n) with hr_def
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hr2 : r ^ 2 = σ ^ 2 + s ^ 2 / n := sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hnr : n * r ^ 2 = n * σ ^ 2 + s ^ 2 := by rw [hr2]; field_simp
  have hA : 0 < n * σ ^ 2 + s ^ 2 := by positivity
  -- `σ/r ≤ (2nσ² + s²)/(2(nσ² + s²))`
  have hfrac : σ / r ≤ (2 * n * σ ^ 2 + s ^ 2) / (2 * (n * σ ^ 2 + s ^ 2)) := by
    rw [div_le_div_iff₀ hr (by positivity)]
    have h0 : 0 ≤ (2 * n * σ ^ 2 + s ^ 2) * r := by positivity
    rw [← sq_le_sq₀ (by positivity) h0]
    have : (σ * (2 * (n * σ ^ 2 + s ^ 2))) ^ 2 * n =
        ((2 * n * σ ^ 2 + s ^ 2) * r) ^ 2 * n - s ^ 4 * (n * σ ^ 2 + s ^ 2) := by
      have : ((2 * n * σ ^ 2 + s ^ 2) * r) ^ 2 * n =
          (2 * n * σ ^ 2 + s ^ 2) ^ 2 * (n * σ ^ 2 + s ^ 2) := by
          rw [mul_pow, mul_assoc, ← hnr]; ring
      rw [this]; ring
    have hs4 : 0 < s ^ 4 * (n * σ ^ 2 + s ^ 2) := by positivity
    nlinarith
  have hfirst : s ^ 2 / (2 * (nbar * σ ^ 2 + s ^ 2)) ≤ 1 - σ / r := by
    have : s ^ 2 / (2 * (nbar * σ ^ 2 + s ^ 2)) ≤ s ^ 2 / (2 * (n * σ ^ 2 + s ^ 2)) := by
      gcongr
    have e : 1 - (2 * n * σ ^ 2 + s ^ 2) / (2 * (n * σ ^ 2 + s ^ 2)) =
        s ^ 2 / (2 * (n * σ ^ 2 + s ^ 2)) := by field_simp; ring
    linarith
  have hsecond : 0 < 2 * n * σ ^ 2 / (√π * r) := by positivity
  have hNσ : 0 < N * σ / √π := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hfirst hNσ.le]

/-- Eq. (2): the hypothesis-test sample size per arm, `n_HT = z² · 2s²/d²` with
`z = z_{1−α/2} + z_β`. -/
def nHT (z s d : ℝ) : ℝ := z ^ 2 * (2 * s ^ 2 / d ^ 2)

/-- **Proposition A.4, part 3 (and Eq. (16)):** with the hypothesis-test sample size, the regret
exceeds `N σ/√π · d²/(4z²σ² + 2d²)`, linear in `N`. -/
theorem regret_HT_gt (μ : ℝ) {σ s N z d : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N)
    (hz : 0 < z) (hd : 0 < d) :
    N * σ / √π * (d ^ 2 / (4 * z ^ 2 * σ ^ 2 + 2 * d ^ 2)) < regret μ σ s N (nHT z s d) := by
  have hn : 0 < nHT z s d := by unfold nHT; positivity
  have h := regret_gt μ hσ hs hN hn le_rfl
  have e : s ^ 2 / (2 * (nHT z s d * σ ^ 2 + s ^ 2)) = d ^ 2 / (4 * z ^ 2 * σ ^ 2 + 2 * d ^ 2) := by
    unfold nHT; field_simp; ring
  rwa [e] at h

/-- Footnote 2: the sample size with the finite-population correction,
`n_FPC = 2N z² s²/((N − 1)d² + 4s²z²)`. -/
def nFPC (z s d N : ℝ) : ℝ := 2 * N * z ^ 2 * s ^ 2 / ((N - 1) * d ^ 2 + 4 * s ^ 2 * z ^ 2)

/-- **Proposition A.4, part 3 with the finite-population correction** (`N ≥ 2`): the regret
exceeds `N σ/√π · 1/(2(4z²σ²/d² + 1))`. -/
theorem regret_FPC_gt (μ : ℝ) {σ s N z d : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 2 ≤ N)
    (hz : 0 < z) (hd : 0 < d) :
    N * σ / √π * (1 / (2 * (4 * z ^ 2 * σ ^ 2 / d ^ 2 + 1))) < regret μ σ s N (nFPC z s d N) := by
  have hN0 : 0 < N := by linarith
  have hden : 0 < (N - 1) * d ^ 2 + 4 * s ^ 2 * z ^ 2 := by
    have : 0 < N - 1 := by linarith
    positivity
  have hn : 0 < nFPC z s d N := by unfold nFPC; positivity
  have hle : nFPC z s d N ≤ 4 * z ^ 2 * s ^ 2 / d ^ 2 := by
    unfold nFPC
    rw [div_le_div_iff₀ hden (by positivity)]
    have : 0 ≤ N - 2 := by linarith
    nlinarith [mul_nonneg (mul_nonneg this (sq_nonneg d)) (mul_nonneg (sq_nonneg z) (sq_nonneg s)),
      mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg z)) (mul_nonneg (sq_nonneg z) (sq_nonneg s))]
  have h := regret_gt μ hσ hs hN0 hn hle
  have e : s ^ 2 / (2 * (4 * z ^ 2 * s ^ 2 / d ^ 2 * σ ^ 2 + s ^ 2)) =
      1 / (2 * (4 * z ^ 2 * σ ^ 2 / d ^ 2 + 1)) := by field_simp
  rwa [e] at h

/-! ### Corollary A.5 fails at `μ = 0` -/

/-- Relative regret of the profit-maximizing design, `regret/E[Π | PI]` (the display before
Corollary A.5). -/
def relRegret (μ σ s N : ℝ) : ℝ :=
  regret μ σ s N (nStar σ s N) / (N * (μ + σ / √π))

/-- At `μ = 0` the relative regret is `1 − (N − 2n*) σ/(N √(σ² + s²/n*))`, which lies in
`[1 − σ√N/s, 1)`. -/
theorem relRegret_zero_bounds {σ s N : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hN : 0 < N) :
    1 - σ * √N / s ≤ relRegret 0 σ s N ∧ relRegret 0 σ s N < 1 := by
  set k := nStar σ s N with hk_def
  have hk : 0 < k := nStar_pos hσ.ne' hs.ne' hN
  have hkN : 6 * k < N := six_nStar_lt hσ.ne' hs.ne' hN
  unfold relRegret regret
  rw [← hk_def, profitSym_diag 0 hσ hs hk]
  set r := √(σ ^ 2 + s ^ 2 / k) with hr_def
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hr2 : r ^ 2 = σ ^ 2 + s ^ 2 / k := sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hkr : k * r ^ 2 = k * σ ^ 2 + s ^ 2 := by rw [hr2]; field_simp
  have e : (N * (0 + σ / √π) - (N * 0 + (N - 2 * k) * σ ^ 2 / (√π * r))) / (N * (0 + σ / √π)) =
      1 - (N - 2 * k) * σ / (N * r) := by field_simp; ring
  rw [e]
  constructor
  · -- `(N − 2k)σ/(N r) ≤ σ/r ≤ σ√N/s`
    have h1 : (N - 2 * k) * σ / (N * r) ≤ σ / r := by
      rw [div_le_div_iff₀ (by positivity) hr]; nlinarith [mul_pos hk hσ, mul_pos hr hσ]
    have h2 : σ / r ≤ σ * √N / s := by
      rw [div_le_div_iff₀ hr hs]
      have hsr : s ≤ √N * r := by
        rw [← Real.sqrt_sq hs.le, ← Real.sqrt_sq hr.le, ← Real.sqrt_mul hN.le]
        apply Real.sqrt_le_sqrt
        have hNr : N * r ^ 2 * k = N * (k * σ ^ 2 + s ^ 2) := by rw [← hkr]; ring
        have : s ^ 2 * k ≤ N * r ^ 2 * k := by
          rw [hNr]
          nlinarith [mul_pos (mul_pos hN hk) (mul_pos hσ hσ), mul_pos hs hs]
        nlinarith
      nlinarith
    linarith
  · have : 0 < (N - 2 * k) * σ / (N * r) := by
      have : 0 < N - 2 * k := by linarith
      positivity
    linarith

/-- **Corollary A.5 is false at `μ = 0`:** there the relative regret has no maximizer over
`σ > 0` (it stays below 1 and tends to 1 as `σ → 0`), so no intermediate `σ` attains the
maximum. For `μ > 0` the corollary holds (`corA5_exists_max`); for `μ < 0` nothing is proved. -/
theorem corA5_no_max {s N : ℝ} (hs : 0 < s) (hN : 0 < N) :
    ¬ ∃ σ₀ > 0, ∀ σ > 0, relRegret 0 σ s N ≤ relRegret 0 σ₀ s N := by
  rintro ⟨σ₀, hσ₀, hmax⟩
  set R₀ := relRegret 0 σ₀ s N
  have hR₀ : R₀ < 1 := (relRegret_zero_bounds hσ₀ hs hN).2
  have hu : 0 < √N := Real.sqrt_pos.2 hN
  set σ := (1 - R₀) * s / (2 * √N) with hσ_def
  have hσ : 0 < σ := by
    have : 0 < 1 - R₀ := by linarith
    positivity
  have hlow := (relRegret_zero_bounds hσ hs hN).1
  have e : σ * √N / s = (1 - R₀) / 2 := by rw [hσ_def]; field_simp
  have := hmax σ hσ
  rw [e] at hlow
  linarith

/-! ### Proposition C.1: incumbent/challenger sample sizes -/

/-- The radicand of Proposition C.1, `2c²(c² + 1)Nσ₁² + (2c⁴ + 5c² + 2)s²`. -/
def incRad (N s c σ₁ : ℝ) : ℝ :=
  2 * c ^ 2 * (c ^ 2 + 1) * N * σ₁ ^ 2 + (2 * c ^ 4 + 5 * c ^ 2 + 2) * s ^ 2

/-- Proposition C.1, item 1: `n₁*`. -/
def incN₁ (N s c σ₁ : ℝ) : ℝ :=
  s * (√(incRad N s c σ₁) - c * s * (1 + 2 * c ^ 2)) / (2 * (c ^ 3 + c) * σ₁ ^ 2)

/-- Proposition C.1, item 1: `n₂*`. -/
def incN₂ (N s c σ₁ : ℝ) : ℝ :=
  s * (c * √(incRad N s c σ₁) - (c ^ 2 + 2) * s) / (2 * c ^ 2 * (c ^ 2 + 1) * σ₁ ^ 2)

/-- Proposition C.1, items 1–2: `n₂* − n₁* = (c² − 1)s²/(c²σ₁²)`, the relation the proof derives
by dividing the two first-order conditions. -/
theorem incumbent_sub {N s c σ₁ : ℝ} (hc : 0 < c) (hσ : 0 < σ₁) :
    incN₂ N s c σ₁ - incN₁ N s c σ₁ = (c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) := by
  unfold incN₁ incN₂
  field_simp
  ring

/-- Proposition C.1, item 2: `n₂* > n₁*` when `c > 1`. -/
theorem incumbent_lt {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s) :
    incN₁ N s c σ₁ < incN₂ N s c σ₁ := by
  have h := incumbent_sub (N := N) (s := s) (by linarith : 0 < c) hσ
  have : 0 < (c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) := by
    have : 0 < c ^ 2 - 1 := by nlinarith
    positivity
  linarith

/-- The core of both first-order conditions of Proposition C.1:
`s²(N − n₁ − n₂) = 2(n₁σ₁² + s²)(c²n₂ + n₁)` at the printed `(n₁*, n₂*)`. -/
theorem incumbent_core {N s c σ₁ : ℝ} (hc : 0 < c) (hσ : 0 < σ₁) (hN : 0 ≤ N) :
    s ^ 2 * (N - incN₁ N s c σ₁ - incN₂ N s c σ₁) =
      2 * (incN₁ N s c σ₁ * σ₁ ^ 2 + s ^ 2) * (c ^ 2 * incN₂ N s c σ₁ + incN₁ N s c σ₁) := by
  have hR : √(incRad N s c σ₁) ^ 2 = incRad N s c σ₁ := sq_sqrt (by unfold incRad; positivity)
  set R := √(incRad N s c σ₁)
  set D := 2 * c ^ 2 * (c ^ 2 + 1) * σ₁ ^ 2 with hD
  have hD0 : D ≠ 0 := by positivity
  set P₁ := s * c * (R - c * s * (1 + 2 * c ^ 2))
  set P₂ := s * (c * R - (c ^ 2 + 2) * s)
  have h₁ : incN₁ N s c σ₁ = P₁ / D := by
    unfold incN₁; rw [div_eq_div_iff (by positivity) hD0]; ring
  have h₂ : incN₂ N s c σ₁ = P₂ / D := by unfold incN₂; rfl
  have hpoly : s ^ 2 * (N * D ^ 2 - (P₁ + P₂) * D) -
      2 * (P₁ * σ₁ ^ 2 + s ^ 2 * D) * (c ^ 2 * P₂ + P₁) = 0 := by
    unfold incRad at hR
    simp only [P₁, P₂, hD]
    linear_combination (-2 * c ^ 2 * s ^ 2 * σ₁ ^ 2 * (c ^ 2 + 1)) * hR
  rw [h₁, h₂, ← sub_eq_zero]
  have e : s ^ 2 * (N - P₁ / D - P₂ / D) - 2 * (P₁ / D * σ₁ ^ 2 + s ^ 2)
    * (c ^ 2 * (P₂ / D) + P₁ / D)
      = (s ^ 2 * (N * D ^ 2 - (P₁ + P₂) * D) -
      2 * (P₁ * σ₁ ^ 2 + s ^ 2 * D) * (c ^ 2 * P₂ + P₁)) / D ^ 2 := by
    field_simp; ring
  rw [e, hpoly, zero_div]

/-- `c²(n₁*σ₁² + s²) = c²n₂*σ₁² + s²`: the two first-order conditions share their denominators
up to `c⁴`. -/
theorem incumbent_den {N s c σ₁ : ℝ} (hc : 0 < c) (hσ : 0 < σ₁) :
    c ^ 2 * (incN₁ N s c σ₁ * σ₁ ^ 2 + s ^ 2) = c ^ 2 * incN₂ N s c σ₁ * σ₁ ^ 2 + s ^ 2 := by
  have h := incumbent_sub (N := N) (s := s) hc hσ
  have : incN₁ N s c σ₁ = incN₂ N s c σ₁ - (c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) := by linarith
  rw [this]
  field_simp
  ring

/-- Proposition C.1, item 3: `n₂* > 0` for `c > 1`. -/
theorem incumbent_N₂_pos {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s) (hN : 0 < N) :
    0 < incN₂ N s c σ₁ := by
  unfold incN₂
  have hc0 : 0 < c := by linarith
  apply div_pos _ (by positivity)
  apply mul_pos hs
  rw [sub_pos]
  have hrad : 0 ≤ incRad N s c σ₁ := by unfold incRad; positivity
  have : (c ^ 2 + 2) * s < c * √(incRad N s c σ₁) := by
    have hcs : c * √(incRad N s c σ₁) = √(c ^ 2 * incRad N s c σ₁) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0.le]
    rw [hcs]
    apply Real.lt_sqrt_of_sq_lt
    unfold incRad
    have hc2 : 1 < c ^ 2 := by nlinarith
    have hc1 : 0 ≤ c ^ 4 - 1 := by nlinarith
    have key : c ^ 2 * (2 * c ^ 2 * (c ^ 2 + 1) * N * σ₁ ^ 2 + (2 * c ^ 4 + 5 * c ^ 2 + 2) * s ^ 2)
        - ((c ^ 2 + 2) * s) ^ 2 =
        2 * c ^ 4 * (c ^ 2 + 1) * N * σ₁ ^ 2 + 2 * (c ^ 2 + 2) * (c ^ 4 - 1) * s ^ 2 := by ring
    have p1 : 0 < 2 * c ^ 4 * (c ^ 2 + 1) * N * σ₁ ^ 2 := by positivity
    have p2 : 0 ≤ 2 * (c ^ 2 + 2) * (c ^ 4 - 1) * s ^ 2 := by positivity
    linarith
  linarith

/-- **Proposition C.1, item 1:** the printed `(n₁*, n₂*)` solve both first-order conditions,
displays (68) and (69):
`−s²(−N + n₁ + n₂)/(n₁σ₁² + s²)² = 2(c⁴n₂/(c²n₂σ₁² + s²) + n₁/(n₁σ₁² + s²))` and
`c⁴s²(N − n₁ − n₂)/(c²n₂σ₁² + s²)² = 2(c⁴n₂/(c²n₂σ₁² + s²) + n₁/(n₁σ₁² + s²))`. -/
theorem incumbent_foc {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s) (hN : 0 < N) :
    (-(s ^ 2) * (-N + incN₁ N s c σ₁ + incN₂ N s c σ₁) / (incN₁ N s c σ₁ * σ₁ ^ 2 + s ^ 2) ^ 2 =
      2 * (c ^ 4 * incN₂ N s c σ₁ / (c ^ 2 * incN₂ N s c σ₁ * σ₁ ^ 2 + s ^ 2) +
        incN₁ N s c σ₁ / (incN₁ N s c σ₁ * σ₁ ^ 2 + s ^ 2))) ∧
    (c ^ 4 * s ^ 2 * (N - incN₁ N s c σ₁ - incN₂ N s c σ₁) /
        (c ^ 2 * incN₂ N s c σ₁ * σ₁ ^ 2 + s ^ 2) ^ 2 =
      2 * (c ^ 4 * incN₂ N s c σ₁ / (c ^ 2 * incN₂ N s c σ₁ * σ₁ ^ 2 + s ^ 2) +
        incN₁ N s c σ₁ / (incN₁ N s c σ₁ * σ₁ ^ 2 + s ^ 2))) := by
  have hc0 : 0 < c := by linarith
  have hcore := incumbent_core (N := N) (s := s) hc0 hσ hN.le
  have hden := incumbent_den (N := N) (s := s) hc0 hσ
  have h₂ := incumbent_N₂_pos hc hσ hs hN
  set n₁ := incN₁ N s c σ₁
  set n₂ := incN₂ N s c σ₁
  have hB : 0 < c ^ 2 * n₂ * σ₁ ^ 2 + s ^ 2 := by positivity
  have hA : 0 < n₁ * σ₁ ^ 2 + s ^ 2 := by
    have : 0 < c ^ 2 * (n₁ * σ₁ ^ 2 + s ^ 2) := by rw [hden]; exact hB
    exact pos_of_mul_pos_right this (by positivity)
  rw [← hden]
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hrhs : 2 * (c ^ 4 * n₂ / (c ^ 2 * (n₁ * σ₁ ^ 2 + s ^ 2)) + n₁ / (n₁ * σ₁ ^ 2 + s ^ 2)) =
      2 * (c ^ 2 * n₂ + n₁) / (n₁ * σ₁ ^ 2 + s ^ 2) := by
    field_simp
  rw [hrhs]
  constructor
  · rw [div_eq_div_iff (by positivity) hA.ne']
    linear_combination (n₁ * σ₁ ^ 2 + s ^ 2) * hcore
  · rw [div_eq_div_iff (by positivity) hA.ne']
    linear_combination (c ^ 4 * (n₁ * σ₁ ^ 2 + s ^ 2)) * hcore

/-- Proposition C.1, item 3: `n₁* > 0 ⟺ N > (2c⁴ − c² − 1)s²/(c²σ₁²)`. -/
theorem incumbent_N₁_pos_iff {N s c σ₁ : ℝ} (hc : 1 < c) (hσ : 0 < σ₁) (hs : 0 < s)
    (hN : 0 ≤ N) :
    0 < incN₁ N s c σ₁ ↔ (2 * c ^ 4 - c ^ 2 - 1) * s ^ 2 / (c ^ 2 * σ₁ ^ 2) < N := by
  have hc0 : 0 < c := by linarith
  unfold incN₁
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hs, sub_pos,
    div_lt_iff₀ (by positivity)]
  have hrad : 0 ≤ incRad N s c σ₁ := by unfold incRad; positivity
  have hL : 0 ≤ c * s * (1 + 2 * c ^ 2) := by positivity
  rw [← Real.sqrt_sq hL, Real.sqrt_lt_sqrt_iff (by positivity)]
  unfold incRad
  constructor
  · intro h; nlinarith [pow_pos hc0 2, pow_pos hσ 2, mul_pos (pow_pos hc0 2) (pow_pos hσ 2)]
  · intro h
    have hc2 : 0 < 2 * c ^ 2 * (c ^ 2 + 1) := by positivity
    nlinarith [mul_lt_mul_of_pos_left h hc2]

end

end FeitBerman
end ExperimentLib
