/-
Lemmas 6.1 and 6.2 of Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5): population least
squares in a randomized experiment, for one pre-treatment covariate `m`, a finitely supported
population (unit `i` drawn with weight `pᵢ`, `Σ p = 1`), and a treatment `T ~ Bernoulli(ρ)`
drawn independently of the unit. The regressors are `w = (1, m - μ, T - ρ, T(m - μ))`.

* `lsResStar_orthogonal` (**Lemma 6.2**): the residual `ε = y - w'γ*` of the explicit coefficients
  `γ*` is orthogonal to every regressor, `E[wε] = 0`.
* `popEx_lsRes_sq_eq`, `popEx_lsResStar_sq_le` (**Lemma 6.1**):
  `E[(y - w'γ)²] = E[ε²] + E[(w'(γ* - γ))²]`, so `γ*` minimizes the population risk, with
  `α* = E[y] = ρE[y(1)] + (1 - ρ)E[y(0)]`, `ζ* = Ω⁻¹E[(m - μ)y(0)]`, `τ* = E[y(1) - y(0)]` and
  `η* = Ω⁻¹E[(m - μ)y(1)] - Ω⁻¹E[(m - μ)y(0)]`.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace ExperimentLib
namespace LindonHamTingley

variable {N : ℕ}

/-- `E[f(i, T)]` for a unit `i` drawn with weights `p` and an independent treatment
`T ~ Bernoulli(ρ)`. -/
def popEx (p : Fin N → ℝ) (ρ : ℝ) (f : Fin N → ℝ → ℝ) : ℝ :=
  ∑ i, p i * (ρ * f i 1 + (1 - ρ) * f i 0)

/-- The population mean `Σ pᵢ fᵢ`. -/
def pMean (p f : Fin N → ℝ) : ℝ := ∑ i, p i * f i

/-- The observed outcome `y = T y(1) + (1 - T) y(0)`. -/
def yObs (y0 y1 : Fin N → ℝ) (i : Fin N) (T : ℝ) : ℝ := T * y1 i + (1 - T) * y0 i

/-- The fitted value `α + (m - μ)ζ + (T - ρ)τ + T(m - μ)η` of Lemma 6.1. -/
def lsFit (m : Fin N → ℝ) (μ ρ a z t e : ℝ) (i : Fin N) (T : ℝ) : ℝ :=
  a + (m i - μ) * z + (T - ρ) * t + T * (m i - μ) * e

/-- The residual `y - w'γ` for coefficients `γ = (a, z, t, e)`. -/
def lsRes (p m y0 y1 : Fin N → ℝ) (ρ a z t e : ℝ) (i : Fin N) (T : ℝ) : ℝ :=
  yObs y0 y1 i T - lsFit m (pMean p m) ρ a z t e i T

/-- `α* = ρE[y(1)] + (1 - ρ)E[y(0)]`. -/
def alphaStar (p y0 y1 : Fin N → ℝ) (ρ : ℝ) : ℝ := ρ * pMean p y1 + (1 - ρ) * pMean p y0

/-- `ζ* = Ω⁻¹E[(m - μ)y(0)]`. -/
noncomputable def zetaStar (p m y0 : Fin N → ℝ) : ℝ :=
  pMean p (fun i => (m i - pMean p m) * y0 i) / pMean p (fun i => (m i - pMean p m) ^ 2)

/-- `τ* = E[y(1) - y(0)]`. -/
def tauStar (p y0 y1 : Fin N → ℝ) : ℝ := pMean p y1 - pMean p y0

/-- `η* = Ω⁻¹E[(m - μ)y(1)] - Ω⁻¹E[(m - μ)y(0)]`. -/
noncomputable def etaStar (p m y0 y1 : Fin N → ℝ) : ℝ :=
  (pMean p (fun i => (m i - pMean p m) * y1 i) - pMean p (fun i => (m i - pMean p m) * y0 i)) /
    pMean p (fun i => (m i - pMean p m) ^ 2)

/-- The residual `ε = y - w'γ*` of Lemma 6.2. -/
noncomputable def lsResStar (p m y0 y1 : Fin N → ℝ) (ρ : ℝ) : Fin N → ℝ → ℝ :=
  lsRes p m y0 y1 ρ (alphaStar p y0 y1 ρ) (zetaStar p m y0) (tauStar p y0 y1) (etaStar p m y0 y1)

lemma sum_centered (p m : Fin N → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * (m i - pMean p m) = 0 := by
  have h : ∑ i, p i * (m i - pMean p m) = ∑ i, p i * m i - (∑ i, p i) * pMean p m := by
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, hp, one_mul]
  simp [pMean]

lemma moment_one (p m y0 y1 : Fin N → ℝ) (ρ a z t e : ℝ) :
    popEx p ρ (lsRes p m y0 y1 ρ a z t e) =
      ρ * ∑ i, p i * y1 i + (1 - ρ) * ∑ i, p i * y0 i - a * ∑ i, p i -
        (z + ρ * e) * ∑ i, p i * (m i - pMean p m) := by
  simp only [popEx, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsRes, lsFit, yObs]
  ring

lemma moment_two (p m y0 y1 : Fin N → ℝ) (ρ a z t e : ℝ) :
    popEx p ρ (fun i T => (m i - pMean p m) * lsRes p m y0 y1 ρ a z t e i T) =
      ρ * ∑ i, p i * ((m i - pMean p m) * y1 i) +
        (1 - ρ) * ∑ i, p i * ((m i - pMean p m) * y0 i) - a * ∑ i, p i * (m i - pMean p m) -
        (z + ρ * e) * ∑ i, p i * (m i - pMean p m) ^ 2 := by
  simp only [popEx, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsRes, lsFit, yObs]
  ring

lemma moment_three (p m y0 y1 : Fin N → ℝ) (ρ a z t e : ℝ) :
    popEx p ρ (fun i T => (T - ρ) * lsRes p m y0 y1 ρ a z t e i T) =
      ρ * (1 - ρ) * ∑ i, p i * y1 i - ρ * (1 - ρ) * ∑ i, p i * y0 i -
        ρ * (1 - ρ) * t * ∑ i, p i - ρ * (1 - ρ) * e * ∑ i, p i * (m i - pMean p m) := by
  simp only [popEx, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsRes, lsFit, yObs]
  ring

lemma moment_four (p m y0 y1 : Fin N → ℝ) (ρ a z t e : ℝ) :
    popEx p ρ (fun i T => T * (m i - pMean p m) * lsRes p m y0 y1 ρ a z t e i T) =
      ρ * ∑ i, p i * ((m i - pMean p m) * y1 i) -
        ρ * (a + (1 - ρ) * t) * ∑ i, p i * (m i - pMean p m) -
        ρ * (z + e) * ∑ i, p i * (m i - pMean p m) ^ 2 := by
  simp only [popEx, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsRes, lsFit, yObs]
  ring

/-- **Lemma 6.2** (one covariate, finitely supported population): `E[wε] = 0` for each regressor
`w ∈ {1, m - μ, T - ρ, T(m - μ)}`. -/
theorem lsResStar_orthogonal (p m y0 y1 : Fin N → ℝ) (ρ : ℝ) (hp : ∑ i, p i = 1)
    (hΩ : pMean p (fun i => (m i - pMean p m) ^ 2) ≠ 0) :
    popEx p ρ (lsResStar p m y0 y1 ρ) = 0 ∧
      popEx p ρ (fun i T => (m i - pMean p m) * lsResStar p m y0 y1 ρ i T) = 0 ∧
      popEx p ρ (fun i T => (T - ρ) * lsResStar p m y0 y1 ρ i T) = 0 ∧
      popEx p ρ (fun i T => T * (m i - pMean p m) * lsResStar p m y0 y1 ρ i T) = 0 := by
  have hc := sum_centered p m hp
  simp only [lsResStar]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [moment_one, hp, hc]
    simp only [alphaStar, pMean]
    ring
  · rw [moment_two, hc]
    simp only [zetaStar, etaStar, pMean] at hΩ ⊢
    field_simp
    ring
  · rw [moment_three, hp, hc]
    simp only [tauStar, pMean]
    ring
  · rw [moment_four, hc]
    simp only [zetaStar, etaStar, pMean] at hΩ ⊢
    field_simp
    ring

/-- The risk of any coefficients splits around any other coefficients. -/
lemma risk_decomp (p m y0 y1 : Fin N → ℝ) (ρ a z t e a' z' t' e' : ℝ) :
    popEx p ρ (fun i T => lsRes p m y0 y1 ρ a z t e i T ^ 2) =
      popEx p ρ (fun i T => lsRes p m y0 y1 ρ a' z' t' e' i T ^ 2) +
      popEx p ρ (fun i T => (lsFit m (pMean p m) ρ a' z' t' e' i T -
        lsFit m (pMean p m) ρ a z t e i T) ^ 2) +
      2 * (a' - a) * popEx p ρ (lsRes p m y0 y1 ρ a' z' t' e') +
      2 * (z' - z) * popEx p ρ (fun i T => (m i - pMean p m) * lsRes p m y0 y1 ρ a' z' t' e' i T) +
      2 * (t' - t) * popEx p ρ (fun i T => (T - ρ) * lsRes p m y0 y1 ρ a' z' t' e' i T) +
      2 * (e' - e) *
        popEx p ρ (fun i T => T * (m i - pMean p m) * lsRes p m y0 y1 ρ a' z' t' e' i T) := by
  simp only [popEx, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [lsRes, lsFit, yObs]
  ring

/-- **Lemma 6.1**, decomposition: `E[(y - w'γ)²] = E[ε²] + E[(w'(γ* - γ))²]`. -/
theorem popEx_lsRes_sq_eq (p m y0 y1 : Fin N → ℝ) (ρ : ℝ) (hp : ∑ i, p i = 1)
    (hΩ : pMean p (fun i => (m i - pMean p m) ^ 2) ≠ 0) (a z t e : ℝ) :
    popEx p ρ (fun i T => lsRes p m y0 y1 ρ a z t e i T ^ 2) =
      popEx p ρ (fun i T => lsResStar p m y0 y1 ρ i T ^ 2) +
      popEx p ρ (fun i T => (lsFit m (pMean p m) ρ (alphaStar p y0 y1 ρ) (zetaStar p m y0)
        (tauStar p y0 y1) (etaStar p m y0 y1) i T - lsFit m (pMean p m) ρ a z t e i T) ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := lsResStar_orthogonal p m y0 y1 ρ hp hΩ
  simp only [lsResStar] at h1 h2 h3 h4 ⊢
  rw [risk_decomp p m y0 y1 ρ a z t e (alphaStar p y0 y1 ρ) (zetaStar p m y0) (tauStar p y0 y1)
    (etaStar p m y0 y1), h1, h2, h3, h4]
  ring

/-- **Lemma 6.1** (one covariate, finitely supported population): the explicit `γ*` minimizes
the population risk `E[(y - w'γ)²]`, and `α* = E[y]`. -/
theorem popEx_lsResStar_sq_le (p m y0 y1 : Fin N → ℝ) (ρ : ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i,
    0 ≤ p i)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hΩ : pMean p (fun i => (m i - pMean p m) ^ 2) ≠ 0)
    (a z t e : ℝ) :
    popEx p ρ (fun i T => lsResStar p m y0 y1 ρ i T ^ 2) ≤
        popEx p ρ (fun i T => lsRes p m y0 y1 ρ a z t e i T ^ 2) ∧
      popEx p ρ (yObs y0 y1) = alphaStar p y0 y1 ρ := by
  refine ⟨?_, ?_⟩
  · rw [popEx_lsRes_sq_eq p m y0 y1 ρ hp hΩ a z t e, le_add_iff_nonneg_right]
    refine sum_nonneg fun i _ => mul_nonneg (hp0 i) ?_
    have : 0 ≤ 1 - ρ := by linarith
    beta_reduce
    exact add_nonneg (mul_nonneg hρ0 (sq_nonneg _)) (mul_nonneg this (sq_nonneg _))
  · simp only [popEx, yObs, alphaStar, pMean, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring

end LindonHamTingley
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonHamTingley

@[deprecated (since := "2026-12-13")] alias lemma_6_2 := lsResStar_orthogonal
@[deprecated (since := "2026-12-13")] alias lemma_6_1_decomp := popEx_lsRes_sq_eq
@[deprecated (since := "2026-12-13")] alias lemma_6_1 := popEx_lsResStar_sq_le

end ExperimentLib.LindonHamTingley
