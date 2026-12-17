/-
The shrinkage estimator of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1), Eq. (1), and its
deterministic properties.

For `K` arms with observed means `mₖ` and squared standard errors `σₖ²`, Eq. (1) is

  `mₖᴶˢ = m̄ + (1 − ξₖ)(mₖ − m̄)`, `ξₖ = min(σₖ² (K − 3) / s², 1)`, `s² = ∑ₖ (mₖ − m̄)²`.

* `js_sub_self`: `mₖᴶˢ − mₖ = −ξₖ (mₖ − m̄)`.
* `abs_js_sub_le`: for `K ≥ 3`, `|mₖᴶˢ − mₖ| ≤ √(σₖ² (K − 3))` for every data vector. The paper's
  consistency argument (§2) needs `(K − 3)/s²` to converge to a constant, which fails when all
  `μₖ` are equal; this bound gives consistency without it (`tendstoInMeasure_js`).
* `xi_scale_free`: with equal true means and equal `σ²`, `ξₖ` does not depend on `σ`, so it does
  not tend to zero as the sample grows (the step of §2 that fails).
* `js_eq_self_of_card_three`: at `K = 3` the estimator is the sample mean, so it cannot improve
  on it (§3.1 reports gains "so long as there are three arms").
* `xi_neg_of_card_lt_three`: at `K ≤ 2`, `ξₖ < 0` and Eq. (1) moves arms away from `m̄`.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory

namespace ExperimentLib
namespace DimmeryBakshySekhon

variable {ι : Type*} [Fintype ι]

/-- The grand mean `m̄ = K⁻¹ ∑ₖ mₖ`. -/
noncomputable def mbar (m : ι → ℝ) : ℝ := (∑ k, m k) / Fintype.card ι

/-- The spread `s² = ∑ₖ (mₖ − m̄)²` (a sum, not a sample variance). -/
noncomputable def s2 (m : ι → ℝ) : ℝ := ∑ k, (m k - mbar m) ^ 2

/-- The shrinkage factor of Eq. (1), `ξₖ = min(σₖ² (K − 3) / s², 1)`. Lean's `x / 0 = 0` makes
`ξₖ = 0` when `s² = 0`, where every arm equals `m̄` and the value of `ξₖ` does not matter. -/
noncomputable def xi (σ2 : ι → ℝ) (m : ι → ℝ) (k : ι) : ℝ :=
  min (σ2 k * ((Fintype.card ι : ℝ) - 3) / s2 m) 1

/-- Eq. (1): the positive-part James–Stein estimator `mₖᴶˢ = m̄ + (1 − ξₖ)(mₖ − m̄)`. -/
noncomputable def js (σ2 : ι → ℝ) (m : ι → ℝ) (k : ι) : ℝ :=
  mbar m + (1 - xi σ2 m k) * (m k - mbar m)

lemma s2_nonneg (m : ι → ℝ) : 0 ≤ s2 m := sum_nonneg fun _ _ => sq_nonneg _

lemma js_sub_self (σ2 m : ι → ℝ) (k : ι) :
    js σ2 m k - m k = -(xi σ2 m k * (m k - mbar m)) := by
  unfold js; ring

lemma xi_nonneg {σ2 : ι → ℝ} (m : ι → ℝ) {k : ι} (hK : 3 ≤ Fintype.card ι) (hσ : 0 ≤ σ2 k) :
    0 ≤ xi σ2 m k := by
  have hK' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  exact le_min (div_nonneg (mul_nonneg hσ (by linarith)) (s2_nonneg m)) zero_le_one

lemma xi_le_one (σ2 m : ι → ℝ) (k : ι) : xi σ2 m k ≤ 1 := min_le_right _ _

lemma sq_sub_mbar_le_s2 (m : ι → ℝ) (k : ι) : (m k - mbar m) ^ 2 ≤ s2 m :=
  single_le_sum (f := fun j => (m j - mbar m) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)

/-- The shrinkage step is bounded by `√(σₖ² (K − 3))` whatever the data. -/
theorem sq_js_sub_le {σ2 : ι → ℝ} (m : ι → ℝ) {k : ι} (hK : 3 ≤ Fintype.card ι)
    (hσ : 0 ≤ σ2 k) : (js σ2 m k - m k) ^ 2 ≤ σ2 k * ((Fintype.card ι : ℝ) - 3) := by
  have hK' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  set a := σ2 k * ((Fintype.card ι : ℝ) - 3) with ha_def
  have ha : 0 ≤ a := mul_nonneg hσ (by linarith)
  set S := s2 m
  have hd := sq_sub_mbar_le_s2 m k
  have hξ0 := xi_nonneg m hK hσ
  have hξ1 := xi_le_one σ2 m k
  rw [js_sub_self, neg_sq, mul_pow]
  rcases (s2_nonneg m).lt_or_eq with hS | hS
  · have hξa : xi σ2 m k ≤ a / S := min_le_left _ _
    calc xi σ2 m k ^ 2 * (m k - mbar m) ^ 2 ≤ xi σ2 m k ^ 2 * S :=
          mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      _ ≤ xi σ2 m k * (a / S) * S := by
          apply mul_le_mul_of_nonneg_right _ hS.le
          rw [sq]; exact mul_le_mul_of_nonneg_left hξa hξ0
      _ = xi σ2 m k * a := by rw [mul_assoc, div_mul_cancel₀ _ hS.ne']
      _ ≤ a := by nlinarith
  · have : (m k - mbar m) ^ 2 = 0 := le_antisymm (hS ▸ hd) (sq_nonneg _)
    rw [this, mul_zero]; exact ha

/-- `|mₖᴶˢ − mₖ| ≤ √(σₖ² (K − 3))` for every data vector, `K ≥ 3`. -/
theorem abs_js_sub_le {σ2 : ι → ℝ} (m : ι → ℝ) {k : ι} (hK : 3 ≤ Fintype.card ι)
    (hσ : 0 ≤ σ2 k) : |js σ2 m k - m k| ≤ Real.sqrt (σ2 k * ((Fintype.card ι : ℝ) - 3)) :=
  Real.abs_le_sqrt (sq_js_sub_le m hK hσ)

/-- At `K = 3` the factor `K − 3` vanishes and Eq. (1) returns the sample means. -/
theorem js_eq_self_of_card_three (σ2 m : ι → ℝ) (k : ι) (hK : Fintype.card ι = 3) :
    js σ2 m k = m k := by
  have hξ : xi σ2 m k = 0 := by
    unfold xi; rw [hK]; norm_num
  unfold js; rw [hξ]; ring

/-- At `K ≤ 2` with `σₖ² > 0` and `s² > 0`, `ξₖ < 0`: Eq. (1) expands away from `m̄`. -/
theorem xi_neg_of_card_lt_three {σ2 m : ι → ℝ} {k : ι} (hK : Fintype.card ι < 3)
    (hσ : 0 < σ2 k) (hS : 0 < s2 m) : xi σ2 m k < 0 := by
  have hK' : (Fintype.card ι : ℝ) < 3 := by exact_mod_cast hK
  exact (min_le_left _ _).trans_lt (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hσ (by linarith))
    hS)

lemma mbar_affine [Nonempty ι] (c σ : ℝ) (x : ι → ℝ) :
    mbar (fun k => c + σ * x k) = c + σ * mbar x := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mbar
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  field_simp

lemma s2_affine [Nonempty ι] (c σ : ℝ) (x : ι → ℝ) : s2 (fun k => c + σ * x k) = σ ^ 2 * s2 x := by
  unfold s2; rw [mbar_affine, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- §2's consistency step fails at equal means: with `mₖ = c + σ xₖ` (equal true means, common
standard error `σ`), the factor `ξₖ` is the same for every `σ ≠ 0`, so it does not tend to zero. -/
theorem xi_scale_free [Nonempty ι] (c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ι → ℝ) (k : ι) :
    xi (fun _ => σ ^ 2) (fun j => c + σ * x j) k = xi (fun _ => 1) x k := by
  unfold xi; rw [s2_affine]
  congr 1
  have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [mul_div_mul_left _ _ this, one_mul]

/-- Pointwise form of consistency: `|mₖᴶˢ − μₖ| ≤ |mₖ − μₖ| + √(σₖ² (K − 3))`. -/
theorem abs_js_sub_target_le {σ2 : ι → ℝ} (m : ι → ℝ) {k : ι} (μk : ℝ)
    (hK : 3 ≤ Fintype.card ι) (hσ : 0 ≤ σ2 k) :
    |js σ2 m k - μk| ≤ |m k - μk| + Real.sqrt (σ2 k * ((Fintype.card ι : ℝ) - 3)) := by
  calc |js σ2 m k - μk| = |(m k - μk) + (js σ2 m k - m k)| := by ring_nf
    _ ≤ |m k - μk| + |js σ2 m k - m k| := abs_add_le _ _
    _ ≤ _ := by gcongr; exact abs_js_sub_le m hK hσ

/-- Consistency of Eq. (1) (§2), for any configuration of true means: if `mₖ⁽ⁿ⁾ → μₖ` in
probability and the squared standard error `σₖ²⁽ⁿ⁾ → 0`, then `mₖᴶˢ⁽ⁿ⁾ → μₖ` in probability. The
other arms' standard errors need not shrink and `s²` need not converge. -/
theorem tendstoInMeasure_js {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ → Ω → ι → ℝ) (σ2 : ℕ → ι → ℝ) (μk : ℝ) (k : ι) (hK : 3 ≤ Fintype.card ι)
    (hσ : ∀ n j, 0 ≤ σ2 n j) (hσk : Tendsto (fun n => σ2 n k) atTop (𝓝 0))
    (hM : TendstoInMeasure P (fun n ω => M n ω k) atTop (fun _ => μk)) :
    TendstoInMeasure P (fun n ω => js (σ2 n) (M n ω) k) atTop (fun _ => μk) := by
  intro ε hε
  set c : ℝ := (Fintype.card ι : ℝ) - 3
  have hK' : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  have hc : 0 ≤ c := by simp only [c]; linarith
  -- `ε` may be `∞`; work with a finite positive radius below it.
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (2 * δ) ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, h ▸ le_top⟩
    · refine ⟨ε.toReal / 2, by have := ENNReal.toReal_pos hε.ne' h; positivity, ?_⟩
      rw [show 2 * (ε.toReal / 2) = ε.toReal by ring, ENNReal.ofReal_toReal h]
  have hsqrt : Tendsto (fun n => Real.sqrt (σ2 n k * c)) atTop (𝓝 0) := by
    have := (hσk.mul_const c).sqrt
    simpa using this
  have hev : ∀ᶠ n in atTop, Real.sqrt (σ2 n k * c) < δ :=
    (tendsto_order.1 hsqrt).2 δ hδ
  have hδ' : (0 : ENNReal) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hM _ hδ')
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hev] with n hn
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq] at hω ⊢
  have hb := abs_js_sub_target_le (M n ω) μk hK (hσ n k)
  by_contra hlt
  push Not at hlt
  have h1 : |M n ω k - μk| < δ := by
    rwa [ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
  have : ENNReal.ofReal |js (σ2 n) (M n ω) k - μk| < ENNReal.ofReal (2 * δ) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  exact absurd (hω.trans_lt this) (not_lt.2 hδε)

end DimmeryBakshySekhon
end ExperimentLib
