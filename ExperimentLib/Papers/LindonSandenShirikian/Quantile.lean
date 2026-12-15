/-
The quantile band of eq. (7) (Lindon, Sanden & Shirikian, arXiv:2205.14762v2, §3.2.2).

Quantiles take values in `EReal`: `sup {x : F_n(x) ≤ p}` is `+∞` for `p ≥ 1`, and the paper sets
`Q_n^→(p) = inf 𝒳 = −∞` for `p ≤ 0`.

* `qUpper G p = sup {x : G(x) ≤ p}` (the paper's `Q_n`), `qLower G p = sup {x : G(x) < p}` for
  `p > 0` and `−∞` otherwise (`Q_n^→`).
* `quantile F p = inf {x : F(x) ≥ p}`, the left-continuous quantile function, and
  `quantileR F p = sup {x : F(x) ≤ p}`, the right-continuous one. The paper does not say which
  `Q` it means; the band covers both.
* `quantile_band`, `quantileR_band` (**eq. (7)** on the event `‖F_n − F‖∞ ≤ ε`):
  `Q_n^→(p − ε) ≤ Q(p) ≤ Q_n(p + ε)` for every `p`. Only the lower bound for the left-continuous
  `Q` uses that `F` is nondecreasing.
* `measure_quantile_band_fail_le`: with the DKW inequality and `ε = ε_n(α)`, the band fails with
  probability at most `α`.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Probability
public import Mathlib.Data.EReal.Basic

@[expose] public section

open MeasureTheory Set

namespace ExperimentLib
namespace LindonSandenShirikian

/-- The upper empirical quantile `Q_n(p) = sup {x : F_n(x) ≤ p}` of eq. (7). -/
noncomputable def qUpper (G : ℝ → ℝ) (p : ℝ) : EReal := sSup ((↑) '' {x : ℝ | G x ≤ p})

/-- The lower empirical quantile `Q_n^→(p) = sup {x : F_n(x) < p}` for `p > 0`, and `−∞`
otherwise (eq. (7)). -/
noncomputable def qLower (G : ℝ → ℝ) (p : ℝ) : EReal :=
  if 0 < p then sSup ((↑) '' {x : ℝ | G x < p}) else ⊥

/-- The left-continuous quantile function `Q(p) = inf {x : F(x) ≥ p}`. -/
noncomputable def quantile (F : ℝ → ℝ) (p : ℝ) : EReal := sInf ((↑) '' {x : ℝ | p ≤ F x})

/-- The right-continuous quantile function `Q⁺(p) = sup {x : F(x) ≤ p}`. -/
noncomputable def quantileR (F : ℝ → ℝ) (p : ℝ) : EReal := sSup ((↑) '' {x : ℝ | F x ≤ p})

variable {G F : ℝ → ℝ} {ε : ℝ}

/-- Upper half of eq. (7) for the left-continuous `Q`: `Q(p) ≤ Q_n(p + ε)`. -/
theorem quantile_le_qUpper (hW : Within G F ε) (p : ℝ) : quantile F p ≤ qUpper G (p + ε) := by
  by_contra h
  push Not at h
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hFy : F y < p := by
    by_contra hcon
    push Not at hcon
    have : quantile F p ≤ (y : EReal) := sInf_le ⟨y, hcon, rfl⟩
    exact absurd (lt_of_lt_of_le hy2 this) (lt_irrefl _)
  have hGy : G y ≤ p + ε := by
    have := (abs_le.1 (hW y)).2
    linarith
  have : (y : EReal) ≤ qUpper G (p + ε) := le_sSup ⟨y, hGy, rfl⟩
  exact absurd (lt_of_le_of_lt this hy1) (lt_irrefl _)

/-- Lower half of eq. (7) for the left-continuous `Q`: `Q_n^→(p − ε) ≤ Q(p)`, for nondecreasing
`F`. -/
theorem qLower_le_quantile (hW : Within G F ε) (hF : Monotone F) (p : ℝ) :
    qLower G (p - ε) ≤ quantile F p := by
  unfold qLower
  split_ifs with hp
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    have hFx : F x < p := by
      have := (abs_le.1 (hW x)).1
      simp only [mem_ofPred_eq] at hx
      linarith
    rw [EReal.coe_le_coe_iff]
    by_contra hxy
    push Not at hxy
    have := hF hxy.le
    simp only [mem_ofPred_eq] at hy
    linarith
  · exact bot_le

/-- **Eq. (7)** on the event `‖F_n − F‖∞ ≤ ε`, for the left-continuous quantile:
`Q_n^→(p − ε) ≤ Q(p) ≤ Q_n(p + ε)` for every `p`. -/
theorem quantile_band (hW : Within G F ε) (hF : Monotone F) (p : ℝ) :
    qLower G (p - ε) ≤ quantile F p ∧ quantile F p ≤ qUpper G (p + ε) :=
  ⟨qLower_le_quantile hW hF p, quantile_le_qUpper hW p⟩

/-- **Eq. (7)** for the right-continuous quantile; monotonicity of `F` is not needed. -/
theorem quantileR_band (hW : Within G F ε) (p : ℝ) :
    qLower G (p - ε) ≤ quantileR F p ∧ quantileR F p ≤ qUpper G (p + ε) := by
  constructor
  · unfold qLower
    split_ifs with hp
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      refine le_sSup ⟨x, ?_, rfl⟩
      have := (abs_le.1 (hW x)).1
      simp only [mem_ofPred_eq] at hx ⊢
      linarith
    · exact bot_le
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_sSup ⟨x, ?_, rfl⟩
    have := (abs_le.1 (hW x)).2
    simp only [mem_ofPred_eq] at hx ⊢
    linarith

/-- **Eq. (7)** with the DKW inequality: the quantile band at radius `ε_n(α)` fails with
probability at most `α`. -/
theorem measure_quantile_band_fail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Fn : ℕ → Ω → ℝ → ℝ}
    (h : DKW μ Fn F) (hF : Monotone F) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    μ {ω | ¬ ∀ p, qLower (Fn n ω) (p - dkwEps n α) ≤ quantile F p ∧
        quantile F p ≤ qUpper (Fn n ω) (p + dkwEps n α)} ≤ ENNReal.ofReal α :=
  of_bands (fun _ hω p => quantile_band hω hF p) (band_fail_le h hn hα0 hα2)

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias eq7_prob := measure_quantile_band_fail_le

end ExperimentLib.LindonSandenShirikian
