/-
The Laplace prior in Deng, Li & Lu (arXiv:1910.03788v2), Eqs. (4)–(8).

Prior `μ ~ Laplace(0, ν²)` (density `(√2 ν)⁻¹ exp(−√2|μ|/ν)`, rate `λ = √2/ν`), noise
`Δ | μ ~ Normal(μ, v)`, `v = σ²/N`, `s = √v`. The paper's Eq. (4) is
  `E(μ | Δ) = w(Δ)(Δ + b) + (1 − w(Δ))(Δ − b)`,   `b = λ v = √2 σ²/(Nν)`,
  `w(Δ) = F(Δ)/(F(Δ) + F(−Δ))`,   `F(Δ) = e^{λΔ} Φ((−Δ − b)/s)`.

This file treats the printed right side for an arbitrary function `F`; `LaplacePosterior.lean` puts
in the paper's own `b`, `w`, `F` and `f` and proves Eqs. (4) and (5) for the Laplace posterior.

The posterior is a two-piece mixture of normals `N(Δ + b, v)` truncated to `μ < 0` (weight `w`)
and `N(Δ − b, v)` truncated to `μ > 0`. Each truncated mean carries a Mills-ratio term; the two
terms cancel exactly because `e^{λΔ} φ((Δ + b)/s) = e^{−λΔ} φ((Δ − b)/s)` (`lap_cancel`). That
identity is why Eq. (4) has no `φ` terms.

Proved here for the right side of Eq. (4), with `F` any positive function:
* it is within `b` of `Δ` (`lapMean_bounded`);
* it is odd in `Δ` (`lapMean_odd`), so it is zero at `Δ = 0`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open Real

/-- The weight `w(Δ) = F(Δ)/(F(Δ) + F(−Δ))` of Eq. (4), for any function `F`. -/
noncomputable def lapW (F : ℝ → ℝ) (Δ : ℝ) : ℝ := F Δ / (F Δ + F (-Δ))

/-- The right side of Eq. (4): `w(Δ)(Δ + b) + (1 − w(Δ))(Δ − b)`. -/
noncomputable def lapMean (b : ℝ) (F : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  lapW F Δ * (Δ + b) + (1 - lapW F Δ) * (Δ - b)

/-- The paper's `F(Δ) = e^{λΔ} Φ((−Δ − b)/s)`, for a given `Φ`. -/
noncomputable def lapF (lam b s : ℝ) (Φ : ℝ → ℝ) (Δ : ℝ) : ℝ := rexp (lam * Δ) * Φ ((-Δ - b) / s)

lemma lapF_pos {lam b s : ℝ} {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x) (Δ : ℝ) : 0 < lapF lam b s Φ Δ := by
  unfold lapF; have := hΦ ((-Δ - b) / s); positivity

lemma lapMean_eq (b : ℝ) (F : ℝ → ℝ) (Δ : ℝ) :
    lapMean b F Δ = Δ + b * (2 * lapW F Δ - 1) := by
  unfold lapMean; ring

lemma lapW_mem {F : ℝ → ℝ} (hF : ∀ x, 0 < F x) (Δ : ℝ) : 0 < lapW F Δ ∧ lapW F Δ < 1 := by
  have h1 := hF Δ; have h2 := hF (-Δ)
  unfold lapW
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- The right side of Eq. (4) is within `b` of `Δ` for every `Δ` and any positive `F`. For the
posterior mean itself see `postMean_laplace_bounded`. -/
theorem lapMean_bounded {b : ℝ} (hb : 0 ≤ b) {F : ℝ → ℝ} (hF : ∀ x, 0 < F x) (Δ : ℝ) :
    |lapMean b F Δ - Δ| ≤ b := by
  rw [lapMean_eq]
  obtain ⟨h0, h1⟩ := lapW_mem hF Δ
  rw [add_sub_cancel_left, abs_le]
  constructor <;> nlinarith

/-- The printed Eq. (4) is odd in `Δ`. -/
theorem lapMean_odd {F : ℝ → ℝ} (hF : ∀ x, 0 < F x) (b Δ : ℝ) :
    lapMean b F (-Δ) = -lapMean b F Δ := by
  have h := (hF Δ).le
  have h' := (hF (-Δ)).le
  have hne : F Δ + F (-Δ) ≠ 0 := by have := hF Δ; positivity
  rw [lapMean_eq, lapMean_eq]
  unfold lapW
  rw [neg_neg, add_comm (F (-Δ))]
  field_simp
  ring

/-- The right side of Eq. (4) is zero at `Δ = 0`. -/
theorem lapMean_zero {F : ℝ → ℝ} (hF : ∀ x, 0 < F x) (b : ℝ) : lapMean b F 0 = 0 := by
  have := lapMean_odd hF b 0
  rw [neg_zero] at this
  linarith

/-- The cancellation behind Eq. (4): with `b = λ s²`,
`e^{λΔ} e^{−((Δ + b)/s)²/2} = e^{−λΔ} e^{−((Δ − b)/s)²/2}`, so the two truncated-normal
Mills-ratio terms in the posterior mean cancel. -/
theorem lap_cancel {lam s : ℝ} (hs : s ≠ 0) (Δ : ℝ) :
    rexp (lam * Δ) * rexp (-((Δ + lam * s ^ 2) / s) ^ 2 / 2)
      = rexp (-(lam * Δ)) * rexp (-((Δ - lam * s ^ 2) / s) ^ 2 / 2) := by
  rw [← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

end DengLiLu
end ExperimentLib
