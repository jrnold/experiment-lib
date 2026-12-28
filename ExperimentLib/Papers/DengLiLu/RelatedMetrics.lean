/-
Related metrics in §3.4 (TARwES+) of Deng, Li & Lu (arXiv:1910.03788v2).

With `(μ₁, μ₂) ~ π` and `(Δ₁, Δ₂) ~ Normal((μ₁, μ₂), Σ)`, the paper says that the information `Δ₂`
has for `μ₁` "is greater if 1) the correlation between the underlying movement `μ₁` and `μ₂` is
larger, or 2) the correlation between the noises in `Σ` is lower". Take `π` jointly normal with
unit variances and correlation `r`, and noise with unit variances and correlation `ρ`. Then
`Cov(Δ) = [[2, r + ρ], [r + ρ, 2]]` and `Cov(μ₁, Δ) = (1, r)`, so the usual formula for the
conditional variance of jointly normal variables gives `Var(μ₁ | Δ₁, Δ₂)` (`postVarBoth`), and
`Var(μ₁ | Δ₁) = 1/2`. The information in `Δ₂` is the reduction (`infoGain`),
  `(r − ρ)²/(8 − 2(r + ρ)²)`   (`infoGain_eq`).
Both halves of the claim fail (`relatedMetrics_counterexample`): at `ρ = 1/2` raising `r` from `0`
to `1/2` lowers the gain from `1/30` to `0`, and at `r = 0` raising `ρ` from `0` to `9/10` raises it
from `0` to `81/638`.

The conditional-variance formula is the definition here; it is not derived from a joint law.
`postVarBoth_isLeast` shows it is the smallest mean squared error of a linear predictor of `μ₁`
from `(Δ₁, Δ₂)` under these second moments.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open Matrix

/-- `Var(μ₁ | Δ₁, Δ₂) = Var μ₁ − Cov(μ₁, Δ) Cov(Δ)⁻¹ Cov(Δ, μ₁)` for unit prior and noise
variances, movement correlation `r`, and noise correlation `ρ`. -/
noncomputable def postVarBoth (r ρ : ℝ) : ℝ :=
  1 - ![1, r] ⬝ᵥ ((!![2, r + ρ; r + ρ, 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![1, r])

/-- The information `Δ₂` adds about `μ₁`: `Var(μ₁ | Δ₁) − Var(μ₁ | Δ₁, Δ₂)`, with
`Var(μ₁ | Δ₁) = 1 − 1²/2`. -/
noncomputable def infoGain (r ρ : ℝ) : ℝ := (1 - 1 ^ 2 / 2) - postVarBoth r ρ

lemma postVarBoth_eq {r ρ : ℝ} (h : (r + ρ) ^ 2 < 4) :
    postVarBoth r ρ = 1 - (2 - 2 * r * (r + ρ) + 2 * r ^ 2) / (4 - (r + ρ) ^ 2) := by
  have hd : 4 - (r + ρ) ^ 2 ≠ 0 := by linarith
  have hdet : 2 * 2 - (r + ρ) * (r + ρ) = 4 - (r + ρ) ^ 2 := by ring
  unfold postVarBoth
  rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of, hdet,
    Ring.inverse_eq_inv']
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- The information gain in closed form: `(r − ρ)²/(8 − 2(r + ρ)²)`. -/
theorem infoGain_eq {r ρ : ℝ} (h : (r + ρ) ^ 2 < 4) :
    infoGain r ρ = (r - ρ) ^ 2 / (8 - 2 * (r + ρ) ^ 2) := by
  have hd : 4 - (r + ρ) ^ 2 ≠ 0 := by linarith
  have hd' : 8 - 2 * (r + ρ) ^ 2 ≠ 0 := by linarith
  unfold infoGain
  rw [postVarBoth_eq h, show 8 - 2 * (r + ρ) ^ 2 = 2 * (4 - (r + ρ) ^ 2) by ring]
  field_simp
  ring

/-- `postVarBoth r ρ` is the least mean squared error `E(μ₁ − aΔ₁ − bΔ₂)²` over linear predictors,
where the second moments make that error
`1 − 2(a + b r) + 2a² + 2b² + 2ab(r + ρ)`. -/
theorem postVarBoth_isLeast {r ρ : ℝ} (h : (r + ρ) ^ 2 < 4) :
    IsLeast (Set.range fun p : ℝ × ℝ ↦
      1 - 2 * (p.1 + p.2 * r) + 2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 * p.2 * (r + ρ))
      (postVarBoth r ρ) := by
  have hd : 0 < 4 - (r + ρ) ^ 2 := by linarith
  rw [postVarBoth_eq h]
  refine ⟨⟨((2 - r * (r + ρ)) / (4 - (r + ρ) ^ 2), (2 * r - (r + ρ)) / (4 - (r + ρ) ^ 2)), ?_⟩, ?_⟩
  · simp only
    field_simp
    ring
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simp only
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd]
    nlinarith [mul_nonneg hd.le (sq_nonneg (2 * a + (r + ρ) * b - 1)),
      sq_nonneg ((4 - (r + ρ) ^ 2) * b - (2 * r - (r + ρ)))]

/-- **§3.4, counterexample.** (1) At noise correlation `1/2`, raising the movement correlation from
`0` to `1/2` lowers the information gain from `1/30` to `0`. (2) At movement correlation `0`,
lowering the noise correlation from `9/10` to `0` lowers it from `81/638` to `0`. -/
theorem relatedMetrics_counterexample :
    infoGain 0 (1 / 2) = 1 / 30 ∧ infoGain (1 / 2) (1 / 2) = 0 ∧
      infoGain (1 / 2) (1 / 2) < infoGain 0 (1 / 2) ∧
      infoGain 0 (9 / 10) = 81 / 638 ∧ infoGain 0 0 = 0 ∧
      infoGain 0 0 < infoGain 0 (9 / 10) := by
  rw [infoGain_eq (by norm_num), infoGain_eq (by norm_num), infoGain_eq (by norm_num),
    infoGain_eq (by norm_num)]
  norm_num

end DengLiLu
end ExperimentLib
