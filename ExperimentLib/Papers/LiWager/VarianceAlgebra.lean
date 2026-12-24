/-
Li & Wager (arXiv:2007.13302v6), variance algebra of Theorem 4, §5 and Proposition 32.

The two forms of the Hájek variance (`lw_hajek_var_eq`), the Hájek-versus-HT criterion
(`lw_hajek_le_ht_iff`), eq. `CS_bound` (`lw_cs_bound`) and the identity in the proof of
Proposition 32 (`lw_var_identity`). All are for square-integrable random variables on an arbitrary
probability space; in the paper `R` and `Q` are functions of the type `Uᵢ` and the outcome
function `fᵢ`.
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Dependence.Correlation

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib

/-! ### §3: the asymptotic-variance algebra -/

section VarAlgebra

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The Hájek variance in two forms.** Theorem `theo:directCLT` gives the Hájek variance as
`Var(R + Q) + (E Q)²` (times `π(1 − π)`); §5 (eq. `dir_recap`) writes it
`V = Var R + 2 Cov(R, Q) + E Q²`. They agree for all square-integrable `R` and `Q`. -/
theorem lw_hajek_var_eq {R Q : Ω → ℝ} (hR : MemLp R 2 μ) (hQ : MemLp Q 2 μ) :
    Var[fun ω => R ω + Q ω; μ] + (∫ ω, Q ω ∂μ) ^ 2
      = Var[R; μ] + 2 * cov[R, Q; μ] + ∫ ω, Q ω ^ 2 ∂μ := by
  have h : Var[fun ω => R ω + Q ω; μ] = Var[R; μ] + 2 * cov[R, Q; μ] + Var[Q; μ] :=
    variance_add hR hQ
  have hv : Var[Q; μ] = ∫ ω, Q ω ^ 2 ∂μ - (∫ ω, Q ω ∂μ) ^ 2 := variance_eq_sub hQ
  rw [h, hv]
  ring

/-- **Hájek versus HT (Theorem `theo:directCLT`).** For square-integrable `R` and `Q`, the Hájek
variance `Var(R + Q) + (E Q)²` is at most the HT variance `E[(R + Q)²]` iff
`(E Q)² ≤ (E[R + Q])²`. -/
theorem lw_hajek_le_ht_iff {R Q : Ω → ℝ} (hR : MemLp R 2 μ) (hQ : MemLp Q 2 μ) :
    Var[fun ω => R ω + Q ω; μ] + (∫ ω, Q ω ∂μ) ^ 2 ≤ ∫ ω, (R ω + Q ω) ^ 2 ∂μ
      ↔ (∫ ω, Q ω ∂μ) ^ 2 ≤ (∫ ω, (R ω + Q ω) ∂μ) ^ 2 := by
  have hv : Var[fun ω => R ω + Q ω; μ]
      = ∫ ω, (R ω + Q ω) ^ 2 ∂μ - (∫ ω, (R ω + Q ω) ∂μ) ^ 2 := variance_eq_sub (hR.add hQ)
  rw [hv]
  constructor <;> intro h <;> linarith

/-- **Eq. `CS_bound`.** For square-integrable `R` and `Q`, with `V₀ = Var R`,
`V = Var R + 2 Cov(R, Q) + E Q² ≤ V₀ + 2√(V₀ E Q²) + E Q²`. The Cauchy–Schwarz step is PaperLib's
`covariance_sq_le_variance_mul`. -/
theorem lw_cs_bound {R Q : Ω → ℝ} (hR : MemLp R 2 μ) (hQ : MemLp Q 2 μ) :
    Var[R; μ] + 2 * cov[R, Q; μ] + ∫ ω, Q ω ^ 2 ∂μ
      ≤ Var[R; μ] + 2 * Real.sqrt (Var[R; μ] * ∫ ω, Q ω ^ 2 ∂μ) + ∫ ω, Q ω ^ 2 ∂μ := by
  have hv : Var[Q; μ] = ∫ ω, Q ω ^ 2 ∂μ - (∫ ω, Q ω ∂μ) ^ 2 := variance_eq_sub hQ
  have hle : Var[Q; μ] ≤ ∫ ω, Q ω ^ 2 ∂μ := by rw [hv]; linarith [sq_nonneg (∫ ω, Q ω ∂μ)]
  have hc : cov[R, Q; μ] ^ 2 ≤ Var[R; μ] * ∫ ω, Q ω ^ 2 ∂μ :=
    (covariance_sq_le_variance_mul hR hQ).trans
      (mul_le_mul_of_nonneg_left hle (variance_nonneg R μ))
  linarith [Real.le_sqrt_of_sq_le hc]

/-- **The identity in the proof of Proposition `prop:var_estimator`.** For `0 < π < 1` and
square-integrable `f₁`, `f₀`,
`π(1 − π) Var(f₁/π + f₀/(1 − π)) + Var(f₁ − f₀) = Var f₁/π + Var f₀/(1 − π)`: the plug-in variance
of the no-interference analysis targets `π(1 − π)V₀ + σ₀²`. -/
theorem lw_var_identity {f₁ f₀ : Ω → ℝ} (h₁ : MemLp f₁ 2 μ) (h₀ : MemLp f₀ 2 μ) (π : ℝ)
    (hπ0 : 0 < π) (hπ1 : π < 1) :
    π * (1 - π) * Var[fun ω => f₁ ω / π + f₀ ω / (1 - π); μ] + Var[fun ω => f₁ ω - f₀ ω; μ]
      = Var[f₁; μ] / π + Var[f₀; μ] / (1 - π) := by
  have hq : (1 - π) ≠ 0 := sub_ne_zero.mpr hπ1.ne'
  have hp : π ≠ 0 := hπ0.ne'
  have e1 : Var[fun ω => f₁ ω / π + f₀ ω / (1 - π); μ]
      = Var[fun ω => π⁻¹ * f₁ ω; μ] + 2 * cov[fun ω => π⁻¹ * f₁ ω, fun ω => (1 - π)⁻¹ * f₀ ω; μ]
        + Var[fun ω => (1 - π)⁻¹ * f₀ ω; μ] := by
    rw [← variance_add (h₁.const_mul _) (h₀.const_mul _)]
    congr 1
    funext ω
    simp only [Pi.add_apply]
    ring
  have e2 : Var[fun ω => f₁ ω - f₀ ω; μ] = Var[f₁; μ] - 2 * cov[f₁, f₀; μ] + Var[f₀; μ] :=
    variance_sub h₁ h₀
  rw [e1, e2, covariance_const_mul_left, covariance_const_mul_right, variance_const_mul,
    variance_const_mul]
  field_simp
  ring

end VarAlgebra

end ExperimentLib
