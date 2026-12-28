module

public import ExperimentLib.Statistics.Regression.WeightedLeastSquares

/-!
# Vaver and Koehler (2011): the geo-level regression

The setting of [vaver2011]: `N` geos, the pretest response `y_{i,0} > 0`, the ad spend
differential `δ_i`, and the model `y_{i,1} = β₀ + β₁ y_{i,0} + β₂ δ_i + ε_i` (Equation (1)) fit
by weighted least squares with weights `w_i = 1/y_{i,0}`. The parameter of interest is `β₂`, the
return on ad spend.

## Main definitions

* `geoDesign y₀ δ`: the design matrix of Equation (1), columns `1`, `y₀`, `δ`.
* `geoWeights y₀`: the weights `w_i = 1/y_{i,0}`.
* `centeredDesign y₀ δ`: the design of the Appendix's Equations (8) and (9), columns
  `y_{i,0} - ȳ₀` and `δ_i - δ̄` with unweighted means.
* `rhoSq w y₀ δ`: `ρ²_{yδ}` of Equation (5).
* `eq4Var σsq w y₀ δ`: the right side of Equation (4).

## References

* [vaver2011]
-/

@[expose] public section

open Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.VaverKoehler

variable {N : Type*} [Fintype N]

/-- The design matrix of Equation (1): an intercept, the pretest response `y₀`, and the ad
spend differential `δ`. -/
def geoDesign (y₀ δ : N → ℝ) : Matrix N (Fin 3) ℝ := interceptDesign y₀ δ

/-- The weights of Equation (1), `w_i = 1/y_{i,0}`. -/
noncomputable def geoWeights (y₀ : N → ℝ) : N → ℝ := fun i ↦ (y₀ i)⁻¹

omit [Fintype N] in
/-- The mean of Equation (1): `(Xβ)_i = β₀ + β₁ y_{i,0} + β₂ δ_i`. -/
theorem geoDesign_mulVec (y₀ δ : N → ℝ) (β : Fin 3 → ℝ) (i : N) :
    (geoDesign y₀ δ *ᵥ β) i = β 0 + β 1 * y₀ i + β 2 * δ i := by
  simp [geoDesign, interceptDesign, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The design of Equations (8) and (9): the pretest response and the ad spend differential,
each centered by its unweighted mean, with no intercept. -/
noncomputable def centeredDesign (y₀ δ : N → ℝ) : Matrix N (Fin 2) ℝ :=
  Matrix.of fun i ↦ ![y₀ i - uMean y₀, δ i - uMean δ]

/-- `ρ²_{yδ}` of Equation (5), with the unweighted means `ȳ₀`, `δ̄`. -/
noncomputable def rhoSq (w y₀ δ : N → ℝ) : ℝ :=
  wCross w y₀ δ (uMean y₀) (uMean δ) ^ 2 /
    (wCross w y₀ y₀ (uMean y₀) (uMean y₀) * wCross w δ δ (uMean δ) (uMean δ))

/-- The right side of Equation (4): `σ² / ((1 - ρ²_{yδ}) Σ w_i (δ_i - δ̄)²)`. -/
noncomputable def eq4Var (σsq : ℝ) (w y₀ δ : N → ℝ) : ℝ :=
  σsq / ((1 - rhoSq w y₀ δ) * wCross w δ δ (uMean δ) (uMean δ))

end ExperimentLib.VaverKoehler
