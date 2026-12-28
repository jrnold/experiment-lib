module

public import ExperimentLib.Papers.LeeSunSunTaylor.Witness
public import ExperimentLib.Statistics.Selective.Lasso

/-!
# Satisfiability witnesses that apply the theorems

Each main theorem applied to the models of `Witness.lean`, with every hypothesis discharged:
`y ~ N(0, I₂)` (the identity on `(ℝ², N(0, I₂))`), `S = I₂`, `η = e₀`, and for the lasso
`X = I₂`, `λ = 1`, `E = {0}`, `s = +1`. The polyhedra `A`, `b` stay arbitrary where the theorem
places no hypothesis on them; the level is `t = 1/2` and the miscoverage `α = 1/2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix

namespace ExperimentLib
namespace LeeSunSunTaylor
namespace WitnessApplied

open ExperimentLib.Statistics.Regression ExperimentLib.Statistics.Selective
open ExperimentLib.Probability

/-- The Gaussian model on `ℝ²`. -/
noncomputable abbrev P₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The direction `η = e₀`. -/
noncomputable abbrev e₀ : Fin 2 → ℝ := Pi.single 0 1

/-- Theorem 4.3 (repaired) for the lasso with `X = I₂`, `λ = 1`, `E = {0}`, `s = +1`. -/
theorem lassoSelects_iff_polyhedron_model (y : Fin 2 → ℝ) :
    LassoSelects exX 1 y exE exS ↔
      (∀ i, (lassoA1 exX exE exS *ᵥ y) i ≤ lassoB1 exX exE 1 exS i) ∧
        ∀ k, (lassoA0 exX exE 1 *ᵥ y) k < lassoB0 exX exE exS k :=
  lassoSelects_iff_polyhedron exX exE one_pos exGram_det abs_exS y

/-- Theorem 5.2 for `y ~ N(0, I₂)`, `η = e₀`, any polyhedron, at `t = 1/2`. -/
theorem polyhedral_pivot_uniform_model {m : Type*} [Fintype m] (A : Matrix m (Fin 2) ℝ)
    (b : m → ℝ) :
    P₂ {ω | (∀ j, (A *ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) j ≤ b j) ∧
        truncCdf (gaussianReal (e₀ ⬝ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp)
            (e₀ ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e₀).toNNReal)
          (polySlice A b (gaussDirection 1 e₀) (residual (gaussDirection 1 e₀) e₀ (id ω).ofLp))
          (e₀ ⬝ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) ≤ 1 / 2} =
      ENNReal.ofReal (1 / 2) *
        P₂ {ω | ∀ j, (A *ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) j ≤ b j} :=
  polyhedral_pivot_uniform measurable_id PosSemidef.one HasLaw.id e₀ (by simp) A b
    (by norm_num) (by norm_num)

/-- Theorem 5.3 (repaired) for `y ~ N(0, I₂)`, `η = e₀`, any countable family of polyhedra, at
`t = 1/2`. -/
theorem union_pivot_uniform_model {m ι : Type*} [Fintype m] [Countable ι]
    (A : ι → Matrix m (Fin 2) ℝ) (b : ι → m → ℝ) :
    P₂ {ω | (∃ s, ∀ j, (A s *ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) j ≤ b s j) ∧
        truncCdf (gaussianReal (e₀ ⬝ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp)
            (e₀ ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e₀).toNNReal)
          (⋃ s, polySlice (A s) (b s) (gaussDirection 1 e₀)
            (residual (gaussDirection 1 e₀) e₀ (id ω).ofLp))
          (e₀ ⬝ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) ≤ 1 / 2} =
      ENNReal.ofReal (1 / 2) *
        P₂ {ω | ∃ s, ∀ j, (A s *ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) j ≤ b s j} :=
  union_pivot_uniform measurable_id PosSemidef.one HasLaw.id e₀ (by simp) A b
    (by norm_num) (by norm_num)

/-- Theorem 6.1 for `y ~ N(0, I₂)`, `η = e₀`, the lasso with `X = I₂`, `λ = 1`, `E = {0}`, and
`α = 1/2`. -/
theorem lasso_model_coverage_model :
    P₂ {ω | LassoModel exX 1 (id ω : EuclideanSpace ℝ (Fin 2)).ofLp exE ∧
        e₀ ⬝ᵥ (0 : EuclideanSpace ℝ (Fin 2)).ofLp ∈
          selectiveCI (e₀ ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ e₀).toNNReal
            (⋃ σ : exE → Bool, polySlice (lassoA exX exE 1 (signOf σ))
              (lassoB exX exE 1 (signOf σ)) (gaussDirection 1 e₀)
              (residual (gaussDirection 1 e₀) e₀ (id ω).ofLp))
            (e₀ ⬝ᵥ (id ω : EuclideanSpace ℝ (Fin 2)).ofLp) (1 / 2)} =
      ENNReal.ofReal (1 - 1 / 2) *
        P₂ {ω | LassoModel exX 1 (id ω : EuclideanSpace ℝ (Fin 2)).ofLp exE} :=
  lasso_model_coverage measurable_id PosSemidef.one HasLaw.id e₀ (by simp) exX exE one_pos
    exGram_det (fun k ↦ Or.inl (witness_lasso.2.1 k)) (by norm_num) (by norm_num)

end WitnessApplied
end LeeSunSunTaylor
end ExperimentLib
