module

public import ExperimentLib.Statistics.Regression.SimpleRegression
public import ExperimentLib.Statistics.Regression.WeightedLeastSquares
public import Mathlib.Probability.Moments.Variance

/-!
# Kerman, Wang, and Vaver (2017): the cumulative effect and its posterior scale

The time-based regression (TBR) of [kerman2017] regresses the treatment group's time series
`y_t` on the control group's `x_t` over the pretest period (Equation (1)), predicts the
counterfactual `y_t^* = α + β x_t + ε_t^*` over the test period, and sums `y_t - y_t^*` into the
cumulative effect `Δ(T)` (Equation (2)). The Appendix computes its posterior mean (Equations (3)
and (4)), its conditional variance (Equation (5)), and its scale (Equation (6)), and divides by
the cost `c̄ T` for iROAS (Equations (7) and (8)).

Here the test period is a finite type `τ` with `T = card τ` points, and the posterior law of
`(α, β, ε^*)` is any probability measure with the stated first and second moments.

## Main definitions

* `cumEffect`: `Δ(T) = Σ_t (y_t - (α + β x_t + ε_t^*))`.
* `tbrQuad V a`: `v_α + 2 a v_{αβ} + v_β a²`.
* `scaleIROAS`: the scale (8), `(s/c̄)(v_α + 2 x̄_T v_{αβ} + v_β x̄_T² + 1/T)^{1/2}`.

## Main results

* `eq2_sum_sub`, `eq2_printed_counterexample`: Equation (2) with the sign of `ε^*` corrected.
* `eq34`: Equations (3) and (4).
* `eq5`: Equation (5).
* `eq6`: Equation (6).
* `eq7`, `eq8`: Equations (7) and (8).

## References

* [kerman2017], Section 3.2 and Appendix 9.1 and 9.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Matrix ExperimentLib.Statistics.Regression

namespace ExperimentLib.KermanWangVaver

/-- **Equation (2).** The cumulative effect `Δ(T) = Σ_t (y_t - y_t^*)` with the counterfactual
`y_t^* = α + β x_t + ε_t^*`. -/
def cumEffect {τ : Type*} [Fintype τ] (y x : τ → ℝ) (α β : ℝ) (ε : τ → ℝ) : ℝ :=
  ∑ t, (y t - (α + β * x t + ε t))

/-- **Equation (2), corrected.** `Σ_t (y_t - y_t^*) = Σ_t (y_t - (α + β x_t) - ε_t^*)`. -/
theorem eq2_sum_sub {τ : Type*} [Fintype τ] (y x : τ → ℝ) (α β : ℝ) (ε : τ → ℝ) :
    cumEffect y x α β ε = ∑ t, (y t - (α + β * x t) - ε t) := by
  simp only [cumEffect]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Equation (2) as printed.** The last expression `Σ_t (y_t - (α + β x_t) + ε_t^*)` differs
from `Σ_t (y_t - y_t^*)` as soon as `Σ_t ε_t^* ≠ 0`: here one time point with `ε^* = 1`. -/
theorem eq2_printed_counterexample :
    cumEffect (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 0) 0 0 (fun _ ↦ 1) ≠
      ∑ _t : Fin 1, ((0 : ℝ) - (0 + 0 * 0) + 1) := by
  norm_num [cumEffect]

/-- **Equations (3) and (4).** The posterior mean of the cumulative effect:
`E Δ(T) = Σ_t y_t - (T E(α) + (Σ_t x_t) E(β)) = T (ȳ_T - E(α) - x̄_T E(β))`, given that the new
errors have mean zero. -/
theorem eq34 {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype τ] [Nonempty τ] (y x : τ → ℝ) (α β : Ω → ℝ) (ε : τ → Ω → ℝ)
    (hα : Integrable α μ) (hβ : Integrable β μ) (hε : ∀ t, Integrable (ε t) μ)
    (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0) :
    ∫ ω, cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω) ∂μ =
        ∑ t, y t - (Fintype.card τ * ∫ ω, α ω ∂μ + (∑ t, x t) * ∫ ω, β ω ∂μ) ∧
      ∫ ω, cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω) ∂μ =
        Fintype.card τ * ((∑ t, y t) / Fintype.card τ - ∫ ω, α ω ∂μ
          - (∑ t, x t) / Fintype.card τ * ∫ ω, β ω ∂μ) := by
  have hT : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfirst : ∫ ω, cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω) ∂μ =
      ∑ t, y t - (Fintype.card τ * ∫ ω, α ω ∂μ + (∑ t, x t) * ∫ ω, β ω ∂μ) := by
    have hterm : ∀ t, Integrable (fun ω ↦ y t - (α ω + β ω * x t + ε t ω)) μ := fun t ↦
      (integrable_const _).sub ((hα.add (hβ.mul_const _)).add (hε t))
    simp only [cumEffect]
    rw [integral_finsetSum _ fun t _ ↦ hterm t]
    have hval : ∀ t, ∫ ω, (y t - (α ω + β ω * x t + ε t ω)) ∂μ =
        y t - (∫ ω, α ω ∂μ + (∫ ω, β ω ∂μ) * x t) := by
      intro t
      have h1 : Integrable (fun ω ↦ α ω + β ω * x t) μ := hα.add (hβ.mul_const _)
      have h2 : Integrable (fun ω ↦ α ω + β ω * x t + ε t ω) μ := h1.add (hε t)
      have h3 : Integrable (fun ω ↦ β ω * x t) μ := hβ.mul_const _
      rw [integral_sub (integrable_const _) h2, integral_add h1 (hε t), integral_add hα h3,
        integral_mul_const, hε0 t, integral_const]
      simp
    simp only [hval, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  field_simp
  ring

/-- **Equation (5).** The variance of the cumulative effect given `σ`:
`Var(Δ(T)|σ) = T² Var(α) + Var(β)(Σ_t x_t)² + 2T Cov(α, β)(Σ_t x_t) + T σ²`, when the new errors
are uncorrelated with each other and with `(α, β)` and have variance `σ²`. -/
theorem eq5 {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype τ] [DecidableEq τ] (y x : τ → ℝ) (α β : Ω → ℝ) (ε : τ → Ω → ℝ)
    (hα : MemLp α 2 μ) (hβ : MemLp β 2 μ) (hε : ∀ t, MemLp (ε t) 2 μ) (σsq : ℝ)
    (hεε : ∀ t t', cov[ε t, ε t'; μ] = if t = t' then σsq else 0)
    (hαε : ∀ t, cov[α, ε t; μ] = 0) (hβε : ∀ t, cov[β, ε t; μ] = 0) :
    Var[fun ω ↦ cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω); μ] =
      (Fintype.card τ : ℝ) ^ 2 * Var[α; μ] + Var[β; μ] * (∑ t, x t) ^ 2
        + 2 * Fintype.card τ * cov[α, β; μ] * (∑ t, x t) + Fintype.card τ * σsq := by
  classical
  set T : ℝ := (Fintype.card τ : ℝ)
  set S : ℝ := ∑ t, x t
  -- the random vector `(α, β, ε)` and the linear map `(T, S, 1, …, 1)`
  let U : Ω → Fin 2 ⊕ τ → ℝ := fun ω ↦ Sum.elim ![α ω, β ω] fun t ↦ ε t ω
  let A : Matrix Unit (Fin 2 ⊕ τ) ℝ := Matrix.of fun _ ↦ Sum.elim ![T, S] fun _ ↦ 1
  let C : Matrix (Fin 2 ⊕ τ) (Fin 2 ⊕ τ) ℝ := Matrix.of fun i j ↦
    cov[fun ω ↦ U ω i, fun ω ↦ U ω j; μ]
  have hU : ∀ i, MemLp (fun ω ↦ U ω i) 2 μ := by
    intro i
    rcases i with i | t
    · fin_cases i
      · exact hα
      · exact hβ
    · exact hε t
  have hAU : ∀ ω, (A *ᵥ U ω) () = T * α ω + S * β ω + ∑ t, ε t ω := by
    intro ω
    simp [A, U, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hΔ : (fun ω ↦ cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω)) =
      fun ω ↦ ∑ t, y t - (A *ᵥ U ω) () := by
    funext ω
    rw [hAU, cumEffect]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, T, S]
    ring
  have hmeas : AEStronglyMeasurable (fun ω ↦ (A *ᵥ U ω) ()) μ := by
    have hZ := ((hα.const_mul T).add (hβ.const_mul S)).add
      (memLp_finsetSum' Finset.univ fun t _ ↦ hε t)
    convert hZ.aestronglyMeasurable using 1
    funext ω
    rw [hAU]
    simp
  rw [hΔ, variance_const_sub hmeas, ← covariance_self hmeas.aemeasurable,
    cov_mulVec_eq A C U hU (fun i i' ↦ rfl)]
  have hvα : cov[α, α; μ] = Var[α; μ] := covariance_self hα.aestronglyMeasurable.aemeasurable
  have hvβ : cov[β, β; μ] = Var[β; μ] := covariance_self hβ.aestronglyMeasurable.aemeasurable
  have hβα : cov[β, α; μ] = cov[α, β; μ] := covariance_comm _ _
  have hεα : ∀ t, cov[ε t, α; μ] = 0 := fun t ↦ by rw [covariance_comm, hαε]
  have hεβ : ∀ t, cov[ε t, β; μ] = 0 := fun t ↦ by rw [covariance_comm, hβε]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, A, C]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, U, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hεε, hαε,
    hβε, hεα, hεβ, hvα, hvβ, hβα]
  simp [T]
  ring

/-- `v_α + 2 a v_{αβ} + v_β a²` for a `2 × 2` matrix `V`. -/
def tbrQuad (V : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) : ℝ :=
  V 0 0 + 2 * a * V 0 1 + V 1 1 * a ^ 2

/-- **Equation (6).** With `Var(α), Var(β), Cov(α, β)` the entries of `σ² V` and
`Σ_t x_t = T x̄_T`, the square root of Equation (5) is
`T σ (v_α + 2 x̄_T v_{αβ} + v_β x̄_T² + 1/T)^{1/2}`. -/
theorem eq6 (V : Matrix (Fin 2) (Fin 2) ℝ) (T σ xbar : ℝ) (hT : 0 < T) (hσ : 0 ≤ σ) :
    Real.sqrt (T ^ 2 * (σ ^ 2 * V 0 0) + (σ ^ 2 * V 1 1) * (T * xbar) ^ 2
        + 2 * T * (σ ^ 2 * V 0 1) * (T * xbar) + T * σ ^ 2) =
      T * σ * Real.sqrt (tbrQuad V xbar + 1 / T) := by
  have h : T ^ 2 * (σ ^ 2 * V 0 0) + (σ ^ 2 * V 1 1) * (T * xbar) ^ 2
      + 2 * T * (σ ^ 2 * V 0 1) * (T * xbar) + T * σ ^ 2 =
        (T * σ) ^ 2 * (tbrQuad V xbar + 1 / T) := by
    simp only [tbrQuad]; field_simp; ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hT.le hσ)]

/-- **Equation (8).** The scale of the posterior of iROAS,
`(s/c̄)(v_α + 2 x̄_T v_{αβ} + v_β x̄_T² + 1/T)^{1/2}`. -/
noncomputable def scaleIROAS (V : Matrix (Fin 2) (Fin 2) ℝ) (s cbar T xbar : ℝ) : ℝ :=
  s / cbar * Real.sqrt (tbrQuad V xbar + 1 / T)

/-- **Equation (8).** Equation (6) divided by the cost `c̄ T` is the scale `scaleIROAS`. -/
theorem eq8 (V : Matrix (Fin 2) (Fin 2) ℝ) (s cbar T xbar : ℝ) (hT : T ≠ 0) :
    T * s * Real.sqrt (tbrQuad V xbar + 1 / T) / (cbar * T) = scaleIROAS V s cbar T xbar := by
  rw [scaleIROAS]
  rcases eq_or_ne cbar 0 with h | h
  · simp [h]
  · field_simp

/-- **Equation (7).** The posterior mean of `Δ(T)` divided by the cost `c̄ T` is
`(1/c̄)(ȳ_T - E(α) - x̄_T E(β))`. -/
theorem eq7 {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype τ] [Nonempty τ] (y x : τ → ℝ) (α β : Ω → ℝ) (ε : τ → Ω → ℝ)
    (hα : Integrable α μ) (hβ : Integrable β μ) (hε : ∀ t, Integrable (ε t) μ)
    (hε0 : ∀ t, ∫ ω, ε t ω ∂μ = 0) (cbar : ℝ) :
    (∫ ω, cumEffect y x (α ω) (β ω) (fun t ↦ ε t ω) ∂μ) / (cbar * Fintype.card τ) =
      1 / cbar * ((∑ t, y t) / Fintype.card τ - ∫ ω, α ω ∂μ
        - (∑ t, x t) / Fintype.card τ * ∫ ω, β ω ∂μ) := by
  have hT : (Fintype.card τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [(eq34 y x α β ε hα hβ hε hε0).2]
  rcases eq_or_ne cbar 0 with h | h
  · simp [h]
  · field_simp

end ExperimentLib.KermanWangVaver
