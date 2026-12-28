module

public import ExperimentLib.Papers.MorganRubin.Finite
public import ExperimentLib.Papers.MorganRubin.Precision

/-!
# Morgan and Rubin (2012), Theorem 3.2 for a population with an additive effect

`K` of the `n` units are treated, `y` holds the outcomes without treatment, and the treatment adds
`τ` to each. `NormalModel` says that the difference in the covariate means and the estimator are
jointly normal with the moments that complete randomization gives them. `R²` is the share of the
variance of `y` that its projection on the covariates explains.
With an additive effect it is the same for the outcomes with treatment.

## Main results

* `reduction_population`: **Theorem 3.2** with the `R²` of the outcome and the covariates.
* `reduction_mse_population`: the same for the mean squared error.
* `figure_two`, `figure_three`: the plotted functions, and their monotonicity.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {K : ℕ}

/-- The share of the variance of `y` that `b' x` explains. -/
noncomputable def populationR2 (x : κ → ι → ℝ) (y : ι → ℝ) (b : κ → ℝ) : ℝ :=
  fpVar (comb b x) / fpVar y

/-- The difference in the covariate means `X` and the estimator `T` are jointly normal, with the
means, variances, and covariances of complete randomization with `K` treated units, outcomes `y`
without treatment, and the additive effect `τ`. -/
structure NormalModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : ℕ) (x : κ → ι → ℝ)
    (y : ι → ℝ) (τ : ℝ) (X : Ω → EuclideanSpace ℝ κ) (T : Ω → ℝ) : Prop where
  joint : HasGaussianLaw (fun ω ↦ (X ω, T ω)) P
  covariates : HasLaw X (multivariateGaussian 0
    (Matrix.of fun j k ↦ cov[fun w ↦ diffX x w j, fun w ↦ diffX x w k; creSubsetMeasure ι K])) P
  mean : ∫ ω, T ω ∂P = ∫ w, effectHat (fun i ↦ y i + τ) y w ∂creSubsetMeasure ι K
  cross : ∀ j, cov[fun ω ↦ X ω j, T; P] =
    cov[fun w ↦ diffX x w j, effectHat (fun i ↦ y i + τ) y; creSubsetMeasure ι K]
  variance : Var[T; P] = Var[effectHat (fun i ↦ y i + τ) y; creSubsetMeasure ι K]

section Moments

variable (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

lemma effectHat_additive_ae (y : ι → ℝ) (τ : ℝ) :
    effectHat (fun i ↦ y i + τ) y =ᵐ[creSubsetMeasure ι K] fun w ↦ effectHat y y w + τ := by
  refine (ae_card_true_creSubsetMeasure ι K).mono fun w hw ↦ ?_
  have h := estimate_decomposition (κ := Fin 0) hK hKn hw (fun _ _ ↦ 0) 0 0 τ y
  have h0 := estimate_decomposition (κ := Fin 0) hK hKn hw (fun _ _ ↦ 0) 0 0 0 y
  simp only [comb, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero,
    inner_zero_left] at h h0
  beta_reduce
  rw [show (fun i ↦ y i + τ) = fun i ↦ τ + y i from funext fun i ↦ add_comm _ _, h, add_comm]

lemma mean_additive (y : ι → ℝ) (τ : ℝ) :
    ∫ w, effectHat (fun i ↦ y i + τ) y w ∂creSubsetMeasure ι K = τ := by
  have := isProbabilityMeasure_creSubsetMeasure hKn.le
  rw [integral_congr_ae (effectHat_additive_ae hK hKn y τ), integral_add .of_finite .of_finite,
    mean_effect hK hKn, integral_const, probReal_univ, one_smul, zero_add]

lemma cov_additive (q y : ι → ℝ) (τ : ℝ) :
    cov[effectHat q q, effectHat (fun i ↦ y i + τ) y; creSubsetMeasure ι K] =
      fpCov q y / effSize ι K := by
  simp only [covariance, mean_effect hK hKn, mean_additive hK hKn, sub_zero]
  rw [← cov_effect hK hKn]
  refine integral_congr_ae ((effectHat_additive_ae hK hKn y τ).mono fun w hw ↦ ?_)
  beta_reduce
  rw [hw]
  ring

lemma var_additive (y : ι → ℝ) (τ : ℝ) :
    Var[effectHat (fun i ↦ y i + τ) y; creSubsetMeasure ι K] = fpVar y / effSize ι K := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, mean_additive hK hKn, fpVar_def,
    ← cov_effect hK hKn]
  refine integral_congr_ae ((effectHat_additive_ae hK hKn y τ).mono fun w hw ↦ ?_)
  beta_reduce
  rw [hw]
  ring

end Moments

section Theorem

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Nonempty κ] {x : κ → ι → ℝ} {y : ι → ℝ}
  {τ : ℝ} {X : Ω → EuclideanSpace ℝ κ} {T : Ω → ℝ} (h : NormalModel P K x y τ X T)
  (hK : 0 < K) (hKn : K < Fintype.card ι) (hx : (covX x).PosDef) {b : EuclideanSpace ℝ κ}
  (hb : ∀ j, fpCov (x j) (fun i ↦ y i - comb b x i) = 0)

include h hK hKn hx

omit [Nonempty κ] in
lemma NormalModel.law : HasLaw X (multivariateGaussian 0 ((effSize ι K)⁻¹ • covX x)) P ∧
    ((effSize ι K)⁻¹ • covX x).PosDef := by
  refine ⟨?_, hx.smul (inv_pos.2 (effSize_pos hK hKn))⟩
  have h1 := h.covariates
  simp only [cov_diffX hK hKn] at h1
  exact h1

omit [Nonempty κ] in
lemma NormalModel.var_part (b : EuclideanSpace ℝ κ) :
    Var[fun ω ↦ ⟪b, X ω⟫; P] = fpVar (comb b x) / effSize ι K := by
  obtain ⟨h1, h2⟩ := h.law hK hKn hx
  have hm : AEMeasurable (fun ω ↦ ⟪b, X ω⟫) P :=
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ κ ↦ ⟪b, z⟫).comp_aemeasurable h1.aemeasurable
  rw [← covariance_self hm, cov_linear_initial h1 h2.posSemidef, fpVar_def, fpCov_comb_left,
    dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fpCov_comb_right, mulVec, dotProduct, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, covX_apply, smul_eq_mul]
  ring

include hb

omit [Nonempty κ] in
lemma NormalModel.isProjection : IsProjection P X T b := by
  intro j
  obtain ⟨h1, h2⟩ := h.law hK hKn hx
  have := h.joint.isProbabilityMeasure
  have hXj : MemLp (fun ω ↦ X ω j) 2 P :=
    (h.joint.fst.map_fun (EuclideanSpace.proj (𝕜 := ℝ) j)).memLp_two
  have hbX : MemLp (fun ω ↦ ⟪b, X ω⟫) 2 P := (memLp_parts h.joint).1
  have h3 := cov_linear_initial h1 h2.posSemidef (EuclideanSpace.single j 1) b
  simp only [inner_single] at h3
  have h4 : cov[fun ω ↦ X ω j, T; P] = fpCov (x j) y / effSize ι K := by
    rw [h.cross j]
    exact cov_additive hK hKn (x j) y τ
  have h5 : fpCov (x j) y = fpCov (x j) (comb b x) := by
    have h6 := fpCov_add_left (fun i ↦ y i - comb b x i) (comb b x) (x j)
    simp only [sub_add_cancel] at h6
    rw [fpCov_symm, h6, fpCov_symm, hb j, zero_add, fpCov_symm]
  rw [covariance_fun_sub_right hXj h.joint.snd.memLp_two hbX, h4, h3, h5, fpCov_comb_right]
  simp only [mulVec, dotProduct, PiLp.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.smul_apply, covX_apply, smul_eq_mul]
  rw [Finset.sum_div, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [Nonempty κ] hb in
lemma NormalModel.rSquared_eq (b : EuclideanSpace ℝ κ) :
    rSquared P X T b = populationR2 x y b := by
  rw [rSquared, h.var_part hK hKn hx, h.variance, var_additive hK hKn, populationR2,
    div_div_div_cancel_right₀ (effSize_pos hK hKn).ne']

omit [Nonempty κ] hx hb in
lemma NormalModel.variance_pos (hy : 0 < fpVar y) : 0 < Var[T; P] := by
  rw [h.variance, var_additive hK hKn]
  exact div_pos hy (effSize_pos hK hKn)

/-- **Theorem 3.2**: with an additive effect, and with the difference in the covariate means and the
estimator jointly normal, the criterion `M ≤ a` reduces the variance of the estimator by
`100 (1 - v_a) R²` percent, where `R²` is the squared multiple correlation of the outcome and the
covariates. The vector `b` holds the coefficients of the projection. -/
theorem reduction_population {a : ℝ} (ha : 0 < a) (hy : 0 < fpVar y) :
    100 * (Var[T; P] -
        Var[T; P[|{ω | mahalanobisForm ((effSize ι K)⁻¹ • covX x) (X ω) ≤ a}]]) / Var[T; P] =
      100 * (1 - varFactor (Fintype.card κ) a) * populationR2 x y b := by
  obtain ⟨h1, h2⟩ := h.law hK hKn hx
  rw [← h.rSquared_eq hK hKn hx]
  exact reduction_estimate h.joint h1 h2 (h.isProjection hK hKn hx hb) ha
    (h.variance_pos hK hKn hy)

/-- **Section 3.2**: the estimator has mean `τ` after rerandomization, and the percent reduction in
its mean squared error is the same. -/
theorem reduction_mse_population {a : ℝ} (ha : 0 < a) (hy : 0 < fpVar y) :
    ∫ ω, T ω ∂P[|{ω | mahalanobisForm ((effSize ι K)⁻¹ • covX x) (X ω) ≤ a}] = τ ∧
      100 * (∫ ω, (T ω - τ) ^ 2 ∂P -
          ∫ ω, (T ω - τ) ^ 2 ∂P[|{ω | mahalanobisForm ((effSize ι K)⁻¹ • covX x) (X ω) ≤ a}]) /
          ∫ ω, (T ω - τ) ^ 2 ∂P =
        100 * (1 - varFactor (Fintype.card κ) a) * populationR2 x y b := by
  obtain ⟨h1, h2⟩ := h.law hK hKn hx
  have hp := h.isProjection hK hKn hx hb
  have hm : ∫ ω, T ω ∂P = τ := h.mean.trans (mean_additive hK hKn y τ)
  refine ⟨(mean_estimate h.joint h1 h2 hp ha).trans hm, ?_⟩
  rw [← h.rSquared_eq hK hKn hx]
  exact reduction_mse h.joint h1 h2 hp ha (h.variance_pos hK hKn hy) hm

/-- **Figure 3**: when the share `p` of the randomizations is accepted, the reduction for the
estimator is `100 (1 - v_a) R²` with `a` the threshold for `p` and `k`. -/
theorem figure_three {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hy : 0 < fpVar y) :
    P.real {ω | mahalanobisForm ((effSize ι K)⁻¹ • covX x) (X ω) ≤
        threshold (Fintype.card κ) p} = p ∧
      100 * (Var[T; P] - Var[T; P[|{ω | mahalanobisForm ((effSize ι K)⁻¹ • covX x) (X ω) ≤
          threshold (Fintype.card κ) p}]]) / Var[T; P] =
        100 * (1 - varFactor (Fintype.card κ) (threshold (Fintype.card κ) p)) *
          populationR2 x y b := by
  obtain ⟨h1, h2⟩ := h.law hK hKn hx
  exact ⟨prob_threshold h1 h2 hp,
    reduction_population h hK hKn hx hb (threshold_pos Fintype.card_pos hp) hy⟩

end Theorem

/-- **Figure 2**: when the share `p` of the randomizations is accepted, the reduction for every
linear combination of the covariates is `100 (1 - v_a)` with `a` the threshold for `p` and `k`. -/
theorem figure_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Nonempty κ]
    {S : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ κ} (hX : HasLaw X (multivariateGaussian 0 S) P)
    (hS : S.PosDef) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    P.real {ω | mahalanobisForm S (X ω) ≤ threshold (Fintype.card κ) p} = p ∧
      ∀ u : EuclideanSpace ℝ κ, 0 < Var[fun ω ↦ ⟪u, X ω⟫; P] →
        100 * (Var[fun ω ↦ ⟪u, X ω⟫; P] - Var[fun ω ↦ ⟪u, X ω⟫;
            P[|{ω | mahalanobisForm S (X ω) ≤ threshold (Fintype.card κ) p}]]) /
            Var[fun ω ↦ ⟪u, X ω⟫; P] =
          100 * (1 - varFactor (Fintype.card κ) (threshold (Fintype.card κ) p)) :=
  ⟨prob_threshold hX hS hp, fun u hu ↦ percent_reduction hX hS _ u hu⟩

/-- **Figure 3**, the direction of the curves: the reduction increases with `R²`, and for `R² > 0`
it falls with the acceptance probability and with the number of covariates. -/
theorem figure_three_monotone {k : ℕ} (hk : 0 < k) {p r : ℝ} (hp : p ∈ Set.Ioo 0 1) (hr : 0 < r) :
    (∀ r' > r, 100 * (1 - varFactor k (threshold k p)) * r <
        100 * (1 - varFactor k (threshold k p)) * r') ∧
      (∀ q ∈ Set.Ioo 0 1, p < q → 100 * (1 - varFactor k (threshold k q)) * r <
        100 * (1 - varFactor k (threshold k p)) * r) ∧
      ∀ k' > k, 100 * (1 - varFactor k' (threshold k' p)) * r <
        100 * (1 - varFactor k (threshold k p)) * r :=
  ⟨fun _ h ↦ (reduction_grows hk (threshold_pos hk hp)).1 h,
    fun _ hq h ↦ mul_lt_mul_of_pos_right (reduction_acceptance hk hp hq h) hr,
    fun _ h ↦ mul_lt_mul_of_pos_right (reduction_covariates hk h hp) hr⟩

end ExperimentLib.MorganRubin
