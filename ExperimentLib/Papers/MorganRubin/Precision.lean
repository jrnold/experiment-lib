module

public import ExperimentLib.Papers.MorganRubin.Balance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration

/-!
# Morgan and Rubin (2012), Theorem 3.2: the precision of the estimated treatment effect

`X` is the difference in the covariate means, `T` the estimated treatment effect, and
`T = b' X + e` with `e` uncorrelated with `X`.

## Main results

* `var_estimate`: when `(X, T)` is jointly normal, `Var(T | M ≤ a) = v_a Var(b' X) + Var(e)`.
* `reduction_estimate`: **Theorem 3.2**, the percent reduction in variance is `100 (1 - v_a) R²`.
* `mean_estimate`, `reduction_mse`: the estimator stays unbiased, so the same holds for its mean
  squared error.
* `reduction_grows`: Figure 3, the reduction grows with `R²` and with the reduction in the
  covariates.
* `regression_*`: the comparison with regression adjustment in Section 3.2.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

section Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma memLp_cond {f : Ω → ℝ} {p : ENNReal} (hf : MemLp f p P) {A : Set Ω} (hA : P A ≠ 0) :
    MemLp f p P[|A] :=
  (hf.restrict A).smul_measure (ENNReal.inv_ne_top.2 hA)

omit [IsProbabilityMeasure P] in
/-- Conditioning on an event about `X` does not change the mean of a variable independent of `X`,
even after multiplication by a function of `X`. -/
lemma integral_cond_mul_indep {E : Type*} [MeasurableSpace E] {X : Ω → E} {e : Ω → ℝ}
    (hX : AEMeasurable X P) (he : AEMeasurable e P) (hind : IndepFun X e P) {B : Set E}
    (hB : MeasurableSet B) {f : E → ℝ} (hf : Measurable f) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, f (X ω) * g (e ω) ∂P[|X ⁻¹' B] =
      (∫ ω, f (X ω) ∂P[|X ⁻¹' B]) * ∫ ω, g (e ω) ∂P := by
  have hA : NullMeasurableSet (X ⁻¹' B) P := hX.nullMeasurableSet_preimage hB
  have h1 : IndepFun (fun ω ↦ B.indicator f (X ω)) (fun ω ↦ g (e ω)) P :=
    hind.comp (hf.indicator hB) hg
  rw [integral_cond', integral_cond', ← integral_indicator₀ hA, ← integral_indicator₀ hA]
  have h2 : ∀ ω, (X ⁻¹' B).indicator (fun ω ↦ f (X ω) * g (e ω)) ω =
      B.indicator f (X ω) * g (e ω) := fun ω ↦ by
    by_cases h : X ω ∈ B <;> simp [Set.indicator, h]
  have h3 : ∀ ω, (X ⁻¹' B).indicator (fun ω ↦ f (X ω)) ω = B.indicator f (X ω) := fun ω ↦ by
    by_cases h : X ω ∈ B <;> simp [Set.indicator, h]
  simp only [h2, h3]
  rw [h1.integral_fun_mul_eq_mul_integral
    ((hf.indicator hB).comp_aemeasurable hX).aestronglyMeasurable
    (hg.comp_aemeasurable he).aestronglyMeasurable]
  ring

end Conditional

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ : Type*} [Fintype κ] [DecidableEq κ]
  [Nonempty κ] {S : Matrix κ κ ℝ} {X : Ω → EuclideanSpace ℝ κ} {T : Ω → ℝ}

/-- The projection coefficients of `T` on `X`: the residual is uncorrelated with every covariate
difference. -/
def IsProjection (P : Measure Ω) (X : Ω → EuclideanSpace ℝ κ) (T : Ω → ℝ)
    (b : EuclideanSpace ℝ κ) : Prop :=
  ∀ j, cov[fun ω ↦ X ω j, fun ω ↦ T ω - ⟪b, X ω⟫; P] = 0

/-- The squared multiple correlation: the share of the variance of `T` that the projection
explains. -/
noncomputable def rSquared (P : Measure Ω) (X : Ω → EuclideanSpace ℝ κ) (T : Ω → ℝ)
    (b : EuclideanSpace ℝ κ) : ℝ :=
  Var[fun ω ↦ ⟪b, X ω⟫; P] / Var[T; P]

omit [DecidableEq κ] [Nonempty κ] in
lemma residual_gaussian (hXT : HasGaussianLaw (fun ω ↦ (X ω, T ω)) P)
    (b : EuclideanSpace ℝ κ) : HasGaussianLaw (fun ω ↦ (X ω, T ω - ⟪b, X ω⟫)) P := by
  let L : EuclideanSpace ℝ κ × ℝ →L[ℝ] EuclideanSpace ℝ κ × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _ - (innerSL ℝ b).comp (ContinuousLinearMap.fst ℝ _ _))
  exact hXT.map_fun L

omit [DecidableEq κ] [Nonempty κ] in
/-- **The proof of Theorem 3.2**: under joint normality the residual is independent of the
difference in the covariate means. -/
theorem indep_residual (hXT : HasGaussianLaw (fun ω ↦ (X ω, T ω)) P) {b : EuclideanSpace ℝ κ}
    (hb : IsProjection P X T b) : IndepFun X (fun ω ↦ T ω - ⟪b, X ω⟫) P := by
  have hg := residual_gaussian hXT b
  have := hXT.isProbabilityMeasure
  refine hg.indepFun_of_covariance_inner fun x y ↦ ?_
  have hX : MemLp X 2 P := hg.fst.memLp_two
  have he : MemLp (fun ω ↦ T ω - ⟪b, X ω⟫) 2 P := hg.snd.memLp_two
  have h1 : (fun ω ↦ ⟪x, X ω⟫) = fun ω ↦ ∑ j, x j * X ω j := by
    funext ω
    simp [PiLp.inner_apply, mul_comm]
  have h2 : (fun ω ↦ ⟪y, T ω - ⟪b, X ω⟫⟫) = fun ω ↦ y * (T ω - ⟪b, X ω⟫) := by
    funext ω
    simp [mul_comm]
  rw [h1, h2, covariance_const_mul_right, covariance_fun_sum_left]
  · simp only [covariance_const_mul_left]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hb j, mul_zero], mul_zero]
  · intro j
    have h3 : MemLp (fun ω ↦ X ω j) 2 P := (hg.fst.map_fun (EuclideanSpace.proj j)).memLp_two
    exact h3.const_mul _
  · exact he

variable (hXT : HasGaussianLaw (fun ω ↦ (X ω, T ω)) P)
  (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosDef) {b : EuclideanSpace ℝ κ}
  (hb : IsProjection P X T b) {a : ℝ} (ha : 0 < a)

include hXT hX hS hb ha

omit hXT hb in
lemma accept_ne_zero : P {ω | mahalanobisForm S (X ω) ≤ a} ≠ 0 := fun h0 ↦ by
  have hr : 0 < S.rank := by rw [rank_posDef hS]; exact Fintype.card_pos
  have h1 : P.real {ω | mahalanobisForm S (X ω) ≤ a} = cdf (chiSquaredMeasure S.rank) a :=
    prob_accept hX hS.posSemidef (inv_isGenInverse hS) hr a
  rw [measureReal_def, h0, ENNReal.toReal_zero] at h1
  exact (cdf_chiSquared_pos (by exact_mod_cast hr) ha).ne h1

/-- The residual has the same mean and second moment after rerandomization. -/
lemma residual_cond {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (T ω - ⟪b, X ω⟫) ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] =
      ∫ ω, g (T ω - ⟪b, X ω⟫) ∂P := by
  have := hXT.isProbabilityMeasure
  have := cond_isProbabilityMeasure (accept_ne_zero hX hS ha)
  have hB : MeasurableSet {x | mahalanobisForm S x ≤ a} := measurableSet_matrixQuadForm_le S⁻¹ a
  have h := integral_cond_mul_indep hX.aemeasurable (residual_gaussian hXT b).snd.aemeasurable
    (indep_residual hXT hb) hB (f := fun _ ↦ 1) measurable_const hg
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  have h1 : (P[|X ⁻¹' {x | mahalanobisForm S x ≤ a}]).real Set.univ = 1 :=
    probReal_univ (μ := P[|{ω | mahalanobisForm S (X ω) ≤ a}])
  rw [h1, one_mul] at h
  exact h

omit ha in
omit [Nonempty κ] in
lemma cross_cond :
    ∫ ω, ⟪b, X ω⟫ * (T ω - ⟪b, X ω⟫) ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] = 0 := by
  have := hXT.isProbabilityMeasure
  have hB : MeasurableSet {x | mahalanobisForm S x ≤ a} := measurableSet_matrixQuadForm_le S⁻¹ a
  have h := integral_cond_mul_indep hX.aemeasurable (residual_gaussian hXT b).snd.aemeasurable
    (indep_residual hXT hb) hB (f := fun x ↦ ⟪b, x⟫) (by fun_prop) measurable_id
  have h1 : ∫ ω, ⟪b, X ω⟫ ∂P[|X ⁻¹' {x | mahalanobisForm S x ≤ a}] = 0 :=
    mean_linear hX hS.posSemidef (inv_isGenInverse hS) a b
  rw [h1, zero_mul] at h
  exact h

omit hX hS hb ha [DecidableEq κ] [Nonempty κ] in
lemma memLp_parts :
    MemLp (fun ω ↦ ⟪b, X ω⟫) 2 P ∧ MemLp (fun ω ↦ T ω - ⟪b, X ω⟫) 2 P := by
  have hg := residual_gaussian hXT b
  exact ⟨(hg.fst.map_fun (innerSL ℝ b)).memLp_two, hg.snd.memLp_two⟩

/-- **Section 3.2**: the mean of the estimator does not change. -/
theorem mean_estimate :
    ∫ ω, T ω ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] = ∫ ω, T ω ∂P := by
  have := hXT.isProbabilityMeasure
  have hA := accept_ne_zero hX hS ha
  have := cond_isProbabilityMeasure hA
  obtain ⟨h1, h2⟩ := memLp_parts (b := b) hXT
  have e1 := integral_add ((memLp_cond h1 hA).integrable one_le_two)
    ((memLp_cond h2 hA).integrable one_le_two)
  have e2 := integral_add (h1.integrable one_le_two) (h2.integrable one_le_two)
  have h3 : ∫ ω, ⟪b, X ω⟫ ∂P = 0 := by
    have h0 := hX.integral_comp (f := fun x ↦ ⟪b, x⟫) (by fun_prop)
    rw [Function.comp_def] at h0
    rw [h0]
    have h := (innerSL ℝ b).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
    simp only [innerSL_apply_apply, id_eq, integral_id_multivariateGaussian, inner_zero_right] at h
    exact h
  have h4 : ∫ ω, ⟪b, X ω⟫ ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] = 0 :=
    mean_linear hX hS.posSemidef (inv_isGenInverse hS) a b
  have h5 := residual_cond hXT hX hS hb ha measurable_id
  simp only [id_eq] at h5
  simp only [add_sub_cancel, h3, h4, zero_add] at e1 e2
  rw [e1, e2, h5]

/-- **The proof of Theorem 3.2, display (vartauhat1)**: given `M ≤ a` the part of the variance that
the covariates explain shrinks by `v_a`, and the residual part stays. -/
theorem var_estimate :
    Var[T; P[|{ω | mahalanobisForm S (X ω) ≤ a}]] =
      varFactor (Fintype.card κ) a * Var[fun ω ↦ ⟪b, X ω⟫; P] +
        Var[fun ω ↦ T ω - ⟪b, X ω⟫; P] := by
  have := hXT.isProbabilityMeasure
  have hA := accept_ne_zero hX hS ha
  have := cond_isProbabilityMeasure hA
  obtain ⟨h1, h2⟩ := memLp_parts (b := b) hXT
  have h1' := memLp_cond h1 hA
  have h2' := memLp_cond h2 hA
  have e1 := variance_fun_add h1' h2'
  have h4 : ∫ ω, ⟪b, X ω⟫ ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}] = 0 :=
    mean_linear hX hS.posSemidef (inv_isGenInverse hS) a b
  have h5 := residual_cond hXT hX hS hb ha measurable_id
  have h6 := residual_cond hXT hX hS hb ha (measurable_id.pow_const 2)
  have h7 : cov[fun ω ↦ ⟪b, X ω⟫, fun ω ↦ T ω - ⟪b, X ω⟫;
      P[|{ω | mahalanobisForm S (X ω) ≤ a}]] = 0 := by
    rw [covariance_eq_sub h1' h2', h4, zero_mul, sub_zero]
    exact cross_cond hXT hX hS hb
  have h8 : Var[fun ω ↦ T ω - ⟪b, X ω⟫; P[|{ω | mahalanobisForm S (X ω) ≤ a}]] =
      Var[fun ω ↦ T ω - ⟪b, X ω⟫; P] := by
    rw [variance_eq_sub h2', variance_eq_sub h2]
    simp only [Pi.pow_apply, id_eq] at h5 h6 ⊢
    rw [h5, h6]
  have h9 := cov_linear hX hS.posSemidef (inv_isGenInverse hS)
    (by rw [rank_posDef hS]; exact Fintype.card_pos) a b b
  rw [covariance_self h1.aemeasurable, rank_posDef hS] at h9
  have h10 := covariance_self h1'.aemeasurable
  have h11 := h10.symm.trans h9
  simp only [add_sub_cancel] at e1
  rw [e1, h7, h8, h11]
  ring

omit hX hS ha in
omit [DecidableEq κ] [Nonempty κ] in
/-- The variance of the estimator before rerandomization. -/
lemma var_initial :
    Var[T; P] = Var[fun ω ↦ ⟪b, X ω⟫; P] + Var[fun ω ↦ T ω - ⟪b, X ω⟫; P] := by
  have := hXT.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := memLp_parts (b := b) hXT
  have e1 := variance_fun_add h1 h2
  have h3 : IndepFun (fun ω ↦ ⟪b, X ω⟫) (fun ω ↦ T ω - ⟪b, X ω⟫) P :=
    (indep_residual hXT hb).comp (φ := fun x ↦ ⟪b, x⟫) (by fun_prop) measurable_id
  rw [h3.covariance_eq_zero h1 h2] at e1
  simp only [add_sub_cancel, mul_zero, add_zero] at e1
  exact e1

/-- **Theorem 3.2**: the percent reduction in the variance of the estimated treatment effect is
`100 (1 - v_a) R²`. -/
theorem reduction_estimate (hT : 0 < Var[T; P]) :
    100 * (Var[T; P] - Var[T; P[|{ω | mahalanobisForm S (X ω) ≤ a}]]) / Var[T; P] =
      100 * (1 - varFactor (Fintype.card κ) a) * rSquared P X T b := by
  have h1 := var_initial hXT hb
  rw [var_estimate hXT hX hS hb ha, rSquared]
  field_simp
  linarith

/-- **Section 3.2**: with `τ` the mean of the estimator, the same holds for the mean squared
error. -/
theorem reduction_mse (hT : 0 < Var[T; P]) {τ : ℝ} (hτ : ∫ ω, T ω ∂P = τ) :
    100 * (∫ ω, (T ω - τ) ^ 2 ∂P - ∫ ω, (T ω - τ) ^ 2 ∂P[|{ω | mahalanobisForm S (X ω) ≤ a}]) /
        ∫ ω, (T ω - τ) ^ 2 ∂P = 100 * (1 - varFactor (Fintype.card κ) a) * rSquared P X T b := by
  have h1 := hXT.snd.aemeasurable
  have h2 := variance_eq_integral h1
  have h3 := variance_eq_integral
    (h1.mono_ac (cond_absolutelyContinuous (s := {ω | mahalanobisForm S (X ω) ≤ a})))
  rw [mean_estimate hXT hX hS hb ha, hτ] at h3
  rw [hτ] at h2
  rw [← h2, ← h3]
  exact reduction_estimate hXT hX hS hb ha hT

omit hXT hX hS hb ha

/-- **Figure 3**: the reduction for the treatment effect increases with `R²`, and for a fixed `R² >
0` it increases with the reduction for the covariates, so it falls with the acceptance probability
and with the number of covariates (`reduction_acceptance`, `reduction_covariates`). -/
theorem reduction_grows {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    StrictMono (fun r ↦ 100 * (1 - varFactor k a) * r) ∧
      ∀ r > 0, StrictMono fun s : ℝ ↦ 100 * s * r := by
  refine ⟨fun r s h ↦ ?_, fun r hr s t h ↦ ?_⟩
  · exact mul_lt_mul_of_pos_left h (by linarith [(varFactor_mem hk ha).2])
  · beta_reduce
    nlinarith

section Regression

/-- The percent reduction in variance from regression adjustment in Section 3.2, with `m = M / n`.
-/
noncomputable def regressionReduction (m r : ℝ) : ℝ := 100 * ((1 + m) * r - m)

/-- **Section 3.2**: rerandomization reduces the variance by more than regression adjustment exactly
when `v R² < m (1 - R²)`. -/
theorem regression_lt_iff (v m r : ℝ) :
    regressionReduction m r < 100 * (1 - v) * r ↔ v * r < m * (1 - r) := by
  rw [regressionReduction]
  constructor <;> intro h <;> linarith

/-- **Section 3.2**: rerandomization can increase precision more than regression adjustment: for
every number of covariates, every `R²` strictly between zero and one, and every imbalance `m > 0`
there is a threshold for which it does. -/
theorem regression_lt {k : ℕ} (hk : 0 < k) {m r : ℝ} (hm : 0 < m) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ a > 0, regressionReduction m r < 100 * (1 - varFactor k a) * r := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 0 < m * (1 - r) / r := div_pos (mul_pos hm (sub_pos.2 hr.2)) hr.1
  refine ⟨k * (m * (1 - r) / r), mul_pos hk' h1, ?_⟩
  rw [regression_lt_iff, ← lt_div_iff₀ hr.1]
  have h2 := mul_cdf_add_two_lt hk' (mul_pos hk' h1)
  rw [varFactor, chiSqRatio, div_lt_iff₀ (cdf_chiSquared_pos hk' (mul_pos hk' h1))]
  rw [mul_assoc] at h2
  exact lt_of_mul_lt_mul_left h2 hk'.le

/-- **Section 3.2**: neither formula exceeds `100 R²`. Regression reaches it at `M = 0`, and
rerandomization comes as close as wanted for small thresholds, without reaching it. -/
theorem reduction_le {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ m ≥ 0, regressionReduction m r ≤ 100 * r) ∧ regressionReduction 0 r = 100 * r ∧
      (∀ a > 0, 100 * (1 - varFactor k a) * r < 100 * r) ∧
      ∀ ε > 0, ∃ a > 0, 100 * r - ε < 100 * (1 - varFactor k a) * r := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun m hm ↦ ?_, by rw [regressionReduction]; ring, fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [regressionReduction]
    nlinarith [hr.2, mul_nonneg hm (sub_nonneg.2 hr.2.le)]
  · nlinarith [mul_pos (varFactor_mem hk ha).1 hr.1]
  · have h1 : 0 < ε / (100 * r) := div_pos hε (by linarith [hr.1])
    refine ⟨k * (ε / (100 * r)), mul_pos hk' h1, ?_⟩
    have h2 := mul_cdf_add_two_lt hk' (mul_pos hk' h1)
    have h3 : varFactor k (k * (ε / (100 * r))) < ε / (100 * r) := by
      rw [varFactor, chiSqRatio, div_lt_iff₀ (cdf_chiSquared_pos hk' (mul_pos hk' h1))]
      rw [mul_assoc] at h2
      exact lt_of_mul_lt_mul_left h2 hk'.le
    rw [lt_div_iff₀ (by linarith [hr.1])] at h3
    linarith

/-- **Section 5.2, discarding units**: suppose that leaving out units multiplies the variance under
pure randomization by a factor `c ≥ 1` and keeps `R²`. The variance after discarding and
rerandomizing is `c (1 - (1 - v) R²)` times the variance for all units, which is smaller exactly
when `1 - 1 / c < (1 - v) R²`. -/
theorem discard_iff {c v r : ℝ} (hc : 1 ≤ c) :
    c * (1 - (1 - v) * r) < 1 ↔ 1 - 1 / c < (1 - v) * r := by
  have hc0 : 0 < c := by linarith
  rw [← lt_div_iff₀' hc0]
  constructor <;> intro h <;> linarith

/-- **Section 5.2, discarding units**: with `m` treated and `l > m` control units, keep all the
treated units and `m` of the control units, and rerandomize. The factors `n p_w (1 - p_w)` are `m /
2` after discarding and `m l / (m + l)` before. For `R² > (l - m) / (2 l)` there is a threshold for
which the variance is below that of pure randomization with all the units. -/
theorem discard_can_increase {k : ℕ} (hk : 0 < k) {m l r : ℝ} (hm : 0 < m) (hl : m < l)
    (hr : (l - m) / (2 * l) < r) (hr1 : r < 1) :
    ∃ a > 0, (1 - (1 - varFactor k a) * r) / (m / 2) < 1 / (m * l / (m + l)) := by
  have hl0 : 0 < l := hm.trans hl
  have hq : 0 < (l - m) / (2 * l) := div_pos (sub_pos.2 hl) (by linarith)
  obtain ⟨a, ha, h⟩ := (reduction_le hk ⟨hq.trans hr, hr1⟩).2.2.2
    (100 * (r - (l - m) / (2 * l))) (by linarith)
  refine ⟨a, ha, ?_⟩
  have h1 : (l - m) / (2 * l) < (1 - varFactor k a) * r := by linarith
  rw [div_lt_iff₀ (by linarith)] at h1
  rw [div_lt_div_iff₀ (by linarith) (by positivity), mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

end Regression

end ExperimentLib.MorganRubin
