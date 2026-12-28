module

public import ExperimentLib.Papers.MorganRubin.Finite

/-!
# Morgan and Rubin (2012), Section 3.2: the variance of the regression-adjusted estimator

The paper quotes the factor `1 + M / n` for the variance that regression adjustment leaves. The
exact factor in the linear model is `1 + M / (n - 1 - M)`.

## Main definitions

* `partialled`: treatment with its projection on the constant and the covariates removed.
* `adjusted`: the coefficient on treatment in the regression of `y` on treatment and covariates.

## Main results

* `adjusted_unique`: `adjusted` is the coefficient on treatment in every least squares solution.
* `sum_partialled_sq`: the sum of squares of `partialled`.
* `var_adjusted`: the variance of the adjusted estimator for uncorrelated errors.
* `regression_exact`: the exact percent reduction in variance.
* `regression_printed_gt`: the printed formula is larger than the exact one.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The treatment indicator as a number. -/
def treat (w : ι → Bool) (i : ι) : ℝ := if w i then 1 else 0

/-- The coefficients of the covariates in the projection of treatment on them. -/
noncomputable def treatCoef (K : ℕ) (x : κ → ι → ℝ) (w : ι → Bool) : κ → ℝ :=
  (effSize ι K / ((Fintype.card ι : ℝ) - 1)) • (covX x)⁻¹ *ᵥ (diffX x w).ofLp

/-- Treatment with its projection on the constant and the covariates removed. -/
noncomputable def partialled (K : ℕ) (x : κ → ι → ℝ) (w : ι → Bool) (i : ι) : ℝ :=
  treat w i - (K : ℝ) / Fintype.card ι -
    (comb (treatCoef K x w) x i - fpMean (comb (treatCoef K x w) x))

/-- The regression-adjusted estimator: the coefficient on treatment in the regression of `y` on a
constant, the covariates, and treatment. -/
noncomputable def adjusted (K : ℕ) (x : κ → ι → ℝ) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  (∑ i, partialled K x w i * y i) / ∑ i, partialled K x w i ^ 2

variable {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι) {x : κ → ι → ℝ}
  (hx : IsUnit (covX x).det) {w : ι → Bool} (hw : (armSet w true).card = K)

include hK hKn

lemma sum_sub_mean_mul (q r : ι → ℝ) :
    ∑ i, (q i - fpMean q) * r i = ((Fintype.card ι : ℝ) - 1) * fpCov q r := by
  rw [fpCov_def, mul_div_cancel₀ _ (card_sub_one_pos hK hKn).ne']
  have h : ∑ i, (q i - fpMean q) * fpMean r = 0 := by
    rw [← Finset.sum_mul, sum_sub_fpMean, zero_mul]
  simp only [mul_sub, Finset.sum_sub_distrib, h, sub_zero]

include hw

lemma sum_treat_mul (q : ι → ℝ) :
    ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) * q i = effSize ι K * effectHat q q w := by
  rw [diffX_eq hK hKn hw, mul_div_cancel₀ _ (effSize_pos hK hKn).ne']
  exact Finset.sum_congr rfl fun i _ ↦ by rw [treat, mul_comm]

lemma sum_partialled_mul (q : ι → ℝ) :
    ∑ i, partialled K x w i * q i = effSize ι K * effectHat q q w -
      ((Fintype.card ι : ℝ) - 1) * fpCov (comb (treatCoef K x w) x) q := by
  rw [← sum_sub_mean_mul hK hKn, ← sum_treat_mul hK hKn hw, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partialled, sub_mul]

lemma sum_partialled : ∑ i, partialled K x w i = 0 := by
  have h := sum_partialled_mul hK hKn (x := x) hw fun _ ↦ 1
  have h1 : (armSet w true).Nonempty := Finset.card_pos.1 (hw ▸ hK)
  have : Nonempty ι := ⟨h1.choose⟩
  have h2 : ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) = 0 := by
    have h3 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [treat, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← armSet_def, hw]
    field_simp
    simp
  simp only [partialled, Finset.sum_sub_distrib (s := Finset.univ)] at h2 ⊢
  rw [h2, ← Finset.sum_sub_distrib, sum_sub_fpMean, sub_zero]

include hx

/-- `partialled` is orthogonal to the covariates. -/
lemma sum_partialled_covariate (j : κ) : ∑ i, partialled K x w i * x j i = 0 := by
  have h1 : fpCov (comb (treatCoef K x w) x) (x j) = (covX x *ᵥ treatCoef K x w) j := by
    rw [fpCov_symm, fpCov_comb_right]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [sum_partialled_mul hK hKn hw, h1, treatCoef, mulVec_smul, mulVec_mulVec,
    mul_nonsing_inv _ hx, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have h := (card_sub_one_pos hK hKn).ne'
  field_simp
  simp

lemma sum_partialled_comb (b : κ → ℝ) : ∑ i, partialled K x w i * comb b x i = 0 := by
  simp only [comb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h := sum_partialled_covariate hK hKn hx hw j
  calc ∑ i, partialled K x w i * (b j * x j i) = b j * ∑ i, partialled K x w i * x j i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [h, mul_zero]

lemma sum_partialled_treat :
    ∑ i, partialled K x w i * treat w i = ∑ i, partialled K x w i ^ 2 := by
  have h1 := sum_partialled_comb hK hKn hx hw (treatCoef K x w)
  have h2 := sum_partialled hK hKn (x := x) hw
  have h3 : ∀ i, partialled K x w i ^ 2 = partialled K x w i * treat w i -
      partialled K x w i * comb (treatCoef K x w) x i +
      (fpMean (comb (treatCoef K x w) x) - (K : ℝ) / Fintype.card ι) * partialled K x w i :=
    fun i ↦ by
      have : partialled K x w i ^ 2 = partialled K x w i * (treat w i - (K : ℝ) / Fintype.card ι -
        (comb (treatCoef K x w) x i - fpMean (comb (treatCoef K x w) x))) := sq _
      rw [this]; ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, ← Finset.mul_sum, h2,
    mul_zero, sub_zero, add_zero]

/-- The sum of squares that is left of treatment falls with the Mahalanobis distance. -/
theorem sum_partialled_sq :
    ∑ i, partialled K x w i ^ 2 = effSize ι K *
      (1 - mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w) /
        ((Fintype.card ι : ℝ) - 1)) := by
  have h := (card_sub_one_pos hK hKn).ne'
  have h1 : ∑ i, partialled K x w i * treat w i =
      ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) * partialled K x w i := by
    have h2 := sum_partialled hK hKn (x := x) hw
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h3 : ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) * partialled K x w i =
      ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) * treat w i -
        ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) * comb (treatCoef K x w) x i := by
    have h4 : ∑ i, (treat w i - (K : ℝ) / Fintype.card ι) = 0 := by
      have h5 := sum_treat_mul hK hKn hw fun _ ↦ 1
      have h6 : effectHat (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ 1) w = 0 := by
        have h7 := diffX_eq hK hKn hw fun _ ↦ 1
        have h8 := (effSize_pos hK hKn).ne'
        have h1' : (armSet w true).Nonempty := Finset.card_pos.1 (hw ▸ hK)
        have hc : ((armSet w true).card : ℝ) ≠ 0 := by exact_mod_cast h1'.card_pos.ne'
        have hc0 : ((armSet w false).card : ℝ) ≠ 0 := by
          rw [card_false hKn hw]
          exact (sub_pos.2 (by exact_mod_cast hKn)).ne'
        rw [effectHat, armMean_def, armMean_def, Finset.sum_const, Finset.sum_const, nsmul_one,
          nsmul_one, div_self hc, div_self hc0, sub_self]
      simpa [h6] using h5
    have h9 : ∀ i, (treat w i - (K : ℝ) / Fintype.card ι) * partialled K x w i =
        (treat w i - (K : ℝ) / Fintype.card ι) * treat w i -
          (treat w i - (K : ℝ) / Fintype.card ι) * comb (treatCoef K x w) x i +
          (fpMean (comb (treatCoef K x w) x) - (K : ℝ) / Fintype.card ι) *
            (treat w i - (K : ℝ) / Fintype.card ι) := fun i ↦ by rw [partialled]; ring
    simp only [h9, Finset.sum_add_distrib, Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun i ↦ (treat w i - (K : ℝ) / Fintype.card ι) * treat w i), ← Finset.mul_sum, h4,
      mul_zero, add_zero]
  have h10 : effectHat (treat w) (treat w) w = 1 := by
    have h1' : (armSet w true).Nonempty := Finset.card_pos.1 (hw ▸ hK)
    have hc : ((armSet w true).card : ℝ) ≠ 0 := by exact_mod_cast h1'.card_pos.ne'
    have e1 : ∑ i ∈ armSet w true, treat w i = (armSet w true).card := by
      rw [← nsmul_one, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [treat, mem_armSet.1 hi]
    have e0 : ∑ i ∈ armSet w false, treat w i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [treat, mem_armSet.1 hi]
    rw [effectHat, armMean_def, armMean_def, e1, e0, div_self hc, zero_div, sub_zero]
  have hin : mahalanobisForm (covX x) (diffX x w) =
      ∑ j, ((covX x)⁻¹ *ᵥ (diffX x w).ofLp) j * diffX x w j := by
    rw [mahalanobisForm_def, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rfl
  rw [← sum_partialled_treat hK hKn hx hw, h1, h3, sum_treat_mul hK hKn hw,
    sum_treat_mul hK hKn hw, h10, effectHat_comb, mahalanobis_eq hK hKn hx, hin, treatCoef]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, diffX_apply]
  field_simp

/-- `adjusted` is the coefficient on treatment in every least squares solution: the residuals are
orthogonal to the constant, the covariates, and treatment. -/
theorem adjusted_unique {y : ι → ℝ} {b0 τ : ℝ} {b : κ → ℝ}
    (h0 : ∑ i, (y i - (b0 + comb b x i + τ * treat w i)) = 0)
    (hj : ∀ j, ∑ i, x j i * (y i - (b0 + comb b x i + τ * treat w i)) = 0)
    (ht : ∑ i, treat w i * (y i - (b0 + comb b x i + τ * treat w i)) = 0)
    (hpos : ∑ i, partialled K x w i ^ 2 ≠ 0) : adjusted K x w y = τ := by
  set r := fun i ↦ y i - (b0 + comb b x i + τ * treat w i) with hr
  have hc : ∑ i, comb (treatCoef K x w) x i * r i = 0 := by
    simp only [comb, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ i, treatCoef K x w j * x j i * r i = treatCoef K x w j * ∑ i, x j i * r i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hj j, mul_zero]
  have h1 : ∑ i, partialled K x w i * r i = 0 := by
    have h2 : ∀ i, partialled K x w i * r i = treat w i * r i -
        comb (treatCoef K x w) x i * r i +
        (fpMean (comb (treatCoef K x w) x) - (K : ℝ) / Fintype.card ι) * r i := fun i ↦ by
      rw [partialled]; ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib (s := Finset.univ), hc,
      ← Finset.mul_sum]
    rw [ht, h0]
    ring
  have h3 : ∑ i, partialled K x w i * y i = τ * ∑ i, partialled K x w i ^ 2 := by
    have h4 : ∀ i, partialled K x w i * y i = partialled K x w i * r i +
        b0 * partialled K x w i + partialled K x w i * comb b x i +
        τ * (partialled K x w i * treat w i) := fun i ↦ by rw [hr]; ring
    simp only [h4, Finset.sum_add_distrib, h1, ← Finset.mul_sum,
      sum_partialled hK hKn (x := x) hw, sum_partialled_comb hK hKn hx hw,
      sum_partialled_treat hK hKn hx hw]
    ring
  rw [adjusted, h3, mul_div_cancel_right₀ _ hpos]

/-- **Section 3.2**: in the linear model with fixed covariates and treatment and uncorrelated errors
of variance `s`, the adjusted estimator has the variance of the difference in means of the errors,
`s / (n p_w (1 - p_w))`, times `1 + M / (n - 1 - M)`. -/
theorem var_adjusted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) {s : ℝ}
    (hs : ∀ i j, cov[Y i, Y j; P] = by classical exact if i = j then s else 0)
    (hM : mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w) < (Fintype.card ι : ℝ) - 1) :
    Var[fun ω ↦ adjusted K x w fun i ↦ Y i ω; P] = s / effSize ι K *
      (1 + mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w) /
        ((Fintype.card ι : ℝ) - 1 - mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w))) := by
  classical
  set M := mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w) with hMdef
  have h1 := card_sub_one_pos hK hKn
  have h2 := (effSize_pos hK hKn).ne'
  have hsq := sum_partialled_sq hK hKn hx hw
  rw [← hMdef] at hsq
  have h3 : ((Fintype.card ι : ℝ) - 1 - M) ≠ 0 := (sub_pos.2 hM).ne'
  have hsum : Var[fun ω ↦ ∑ i, partialled K x w i * Y i ω; P] =
      s * ∑ i, partialled K x w i ^ 2 := by
    have hY' : ∀ i, MemLp (fun ω ↦ partialled K x w i * Y i ω) 2 P := fun i ↦
      (hY i).const_mul _
    rw [variance_fun_sum hY', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [covariance_const_mul_left, covariance_const_mul_right, hs]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp only [ite_true]
    ring
  have hdiv : (fun ω ↦ adjusted K x w fun i ↦ Y i ω) =
      fun ω ↦ (∑ i, partialled K x w i ^ 2)⁻¹ * ∑ i, partialled K x w i * Y i ω := by
    funext ω; rw [adjusted, div_eq_inv_mul]
  rw [hdiv, variance_const_mul, hsum, hsq]
  have h4 : (1 - M / ((Fintype.card ι : ℝ) - 1)) ≠ 0 := by
    rw [one_sub_div h1.ne']
    exact div_ne_zero h3 h1.ne'
  have h5 : 1 + M / ((Fintype.card ι : ℝ) - 1 - M) = (1 - M / ((Fintype.card ι : ℝ) - 1))⁻¹ := by
    rw [one_sub_div h1.ne', inv_div, one_add_div h3]
    congr 1
    ring
  rw [h5]
  field_simp

omit hK hKn hx hw

/-- **Section 3.2, corrected**: relative to a variance `σ² / N` with an error variance of
`σ² (1 - R²)`, the exact percent reduction is `100 [R² - (1 - R²) M / (n - 1 - M)]`. -/
theorem regression_exact {σ2 N r M n : ℝ} (hσ : 0 < σ2) (hN : 0 < N) :
    100 * (σ2 / N - σ2 * (1 - r) / N * (1 + M / (n - 1 - M))) / (σ2 / N) =
      100 * (r - (1 - r) * (M / (n - 1 - M))) := by
  field_simp
  ring

/-- The printed formula, `100 [(1 + M / n) R² - M / n]`, is larger than the exact one whenever
there is any imbalance. -/
theorem regression_printed_gt {r M n : ℝ} (hr : r < 1) (hM : 0 < M) (hn : M < n - 1) :
    100 * (r - (1 - r) * (M / (n - 1 - M))) < 100 * ((1 + M / n) * r - M / n) := by
  have h : M / n < M / (n - 1 - M) :=
    div_lt_div_of_pos_left hM (by linarith) (by linarith)
  nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 h)]

end ExperimentLib.MorganRubin
