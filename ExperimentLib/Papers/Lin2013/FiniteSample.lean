module

public import ExperimentLib.Papers.Lin2013.Tyranny

/-!
# Lin (2013): exact finite-sample results

The sampling analogy of Sections 3, 4.1, and 6 of Lin (arXiv:1208.2301), and remark (v) after
Theorem 2. A simple random sample is the group `T i = true` under `creSubsetMeasure`.

## Main definitions

* `regMean T y z q`: the regression estimator `ȳ_S + q (z̄ - z̄_S)` of a population mean.
* `plsSlope y z`: the population least squares slope.

## Main results

* `integral_regMean`, `variance_regMean`, `variance_plsSlope_le`, `variance_plsSlope_lt`.
* `bias_regMean`: with a data-dependent slope the bias is `-cov(q, z̄_S)`.
* `leading_bias`, `leading_bias_interact`, `leading_bias_adj`: the expectation of the
  linearized error.
* `integral_fixed_adjustment`: fixed adjustment factors give an unbiased estimator of the ATE.
* `hc2_eq_neyman`: HC2 equals Neyman's variance estimate.

## References

* [lin2013]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ExperimentLib.Statistics.Regression
open ExperimentLib.Statistics.DesignBased
open scoped Matrix

namespace ExperimentLib.Lin2013

variable {ι : Type*} [Fintype ι]

/-- The regression estimator `ȳ_S + q (z̄ - z̄_S)` of the population mean of `y` from the sample
`S = {i | T i = true}`. -/
noncomputable def regMean (T : ι → Bool) (y z : ι → ℝ) (q : ℝ) : ℝ :=
  armMean T y true + q * (fpMean z - armMean T z true)

/-- The population least squares slope of `y` on `z`. -/
noncomputable def plsSlope (y z : ι → ℝ) : ℝ :=
  (∑ i, (z i - fpMean z) * (y i - fpMean y)) / ∑ i, (z i - fpMean z) ^ 2

lemma armMean_lin {T : ι → Bool} (hT : (armSet T true).Nonempty) (y z : ι → ℝ) (q m : ℝ) :
    armMean T (fun i ↦ y i - q * (z i - m)) true =
      armMean T y true + q * (m - armMean T z true) := by
  have hc : ((armSet T true).card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  simp only [armMean_def, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- The fixed-slope estimator is the sample mean of `y i - q (z i - z̄)`. -/
theorem regMean_eq_armMean {T : ι → Bool} (hT : (armSet T true).Nonempty) (y z : ι → ℝ) (q : ℝ) :
    regMean T y z q = armMean T (fun i ↦ y i - q * (z i - fpMean z)) true :=
  (armMean_lin hT y z q _).symm

section Sampling

variable {n : ℕ}

lemma ae_nonempty (hn : 0 < n) : ∀ᵐ T ∂creSubsetMeasure ι n, (armSet T true).Nonempty :=
  (ae_card_true_creSubsetMeasure ι n).mono fun _ hT ↦ Finset.card_pos.1 (hT ▸ hn)

lemma sum_centered (z : ι → ℝ) : ∑ i, (z i - fpMean z) = 0 := sum_sub_fpMean z

lemma fpMean_lin [Nonempty ι] (y z : ι → ℝ) (q : ℝ) :
    fpMean (fun i ↦ y i - q * (z i - fpMean z)) = fpMean y := by
  rw [fpMean_def, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centered, mul_zero, sub_zero,
    fpMean_def]

/-- The fixed-slope estimator is unbiased (Section 6, remark (iii)). -/
theorem integral_regMean (hn : 0 < n) (hN : n ≤ Fintype.card ι) (y z : ι → ℝ) (q : ℝ) :
    ∫ T, regMean T y z q ∂creSubsetMeasure ι n = fpMean y := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hn.trans_le hN)
  rw [integral_congr_ae ((ae_nonempty hn).mono fun T hT ↦ regMean_eq_armMean hT y z q),
    integral_armMean_true hn hN, fpMean_lin]

/-- **Section 4.1**: the variance of the fixed-slope estimator. -/
theorem variance_regMean (hn : 0 < n) (hN : n ≤ Fintype.card ι) (y z : ι → ℝ) (q : ℝ) :
    ∫ T, (regMean T y z q - fpMean y) ^ 2 ∂creSubsetMeasure ι n =
      ((Fintype.card ι : ℝ) - n) / ((Fintype.card ι : ℝ) - 1) * (1 / n) *
        (1 / Fintype.card ι * ∑ i, ((y i - fpMean y) - q * (z i - fpMean z)) ^ 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hn.trans_le hN)
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 := integral_sq_sub_armMean_true hn hN fun i ↦ y i - q * (z i - fpMean z)
  rw [fpMean_lin] at h1
  have h0 : (fun T ↦ (regMean T y z q - fpMean y) ^ 2) =ᵐ[creSubsetMeasure ι n] fun T ↦
      (armMean T (fun i ↦ y i - q * (z i - fpMean z)) true - fpMean y) ^ 2 :=
    (ae_nonempty hn).mono fun T hT ↦ by dsimp only; rw [regMean_eq_armMean hT y z q]
  rw [integral_congr_ae h0, h1, fpVar_def, fpCov_def, fpMean_lin]
  have h2 : ∀ i, (y i - q * (z i - fpMean z) - fpMean y) * (y i - q * (z i - fpMean z) - fpMean y) =
      ((y i - fpMean y) - q * (z i - fpMean z)) ^ 2 := fun i ↦ by ring
  simp only [h2]
  field_simp

lemma sum_sq_residual (y z : ι → ℝ) (q : ℝ) :
    ∑ i, ((y i - fpMean y) - q * (z i - fpMean z)) ^ 2 = ∑ i, (y i - fpMean y) ^ 2 -
      2 * q * ∑ i, (z i - fpMean z) * (y i - fpMean y) + q ^ 2 * ∑ i, (z i - fpMean z) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The population least squares slope minimizes the sum of squared prediction errors; the
minimum is unique. -/
theorem sum_sq_residual_plsSlope {z : ι → ℝ} (hz : ∑ i, (z i - fpMean z) ^ 2 ≠ 0) (y : ι → ℝ)
    (q : ℝ) :
    ∑ i, ((y i - fpMean y) - q * (z i - fpMean z)) ^ 2 =
      ∑ i, ((y i - fpMean y) - plsSlope y z * (z i - fpMean z)) ^ 2 +
        (q - plsSlope y z) ^ 2 * ∑ i, (z i - fpMean z) ^ 2 := by
  rw [sum_sq_residual, sum_sq_residual, plsSlope]
  field_simp
  ring

/-- **Section 4.1**: the slope `q_PLS` minimizes the variance over fixed slopes. -/
theorem variance_plsSlope_le (hn : 0 < n) (hN : n ≤ Fintype.card ι) {z : ι → ℝ}
    (hz : ∑ i, (z i - fpMean z) ^ 2 ≠ 0) (y : ι → ℝ) (q : ℝ) :
    ∫ T, (regMean T y z (plsSlope y z) - fpMean y) ^ 2 ∂creSubsetMeasure ι n ≤
      ∫ T, (regMean T y z q - fpMean y) ^ 2 ∂creSubsetMeasure ι n := by
  have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Nat.succ_le_of_lt hn).trans hN
  have h2 : (n : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have h3 : 0 ≤ (Fintype.card ι : ℝ) - 1 := by linarith
  have h4 : 0 ≤ (Fintype.card ι : ℝ) - n := by linarith
  rw [variance_regMean hn hN, variance_regMean hn hN]
  gcongr _ * (_ * ?_)
  rw [sum_sq_residual_plsSlope hz y q]
  have : 0 ≤ (q - plsSlope y z) ^ 2 * ∑ i, (z i - fpMean z) ^ 2 := by positivity
  linarith

/-- **Section 4.1**: the estimator with slope `q_PLS` has lower variance than the sample mean,
unless `q_PLS = 0`. -/
theorem variance_plsSlope_lt (hn : 0 < n) (hN : n < Fintype.card ι) {z : ι → ℝ}
    (hz : ∑ i, (z i - fpMean z) ^ 2 ≠ 0) {y : ι → ℝ} (hq : plsSlope y z ≠ 0) :
    ∫ T, (regMean T y z (plsSlope y z) - fpMean y) ^ 2 ∂creSubsetMeasure ι n <
      ∫ T, (armMean T y true - fpMean y) ^ 2 ∂creSubsetMeasure ι n := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (Nat.succ_le_of_lt hn).trans_lt hN
  have h2 : (n : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have h3 : 0 < (Fintype.card ι : ℝ) - 1 := by linarith
  have h4 : 0 < (Fintype.card ι : ℝ) - n := by linarith
  have h5 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : ∀ T : ι → Bool, armMean T y true = regMean T y z 0 := fun T ↦ by simp [regMean]
  simp only [h0]
  rw [variance_regMean hn hN.le, variance_regMean hn hN.le]
  have h6 : (0 : ℝ) < Fintype.card ι := by linarith
  have h7 : 0 < ∑ i, (z i - fpMean z) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Ne.symm hz)
  gcongr _ * (_ * ?_)
  rw [sum_sq_residual_plsSlope hz y 0]
  have : 0 < (0 - plsSlope y z) ^ 2 * ∑ i, (z i - fpMean z) ^ 2 := by
    rw [zero_sub, neg_sq]; positivity
  linarith

/-- The two regression estimators differ by the error in the slope times that in the mean. -/
theorem regMean_sub (T : ι → Bool) (y z : ι → ℝ) (q r : ℝ) :
    regMean T y z q - regMean T y z r = (q - r) * (fpMean z - armMean T z true) := by
  simp only [regMean]; ring

/-- **Section 6, remark (iii)**: if the adjustment factor varies with the sample, the bias is
`-cov(q, z̄_S)`. -/
theorem bias_regMean (hn : 0 < n) (hN : n ≤ Fintype.card ι) (y z : ι → ℝ)
    (q : (ι → Bool) → ℝ) :
    ∫ T, regMean T y z (q T) ∂creSubsetMeasure ι n - fpMean y =
      -(∫ T, q T * armMean T z true ∂creSubsetMeasure ι n -
        (∫ T, q T ∂creSubsetMeasure ι n) * ∫ T, armMean T z true ∂creSubsetMeasure ι n) := by
  have hi : ∀ f : (ι → Bool) → ℝ, Integrable f (creSubsetMeasure ι n) :=
    fun f ↦ integrable_creSubsetMeasure n f
  have h1 : ∀ T, regMean T y z (q T) =
      armMean T y true + (q T * fpMean z - q T * armMean T z true) := fun T ↦ by
    rw [regMean]; ring
  simp only [h1]
  rw [integral_add (hi _) (hi _), integral_sub (hi _) (hi _), integral_mul_const,
    integral_armMean_true hn hN, integral_armMean_true hn hN]
  ring

/-- **Section 6, remark (iii)**: the expectation of the linearized error of the OLS estimator, in
which the sample moments that divide the slope error are replaced by their population values:
`-(1/σ_z²) (1/n - 1/N) (1/N) ∑ e_i (z_i - z̄)²`, times `N / (N - 1)`. Here `e` is the prediction
error of the population regression. -/
theorem leading_bias (hn : 0 < n) (hN : n ≤ Fintype.card ι) {z e : ι → ℝ}
    (he : ∑ i, (z i - fpMean z) * e i = 0) :
    ∫ T, armMean T (fun i ↦ (z i - fpMean z) * e i) true / popCov z z *
        (fpMean z - armMean T z true) ∂creSubsetMeasure ι n =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (-(1 / popCov z z) * (1 / n - 1 / Fintype.card ι) *
          (1 / Fintype.card ι * ∑ i, e i * (z i - fpMean z) ^ 2)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hn.trans_le hN)
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have h0 : fpMean (fun i ↦ (z i - fpMean z) * e i) = 0 := by rw [fpMean_def, he, zero_div]
  have h1 := integral_mul_sub_armMean_true hn hN (fun i ↦ (z i - fpMean z) * e i) z
  rw [h0] at h1
  have h2 : ∀ T : ι → Bool, armMean T (fun i ↦ (z i - fpMean z) * e i) true / popCov z z *
      (fpMean z - armMean T z true) = -(1 / popCov z z) *
      ((armMean T (fun i ↦ (z i - fpMean z) * e i) true - 0) * (armMean T z true - fpMean z)) :=
    fun T ↦ by ring
  simp only [h2]
  rw [integral_const_mul, h1, fpCov_def, h0]
  have h3 : ∑ i, ((z i - fpMean z) * e i - 0) * (z i - fpMean z) =
      ∑ i, e i * (z i - fpMean z) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3]
  field_simp

end Sampling

section Experiment

variable {n : ℕ}

/-- The linearized error in group `B`. -/
theorem leading_bias_false (hN : n < Fintype.card ι) {z e : ι → ℝ}
    (he : ∑ i, (z i - fpMean z) * e i = 0) :
    ∫ T, armMean T (fun i ↦ (z i - fpMean z) * e i) false / popCov z z *
        (fpMean z - armMean T z false) ∂creSubsetMeasure ι n =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (-(1 / popCov z z) * (1 / ((Fintype.card ι : ℝ) - n) - 1 / Fintype.card ι) *
          (1 / Fintype.card ι * ∑ i, e i * (z i - fpMean z) ^ 2)) := by
  have hsym := integral_creCompl_creSubsetMeasure hN.le fun T ↦
    armMean T (fun i ↦ (z i - fpMean z) * e i) true / popCov z z * (fpMean z - armMean T z true)
  simp only [armMean_creCompl, Bool.not_true] at hsym
  rw [hsym, leading_bias (Nat.sub_pos_of_lt hN) (Nat.sub_le _ _) he, Nat.cast_sub hN.le]

/-- **Section 6, remark (iv)**: the expectation of the linearized error of `ATÊ_interact` with a
single covariate; `ea` and `eb` are the prediction errors of the population regressions of `a` and
`b` on `z`. -/
theorem leading_bias_interact (hn : 0 < n) (hN : n < Fintype.card ι) {z ea eb : ι → ℝ}
    (ha : ∑ i, (z i - fpMean z) * ea i = 0) (hb : ∑ i, (z i - fpMean z) * eb i = 0) :
    ∫ T, (armMean T (fun i ↦ (z i - fpMean z) * ea i) true / popCov z z *
          (fpMean z - armMean T z true) -
        armMean T (fun i ↦ (z i - fpMean z) * eb i) false / popCov z z *
          (fpMean z - armMean T z false)) ∂creSubsetMeasure ι n =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * (-(1 / popCov z z) *
        ((1 / n - 1 / Fintype.card ι) * (1 / Fintype.card ι * ∑ i, ea i * (z i - fpMean z) ^ 2) -
          (1 / ((Fintype.card ι : ℝ) - n) - 1 / Fintype.card ι) *
            (1 / Fintype.card ι * ∑ i, eb i * (z i - fpMean z) ^ 2))) := by
  rw [integral_sub (integrable_creSubsetMeasure n _) (integrable_creSubsetMeasure n _),
    leading_bias hn hN.le ha, leading_bias_false hN hb]
  ring

/-- **Section 7.3**: the expectation of the linearized error of `ATÊ_adj` with a single covariate,
`-(z̄_A - z̄_B)` times the numerator of the slope error over `N σ_z²`. The numerator uses the
prediction errors `a - ā - (z - z̄) q` and `b - b̄ - (z - z̄) q`; the result does not depend on
`q`. It is the printed leading term times `N / (N - 1)`. -/
theorem leading_bias_adj (hn : 0 < n) (hN : n < Fintype.card ι) (a b z : ι → ℝ) (q : ℝ) :
    ∫ T, -((armMean T z true - armMean T z false) *
        ((∑ i, (z i - fpMean z) * (observed T a b i - (if T i then fpMean a else fpMean b) -
          (z i - fpMean z) * q)) / (Fintype.card ι * popCov z z))) ∂creSubsetMeasure ι n =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (-(1 / Fintype.card ι) * (1 / popCov z z) *
          (1 / Fintype.card ι * ∑ i, ((a i - b i) - ate a b) * (z i - fpMean z) ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < (Fintype.card ι : ℝ) - n := by
    have : (n : ℝ) < Fintype.card ι := by exact_mod_cast hN
    linarith
  have hN0 : (0 : ℝ) < Fintype.card ι := by linarith
  let d : ι → ℝ := fun i ↦ (z i - fpMean z) * ((a i - b i) - ate a b)
  let c : ℝ := ∑ i, (z i - fpMean z) * (b i - fpMean b - (z i - fpMean z) * q)
  have heq : (fun T : ι → Bool ↦ -((armMean T z true - armMean T z false) *
        ((∑ i, (z i - fpMean z) * (observed T a b i - (if T i then fpMean a else fpMean b) -
          (z i - fpMean z) * q)) / (Fintype.card ι * popCov z z)))) =ᵐ[creSubsetMeasure ι n]
      fun T ↦ -(n / ((Fintype.card ι - n) * popCov z z)) *
          ((armMean T d true - fpMean d) * (armMean T z true - fpMean z)) +
        -((c + n * fpMean d) / ((Fintype.card ι - n) * popCov z z)) *
          (armMean T z true - fpMean z) := by
    filter_upwards [ae_card_true_creSubsetMeasure ι n] with T hT
    have hF : ((armSet T false).card : ℝ) = Fintype.card ι - n := by
      have h := card_armSet_false_of_mem_creAssignmentSet (mem_creAssignmentSet.2 hT)
      rw [h, Nat.cast_sub hN.le]
    have hm := card_mul_fpMean T z
    rw [hT, hF] at hm
    have hdiff : armMean T z true - armMean T z false =
        Fintype.card ι / (Fintype.card ι - n) * (armMean T z true - fpMean z) := by
      field_simp
      linarith
    have hsum : ∑ i, (z i - fpMean z) * (observed T a b i -
        (if T i then fpMean a else fpMean b) - (z i - fpMean z) * q) =
        n * armMean T d true + c := by
      have h1 : (n : ℝ) * armMean T d true = ∑ i, if T i = true then d i else 0 := by
        rw [armMean_def, hT, mul_div_cancel₀ _ hn'.ne', sum_armSet_eq_ite]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases h : T i <;> simp only [d, observed, ate, h, ite_true, Bool.false_eq_true, ite_false]
      · ring
      · ring
    rw [hdiff, hsum]
    field_simp
    ring
  have := isProbabilityMeasure_creSubsetMeasure hN.le
  have hzero : ∫ T, (armMean T z true - fpMean z) ∂creSubsetMeasure ι n = 0 := by
    rw [integral_sub (integrable_creSubsetMeasure n _) (integrable_creSubsetMeasure n _),
      integral_armMean_true hn hN.le, integral_const, probReal_univ, one_smul, sub_self]
  rw [integral_congr_ae heq, integral_add (integrable_creSubsetMeasure n _)
    (integrable_creSubsetMeasure n _), integral_const_mul, integral_const_mul,
    integral_mul_sub_armMean_true hn hN.le, hzero, mul_zero, add_zero, fpCov_def]
  have h3 : ∑ i, (d i - fpMean d) * (z i - fpMean z) =
      ∑ i, ((a i - b i) - ate a b) * (z i - fpMean z) ^ 2 := by
    have h0 : ∑ i, (z i - fpMean z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, fpMean_def,
        mul_div_cancel₀ _ hN0.ne', sub_self]
    have h4 : ∀ i, (d i - fpMean d) * (z i - fpMean z) =
        ((a i - b i) - ate a b) * (z i - fpMean z) ^ 2 - fpMean d * (z i - fpMean z) :=
      fun i ↦ by simp only [d]; ring
    simp only [h4]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  rw [h3]
  field_simp

/-- With a constant treatment effect the leading term of Section 7.3 is zero. -/
theorem leading_bias_adj_const (hn : 0 < n) (hN : n < Fintype.card ι) {a b : ι → ℝ} {c : ℝ}
    (hc : ∀ i, a i - b i = c) (z : ι → ℝ) (q : ℝ) :
    ∫ T, -((armMean T z true - armMean T z false) *
        ((∑ i, (z i - fpMean z) * (observed T a b i - (if T i then fpMean a else fpMean b) -
          (z i - fpMean z) * q)) / (Fintype.card ι * popCov z z))) ∂creSubsetMeasure ι n = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hn.trans hN)
  have h : ate a b = c := by
    rw [ate, ← fpMean_sub]
    simp only [hc]
    exact fpMean_const c
  rw [leading_bias_adj hn hN]
  simp [hc, h]

/-- **Section 6, remark (v)**: if the adjustment factors do not vary with the assignment, the
adjusted estimator of the average treatment effect is unbiased. -/
theorem integral_fixed_adjustment {κ : Type*} [Fintype κ] (hn : 0 < n)
    (hN : n < Fintype.card ι) (a b : ι → ℝ) (z : ι → κ → ℝ) (qa qb : κ → ℝ) :
    ∫ T, (adjMean T (observed T a b) z true qa - adjMean T (observed T a b) z false qb)
      ∂creSubsetMeasure ι n = ate a b := by
  have hi : ∀ f : (ι → Bool) → ℝ, Integrable f (creSubsetMeasure ι n) :=
    fun f ↦ integrable_creSubsetMeasure n f
  have h1 : ∀ T : ι → Bool, adjMean T (observed T a b) z true qa =
      armMean T a true - ∑ k, (armMean T (fun i ↦ z i k) true - fpMean fun i ↦ z i k) * qa k :=
    fun T ↦ by
      rw [adjMean, armMean_congr (r := a) fun i hi ↦ by simp [observed, hi]]; rfl
  have h2 : ∀ T : ι → Bool, adjMean T (observed T a b) z false qb =
      armMean T b false - ∑ k, (armMean T (fun i ↦ z i k) false - fpMean fun i ↦ z i k) * qb k :=
    fun T ↦ by
      rw [adjMean, armMean_congr (r := b) fun i hi ↦ by simp [observed, hi]]; rfl
  have := isProbabilityMeasure_creSubsetMeasure hN.le
  have h3 : ∀ (g : Bool) (k : κ),
      ∫ T, (armMean T (fun i ↦ z i k) g - fpMean fun i ↦ z i k) ∂creSubsetMeasure ι n = 0 :=
    fun g k ↦ by
      rw [integral_sub (hi _) (hi _), integral_const, probReal_univ, one_smul]
      cases g
      · rw [integral_armMean_false hN, sub_self]
      · rw [integral_armMean_true hn hN.le, sub_self]
  simp only [h1, h2]
  rw [integral_sub (hi _) (hi _), integral_sub (hi _) (hi _), integral_sub (hi _) (hi _),
    integral_finsetSum _ fun _ _ ↦ hi _, integral_finsetSum _ fun _ _ ↦ hi _,
    integral_armMean_true hn hN.le, integral_armMean_false hN]
  simp only [integral_mul_const, h3, zero_mul, Finset.sum_const_zero, sub_zero, ate]

end Experiment

section HC2

/-- The regressors `(1, T)`. -/
def unadjDesign (T : ι → Bool) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i ↦ ![1, if T i then 1 else 0]

omit [Fintype ι] in
lemma unadjDesign_dotProduct (T : ι → Bool) (i : ι) (v : Fin 2 → ℝ) :
    unadjDesign T i ⬝ᵥ v = v 0 + if T i then v 1 else 0 := by
  simp only [unadjDesign, dotProduct, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, ite_mul, zero_mul]

lemma sum_split (T : ι → Bool) (q : ι → ℝ) :
    ∑ i, q i = ∑ i ∈ armSet T true, q i + ∑ i ∈ armSet T false, q i := by
  rw [sum_armSet_eq_ite, sum_armSet_eq_ite, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by cases T i <;> simp

lemma gram_unadj (T : ι → Bool) : gramMatrix (unadjDesign T) =
    !![((armSet T true).card : ℝ) + (armSet T false).card, (armSet T true).card;
      (armSet T true).card, (armSet T true).card] := by
  have h1 : ∑ i, (if T i then (1 : ℝ) else 0) = (armSet T true).card := by
    rw [armSet_def, Finset.card_filter]; push_cast; rfl
  have h2 := sum_split T fun _ ↦ (1 : ℝ)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  ext j k
  rw [gramMatrix_apply]
  have h3 : ∑ i, (if T i then (if T i then (1 : ℝ) else 0) else 0) = (armSet T true).card := by
    rw [← h1]; exact Finset.sum_congr rfl fun i _ ↦ by cases T i <;> simp
  fin_cases j <;> fin_cases k <;> simp [unadjDesign, h1, h3, ← h2]

variable {T : ι → Bool}

lemma isUnit_gram_unadj (h1 : 0 < (armSet T true).card) (h0 : 0 < (armSet T false).card) :
    IsUnit (gramMatrix (unadjDesign T)).det := by
  rw [gram_unadj, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
  have h1' : (0 : ℝ) < (armSet T true).card := by exact_mod_cast h1
  have h0' : (0 : ℝ) < (armSet T false).card := by exact_mod_cast h0
  have : ((armSet T true).card + (armSet T false).card : ℝ) * (armSet T true).card -
      (armSet T true).card * (armSet T true).card =
      (armSet T false).card * (armSet T true).card := by ring
  rw [this]
  positivity

lemma gram_unadj_inv_mulVec (h1 : 0 < (armSet T true).card) (h0 : 0 < (armSet T false).card)
    (x w : ℝ) : (gramMatrix (unadjDesign T))⁻¹ *ᵥ ![x, w] =
      ![(x - w) / (armSet T false).card,
        w / (armSet T true).card - (x - w) / (armSet T false).card] := by
  have h1' : ((armSet T true).card : ℝ) ≠ 0 := by exact_mod_cast h1.ne'
  have h0' : ((armSet T false).card : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have : ![x, w] = gramMatrix (unadjDesign T) *ᵥ ![(x - w) / (armSet T false).card,
        w / (armSet T true).card - (x - w) / (armSet T false).card] := by
    rw [gram_unadj]
    ext j
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
  rw [this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_gram_unadj h1 h0),
    Matrix.one_mulVec]

/-- The regression of `Y` on `T` gives the arm means. -/
lemma estimate_unadj (h1 : 0 < (armSet T true).card) (h0 : 0 < (armSet T false).card)
    (Y : ι → ℝ) : multipleOlsEstimate (unadjDesign T) Y =
      ![armMean T Y false, armMean T Y true - armMean T Y false] := by
  have hxy : (unadjDesign T)ᵀ *ᵥ Y =
      ![∑ i ∈ armSet T true, Y i + ∑ i ∈ armSet T false, Y i, ∑ i ∈ armSet T true, Y i] := by
    ext j
    fin_cases j
    · simp [Matrix.mulVec, dotProduct, unadjDesign, ← sum_split T Y]
    · simp [Matrix.mulVec, dotProduct, unadjDesign, sum_armSet_eq_ite]
  rw [multipleOlsEstimate_def, hxy, gram_unadj_inv_mulVec h1 h0]
  simp only [add_sub_cancel_left, armMean_def]

/-- **Theorem 2, remark (v)**: when the difference in means is computed by regressing `Y` on `T`,
the HC2 estimator is Neyman's variance estimate `σ̂²_a / n_A + σ̂²_b / (n - n_A)`, with the sample
variances of `Y` in the two groups. -/
theorem hc2_eq_neyman (h1 : 2 ≤ (armSet T true).card) (h0 : 2 ≤ (armSet T false).card)
    (Y : ι → ℝ) :
    multipleOlsEstimate (unadjDesign T) Y 1 = ateUnadj T Y ∧
      hcCovMatrix 1 (unadjDesign T) Y 1 1 =
        armVar T Y true / (armSet T true).card + armVar T Y false / (armSet T false).card := by
  have h1' : 0 < (armSet T true).card := by omega
  have h0' : 0 < (armSet T false).card := by omega
  have hA : (2 : ℝ) ≤ (armSet T true).card := by exact_mod_cast h1
  have hB : (2 : ℝ) ≤ (armSet T false).card := by exact_mod_cast h0
  refine ⟨by rw [estimate_unadj h1' h0']; rfl, ?_⟩
  have hq := hcCovMatrix_quadForm_eq 1 (unadjDesign T) Y ![0, 1]
  have hl : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (hcCovMatrix 1 (unadjDesign T) Y *ᵥ ![0, 1]) =
      hcCovMatrix 1 (unadjDesign T) Y 1 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hl] at hq
  rw [hq, sum_split T]
  have hrow : ∀ i, unadjDesign T i = ![1, if T i then 1 else 0] := fun i ↦ rfl
  congr 1
  · rw [armVar_def, armCov_def, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : T i = true := mem_armSet.1 hi
    have hlev : olsLeverage (unadjDesign T) i = 1 / (armSet T true).card := by
      rw [olsLeverage_eq_quadForm, hrow, hi']
      simp only [ite_true]
      rw [gram_unadj_inv_mulVec h1' h0']
      simp
    have hres : multipleOlsResidual (unadjDesign T) Y i = Y i - armMean T Y true := by
      rw [multipleOlsResidual_apply]
      change Y i - unadjDesign T i ⬝ᵥ _ = _
      rw [estimate_unadj h1' h0', unadjDesign_dotProduct, hi']
      simp
    rw [hcWeight_apply, hlev, hres, gram_unadj_inv_mulVec h1' h0', unadjDesign_dotProduct, hi']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, pow_one]
    have h3 : ((armSet T true).card : ℝ) - 1 ≠ 0 := by linarith
    have h4 : ((armSet T true).card : ℝ) ≠ 0 := by linarith
    rw [one_sub_div h4]
    field_simp
    ring
  · rw [armVar_def, armCov_def, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : T i = false := mem_armSet.1 hi
    have hlev : olsLeverage (unadjDesign T) i = 1 / (armSet T false).card := by
      rw [olsLeverage_eq_quadForm, hrow, hi']
      simp only [Bool.false_eq_true, ite_false]
      rw [gram_unadj_inv_mulVec h1' h0']
      simp
    have hres : multipleOlsResidual (unadjDesign T) Y i = Y i - armMean T Y false := by
      rw [multipleOlsResidual_apply]
      change Y i - unadjDesign T i ⬝ᵥ _ = _
      rw [estimate_unadj h1' h0', unadjDesign_dotProduct, hi']
      simp
    rw [hcWeight_apply, hlev, hres, gram_unadj_inv_mulVec h1' h0', unadjDesign_dotProduct, hi']
    simp only [Matrix.cons_val_zero, Bool.false_eq_true, ite_false, pow_one, add_zero]
    have h3 : ((armSet T false).card : ℝ) - 1 ≠ 0 := by linarith
    have h4 : ((armSet T false).card : ℝ) ≠ 0 := by linarith
    rw [one_sub_div h4]
    field_simp
    ring

end HC2

end ExperimentLib.Lin2013
