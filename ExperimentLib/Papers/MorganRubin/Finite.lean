module

public import ExperimentLib.Papers.MorganRubin.Setup
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Morgan and Rubin (2012), Sections 3 and 4: exact identities under complete randomization

`K` of the `n` units are treated, so `p_w = K / n`. `covX x` is the sample covariance matrix of the
covariates, with divisor `n - 1`, and `diffX x w` is the difference in the covariate means.

## Main results

* `diffX_eq`: Section 3, the difference in means as a linear function of `W`.
* `sum_within`: the within-group sums of products are the total ones less the between-group ones.
* `mean_effect`, `cov_effect`, `cov_diffX`: the first two moments of the difference in means.
* `mahalanobis_eq`: the two expressions for the Mahalanobis distance agree.
* `estimate_decomposition`, `parts_uncorrelated`, `fpVar_split`, `variances`, `exists_projection`:
  the decomposition in the proof of Theorem 3.2.
* `mahalanobis_affine`, `discriminant_affine`: affine invariance.
* `distance_constant`: with a pseudo-inverse and at least as many covariates as units, `M = n - 1`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `n p_w (1 - p_w)`, for `K` treated units among `n`. -/
noncomputable def effSize (ι : Type*) [Fintype ι] (K : ℕ) : ℝ :=
  K * ((Fintype.card ι : ℝ) - K) / Fintype.card ι

/-- The difference in the covariate means. -/
noncomputable def diffX (x : κ → ι → ℝ) (w : ι → Bool) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k ↦ effectHat (x k) (x k) w

/-- The sample covariance matrix of the covariates. -/
noncomputable def covX (x : κ → ι → ℝ) : Matrix κ κ ℝ := Matrix.of fun j k ↦ fpCov (x j) (x k)

omit [Fintype κ] [DecidableEq κ] in
@[simp] lemma diffX_apply (x : κ → ι → ℝ) (w : ι → Bool) (k : κ) :
    diffX x w k = effectHat (x k) (x k) w := rfl

omit [Fintype κ] [DecidableEq κ] in
@[simp] lemma covX_apply (x : κ → ι → ℝ) (j k : κ) : covX x j k = fpCov (x j) (x k) := rfl

lemma effectHat_eq (y1 y0 : ι → ℝ) (w : ι → Bool) :
    effectHat y1 y0 w = fpDiffInMeans w y1 y0 := by
  rw [fpDiffInMeans_def, effectHat]

section Counts

variable {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

lemma effSize_pos : 0 < effSize ι K := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (K : ℝ) < Fintype.card ι := by exact_mod_cast hKn
  exact div_pos (mul_pos h1 (sub_pos.2 h2)) (h1.trans h2)

lemma card_sub_one_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
  have h2 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (Nat.lt_of_le_of_lt hK hKn)
  linarith

omit hK in
lemma card_false {w : ι → Bool} (hw : (armSet w true).card = K) :
    ((armSet w false).card : ℝ) = Fintype.card ι - K := by
  rw [card_armSet_false_of_mem_creAssignmentSet (mem_creAssignmentSet.2 hw), Nat.cast_sub hKn.le]

/-- **Section 3**: the difference in means of a covariate as a linear function of `W`. -/
theorem diffX_eq {w : ι → Bool} (hw : (armSet w true).card = K) (q : ι → ℝ) :
    effectHat q q w =
      (∑ i, q i * ((if w i then 1 else 0) - (K : ℝ) / Fintype.card ι)) / effSize ι K := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (K : ℝ) < Fintype.card ι := by exact_mod_cast hKn
  have h3 : ((Fintype.card ι : ℝ) - K) ≠ 0 := (sub_pos.2 h2).ne'
  have h4 : (Fintype.card ι : ℝ) ≠ 0 := (h1.trans h2).ne'
  have h5 : ∑ i, q i * ((if w i then 1 else 0) - (K : ℝ) / Fintype.card ι) =
      ∑ i ∈ armSet w true, q i - K / Fintype.card ι * ∑ i, q i := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, armSet_def,
      Finset.sum_filter, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h6 := sum_armSet_add_compl w q true
  simp only [Bool.not_true] at h6
  rw [h5, effectHat, armMean_def, armMean_def, hw, card_false hKn hw, effSize, ← h6]
  field_simp
  ring

/-- The within-group sums of products are the total sums of products less the between-group ones. -/
theorem sum_within {w : ι → Bool} (hw : (armSet w true).card = K) (q r : ι → ℝ) :
    ∑ i ∈ armSet w true, (q i - armMean w q true) * (r i - armMean w r true) +
        ∑ i ∈ armSet w false, (q i - armMean w q false) * (r i - armMean w r false) =
      ((Fintype.card ι : ℝ) - 1) * fpCov q r -
        effSize ι K * (effectHat q q w * effectHat r r w) := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (K : ℝ) < Fintype.card ι := by exact_mod_cast hKn
  have h3 : ((Fintype.card ι : ℝ) - K) ≠ 0 := (sub_pos.2 h2).ne'
  have h4 : (Fintype.card ι : ℝ) ≠ 0 := (h1.trans h2).ne'
  have h5 := (card_sub_one_pos hK hKn).ne'
  have hgen : ∀ (s : Finset ι) (c d : ℝ), ∑ i ∈ s, (q i - c) * (r i - d) =
      ∑ i ∈ s, q i * r i - d * ∑ i ∈ s, q i - c * ∑ i ∈ s, r i + s.card * (c * d) := by
    intro s c d
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h6 := sum_armSet_add_compl w q true
  have h7 := sum_armSet_add_compl w r true
  have h8 := sum_armSet_add_compl w (fun i ↦ q i * r i) true
  simp only [Bool.not_true] at h6 h7 h8
  rw [fpCov_def, mul_div_cancel₀ _ h5, hgen, hgen, hgen, effectHat, effectHat, effSize]
  simp only [armMean_def, fpMean_def, hw, card_false hKn hw, Finset.card_univ, ← h6, ← h7, ← h8]
  field_simp
  ring

/-- Neyman's covariance for two covariates. -/
lemma neymanCov_covariates (q r : ι → ℝ) : neymanCov K q q r r = fpCov q r / effSize ι K := by
  have h1 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (K : ℝ) < Fintype.card ι := by exact_mod_cast hKn
  have h3 : ((Fintype.card ι : ℝ) - K) ≠ 0 := (sub_pos.2 h2).ne'
  have h4 : (Fintype.card ι : ℝ) ≠ 0 := (h1.trans h2).ne'
  have h0 : fpCov (fun i ↦ q i - q i) (fun i ↦ r i - r i) = 0 := by simp [fpCov_def, fpMean_def]
  rw [neymanCov_def, effSize, Nat.cast_sub hKn.le, h0]
  field_simp
  ring

/-- **Section 3**: the covariance of two differences in means under complete randomization. -/
theorem cov_effect (q r : ι → ℝ) :
    ∫ w, effectHat q q w * effectHat r r w ∂creSubsetMeasure ι K = fpCov q r / effSize ι K := by
  have h := integral_mul_sub_diffInMeans_creSubsetMeasure hK hKn q q r r
  simp only [sub_self, sub_zero] at h
  simp only [effectHat_eq]
  rw [h, neymanCov_covariates hK hKn]

/-- The difference in means of a covariate has mean zero. -/
theorem mean_effect (q : ι → ℝ) : ∫ w, effectHat q q w ∂creSubsetMeasure ι K = 0 := by
  simp only [effectHat_eq]
  rw [integral_diffInMeans_creSubsetMeasure hK hKn, sub_self]

omit [Fintype κ] [DecidableEq κ] in
/-- **Section 3**: `Cov(X̄_T - X̄_C) = cov(x) / (n p_w (1 - p_w))` under complete randomization. -/
theorem cov_diffX (x : κ → ι → ℝ) (j k : κ) :
    cov[fun w ↦ diffX x w j, fun w ↦ diffX x w k; creSubsetMeasure ι K] =
      ((effSize ι K)⁻¹ • covX x) j k := by
  simp only [covariance, diffX_apply, mean_effect hK hKn, sub_zero, cov_effect hK hKn]
  rw [Matrix.smul_apply, covX_apply, smul_eq_mul, div_eq_inv_mul]

end Counts

section Linear

/-- The covariates combined with coefficients `b`. -/
def comb (b : κ → ℝ) (x : κ → ι → ℝ) (i : ι) : ℝ := ∑ j, b j * x j i

omit [DecidableEq κ] in
lemma armMean_comb (b : κ → ℝ) (x : κ → ι → ℝ) (w : ι → Bool) (t : Bool) :
    armMean w (comb b x) t = ∑ j, b j * armMean w (x j) t := by
  simp only [armMean_def, comb]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]

omit [DecidableEq κ] in
lemma effectHat_comb (b : κ → ℝ) (x : κ → ι → ℝ) (w : ι → Bool) :
    effectHat (comb b x) (comb b x) w = ∑ j, b j * effectHat (x j) (x j) w := by
  simp only [effectHat, armMean_comb, ← Finset.sum_sub_distrib, mul_sub]

omit [DecidableEq κ] in
lemma effectHat_comb_inner (b : EuclideanSpace ℝ κ) (x : κ → ι → ℝ) (w : ι → Bool) :
    effectHat (comb b x) (comb b x) w = ⟪b, diffX x w⟫ := by
  rw [effectHat_comb, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

omit [DecidableEq κ] in
lemma fpMean_comb (b : κ → ℝ) (x : κ → ι → ℝ) :
    fpMean (comb b x) = ∑ j, b j * fpMean (x j) := by
  simp only [fpMean_def, comb]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]

omit [DecidableEq κ] in
lemma fpCov_comb_left (b : κ → ℝ) (x : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov (comb b x) r = ∑ j, b j * fpCov (x j) r := by
  simp only [fpCov_def, fpMean_comb, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comb, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma fpCov_symm (q r : ι → ℝ) : fpCov q r = fpCov r q := by
  simp only [fpCov_def, mul_comm]

omit [DecidableEq κ] in
lemma fpCov_comb_right (b : κ → ℝ) (x : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov r (comb b x) = ∑ j, b j * fpCov r (x j) := by
  rw [fpCov_symm, fpCov_comb_left]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fpCov_symm]

lemma armMean_add_const {w : ι → Bool} {t : Bool} (h : (armSet w t).Nonempty) (q : ι → ℝ)
    (c : ℝ) : armMean w (fun i ↦ q i + c) t = armMean w q t + c := by
  have h0 : ((armSet w t).card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  rw [armMean_def, armMean_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma fpMean_add_const [Nonempty ι] (q : ι → ℝ) (c : ℝ) :
    fpMean (fun i ↦ q i + c) = fpMean q + c := by
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fpMean_def, fpMean_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  field_simp

lemma fpCov_add_const [Nonempty ι] (q r : ι → ℝ) (c d : ℝ) :
    fpCov (fun i ↦ q i + c) (fun i ↦ r i + d) = fpCov q r := by
  rw [fpCov_def, fpCov_def, fpMean_add_const, fpMean_add_const]
  simp only [add_sub_add_right_eq_sub]

lemma fpCov_add_left (q r s : ι → ℝ) :
    fpCov (fun i ↦ q i + r i) s = fpCov q s + fpCov r s := by
  have h : fpMean (fun i ↦ q i + r i) = fpMean q + fpMean r := by
    rw [fpMean_def, fpMean_def, fpMean_def, Finset.sum_add_distrib, add_div]
  rw [fpCov_def, fpCov_def, fpCov_def, h, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Linear

section Affine

/-- The affine transformation `c + A x` of the covariates. -/
def affine (c : κ → ℝ) (A : Matrix κ κ ℝ) (x : κ → ι → ℝ) (j : κ) (i : ι) : ℝ :=
  comb (A j) x i + c j

variable (c : κ → ℝ) (A : Matrix κ κ ℝ) (x : κ → ι → ℝ)

lemma diffX_affine {w : ι → Bool} (h1 : (armSet w true).Nonempty) (h0 : (armSet w false).Nonempty) :
    diffX (affine c A x) w = A.toEuclideanLin (diffX x w) := by
  ext j
  have : effectHat (affine c A x j) (affine c A x j) w =
      effectHat (comb (A j) x) (comb (A j) x) w := by
    rw [effectHat, effectHat]
    change armMean w (fun i ↦ comb (A j) x i + c j) true -
      armMean w (fun i ↦ comb (A j) x i + c j) false = _
    rw [armMean_add_const h1, armMean_add_const h0]
    ring
  rw [diffX_apply, this, effectHat_comb]
  rfl

omit [DecidableEq κ] in
lemma covX_affine [Nonempty ι] : covX (affine c A x) = A * covX x * Aᵀ := by
  ext j k
  change fpCov (fun i ↦ comb (A j) x i + c j) (fun i ↦ comb (A k) x i + c k) = _
  rw [fpCov_add_const, fpCov_comb_left]
  simp only [fpCov_comb_right, Matrix.mul_apply, transpose_apply, covX_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- An inner product with respect to an inverse covariance matrix does not change under a
nonsingular linear transformation. -/
theorem inner_affine (S : Matrix κ κ ℝ) {A : Matrix κ κ ℝ} (hA : IsUnit A.det)
    (u v : EuclideanSpace ℝ κ) :
    ⟪A.toEuclideanLin u, (A * S * Aᵀ)⁻¹.toEuclideanLin (A.toEuclideanLin v)⟫ =
      ⟪u, S⁻¹.toEuclideanLin v⟫ := by
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have h1 : (A * S * Aᵀ)⁻¹ = Aᵀ⁻¹ * S⁻¹ * A⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hin : ∀ (B : Matrix κ κ ℝ) (y z : EuclideanSpace ℝ κ),
      ⟪y, B.toEuclideanLin z⟫ = y.ofLp ⬝ᵥ (B *ᵥ z.ofLp) := fun B y z ↦ by
    rw [PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hin, hin, h1]
  change (A *ᵥ u.ofLp) ⬝ᵥ ((Aᵀ⁻¹ * S⁻¹ * A⁻¹) *ᵥ (A *ᵥ v.ofLp)) = _
  rw [mulVec_mulVec, Matrix.mul_assoc _ A⁻¹ A, nonsing_inv_mul _ hA, Matrix.mul_one,
    ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hAt, Matrix.one_mul]

/-- **Section 4**: Mahalanobis distance does not change under a nonsingular affine
transformation of the covariates. -/
theorem mahalanobis_affine {A : Matrix κ κ ℝ} (hA : IsUnit A.det) {w : ι → Bool}
    (h1 : (armSet w true).Nonempty) (h0 : (armSet w false).Nonempty) :
    mahalanobisForm (covX (affine c A x)) (diffX (affine c A x) w) =
      mahalanobisForm (covX x) (diffX x w) := by
  have : Nonempty ι := ⟨h1.choose⟩
  rw [mahalanobisForm_def, mahalanobisForm_def, diffX_affine c A x h1 h0, covX_affine,
    inner_affine _ hA]

/-- The within-group sums of squares and products. -/
noncomputable def within (x : κ → ι → ℝ) (w : ι → Bool) : Matrix κ κ ℝ := Matrix.of fun j k ↦
  ∑ i ∈ armSet w true, (x j i - armMean w (x j) true) * (x k i - armMean w (x k) true) +
    ∑ i ∈ armSet w false, (x j i - armMean w (x j) false) * (x k i - armMean w (x k) false)

/-- The estimated linear discriminant between the two groups, evaluated at the difference between
two units (the common factor `n - 2` in the pooled covariance matrix is left out). -/
noncomputable def discriminant (x : κ → ι → ℝ) (w : ι → Bool) (i j : ι) : ℝ :=
  ⟪WithLp.toLp 2 fun k ↦ x k i - x k j, (within x w)⁻¹.toEuclideanLin (diffX x w)⟫

omit [DecidableEq κ] in
lemma within_affine {w : ι → Bool} (h1 : (armSet w true).Nonempty)
    (h0 : (armSet w false).Nonempty) : within (affine c A x) w = A * within x w * Aᵀ := by
  have key : ∀ t, (armSet w t).Nonempty → ∀ j i,
      affine c A x j i - armMean w (affine c A x j) t =
        ∑ l, A j l * (x l i - armMean w (x l) t) := by
    intro t ht j i
    change comb (A j) x i + c j - armMean w (fun i ↦ comb (A j) x i + c j) t = _
    rw [armMean_add_const ht, armMean_comb, comb, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hs : ∀ (t : Bool) (j k : κ), ∑ i ∈ armSet w t,
      (∑ l, A j l * (x l i - armMean w (x l) t)) * (∑ m, A k m * (x m i - armMean w (x m) t)) =
      ∑ m, ∑ l, A j l * (∑ i ∈ armSet w t,
        (x l i - armMean w (x l) t) * (x m i - armMean w (x m) t)) * A k m := by
    intro t j k
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := armSet w t)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  ext j k
  simp only [within, Matrix.of_apply, key true h1, key false h0]
  rw [hs, hs]
  simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, Finset.sum_mul, mul_add, add_mul,
    Finset.sum_add_distrib]

/-- **Section 4**: the estimated best linear discriminant does not change either. -/
theorem discriminant_affine {A : Matrix κ κ ℝ} (hA : IsUnit A.det) {w : ι → Bool}
    (h1 : (armSet w true).Nonempty) (h0 : (armSet w false).Nonempty) (i j : ι) :
    discriminant (affine c A x) w i j = discriminant x w i j := by
  have h : (WithLp.toLp 2 fun k ↦ affine c A x k i - affine c A x k j : EuclideanSpace ℝ κ) =
      A.toEuclideanLin (WithLp.toLp 2 fun k ↦ x k i - x k j) := by
    ext k
    change comb (A k) x i + c k - (comb (A k) x j + c k) = ∑ l, A k l * (x l i - x l j)
    simp only [comb, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, mul_sub]
  rw [discriminant, discriminant, h, diffX_affine c A x h1 h0, within_affine c A x h1 h0,
    inner_affine _ hA]

end Affine

section Decomposition

variable {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

/-- **Section 3**: the two expressions for the Mahalanobis distance agree. -/
theorem mahalanobis_eq {x : κ → ι → ℝ} (hx : IsUnit (covX x).det) (d : EuclideanSpace ℝ κ) :
    mahalanobisForm ((effSize ι K)⁻¹ • covX x) d = effSize ι K * mahalanobisForm (covX x) d := by
  have h := (effSize_pos hK hKn).ne'
  have h1 : ((effSize ι K)⁻¹ • covX x)⁻¹ = effSize ι K • (covX x)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h, one_smul,
      mul_nonsing_inv _ hx]
  rw [mahalanobisForm_def, mahalanobisForm_def, h1, map_smul, LinearMap.smul_apply,
    inner_smul_right]

omit [DecidableEq κ] in
/-- **The proof of Theorem 3.2**: with an additive effect the estimator is the effect plus the part
from the covariates plus the part from the residuals, for any coefficients. -/
theorem estimate_decomposition {w : ι → Bool} (hw : (armSet w true).card = K) (x : κ → ι → ℝ)
    (b : EuclideanSpace ℝ κ) (b0 τ : ℝ) (e : ι → ℝ) :
    effectHat (fun i ↦ b0 + comb b x i + τ + e i) (fun i ↦ b0 + comb b x i + e i) w =
      ⟪b, diffX x w⟫ + τ + effectHat e e w := by
  have h1 : (armSet w true).Nonempty := Finset.card_pos.1 (hw ▸ hK)
  have h0 : (armSet w false).Nonempty := by
    refine Finset.card_pos.1 ?_
    have h := card_false hKn hw
    have h2 : (K : ℝ) < Fintype.card ι := by exact_mod_cast hKn
    exact_mod_cast h ▸ sub_pos.2 h2
  have hadd : ∀ (t : Bool) (f g : ι → ℝ), armMean w (fun i ↦ f i + g i) t =
      armMean w f t + armMean w g t := fun t f g ↦ by
    simp only [armMean_def, Finset.sum_add_distrib, add_div]
  have e1 : (fun i ↦ b0 + comb b x i + τ + e i) = fun i ↦ (comb b x i + e i) + (b0 + τ) := by
    funext i; ring
  have e2 : (fun i ↦ b0 + comb b x i + e i) = fun i ↦ (comb b x i + e i) + b0 := by
    funext i; ring
  rw [← effectHat_comb_inner, e1, e2, effectHat, effectHat, effectHat, armMean_add_const h1,
    armMean_add_const h0, hadd, hadd]
  ring

variable {x : κ → ι → ℝ} {b : κ → ℝ} {e : ι → ℝ} (he : ∀ j, fpCov (x j) e = 0)

include he

omit [DecidableEq κ] in
/-- **The proof of Theorem 3.2**: the two random parts are uncorrelated. -/
theorem parts_uncorrelated :
    ∫ w, effectHat (comb b x) (comb b x) w * effectHat e e w ∂creSubsetMeasure ι K = 0 := by
  rw [cov_effect hK hKn, fpCov_comb_left]
  simp [he]

omit hK hKn [DecidableEq κ] in
/-- The population variance of the outcome splits into the explained and the residual parts. -/
theorem fpVar_split [Nonempty ι] (b0 : ℝ) :
    fpVar (fun i ↦ b0 + comb b x i + e i) = fpVar (comb b x) + fpVar e := by
  have h : fpCov (comb b x) e = 0 := by rw [fpCov_comb_left]; simp [he]
  have e1 : (fun i ↦ b0 + comb b x i + e i) = fun i ↦ (comb b x i + e i) + b0 := by
    funext i; ring
  rw [fpVar_def, e1, fpCov_add_const, fpCov_add_left, fpCov_symm (comb b x), fpCov_symm e,
    fpCov_add_left, fpCov_add_left, h, fpCov_symm e, h, fpVar_def, fpVar_def]
  ring

omit [DecidableEq κ] in
/-- **The proof of Theorem 3.2, displays (evar) and (xvar)**: with `σ²` the variance of the outcome
within a group and `R²` the share that the projection explains, the residual part has variance
`σ² (1 - R²) / (n p_w (1 - p_w))`, the covariate part `σ² R² / (n p_w (1 - p_w))`, and the estimator
their sum. -/
theorem variances (b0 τ : ℝ) {r2 : ℝ}
    (hr : fpVar (comb b x) = r2 * fpVar (fun i ↦ b0 + comb b x i + e i)) :
    (∫ w, effectHat e e w ^ 2 ∂creSubsetMeasure ι K =
        fpVar (fun i ↦ b0 + comb b x i + e i) * (1 - r2) / effSize ι K) ∧
      (∫ w, effectHat (comb b x) (comb b x) w ^ 2 ∂creSubsetMeasure ι K =
        fpVar (fun i ↦ b0 + comb b x i + e i) * r2 / effSize ι K) ∧
      ∫ w, (effectHat (fun i ↦ b0 + comb b x i + τ + e i)
          (fun i ↦ b0 + comb b x i + e i) w - τ) ^ 2 ∂creSubsetMeasure ι K =
        fpVar (fun i ↦ b0 + comb b x i + e i) / effSize ι K := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hK.trans hKn)
  have h1 := fpVar_split (b := b) he b0
  have hsq : ∀ q : ι → ℝ, ∫ w, effectHat q q w ^ 2 ∂creSubsetMeasure ι K =
      fpVar q / effSize ι K := fun q ↦ by simp only [sq, cov_effect hK hKn, fpVar_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq]; congr 1; linarith
  · rw [hsq, hr]; ring
  · rw [← hsq]
    refine integral_congr_ae ((ae_card_true_creSubsetMeasure ι K).mono fun w hw ↦ ?_)
    have h2 := estimate_decomposition hK hKn hw x (WithLp.toLp 2 b) b0 τ e
    have h3 := estimate_decomposition hK hKn hw x (WithLp.toLp 2 b) b0 0 e
    simp only [add_zero] at h3
    beta_reduce
    rw [h2, h3]
    ring

end Decomposition

/-- **The proof of Theorem 3.2**: the projection exists when the covariates have a nonsingular
covariance matrix. -/
theorem exists_projection (x : κ → ι → ℝ) (hx : IsUnit (covX x).det) (y : ι → ℝ) :
    ∃ b : κ → ℝ, ∀ j, fpCov (x j) (fun i ↦ y i - comb b x i) = 0 := by
  refine ⟨(covX x)⁻¹ *ᵥ fun j ↦ fpCov (x j) y, fun j ↦ ?_⟩
  set b := (covX x)⁻¹ *ᵥ fun j ↦ fpCov (x j) y with hb
  have h1 : covX x *ᵥ b = fun j ↦ fpCov (x j) y := by
    rw [hb, mulVec_mulVec, mul_nonsing_inv _ hx, one_mulVec]
  have h2 := fpCov_add_left (fun i ↦ y i - comb b x i) (comb b x) (x j)
  simp only [sub_add_cancel] at h2
  have h3 : fpCov (comb b x) (x j) = fpCov (x j) y := by
    rw [fpCov_symm, fpCov_comb_right, ← congrFun h1 j]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [fpCov_symm]
  rw [h3, fpCov_symm y] at h2
  linarith

section Singular

variable {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

lemma fpVar_treated {w : ι → Bool} (hw : (armSet w true).card = K) :
    fpVar (fun i ↦ if w i then (1 : ℝ) else 0) = effSize ι K / ((Fintype.card ι : ℝ) - 1) := by
  have h4 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (hK.trans hKn).ne'
  have h1 : ∑ i, (if w i then (1 : ℝ) else 0) = K := by
    rw [Finset.sum_boole, ← hw, armSet_def]
  have h2 : fpMean (fun i ↦ if w i then (1 : ℝ) else 0) = K / Fintype.card ι := by
    rw [fpMean_def, h1]
  have h3 : ∀ i, ((if w i then (1 : ℝ) else 0) - K / Fintype.card ι) *
      ((if w i then (1 : ℝ) else 0) - K / Fintype.card ι) =
      (1 - 2 * (K / Fintype.card ι)) * (if w i then (1 : ℝ) else 0) +
        (K / Fintype.card ι) ^ 2 := fun i ↦ by split_ifs <;> ring
  rw [fpVar_def, fpCov_def, h2]
  simp only [h3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, effSize]
  congr 1
  field_simp
  ring

/-- **Section 3, more covariates than units**: if every variable on the units is an affine function
of the covariates, as when `k ≥ n` and the units are in general position, then the Mahalanobis
distance with a pseudo-inverse `G` of `cov(x)` is `n - 1` for every assignment. A criterion `M ≤ a`
then accepts every assignment or none. -/
theorem distance_constant {x : κ → ι → ℝ}
    (hx : ∀ q : ι → ℝ, ∃ (c : ℝ) (b : κ → ℝ), ∀ i, q i = c + comb b x i) {G : Matrix κ κ ℝ}
    (hG : covX x * G * covX x = covX x) {w : ι → Bool} (hw : (armSet w true).card = K) :
    effSize ι K * matrixQuadForm G (diffX x w) = (Fintype.card ι : ℝ) - 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (hK.trans hKn)
  have hN := (effSize_pos hK hKn).ne'
  have hn := (card_sub_one_pos hK hKn).ne'
  obtain ⟨c, b, hb⟩ := hx fun i ↦ if w i then 1 else 0
  set z : ι → ℝ := fun i ↦ if w i then 1 else 0 with hz
  have hz' : z = fun i ↦ comb b x i + c := funext fun i ↦ (hb i).trans (add_comm _ _)
  have hzm : fpMean z = K / Fintype.card ι := by
    rw [fpMean_def, hz, Finset.sum_boole, ← hw, armSet_def]
  have hcov : ∀ q, fpCov q z = fpCov q (comb b x) := fun q ↦ by
    have h1 : fpMean z = fpMean (comb b x) + c := by
      have h4 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (hK.trans hKn).ne'
      rw [hz', fpMean_def, fpMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp
    rw [fpCov_def, fpCov_def, h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz']
    ring
  have hd : (diffX x w).ofLp = (((Fintype.card ι : ℝ) - 1) / effSize ι K) • (covX x *ᵥ b) := by
    funext j
    have h1 : ∑ i, x j i * (z i - fpMean z) = ((Fintype.card ι : ℝ) - 1) * fpCov (x j) z := by
      rw [fpCov_def, mul_div_cancel₀ _ hn]
      have h2 : ∑ i, (z i - fpMean z) = 0 := by
        have h4 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (hK.trans hKn).ne'
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fpMean_def]
        field_simp
        ring
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, sub_zero]
    rw [Pi.smul_apply, smul_eq_mul, diffX_apply, diffX_eq hK hKn hw, ← hzm, h1, hcov,
      fpCov_comb_right, mulVec, dotProduct]
    rw [div_mul_eq_mul_div]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsymm : (covX x)ᵀ = covX x := by
    ext j k
    exact fpCov_symm _ _
  have hquad : b ⬝ᵥ covX x *ᵥ b = effSize ι K / ((Fintype.card ι : ℝ) - 1) := by
    rw [← fpVar_treated hK hKn hw, fpVar_def, hcov, fpCov_symm, hcov, fpCov_comb_left, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fpCov_comb_right, mulVec, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hq : matrixQuadForm G (diffX x w) = (diffX x w).ofLp ⬝ᵥ G *ᵥ (diffX x w).ofLp := by
    rw [matrixQuadForm_def, PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hC : (covX x *ᵥ b) ⬝ᵥ G *ᵥ (covX x *ᵥ b) = b ⬝ᵥ covX x *ᵥ b := by
    conv_rhs => rw [← hG]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec b, ← mulVec_transpose, hsymm]
  rw [hq, hd, mulVec_smul, smul_dotProduct, dotProduct_smul, hC, hquad, smul_eq_mul, smul_eq_mul]
  field_simp

/-- `distance_constant` when the covariates are the indicators of the units, so `k = n`. -/
theorem distance_indicators [DecidableEq ι] {G : Matrix ι ι ℝ}
    (hG : covX (fun j i : ι ↦ if i = j then (1 : ℝ) else 0) * G *
      covX (fun j i : ι ↦ if i = j then (1 : ℝ) else 0) =
        covX (fun j i : ι ↦ if i = j then (1 : ℝ) else 0))
    {w : ι → Bool} (hw : (armSet w true).card = K) :
    effSize ι K * matrixQuadForm G (diffX (fun j i : ι ↦ if i = j then (1 : ℝ) else 0) w) =
      (Fintype.card ι : ℝ) - 1 :=
  distance_constant hK hKn (fun q ↦ ⟨0, q, fun i ↦ by simp [comb]⟩) hG hw

end Singular

end ExperimentLib.MorganRubin
