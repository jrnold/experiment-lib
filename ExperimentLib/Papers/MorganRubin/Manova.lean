module

public import ExperimentLib.Papers.MorganRubin.Finite

/-!
# Morgan and Rubin (2012), Section 5.2: the statistics of multivariate analysis of variance

With two groups, `T` the total sums of squares and products and `H = m d d'` those between the
groups, the four standard statistics are strictly monotone functions of `t = m d' T⁻¹ d`, which is
`M / (n - 1)` for the Mahalanobis distance `M` of the paper.

## Main results

* `wilks`: Wilks's lambda is `1 - t`.
* `pillai`: Pillai's trace is `t`.
* `lawley_hotelling`: the Lawley-Hotelling trace is `t / (1 - t)`.
* `roy`: Roy's largest root is `t / (1 - t)`.
* `total_within`, `ratio_eq`: the matrices and `t` for the two groups in the experiment.
* `ratio_strictMono`: `t / (1 - t)` is strictly increasing for `t < 1`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Matrix ProbabilityTheory
open scoped RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℝ) (d : κ → ℝ) (m : ℝ)

/-- The sums of squares and products between two groups. -/
def between : Matrix κ κ ℝ := m • vecMulVec d d

/-- `m d' T⁻¹ d`. -/
noncomputable def ratio : ℝ := m * (d ⬝ᵥ T⁻¹ *ᵥ d)

omit [DecidableEq κ] in
lemma between_mulVec (v : κ → ℝ) : between d m *ᵥ v = (m * (d ⬝ᵥ v)) • d := by
  rw [between, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

variable {T}

/-- **Section 5.2, Wilks's lambda**. -/
theorem wilks (hT : IsUnit T.det) : (T - between d m).det / T.det = 1 - ratio T d m := by
  have h : T - between d m =
      T * (1 + replicateCol Unit (-(m • T⁻¹ *ᵥ d)) * replicateRow Unit d) := by
    have h1 : T * replicateCol Unit (-(m • T⁻¹ *ᵥ d)) = replicateCol Unit (-(m • d)) := by
      ext i j
      change (T *ᵥ (-(m • T⁻¹ *ᵥ d))) i = _
      rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
      rfl
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h1, sub_eq_add_neg]
    congr 1
    ext i j
    simp [between, vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [h, det_mul, det_one_add_replicateCol_mul_replicateRow, mul_div_cancel_left₀ _ hT.ne_zero,
    dotProduct_neg, dotProduct_smul, ratio, smul_eq_mul, sub_eq_add_neg]

/-- **Section 5.2, Pillai's trace**. -/
theorem pillai : (between d m * T⁻¹).trace = ratio T d m := by
  rw [between, Matrix.smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, ratio, smul_eq_mul,
    dotProduct_comm, dotProduct_mulVec]

lemma one_sub_ratio_ne_zero (hT : IsUnit T.det) (hE : IsUnit (T - between d m).det) :
    1 - ratio T d m ≠ 0 := by
  rw [← wilks d m hT]
  exact div_ne_zero hE.ne_zero hT.ne_zero

lemma within_inv_mulVec (hT : IsUnit T.det) (hE : IsUnit (T - between d m).det) :
    (T - between d m)⁻¹ *ᵥ d = (1 - ratio T d m)⁻¹ • T⁻¹ *ᵥ d := by
  have h0 := one_sub_ratio_ne_zero d m hT hE
  have h1 : (T - between d m) *ᵥ (T⁻¹ *ᵥ d) = (1 - ratio T d m) • d := by
    rw [sub_mulVec, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec, between_mulVec, sub_smul,
      one_smul, ratio]
  have h2 := congrArg (fun v ↦ (T - between d m)⁻¹ *ᵥ v) h1
  beta_reduce at h2
  rw [mulVec_mulVec, nonsing_inv_mul _ hE, one_mulVec, mulVec_smul] at h2
  rw [h2, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- **Section 5.2, the Lawley-Hotelling trace**. -/
theorem lawley_hotelling (hT : IsUnit T.det) (hE : IsUnit (T - between d m).det) :
    (between d m * (T - between d m)⁻¹).trace = ratio T d m / (1 - ratio T d m) := by
  have h : (between d m * (T - between d m)⁻¹).trace =
      m * (d ⬝ᵥ (T - between d m)⁻¹ *ᵥ d) := by
    rw [between, Matrix.smul_mul, trace_smul, vecMulVec_mul, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm, dotProduct_mulVec]
  rw [h, within_inv_mulVec d m hT hE, dotProduct_smul, smul_eq_mul, div_eq_inv_mul, ratio]
  ring

/-- **Section 5.2, Roy's largest root**: `t / (1 - t)` is an eigenvalue of `E⁻¹ H`, and every
other eigenvalue is zero. -/
theorem roy (hT : IsUnit T.det) (hE : IsUnit (T - between d m).det) (hd : d ≠ 0) :
    (∃ v ≠ 0, ((T - between d m)⁻¹ * between d m) *ᵥ v =
        (ratio T d m / (1 - ratio T d m)) • v) ∧
      ∀ (l : ℝ) (v : κ → ℝ), v ≠ 0 → ((T - between d m)⁻¹ * between d m) *ᵥ v = l • v →
        l = 0 ∨ l = ratio T d m / (1 - ratio T d m) := by
  have hmul : ∀ v, ((T - between d m)⁻¹ * between d m) *ᵥ v =
      (m * (d ⬝ᵥ v) * (1 - ratio T d m)⁻¹) • T⁻¹ *ᵥ d := fun v ↦ by
    rw [← mulVec_mulVec, between_mulVec, mulVec_smul, within_inv_mulVec d m hT hE, smul_smul]
  have hv : T⁻¹ *ᵥ d ≠ 0 := fun h ↦ hd <| by
    have := congrArg (fun v ↦ T *ᵥ v) h
    simpa [mulVec_mulVec, mul_nonsing_inv _ hT] using this
  refine ⟨⟨T⁻¹ *ᵥ d, hv, by rw [hmul, div_eq_mul_inv, ratio]⟩, fun l v hv0 h ↦ ?_⟩
  by_cases hl : l = 0
  · exact Or.inl hl
  right
  rw [hmul] at h
  have h1 := congrArg (fun u ↦ d ⬝ᵥ u) h
  simp only [dotProduct_smul, smul_eq_mul] at h1
  have h2 : d ⬝ᵥ v ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_mul, zero_smul] at h
    exact (smul_ne_zero hl hv0) h.symm
  have h3 : (d ⬝ᵥ v) * l = (d ⬝ᵥ v) * (ratio T d m / (1 - ratio T d m)) := by
    rw [mul_comm _ l, ← h1, ratio]
    ring
  exact mul_left_cancel₀ h2 h3

/-- The increasing function that links the last two statistics to the first two. -/
theorem ratio_strictMono : StrictMonoOn (fun t : ℝ ↦ t / (1 - t)) (Set.Iio 1) := by
  intro s hs t ht h
  have h1 : 0 < 1 - s := sub_pos.2 hs
  have h2 : 0 < 1 - t := sub_pos.2 ht
  beta_reduce
  rw [div_lt_div_iff₀ h1 h2]
  linarith

variable {ι : Type*} [Fintype ι] {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)

include hK hKn

omit [Fintype κ] [DecidableEq κ] in
/-- The within-group matrix is the total one less the between-group one. -/
theorem total_within (x : κ → ι → ℝ) {w : ι → Bool} (hw : (armSet w true).card = K) :
    within x w = ((Fintype.card ι : ℝ) - 1) • covX x - between (diffX x w).ofLp (effSize ι K) := by
  ext j k
  rw [within, Matrix.of_apply, sum_within hK hKn hw, Matrix.sub_apply, Matrix.smul_apply,
    covX_apply, between, Matrix.smul_apply, vecMulVec_apply]
  rfl

/-- **Section 5.2**: `t = M / (n - 1)`, with `M` the Mahalanobis distance of the paper. -/
theorem ratio_eq {x : κ → ι → ℝ} (hx : IsUnit (covX x).det) (w : ι → Bool) :
    ratio (((Fintype.card ι : ℝ) - 1) • covX x) (diffX x w).ofLp (effSize ι K) =
      mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w) / ((Fintype.card ι : ℝ) - 1) := by
  have h := (card_sub_one_pos hK hKn).ne'
  have h1 : (((Fintype.card ι : ℝ) - 1) • covX x)⁻¹ =
      ((Fintype.card ι : ℝ) - 1)⁻¹ • (covX x)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h, one_smul,
      mul_nonsing_inv _ hx]
  have h2 : mahalanobisForm (covX x) (diffX x w) =
      (diffX x w).ofLp ⬝ᵥ (covX x)⁻¹ *ᵥ (diffX x w).ofLp := by
    rw [mahalanobisForm_def, PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [mahalanobis_eq hK hKn hx, h2, ratio, h1, smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp

end ExperimentLib.MorganRubin
