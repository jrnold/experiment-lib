module

public import ExperimentLib.Papers.MorganRubin.Balance
public import ExperimentLib.Papers.MorganRubin.Finite
public import ExperimentLib.Probability.SlutskyConst
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT

/-!
# Morgan and Rubin (2012), Section 3.1: Theorem 3.1 in large samples

Over the finite set of assignments the difference in means is never exactly normal. For a sequence
of populations that satisfies the conditions of the finite-population central limit theorem, the
conclusion of Theorem 3.1 holds in the limit.

## Main definitions

* `CovariateSequence`: the conditions on the sequence of populations.

## Main results

* `tendsto_accept`: the acceptance probability converges to the chi-squared probability.
* `tendsto_cov`: the covariances after rerandomization, scaled by `n p_w (1 - p_w)`, converge to
  `v_a` times the limit of the covariances before rerandomization.
* `tendsto_reduction`: the percent reduction in variance of every linear combination converges to
  `100 (1 - v_a)`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology RealInnerProductSpace

namespace ExperimentLib.MorganRubin

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

section Form

omit [DecidableEq κ] in
lemma toEuclideanLin_comp [DecidableEq κ] (A B : Matrix κ κ ℝ) (v : EuclideanSpace ℝ κ) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i
  change (A *ᵥ (B *ᵥ v.ofLp)) i = ((A * B) *ᵥ v.ofLp) i
  rw [mulVec_mulVec]

lemma inner_toEuclideanLin (A : Matrix κ κ ℝ) (u v : EuclideanSpace ℝ κ) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, u i * (A *ᵥ v.ofLp) i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Cauchy-Schwarz for the inner product of the inverse of a positive definite matrix. -/
lemma sq_inner_le {S : Matrix κ κ ℝ} (hS : S.PosDef) (u d : EuclideanSpace ℝ κ) :
    ⟪u, d⟫ ^ 2 ≤ ⟪u, S.toEuclideanLin u⟫ * mahalanobisForm S d := by
  have hsymm : ∀ v w : EuclideanSpace ℝ κ, ⟪S.toEuclideanLin v, w⟫ = ⟪v, S.toEuclideanLin w⟫ :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 hS.1
  have h1 : ∀ v, S⁻¹.toEuclideanLin (S.toEuclideanLin v) = v := fun v ↦ by
    rw [toEuclideanLin_comp, nonsing_inv_mul _ (isUnit_det hS)]
    ext i
    change ((1 : Matrix κ κ ℝ) *ᵥ v.ofLp) i = v i
    rw [one_mulVec]
  have h2 : ∀ v, S.toEuclideanLin (S⁻¹.toEuclideanLin v) = v := fun v ↦ by
    rw [toEuclideanLin_comp, mul_nonsing_inv _ (isUnit_det hS)]
    ext i
    change ((1 : Matrix κ κ ℝ) *ᵥ v.ofLp) i = v i
    rw [one_mulVec]
  have h3 : ∀ t : ℝ, 0 ≤ ⟪u, S.toEuclideanLin u⟫ * (t * t) + (-2 * ⟪u, d⟫) * t +
      mahalanobisForm S d := fun t ↦ by
    have h4 := mahalanobisForm_nonneg hS (d - t • S.toEuclideanLin u)
    rw [mahalanobisForm_def, map_sub, map_smul, h1, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      hsymm u, h2, hsymm u, real_inner_comm u d, ← mahalanobisForm_def] at h4
    simp only [conj_trivial] at h4
    linarith
  have h5 := discrim_le_zero h3
  rw [discrim] at h5
  linarith

lemma mahalanobis_formula (S : Matrix κ κ ℝ) (d : EuclideanSpace ℝ κ) :
    mahalanobisForm S d = S.det⁻¹ * ∑ i, d i * (S.adjugate *ᵥ d.ofLp) i := by
  rw [mahalanobisForm_def, inner_toEuclideanLin, Matrix.inv_def, Ring.inverse_eq_inv',
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring

lemma continuous_adjugateForm : Continuous fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦
    ∑ i, p.1 i * ((Matrix.of p.2).adjugate *ᵥ p.1.ofLp) i := by
  have h1 : Continuous fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ (Matrix.of p.2).adjugate :=
    Continuous.matrix_adjugate (continuous_snd : Continuous fun p :
      EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ (Matrix.of p.2 : Matrix κ κ ℝ))
  have h2 : Continuous fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ p.1.ofLp := by fun_prop
  have h3 := h1.matrix_mulVec h2
  exact continuous_finsetSum _ fun i _ ↦ (by fun_prop : Continuous fun p :
    EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ p.1 i).mul ((continuous_apply i).comp h3)

lemma continuous_detForm :
    Continuous fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ (Matrix.of p.2).det :=
  Continuous.matrix_det (continuous_snd : Continuous fun p :
    EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦ (Matrix.of p.2 : Matrix κ κ ℝ))

lemma measurable_mahalanobis : Measurable fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦
    mahalanobisForm (Matrix.of p.2) p.1 := by
  simp only [mahalanobis_formula]
  exact continuous_detForm.measurable.inv.mul continuous_adjugateForm.measurable

/-- The Mahalanobis form is continuous in the vector and the matrix, at a nonsingular matrix. -/
lemma continuousAt_mahalanobis (d : EuclideanSpace ℝ κ) {S : κ → κ → ℝ}
    (hS : IsUnit (Matrix.of S).det) :
    ContinuousAt (fun p : EuclideanSpace ℝ κ × (κ → κ → ℝ) ↦
      mahalanobisForm (Matrix.of p.2) p.1) (d, S) := by
  simp only [mahalanobis_formula]
  exact (continuous_detForm.continuousAt.inv₀ hS.ne_zero).mul continuous_adjugateForm.continuousAt

end Form

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- A sequence of populations for the finite-population central limit theorem: both groups grow, the
covariance matrix converges to a positive definite one, and no unit dominates. -/
structure CovariateSequence (K : ℕ → ℕ) (x : ∀ n, κ → ι n → ℝ) (S : Matrix κ κ ℝ) : Prop where
  pos : ∀ n, 0 < K n
  lt : ∀ n, K n < Fintype.card (ι n)
  treated : Tendsto K atTop atTop
  control : Tendsto (fun n ↦ Fintype.card (ι n) - K n) atTop atTop
  cov : Tendsto (fun n ↦ covX (x n)) atTop (𝓝 S)
  posDef : S.PosDef
  lindeberg : ∀ k, Tendsto (fun n ↦ fpMaxSq (fun i ↦ x n k i - fpMean (x n k)) /
    ((min (K n) (Fintype.card (ι n) - K n) : ℕ) : ℝ)) atTop (𝓝 0)

variable {K : ℕ → ℕ} {x : ∀ n, κ → ι n → ℝ} {S : Matrix κ κ ℝ} (h : CovariateSequence K x S)

/-- The difference in means scaled to have covariance matrix `cov(x)`. -/
noncomputable def scaledDiff {ι : Type*} [Fintype ι] (K : ℕ) (x : κ → ι → ℝ) (w : ι → Bool) :
    EuclideanSpace ℝ κ := √(effSize ι K) • diffX x w

/-- The Mahalanobis distance of the paper, with the covariance matrix of the difference in means. -/
noncomputable def distance {ι : Type*} [Fintype ι] (K : ℕ) (x : κ → ι → ℝ) (w : ι → Bool) : ℝ :=
  mahalanobisForm ((effSize ι K)⁻¹ • covX x) (diffX x w)

lemma distance_eq {ι : Type*} [Fintype ι] {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)
    {x : κ → ι → ℝ} (hx : IsUnit (covX x).det) (w : ι → Bool) :
    distance K x w = mahalanobisForm (covX x) (scaledDiff K x w) := by
  rw [distance, mahalanobis_eq hK hKn hx, scaledDiff, mahalanobisForm_def, mahalanobisForm_def,
    map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp [Real.mul_self_sqrt (effSize_pos hK hKn).le]

include h

lemma CovariateSequence.clt :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (K n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (h.lt n).le
    TendstoInDistribution (fun n w ↦ scaledDiff (K n) (x n) w) atTop
      (id : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
      (fun n ↦ creSubsetMeasure (ι n) (K n)) (multivariateGaussian 0 S) := by
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (h.lt n).le
  have heff := fun n ↦ effSize_pos (h.pos n) (h.lt n)
  have hmax : ∀ k, Tendsto (fun n ↦ √(effSize (ι n) (K n)) ^ 2 *
      fpMaxSq (fun i ↦ x n k i - fpMean (x n k)) /
        ((min (K n) (Fintype.card (ι n) - K n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := fun k ↦ by
    refine squeeze_zero (fun n ↦ div_nonneg (mul_nonneg (sq_nonneg _) (fpMaxSq_nonneg _))
      (sq_nonneg _)) (fun n ↦ ?_) (h.lindeberg k)
    have h1 : (0 : ℝ) < K n := by exact_mod_cast h.pos n
    have h2 : (K n : ℝ) < Fintype.card (ι n) := by exact_mod_cast h.lt n
    have h3 : effSize (ι n) (K n) ≤ ((min (K n) (Fintype.card (ι n) - K n) : ℕ) : ℝ) := by
      rw [Nat.cast_min, Nat.cast_sub (h.lt n).le, effSize, div_le_iff₀ (h1.trans h2)]
      rcases min_cases (K n : ℝ) ((Fintype.card (ι n) : ℝ) - K n) with ⟨h4, -⟩ | ⟨h4, -⟩ <;>
        rw [h4] <;> nlinarith
    have h5 : (0 : ℝ) < ((min (K n) (Fintype.card (ι n) - K n) : ℕ) : ℝ) := (heff n).trans_le h3
    rw [Real.sq_sqrt (heff n).le, div_le_div_iff₀ (by positivity) h5]
    have := mul_le_mul_of_nonneg_right h3
      (fpMaxSq_nonneg (fun i ↦ x n k i - fpMean (x n k)))
    nlinarith
  have hcov : Tendsto (fun n ↦ √(effSize (ι n) (K n)) ^ 2 • neymanCovMatrix (K n) (x n) (x n))
      atTop (𝓝 S) := by
    refine h.cov.congr fun n ↦ ?_
    ext j k
    rw [Real.sq_sqrt (heff n).le, Matrix.smul_apply, neymanCovMatrix_apply,
      neymanCov_covariates (h.pos n) (h.lt n), covX_apply, smul_eq_mul,
      mul_div_cancel₀ _ (heff n).ne']
  have h1 := tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure K x x
    (fun n ↦ √(effSize (ι n) (K n))) S h.treated h.control (fun n ↦ (h.lt n).le)
    (.of_forall fun n ↦ Real.sqrt_pos.2 (heff n)) hcov hmax hmax
  refine h1.congr (fun n ↦ .of_forall fun w ↦ ?_) .rfl
  ext k
  simp [scaledDiff, effectHat_eq]

lemma CovariateSequence.eventually_posDef : ∀ᶠ n in atTop, (covX (x n)).PosDef := by
  have hdet : Tendsto (fun n ↦ (covX (x n)).det) atTop (𝓝 S.det) :=
    ((Continuous.matrix_det continuous_id).tendsto S).comp h.cov
  filter_upwards [hdet.eventually_ne h.posDef.det_pos.ne'] with n hn
  have heff := effSize_pos (h.pos n) (h.lt n)
  have h1 := posSemidef_neymanCovMatrix (h.pos n) (h.lt n) (x n) (x n)
  have h2 : covX (x n) = effSize (ι n) (K n) • neymanCovMatrix (K n) (x n) (x n) := by
    ext j k
    rw [Matrix.smul_apply, neymanCovMatrix_apply, neymanCov_covariates (h.pos n) (h.lt n),
      covX_apply, smul_eq_mul, mul_div_cancel₀ _ heff.ne']
  have h3 : (covX (x n)).PosSemidef := h2 ▸ h1.smul heff.le
  exact h3.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hn.isUnit)

/-- The means over the accepted assignments of a bounded function of the scaled difference in means
converge. -/
lemma CovariateSequence.tendsto_integral [Nonempty κ] {a : ℝ} {f : EuclideanSpace ℝ κ → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) :
    Tendsto (fun n ↦ ∫ w in {w | distance (K n) (x n) w ≤ a}, f (scaledDiff (K n) (x n) w)
        ∂creSubsetMeasure (ι n) (K n)) atTop
      (𝓝 (∫ y in {y | mahalanobisForm S y ≤ a}, f y ∂multivariateGaussian 0 S)) := by
  classical
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (h.lt n).le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let g : EuclideanSpace ℝ κ × (κ → κ → ℝ) → ℝ :=
    {p | mahalanobisForm (Matrix.of p.2) p.1 ≤ a}.indicator fun p ↦ f p.1
  have hset : MeasurableSet {p : EuclideanSpace ℝ κ × (κ → κ → ℝ) |
      mahalanobisForm (Matrix.of p.2) p.1 ≤ a} := measurable_mahalanobis measurableSet_Iic
  have hg : Measurable g := (hf.measurable.comp measurable_fst).indicator hset
  have hgC : ∀ p, |g p| ≤ C := fun p ↦ by
    by_cases hp : p ∈ {p : EuclideanSpace ℝ κ × (κ → κ → ℝ) |
        mahalanobisForm (Matrix.of p.2) p.1 ≤ a}
    · simp only [g, Set.indicator_of_mem hp]; exact hC _
    · simp only [g, Set.indicator_of_notMem hp, abs_zero]; exact hC0
  have hatom : ∀ᵐ y ∂multivariateGaussian 0 S, mahalanobisForm S y ≠ a := by
    have h1 : HasLaw (fun y : EuclideanSpace ℝ κ ↦ mahalanobisForm S y)
        (chiSquaredMeasure (Fintype.card κ)) (multivariateGaussian 0 S) :=
      law_mahalanobis HasLaw.id h.posDef
    have h2 : ∀ᵐ t ∂chiSquaredMeasure (Fintype.card κ), t ≠ a := by
      have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
      rw [chiSquaredMeasure_eq_withDensity hk]
      exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume a)
    rw [← h1.map_eq] at h2
    exact ae_of_ae_map h1.aemeasurable h2
  have hcont : ∀ᵐ y ∂multivariateGaussian 0 S, ContinuousAt g (id y, fun i j ↦ S i j) := by
    filter_upwards [hatom] with y hy
    have h1 := continuousAt_mahalanobis y (S := fun i j ↦ S i j) (isUnit_det h.posDef)
    have hy' : mahalanobisForm (Matrix.of fun i j ↦ S i j) y ≠ a := hy
    rcases lt_or_gt_of_ne hy' with h2 | h2
    · have h3 : g =ᶠ[𝓝 (id y, fun i j ↦ S i j)] fun p ↦ f p.1 := by
        filter_upwards [h1.eventually_lt continuousAt_const h2] with p hp
        exact Set.indicator_of_mem (s := {p : EuclideanSpace ℝ κ × (κ → κ → ℝ) |
          mahalanobisForm (Matrix.of p.2) p.1 ≤ a}) hp.le _
      exact (hf.comp continuous_fst).continuousAt.congr h3.symm
    · have h3 : g =ᶠ[𝓝 (id y, fun i j ↦ S i j)] fun _ ↦ 0 := by
        filter_upwards [continuousAt_const.eventually_lt h1 h2] with p hp
        exact Set.indicator_of_notMem (s := {p : EuclideanSpace ℝ κ × (κ → κ → ℝ) |
          mahalanobisForm (Matrix.of p.2) p.1 ≤ a}) (not_le.2 hp) _
      exact continuousAt_const.congr h3.symm
  have hs : Tendsto (fun n ↦ (fun i j ↦ covX (x n) i j : κ → κ → ℝ)) atTop
      (𝓝 fun i j ↦ S i j) := h.cov
  have hlim := h.clt.tendsto_integral_comp hs hg hgC hcont
  have e1 : ∫ y, g (id y, fun i j ↦ S i j) ∂multivariateGaussian 0 S =
      ∫ y in {y | mahalanobisForm S y ≤ a}, f y ∂multivariateGaussian 0 S := by
    have h1 : MeasurableSet {y | mahalanobisForm S y ≤ a} := measurableSet_matrixQuadForm_le S⁻¹ a
    rw [← integral_indicator h1]
    rfl
  rw [e1] at hlim
  refine hlim.congr' ?_
  filter_upwards [h.eventually_posDef] with n hn
  rw [← integral_indicator (MeasurableSet.of_discrete)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have h1 := distance_eq (h.pos n) (h.lt n) (isUnit_det hn) w
  simp only [Set.indicator, g]
  change (if mahalanobisForm (covX (x n)) (scaledDiff (K n) (x n) w) ≤ a then _ else _) =
    if distance (K n) (x n) w ≤ a then _ else _
  rw [h1]

/-- `CovariateSequence.tendsto_integral` for a function that is bounded on the event only. -/
lemma CovariateSequence.tendsto_integral_of_bound [Nonempty κ] {a : ℝ}
    {f : EuclideanSpace ℝ κ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ y, mahalanobisForm (covX (x n)) y ≤ a → |f y| ≤ C)
    (hC' : ∀ y, mahalanobisForm S y ≤ a → |f y| ≤ C) :
    Tendsto (fun n ↦ ∫ w in {w | distance (K n) (x n) w ≤ a}, f (scaledDiff (K n) (x n) w)
        ∂creSubsetMeasure (ι n) (K n)) atTop
      (𝓝 (∫ y in {y | mahalanobisForm S y ≤ a}, f y ∂multivariateGaussian 0 S)) := by
  let g : EuclideanSpace ℝ κ → ℝ := fun y ↦ max (-|C|) (min |C| (f y))
  have hgC : ∀ y, |g y| ≤ |C| := fun y ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩
  have hgf : ∀ y, |f y| ≤ C → g y = f y := fun y hy ↦ by
    have := abs_le.1 (hy.trans (le_abs_self C))
    change max (-|C|) (min |C| (f y)) = f y
    rw [min_eq_right this.2, max_eq_right this.1]
  have h1 := h.tendsto_integral (a := a) (f := g) (by fun_prop) hgC
  have e1 : ∫ y in {y | mahalanobisForm S y ≤ a}, g y ∂multivariateGaussian 0 S =
      ∫ y in {y | mahalanobisForm S y ≤ a}, f y ∂multivariateGaussian 0 S :=
    setIntegral_congr_fun (measurableSet_matrixQuadForm_le S⁻¹ a) fun y hy ↦ hgf y (hC' y hy)
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [hC, h.eventually_posDef] with n hn hpos
  refine setIntegral_congr_fun MeasurableSet.of_discrete fun w hw ↦ hgf _ (hn _ ?_)
  rw [← distance_eq (h.pos n) (h.lt n) (isUnit_det hpos)]
  exact hw

/-- **Section 3.1, large samples**: the acceptance probability converges to the probability of the
chi-squared distribution. -/
theorem tendsto_accept [Nonempty κ] (a : ℝ) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (K n)).real {w | distance (K n) (x n) w ≤ a}) atTop
      (𝓝 (cdf (chiSquaredMeasure (Fintype.card κ)) a)) := by
  have h1 := h.tendsto_integral (a := a) (f := fun _ ↦ 1) continuous_const (C := 1) (by simp)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  have h2 := measureReal_mahalanobis_le h.posDef.posSemidef (inv_isGenInverse h.posDef)
    (by rw [rank_posDef h.posDef]; exact Fintype.card_pos) a
  rw [rank_posDef h.posDef] at h2
  rw [← h2]
  exact h1

lemma CovariateSequence.bound {a : ℝ} (ha : 0 ≤ a) (u : EuclideanSpace ℝ κ) :
    ∃ C ≥ 0, (∀ᶠ n in atTop, ∀ y, mahalanobisForm (covX (x n)) y ≤ a → |⟪u, y⟫| ≤ C) ∧
      ∀ y, mahalanobisForm S y ≤ a → |⟪u, y⟫| ≤ C := by
  have hlim : Tendsto (fun n ↦ ⟪u, (covX (x n)).toEuclideanLin u⟫) atTop
      (𝓝 ⟪u, S.toEuclideanLin u⟫) := by
    simp only [inner_toEuclideanLin]
    have h1 : Continuous fun A : Matrix κ κ ℝ ↦ ∑ i, u i * (A *ᵥ u.ofLp) i :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_id continuous_const))
    exact (h1.tendsto S).comp h.cov
  set B := ⟪u, S.toEuclideanLin u⟫ with hB
  have hB0 : 0 ≤ B := by
    by_cases ha0 : u = 0
    · simp [hB, ha0]
    · have h2 := sq_inner_le h.posDef u u
      have h3 := mahalanobisForm_nonneg h.posDef u
      by_contra hneg
      have h4 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 ha0
      nlinarith [mul_nonneg (neg_nonneg.2 (not_le.1 hneg).le) h3]
  have key : ∀ {A : Matrix κ κ ℝ}, A.PosDef → ⟪u, A.toEuclideanLin u⟫ ≤ B + 1 →
      ∀ y, mahalanobisForm A y ≤ a → |⟪u, y⟫| ≤ 1 + (B + 1) * a := fun hA hle y hy ↦ by
    have h2 := sq_inner_le hA u y
    have h3 := mahalanobisForm_nonneg hA y
    have h4 : ⟪u, y⟫ ^ 2 ≤ (B + 1) * a :=
      h2.trans (mul_le_mul hle hy h3 (by linarith))
    rw [← sq_abs] at h4
    nlinarith [sq_nonneg (|⟪u, y⟫| - 1), abs_nonneg ⟪u, y⟫]
  refine ⟨1 + (B + 1) * a, by positivity, ?_, key h.posDef (by linarith)⟩
  filter_upwards [h.eventually_posDef, hlim.eventually_lt_const (lt_add_one B)] with n hn hn'
  exact key hn hn'.le

omit h [Fintype κ] [DecidableEq κ] in
private lemma cov_cond_eq {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {A : Set Ω} (hA : Q A ≠ 0) {f g : Ω → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    cov[f, g; Q[|A]] = (∫ ω in A, f ω * g ω ∂Q) / Q.real A -
      (∫ ω in A, f ω ∂Q) / Q.real A * ((∫ ω in A, g ω ∂Q) / Q.real A) := by
  have := cond_isProbabilityMeasure hA
  have h2 : ∀ {f : Ω → ℝ}, MemLp f 2 Q → MemLp f 2 Q[|A] := fun hf ↦
    (hf.restrict A).smul_measure (ENNReal.inv_ne_top.2 hA)
  rw [covariance_eq_sub (h2 hf) (h2 hg), integral_cond', integral_cond', integral_cond']
  rfl

/-- The covariances of the scaled difference in means given acceptance converge. -/
theorem tendsto_cov_scaled [Nonempty κ] {a : ℝ} (ha : 0 < a) (u v : EuclideanSpace ℝ κ) :
    Tendsto (fun n ↦ cov[fun w ↦ ⟪u, scaledDiff (K n) (x n) w⟫,
        fun w ↦ ⟪v, scaledDiff (K n) (x n) w⟫;
        (creSubsetMeasure (ι n) (K n))[|{w | distance (K n) (x n) w ≤ a}]]) atTop
      (𝓝 (varFactor (Fintype.card κ) a * (u ⬝ᵥ S *ᵥ v))) := by
  have := fun n ↦ isProbabilityMeasure_creSubsetMeasure (h.lt n).le
  have hk : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hrk : 0 < S.rank := by rw [rank_posDef h.posDef]; exact Fintype.card_pos
  have hp := cdf_chiSquared_pos hk ha
  have hacc := tendsto_accept h a
  obtain ⟨C, hC0, hC, hC'⟩ := h.bound ha.le u
  obtain ⟨D, hD0, hD, hD'⟩ := h.bound ha.le v
  have hu := h.tendsto_integral_of_bound (f := fun y ↦ ⟪u, y⟫) (by fun_prop) hC hC'
  have hv := h.tendsto_integral_of_bound (f := fun y ↦ ⟪v, y⟫) (by fun_prop) hD hD'
  have hmul : ∀ y : EuclideanSpace ℝ κ, |⟪u, y⟫| ≤ C → |⟪v, y⟫| ≤ D →
      |⟪u, y⟫ * ⟪v, y⟫| ≤ C * D := fun y h1 h2 ↦ by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC0
  have huv := h.tendsto_integral_of_bound (f := fun y ↦ ⟪u, y⟫ * ⟪v, y⟫) (by fun_prop)
    (C := C * D) (by filter_upwards [hC, hD] with n h1 h2 y hy using hmul y (h1 y hy) (h2 y hy))
    fun y hy ↦ hmul y (hC' y hy) (hD' y hy)
  have hS := h.posDef.posSemidef
  have hG := inv_isGenInverse h.posDef
  have eu : ∀ u : EuclideanSpace ℝ κ,
      ∫ y in {y | mahalanobisForm S y ≤ a}, ⟪u, y⟫ ∂multivariateGaussian 0 S = 0 :=
    setIntegral_inner_mahalanobis hS hG a
  have euv : ∫ y in {y | mahalanobisForm S y ≤ a}, ⟪u, y⟫ * ⟪v, y⟫ ∂multivariateGaussian 0 S =
      cdf (chiSquaredMeasure (S.rank + 2)) a * (u ⬝ᵥ S *ᵥ v) :=
    setIntegral_inner_mul_inner_mahalanobis hS hG hrk a u v
  rw [eu] at hu hv
  rw [euv] at huv
  have hlim := (huv.div hacc hp.ne').sub ((hu.div hacc hp.ne').mul (hv.div hacc hp.ne'))
  have e : cdf (chiSquaredMeasure (S.rank + 2)) a * (u ⬝ᵥ S *ᵥ v) /
      cdf (chiSquaredMeasure (Fintype.card κ)) a -
        0 / cdf (chiSquaredMeasure (Fintype.card κ)) a *
          (0 / cdf (chiSquaredMeasure (Fintype.card κ)) a) =
      varFactor (Fintype.card κ) a * (u ⬝ᵥ S *ᵥ v) := by
    rw [varFactor, chiSqRatio, rank_posDef h.posDef]
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [hacc.eventually_const_lt hp] with n hn
  have hA : creSubsetMeasure (ι n) (K n) {w | distance (K n) (x n) w ≤ a} ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hn
    exact lt_irrefl _ hn
  exact (cov_cond_eq hA .of_discrete .of_discrete).symm

omit h [DecidableEq κ] in
lemma cov_scaledDiff {ι : Type*} [Fintype ι] {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)
    (x : κ → ι → ℝ) (u v : EuclideanSpace ℝ κ) (Q : Measure (ι → Bool)) :
    cov[fun w ↦ ⟪u, scaledDiff K x w⟫, fun w ↦ ⟪v, scaledDiff K x w⟫; Q] =
      effSize ι K * cov[fun w ↦ ⟪u, diffX x w⟫, fun w ↦ ⟪v, diffX x w⟫; Q] := by
  simp only [scaledDiff, inner_smul_right]
  rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
    Real.mul_self_sqrt (effSize_pos hK hKn).le]

omit h [DecidableEq κ] in
/-- Before rerandomization the covariances are exactly `u' cov(x) v / (n p_w (1 - p_w))`. -/
theorem cov_initial_linear {ι : Type*} [Fintype ι] {K : ℕ} (hK : 0 < K) (hKn : K < Fintype.card ι)
    (x : κ → ι → ℝ) (u v : EuclideanSpace ℝ κ) :
    effSize ι K * cov[fun w ↦ ⟪u, diffX x w⟫, fun w ↦ ⟪v, diffX x w⟫; creSubsetMeasure ι K] =
      u ⬝ᵥ covX x *ᵥ v := by
  simp only [← effectHat_comb_inner]
  simp only [covariance, mean_effect hK hKn, sub_zero, cov_effect hK hKn]
  rw [mul_div_cancel₀ _ (effSize_pos hK hKn).ne', fpCov_comb_left]
  simp only [fpCov_comb_right]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

omit [DecidableEq κ] in
lemma CovariateSequence.tendsto_form (u v : EuclideanSpace ℝ κ) :
    Tendsto (fun n ↦ u ⬝ᵥ covX (x n) *ᵥ v) atTop (𝓝 (u ⬝ᵥ S *ᵥ v)) := by
  have h1 : Continuous fun A : Matrix κ κ ℝ ↦ u.ofLp ⬝ᵥ A *ᵥ v.ofLp :=
    Continuous.dotProduct continuous_const (Continuous.matrix_mulVec continuous_id continuous_const)
  exact (h1.tendsto S).comp h.cov

/-- **Section 3.1, large samples**: Theorem 3.1 in the limit. The covariances of the difference in
means, scaled by `n p_w (1 - p_w)`, converge to `u' S v` before rerandomization and to
`v_a u' S v` after it. -/
theorem tendsto_cov [Nonempty κ] {a : ℝ} (ha : 0 < a) (u v : EuclideanSpace ℝ κ) :
    Tendsto (fun n ↦ effSize (ι n) (K n) * cov[fun w ↦ ⟪u, diffX (x n) w⟫,
        fun w ↦ ⟪v, diffX (x n) w⟫; creSubsetMeasure (ι n) (K n)]) atTop (𝓝 (u ⬝ᵥ S *ᵥ v)) ∧
      Tendsto (fun n ↦ effSize (ι n) (K n) * cov[fun w ↦ ⟪u, diffX (x n) w⟫,
        fun w ↦ ⟪v, diffX (x n) w⟫;
        (creSubsetMeasure (ι n) (K n))[|{w | distance (K n) (x n) w ≤ a}]]) atTop
        (𝓝 (varFactor (Fintype.card κ) a * (u ⬝ᵥ S *ᵥ v))) := by
  constructor
  · simp only [fun n ↦ cov_initial_linear (h.pos n) (h.lt n) (x n) u v]
    exact h.tendsto_form u v
  · simp only [← fun n ↦ cov_scaledDiff (h.pos n) (h.lt n) (x n) u v]
    exact tendsto_cov_scaled h ha u v

/-- **Section 3.1, large samples**: the percent reduction in variance of every linear combination of
the covariates converges to `100 (1 - v_a)`. -/
theorem tendsto_reduction [Nonempty κ] {a : ℝ} (ha : 0 < a) {u : EuclideanSpace ℝ κ} (hu : u ≠ 0) :
    Tendsto (fun n ↦ 100 * (Var[fun w ↦ ⟪u, diffX (x n) w⟫; creSubsetMeasure (ι n) (K n)] -
        Var[fun w ↦ ⟪u, diffX (x n) w⟫;
          (creSubsetMeasure (ι n) (K n))[|{w | distance (K n) (x n) w ≤ a}]]) /
        Var[fun w ↦ ⟪u, diffX (x n) w⟫; creSubsetMeasure (ι n) (K n)]) atTop
      (𝓝 (100 * (1 - varFactor (Fintype.card κ) a))) := by
  obtain ⟨h1, h2⟩ := tendsto_cov h ha u u
  have hq : 0 < u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
    have := h.posDef.dotProduct_mulVec_pos (x := u.ofLp) fun h0 ↦ hu (by ext i; exact congrFun h0 i)
    simpa using this
  have h3 := ((h1.sub h2).div h1 hq.ne').const_mul 100
  have e : 100 * ((u.ofLp ⬝ᵥ S *ᵥ u.ofLp - varFactor (Fintype.card κ) a *
      (u.ofLp ⬝ᵥ S *ᵥ u.ofLp)) / (u.ofLp ⬝ᵥ S *ᵥ u.ofLp)) =
      100 * (1 - varFactor (Fintype.card κ) a) := by
    field_simp
  rw [e] at h3
  refine h3.congr fun n ↦ ?_
  have hm : ∀ Q : Measure (ι n → Bool), AEMeasurable (fun w ↦ ⟪u, diffX (x n) w⟫) Q := fun Q ↦
    Measurable.of_discrete.aemeasurable
  simp only [Pi.div_apply]
  rw [covariance_self (hm _), covariance_self (hm _), ← mul_sub,
    mul_div_mul_left _ _ (effSize_pos (h.pos n) (h.lt n)).ne', mul_div_assoc]

end ExperimentLib.MorganRubin
