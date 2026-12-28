module

public import ExperimentLib.Probability.SphericalMoments
public import ExperimentLib.Probability.TruncatedChiSquared
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# A Gaussian vector conditioned on its Mahalanobis distance

Let `X` be a centered Gaussian vector with covariance matrix `S`, possibly singular, let `G` be a
generalized inverse of `S` (`S G S = S`), for example its pseudo-inverse, and let `r` be the rank
of `S`. Then `X' G X` has the chi-squared distribution with `r` degrees of freedom, and given
`X' G X ≤ a` the vector `X` has mean zero and covariance matrix `v S` with
`v = P(χ²_{r+2} ≤ a) / P(χ²_r ≤ a)` [morgan2012rerandomization].

## Main results

* `setIntegral_ball_inner_mul_inner`: second moments of a standard Gaussian vector over a ball.
* `setIntegral_ball_sq_mul_sq`: fourth moments in two orthogonal directions.
* `map_matrixQuadForm_multivariateGaussian`: the chi-squared law.
* `setIntegral_inner_mahalanobis`, `setIntegral_inner_mul_inner_mahalanobis`: first and second
  moments of `X` over the event `X' G X ≤ a`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open MeasureTheory Module Set Matrix WithLp TauCeti.Probability
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

section Ball

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma isSphericallySymmetric_restrict_ball (a : ℝ) :
    IsSphericallySymmetric ((stdGaussian E).restrict {x | ‖x‖ ^ 2 ≤ a}) :=
  (isSphericallySymmetric_stdGaussian (E := E)).restrict fun U ↦ by
    ext x
    simp

variable [Nontrivial E]

lemma setIntegral_ball_norm_sq (a : ℝ) :
    ∫ x in {x | ‖x‖ ^ 2 ≤ a}, ‖x‖ ^ 2 ∂stdGaussian E =
      finrank ℝ E * cdf (chiSquaredMeasure (finrank ℝ E + 2)) a := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [← setIntegral_Iic_id_chiSquaredMeasure hd, ← stdGaussian_map_norm_sq E,
    setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop)]
  rfl

/-- Second moments of a standard Gaussian vector over a ball. -/
theorem setIntegral_ball_inner_mul_inner (a : ℝ) (u v : E) :
    ∫ x in {x | ‖x‖ ^ 2 ≤ a}, ⟪u, x⟫ * ⟪v, x⟫ ∂stdGaussian E =
      ⟪u, v⟫ * cdf (chiSquaredMeasure (finrank ℝ E + 2)) a := by
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  have h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow two_ne_zero
  rw [(isSphericallySymmetric_restrict_ball E a).integral_inner_mul_inner h2.integrableOn,
    setIntegral_ball_norm_sq, mul_div_cancel_left₀ _ hd]

/-- Fourth moments of a standard Gaussian vector over a ball, in two orthogonal directions. -/
theorem setIntegral_ball_sq_mul_sq (a : ℝ) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    ∫ x in {x | ‖x‖ ^ 2 ≤ a}, ⟪u, x⟫ ^ 2 * ⟪v, x⟫ ^ 2 ∂stdGaussian E =
      cdf (chiSquaredMeasure (finrank ℝ E + 4)) a := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have h4 : Integrable (fun x : E ↦ ‖x‖ ^ 4) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) 4 (by simp)).integrable_norm_pow (by norm_num)
  have h5 : ∫ x in {x | ‖x‖ ^ 2 ≤ a}, ‖x‖ ^ 4 ∂stdGaussian E =
      finrank ℝ E * (finrank ℝ E + 2) * cdf (chiSquaredMeasure (finrank ℝ E + 4)) a := by
    rw [← setIntegral_Iic_sq_chiSquaredMeasure hd, ← stdGaussian_map_norm_sq E,
      setIntegral_map measurableSet_Iic (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [(isSphericallySymmetric_restrict_ball E a).integral_sq_mul_sq h4.integrableOn hu hv huv, h5]
  field_simp

end Ball

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {S G : Matrix κ κ ℝ}

/-- The square root of a covariance matrix, as a linear map. -/
noncomputable abbrev sqrtCLM (S : Matrix κ κ ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ :=
  toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

lemma sqrtCLM_inner (S : Matrix κ κ ℝ) (x y : EuclideanSpace ℝ κ) :
    ⟪sqrtCLM S x, y⟫ = ⟪x, sqrtCLM S y⟫ := by
  have h : IsSelfAdjoint (sqrtCLM S) := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  have h1 := ContinuousLinearMap.adjoint_inner_left (sqrtCLM S) y x
  rwa [h.adjoint_eq] at h1

lemma sqrtCLM_sqrtCLM (hS : S.PosSemidef) (x : EuclideanSpace ℝ κ) :
    sqrtCLM S (sqrtCLM S x) = toEuclideanCLM (𝕜 := ℝ) S x := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg]

/-- The span of the columns of `S`, as the range of its square root. -/
noncomputable abbrev covRange (S : Matrix κ κ ℝ) : Submodule ℝ (EuclideanSpace ℝ κ) :=
  LinearMap.range (sqrtCLM S).toLinearMap

lemma finrank_covRange (hS : S.PosSemidef) : finrank ℝ (covRange S) = S.rank := by
  have h1 : (CFC.sqrt S).conjTranspose * CFC.sqrt S = S := by
    rw [show (CFC.sqrt S).conjTranspose = CFC.sqrt S from (CFC.sqrt_nonneg S).isSelfAdjoint,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg]
  have h2 : S.rank = (CFC.sqrt S).rank := by
    conv_lhs => rw [← h1]
    exact rank_conjTranspose_mul_self _
  rw [h2, rank_eq_finrank_range_toLin (CFC.sqrt S) (EuclideanSpace.basisFun κ ℝ).toBasis
    (EuclideanSpace.basisFun κ ℝ).toBasis]
  congr 1

/-- `S^{1/2}` ignores the part of its argument orthogonal to its range. -/
lemma sqrtCLM_proj (S : Matrix κ κ ℝ) (z : EuclideanSpace ℝ κ) :
    sqrtCLM S ((covRange S).orthogonalProjectionOnto z) = sqrtCLM S z := by
  rw [← sub_eq_zero, ← map_sub, ← inner_self_eq_zero (𝕜 := ℝ), sqrtCLM_inner]
  have h := (covRange S).sub_starProjection_mem_orthogonal z
  have h1 := (Submodule.mem_orthogonal' _ _).1 h
    (sqrtCLM S (sqrtCLM S ((covRange S).orthogonalProjectionOnto z - z))) ⟨_, rfl⟩
  rw [← neg_sub, inner_neg_left]
  simpa using h1

/-- On the range of `S^{1/2}` the quadratic form of a generalized inverse is the squared norm. -/
lemma matrixQuadForm_sqrtCLM (hS : S.PosSemidef) (hG : S * G * S = S) (w : covRange S) :
    matrixQuadForm G (sqrtCLM S w) = ‖w‖ ^ 2 := by
  obtain ⟨w, y, rfl⟩ := w
  have h1 : toEuclideanCLM (𝕜 := ℝ) S (toEuclideanCLM (𝕜 := ℝ) G (toEuclideanCLM (𝕜 := ℝ) S y)) =
      toEuclideanCLM (𝕜 := ℝ) S y := by
    conv_rhs => rw [← hG]
    simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have h2 : ‖(⟨sqrtCLM S y, y, rfl⟩ : covRange S)‖ ^ 2 = ⟪y, toEuclideanCLM (𝕜 := ℝ) S y⟫ := by
    rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq, sqrtCLM_inner, sqrtCLM_sqrtCLM hS]
  have h3 : ∀ x, G.toEuclideanLin x = toEuclideanCLM (𝕜 := ℝ) G x := fun x ↦ rfl
  refine Eq.trans ?_ h2.symm
  rw [matrixQuadForm_def, h3]
  change ⟪sqrtCLM S (sqrtCLM S y), toEuclideanCLM (𝕜 := ℝ) G (sqrtCLM S (sqrtCLM S y))⟫ = _
  rw [sqrtCLM_sqrtCLM hS, ← sqrtCLM_sqrtCLM hS y, sqrtCLM_inner, sqrtCLM_inner, sqrtCLM_sqrtCLM hS,
    sqrtCLM_sqrtCLM hS, h1]

/-- A centered Gaussian vector is `S^{1/2}` applied to a standard Gaussian vector on the range of
`S^{1/2}`. -/
lemma multivariateGaussian_eq_map (S : Matrix κ κ ℝ) :
    multivariateGaussian 0 S =
      (stdGaussian (covRange S)).map fun w : covRange S ↦ sqrtCLM S w := by
  rw [← (covRange S).map_orthogonalProjectionOnto_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), multivariateGaussian]
  congr 1
  funext z
  rw [zero_add, Function.comp_apply, sqrtCLM_proj]

lemma measurable_matrixQuadForm (G : Matrix κ κ ℝ) : Measurable (matrixQuadForm G) := by
  have h : matrixQuadForm G = fun x ↦ ⟪x, toEuclideanCLM (𝕜 := ℝ) G x⟫ := rfl
  rw [h]
  fun_prop

lemma measurableSet_matrixQuadForm_le (G : Matrix κ κ ℝ) (a : ℝ) :
    MeasurableSet {x | matrixQuadForm G x ≤ a} :=
  measurableSet_le (measurable_matrixQuadForm G) measurable_const

/-- **The law of the Mahalanobis distance**, with as many degrees of freedom as the rank of the
covariance matrix. -/
theorem map_matrixQuadForm_multivariateGaussian (hS : S.PosSemidef) (hG : S * G * S = S) :
    (multivariateGaussian 0 S).map (matrixQuadForm G) = chiSquaredMeasure S.rank := by
  rw [multivariateGaussian_eq_map, Measure.map_map (measurable_matrixQuadForm G) (by fun_prop),
    ← finrank_covRange hS, ← stdGaussian_map_norm_sq]
  exact congrArg (fun f ↦ (stdGaussian (covRange S)).map f)
    (funext fun w ↦ matrixQuadForm_sqrtCLM hS hG w)

/-- Integrals of `X` over the event that its Mahalanobis distance is at most `a`. -/
lemma setIntegral_mahalanobis (hS : S.PosSemidef) (hG : S * G * S = S) (a : ℝ)
    {f : EuclideanSpace ℝ κ → ℝ} (hf : Measurable f) :
    ∫ x in {x | matrixQuadForm G x ≤ a}, f x ∂multivariateGaussian 0 S =
      ∫ w in {w | ‖w‖ ^ 2 ≤ a}, f (sqrtCLM S w) ∂stdGaussian (covRange S) := by
  rw [multivariateGaussian_eq_map, setIntegral_map (measurableSet_matrixQuadForm_le G a)
    hf.aestronglyMeasurable (by fun_prop)]
  have h : (fun w : covRange S ↦ sqrtCLM S w) ⁻¹' {x | matrixQuadForm G x ≤ a} =
      {w | ‖w‖ ^ 2 ≤ a} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, matrixQuadForm_sqrtCLM hS hG w]
  rw [h]

lemma inner_sqrtCLM_coe (S : Matrix κ κ ℝ) (u : EuclideanSpace ℝ κ) (w : covRange S) :
    ⟪u, sqrtCLM S w⟫ = ⟪(⟨sqrtCLM S u, u, rfl⟩ : covRange S), w⟫ := by
  rw [← sqrtCLM_inner]
  rfl

theorem measureReal_mahalanobis_le (hS : S.PosSemidef) (hG : S * G * S = S) (hr : 0 < S.rank)
    (a : ℝ) : (multivariateGaussian 0 S).real {x | matrixQuadForm G x ≤ a} =
      cdf (chiSquaredMeasure S.rank) a := by
  rw [cdf_chiSquared_eq_real (by exact_mod_cast hr),
    ← map_matrixQuadForm_multivariateGaussian hS hG,
    map_measureReal_apply (measurable_matrixQuadForm G) measurableSet_Iic]
  rfl

/-- Linear functions of `X` have mean zero over the event. -/
theorem setIntegral_inner_mahalanobis (hS : S.PosSemidef) (hG : S * G * S = S) (a : ℝ)
    (u : EuclideanSpace ℝ κ) :
    ∫ x in {x | matrixQuadForm G x ≤ a}, ⟪u, x⟫ ∂multivariateGaussian 0 S = 0 := by
  rw [setIntegral_mahalanobis hS hG a (by fun_prop)]
  simp only [inner_sqrtCLM_coe]
  exact (isSphericallySymmetric_restrict_ball _ a).integral_inner _

/-- **Second moments of `X` over the event.** -/
theorem setIntegral_inner_mul_inner_mahalanobis (hS : S.PosSemidef) (hG : S * G * S = S)
    (hr : 0 < S.rank) (a : ℝ) (u v : EuclideanSpace ℝ κ) :
    ∫ x in {x | matrixQuadForm G x ≤ a}, ⟪u, x⟫ * ⟪v, x⟫ ∂multivariateGaussian 0 S =
      cdf (chiSquaredMeasure (S.rank + 2)) a * (u ⬝ᵥ S *ᵥ v) := by
  have hn : Nontrivial (covRange S) := by
    rw [← finrank_covRange hS] at hr
    exact finrank_pos_iff.1 hr
  rw [setIntegral_mahalanobis hS hG a (by fun_prop)]
  simp only [inner_sqrtCLM_coe]
  rw [setIntegral_ball_inner_mul_inner, finrank_covRange hS, mul_comm]
  congr 1
  rw [Submodule.coe_inner, sqrtCLM_inner, sqrtCLM_sqrtCLM hS, inner_toEuclideanCLM]

end ProbabilityTheory
