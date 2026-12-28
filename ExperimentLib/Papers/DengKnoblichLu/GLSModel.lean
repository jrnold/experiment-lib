/-
The metric-level model of Deng, Knoblich & Lu (arXiv:1803.06336v4), Section 5.2, eq. (8), as a
statement about a random vector of metrics.

* `gls_mean_cov`: if `E X̄ = Mθ` and `Cov X̄ = Σ` with `Σ` positive definite and `M` of full column
  rank, then `θ̂ = (Mᵀ Σ⁻¹ M)⁻¹ Mᵀ Σ⁻¹ X̄` has mean `θ` and covariance `(Mᵀ Σ⁻¹ M)⁻¹`.
* `gls_unique_minimizer`: `θ̂` is the unique minimizer of `(x − Mβ)ᵀ Σ⁻¹ (x − Mβ)`, so it is the
  maximum likelihood estimator when `X̄` is `N(Mθ, Σ)`.
* `crossoverW_eq_gls`, `crossover_estimator`: for the cross-over model with `Σ_X = diag(Σ, Σ)`, the
  weights `crossoverW` are the GLS weights for `Δ`, with mean `Δ` and variance
  `2(ab − c²)/(a + b + 2c)`.
* `crossover_common_cov_fails`: the variance computed with a common `Σ` is wrong when the two
  groups have different covariances.

The minimizer is PaperLib's `glsResidualSq_eq_glsEstimator_iff`. PaperLib also has the mean and
covariance (`integral_glsEstimator`, `cov_glsEstimator`), but their module cannot be loaded together
with TauCeti's `Projection.Completeness`, which other files here use: both declare
`Submodule.IsOrtho.starProjection_sup`. So `gls_mean_cov` is proved here from the matrix identities
`gls_unbiased` and `gls_cov`.
-/
module

public import ExperimentLib.Papers.DengKnoblichLu.MissingData
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Matrix

namespace ExperimentLib
namespace DengKnoblichLu

section General

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-- PaperLib's `glsEstimator` is the paper's `(Mᵀ Σ⁻¹ M)⁻¹ Mᵀ Σ⁻¹ x`. -/
lemma glsEstimator_eq (S : Matrix n n ℝ) (M : Matrix n p ℝ) (x : n → ℝ) :
    glsEstimator S M x = ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ x := by
  rw [glsEstimator_def, glsDispersionMatrix_def, glsGramMatrix_def, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

/-- **The mean and covariance of `θ̂`** (Section 5.2): if `E X̄ = Mθ` and `Cov X̄ = Σ`, then
`θ̂ = (Mᵀ Σ⁻¹ M)⁻¹ Mᵀ Σ⁻¹ X̄` satisfies `E θ̂ = θ` and `Cov θ̂ = (Mᵀ Σ⁻¹ M)⁻¹`. -/
theorem gls_mean_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Matrix n n ℝ} {M : Matrix n p ℝ} (hS : S.PosDef) (hM : Function.Injective M.mulVec)
    (θ : p → ℝ) (X : Ω → n → ℝ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (hmean : ∀ i, ∫ ω, X ω i ∂P = (M *ᵥ θ) i)
    (hcov : ∀ i i', cov[fun ω => X ω i, fun ω => X ω i'; P] = S i i') :
    (∀ j, ∫ ω, (((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ X ω) j ∂P = θ j) ∧
      ∀ j k, cov[fun ω => (((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ X ω) j,
        fun ω => (((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ X ω) k; P] = (Mᵀ * S⁻¹ * M)⁻¹ j k := by
  have hF : IsUnit (Mᵀ * S⁻¹ * M).det := by
    have h := glsGramMatrix_mul_glsDispersionMatrix hS hM
    rw [glsGramMatrix_def] at h
    exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ h)
  have hSt : Sᵀ = S := hS.isHermitian.isSymm.eq
  have hA := gls_unbiased M S hF
  have hC := gls_cov M S hSt hS.det_pos.ne'.isUnit hF
  set A := (Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹ with hAdef
  have hL : ∀ j i, MemLp (fun ω => A j i * X ω i) 2 P := fun j i => (hX i).const_mul _
  simp only [mulVec, dotProduct]
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · rw [integral_finsetSum _ fun i _ => (hL j i).integrable one_le_two]
    simp only [integral_const_mul, hmean]
    change (A *ᵥ (M *ᵥ θ)) j = θ j
    rw [mulVec_mulVec, hA, one_mulVec]
  · rw [covariance_fun_sum_fun_sum (hL j) (hL k), ← hC]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov, Matrix.mul_apply,
      transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring

/-- **`θ̂` is the maximum likelihood estimator** (Section 5.2): the log-likelihood of `N(Mβ, Σ)` at
`x` is a constant minus half of `(x − Mβ)ᵀ Σ⁻¹ (x − Mβ)`, and `θ̂` is the unique minimizer of that
quadratic form over `β`. -/
theorem gls_unique_minimizer {S : Matrix n n ℝ} {M : Matrix n p ℝ} (hS : S.PosDef)
    (hM : Function.Injective M.mulVec) (x : n → ℝ) (β : p → ℝ)
    (hβ : β ≠ ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ x) :
    let θhat := ((Mᵀ * S⁻¹ * M)⁻¹ * Mᵀ * S⁻¹) *ᵥ x
    (x - M *ᵥ θhat) ⬝ᵥ (S⁻¹ *ᵥ (x - M *ᵥ θhat)) < (x - M *ᵥ β) ⬝ᵥ (S⁻¹ *ᵥ (x - M *ᵥ β)) := by
  intro θhat
  have hθ : θhat = glsEstimator S M x := (glsEstimator_eq S M x).symm
  rw [← glsResidualSq_def, ← glsResidualSq_def, hθ]
  refine lt_of_le_of_ne (glsResidualSq_glsEstimator_le hS hM x β) fun h => hβ ?_
  rw [(glsResidualSq_eq_glsEstimator_iff hS hM x β).mp h.symm, glsEstimator_eq]

end General

section Crossover

/-- The design matrix of eq. (8): `μ(θ) = M (θ₁, θ₂, Δ)`. -/
def crossoverM : Matrix (Fin 4) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 0; 0, 1, 1]

/-- `Σ_X = diag(Σ, Σ)` with `Σ = [[a, c], [c, b]]`. -/
def crossoverS (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, c, 0, 0; c, b, 0, 0; 0, 0, a, c; 0, 0, c, b]

lemma crossoverM_mulVec (θ₁ θ₂ Δ : ℝ) :
    crossoverM *ᵥ ![θ₁, θ₂, Δ] = crossoverMean θ₁ θ₂ Δ := by
  funext i
  fin_cases i <;> simp [crossoverM, crossoverMean, mulVec, dotProduct, Fin.sum_univ_three]

lemma crossoverM_injective : Function.Injective crossoverM.mulVec := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [crossoverM, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i
  · exact h2
  · exact h1
  · simp only [Fin.reduceFinMk]; linarith

lemma crossoverS_posDef {a b c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * b) :
    (crossoverS a b c).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [crossoverS]
  have key : ∀ u v : ℝ, a * (a * u ^ 2 + 2 * c * u * v + b * v ^ 2) =
      (a * u + c * v) ^ 2 + (a * b - c ^ 2) * v ^ 2 := fun u v => by ring
  have hnn : ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * c * u * v + b * v ^ 2 := fun u v => by
    refine nonneg_of_mul_nonneg_right (a := a) ?_ ha
    rw [key]
    have := mul_nonneg (sub_nonneg.mpr hdet.le) (sq_nonneg v)
    positivity
  have hz : ∀ u v : ℝ, a * u ^ 2 + 2 * c * u * v + b * v ^ 2 = 0 → u = 0 ∧ v = 0 := by
    intro u v h
    have h' := key u v
    rw [h, mul_zero] at h'
    have h1 := mul_nonneg (sub_nonneg.mpr hdet.le) (sq_nonneg v)
    have hv : v = 0 := by
      by_contra hv
      have := mul_pos (sub_pos.mpr hdet) (by positivity : 0 < v ^ 2)
      nlinarith [sq_nonneg (a * u + c * v)]
    subst hv
    have : (a * u) ^ 2 = 0 := by nlinarith
    exact ⟨by simpa [ha.ne'] using this, rfl⟩
  have hq : star x ⬝ᵥ (crossoverS a b c *ᵥ x) =
      (a * x 0 ^ 2 + 2 * c * x 0 * x 1 + b * x 1 ^ 2) +
        (a * x 2 ^ 2 + 2 * c * x 2 * x 3 + b * x 3 ^ 2) := by
    simp [crossoverS, mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hq]
  refine lt_of_le_of_ne (add_nonneg (hnn _ _) (hnn _ _)) fun h => hx ?_
  have h1 := hnn (x 0) (x 1)
  have h2 := hnn (x 2) (x 3)
  obtain ⟨e0, e1⟩ := hz (x 0) (x 1) (by linarith)
  obtain ⟨e2, e3⟩ := hz (x 2) (x 3) (by linarith)
  funext i
  fin_cases i <;> assumption

lemma crossover_denom_pos {a b c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * b) :
    0 < a + b + 2 * c := by
  have hb : 0 < b := by
    by_contra hb
    nlinarith [sq_nonneg c, mul_nonneg ha.le (not_lt.mp hb |> neg_nonneg.mpr)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b + 2 * c)]

/-- **`crossoverW` is the GLS row for `Δ`** in the cross-over model with `Σ_X = diag(Σ, Σ)`. -/
theorem crossoverW_eq_gls {a b c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * b) (x : Fin 4 → ℝ) :
    (((crossoverMᵀ * (crossoverS a b c)⁻¹ * crossoverM)⁻¹ * crossoverMᵀ *
      (crossoverS a b c)⁻¹) *ᵥ x) 2 = ∑ i, crossoverW a b c i * x i := by
  have hS := crossoverS_posDef ha hdet
  have hD := (crossover_denom_pos ha hdet).ne'
  set S := crossoverS a b c with hSdef
  set F := crossoverMᵀ * S⁻¹ * crossoverM with hF
  have hFu : F * F⁻¹ = 1 := by
    have := glsGramMatrix_mul_glsDispersionMatrix hS crossoverM_injective
    rwa [glsDispersionMatrix_def, glsGramMatrix_def] at this
  have hSu : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit
  set w := crossoverW a b c with hw
  set e : ℝ := (a * b - c ^ 2) / (a + b + 2 * c) with he
  set l : Fin 3 → ℝ := ![-e, -e, 2 * e] with hl
  -- `w S = l Mᵀ` and `w M = e_Δ`
  have h1 : w ᵥ* S = l ᵥ* crossoverMᵀ := by
    funext i
    fin_cases i <;>
      simp [hw, hSdef, hl, he, crossoverW, crossoverS, crossoverM, vecMul, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_three] <;> field_simp <;> ring
  have h2 : w ᵥ* crossoverM = Pi.single 2 1 := by
    have h1' : (b + c) / (a + b + 2 * c) + (a + c) / (a + b + 2 * c) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hD]
      ring
    funext i
    fin_cases i
    · simp [hw, crossoverW, crossoverM, vecMul, dotProduct, Fin.sum_univ_four]
      ring
    · simp [hw, crossoverW, crossoverM, vecMul, dotProduct, Fin.sum_univ_four]
      ring
    · simpa [hw, crossoverW, crossoverM, vecMul, dotProduct, Fin.sum_univ_four] using h1'
  have h3 : w = l ᵥ* (crossoverMᵀ * S⁻¹) := by
    rw [← vecMul_vecMul, ← h1, vecMul_vecMul, hSu, vecMul_one]
  have h4 : l = Pi.single 2 1 ᵥ* F⁻¹ := by
    rw [← h2, h3, vecMul_vecMul l, ← hF, vecMul_vecMul, hFu, vecMul_one]
  have h5 : w = Pi.single 2 1 ᵥ* (F⁻¹ * crossoverMᵀ * S⁻¹) := by
    rw [Matrix.mul_assoc, ← vecMul_vecMul, ← h4, ← h3]
  change _ = w ⬝ᵥ x
  rw [h5, ← dotProduct_mulVec, single_one_dotProduct]

/-- **The cross-over estimate of `Δ`** (eq. (8)): if the four metrics have means
`(θ₁ + Δ, θ₂, θ₁, θ₂ + Δ)` and covariance `diag(Σ, Σ)`, `Σ = [[a, c], [c, b]]` positive definite,
then the GLS estimate `∑ wᵢ X̄ᵢ` has mean `Δ` and variance `2(ab − c²)/(a + b + 2c)`. -/
theorem crossover_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b c : ℝ} (ha : 0 < a) (hdet : c ^ 2 < a * b) (θ₁ θ₂ Δ : ℝ)
    (X : Ω → Fin 4 → ℝ) (hX : ∀ i, MemLp (fun ω => X ω i) 2 P)
    (hmean : ∀ i, ∫ ω, X ω i ∂P = crossoverMean θ₁ θ₂ Δ i)
    (hcov : ∀ i i', cov[fun ω => X ω i, fun ω => X ω i'; P] = crossoverS a b c i i') :
    ∫ ω, ∑ i, crossoverW a b c i * X ω i ∂P = Δ ∧
      Var[fun ω => ∑ i, crossoverW a b c i * X ω i; P] =
        2 * (a * b - c ^ 2) / (a + b + 2 * c) := by
  have hD := (crossover_denom_pos ha hdet).ne'
  have hint : ∀ i, Integrable (fun ω => crossoverW a b c i * X ω i) P := fun i =>
    ((hX i).integrable one_le_two).const_mul _
  constructor
  · rw [integral_finsetSum _ fun i _ => hint i]
    simp only [integral_const_mul, hmean]
    exact crossover_unbiased a b c θ₁ θ₂ Δ hD
  · have hL : ∀ i, MemLp (fun ω => crossoverW a b c i * X ω i) 2 P := fun i =>
      (hX i).const_mul _
    have hs : MemLp (fun ω => ∑ i, crossoverW a b c i * X ω i) 2 P :=
      memLp_finsetSum _ fun i _ => hL i
    rw [← covariance_self hs.aemeasurable, covariance_fun_sum_fun_sum hL hL]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
    rw [← crossover_var a b c hD]
    simp [Fin.sum_univ_four, crossoverS]
    ring

/-- **A common `Σ` is an assumption, not a consequence of random assignment.** Let the treated
period of each group have variance `2` and the untreated period variance `1`, with no covariance:
`Σ_I = diag(2, 1)` and `Σ_II = diag(1, 2)`. The weights computed from `Σ_I` for both groups claim
the variance `4/3`; their actual variance is `5/3`. -/
theorem crossover_common_cov_fails :
    let w := crossoverW 2 1 0
    2 * (2 * 1 - 0 ^ 2) / (2 + 1 + 2 * 0) = (4 / 3 : ℝ) ∧
      (2 * w 0 ^ 2 + 1 * w 1 ^ 2) + (1 * w 2 ^ 2 + 2 * w 3 ^ 2) = 5 / 3 := by
  simp [crossoverW]
  norm_num

end Crossover

end DengKnoblichLu
end ExperimentLib
