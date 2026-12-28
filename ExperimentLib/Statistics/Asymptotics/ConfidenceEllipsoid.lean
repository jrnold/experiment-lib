module

public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.ProjectedInverse
public import ExperimentLib.Statistics.Asymptotics.Coverage
public import ExperimentLib.Statistics.Asymptotics.AsymptoticallyLinear
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Support
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Confidence ellipsoids

For an estimator `A` of `a` with `√t (A - a) ⇒ N(0, S)` and a consistent estimator `Ŝ`, the region
`A + (ρ / √t) Ŝ^{1/2} B`, with `B` the unit ball, covers `a` with limiting probability
`P(χ²_k ≤ ρ²)`, where `k` is the rank of `S`. The radius that gives coverage `1 - α` is therefore
the square root of the `1 - α` quantile of `χ²_k`, not the quantile. The covariance may be singular,
as long as the estimation error and `Ŝ` are supported on known coordinates where `S` is
nonsingular.

The limit law of the quadratic form comes from TauCeti
(`TauCeti.Probability.map_quadForm_pseudoInverse_multivariateGaussian`).

## Main definitions

* `confidenceEllipsoid A S r`: the region `A + r S^{1/2} B`.

## Main results

* `mem_sqrt_ball_iff`: `h ∈ ρ S^{1/2} B` iff `h' (S + 1 - P)⁻¹ h ≤ ρ²`.
* `tendsto_coverage_confidenceEllipsoid`: the limiting coverage.
* `chiSquared_Iic_strictMono`: larger radii cover strictly more.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Equation (26).
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix TauCeti.Probability
open scoped MatrixOrder

@[expose] public section

namespace ExperimentLib.Statistics.Asymptotics

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- The [region `A + r S^{1/2} B`](goal), where `B` is the Euclidean unit ball. -/
noncomputable def confidenceEllipsoid (A : ι → ℝ) (S : Matrix ι ι ℝ) (r : ℝ) : Set (ι → ℝ) :=
  {y | ∃ u : ι → ℝ, u ⬝ᵥ u ≤ 1 ∧ y = A + r • (CFC.sqrt S *ᵥ u)}

/-- For [a positive semidefinite `S`](hyp:hS) [supported on `J`](hyp:hJ), with [`S + 1 - P`
invertible](hyp:hU), and [`h` supported on `J`](hyp:hh): [`h = ρ S^{1/2} u` for some `u` in the unit
ball iff `h' (S + 1 - P)⁻¹ h ≤ ρ²`](goal). -/
theorem mem_sqrt_ball_iff {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {J : Set ι}
    (hJ : coordProj J * S * coordProj J = S) (hU : IsUnit (S + (1 - coordProj J))) {h : ι → ℝ}
    (hh : ∀ i ∉ J, h i = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ u : ι → ℝ, u ⬝ᵥ u ≤ 1 ∧ h = ρ • (CFC.sqrt S *ᵥ u)) ↔
      h ⬝ᵥ (S + (1 - coordProj J))⁻¹ *ᵥ h ≤ ρ ^ 2 := by
  set Q := coordProj J with hQ
  have hQQ : Q * Q = Q := coordProj_mul_self J
  have hQt : Qᵀ = Q := coordProj_transpose J
  set R := CFC.sqrt S with hR
  have hRt : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hSQ : S * (1 - Q) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    nth_rw 2 [← hJ]
    rw [mul_assoc (Q * S), hQQ, hJ]
  have hR1 : R * (1 - Q) = 0 := by
    refine conjTranspose_mul_self_eq_zero.mp ?_
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hRt, mul_assoc, ← mul_assoc R, hRR,
      hSQ, mul_zero]
  have hR2 : (1 - Q) * R = 0 := by
    have := congrArg transpose hR1
    rwa [transpose_mul, hRt, transpose_sub, transpose_one, hQt, transpose_zero] at this
  have hQ1 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hQQ, sub_self, sub_zero]
  set T := R + (1 - Q) with hT
  have hTT : T * T = S + (1 - Q) := by
    rw [hT, add_mul, mul_add, mul_add, hRR, hR1, hR2, hQ1, add_zero, zero_add]
  have hTt : Tᵀ = T := by rw [hT, transpose_add, hRt, transpose_sub, transpose_one, hQt]
  have hdet : IsUnit T.det := by
    rw [isUnit_iff_isUnit_det, ← hTT, det_mul] at hU
    exact isUnit_of_mul_isUnit_left hU
  have hTi : T⁻¹ * T = 1 := nonsing_inv_mul _ hdet
  have hTi' : T * T⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hTit : T⁻¹ᵀ = T⁻¹ := by rw [transpose_nonsing_inv, hTt]
  have hquad : h ⬝ᵥ (S + (1 - Q))⁻¹ *ᵥ h = (T⁻¹ *ᵥ h) ⬝ᵥ (T⁻¹ *ᵥ h) := by
    rw [← hTT, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hTit]
  have hRQ : R * Q = R := by
    have := hR1
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have h1Q : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQQ, sub_self]
  have hQh : Q *ᵥ h = h := coordProj_mulVec_of_support hh
  rw [hquad]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have e : T⁻¹ *ᵥ (ρ • (R *ᵥ u)) = ρ • (Q *ᵥ u) := by
      have : R *ᵥ u = T *ᵥ (Q *ᵥ u) := by
        rw [mulVec_mulVec, hT, add_mul, hRQ, h1Q, add_zero]
      rw [mulVec_smul, this, mulVec_mulVec, hTi, one_mulVec]
    have hle : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) ≤ u ⬝ᵥ u := by
      classical
      simp only [dotProduct]
      refine sum_le_sum fun i _ => ?_
      rw [hQ, coordProj_mulVec]
      split_ifs
      · exact le_rfl
      · simpa using mul_self_nonneg (u i)
    rw [e, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_le_of_le_one_right (sq_nonneg ρ) (hle.trans hu)
  · intro hle
    set w := T⁻¹ *ᵥ h with hw
    have hTw : T *ᵥ w = h := by rw [hw, mulVec_mulVec, hTi', one_mulVec]
    have hw0 : (1 - Q) *ᵥ w = 0 := by
      have k1 : (1 - Q) * T = 1 - Q := by rw [hT, mul_add, hR2, hQ1, zero_add]
      rw [← k1, ← mulVec_mulVec, hTw, sub_mulVec, one_mulVec, hQh, sub_self]
    have hRw : R *ᵥ w = h := by
      rw [← hTw, hT, add_mulVec, hw0, add_zero]
    refine ⟨ρ⁻¹ • w, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact hle
    · rw [mulVec_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, hRw]

/-- For [a positive semidefinite `S`](hyp:hS) [supported on `J`](hyp:hJ) with [`S + 1 - P`
invertible](hyp:hU), [the quadratic form of `(S + 1 - P)⁻¹` has the law `χ²` with `rank S` degrees
of freedom under `N(0, S)`](goal). -/
theorem map_quadForm_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {J : Set ι}
    (hJ : coordProj J * S * coordProj J = S) (hU : IsUnit (S + (1 - coordProj J))) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι =>
      WithLp.ofLp x ⬝ᵥ (S + (1 - coordProj J))⁻¹ *ᵥ WithLp.ofLp x) = chiSquaredMeasure S.rank := by
  rw [← map_quadForm_pseudoInverse_multivariateGaussian S hS]
  have hU' : IsUnit (coordProj J * S * coordProj J + (1 - coordProj J)) := by rwa [hJ]
  have h1 : S.covariancePseudoInverse = projInv J S := by
    rw [← moorePenrose_coordProj hU', hJ]
    exact (IsMoorePenrose.moorePenrose_eq ⟨mul_covariancePseudoInverse_mul hS,
      covariancePseudoInverse_mul_self_mul S,
      (conjTranspose_eq_transpose_of_trivial _).symm.trans
        (isHermitian_mul_covariancePseudoInverse S).eq,
      (conjTranspose_eq_transpose_of_trivial _).symm.trans
        (isHermitian_covariancePseudoInverse_mul S).eq⟩).symm
  have h2 : (S + (1 - coordProj J))⁻¹ = projInv J S + (1 - coordProj J) := by
    rw [projInv, hJ, sub_add_cancel]
  rw [h1, h2]
  -- the two forms agree on the range of the square root
  have hz : ∀ z : EuclideanSpace ℝ ι, (1 - coordProj J) *ᵥ
      WithLp.ofLp (0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) = 0 := fun z => by
    have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
    have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
    have hSQ : S * (1 - coordProj J) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      nth_rw 2 [← hJ]
      rw [mul_assoc (coordProj J * S), coordProj_mul_self, hJ]
    have hR1 : CFC.sqrt S * (1 - coordProj J) = 0 := by
      refine conjTranspose_mul_self_eq_zero.mp ?_
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hRt, mul_assoc,
        ← mul_assoc (CFC.sqrt S), hRR, hSQ, mul_zero]
    have hR2 : (1 - coordProj J) * CFC.sqrt S = 0 := by
      have := congrArg transpose hR1
      rwa [transpose_mul, hRt, transpose_sub, transpose_one, coordProj_transpose,
        transpose_zero] at this
    rw [zero_add, ofLp_toEuclideanCLM, mulVec_mulVec, hR2, zero_mulVec]
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change _ ⬝ᵥ (projInv J S + (1 - coordProj J)) *ᵥ
    WithLp.ofLp (0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) = _
  rw [add_mulVec, hz, add_zero]
  rfl

/-- [The `χ²` distribution function is strictly increasing on `[0, ∞)`](goal). -/
theorem chiSquared_Iic_strictMono {k : ℝ} (hk : 0 < k) {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) :
    (chiSquaredMeasure k).real (Set.Iic c) < (chiSquaredMeasure k).real (Set.Iic d) := by
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  have h1 : 0 < (chiSquaredMeasure k) (Set.Ioo c d) := by
    have h2 : (c + d) / 2 ∈ (chiSquaredMeasure k).support := by
      rw [support_chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]
      exact Set.mem_Ici.mpr (by linarith)
    exact (Measure.mem_support_iff_forall _).mp h2 _ (Ioo_mem_nhds (by linarith) (by linarith))
  have h3 : Set.Iic c ∪ Set.Ioo c d ⊆ Set.Iic d := by
    rintro y (hy | hy)
    · exact le_trans hy hcd.le
    · exact hy.2.le
  have h4 := measureReal_mono (μ := chiSquaredMeasure k) h3 (measure_ne_top _ _)
  rw [measureReal_union (Set.disjoint_left.mpr fun y h5 h6 =>
    not_lt.mpr (Set.mem_Iic.mp h5) (Set.mem_Ioo.mp h6).1) measurableSet_Ioo] at h4
  have h5 : 0 < (chiSquaredMeasure k).real (Set.Ioo c d) :=
    ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)
  linarith

/-- [A point below which `χ²` puts positive mass](hyp:h) [is positive](goal). -/
theorem pos_of_chiSquared_Iic_pos {k q : ℝ} (hk : 0 < k)
    (h : 0 < (chiSquaredMeasure k).real (Set.Iic q)) : 0 < q := by
  have := nullSingletonClass_chiSquaredMeasure hk
  by_contra hq
  have h1 : (chiSquaredMeasure k) (Set.Iio 0) = 0 := by
    refine measure_mono_null (fun y hy => ?_) (Measure.measure_compl_support (μ := _))
    rw [support_chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]
    exact fun hy' => not_lt.mpr (Set.mem_Ici.mp hy') hy
  have h2 : (chiSquaredMeasure k) (Set.Iic q) = 0 := by
    refine measure_mono_null (Set.Iic_subset_Iic.mpr (not_lt.mp hq)) ?_
    rw [← Set.Iio_union_right]
    exact measure_union_null h1 (measure_singleton 0)
  rw [measureReal_def, h2, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

/-- **Coverage of a confidence ellipsoid.** Let [`√t (A t - a) ⇒ N(0, S)`](hyp:hA) and [`Ŝ t → S`
entry by entry in probability](hyp:hSh). Let [`S` be positive semidefinite](hyp:hS), [supported on
the coordinates in `J`](hyp:hJ), and [nonsingular there](hyp:hU), with [positive rank](hyp:hk). With
probability tending to one, let [`Ŝ t` be positive semidefinite and supported on `J`, and `A t = a`
off `J`](hyp:hgood). Then, for [`ρ > 0`](hyp:hρ), [the region `A t + (ρ / √t) Ŝ^{1/2} B` covers `a`
with probability tending to `P(χ²_k ≤ ρ²)`, for `k = rank S`](goal). -/
theorem tendsto_coverage_confidenceEllipsoid [IsProbabilityMeasure P] {A : ℕ → Ω → ι → ℝ}
    {a : ι → ℝ} {S : Matrix ι ι ℝ} {Sh : ℕ → Ω → Matrix ι ι ℝ}
    (hA : TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (A t ω - a))) atTop id
      (fun _ => P) (multivariateGaussian 0 S))
    (hSh : ∀ i k, TendstoInMeasure P (fun t ω => Sh t ω i k) atTop fun _ => S i k)
    (hS : S.PosSemidef) {J : Set ι} (hJ : coordProj J * S * coordProj J = S)
    (hU : IsUnit (S + (1 - coordProj J))) (hk : 0 < S.rank)
    (hgood : Tendsto (fun t => P {ω | ¬ ((Sh t ω).PosSemidef ∧
      coordProj J * Sh t ω * coordProj J = Sh t ω ∧ ∀ i ∉ J, A t ω i = a i)}) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℕ => P.real {ω | a ∈ confidenceEllipsoid (A t ω) (Sh t ω) (ρ / √t)}) atTop
      (𝓝 ((chiSquaredMeasure S.rank).real (Set.Iic (ρ ^ 2)))) := by
  have hk' : (0 : ℝ) < S.rank := Nat.cast_pos.mpr hk
  have := isProbabilityMeasure_chiSquaredMeasure hk'.le
  have := nullSingletonClass_chiSquaredMeasure hk'
  set Q := coordProj J with hQ
  set z : ℕ → Ω → ι → ℝ := fun t ω => √(t : ℝ) • (A t ω - a) with hz
  set M := (S + (1 - Q))⁻¹ with hM
  -- the quadratic form with the true covariance
  have h1 : ∀ r, Tendsto (fun t => P {ω | z t ω ⬝ᵥ M *ᵥ z t ω ≤ r}) atTop
      (𝓝 (chiSquaredMeasure S.rank (Set.Iic r))) := fun r => by
    have k1 := hA.continuous_comp (g := fun x : EuclideanSpace ℝ ι =>
      WithLp.ofLp x ⬝ᵥ M *ᵥ WithLp.ofLp x) (by fun_prop)
    have k2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' k1.tendsto
      (E := Set.Iic r) (by
        change (Measure.map _ (multivariateGaussian 0 S)) (frontier (Set.Iic r)) = 0
        rw [frontier_Iic]
        change (Measure.map (fun x : EuclideanSpace ℝ ι =>
          WithLp.ofLp x ⬝ᵥ M *ᵥ WithLp.ofLp x) (multivariateGaussian 0 S)) {r} = 0
        rw [map_quadForm_multivariateGaussian hS hJ hU]
        exact measure_singleton r)
    have e1 : Measure.map (fun x : EuclideanSpace ℝ ι => WithLp.ofLp x ⬝ᵥ M *ᵥ WithLp.ofLp x)
        (multivariateGaussian 0 S) = chiSquaredMeasure S.rank :=
      map_quadForm_multivariateGaussian hS hJ hU
    rw [← e1]
    refine k2.congr fun t => ?_
    exact Measure.map_apply_of_aemeasurable (k1.forall_aemeasurable t) measurableSet_Iic
  -- the estimated inverse
  have hentry : TendstoInMeasure P (fun t ω => fun i k => Sh t ω i k) atTop fun _ => fun i k =>
      S i k := tendstoInMeasure_pi_iff.mpr fun i => tendstoInMeasure_pi_iff.mpr fun k => hSh i k
  have hdet : (S + (1 - Q)).det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hU)
  have hcont : Continuous fun y : ι → ι → ℝ => (Matrix.of y : Matrix ι ι ℝ) + (1 - Q) := by
    fun_prop
  have hdetP : Tendsto (fun t => P {ω | ¬ (Sh t ω + (1 - Q)).det ≠ 0}) atTop (𝓝 0) :=
    tendsto_prob_notMem hentry (U := {y | ((Matrix.of y : Matrix ι ι ℝ) + (1 - Q)).det ≠ 0})
      ((hcont.matrix_det.continuousAt (x := fun i k => S i k)).eventually_ne hdet)
  have hMh : ∀ i k, TendstoInMeasure P (fun t ω => (Sh t ω + (1 - Q))⁻¹ i k - M i k) atTop
      fun _ => 0 := fun i k => by
    have k1 : ContinuousAt (fun y : ι → ι → ℝ =>
        ((Matrix.of y : Matrix ι ι ℝ) + (1 - Q))⁻¹ i k) fun i k => S i k := by
      have k2 : ContinuousAt (fun y : ι → ι → ℝ => ((Matrix.of y : Matrix ι ι ℝ) + (1 - Q))⁻¹)
          fun i k => S i k := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact (hcont.matrix_det.continuousAt.inv₀ hdet).smul hcont.matrix_adjugate.continuousAt
      exact (continuous_apply_apply i k).continuousAt.comp k2
    have k3 := tendstoInMeasure_sub (tendstoInMeasure_comp hentry k1)
      (tendstoInMeasure_const (P := P) (tendsto_const_nhds (x := M i k)))
    have e : (Matrix.of fun i k => S i k) = S := rfl
    rw [e, sub_self] at k3
    exact k3
  have hb : ∀ i, BoundedInProbability P fun t ω => z t ω i := fun i =>
    (BoundedInProbability.of_tendstoInDistribution hA).clm
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)
  have h2 : TendstoInMeasure P (fun t ω => ρ ^ 2 - ∑ i, ∑ k, z t ω i • (z t ω k •
      ((Sh t ω + (1 - Q))⁻¹ i k - M i k))) atTop fun _ => ρ ^ 2 := by
    have k1 := tendstoInMeasure_sum fun i => tendstoInMeasure_sum fun k =>
      (hb i).smul_tendstoInMeasure_zero ((hb k).smul_tendstoInMeasure_zero (hMh i k))
    have k2 := tendstoInMeasure_sub (tendstoInMeasure_const (P := P)
      (tendsto_const_nhds (x := ρ ^ 2))) k1
    simpa using k2
  have h3 := tendsto_measure_le_of_tendstoInMeasure h1
    (continuousAt_measure_Iic (measure_singleton (ρ ^ 2))) h2
  have hform : ∀ t ω, z t ω ⬝ᵥ (Sh t ω + (1 - Q))⁻¹ *ᵥ z t ω = z t ω ⬝ᵥ M *ᵥ z t ω +
      ∑ i, ∑ k, z t ω i • (z t ω k • ((Sh t ω + (1 - Q))⁻¹ i k - M i k)) := fun t ω => by
    simp only [dotProduct, mulVec, mul_sum, smul_eq_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have h4 : Tendsto (fun t => P {ω | z t ω ⬝ᵥ (Sh t ω + (1 - Q))⁻¹ *ᵥ z t ω ≤ ρ ^ 2}) atTop
      (𝓝 (chiSquaredMeasure S.rank (Set.Iic (ρ ^ 2)))) := by
    refine h3.congr fun t => ?_
    congr 1
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hform]
    exact le_sub_iff_add_le
  -- compare with the region
  have hbad : Tendsto (fun t => P ({ω | ¬ ((Sh t ω).PosSemidef ∧ Q * Sh t ω * Q = Sh t ω ∧
      ∀ i ∉ J, A t ω i = a i)} ∪ {ω | ¬ (Sh t ω + (1 - Q)).det ≠ 0})) atTop (𝓝 0) := by
    have h5 := hgood.add hdetP
    rw [add_zero] at h5
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => bot_le)
      fun _ => measure_union_le _ _
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_of_agree h4 hbad ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht ω hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hcon
  have hs : 0 < √(t : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)
  have hsupp : ∀ i ∉ J, z t ω i = 0 := fun i hi => by simp [hz, k3 i hi]
  have key := mem_sqrt_ball_iff k1 k2
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr k4)) hsupp hρ
  refine Iff.trans ?_ key
  constructor
  · rintro ⟨u, hu, hau⟩
    refine ⟨-u, by simpa using hu, ?_⟩
    have k5 : A t ω - a = -((ρ / √(t : ℝ)) • (CFC.sqrt (Sh t ω) *ᵥ u)) :=
      (congrArg (A t ω - ·) hau).trans (sub_add_cancel_left _ _)
    change √(t : ℝ) • (A t ω - a) = _
    rw [mulVec_neg, smul_neg, k5, smul_neg, smul_smul, mul_div_cancel₀ _ hs.ne']
  · rintro ⟨u, hu, hau⟩
    refine ⟨-u, by simpa using hu, ?_⟩
    have k5 : A t ω - a = (ρ / √(t : ℝ)) • (CFC.sqrt (Sh t ω) *ᵥ u) := by
      rw [div_eq_inv_mul, ← smul_smul, ← hau, hz, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [mulVec_neg, smul_neg, ← k5]
    abel

end ExperimentLib.Statistics.Asymptotics
