module

public import ExperimentLib.Economics.Market.FisherExpansion
public import ExperimentLib.Statistics.Asymptotics.NumericalHessian

/-!
# Variance estimation in sampled markets

Plug-in estimators of the asymptotic variances of the multipliers and of revenue in a first-price
pacing equilibrium, and their consistency. The Hessian is estimated by numerical differences, the
set of paced buyers by thresholding the multipliers, and the second moments by those of the values
that the buyers win.

Both influence functions are linear in the vector `μ` of values won: `D_β = -K (μ - E μ)`, and
`D_REV = c · (μ - E μ)` with `c = β - Kᵀ E μ`, because the price is `β · μ`. So both variances are
quadratic forms in the covariance matrix of `μ`, for the population and for the sample.

## Main definitions

* `winValue`, `avgWin`, `winCov`: the values won `μ^τ`, their mean, and their covariance matrix.
* `influenceHat`, `revenueInfluenceHat`: the estimated influence functions.
* `multiplierVarHat`, `revenueVarHat`: the variance estimators `Σ̂_β` and `σ̂²_REV`.
* `hessianHat`, `pacedHat`, `pinvHat`: `𝓗̂`, the estimated set of paced buyers, and `(𝓗̂_B)⁺`.

## Main results

* `IsLimitFPPE.tendsto_prob_pacedHat`: the paced buyers are identified (Corollary 3).
* `tendstoInMeasure_hessianHat`: the numerical Hessian is consistent.
* `IsLimitFPPE.tendstoInMeasure_pinvHat`: so is the inverse of the projected Hessian.
* `IsLimitFPPE.tendstoInMeasure_multiplierVarHat`, `IsLimitFPPE.tendstoInMeasure_revenueVarHat`:
  Theorem 12.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 4.3.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

/-! ### Estimators -/

section Defs

variable {t : ℕ}

omit [MeasurableSpace Θ] in
/-- The [values that the buyers win on item `τ`](goal), `μ^τ_i = x_i^τ v_i^τ`. -/
def winValue (v : ι → Θ → ℝ) (s : Fin t → Θ) (y : ι → Fin t → ℝ) (τ : Fin t) (i : ι) : ℝ :=
  y i τ * v i (s τ)

/-- The [mean of the values won](goal), `μ̄`. -/
noncomputable def avgWin (v : ι → Θ → ℝ) (s : Fin t → Θ) (y : ι → Fin t → ℝ) (i : ι) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, winValue v s y τ i

/-- The [covariance matrix of the values won](goal), `Ω̂`. -/
noncomputable def winCov (v : ι → Θ → ℝ) (s : Fin t → Θ) (y : ι → Fin t → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k => (t : ℝ)⁻¹ * ∑ τ, (winValue v s y τ i - avgWin v s y i) *
    (winValue v s y τ k - avgWin v s y k)

/-- The [estimated influence function of the multipliers](goal), `D̂_β^τ = -K̂ (μ^τ - μ̄)`, for an
estimate `K̂` of `(𝓗_B)⁺`. -/
noncomputable def influenceHat (v : ι → Θ → ℝ) (s : Fin t → Θ) (y : ι → Fin t → ℝ)
    (K : Matrix ι ι ℝ) (τ : Fin t) : ι → ℝ :=
  -(K *ᵥ fun i => winValue v s y τ i - avgWin v s y i)

/-- The [estimated influence function of revenue](goal), `D̂_REV^τ = p^τ - REV^γ + μ̄' D̂_β^τ`. -/
noncomputable def revenueInfluenceHat [Nonempty ι] (v : ι → Θ → ℝ) (s : Fin t → Θ) (β : ι → ℝ)
    (y : ι → Fin t → ℝ) (K : Matrix ι ι ℝ) (τ : Fin t) : ℝ :=
  topBid β (v · (s τ)) - (t : ℝ)⁻¹ * ∑ τ', topBid β (v · (s τ')) +
    avgWin v s y ⬝ᵥ influenceHat v s y K τ

/-- The [variance estimator of the multipliers](goal), `Σ̂_β = (1/t) ∑ D̂_β^τ (D̂_β^τ)'`. -/
noncomputable def multiplierVarHat (v : ι → Θ → ℝ) (s : Fin t → Θ) (y : ι → Fin t → ℝ)
    (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k => (t : ℝ)⁻¹ * ∑ τ, influenceHat v s y K τ i * influenceHat v s y K τ k

/-- The [variance estimator of revenue](goal), `σ̂²_REV = (1/t) ∑ (D̂_REV^τ)²`. -/
noncomputable def revenueVarHat [Nonempty ι] (v : ι → Θ → ℝ) (s : Fin t → Θ) (β : ι → ℝ)
    (y : ι → Fin t → ℝ) (K : Matrix ι ι ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ τ, revenueInfluenceHat v s β y K τ ^ 2

/-- The [numerical Hessian](goal) of the sampled dual objective at the sampled multipliers. -/
noncomputable def hessianHat [Nonempty ι] [DecidableEq ι] (v : ι → Θ → ℝ) (b : ι → ℝ)
    (s : Fin t → Θ) (β : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.of (secondDifference (dualObjective (sampleSupply t) (sampleValue v s) b) β ε)

/-- The [buyers classified as paced](goal), `β_i < 1 - ε`. -/
def pacedHat (β : ι → ℝ) (ε : ℝ) : Set ι := {i | β i < 1 - ε}

/-- The [estimate `(P̂ 𝓗̂ P̂)⁺` of `(𝓗_B)⁺`](goal), with step `ε₁` for the Hessian and threshold
`ε₂` for the projection. -/
noncomputable def pinvHat [Nonempty ι] [DecidableEq ι] (v : ι → Θ → ℝ) (b : ι → ℝ)
    (s : Fin t → Θ) (β : ι → ℝ) (ε₁ ε₂ : ℝ) : Matrix ι ι ℝ :=
  moorePenrose (coordProj (pacedHat β ε₂) * hessianHat v b s β ε₁ * coordProj (pacedHat β ε₂))

end Defs

/-! ### Variances as quadratic forms -/

/-- The [covariance matrix `Ω` of the values won in the limit market](goal), as the gradient of the
highest bid. -/
noncomputable def limitWinCov (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i k => ∫ ξ, (topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ) *
    (topBidGrad β (v · ξ) k - ∫ ξ', topBidGrad β (v · ξ') k ∂μ) ∂μ

omit [MeasurableSpace Ω] in
/-- [The mean of a product of two linear functions of `z`](goal) in terms of the second moments of
`z`. -/
theorem integral_dotProduct_mul_dotProduct {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {z : T → ι → ℝ} (hz : ∀ i k, Integrable (fun ξ => z ξ i * z ξ k) ν) (a c : ι → ℝ) :
    ∫ ξ, (a ⬝ᵥ z ξ) * (c ⬝ᵥ z ξ) ∂ν = ∑ i, ∑ k, a i * c k * ∫ ξ, z ξ i * z ξ k ∂ν := by
  have h1 : ∀ ξ, (a ⬝ᵥ z ξ) * (c ⬝ᵥ z ξ) = ∑ i, ∑ k, a i * c k * (z ξ i * z ξ k) := fun ξ => by
    simp only [dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hz i k).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => (hz i k).const_mul _]
  exact sum_congr rfl fun k _ => integral_const_mul _ _

/-- The [quadratic form `∑ a_i c_k M_ik`](goal). -/
def bilin (M : Matrix ι ι ℝ) (a c : ι → ℝ) : ℝ := ∑ i, ∑ k, a i * c k * M i k

omit [Fintype ι] [MeasurableSpace Θ] in
/-- [The sample covariance as a second moment minus a product of means](goal). -/
theorem winCov_apply {t : ℕ} (ht : 0 < t) (s : Fin t → Θ) (y : ι → Fin t → ℝ) (i k : ι) :
    winCov v s y i k = (t : ℝ)⁻¹ * ∑ τ, y i τ * v i (s τ) * (y k τ * v k (s τ)) -
      avgWin v s y i * avgWin v s y k := by
  have ht' : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  have e1 : ∀ j, ∑ τ, y j τ * v j (s τ) = t * avgWin v s y j := fun j => by
    rw [avgWin, mul_inv_cancel_left₀ ht']; rfl
  simp only [winCov, Matrix.of_apply, winValue, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul,
    ← mul_sum, e1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit [MeasurableSpace Θ] in
theorem average_dotProduct_mul {t : ℕ} (s : Fin t → Θ) (y : ι → Fin t → ℝ) (a c : ι → ℝ) :
    (t : ℝ)⁻¹ * ∑ τ, (a ⬝ᵥ fun i => winValue v s y τ i - avgWin v s y i) *
      (c ⬝ᵥ fun i => winValue v s y τ i - avgWin v s y i) = bilin (winCov v s y) a c := by
  have h1 := integral_dotProduct_mul_dotProduct (ν := sampleSupply t)
    (z := fun τ i => winValue v s y τ i - avgWin v s y i) (fun i k => .of_finite) a c
  simp only [integral_sampleSupply] at h1
  exact h1

omit [MeasurableSpace Θ] in
theorem multiplierVarHat_apply {t : ℕ} (s : Fin t → Θ) (y : ι → Fin t → ℝ) (K : Matrix ι ι ℝ)
    (i k : ι) : multiplierVarHat v s y K i k = bilin (winCov v s y) (K i) (K k) := by
  rw [← average_dotProduct_mul]
  simp only [multiplierVarHat, Matrix.of_apply, influenceHat, Pi.neg_apply, neg_mul_neg, mulVec]

variable [Nonempty ι]

omit [Nonempty ι] in
/-- **Euler's identity for the highest bid.** [A subgradient at `β`](hyp:hg) [prices the item at
`∑ β_i g_i`](goal). -/
theorem IsTopBidSubgradient.dotProduct_eq [Nonempty ι] {β w g : ι → ℝ}
    (hg : IsTopBidSubgradient β w g) : β ⬝ᵥ g = topBid β w := by
  have h1 := hg 0
  have h2 := hg ((2 : ℝ) • β)
  rw [topBid_smul (by norm_num)] at h2
  have h3 : topBid (0 : ι → ℝ) w = 0 := by simp [topBid]
  have e1 : ∑ i, g i * ((0 : ι → ℝ) i - β i) = -(β ⬝ᵥ g) := by
    rw [dotProduct, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp [mul_comm]
  have e2 : ∑ i, g i * (((2 : ℝ) • β) i - β i) = β ⬝ᵥ g := by
    rw [dotProduct]
    exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h3, e1] at h1
  rw [e2] at h2
  linarith

omit [MeasurableSpace Θ] in
/-- [The variance estimator of revenue is a quadratic form in `Ω̂`](goal), when [prices are
`β · μ^τ`](hyp:hp). -/
theorem revenueVarHat_eq {t : ℕ} (s : Fin t → Θ) (β : ι → ℝ) (y : ι → Fin t → ℝ)
    (K : Matrix ι ι ℝ) (hp : ∀ τ, β ⬝ᵥ winValue v s y τ = topBid β (v · (s τ))) :
    revenueVarHat v s β y K =
      bilin (winCov v s y) (β - avgWin v s y ᵥ* K) (β - avgWin v s y ᵥ* K) := by
  have h1 : (t : ℝ)⁻¹ * ∑ τ, topBid β (v · (s τ)) = β ⬝ᵥ avgWin v s y := by
    simp only [← hp, dotProduct, avgWin, mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun τ _ => by ring
  rw [← average_dotProduct_mul, revenueVarHat]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [revenueInfluenceHat, h1, ← hp, influenceHat, pow_two, dotProduct_neg, dotProduct_mulVec,
    sub_dotProduct]
  have h2 : β ⬝ᵥ winValue v s y τ - β ⬝ᵥ avgWin v s y =
      β ⬝ᵥ fun i => winValue v s y τ i - avgWin v s y i := (dotProduct_sub _ _ _).symm
  rw [h2]
  ring

/-- `E μ*`, the [mean of the gradient of the highest bid](goal). -/
noncomputable def limitAvgWin (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) (i : ι) : ℝ :=
  ∫ ξ, topBidGrad β (v · ξ) i ∂μ

omit [Nonempty ι] in
theorem integrable_centered_mul [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (i k : ι) :
    Integrable (fun ξ => (topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ) *
      (topBidGrad β (v · ξ) k - ∫ ξ', topBidGrad β (v · ξ') k ∂μ)) μ :=
  MemLp.integrable_mul (p := 2) (q := 2) ((memLp_topBidGrad hv i).sub (memLp_const _))
    ((memLp_topBidGrad hv k).sub (memLp_const _))

omit [Nonempty ι] in
theorem limitWinCov_apply [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V) (i k : ι) :
    limitWinCov μ v β i k = (∫ ξ, topBidGrad β (v · ξ) i * topBidGrad β (v · ξ) k ∂μ) -
      limitAvgWin μ v β i * limitAvgWin μ v β k :=
  covariance_eq_sub (memLp_topBidGrad (β := β) (μ := μ) hv i) (memLp_topBidGrad (β := β) hv k)

/-- [The asymptotic covariance of the multipliers, `E[D_β D_β']`, is `K Ω K'`](goal). -/
theorem integral_influence_mul [DecidableEq ι] [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (J : Set ι) (i k : ι) :
    ∫ ξ, influence μ v b β J ξ i * influence μ v b β J ξ k ∂μ =
      bilin (limitWinCov μ v β) (projInv J (hessianMatrix μ v b β) i)
        (projInv J (hessianMatrix μ v b β) k) := by
  have h1 := integral_dotProduct_mul_dotProduct (ν := μ)
    (fun i k => integrable_centered_mul (β := β) hv i k) (projInv J (hessianMatrix μ v b β) i)
    (projInv J (hessianMatrix μ v b β) k)
  simp only [influence, Pi.neg_apply, neg_mul_neg]
  exact h1

omit [Nonempty ι] in
theorem dotProduct_topBidGrad [Nonempty ι] [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    ∀ᵐ ξ ∂μ, β ⬝ᵥ topBidGrad β (v · ξ) = topBid β (v · ξ) := by
  filter_upwards [ae_untied_of_contDiffAt hv hβ hc] with ξ hξ
  by_cases h0 : (v · ξ) = 0
  · rw [h0, topBid_zero_right]
    simp [topBidGrad, dotProduct]
  · exact (isTopBidSubgradient_topBidGrad hβ (hv.nonneg · ξ) (hξ h0)).dotProduct_eq

omit [Nonempty ι] in
theorem dotProduct_limitAvgWin [Nonempty ι] [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    β ⬝ᵥ limitAvgWin μ v β = meanTopBid μ v β := by
  rw [meanTopBid, ← integral_congr_ae (dotProduct_topBidGrad hv hβ hc)]
  simp only [dotProduct, limitAvgWin]
  rw [integral_finsetSum _ fun i _ => (integrable_topBidGrad hv β i).const_mul _]
  exact sum_congr rfl fun i _ => (integral_const_mul _ _).symm

/-- [`D_REV` is `c · (μ* - E μ*)` with `c = β - Kᵀ E μ*`](goal). -/
theorem revenueInfluence_ae_eq [DecidableEq ι] [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (J : Set ι) :
    ∀ᵐ ξ ∂μ, revenueInfluence μ v b β J ξ =
      (β - limitAvgWin μ v β ᵥ* projInv J (hessianMatrix μ v b β)) ⬝ᵥ
        fun i => topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ := by
  filter_upwards [dotProduct_topBidGrad hv hβ hc] with ξ hξ
  rw [revenueInfluence, ← dotProduct_limitAvgWin hv hβ hc, ← hξ, sub_dotProduct,
    ← dotProduct_mulVec]
  have h2 : β ⬝ᵥ topBidGrad β (v · ξ) - β ⬝ᵥ limitAvgWin μ v β =
      β ⬝ᵥ fun i => topBidGrad β (v · ξ) i - ∫ ξ', topBidGrad β (v · ξ') i ∂μ :=
    (dotProduct_sub _ _ _).symm
  rw [h2, sub_eq_add_neg, ← dotProduct_neg]
  rfl

/-- [The asymptotic variance of revenue, `E[D_REV²]`, is `c' Ω c`](goal). -/
theorem integral_revenueInfluence_sq [DecidableEq ι] [IsFiniteMeasure μ]
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (J : Set ι) : ∫ ξ, revenueInfluence μ v b β J ξ ^ 2 ∂μ = bilin (limitWinCov μ v β)
      (β - limitAvgWin μ v β ᵥ* projInv J (hessianMatrix μ v b β))
      (β - limitAvgWin μ v β ᵥ* projInv J (hessianMatrix μ v b β)) := by
  have h1 := integral_dotProduct_mul_dotProduct (ν := μ)
    (fun i k => integrable_centered_mul (β := β) hv i k)
    (β - limitAvgWin μ v β ᵥ* projInv J (hessianMatrix μ v b β))
    (β - limitAvgWin μ v β ᵥ* projInv J (hessianMatrix μ v b β))
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [revenueInfluence_ae_eq (b := b) hv hβ hc J] with ξ hξ
  rw [hξ, pow_two]

/-! ### Consistency -/

omit [Nonempty ι] [MeasurableSpace Θ] in
/-- [Quadratic forms converge when the matrix and the vectors do](goal). -/
theorem tendstoInMeasure_bilin {M : ℕ → Ω → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    {a c : ℕ → Ω → ι → ℝ} {a₀ c₀ : ι → ℝ}
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => M₀ i k)
    (ha : ∀ i, TendstoInMeasure P (fun t ω => a t ω i) atTop fun _ => a₀ i)
    (hc : ∀ i, TendstoInMeasure P (fun t ω => c t ω i) atTop fun _ => c₀ i) :
    TendstoInMeasure P (fun t ω => bilin (M t ω) (a t ω) (c t ω)) atTop
      fun _ => bilin M₀ a₀ c₀ := by
  refine tendstoInMeasure_sum fun i => tendstoInMeasure_sum fun k => ?_
  have h1 := tendstoInMeasure_prodMk (tendstoInMeasure_prodMk (ha i) (hc k)) (hM i k)
  exact tendstoInMeasure_comp h1 (g := fun p : (ℝ × ℝ) × ℝ => p.1.1 * p.1.2 * p.2)
    (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 * p.1.2 * p.2).continuousAt

/-- **Numerical Hessians are consistent.** Let [items be independent draws](hyp:hθ), [the mean
highest bid be `C²` at `β > 0`](hyp:hβ,hc), and [`√t (β^γ - β)` be bounded in probability](hyp:hbd).
If [the step satisfies `ε t → 0`, `ε t > 0`, and `√t ε t → ∞`](hyp:hε,hε0,hεt), then [the numerical
Hessian of the sampled dual objective at `β^γ` converges to `𝓗`](goal). -/
theorem tendstoInMeasure_hessianHat [DecidableEq ι] (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ᶠ t in atTop, 0 < ε t)
    (hεt : Tendsto (fun t : ℕ => √(t : ℝ) * ε t) atTop atTop) (i k : ι) :
    TendstoInMeasure P (fun t ω => hessianHat v b (firstItems (θ · ω) t) (β' t ω) (ε t) i k) atTop
      fun _ => hessianMatrix μ v b β i k := by
  have := hθ.isProbabilityMeasure
  have hce : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * ε t ^ 2 := by
    filter_upwards [hεt.eventually_ge_atTop 1] with t ht
    have h1 := pow_le_pow_left₀ zero_le_one ht 2
    rwa [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)] at h1
  let l : (t : ℕ) → Ω → (ι → ℝ) →ₗ[ℝ] ℝ := fun t ω => (dotCLM fun j =>
    (∫ ξ, topBidGrad β (sampleValue v (firstItems (θ · ω) t) · ξ) j ∂(sampleSupply t)) -
      b j / β j).toLinearMap
  have hψ : ∀ y : ℕ → Ω → ι → ℝ, BoundedInProbability P y → TendstoInMeasure P (fun t ω =>
      (ε t ^ 2)⁻¹ * (dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
        (β + ε t • y t ω) - dualObjective (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) b
          β - l t ω (ε t • y t ω)) - 2⁻¹ * dualHessian μ v b β (y t ω) (y t ω)) atTop
      fun _ => 0 := fun y hy => by
    refine (tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc hε hε0 one_pos hce
      hy).congr_left fun t => .of_forall fun ω => ?_
    have e : l t ω (ε t • y t ω) = ∑ i, ((∫ ξ, topBidGrad β
        (sampleValue v (firstItems (θ · ω) t) · ξ) i ∂(sampleSupply t)) - b i / β i) *
          (ε t * y t ω i) := dotCLM_apply _ _
    simp only [localDual, e]
  have key := tendstoInMeasure_secondDifference (dualHessian_symm hβ hc) hε0 hεt
    hbd hψ i k
  simpa only [hessianHat, hessianMatrix, Matrix.of_apply] using key

section Consistency

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (h' : IsPacingSequence P v b θ β' x')

include hθ hv hb h hc h'

/-- [`μ̄ → E μ*`](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_avgWin (i : ι) :
    TendstoInMeasure P (fun t ω => avgWin v (firstItems (θ · ω) t) (x' t ω) i) atTop
      fun _ => limitAvgWin μ v β i := by
  have := hθ.isProbabilityMeasure'
  exact tendstoInMeasure_average_subgradient hθ hv (ae_untied_of_contDiffAt hv (h.beta_pos hb) hc)
    (h.tendstoInMeasure_pacing hθ hv hb h') (h'.isTopBidSubgradient hv hb) i

/-- [`Ω̂ → Ω`](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_winCov (i k : ι) :
    TendstoInMeasure P (fun t ω => winCov v (firstItems (θ · ω) t) (x' t ω) i k) atTop
      fun _ => limitWinCov μ v β i k := by
  have := hθ.isProbabilityMeasure'
  have h1 := tendstoInMeasure_average_subgradient_mul hθ hv
    (ae_untied_of_contDiffAt hv (h.beta_pos hb) hc) (h.tendstoInMeasure_pacing hθ hv hb h')
    (h'.isTopBidSubgradient hv hb) i k
  have h2 := h.tendstoInMeasure_avgWin hθ hv hb hc h'
  have h4 := tendstoInMeasure_comp (tendstoInMeasure_prodMk (h2 i) (h2 k))
    (g := fun p : ℝ × ℝ => p.1 * p.2) continuous_mul.continuousAt
  have h3 := tendstoInMeasure_sub h1 h4
  rw [limitWinCov_apply hv]
  refine h3.congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact .of_forall fun ω => (winCov_apply ht (firstItems (θ · ω) t) (x' t ω) i k).symm

/-- **Consistency for any consistent estimate of `(𝓗_B)⁺`, multipliers.** If [`K̂ → K`](hyp:hK),
then [`Σ̂_β → E[D_β D_β']`](goal), entry by entry. -/
theorem IsLimitFPPE.tendstoInMeasure_multiplierVarHat_of {K : ℕ → Ω → Matrix ι ι ℝ}
    {K₀ : Matrix ι ι ℝ}
    (hK : ∀ i k, TendstoInMeasure P (fun t ω => K t ω i k) atTop fun _ => K₀ i k) (i k : ι) :
    TendstoInMeasure P (fun t ω => multiplierVarHat v (firstItems (θ · ω) t) (x' t ω) (K t ω) i k)
      atTop fun _ => bilin (limitWinCov μ v β) (K₀ i) (K₀ k) := by
  simp only [multiplierVarHat_apply]
  exact tendstoInMeasure_bilin (h.tendstoInMeasure_winCov hθ hv hb hc h') (hK i) (hK k)

/-- **Consistency for any consistent estimate of `(𝓗_B)⁺`, revenue.** If [`K̂ → K`](hyp:hK), then
[`σ̂²_REV → c' Ω c` with `c = β - Kᵀ E μ*`](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_revenueVarHat_of {K : ℕ → Ω → Matrix ι ι ℝ}
    {K₀ : Matrix ι ι ℝ}
    (hK : ∀ i k, TendstoInMeasure P (fun t ω => K t ω i k) atTop fun _ => K₀ i k) :
    TendstoInMeasure P (fun t ω => revenueVarHat v (firstItems (θ · ω) t) (β' t ω) (x' t ω)
      (K t ω)) atTop fun _ => bilin (limitWinCov μ v β) (β - limitAvgWin μ v β ᵥ* K₀)
        (β - limitAvgWin μ v β ᵥ* K₀) := by
  have h1 : ∀ i, TendstoInMeasure P (fun t ω => (β' t ω -
      avgWin v (firstItems (θ · ω) t) (x' t ω) ᵥ* K t ω) i) atTop
      fun _ => (β - limitAvgWin μ v β ᵥ* K₀) i := fun i => by
    refine tendstoInMeasure_sub
      (tendstoInMeasure_pi_iff.mp (h.tendstoInMeasure_pacing hθ hv hb h') i) ?_
    refine tendstoInMeasure_sum fun k => ?_
    exact tendstoInMeasure_comp (tendstoInMeasure_prodMk
      (h.tendstoInMeasure_avgWin hθ hv hb hc h' k) (hK k i)) (g := fun p : ℝ × ℝ => p.1 * p.2)
      continuous_mul.continuousAt
  refine (tendstoInMeasure_bilin (h.tendstoInMeasure_winCov hθ hv hb hc h') h1 h1).congr_left
    fun t => ?_
  filter_upwards [h'.isTopBidSubgradient hv hb t] with ω hω
  exact (revenueVarHat_eq _ _ _ _ fun τ => (hω τ).dotProduct_eq).symm

/-- **Lemma EC.13 of Liao and Kroer, for the market.** Let [the step satisfy `ε t → 0`, `ε t > 0`,
and `√t ε t → ∞`](hyp:hε,hε0,hεt). Then [the numerical Hessian converges to `𝓗`](goal). -/
theorem IsLimitFPPE.tendstoInMeasure_hessianHat [DecidableEq ι] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ᶠ t in atTop, 0 < ε t)
    (hεt : Tendsto (fun t : ℕ => √(t : ℝ) * ε t) atTop atTop) (i k : ι) :
    TendstoInMeasure P (fun t ω => hessianHat v b (firstItems (θ · ω) t) (β' t ω) (ε t) i k) atTop
      fun _ => hessianMatrix μ v b β i k :=
  Economics.tendstoInMeasure_hessianHat hθ hv (h.beta_pos hb) hc
    (h.boundedInProbability hθ hv hb h') hε hε0 hεt i k

end Consistency

end ExperimentLib.Economics
