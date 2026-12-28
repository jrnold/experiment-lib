module

public import ExperimentLib.Economics.Market.MarketCLT
public import ExperimentLib.Economics.Market.PluginVariance

/-!
# Sandwich forms of the asymptotic covariances, and further limit laws

The asymptotic covariance of the multipliers is `K Ω K` with `K = (𝓗_B)⁺` and `Ω` the covariance of
the values won, and the plug-in estimator has the same form. Utilities, leftover budgets, and Nash
social welfare in a first-price pacing equilibrium are asymptotically normal.

## Main results

* `multiplierVar_eq`, `multiplierVar_univ`: `E[D_β D_β'] = (𝓗_B)⁺ Ω (𝓗_B)⁺`, and `𝓗⁻¹ Ω 𝓗⁻¹` in the
  Fisher market.
* `multiplierVarHat_pinvHat`: `Σ̂_β = (𝓗̂_B)⁺ Ω̂ (𝓗̂_B)⁺`.
* `IsLimitFPPE.tendstoInDistribution_utility`, `IsLimitFPPE.tendstoInDistribution_leftover`,
  `IsLimitFPPE.tendstoInDistribution_nsw`: Corollary EC.1.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Theorems 5 and 10, Equation (25), and Corollary EC.1.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics

@[expose] public section

namespace Matrix

/-- [The Moore–Penrose inverse commutes with transposition](goal). -/
theorem moorePenrose_transpose {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    moorePenrose Aᵀ = (moorePenrose A)ᵀ := by
  have key : ∀ {A G : Matrix n n ℝ}, IsMoorePenrose A G → IsMoorePenrose Aᵀ Gᵀ := by
    rintro A G ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← transpose_mul, ← transpose_mul, ← mul_assoc, h1]
    · rw [← transpose_mul, ← transpose_mul, ← mul_assoc, h2]
    · rw [← transpose_mul, h4, h4]
    · rw [← transpose_mul, h3, h3]
  by_cases he : ∃ G, IsMoorePenrose A G
  · obtain ⟨G, hG⟩ := he
    rw [hG.moorePenrose_eq, (key hG).moorePenrose_eq]
  · have he' : ¬ ∃ G, IsMoorePenrose Aᵀ G := fun ⟨G, hG⟩ =>
      he ⟨Gᵀ, by simpa only [transpose_transpose] using key hG⟩
    rw [moorePenrose, dite_eq_right he', moorePenrose, dite_eq_right he, transpose_zero]

end Matrix

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

theorem bilin_eq_mul (M A C : Matrix ι ι ℝ) (i k : ι) :
    bilin M (A i) (C k) = (A * M * Cᵀ) i k := by
  simp only [bilin, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

omit [MeasurableSpace Θ] in
/-- [The plug-in covariance estimator is `K Ω̂ K'`](goal). -/
theorem multiplierVarHat_eq {t : ℕ} (s : Fin t → Θ) (y : ι → Fin t → ℝ) (K : Matrix ι ι ℝ) :
    multiplierVarHat v s y K = K * winCov v s y * Kᵀ := by
  ext i k
  rw [multiplierVarHat_apply, bilin_eq_mul]

variable [Nonempty ι] [DecidableEq ι]

omit [MeasurableSpace Θ] in
theorem pinvHat_transpose {t : ℕ} (s : Fin t → Θ) (y : ι → ℝ) (e₁ e₂ : ℝ) :
    (pinvHat v b s y e₁ e₂)ᵀ = pinvHat v b s y e₁ e₂ := by
  have h1 : (hessianHat v b s y e₁)ᵀ = hessianHat v b s y e₁ := by
    ext i k
    simp only [transpose_apply, hessianHat, of_apply, secondDifference]
    rw [add_right_comm y, sub_right_comm y, add_sub_right_comm y (e₁ • Pi.single k 1),
      ← add_sub_right_comm y (e₁ • Pi.single k 1), ← sub_add_eq_add_sub y,
      ← sub_add_eq_add_sub y]
    ring
  rw [pinvHat, ← moorePenrose_transpose, transpose_mul, transpose_mul, coordProj_transpose, h1,
    mul_assoc]

omit [MeasurableSpace Θ] in
/-- **Equation (25) of Liao and Kroer, second form.** [`Σ̂_β = (𝓗̂_B)⁺ Ω̂ (𝓗̂_B)⁺`](goal). -/
theorem multiplierVarHat_pinvHat {t : ℕ} (s : Fin t → Θ) (y : ι → Fin t → ℝ) (z : ι → ℝ)
    (e₁ e₂ : ℝ) : multiplierVarHat v s y (pinvHat v b s z e₁ e₂) =
      pinvHat v b s z e₁ e₂ * winCov v s y * pinvHat v b s z e₁ e₂ := by
  rw [multiplierVarHat_eq, pinvHat_transpose]

/-- **The covariance in Theorem 10 of Liao and Kroer.** [`E[D_β D_β'] = (𝓗_B)⁺ Ω (𝓗_B)⁺`](goal), for
the buyers in `J`. -/
theorem multiplierVar_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (J : Set ι) :
    multiplierVar μ v b β J = projInv J (hessianMatrix μ v b β) * limitWinCov μ v β *
      projInv J (hessianMatrix μ v b β) := by
  have h1 : (hessianMatrix μ v b β)ᵀ = hessianMatrix μ v b β := by
    ext i k
    exact dualHessian_symm hβ hc _ _
  ext i k
  rw [multiplierVar, of_apply, integral_influence_mul hv, bilin_eq_mul, projInv_transpose, h1]

/-- **The covariance in Theorem 5 of Liao and Kroer.** [`E[D_β D_β'] = 𝓗⁻¹ Ω 𝓗⁻¹`](goal) when every
buyer is unconstrained. -/
theorem multiplierVar_univ [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hβ : ∀ i, 0 < β i)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) :
    multiplierVar μ v b β Set.univ = (hessianMatrix μ v b β)⁻¹ * limitWinCov μ v β *
      (hessianMatrix μ v b β)⁻¹ := by
  rw [multiplierVar_eq hv hβ hc, projInv_univ]

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i) (h' : IsPacingSequence P v b θ β' x')

include hθ hv hb h hc hs h'

/-- **Corollary EC.1 of Liao and Kroer, utilities.** Under the hypotheses of
`IsLimitFPPE.tendstoInDistribution_pacing`, [the utilities `u_i = b_i / β_i` are asymptotically
normal with covariance `Diag(b_i / β_i²) Σ_β Diag(b_i / β_i²)`](goal). -/
theorem IsLimitFPPE.tendstoInDistribution_utility :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) •
      ((fun i => b i / β' t ω i) - fun i => b i / β i))) atTop id
      (fun _ => P) (multivariateGaussian 0 (diagonal (fun i => b i / β i ^ 2) *
        multiplierVar μ v b β (pacedBuyers β) * diagonal fun i => b i / β i ^ 2)) := by
  have := hθ.isProbabilityMeasure'
  have hi := fun i => (measurable_pi_apply i).comp
    (measurable_influence (μ := μ) hv b β (pacedBuyers β))
  refine hθ.tendstoInDistribution_multivariate
    (h.isAsymptoticallyLinear_utility hθ hv hb hc hs h') (fun t ht => AEMeasurable.of_eval fun i =>
      ((measurable_pi_apply i).comp_aemeasurable (h'.aemeasurable hθ hv hb ht)).const_div _)
    (F := fun ξ i => -(b i / β i ^ 2) * influence μ v b β (pacedBuyers β) ξ i)
    (Measurable.of_eval fun i => (hi i).const_mul _)
    (fun i => (memLp_influence hv b β _ i).const_mul _)
    (fun i => by rw [integral_const_mul, integral_influence hv, mul_zero]) fun i k => ?_
  rw [mul_diagonal, diagonal_mul, multiplierVar, Matrix.of_apply, ← integral_const_mul,
    ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun ξ => by ring)

/-- **Corollary EC.1 of Liao and Kroer, Nash social welfare.** [`∑ b_i log (b_i / β_i)` is
asymptotically normal with variance `c' Σ_β c` for `c_i = b_i / β_i`](goal). -/
theorem IsLimitFPPE.tendstoInDistribution_nsw :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => √(t : ℝ) * (∑ i, b i * Real.log (b i / β' t ω i) -
      ∑ i, b i * Real.log (b i / β i))) atTop id (fun _ => P)
      (gaussianReal 0 ((fun i => b i / β i) ⬝ᵥ multiplierVar μ v b β (pacedBuyers β) *ᵥ
        fun i => b i / β i).toNNReal) := by
  have := hθ.isProbabilityMeasure'
  have hi := fun i => (measurable_pi_apply i).comp
    (measurable_influence (μ := μ) hv b β (pacedBuyers β))
  have hL := memLp_influence (μ := μ) hv b β (pacedBuyers β)
  have h1 := hθ.tendstoInDistribution
    (F := fun ξ => -∑ i, b i / β i * influence μ v b β (pacedBuyers β) ξ i)
    (h.isAsymptoticallyLinear_nsw hθ hv hb hc hs h') (fun t ht =>
      Finset.aemeasurable_fun_sum _ fun i _ => (Real.measurable_log.comp_aemeasurable
        (((measurable_pi_apply i).comp_aemeasurable
          (h'.aemeasurable hθ hv hb ht)).const_div _)).const_mul _)
    (Finset.measurable_fun_sum _ fun i _ => (hi i).const_mul _).neg
    (memLp_finsetSum _ fun i _ => (hL i).const_mul _).neg (by
      rw [integral_neg, integral_finsetSum _ fun i _ =>
        ((hL i).integrable one_le_two).const_mul _]
      simp only [integral_const_mul, integral_influence hv, mul_zero, sum_const_zero, neg_zero])
  have e : ∫ ξ, (-∑ i, b i / β i * influence μ v b β (pacedBuyers β) ξ i) ^ 2 ∂μ =
      (fun i => b i / β i) ⬝ᵥ multiplierVar μ v b β (pacedBuyers β) *ᵥ fun i => b i / β i := by
    have k1 := integral_dotProduct_mul_dotProduct (ν := μ)
      (z := fun ξ i => influence μ v b β (pacedBuyers β) ξ i)
      (fun i k => (hL i).integrable_mul (hL k)) (fun i => b i / β i) fun i => b i / β i
    refine (integral_congr_ae (.of_forall fun ξ => ?_)).trans (k1.trans ?_)
    · simp only [dotProduct]; ring
    simp only [dotProduct, mulVec, mul_sum, multiplierVar, of_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rwa [e] at h1

/-- **Corollary EC.1 of Liao and Kroer, leftover budgets.** [The leftover budgets are asymptotically
normal with covariance `(I - 𝓗 (𝓗_B)⁺) Ω (I - 𝓗 (𝓗_B)⁺)'`](goal). They are [assumed
measurable](hyp:hm), since buyers tied at multiplier one can share an item in several ways. -/
theorem IsLimitFPPE.tendstoInDistribution_leftover
    (hm : ∀ t ≠ 0, AEMeasurable (fun ω => meanLeftover (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) (x' t ω)) P) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => WithLp.toLp 2 (√(t : ℝ) • (meanLeftover (sampleSupply t)
      (sampleValue v (firstItems (θ · ω) t)) b (β' t ω) (x' t ω) - meanLeftover μ v b β x))) atTop
      id (fun _ => P) (multivariateGaussian 0
        ((1 - hessianMatrix μ v b β * projInv (pacedBuyers β) (hessianMatrix μ v b β)) *
          limitWinCov μ v β *
          (1 - hessianMatrix μ v b β * projInv (pacedBuyers β) (hessianMatrix μ v b β))ᵀ)) := by
  have := hθ.isProbabilityMeasure'
  set A := 1 - hessianMatrix μ v b β * projInv (pacedBuyers β) (hessianMatrix μ v b β) with hA
  have hz : ∀ i, Measurable fun ξ => topBidGrad β (v · ξ) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ :=
    fun i => (measurable_topBidGrad hv β i).sub_const _
  have hz2 : ∀ i, MemLp (fun ξ => topBidGrad β (v · ξ) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) 2 μ :=
    fun i => (memLp_topBidGrad hv i).sub (memLp_const _)
  have hz0 : ∀ i, ∫ ξ, (topBidGrad β (v · ξ) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ) ∂μ = 0 :=
    fun i => by
      rw [integral_sub ((memLp_topBidGrad hv i).integrable one_le_two) (integrable_const _)]
      simp
  refine hθ.tendstoInDistribution_multivariate
    (h.isAsymptoticallyLinear_leftover hθ hv hb hc hs h') hm
    (F := fun ξ => -(A *ᵥ fun i => topBidGrad β (v · ξ) i - ∫ ξ, topBidGrad β (v · ξ) i ∂μ))
    (Measurable.of_eval fun i => (Finset.measurable_fun_sum _ fun k _ => (hz k).const_mul _).neg)
    (fun i => (memLp_finsetSum _ fun k _ => (hz2 k).const_mul _).neg) (fun i => ?_) fun i k => ?_
  · simp only [Pi.neg_apply, mulVec, dotProduct]
    rw [integral_neg, integral_finsetSum _ fun k _ =>
      ((hz2 k).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, hz0, mul_zero, sum_const_zero, neg_zero]
  · rw [← bilin_eq_mul]
    simp only [Pi.neg_apply, neg_mul_neg, mulVec]
    exact integral_dotProduct_mul_dotProduct (ν := μ)
      (fun i k => integrable_centered_mul (β := β) hv i k) (A i) (A k)

end ExperimentLib.Economics
