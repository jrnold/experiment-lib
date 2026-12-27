module

public import ExperimentLib.Economics.Market.MarketCLT
public import ExperimentLib.Economics.Market.PluginVariance
public import ExperimentLib.Statistics.Asymptotics.ConfidenceEllipsoid

/-!
# A confidence region for pacing multipliers

The region `β^γ + (r/√t) Σ̂_β^{1/2} B` covers the limit multipliers with probability tending to
`P(χ²_k ≤ r²)`, for `k` the number of paced buyers. So the radius for coverage `1 - α` is the square
root of the `1 - α` quantile of `χ²_k`; the quantile itself gives another coverage unless it is 1.

## Main results

* `IsLimitFPPE.tendsto_coverage_revenue_plugin`: the interval for revenue.
* `IsLimitFPPE.tendsto_coverage_region`: the limiting coverage for every radius.
* `IsLimitFPPE.tendsto_coverage_region_sqrt`: coverage `1 - α` with the square root of the quantile.
* `IsLimitFPPE.tendsto_coverage_region_quantile`: the coverage with the quantile as the radius, and
  that it differs from `1 - α`.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Equation (26).
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology Matrix
  ExperimentLib.Statistics.Asymptotics TauCeti.Probability

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
/-- [Conjugating by the projection onto `J` keeps a matrix whose other rows and columns
vanish](goal). -/
theorem coordProj_conj_of_apply_eq_zero [Fintype ι] [DecidableEq ι] {J : Set ι} {S : Matrix ι ι ℝ}
    (h1 : ∀ i ∉ J, ∀ k, S i k = 0) (h2 : ∀ k ∉ J, ∀ i, S i k = 0) :
    coordProj J * S * coordProj J = S := by
  classical
  ext i k
  rw [coordProj, mul_diagonal, diagonal_mul]
  by_cases hi : i ∈ J
  · by_cases hk : k ∈ J
    · simp [hi, hk]
    · simp [h2 k hk i]
  · simp [h1 i hi k]

theorem posSemidef_multiplierVar [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (b β : ι → ℝ)
    (J : Set ι) : (multiplierVar μ v b β J).PosSemidef := by
  have hL := memLp_influence (μ := μ) hv b β J
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext i k
    simp only [multiplierVar, conjTranspose_apply, of_apply, star_trivial]
    exact integral_congr_ae (.of_forall fun ξ => mul_comm _ _)
  · have e : star z ⬝ᵥ multiplierVar μ v b β J *ᵥ z =
        ∫ ξ, (∑ i, z i * influence μ v b β J ξ i) ^ 2 ∂μ := by
      have h1 : ∀ ξ, (∑ i, z i * influence μ v b β J ξ i) ^ 2 = ∑ i, ∑ k, z i * z k *
          (influence μ v b β J ξ i * influence μ v b β J ξ k) := fun ξ => by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      have hint : ∀ i k, Integrable (fun ξ => z i * z k *
          (influence μ v b β J ξ i * influence μ v b β J ξ k)) μ := fun i k =>
        ((hL i).integrable_mul (hL k)).const_mul _
      simp only [h1]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
      simp only [star_trivial, dotProduct, mulVec, mul_sum, multiplierVar, of_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => hint i k]
      refine sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
      ring
    rw [e]
    exact integral_nonneg fun ξ => sq_nonneg _

omit [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ] in
theorem posSemidef_multiplierVarHat {t : ℕ} (s : Fin t → Θ) (y : ι → Fin t → ℝ)
    (K : Matrix ι ι ℝ) : (multiplierVarHat v s y K).PosSemidef := by
  have e : multiplierVarHat v s y K = (t : ℝ)⁻¹ • ∑ τ, vecMulVec (influenceHat v s y K τ)
      (star (influenceHat v s y K τ)) := by
    ext i k
    simp only [multiplierVarHat, of_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
      star_trivial, smul_eq_mul]
  rw [e]
  exact (posSemidef_sum _ fun τ _ => posSemidef_vecMulVec_self_star _).smul (by positivity)

/-- **Equation (26) of Liao and Kroer, the revenue interval with the plug-in variance.** Let [items
be independent draws](hyp:hθ), [values bounded](hyp:hv), [budgets positive](hyp:hb), [`(β, x)` the
limit FPPE](hyp:h), with [SMO](hyp:hc) and [SCS](hyp:hs), and [`β^γ`, `x^γ` the equilibria of the
sampled markets](hyp:h'). Let [the Hessian step `ε₁` tend to 0](hyp:h1,h10) [more slowly than
`1/√t`](hyp:h1t), [the threshold `ε₂ ≥ 0` tend to 0](hyp:h2,h20), and [the asymptotic variance of
revenue be positive](hyp:hpos). For [the `1 - α/2` standard normal quantile `z`](hyp:hα,hz),
[`REV^γ ± z σ̂_REV / √t` covers `REV*` with probability tending to `1 - α`](goal), where `σ̂²_REV`
is the plug-in estimator of Equation (25). -/
theorem IsLimitFPPE.tendsto_coverage_revenue_plugin (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i)
    (h' : IsPacingSequence P v b θ β' x') {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
    (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
    (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t)
    (hpos : 0 < revenueVar μ v b β (pacedBuyers β))
    {z α : ℝ} (hα : α < 1) (hz : cdf (gaussianReal 0 1) z = 1 - α / 2) :
    Tendsto (fun t : ℕ => P.real {ω | meanTopBid μ v β ∈ Set.Icc
      (meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (β' t ω) -
        z * √(revenueVarHat v (firstItems (θ · ω) t) (β' t ω) (x' t ω)
          (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) / √t)
      (meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t)) (β' t ω) +
        z * √(revenueVarHat v (firstItems (θ · ω) t) (β' t ω) (x' t ω)
          (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) / √t)})
      atTop (𝓝 (1 - α)) :=
  h.tendsto_coverage_revenue hθ hv hb hc hs h' hpos
    (h.tendstoInMeasure_revenueVarHat hθ hv hb hc hs h' h1 h10 h1t h2 h20) hα hz

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hs : ∀ i, β i = 1 → 0 < meanLeftover μ v b β x i) (h' : IsPacingSequence P v b θ β' x')
  (hU : IsUnit (multiplierVar μ v b β (pacedBuyers β) + (1 - coordProj (pacedBuyers β))))
  (hJ : (pacedBuyers β).Nonempty) {ε₁ ε₂ : ℕ → ℝ} (h1 : Tendsto ε₁ atTop (𝓝 0))
  (h10 : ∀ᶠ t in atTop, 0 < ε₁ t) (h1t : Tendsto (fun t : ℕ => √(t : ℝ) * ε₁ t) atTop atTop)
  (h2 : Tendsto ε₂ atTop (𝓝 0)) (h20 : ∀ᶠ t in atTop, 0 ≤ ε₂ t)

include hθ hv hb h hc hs h' hU hJ h1 h10 h1t h2 h20

/-- **The region for the multipliers in Equation (26) of Liao and Kroer, any radius.** Let [items be
independent draws](hyp:hθ), [values bounded](hyp:hv), [budgets positive](hyp:hb), [`(β, x)` the
limit FPPE](hyp:h), with [SMO](hyp:hc) and [SCS](hyp:hs), and [`β^γ`, `x^γ` the equilibria of the
sampled markets](hyp:h'). Let [some buyer be paced](hyp:hJ) and [`Σ_β` be nonsingular on the paced
buyers](hyp:hU). Let [the Hessian step `ε₁` tend to 0](hyp:h1,h10) [more slowly than
`1/√t`](hyp:h1t) and [the threshold `ε₂ ≥ 0` tend to 0](hyp:h2,h20). Then, for [`r > 0`](hyp:hr),
[the region `β^γ + (r/√t) Σ̂_β^{1/2} B` covers `β` with probability tending to `P(χ²_k ≤ r²)`, for
`k` the number of paced buyers](goal). -/
theorem IsLimitFPPE.tendsto_coverage_region {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℕ => P.real {ω | β ∈ confidenceEllipsoid (β' t ω)
      (multiplierVarHat v (firstItems (θ · ω) t) (x' t ω)
        (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) (r / √t)}) atTop
      (𝓝 ((chiSquaredMeasure (pacedBuyers β).ncard).real (Set.Iic (r ^ 2)))) := by
  classical
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  set J := pacedBuyers β with hJdef
  have hP : coordProj J * projInv J (hessianMatrix μ v b β) = projInv J (hessianMatrix μ v b β) :=
    (projInv_mul (isUnit_projected_hessian hv hb (h.beta_pos hb) hc J)).1
  have hinf : ∀ i ∉ J, ∀ ξ, influence μ v b β J ξ i = 0 := fun i hi ξ => by
    rw [influence, ← hP, ← mulVec_mulVec, Pi.neg_apply, coordProj_mulVec, ite_eq_right hi, neg_zero]
  have hSJ : coordProj J * multiplierVar μ v b β J * coordProj J = multiplierVar μ v b β J :=
    coordProj_conj_of_apply_eq_zero (fun i hi k => by simp [multiplierVar, hinf i hi])
      fun k hk i => by simp [multiplierVar, hinf k hk]
  have hrank := rank_eq_ncard hSJ hU
  have hk : 0 < (multiplierVar μ v b β J).rank := by
    rw [hrank]; exact (Set.ncard_pos (Set.toFinite _)).mpr hJ
  rw [← hrank]
  refine tendsto_coverage_confidenceEllipsoid (h.tendstoInDistribution_pacing hθ hv hb hc hs h')
    (fun i k => h.tendstoInMeasure_multiplierVarHat hθ hv hb hc hs h' h1 h10 h1t h2 h20 i k)
    (posSemidef_multiplierVar hv b β J) hSJ hU hk ?_ hr
  -- the paced buyers are identified with probability tending to one
  have hunp : ∀ i, Tendsto (fun t => P {ω | i ∉ J ∧ β' t ω i ≠ 1}) atTop (𝓝 0) := fun i => by
    by_cases hi : i ∈ J
    · simp [hi]
    · have h3 : β i = 1 := le_antisymm (h.beta_le_one i) (not_lt.mp hi)
      simpa [hi] using h.tendsto_prob_unpaced hθ hv hb hc h' h3 (hs i h3)
  have hbad := (h.tendsto_prob_pacedHat hθ hv hb hc hs h' h2 h20).add
    (tendsto_finsetSum univ fun i _ => hunp i)
  rw [sum_const_zero, add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => bot_le)
    fun t => (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add_right (measure_biUnion_finset_le _ _) _))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    not_and] at hcon
  obtain ⟨k1, k2⟩ := hcon
  refine hω ⟨posSemidef_multiplierVarHat _ _ _, ?_, fun i hi => ?_⟩
  · set K := pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t) with hK
    have hPK : coordProj J * K = K := by
      rw [hK, pinvHat, k1]; exact coordProj_mul_moorePenrose _ _
    have h3 : ∀ i ∉ J, ∀ τ, influenceHat v (firstItems (θ · ω) t) (x' t ω) K τ i = 0 :=
      fun i hi τ => by
        rw [influenceHat, ← hPK, ← mulVec_mulVec, Pi.neg_apply, coordProj_mulVec, ite_eq_right hi,
          neg_zero]
    exact coordProj_conj_of_apply_eq_zero (fun i hi k => by simp [multiplierVarHat, h3 i hi])
      fun k hk i => by simp [multiplierVarHat, h3 k hk]
  · rw [k2 i (mem_univ i) hi]
    exact (le_antisymm (h.beta_le_one i) (not_lt.mp hi)).symm

/-- **The region for the multipliers in Equation (26) of Liao and Kroer, corrected.** Under the
hypotheses of `IsLimitFPPE.tendsto_coverage_region`, let [`q` be the `1 - α` quantile of `χ²_k`, for
`k` the number of paced buyers](hyp:hq), with [`α < 1`](hyp:hα). [The region with radius `√q`
covers `β` with probability tending to `1 - α`](goal). -/
theorem IsLimitFPPE.tendsto_coverage_region_sqrt {q α : ℝ} (hα : α < 1)
    (hq : (chiSquaredMeasure (pacedBuyers β).ncard).real (Set.Iic q) = 1 - α) :
    Tendsto (fun t : ℕ => P.real {ω | β ∈ confidenceEllipsoid (β' t ω)
      (multiplierVarHat v (firstItems (θ · ω) t) (x' t ω)
        (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) (√q / √t)}) atTop
      (𝓝 (1 - α)) := by
  have hq0 := pos_of_chiSquared_Iic_pos (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hJ))
    (hq ▸ sub_pos.mpr hα)
  have key := h.tendsto_coverage_region hθ hv hb hc hs h' hU hJ h1 h10 h1t h2 h20
    (Real.sqrt_pos.mpr hq0)
  rwa [Real.sq_sqrt hq0.le, hq] at key

/-- **The region for the multipliers in Equation (26) of Liao and Kroer, as printed.** Under the
hypotheses of `IsLimitFPPE.tendsto_coverage_region`, let [every buyer be paced](hyp:hall) and [`q`
be the `1 - α` quantile of `χ²_n`](hyp:hq), with [`α < 1`](hyp:hα). [The region with radius `q`
covers `β` with probability tending to `P(χ²_n ≤ q²)`, which differs from `1 - α` unless
`q = 1`](goal). -/
theorem IsLimitFPPE.tendsto_coverage_region_quantile {q α : ℝ} (hα : α < 1)
    (hall : ∀ i, β i < 1)
    (hq : (chiSquaredMeasure (Fintype.card ι)).real (Set.Iic q) = 1 - α) :
    Tendsto (fun t : ℕ => P.real {ω | β ∈ confidenceEllipsoid (β' t ω)
      (multiplierVarHat v (firstItems (θ · ω) t) (x' t ω)
        (pinvHat v b (firstItems (θ · ω) t) (β' t ω) (ε₁ t) (ε₂ t))) (q / √t)}) atTop
      (𝓝 ((chiSquaredMeasure (Fintype.card ι)).real (Set.Iic (q ^ 2)))) ∧
      (q ≠ 1 → (chiSquaredMeasure (Fintype.card ι)).real (Set.Iic (q ^ 2)) ≠ 1 - α) := by
  have hk : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq0 := pos_of_chiSquared_Iic_pos hk (hq ▸ sub_pos.mpr hα)
  have e : (pacedBuyers β).ncard = Fintype.card ι := by
    have : pacedBuyers β = Set.univ := Set.eq_univ_of_forall hall
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]
  refine ⟨?_, fun h3 => ?_⟩
  · rw [← e]
    exact h.tendsto_coverage_region hθ hv hb hc hs h' hU hJ h1 h10 h1t h2 h20 hq0
  · rw [← hq]
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact (chiSquared_Iic_strictMono hk (sq_nonneg q) (by nlinarith)).ne
    · exact (chiSquared_Iic_strictMono hk hq0.le (by nlinarith)).ne'

end ExperimentLib.Economics
