module

public import ExperimentLib.Papers.LiaoKroerBootstrap.ExchangeableBootstrap
public import ExperimentLib.Papers.LiaoKroerBootstrap.LocalClaims

/-!
# Theorems 3.1 and 7 of Liao and Kroer: the numerical bootstrap

The numerical bootstrap gives item `τ` the weight `1 + ε √t (W_τ - 1)` and minimizes the reweighted
dual objective over the box `(0, 1]ⁿ` (pacing) or the positive orthant (Fisher). These weights are
eventually negative for the items with `W_τ = 0`, so the objective is not convex, and convexity
cannot turn pointwise limits into limits of minimizers. The proof here does not use convexity of the
objective. The objective is the population dual, which is convex, plus `ε` times a centered process
that is linear along rays and Lipschitz in the multipliers. A chaining bound for that process and
the growth of the population dual give `β^b - β = O_p(ε)`, and Claim 1, uniform over directions,
gives the quadratic expansion at the scale `ε`.

## Main definitions

* `SolvesNumerical`: the bootstrap multipliers approximately minimize the numerical objective, with
  probability tending to one.
* `numericalLocal`: the numerical objective near `β`, at the scale `ε`.
* `numericalGrad`: the linear term of the expansion.

## Main results

* `norm_sub_le_of_growth`: the deterministic bound behind the rate.
* `tendstoInMeasure_numerical_sub_coneArgmin`: the expansion of the bootstrap multipliers.
* `numerical_pacing` (Theorem 3.1) and `numerical_fisher` (Theorem 7).
* `oneBuyer_numerical_witness`: both apply to a market with one buyer and multinomial weights.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorems 3.1 and 7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Probability.EmpiricalProcess
  ExperimentLib.Statistics.Asymptotics ExperimentLib.Statistics.Resampling

/-! ### The rate, deterministically -/

/-- **From growth to a rate.** Let `M` grow [quadratically near `β` and linearly further
away](hyp:hc,hr,hr1), and let `X` grow [by at most `K (1 + k) 2^k e` within distance `2^k
e`](hyp:hK) and [at most linearly](hyp:hK₂). Then [there are `N` and `e₀` such that, for `e < e₀`, a
point where `M + e X` exceeds its value at `β` by at most `e²` lies within `2^N e` of `β`](goal). -/
theorem norm_sub_le_of_growth {E : Type*} [NormedAddCommGroup E] (β : E) {c r K K₂ : ℝ}
    (hc : 0 < c) (hr : 0 < r) (_hK : 0 < K) (hK₂ : 0 < K₂) :
    ∃ N : ℕ, ∃ e₀ > 0, ∀ e, 0 < e → e < e₀ → ∀ (M X : E → ℝ) (y : E),
      (‖y - β‖ ≤ r → c * ‖y - β‖ ^ 2 ≤ M y - M β) → (r ≤ ‖y - β‖ → c * ‖y - β‖ ≤ M y - M β) →
      (∀ k : ℕ, ‖y - β‖ ≤ 2 ^ k * e → |X y - X β| ≤ K * (1 + k) * (2 ^ k * e)) →
      |X y| ≤ K₂ * ‖y‖ → |X β| ≤ K₂ * ‖β‖ → M y + e * X y ≤ M β + e * X β + e ^ 2 →
      ‖y - β‖ ≤ 2 ^ N * e := by
  -- the exponential dominates the linear term
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, 2 * K * (n + 2) + 1 < c * 2 ^ n := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ 1 / 2 ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)
    have h3 := (h1.const_mul (2 * K)).add (h2.const_mul (4 * K + 1))
    simp only [mul_zero, add_zero] at h3
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h3.eventually_lt_const hc)
    refine ⟨N, fun n hn => ?_⟩
    have h4 := hN n hn
    have h5 : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_one, mul_div_assoc', mul_div_assoc', ← add_div, div_lt_iff₀ h5] at h4
    linarith
  set D := K₂ * (1 + 2 * ‖β‖ / r) + 1 / r with hD
  have hD0 : 0 < D := by positivity
  refine ⟨N, min 1 (c / D), by positivity, fun e he he1 M X y hM1 hM2 hX hX2 hX3 hle => ?_⟩
  set d := ‖y - β‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hle' : M y - M β ≤ e * |X y - X β| + e ^ 2 := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (X y - X β)) he.le
    linarith
  rcases le_total r d with h1 | h1
  · -- far from `β`, the linear growth of the dual wins
    exfalso
    have hd1 : 0 < d := hr.trans_le h1
    have h2 : 1 ≤ d / r := (one_le_div hr).mpr h1
    have h3 : |X y - X β| ≤ K₂ * (1 + 2 * ‖β‖ / r) * d := by
      have h4 : ‖y‖ ≤ d + ‖β‖ := by
        calc ‖y‖ = ‖(y - β) + β‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h5 : ‖β‖ ≤ ‖β‖ * (d / r) := le_mul_of_one_le_right (norm_nonneg _) h2
      calc _ ≤ |X y| + |X β| := abs_sub _ _
        _ ≤ K₂ * (d + ‖β‖ + ‖β‖) := by nlinarith
        _ ≤ K₂ * (d + ‖β‖ * (d / r) + ‖β‖ * (d / r)) := by gcongr
        _ = _ := by ring
    have h4 : e ^ 2 ≤ e * (1 / r * d) := by
      have h5 : e ≤ 1 / r * d := by
        rw [one_div_mul_eq_div]; exact (he1.le.trans (min_le_left _ _)).trans h2
      nlinarith
    have h5 : c * d ≤ e * D * d := by
      have := mul_le_mul_of_nonneg_left h3 he.le
      have := hM2 h1
      rw [hD]
      linarith
    have h6 : c ≤ e * D := le_of_mul_le_mul_right h5 hd1
    have h7 : e * D < c := (lt_div_iff₀ hD0).mp (he1.trans_le (min_le_right _ _))
    linarith
  · by_contra hcon
    rw [not_le] at hcon
    have h2 : 1 ≤ d / e := by
      rw [one_le_div he]
      refine le_trans ?_ hcon.le
      exact le_mul_of_one_le_left he.le (one_le_pow₀ (by norm_num))
    obtain ⟨n, h3, h4⟩ := exists_nat_pow_near h2 (one_lt_two (α := ℝ))
    rw [le_div_iff₀ he] at h3
    rw [div_lt_iff₀ he] at h4
    have h5 : N ≤ n := by
      by_contra h6
      have h7 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
      have h8 := mul_le_mul_of_nonneg_right h7 he.le
      linarith
    have h6 := hX (n + 1) h4.le
    have h7 := hM1 h1
    push_cast at h6
    have h8 := hN n h5
    set u : ℝ := 2 ^ n with hu
    have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h6
    have h9 : c * (u * e) ^ 2 ≤ c * d ^ 2 := by gcongr
    have h10 := mul_le_mul_of_nonneg_left h6 he.le
    have h11 : c * u ^ 2 * e ^ 2 ≤ (2 * K * (n + 2) * u + 1) * e ^ 2 := by
      have : e * (K * (1 + (n + 1)) * (u * 2 * e)) + e ^ 2 =
        (2 * K * (n + 2) * u + 1) * e ^ 2 := by ring
      have : c * (u * e) ^ 2 = c * u ^ 2 * e ^ 2 := by ring
      linarith
    have h12 := le_of_mul_le_mul_right h11 (by positivity)
    have h13 := mul_lt_mul_of_pos_right h8 (zero_lt_one.trans_le hu1)
    nlinarith

section Bootstrap

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ} {e : ℕ → ℝ}
  {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ} {C : Set (ι → ℝ)} {B : Set ι}

/-- The multipliers `βb` [minimize the dual objective with weights `1 + ε √t (W - 1)` over `C`, up
to an error `r = o_p(ε²)`, with probability tending to one](goal). -/
def SolvesNumerical (P : Measure Ω) (Q : ∀ t : ℕ, Measure (Fin t → ℝ))
    [∀ t, IsProbabilityMeasure (Q t)] (v : ι → Θ → ℝ) (θ : ℕ → Ω → Θ) (b : ι → ℝ) (e : ℕ → ℝ)
    (C : Set (ι → ℝ)) (βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ) : Prop :=
  ∃ r : ∀ t : ℕ, Ω → (Fin t → ℝ) → ℝ,
    TendstoInMeasure (jointLaw P Q) (fun t q => (e t ^ 2)⁻¹ * r t q.1 (q.2 t)) atTop
      (fun _ => 0) ∧
    Tendsto (fun t => jointLaw P Q {q | ¬ IsApproxMinOn (weightedDual (numericalWeights (e t)
      (q.2 t)) (sampleValue v (firstItems (θ · q.1) t)) b) C (r t q.1 (q.2 t))
        (βb t q.1 (q.2 t))}) atTop (𝓝 0)

/-- The box `(0, 1]ⁿ` [of the multipliers of a pacing equilibrium](goal). -/
def positiveBox : Set (ι → ℝ) := {y | ∀ i, 0 < y i ∧ y i ≤ 1}

/-- The [multipliers of a Fisher market](goal). -/
def positiveOrthant : Set (ι → ℝ) := {y | ∀ i, 0 < y i}

/-- The [linear term of the numerical objective at the scale `ε`](goal): the bootstrap sum of the
winning values plus `(ε √t)⁻¹` times their scaled sample average. -/
noncomputable def numericalGrad (μ : Measure Θ) (v : ι → Θ → ℝ) (β : ι → ℝ) (e : ℝ) {t : ℕ}
    (w : Fin t → ℝ) (s : Fin t → Θ) : ι → ℝ :=
  (fun i => weightedSum w fun τ => topBidGrad β (v · (s τ)) i) +
    (e * √(t : ℝ))⁻¹ • scaledGrad μ v β s

/-- The [numerical objective near `β`, at the scale `ε`](goal). -/
noncomputable def numericalLocal (v : ι → Θ → ℝ) (b β : ι → ℝ) (e : ℝ) {t : ℕ} (w : Fin t → ℝ)
    (s : Fin t → Θ) (h : ι → ℝ) : ℝ :=
  (e ^ 2)⁻¹ * (weightedDual (numericalWeights e w) (sampleValue v s) b (β + e • h) -
    weightedDual (numericalWeights e w) (sampleValue v s) b β)

/-- The numerical objective near `β` [is the population dual plus a linear term and a centered
process of remainders](goal), where [the gradient of the population dual vanishes](hyp:hJ). -/
theorem numerical_local_eq [IsProbabilityMeasure μ] (hv : IsBoundedValuation v V)
    (hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i) {t : ℕ} (ht : 0 < t) {e : ℝ}
    (he : 0 < e) {w : Fin t → ℝ} (hw : ∑ τ, w τ = (t : ℝ)) (s : Fin t → Θ) (h : ι → ℝ) :
    numericalLocal v b β e w s h =
      localDual μ v b β e h + numericalGrad μ v β e w s ⬝ᵥ h +
        shiftedProcess μ (scaledRemainder v β e) (e * √(t : ℝ))⁻¹ w s h := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
  set d := (e * √(t : ℝ))⁻¹ with hd
  set a : Fin t → ℝ := fun τ => (√(t : ℝ))⁻¹ * (w τ - 1 + d) with ha
  set m : ι → ℝ := fun i => ∫ ξ, topBidGrad β (v · ξ) i ∂μ with hm
  have h1 : localDual μ v b β e h =
      (e ^ 2)⁻¹ * (dualObjective μ v b (β + e • h) - dualObjective μ v b β) := by
    rw [localDual, sum_eq_zero fun i _ => by rw [hJ i, sub_self, zero_mul], sub_zero]
  -- the linear term
  have h2 : ∀ i, numericalGrad μ v β e w s i = ∑ τ, a τ * (topBidGrad β (v · (s τ)) i - m i) :=
    fun i => by
    have k1 : ∑ τ, (w τ - 1) * m i = 0 := by
      rw [← sum_mul, sum_sub_distrib, hw]; simp
    have k2 : √(t : ℝ) * (avgGrad v β s i - m i) =
        (√(t : ℝ))⁻¹ * ∑ τ, (topBidGrad β (v · (s τ)) i - m i) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, avgGrad]
      have hq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
      generalize √(t : ℝ) = q at hq hq0
      rw [← hq]
      field_simp
    have k3 : ∑ τ, a τ * (topBidGrad β (v · (s τ)) i - m i) =
        (√(t : ℝ))⁻¹ * (∑ τ, (w τ - 1) * topBidGrad β (v · (s τ)) i - ∑ τ, (w τ - 1) * m i) +
          d * ((√(t : ℝ))⁻¹ * ∑ τ, (topBidGrad β (v · (s τ)) i - m i)) := by
      rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun τ _ => by simp only [ha]; ring
    rw [k3, k1, sub_zero, ← k2]
    rfl
  -- the remainders
  have h3 : ∫ ξ, scaledRemainder v β e h ξ ∂μ =
      e⁻¹ * (∫ ξ, topBid (β + e • h) (v · ξ) ∂μ - ∫ ξ, topBid β (v · ξ) ∂μ) -
        ∑ i, m i * h i := by
    have k1 : ∀ i, Integrable (fun ξ => topBidGrad β (v · ξ) i * h i) μ := fun i =>
      (integrable_topBidGrad hv β i).mul_const _
    have k2 : ∀ ξ, scaledRemainder v β e h ξ = e⁻¹ * (topBid (β + e • h) (v · ξ) -
        topBid β (v · ξ)) - ∑ i, topBidGrad β (v · ξ) i * h i := fun ξ => by
      rw [scaledRemainder, bidRemainder_smul, mul_sub, inv_mul_cancel_left₀ he.ne']
    have k3 : Integrable (fun ξ => e⁻¹ * (topBid (β + e • h) (v · ξ) - topBid β (v · ξ))) μ :=
      ((integrable_topBid hv _).sub (integrable_topBid hv _)).const_mul _
    simp only [k2]
    rw [integral_sub k3 (integrable_finsetSum _ fun i _ => k1 i), integral_const_mul,
      integral_sub (integrable_topBid hv _) (integrable_topBid hv _),
      integral_finsetSum _ fun i _ => k1 i]
    simp only [integral_mul_const, hm]
  have h4 : shiftedProcess μ (scaledRemainder v β e) d w s h =
      e⁻¹ * (shiftedProcess μ (fun y ξ => topBid y (v · ξ)) d w s (β + e • h) -
        shiftedProcess μ (fun y ξ => topBid y (v · ξ)) d w s β) -
          numericalGrad μ v β e w s ⬝ᵥ h := by
    have k1 : numericalGrad μ v β e w s ⬝ᵥ h =
        ∑ τ, a τ * ∑ i, (topBidGrad β (v · (s τ)) i - m i) * h i := by
      simp only [dotProduct, h2, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun τ _ => sum_congr rfl fun i _ => by ring
    simp only [shiftedProcess, centeredSum]
    rw [k1, h3, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => ?_
    simp only [ha, scaledRemainder, bidRemainder_smul, sub_mul, sum_sub_distrib]
    have : e⁻¹ * e = 1 := inv_mul_cancel₀ he.ne'
    linear_combination (-((√(t : ℝ))⁻¹ * (w τ - 1 + d) *
      ∑ i, topBidGrad β (v · (s τ)) i * h i)) * this
  rw [numericalLocal, weightedDual_numericalWeights (μ := μ) ht he hw,
    weightedDual_numericalWeights (μ := μ) ht he hw, ← hd, h1, h4]
  field_simp
  ring

omit [Nonempty ι] [MeasurableSpace Θ] in
theorem tendsto_inv_mul_sqrt (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) :
    Tendsto (fun t : ℕ => (e t * √(t : ℝ))⁻¹) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp het).congr fun t => by rw [Function.comp_apply, mul_comm]

omit [Nonempty ι] in
/-- [The linear term is bounded in probability](goal). -/
theorem boundedInProbability_numericalGrad [DecidableEq ι] [∀ t, IsProbabilityMeasure (Q t)]
    (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hQ : IsExchangeableWeights Q c)
    (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
    (hQp : HasUniformWeightMoment Q p) (hp : 2 < p) :
    BoundedInProbability (jointLaw P Q) fun t q =>
      numericalGrad μ v β (e t) (q.2 t) (firstItems (θ · q.1) t) := by
  have := hθ.isProbabilityMeasure
  have h1 := (condLawTendsto_weightedSum_topBidGrad hθ hv β hQ hQp hp).boundedInProbability
    (.of_forall fun t => ((WithLp.measurable_toLp 2 _).comp (measurable_weightedSum_comp hθ
      (fun i => measurable_topBidGrad hv β i) t)).aemeasurable)
  have h2 := (boundedInProbability_jointLaw_fst (Q := Q)
    (boundedInProbability_scaledGrad (β := β) hθ hv)).tendstoInMeasure_smul
      (tendsto_inv_mul_sqrt het)
  exact (h1.comp_continuous (PiLp.continuous_ofLp 2 _)).add
    (BoundedInProbability.of_tendstoInMeasure h2)

variable [DecidableEq ι] (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
  (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i)
  [∀ t, IsProbabilityMeasure (Q t)] (hQ : IsExchangeableWeights Q c)
  (he : Tendsto e atTop (𝓝 0)) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)

include hθ hv hβ hc hJ hQ he het

/-- **The expansion of the numerical objective, uniformly.** Over [the ball of radius `R`](goal),
the objective at the scale `ε` is within `δ` of the quadratic with the linear term `numericalGrad`,
[with probability tending to one](goal). -/
theorem tendsto_prob_numerical_expansion (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => jointLaw P Q {q | ∃ h : ι → ℝ, ‖h‖ ≤ R ∧ δ <
      |numericalLocal v b β (e t) (q.2 t) (firstItems (θ · q.1) t) h - coneQuad (hessianMatrix μ v b
        β) (numericalGrad μ v β (e t) (q.2 t) (firstItems (θ · q.1) t)) h|}) atTop (𝓝 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have he0 := eventually_pos_of_sqrt het
  have hR0 : 0 < |R| + 1 := by positivity
  have hd : ∀ᶠ t : ℕ in atTop, |(e t * √(t : ℝ))⁻¹| ≤ 1 := by
    filter_upwards [het.eventually_ge_atTop 1] with t ht
    rw [mul_comm (e t), abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht))]
    exact inv_le_one_of_one_le₀ ht
  have key := tendsto_prob_shiftedProcess_gt hθ.measurable hθ.indep hθ.law hQ
    (L := 2 * |V| + 1) (by positivity)
    (fun t => isLipschitzClass_scaledRemainder (β := β) hv (e t)) hd hR0
    (fun ρ hρ => eventually_scaledRemainder_sq_le hv (ae_untied_of_contDiffAt hv hβ hc) he he0 hρ)
    (half_pos hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds key
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [he0, eventually_gt_atTop 0,
    eventually_abs_localDual_sub_le (b := b) hv hβ hc he he0 hR0 (half_pos hδ)] with t h1 h2 h6
  refine measure_mono_ae ?_
  filter_upwards [(measurePreserving_snd.comp (measurePreserving_jointLaw (P := P) (Q := Q)
    t)).quasiMeasurePreserving.ae (hQ.sum_eq t)] with q hq'
  have hq : ∑ τ, q.2 t τ = (t : ℝ) := hq'
  rintro ⟨h, hh, h3⟩
  have h7 : ‖h‖ ≤ |R| + 1 := hh.trans (by linarith [le_abs_self R])
  refine ⟨h, h7, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  rw [numerical_local_eq (μ := μ) hv hJ h2 h1 hq, coneQuad, ← dualHessian_eq_dotProduct] at h3
  have h8 := abs_le.mp (h6 h h7)
  have h9 : |shiftedProcess μ (scaledRemainder v β (e t)) (e t * √(t : ℝ))⁻¹ (q.2 t)
      (firstItems (θ · q.1) t) h| ≤ δ / 2 := hcon
  have h10 := abs_le.mp h9
  exact absurd h3 (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- [The expansion holds at random directions](goal) that are [bounded in probability](hyp:hz). -/
theorem tendstoInMeasure_numericalLocal_eval {z : ℕ → Ω × (∀ t : ℕ, Fin t → ℝ) → ι → ℝ}
    (hz : BoundedInProbability (jointLaw P Q) z) :
    TendstoInMeasure (jointLaw P Q) (fun t q => numericalLocal v b β (e t) (q.2 t)
      (firstItems (θ · q.1) t) (z t q) - coneQuad (hessianMatrix μ v b β)
        (numericalGrad μ v β (e t) (q.2 t) (firstItems (θ · q.1) t)) (z t q)) atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨a, ha, ha1, -⟩ := exists_ofReal_le (ENNReal.half_pos hη.ne') one_pos
  obtain ⟨R, -, hR⟩ := hz a ha
  filter_upwards [hR, ENNReal.tendsto_nhds_zero.mp (tendsto_prob_numerical_expansion hθ hv hβ hc
    hJ hQ he het R (half_pos hδ)) _ (ENNReal.half_pos hη.ne')] with t h1 h2
  refine (measure_mono fun q hq => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans ha1) h2).trans_eq (ENNReal.add_halves η)))
  rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hq
  by_cases h3 : R < ‖z t q‖
  · exact .inl h3
  · exact .inr ⟨z t q, not_lt.mp h3, (half_lt_self hδ).trans_le hq⟩

include hb

omit [DecidableEq ι] in
/-- **The rate of the numerical bootstrap.** If [every point of `C` has positive
multipliers](hyp:hC) and [`β` lies in `C`](hyp:hβC), then [the approximate minimizers over `C` are
within `O_p(ε)` of `β`](goal). -/
theorem boundedInProbability_numerical (hC : ∀ y ∈ C, ∀ i, 0 < y i) (hβC : β ∈ C)
    (hsol : SolvesNumerical P Q v θ b e C βb) :
    BoundedInProbability (jointLaw P Q) fun t q => (e t)⁻¹ • (βb t q.1 (q.2 t) - β) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have he0 := eventually_pos_of_sqrt het
  have hd : ∀ᶠ t : ℕ in atTop, |(e t * √(t : ℝ))⁻¹| ≤ 1 := by
    filter_upwards [het.eventually_ge_atTop 1] with t ht
    rw [mul_comm (e t), abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht))]
    exact inv_le_one_of_one_le₀ ht
  obtain ⟨r, hr, hr1⟩ := hsol
  obtain ⟨c₀, hc₀, r₀, hr₀, -, hgrow⟩ := exists_dual_growth hv hb hβ hc hJ
  intro η hη
  have hη3 : 0 < ENNReal.ofReal (η / 3) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K, hK, hK1⟩ := exists_dyadic_bound hθ.measurable hθ.indep hθ.law hQ
    (L := 2 * |V| + 1) (by positivity) (fun _ => isLipschitzClass_topBid (μ := μ) hv) hd β he0 hη3
  obtain ⟨K₂, hK₂, hK3⟩ := exists_dyadic_bound hθ.measurable hθ.indep hθ.law hQ
    (L := 2 * |V| + 1) (by positivity) (fun _ => isLipschitzClass_topBid (μ := μ) hv) hd 0
    (r := fun _ => 1) (.of_forall fun _ => one_pos) hη3
  obtain ⟨N, e₀, he₀, hdet⟩ := norm_sub_le_of_growth β hc₀ hr₀ hK hK₂
  have h1 := (tendstoInMeasure_iff_dist.mp hr 1 one_pos).add hr1
  rw [add_zero] at h1
  refine ⟨2 ^ N, by positivity, ?_⟩
  filter_upwards [hK1, hK3, ENNReal.tendsto_nhds_zero.mp h1 _ hη3, he0, he.eventually_lt_const he₀,
    eventually_gt_atTop 0] with t k1 k2 k3 k4 k5 k6
  have hsum : ENNReal.ofReal η = ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) +
      ENNReal.ofReal (η / 3)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [hsum]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add k1
    ((measure_union_le _ _).trans (add_le_add k2 ((measure_union_le _ _).trans k3)))))
  filter_upwards [(measurePreserving_snd.comp (measurePreserving_jointLaw (P := P) (Q := Q)
    t)).quasiMeasurePreserving.ae (hQ.sum_eq t)] with q hq' hq2
  have hq : ∑ τ, q.2 t τ = (t : ℝ) := hq'
  by_contra hcon
  have hcon' := fun h => hcon (Or.inl h)
  have hcon2 := fun h => hcon (Or.inr (Or.inl h))
  have hcon3 := fun h => hcon (Or.inr (Or.inr (Or.inl h)))
  have hcon4 := fun h => hcon (Or.inr (Or.inr (Or.inr h)))
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt, not_le, not_not, imp_false]
    at hcon' hcon2 hcon3 hcon4
  obtain ⟨m1, m2⟩ := hcon4
  set y := βb t q.1 (q.2 t)
  set X : (ι → ℝ) → ℝ := shiftedProcess μ (fun y ξ => topBid y (v · ξ)) (e t * √(t : ℝ))⁻¹
    (q.2 t) (firstItems (θ · q.1) t) with hX
  -- the process is linear along rays
  have hhom : ∀ (a : ℝ), 0 ≤ a → ∀ z, X (a • z) = a * X z := fun a ha z => by
    simp only [hX, shiftedProcess, centeredSum, topBid_smul ha, integral_const_mul, mul_sum]
    exact sum_congr rfl fun τ _ => by ring
  have hX0 : X 0 = 0 := by simpa using hhom 0 le_rfl 0
  have hlin : ∀ z, |X z| ≤ K₂ * ‖z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hX0]
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h2 := hcon2 0 (‖z‖⁻¹ • z) (by
      rw [sub_zero, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne']; norm_num)
    have h3 : |X (‖z‖⁻¹ • z) - X 0| ≤ K₂ := h2.trans_eq (by simp)
    rw [hX0, sub_zero, hhom _ (inv_nonneg.mpr hz'.le), abs_mul, abs_of_pos (inv_pos.mpr hz'),
      inv_mul_le_iff₀ hz'] at h3
    linarith
  have hrt : r t q.1 (q.2 t) ≤ e t ^ 2 := by
    rw [Real.dist_eq, sub_zero] at hcon3
    have h2 := (le_abs_self _).trans hcon3.le
    rwa [inv_mul_le_iff₀ (pow_pos k4 2), mul_one] at h2
  have hmin := m2 β hβC
  rw [weightedDual_numericalWeights (μ := μ) k6 k4 hq, weightedDual_numericalWeights (μ := μ) k6 k4
    hq] at hmin
  have hfin := hdet (e t) k4 k5 (dualObjective μ v b) X y (hgrow y (hC y m1)).1
    (hgrow y (hC y m1)).2 (fun k hk => hcon' k y hk) (hlin y) (hlin β)
    (hmin.trans (by simp only [hX]; linarith))
  rw [norm_smul, norm_inv, Real.norm_of_nonneg k4.le] at hq2
  rw [lt_inv_mul_iff₀ k4] at hq2
  linarith

variable (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)

include hQp hp

/-- **The expansion of the numerical bootstrap.** Let [`C` consist of positive
multipliers](hyp:hC), contain [`β`](hyp:hβC), and look like [the cone `{h | h_B ≤ 0}` near
`β`](hyp:hCB,hBC). For [approximate minimizers of the numerical objective over `C`](hyp:hsol), [`ε⁻¹
(β^b - β)` is the solution of the quadratic program over that cone, up to a term that tends to zero
in probability](goal). -/
theorem tendstoInMeasure_numerical_sub_coneArgmin (hC : ∀ y ∈ C, ∀ i, 0 < y i) (hβC : β ∈ C)
    (hCB : ∀ y ∈ C, ∀ i ∈ B, y i ≤ β i)
    (hBC : ∀ R : ℝ, ∀ᶠ t in atTop, ∀ h ∈ signCone (∅ : Set ι) B, ‖h‖ ≤ R → β + e t • h ∈ C)
    (hsol : SolvesNumerical P Q v θ b e C βb) :
    TendstoInMeasure (jointLaw P Q) (fun t q => (e t)⁻¹ • (βb t q.1 (q.2 t) - β) -
      coneArgmin (hessianMatrix μ v b β) ∅ B
        (numericalGrad μ v β (e t) (q.2 t) (firstItems (θ · q.1) t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have he0 := eventually_pos_of_sqrt het
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have hy := boundedInProbability_numerical hθ hv hb hβ hc hJ hQ he het hC hβC hsol
  obtain ⟨r, hr, hr1⟩ := hsol
  have hG := boundedInProbability_numericalGrad hθ hv (β := β) hQ het hQp hp
  have hZ := fun z hz => tendstoInMeasure_numericalLocal_eval hθ hv hβ hc hJ hQ he het (z := z) hz
  have hA := hG.comp_continuous (continuous_coneArgmin hH ∅ B)
  refine tendstoInMeasure_sub_coneArgmin_of_expansion hH (hZ _ hy) (hZ _ hA) hr ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨a, ha, ha1, -⟩ := exists_ofReal_le (ENNReal.half_pos hη.ne') one_pos
  obtain ⟨R, -, hR⟩ := hA a ha
  filter_upwards [hR, hBC R, he0, ENNReal.tendsto_nhds_zero.mp hr1 _ (ENNReal.half_pos hη.ne')]
    with t h1 h2 h3 h4
  refine (measure_mono fun q hq => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (h1.trans ha1) h4).trans_eq (ENNReal.add_halves η)))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hcon
  obtain ⟨k1, k2, k3⟩ := hcon
  have k4 : ∀ y : ι → ℝ, β + e t • (e t)⁻¹ • (y - β) = y := fun y => by
    rw [smul_smul, mul_inv_cancel₀ h3.ne', one_smul, add_sub_cancel]
  refine hq ⟨⟨fun i hi => absurd hi (Set.notMem_empty i), fun i hi => ?_⟩, ?_⟩
  · have := hCB _ k2 i hi
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h3.le) (by linarith)
  · have k5 := k3 _ (h2 _ (isConeArgmin_coneArgmin hH ∅ B _).1 k1)
    have k6 := mul_le_mul_of_nonneg_left k5 (inv_nonneg.mpr (pow_pos h3 2).le)
    simp only [numericalLocal, k4]
    linarith

/-- **The numerical bootstrap.** Let [`β'` be within `O_p(1/√t)` of `β`](hyp:hbd), and let [`β^b`
minimize the numerical objective over `C`, up to an error `o_p(ε²)`](hyp:hsol). Then [`ε⁻¹ (β^b -
β')` converges, conditionally on the data, to `c` times the law of the minimizer of the limiting
quadratic program](goal). -/
theorem condLawTendsto_numerical
    (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
    (hC : ∀ y ∈ C, ∀ i, 0 < y i) (hβC : β ∈ C) (hCB : ∀ y ∈ C, ∀ i ∈ B, y i ≤ β i)
    (hBC : ∀ R : ℝ, ∀ᶠ t in atTop, ∀ h ∈ signCone (∅ : Set ι) B, ‖h‖ ≤ R → β + e t • h ∈ C)
    (hbm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t))
    (hsol : SolvesNumerical P Q v θ b e C βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      (((multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        coneArgmin (hessianMatrix μ v b β) ∅ B (WithLp.ofLp g)).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  rw [← map_coneArgmin_smul hH (posSemidef_limitWinCov hv β) hQ.pos]
  have hcont : Continuous fun g : EuclideanSpace ℝ ι =>
      coneArgmin (hessianMatrix μ v b β) ∅ B (WithLp.ofLp g) :=
    (continuous_coneArgmin hH ∅ B).comp (PiLp.continuous_ofLp 2 _)
  have hm : ∀ t ω, Measurable fun W : Fin t → ℝ => (WithLp.toLp 2 fun i => weightedSum W
      fun τ : Fin t => topBidGrad β (v · (θ τ ω)) i : EuclideanSpace ℝ ι) := fun t ω =>
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i => measurable_weightedSum _)
  refine ((condLawTendsto_weightedSum_topBidGrad hθ hv β hQ hQp hp).comp_continuous
    (fun t => .of_forall fun ω => (hm t ω).aemeasurable) hcont).of_tendstoInMeasure_sub
    (fun t => .of_forall fun ω => (hcont.measurable.comp (hm t ω)).aemeasurable)
    (fun t => (hbm t).mono fun ω hω => ?_) ?_
  · have h1 : AEMeasurable (fun W => βb t ω W - β' t ω) (Q t) := hω.sub aemeasurable_const
    exact h1.const_smul (e t)⁻¹
  have h1 := tendstoInMeasure_numerical_sub_coneArgmin hθ hv hb hβ hc hJ hQ he het hQp hp hC hβC hCB
    hBC hsol
  have h2 := tendstoInMeasure_jointLaw_fst (Q := Q) (tendstoInMeasure_inv_smul hbd het)
  -- the sample average in the linear term is negligible
  have hd := tendsto_inv_mul_sqrt het
  have h3 := (boundedInProbability_jointLaw_fst (Q := Q)
    (boundedInProbability_scaledGrad (β := β) hθ hv)).tendstoInMeasure_smul hd
  obtain ⟨A, -, hA⟩ := exists_norm_coneArgmin_sub_le hH ∅ B
  have h4 : TendstoInMeasure (jointLaw P Q) (fun t q => coneArgmin (hessianMatrix μ v b β) ∅ B
      (numericalGrad μ v β (e t) (q.2 t) (firstItems (θ · q.1) t)) -
        coneArgmin (hessianMatrix μ v b β) ∅ B (fun i => weightedSum (q.2 t) fun τ : Fin t =>
          topBidGrad β (v · (θ τ q.1)) i)) atTop fun _ => 0 := by
    have h5 := tendstoInMeasure_comp h3 (g := fun y : ι → ℝ => A * ‖y‖) (by fun_prop)
    rw [norm_zero, mul_zero] at h5
    refine tendstoInMeasure_of_dist_le' (Y := fun _ _ => (0 : ι → ℝ))
      (MeasureTheory.tendstoInMeasure_const _) h5 (tendsto_const_nhds.congr fun t => ?_)
    rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty (μ := jointLaw P Q)]
    refine measure_mono fun q hq => hq ?_
    rw [dist_zero_right]
    refine (hA _ _).trans_eq ?_
    rw [numericalGrad]
    congr 2
    exact add_sub_cancel_left _ _
  have h5 := (h1.add h4).sub h2
  rw [show (fun _ : Ω × (∀ t : ℕ, Fin t → ℝ) => (0 : ι → ℝ) + 0 - 0) = fun _ => 0 by simp] at h5
  refine h5.congr_left fun t => .of_forall fun q => ?_
  simp only [smul_sub]
  abel

end Bootstrap

/-! ### Theorems 3.1 and 7 -/

section Theorems

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {c p : ℝ} {e : ℕ → ℝ}
  {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ}

omit [Nonempty ι] [DecidableEq ι] in
/-- Near multipliers that are [positive](hyp:hβ), [small steps stay positive](goal). -/
theorem eventually_add_smul_pos (hβ : ∀ i, 0 < β i) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t) (R : ℝ) :
    ∀ᶠ t in atTop, ∀ h : ι → ℝ, ‖h‖ ≤ R → ∀ i, 0 < (β + e t • h) i := by
  have h1 : ∀ i, ∀ᶠ t in atTop, e t * (|R| + 1) < β i := fun i =>
    (by simpa using he.mul_const (|R| + 1) :
      Tendsto (fun t => e t * (|R| + 1)) atTop (𝓝 0)).eventually_lt_const (hβ i)
  filter_upwards [eventually_all.mpr h1, he0] with t h2 h3 h hh i
  have h4 : |h i| ≤ |R| + 1 := (norm_le_pi_norm h i).trans (hh.trans (by linarith [le_abs_self R]))
  have h5 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h4) h3.le
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [h2 i]

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (he : Tendsto e atTop (𝓝 0)) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
  (hbm : ∀ t, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t))

include hθ hv hb hc hQ hQp hp he het hbm

/-- **Theorem 3.1.** Let [all buyers exhaust their budgets](hyp:hI), [`ε → 0`](hyp:he), and [`√t ε →
∞`](hyp:het). If [`β^b` minimizes the dual objective with weights `1 + ε √t (W - 1)` over `(0, 1]ⁿ`,
up to an error `o_p(ε²)`](hyp:hsol), then [`ε⁻¹ (β^b - β^γ)` converges to `c J_FPPE`, conditionally
on the data](goal). The weights may be negative, and the objective need not be convex. -/
theorem numerical_pacing (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x')
    (hI : ∀ i, meanLeftover μ v b β x i = 0)
    (hsol : SolvesNumerical P Q v θ b e positiveBox βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawFPPE μ v b β x).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hA : leftoverBuyers μ v b β x = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hi.2.ne' (hI i)
  have hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i := fun i => by
    have h1 := (h.hasFDerivAt_dualObjective hv hb (hc.differentiableAt (by norm_num))).unique
      (hasFDerivAt_dualObjective (b := b) hv hβ hc)
    have h2 := congrArg (fun L => L (Pi.single i 1)) h1
    simp only [dotCLM_apply, hI, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true, neg_zero] at h2
    linarith
  rw [limitLawFPPE, hA]
  refine condLawTendsto_numerical hθ hv hb hβ hc hJ hQ he het hQp hp
    (h.boundedInProbability hθ hv hb h') (fun y hy i => (hy i).1)
    (fun i => ⟨hβ i, h.beta_le_one i⟩) (fun y hy i hi => by rw [hi.1]; exact (hy i).2)
    (fun R => ?_) hbm hsol
  have he0 := eventually_pos_of_sqrt het
  -- unpaced buyers cannot move up; paced buyers have room
  have h1 : ∀ i, β i < 1 → ∀ᶠ t in atTop, e t * (|R| + 1) < 1 - β i := fun i hi =>
    (by simpa using he.mul_const (|R| + 1) :
      Tendsto (fun t => e t * (|R| + 1)) atTop (𝓝 0)).eventually_lt_const (by linarith)
  have h2 : ∀ᶠ t in atTop, ∀ i, β i < 1 → e t * (|R| + 1) < 1 - β i :=
    eventually_all.mpr fun i => by
      by_cases hi : β i < 1
      · exact (h1 i hi).mono fun t ht _ => ht
      · exact .of_forall fun t ht => absurd ht hi
  filter_upwards [eventually_add_smul_pos hβ he he0 R, h2, he0] with t k1 k2 k3 z hz hzR i
  refine ⟨k1 z hzR i, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases (h.beta_le_one i).eq_or_lt with hi | hi
  · have := mul_nonpos_of_nonneg_of_nonpos k3.le (hz.2 i ⟨hi, hI i⟩)
    linarith
  · have h4 : z i ≤ |R| + 1 :=
      (le_abs_self _).trans ((norm_le_pi_norm z i).trans (hzR.trans (by linarith [le_abs_self R])))
    have := mul_le_mul_of_nonneg_left h4 k3.le
    linarith [k2 i hi]

/-- **Theorem 7.** In a linear Fisher market let [`ε → 0`](hyp:he) and [`√t ε → ∞`](hyp:het). If
[`β^b` minimizes the dual objective with weights `1 + ε √t (W - 1)` over positive multipliers, up to
an error `o_p(ε²)`](hyp:hsol), then [`ε⁻¹ (β^b - β^γ)` converges to `c J_LFM`, conditionally on the
data](goal). The weights may be negative, and the objective need not be convex. -/
theorem numerical_fisher (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')
    (hsol : SolvesNumerical P Q v θ b e positiveOrthant βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos
  have hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i := fun i => by
    rw [(h.isMeanSubgradient hv hβ).integral_topBidGrad hv hβ hc, h.utility_eq_div i]
  rw [limitLawLFM_eq hv hb hβ hc]
  exact condLawTendsto_numerical hθ hv hb hβ hc hJ hQ he het hQp hp
    (h.boundedInProbability hθ hv hb h') (fun y hy => hy) hβ
    (fun y _ i hi => absurd hi (Set.notMem_empty i))
    (fun R => (eventually_add_smul_pos hβ he (eventually_pos_of_sqrt het) R).mono
      fun t ht z _ hz => ht z hz) hbm hsol

end Theorems

/-! ### A market with one buyer -/

/-- The [mean value under the weights of the numerical bootstrap](goal), for one buyer with values
`2 u`. -/
noncomputable def rampNumericalMean (e : ℝ) {t : ℕ} (s : ℕ → ℝ) (W : Fin t → ℝ) : ℝ :=
  weightedMean (rampValue ()) s (numericalWeights e W)

theorem measurable_rampNumericalMean (e : ℝ) {t : ℕ} (s : ℕ → ℝ) :
    Measurable fun W : Fin t → ℝ => rampNumericalMean e s W := by
  have h1 : Measurable fun W : Fin t → ℝ => numericalWeights e W :=
    Measurable.of_eval fun τ => by unfold numericalWeights; fun_prop
  exact ((measurable_weightedMean (isBoundedValuation_rampValue.measurable ()) t).comp
    measurable_prodMk_left).comp h1

theorem weightedDual_ramp {t : ℕ} (e : ℝ) (s : ℕ → ℝ) (W : Fin t → ℝ) (y : Unit → ℝ) :
    weightedDual (numericalWeights e W) (sampleValue rampValue (firstItems s t)) (fun _ => 1) y =
      y () * rampNumericalMean e s W - Real.log (y ()) := by
  have h : ∀ τ : Fin t, numericalWeights e W τ * (y () * rampValue () (s τ)) =
    y () * (numericalWeights e W τ * rampValue () (s τ)) := fun τ => by ring
  rw [weightedDual, rampNumericalMean]
  simp only [oneBuyer_topBid, sampleValue, firstItems, weightedMean, univ_unique,
    sum_singleton, one_mul, h, ← mul_sum]
  ring_nf

/-- **Theorems 3.1 and 7 in a market with one buyer.** The buyer has value `2 u` for `u` uniform on
`[0, 1]` and budget `1`, which is the degenerate case of the pacing problem. With multinomial
weights and `ε = t^(-1/5)`, let `A` be the mean value under the weights `1 + ε √t (W - 1)`. The
exact minimizer over `(0, 1]` is `1 / max(A, 1)`, and that over the positive half-line is `1 / A`
when `A > 0`. [The laws of `ε⁻¹ (β^b - β^γ)` given the data converge to the law of `min(-Z, 0)` for
the first and of `-Z` for the second, with `Z` normal with variance `1/3`](goal). -/
theorem oneBuyer_numerical_witness :
    (∃ β' x', IsPacingSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
      CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => ((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ •
        ((fun _ => (max (rampNumericalMean ((t : ℝ) ^ (-(1 / 5) : ℝ)) s W) 1)⁻¹) - β' t s))
        ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => min (-z) 0)) ∧
    ∃ β' x', IsFisherSequence unitItems rampValue (fun _ => 1) (fun τ s => s τ) β' x' ∧
      CondLawTendsto unitItems multinomialWeights (fun (t : ℕ) s W => ((t : ℝ) ^ (-(1 / 5) : ℝ))⁻¹ •
        ((fun _ => (rampNumericalMean ((t : ℝ) ^ (-(1 / 5) : ℝ)) s W)⁻¹) - β' t s))
        ((gaussianReal 0 (1 / 3 : ℝ).toNNReal).map fun z (_ : Unit) => -(1 * z)) := by
  have hv := isBoundedValuation_rampValue
  have hb : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have hθ := isIIDSample_infinitePi (μ := unitSupply)
  have := hθ.isProbabilityMeasure
  obtain ⟨hQ, hQp⟩ := isExchangeableWeights_multinomial
  have hL := rampMarket_isLimitLFM one_pos
  have hF : IsLimitFPPE unitSupply rampValue (fun _ => 1) 1 (fun _ _ => 1) :=
    hL.isLimitFPPE fun _ => le_rfl
  obtain ⟨h1, h2, h3, -⟩ := fifthStep_conditions
  set e : ℕ → ℝ := fun t => (t : ℝ) ^ (-(1 / 5) : ℝ) with he
  have hc := contDiffAt_oneBuyer (μ := unitSupply) rampValue 1 2
  have hr : TendstoInMeasure (jointLaw unitItems multinomialWeights) (fun t _ =>
      (e t ^ 2)⁻¹ * (0 : ℝ)) atTop fun _ => 0 := by
    simp only [mul_zero]; exact MeasureTheory.tendstoInMeasure_const _
  -- for a positive mean, `1 / A` minimizes over the half-line
  have hlog : ∀ {A y : ℝ}, 0 < A → 0 < y → A⁻¹ * A - Real.log A⁻¹ ≤ y * A - Real.log y :=
    fun {A y} hA hy => by
    have h4 := Real.log_le_sub_one_of_pos (mul_pos hy hA)
    rw [Real.log_mul hy.ne' hA.ne'] at h4
    rw [inv_mul_cancel₀ hA.ne', Real.log_inv]
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨β', x', h'⟩ := exists_isPacingSequence_of hv hb unitItems fun τ s => s τ
    refine ⟨β', x', h', ?_⟩
    have key := numerical_pacing (e := e)
      (βb := fun t s W _ => (max (rampNumericalMean (e t) s W) 1)⁻¹) hθ hv hb hc hQ hQp
      (by norm_num) h1 h3 (fun t => .of_forall fun s => (Measurable.of_eval fun _ =>
        ((measurable_rampNumericalMean (e t) s).max measurable_const).inv).aemeasurable) hF h'
      (fun i => sub_eq_zero.mpr (hL.spend_eq i).symm)
      ⟨fun _ _ _ => 0, hr, tendsto_const_nhds.congr fun t => ?_⟩
    · simpa only [one_smul, Measure.map_id', limitLawFPPE_degenerate] using key
    rw [eq_comm, ← nonpos_iff_eq_zero, ← measure_empty (μ := jointLaw unitItems
      multinomialWeights)]
    refine measure_mono fun q hq => hq ⟨fun _ => ⟨by positivity,
      inv_le_one_of_one_le₀ (le_max_right _ _)⟩, fun y hy => ?_⟩
    rw [add_zero]
    refine (weightedDual_ramp _ _ _ _).trans_le (le_of_le_of_eq ?_ (weightedDual_ramp _ _ _ _).symm)
    beta_reduce
    set A := rampNumericalMean (e t) q.1 (q.2 t)
    have h4 := hlog (A := max A 1) (by positivity) (hy ()).1
    have h5 : (max A 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
    rcases le_total 1 A with h6 | h6
    · rw [max_eq_left h6] at h4 ⊢
      exact h4
    · rw [max_eq_right h6] at h4 ⊢
      have h7 := mul_nonneg (sub_nonneg.mpr (hy ()).2) (sub_nonneg.mpr h6)
      simp only [inv_one, one_mul, mul_one] at h4 ⊢
      linarith
  · obtain ⟨-, h', -, -⟩ := oneBuyer_limit_witness
    refine ⟨_, _, h', ?_⟩
    have key := numerical_fisher (e := e) (βb := fun t s W _ => (rampNumericalMean (e t) s W)⁻¹) hθ
      hv hb (contDiffAt_oneBuyer (μ := unitSupply) rampValue (fun _ => 1) 2) hQ hQp
      (by norm_num) h1 h3 (fun t => .of_forall fun s => (Measurable.of_eval fun _ =>
        (measurable_rampNumericalMean (e t) s).inv).aemeasurable) hL h'
      ⟨fun _ _ _ => 0, hr, ?_⟩
    · simpa only [one_smul, Measure.map_id', limitLawLFM_ramp one_pos] using key
    -- the mean value under the weights tends to one
    have h4 := tendstoInMeasure_iff_dist.mp
      ((boundedInProbability_numericalGrad (β := 1) hθ hv hQ h3
      hQp (by norm_num)).tendstoInMeasure_smul h1) 1 one_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h2, eventually_gt_atTop 0] with t h5 h6
    refine measure_mono fun q hq => ?_
    by_contra hcon
    rw [Set.mem_ofPred_eq, not_le, dist_zero_right] at hcon
    have h7 := (abs_lt.mp ((norm_le_pi_norm _ ()).trans_lt hcon)).1
    have hg : ∀ w : Unit → ℝ, topBidGrad 1 w () = w () := fun w => by simp [topBidGrad]
    have hm : ∫ ξ, topBidGrad 1 (rampValue · ξ) () ∂unitSupply = 1 :=
      (((hL.isMeanSubgradient hv hL.beta_pos).integral_topBidGrad hv hL.beta_pos
        (contDiffAt_oneBuyer (μ := unitSupply) rampValue (fun _ => 1) 2) ()).trans
          (hL.utility_eq_div ())).trans (div_one 1)
    simp only [hg] at hm
    have h8 : e t * numericalGrad unitSupply rampValue 1 (e t) (q.2 t) (firstItems q.1 t) () =
        rampNumericalMean (e t) q.1 (q.2 t) - 1 := by
      have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr h6
      have hq : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
      have hq0 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht').ne'
      have k1 : ∀ τ : Fin t, numericalWeights (e t) (q.2 t) τ * rampValue () (q.1 τ) =
          rampValue () (q.1 τ) + e t * √(t : ℝ) * ((q.2 t τ - 1) * rampValue () (q.1 τ)) :=
        fun τ => by rw [numericalWeights]; ring
      simp only [numericalGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaledGrad, hg, hm,
        weightedSum, avgGrad, rampNumericalMean, weightedMean, k1,
        sum_add_distrib, ← mul_sum, firstItems]
      generalize √(t : ℝ) = u at hq hq0
      have h9 : e t ≠ 0 := h5.ne'
      generalize e t = a at h9 ⊢
      rw [← hq]
      field_simp
      ring
    have h9 : -1 < rampNumericalMean (e t) q.1 (q.2 t) - 1 := h8 ▸ h7
    have hA : 0 < rampNumericalMean (e t) q.1 (q.2 t) := by linarith
    refine hq ⟨fun _ => inv_pos.mpr hA, fun y hy => ?_⟩
    rw [add_zero]
    exact (weightedDual_ramp _ _ _ _).trans_le (le_of_le_of_eq (hlog hA (hy ()))
      (weightedDual_ramp _ _ _ _).symm)

end ExperimentLib.LiaoKroerBootstrap
