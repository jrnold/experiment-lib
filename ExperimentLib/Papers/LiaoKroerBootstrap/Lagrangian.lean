module

public import ExperimentLib.Economics.Market.HessianRate
public import ExperimentLib.Economics.Market.WeightedExpansion
public import ExperimentLib.Papers.LiaoKroerBootstrap.Proximal
public import ExperimentLib.Statistics.Asymptotics.QuadraticValue
public import ExperimentLib.Statistics.Resampling.QuantileCoverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Theorems 6 and 10 and Claim 4 of Liao and Kroer: inverting a Lagrangian statistic

The statistic `T^γ(β, δ)` compares the sample Lagrangian at `β` with its minimum over a ball of
radius `κ / √t`. The bootstrap statistic `T^b` is minus the minimum of the rescaled proximal
objective over the orthant. Both limits are values of the same random quadratic program, over the
ball and over the whole space, so the bootstrap law is stochastically larger, and its quantile gives
a confidence region that needs no assumption on degenerate buyers.

## Main definitions

* `lagrangian`, `lagrangianStat`, `bootStat`, `confRegion`: the objects of Section 4.4.
* `processPath`: the bootstrap process `X_t` of Claim 4 as an element of `C(K, ℝ)`.

## Main results

* `condLawTendsto_process` (Claim 4), with `process_pacing` and `process_fisher` for the equilibrium
  multipliers.
* `tendstoInDistribution_lagrangianStat`, `condLawTendsto_bootStat`, `quadValue_dominates`,
  `quadValue_top` (Theorem 10).
* `coverage_confRegion` (Theorem 6), and `coverage_confRegion_numerical`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Theorems 6 and 10 and Claim 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix ENNReal

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

section Definitions

variable {ι Θ : Type*} [Fintype ι]

/-- The [Euclidean ball of radius `κ` in `[0, ∞]`](goal); the whole space for `κ = ∞`. -/
def kappaBall (κ : ℝ≥0∞) : Set (ι → ℝ) := {h | ENNReal.ofReal √(h ⬝ᵥ h) ≤ κ}

theorem zero_mem_kappaBall (κ : ℝ≥0∞) : (0 : ι → ℝ) ∈ kappaBall κ := by simp [kappaBall]

theorem kappaBall_top : kappaBall (ι := ι) ∞ = Set.univ := by simp [kappaBall]

/-- The [value of the rescaled proximal objective](goal), `T^b = - inf (ε G · (y - β') + (1/2) (y -
β') · M (y - β')) / ε²` over the nonnegative orthant. -/
noncomputable def bootStat (M : Matrix ι ι ℝ) (G : ι → ℝ) (e : ℝ) (β' : ι → ℝ) : ℝ :=
  -sInf ((fun y => proxObjective M G e β' y / e ^ 2) '' closedOrthant)

variable [Nonempty ι]

/-- The [sample Lagrangian `L_t(β, δ) = H_t(β) - δ · (1 - β)`](goal). -/
noncomputable def lagrangian (v : ι → Θ → ℝ) (b : ι → ℝ) {t : ℕ} (s : Fin t → Θ) (β δ : ι → ℝ) :
    ℝ :=
  dualObjective (sampleSupply t) (sampleValue v s) b β - ∑ i, δ i * (1 - β i)

/-- The [statistic `T^γ(β, δ) = - inf t (L_t(β', δ) - L_t(β, δ))`](goal), over the `β'` with
positive coordinates in the ball around `β` with radius `κ / √t`. Where the values are unbounded
below, `sInf` is zero by convention; this has vanishing probability at the equilibrium. -/
noncomputable def lagrangianStat (v : ι → Θ → ℝ) (b : ι → ℝ) (κ : ℝ≥0∞) {t : ℕ} (s : Fin t → Θ)
    (β δ : ι → ℝ) : ℝ :=
  -sInf ((fun y => t * (lagrangian v b s y δ - lagrangian v b s β δ)) ''
    {y | (∀ i, 0 < y i) ∧ √(t : ℝ) • (y - β) ∈ kappaBall κ})

/-- The [confidence region `C^γ(c)`](goal): pairs `(β, δ)` with `T^γ(β, δ) ≤ c` that satisfy the
constraints of the limit market. -/
def confRegion (v : ι → Θ → ℝ) (b : ι → ℝ) (κ : ℝ≥0∞) {t : ℕ} (s : Fin t → Θ) (c : ℝ) :
    Set ((ι → ℝ) × (ι → ℝ)) :=
  {q | lagrangianStat v b κ s q.1 q.2 ≤ c ∧ ∑ i, (1 - q.1 i) * q.2 i = 0 ∧
    ∀ i, (0 ≤ q.1 i ∧ q.1 i ≤ 1) ∧ 0 ≤ q.2 i ∧ q.2 i ≤ b i}

end Definitions

/-! ### The statistic at the equilibrium -/

section Statistic

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ] [MeasurableSpace Ω]
  {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β δ : ι → ℝ} {x : ι → Θ → ℝ}
  {θ : ℕ → Ω → Θ}

/-- The [Lagrangian on the scale `1 / √t`](goal), `t (L_t(β + h / √t, δ) - L_t(β, δ))`. -/
noncomputable def localLagrangian (v : ι → Θ → ℝ) (b β δ : ι → ℝ) {t : ℕ} (s : Fin t → Θ)
    (h : ι → ℝ) : ℝ :=
  t * (lagrangian v b s (β + (√(t : ℝ))⁻¹ • h) δ - lagrangian v b s β δ)

omit [MeasurableSpace Θ] in
theorem localLagrangian_eq_weightedLocal {t : ℕ} (s : Fin t → Θ) (h : ι → ℝ) :
    localLagrangian v b β δ s h =
      weightedLocal v b β (fun _ => 1) s h + t * ((√(t : ℝ))⁻¹ * ∑ i, δ i * h i) := by
  have h1 : ∑ i, δ i * (1 - (β + (√(t : ℝ))⁻¹ • h) i) =
      ∑ i, δ i * (1 - β i) - (√(t : ℝ))⁻¹ * ∑ i, δ i * h i := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [localLagrangian, lagrangian, weightedLocal, weightedDual_one, h1]
  ring

/-- If [the mean gradient of the highest bid is `b / β - δ`](hyp:hJ), [the linear term of the
Lagrangian is the centered gradient](goal). -/
theorem localLagrangian_eq (hJ : ∀ i, ∫ ξ, topBidGrad β (v · ξ) i ∂μ = b i / β i - δ i) {t : ℕ}
    (ht : 0 < t) (s : Fin t → Θ) (h : ι → ℝ) : localLagrangian v b β δ s h =
      localDual (sampleSupply t) (sampleValue v s) b β (√(t : ℝ))⁻¹ h +
        ∑ i, scaledGrad μ v β s i * h i := by
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsq : 0 < √(t : ℝ) := Real.sqrt_pos.mpr ht'
  have hsq2 : √(t : ℝ) * √(t : ℝ) = t := Real.mul_self_sqrt ht'.le
  have k1 : ((√(t : ℝ))⁻¹ ^ 2)⁻¹ = t := by rw [inv_pow, inv_inv, sq, hsq2]
  have k2 : t * ∑ i, ((∫ τ, topBidGrad β (sampleValue v s · τ) i ∂(sampleSupply t)) - b i / β i) *
      ((√(t : ℝ))⁻¹ * h i) = ∑ i, scaledGrad μ v β s i * h i -
        t * ((√(t : ℝ))⁻¹ * ∑ i, δ i * h i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_sampleSupply]
    simp only [scaledGrad, Pi.smul_apply, smul_eq_mul, avgGrad, sampleValue, hJ i]
    have k3 : (t : ℝ) * (√(t : ℝ))⁻¹ = √(t : ℝ) := by
      field_simp; exact (Real.sq_sqrt ht'.le).symm
    linear_combination
      (((t : ℝ)⁻¹ * ∑ τ, topBidGrad β (v · (s τ)) i - b i / β i + δ i) * h i) * k3
  rw [localLagrangian_eq_weightedLocal, localDual, k1, mul_sub, k2, weightedLocal, weightedDual_one,
    weightedDual_one]
  ring

omit [MeasurableSpace Θ] in
/-- [A point with positive multipliers](hyp:hy) and [a nonpositive value](hyp:h) has [nonpositive
values on the segment to the origin](goal). -/
theorem localLagrangian_smul_nonpos (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) {t : ℕ}
    (s : Fin t → Θ) {y : ι → ℝ} (hy : ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • y) i)
    (h : localLagrangian v b β δ s y ≤ 0) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    localLagrangian v b β δ s (a • y) ≤ 0 := by
  have h1 := weightedLocal_smul_le_mul (v := v) (w := fun _ => 1) (fun _ => zero_le_one) hb hβ s hy
    a ha ha1
  have h2 : ∑ i, δ i * (a • y) i = a * ∑ i, δ i * y i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [localLagrangian_eq_weightedLocal] at h ⊢
  rw [h2]
  have h3 := mul_nonpos_of_nonneg_of_nonpos ha h
  linarith

omit [MeasurableSpace Θ] in
/-- [The statistic in the local coordinates](goal). -/
theorem lagrangianStat_eq (κ : ℝ≥0∞) {t : ℕ} (ht : 0 < t) (s : Fin t → Θ) :
    lagrangianStat v b κ s β δ = -sInf (localLagrangian v b β δ s ''
      {h | h ∈ kappaBall κ ∧ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • h) i}) := by
  have hsq : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  rw [lagrangianStat]
  congr 2
  ext r
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have h3 : β + (√(t : ℝ))⁻¹ • √(t : ℝ) • (y - β) = y := by
      rw [smul_smul, inv_mul_cancel₀ hsq, one_smul, add_sub_cancel]
    exact ⟨√(t : ℝ) • (y - β), ⟨h2, by rwa [h3]⟩, by simp only [localLagrangian, h3]⟩
  · rintro ⟨h, ⟨h1, h2⟩, rfl⟩
    refine ⟨β + (√(t : ℝ))⁻¹ • h, ⟨h2, ?_⟩, rfl⟩
    rwa [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hsq, one_smul]

/-- [The statistic is a measurable function of the sample](goal). -/
theorem measurable_lagrangianStat (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (κ : ℝ≥0∞) (t : ℕ) :
    Measurable fun ω => lagrangianStat v b κ (firstItems (θ · ω) t) β δ := by
  have h1 : ∀ y : ι → ℝ, Measurable fun ω => lagrangian v b (firstItems (θ · ω) t) y δ := by
    intro y
    have h2 : ∀ τ : Fin t, Measurable fun ω => topBid y (v · (θ τ ω)) := fun τ =>
      (measurable_topBid hv y).comp (hθ.measurable τ)
    simp only [lagrangian, dualObjective, meanTopBid, integral_sampleSupply, sampleValue,
      firstItems]
    exact (((Finset.measurable_fun_sum _ fun τ _ => h2 τ).const_mul _).sub_const _).sub_const _
  refine (measurable_sInf_image (fun y _ => ((h1 y).sub (h1 β)).const_mul _) fun ω => ?_).neg
  have h3 : Continuous (meanTopBid (sampleSupply t) (sampleValue v (firstItems (θ · ω) t))) :=
    continuousOn_univ.mp ((convexOn_meanTopBid (hv.sample _)).continuousOn isOpen_univ)
  have h4 : ContinuousOn (fun y : ι → ℝ => ∑ i, b i * Real.log (y i))
      {y | (∀ i, 0 < y i) ∧ √(t : ℝ) • (y - β) ∈ kappaBall κ} :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((continuous_apply i).continuousOn.log fun y hy => (hy.1 i).ne')
  have h5 : Continuous fun y : ι → ℝ => ∑ i, δ i * (1 - y i) := by fun_prop
  exact continuousOn_const.mul (((h3.continuousOn.sub h4).sub h5.continuousOn).sub
    continuousOn_const)

variable [DecidableEq ι]

/-- **The statistic follows a quadratic program.** At the multipliers and leftover budgets of [the
limit FPPE](hyp:h) with [a smooth objective](hyp:hc), [`T^γ(β, δ)` differs from the value over the
ball of the quadratic program with linear term `√t (P_t - P) ∇F(·, β)` by a term that tends to zero
in probability](goal). -/
theorem tendstoInMeasure_lagrangianStat_sub (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (κ : ℝ≥0∞) :
    TendstoInMeasure P (fun (t : ℕ) ω => lagrangianStat v b κ (firstItems (θ · ω) t) β
        (meanLeftover μ v b β x) - quadValue (hessianMatrix μ v b β) (kappaBall κ)
          (scaledGrad μ v β (firstItems (θ · ω) t))) atTop fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have he : Tendsto (fun t : ℕ => (√(t : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have he0 : ∀ᶠ t : ℕ in atTop, 0 < (√(t : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  have hea : ∀ᶠ t : ℕ in atTop, (1 : ℝ) ≤ t * (√(t : ℝ))⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [inv_pow, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne']
  have key := tendstoInMeasure_neg_sInf_sub (R := P) (B := kappaBall κ)
    (G := fun t ω => scaledGrad μ v β (firstItems (θ · ω) t))
    (Z := fun t ω => localLagrangian v b β (meanLeftover μ v b β x) (firstItems (θ · ω) t))
    (D := fun t _ => {h | h ∈ kappaBall κ ∧ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • h) i}) hH
    (boundedInProbability_scaledGrad hθ hv) (fun z hz => ?_) (fun t ω => ?_) ?_
    (zero_mem_kappaBall κ) (fun t _ h hh => hh.1) fun ρ => ?_
  · refine key.congr' ?_ (.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact .of_forall fun ω => by beta_reduce; rw [lagrangianStat_eq κ ht]
  · refine (tendstoInMeasure_localDual_eval (b := b) hθ hv hβ hc he he0 one_pos hea hz).congr' ?_
      (.of_forall fun _ => rfl)
    filter_upwards [eventually_gt_atTop 0] with t ht
    refine .of_forall fun ω => ?_
    beta_reduce
    rw [localLagrangian_eq (h.integral_topBidGrad hv hb hc) ht]
    simp only [coneQuad, dualHessian_eq_dotProduct, dotProduct]
    ring
  · simp [localLagrangian]
  · have h1 : ∀ t, {ω | ¬ ∀ y ∈ {h | h ∈ kappaBall κ ∧ ∀ i, 0 < (β + (√(t : ℝ))⁻¹ • h) i},
        localLagrangian v b β (meanLeftover μ v b β x) (firstItems (θ · ω) t) y ≤ 0 → ∀ s : ℝ,
          0 ≤ s → s ≤ 1 → localLagrangian v b β (meanLeftover μ v b β x)
            (firstItems (θ · ω) t) (s • y) ≤ 0} = ∅ := fun t =>
      Set.eq_empty_of_forall_notMem fun ω hω => hω fun y hy h2 s hs hs1 =>
        localLagrangian_smul_nonpos hb hβ _ hy.2 h2 hs hs1
    simp only [h1, measure_empty, tendsto_const_nhds]
  · have h1 : ∀ᶠ t : ℕ in atTop, ∀ i, (√(t : ℝ))⁻¹ * ρ < β i := eventually_all.mpr fun i => by
      have := he.mul_const ρ
      rw [zero_mul] at this
      exact this.eventually_lt_const (hβ i)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1, he0] with t k1 k2
    refine (measure_mono_null (t := ∅) (fun ω hω => (hω fun k hk hkρ => ⟨hk, fun i => ?_⟩).elim)
      measure_empty).symm
    have k3 := (abs_le.mp ((norm_le_pi_norm k i).trans hkρ)).1
    have k4 := mul_le_mul_of_nonneg_left k3 k2.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [k1 i]

/-- **Theorem 10, the statistic.** At the multipliers `β` and leftover budgets `δ` of [the limit
FPPE](hyp:h) with [a smooth objective](hyp:hc), [`T^γ(β, δ)` converges in distribution to
`- inf (G · h + (1/2) h · 𝓗 h)` over the ball of radius `κ`, with `G ~ N(0, Cov ∇F(·, β))`](goal).
Any `κ` in `[0, ∞]` is allowed, and degenerate buyers are allowed. -/
theorem tendstoInDistribution_lagrangianStat (hθ : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitFPPE μ v b β x)
    (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (κ : ℝ≥0∞) :
    have := hθ.isProbabilityMeasure
    TendstoInDistribution (fun (t : ℕ) ω => lagrangianStat v b κ (firstItems (θ · ω) t) β
        (meanLeftover μ v b β x)) atTop
      (fun g : EuclideanSpace ℝ ι => quadValue (hessianMatrix μ v b β) (kappaBall κ)
        (WithLp.ofLp g)) (fun _ => P) (multivariateGaussian 0 (limitWinCov μ v β)) := by
  intro _
  have := hθ.isProbabilityMeasure'
  have hH := matrixPosDef_hessianMatrix hv hb (h.beta_pos hb) hc
  have hcont : Continuous fun g : EuclideanSpace ℝ ι =>
      quadValue (hessianMatrix μ v b β) (kappaBall κ) (WithLp.ofLp g) :=
    (continuous_quadValue hH ⟨0, zero_mem_kappaBall κ⟩).comp (PiLp.continuous_ofLp 2 _)
  have h1 := TendstoInDistribution.continuous_comp (g := fun g : EuclideanSpace ℝ ι =>
    quadValue (hessianMatrix μ v b β) (kappaBall κ) (WithLp.ofLp g)) hcont
    (tendstoInDistribution_scaledGrad hθ hv β)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1
    (tendstoInMeasure_lagrangianStat_sub hθ hv hb h hc κ)
    fun t => (measurable_lagrangianStat hθ hv κ t).aemeasurable

end Statistic

/-! ### Dominance -/

section Dominance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H Γ : Matrix ι ι ℝ}

/-- **Theorem 10, dominance.** [The limit of `T^γ` is stochastically smaller than that of
`T^b`](goal): the value over a ball is at most the value over the whole space, for each `G`. -/
theorem quadValue_dominates (hH : H.PosDef) (κ : ℝ≥0∞) (y : ℝ) :
    multivariateGaussian 0 Γ {g | y < quadValue H (kappaBall κ) (WithLp.ofLp g)} ≤
      multivariateGaussian 0 Γ {g | y < quadValue H Set.univ (WithLp.ofLp g)} :=
  measure_mono fun g hg => by
    rw [Set.mem_ofPred_eq] at hg ⊢
    exact hg.trans_le (quadValue_mono hH ⟨0, zero_mem_kappaBall κ⟩ (Set.subset_univ _) _)

omit [DecidableEq ι] in
/-- **Theorem 10, the case `κ = ∞`.** [The two limits are equal](goal). -/
theorem quadValue_top (g : ι → ℝ) :
    quadValue H (kappaBall ∞) g = quadValue H Set.univ g := by rw [kappaBall_top]

end Dominance

/-! ### The bootstrap -/

section Bootstrap

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {c p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {M : ℕ → Ω → Matrix ι ι ℝ} {e η : ℕ → ℝ}

omit [Nonempty ι] [DecidableEq ι] in
/-- [The bootstrap statistic in the local coordinates](goal). -/
theorem bootStat_eq (M : Matrix ι ι ℝ) (G : ι → ℝ) {e : ℝ} (he : 0 < e) (β' : ι → ℝ) :
    bootStat M G e β' = -sInf (coneQuad M G '' {h | β' + e • h ∈ closedOrthant}) := by
  rw [bootStat]
  congr 2
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : β' + e • e⁻¹ • (y - β') = y := by
      rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul, add_sub_cancel]
    refine ⟨e⁻¹ • (y - β'), by rwa [Set.mem_ofPred_eq, h1], ?_⟩
    have h2 := proxObjective_add_smul M G e β' (e⁻¹ • (y - β'))
    rw [h1] at h2
    simp only [h2]
    field_simp
  · rintro ⟨h, hh, rfl⟩
    refine ⟨_, hh, ?_⟩
    simp only [proxObjective_add_smul]
    field_simp

omit [Nonempty ι] [DecidableEq ι] in
theorem measurable_bootStat (M : Matrix ι ι ℝ) (e : ℝ) (β' : ι → ℝ) :
    Measurable fun G => bootStat M G e β' := by
  refine (measurable_sInf_image (fun y _ => ?_) fun G => ?_).neg
  · simp only [proxObjective, dotProduct]; fun_prop
  · refine Continuous.continuousOn ?_
    simp only [proxObjective, dotProduct, Matrix.mulVec]; fun_prop

/-- The [process `X_t(h) = G^b · (h + d) + (1/2) (h + d) · Ĥ (h + d)` on a compact set, with
`d = (β - β^γ) / ε`](goal), as a continuous function. -/
noncomputable def processPath (K : TopologicalSpace.Compacts (ι → ℝ)) (M : Matrix ι ι ℝ)
    (G d : ι → ℝ) : C(K, ℝ) where
  toFun h := coneQuad M G (h + d)
  continuous_toFun := by
    simp only [coneQuad, dotProduct, Matrix.mulVec]; fun_prop

omit [Nonempty ι] [DecidableEq ι] in
theorem continuous_processPath (K : TopologicalSpace.Compacts (ι → ℝ)) :
    Continuous fun q : (ι → ℝ) × (ι → ι → ℝ) × (ι → ℝ) =>
      processPath K (Matrix.of q.2.1) q.1 q.2.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, processPath, ContinuousMap.coe_mk, coneQuad, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  fun_prop

variable (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
  (hβm : ∀ᶠ t in atTop, AEMeasurable (β' t) P)
  (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => hessianMatrix μ v b β i k)
  (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)

include hθ hv hc hbd hβm hg hgm hQ hQp hp

include hβ in
/-- [The bootstrap gradient is bounded in probability](goal). -/
theorem boundedInProbability_bootGrad : BoundedInProbability (jointLaw P Q) fun t q =>
    bootGrad b (β' t q.1) (g t q.1) (q.2 t) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have h1 := (condLawTendsto_bootGrad (b := b) hθ hv (ae_untied_of_contDiffAt hv hβ hc)
    (tendstoInMeasure_of_sqrt hbd) hg hgm hQ hQp hp).boundedInProbability
      ((hβm.and hgm).mono fun t ht => (WithLp.measurable_toLp 2 _).comp_aemeasurable
        (aemeasurable_bootGrad (b := b) (Q := Q) ht.1 ht.2))
  exact h1.comp_continuous (PiLp.continuous_ofLp 2 _)

include hβ hM het

/-- [The process differs from its limit form, at the bootstrap gradient, by a term that tends to
zero uniformly on compact sets](goal). -/
theorem tendstoInMeasure_processPath_sub (K : TopologicalSpace.Compacts (ι → ℝ)) :
    TendstoInMeasure (jointLaw P Q) (fun t q =>
      processPath K (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) ((e t)⁻¹ • (β - β' t q.1)) -
        processPath K (hessianMatrix μ v b β) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) 0) atTop
      fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have h3 : TendstoInMeasure (jointLaw P Q) (fun t q => ((fun i k => M t q.1 i k : ι → ι → ℝ),
      (e t)⁻¹ • (β - β' t q.1))) atTop fun _ =>
        ((fun i k => hessianMatrix μ v b β i k : ι → ι → ℝ), (0 : ι → ℝ)) := by
    refine tendstoInMeasure_jointLaw_fst (X := fun t ω => ((fun i k => M t ω i k : ι → ι → ℝ),
      (e t)⁻¹ • (β - β' t ω))) (tendstoInMeasure_prodMk (tendstoInMeasure_pi_iff.mpr fun i =>
        tendstoInMeasure_pi_iff.mpr fun k => hM i k) ?_)
    have h4 := tendstoInMeasure_comp (tendstoInMeasure_inv_smul hbd het) (g := fun y => -y)
      (by fun_prop)
    rw [neg_zero] at h4
    refine h4.congr_left fun t => .of_forall fun ω => ?_
    rw [← smul_neg, neg_sub]
  have h5 := boundedInProbability_bootGrad (b := b) hθ hv hβ hc hbd hβm hg hgm hQ hQp hp
  have h6 := h5.tendstoInMeasure_comp_sub h3 (Φ := fun q : (ι → ℝ) × (ι → ι → ℝ) × (ι → ℝ) =>
    processPath K (Matrix.of q.2.1) q.1 q.2.2) (continuous_processPath K)
  have h7 : ∀ N : Matrix ι ι ℝ, (Matrix.of fun i k => N i k) = N := fun N => rfl
  simpa only [h7] using h6

/-- **Claim 4.** For [`√t ε → ∞`](hyp:het) and [a consistent Hessian estimate](hyp:hM), [the process
`X_t` converges to `G · h + (1/2) h · 𝓗 h` conditionally on the data, as a random element of `C(K,
ℝ)` with the supremum norm, for every compact `K`](goal). Here `G ~ N(0, c² Cov ∇F(·, β))`, and `c =
1` for multinomial weights. -/
theorem condLawTendsto_process (K : TopologicalSpace.Compacts (ι → ℝ)) :
    CondLawTendsto P Q (fun t ω W => processPath K (M t ω) (bootGrad b (β' t ω) (g t ω) W)
        ((e t)⁻¹ • (β - β' t ω)))
      ((multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        processPath K (hessianMatrix μ v b β) (WithLp.ofLp g) 0) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hG := condLawTendsto_bootGrad (b := b) hθ hv (ae_untied_of_contDiffAt hv hβ hc)
    (tendstoInMeasure_of_sqrt hbd) hg hgm hQ hQp hp
  have hΦ := continuous_processPath (ι := ι) K
  have h1 : Continuous fun g : EuclideanSpace ℝ ι =>
      processPath K (hessianMatrix μ v b β) (WithLp.ofLp g) 0 :=
    hΦ.comp ((PiLp.continuous_ofLp 2 _).prodMk (continuous_const
      (y := ((fun i k => hessianMatrix μ v b β i k : ι → ι → ℝ), (0 : ι → ℝ)))))
  have h2 : ∀ (M : Matrix ι ι ℝ) (d : ι → ℝ), Continuous fun G => processPath K M G d := fun M d =>
    hΦ.comp (continuous_id.prodMk (continuous_const (y := ((fun i k => M i k : ι → ι → ℝ), d))))
  have h4 : ∀ t ω, Measurable fun W => bootGrad b (β' t ω) (g t ω) W := fun t ω =>
    measurable_bootGrad _ _ _
  have h5 := hG.comp_continuous
    (fun t => .of_forall fun ω => ((WithLp.measurable_toLp 2 _).comp (h4 t ω)).aemeasurable) h1
  refine h5.of_tendstoInMeasure_sub
    (fun t => .of_forall fun ω => ((h2 _ _).measurable.comp (h4 t ω)).aemeasurable)
    (fun t => .of_forall fun ω => ((h2 _ _).measurable.comp (h4 t ω)).aemeasurable) ?_
  exact tendstoInMeasure_processPath_sub hθ hv hβ hc hbd hβm hg hgm hQ hQp hp hM het K

include hb

/-- [The bootstrap statistic follows the quadratic program over the whole space](goal), when [the
steps tend to zero](hyp:he). -/
theorem tendstoInMeasure_bootStat_sub (he : Tendsto e atTop (𝓝 0)) :
    TendstoInMeasure (jointLaw P Q) (fun t q =>
      bootStat (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) (e t) (β' t q.1) -
        quadValue (hessianMatrix μ v b β) Set.univ (bootGrad b (β' t q.1) (g t q.1) (q.2 t))) atTop
      fun _ => 0 := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have : IsProbabilityMeasure (jointLaw P Q) := by unfold jointLaw; infer_instance
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have he0 := eventually_pos_of_sqrt het
  have key := tendstoInMeasure_neg_sInf_sub (R := jointLaw P Q) (B := Set.univ)
    (Z := fun t q => coneQuad (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)))
    (D := fun t q => {h | β' t q.1 + e t • h ∈ closedOrthant}) hH
    (boundedInProbability_bootGrad (b := b) hθ hv hβ hc hbd hβm hg hgm hQ hQp hp) (fun z hz => ?_)
    (fun t q => coneQuad_zero _) ?_ trivial (fun _ _ => Set.subset_univ _) fun ρ => ?_
  · refine key.congr' ?_ (.of_forall fun _ => rfl)
    filter_upwards [he0] with t ht
    exact .of_forall fun q => by beta_reduce; rw [bootStat_eq _ _ ht]
  · have h3 : TendstoInMeasure (jointLaw P Q) (fun t q => (fun i k => M t q.1 i k : ι → ι → ℝ))
        atTop fun _ => (fun i k => hessianMatrix μ v b β i k : ι → ι → ℝ) :=
      tendstoInMeasure_jointLaw_fst (X := fun t ω => (fun i k => M t ω i k : ι → ι → ℝ))
        (tendstoInMeasure_pi_iff.mpr fun i => tendstoInMeasure_pi_iff.mpr fun k => hM i k)
    refine (hz.tendstoInMeasure_comp_sub h3 (Φ := fun q : (ι → ℝ) × (ι → ι → ℝ) =>
      2⁻¹ * (q.1 ⬝ᵥ Matrix.of q.2 *ᵥ q.1)) ?_).congr_left fun t => .of_forall fun q => ?_
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]; fun_prop
    · simp only [coneQuad]
      rw [add_sub_add_left_eq_sub]
      rfl
  · -- the estimated Hessian is positive definite with probability tending to one
    obtain ⟨c₀, hc₀, hcurv⟩ := exists_mul_norm_sq_le hH
    set n : ℝ := (Fintype.card ι : ℝ) with hn
    have hn0 : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set r := c₀ / (2 * n ^ 2) with hr
    have hr0 : 0 < r := by positivity
    have h1 : Tendsto (fun t => P {ω | ¬ ∀ i k, |M t ω i k - hessianMatrix μ v b β i k| ≤ r}) atTop
        (𝓝 0) := by
      have h2 : TendstoInMeasure P (fun t ω => (fun i k => M t ω i k : ι → ι → ℝ))
          atTop fun _ => (fun i k => hessianMatrix μ v b β i k : ι → ι → ℝ) :=
        tendstoInMeasure_pi_iff.mpr fun i => tendstoInMeasure_pi_iff.mpr fun k => hM i k
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendstoInMeasure_iff_dist.mp h2 r hr0) (fun _ => zero_le) fun t =>
          measure_mono fun ω hω => ?_
      rw [Set.mem_ofPred_eq] at hω ⊢
      by_contra hcon
      refine hω fun i k => ?_
      have h3 := dist_le_pi_dist (fun i k => M t ω i k : ι → ι → ℝ)
        (fun i k => hessianMatrix μ v b β i k) i
      have h4 := dist_le_pi_dist (fun k => M t ω i k) (fun k => hessianMatrix μ v b β i k) k
      rw [Real.dist_eq] at h4
      exact h4.trans (h3.trans (not_le.mp hcon).le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun t => (measure_mono fun q hq => ?_).trans (jointLaw_fst_le (P := P) (Q := Q)
        {ω | ¬ ∀ i k, |M t ω i k - hessianMatrix μ v b β i k| ≤ r})
    rw [Set.mem_ofPred_eq] at hq ⊢
    refine fun hcon => hq fun y _ hy s hs hs1 => coneQuad_smul_nonpos ?_ hy hs hs1
    have h2 := (abs_le.mp (abs_coneQuad_sub_le hcon 0 y)).1
    simp only [coneQuad, zero_dotProduct, zero_add] at h2
    have h3 := hcurv y
    have h4 : n ^ 2 * r * ‖y‖ ^ 2 = c₀ / 2 * ‖y‖ ^ 2 := by rw [hr]; field_simp
    rw [← hn, h4] at h2
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_ball_orthant hβ he he0 (tendstoInMeasure_inv_smul hbd het) ρ)
      (fun _ => zero_le) fun t => (measure_mono fun q hq => ?_).trans
        (jointLaw_fst_le (P := P) (Q := Q)
          {ω | ¬ ∀ h, ‖h‖ ≤ ρ → β' t ω + e t • h ∈ closedOrthant})
    rw [Set.mem_ofPred_eq] at hq ⊢
    exact fun hcon => hq fun h _ hh => hcon h hh

/-- **Theorem 10, the bootstrap statistic.** For [`ε → 0`](hyp:he) with [`√t ε → ∞`](hyp:het) and [a
consistent Hessian estimate](hyp:hM), [`T^b` converges to `- inf (G · h + (1/2) h · 𝓗 h)` over the
whole space, conditionally on the data](goal), with `G ~ N(0, c² Cov ∇F(·, β))` and `c = 1` for
multinomial weights. -/
theorem condLawTendsto_bootStat (he : Tendsto e atTop (𝓝 0)) :
    CondLawTendsto P Q (fun t ω W => bootStat (M t ω) (bootGrad b (β' t ω) (g t ω) W) (e t)
        (β' t ω))
      ((multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        quadValue (hessianMatrix μ v b β) Set.univ (WithLp.ofLp g)) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have hcont := continuous_quadValue hH (B := Set.univ) ⟨0, trivial⟩
  exact ((condLawTendsto_bootGrad (b := b) hθ hv (ae_untied_of_contDiffAt hv hβ hc)
    (tendstoInMeasure_of_sqrt hbd) hg hgm hQ hQp hp).comp_continuous
      (fun t => .of_forall fun ω => ((WithLp.measurable_toLp 2 _).comp
        (measurable_bootGrad _ _ _)).aemeasurable)
      (hcont.comp (PiLp.continuous_ofLp 2 _))).of_tendstoInMeasure_sub
    (fun t => .of_forall fun ω => (hcont.measurable.comp
      (measurable_bootGrad _ _ _)).aemeasurable)
    (fun t => .of_forall fun ω => ((measurable_bootStat _ _ _).comp
      (measurable_bootGrad _ _ _)).aemeasurable)
    (tendstoInMeasure_bootStat_sub hθ hv hb hβ hc hbd hβm hg hgm hQ hQp hp hM het he)

end Bootstrap

/-! ### Coverage -/

section Equilibrium

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {c p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {e η : ℕ → ℝ}
  (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
  (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ t in atTop, 0 < η t)
  (hηt : Tendsto (fun t : ℕ => √(t : ℝ) * η t) atTop atTop)

include hθ hv hb hc hg hgm hQ hQp hp het hη hη0 hηt

/-- **Claim 4 at the pacing multipliers.** With [`β^γ` the multipliers of the sampled pacing
equilibria](hyp:h') and the Hessian estimated by the numerical differences `Ĥ` at `β^γ`, [the
process `X_t` converges, conditionally on the data, in `C(K, ℝ)`](goal). -/
theorem process_pacing (h : IsLimitFPPE μ v b β x) (h' : IsPacingSequence P v b θ β' x')
    (K : TopologicalSpace.Compacts (ι → ℝ)) :
    CondLawTendsto P Q (fun t ω W => processPath K
        (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t)) (bootGrad b (β' t ω) (g t ω) W)
          ((e t)⁻¹ • (β - β' t ω)))
      ((multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        processPath K (hessianMatrix μ v b β) (WithLp.ofLp g) 0) :=
  condLawTendsto_process hθ hv (h.beta_pos hb) hc (h.boundedInProbability hθ hv hb h')
    ((eventually_ne_atTop 0).mono fun _ ht => h'.aemeasurable hθ hv hb ht) hg hgm hQ hQp hp
    (h.tendstoInMeasure_hessianHat hθ hv hb hc h' hη hη0 hηt) het K

/-- **Claim 4 at the Fisher multipliers.** With [`β^γ` the multipliers of the sampled Fisher market
equilibria](hyp:h') and the Hessian estimated by the numerical differences `Ĥ` at `β^γ`, [the
process `X_t` converges, conditionally on the data, in `C(K, ℝ)`](goal). -/
theorem process_fisher (h : IsLimitLFM μ v b β x) (h' : IsFisherSequence P v b θ β' x')
    (hβm : ∀ᶠ t in atTop, AEMeasurable (β' t) P) (K : TopologicalSpace.Compacts (ι → ℝ)) :
    CondLawTendsto P Q (fun t ω W => processPath K
        (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t)) (bootGrad b (β' t ω) (g t ω) W)
          ((e t)⁻¹ • (β - β' t ω)))
      ((multivariateGaussian 0 (c ^ 2 • limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        processPath K (hessianMatrix μ v b β) (WithLp.ofLp g) 0) :=
  condLawTendsto_process hθ hv h.beta_pos hc (h.boundedInProbability hθ hv hb h') hβm hg hgm hQ hQp
    hp (tendstoInMeasure_hessianHat hθ hv h.beta_pos hc (h.boundedInProbability hθ hv hb h') hη hη0
      hηt) het K

end Equilibrium

section Coverage

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {M : ℕ → Ω → Matrix ι ι ℝ} {e η : ℕ → ℝ}
  (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (h' : IsPacingSequence P v b θ β' x')
  (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
  (hQ : IsExchangeableWeights Q 1) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (he : Tendsto e atTop (𝓝 0)) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)

include hθ hv hb h hc h' hg hgm hQ hQp hp he het

/-- **Theorem 6.** Let [`ε → 0`](hyp:he), [`√t ε → ∞`](hyp:het), and let [the Hessian estimate be
consistent](hyp:hM). For [`0 < α < 1`](hyp:hα,hα1), let [the distribution function of the limit
`T^∞` of `T^γ(β, δ)` be continuous at its `(1 - α)`-quantile](hyp:hcont). With the threshold the `(1
- α)`-quantile of `T^b` given the data, [the confidence region contains the limit multipliers and
leftover budgets with limiting probability at least `1 - α`](goal). The weights have limiting
variance [`c = 1`](hyp:hQ), as multinomial weights do. Degenerate buyers are allowed. -/
theorem coverage_confRegion (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop
      fun _ => hessianMatrix μ v b β i k) (κ : ℝ≥0∞) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hcont : ContinuousAt (cdf ((multivariateGaussian 0 (limitWinCov μ v β)).map
      fun g : EuclideanSpace ℝ ι => quadValue (hessianMatrix μ v b β) (kappaBall κ)
        (WithLp.ofLp g)))
      (((multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        quadValue (hessianMatrix μ v b β) (kappaBall κ) (WithLp.ofLp g)).quantile (1 - α))) :
    ENNReal.ofReal (1 - α) ≤ liminf (fun t => P {ω | (β, meanLeftover μ v b β x) ∈
      confRegion v b κ (firstItems (θ · ω) t) (((Q t).map fun W => bootStat (M t ω)
        (bootGrad b (β' t ω) (g t ω) W) (e t) (β' t ω)).quantile (1 - α))}) atTop := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hβ := h.beta_pos hb
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  have hmeas : ∀ B : Set (ι → ℝ), B.Nonempty → Measurable fun g : EuclideanSpace ℝ ι =>
      quadValue (hessianMatrix μ v b β) B (WithLp.ofLp g) := fun B hB =>
    ((continuous_quadValue hH hB).comp (PiLp.continuous_ofLp 2 _)).measurable
  have h1 := condLawTendsto_bootStat hθ hv hb hβ hc (h.boundedInProbability hθ hv hb h')
    ((eventually_ne_atTop 0).mono fun t ht => h'.aemeasurable hθ hv hb ht) hg hgm hQ hQp hp hM het
    he
  rw [one_pow, one_smul] at h1
  have : IsProbabilityMeasure ((multivariateGaussian 0 (limitWinCov μ v β)).map
      fun g : EuclideanSpace ℝ ι => quadValue (hessianMatrix μ v b β) Set.univ (WithLp.ofLp g)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas _ ⟨0, trivial⟩).aemeasurable).mpr inferInstance
  refine (le_liminf_prob_le_quantile (tendstoInDistribution_lagrangianStat hθ hv hb h hc κ) h1
    (fun t => .of_forall fun ω => ((measurable_bootStat _ _ _).comp
      (measurable_bootGrad _ _ _)).aemeasurable) (fun y => ?_) (sub_pos.mpr hα1)
    (by linarith) hcont).trans (liminf_le_liminf (.of_forall fun t => measure_mono fun ω hω => ?_))
  · rw [Measure.map_apply (hmeas _ ⟨0, trivial⟩) measurableSet_Iic,
      Measure.map_apply (hmeas _ ⟨0, zero_mem_kappaBall κ⟩) measurableSet_Iic]
    exact measure_mono fun g hg => (quadValue_mono hH ⟨0, zero_mem_kappaBall κ⟩
      (Set.subset_univ _) _).trans hg
  · refine ⟨hω, sum_eq_zero fun i _ => ?_, fun i => ⟨⟨(hβ i).le, h.beta_le_one i⟩,
      (h.leftover i).1, ?_⟩⟩
    · dsimp only
      rcases (h.beta_le_one i).lt_or_eq with h2 | h2
      · rw [(h.leftover i).2 h2, mul_zero]
      · rw [h2, sub_self, zero_mul]
    · refine sub_le_self _ (integral_nonneg_of_ae ?_)
      filter_upwards [h.x_nonneg i] with ξ hξ
      exact mul_nonneg hξ (topBid_nonneg (fun k => (hβ k).le) fun k => hv.nonneg k ξ)

/-- **Theorem 6 with the numerical Hessian.** With [differencing steps `η → 0` and `√t η →
∞`](hyp:hη,hη0,hηt) the paper's estimate `Ĥ` is consistent, so [the confidence region that uses it
has limiting coverage at least `1 - α`](goal). -/
theorem coverage_confRegion_numerical (hη : Tendsto η atTop (𝓝 0))
    (hη0 : ∀ᶠ t in atTop, 0 < η t)
    (hηt : Tendsto (fun t : ℕ => √(t : ℝ) * η t) atTop atTop) (κ : ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hcont : ContinuousAt (cdf ((multivariateGaussian 0 (limitWinCov μ v β)).map
      fun g : EuclideanSpace ℝ ι => quadValue (hessianMatrix μ v b β) (kappaBall κ)
        (WithLp.ofLp g)))
      (((multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        quadValue (hessianMatrix μ v b β) (kappaBall κ) (WithLp.ofLp g)).quantile (1 - α))) :
    ENNReal.ofReal (1 - α) ≤ liminf (fun t => P {ω | (β, meanLeftover μ v b β x) ∈
      confRegion v b κ (firstItems (θ · ω) t) (((Q t).map fun W => bootStat
        (hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t))
        (bootGrad b (β' t ω) (g t ω) W) (e t) (β' t ω)).quantile (1 - α))}) atTop :=
  coverage_confRegion hθ hv hb h hc h' hg hgm hQ hQp hp he het
    (h.tendstoInMeasure_hessianHat hθ hv hb hc h' hη hη0 hηt) κ hα hα1 hcont

end Coverage

end ExperimentLib.LiaoKroerBootstrap
