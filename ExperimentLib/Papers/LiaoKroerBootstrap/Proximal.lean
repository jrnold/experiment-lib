module

public import ExperimentLib.Economics.Market.ConstrainedLimit
public import ExperimentLib.Economics.Market.FisherExpansion
public import ExperimentLib.Economics.Market.MarketCovariance
public import ExperimentLib.Economics.Market.VarianceEstimation
public import ExperimentLib.Papers.LiaoKroerBootstrap.Setting
public import ExperimentLib.Statistics.Resampling.ProximalBootstrap
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Theorems 3.2, 4, and 8 of Liao and Kroer: the proximal bootstrap

The proximal bootstrap minimizes `ε G^b · (β - β^γ) + (1/2) ‖β - β^γ‖²` in the norm of an estimated
Hessian, over a set that depends on the market. In the coordinates `h = (β - β^γ) / ε` the
objective is `ε²` times a quadratic whose coefficients converge, and the set looks like a cone. So
the minimizer converges in conditional law to the minimizer of the limit quadratic over the cone.

## Main definitions

* `proxObjective`: the objective (12). `SolvesProximal`: the program is solved up to `o_p(ε²)`.
* `unitBox`, `reducedBox`, `closedOrthant`: the feasible sets of the three procedures.
* `limitLawFPPE`, `limitLawLFM`: the limits `J_FPPE` and `J_LFM`.
* `firstWinnerGrad`: a measurable choice of the subgradient `D_F`.

## Main results

* `condLawTendsto_proximal`: the general statement, for any feasible set close to a cone.
* `proximal_exhausted` (Theorem 3.2), `proximal_reduced` (Theorem 4), `proximal_fisher`
  (Theorem 8), and the versions with the numerical Hessian.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Sections 3 and 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Matrix

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Economics ExperimentLib.Optimization ExperimentLib.Statistics.Asymptotics
  ExperimentLib.Statistics.Resampling

section Definitions

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- The [proximal objective `ε G · (y - β') + (1/2) (y - β') · M (y - β')`](goal). -/
noncomputable def proxObjective (M : Matrix ι ι ℝ) (G : ι → ℝ) (e : ℝ) (β' y : ι → ℝ) : ℝ :=
  e * (G ⬝ᵥ (y - β')) + 2⁻¹ * ((y - β') ⬝ᵥ M *ᵥ (y - β'))

/-- [At `β' + e h` the objective is `e²` times a quadratic in `h`](goal). -/
theorem proxObjective_add_smul (M : Matrix ι ι ℝ) (G : ι → ℝ) (e : ℝ) (β' h : ι → ℝ) :
    proxObjective M G e β' (β' + e • h) = e ^ 2 * coneQuad M G h := by
  simp only [proxObjective, coneQuad, add_sub_cancel_left, dotProduct_smul, smul_dotProduct,
    Matrix.mulVec_smul, smul_eq_mul]
  ring

/-- The program with linear terms `G`, matrices `M`, steps `e`, and feasible sets `C` is solved by
`βb` [up to an error in the objective that is `o_p(e²)`, with probability tending to one](goal),
under the joint law of data and weights. Exact solutions are the case of zero error. -/
def SolvesProximal (P : Measure Ω) (Q : ∀ t : ℕ, Measure (Fin t → ℝ))
    [∀ t, IsProbabilityMeasure (Q t)] (M : ℕ → Ω → Matrix ι ι ℝ)
    (G : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ) (e : ℕ → ℝ) (β' : ℕ → Ω → ι → ℝ)
    (C : ℕ → Ω → Set (ι → ℝ)) (βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ) : Prop :=
  ∃ r : ∀ t : ℕ, Ω → (Fin t → ℝ) → ℝ,
    TendstoInMeasure (jointLaw P Q) (fun t q => (e t ^ 2)⁻¹ * r t q.1 (q.2 t)) atTop
      (fun _ => 0) ∧
    Tendsto (fun t => jointLaw P Q {q | ¬ IsApproxMinOn (proxObjective (M t q.1)
      (G t q.1 (q.2 t)) (e t) (β' t q.1)) (C t q.1) (r t q.1 (q.2 t)) (βb t q.1 (q.2 t))})
      atTop (𝓝 0)

omit [Fintype ι] in
/-- The [set `[0, 1]ⁿ`](goal). -/
def unitBox : Set (ι → ℝ) := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}

/-- The [set of `y` in `[0, 1]ⁿ` with `y i = 1` for the buyers with `β' i > 1 - w`](goal), who are
estimated to be unpaced. -/
def reducedBox (β' : ι → ℝ) (w : ℝ) : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ i, 1 - w < β' i → y i = 1}

/-- The [set of vectors with nonnegative coordinates](goal). -/
def closedOrthant : Set (ι → ℝ) := {y | ∀ i, 0 ≤ y i}

variable [Nonempty ι]

/-- The [law `J_FPPE` of `h(G)`](goal), with `G ~ N(0, Cov ∇F(·, β))` and `h` the minimizer in
Equation (10). -/
noncomputable def limitLawFPPE [DecidableEq ι] (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ)
    (x : ι → Θ → ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
    coneArgmin (hessianMatrix μ v b β) (leftoverBuyers μ v b β x) (degenerateBuyers μ v b β x)
      (WithLp.ofLp g)

/-- The [law `J_LFM = N(0, 𝓗⁻¹ Ω 𝓗⁻¹)`](goal) of Equation (5), on `ι → ℝ`. -/
noncomputable def limitLawLFM [DecidableEq ι] (μ : Measure Θ) (v : ι → Θ → ℝ) (b β : ι → ℝ) :
    Measure (ι → ℝ) :=
  (multivariateGaussian 0 (multiplierVar μ v b β Set.univ)).map WithLp.ofLp

end Definitions

/-! ### A measurable subgradient -/

section FirstWinner

variable {ι Θ Ω : Type*} [Fintype ι] [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- [The value of the highest bidder who comes first in a fixed order of the buyers, and zero for
the others](goal): a deterministic element `D_F` of the subdifferential of the highest bid. -/
noncomputable def firstWinnerGrad (β w : ι → ℝ) (i : ι) : ℝ :=
  open Classical in if (∀ k, β k * w k ≤ β i * w i) ∧
    ∀ k, Fintype.equivFin ι k < Fintype.equivFin ι i → β k * w k < β i * w i then w i else 0

theorem measurable_firstWinnerGrad : Measurable fun p : (ι → ℝ) × (ι → ℝ) =>
    firstWinnerGrad p.1 p.2 := by
  classical
  have h1 : ∀ i, Measurable fun p : (ι → ℝ) × (ι → ℝ) => p.1 i * p.2 i := fun i => by fun_prop
  refine Measurable.of_eval fun i => Measurable.ite ?_ (by fun_prop) measurable_const
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact .iInter fun k => measurableSet_le (h1 k) (h1 i)
  · simp only [Set.ofPred_forall]
    exact .iInter fun k => .iInter fun _ => measurableSet_lt (h1 k) (h1 i)

/-- [The first-winner choice is a subgradient of the highest bid](goal), at any multipliers. -/
theorem isTopBidSubgradient_firstWinnerGrad [Nonempty ι] (β w : ι → ℝ) :
    IsTopBidSubgradient β w (firstWinnerGrad β w) := by
  classical
  let S : Finset ι := univ.filter fun i => ∀ k, β k * w k ≤ β i * w i
  have hS : S.Nonempty := by
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => β i * w i) univ_nonempty
    exact ⟨i, by simpa [S] using fun k => hi k (mem_univ k)⟩
  obtain ⟨i, hiS, hi⟩ := exists_min_image S (Fintype.equivFin ι) hS
  have hmax : ∀ k, β k * w k ≤ β i * w i := by simpa [S] using hiS
  have htop : topBid β w = β i * w i := le_antisymm (topBid_le hmax) (le_topBid β w i)
  have hwin : ∀ j, ((∀ k, β k * w k ≤ β j * w j) ∧
      ∀ k, Fintype.equivFin ι k < Fintype.equivFin ι j → β k * w k < β j * w j) ↔ j = i := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hi j (by simpa [S] using h1)
      by_contra hne
      have h4 : Fintype.equivFin ι i < Fintype.equivFin ι j :=
        lt_of_le_of_ne h3 fun h => hne ((Fintype.equivFin ι).injective h).symm
      exact absurd (h2 i h4) (not_lt.mpr (hmax j))
    · rintro rfl
      refine ⟨hmax, fun k hk => lt_of_not_ge fun h => ?_⟩
      exact absurd (hi k (by simpa [S] using fun l => (hmax l).trans h)) (not_le.mpr hk)
  intro β'
  have h1 : ∑ j, firstWinnerGrad β w j * (β' j - β j) = w i * (β' i - β i) := by
    simp only [firstWinnerGrad, hwin, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [h1, htop]
  linarith [le_topBid β' w i]

omit [MeasurableSpace Θ] in
/-- [The first-winner choice is a subgradient array](goal). -/
theorem isSubgradientArray_firstWinnerGrad [Nonempty ι] (P : Measure Ω) (v : ι → Θ → ℝ)
    (θ : ℕ → Ω → Θ) (β' : ℕ → Ω → ι → ℝ) :
    IsSubgradientArray P v θ β' fun t ω τ => firstWinnerGrad (β' t ω) (v · (θ τ ω)) :=
  fun _ => .of_forall fun _ _ => isTopBidSubgradient_firstWinnerGrad _ _

theorem aemeasurable_firstWinnerGrad {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ}
    (hv : IsBoundedValuation v V) {θ : ℕ → Ω → Θ} (hθ : IsIIDSample P μ θ)
    {β' : ℕ → Ω → ι → ℝ} (hm : ∀ᶠ t in atTop, AEMeasurable (β' t) P) :
    ∀ᶠ t : ℕ in atTop, AEMeasurable (fun ω (τ : Fin t) =>
      firstWinnerGrad (β' t ω) (v · (θ τ ω))) P := by
  filter_upwards [hm] with t ht
  refine AEMeasurable.of_eval fun τ => ?_
  have h1 : Measurable fun ω => (v · (θ τ ω)) :=
    Measurable.of_eval fun i => (hv.measurable i).comp (hθ.measurable τ)
  exact measurable_firstWinnerGrad.comp_aemeasurable (ht.prodMk h1.aemeasurable)

end FirstWinner

/-! ### The general statement -/

section General

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {c p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {M : ℕ → Ω → Matrix ι ι ℝ} {e : ℕ → ℝ}
  {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ}

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] in
theorem aemeasurable_bootGrad [Finite ι] [∀ t, IsProbabilityMeasure (Q t)] {t : ℕ}
    (h1 : AEMeasurable (β' t) P) (h2 : AEMeasurable (g t) P) :
    AEMeasurable (Function.uncurry fun ω W => bootGrad b (β' t ω) (g t ω) W)
      (P.prod (Q t)) := by
  have h3 : ∀ i, AEMeasurable (fun q : Ω × (Fin t → ℝ) => β' t q.1 i) (P.prod (Q t)) := fun i =>
    ((aemeasurable_pi_iff.mp h1) i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h4 : ∀ τ i, AEMeasurable (fun q : Ω × (Fin t → ℝ) => g t q.1 τ i) (P.prod (Q t)) :=
    fun τ i => (aemeasurable_pi_iff.mp
      ((aemeasurable_pi_iff.mp h2) τ) i).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h5 : ∀ τ i, AEMeasurable (fun q : Ω × (Fin t → ℝ) => g t q.1 τ i - b i / β' t q.1 i)
      (P.prod (Q t)) := fun τ i => (h4 τ i).sub ((h3 i).const_div _)
  have h6 : ∀ τ, AEMeasurable (fun q : Ω × (Fin t → ℝ) => q.2 τ) (P.prod (Q t)) := fun τ =>
    ((measurable_pi_apply τ).comp measurable_snd).aemeasurable
  refine AEMeasurable.of_eval fun i => ?_
  simp only [Function.uncurry, bootGrad]
  exact (((Finset.aemeasurable_fun_sum _ fun τ _ => (h6 τ).mul (h5 τ i)).const_mul _).sub
    ((Finset.aemeasurable_fun_sum _ fun τ _ => h5 τ i).const_mul _)).const_mul _

omit [Nonempty ι] [DecidableEq ι] in
/-- [Rates of order `1/√t`](hyp:hbd) give [consistency](goal). -/
theorem tendstoInMeasure_of_sqrt
    (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β)) :
    TendstoInMeasure P β' atTop fun _ => β := by
  have h1 := hbd.tendstoInMeasure_smul (tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop)
  rw [tendstoInMeasure_iff_dist] at h1 ⊢
  refine fun ε hε => (h1 ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ h2, one_smul, sub_zero,
    dist_eq_norm]

omit [Nonempty ι] [DecidableEq ι] in
/-- [Steps of larger order than `1/√t`](hyp:het) make [the sampling error negligible](goal). -/
theorem tendstoInMeasure_inv_smul
    (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
    (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) :
    TendstoInMeasure P (fun t ω => (e t)⁻¹ • (β' t ω - β)) atTop fun _ => 0 := by
  have h1 := hbd.tendstoInMeasure_smul (tendsto_inv_atTop_zero.comp het)
  rw [tendstoInMeasure_iff_dist] at h1 ⊢
  refine fun ε hε => (h1 ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : √(t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  have h3 : (√(t : ℝ) * e t)⁻¹ * √(t : ℝ) = (e t)⁻¹ := by
    rw [mul_inv, mul_comm (√(t : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  simp only [Function.comp_apply, smul_smul, h3]

theorem eventually_pos_of_sqrt (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) :
    ∀ᶠ t in atTop, 0 < e t :=
  (het.eventually_gt_atTop 0).mono fun _ ht => pos_of_mul_pos_right ht (Real.sqrt_nonneg _)

omit [Nonempty ι] in
/-- [A normal law with covariance `c² Γ`, mapped by a minimizer over a cone, is the law for `Γ`
scaled by `c`](goal). -/
theorem map_coneArgmin_smul {H Γ : Matrix ι ι ℝ} (hH : H.PosDef) (hΓ : Γ.PosSemidef) (hc : 0 < c)
    (A B : Set ι) :
    (multivariateGaussian 0 (c ^ 2 • Γ)).map (fun g : EuclideanSpace ℝ ι =>
        coneArgmin H A B (WithLp.ofLp g)) =
      ((multivariateGaussian 0 Γ).map fun g : EuclideanSpace ℝ ι =>
        coneArgmin H A B (WithLp.ofLp g)).map fun h => c • h := by
  have hm : Measurable fun g : EuclideanSpace ℝ ι => coneArgmin H A B (WithLp.ofLp g) :=
    ((continuous_coneArgmin hH A B).comp (PiLp.continuous_ofLp 2 _)).measurable
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hΓ
    (c • (1 : Matrix ι ι ℝ)) (0 : EuclideanSpace ℝ ι)
  have h2 : (c • (1 : Matrix ι ι ℝ)) * Γ * (c • (1 : Matrix ι ι ℝ))ᵀ = c ^ 2 • Γ := by
    simp [smul_smul, sq]
  have h3 : ∀ g : EuclideanSpace ℝ ι,
      (c • (1 : Matrix ι ι ℝ)).toEuclideanLin g + 0 = c • g := fun g => by
    ext i
    simp
  simp only [h3, map_zero, add_zero, h2] at h1
  rw [← h1, Measure.map_map hm (measurable_const_smul c), Measure.map_map (measurable_const_smul c)
    hm]
  congr 1
  funext g
  simp only [Function.comp_apply, WithLp.ofLp_smul]
  exact coneArgmin_smul hH hc _

variable [∀ t, IsProbabilityMeasure (Q t)]

/-- **The proximal bootstrap over any feasible set that looks like a cone.** Let [items be
independent draws](hyp:hθ), [the mean highest bid `C²` at `β > 0`](hyp:hβ,hc), [`√t (β^γ - β)`
bounded in probability](hyp:hbd), and [`g` a choice of subgradients at `β^γ`](hyp:hg). Let [the
weights be exchangeable](hyp:hQ) with [bounded moments of an order above two](hyp:hQp,hp), [the
Hessian estimate consistent](hyp:hM), and [`√t ε → ∞`](hyp:het). Suppose [the sets
`(C - β^γ) / ε` are close to the cone given by `A` and `B` on every ball, with probability tending
to one](hyp:hC). If [`β^b` solves the proximal program up to `o_p(ε²)`](hyp:hsol), then
[`ε⁻¹ (β^b - β^γ)` converges, conditionally on the data, to `c h(G)`](goal). -/
theorem condLawTendsto_proximal (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hbd : BoundedInProbability P fun (t : ℕ) ω => √(t : ℝ) • (β' t ω - β))
    (hβm : ∀ᶠ t in atTop, AEMeasurable (β' t) P)
    (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
    (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => hessianMatrix μ v b β i k)
    (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop) {C : ℕ → Ω → Set (ι → ℝ)}
    {A B : Set ι} (hC : ∀ ρ, ∀ δ > 0, Tendsto (fun t => P {ω | ¬ IsNearCone
      {h | β' t ω + e t • h ∈ C t ω} A B ρ δ}) atTop (𝓝 0))
    (hbm : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t))
    (hsol : SolvesProximal P Q M (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β' C βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      (((multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        coneArgmin (hessianMatrix μ v b β) A B (WithLp.ofLp g)).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure
  have := hθ.isProbabilityMeasure'
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  obtain ⟨r, hr, hr1⟩ := hsol
  rw [← map_coneArgmin_smul hH (posSemidef_limitWinCov hv β) hQ.pos]
  refine condLawTendsto_coneArgmin hH (condLawTendsto_bootGrad (b := b) hθ hv
    (ae_untied_of_contDiffAt hv hβ hc) (tendstoInMeasure_of_sqrt hbd) hg hgm hQ hQp hp)
    ((hβm.and hgm).mono fun t ht => aemeasurable_bootGrad ht.1 ht.2) hM hC
    (r := fun t ω W => (e t ^ 2)⁻¹ * r t ω W) hr
    (hbm.mono fun t ht => ht.mono fun ω hω => ?_) ?_
  · have h1 : AEMeasurable (fun W => βb t ω W - β' t ω) (Q t) := hω.sub aemeasurable_const
    exact h1.const_smul (e t)⁻¹
  refine hr1.congr' ((eventually_pos_of_sqrt het).mono fun t he => ?_)
  congr 1
  ext q
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_iff_not]
  have h1 : ∀ y, β' t q.1 + e t • ((e t)⁻¹ • (y - β' t q.1)) = y := fun y => by
    rw [smul_smul, mul_inv_cancel₀ he.ne', one_smul, add_sub_cancel]
  have h2 : 0 < e t ^ 2 := pow_pos he 2
  have h3 : ∀ y k, proxObjective (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) (e t)
        (β' t q.1) (β' t q.1 + e t • y) ≤ proxObjective (M t q.1)
        (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) (e t) (β' t q.1) (β' t q.1 + e t • k) +
          r t q.1 (q.2 t) ↔
      coneQuad (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) y ≤
        coneQuad (M t q.1) (bootGrad b (β' t q.1) (g t q.1) (q.2 t)) k +
          (e t ^ 2)⁻¹ * r t q.1 (q.2 t) := fun y k => by
    rw [proxObjective_add_smul, proxObjective_add_smul,
      ← mul_le_mul_iff_right₀ h2 (b := coneQuad _ _ y),
      mul_add, mul_inv_cancel_left₀ h2.ne']
  constructor
  · rintro ⟨h4, h5⟩
    refine ⟨by rw [Set.mem_ofPred_eq, h1]; exact h4, fun k hk => (h3 _ _).mp ?_⟩
    rw [h1]
    exact h5 _ hk
  · rintro ⟨h4, h5⟩
    rw [Set.mem_ofPred_eq, h1] at h4
    refine ⟨h4, fun y hy => ?_⟩
    have h6 := (h3 _ _).mpr (h5 ((e t)⁻¹ • (y - β' t q.1))
      (by rw [Set.mem_ofPred_eq, h1]; exact hy))
    rwa [h1, h1] at h6

end General

/-! ### The limit laws -/

section LimitLaws

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ}

/-- With [no one-sided constraints, the minimizer over the cone of a normal vector is normal, with
the covariance of Equation (8) for the buyers outside `A`](goal). -/
theorem map_coneArgmin_empty_right [IsFiniteMeasure μ] (hv : IsBoundedValuation v V)
    (hb : ∀ i, 0 < b i) (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) (A : Set ι) :
    ((multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
      coneArgmin (hessianMatrix μ v b β) A ∅ (WithLp.ofLp g)) =
      (multivariateGaussian 0 (multiplierVar μ v b β Aᶜ)).map WithLp.ofLp := by
  have hH := matrixPosDef_hessianMatrix hv hb hβ hc
  set H := hessianMatrix μ v b β with hHdef
  have h1 := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (posSemidef_limitWinCov (μ := μ) hv β) (-(Matrix.projInv Aᶜ H)) (0 : EuclideanSpace ℝ ι)
  have hHt : Hᵀ = H := by
    ext i k
    exact dualHessian_symm hβ hc _ _
  have h2 : -(Matrix.projInv Aᶜ H) * limitWinCov μ v β * (-(Matrix.projInv Aᶜ H))ᵀ =
      multiplierVar μ v b β Aᶜ := by
    rw [multiplierVar_eq hv hβ hc, Matrix.transpose_neg, Matrix.projInv_transpose, ← hHdef, hHt]
    simp
  simp only [map_zero, add_zero, h2] at h1
  rw [← h1, Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
    (LinearMap.continuous_of_finiteDimensional _).measurable]
  congr 1
  funext g
  rw [coneArgmin_empty_right hH, Matrix.moorePenrose_coordProj
    (Matrix.isUnit_projected fun z hz _ =>
    quad_pos hH hz)]
  simp

/-- **`J_FPPE` under Assumption 1.** With [no degenerate buyers](hyp:hs), [`J_FPPE` is the normal
law of Equation (8)](goal). -/
theorem limitLawFPPE_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
    (hs : StrictSlackness μ v b β x) : limitLawFPPE μ v b β x =
      (multivariateGaussian 0 (multiplierVar μ v b β (pacedBuyers β))).map WithLp.ofLp := by
  have h1 : degenerateBuyers μ v b β x = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => (hs i hi.1).ne' hi.2
  have h2 : (leftoverBuyers μ v b β x)ᶜ = pacedBuyers β := by
    ext i
    refine ⟨fun hi => lt_of_le_of_ne (h.beta_le_one i) fun h3 => hi ⟨h3, hs i h3⟩, fun hi h3 => ?_⟩
    exact (ne_of_lt hi) h3.1
  rw [limitLawFPPE, h1, map_coneArgmin_empty_right hv hb (h.beta_pos hb) hc, h2]

/-- [`J_LFM` is the law of the unconstrained minimizer `-𝓗⁻¹ G`](goal). -/
theorem limitLawLFM_eq [IsFiniteMeasure μ] (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    (hβ : ∀ i, 0 < β i) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β) : limitLawLFM μ v b β =
      (multivariateGaussian 0 (limitWinCov μ v β)).map fun g : EuclideanSpace ℝ ι =>
        coneArgmin (hessianMatrix μ v b β) ∅ ∅ (WithLp.ofLp g) := by
  rw [map_coneArgmin_empty_right hv hb hβ hc, Set.compl_empty, limitLawLFM]

end LimitLaws

/-! ### The feasible sets -/

section Sets

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {β : ι → ℝ}
  {β' : ℕ → Ω → ι → ℝ} {e : ℕ → ℝ} {A B : Set ι}

/-- With [a small sampling error](hyp:hd) and [a small step](hyp:h1,hO), the part of `[0, 1]ⁿ` with
the coordinates in `A` fixed at one [looks like a cone from `β'`](goal). -/
theorem isNearCone_unit {β' : ι → ℝ} {e R δ : ℝ} (he : 0 < e) (hδ : 0 < δ)
    (hA : ∀ i ∈ A, β' i = 1) (hAB : ∀ i ∈ B, i ∉ A) (hB : ∀ i ∈ B, β i = 1)
    (hO : ∀ i ∉ A, i ∉ B → R + 1 ≤ e⁻¹ * (1 - β i)) (h1 : ∀ i, R + 1 ≤ e⁻¹ * β i)
    (hd : ‖e⁻¹ • (β' - β)‖ ≤ min δ 1) :
    IsNearCone {h | β' + e • h ∈ {y : ι → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ i ∈ A, y i = 1}}
      A B R δ := by
  classical
  have hd' : ∀ i, |e⁻¹ * (β' i - β i)| ≤ min δ 1 := fun i => (norm_le_pi_norm _ i).trans hd
  have hei : 0 < e⁻¹ := inv_pos.mpr he
  have key : {h | β' + e • h ∈ {y : ι → ℝ | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ i ∈ A, y i = 1}} =
      {k | ∀ i, (if i ∈ A then e⁻¹ * (1 - β' i) else e⁻¹ * (0 - β' i)) ≤ k i ∧
        k i ≤ e⁻¹ * (1 - β' i)} := by
    have h2 : ∀ (a k c : ℝ), e⁻¹ * (a - c) ≤ k ↔ a ≤ c + e * k := fun a k c => by
      rw [inv_mul_le_iff₀ he]; constructor <;> intro h <;> linarith
    have h3 : ∀ (a k c : ℝ), k ≤ e⁻¹ * (a - c) ↔ c + e * k ≤ a := fun a k c => by
      rw [le_inv_mul_iff₀ he]; constructor <;> intro h <;> linarith
    ext k
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨h4, h5⟩ i
      refine ⟨?_, (h3 _ _ _).mpr (h4 i).2⟩
      split_ifs with hi
      · exact (h2 _ _ _).mpr (h5 i hi).ge
      · exact (h2 _ _ _).mpr (h4 i).1
    · intro h4
      refine ⟨fun i => ⟨?_, (h3 _ _ _).mp (h4 i).2⟩, fun i hi => ?_⟩
      · have h5 := (h4 i).1
        split_ifs at h5 with hi
        · exact zero_le_one.trans ((h2 _ _ _).mp h5)
        · exact (h2 _ _ _).mp h5
      · have h5 := (h4 i).1
        rw [ite_eq_left hi] at h5
        exact le_antisymm ((h3 _ _ _).mp (h4 i).2) ((h2 _ _ _).mp h5)
  have hlo : ∀ i ∉ A, e⁻¹ * (0 - β' i) ≤ -R := fun i _ => by
    have h2 := (abs_le.mp (hd' i)).1
    have h3 := min_le_right δ 1
    have h4 := h1 i
    have : e⁻¹ * (0 - β' i) = -(e⁻¹ * (β' i - β i)) - e⁻¹ * β i := by ring
    linarith
  rw [key]
  refine isNearCone_box hδ.le (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_) fun i hi hi' => ?_
  · split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (by linarith) hei.le
  · rw [ite_eq_left hi, hA i hi]
    simp [hδ.le]
  · rw [ite_eq_right (hAB i hi)]
    refine ⟨hlo i (hAB i hi), ?_⟩
    rw [← hB i hi, ← abs_neg]
    refine le_trans (le_of_eq ?_) ((hd' i).trans (min_le_left _ _))
    congr 1; ring
  · rw [ite_eq_right hi]
    refine ⟨hlo i hi, ?_⟩
    have h2 := (abs_le.mp (hd' i)).2
    have h3 := min_le_right δ 1
    have h4 := hO i hi hi'
    have : e⁻¹ * (1 - β' i) = e⁻¹ * (1 - β i) - e⁻¹ * (β' i - β i) := by ring
    linarith

/-- For [steps that tend to zero](hyp:he) and [negligible sampling error](hyp:hd), [the feasible set
looks like the cone with `h = 0` on `A` and `h ≤ 0` on `B`, with probability tending to one](goal),
if [it is `[0, 1]ⁿ` with the coordinates in `A` fixed at one, where also `β' = 1`, with probability
tending to one](hyp:hC). -/
theorem tendsto_prob_isNearCone_unit (hβ : ∀ i, 0 < β i) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t)
    (hd : TendstoInMeasure P (fun t ω => (e t)⁻¹ • (β' t ω - β)) atTop fun _ => 0)
    (hAB : ∀ i ∈ B, i ∉ A) (hB : ∀ i ∈ B, β i = 1) (hO : ∀ i ∉ A, i ∉ B → β i < 1)
    {C : ℕ → Ω → Set (ι → ℝ)} (hC : Tendsto (fun t => P {ω | ¬ (C t ω =
      {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ ∀ i ∈ A, y i = 1} ∧ ∀ i ∈ A, β' t ω i = 1)}) atTop (𝓝 0))
    (ρ δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t => P {ω | ¬ IsNearCone {h | β' t ω + e t • h ∈ C t ω} A B ρ δ}) atTop
      (𝓝 0) := by
  have hinv : Tendsto (fun t => (e t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, he0⟩)
  have h1 : ∀ᶠ t in atTop, ∀ i, ρ + 1 ≤ (e t)⁻¹ * β i := eventually_all.mpr fun i =>
    (hinv.atTop_mul_const (hβ i)).eventually_ge_atTop _
  have h2 : ∀ᶠ t in atTop, ∀ i, i ∉ A → i ∉ B → ρ + 1 ≤ (e t)⁻¹ * (1 - β i) :=
    eventually_all.mpr fun i => by
      by_cases hi : i ∉ A ∧ i ∉ B
      · exact ((hinv.atTop_mul_const (sub_pos.mpr (hO i hi.1 hi.2))).eventually_ge_atTop _).mono
          fun _ h _ _ => h
      · exact .of_forall fun _ h3 h4 => absurd ⟨h3, h4⟩ hi
  have h3 := hC.add (tendstoInMeasure_iff_dist.mp hd _ (lt_min hδ one_pos))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, h2, he0] with t k1 k2 k3
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_le,
    dist_zero_right] at hcon
  obtain ⟨⟨m1, m2⟩, m3⟩ := hcon
  refine hω ?_
  rw [m1]
  exact isNearCone_unit k3 hδ m2 hAB hB k2 k1 m3.le

/-- For [steps that tend to zero](hyp:he) and [negligible sampling error](hyp:hd), [the rescaled
orthant contains every fixed ball, with probability tending to one](goal). -/
theorem tendsto_prob_ball_orthant (hβ : ∀ i, 0 < β i) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t)
    (hd : TendstoInMeasure P (fun t ω => (e t)⁻¹ • (β' t ω - β)) atTop fun _ => 0) (ρ : ℝ) :
    Tendsto (fun t => P {ω | ¬ ∀ h, ‖h‖ ≤ ρ → β' t ω + e t • h ∈ closedOrthant}) atTop
      (𝓝 0) := by
  have hinv : Tendsto (fun t => (e t)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, he0⟩)
  have h1 : ∀ᶠ t in atTop, ∀ i, ρ + 1 ≤ (e t)⁻¹ * β i := eventually_all.mpr fun i =>
    (hinv.atTop_mul_const (hβ i)).eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendstoInMeasure_iff_dist.mp hd _ one_pos) (.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, he0] with t k1 k2
  refine measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_le, dist_zero_right] at hcon
  refine hω fun k hk i => ?_
  have h2 : |(e t)⁻¹ * (β' t ω i - β i)| < 1 := (norm_le_pi_norm _ i).trans_lt hcon
  have h3 := (abs_lt.mp h2).1
  have h4 := (abs_le.mp ((norm_le_pi_norm k i).trans hk)).1
  have h5 : β' t ω i + e t * k i = e t * ((e t)⁻¹ * (β' t ω i - β i) + (e t)⁻¹ * β i + k i) := by
    have := k2.ne'
    field_simp; ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h5]
  exact mul_nonneg k2.le (by linarith [k1 i])

/-- In the same way, [the orthant looks like the whole space, with probability tending to
one](goal). -/
theorem tendsto_prob_isNearCone_orthant (hβ : ∀ i, 0 < β i) (he : Tendsto e atTop (𝓝 0))
    (he0 : ∀ᶠ t in atTop, 0 < e t)
    (hd : TendstoInMeasure P (fun t ω => (e t)⁻¹ • (β' t ω - β)) atTop fun _ => 0)
    (ρ δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t => P {ω | ¬ IsNearCone {h | β' t ω + e t • h ∈ closedOrthant} ∅ ∅ ρ δ}) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_prob_ball_orthant hβ he he0 hd ρ) (fun _ => zero_le) fun t =>
      measure_mono fun ω hω hcon => hω ?_
  exact ⟨fun k _ _ => ⟨fun i hi => absurd hi (Set.notMem_empty i),
    fun i hi => absurd hi (Set.notMem_empty i)⟩, fun k _ hk => ⟨k, hcon k hk, by simpa using hδ.le⟩⟩

end Sets

/-! ### The three theorems -/

section Pacing

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {c p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {M : ℕ → Ω → Matrix ι ι ℝ} {e η w : ℕ → ℝ}
  {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ}
  (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitFPPE μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (h' : IsPacingSequence P v b θ β' x')
  (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (he : Tendsto e atTop (𝓝 0)) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
  (hbm : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t))

include hθ hv hb h hc h' hg hgm hQ hQp hp he het hbm

/-- **Theorem 3.2.** Let [all buyers exhaust their budgets](hyp:hI), [`ε → 0`](hyp:he), [`√t ε →
∞`](hyp:het), and [the Hessian estimate be consistent](hyp:hM). If [`β^b` solves the proximal
program over `[0, 1]ⁿ` up to `o_p(ε²)`](hyp:hsol), then [`ε⁻¹ (β^b - β^γ)` converges to `c J_FPPE`,
conditionally on the data](goal). Multinomial weights have `c = 1`. Buyers at the bound are then all
degenerate, so `J_FPPE` is not normal in general. -/
theorem proximal_exhausted (hI : ∀ i, meanLeftover μ v b β x i = 0)
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => hessianMatrix μ v b β i k)
    (hsol : SolvesProximal P Q M (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β'
      (fun _ _ => unitBox) βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawFPPE μ v b β x).map fun h => c • h) := by
  have hbd := h.boundedInProbability hθ hv hb h'
  have hA : leftoverBuyers μ v b β x = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => hi.2.ne' (hI i)
  refine condLawTendsto_proximal hθ hv hb (h.beta_pos hb) hc hbd
    ((eventually_ne_atTop 0).mono fun t ht => h'.aemeasurable hθ hv hb ht) hg hgm hQ hQp hp hM het
    (fun ρ δ hδ => ?_) hbm hsol
  refine tendsto_prob_isNearCone_unit (A := leftoverBuyers μ v b β x)
    (B := degenerateBuyers μ v b β x) (h.beta_pos hb) he (eventually_pos_of_sqrt het)
    (tendstoInMeasure_inv_smul hbd het) (fun i _ => by rw [hA]; exact Set.notMem_empty i)
    (fun i hi => hi.1) (fun i _ hi => lt_of_le_of_ne (h.beta_le_one i) fun h1 => hi ⟨h1, hI i⟩)
    ?_ ρ δ hδ
  simp [hA, unitBox]

/-- **Theorem 4.** Let [there be no degenerate buyers](hyp:hs), [`ε → 0`](hyp:he), [`√t ε →
∞`](hyp:het), and let [the threshold `w` be positive and tend to zero](hyp:hw,hw0). Let [the Hessian
estimate be consistent](hyp:hM). If [`β^b` solves the proximal program over the reduced set up to
`o_p(ε²)`](hyp:hsol), then [`ε⁻¹ (β^b - β^γ)` converges to `c J_FPPE`, conditionally on the
data](goal). The paper's condition that `√t w` have a positive limit is not needed beyond `w > 0`,
because unpaced buyers with budget left over have `β^γ = 1` exactly, with probability tending to
one. -/
theorem proximal_reduced (hs : StrictSlackness μ v b β x) (hw : Tendsto w atTop (𝓝 0))
    (hw0 : ∀ᶠ t in atTop, 0 < w t)
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => hessianMatrix μ v b β i k)
    (hsol : SolvesProximal P Q M (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β'
      (fun t ω => reducedBox (β' t ω) (w t)) βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawFPPE μ v b β x).map fun h => c • h) := by
  have hbd := h.boundedInProbability hθ hv hb h'
  have hB : degenerateBuyers μ v b β x = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => (hs i hi.1).ne' hi.2
  refine condLawTendsto_proximal hθ hv hb (h.beta_pos hb) hc hbd
    ((eventually_ne_atTop 0).mono fun t ht => h'.aemeasurable hθ hv hb ht) hg hgm hQ hQp hp hM het
    (fun ρ δ hδ => ?_) hbm hsol
  refine tendsto_prob_isNearCone_unit (A := leftoverBuyers μ v b β x)
    (B := degenerateBuyers μ v b β x) (h.beta_pos hb) he (eventually_pos_of_sqrt het)
    (tendstoInMeasure_inv_smul hbd het) (fun i hi => absurd hi
      (by rw [hB]; exact Set.notMem_empty i)) (fun i hi => hi.1)
    (fun i hi _ => lt_of_le_of_ne (h.beta_le_one i) fun h1 => hi ⟨h1, hs i h1⟩) ?_ ρ δ hδ
  -- the estimated set of unpaced buyers is right with probability tending to one
  have k1 : Tendsto (fun t => ∑ i, P {ω | ¬ (1 - w t < β' t ω i ↔
      i ∈ leftoverBuyers μ v b β x) ∨ ¬ (i ∈ leftoverBuyers μ v b β x → β' t ω i = 1)})
      atTop (𝓝 0) := by
    rw [← sum_const_zero (s := (univ : Finset ι))]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : i ∈ leftoverBuyers μ v b β x
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h.tendsto_prob_unpaced hθ hv hb hc h' hi.1 hi.2) (.of_forall fun _ => zero_le) ?_
      filter_upwards [hw0] with t ht
      refine measure_mono fun ω hω h1 => ?_
      simp only [Set.mem_ofPred_eq, hi, iff_true, forall_const, h1, not_true_eq_false, or_false]
        at hω
      linarith
    · have h1 : β i < 1 := lt_of_le_of_ne (h.beta_le_one i) fun h1 => hi ⟨h1, hs i h1⟩
      have h2 := tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_sqrt hbd) ((1 - β i) / 2)
        (by linarith)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [hw.eventually_lt_const (show 0 < (1 - β i) / 2 by linarith)] with t ht
      refine measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, hi, iff_false, not_not, false_imp_iff, not_true_eq_false,
        or_false] at hω ⊢
      have h3 : β' t ω i - β i ≤ dist (β' t ω) β :=
        (le_abs_self _).trans (dist_le_pi_dist (β' t ω) β i)
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k1 (fun _ => zero_le)
    fun t => (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hcon
  refine hω ⟨?_, fun i hi => (hcon i).2 hi⟩
  ext y
  simp only [reducedBox, Set.mem_ofPred_eq, fun i => (hcon i).1]

/-- **Theorem 3.2 with the numerical Hessian.** [The estimate `Ĥ` at `β^γ` with steps
`η → 0`, `√t η → ∞`](hyp:hη,hη0,hηt) is consistent, so [the conclusion of Theorem 3.2 holds for the
bootstrap that uses it](goal). -/
theorem proximal_exhausted_numerical (hI : ∀ i, meanLeftover μ v b β x i = 0)
    (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ t in atTop, 0 < η t)
    (hηt : Tendsto (fun t : ℕ => √(t : ℝ) * η t) atTop atTop)
    (hsol : SolvesProximal P Q (fun t ω => hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t))
      (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β' (fun _ _ => unitBox) βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawFPPE μ v b β x).map fun h => c • h) :=
  proximal_exhausted hθ hv hb h hc h' hg hgm hQ hQp hp he het hbm hI
    (h.tendstoInMeasure_hessianHat hθ hv hb hc h' hη hη0 hηt) hsol

/-- **Theorem 4 with the numerical Hessian.** [The estimate `Ĥ` at `β^γ` with steps
`η → 0`, `√t η → ∞`](hyp:hη,hη0,hηt) is consistent, so [the conclusion of Theorem 4 holds for the
bootstrap that uses it](goal). -/
theorem proximal_reduced_numerical (hs : StrictSlackness μ v b β x) (hw : Tendsto w atTop (𝓝 0))
    (hw0 : ∀ᶠ t in atTop, 0 < w t) (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ t in atTop, 0 < η t)
    (hηt : Tendsto (fun t : ℕ => √(t : ℝ) * η t) atTop atTop)
    (hsol : SolvesProximal P Q (fun t ω => hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t))
      (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β' (fun t ω => reducedBox (β' t ω) (w t))
      βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawFPPE μ v b β x).map fun h => c • h) :=
  proximal_reduced hθ hv hb h hc h' hg hgm hQ hQp hp he het hbm hs hw hw0
    (h.tendstoInMeasure_hessianHat hθ hv hb hc h' hη hη0 hηt) hsol

end Pacing

section Fisher

variable {ι Θ Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace Θ]
  [MeasurableSpace Ω] {μ : Measure Θ} {P : Measure Ω} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ}
  {x : ι → Θ → ℝ} {θ : ℕ → Ω → Θ} {β' : ℕ → Ω → ι → ℝ} {x' : (t : ℕ) → Ω → ι → Fin t → ℝ}
  {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} [∀ t, IsProbabilityMeasure (Q t)] {c p : ℝ}
  {g : ∀ t : ℕ, Ω → Fin t → ι → ℝ} {M : ℕ → Ω → Matrix ι ι ℝ} {e η : ℕ → ℝ}
  {βb : ∀ t : ℕ, Ω → (Fin t → ℝ) → ι → ℝ}
  (hθ : IsIIDSample P μ θ) (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
  (h : IsLimitLFM μ v b β x) (hc : ContDiffAt ℝ 2 (meanTopBid μ v) β)
  (h' : IsFisherSequence P v b θ β' x') (hβm : ∀ᶠ t in atTop, AEMeasurable (β' t) P)
  (hg : IsSubgradientArray P v θ β' g) (hgm : ∀ᶠ t in atTop, AEMeasurable (g t) P)
  (hQ : IsExchangeableWeights Q c) (hQp : HasUniformWeightMoment Q p) (hp : 2 < p)
  (he : Tendsto e atTop (𝓝 0)) (het : Tendsto (fun t : ℕ => √(t : ℝ) * e t) atTop atTop)
  (hbm : ∀ᶠ t in atTop, ∀ᵐ ω ∂P, AEMeasurable (βb t ω) (Q t))

include hθ hv hb h hc h' hβm hg hgm hQ hQp hp he het hbm

/-- **Theorem 8**, with the hypothesis that the paper leaves out: let [the Hessian estimate be
consistent](hyp:hM), [`ε → 0`](hyp:he), and [`√t ε → ∞`](hyp:het). If [`β^b` solves the proximal
program over the nonnegative orthant up to `o_p(ε²)`](hyp:hsol), then [`ε⁻¹ (β^b - β^γ)` converges
to `c J_LFM`, conditionally on the data](goal). -/
theorem proximal_fisher
    (hM : ∀ i k, TendstoInMeasure P (fun t ω => M t ω i k) atTop fun _ => hessianMatrix μ v b β i k)
    (hsol : SolvesProximal P Q M (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β'
      (fun _ _ => closedOrthant) βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) := by
  have := hθ.isProbabilityMeasure'
  have hbd := h.boundedInProbability hθ hv hb h'
  rw [limitLawLFM_eq hv hb h.beta_pos hc]
  exact condLawTendsto_proximal hθ hv hb h.beta_pos hc hbd hβm hg hgm hQ hQp hp hM het
    (tendsto_prob_isNearCone_orthant h.beta_pos he (eventually_pos_of_sqrt het)
      (tendstoInMeasure_inv_smul hbd het)) hbm hsol

/-- **Theorem 8 with the numerical Hessian.** With [differencing steps `η → 0` and `√t η →
∞`](hyp:hη,hη0,hηt) the paper's estimate is consistent, and [the conclusion of Theorem 8
holds](goal). -/
theorem proximal_fisher_numerical (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ᶠ t in atTop, 0 < η t)
    (hηt : Tendsto (fun t : ℕ => √(t : ℝ) * η t) atTop atTop)
    (hsol : SolvesProximal P Q (fun t ω => hessianHat v b (firstItems (θ · ω) t) (β' t ω) (η t))
      (fun t ω W => bootGrad b (β' t ω) (g t ω) W) e β' (fun _ _ => closedOrthant) βb) :
    CondLawTendsto P Q (fun t ω W => (e t)⁻¹ • (βb t ω W - β' t ω))
      ((limitLawLFM μ v b β).map fun h => c • h) :=
  proximal_fisher hθ hv hb h hc h' hβm hg hgm hQ hQp hp he het hbm
    (tendstoInMeasure_hessianHat hθ hv h.beta_pos hc (h.boundedInProbability hθ hv hb h') hη hη0
      hηt) hsol

end Fisher

end ExperimentLib.LiaoKroerBootstrap
