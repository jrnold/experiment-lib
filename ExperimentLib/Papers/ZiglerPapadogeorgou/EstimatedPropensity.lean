/-
Zigler & Papadogeorgou (arXiv:1807.08660v1, §5.2, l. 321): eq. (16) with an estimated parametric
propensity score is consistent and `√K`-asymptotically normal, with a sandwich variance.

The paper: "if the propensity score is estimated using a correctly specified parametric model,
the estimator is consistent and asymptotically normal" (citing Papadogeorgou et al. 2017), with no
proof and no variance formula. We prove it as a stacked Z-estimator, with Causalean's smooth-score
Z-estimator theorem (van der Vaart 1998, Theorem 5.41; `zEstimator_asymLinear_of_smoothScore`).

**Stacking.** The parameter is `θ = (β, τ)`: `β` indexes the propensity model `e_β` and `τ` is the
estimand. The stacked score is `ψ_θ(o) = (s_β(o), g_β(o) − τ)`, where `s_β` is the propensity
model's estimating function and `g_β(o)` is eq. (15) with `e_β` plugged in. Its root
`θ̂ = (β̂, τ̂)` has `τ̂ = K⁻¹ ∑_k g_β̂(O_k)`: eq. (16) with the estimated propensity.

**General layer** (any finite-dimensional parameter space, any smooth score).
* `component_asymLinear`, `component_tendsto_normal`: if `θ̂` is a consistent approximate root of
  a smooth score with the regularity of `SmoothZEstimatorRegularity`, every linear functional
  `ℓ(θ̂)` (in particular `τ̂`) is asymptotically linear with influence function `ℓ(−V⁻¹ψ_{θ₀})`, and
  `√K(ℓ(θ̂) − ℓ(θ₀)) → N(0, E[ℓ(V⁻¹ψ_{θ₀})²])` in distribution.
* `component_consistent`: `ℓ(θ̂) → ℓ(θ₀)` in probability.
* `sandwich_variance`: the limiting variance is the sandwich `v M vᵀ`, `v = ℓ V⁻¹`,
  `M = E[ψψᵀ]`, written as `E[(v ψ_{θ₀})²]`.
* `component_influence`: for a stacked score whose `τ`-row has Jacobian `Ḡ − ℓ`, the influence
  function of `τ̂` is the known-propensity one plus a correction, `(g_{β₀} − τ₀) + Ḡ(IF_θ)`. The
  saturated instance (`EstimatedSaturated.lean`) uses it; the intercept-only instance below
  computes the influence function directly.

Consistency of `θ̂` and the `o_p(K^{-1/2})` residual are hypotheses of the general layer (the
library has no general existence-of-roots or argmin-consistency result for Z-estimators); the
instance below derives both.

**Instance: an intercept-only logistic model** on one binary cluster-level treatment `A_k` (one
interventional unit per cluster, any outcome units), finitely many observation types. The model is
`e_β(1) = σ(β)`, `e_β(0) = 1 − σ(β)`, the same for every cluster, so correct specification here
means a constant true propensity and ignorability holds trivially; `EstimatedSaturated.lean` has
the covariate-dependent version. The estimating function is `s_β = A/σ(β) − 1 = A(1 + e^{−β}) − 1`,
not the likelihood score `A − σ(β)`: the two have the same root `σ(β̂) = Ā` (the logistic MLE) and
the same influence function, but `E ∂_β s = −(1 − p̄)` instead of `−p̄(1 − p̄)`. Every hypothesis
is discharged.
* `reg`: the stacked score has the smooth Z-estimator regularity (`HasFDerivAt`
  everywhere, a Lipschitz derivative on a ball, an explicit inverse Jacobian).
* `logit_consistent`: `θ̂ → θ₀` almost surely and in probability (strong law plus continuity).
* `logit_residual`: the estimating equation holds exactly once `0 < Ā < 1`, so the residual is
  `o_p(1)`.
* `logit_tau_influence`: the influence function of `τ̂` is `g_{β₀} − τ₀ + Ḡ s_{β₀}/(1 − p̄)`.
* `logit_asymp_normal`, `logit_tau_consistent`: `τ̂` is consistent and
  `√K(τ̂ − τ₀) → N(0, σ²_est)`.
* `logit_variance_reduction`: `σ²_est = Var g_{β₀} − Ḡ²/(p̄(1 − p̄)) ≤ Var g_{β₀}`, the
  known-propensity variance: in this instance, estimating the propensity score does not increase,
  and for `Ḡ ≠ 0` strictly reduces, the asymptotic variance. This is the effect discussed by Hirano,
  Imbens and Ridder (2003, Econometrica 71(4), doi:10.1111/1468-0262.00442) and Lunceford and
  Davidian (2004, Statistics in Medicine 23(19), doi:10.1002/sim.1903); it is proved here only for
  this instance and the saturated one, not for the general layer.
* `logit_identification`: if the model is correctly specified at `β₀` on the support, the centre
  `τ₀` is the super-population estimand `E[Ȳ^k(A_{i*} = a, α)]` of the known-score theorems.

The ZP bridge (`clusterIPW_div`, `gβ_eq_clusterIPW`): with the numerator of eq. (15) and the
model's propensity, `g_β` is eq. (15) with `e_β` plugged in.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Superpopulation
public import Causalean.Stat.MEstimation.SmoothZEstimatorSampleFn
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Stat

namespace ExperimentLib
namespace ZP
namespace Estimated

/-! ### General layer: linear functionals of a smooth Z-estimator -/

section General

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {P : Measure X}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- [Domination preserves `o_p(1)`](goal): if [`|Y_n| ≤ C ‖R_n‖`](hyp:hC,h) and [`‖R_n‖ = o_p(1)`
](hyp:hR), then `Y_n = o_p(1)`. -/
lemma isLittleOp_of_le {Y : ℕ → Ω → ℝ} {R : ℕ → Ω → E} {C : ℝ} (hC : 0 < C)
    (h : ∀ n ω, |Y n ω| ≤ C * ‖R n ω‖)
    (hR : IsLittleOp (fun n ω => ‖R n ω‖) (fun _ => (1 : ℝ)) μ) :
    IsLittleOp Y (fun _ => (1 : ℝ)) μ := by
  intro ε hε
  have h' := hR (ε / C) (div_pos hε hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, mul_one, Real.norm_eq_abs, abs_norm] at hω ⊢
  rw [div_le_iff₀ hC]
  nlinarith [h n ω]

/-- **Every linear functional of the stacked estimator is asymptotically linear.** For [a smooth
score with its regularity package](hyp:ψ,θ₀,P,reg), [an iid sample](hyp:S), [a consistent
estimator](hyp:hConsistent) with [an `o_p(n^{-1/2})` estimating-equation residual](hyp:hMoment),
and [a linear functional `ℓ`](hyp:ℓ), [`ℓ(θ̂)` is asymptotically linear with influence function
`ℓ(−V⁻¹ψ_{θ₀})`](goal). -/
theorem component_asymLinear (ψ : E → X → E) (θ₀ : E) (P : Measure X)
    (reg : SmoothZEstimatorRegularity ψ θ₀ P) [IsProbabilityMeasure μ]
    (S : IIDSample Ω X μ P) (θn : ℕ → Ω → E)
    (hConsistent : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < ‖θn n ω - θ₀‖}) atTop (𝓝 0))
    (hMoment : IsLittleOp
      (fun n ω => ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (θn n ω) (S.Z i ω)‖)
      (fun _ => (1 : ℝ)) μ)
    (ℓ : E →L[ℝ] ℝ) :
    IsAsymLinear (fun n ω => ℓ (θn n ω)) (ℓ θ₀) (fun x => ℓ (reg.influence x)) S
      (fun n => Finset.range n) := by
  have hV := zEstimator_asymLinear_of_smoothScore ψ θ₀ P reg S θn hConsistent hMoment
  have : IsProbabilityMeasure P := by
    rw [← S.law]; exact inferInstance
  have hIF := reg.influenceFunction
  have hint : Integrable reg.influence P :=
    ((memLp_two_iff_integrable_sq_norm hIF.measurable.aestronglyMeasurable).2
      hIF.finite_var).integrable one_le_two
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.integral_comp_comm ℓ hint, hIF.mean_zero, map_zero]
  · refine (hIF.finite_var.const_mul (‖ℓ‖ ^ 2)).mono'
      ((ℓ.continuous.measurable.comp hIF.measurable).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hop := ℓ.le_opNorm (reg.influence x)
    rw [Real.norm_eq_abs] at hop
    calc (ℓ (reg.influence x)) ^ 2 = |ℓ (reg.influence x)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ℓ‖ * ‖reg.influence x‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hop 2
      _ = ‖ℓ‖ ^ 2 * ‖reg.influence x‖ ^ 2 := by ring
  · refine isLittleOp_of_le (C := ‖ℓ‖ + 1) (by positivity) (fun n ω => ?_) hV.remainder
    have hlin : Real.sqrt ((Finset.range n).card : ℝ) * (ℓ (θn n ω) - ℓ θ₀)
        - (Real.sqrt ((Finset.range n).card : ℝ))⁻¹
          * ∑ i ∈ Finset.range n, ℓ (reg.influence (S.Z i ω))
        = ℓ (Real.sqrt ((Finset.range n).card : ℝ) • (θn n ω - θ₀)
          - (Real.sqrt ((Finset.range n).card : ℝ))⁻¹
            • ∑ i ∈ Finset.range n, reg.influence (S.Z i ω)) := by
      simp only [map_sub, map_smul, map_sum, smul_eq_mul]
    rw [hlin]
    have hop := ℓ.le_opNorm (Real.sqrt ((Finset.range n).card : ℝ) • (θn n ω - θ₀)
          - (Real.sqrt ((Finset.range n).card : ℝ))⁻¹
            • ∑ i ∈ Finset.range n, reg.influence (S.Z i ω))
    rw [Real.norm_eq_abs] at hop
    refine hop.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **§5.2 (l. 321), general form: asymptotic normality of a component.** Under the hypotheses of
`component_asymLinear` and [measurability of the estimator](hyp:hmeas), [`√n(ℓ(θ̂_n) − ℓ(θ₀))`
converges in distribution to `N(0, E[ℓ(V⁻¹ψ_{θ₀})²])`](goal). -/
theorem component_tendsto_normal (ψ : E → X → E) (θ₀ : E) (P : Measure X)
    (reg : SmoothZEstimatorRegularity ψ θ₀ P) [IsProbabilityMeasure μ]
    (S : IIDSample Ω X μ P) (θn : ℕ → Ω → E)
    (hConsistent : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < ‖θn n ω - θ₀‖}) atTop (𝓝 0))
    (hMoment : IsLittleOp
      (fun n ω => ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.range n, ψ (θn n ω) (S.Z i ω)‖)
      (fun _ => (1 : ℝ)) μ)
    (hmeas : ∀ n, AEMeasurable (θn n) μ) (ℓ : E →L[ℝ] ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (ℓ (θn n ω) - ℓ θ₀)) atTop id
      (fun _ => μ) (gaussianReal 0 (∫ x, (ℓ (reg.influence x)) ^ 2 ∂P).toNNReal) := by
  have hlin := component_asymLinear ψ θ₀ P reg S θn hConsistent hMoment ℓ
  have hm : ∀ n, AEMeasurable (IsAsymLinear.rescaledEstimator (fun n ω => ℓ (θn n ω)) (ℓ θ₀)
      (fun m => Finset.range m) n) μ := fun n => by
    unfold IsAsymLinear.rescaledEstimator
    exact ((ℓ.continuous.measurable.comp_aemeasurable (hmeas n)).sub_const _).const_mul _
  have h := hlin.tendsto_normal (ℓ.continuous.measurable.comp reg.influence_measurable) hm
  have hres : IsAsymLinear.rescaledEstimator (fun n ω => ℓ (θn n ω)) (ℓ θ₀)
      (fun m => Finset.range m) = fun (n : ℕ) ω => Real.sqrt n * (ℓ (θn n ω) - ℓ θ₀) := by
    funext n ω
    simp [IsAsymLinear.rescaledEstimator]
  have h' : Modes.TendstoInLaw (fun _ => μ) (IsAsymLinear.rescaledEstimator
      (fun n ω => ℓ (θn n ω)) (ℓ θ₀) (fun m => Finset.range m)) atTop
      (gaussianMeasure 0 (∫ x, (ℓ (reg.influence x)) ^ 2 ∂P)) := h
  unfold Modes.TendstoInLaw at h'
  rw [hres] at h'
  exact h'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Consistency of a component.** [If `θ̂_n → θ₀` in probability](hyp:hConsistent), then [for
every linear functional `ℓ`, `ℓ(θ̂_n) → ℓ(θ₀)` in probability](goal). -/
theorem component_consistent [IsFiniteMeasure μ] (θ₀ : E) (θn : ℕ → Ω → E)
    (hConsistent : ∀ ε > 0, Tendsto (fun n => μ {ω | ε < ‖θn n ω - θ₀‖}) atTop (𝓝 0))
    (ℓ : E →L[ℝ] ℝ) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |ℓ (θn n ω) - ℓ θ₀|}) atTop (𝓝 0) := by
  intro ε hε
  have h' := hConsistent (ε / (‖ℓ‖ + 1)) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hop := ℓ.le_opNorm (θn n ω - θ₀)
  rw [Real.norm_eq_abs, map_sub] at hop
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg ℓ, norm_nonneg (θn n ω - θ₀)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The sandwich.** [The limiting variance of `ℓ(θ̂)` is `E[(v ψ_{θ₀})²]` with `v = ℓ V⁻¹`](goal),
the bread–meat–bread form `v M vᵀ` with `M = E[ψ_{θ₀} ψ_{θ₀}ᵀ]` and `V` the expected Jacobian, for
[any smooth score and regularity package](hyp:reg) and [linear functional](hyp:ℓ). -/
theorem sandwich_variance {ψ : E → X → E} {θ₀ : E} (reg : SmoothZEstimatorRegularity ψ θ₀ P)
    (ℓ : E →L[ℝ] ℝ) :
    ∫ x, (ℓ (reg.influence x)) ^ 2 ∂P = ∫ x, ((ℓ.comp reg.jacobianInv) (ψ θ₀ x)) ^ 2 ∂P := by
  congr 1
  funext x
  simp [SmoothZEstimatorRegularity.influence]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The influence function of `τ̂` in a stacked score.** If [the `τ`-row of the expected
Jacobian is `Ḡ − ℓ`](hyp:hrow) (the score's `τ`-component is `g_β − τ`, and `Ḡ = E[∂_θ g_β]`),
then [the influence function of `ℓ(θ̂) = τ̂` is `ℓ(ψ_{θ₀}) + Ḡ(IF_θ)`](goal): the known-propensity
influence function `g_{β₀} − τ₀` plus a correction for estimating `β`. -/
theorem component_influence {ψ : E → X → E} {θ₀ : E} (reg : SmoothZEstimatorRegularity ψ θ₀ P)
    (ℓ G : E →L[ℝ] ℝ) (hrow : ℓ.comp reg.jacobian = G - ℓ) (x : X) :
    ℓ (reg.influence x) = ℓ (ψ θ₀ x) + G (reg.influence x) := by
  set y := ψ θ₀ x
  have hJ : reg.jacobian (reg.jacobianInv y) = y := by
    have := congrArg (fun T : E →L[ℝ] E => T y) reg.jacobian_inverse
    simpa [SmoothZEstimatorRegularity.jacobian] using this
  have hy : ℓ y = G (reg.jacobianInv y) - ℓ (reg.jacobianInv y) := by
    have := congrArg (fun T : E →L[ℝ] ℝ => T (reg.jacobianInv y)) hrow
    simpa [hJ] using this
  simp only [SmoothZEstimatorRegularity.influence, map_neg]
  linarith

end General

/-! ### Coordinates of the stacked parameter `θ = (β, τ)` -/

section Coord

/-- The stacked parameter space `θ = (β, τ) ∈ ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The `β` direction. -/
noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 1

/-- The `τ` direction. -/
noncomputable abbrev e1 : E2 := EuclideanSpace.single 1 1

/-- The `β` coordinate. -/
noncomputable abbrev p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The `τ` coordinate. -/
noncomputable abbrev p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj 1

@[simp] lemma p0_mk (a b : ℝ) : p0 (a • e0 + b • e1) = a := by simp

@[simp] lemma p1_mk (a b : ℝ) : p1 (a • e0 + b • e1) = b := by simp

lemma eq_mk (x : E2) : x = p0 x • e0 + p1 x • e1 := by
  ext i; fin_cases i <;> simp

lemma ext2 {x y : E2} (h0 : p0 x = p0 y) (h1 : p1 x = p1 y) : x = y := by
  rw [eq_mk x, eq_mk y, h0, h1]

lemma norm_mk_le (a b : ℝ) : ‖a • e0 + b • e1‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

lemma abs_p0_le (x : E2) : |p0 x| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x 0

/-- `exp` is Lipschitz with constant `e^M` on `(−∞, M]`. -/
lemma abs_exp_sub_exp_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  have he : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
    have := Real.add_one_le_exp (b - a)
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left this (Real.exp_pos a).le]
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab)]
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (sub_nonneg.2 hab))

end Coord

/-- [Integral against a finite design's measure](goal), for [any Banach-valued
statistic](hyp:f): `∫ f dD = ∑_z D(z) • f(z)`. -/
lemma integral_toMeasure_vec {O : Type*} [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (D : FiniteDesign O) (f : O → F) :
    ∫ x, f x ∂D.toMeasure = ∑ z, D.p z • f z := by
  rw [FiniteDesign.toMeasure, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (D.p_nonneg z)]
  · intro z _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-! ### Instance: an intercept-only logistic propensity -/

section Logistic

variable {O : Type*} [Fintype O] (tr : O → Bool) (num : O → ℝ)

/-- The [treatment indicator](goal) `A ∈ {0, 1}` of [an observation](hyp:tr). -/
def treated (o : O) : ℝ := if tr o then 1 else 0

omit [Fintype O] in
lemma treated_cases (o : O) : treated tr o = 0 ∨ treated tr o = 1 := by
  unfold treated; split_ifs <;> simp

/-- The [propensity estimating function](goal) `s_β = A(1 + e^{−β}) − 1 = A/σ(β) − 1`. Its
empirical root solves `σ(β̂) = Ā`, the same root as the logistic likelihood score `A − σ(β)`, which
it is not: its Jacobian is `−(1 − p̄)`, not `−p̄(1 − p̄)`, and the influence function of `τ̂` is the
same either way. -/
noncomputable def sc (β : ℝ) (o : O) : ℝ := treated tr o * (1 + Real.exp (-β)) - 1

/-- The [IPW statistic with the model propensity](goal), `g_β = N/e_β(A)`, where [`N`](hyp:num) is
the numerator of eq. (15) and `1/σ(β) = 1 + e^{−β}`, `1/(1 − σ(β)) = 1 + e^{β}`. -/
noncomputable def gβ (β : ℝ) (o : O) : ℝ :=
  num o * (treated tr o * (1 + Real.exp (-β)) + (1 - treated tr o) * (1 + Real.exp β))

/-- `∂_β s_β`. -/
noncomputable def sc' (β : ℝ) (o : O) : ℝ := -(treated tr o * Real.exp (-β))

/-- `∂_β g_β`. -/
noncomputable def g' (β : ℝ) (o : O) : ℝ :=
  num o * (-(treated tr o) * Real.exp (-β) + (1 - treated tr o) * Real.exp β)

/-- The [stacked score](goal) `ψ_θ(o) = (s_β(o), g_β(o) − τ)`. -/
noncomputable def ψ (θ : E2) (o : O) : E2 :=
  sc tr (p0 θ) o • e0 + (gβ tr num (p0 θ) o - p1 θ) • e1

/-- The [derivative of the stacked score in `θ`](goal). -/
noncomputable def D (θ : E2) (o : O) : E2 →L[ℝ] E2 :=
  (sc' tr (p0 θ) o • p0).smulRight e0 + (g' tr num (p0 θ) o • p0 - p1).smulRight e1

omit [Fintype O] in
lemma hasDerivAt_sc (β : ℝ) (o : O) : HasDerivAt (fun β => sc tr β o) (sc' tr β o) β := by
  have h := (Real.hasDerivAt_exp (-β)).comp β (hasDerivAt_neg β)
  refine (((h.const_add 1).const_mul (treated tr o)).sub_const 1).congr_deriv ?_
  unfold sc'; ring

omit [Fintype O] in
lemma hasDerivAt_gβ (β : ℝ) (o : O) : HasDerivAt (fun β => gβ tr num β o) (g' tr num β o) β := by
  have h := (Real.hasDerivAt_exp (-β)).comp β (hasDerivAt_neg β)
  refine ((((h.const_add 1).const_mul (treated tr o)).add
    (((Real.hasDerivAt_exp β).const_add 1).const_mul (1 - treated tr o))).const_mul
      (num o)).congr_deriv ?_
  unfold g'; ring

omit [Fintype O] in
/-- [The stacked score has derivative `D θ o` at every `θ`](goal). -/
lemma hasFDerivAt_ψ (θ : E2) (o : O) : HasFDerivAt (fun η => ψ tr num η o) (D tr num θ o) θ := by
  have hb : HasFDerivAt (fun η : E2 => p0 η) p0 θ := p0.hasFDerivAt
  have h1 := ((hasDerivAt_sc tr (p0 θ) o).comp_hasFDerivAt θ hb).smul_const e0
  have h2 := (((hasDerivAt_gβ tr num (p0 θ) o).comp_hasFDerivAt θ hb).sub
    p1.hasFDerivAt).smul_const e1
  exact h1.add h2

omit [Fintype O] in
lemma D_apply (θ : E2) (o : O) (v : E2) :
    D tr num θ o v = (sc' tr (p0 θ) o * p0 v) • e0
      + (g' tr num (p0 θ) o * p0 v - p1 v) • e1 := by
  refine ext2 ?_ ?_ <;> simp [D]

omit [Fintype O] in
/-- [The derivative is Lipschitz on the unit ball around any `θ₀`](goal), with envelope
`(1 + |N|)(e^{1−β₀} + e^{β₀+1})`. -/
lemma D_lipschitz (θ₀ : E2) (o : O) {θ θ' : E2} (hθ : θ ∈ Metric.closedBall θ₀ 1)
    (hθ' : θ' ∈ Metric.closedBall θ₀ 1) :
    ‖D tr num θ o - D tr num θ' o‖
      ≤ (1 + |num o|) * (Real.exp (1 - p0 θ₀) + Real.exp (p0 θ₀ + 1)) * ‖θ - θ'‖ := by
  set b := p0 θ
  set b' := p0 θ'
  set β₀ := p0 θ₀
  have hb : |b - β₀| ≤ 1 := by
    have := abs_p0_le (θ - θ₀); rw [map_sub] at this
    exact this.trans (by simpa [dist_eq_norm] using hθ)
  have hb' : |b' - β₀| ≤ 1 := by
    have := abs_p0_le (θ' - θ₀); rw [map_sub] at this
    exact this.trans (by simpa [dist_eq_norm] using hθ')
  have hbb : |b - b'| ≤ ‖θ - θ'‖ := by
    have := abs_p0_le (θ - θ'); rwa [map_sub] at this
  have hK1 : |Real.exp (-b) - Real.exp (-b')| ≤ Real.exp (1 - β₀) * |b - b'| := by
    have := abs_exp_sub_exp_le (a := -b) (b := -b') (M := 1 - β₀)
      (by linarith [(abs_le.1 hb).1]) (by linarith [(abs_le.1 hb').1])
    rwa [show -b - -b' = -(b - b') by ring, abs_neg] at this
  have hK2 : |Real.exp b - Real.exp b'| ≤ Real.exp (β₀ + 1) * |b - b'| :=
    abs_exp_sub_exp_le (by linarith [(abs_le.1 hb).2]) (by linarith [(abs_le.1 hb').2])
  set K := Real.exp (1 - β₀) + Real.exp (β₀ + 1)
  have hK1' : 0 ≤ Real.exp (1 - β₀) := (Real.exp_pos _).le
  have hK2' : 0 ≤ Real.exp (β₀ + 1) := (Real.exp_pos _).le
  have hds : |sc' tr b o - sc' tr b' o| ≤ K * |b - b'| := by
    unfold sc'
    rcases treated_cases tr o with h | h <;> rw [h]
    · simp; positivity
    · simp only [one_mul]
      rw [show -Real.exp (-b) - -Real.exp (-b') = -(Real.exp (-b) - Real.exp (-b')) by ring,
        abs_neg]
      nlinarith [abs_nonneg (b - b')]
  have hdg : |g' tr num b o - g' tr num b' o| ≤ |num o| * (K * |b - b'|) := by
    unfold g'
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases treated_cases tr o with h | h <;> rw [h]
    · simp only [neg_zero, zero_mul, sub_zero, one_mul, zero_add]
      nlinarith [abs_nonneg (b - b')]
    · simp only [neg_mul, one_mul, sub_self, zero_mul, add_zero]
      rw [show -Real.exp (-b) - -Real.exp (-b') = -(Real.exp (-b) - Real.exp (-b')) by ring,
        abs_neg]
      nlinarith [abs_nonneg (b - b')]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : (D tr num θ o - D tr num θ' o) v
      = ((sc' tr b o - sc' tr b' o) * p0 v) • e0 + ((g' tr num b o - g' tr num b' o) * p0 v)
      • e1 := by
    rw [show (D tr num θ o - D tr num θ' o) v = D tr num θ o v - D tr num θ' o v from rfl,
      D_apply, D_apply]
    refine ext2 ?_ ?_ <;> simp [b, b'] <;> ring
  rw [hv]
  refine (norm_mk_le _ _).trans ?_
  have hv0 := abs_p0_le v
  rw [abs_mul, abs_mul]
  have e1' : |sc' tr b o - sc' tr b' o| * |p0 v| ≤ K * ‖θ - θ'‖ * ‖v‖ :=
    mul_le_mul (hds.trans (mul_le_mul_of_nonneg_left hbb (by positivity))) hv0 (abs_nonneg _)
      (by positivity)
  have e2' : |g' tr num b o - g' tr num b' o| * |p0 v| ≤ |num o| * (K * ‖θ - θ'‖) * ‖v‖ :=
    mul_le_mul (hdg.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbb (by positivity)) (abs_nonneg _))) hv0 (abs_nonneg _)
      (by positivity)
  nlinarith [e1', e2']

variable (law : FiniteDesign O)

/-- The [treated fraction](goal) `p̄ = Pr(A = 1)` under [the cluster law](hyp:law). -/
noncomputable def pbar : ℝ := law.E (treated tr)

/-- The [logit](goal) `log(p/(1 − p))`. -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

lemma exp_neg_logit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Real.exp (-logit p) = (1 - p) / p := by
  unfold logit
  rw [Real.exp_neg, Real.exp_log (div_pos h0 (sub_pos.2 h1)), inv_div]

lemma exp_logit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Real.exp (logit p) = p / (1 - p) := by
  unfold logit
  rw [Real.exp_log (div_pos h0 (sub_pos.2 h1))]

/-- The [population propensity parameter](goal) `β₀ = logit p̄`, the root of `E s_β = 0`. -/
noncomputable def β₀ : ℝ := logit (pbar tr law)

/-- The [centre](goal) `τ₀ = E g_{β₀}`. -/
noncomputable def τ₀ : ℝ := law.E (gβ tr num (β₀ tr law))

/-- The [stacked target](goal) `θ₀ = (β₀, τ₀)`. -/
noncomputable def θ₀ : E2 := β₀ tr law • e0 + τ₀ tr num law • e1

/-- `A = E ∂_β s_{β₀}`. -/
noncomputable def Aj : ℝ := law.E (sc' tr (β₀ tr law))

/-- `Ḡ = E ∂_β g_{β₀}`, the sensitivity of eq. (15) to the propensity parameter. -/
noncomputable def Gj : ℝ := law.E (g' tr num (β₀ tr law))

/-- The [inverse Jacobian](goal): `v ↦ (A⁻¹ v₀, A⁻¹ Ḡ v₀ − v₁)`. -/
noncomputable def Jinv : E2 →L[ℝ] E2 :=
  ((Aj tr law)⁻¹ • p0).smulRight (e0 + Gj tr num law • e1) - p1.smulRight e1

variable {tr law}

section Pos

variable (hp0 : 0 < pbar tr law) (hp1 : pbar tr law < 1)
include hp0 hp1

lemma Aj_eq : Aj tr law = -(1 - pbar tr law) := by
  unfold Aj sc' β₀
  rw [FiniteDesign.E_neg, FiniteDesign.E_mul_const, exp_neg_logit hp0 hp1]
  unfold pbar at hp0 ⊢
  congr 1
  field_simp

lemma E_sc : law.E (sc tr (β₀ tr law)) = 0 := by
  unfold sc β₀
  rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_const, exp_neg_logit hp0 hp1]
  unfold pbar at hp0 ⊢
  field_simp
  ring

omit hp0 hp1 in
lemma p0_θ₀ : p0 (θ₀ tr num law) = β₀ tr law := by simp [θ₀]

omit hp0 hp1 in
lemma p1_θ₀ : p1 (θ₀ tr num law) = τ₀ tr num law := by simp [θ₀]

/-! #### The regularity package -/

variable [MeasurableSpace O] [MeasurableSingletonClass O]

omit [MeasurableSpace O] [MeasurableSingletonClass O] hp0 hp1 in
lemma Jinv_apply (v : E2) : Jinv tr num law v
    = ((Aj tr law)⁻¹ * p0 v) • e0 + ((Aj tr law)⁻¹ * Gj tr num law * p0 v - p1 v) • e1 := by
  refine ext2 ?_ ?_ <;> simp [Jinv]
  ring

omit hp0 hp1 in
lemma jacobian_eq (v : E2) :
    (∫ o, D tr num (θ₀ tr num law) o ∂law.toMeasure) v
      = (Aj tr law * p0 v) • e0 + (Gj tr num law * p0 v - p1 v) • e1 := by
  rw [integral_toMeasure_vec, sum_apply]
  simp only [smul_apply, D_apply, p0_θ₀]
  refine ext2 ?_ ?_
  · simp only [map_sum, map_smul, p0_mk, smul_eq_mul, Aj, FiniteDesign.E, Finset.sum_mul]
    exact Finset.sum_congr rfl fun o _ => by ring
  · simp only [map_sum, map_smul, p1_mk, smul_eq_mul, Gj, FiniteDesign.E, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ => (by ring : law.p x * (g' tr num (β₀ tr law) x * p0 v
      - p1 v) = law.p x * g' tr num (β₀ tr law) x * p0 v - law.p x * p1 v),
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, law.p_sum, one_mul]

/-- **The stacked logistic score satisfies the smooth Z-estimator regularity** whenever
[`0 < p̄ < 1`](hyp:hp0,hp1): identification `E ψ_{θ₀} = 0`, finite moments (finite observation
type), the derivative `D` everywhere, a Lipschitz derivative on the unit ball with envelope
`(1 + |N|)(e^{1−β₀} + e^{β₀+1})`, and the explicit inverse Jacobian `Jinv`. -/
noncomputable def reg : SmoothZEstimatorRegularity (ψ tr num) (θ₀ tr num law) law.toMeasure where
  identification := by
    rw [integral_toMeasure_vec]
    have h : ∑ o, law.p o • ψ tr num (θ₀ tr num law) o
        = law.E (sc tr (β₀ tr law)) • e0
          + law.E (fun o => gβ tr num (β₀ tr law) o - τ₀ tr num law) • e1 := by
      simp only [ψ, p0_θ₀, p1_θ₀]
      refine ext2 ?_ ?_ <;> simp [FiniteDesign.E]
    rw [h, E_sc hp0 hp1, FiniteDesign.E_sub, FiniteDesign.E_const]
    simp [τ₀]
  score_meas := measurable_of_finite _
  score_finite_var := Integrable.of_finite
  deriv := D tr num
  hasFDeriv := hasFDerivAt_ψ tr num
  deriv_at_target_meas := measurable_of_finite _
  deriv_at_target_integrable := Integrable.of_finite
  deriv_lipschitz := ⟨1, one_pos,
    fun o =>
      (1 + |num o|) * (Real.exp (1 - p0 (θ₀ tr num law)) + Real.exp (p0 (θ₀ tr num law) + 1)),
    measurable_of_finite _, Integrable.of_finite, fun o => by positivity,
    fun θ hθ θ' hθ' o => D_lipschitz tr num _ o hθ hθ'⟩
  jacobianInv := Jinv tr num law
  jacobian_inverse := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, jacobian_eq, Jinv_apply, ContinuousLinearMap.id_apply]
    have hA : Aj tr law ≠ 0 := by rw [Aj_eq hp0 hp1]; linarith
    refine ext2 ?_ ?_
    · simp only [p0_mk]; field_simp
    · simp only [p0_mk, p1_mk]; field_simp; ring

end Pos

/-! #### The estimator and its sample -/

variable [MeasurableSpace O] [MeasurableSingletonClass O]

variable (tr) in
/-- The [empirical treated fraction](goal) `Ā` of [`n` clusters](hyp:x). -/
noncomputable def zbar (n : ℕ) (x : Fin n → O) : ℝ := (∑ i, treated tr (x i)) / n

variable (tr) in
/-- **Eq. (16) with the estimated propensity, stacked.** [The root `θ̂ = (β̂, τ̂)`](goal) of the
empirical stacked equation when [`0 < Ā < 1`](hyp:x): `β̂ = logit Ā` (the logistic MLE) and
`τ̂ = n⁻¹ ∑ g_β̂(O_i)`, eq. (16) with `e_β̂`. When `Ā ∈ {0, 1}` no root exists and the value is `0`.
-/ noncomputable def est (n : ℕ) (x : Fin n → O) : E2 :=
  if 0 < zbar tr n x ∧ zbar tr n x < 1 then
    logit (zbar tr n x) • e0 + ((∑ i, gβ tr num (logit (zbar tr n x)) (x i)) / n) • e1
  else 0

omit [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O] in
variable (tr) in
/-- [`θ̂` solves the empirical stacked equation exactly](goal) when [`0 < Ā < 1`](hyp:h). -/
lemma est_root (n : ℕ) (x : Fin n → O) (h : 0 < zbar tr n x ∧ zbar tr n x < 1) :
    ∑ i, ψ tr num (est tr num n x) (x i) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    intro h0; rw [zbar, h0, div_zero] at h; exact lt_irrefl _ h.1
  have hs : ∑ i, treated tr (x i) = zbar tr n x * n := by rw [zbar]; field_simp
  have hz0 := h.1.ne'
  rw [est]
  simp only [h.1, h.2, and_self, ite_true]
  refine ext2 ?_ ?_
  · rw [map_sum]
    simp only [ψ, p0_mk, sc, exp_neg_logit h.1 h.2, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, map_zero]
    field_simp
    ring
  · rw [map_sum]
    simp only [ψ, p0_mk, p1_mk, map_zero, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S : IIDSample Ω O μ law.toMeasure)

variable (tr) in
/-- The [estimator on the first `n` clusters of the sample](goal). -/
noncomputable def θhat (n : ℕ) (ω : Ω) : E2 := est tr num n (S.sampleVector n ω)

omit [MeasurableSingletonClass O] [IsProbabilityMeasure μ] in
lemma zbar_sample (n : ℕ) (ω : Ω) :
    zbar tr n (S.sampleVector n ω) = sampleMean (treated tr) S.Z n ω := by
  unfold zbar sampleMean IIDSample.sampleVector
  rw [Fin.sum_univ_eq_sum_range (fun i => treated tr (S.Z i ω)) n]

omit [MeasurableSingletonClass O] [IsProbabilityMeasure μ] in
lemma gsum_sample (b : ℝ) (n : ℕ) (ω : Ω) :
    (∑ i, gβ tr num b (S.sampleVector n ω i)) / n
      = (1 + Real.exp (-b)) * sampleMean (fun o => num o * treated tr o) S.Z n ω
        + (1 + Real.exp b) * sampleMean (fun o => num o * (1 - treated tr o)) S.Z n ω := by
  unfold sampleMean IIDSample.sampleVector
  rw [Fin.sum_univ_eq_sum_range (fun i => gβ tr num b (S.Z i ω)) n]
  unfold gβ
  rw [Finset.sum_congr rfl fun i _ => (by ring :
      num (S.Z i ω) * (treated tr (S.Z i ω) * (1 + Real.exp (-b))
        + (1 - treated tr (S.Z i ω)) * (1 + Real.exp b))
      = (1 + Real.exp (-b)) * (num (S.Z i ω) * treated tr (S.Z i ω))
        + (1 + Real.exp b) * (num (S.Z i ω) * (1 - treated tr (S.Z i ω)))),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- [The strong law for any statistic of the sample](goal). -/
lemma slln (h : O → ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => sampleMean h S.Z n ω) atTop (𝓝 (law.E h)) := by
  have hX0 : AEMeasurable (S.Z 0) μ := (S.meas 0).aemeasurable
  rw [← integral_eq_E law h hX0 S.law]
  exact sampleMean_ae_tendsto h (measurable_of_finite h) S.Z S.indep
    (fun k => (S.identDist k).symm) ((memLp_of_fintype h hX0 1).integrable le_rfl)

omit [IsProbabilityMeasure μ] in
lemma measurable_θhat (n : ℕ) : Measurable (θhat tr num S n) :=
  (measurable_of_finite (est tr num n)).comp (Measurable.of_eval fun i => S.meas i)

omit [IsProbabilityMeasure μ] in
lemma measurable_sampleMean (h : O → ℝ) (n : ℕ) : Measurable (fun ω => sampleMean h S.Z n ω) := by
  unfold sampleMean
  exact (Finset.measurable_sum _ fun i _ => (measurable_of_finite h).comp (S.meas i)).div_const _

section Asymptotics

variable (hp0 : 0 < pbar tr law) (hp1 : pbar tr law < 1)
include hp0 hp1

/-- **Consistency, almost surely.** [`θ̂_n → θ₀ = (β₀, τ₀)` almost surely](goal) when
[`0 < p̄ < 1`](hyp:hp0,hp1): `Ā → p̄` by the strong law, so eventually a root exists, and
`β̂ = logit Ā` and `τ̂ = (1 + e^{−β̂}) n⁻¹∑ N A + (1 + e^{β̂}) n⁻¹∑ N (1 − A)` are continuous in
sample means. -/
theorem logit_consistent_ae :
    ∀ᵐ ω ∂μ, Tendsto (fun n => θhat tr num S n ω) atTop (𝓝 (θ₀ tr num law)) := by
  filter_upwards [slln S (treated tr), slln S (fun o => num o * treated tr o),
    slln S (fun o => num o * (1 - treated tr o))] with ω hz h1 h0
  have hz' : Tendsto (fun n => sampleMean (treated tr) S.Z n ω) atTop (𝓝 (pbar tr law)) := hz
  have hev : ∀ᶠ n in atTop, 0 < sampleMean (treated tr) S.Z n ω
      ∧ sampleMean (treated tr) S.Z n ω < 1 := hz'.eventually (Ioo_mem_nhds hp0 hp1)
  have hβ : Tendsto (fun n => logit (sampleMean (treated tr) S.Z n ω)) atTop
      (𝓝 (β₀ tr law)) :=
    (hz'.div (tendsto_const_nhds.sub hz') (sub_pos.2 hp1).ne').log
      (div_pos hp0 (sub_pos.2 hp1)).ne'
  have hlim := (hβ.smul_const e0).add (((((tendsto_const_nhds (x := (1 : ℝ))).add
    ((Real.continuous_exp.tendsto _).comp hβ.neg)).mul h1).add
    (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto _).comp hβ)).mul h0)).smul_const e1)
  have hτ : (1 + Real.exp (-β₀ tr law)) * law.E (fun o => num o * treated tr o)
      + (1 + Real.exp (β₀ tr law)) * law.E (fun o => num o * (1 - treated tr o))
      = τ₀ tr num law := by
    unfold τ₀ gβ
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_const_mul, ← FiniteDesign.E_add]
    exact law.E_congr fun o => by ring
  rw [hτ] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with n hn
  simp only [Function.comp_apply]
  rw [θhat, est, zbar_sample]
  simp only [hn.1, hn.2, and_self, ite_true]
  rw [gsum_sample]

/-- **Consistency in probability** of [`θ̂`](goal), the form `hConsistent` of the Z-estimator
theorem. -/
theorem logit_consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < ‖θhat tr num S n ω - θ₀ tr num law‖}) atTop (𝓝 0) := by
  have hm := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_θhat num S n).aestronglyMeasurable) (logit_consistent_ae num S hp0 hp1))
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hm ε hε) (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **The estimating-equation residual is negligible**: [`n^{-1/2} ∑_{i<n} ψ_θ̂(O_i) = o_p(1)`
](goal), the hypothesis `hMoment`. It vanishes exactly on `{0 < Ā < 1}`, whose probability tends to
one. -/
theorem logit_residual :
    IsLittleOp (fun n ω => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ψ tr num (θhat tr num S n ω) (S.Z i ω)‖)
      (fun _ => (1 : ℝ)) μ := by
  have hm := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_sampleMean S (treated tr) n).aestronglyMeasurable) (slln S (treated tr)))
  intro ε hε
  have hη : 0 < min (pbar tr law) (1 - pbar tr law) := lt_min hp0 (sub_pos.2 hp1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hm _ hη) (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, mul_one] at hω ⊢
  by_contra hlt
  push Not at hlt
  rw [Real.dist_eq, show law.E (treated tr) = pbar tr law from rfl] at hlt
  have hlt' := abs_lt.1 (lt_of_lt_of_le hlt (min_le_left _ _))
  have hlt'' := abs_lt.1 (lt_of_lt_of_le hlt (min_le_right _ _))
  have hin : 0 < zbar tr n (S.sampleVector n ω) ∧ zbar tr n (S.sampleVector n ω) < 1 := by
    rw [zbar_sample]; constructor <;> linarith [hlt'.1, hlt''.2]
  have h0 : ∑ i ∈ Finset.range n, ψ tr num (θhat tr num S n ω) (S.Z i ω) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ψ tr num (θhat tr num S n ω) (S.Z i ω)) n]
    exact est_root tr num n _ hin
  rw [h0, smul_zero, norm_zero, norm_zero] at hω
  linarith

/-- **The influence function of `τ̂`.** [`IF_τ = g_{β₀} − τ₀ + Ḡ s_{β₀}/(1 − p̄)`](goal): the
known-propensity influence function `g_{β₀} − τ₀` plus the correction `Ḡ · IF_β` for estimating
the propensity, with `IF_β = s_{β₀}/(1 − p̄) = (A − p̄)/(p̄(1 − p̄))`. -/
theorem logit_tau_influence (o : O) :
    p1 ((reg num hp0 hp1).influence o)
      = gβ tr num (β₀ tr law) o - τ₀ tr num law
        + Gj tr num law / (1 - pbar tr law) * sc tr (β₀ tr law) o := by
  show p1 (-(Jinv tr num law (ψ tr num (θ₀ tr num law) o))) = _
  rw [map_neg, Jinv_apply, p1_mk]
  simp only [ψ, p0_θ₀, p1_θ₀, p0_mk, p1_mk, Aj_eq hp0 hp1]
  have : 1 - pbar tr law ≠ 0 := (sub_pos.2 hp1).ne'
  field_simp
  ring

/-- **§5.2 (l. 321): asymptotic normality with the estimated propensity.** With the
intercept-only logistic model and [`0 < p̄ < 1`](hyp:hp0,hp1), [`√n(τ̂_n − τ₀)` converges in
distribution to `N(0, σ²_est)`, `σ²_est = E[(g_{β₀} − τ₀ + Ḡ s_{β₀}/(1 − p̄))²]`](goal). No
hypothesis of the Z-estimator theorem is assumed: regularity, consistency and the residual are
all proved. -/
theorem logit_asymp_normal :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (p1 (θhat tr num S n ω) - τ₀ tr num law)) atTop id
      (fun _ => μ) (gaussianReal 0 (law.E (fun o => (gβ tr num (β₀ tr law) o - τ₀ tr num law
        + Gj tr num law / (1 - pbar tr law) * sc tr (β₀ tr law) o) ^ 2)).toNNReal) := by
  have h := component_tendsto_normal (ψ tr num) (θ₀ tr num law) law.toMeasure (reg num hp0 hp1) S
    (θhat tr num S) (logit_consistent num S hp0 hp1) (logit_residual num S hp0 hp1)
    (fun n => (measurable_θhat num S n).aemeasurable) p1
  rw [p1_θ₀, FiniteDesign.integral_toMeasure] at h
  rwa [law.E_congr fun o => by rw [logit_tau_influence num hp0 hp1 o]] at h

/-- **§5.2 (l. 321): consistency with the estimated propensity.** [`τ̂_n → τ₀` in
probability](goal). -/
theorem logit_tau_consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |p1 (θhat tr num S n ω) - τ₀ tr num law|}) atTop
      (𝓝 0) := by
  have h := component_consistent (θ₀ tr num law) (θhat tr num S) (logit_consistent num S hp0 hp1) p1
  rwa [p1_θ₀] at h

omit [MeasurableSpace O] [MeasurableSingletonClass O] in
/-- **Estimating the propensity reduces the asymptotic variance.** [`σ²_est = Var g_{β₀} −
Ḡ²/(p̄(1 − p̄))`](goal), where `Var g_{β₀}` is the asymptotic variance of eq. (16) with the
propensity known to be `e_{β₀}` (`sampleMean_clt`). The pointwise identities behind it are
`g_{β₀} s_{β₀} = −∂_β g_{β₀}/p̄` and `s_{β₀}² = A u² + 1 − A` with `u = (1 − p̄)/p̄`. -/
theorem logit_variance_reduction :
    law.E (fun o => (gβ tr num (β₀ tr law) o - τ₀ tr num law
        + Gj tr num law / (1 - pbar tr law) * sc tr (β₀ tr law) o) ^ 2)
      = law.Var (gβ tr num (β₀ tr law)) - Gj tr num law ^ 2
      / (pbar tr law * (1 - pbar tr law)) := by
  set pb := pbar tr law with hpb
  set k := Gj tr num law / (1 - pb)
  set τ := τ₀ tr num law
  have hq : 1 - pb ≠ 0 := (sub_pos.2 hp1).ne'
  have hu : Real.exp (-β₀ tr law) = (1 - pb) / pb := exp_neg_logit hp0 hp1
  have hv : Real.exp (β₀ tr law) = pb / (1 - pb) := exp_logit hp0 hp1
  have hpt : ∀ o, (gβ tr num (β₀ tr law) o - τ + k * sc tr (β₀ tr law) o) ^ 2
      = (gβ tr num (β₀ tr law) o - τ) ^ 2 + (-2 * k / pb) * g' tr num (β₀ tr law) o
        + (-2 * k * τ) * sc tr (β₀ tr law) o
        + (k ^ 2 * ((1 - pb) / pb) ^ 2 - k ^ 2) * treated tr o + k ^ 2 := by
    intro o
    unfold gβ sc g'
    rw [hu, hv]
    rcases treated_cases tr o with h | h <;> rw [h] <;> field_simp <;> ring
  rw [law.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
    FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_const, E_sc hp0 hp1]
  have hG : law.E (g' tr num (β₀ tr law)) = Gj tr num law := rfl
  have hT : law.E (treated tr) = pb := rfl
  have hV : law.Var (gβ tr num (β₀ tr law)) = law.E (fun o => (gβ tr num (β₀ tr law) o - τ) ^ 2) :=
    rfl
  rw [hG, hT, hV]
  simp only [k]
  field_simp
  ring

omit [MeasurableSpace O] [MeasurableSingletonClass O] in
/-- [`σ²_est ≤ Var g_{β₀}`](goal): plugging in the estimated propensity is never worse
asymptotically than plugging in the true one. -/
theorem logit_variance_le :
    law.E (fun o => (gβ tr num (β₀ tr law) o - τ₀ tr num law
        + Gj tr num law / (1 - pbar tr law) * sc tr (β₀ tr law) o) ^ 2)
      ≤ law.Var (gβ tr num (β₀ tr law)) := by
  rw [logit_variance_reduction num hp0 hp1]
  have : 0 ≤ Gj tr num law ^ 2 / (pbar tr law * (1 - pbar tr law)) :=
    div_nonneg (sq_nonneg _) (mul_pos hp0 (sub_pos.2 hp1)).le
  linarith

end Asymptotics

end Logistic

/-! ### The bridge to eq. (15) -/

section Bridge

/-- The [logistic function](goal) `σ(β) = 1/(1 + e^{−β})`. -/
noncomputable def sig (β : ℝ) : ℝ := 1 / (1 + Real.exp (-β))

lemma sig_logit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : sig (logit p) = p := by
  unfold sig
  rw [exp_neg_logit h0 h1]
  have : 1 - p ≠ 0 := (sub_pos.2 h1).ne'
  field_simp
  ring

variable {Sz : Type*} {Ωc : Sz → Type*} {N M C : Sz → Type*} [∀ s, Fintype (N s)]
  [∀ s, Fintype (M s)]

/-- [Eq. (15) is its numerator divided by the cluster propensity](goal): the propensity
`e_s(c ω, z)` does not depend on the outcome unit `j`. -/
lemma clusterIPW_div (c : ∀ s, Ωc s → C s) (π : ∀ s, Alloc (Sfull (N := N) (M := M) s))
    (key : ∀ s, (j : M s) → ↥(Sfull (N := N) (M := M) s j))
    (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := N) (M := M) s) j → ℝ)
    (e : ∀ s, C s → (N s → Bool) → ℝ) (a : Bool) (o : ZObs Ωc N) :
    clusterIPW c π key Y e a o
      = clusterIPW c π key Y (fun _ _ _ => 1) a o / e o.1 (c o.1 o.2.1) o.2.2 := by
  unfold clusterIPW
  simp only [div_one]
  rw [← Finset.sum_div]
  ring

/-- The [intercept-only logistic propensity model](goal) for one interventional unit per
cluster: `e_β(1) = σ(β)`, `e_β(0) = 1 − σ(β)`, whatever the size class and covariates. It is
correctly specified only when the true propensity is constant; see `Sat.eModelS` for the
covariate-dependent model. -/
noncomputable def eModel (β : ℝ) : ∀ s, C s → (Fin 1 → Bool) → ℝ :=
  fun _ _ z => if z 0 then sig β else 1 - sig β

variable (c : ∀ s, Ωc s → C s)
  (π : ∀ s, Alloc (Sfull (N := fun _ => Fin 1) (M := M) s))
  (key : ∀ s, (j : M s) → ↥(Sfull (N := fun _ => Fin 1) (M := M) s j))
  (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := fun _ => Fin 1) (M := M) s) j → ℝ)
  (a : Bool)

/-- The [treatment of the cluster's interventional unit](goal). -/
def ztr (o : ZObs Ωc (fun _ : Sz => Fin 1)) : Bool := o.2.2 0

/-- The [numerator of eq. (15)](goal): eq. (15) with the propensity replaced by one. -/
noncomputable def znum (o : ZObs Ωc (fun _ : Sz => Fin 1)) : ℝ :=
  clusterIPW c π key Y (fun _ _ _ => 1) a o

/-- **`g_β` is eq. (15) with the model propensity.** [`g_β(o) = Ŷ^k` computed with `e_β` in place
of the propensity](goal). -/
lemma gβ_eq_clusterIPW (β : ℝ) (o : ZObs Ωc (fun _ : Sz => Fin 1)) :
    gβ ztr (znum c π key Y a) β o = clusterIPW c π key Y (eModel β) a o := by
  rw [clusterIPW_div]
  unfold gβ treated eModel sig znum ztr
  have he : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  by_cases h : o.2.2 0
  · simp only [h, ite_true]
    field_simp
    ring
  · simp only [h, Bool.false_eq_true, ite_false]
    have h1 : 1 - 1 / (1 + Real.exp (-β)) = Real.exp (-β) / (1 + Real.exp (-β)) := by
      field_simp; ring
    rw [h1]
    field_simp
    linear_combination (clusterIPW c π key Y (fun _ _ _ => 1) a o) * he

variable [Fintype Sz] [∀ s, Fintype (Ωc s)] [∀ s, DecidableEq (C s)]
  (w : FiniteDesign Sz) (P : ∀ s, FiniteDesign (Ωc s × (Fin 1 → Bool)))

/-- **Identification under correct specification.** Under [ignorability and positivity in
every size class](hyp:hI,hpos), if [the model propensity at the population parameter `β₀` equals
the true propensity on the support](hyp:hspec) (for this model, a constant propensity), then [the
centre `τ₀ = E g_{β₀}` of the estimated-propensity eq. (16) is the super-population estimand
`E[Ȳ^k(A_{i*} = a, α)]`](goal). -/
theorem logit_identification (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hspec : ∀ o, (mixLaw w P).p o ≠ 0 →
      knownProp c P o.1 (c o.1 o.2.1) o.2.2
        = eModel (β₀ ztr (mixLaw w P)) o.1 (c o.1 o.2.1) o.2.2) :
    τ₀ ztr (znum c π key Y a) (mixLaw w P) = (mixLaw w P).E (clusterTarget π key Y a) := by
  rw [← E_clusterIPW c π key Y w P a hI hpos]
  unfold τ₀ FiniteDesign.E
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases hp : (mixLaw w P).p o = 0
  · simp [hp]
  rw [gβ_eq_clusterIPW, clusterIPW_div c π key Y (eModel _),
    clusterIPW_div c π key Y (knownProp c P), hspec o hp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S : IIDSample Ω (ZObs Ωc (fun _ : Sz => Fin 1)) μ (mixLaw w P).toMeasure)

/-- **§5.2 (l. 321), estimated propensity, intercept-only model.** For iid clusters with one
interventional unit each and [both treatments possible](hyp:hp0,hp1), estimate the propensity by
the intercept-only logistic model and plug it into eq. (16). Under [ignorability, positivity and
correct specification](hyp:hI,hpos,hspec), which for this model means a constant true
propensity, [`√K(τ̂_K − E[Ȳ^k(A_{i*} = a, α)])` converges in distribution to
`N(0, σ²_est)`](goal), with `σ²_est` the sandwich variance of `logit_asymp_normal`, at most the
known-propensity variance (`logit_variance_le`). `Sat.sat_estimated_asymp_normal` is the
covariate-dependent version. -/
theorem estimated_asymp_normal (hp0 : 0 < pbar ztr (mixLaw w P))
    (hp1 : pbar ztr (mixLaw w P) < 1) (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hspec : ∀ o, (mixLaw w P).p o ≠ 0 →
      knownProp c P o.1 (c o.1 o.2.1) o.2.2
        = eModel (β₀ ztr (mixLaw w P)) o.1 (c o.1 o.2.1) o.2.2) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (p1 (θhat ztr (znum c π key Y a) S n ω)
        - (mixLaw w P).E (clusterTarget π key Y a))) atTop id (fun _ => μ)
      (gaussianReal 0 ((mixLaw w P).E (fun o =>
        (gβ ztr (znum c π key Y a) (β₀ ztr (mixLaw w P)) o - τ₀ ztr (znum c π key Y a) (mixLaw w P)
          + Gj ztr (znum c π key Y a) (mixLaw w P) / (1 - pbar ztr (mixLaw w P))
            * sc ztr (β₀ ztr (mixLaw w P)) o) ^ 2)).toNNReal) := by
  rw [← logit_identification c π key Y a w P hI hpos hspec]
  exact logit_asymp_normal (znum c π key Y a) S hp0 hp1

/-- **§5.2 (l. 321), estimated propensity: consistency.** Under the hypotheses of
`estimated_asymp_normal`, [`τ̂_K → E[Ȳ^k(A_{i*} = a, α)]` in probability](goal). -/
theorem estimated_consistent (hp0 : 0 < pbar ztr (mixLaw w P))
    (hp1 : pbar ztr (mixLaw w P) < 1) (hI : ∀ s, w.p s ≠ 0 → Ignorable (P s) (c s))
    (hpos : ∀ s, w.p s ≠ 0 → Positivity (P s) (c s))
    (hspec : ∀ o, (mixLaw w P).p o ≠ 0 →
      knownProp c P o.1 (c o.1 o.2.1) o.2.2
        = eModel (β₀ ztr (mixLaw w P)) o.1 (c o.1 o.2.1) o.2.2) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |p1 (θhat ztr (znum c π key Y a) S n ω)
      - (mixLaw w P).E (clusterTarget π key Y a)|}) atTop (𝓝 0) := by
  rw [← logit_identification c π key Y a w P hI hpos hspec]
  exact logit_tau_consistent (znum c π key Y a) S hp0 hp1

end Bridge

end Estimated
end ZP
end ExperimentLib
