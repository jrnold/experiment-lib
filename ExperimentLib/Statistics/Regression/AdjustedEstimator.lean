module

public import ExperimentLib.Statistics.Asymptotics.BoundedInProbability
public import ExperimentLib.Statistics.Asymptotics.IndependentSum
public import ExperimentLib.Statistics.Asymptotics.SampleMean
public import ExperimentLib.Statistics.Regression.OptimalCommonAdjustment
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic variance of a covariate-adjusted two-sample estimator

A two-arm experiment draws `⌈n λ₁⌉` treated units, i.i.d. copies of `(X, Y(1))`, and
`⌈n λ₀⌉` control units, i.i.d. copies of `(X, Y(0))`, all independent; `Y(w) ∈ ℝ^p`. For a
covariate map `g : 𝒳 → ℝ^q` and a smooth `h` with the cancellation property
`h(a, b, c, c) = f(a, b)`, the adjusted estimator `h(Ȳ₁, Ȳ₀, Ḡ₁, Ḡ₀)` estimates
`δ = f(μ₁, μ₀)`. This file computes its asymptotic variance and the adjustment that
minimizes it (Theorem 3 of [najmi2026]):

`VarDM = λ₁⁻¹ Var(v_a Y(1) - v_g g(X)) + λ₀⁻¹ Var(v_b Y(0) + v_g g(X))`,

where `v_a, v_b` are the partial derivatives of `f` at `(μ₁, μ₀)` and `v_g` is the partial
derivative of `h` in its last argument at `(μ₁, μ₀, μ_g, μ_g)`. With `F = v_g g(X)` and
`F* = (1 - γ) E[v_a Y(1) | X] - γ E[v_b Y(0) | X]`, `γ = λ₁ / (λ₁ + λ₀)`,

`VarDM = VarDM* + (1/λ₁ + 1/λ₀) Var(F - F*)`,

so `VarDM` is minimal exactly when `F = F* + c` for a constant `c`.

## Main definitions

* `vecMean Z N`: the mean of `Z 0, …, Z (N - 1)` in a vector space.
* `IsTwoArmSample`: the sampling model.
* `IsAdjustment`: the regularity of an adjustment `(g, h, L)`.
* `adjustedEstimator h g r₁ r₀ T C n`: `h(Ȳ₁, Ȳ₀, Ḡ₁, Ḡ₀)` with arm sizes `⌈n r_w⌉₊`.
* `optimalScalarAdjustment`: `F*(x) = (1 - γ) φ₁ x - γ φ₀ x`.

## Main results

* `partialC_eq_neg_partialD`: cancellation forces `∂_c h = -∂_d h`.
* `hasAsymptoticLaw_adjustedEstimator`, `hasAsymptoticVariance_adjustedEstimator`: the
  asymptotic law and variance (Theorem 3, existence and formula).
* `asymptoticVariance_adjustedEstimator_eq_add`: `VarDM = VarDM* + (1/λ₁ + 1/λ₀) Var(F - F*)`.
* `asymptoticVariance_adjustedEstimator_le`: an adjustment with `v_g g* = F*` minimizes.
* `asymptoticVariance_adjustedEstimator_eq_min_iff`: the minimizers are `F = F* + c`.
* `hasAsymptoticVariance_additive_scalar`: the scalar `g = F*` with the additive
  `h(a, b, c, d) = f(a, b) - c + d` attains the minimum.
* `asymptoticVariance_comp_adjustedEstimator`: `VarDM{t(M)} = t'(δ)² VarDM{M}` (Theorem 4).

## Implementation notes

The paper's proof stacks the four means and applies the multivariate delta method. Mathlib has
no multivariate central limit theorem; PaperLib's
(`tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian`) is not built here, and it
covers one i.i.d. sequence of `n` draws rather than two arms of sizes `⌈nλ₁⌉`, `⌈nλ₀⌉`. So the
proof linearizes instead: each coordinate of `√n (Z_n - β)` has a root-`n` law (Theorem 2), so
`√n (Z_n - β)` is bounded in probability, so `√n (h(Z_n) - h(β)) - L(√n (Z_n - β)) → 0`; and
`L(Z_n - β)` is the sum of a treated-arm mean and an independent control-arm mean, whose law is
given by Theorem 2 and Lemma 2.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter ExperimentLib.Statistics.Asymptotics
open scoped Topology

namespace ExperimentLib.Statistics.Regression

section Partials

variable {E₁ E₂ E₃ E₄ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]

/-- The partial derivative in the first argument of `L : E₁ × E₂ × E₃ × E₄ →L ℝ`. -/
noncomputable def partialA (L : E₁ × E₂ × E₃ × E₄ →L[ℝ] ℝ) : E₁ →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.inl ℝ E₁ (E₂ × E₃ × E₄))

/-- The partial derivative in the second argument. -/
noncomputable def partialB (L : E₁ × E₂ × E₃ × E₄ →L[ℝ] ℝ) : E₂ →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃ × E₄)).comp
    (ContinuousLinearMap.inl ℝ E₂ (E₃ × E₄)))

/-- The partial derivative in the third argument. -/
noncomputable def partialC (L : E₁ × E₂ × E₃ × E₄ →L[ℝ] ℝ) : E₃ →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃ × E₄)).comp
    ((ContinuousLinearMap.inr ℝ E₂ (E₃ × E₄)).comp (ContinuousLinearMap.inl ℝ E₃ E₄)))

/-- The partial derivative in the fourth argument (`v_g` in [najmi2026]). -/
noncomputable def partialD (L : E₁ × E₂ × E₃ × E₄ →L[ℝ] ℝ) : E₄ →L[ℝ] ℝ :=
  L.comp ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃ × E₄)).comp
    ((ContinuousLinearMap.inr ℝ E₂ (E₃ × E₄)).comp (ContinuousLinearMap.inr ℝ E₃ E₄)))

lemma apply_eq_partials (L : E₁ × E₂ × E₃ × E₄ →L[ℝ] ℝ) (a : E₁) (b : E₂) (c : E₃) (d : E₄) :
    L (a, b, c, d) = partialA L a + partialB L b + partialC L c + partialD L d := by
  have : ((a, b, c, d) : E₁ × E₂ × E₃ × E₄) =
      (a, 0, 0, 0) + (0, b, 0, 0) + (0, 0, c, 0) + (0, 0, 0, d) := by simp
  rw [this, map_add, map_add, map_add]
  rfl

/-- **Cancellation**: if `h(a, b, c, c) = f(a, b)` for all `a, b, c` and `h` has derivative `L`
at `(a₀, b₀, c₀, c₀)`, then the partial derivatives in the last two arguments are opposite. -/
lemma partialC_eq_neg_partialD {f : E₁ × E₂ → ℝ} {h : E₁ × E₂ × E₃ × E₃ → ℝ}
    {L : E₁ × E₂ × E₃ × E₃ →L[ℝ] ℝ} {a₀ : E₁} {b₀ : E₂} {c₀ : E₃}
    (hh : HasFDerivAt h L (a₀, b₀, c₀, c₀)) (hcancel : ∀ a b c, h (a, b, c, c) = f (a, b))
    (c : E₃) : partialC L c = -partialD L c := by
  have hin : HasFDerivAt (fun c : E₃ ↦ ((a₀, b₀, c, c) : E₁ × E₂ × E₃ × E₃))
      ((0 : E₃ →L[ℝ] E₁).prod ((0 : E₃ →L[ℝ] E₂).prod
        ((ContinuousLinearMap.id ℝ E₃).prod (ContinuousLinearMap.id ℝ E₃)))) c₀ :=
    (hasFDerivAt_const a₀ c₀).prodMk ((hasFDerivAt_const b₀ c₀).prodMk
      ((hasFDerivAt_id c₀).prodMk (hasFDerivAt_id c₀)))
  have hcomp := hh.comp c₀ hin
  have hconst : HasFDerivAt (fun c : E₃ ↦ h (a₀, b₀, c, c)) (0 : E₃ →L[ℝ] ℝ) c₀ := by
    simp_rw [hcancel]
    exact hasFDerivAt_const _ _
  have h0 := congrArg (fun T : E₃ →L[ℝ] ℝ ↦ T c) (hcomp.unique hconst)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] at h0
  rw [apply_eq_partials] at h0
  simp only [map_zero, zero_add] at h0
  linarith

/-- **Cancellation**: the derivative of `f` at `(a₀, b₀)` is `(∂_a h, ∂_b h)`. -/
lemma partialA_partialB_eq {f : E₁ × E₂ → ℝ} {h : E₁ × E₂ × E₃ × E₃ → ℝ}
    {L : E₁ × E₂ × E₃ × E₃ →L[ℝ] ℝ} {Lf : E₁ × E₂ →L[ℝ] ℝ} {a₀ : E₁} {b₀ : E₂} {c₀ : E₃}
    (hh : HasFDerivAt h L (a₀, b₀, c₀, c₀)) (hcancel : ∀ a b c, h (a, b, c, c) = f (a, b))
    (hf : HasFDerivAt f Lf (a₀, b₀)) :
    partialA L = Lf.comp (ContinuousLinearMap.inl ℝ E₁ E₂) ∧
      partialB L = Lf.comp (ContinuousLinearMap.inr ℝ E₁ E₂) := by
  have hin : HasFDerivAt (fun z : E₁ × E₂ ↦ ((z.1, z.2, c₀, c₀) : E₁ × E₂ × E₃ × E₃))
      ((ContinuousLinearMap.fst ℝ E₁ E₂).prod ((ContinuousLinearMap.snd ℝ E₁ E₂).prod
        ((0 : E₁ × E₂ →L[ℝ] E₃).prod (0 : E₁ × E₂ →L[ℝ] E₃)))) (a₀, b₀) :=
    (hasFDerivAt_fst).prodMk ((hasFDerivAt_snd).prodMk
      ((hasFDerivAt_const c₀ _).prodMk (hasFDerivAt_const c₀ _)))
  have hcomp := hh.comp (a₀, b₀) hin
  have hfeq : (fun z : E₁ × E₂ ↦ h (z.1, z.2, c₀, c₀)) = f := by
    funext z; exact hcancel z.1 z.2 c₀
  rw [Function.comp_def, hfeq] at hcomp
  have huniq := hcomp.unique hf
  constructor
  · ext a
    have := congrArg (fun T : E₁ × E₂ →L[ℝ] ℝ ↦ T (a, 0)) huniq
    refine Eq.trans ?_ this
    simp [partialA]
    rfl
  · ext b
    have := congrArg (fun T : E₁ × E₂ →L[ℝ] ℝ ↦ T (0, b)) huniq
    refine Eq.trans ?_ this
    simp [partialB]
    rfl

end Partials

section VecMean

variable {Ω : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The mean of the first `N` terms of a sequence of random vectors. -/
noncomputable def vecMean (Z : ℕ → Ω → E) (N : ℕ) (ω : Ω) : E :=
  (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, Z k ω

lemma linearMap_vecMean (ℓ : E →ₗ[ℝ] ℝ) (Z : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    ℓ (vecMean Z N ω) = sampleMean (fun k ω ↦ ℓ (Z k ω)) N ω := by
  simp [vecMean, sampleMean, map_sum, smul_eq_mul]

lemma vecMean_apply {d : ℕ} (Z : ℕ → Ω → Fin d → ℝ) (N : ℕ) (ω : Ω) (i : Fin d) :
    vecMean Z N ω i = sampleMean (fun k ω ↦ Z k ω i) N ω := by
  simp [vecMean, sampleMean, Finset.sum_apply]

lemma aemeasurable_vecMean {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {Z : ℕ → Ω → Fin d → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) (N : ℕ) :
    AEMeasurable (vecMean Z N) P := by
  unfold vecMean
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦ hZ k).const_smul ((N : ℝ)⁻¹)

lemma sampleMean_add (U V : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    sampleMean (fun k ω ↦ U k ω + V k ω) N ω = sampleMean U N ω + sampleMean V N ω := by
  simp [sampleMean, Finset.sum_add_distrib, mul_add]

end VecMean

variable {Ω Ω₀ 𝒳 : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
  [MeasurableSpace 𝒳] {p q : ℕ}

/-- **The sampling model of [najmi2026]**: `T k` and `C k` are the `k`-th treated and control
draws; all draws are independent, treated draws have the law of `(X, Y(1))` and control draws
the law of `(X, Y(0))` under the population law `μ₀`. -/
structure IsTwoArmSample (P : Measure Ω) (μ₀ : Measure Ω₀) (X : Ω₀ → 𝒳)
    (Y₁ Y₀ : Ω₀ → Fin p → ℝ) (T C : ℕ → Ω → 𝒳 × (Fin p → ℝ)) : Prop where
  iIndepFun : iIndepFun (Sum.elim T C) P
  identDistrib_treat : ∀ k, IdentDistrib (T k) (fun s ↦ (X s, Y₁ s)) P μ₀
  identDistrib_ctrl : ∀ k, IdentDistrib (C k) (fun s ↦ (X s, Y₀ s)) P μ₀

/-- The four sample means `(Ȳ₁, Ȳ₀, Ḡ₁, Ḡ₀)` with arm sizes `⌈n r₁⌉₊` and `⌈n r₀⌉₊`. -/
noncomputable def adjustedMeans (g : 𝒳 → Fin q → ℝ) (r₁ r₀ : ℝ)
    (T C : ℕ → Ω → 𝒳 × (Fin p → ℝ)) (n : ℕ) (ω : Ω) :
    (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) :=
  (vecMean (fun k ω ↦ (T k ω).2) ⌈(n : ℝ) * r₁⌉₊ ω,
    vecMean (fun k ω ↦ (C k ω).2) ⌈(n : ℝ) * r₀⌉₊ ω,
    vecMean (fun k ω ↦ g (T k ω).1) ⌈(n : ℝ) * r₁⌉₊ ω,
    vecMean (fun k ω ↦ g (C k ω).1) ⌈(n : ℝ) * r₀⌉₊ ω)

/-- The adjusted estimator `M_adj = h(Ȳ₁, Ȳ₀, Ḡ₁, Ḡ₀)` of [najmi2026]. -/
noncomputable def adjustedEstimator
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) → ℝ) (g : 𝒳 → Fin q → ℝ)
    (r₁ r₀ : ℝ) (T C : ℕ → Ω → 𝒳 × (Fin p → ℝ)) (n : ℕ) (ω : Ω) : ℝ :=
  h (adjustedMeans g r₁ r₀ T C n ω)

/-- The population centre `(μ₁, μ₀, μ_g, μ_g)` of the four means. -/
noncomputable def adjustedCentre (μ₀ : Measure Ω₀) (X : Ω₀ → 𝒳) (Y₁ Y₀ : Ω₀ → Fin p → ℝ)
    (g : 𝒳 → Fin q → ℝ) : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) :=
  (μ₀[Y₁], μ₀[Y₀], μ₀[fun s ↦ g (X s)], μ₀[fun s ↦ g (X s)])

/-- **An admissible adjustment** `(g, h, L)` for the effect `f`: `g` is measurable with `g(X)`
square integrable, `h` is measurable with derivative `L` at the centre `(μ₁, μ₀, μ_g, μ_g)`,
and `h` cancels: `h(a, b, c, c) = f(a, b)`. -/
structure IsAdjustment (μ₀ : Measure Ω₀) (X : Ω₀ → 𝒳) (Y₁ Y₀ : Ω₀ → Fin p → ℝ)
    (f : (Fin p → ℝ) × (Fin p → ℝ) → ℝ)
    (h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) → ℝ) (g : 𝒳 → Fin q → ℝ)
    (L : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ) : Prop where
  measurable_g : Measurable g
  memLp_g : MemLp (fun s ↦ g (X s)) 2 μ₀
  measurable_h : Measurable h
  hasFDerivAt : HasFDerivAt h L (adjustedCentre μ₀ X Y₁ Y₀ g)
  cancel : ∀ a b c, h (a, b, c, c) = f (a, b)

/-- The coordinate-free variance formula of Theorem 3 of [najmi2026]:
`λ₁⁻¹ Var(v_a Y(1) - F) + λ₀⁻¹ Var(v_b Y(0) + F)` for a scalar adjustment `F`. -/
noncomputable def adjustedVariance (μ₀ : Measure Ω₀) (r₁ r₀ : ℝ) (va vb : (Fin p → ℝ) →L[ℝ] ℝ)
    (Y₁ Y₀ : Ω₀ → Fin p → ℝ) (F : Ω₀ → ℝ) : ℝ :=
  r₁⁻¹ * Var[fun s ↦ va (Y₁ s) - F s; μ₀] + r₀⁻¹ * Var[fun s ↦ vb (Y₀ s) + F s; μ₀]

omit [IsProbabilityMeasure μ₀] in
lemma adjustedVariance_eq_adjustmentCost (r₁ r₀ : ℝ) (va vb : (Fin p → ℝ) →L[ℝ] ℝ)
    (Y₁ Y₀ : Ω₀ → Fin p → ℝ) (F : Ω₀ → ℝ) :
    adjustedVariance μ₀ r₁ r₀ va vb Y₁ Y₀ F =
      adjustmentCost μ₀ r₁ r₀ (fun s ↦ va (Y₁ s)) (fun s ↦ -vb (Y₀ s)) F := by
  rw [adjustedVariance, adjustmentCost, ← variance_fun_neg (X := fun s ↦ vb (Y₀ s) + F s)]
  congr 3
  funext s; ring

section Sample

variable {X : Ω₀ → 𝒳} {Y₁ Y₀ : Ω₀ → Fin p → ℝ} {T C : ℕ → Ω → 𝒳 × (Fin p → ℝ)}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀] in
lemma IsTwoArmSample.iIndepFun_treat (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C) :
    ProbabilityTheory.iIndepFun T P :=
  ProbabilityTheory.iIndepFun.precomp (g := Sum.inl) Sum.inl_injective hS.iIndepFun

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀] in
lemma IsTwoArmSample.iIndepFun_ctrl (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C) :
    ProbabilityTheory.iIndepFun C P :=
  ProbabilityTheory.iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hS.iIndepFun

/-- A scaled vector sample mean of i.i.d. square-integrable draws is bounded in probability. -/
lemma boundedInProbability_vecMean {d : ℕ} {W : ℕ → Ω → Fin d → ℝ} {V : Ω₀ → Fin d → ℝ}
    (hV : MemLp V 2 μ₀) (hind : ProbabilityTheory.iIndepFun W P)
    (hident : ∀ k, IdentDistrib (W k) V P μ₀) {r : ℝ} (hr : 0 < r) :
    BoundedInProbability P
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (vecMean W ⌈(n : ℝ) * r⌉₊ ω - μ₀[V])) := by
  have hcoord : ∀ i : Fin d, BoundedInProbability P (fun (n : ℕ) ω ↦
      √(n : ℝ) • (sampleMean (fun k ω ↦ W k ω i) ⌈(n : ℝ) * r⌉₊ ω -
        P[fun ω ↦ W 0 ω i])) := by
    intro i
    have hVi : MemLp (fun s ↦ V s i) 2 μ₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' hV
    have hid : ∀ k, IdentDistrib (fun ω ↦ W k ω i) (fun s ↦ V s i) P μ₀ := fun k ↦
      (hident k).comp (measurable_pi_apply i)
    refine (hasAsymptoticLaw_sampleMean_ceil (fun k ω ↦ W k ω i)
      ((hid 0).symm.memLp_snd hVi) (hind.comp (fun _ x ↦ x i) fun _ ↦ measurable_pi_apply i)
      (fun k ↦ (hid k).trans (hid 0).symm) hr).boundedInProbability
  have hpi := BoundedInProbability.pi hcoord
  have hint : ∀ i, Integrable (fun s ↦ V s i) μ₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp' hV).integrable
      one_le_two
  convert hpi using 3 with n ω
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vecMean_apply]
  congr 2
  rw [eval_integral hint]
  exact ((hident 0).comp (measurable_pi_apply i)).integral_eq.symm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀] in
/-- Sample means of the two arms are independent. -/
lemma IsTwoArmSample.indepFun_sampleMean (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    {φ₁ φ₀ : 𝒳 × (Fin p → ℝ) → ℝ} (h₁ : Measurable φ₁) (h₀ : Measurable φ₀) (N₁ N₀ : ℕ) :
    IndepFun (sampleMean (fun k ω ↦ φ₁ (T k ω)) N₁) (sampleMean (fun k ω ↦ φ₀ (C k ω)) N₀) P := by
  classical
  set S₁ : Finset (ℕ ⊕ ℕ) := (Finset.range N₁).map Function.Embedding.inl
  set S₀ : Finset (ℕ ⊕ ℕ) := (Finset.range N₀).map Function.Embedding.inr
  have hdisj : Disjoint S₁ S₀ := by
    simp [S₁, S₀, Finset.disjoint_left]
  have hmeas : ∀ i, AEMeasurable (Sum.elim T C i) P := by
    rintro (k | k)
    exacts [(hS.identDistrib_treat k).aemeasurable_fst, (hS.identDistrib_ctrl k).aemeasurable_fst]
  have hind := hS.iIndepFun.indepFun_finset₀ S₁ S₀ hdisj hmeas
  let Φ₁ : (S₁ → 𝒳 × (Fin p → ℝ)) → ℝ := fun v ↦ (N₁ : ℝ)⁻¹ * ∑ i, φ₁ (v i)
  let Φ₀ : (S₀ → 𝒳 × (Fin p → ℝ)) → ℝ := fun v ↦ (N₀ : ℝ)⁻¹ * ∑ i, φ₀ (v i)
  have hΦ₁ : Measurable Φ₁ :=
    (Finset.measurable_sum _ fun i _ ↦ h₁.comp (measurable_pi_apply i)).const_mul _
  have hΦ₀ : Measurable Φ₀ :=
    (Finset.measurable_sum _ fun i _ ↦ h₀.comp (measurable_pi_apply i)).const_mul _
  have key := hind.comp hΦ₁ hΦ₀
  convert key using 1
  · funext ω
    simp only [Function.comp, Φ₁, sampleMean]
    rw [Finset.sum_coe_sort S₁ (fun i ↦ φ₁ (Sum.elim T C i ω))]
    simp [S₁, Finset.sum_map]
  · funext ω
    simp only [Function.comp, Φ₀, sampleMean]
    rw [Finset.sum_coe_sort S₀ (fun i ↦ φ₀ (Sum.elim T C i ω))]
    simp [S₀, Finset.sum_map]

variable {f : (Fin p → ℝ) × (Fin p → ℝ) → ℝ}
  {h : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) → ℝ} {g : 𝒳 → Fin q → ℝ}
  {L : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ}

/-- The treated-arm term `ψ₁(x, y) = ∂_a h(y) + ∂_c h(g x)` of the linearization. -/
noncomputable def treatInfluence
    (L : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ) (g : 𝒳 → Fin q → ℝ)
    (z : 𝒳 × (Fin p → ℝ)) : ℝ :=
  partialA L z.2 + partialC L (g z.1)

/-- The control-arm term `ψ₀(x, y) = ∂_b h(y) + ∂_d h(g x)` of the linearization. -/
noncomputable def ctrlInfluence
    (L : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q → ℝ) × (Fin q → ℝ) →L[ℝ] ℝ) (g : 𝒳 → Fin q → ℝ)
    (z : 𝒳 × (Fin p → ℝ)) : ℝ :=
  partialB L z.2 + partialD L (g z.1)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ₀] [MeasurableSpace 𝒳] in
lemma apply_adjustedMeans (r₁ r₀ : ℝ) (n : ℕ) (ω : Ω) :
    L (adjustedMeans g r₁ r₀ T C n ω) =
      sampleMean (fun k ω ↦ treatInfluence L g (T k ω)) ⌈(n : ℝ) * r₁⌉₊ ω +
        sampleMean (fun k ω ↦ ctrlInfluence L g (C k ω)) ⌈(n : ℝ) * r₀⌉₊ ω := by
  simp only [adjustedMeans, apply_eq_partials, vecMean, sampleMean, map_smul, map_sum,
    smul_eq_mul, treatInfluence, ctrlInfluence, Finset.sum_add_distrib]
  ring

omit [IsProbabilityMeasure μ₀] in
lemma IsAdjustment.measurable_treatInfluence
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L) : Measurable (treatInfluence L g) :=
  ((partialA L).measurable.comp measurable_snd).add
    ((partialC L).measurable.comp (hadj.measurable_g.comp measurable_fst))

omit [IsProbabilityMeasure μ₀] in
lemma IsAdjustment.measurable_ctrlInfluence
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L) : Measurable (ctrlInfluence L g) :=
  ((partialB L).measurable.comp measurable_snd).add
    ((partialD L).measurable.comp (hadj.measurable_g.comp measurable_fst))

/-- **Theorem 3 of [najmi2026], in law**: the adjusted estimator has a root-`n` asymptotic law
centred at `δ = f(μ₁, μ₀)`, whose variance is
`λ₁⁻¹ Var(v_a Y(1) - v_g g(X)) + λ₀⁻¹ Var(v_b Y(0) + v_g g(X))`, where `(v_a, v_b)` is the
derivative of `f` at `(μ₁, μ₀)` and `v_g = ∂_d h`. -/
theorem exists_hasAsymptoticLaw_adjustedEstimator (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀) (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) :
    ∃ ν : ProbabilityMeasure ℝ,
      HasAsymptoticLaw P (adjustedEstimator h g r₁ r₀ T C) (f (μ₀[Y₁], μ₀[Y₀])) ν ∧
      Var[id; (ν : Measure ℝ)] = adjustedVariance μ₀ r₁ r₀
        (Lf.comp (ContinuousLinearMap.inl ℝ _ _)) (Lf.comp (ContinuousLinearMap.inr ℝ _ _))
        Y₁ Y₀ (fun s ↦ partialD L (g (X s))) := by
  obtain ⟨hA, hB⟩ := partialA_partialB_eq hadj.hasFDerivAt hadj.cancel hf
  have hCD : ∀ c, partialC L c = -partialD L c :=
    partialC_eq_neg_partialD hadj.hasFDerivAt hadj.cancel
  set ψ₁ := treatInfluence L g
  set ψ₀ := ctrlInfluence L g
  have hψ₁ : Measurable ψ₁ := hadj.measurable_treatInfluence
  have hψ₀ : Measurable ψ₀ := hadj.measurable_ctrlInfluence
  have hgX := hadj.memLp_g
  -- population moments of the influence terms
  have hm₁ : MemLp (fun s ↦ ψ₁ (X s, Y₁ s)) 2 μ₀ :=
    ((partialA L).comp_memLp' hY₁).add ((partialC L).comp_memLp' hgX)
  have hm₀ : MemLp (fun s ↦ ψ₀ (X s, Y₀ s)) 2 μ₀ :=
    ((partialB L).comp_memLp' hY₀).add ((partialD L).comp_memLp' hgX)
  have hidT : ∀ k, IdentDistrib (fun ω ↦ ψ₁ (T k ω)) (fun s ↦ ψ₁ (X s, Y₁ s)) P μ₀ :=
    fun k ↦ (hS.identDistrib_treat k).comp hψ₁
  have hidC : ∀ k, IdentDistrib (fun ω ↦ ψ₀ (C k ω)) (fun s ↦ ψ₀ (X s, Y₀ s)) P μ₀ :=
    fun k ↦ (hS.identDistrib_ctrl k).comp hψ₀
  -- Theorem 2 in each arm, and Lemma 2 for their sum
  have hlA := hasAsymptoticLaw_sampleMean_ceil (fun k ω ↦ ψ₁ (T k ω))
    ((hidT 0).symm.memLp_snd hm₁) (hS.iIndepFun_treat.comp (fun _ ↦ ψ₁) fun _ ↦ hψ₁)
    (fun k ↦ (hidT k).trans (hidT 0).symm) hr₁
  have hlB := hasAsymptoticLaw_sampleMean_ceil (fun k ω ↦ ψ₀ (C k ω))
    ((hidC 0).symm.memLp_snd hm₀) (hS.iIndepFun_ctrl.comp (fun _ ↦ ψ₀) fun _ ↦ hψ₀)
    (fun k ↦ (hidC k).trans (hidC 0).symm) hr₀
  have hsum := hlA.add_of_indepFun hlB
    (fun n ↦ hS.indepFun_sampleMean hψ₁ hψ₀ _ _) 1 1
  refine ⟨linCombLaw 1 1 (ceilMeanLaw Var[fun ω ↦ ψ₁ (T 0 ω); P].toNNReal r₁)
    (ceilMeanLaw Var[fun ω ↦ ψ₀ (C 0 ω); P].toNNReal r₀), ?_, ?_⟩
  · -- the linearization remainder
    set β := adjustedCentre μ₀ X Y₁ Y₀ g
    have hbdd : BoundedInProbability P (fun (n : ℕ) ω ↦
        √(n : ℝ) • (adjustedMeans g r₁ r₀ T C n ω - β)) := by
      have h1 := boundedInProbability_vecMean (W := fun k ω ↦ (T k ω).2) hY₁
        (hS.iIndepFun_treat.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd)
        (fun k ↦ (hS.identDistrib_treat k).comp measurable_snd) hr₁
      have h2 := boundedInProbability_vecMean (W := fun k ω ↦ (C k ω).2) hY₀
        (hS.iIndepFun_ctrl.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd)
        (fun k ↦ (hS.identDistrib_ctrl k).comp measurable_snd) hr₀
      have h3 := boundedInProbability_vecMean (W := fun k ω ↦ g (T k ω).1) hgX
        (hS.iIndepFun_treat.comp (fun _ z ↦ g z.1) fun _ ↦ hadj.measurable_g.comp measurable_fst)
        (fun k ↦ (hS.identDistrib_treat k).comp (hadj.measurable_g.comp measurable_fst)) hr₁
      have h4 := boundedInProbability_vecMean (W := fun k ω ↦ g (C k ω).1) hgX
        (hS.iIndepFun_ctrl.comp (fun _ z ↦ g z.1) fun _ ↦ hadj.measurable_g.comp measurable_fst)
        (fun k ↦ (hS.identDistrib_ctrl k).comp (hadj.measurable_g.comp measurable_fst)) hr₀
      convert h1.prodMk (h2.prodMk (h3.prodMk h4)) using 3 with n ω
      simp [adjustedMeans, β, adjustedCentre]
    have hrem := hbdd.tendstoInMeasure_sqrt_smul_sub_fderiv hadj.hasFDerivAt
    have hmeasT : ∀ k, AEMeasurable (T k) P := fun k ↦ (hS.identDistrib_treat k).aemeasurable_fst
    have hmeasC : ∀ k, AEMeasurable (C k) P := fun k ↦ (hS.identDistrib_ctrl k).aemeasurable_fst
    have hZ : ∀ n, AEMeasurable (adjustedMeans g r₁ r₀ T C n) P := by
      intro n
      refine AEMeasurable.prodMk ?_ (AEMeasurable.prodMk ?_ (AEMeasurable.prodMk ?_ ?_)) <;>
      refine aemeasurable_vecMean (fun k ↦ ?_) _
      exacts [measurable_snd.comp_aemeasurable (hmeasT k),
        measurable_snd.comp_aemeasurable (hmeasC k),
        (hadj.measurable_g.comp measurable_fst).comp_aemeasurable (hmeasT k),
        (hadj.measurable_g.comp measurable_fst).comp_aemeasurable (hmeasC k)]
    refine hsum.of_tendstoInMeasure_sub
      (fun n ↦ hadj.measurable_h.comp_aemeasurable (hZ n)) ?_
    -- identify the centres and the linear term
    have hθ : L β = P[fun ω ↦ ψ₁ (T 0 ω)] + P[fun ω ↦ ψ₀ (C 0 ω)] := by
      rw [(hidT 0).integral_eq, (hidC 0).integral_eq]
      simp only [ψ₁, ψ₀, treatInfluence, ctrlInfluence, β, adjustedCentre]
      rw [integral_add (f := fun x ↦ partialA L (Y₁ x)) (g := fun x ↦ partialC L (g (X x)))
          ((partialA L).comp_memLp' hY₁ |>.integrable one_le_two)
          ((partialC L).comp_memLp' hgX |>.integrable one_le_two),
        integral_add (f := fun x ↦ partialB L (Y₀ x)) (g := fun x ↦ partialD L (g (X x)))
          ((partialB L).comp_memLp' hY₀ |>.integrable one_le_two)
          ((partialD L).comp_memLp' hgX |>.integrable one_le_two),
        (partialA L).integral_comp_comm (hY₁.integrable one_le_two),
        (partialB L).integral_comp_comm (hY₀.integrable one_le_two),
        (partialC L).integral_comp_comm (hgX.integrable one_le_two),
        (partialD L).integral_comp_comm (hgX.integrable one_le_two), apply_eq_partials]
      ring
    have hδ : f (μ₀[Y₁], μ₀[Y₀]) = h β := (hadj.cancel _ _ _).symm
    convert hrem using 3 with n ω
    rw [hδ, map_smul, map_sub, apply_adjustedMeans, hθ]
    simp only [one_smul, adjustedEstimator]
    rfl
  · -- the variance
    have hv := variance_linCombLaw (a := 1) (b := 1) hlA.memLp hlB.memLp
      (ContinuousLinearMap.id ℝ ℝ)
    simp only [ContinuousLinearMap.coe_id', one_pow, one_mul] at hv
    rw [hv, variance_ceilMeanLaw _ hr₁, variance_ceilMeanLaw _ hr₀,
      Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _),
      (hidT 0).variance_eq, (hidC 0).variance_eq, adjustedVariance, ← hA, ← hB]
    simp only [ψ₁, ψ₀, treatInfluence, ctrlInfluence, hCD, div_eq_inv_mul, sub_eq_add_neg]

/-- **Theorem 3 of [najmi2026], existence and formula**: the adjusted estimator has asymptotic
variance `λ₁⁻¹ Var(v_a Y(1) - v_g g(X)) + λ₀⁻¹ Var(v_b Y(0) + v_g g(X))`. -/
theorem hasAsymptoticVariance_adjustedEstimator (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀) (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) :
    HasAsymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) (adjustedVariance μ₀ r₁ r₀
      (Lf.comp (ContinuousLinearMap.inl ℝ _ _)) (Lf.comp (ContinuousLinearMap.inr ℝ _ _))
      Y₁ Y₀ (fun s ↦ partialD L (g (X s)))) := by
  obtain ⟨ν, hl, hv⟩ := exists_hasAsymptoticLaw_adjustedEstimator hS hY₁ hY₀ hadj hf hr₁ hr₀
  exact ⟨_, ν, hl, hv⟩

/-- The optimal scalar adjustment `F*(x) = (1 - γ) φ₁(x) - γ φ₀(x)`, `γ = λ₁ / (λ₁ + λ₀)`,
where `φ₁(X) = E[v_a Y(1) | X]` and `φ₀(X) = E[v_b Y(0) | X]`. -/
noncomputable def optimalScalarAdjustment (r₁ r₀ : ℝ) (φ₁ φ₀ : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (1 - r₁ / (r₁ + r₀)) * φ₁ x - r₁ / (r₁ + r₀) * φ₀ x

/-- **Theorem 3 of [najmi2026], the decomposition (corrected penalty)**: with
`F = v_g g(X)` and `F*` the optimal scalar adjustment,
`VarDM = VarDM(F*) + (1/λ₁ + 1/λ₀) Var(F - F*)`. The paper states the penalty without the
factor `1/λ₁ + 1/λ₀`. -/
theorem asymptoticVariance_adjustedEstimator_eq_add (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hX : Measurable X) (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀)
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {φ₁ φ₀ : 𝒳 → ℝ}
    (hφ₁ : (fun s ↦ φ₁ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inl ℝ _ _) (Y₁ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hφ₀ : (fun s ↦ φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inr ℝ _ _) (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X]) :
    asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) =
      adjustedVariance μ₀ r₁ r₀ (Lf.comp (ContinuousLinearMap.inl ℝ _ _))
          (Lf.comp (ContinuousLinearMap.inr ℝ _ _)) Y₁ Y₀
          (fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s)) +
        (r₁⁻¹ + r₀⁻¹) *
          Var[fun s ↦ partialD L (g (X s)) - optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s); μ₀] := by
  set va := Lf.comp (ContinuousLinearMap.inl ℝ (Fin p → ℝ) (Fin p → ℝ))
  set vb := Lf.comp (ContinuousLinearMap.inr ℝ (Fin p → ℝ) (Fin p → ℝ))
  rw [(hasAsymptoticVariance_adjustedEstimator hS hY₁ hY₀ hadj hf hr₁ hr₀).asymptoticVariance_eq,
    adjustedVariance_eq_adjustmentCost, adjustedVariance_eq_adjustmentCost]
  have hφ₀' : (fun s ↦ -φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ -vb (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X] := by
    have := condExp_neg (μ := μ₀) (fun s ↦ vb (Y₀ s)) (‹MeasurableSpace 𝒳›.comap X)
    filter_upwards [hφ₀, this] with s h1 h2
    change -φ₀ (X s) = μ₀[-(fun s ↦ vb (Y₀ s)) | _] s
    rw [h2, Pi.neg_apply, h1]
  have hm₁ : MemLp (fun s ↦ va (Y₁ s)) 2 μ₀ := va.comp_memLp' hY₁
  have hm₀ : MemLp (fun s ↦ -vb (Y₀ s)) 2 μ₀ := (vb.comp_memLp' hY₀).neg
  have key := adjustmentCost_comp_eq_add (φ₀ := fun x ↦ -φ₀ x) hX hr₁ hr₀ hm₁ hm₀ hφ₁ hφ₀'
    ((partialD L).measurable.comp hadj.measurable_g)
    ((partialD L).comp_memLp' hadj.memLp_g)
  have hF : ∀ x, (1 - r₁ / (r₁ + r₀)) * φ₁ x + r₁ / (r₁ + r₀) * -φ₀ x =
      optimalScalarAdjustment r₁ r₀ φ₁ φ₀ x := by
    intro x; simp only [optimalScalarAdjustment]; ring
  simp only [hF, Function.comp_apply] at key
  exact key.1

/-- **Theorem 3 of [najmi2026], the lower bound**: every admissible adjustment has asymptotic
variance at least `VarDM(F*)`. -/
theorem asymptoticVariance_adjustedEstimator_ge (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hX : Measurable X) (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀)
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {φ₁ φ₀ : 𝒳 → ℝ}
    (hφ₁ : (fun s ↦ φ₁ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inl ℝ _ _) (Y₁ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hφ₀ : (fun s ↦ φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inr ℝ _ _) (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X]) :
    adjustedVariance μ₀ r₁ r₀ (Lf.comp (ContinuousLinearMap.inl ℝ _ _))
        (Lf.comp (ContinuousLinearMap.inr ℝ _ _)) Y₁ Y₀
        (fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s)) ≤
      asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) := by
  rw [asymptoticVariance_adjustedEstimator_eq_add hS hX hY₁ hY₀ hadj hf hr₁ hr₀ hφ₁ hφ₀,
    le_add_iff_nonneg_right]
  exact mul_nonneg (by positivity) (variance_nonneg _ _)

/-- **Theorem 3 of [najmi2026], characterization of the minimizers**: an admissible adjustment
attains the lower bound if and only if `v_g g(X) = F*(X) + c` almost surely for a constant `c`.
In particular the expectation constraint (16) of the paper, `E[v_g g(X)] = E F*(X)`, is not
necessary. -/
theorem asymptoticVariance_adjustedEstimator_eq_min_iff (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hX : Measurable X) (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀)
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {φ₁ φ₀ : 𝒳 → ℝ}
    (hφ₁ : (fun s ↦ φ₁ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inl ℝ _ _) (Y₁ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hφ₀ : (fun s ↦ φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inr ℝ _ _) (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X]) :
    asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) =
        adjustedVariance μ₀ r₁ r₀ (Lf.comp (ContinuousLinearMap.inl ℝ _ _))
          (Lf.comp (ContinuousLinearMap.inr ℝ _ _)) Y₁ Y₀
          (fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s)) ↔
      ∃ c : ℝ, (fun s ↦ partialD L (g (X s))) =ᵐ[μ₀]
        fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s) + c := by
  rw [asymptoticVariance_adjustedEstimator_eq_add hS hX hY₁ hY₀ hadj hf hr₁ hr₀ hφ₁ hφ₀,
    add_eq_left, mul_eq_zero, or_iff_right (by positivity)]
  set Fs := fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s)
  have hFs : MemLp Fs 2 μ₀ := by
    have h1 : MemLp (fun s ↦ φ₁ (X s)) 2 μ₀ :=
      (((ContinuousLinearMap.comp_memLp' _ hY₁).condExp one_le_two).ae_eq hφ₁.symm)
    have h0 : MemLp (fun s ↦ φ₀ (X s)) 2 μ₀ :=
      (((ContinuousLinearMap.comp_memLp' _ hY₀).condExp one_le_two).ae_eq hφ₀.symm)
    exact (h1.const_mul _).sub (h0.const_mul _)
  have hD : MemLp (fun s ↦ partialD L (g (X s)) - Fs s) 2 μ₀ :=
    ((partialD L).comp_memLp' hadj.memLp_g).sub hFs
  constructor
  · intro hv
    have hAE := ae_eq_integral_of_variance_eq_zero hD hv
    refine ⟨μ₀[fun s ↦ partialD L (g (X s)) - Fs s], ?_⟩
    filter_upwards [hAE] with s hs
    linarith
  · rintro ⟨c, hc⟩
    have : (fun s ↦ partialD L (g (X s)) - Fs s) =ᵐ[μ₀] fun _ ↦ c := by
      filter_upwards [hc] with s hs
      rw [hs]; ring
    rw [variance_congr this]
    simp [variance, evariance]

/-- **Theorem 3 of [najmi2026], the minimizer**: if `(g*, h*, L*)` is admissible with
`v_g* g*(X) = F*(X)` almost surely, it minimizes the asymptotic variance over all admissible
adjustments `(g, h, L)`. -/
theorem asymptoticVariance_adjustedEstimator_le {q' : ℕ}
    {h' : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) → ℝ} {g' : 𝒳 → Fin q' → ℝ}
    {L' : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) →L[ℝ] ℝ}
    (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hX : Measurable X) (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀)
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L) (hadj' : IsAdjustment μ₀ X Y₁ Y₀ f h' g' L')
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {φ₁ φ₀ : 𝒳 → ℝ}
    (hφ₁ : (fun s ↦ φ₁ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inl ℝ _ _) (Y₁ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hφ₀ : (fun s ↦ φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inr ℝ _ _) (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hopt : (fun s ↦ partialD L' (g' (X s))) =ᵐ[μ₀]
      fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s)) :
    asymptoticVariance P (adjustedEstimator h' g' r₁ r₀ T C) ≤
      asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) := by
  refine le_of_eq_of_le ?_ (asymptoticVariance_adjustedEstimator_ge hS hX hY₁ hY₀ hadj hf hr₁
    hr₀ hφ₁ hφ₀)
  rw [asymptoticVariance_adjustedEstimator_eq_add hS hX hY₁ hY₀ hadj' hf hr₁ hr₀ hφ₁ hφ₀]
  have : (fun s ↦ partialD L' (g' (X s)) - optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s))
      =ᵐ[μ₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopt] with s hs
    rw [hs, sub_self]
  rw [variance_congr this]
  simp [variance, evariance]

/-- **Theorem 4 of [najmi2026]**: for `t` measurable with derivative `t'` at `δ = f(μ₁, μ₀)`,
`t(M_adj)` has asymptotic variance `t'² VarDM{M_adj}`. Since `δ` and `t'` do not depend on the
adjustment, an adjustment minimizing `VarDM{M_adj}` also minimizes `VarDM{t(M_adj)}`. -/
theorem hasAsymptoticVariance_comp_adjustedEstimator (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀) (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {t : ℝ → ℝ} {t' : ℝ} (htm : Measurable t)
    (ht : HasDerivAt t t' (f (μ₀[Y₁], μ₀[Y₀]))) :
    HasAsymptoticVariance P (fun n ω ↦ t (adjustedEstimator h g r₁ r₀ T C n ω))
      (t' ^ 2 * asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C)) := by
  obtain ⟨ν, hl, hv⟩ := exists_hasAsymptoticLaw_adjustedEstimator hS hY₁ hY₀ hadj hf hr₁ hr₀
  rw [(hl.hasAsymptoticVariance).asymptoticVariance_eq]
  have := (hl.hasAsymptoticVariance_comp htm ht.hasFDerivAt).1
  convert this using 1
  rw [show (⇑(ContinuousLinearMap.toSpanSingleton ℝ t')) = fun x ↦ t' * id x by
    funext x; simp [mul_comm], variance_const_mul]

/-- **Theorem 4 of [najmi2026], minimization**: if `g` minimizes `VarDM{M_adj}` against `g'`,
it also minimizes `VarDM{t(M_adj)}` against `g'`. -/
theorem asymptoticVariance_comp_adjustedEstimator_le {q' : ℕ}
    {h' : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) → ℝ} {g' : 𝒳 → Fin q' → ℝ}
    {L' : (Fin p → ℝ) × (Fin p → ℝ) × (Fin q' → ℝ) × (Fin q' → ℝ) →L[ℝ] ℝ}
    (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C) (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀)
    (hadj : IsAdjustment μ₀ X Y₁ Y₀ f h g L) (hadj' : IsAdjustment μ₀ X Y₁ Y₀ f h' g' L')
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {t : ℝ → ℝ} {t' : ℝ} (htm : Measurable t)
    (ht : HasDerivAt t t' (f (μ₀[Y₁], μ₀[Y₀])))
    (hmin : asymptoticVariance P (adjustedEstimator h g r₁ r₀ T C) ≤
      asymptoticVariance P (adjustedEstimator h' g' r₁ r₀ T C)) :
    asymptoticVariance P (fun n ω ↦ t (adjustedEstimator h g r₁ r₀ T C n ω)) ≤
      asymptoticVariance P (fun n ω ↦ t (adjustedEstimator h' g' r₁ r₀ T C n ω)) := by
  rw [(hasAsymptoticVariance_comp_adjustedEstimator hS hY₁ hY₀ hadj hf hr₁ hr₀ htm
      ht).asymptoticVariance_eq,
    (hasAsymptoticVariance_comp_adjustedEstimator hS hY₁ hY₀ hadj' hf hr₁ hr₀ htm
      ht).asymptoticVariance_eq]
  exact mul_le_mul_of_nonneg_left hmin (sq_nonneg _)

/-- The additive adjustment `h(a, b, c, d) = f(a, b) - c + d` of Section 4.1 of [najmi2026],
for a scalar covariate map (`q = 1`). -/
noncomputable def additiveAdjustment (f : (Fin p → ℝ) × (Fin p → ℝ) → ℝ)
    (z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  f (z.1, z.2.1) - z.2.2.1 0 + z.2.2.2 0

/-- The projection `(a, b, c, d) ↦ (a, b)`. -/
noncomputable def additivePi :
    (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] (Fin p → ℝ) × (Fin p → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The linear map `(a, b, c, d) ↦ d₀ - c₀`. -/
noncomputable def additivePsi :
    (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) -
    (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

@[simp] lemma additivePi_apply (z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    additivePi z = (z.1, z.2.1) := rfl

@[simp] lemma additivePsi_apply (z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    additivePsi z = z.2.2.2 0 - z.2.2.1 0 := rfl

/-- The derivative of `additiveAdjustment f`, given the derivative `Lf` of `f`. -/
noncomputable def additiveAdjustmentDeriv (Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ) :
    (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  Lf.comp additivePi + additivePsi

omit [IsProbabilityMeasure μ₀] in
/-- The scalar `g = F` with the additive `h` is an admissible adjustment. -/
lemma isAdjustment_additive (hfm : Measurable f)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {F : 𝒳 → ℝ} (hFm : Measurable F) (hF : MemLp (fun s ↦ F (X s)) 2 μ₀) :
    IsAdjustment μ₀ X Y₁ Y₀ f (additiveAdjustment f) (fun x _ ↦ F x)
      (additiveAdjustmentDeriv Lf) where
  measurable_g := Measurable.of_eval fun _ ↦ hFm
  memLp_g := (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)).comp_memLp' hF
  measurable_h := by
    have h1 : Measurable fun z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        f (z.1, z.2.1) := hfm.comp (by fun_prop)
    unfold additiveAdjustment
    fun_prop
  hasFDerivAt := by
    set β := adjustedCentre μ₀ X Y₁ Y₀ (fun x (_ : Fin 1) ↦ F x)
    have hf' : HasFDerivAt f Lf (additivePi β) := hf
    have h1 := (hf'.comp β additivePi.hasFDerivAt).add additivePsi.hasFDerivAt
    have heq : additiveAdjustment f = fun z ↦ (f ∘ additivePi) z + additivePsi z := by
      funext z; simp [additiveAdjustment]; ring
    rw [heq]
    exact h1
  cancel a b c := by simp [additiveAdjustment]

/-- **Theorem 3 of [najmi2026], scalar achievability**: with the additive
`h(a, b, c, d) = f(a, b) - c + d` and the scalar `g = F*`, the adjusted estimator attains the
lower bound `VarDM(F*)`. -/
theorem hasAsymptoticVariance_additive_optimal (hS : IsTwoArmSample P μ₀ X Y₁ Y₀ T C)
    (hY₁ : MemLp Y₁ 2 μ₀) (hY₀ : MemLp Y₀ 2 μ₀) (hfm : Measurable f)
    {Lf : (Fin p → ℝ) × (Fin p → ℝ) →L[ℝ] ℝ} (hf : HasFDerivAt f Lf (μ₀[Y₁], μ₀[Y₀]))
    {r₁ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) {φ₁ φ₀ : 𝒳 → ℝ} (hφ₁m : Measurable φ₁)
    (hφ₀m : Measurable φ₀)
    (hφ₁ : (fun s ↦ φ₁ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inl ℝ _ _) (Y₁ s) | ‹MeasurableSpace 𝒳›.comap X])
    (hφ₀ : (fun s ↦ φ₀ (X s)) =ᵐ[μ₀]
      μ₀[fun s ↦ Lf.comp (ContinuousLinearMap.inr ℝ _ _) (Y₀ s) | ‹MeasurableSpace 𝒳›.comap X]) :
    HasAsymptoticVariance P (adjustedEstimator (additiveAdjustment f)
        (fun x _ ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ x) r₁ r₀ T C)
      (adjustedVariance μ₀ r₁ r₀ (Lf.comp (ContinuousLinearMap.inl ℝ _ _))
        (Lf.comp (ContinuousLinearMap.inr ℝ _ _)) Y₁ Y₀
        (fun s ↦ optimalScalarAdjustment r₁ r₀ φ₁ φ₀ (X s))) := by
  have h1 : MemLp (fun s ↦ φ₁ (X s)) 2 μ₀ :=
    (((ContinuousLinearMap.comp_memLp' _ hY₁).condExp one_le_two).ae_eq hφ₁.symm)
  have h0 : MemLp (fun s ↦ φ₀ (X s)) 2 μ₀ :=
    (((ContinuousLinearMap.comp_memLp' _ hY₀).condExp one_le_two).ae_eq hφ₀.symm)
  have hFm : Measurable (optimalScalarAdjustment r₁ r₀ φ₁ φ₀) := by
    unfold optimalScalarAdjustment; fun_prop
  have hadj := isAdjustment_additive (Y₁ := Y₁) (Y₀ := Y₀) hfm hf hFm
    ((h1.const_mul _).sub (h0.const_mul _))
  have := hasAsymptoticVariance_adjustedEstimator hS hY₁ hY₀ hadj hf hr₁ hr₀
  convert this using 3 with s
  simp [additiveAdjustmentDeriv, partialD, ← Prod.zero_eq_mk]

/-- The i.i.d. two-arm sample built on the product of countably many copies of the
population space: the `k`-th treated draw reads copy `inl k`, the `k`-th control draw copy
`inr k`. -/
noncomputable def twoArmDraws (X : Ω₀ → 𝒳) (Y : Ω₀ → Fin p → ℝ) (side : ℕ → ℕ ⊕ ℕ) (k : ℕ)
    (ω : ℕ ⊕ ℕ → Ω₀) : 𝒳 × (Fin p → ℝ) :=
  (X (ω (side k)), Y (ω (side k)))

/-- **The sampling model is satisfiable**: for every population law and measurable `X, Y₁, Y₀`,
the draws `twoArmDraws` on `Measure.infinitePi (fun _ ↦ μ₀)` form a two-arm sample. -/
theorem isTwoArmSample_infinitePi (hX : Measurable X) (hY₁ : Measurable Y₁)
    (hY₀ : Measurable Y₀) :
    IsTwoArmSample (Measure.infinitePi fun _ : ℕ ⊕ ℕ ↦ μ₀) μ₀ X Y₁ Y₀
      (twoArmDraws X Y₁ Sum.inl) (twoArmDraws X Y₀ Sum.inr) where
  iIndepFun := by
    have := iIndepFun_infinitePi (P := fun _ : ℕ ⊕ ℕ ↦ μ₀)
      (X := Sum.elim (fun _ s ↦ (X s, Y₁ s)) (fun _ s ↦ (X s, Y₀ s)))
      (by rintro (k | k) <;> exact hX.prodMk (by assumption))
    convert this using 1
    funext i ω
    cases i <;> rfl
  identDistrib_treat k :=
    { aemeasurable_fst := ((hX.prodMk hY₁).comp (measurable_pi_apply _)).aemeasurable
      aemeasurable_snd := (hX.prodMk hY₁).aemeasurable
      map_eq := by
        rw [show twoArmDraws X Y₁ Sum.inl k = (fun s ↦ (X s, Y₁ s)) ∘ (fun ω ↦ ω (Sum.inl k))
          from rfl, ← Measure.map_map (hX.prodMk hY₁) (measurable_pi_apply _),
          Measure.infinitePi_map_eval] }
  identDistrib_ctrl k :=
    { aemeasurable_fst := ((hX.prodMk hY₀).comp (measurable_pi_apply _)).aemeasurable
      aemeasurable_snd := (hX.prodMk hY₀).aemeasurable
      map_eq := by
        rw [show twoArmDraws X Y₀ Sum.inr k = (fun s ↦ (X s, Y₀ s)) ∘ (fun ω ↦ ω (Sum.inr k))
          from rfl, ← Measure.map_map (hX.prodMk hY₀) (measurable_pi_apply _),
          Measure.infinitePi_map_eval] }

end Sample

end ExperimentLib.Statistics.Regression
