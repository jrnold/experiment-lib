module

public import ExperimentLib.Statistics.Regression.ControlVariatePopulation
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.CondVar

/-!
# CUPED for square-integrable variables on any probability space

The paper's equations (1), (3)–(7) and the exact part of (8), for observations on a probability
space `(Ω, μ)` that are independent copies of population variables on a second probability space
`(Ω', ν)`. Unbiasedness needs integrable variables and variances need square-integrable ones;
nothing is assumed about their supports. The samples, the scalar algebra of a control variate, and
the two-arm moments, which DengHagarStevens also uses, are in
`Statistics/Regression/ControlVariatePopulation.lean` (namespace
`ExperimentLib.Statistics.Regression.Population`); this file adds the paper's one-sample, nonlinear,
and equal-moment statements. The finite-design versions are in
`Statistics/Regression/ControlVariateSampling.lean`.

## Main definitions

* `cvMean` (eq. (3)), `adjMean` (eq. (6)).

## Main results

* `integral_cvMean`, `variance_cvMean`, `variance_cvMean_le`, `variance_cvMean_eq_iff`,
  `variance_cvMean_cvCoef`: eqs. (3)–(5).
* `adjMean_optimal`: eq. (6), `E(Y | X)` is an optimal `f(X)`.
* `deltaCv_unbiased`: eq. (7).
* `variance_deltaCv_equal`, `variance_deltaCv_balanced`: cases where the printed §3.2.2 holds.
* `cvCoef_linear_comb`: the exact last steps of eq. (8).

From the shared file: `integral_delta`, `variance_delta` (eq. (1) and §2.1), `integral_deltaCv`,
`variance_deltaCv` (eq. (7) and §4.3), `variance_deltaCv_opt`, and `cvCoef_delta` (§3.2.2).

## References

* [deng2013]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open ExperimentLib.Statistics.Regression.Population

namespace ExperimentLib.DengXuKohaviWalker.Population

variable {Ω Ω' E F : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  [MeasurableSpace E] [MeasurableSpace F] {μ : Measure Ω} {ν : Measure Ω'}

/-! ### One sample: equations (3) to (5) -/

section OneSample

variable {n : ℕ} {Ys Xs : Fin n → Ω → ℝ} {Y X : Ω' → ℝ}

/-- **Eq. (3).** `Ŷcv = Ȳ − θX̄ + θm`, where the paper takes `m = E X`. -/
noncomputable def cvMean (Ys Xs : Fin n → Ω → ℝ) (θ m : ℝ) (ω : Ω) : ℝ :=
  avg Ys ω - θ * avg Xs ω + θ * m

/-- **Eq. (3).** For every constant `θ`, `Ŷcv` is unbiased for `E Y`. -/
theorem integral_cvMean [IsProbabilityMeasure μ] (hn : 0 < n)
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : Integrable Y ν) (hX : Integrable X ν) (θ : ℝ) :
    ∫ ω, cvMean Ys Xs θ (∫ u, X u ∂ν) ω ∂μ = ∫ u, Y u ∂ν := by
  have iY := integrable_avg fun i => (h.fst.ident i).integrable_iff.2 hY
  have iX := integrable_avg fun i => (h.snd.ident i).integrable_iff.2 hX
  unfold cvMean
  rw [integral_add (f := fun ω => avg Ys ω - θ * avg Xs ω) (iY.sub (iX.const_mul θ))
    (integrable_const _), integral_sub iY (iX.const_mul θ), integral_const_mul,
    integral_avg hn h.fst.ident hY, integral_avg hn h.snd.ident hX]
  simp

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- `var(Ŷcv) = var(Y − θX)/n`. -/
lemma variance_cvMean_eq_div
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) (θ m : ℝ) :
    Var[cvMean Ys Xs θ m; μ] = Var[fun u => Y u - θ * X u; ν] / n := by
  have hL := memLp_sub_mul hY hX θ
  have e : cvMean Ys Xs θ m = fun ω => avg (fun i ω => Ys i ω - θ * Xs i ω) ω + θ * m := by
    funext ω; rw [avg_sub_mul]; rfl
  have hm : MemLp (avg fun i ω => Ys i ω - θ * Xs i ω) 2 μ :=
    memLp_avg fun i => ((h.sub_mul θ).ident i).memLp_iff.2 hL
  rw [e, variance_add_const hm.aestronglyMeasurable, variance_avg (h.sub_mul θ) hL]

/-- **§3.2.1, the variance display.** `var(Ŷcv) = var(Ȳ − θX̄) = var(Y − θX)/n =
(1/n)(var Y + θ² var X − 2θ cov(Y, X))`. -/
theorem variance_cvMean
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) (θ m : ℝ) :
    Var[cvMean Ys Xs θ m; μ] = Var[fun ω => avg Ys ω - θ * avg Xs ω; μ] ∧
      Var[cvMean Ys Xs θ m; μ] = Var[fun u => Y u - θ * X u; ν] / n ∧
      Var[cvMean Ys Xs θ m; μ] =
        1 / n * (Var[Y; ν] + θ ^ 2 * Var[X; ν] - 2 * θ * cov[Y, X; ν]) := by
  have e : (fun ω => avg Ys ω - θ * avg Xs ω) = cvMean Ys Xs θ 0 := by
    funext ω; unfold cvMean; ring
  refine ⟨?_, variance_cvMean_eq_div h hY hX θ m, ?_⟩
  · rw [e, variance_cvMean_eq_div h hY hX, variance_cvMean_eq_div h hY hX]
  · rw [variance_cvMean_eq_div h hY hX, variance_sub_mul hY hX]; ring

/-- **Eq. (4).** `θ* = cov(Y, X)/var X` minimizes `var(Ŷcv)`. -/
theorem variance_cvMean_le
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) (hpos : 0 < Var[X; ν]) (θ m : ℝ) :
    Var[cvMean Ys Xs (cvCoef Y X ν) m; μ] ≤ Var[cvMean Ys Xs θ m; μ] := by
  rw [variance_cvMean_eq_div h hY hX, variance_cvMean_eq_div h hY hX]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [variance_sub_mul_eq_sq hY hX hpos θ]
  have := mul_nonneg hpos.le (sq_nonneg (θ - cvCoef Y X ν))
  linarith

/-- Eq. (4): `θ*` is the only minimizer of `var(Ŷcv)`. -/
theorem variance_cvMean_eq_iff (hn : 0 < n)
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) (hpos : 0 < Var[X; ν]) (θ m : ℝ) :
    Var[cvMean Ys Xs θ m; μ] = Var[cvMean Ys Xs (cvCoef Y X ν) m; μ] ↔ θ = cvCoef Y X ν := by
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [variance_cvMean_eq_div h hY hX, variance_cvMean_eq_div h hY hX,
    div_left_inj₀ hn', variance_sub_mul_eq_sq hY hX hpos θ] at he
  have h0 : Var[X; ν] * (θ - cvCoef Y X ν) ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h0).resolve_left hpos.ne'))

/-- **Eq. (5).** At `θ*`, `var(Ŷcv) = var(Ȳ)(1 − ρ²)` with `ρ = cor(Y, X)`. -/
theorem variance_cvMean_cvCoef
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) (hpos : 0 < Var[X; ν]) (m : ℝ) :
    Var[cvMean Ys Xs (cvCoef Y X ν) m; μ] =
      Var[avg Ys; μ] * (1 - pearsonCorr Y X ν ^ 2) := by
  rw [variance_cvMean_eq_div h hY hX, variance_sub_cvCoef hY hX hpos, variance_avg h.fst hY]
  ring

end OneSample

/-! ### Nonlinear adjustment: equation (6) -/

section Nonlinear

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ} {Ys : Fin n → Ω → ℝ} {Xs : Fin n → Ω → 𝒳}
  {Y : Ω' → ℝ} {X : Ω' → 𝒳}

/-- **Eq. (6).** `Ŷcv = Ȳ − avg f(X) + E f(X)`. -/
noncomputable def adjMean (Ys : Fin n → Ω → ℝ) (Xs : Fin n → Ω → 𝒳) (X : Ω' → 𝒳)
    (ν : Measure Ω') (f : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  avg Ys ω - avg (fun i ω => f (Xs i ω)) ω + ∫ u, f (X u) ∂ν

/-- For any version `g` of `E(Y | X)`, `var(Y − f(X)) = var(Y − g(X)) + var(g(X) − f(X))`. -/
theorem variance_sub_comp_eq [IsProbabilityMeasure ν] (hXm : Measurable X) (hY : MemLp Y 2 ν)
    {g f : 𝒳 → ℝ} (hg : (fun u => g (X u)) =ᵐ[ν] ν[Y | MeasurableSpace.comap X inferInstance])
    (hf : Measurable f) (hfX : MemLp (fun u => f (X u)) 2 ν) :
    Var[fun u => Y u - f (X u); ν] =
      Var[fun u => Y u - g (X u); ν] + Var[fun u => g (X u) - f (X u); ν] := by
  set m : MeasurableSpace Ω' := MeasurableSpace.comap X inferInstance with hm
  have hle : m ≤ mΩ' := hXm.comap_le
  set W : Ω' → ℝ := fun u => Y u - f (X u) with hW
  have hWL : MemLp W 2 ν := hY.sub hfX
  have hfm : StronglyMeasurable[m] fun u => f (X u) :=
    (hf.comp (comap_measurable X)).stronglyMeasurable
  have hcW : ν[W | m] =ᵐ[ν] fun u => g (X u) - f (X u) := by
    have h1 : ν[W | m] =ᵐ[ν] ν[Y | m] - ν[fun u => f (X u) | m] :=
      condExp_sub (hY.integrable one_le_two) (hfX.integrable one_le_two) m
    rw [condExp_of_stronglyMeasurable hle hfm (hfX.integrable one_le_two)] at h1
    filter_upwards [h1, hg] with u h1 h2
    rw [h1, Pi.sub_apply, ← h2]
  have hgL : MemLp (fun u => g (X u)) 2 ν := (hY.condExp one_le_two).ae_eq hg.symm
  have hR : MemLp (fun u => Y u - g (X u)) 2 ν := hY.sub hgL
  have hmean : ∫ u, (Y u - g (X u)) ∂ν = 0 := by
    rw [integral_sub (hY.integrable one_le_two) (hgL.integrable one_le_two),
      integral_congr_ae hg, integral_condExp hle, sub_self]
  have hcv : ∫ u, (Var[W; ν | m]) u ∂ν = Var[fun u => Y u - g (X u); ν] := by
    rw [condVar, integral_condExp hle, variance_of_integral_eq_zero hR.aemeasurable hmean]
    refine integral_congr_ae ?_
    filter_upwards [hcW] with u hu
    change (W u - (ν[W | m]) u) ^ 2 = _
    rw [hu]
    simp only [hW]
    ring
  rw [← integral_condVar_add_variance_condExp hle hWL, hcv, variance_congr hcW]

/-- `var(Ŷcv) = var(Y − f(X))/n` for the nonlinear adjustment. -/
lemma variance_adjMean [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν) (hY : MemLp Y 2 ν)
    {f : 𝒳 → ℝ} (hf : Measurable f) (hfX : MemLp (fun u => f (X u)) 2 ν) :
    Var[adjMean Ys Xs X ν f; μ] = Var[fun u => Y u - f (X u); ν] / n := by
  have hs : IsSample (fun i ω => Ys i ω - f (Xs i ω)) (fun u => Y u - f (X u)) μ ν :=
    h.comp (g := fun p : ℝ × 𝒳 => p.1 - f p.2) (by fun_prop)
  have hL : MemLp (fun u => Y u - f (X u)) 2 ν := hY.sub hfX
  have e : adjMean Ys Xs X ν f =
      fun ω => avg (fun i ω => Ys i ω - f (Xs i ω)) ω + ∫ u, f (X u) ∂ν := by
    funext ω; rw [avg_sub]; rfl
  have hm : MemLp (avg fun i ω => Ys i ω - f (Xs i ω)) 2 μ :=
    memLp_avg fun i => (hs.ident i).memLp_iff.2 hL
  rw [e, variance_add_const hm.aestronglyMeasurable, variance_avg hs hL]

/-- **Eq. (6).** The regression function is an optimal adjustment: a measurable `g` with
`g(X) = E(Y | X)` almost surely exists, and every such `g` gives `var(Ŷcv)` at most that of any
measurable `f` with `f(X)` square-integrable. -/
theorem adjMean_optimal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hXm : Measurable X) (hY : MemLp Y 2 ν) :
    (∃ g : 𝒳 → ℝ, Measurable g ∧
        (fun u => g (X u)) =ᵐ[ν] ν[Y | MeasurableSpace.comap X inferInstance]) ∧
      ∀ g : 𝒳 → ℝ, Measurable g →
        (fun u => g (X u)) =ᵐ[ν] ν[Y | MeasurableSpace.comap X inferInstance] →
        ∀ f : 𝒳 → ℝ, Measurable f → MemLp (fun u => f (X u)) 2 ν →
          Var[adjMean Ys Xs X ν g; μ] ≤ Var[adjMean Ys Xs X ν f; μ] := by
  refine ⟨?_, fun g hgm hg f hf hfX => ?_⟩
  · obtain ⟨g, hg, he⟩ := (stronglyMeasurable_condExp (μ := ν) (f := Y)
      (m := MeasurableSpace.comap X inferInstance)).measurable.exists_eq_measurable_comp
    exact ⟨g, hg, by rw [he]; rfl⟩
  · have hgL : MemLp (fun u => g (X u)) 2 ν := (hY.condExp one_le_two).ae_eq hg.symm
    rw [variance_adjMean h hY hgm hgL, variance_adjMean h hY hf hfX,
      variance_sub_comp_eq hXm hY hg hf hfX]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have := variance_nonneg (fun u => g (X u) - f (X u)) ν
    linarith

end Nonlinear

/-! ### Two arms: equation (7) and §3.2.2 -/

section TwoArms

variable {nt nc : ℕ} {Yt Xt : Fin nt → Ω → ℝ} {Yc Xc : Fin nc → Ω → ℝ} {Y₁ Y₀ X₁ X₀ : Ω' → ℝ}

/-- **Eq. (7).** With `E X₁ = E X₀`, the difference of the two control-variate means does not
involve the mean of `X` and is unbiased for `δ`, for every fixed `θ`. -/
theorem deltaCv_unbiased (hnt : 0 < nt) (hnc : 0 < nc)
    (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν) (hY₁ : Integrable Y₁ ν)
    (hY₀ : Integrable Y₀ ν) (hX₁ : Integrable X₁ ν) (hX₀ : Integrable X₀ ν)
    (hX : ∫ u, X₁ u ∂ν = ∫ u, X₀ u ∂ν) (θ : ℝ) :
    (∀ ω, cvMean Yt Xt θ (∫ u, X₁ u ∂ν) ω - cvMean Yc Xc θ (∫ u, X₀ u ∂ν) ω =
        deltaCv Yt Xt Yc Xc θ ω) ∧
      ∫ ω, deltaCv Yt Xt Yc Xc θ ω ∂μ = ∫ u, Y₁ u ∂ν - ∫ u, Y₀ u ∂ν := by
  refine ⟨fun ω => ?_, ?_⟩
  · unfold cvMean deltaCv; rw [hX]; ring
  · rw [(integral_deltaCv hnt hnc h hY₁ hY₀ hX₁ hX₀ θ).1, hX]; ring

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **§3.2.2, equal second moments.** If `var Y`, `var X` and `cov(Y, X)` are the same in both
arms, the coefficient of eq. (4) is the best common `θ` and the printed
`var Δcv = var Δ (1 − ρ²)` holds with the per-arm `ρ = cor(Y₀, X₀) = cor(Y₁, X₁)`. -/
theorem variance_deltaCv_equal (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν)
    (hV : Var[Y₁; ν] = Var[Y₀; ν]) (hVX : Var[X₁; ν] = Var[X₀; ν])
    (hC : cov[Y₁, X₁; ν] = cov[Y₀, X₀; ν]) (hpos : 0 < Var[X₀; ν]) :
    Var[deltaCv Yt Xt Yc Xc (cvCoef Y₀ X₀ ν); μ] =
        Var[delta Yt Yc; μ] * (1 - pearsonCorr Y₀ X₀ ν ^ 2) ∧
      ∀ θ, Var[deltaCv Yt Xt Yc Xc (cvCoef Y₀ X₀ ν); μ] ≤ Var[deltaCv Yt Xt Yc Xc θ; μ] := by
  have hform : ∀ θ, Var[deltaCv Yt Xt Yc Xc θ; μ] =
      (1 / nt + 1 / nc) * Var[fun u => Y₀ u - θ * X₀ u; ν] := by
    intro θ
    rw [variance_deltaCv h hY₁ hY₀ hX₁ hX₀, variance_sub_mul hY₁ hX₁, variance_sub_mul hY₀ hX₀,
      hV, hVX, hC]
    ring
  refine ⟨?_, fun θ => ?_⟩
  · rw [hform, variance_sub_cvCoef hY₀ hX₀ hpos, (variance_delta h.fst hY₁ hY₀).2, hV]
    ring
  · rw [hform, hform, variance_sub_mul_eq_sq hY₀ hX₀ hpos θ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_nonneg hpos.le (sq_nonneg (θ - cvCoef Y₀ X₀ ν))
    linarith

end TwoArms

/-- **§3.2.2, equal arm sizes.** With `nt = nc = n` the printed form is exact for any second
moments if `θ` and `ρ` are computed from the within-arm moments averaged over the two arms:
`c̄ = (cov₁ + cov₀)/2`, `v̄_Y`, `v̄_X`, `θ = c̄/v̄_X`, and `ρ² = c̄²/(v̄_Y v̄_X)`. That `θ` is the
best common one. -/
theorem variance_deltaCv_balanced [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ}
    {Yt Xt Yc Xc : Fin n → Ω → ℝ} {Y₁ Y₀ X₁ X₀ : Ω' → ℝ}
    (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν)
    (hpY : 0 < Var[Y₁; ν] + Var[Y₀; ν]) (hpX : 0 < Var[X₁; ν] + Var[X₀; ν]) :
    let c := (cov[Y₁, X₁; ν] + cov[Y₀, X₀; ν]) / 2
    let vY := (Var[Y₁; ν] + Var[Y₀; ν]) / 2
    let vX := (Var[X₁; ν] + Var[X₀; ν]) / 2
    Var[deltaCv Yt Xt Yc Xc (c / vX); μ] = Var[delta Yt Yc; μ] * (1 - c ^ 2 / (vY * vX)) ∧
      ∀ θ, Var[deltaCv Yt Xt Yc Xc (c / vX); μ] ≤ Var[deltaCv Yt Xt Yc Xc θ; μ] := by
  intro c vY vX
  have hvY : vY ≠ 0 := (half_pos hpY).ne'
  have hvX : 0 < vX := half_pos hpX
  have hform : ∀ θ, Var[deltaCv Yt Xt Yc Xc θ; μ] =
      2 / n * (vX * (θ - c / vX) ^ 2 + (vY - c ^ 2 / vX)) := by
    intro θ
    have e : vX * (θ - c / vX) ^ 2 + (vY - c ^ 2 / vX) = vY + θ ^ 2 * vX - 2 * θ * c := by
      have := hvX.ne'
      field_simp
      ring
    rw [variance_deltaCv h hY₁ hY₀ hX₁ hX₀, variance_sub_mul hY₁ hX₁, variance_sub_mul hY₀ hX₀, e]
    simp only [c, vY, vX]
    ring
  refine ⟨?_, fun θ => ?_⟩
  · have hD : Var[delta Yt Yc; μ] = 2 / n * vY := by
      rw [(variance_delta h.fst hY₁ hY₀).2]; simp only [vY]; ring
    rw [hform, hD]
    have := hvX.ne'
    field_simp
    ring
  · rw [hform, hform]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_nonneg hvX.le (sq_nonneg (θ - c / vX))
    rw [sub_self]
    linarith

/-! ### Appendix B: the exact steps of equation (8) -/

/-- **Eq. (8), the exact steps.** For linear combinations `β₁ᵀZ + a` and `β₂ᵀZ + b` of a
square-integrable vector `Z` with covariance matrix `Σ`, the constants drop out and the optimal
coefficient is `β₁ᵀΣβ₂ / β₂ᵀΣβ₂`; it minimizes the variance of `β₁ᵀZ + a − θ(β₂ᵀZ + b)`. -/
theorem cvCoef_linear_comb [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 μ) (β₁ β₂ : ι → ℝ) (a b : ℝ)
    (hpos : 0 < ∑ i, ∑ j, β₂ i * β₂ j * cov[Z i, Z j; μ]) :
    let A := fun ω => ∑ i, β₁ i * Z i ω + a
    let B := fun ω => ∑ i, β₂ i * Z i ω + b
    cvCoef A B μ = (∑ i, ∑ j, β₁ i * β₂ j * cov[Z i, Z j; μ]) /
        (∑ i, ∑ j, β₂ i * β₂ j * cov[Z i, Z j; μ]) ∧
      ∀ θ, Var[fun ω => A ω - cvCoef A B μ * B ω; μ] ≤ Var[fun ω => A ω - θ * B ω; μ] := by
  intro A B
  have hL : ∀ (β : ι → ℝ), MemLp (fun ω => ∑ i, β i * Z i ω) 2 μ := fun β =>
    memLp_finsetSum univ fun i _ => (hZ i).const_mul (β i)
  have hA : MemLp A 2 μ := (hL β₁).add (memLp_const a)
  have hB : MemLp B 2 μ := (hL β₂).add (memLp_const b)
  have hcov : ∀ β γ : ι → ℝ, cov[fun ω => ∑ i, β i * Z i ω, fun ω => ∑ i, γ i * Z i ω; μ] =
      ∑ i, ∑ j, β i * γ j * cov[Z i, Z j; μ] := by
    intro β γ
    rw [covariance_fun_sum_fun_sum (fun i => (hZ i).const_mul (β i))
      (fun i => (hZ i).const_mul (γ i))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hAB : cov[A, B; μ] = ∑ i, ∑ j, β₁ i * β₂ j * cov[Z i, Z j; μ] := by
    rw [covariance_add_const_left ((hL β₁).integrable one_le_two),
      covariance_add_const_right ((hL β₂).integrable one_le_two), hcov]
  have hBB : Var[B; μ] = ∑ i, ∑ j, β₂ i * β₂ j * cov[Z i, Z j; μ] := by
    rw [variance_add_const (hL β₂).aestronglyMeasurable, ← covariance_self (hL β₂).aemeasurable,
      hcov]
  refine ⟨by rw [cvCoef, hAB, hBB], fun θ => ?_⟩
  rw [← hBB] at hpos
  rw [variance_sub_mul_eq_sq hA hB hpos θ]
  have := mul_nonneg hpos.le (sq_nonneg (θ - cvCoef A B μ))
  linarith

end ExperimentLib.DengXuKohaviWalker.Population
