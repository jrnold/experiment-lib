/-
Prékopa's step in §4.2 of Deng, Li & Lu (arXiv:1910.03788v2): a log-concave prior gives a
log-concave marginal, so `Var(μ | Δ) ≤ v`.

The marginal is `marg P v Δ = ∫ φ(Δ; μ, v) dP(μ)`. The Gaussian kernel `(μ, Δ) ↦ φ(Δ; μ, v)` is
jointly log-concave, since `(Δ − μ)²` is convex in the pair. If the prior has the
Prékopa–Leindler property (TauCeti's `Measure.HasPrekopaLeindler`), integrating the kernel in `μ`
gives a log-concave function of `Δ`. Lebesgue measure has the property
(`TauCeti.Real.hasPrekopaLeindler_volume`), and a log-concave density preserves it
(`Measure.HasPrekopaLeindler.withDensity`), so every prior with a log-concave density has it, and
so does a point mass.

* `logConcave_like`: the kernel is log-concave on `ℝ × ℝ`.
* `logConcave_marg`: a prior with the Prékopa–Leindler property gives a log-concave marginal.
* `concaveOn_log_marg`, `deriv2_log_marg_nonpos`: so `l = log marg` is concave and
  `l''(Δ) ≤ 0` everywhere.
* `hasPrekopaLeindler_withDensity`, `hasPrekopaLeindler_of_isLogConcaveMeasure`: priors with a
  log-concave density (PaperLib's `IsLogConcaveMeasure`) have the property.
* `postVar_le_of_prekopa`, `postVar_le_of_logConcavePrior`, `postVar_le_of_isLogConcaveMeasure`
  (**§4.2**): the posterior variance is at most `v`, with no hypothesis on the marginal.
-/
module

public import ExperimentLib.Papers.DengLiLu.Tweedie
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

/-- The Gaussian kernel `(μ, Δ) ↦ φ(Δ; μ, v)` is log-concave on `ℝ × ℝ`: it is a constant times
`exp(−(Δ − μ)²/(2v))`, the exponential of a concave function of the pair. -/
theorem logConcave_like (v : ℝ≥0) :
    TauCeti.LogConcave fun p : ℝ × ℝ ↦ ENNReal.ofReal (like v p.1 p.2) := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have hc : (0 : ℝ) ≤ 1 / (2 * v) := by positivity
  have hN := TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := ℝ) hc
  have hG : TauCeti.LogConcave
      ((fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / (2 * (v : ℝ))) * ‖x‖ ^ 2))) ∘ L) := by
    rw [TauCeti.logConcave_def] at hN ⊢
    intro x y a b ha hb hab
    simpa only [Function.comp_apply, map_add, map_smul] using hN (x := L x) (y := L y) ha hb hab
  have h := (TauCeti.logConcave_const (E := ℝ × ℝ) (ENNReal.ofReal (c0 v))).mul hG
  convert h using 1
  funext p
  simp only [Pi.mul_apply, Function.comp_apply, like_eq_c0, L, LinearMap.sub_apply,
    LinearMap.snd_apply, LinearMap.fst_apply, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.ofReal_mul (c0_nonneg v)]
  congr 3
  ring

variable {P : Measure ℝ} [IsFiniteMeasure P] {v : ℝ≥0}

lemma ofReal_marg (v : ℝ≥0) (x : ℝ) :
    ENNReal.ofReal (marg P v x) = ∫⁻ μ, ENNReal.ofReal (like v μ x) ∂P :=
  ofReal_integral_eq_lintegral_ofReal (integrable_like v x)
    (ae_of_all _ fun μ ↦ like_nonneg v μ x)

/-- **Prékopa's theorem for the marginal.** If the prior has the Prékopa–Leindler property at
every weight in `[0, 1]`, the marginal density `Δ ↦ ∫ φ(Δ; μ, v) dP(μ)` is log-concave. -/
theorem logConcave_marg (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.HasPrekopaLeindler θ) (v : ℝ≥0) :
    TauCeti.LogConcave fun x ↦ ENNReal.ofReal (marg P v x) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  have ha' : a = 1 - b := by linarith
  subst ha'
  simp only [ofReal_marg]
  have hm : ∀ z, Measurable fun μ ↦ ENNReal.ofReal (like v μ z) :=
    fun z ↦ (continuous_like_left v z).measurable.ennreal_ofReal
  refine (Measure.hasPrekopaLeindler_def P b).1 (hP b hb (by linarith)) (hm x) (hm y)
    (hm _) fun μ₁ μ₂ ↦ ?_
  have h := (TauCeti.logConcave_def.1 (logConcave_like v)) (x := (μ₁, x)) (y := (μ₂, y)) ha hb
    hab
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h

/-- Under the hypothesis of `logConcave_marg`, `l = log marg` is concave. -/
theorem concaveOn_log_marg [NeZero P] (hv : v ≠ 0)
    (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.HasPrekopaLeindler θ) :
    ConcaveOn ℝ Set.univ fun y ↦ Real.log (marg P v y) := by
  rw [← TauCeti.logConcave_ofReal_exp_iff]
  have e : (fun y ↦ ENNReal.ofReal (Real.exp (Real.log (marg P v y)))) =
      fun y ↦ ENNReal.ofReal (marg P v y) := by
    funext y
    rw [Real.exp_log (marg_pos hv y)]
  rw [e]
  exact logConcave_marg hP v

/-- Under the hypothesis of `logConcave_marg`, `l''(Δ) ≤ 0` at every `Δ`. -/
theorem deriv2_log_marg_nonpos [NeZero P] (hv : v ≠ 0)
    (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.HasPrekopaLeindler θ) (x : ℝ) :
    deriv (deriv fun y ↦ Real.log (marg P v y)) x ≤ 0 := by
  have hd : ∀ y ∈ Set.univ, DifferentiableAt ℝ (fun y ↦ Real.log (marg P v y)) y :=
    fun y _ ↦ ((hasDerivAt_marg (P := P) hv y).log (marg_pos hv y).ne').differentiableAt
  have hanti := ConcaveOn.antitoneOn_deriv (concaveOn_log_marg hv hP) hd
  exact Antitone.deriv_nonpos fun a b hab ↦ hanti trivial trivial hab

/-- **§4.2, from the Prékopa–Leindler property of the prior.** The posterior variance is at most
the unadjusted variance `v = σ²/N` at every `Δ`. -/
theorem postVar_le_of_prekopa [NeZero P] (hv : v ≠ 0)
    (hP : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → P.HasPrekopaLeindler θ) (x : ℝ) :
    postVar P v x ≤ v :=
  postVar_le_of_logConcave hv x (deriv2_log_marg_nonpos hv hP x)

/-- A prior with a measurable log-concave density with respect to Lebesgue measure has the
Prékopa–Leindler property at every weight in `[0, 1]`. -/
theorem hasPrekopaLeindler_withDensity {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hlc : TauCeti.LogConcave p) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (volume.withDensity p).HasPrekopaLeindler θ :=
  (TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁).withDensity hθ₀ hθ₁ hp hlc

/-- A log-concave probability measure on `ℝ` (PaperLib's `IsLogConcaveMeasure`: a probability
measure with a measurable log-concave Lebesgue density) has the Prékopa–Leindler property at every
weight in `[0, 1]`. -/
theorem hasPrekopaLeindler_of_isLogConcaveMeasure {Q : Measure ℝ} (hQ : IsLogConcaveMeasure Q)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : Q.HasPrekopaLeindler θ := by
  obtain ⟨-, p, hp, hlc, rfl⟩ := hQ
  exact hasPrekopaLeindler_withDensity hp hlc hθ₀ hθ₁

/-- **§4.2 for a log-concave prior density.** If the prior is `p(μ) dμ` with `p` measurable and
log-concave (and the prior finite and nonzero), then `Var(μ | Δ) ≤ v` at every `Δ`. -/
theorem postVar_le_of_logConcavePrior {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    (hlc : TauCeti.LogConcave p) [IsFiniteMeasure (volume.withDensity p)]
    [NeZero (volume.withDensity p)] (hv : v ≠ 0) (x : ℝ) :
    postVar (volume.withDensity p) v x ≤ v :=
  postVar_le_of_prekopa hv (fun _ h0 h1 ↦ hasPrekopaLeindler_withDensity hp hlc h0 h1) x

/-- **§4.2 for a log-concave prior** in PaperLib's sense (`IsLogConcaveMeasure`): `Var(μ | Δ) ≤ v`
at every `Δ`. -/
theorem postVar_le_of_isLogConcaveMeasure {Q : Measure ℝ} (hQ : IsLogConcaveMeasure Q)
    (hv : v ≠ 0) (x : ℝ) : postVar Q v x ≤ v := by
  have : IsProbabilityMeasure Q := hQ.1
  exact postVar_le_of_prekopa hv
    (fun _ h0 h1 ↦ hasPrekopaLeindler_of_isLogConcaveMeasure hQ h0 h1) x

end DengLiLu
end ExperimentLib
