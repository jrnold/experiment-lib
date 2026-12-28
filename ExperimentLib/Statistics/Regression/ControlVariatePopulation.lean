module

public import ExperimentLib.ForMathlib.Probability.Moments.VarianceSum
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Statistics.Dependence.Correlation

/-!
# Control variates (CUPED) for square-integrable variables on any probability space

Control-variate algebra and sampling for observations on a probability space `(Ω, μ)` that are
independent copies of population variables on a second probability space `(Ω', ν)`
[deng2013]. Unbiasedness needs integrable variables and variances need square-integrable ones;
nothing is assumed about their supports. The finite-design versions are in
`Statistics/Regression/ControlVariateSampling.lean`.

## Main definitions

* `IsSample`: observations with the law of a population variable, pairwise independent (which
  independent observations are).
* `IsTwoArmSample`, `IsPairedSample`: a treatment sample and a control sample, independent of each
  other.
* `avg`, `delta`, `deltaCv`: the sample mean, the difference of two arm means, and that difference
  with a control variate and one coefficient `θ` for both arms.
* `cvCoef`: the coefficient `cov(Y, X)/var X`.

## Main results

* `variance_sub_mul`, `variance_sub_mul_eq_sq`, `variance_sub_cvCoef`: the variance of `Y − θX`,
  its completed square, and its minimum `var Y (1 − ρ²)`.
* `integral_avg`, `variance_avg`, `covariance_avg`: moments of sample means.
* `integral_delta`, `variance_delta`, `integral_deltaCv`, `variance_deltaCv`.
* `variance_deltaCv_opt`, `cvCoef_delta`: the best common `θ`.
* `isSample_pi`, `isTwoArmSample_pi`: such samples exist for every population and sample size.

## Implementation notes

Moved from `Papers/DengXuKohaviWalker/Population.lean`; DengHagarStevens uses these results too.

## References

* [deng2013]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib.Statistics.Regression.Population

variable {Ω Ω' E F : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  [MeasurableSpace E] [MeasurableSpace F] {μ : Measure Ω} {ν : Measure Ω'}

/-! ### Samples and sample means -/

/-- `Z₁, …, Zₙ` on `(Ω, μ)` are pairwise independent and each has the law of the population
variable `ζ` on `(Ω', ν)`. Independent, identically distributed observations satisfy this. -/
structure IsSample {n : ℕ} (Z : Fin n → Ω → E) (ζ : Ω' → E) (μ : Measure Ω) (ν : Measure Ω') :
    Prop where
  /-- The observations are pairwise independent. -/
  indep : Pairwise fun i j => Z i ⟂ᵢ[μ] Z j
  /-- Each observation has the population law. -/
  ident : ∀ i, IdentDistrib (Z i) ζ μ ν

/-- A measurable function of the observations is a sample of that function of `ζ`. -/
lemma IsSample.comp {n : ℕ} {Z : Fin n → Ω → E} {ζ : Ω' → E} (h : IsSample Z ζ μ ν)
    {g : E → F} (hg : Measurable g) :
    IsSample (fun i ω => g (Z i ω)) (fun u => g (ζ u)) μ ν :=
  ⟨fun _ _ hij => (h.indep hij).comp hg hg, fun i => (h.ident i).comp hg⟩

/-- The sample mean `(1/n) ∑ᵢ fᵢ`. -/
noncomputable def avg {n : ℕ} (f : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, f i ω) / n

lemma avg_sub_mul {n : ℕ} (f g : Fin n → Ω → ℝ) (θ : ℝ) (ω : Ω) :
    avg (fun i ω => f i ω - θ * g i ω) ω = avg f ω - θ * avg g ω := by
  unfold avg
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma avg_sub {n : ℕ} (f g : Fin n → Ω → ℝ) (ω : Ω) :
    avg (fun i ω => f i ω - g i ω) ω = avg f ω - avg g ω := by
  unfold avg
  rw [Finset.sum_sub_distrib]
  ring

lemma integrable_avg {n : ℕ} {f : Fin n → Ω → ℝ} (h : ∀ i, Integrable (f i) μ) :
    Integrable (avg f) μ :=
  (integrable_finsetSum _ fun i _ => h i).div_const _

lemma memLp_avg {n : ℕ} {f : Fin n → Ω → ℝ} (h : ∀ i, MemLp (f i) 2 μ) :
    MemLp (avg f) 2 μ := by
  have h1 := (memLp_finsetSum univ fun i _ => h i).const_mul ((n : ℝ)⁻¹)
  have h2 : avg f = fun ω => (n : ℝ)⁻¹ * ∑ i, f i ω := by
    funext ω; unfold avg; rw [div_eq_inv_mul]
  rw [h2]; exact h1

/-- A sample mean is unbiased for the population mean. -/
lemma integral_avg {n : ℕ} (hn : 0 < n) {f : Fin n → Ω → ℝ} {φ : Ω' → ℝ}
    (h : ∀ i, IdentDistrib (f i) φ μ ν) (hφ : Integrable φ ν) :
    ∫ ω, avg f ω ∂μ = ∫ u, φ u ∂ν := by
  unfold avg
  rw [integral_div, integral_finsetSum _ fun i _ => (h i).integrable_iff.2 hφ,
    Finset.sum_congr rfl fun i _ => (h i).integral_eq]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- `var(Ȳ) = var(Y)/n`. -/
lemma variance_avg {n : ℕ} {f : Fin n → Ω → ℝ} {φ : Ω' → ℝ} (h : IsSample f φ μ ν)
    (hφ : MemLp φ 2 ν) : Var[avg f; μ] = Var[φ; ν] / n := by
  have h2 : avg f = fun ω => ∑ i, (n : ℝ)⁻¹ * f i ω := by
    funext ω; unfold avg; rw [div_eq_inv_mul, Finset.mul_sum]
  rw [h2, IndepFun.variance_sum_mul (fun _ => (n : ℝ)⁻¹)
    (fun i _ => (h.ident i).memLp_iff.2 hφ) (fun i _ j _ hij => h.indep hij),
    Finset.sum_congr rfl fun i _ => by rw [(h.ident i).variance_eq]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-! ### The scalar algebra of a control variate -/

/-- The coefficient `θ* = cov(Y, X)/var X`. -/
noncomputable def cvCoef (Y X : Ω → ℝ) (μ : Measure Ω) : ℝ := cov[Y, X; μ] / Var[X; μ]

lemma memLp_sub_mul {Y X : Ω → ℝ} (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) (θ : ℝ) :
    MemLp (fun u => Y u - θ * X u) 2 μ := hY.sub (hX.const_mul θ)

/-- `var(Y − θX) = var Y + θ² var X − 2θ cov(Y, X)`. -/
theorem variance_sub_mul [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : MemLp X 2 μ) (θ : ℝ) :
    Var[fun u => Y u - θ * X u; μ] = Var[Y; μ] + θ ^ 2 * Var[X; μ] - 2 * θ * cov[Y, X; μ] := by
  have h : Var[fun u => Y u - θ * X u; μ] =
      Var[Y; μ] - 2 * cov[Y, fun u => θ * X u; μ] + Var[fun u => θ * X u; μ] :=
    variance_sub hY (hX.const_mul θ)
  rw [h, covariance_const_mul_right, variance_const_mul]
  ring

/-- A fixed `θ` lowers the variance exactly when `θ(θ var X − 2 cov(Y, X)) < 0`. -/
theorem variance_sub_mul_lt_iff [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : MemLp X 2 μ) (θ : ℝ) :
    Var[fun u => Y u - θ * X u; μ] < Var[Y; μ] ↔
      θ * (θ * Var[X; μ] - 2 * cov[Y, X; μ]) < 0 := by
  rw [variance_sub_mul hY hX]
  constructor <;> intro h <;> nlinarith

/-- Completing the square in `θ`. -/
lemma variance_sub_mul_eq_sq [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : MemLp X 2 μ) (hpos : 0 < Var[X; μ]) (θ : ℝ) :
    Var[fun u => Y u - θ * X u; μ] =
      Var[X; μ] * (θ - cvCoef Y X μ) ^ 2 + Var[fun u => Y u - cvCoef Y X μ * X u; μ] := by
  rw [variance_sub_mul hY hX, variance_sub_mul hY hX, cvCoef]
  have := hpos.ne'
  field_simp
  ring

/-- `ρ² var Y var X = cov(Y, X)²`, also when a variance is zero. -/
lemma pearsonCorr_sq_mul [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : MemLp X 2 μ) :
    pearsonCorr Y X μ ^ 2 * (Var[Y; μ] * Var[X; μ]) = cov[Y, X; μ] ^ 2 := by
  have hcs := covariance_sq_le_variance_mul hY hX
  have hsq : (√Var[Y; μ] * √Var[X; μ]) ^ 2 = Var[Y; μ] * Var[X; μ] := by
    rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  rw [pearsonCorr_def, div_pow, hsq]
  by_cases h0 : Var[Y; μ] * Var[X; μ] = 0
  · rw [h0] at hcs ⊢
    rw [mul_zero]
    exact le_antisymm (sq_nonneg _) hcs
  · exact div_mul_cancel₀ _ h0

/-- At `θ*` the variance is `var Y (1 − ρ²)`. -/
theorem variance_sub_cvCoef [IsProbabilityMeasure μ] {Y X : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hX : MemLp X 2 μ) (hpos : 0 < Var[X; μ]) :
    Var[fun u => Y u - cvCoef Y X μ * X u; μ] = Var[Y; μ] * (1 - pearsonCorr Y X μ ^ 2) := by
  have h := pearsonCorr_sq_mul hY hX
  have h' : Var[Y; μ] * pearsonCorr Y X μ ^ 2 = cov[Y, X; μ] ^ 2 / Var[X; μ] := by
    rw [eq_div_iff hpos.ne', ← h]; ring
  rw [variance_sub_mul hY hX, mul_sub, mul_one, h', cvCoef]
  have := hpos.ne'
  field_simp
  ring

/-! ### Paired samples -/

section Paired

variable {n : ℕ} {Ys Xs : Fin n → Ω → ℝ} {Y X : Ω' → ℝ}

/-- The pairs `(Yᵢ, Xᵢ)` give a sample of `Y − θX`. -/
lemma IsSample.sub_mul (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (θ : ℝ) : IsSample (fun i ω => Ys i ω - θ * Xs i ω) (fun u => Y u - θ * X u) μ ν :=
  h.comp (g := fun p : ℝ × ℝ => p.1 - θ * p.2) (by fun_prop)

lemma IsSample.fst (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν) :
    IsSample Ys Y μ ν := h.comp (g := fun p : ℝ × ℝ => p.1) measurable_fst

lemma IsSample.snd (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν) :
    IsSample Xs X μ ν := h.comp (g := fun p : ℝ × ℝ => p.2) measurable_snd

/-- `cov(Ȳ, X̄) = cov(Y, X)/n`. -/
lemma covariance_avg [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (hY : MemLp Y 2 ν) (hX : MemLp X 2 ν) :
    cov[avg Ys, avg Xs; μ] = cov[Y, X; ν] / n := by
  have hLY : MemLp (avg Ys) 2 μ := memLp_avg fun i => (h.fst.ident i).memLp_iff.2 hY
  have hLX : MemLp (avg Xs) 2 μ := memLp_avg fun i => (h.snd.ident i).memLp_iff.2 hX
  have h1 := variance_avg (h.sub_mul 1) (memLp_sub_mul hY hX 1)
  have e : avg (fun i ω => Ys i ω - 1 * Xs i ω) = fun ω => avg Ys ω - 1 * avg Xs ω :=
    funext fun ω => avg_sub_mul Ys Xs 1 ω
  rw [e, variance_sub_mul hLY hLX, variance_sub_mul hY hX, variance_avg h.fst hY,
    variance_avg h.snd hX] at h1
  linear_combination (-1 / 2 : ℝ) * h1

end Paired

/-! ### Two arms -/

/-- A treatment sample of `ζ₁` and a control sample of `ζ₀`, independent of each other. -/
structure IsTwoArmSample {nt nc : ℕ} (Zt : Fin nt → Ω → E) (Zc : Fin nc → Ω → E)
    (ζ₁ ζ₀ : Ω' → E) (μ : Measure Ω) (ν : Measure Ω') : Prop where
  /-- The treatment observations. -/
  treat : IsSample Zt ζ₁ μ ν
  /-- The control observations. -/
  control : IsSample Zc ζ₀ μ ν
  /-- Observations in different arms are independent. -/
  cross : ∀ i j, Zt i ⟂ᵢ[μ] Zc j

lemma IsTwoArmSample.comp {nt nc : ℕ} {Zt : Fin nt → Ω → E} {Zc : Fin nc → Ω → E}
    {ζ₁ ζ₀ : Ω' → E} (h : IsTwoArmSample Zt Zc ζ₁ ζ₀ μ ν) {g : E → F} (hg : Measurable g) :
    IsTwoArmSample (fun i ω => g (Zt i ω)) (fun i ω => g (Zc i ω)) (fun u => g (ζ₁ u))
      (fun u => g (ζ₀ u)) μ ν :=
  ⟨h.treat.comp hg, h.control.comp hg, fun i j => (h.cross i j).comp hg hg⟩

/-- The difference in means `Δ = Ȳ⁽ᵗ⁾ − Ȳ⁽ᶜ⁾`. -/
noncomputable def delta {nt nc : ℕ} (Yt : Fin nt → Ω → ℝ) (Yc : Fin nc → Ω → ℝ) (ω : Ω) : ℝ :=
  avg Yt ω - avg Yc ω

/-- `Δcv = (Ȳ⁽ᵗ⁾ − θX̄⁽ᵗ⁾) − (Ȳ⁽ᶜ⁾ − θX̄⁽ᶜ⁾)`, with one `θ` for both arms. -/
noncomputable def deltaCv {nt nc : ℕ} (Yt Xt : Fin nt → Ω → ℝ) (Yc Xc : Fin nc → Ω → ℝ)
    (θ : ℝ) (ω : Ω) : ℝ :=
  (avg Yt ω - θ * avg Xt ω) - (avg Yc ω - θ * avg Xc ω)

section TwoArms

variable {nt nc : ℕ} {Yt Xt : Fin nt → Ω → ℝ} {Yc Xc : Fin nc → Ω → ℝ} {Y₁ Y₀ X₁ X₀ : Ω' → ℝ}

/-- `Δ` is unbiased for the shift of the mean. -/
theorem integral_delta (hnt : 0 < nt) (hnc : 0 < nc) (h : IsTwoArmSample Yt Yc Y₁ Y₀ μ ν)
    (h₁ : Integrable Y₁ ν) (h₀ : Integrable Y₀ ν) :
    ∫ ω, delta Yt Yc ω ∂μ = ∫ u, Y₁ u ∂ν - ∫ u, Y₀ u ∂ν := by
  unfold delta
  rw [integral_sub (integrable_avg fun i => (h.treat.ident i).integrable_iff.2 h₁)
    (integrable_avg fun i => (h.control.ident i).integrable_iff.2 h₀),
    integral_avg hnt h.treat.ident h₁, integral_avg hnc h.control.ident h₀]

lemma deltaCv_eq_sub (θ : ℝ) (ω : Ω) :
    deltaCv Yt Xt Yc Xc θ ω = delta Yt Yc ω - θ * delta Xt Xc ω := by
  unfold deltaCv delta; ring

/-- `Δcv` is the plain delta of `Y − θX`. -/
lemma deltaCv_eq_delta (θ : ℝ) : deltaCv Yt Xt Yc Xc θ =
    delta (fun i ω => Yt i ω - θ * Xt i ω) (fun i ω => Yc i ω - θ * Xc i ω) := by
  funext ω; unfold delta; rw [avg_sub_mul, avg_sub_mul]; rfl

/-- The pairs `(Y, X)` in both arms. -/
abbrev IsPairedSample (Yt Xt : Fin nt → Ω → ℝ) (Yc Xc : Fin nc → Ω → ℝ) (Y₁ X₁ Y₀ X₀ : Ω' → ℝ)
    (μ : Measure Ω) (ν : Measure Ω') : Prop :=
  IsTwoArmSample (fun i ω => (Yt i ω, Xt i ω)) (fun i ω => (Yc i ω, Xc i ω))
    (fun u => (Y₁ u, X₁ u)) (fun u => (Y₀ u, X₀ u)) μ ν

lemma IsPairedSample.sub_mul (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν) (θ : ℝ) :
    IsTwoArmSample (fun i ω => Yt i ω - θ * Xt i ω) (fun i ω => Yc i ω - θ * Xc i ω)
      (fun u => Y₁ u - θ * X₁ u) (fun u => Y₀ u - θ * X₀ u) μ ν :=
  IsTwoArmSample.comp h (g := fun p : ℝ × ℝ => p.1 - θ * p.2) (by fun_prop)

lemma IsPairedSample.fst (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν) :
    IsTwoArmSample Yt Yc Y₁ Y₀ μ ν :=
  IsTwoArmSample.comp h (g := fun p : ℝ × ℝ => p.1) measurable_fst

lemma IsPairedSample.snd (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν) :
    IsTwoArmSample Xt Xc X₁ X₀ μ ν :=
  IsTwoArmSample.comp h (g := fun p : ℝ × ℝ => p.2) measurable_snd

/-- `E Δcv = δ − θ(E X₁ − E X₀)`; so if treatment moves `E X` and `θ ≠ 0`, then
`Δcv` is biased. -/
theorem integral_deltaCv (hnt : 0 < nt) (hnc : 0 < nc)
    (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν) (hY₁ : Integrable Y₁ ν)
    (hY₀ : Integrable Y₀ ν) (hX₁ : Integrable X₁ ν) (hX₀ : Integrable X₀ ν) (θ : ℝ) :
    ∫ ω, deltaCv Yt Xt Yc Xc θ ω ∂μ =
        (∫ u, Y₁ u ∂ν - ∫ u, Y₀ u ∂ν) - θ * (∫ u, X₁ u ∂ν - ∫ u, X₀ u ∂ν) ∧
      (θ ≠ 0 → ∫ u, X₁ u ∂ν ≠ ∫ u, X₀ u ∂ν →
        ∫ ω, deltaCv Yt Xt Yc Xc θ ω ∂μ ≠ ∫ u, Y₁ u ∂ν - ∫ u, Y₀ u ∂ν) := by
  have key : ∫ ω, deltaCv Yt Xt Yc Xc θ ω ∂μ =
      (∫ u, Y₁ u ∂ν - ∫ u, Y₀ u ∂ν) - θ * (∫ u, X₁ u ∂ν - ∫ u, X₀ u ∂ν) := by
    rw [deltaCv_eq_delta, integral_delta hnt hnc (h.sub_mul θ) (hY₁.sub (hX₁.const_mul θ))
      (hY₀.sub (hX₀.const_mul θ)), integral_sub hY₁ (hX₁.const_mul θ),
      integral_sub hY₀ (hX₀.const_mul θ), integral_const_mul, integral_const_mul]
    ring
  refine ⟨key, fun hθ hne he => ?_⟩
  rw [key, sub_eq_self] at he
  exact (mul_ne_zero hθ (sub_ne_zero.2 hne)) he

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾ = var Y₁/nt + var Y₀/nc`. -/
theorem variance_delta (h : IsTwoArmSample Yt Yc Y₁ Y₀ μ ν) (h₁ : MemLp Y₁ 2 ν)
    (h₀ : MemLp Y₀ 2 ν) :
    Var[delta Yt Yc; μ] = Var[avg Yt; μ] + Var[avg Yc; μ] ∧
      Var[delta Yt Yc; μ] = Var[Y₁; ν] / nt + Var[Y₀; ν] / nc := by
  have hLt : ∀ i, MemLp (Yt i) 2 μ := fun i => (h.treat.ident i).memLp_iff.2 h₁
  have hLc : ∀ i, MemLp (Yc i) 2 μ := fun i => (h.control.ident i).memLp_iff.2 h₀
  have hcov : cov[avg Yt, avg Yc; μ] = 0 := by
    unfold avg
    rw [covariance_fun_div_left, covariance_fun_div_right,
      covariance_fun_sum_fun_sum hLt hLc,
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        (h.cross i j).covariance_eq_zero (hLt i) (hLc j)]
    simp
  have key : Var[delta Yt Yc; μ] = Var[avg Yt; μ] + Var[avg Yc; μ] := by
    have : Var[delta Yt Yc; μ] = Var[avg Yt; μ] - 2 * cov[avg Yt, avg Yc; μ] + Var[avg Yc; μ] :=
      variance_sub (memLp_avg hLt) (memLp_avg hLc)
    rw [this, hcov]; ring
  exact ⟨key, by rw [key, variance_avg h.treat h₁, variance_avg h.control h₀]⟩

omit [IsProbabilityMeasure ν] in
/-- `var Δcv = var(Y₁ − θX₁)/nt + var(Y₀ − θX₀)/nc`. -/
theorem variance_deltaCv (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν)
    (θ : ℝ) :
    Var[deltaCv Yt Xt Yc Xc θ; μ] =
      Var[fun u => Y₁ u - θ * X₁ u; ν] / nt + Var[fun u => Y₀ u - θ * X₀ u; ν] / nc := by
  rw [deltaCv_eq_delta]
  exact (variance_delta (h.sub_mul θ) (memLp_sub_mul hY₁ hX₁ θ) (memLp_sub_mul hY₀ hX₀ θ)).2

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma memLp_delta (h : IsTwoArmSample Yt Yc Y₁ Y₀ μ ν) (h₁ : MemLp Y₁ 2 ν)
    (h₀ : MemLp Y₀ 2 ν) : MemLp (delta Yt Yc) 2 μ :=
  (memLp_avg fun i => (h.treat.ident i).memLp_iff.2 h₁).sub
    (memLp_avg fun i => (h.control.ident i).memLp_iff.2 h₀)

/-- `cov(Δ, Δ_X) = cov(Y₁, X₁)/nt + cov(Y₀, X₀)/nc`. -/
lemma covariance_delta (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν) :
    cov[delta Yt Yc, delta Xt Xc; μ] = cov[Y₁, X₁; ν] / nt + cov[Y₀, X₀; ν] / nc := by
  have h1 := variance_deltaCv h hY₁ hY₀ hX₁ hX₀ 1
  have e : deltaCv Yt Xt Yc Xc 1 = fun ω => delta Yt Yc ω - 1 * delta Xt Xc ω :=
    funext fun ω => deltaCv_eq_sub 1 ω
  rw [e, variance_sub_mul (memLp_delta h.fst hY₁ hY₀) (memLp_delta h.snd hX₁ hX₀),
    variance_sub_mul hY₁ hX₁, variance_sub_mul hY₀ hX₀, (variance_delta h.fst hY₁ hY₀).2,
    (variance_delta h.snd hX₁ hX₀).2] at h1
  linear_combination (-1 / 2 : ℝ) * h1

/-- **The best common `θ`.** `cov(Δ, Δ_X)/var Δ_X =
(cov(Y₁, X₁)/nt + cov(Y₀, X₀)/nc)/(var X₁/nt + var X₀/nc)`: each arm is weighted by the inverse
of its size. -/
theorem cvCoef_delta (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν) :
    cvCoef (delta Yt Yc) (delta Xt Xc) μ =
      (cov[Y₁, X₁; ν] / nt + cov[Y₀, X₀; ν] / nc) / (Var[X₁; ν] / nt + Var[X₀; ν] / nc) := by
  rw [cvCoef, covariance_delta h hY₁ hY₀ hX₁ hX₀, (variance_delta h.snd hX₁ hX₀).2]

omit [IsProbabilityMeasure ν] in
/-- At the best common `θ`, `var Δcv = var Δ (1 − ρ_Δ²)` with
`ρ_Δ = cor(Δ, Δ_X)`, and no common `θ` does better. -/
theorem variance_deltaCv_opt (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν)
    (hpos : 0 < Var[delta Xt Xc; μ]) :
    Var[deltaCv Yt Xt Yc Xc (cvCoef (delta Yt Yc) (delta Xt Xc) μ); μ] =
        Var[delta Yt Yc; μ] * (1 - pearsonCorr (delta Yt Yc) (delta Xt Xc) μ ^ 2) ∧
      ∀ θ, Var[deltaCv Yt Xt Yc Xc (cvCoef (delta Yt Yc) (delta Xt Xc) μ); μ] ≤
        Var[deltaCv Yt Xt Yc Xc θ; μ] := by
  have hA := memLp_delta h.fst hY₁ hY₀
  have hB := memLp_delta h.snd hX₁ hX₀
  have e : ∀ θ, deltaCv Yt Xt Yc Xc θ = fun ω => delta Yt Yc ω - θ * delta Xt Xc ω :=
    fun θ => funext fun ω => deltaCv_eq_sub θ ω
  refine ⟨by rw [e, variance_sub_cvCoef hA hB hpos], fun θ => ?_⟩
  rw [e, e, variance_sub_mul_eq_sq hA hB hpos θ]
  have := mul_nonneg hpos.le (sq_nonneg (θ - cvCoef (delta Yt Yc) (delta Xt Xc) μ))
  linarith

end TwoArms

/-! ### Such samples exist -/

/-- Coordinates of a product measure are a sample of any measurable population variable. -/
theorem isSample_pi [IsProbabilityMeasure ν] (n : ℕ) {ζ : Ω' → E} (hζ : Measurable ζ) :
    IsSample (fun (i : Fin n) (ω : Fin n → Ω') => ζ (ω i)) ζ (Measure.pi fun _ => ν) ν :=
  ⟨fun _ _ hij => (iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ => ζ)
      fun _ => hζ.aemeasurable).indepFun hij,
    fun i => ⟨(hζ.comp (measurable_pi_apply i)).aemeasurable, hζ.aemeasurable,
      (Measure.map_map hζ (measurable_pi_apply i)).symm.trans
        (by rw [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq])⟩⟩

/-- Coordinates of a product measure on `Fin nt ⊕ Fin nc` give a two-arm sample. -/
theorem isTwoArmSample_pi [IsProbabilityMeasure ν] (nt nc : ℕ) {ζ₁ ζ₀ : Ω' → E}
    (h₁ : Measurable ζ₁) (h₀ : Measurable ζ₀) :
    IsTwoArmSample (fun (i : Fin nt) (ω : Fin nt ⊕ Fin nc → Ω') => ζ₁ (ω (.inl i)))
      (fun (i : Fin nc) (ω : Fin nt ⊕ Fin nc → Ω') => ζ₀ (ω (.inr i))) ζ₁ ζ₀
      (Measure.pi fun _ => ν) ν := by
  have hind : ∀ {i j : Fin nt ⊕ Fin nc}, i ≠ j →
      (fun ω : Fin nt ⊕ Fin nc → Ω' => ω i) ⟂ᵢ[Measure.pi fun _ => ν] fun ω => ω j :=
    fun hij => (iIndepFun_pi (μ := fun _ : Fin nt ⊕ Fin nc => ν) (X := fun _ => id)
      fun _ => aemeasurable_id).indepFun hij
  have hid : ∀ (i : Fin nt ⊕ Fin nc) {ζ : Ω' → E}, Measurable ζ →
      IdentDistrib (fun ω : Fin nt ⊕ Fin nc → Ω' => ζ (ω i)) ζ (Measure.pi fun _ => ν) ν := by
    intro i ζ hζ
    exact ⟨(hζ.comp (measurable_pi_apply i)).aemeasurable, hζ.aemeasurable,
      (Measure.map_map hζ (measurable_pi_apply i)).symm.trans
        (by rw [(measurePreserving_eval (fun _ : Fin nt ⊕ Fin nc => ν) i).map_eq])⟩
  exact ⟨⟨fun i j hij => (hind (by simpa using hij)).comp h₁ h₁, fun i => hid _ h₁⟩,
    ⟨fun i j hij => (hind (by simpa using hij)).comp h₀ h₀, fun i => hid _ h₀⟩,
    fun i j => (hind (by simp)).comp h₁ h₀⟩

end ExperimentLib.Statistics.Regression.Population
