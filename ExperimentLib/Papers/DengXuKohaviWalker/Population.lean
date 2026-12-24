module

public import ExperimentLib.ForMathlib.Probability.Moments.VarianceSum
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Statistics.Dependence.Correlation

/-!
# CUPED for square-integrable variables on any probability space

The paper's equations (1), (3)–(7) and the exact part of (8), for observations on a probability
space `(Ω, μ)` that are independent copies of population variables on a second probability space
`(Ω', ν)`. Unbiasedness needs integrable variables and variances need square-integrable ones;
nothing is assumed about their supports. The finite-design versions, which other papers use, are
in `Statistics/Regression/ControlVariateSampling.lean`.

## Main definitions

* `IsSample`: observations with the law of a population variable, pairwise independent (which
  independent observations are).
* `IsTwoArmSample`: a treatment sample and a control sample, independent of each other.
* `avg`, `cvMean` (eq. (3)), `adjMean` (eq. (6)), `delta`, `deltaCv` (eq. (7)).
* `cvCoef`: the coefficient `cov(Y, X)/var X` of eq. (4).

## Main results

* `integral_delta`, `variance_delta`: eq. (1) and §2.1.
* `integral_cvMean`, `variance_cvMean`, `variance_cvMean_le`, `variance_cvMean_eq_iff`,
  `variance_cvMean_cvCoef`: eqs. (3)–(5).
* `adjMean_optimal`: eq. (6), `E(Y | X)` is an optimal `f(X)`.
* `integral_deltaCv`, `deltaCv_unbiased`, `variance_deltaCv`: eq. (7) and §4.3.
* `variance_deltaCv_opt`, `cvCoef_delta`, `variance_deltaCv_equal`, `variance_deltaCv_balanced`:
  what holds of §3.2.2.
* `cvCoef_linear_comb`: the exact last steps of eq. (8).
* `isSample_pi`, `isTwoArmSample_pi`: such samples exist for every population and sample size.

## References

* [deng2013]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib.DengXuKohaviWalker.Population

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

/-- Eq. (4): the coefficient `θ* = cov(Y, X)/var X`. -/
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

/-! ### One sample: equations (3) to (5) -/

section OneSample

variable {n : ℕ} {Ys Xs : Fin n → Ω → ℝ} {Y X : Ω' → ℝ}

/-- **Eq. (3).** `Ŷcv = Ȳ − θX̄ + θm`, where the paper takes `m = E X`. -/
noncomputable def cvMean (Ys Xs : Fin n → Ω → ℝ) (θ m : ℝ) (ω : Ω) : ℝ :=
  avg Ys ω - θ * avg Xs ω + θ * m

/-- The pairs `(Yᵢ, Xᵢ)` give a sample of `Y − θX`. -/
lemma IsSample.sub_mul (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν)
    (θ : ℝ) : IsSample (fun i ω => Ys i ω - θ * Xs i ω) (fun u => Y u - θ * X u) μ ν :=
  h.comp (g := fun p : ℝ × ℝ => p.1 - θ * p.2) (by fun_prop)

lemma IsSample.fst (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν) :
    IsSample Ys Y μ ν := h.comp (g := fun p : ℝ × ℝ => p.1) measurable_fst

lemma IsSample.snd (h : IsSample (fun i ω => (Ys i ω, Xs i ω)) (fun u => (Y u, X u)) μ ν) :
    IsSample Xs X μ ν := h.comp (g := fun p : ℝ × ℝ => p.2) measurable_snd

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

/-! ### Two arms: equations (1) and (7), §3.2.2 and §4.3 -/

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

/-- The delta `Δ = Ȳ⁽ᵗ⁾ − Ȳ⁽ᶜ⁾` of eq. (1). -/
noncomputable def delta {nt nc : ℕ} (Yt : Fin nt → Ω → ℝ) (Yc : Fin nc → Ω → ℝ) (ω : Ω) : ℝ :=
  avg Yt ω - avg Yc ω

/-- **Eq. (7).** `Δcv = (Ȳ⁽ᵗ⁾ − θX̄⁽ᵗ⁾) − (Ȳ⁽ᶜ⁾ − θX̄⁽ᶜ⁾)`, with one `θ` for both arms. -/
noncomputable def deltaCv {nt nc : ℕ} (Yt Xt : Fin nt → Ω → ℝ) (Yc Xc : Fin nc → Ω → ℝ)
    (θ : ℝ) (ω : Ω) : ℝ :=
  (avg Yt ω - θ * avg Xt ω) - (avg Yc ω - θ * avg Xc ω)

section TwoArms

variable {nt nc : ℕ} {Yt Xt : Fin nt → Ω → ℝ} {Yc Xc : Fin nc → Ω → ℝ} {Y₁ Y₀ X₁ X₀ : Ω' → ℝ}

/-- **Eq. (1).** `Δ` is unbiased for the shift of the mean. -/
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

/-- **§4.3, §5.3.** `E Δcv = δ − θ(E X₁ − E X₀)`; so if treatment moves `E X` and `θ ≠ 0`, then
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

omit [IsProbabilityMeasure ν] in
/-- **§2.1.** `var Δ = var Ȳ⁽ᵗ⁾ + var Ȳ⁽ᶜ⁾ = var Y₁/nt + var Y₀/nc`. -/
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

/-- **§3.2.2, the best common `θ`.** `cov(Δ, Δ_X)/var Δ_X =
(cov(Y₁, X₁)/nt + cov(Y₀, X₀)/nc)/(var X₁/nt + var X₀/nc)`: each arm is weighted by the inverse
of its size. -/
theorem cvCoef_delta (h : IsPairedSample Yt Xt Yc Xc Y₁ X₁ Y₀ X₀ μ ν)
    (hY₁ : MemLp Y₁ 2 ν) (hY₀ : MemLp Y₀ 2 ν) (hX₁ : MemLp X₁ 2 ν) (hX₀ : MemLp X₀ 2 ν) :
    cvCoef (delta Yt Yc) (delta Xt Xc) μ =
      (cov[Y₁, X₁; ν] / nt + cov[Y₀, X₀; ν] / nc) / (Var[X₁; ν] / nt + Var[X₀; ν] / nc) := by
  rw [cvCoef, covariance_delta h hY₁ hY₀ hX₁ hX₀, (variance_delta h.snd hX₁ hX₀).2]

omit [IsProbabilityMeasure ν] in
/-- **§3.2.2, exact form.** At the best common `θ`, `var Δcv = var Δ (1 − ρ_Δ²)` with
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

end ExperimentLib.DengXuKohaviWalker.Population
