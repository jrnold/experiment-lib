/-
The mSPRT for a one-parameter exponential family (Johari, Pekelis & Walsh, arXiv:1512.04922v3,
§5.2, eqs. (7)–(9)), for any mixing distribution.

The data are independent with density `f_θ₀(x) = f₀(x) exp(θ₀x − ψ(θ₀))` with respect to a
reference measure `ν`. The parameter set `Θ` is any set on which the densities are normalized
(`∫ f_θ dν = 1`), and the mixing distribution `H` is any probability measure on `Θ`.

* `expLR ψ θ₀ n s θ = exp(n((θ − θ₀)s − (ψ(θ) − ψ(θ₀))))`: the likelihood ratio of `n`
  observations with mean `s`. `expFam_ratio_pow`: it equals the printed `(f_θ(s)/f_θ₀(s))^n`
  wherever `f₀(s) ≠ 0`.
* `expLR_martingale`: the likelihood ratio is a martingale under `θ₀`.
* `expFam_mixture_martingale`: so is the mixture `Λ_n^H = ∫ expLR dH` of eq. (7), with mean one.
* `expFam_msprt_typeI`: the mSPRT of eqs. (8)–(9) has size at most `α` ("the choice of threshold
  `α⁻¹` ensures Type I error is controlled at level `α`").
* `expFam_pValue_isAlwaysValid`: its p-value `1/max(1, max_{k ≤ n} Λ_k^H)` is always valid.
-/
module

public import ExperimentLib.Papers.JohariKoomenPekelisWalsh.NormalMSPRT

@[expose] public section

open MeasureTheory Finset Filter ProbabilityTheory Real
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ExperimentLib
namespace JohariKoomenPekelisWalsh

open Statistics.Sequential Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- The likelihood ratio of `n` observations with mean `s`, in exponential form:
`exp(n((θ − θ₀)s − (ψ(θ) − ψ(θ₀))))`. -/
noncomputable def expLR (ψ : ℝ → ℝ) (θ₀ : ℝ) (n : ℕ) (s θ : ℝ) : ℝ :=
  exp (n * ((θ - θ₀) * s - (ψ θ - ψ θ₀)))

lemma expLR_pos (ψ : ℝ → ℝ) (θ₀ : ℝ) (n : ℕ) (s θ : ℝ) : 0 < expLR ψ θ₀ n s θ := exp_pos _

/-- Where the base density is nonzero, the printed integrand `(f_θ(s)/f_θ₀(s))^n` of eq. (7) is
`expLR`. -/
lemma expFam_ratio_pow (f₀ ψ : ℝ → ℝ) (θ θ₀ s : ℝ) (n : ℕ) (hs : f₀ s ≠ 0) :
    (expFam f₀ ψ θ s / expFam f₀ ψ θ₀ s) ^ n = expLR ψ θ₀ n s θ := by
  rw [expFam_ratio f₀ ψ θ θ₀ s hs, ← exp_nat_mul, expLR]

/-- Independent observations `X 0, X 1, …` with density `expFam f₀ ψ θ₀` with respect to `ν`. -/
structure IsIIDExpFam (μ : Measure Ω) (X : ℕ → Ω → ℝ) (ν : Measure ℝ) (f₀ ψ : ℝ → ℝ) (θ₀ : ℝ) :
    Prop where
  meas : ∀ i, Measurable (X i)
  indep : iIndepFun X μ
  law : ∀ i, μ.map (X i) = ν.withDensity fun x => ENNReal.ofReal (expFam f₀ ψ θ₀ x)

/-- One likelihood-ratio factor has mean one under `θ₀` when `f_θ` is normalized. -/
lemma integral_expFam_factor {ν : Measure ℝ} {f₀ ψ : ℝ → ℝ} (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) (θ₀ : ℝ) {θ : ℝ} (hnorm : ∫ x, expFam f₀ ψ θ x ∂ν = 1) :
    ∫ x, exp ((θ - θ₀) * x - (ψ θ - ψ θ₀))
      ∂(ν.withDensity fun x => ENNReal.ofReal (expFam f₀ ψ θ₀ x)) = 1 := by
  have hmeas : Measurable fun x => expFam f₀ ψ θ₀ x :=
    hf₀.mul ((measurable_id.const_mul θ₀).sub_const _).exp
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← hnorm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ expFam f₀ ψ θ₀ x := mul_nonneg (hnn x) (exp_pos _).le
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal h0]
  unfold expFam
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

/-- The product of `n` factors is `expLR` at the sample mean. -/
lemma prod_expFam_factor (ψ : ℝ → ℝ) (θ₀ θ : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ range n, exp ((θ - θ₀) * x i - (ψ θ - ψ θ₀)) =
      expLR ψ θ₀ n ((∑ i ∈ range n, x i) / n) θ := by
  rw [← exp_sum, expLR]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    field_simp

/-- **The likelihood ratio is a martingale under the null**, for any exponential family: if the
observations are independent with density `f_θ₀` and `f_θ` is normalized, then
`L_n(θ) = expLR ψ θ₀ n S_n θ` is a martingale for the data filtration. -/
theorem expLR_martingale [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {f₀ ψ : ℝ → ℝ} {θ₀ : ℝ} (h : IsIIDExpFam μ X ν f₀ ψ θ₀) (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) {θ : ℝ} (hnorm : ∫ x, expFam f₀ ψ θ x ∂ν = 1) :
    Martingale (fun n ω => expLR ψ θ₀ n (sampleMean X n ω) θ) (dataFiltration X h.meas) μ := by
  have hg : Measurable fun x : ℝ => exp ((θ - θ₀) * x - (ψ θ - ψ θ₀)) :=
    ((measurable_id.const_mul (θ - θ₀)).sub_const _).exp
  have hadp : StronglyAdapted (dataFiltration X h.meas) X := Filtration.stronglyAdapted_natural _
  have hY : ∀ n, StronglyMeasurable[dataFiltration X h.meas (n + 1)]
      (fun ω => exp ((θ - θ₀) * X (n + 1) ω - (ψ θ - ψ θ₀))) := fun n =>
    (hg.comp (hadp (n + 1)).measurable).stronglyMeasurable
  have hmean : ∀ n, μ[fun ω => exp ((θ - θ₀) * X (n + 1) ω - (ψ θ - ψ θ₀))] = 1 := fun n => by
    rw [← integral_map (h.meas (n + 1)).aemeasurable hg.aestronglyMeasurable, h.law,
      integral_expFam_factor hf₀ hnn θ₀ hnorm]
  have hint : ∀ n, Integrable (fun ω => exp ((θ - θ₀) * X (n + 1) ω - (ψ θ - ψ θ₀))) μ :=
    fun n => integrable_of_integral_eq_one (hmean n)
  have hindep : ∀ n, Indep
      (MeasurableSpace.comap (fun ω => exp ((θ - θ₀) * X (n + 1) ω - (ψ θ - ψ θ₀))) inferInstance)
      (dataFiltration X h.meas n) μ := fun n => by
    have h1 := h.indep.indep_comap_natural_of_lt (fun i => (h.meas i).stronglyMeasurable)
      (Nat.lt_succ_self n)
    refine indep_of_indep_of_le_left h1 ?_
    have hcomp : (fun ω => exp ((θ - θ₀) * X (n + 1) ω - (ψ θ - ψ θ₀))) =
        (fun x : ℝ => exp ((θ - θ₀) * x - (ψ θ - ψ θ₀))) ∘ X (n + 1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  have hmart := prodProc_martingale
    (Y := fun i ω => exp ((θ - θ₀) * X i ω - (ψ θ - ψ θ₀))) hY hint hindep hmean
  have heq : prodProc (fun i ω => exp ((θ - θ₀) * X i ω - (ψ θ - ψ θ₀))) =
      fun n ω => expLR ψ θ₀ n (sampleMean X n ω) θ := by
    funext n ω
    exact prod_expFam_factor ψ θ₀ θ (fun i => X (i + 1) ω) n
  rwa [heq] at hmart

/-- Joint measurability of `(θ, ω) ↦ L_n(θ)(ω)` on `Θ × Ω`. -/
lemma stronglyMeasurable_expLR_uncurry (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (θ₀ : ℝ) (Θ : Set ℝ) (n : ℕ) :
    StronglyMeasurable[MeasurableSpace.prod inferInstance (dataFiltration X hX n)]
      (Function.uncurry fun (θ : Θ) (ω : Ω) => expLR ψ θ₀ n (sampleMean X n ω) θ) := by
  have h1 : Measurable[MeasurableSpace.prod inferInstance (dataFiltration X hX n)]
      (fun p : Θ × Ω => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp (@measurable_fst Θ Ω _ (dataFiltration X hX n))
  have h2 : Measurable[MeasurableSpace.prod inferInstance (dataFiltration X hX n)]
      (fun p : Θ × Ω => sampleMean X n p.2) :=
    (measurable_sampleMean X hX n).comp (@measurable_snd Θ Ω _ (dataFiltration X hX n))
  have hc : Measurable (fun q : ℝ × ℝ => expLR ψ θ₀ n q.2 q.1) :=
    (measurable_const.mul (((measurable_fst.sub_const θ₀).mul measurable_snd).sub
      ((hψ.comp measurable_fst).sub_const (ψ θ₀)))).exp
  exact (hc.comp (h1.prodMk h2)).stronglyMeasurable

/-- **The mixture likelihood ratio of eq. (7) is a martingale under the null**, with mean one,
for any exponential family and any mixing distribution `H` on a set `Θ` of normalized
parameters. -/
theorem expFam_mixture_martingale [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {f₀ ψ : ℝ → ℝ} {θ₀ : ℝ} (h : IsIIDExpFam μ X ν f₀ ψ θ₀) (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) (hψ : Measurable ψ) (Θ : Set ℝ)
    (hnorm : ∀ θ ∈ Θ, ∫ x, expFam f₀ ψ θ x ∂ν = 1) (H : Measure Θ) [IsProbabilityMeasure H] :
    Martingale (fun n ω => ∫ θ : Θ, expLR ψ θ₀ n (sampleMean X n ω) θ ∂H)
        (dataFiltration X h.meas) μ ∧
      μ[fun ω => ∫ θ : Θ, expLR ψ θ₀ 0 (sampleMean X 0 ω) θ ∂H] = 1 :=
  mixture_martingale (μ := μ) (𝒢 := dataFiltration X h.meas) H
    (fun (θ : Θ) n ω => expLR ψ θ₀ n (sampleMean X n ω) θ)
    (fun θ => expLR_martingale h hf₀ hnn (hnorm θ θ.2)) (fun θ n ω => (expLR_pos _ _ _ _ _).le)
    (fun n => stronglyMeasurable_expLR_uncurry X h.meas hψ θ₀ Θ n)
    (fun θ => by simp [expLR])

/-- **Type I error of the mSPRT** (eqs. (8)–(9)): under the null the mixture likelihood ratio
ever reaches `1/α` with probability at most `α`. -/
theorem expFam_msprt_typeI [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {f₀ ψ : ℝ → ℝ} {θ₀ : ℝ} (h : IsIIDExpFam μ X ν f₀ ψ θ₀) (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) (hψ : Measurable ψ) (Θ : Set ℝ)
    (hnorm : ∀ θ ∈ Θ, ∫ x, expFam f₀ ψ θ x ∂ν = 1) (H : Measure Θ) [IsProbabilityMeasure H]
    {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ ∫ θ : Θ, expLR ψ θ₀ n (sampleMean X n ω) θ ∂H} ≤ ENNReal.ofReal α := by
  obtain ⟨hmart, h0⟩ := expFam_mixture_martingale h hf₀ hnn hψ Θ hnorm H
  have hnn' : 0 ≤ fun n ω => ∫ θ : Θ, expLR ψ θ₀ n (sampleMean X n ω) θ ∂H := fun n ω =>
    integral_nonneg fun θ => (expLR_pos _ _ _ _ _).le
  have := ville_prob hmart.supermartingale hnn' h0.le (c := 1 / α) (by positivity)
  rwa [one_div_one_div] at this

/-- **The mSPRT p-value is always valid** for any exponential family and mixing distribution. -/
theorem expFam_pValue_isAlwaysValid [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {ν : Measure ℝ}
    {f₀ ψ : ℝ → ℝ} {θ₀ : ℝ} (h : IsIIDExpFam μ X ν f₀ ψ θ₀) (hf₀ : Measurable f₀)
    (hnn : ∀ x, 0 ≤ f₀ x) (hψ : Measurable ψ) (Θ : Set ℝ)
    (hnorm : ∀ θ ∈ Θ, ∫ x, expFam f₀ ψ θ x ∂ν = 1) (H : Measure Θ) [IsProbabilityMeasure H] :
    IsAlwaysValidPValue (dataFiltration X h.meas) μ
      (mPValue fun n ω => ∫ θ : Θ, expLR ψ θ₀ n (sampleMean X n ω) θ ∂H) := by
  obtain ⟨hmart, h0⟩ := expFam_mixture_martingale h hf₀ hnn hψ Θ hnorm H
  exact mPValue_isAlwaysValid hmart.supermartingale
    (fun n ω => integral_nonneg fun θ => (expLR_pos _ _ _ _ _).le) h0.le

end JohariKoomenPekelisWalsh
end ExperimentLib
