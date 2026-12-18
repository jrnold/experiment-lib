module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticVariance
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic variance of a sample mean of `⌈nλ⌉` draws

If `X 0, X 1, …` are i.i.d. with finite variance and `X̄ n` is the mean of the first `⌈nλ⌉`
of them (`λ > 0`), then `√n (X̄ n - E X)` converges in distribution to `N(0, Var X / λ)`, so
`X̄` has asymptotic variance `Var X / λ`: Theorem 2 of [najmi2026], and with `λ = 1` its
Corollary 2.1.

## Main definitions

* `sampleMean X N`: the mean of `X 0, …, X (N - 1)`.
* `ceilMeanLaw v r`: the law of `N(0, v)` scaled by `(√r)⁻¹`.

## Main results

* `hasAsymptoticLaw_sampleMean_ceil`: the root-`n` asymptotic law of `sampleMean X ⌈n r⌉₊`.
* `hasAsymptoticVariance_sampleMean_ceil`: its asymptotic variance is `Var X / r`.
* `hasAsymptoticVariance_sampleMean`: the case `r = 1`.
* `tendstoInMeasure_const_of_tendsto`: a convergent deterministic sequence converges in
  probability.

## Implementation notes

The proof is the paper's: the CLT (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`)
along the subsequence `⌈n r⌉₊`, then Slutsky's theorem with the deterministic factor
`√(n / ⌈n r⌉₊) → (√r)⁻¹`. The letter `λ` is reserved in Lean, so the rate is called `r`.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of the first `N` terms of a sequence of random variables. -/
noncomputable def sampleMean (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, X k ω

/-- The centred Gaussian law `N(0, v)` as a `ProbabilityMeasure`. -/
noncomputable def gaussianLaw (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 v, inferInstance⟩

@[simp] lemma toMeasure_gaussianLaw (v : ℝ≥0) :
    ((gaussianLaw v : ProbabilityMeasure ℝ) : Measure ℝ) = gaussianReal 0 v := rfl

/-- The law `N(0, v)` scaled by `(√r)⁻¹`, that is `N(0, v / r)`. -/
noncomputable def ceilMeanLaw (v : ℝ≥0) (r : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianLaw v).map (fun x ↦ (√r)⁻¹ * x)

lemma memLp_ceilMeanLaw (v : ℝ≥0) (r : ℝ) :
    MemLp id 2 ((ceilMeanLaw v r : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [ceilMeanLaw, ProbabilityMeasure.toMeasure_map, toMeasure_gaussianLaw,
    memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  exact (memLp_id_gaussianReal 2).const_mul _

lemma integral_ceilMeanLaw (v : ℝ≥0) (r : ℝ) :
    ∫ x, x ∂((ceilMeanLaw v r : ProbabilityMeasure ℝ) : Measure ℝ) = 0 := by
  rw [ceilMeanLaw, ProbabilityMeasure.toMeasure_map, toMeasure_gaussianLaw]
  change ∫ x, id x ∂_ = _
  rw [integral_map (by fun_prop) aestronglyMeasurable_id]
  simp only [id]
  rw [integral_const_mul]
  simp [integral_id_gaussianReal]

lemma variance_ceilMeanLaw (v : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Var[id; ((ceilMeanLaw v r : ProbabilityMeasure ℝ) : Measure ℝ)] = v / r := by
  rw [ceilMeanLaw, ProbabilityMeasure.toMeasure_map, toMeasure_gaussianLaw,
    variance_map aemeasurable_id (by fun_prop)]
  change Var[fun x ↦ (√r)⁻¹ * id x; gaussianReal 0 v] = _
  rw [variance_const_mul, variance_id_gaussianReal, inv_pow, Real.sq_sqrt hr.le]
  ring

omit [IsProbabilityMeasure P] in
/-- A deterministic sequence converging to `c` converges to `c` in probability. -/
lemma tendstoInMeasure_const_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) :
    TendstoInMeasure P (fun n (_ : Ω) ↦ c n) atTop (fun _ ↦ c₀) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with n hn
  have : {x : Ω | ε ≤ dist (c n) c₀} = ∅ := by
    ext x; simp [not_le.mpr hn]
  rw [this, measure_empty]

/-- `n / ⌈n r⌉₊ → r⁻¹`. -/
lemma tendsto_div_ceil {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ⌈(n : ℝ) * r⌉₊) atTop (𝓝 r⁻¹) := by
  have h1 : Tendsto (fun n : ℕ ↦ (⌈(n : ℝ) * r⌉₊ : ℝ) / ((n : ℝ) * r)) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  have h2 : Tendsto (fun n : ℕ ↦ ((⌈(n : ℝ) * r⌉₊ : ℝ) / ((n : ℝ) * r))⁻¹ * r⁻¹) atTop
      (𝓝 (1⁻¹ * r⁻¹)) := (h1.inv₀ one_ne_zero).mul_const _
  rw [inv_one, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

/-- The centred, `√n`-scaled sample mean of `⌈n r⌉₊` draws, rewritten as a deterministic factor
times the CLT statistic of `⌈n r⌉₊` draws. -/
lemma sqrt_smul_sampleMean_sub (X : ℕ → Ω → ℝ) (μ : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (ω : Ω) :
    √(n : ℝ) • (sampleMean X ⌈(n : ℝ) * r⌉₊ ω - μ) =
      √((n : ℝ) / ⌈(n : ℝ) * r⌉₊) * ((√(⌈(n : ℝ) * r⌉₊ : ℝ))⁻¹ *
        (∑ k ∈ Finset.range ⌈(n : ℝ) * r⌉₊, X k ω - ⌈(n : ℝ) * r⌉₊ * μ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hN : 0 < ⌈(n : ℝ) * r⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hN' : (0 : ℝ) < ⌈(n : ℝ) * r⌉₊ := by exact_mod_cast hN
  rw [smul_eq_mul, sampleMean, Real.sqrt_div' _ hN'.le]
  have hs : (0 : ℝ) < √(⌈(n : ℝ) * r⌉₊ : ℝ) := Real.sqrt_pos.mpr hN'
  field_simp
  rw [Real.sq_sqrt hN'.le]
  ring

variable (X : ℕ → Ω → ℝ)

/-- **Theorem 2 of [najmi2026], in law**: for i.i.d. square-integrable `X`, the mean of the
first `⌈n r⌉₊` draws has root-`n` asymptotic law `N(0, Var X / r)` centred at `E X`. -/
theorem hasAsymptoticLaw_sampleMean_ceil (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {r : ℝ} (hr : 0 < r) :
    HasAsymptoticLaw P (fun n ↦ sampleMean X ⌈(n : ℝ) * r⌉₊) P[X 0]
      (ceilMeanLaw Var[X 0; P].toNNReal r) := by
  set v : ℝ≥0 := Var[X 0; P].toNNReal
  set N : ℕ → ℕ := fun n ↦ ⌈(n : ℝ) * r⌉₊
  have hNt : Tendsto N atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 v) (Y := id)
    HasLaw.id hX hindep hident
  have hcltN : TendstoInDistribution
      (fun n ω ↦ (√(N n : ℝ))⁻¹ * (∑ k ∈ Finset.range (N n), X k ω - (N n) * P[X 0]))
      atTop id (fun _ ↦ P) (gaussianReal 0 v) :=
    ⟨fun n ↦ hclt.forall_aemeasurable _, hclt.aemeasurable_limit, hclt.tendsto.comp hNt⟩
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) ↦ √((n : ℝ) / N n)) atTop (fun _ ↦ (√r)⁻¹) := by
    refine tendstoInMeasure_const_of_tendsto ?_
    rw [← Real.sqrt_inv]
    exact (Real.continuous_sqrt.tendsto _).comp (tendsto_div_ceil hr)
  have hslut := hcltN.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hc (fun _ ↦ aemeasurable_const)
  have hmeasX : ∀ k, AEMeasurable (X k) P := fun k ↦ (hident k).aemeasurable_fst
  have hmean : ∀ n, AEMeasurable (sampleMean X (N n)) P := fun n ↦
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ hmeasX k).const_mul _
  refine .of_tendstoInDistribution hmean ?_ (memLp_ceilMeanLaw v r) (integral_ceilMeanLaw v r)
  have hfun : (fun (n : ℕ) ω ↦ √(n : ℝ) • (sampleMean X (N n) ω - P[X 0])) =
      fun (n : ℕ) ω ↦ √((n : ℝ) / N n) * ((√(N n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range (N n), X k ω - (N n) * P[X 0])) := by
    funext n ω; exact sqrt_smul_sampleMean_sub X _ hr n ω
  rw [hfun]
  exact tendstoInDistribution_id_map (μ' := gaussianLaw v) hslut

/-- **Theorem 2 of [najmi2026]**: for i.i.d. square-integrable `X` and `r > 0`, the mean of the
first `⌈n r⌉₊` draws has asymptotic variance `Var X / r`. -/
theorem hasAsymptoticVariance_sampleMean_ceil (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {r : ℝ} (hr : 0 < r) :
    HasAsymptoticVariance P (fun n ↦ sampleMean X ⌈(n : ℝ) * r⌉₊) (Var[X 0; P] / r) := by
  have h := (hasAsymptoticLaw_sampleMean_ceil X hX hindep hident hr).hasAsymptoticVariance
  rwa [variance_ceilMeanLaw _ hr, Real.coe_toNNReal _ (variance_nonneg _ _)] at h

/-- **Corollary 2.1 of [najmi2026]**: the mean of the first `n` draws has asymptotic variance
`Var X`. -/
theorem hasAsymptoticVariance_sampleMean (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    HasAsymptoticVariance P (fun n ↦ sampleMean X n) Var[X 0; P] := by
  have h := hasAsymptoticVariance_sampleMean_ceil X hX hindep hident one_pos
  simpa using h

end ExperimentLib.Statistics.Asymptotics
