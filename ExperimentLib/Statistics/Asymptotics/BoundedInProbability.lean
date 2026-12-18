module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticVariance

/-!
# Sequences bounded in probability, and the linearization of a smooth function

A sequence `U n` of random vectors is bounded in probability (`O_P(1)`) if for every `δ > 0`
there is `M` with `P(‖U n‖ > M) ≤ δ` for all large `n`. This file proves the closure
properties needed to linearize a smooth function of several sample means without a
multivariate central limit theorem (none is in Mathlib): a sequence with a root-`n`
asymptotic law is `O_P(1)`
after scaling, products and finite families of `O_P(1)` sequences are `O_P(1)`, and if
`√n (Z n - β)` is `O_P(1)` and `h` is differentiable at `β`, then
`√n (h (Z n) - h β) - L (√n (Z n - β)) → 0` in probability.

## Main definitions

* `BoundedInProbability P U`: `U` is bounded in probability.

## Main results

* `HasAsymptoticLaw.boundedInProbability`: `√n (A n - θ)` is bounded in probability.
* `BoundedInProbability.prodMk`, `BoundedInProbability.pi`: closure under pairing and finite
  families.
* `BoundedInProbability.tendstoInMeasure_sqrt_smul_sub_fderiv`: the linearization remainder of
  a differentiable function tends to zero in probability.
* `HasAsymptoticLaw.of_tendstoInMeasure_sub`: a sequence within `o_P(n^{-1/2})` of one with a
  root-`n` asymptotic law has the same law.

## Implementation notes

The remainder lemma adapts the private lemma `tendsto_measure_smul_sub_fderiv_ge` of PaperLib's
`PaperLib/Statistics/Asymptotic/DeltaMethod.lean` (Apache-2.0), replacing its hypothesis of
convergence in distribution by boundedness in probability.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- `U n` is bounded in probability: for every `δ > 0` some `M > 0` has
`P(M < ‖U n‖) ≤ δ` for all large `n`. -/
def BoundedInProbability (P : Measure Ω) (U : ℕ → Ω → E) : Prop :=
  ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, P {ω | M < ‖U n ω‖} ≤ ENNReal.ofReal δ

/-- A sequence that converges in distribution is bounded in probability. -/
lemma BoundedInProbability.of_tendstoInDistribution [IsProbabilityMeasure P]
    [MeasurableSpace E] [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {U : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution U atTop Z (fun _ ↦ P) μ') :
    BoundedInProbability P U :=
  fun _ hδ ↦ tendstoInDistribution_norm_tight h hδ

/-- If `A n` has a root-`n` asymptotic law centred at `θ`, then `√n (A n - θ)` is bounded in
probability. -/
lemma HasAsymptoticLaw.boundedInProbability [IsProbabilityMeasure P] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {A : ℕ → Ω → E} {θ : E} {ν : ProbabilityMeasure E}
    (h : HasAsymptoticLaw P A θ ν) :
    BoundedInProbability P (fun (n : ℕ) ω ↦ √(n : ℝ) • (A n ω - θ)) :=
  .of_tendstoInDistribution h.tendstoInDistribution

/-- Pairs of sequences bounded in probability are bounded in probability. -/
lemma BoundedInProbability.prodMk {U : ℕ → Ω → E} {V : ℕ → Ω → F}
    (hU : BoundedInProbability P U) (hV : BoundedInProbability P V) :
    BoundedInProbability P (fun n ω ↦ (U n ω, V n ω)) := by
  intro δ hδ
  obtain ⟨M₁, hM₁, h₁⟩ := hU (δ / 2) (half_pos hδ)
  obtain ⟨M₂, hM₂, h₂⟩ := hV (δ / 2) (half_pos hδ)
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  have hsub : {ω | max M₁ M₂ < ‖(U n ω, V n ω)‖} ⊆
      {ω | M₁ < ‖U n ω‖} ∪ {ω | M₂ < ‖V n ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Prod.norm_mk, Set.mem_union] at hω ⊢
    by_contra! hle
    exact (not_lt.mpr (max_le_max hle.1 hle.2)) hω
  calc P {ω | max M₁ M₂ < ‖(U n ω, V n ω)‖}
      ≤ P {ω | M₁ < ‖U n ω‖} + P {ω | M₂ < ‖V n ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

/-- A finite family of sequences bounded in probability is bounded in probability. -/
lemma BoundedInProbability.pi {ι : Type*} [Fintype ι] {U : ι → ℕ → Ω → ℝ}
    (hU : ∀ i, BoundedInProbability P (U i)) :
    BoundedInProbability P (fun n ω i ↦ U i n ω) := by
  intro δ hδ
  set c : ℝ := Fintype.card ι + 1
  have hc : 0 < c := by positivity
  choose M hM hev using fun i ↦ hU i (δ / c) (div_pos hδ hc)
  have hMsum : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ (hM i).le
  refine ⟨1 + ∑ i, M i, by linarith, ?_⟩
  filter_upwards [(Filter.eventually_all.mpr hev)] with n hn
  have hsub : {ω | 1 + ∑ i, M i < ‖fun i ↦ U i n ω‖} ⊆
      ⋃ i ∈ Finset.univ, {ω | M i < ‖U i n ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hω ⊢
    by_contra! hle
    refine (not_lt.mpr ?_) hω
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (hle i).trans ?_
    have : M i ≤ ∑ j, M j :=
      Finset.single_le_sum (fun j _ ↦ (hM j).le) (Finset.mem_univ i)
    linarith
  calc P {ω | 1 + ∑ i, M i < ‖fun i ↦ U i n ω‖}
      ≤ ∑ i, P {ω | M i < ‖U i n ω‖} := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i : ι, ENNReal.ofReal (δ / c) := Finset.sum_le_sum fun i _ ↦ hn i
    _ = ENNReal.ofReal (Fintype.card ι * (δ / c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ hc]
        nlinarith

/-- **Linearization in probability**: if `√n (Z n - β)` is bounded in probability and
`h` has derivative `L` at `β`, then `√n (h (Z n) - h β) - L (√n (Z n - β)) → 0` in
probability. -/
theorem BoundedInProbability.tendstoInMeasure_sqrt_smul_sub_fderiv [NormedSpace ℝ E]
    [NormedSpace ℝ F] {Z : ℕ → Ω → E} {β : E} {h : E → F} {L : E →L[ℝ] F}
    (hZ : BoundedInProbability P (fun (n : ℕ) ω ↦ √(n : ℝ) • (Z n ω - β)))
    (hh : HasFDerivAt h L β) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      √(n : ℝ) • (h (Z n ω) - h β) - L (√(n : ℝ) • (Z n ω - β))) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη1 : 0 < (min η 1).toReal :=
    ENNReal.toReal_pos (lt_min hη zero_lt_one).ne' (min_le_right η 1 |>.trans_lt
      ENNReal.one_lt_top).ne
  obtain ⟨M, hM, hev⟩ := hZ _ hη1
  have hc : 0 < ε / (2 * M) := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hh.isLittleO.bound hc)
  have hlarge : ∀ᶠ n : ℕ in atTop, M / r < √(n : ℝ) :=
    tendsto_sqrt_natCast_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hev, hlarge] with n hn hn'
  have hpos : 0 < √(n : ℝ) := (div_pos hM hr).trans hn'
  have hsub : {ω | ε ≤ dist (√(n : ℝ) • (h (Z n ω) - h β) - L (√(n : ℝ) • (Z n ω - β))) 0} ⊆
      {ω | M < ‖√(n : ℝ) • (Z n ω - β)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dist_zero_right] at hω ⊢
    by_contra! hle
    have hnorm : ‖Z n ω - β‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le] at hle
      exact lt_of_mul_lt_mul_left (hle.trans_lt ((div_lt_iff₀ hr).mp hn')) hpos.le
    have hd := hball (by rwa [dist_eq_norm] : dist (Z n ω) β < r)
    have hlin : √(n : ℝ) • (h (Z n ω) - h β) - L (√(n : ℝ) • (Z n ω - β)) =
        √(n : ℝ) • (h (Z n ω) - h β - L (Z n ω - β)) := by
      rw [map_smul, ← smul_sub]
    refine (not_le.mpr ?_) hω
    rw [hlin, norm_smul, Real.norm_of_nonneg hpos.le]
    calc √(n : ℝ) * ‖h (Z n ω) - h β - L (Z n ω - β)‖
        ≤ √(n : ℝ) * (ε / (2 * M) * ‖Z n ω - β‖) := mul_le_mul_of_nonneg_left hd hpos.le
      _ = ε / (2 * M) * ‖√(n : ℝ) • (Z n ω - β)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le]; ring
      _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hle hc.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  calc P {ω | ε ≤ dist (√(n : ℝ) • (h (Z n ω) - h β) - L (√(n : ℝ) • (Z n ω - β))) 0}
      ≤ P {ω | M < ‖√(n : ℝ) • (Z n ω - β)‖} := measure_mono hsub
    _ ≤ ENNReal.ofReal (min η 1).toReal := hn
    _ = min η 1 := ENNReal.ofReal_toReal (min_le_right η 1 |>.trans_lt ENNReal.one_lt_top).ne
    _ ≤ η := min_le_left η 1

/-- **Slutsky perturbation**: if `A n` has root-`n` asymptotic law `ν` centred at `θ`, `A' n`
is a.e. measurable, and `√n (A' n - θ') - √n (A n - θ) → 0` in probability, then `A' n` has
the same law, centred at `θ'`. -/
theorem HasAsymptoticLaw.of_tendstoInMeasure_sub [IsProbabilityMeasure P] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {A A' : ℕ → Ω → E} {θ θ' : E}
    {ν : ProbabilityMeasure E} (h : HasAsymptoticLaw P A θ ν) (hA' : ∀ n, AEMeasurable (A' n) P)
    (hsub : TendstoInMeasure P (fun (n : ℕ) ω ↦
      √(n : ℝ) • (A' n ω - θ') - √(n : ℝ) • (A n ω - θ)) atTop (fun _ ↦ 0)) :
    HasAsymptoticLaw P A' θ' ν := by
  refine .of_tendstoInDistribution hA' ?_ h.memLp h.integral_id
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h.tendstoInDistribution ?_
    (fun n ↦ ((hA' n).sub_const θ').const_smul _)
  exact hsub

end ExperimentLib.Statistics.Asymptotics
