module

public import ExperimentLib.Papers.DengXuKohaviWalker.Population
public import Mathlib.Probability.ConditionalProbability

/-!
# Stratified sampling for square-integrable variables on any probability space

The paper's §3.1.1 and eq. (2) for a population variable `Y` on a probability space `(Ω', ν)`
with finitely many strata `S = k`. Stratum `k` has weight `wₖ = ν(S = k)`, and `μₖ`, `σₖ²` are
the mean and variance of `Y` under the conditional law `ν[· | S = k]`. A stratified sample has
`nₖ` observations from that law in each stratum.

## Main results

* `variance_eq_within_add_between`: `var Y = ∑ₖ wₖσₖ² + ∑ₖ wₖ(μₖ − μ)²`.
* `integral_stratMean`, `variance_stratMean`, `variance_stratMean_prop`: eq. (2) is unbiased, with
  variance `∑ₖ wₖ²σₖ²/nₖ`, which is `∑ₖ wₖσₖ²/n` at `nₖ = n wₖ`.
* `variance_avg_strata`: the §3.1.1 display.
* `stratMean_vs_avg`: the sentence after eq. (2): equal means, and a strictly smaller variance
  when two stratum means differ.
* `isStratSample_pi`: stratified samples exist.

## References

* [deng2013]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open ExperimentLib.Statistics.Regression.Population

namespace ExperimentLib.DengXuKohaviWalker.Population

variable {Ω Ω' K : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {μ : Measure Ω} {ν : Measure Ω'}

/-- The stratum weight `wₖ = ν(S = k)`. -/
noncomputable def stratWt (S : Ω' → K) (ν : Measure Ω') (k : K) : ℝ := ν.real (S ⁻¹' {k})

/-- The law of the population given stratum `k`. -/
noncomputable def stratLaw (S : Ω' → K) (ν : Measure Ω') (k : K) : Measure Ω' :=
  ProbabilityTheory.cond ν (S ⁻¹' {k})

/-- The stratum mean `μₖ = E(Y | S = k)`. -/
noncomputable def stratMu (Y : Ω' → ℝ) (S : Ω' → K) (ν : Measure Ω') (k : K) : ℝ :=
  ∫ u, Y u ∂stratLaw S ν k

/-- The stratum variance `σₖ² = var(Y | S = k)`. -/
noncomputable def stratVar (Y : Ω' → ℝ) (S : Ω' → K) (ν : Measure Ω') (k : K) : ℝ :=
  Var[Y; stratLaw S ν k]

lemma stratWt_nonneg (S : Ω' → K) (k : K) : 0 ≤ stratWt S ν k := measureReal_nonneg

lemma isProbabilityMeasure_stratLaw [IsFiniteMeasure ν] {S : Ω' → K} {k : K}
    (hk : stratWt S ν k ≠ 0) : IsProbabilityMeasure (stratLaw S ν k) :=
  cond_isProbabilityMeasure fun h => hk (by simp [stratWt, measureReal_def, h])

/-- A square-integrable variable is square-integrable within each stratum. -/
lemma memLp_stratLaw {p : ENNReal} {Y : Ω' → ℝ} (hY : MemLp Y p ν) (S : Ω' → K) (k : K) :
    MemLp Y p (stratLaw S ν k) := by
  unfold stratLaw
  by_cases h0 : ν (S ⁻¹' {k}) = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    exact memLp_measure_zero
  · exact (hY.restrict _).smul_measure (ENNReal.inv_ne_top.2 h0)

lemma integrable_stratLaw {Y : Ω' → ℝ} (hY : Integrable Y ν) (S : Ω' → K) (k : K) :
    Integrable Y (stratLaw S ν k) :=
  memLp_one_iff_integrable.1 (memLp_stratLaw (memLp_one_iff_integrable.2 hY) S k)

variable [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- Expectations split over strata: `E F = ∑ₖ wₖ E(F | S = k)`. -/
lemma integral_eq_sum_strata [IsFiniteMeasure ν] {S : Ω' → K} (hS : Measurable S) {F : Ω' → ℝ}
    (hF : Integrable F ν) : ∫ u, F u ∂ν = ∑ k, stratWt S ν k * ∫ u, F u ∂stratLaw S ν k := by
  conv_lhs => rw [← sum_meas_smul_cond_fiber hS ν]
  rw [integral_finsetSum_measure
    (μ := fun k => ν (S ⁻¹' {k}) • ProbabilityTheory.cond ν (S ⁻¹' {k}))
    fun k _ => (integrable_stratLaw hF S k).smul_measure (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure]
  rfl

/-- **§3.1.1, the decomposition.** `var Y = ∑ₖ wₖσₖ² + ∑ₖ wₖ(μₖ − μ)²`. -/
theorem variance_eq_within_add_between [IsProbabilityMeasure ν] {S : Ω' → K} (hS : Measurable S)
    {Y : Ω' → ℝ} (hY : MemLp Y 2 ν) :
    Var[Y; ν] = ∑ k, stratWt S ν k * stratVar Y S ν k +
      ∑ k, stratWt S ν k * (stratMu Y S ν k - ∫ u, Y u ∂ν) ^ 2 := by
  set m := ∫ u, Y u ∂ν with hm
  have hYm : MemLp (fun u => Y u - m) 2 ν := hY.sub (memLp_const m)
  rw [variance_eq_integral hY.aemeasurable, integral_eq_sum_strata hS hYm.integrable_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : stratWt S ν k = 0
  · simp [hk]
  have := isProbabilityMeasure_stratLaw hk
  have hk2 := memLp_stratLaw hYm S k
  have hYk := memLp_stratLaw hY S k
  have h1 : Var[fun u => Y u - m; stratLaw S ν k] =
      ∫ u, (Y u - m) ^ 2 ∂stratLaw S ν k - (∫ u, (Y u - m) ∂stratLaw S ν k) ^ 2 :=
    variance_eq_sub hk2
  rw [variance_sub_const hYk.aestronglyMeasurable, integral_sub (hYk.integrable one_le_two)
    (integrable_const m)] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  unfold stratVar stratMu
  rw [h1]
  ring

/-! ### Stratified samples -/

omit [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- `nₖ` observations from each stratum `k`, each with the law of `Y` given `S = k`, all pairwise
independent. -/
structure IsStratSample {nk : K → ℕ} (Ys : (Σ k, Fin (nk k)) → Ω → ℝ) (Y : Ω' → ℝ) (S : Ω' → K)
    (μ : Measure Ω) (ν : Measure Ω') : Prop where
  /-- All the observations are pairwise independent. -/
  indep : Pairwise fun i j => Ys i ⟂ᵢ[μ] Ys j
  /-- An observation from stratum `k` has the conditional law of `Y` given `S = k`. -/
  ident : ∀ i, IdentDistrib (Ys i) Y μ (stratLaw S ν i.1)

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- **Eq. (2).** `Ŷstrat = ∑ₖ wₖ Ȳₖ`, with `Ȳₖ` the average of the observations in stratum `k`. -/
noncomputable def stratMean {nk : K → ℕ} (Ys : (Σ k, Fin (nk k)) → Ω → ℝ) (S : Ω' → K)
    (ν : Measure Ω') (ω : Ω) : ℝ :=
  ∑ k, stratWt S ν k * avg (fun j => Ys ⟨k, j⟩) ω

variable {nk : K → ℕ} {Ys : (Σ k, Fin (nk k)) → Ω → ℝ} {Y : Ω' → ℝ} {S : Ω' → K}

/-- **Eq. (2)** is unbiased: `E Ŷstrat = E Y`. -/
theorem integral_stratMean [IsFiniteMeasure ν] (hS : Measurable S)
    (h : IsStratSample Ys Y S μ ν) (hn : ∀ k, 0 < nk k) (hY : Integrable Y ν) :
    ∫ ω, stratMean Ys S ν ω ∂μ = ∫ u, Y u ∂ν := by
  unfold stratMean
  rw [integral_finsetSum _ fun k _ => (integrable_avg fun j =>
    (h.ident ⟨k, j⟩).integrable_iff.2 (integrable_stratLaw hY S k)).const_mul _,
    integral_eq_sum_strata hS hY]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_avg (hn k) (fun j => h.ident ⟨k, j⟩)
    (integrable_stratLaw hY S k)]

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- `var Ŷstrat = ∑ₖ wₖ²σₖ²/nₖ` for any fixed allocation `nₖ`. A stratum with no draws
contributes `0`, and the estimator is then biased. -/
theorem variance_stratMean (h : IsStratSample Ys Y S μ ν) (hY : MemLp Y 2 ν) :
    Var[stratMean Ys S ν; μ] = ∑ k, stratWt S ν k ^ 2 * stratVar Y S ν k / nk k := by
  have e : stratMean Ys S ν =
      fun ω => ∑ i : Σ k, Fin (nk k), (stratWt S ν i.1 / nk i.1) * Ys i ω := by
    funext ω
    unfold stratMean avg
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.mul_sum]
    ring
  rw [e, IndepFun.variance_sum_mul (fun i : Σ k, Fin (nk k) => stratWt S ν i.1 / nk i.1)
    (fun i _ => (h.ident i).memLp_iff.2 (memLp_stratLaw hY S i.1))
    (fun i _ j _ hij => h.indep hij), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [(h.ident ⟨k, j⟩).variance_eq]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, stratVar]
  rcases Nat.eq_zero_or_pos (nk k) with h0 | hk
  · simp [h0]
  · have : (nk k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- **Eq. (2), proportional allocation.** At `nₖ = n wₖ`, `var Ŷstrat = ∑ₖ (wₖ/n)σₖ²`. -/
theorem variance_stratMean_prop (h : IsStratSample Ys Y S μ ν) (hY : MemLp Y 2 ν) {n : ℕ}
    (hprop : ∀ k, (nk k : ℝ) = n * stratWt S ν k) :
    Var[stratMean Ys S ν; μ] = ∑ k, stratWt S ν k / n * stratVar Y S ν k := by
  rw [variance_stratMean h hY]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hprop k]
  by_cases hk : stratWt S ν k = 0
  · simp [hk]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  field_simp

section Compare

variable {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure ν]
  {n : ℕ} {Zs : Fin n → Ω₂ → ℝ}

/-- **§3.1.1, the display.** For a sample of size `n`, `var Ȳ = ∑ₖ (wₖ/n)σₖ² +
∑ₖ (wₖ/n)(μₖ − μ)² ≥ ∑ₖ (wₖ/n)σₖ² = var Ŷstrat`, with `nₖ = n wₖ`. -/
theorem variance_avg_strata (hS : Measurable S) (hZ : IsSample Zs Y μ₂ ν)
    (h : IsStratSample Ys Y S μ ν) (hY : MemLp Y 2 ν)
    (hprop : ∀ k, (nk k : ℝ) = n * stratWt S ν k) :
    Var[avg Zs; μ₂] = ∑ k, stratWt S ν k / n * stratVar Y S ν k +
        ∑ k, stratWt S ν k / n * (stratMu Y S ν k - ∫ u, Y u ∂ν) ^ 2 ∧
      ∑ k, stratWt S ν k / n * stratVar Y S ν k ≤ Var[avg Zs; μ₂] ∧
      Var[stratMean Ys S ν; μ] = ∑ k, stratWt S ν k / n * stratVar Y S ν k := by
  have h1 : Var[avg Zs; μ₂] = ∑ k, stratWt S ν k / n * stratVar Y S ν k +
      ∑ k, stratWt S ν k / n * (stratMu Y S ν k - ∫ u, Y u ∂ν) ^ 2 := by
    rw [variance_avg hZ hY, variance_eq_within_add_between hS hY, add_div, Finset.sum_div,
      Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨h1, ?_, variance_stratMean_prop h hY hprop⟩
  rw [h1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (stratWt_nonneg S k) (Nat.cast_nonneg n)) (sq_nonneg _))

/-- **Eq. (2), the comparison with `Ȳ`.** With `nₖ = n wₖ > 0`, `Ŷstrat` and `Ȳ` have the same
mean, and `var Ŷstrat < var Ȳ` when two stratum means differ. -/
theorem stratMean_vs_avg (hS : Measurable S) (hZ : IsSample Zs Y μ₂ ν)
    (h : IsStratSample Ys Y S μ ν) (hY : MemLp Y 2 ν) (hn : 0 < n) (hnk : ∀ k, 0 < nk k)
    (hprop : ∀ k, (nk k : ℝ) = n * stratWt S ν k) :
    ∫ ω, stratMean Ys S ν ω ∂μ = ∫ ω, avg Zs ω ∂μ₂ ∧
      ((∃ k l, stratMu Y S ν k ≠ stratMu Y S ν l) →
        Var[stratMean Ys S ν; μ] < Var[avg Zs; μ₂]) := by
  have hYi := hY.integrable one_le_two
  refine ⟨by rw [integral_stratMean hS h hnk hYi, integral_avg hn hZ.ident hYi], ?_⟩
  rintro ⟨k, l, hkl⟩
  obtain ⟨h1, -, h2⟩ := variance_avg_strata hS hZ h hY hprop
  rw [h1, h2, lt_add_iff_pos_right]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ k, 0 < stratWt S ν k / n := by
    intro k
    have h3 : (0 : ℝ) < n * stratWt S ν k := by
      rw [← hprop k]; exact_mod_cast hnk k
    exact div_pos (pos_of_mul_pos_right h3 hn'.le) hn'
  obtain ⟨j, hj⟩ : ∃ j, stratMu Y S ν j ≠ ∫ u, Y u ∂ν := by
    by_contra hall
    push Not at hall
    exact hkl ((hall k).trans (hall l).symm)
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k).le (sq_nonneg _))
    ⟨j, Finset.mem_univ j, mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.2 hj))⟩

end Compare

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- Stratified samples exist for every allocation when all strata have positive weight. -/
theorem isStratSample_pi [IsFiniteMeasure ν] (nk : K → ℕ) (hY : Measurable Y)
    (hw : ∀ k, stratWt S ν k ≠ 0) :
    IsStratSample (fun (i : Σ k, Fin (nk k)) (ω : (Σ k, Fin (nk k)) → Ω') => Y (ω i)) Y S
      (Measure.pi fun i : Σ k, Fin (nk k) => stratLaw S ν i.1) ν := by
  have hp : ∀ i : Σ k, Fin (nk k), IsProbabilityMeasure (stratLaw S ν i.1) :=
    fun i => isProbabilityMeasure_stratLaw (hw i.1)
  refine ⟨fun i j hij => (iIndepFun_pi (μ := fun i : Σ k, Fin (nk k) => stratLaw S ν i.1)
      (X := fun _ => Y) fun _ => hY.aemeasurable).indepFun hij, fun i => ⟨?_, hY.aemeasurable, ?_⟩⟩
  · exact (hY.comp (measurable_pi_apply i)).aemeasurable
  · exact (Measure.map_map hY (measurable_pi_apply i)).symm.trans (by
      rw [(measurePreserving_eval (fun i : Σ k, Fin (nk k) => stratLaw S ν i.1) i).map_eq])

end ExperimentLib.DengXuKohaviWalker.Population
