module

public import ExperimentLib.Statistics.Testing.RandomizationPValue
public import Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import Mathlib.Probability.Moments.Variance

/-!
# Monte Carlo randomization p-values

The share of independent draws from the design whose statistic is at least the observed one is an
unbiased estimate of the randomization p-value, with variance at most `1 / (4 B)` for `B` draws.

## Main definitions

* `monteCarlo S ω W`: the share.

## Main results

* `integral_monteCarlo`: its mean is the p-value.
* `variance_monteCarlo_le`: the bound on its variance.

## Implementation notes

Moved from `Papers/AtheyEcklesImbens/Random.lean` when a second paper [morgan2012rerandomization]
needed it.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.Testing

variable {Ω Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The share of `B` draws from the design whose statistic is at least the observed one. -/
noncomputable def monteCarlo {B : ℕ} (S : Ω → ℝ) (ω : Ω) (W : Fin B → Ω' → Ω) (x : Ω') : ℝ :=
  1 / B * ∑ b, {u | S ω ≤ S u}.indicator (fun _ ↦ (1 : ℝ)) (W b x)

omit [IsProbabilityMeasure μ] in
lemma integral_indicator_draw (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) {W : Ω' → Ω}
    (hW : Measurable W) (hD : μ.map W = D.toMeasure) :
    ∫ x, {u | S ω ≤ S u}.indicator (fun _ ↦ (1 : ℝ)) (W x) ∂μ = pval D S ω := by
  classical
  have hm : Measurable ({u | S ω ≤ S u}.indicator fun _ ↦ (1 : ℝ)) := measurable_of_finite _
  rw [← integral_map (φ := W) hW.aemeasurable hm.aestronglyMeasurable, hD,
    FiniteDesign.integral_toMeasure, pval, FiniteDesign.Pr]
  exact D.E_congr fun u ↦ by simp [FiniteDesign.ind, Set.indicator]

/-- The simulated p-value is unbiased for the p-value. -/
theorem integral_monteCarlo (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) {B : ℕ} (hB : 0 < B)
    {W : Fin B → Ω' → Ω} (hW : ∀ b, Measurable (W b)) (hD : ∀ b, μ.map (W b) = D.toMeasure) :
    ∫ x, monteCarlo S ω W x ∂μ = pval D S ω := by
  have hm : Measurable ({u | S ω ≤ S u}.indicator fun _ ↦ (1 : ℝ)) := measurable_of_finite _
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold monteCarlo
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_indicator_draw D S ω (hW _) (hD _), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · refine fun b _ ↦ Integrable.of_bound (hm.comp (hW b)).aestronglyMeasurable 1 (ae_of_all _ ?_)
    intro x
    simp only [Set.indicator]
    split_ifs <;> simp

/-- The variance of the simulated p-value is at most `1 / (4 B)`. -/
theorem variance_monteCarlo_le (S : Ω → ℝ) (ω : Ω) {B : ℕ} (hB : 0 < B)
    {W : Fin B → Ω' → Ω} (hW : ∀ b, Measurable (W b)) (hind : iIndepFun W μ) :
    Var[monteCarlo S ω W; μ] ≤ 1 / (4 * B) := by
  have hm : Measurable ({u | S ω ≤ S u}.indicator fun _ ↦ (1 : ℝ)) := measurable_of_finite _
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  let X : Fin B → Ω' → ℝ := fun b ↦ {u | S ω ≤ S u}.indicator (fun _ ↦ (1 : ℝ)) ∘ W b
  have hX : ∀ b, AEMeasurable (X b) μ := fun b ↦ (hm.comp (hW b)).aemeasurable
  have hmem : ∀ b x, X b x ∈ Set.Icc (0 : ℝ) 1 := fun b x ↦ by
    simp only [X, Function.comp_apply, Set.indicator]
    split_ifs <;> simp
  have h1 : ∀ b, Var[X b; μ] ≤ 1 / 4 := fun b ↦
    (variance_le_sq_of_bounded (ae_of_all _ (hmem b)) (hX b)).trans_eq (by norm_num)
  have h2 : Var[∑ b, X b; μ] = ∑ b, Var[X b; μ] :=
    IndepFun.variance_sum
      (fun b _ ↦ memLp_of_bounded (ae_of_all _ (hmem b)) (hX b).aestronglyMeasurable 2)
      fun b _ b' _ h ↦ (hind.indepFun h).comp hm hm
  have h3 : monteCarlo S ω W = fun x ↦ 1 / B * (∑ b, X b) x := by
    funext x
    simp [monteCarlo, X]
  rw [h3, variance_const_mul, h2]
  calc (1 / (B : ℝ)) ^ 2 * ∑ b, Var[X b; μ] ≤
        (1 / (B : ℝ)) ^ 2 * ∑ _b : Fin B, (1 / 4 : ℝ) := by
        gcongr with b
        exact h1 b
    _ = 1 / (4 * (B : ℝ)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end ExperimentLib.Statistics.Testing
