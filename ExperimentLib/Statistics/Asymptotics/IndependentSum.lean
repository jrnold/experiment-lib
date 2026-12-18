module

public import ExperimentLib.Statistics.Asymptotics.AsymptoticVariance
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Asymptotic laws of sums of independent sequences

If `A n` and `B n` are independent for each `n`, with root-`n` asymptotic laws `νA` and `νB`,
then `a A n + b B n` has root-`n` asymptotic law the law of `a X + b Y` for independent
`X ~ νA` and `Y ~ νB`. Its covariance is `a² Σ_A + b² Σ_B`: Lemma 2 of [najmi2026].

## Main definitions

* `linCombLaw a b νA νB`: the law of `a X + b Y` for independent `X ~ νA`, `Y ~ νB`.

## Main results

* `HasAsymptoticLaw.add_of_indepFun`: the asymptotic law of `a A + b B`.
* `variance_linCombLaw`: `Var[c; linCombLaw a b νA νB] = a² Var[c; νA] + b² Var[c; νB]` for
  every linear functional `c`.
* `HasAsymptoticVariance.add_of_indepFun`: the real case, `Var_DM{aA + bB} =
  a² Var_DM{A} + b² Var_DM{B}`.

## Implementation notes

Only the independence of `A n` and `B n` for each `n` is used; the proof multiplies the
characteristic functions and applies Lévy's continuity theorem
(`MeasureTheory.TendstoInDistribution.of_tendsto_charFun`). Convergence of the two marginals
alone would not determine the joint limit; independence is what makes the limit a product.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law of `a X + b Y` for independent `X ~ νA` and `Y ~ νB`. -/
noncomputable def linCombLaw (a b : ℝ) (νA νB : ProbabilityMeasure E) : ProbabilityMeasure E :=
  (νA.prod νB).map (fun p ↦ a • p.1 + b • p.2)

lemma measurable_linComb (a b : ℝ) : Measurable (fun p : E × E ↦ a • p.1 + b • p.2) := by
  fun_prop

/-- The characteristic function of `linCombLaw` factors. -/
lemma charFun_linCombLaw (a b : ℝ) (νA νB : ProbabilityMeasure E) (t : E) :
    charFun ((linCombLaw a b νA νB : ProbabilityMeasure E) : Measure E) t =
      charFun ((νA : Measure E).map (fun x ↦ a • x)) t *
        charFun ((νB : Measure E).map (fun x ↦ b • x)) t := by
  have hind : (fun p : E × E ↦ a • p.1) ⟂ᵢ[(νA : Measure E).prod (νB : Measure E)]
      (fun p : E × E ↦ b • p.2) :=
    indepFun_prod (X := fun x : E ↦ a • x) (Y := fun x : E ↦ b • x) (by fun_prop) (by fun_prop)
  rw [linCombLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    IndepFun.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop) hind, Pi.mul_apply]
  congr 2
  · rw [show (fun p : E × E ↦ a • p.1) = (fun x ↦ a • x) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, measurePreserving_fst.map_eq]
  · rw [show (fun p : E × E ↦ b • p.2) = (fun x ↦ b • x) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd, measurePreserving_snd.map_eq]

/-- `linCombLaw` is square integrable when `νA` and `νB` are. -/
lemma memLp_linCombLaw {a b : ℝ} {νA νB : ProbabilityMeasure E}
    (hA : MemLp id 2 (νA : Measure E)) (hB : MemLp id 2 (νB : Measure E)) :
    MemLp id 2 ((linCombLaw a b νA νB : ProbabilityMeasure E) : Measure E) := by
  rw [linCombLaw, ProbabilityMeasure.toMeasure_map,
    memLp_map_measure_iff aestronglyMeasurable_id (measurable_linComb a b).aemeasurable]
  exact ((hA.comp_fst _).const_smul a).add ((hB.comp_snd _).const_smul b)

/-- The mean of `linCombLaw` is `a • mean νA + b • mean νB`. -/
lemma integral_linCombLaw {a b : ℝ} {νA νB : ProbabilityMeasure E}
    (hA : MemLp id 2 (νA : Measure E)) (hB : MemLp id 2 (νB : Measure E)) :
    ∫ x, x ∂((linCombLaw a b νA νB : ProbabilityMeasure E) : Measure E) =
      a • ∫ x, x ∂(νA : Measure E) + b • ∫ x, x ∂(νB : Measure E) := by
  rw [linCombLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change ∫ x, id x ∂_ = _
  rw [integral_map (measurable_linComb a b).aemeasurable aestronglyMeasurable_id]
  simp only [id]
  have h1 : Integrable (fun x : E × E ↦ x.1) ((νA : Measure E).prod (νB : Measure E)) :=
    (hA.comp_fst _).integrable one_le_two
  have h2 : Integrable (fun x : E × E ↦ x.2) ((νA : Measure E).prod (νB : Measure E)) :=
    (hB.comp_snd _).integrable one_le_two
  rw [integral_add (f := fun x : E × E ↦ a • x.1) (g := fun x : E × E ↦ b • x.2) (h1.smul a)
    (h2.smul b), integral_smul, integral_smul]
  congr 2
  · simpa using integral_fun_fst (μ := (νA : Measure E)) (ν := (νB : Measure E)) (fun x ↦ x)
  · simpa using integral_fun_snd (μ := (νA : Measure E)) (ν := (νB : Measure E)) (fun x ↦ x)

/-- **Lemma 2 of [najmi2026], in law**: if `A n` and `B n` are independent for each `n` and
have root-`n` asymptotic laws `νA` at `θA` and `νB` at `θB`, then `a A + b B` has root-`n`
asymptotic law `linCombLaw a b νA νB` at `a θA + b θB`. -/
theorem HasAsymptoticLaw.add_of_indepFun {A B : ℕ → Ω → E} {θA θB : E}
    {νA νB : ProbabilityMeasure E} (hA : HasAsymptoticLaw P A θA νA)
    (hB : HasAsymptoticLaw P B θB νB) (hind : ∀ n, A n ⟂ᵢ[P] B n) (a b : ℝ) :
    HasAsymptoticLaw P (fun n ω ↦ a • A n ω + b • B n ω) (a • θA + b • θB)
      (linCombLaw a b νA νB) := by
  set Z : ℕ → Ω → E := fun n ω ↦ √(n : ℝ) • (A n ω - θA)
  set W : ℕ → Ω → E := fun n ω ↦ √(n : ℝ) • (B n ω - θB)
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ a • A n ω + b • B n ω) P := fun n ↦
    ((hA.aemeasurable n).const_smul a).add ((hB.aemeasurable n).const_smul b)
  have hZ : ∀ n, AEMeasurable (Z n) P := hA.tendstoInDistribution.forall_aemeasurable
  have hW : ∀ n, AEMeasurable (W n) P := hB.tendstoInDistribution.forall_aemeasurable
  have hid : ∀ n : ℕ, (fun ω ↦ √(n : ℝ) • (a • A n ω + b • B n ω - (a • θA + b • θB))) =
      fun ω ↦ a • Z n ω + b • W n ω := by
    intro n; funext ω
    simp only [Z, W, smul_sub, smul_add, smul_comm a, smul_comm b]
    abel
  refine .of_tendstoInDistribution hmeas ?_ (memLp_linCombLaw hA.memLp hB.memLp) ?_
  · refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ ?_) aemeasurable_id fun t ↦ ?_
    · rw [hid n]
      exact ((hZ n).const_smul a).add ((hW n).const_smul b)
    have hindZW : ∀ n : ℕ, (fun ω ↦ a • Z n ω) ⟂ᵢ[P] (fun ω ↦ b • W n ω) := fun n ↦
      (hind n).comp (φ := fun x ↦ a • (√(n : ℝ) • (x - θA)))
        (ψ := fun x ↦ b • (√(n : ℝ) • (x - θB))) (by fun_prop) (by fun_prop)
    have hcharA := (hA.tendstoInDistribution.continuous_comp
      (continuous_const_smul a)).tendsto_charFun t
    have hcharB := (hB.tendstoInDistribution.continuous_comp
      (continuous_const_smul b)).tendsto_charFun t
    rw [Measure.map_id, charFun_linCombLaw]
    refine Tendsto.congr (fun n ↦ ?_) (hcharA.mul hcharB)
    rw [hid n, IndepFun.charFun_map_fun_add_eq_mul (X := fun ω ↦ a • Z n ω)
      (Y := fun ω ↦ b • W n ω) ((hZ n).const_smul a) ((hW n).const_smul b) (hindZW n),
      Pi.mul_apply]
    rfl
  · rw [integral_linCombLaw hA.memLp hB.memLp, hA.integral_id, hB.integral_id, smul_zero,
      smul_zero, add_zero]

/-- The covariance of `linCombLaw` is `a² Σ_A + b² Σ_B`: for every linear functional `c`,
`Var[c; linCombLaw a b νA νB] = a² Var[c; νA] + b² Var[c; νB]`. -/
theorem variance_linCombLaw {a b : ℝ} {νA νB : ProbabilityMeasure E}
    (hA : MemLp id 2 (νA : Measure E)) (hB : MemLp id 2 (νB : Measure E)) (c : E →L[ℝ] ℝ) :
    Var[c; ((linCombLaw a b νA νB : ProbabilityMeasure E) : Measure E)] =
      a ^ 2 * Var[c; (νA : Measure E)] + b ^ 2 * Var[c; (νB : Measure E)] := by
  rw [linCombLaw, ProbabilityMeasure.toMeasure_map,
    variance_map c.measurable.aemeasurable (measurable_linComb a b).aemeasurable,
    ProbabilityMeasure.toMeasure_prod]
  have hfun : (⇑c ∘ fun p : E × E ↦ a • p.1 + b • p.2) =
      fun p ↦ (fun x ↦ a * c x) p.1 + (fun y ↦ b * c y) p.2 := by
    funext p; simp
  have hcA : MemLp (fun x ↦ a * c x) 2 (νA : Measure E) := (c.comp_memLp' hA).const_mul a
  have hcB : MemLp (fun x ↦ b * c x) 2 (νB : Measure E) := (c.comp_memLp' hB).const_mul b
  rw [hfun, variance_add_prod hcA hcB, variance_const_mul, variance_const_mul]

/-- **Lemma 2 of [najmi2026]**: if `A n` and `B n` are independent for each `n` and both
asymptotic variances exist, then `Var_DM{aA + bB} = a² Var_DM{A} + b² Var_DM{B}`. -/
theorem HasAsymptoticVariance.add_of_indepFun {A B : ℕ → Ω → ℝ} {vA vB : ℝ}
    (hA : HasAsymptoticVariance P A vA) (hB : HasAsymptoticVariance P B vB)
    (hind : ∀ n, A n ⟂ᵢ[P] B n) (a b : ℝ) :
    HasAsymptoticVariance P (fun n ω ↦ a * A n ω + b * B n ω) (a ^ 2 * vA + b ^ 2 * vB) := by
  obtain ⟨θA, νA, hlA, rfl⟩ := hA
  obtain ⟨θB, νB, hlB, rfl⟩ := hB
  refine ⟨_, _, hlA.add_of_indepFun hlB hind a b, ?_⟩
  simpa using variance_linCombLaw (a := a) (b := b) hlA.memLp hlB.memLp (ContinuousLinearMap.id ℝ ℝ)

end ExperimentLib.Statistics.Asymptotics
