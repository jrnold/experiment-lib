module

public import PaperLib.Statistics.Causal.PotentialOutcome

/-!
# Inverse propensity weighting at one treatment level

For a binary treatment `A` with propensity score `e = E[1{A} | G]` and an integrable `g` whose
treated part factorizes, `E[1{A} g | G] = e · E[g | G]` (by unconfoundedness, or because `g` is
`G`-measurable), the inverse-propensity-weighted mean identifies only the part of `E[g]` where the
propensity score is positive:

`E[1{A} g / e] = E[g · 1{e ≠ 0}]`.

No positivity is assumed; under `e ≥ δ > 0` almost surely the right side is `E[g]`. Applied to
the indicator `1{E = e}` of one level of a multi-valued exposure, this is the
generalized-propensity-score weighting identity of [hirano2004] and [doudchenko2020] with its
positivity condition made explicit.

## Main results

* `condExp_indicator_mul_ae_eq_of_isUnconfounded`: the factorization for an unconfounded `g`.
* `condExp_indicator_mul_ae_eq_of_stronglyMeasurable`: the factorization for a `G`-measurable `g`.
* `integral_indicator_mul_div_propensityScore`: the positivity-free identity.
* `integral_indicator_mul_div_propensityScore_of_le`: the identity `E[1{A} g / e] = E[g]` under
  `e ≥ δ > 0`.

## Implementation notes

PaperLib's `integral_horvitzThompsonContrast` identifies the contrast `E[Y(1) - Y(0)]` under the
two-sided overlap `δ ≤ e ≤ 1 - δ`. Here only one arm is weighted, so only the lower bound is
needed, and without it the identity says what is identified. Division by zero is `0` in Lean; on
`{A}` the propensity score is positive almost surely, so this convention does not matter.

## References

* [rosenbaum1983], [horvitz1952], [hirano2004], [doudchenko2020]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ExperimentLib.Statistics.Causal

variable {Ω : Type*} {mG mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The indicator `1{A}` of a binary treatment, as a real function. -/
noncomputable abbrev treatedIndicator (A : Ω → Bool) : Ω → ℝ :=
  {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ))

theorem treatedIndicator_integrable [IsFiniteMeasure μ] {A : Ω → Bool} (hA : Measurable A) :
    Integrable (treatedIndicator A) μ :=
  (integrable_const 1).indicator (hA (measurableSet_singleton true))

theorem norm_treatedIndicator_le (A : Ω → Bool) (ω : Ω) : ‖treatedIndicator A ω‖ ≤ 1 := by
  simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω

theorem integrable_treatedIndicator_mul [IsFiniteMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun ω ↦ treatedIndicator A ω * g ω) μ :=
  hg.bdd_mul (treatedIndicator_integrable hA).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_treatedIndicator_le A))

/-- **Regression factorization for an unconfounded outcome.** If `A` is conditionally independent
of `g` given `G`, then `E[1{A} g | G] = e · E[g | G]`. -/
theorem condExp_indicator_mul_ae_eq_of_isUnconfounded [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {g : Ω → ℝ} (hA : Measurable A) (hg : Measurable g) (hgi : Integrable g μ)
    (hUnc : IsUnconfounded A g g mG hmG μ) :
    μ[fun ω ↦ treatedIndicator A ω * g ω | mG] =ᵐ[μ]
      fun ω ↦ propensityScore A mG μ ω * μ[g | mG] ω := by
  have h := condExp_indicator_true_mul_realizedOutcome_ae_eq (Y := fun _ ↦ g) hmG hA hg hg hgi
    hUnc
  have hro : realizedOutcome A (fun _ ↦ g) = g := by
    funext ω; simp [realizedOutcome]
  simpa [hro] using h

/-- **Regression factorization for a `G`-measurable outcome.** -/
theorem condExp_indicator_mul_ae_eq_of_stronglyMeasurable [IsFiniteMeasure μ]
    {A : Ω → Bool} {g : Ω → ℝ} (hA : Measurable A) (hg : StronglyMeasurable[mG] g)
    (hgi : Integrable g μ) :
    μ[fun ω ↦ treatedIndicator A ω * g ω | mG] =ᵐ[μ]
      fun ω ↦ propensityScore A mG μ ω * μ[g | mG] ω := by
  have h1 : μ[fun ω ↦ treatedIndicator A ω * g ω | mG] =ᵐ[μ]
      fun ω ↦ μ[treatedIndicator A | mG] ω * g ω :=
    condExp_mul_of_stronglyMeasurable_right hg (integrable_treatedIndicator_mul hA hgi)
      (treatedIndicator_integrable hA)
  by_cases hmG : mG ≤ mΩ
  · have h2 : μ[g | mG] = g := condExp_of_stronglyMeasurable hmG hg hgi
    rw [h2]
    exact h1
  · have h0 : μ[fun ω ↦ treatedIndicator A ω * g ω | mG] = 0 := condExp_of_not_le hmG
    have h0' : propensityScore A mG μ = 0 := condExp_of_not_le hmG
    rw [h0, h0']
    exact Filter.Eventually.of_forall fun ω ↦ by simp

/-- **Inverse propensity weighting without positivity.** If `E[1{A} g | G] = e · E[g | G]`, then
`E[1{A} g / e] = E[g · 1{e ≠ 0}]`: the weighted mean misses `E[g; e = 0]`. -/
theorem integral_indicator_mul_div_propensityScore [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {g : Ω → ℝ} (hA : Measurable A) (hgi : Integrable g μ)
    (hfac : μ[fun ω ↦ treatedIndicator A ω * g ω | mG] =ᵐ[μ]
      fun ω ↦ propensityScore A mG μ ω * μ[g | mG] ω)
    (hint : Integrable (fun ω ↦ treatedIndicator A ω * g ω / propensityScore A mG μ ω) μ) :
    ∫ ω, treatedIndicator A ω * g ω / propensityScore A mG μ ω ∂μ =
      ∫ ω, {ω | propensityScore A mG μ ω ≠ 0}.indicator g ω ∂μ := by
  set e := propensityScore A mG μ with he
  have he_sm : StronglyMeasurable[mG] e := stronglyMeasurable_propensityScore A mG μ
  have hinv_sm : StronglyMeasurable[mG] (fun ω ↦ (e ω)⁻¹) :=
    (he_sm.measurable.inv).stronglyMeasurable
  have hS : MeasurableSet[mG] {ω | e ω ≠ 0} :=
    (he_sm.measurable (measurableSet_singleton (0 : ℝ))).compl
  have hrew : (fun ω ↦ treatedIndicator A ω * g ω / e ω) =
      fun ω ↦ (e ω)⁻¹ * (treatedIndicator A ω * g ω) := by
    funext ω; rw [div_eq_inv_mul]
  -- condition on `G`
  have hcond : μ[fun ω ↦ treatedIndicator A ω * g ω / e ω | mG] =ᵐ[μ]
      {ω | e ω ≠ 0}.indicator (μ[g | mG]) := by
    rw [hrew]
    refine (condExp_mul_of_stronglyMeasurable_left hinv_sm
      (hint.congr (Filter.Eventually.of_forall fun ω ↦ by simp [div_eq_inv_mul]))
      (integrable_treatedIndicator_mul hA hgi)).trans ?_
    filter_upwards [hfac] with ω hω
    change (e ω)⁻¹ * μ[fun ω ↦ treatedIndicator A ω * g ω | mG] ω = _
    rw [hω]
    by_cases h0 : e ω = 0
    · simp [h0]
    · simp [Set.indicator_of_mem (show ω ∈ {ω | e ω ≠ 0} from h0), inv_mul_cancel_left₀ h0]
  have hind : μ[{ω | e ω ≠ 0}.indicator g | mG] =ᵐ[μ] {ω | e ω ≠ 0}.indicator (μ[g | mG]) :=
    condExp_indicator hgi hS
  rw [← integral_condExp hmG, integral_congr_ae hcond, ← integral_congr_ae hind,
    integral_condExp hmG]

/-- **Inverse propensity weighting under positivity.** If moreover `e ≥ δ > 0` almost surely,
then `E[1{A} g / e] = E[g]`. -/
theorem integral_indicator_mul_div_propensityScore_of_le [IsFiniteMeasure μ] (hmG : mG ≤ mΩ)
    {A : Ω → Bool} {g : Ω → ℝ} (hA : Measurable A) (hgi : Integrable g μ)
    (hfac : μ[fun ω ↦ treatedIndicator A ω * g ω | mG] =ᵐ[μ]
      fun ω ↦ propensityScore A mG μ ω * μ[g | mG] ω)
    {δ : ℝ} (hδ : 0 < δ) (hpos : ∀ᵐ ω ∂μ, δ ≤ propensityScore A mG μ ω) :
    ∫ ω, treatedIndicator A ω * g ω / propensityScore A mG μ ω ∂μ = ∫ ω, g ω ∂μ := by
  set e := propensityScore A mG μ with he
  have hint : Integrable (fun ω ↦ treatedIndicator A ω * g ω / e ω) μ := by
    have hb : ∀ᵐ ω ∂μ, ‖(e ω)⁻¹‖ ≤ δ⁻¹ := by
      filter_upwards [hpos] with ω hω
      rw [norm_inv, Real.norm_of_nonneg (hδ.le.trans hω)]
      exact inv_anti₀ hδ hω
    have hm : AEStronglyMeasurable (fun ω ↦ (e ω)⁻¹) μ :=
      (((stronglyMeasurable_propensityScore A mG μ).measurable.inv).mono hmG le_rfl
        ).aestronglyMeasurable
    have := (integrable_treatedIndicator_mul hA hgi).bdd_mul hm hb
    refine this.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [div_eq_inv_mul]
  rw [integral_indicator_mul_div_propensityScore hmG hA hgi hfac hint]
  refine integral_congr_ae ?_
  filter_upwards [hpos] with ω hω
  have : e ω ≠ 0 := (hδ.trans_le hω).ne'
  exact Set.indicator_of_mem (show ω ∈ {ω | propensityScore A mG μ ω ≠ 0} from this) g

end ExperimentLib.Statistics.Causal
