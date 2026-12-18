module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Statistics.Asymptotic.DeltaMethod

/-!
# Root-n asymptotic laws and asymptotic variance

A sequence of random vectors `A n` has a *root-`n` asymptotic law* `ν` centred at `θ` when
`A n → θ` in probability, `√n (A n - θ)` converges in distribution to `ν`, and `ν` has a finite
second moment and mean zero. For real sequences the *asymptotic variance* is the variance of
`ν`. This is the "delta method variance" `Var_DM` of [najmi2026]: the variance of the limit
law, not a limit of `n Var(A n)`, and no moment of `A n` itself is assumed.

## Main definitions

* `HasAsymptoticLaw P A θ ν`: `A n → θ` in probability and `√n (A n - θ) → ν` in distribution,
  with `ν` square integrable and centred.
* `HasAsymptoticVariance P A v`: a real sequence has a root-`n` asymptotic law whose variance is
  `v`.
* `asymptoticVariance P A`: that variance when it exists, and `0` otherwise.

## Main results

* `HasAsymptoticLaw.of_tendstoInDistribution`: consistency is automatic; `√n (A n - θ) → ν`
  in distribution forces `A n → θ` in probability.
* `HasAsymptoticLaw.unique`, `HasAsymptoticVariance.unique`: the centre, the law and the
  asymptotic variance are determined by the sequence.
* `HasAsymptoticLaw.comp_hasFDerivAt`: the delta method; `h (A n)` has asymptotic law
  `ν.map (h' θ)` when `h` is measurable and differentiable at `θ`.
* `HasAsymptoticLaw.hasAsymptoticVariance_comp`: for real-valued `h`, `h (A n)` and
  `h' θ (A n)` both have asymptotic variance `Var[h' θ; ν]`.

## Implementation notes

The delta method and the tightness bound come from PaperLib
(`MeasureTheory.tendstoInDistribution_smul_fderiv_of_hasFDerivAt`,
`MeasureTheory.tendstoInDistribution_norm_tight`). The asymptotic law is bundled as a
`ProbabilityMeasure` on the value space, so that it can be quantified over without a universe
of auxiliary probability spaces.

## References

* [najmi2026]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace ExperimentLib.Statistics.Asymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- A sequence `A` of random vectors has root-`n` asymptotic law `ν` centred at `θ`: each `A n`
is a random variable, `A n → θ` in probability, `√n (A n - θ)` converges in distribution to
`ν`, and `ν` has a finite second moment and mean zero. -/
structure HasAsymptoticLaw (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → E) (θ : E)
    (ν : ProbabilityMeasure E) : Prop where
  aemeasurable : ∀ n, AEMeasurable (A n) P
  tendstoInMeasure : TendstoInMeasure P A atTop (fun _ ↦ θ)
  tendstoInDistribution :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (A n ω - θ)) atTop id (fun _ ↦ P)
      (ν : Measure E)
  memLp : MemLp id 2 (ν : Measure E)
  integral_id : ∫ x, x ∂(ν : Measure E) = 0

/-- A real sequence has asymptotic variance `v` ([najmi2026]'s `Var_DM`): it has a root-`n`
asymptotic law, and the variance of that law is `v`. -/
def HasAsymptoticVariance (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ) (v : ℝ) :
    Prop :=
  ∃ θ : ℝ, ∃ ν : ProbabilityMeasure ℝ, HasAsymptoticLaw P A θ ν ∧ Var[id; (ν : Measure ℝ)] = v

open Classical in
/-- The asymptotic variance of a real sequence when it exists (`HasAsymptoticVariance`), and
`0` otherwise. -/
noncomputable def asymptoticVariance (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Ω → ℝ) : ℝ :=
  if h : ∃ v, HasAsymptoticVariance P A v then h.choose else 0

lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- Convergence in distribution to `Z` is convergence in distribution to the identity under the
law of `Z`. -/
lemma tendstoInDistribution_id_map {ι Ω' F : Type*} {Ωs : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ωs i)} {μ : (i : ι) → Measure (Ωs i)}
    [∀ i, IsProbabilityMeasure (μ i)] {mΩ' : MeasurableSpace Ω'} {μ' : ProbabilityMeasure Ω'}
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {X : (i : ι) → Ωs i → F} {Z : Ω' → F} {l : Filter ι}
    (h : TendstoInDistribution X l Z μ (μ' : Measure Ω')) :
    TendstoInDistribution X l id μ ((μ'.map Z : ProbabilityMeasure F) : Measure F) := by
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h.tendsto using 3
  simp [Measure.map_id]

omit [CompleteSpace E] in
/-- **Consistency is automatic**: if `√n (A n - θ)` converges in distribution, then
`A n → θ` in probability. -/
lemma tendstoInMeasure_of_tendstoInDistribution_sqrt {A : ℕ → Ω → E} {θ : E}
    {ν : Measure E} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (A n ω - θ)) atTop id (fun _ ↦ P) ν) :
    TendstoInMeasure P A atTop (fun _ ↦ θ) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ1 : 0 < (min δ 1).toReal :=
    ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne' (min_le_right δ 1 |>.trans_lt
      ENNReal.one_lt_top).ne
  obtain ⟨M, hM, hev⟩ := tendstoInDistribution_norm_tight h hδ1
  have hlarge : ∀ᶠ n : ℕ in atTop, M / ε < √(n : ℝ) :=
    tendsto_sqrt_natCast_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hev, hlarge] with n hn hn'
  have hsub : {ω | ε ≤ dist (A n ω) θ} ⊆ {ω | M < ‖√(n : ℝ) • (A n ω - θ)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hpos : 0 < √(n : ℝ) := (div_pos hM hε).trans hn'
    rw [norm_smul, Real.norm_of_nonneg hpos.le, ← dist_eq_norm]
    calc M = M / ε * ε := by field_simp
      _ < √(n : ℝ) * ε := by gcongr
      _ ≤ √(n : ℝ) * dist (A n ω) θ := by gcongr
  calc P {ω | ε ≤ dist (A n ω) θ} ≤ P {ω | M < ‖√(n : ℝ) • (A n ω - θ)‖} := measure_mono hsub
    _ ≤ ENNReal.ofReal (min δ 1).toReal := hn
    _ = min δ 1 := ENNReal.ofReal_toReal (min_le_right δ 1 |>.trans_lt ENNReal.one_lt_top).ne
    _ ≤ δ := min_le_left δ 1

omit [CompleteSpace E] in
/-- Build a root-`n` asymptotic law from the distributional limit alone; consistency follows
(`tendstoInMeasure_of_tendstoInDistribution_sqrt`). -/
lemma HasAsymptoticLaw.of_tendstoInDistribution {A : ℕ → Ω → E} {θ : E}
    {ν : ProbabilityMeasure E} (hA : ∀ n, AEMeasurable (A n) P)
    (h : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (A n ω - θ)) atTop id (fun _ ↦ P)
      (ν : Measure E))
    (hν : MemLp id 2 (ν : Measure E)) (hν0 : ∫ x, x ∂(ν : Measure E) = 0) :
    HasAsymptoticLaw P A θ ν :=
  ⟨hA, tendstoInMeasure_of_tendstoInDistribution_sqrt h, h, hν, hν0⟩

omit [CompleteSpace E] in
/-- The centre and the asymptotic law of a sequence are unique. -/
theorem HasAsymptoticLaw.unique {A : ℕ → Ω → E} {θ θ' : E} {ν ν' : ProbabilityMeasure E}
    (h : HasAsymptoticLaw P A θ ν) (h' : HasAsymptoticLaw P A θ' ν') : θ = θ' ∧ ν = ν' := by
  have hθ : θ = θ' := by
    have hAE := tendstoInMeasure_ae_unique h.tendstoInMeasure h'.tendstoInMeasure
    obtain ⟨ω, hω⟩ := hAE.exists
    exact hω
  subst hθ
  refine ⟨rfl, ?_⟩
  have := tendstoInDistribution_unique _ h.tendstoInDistribution h'.tendstoInDistribution
  simp only [Measure.map_id] at this
  exact Subtype.ext this

/-- The asymptotic variance is unique. -/
theorem HasAsymptoticVariance.unique {A : ℕ → Ω → ℝ} {v v' : ℝ}
    (h : HasAsymptoticVariance P A v) (h' : HasAsymptoticVariance P A v') : v = v' := by
  obtain ⟨θ, ν, hA, rfl⟩ := h
  obtain ⟨θ', ν', hA', rfl⟩ := h'
  obtain ⟨-, rfl⟩ := hA.unique hA'
  rfl

/-- When the asymptotic variance exists, `asymptoticVariance` is it. -/
theorem HasAsymptoticVariance.asymptoticVariance_eq {A : ℕ → Ω → ℝ} {v : ℝ}
    (h : HasAsymptoticVariance P A v) : asymptoticVariance P A = v := by
  have hex : ∃ v, HasAsymptoticVariance P A v := ⟨v, h⟩
  rw [asymptoticVariance, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- A root-`n` asymptotic law of a real sequence gives its asymptotic variance. -/
lemma HasAsymptoticLaw.hasAsymptoticVariance {A : ℕ → Ω → ℝ} {θ : ℝ}
    {ν : ProbabilityMeasure ℝ} (h : HasAsymptoticLaw P A θ ν) :
    HasAsymptoticVariance P A Var[id; (ν : Measure ℝ)] :=
  ⟨θ, ν, h, rfl⟩

section DeltaMethod

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The law of a square-integrable centred measure under a continuous linear map is square
integrable and centred. -/
lemma memLp_map_clm {ν : Measure E} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (L : E →L[ℝ] F) : MemLp id 2 (ν.map L) :=
  (memLp_map_measure_iff aestronglyMeasurable_id L.measurable.aemeasurable).mpr
    (L.comp_memLp' hν)

lemma integral_map_clm {ν : Measure E} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (L : E →L[ℝ] F) : ∫ x, x ∂(ν.map L) = L (∫ x, x ∂ν) := by
  change ∫ x, id x ∂(ν.map L) = _
  rw [integral_map L.measurable.aemeasurable aestronglyMeasurable_id]
  exact L.integral_comp_comm (hν.integrable one_le_two)

/-- **Delta method** (Theorem 1 of [najmi2026], in law): if `A` has root-`n` asymptotic law `ν`
at `θ` and `h` is measurable with Fréchet derivative `L` at `θ`, then `h ∘ A` has root-`n`
asymptotic law `ν.map L` at `h θ`. No condition `L ≠ 0` is needed. -/
theorem HasAsymptoticLaw.comp_hasFDerivAt {A : ℕ → Ω → E} {θ : E} {ν : ProbabilityMeasure E}
    (hA : HasAsymptoticLaw P A θ ν) {h : E → F} {L : E →L[ℝ] F} (hmeas : Measurable h)
    (hh : HasFDerivAt h L θ) :
    HasAsymptoticLaw P (fun n ω ↦ h (A n ω)) (h θ) (ν.map L) := by
  have hdist := tendstoInDistribution_smul_fderiv_of_hasFDerivAt tendsto_sqrt_natCast_atTop
    hA.aemeasurable hmeas hh hA.tendstoInDistribution
  refine .of_tendstoInDistribution (fun n ↦ hmeas.comp_aemeasurable (hA.aemeasurable n)) ?_ ?_ ?_
  · exact tendstoInDistribution_id_map hdist
  · rw [ProbabilityMeasure.toMeasure_map]
    exact memLp_map_clm hA.memLp L
  · rw [ProbabilityMeasure.toMeasure_map, integral_map_clm hA.memLp L, hA.integral_id, map_zero]

/-- The linear case of the delta method: `L ∘ A` has root-`n` asymptotic law `ν.map L`. -/
theorem HasAsymptoticLaw.map_clm {A : ℕ → Ω → E} {θ : E} {ν : ProbabilityMeasure E}
    (hA : HasAsymptoticLaw P A θ ν) (L : E →L[ℝ] F) :
    HasAsymptoticLaw P (fun n ω ↦ L (A n ω)) (L θ) (ν.map L) :=
  hA.comp_hasFDerivAt L.measurable L.hasFDerivAt

omit [CompleteSpace E] in
/-- The variance of the image law `ν.map L` is the variance of `L` under `ν`. -/
lemma variance_id_map_clm {ν : ProbabilityMeasure E} (L : E →L[ℝ] ℝ) :
    Var[id; ((ν.map L : ProbabilityMeasure ℝ) : Measure ℝ)] =
      Var[L; (ν : Measure E)] := by
  rw [ProbabilityMeasure.toMeasure_map, variance_map aemeasurable_id L.measurable.aemeasurable]
  rfl

/-- **Theorem 1 of [najmi2026]**: if `A` has a root-`n` asymptotic law `ν` at `θ` and the real
function `h` is measurable with derivative `L` at `θ`, then `h ∘ A` and `L ∘ A` both have
asymptotic variance `Var[L; ν]` (the quadratic form `h'(θ)ᵀ Σ h'(θ)`). -/
theorem HasAsymptoticLaw.hasAsymptoticVariance_comp {A : ℕ → Ω → E} {θ : E}
    {ν : ProbabilityMeasure E} (hA : HasAsymptoticLaw P A θ ν) {h : E → ℝ} {L : E →L[ℝ] ℝ}
    (hmeas : Measurable h) (hh : HasFDerivAt h L θ) :
    HasAsymptoticVariance P (fun n ω ↦ h (A n ω)) Var[L; (ν : Measure E)] ∧
      HasAsymptoticVariance P (fun n ω ↦ L (A n ω)) Var[L; (ν : Measure E)] := by
  refine ⟨?_, ?_⟩
  · have := (hA.comp_hasFDerivAt hmeas hh).hasAsymptoticVariance
    rwa [variance_id_map_clm] at this
  · have := (hA.map_clm L).hasAsymptoticVariance
    rwa [variance_id_map_clm] at this

end DeltaMethod

end ExperimentLib.Statistics.Asymptotics
