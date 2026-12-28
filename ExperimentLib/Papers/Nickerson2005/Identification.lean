/-
# Scalable protocols for field experiments: what the estimators estimate

Nickerson (2005) estimates the effect of treatment on the treated (TOT) in two ways: by dividing
the intent-to-treat (ITT) difference by the application rate, and by comparing subjects who
complete the treatment with subjects who complete a placebo.

The ITT part is design-based: `N` subjects with fixed outcomes, `n₁` of them drawn into the
treatment group by complete randomization. The placebo part draws a subject from a population,
with an assignment independent of the subject's potential outcomes and completion.

## Main definitions

* `assignedOutcome`, `appRate`, `tot`: the outcome when assigned to treatment, the application
  rate, and the effect on the treated.
* `ratioEst`: equation (4), the ITT difference divided by the treated group's application rate.
* `placeboContrast`: the difference in mean outcome between those who complete the treatment and
  those who complete the placebo.

## Main results

* `E_itt`: equation (2), the ITT difference is unbiased for the effect of assignment.
* `ratioEst_biased`: equation (4) is not unbiased.
* `E_itt_div_appRate`: with the population application rate as denominator it is.
* `placeboContrast_eq`: the placebo contrast is the TOT plus a composition term minus the
  placebo's own effect.
* `placeboContrast_eq_tot`: under the paper's three assumptions it is the TOT.

## References

* [nickerson2005scalable] Nickerson, "Scalable Protocols Offer Efficient Design for Field
  Experiments", Political Analysis 13(3), 2005.
-/
module

public import Causalean.Experimentation.DesignBased.Estimators.DifferenceInMeans
public import ExperimentLib.ForMathlib.Probability.Independence.SetAverage

@[expose] public section

namespace ExperimentLib.Nickerson2005

/-! ### Intent to treat -/

section Design

open Causalean.Experimentation.DesignBased Finset

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The outcome of a subject assigned to treatment: `Y1` for those who would be treated
(`C i = true`), and `Y0` for the rest. -/
def assignedOutcome (C : U → Bool) (Y1 Y0 : U → ℝ) (i : U) : ℝ := if C i then Y1 i else Y0 i

/-- The population application rate: the share of subjects who would be treated if assigned. -/
noncomputable def appRate (C : U → Bool) : ℝ :=
  (∑ i, if C i then (1 : ℝ) else 0) / (Fintype.card U : ℝ)

/-- The effect of treatment on those who would be treated. -/
noncomputable def tot (C : U → Bool) (Y1 Y0 : U → ℝ) : ℝ :=
  (∑ i, if C i then Y1 i - Y0 i else 0) / ∑ i, if C i then (1 : ℝ) else 0

/-- Equation (4): the ITT difference divided by the application rate observed in the treatment
group. -/
noncomputable def ratioEst (n₁ : ℕ) (C : U → Bool) (Y1 Y0 : U → ℝ)
    (S : {S : Finset U // S.card = n₁}) : ℝ :=
  diffInMeans n₁ (assignedOutcome C Y1 Y0) Y0 S /
    treatedMean n₁ (fun i ↦ if C i then (1 : ℝ) else 0) S

/-- **Equation (2).** Under complete randomization the ITT difference is unbiased for the average
effect of assignment to treatment. -/
theorem E_itt (n₁ : ℕ) (hn1 : 0 < n₁) (hn0 : n₁ < Fintype.card U) (C : U → Bool)
    (Y1 Y0 : U → ℝ) :
    (completeRandomization n₁ hn0.le).E (diffInMeans n₁ (assignedOutcome C Y1 Y0) Y0) =
      (∑ i, (assignedOutcome C Y1 Y0 i - Y0 i)) / (Fintype.card U : ℝ) :=
  E_diffInMeans_eq_sate n₁ hn1 hn0 _ _

/-- **Equation (4), repaired.** The ITT difference divided by the *population* application rate is
unbiased for the effect on the treated. -/
theorem E_itt_div_appRate (n₁ : ℕ) (hn1 : 0 < n₁) (hn0 : n₁ < Fintype.card U) (C : U → Bool)
    (Y1 Y0 : U → ℝ) (hC : ∃ i, C i = true) :
    (completeRandomization n₁ hn0.le).E
        (fun S ↦ diffInMeans n₁ (assignedOutcome C Y1 Y0) Y0 S / appRate C) = tot C Y1 Y0 := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    have : 0 < Fintype.card U := hn1.trans hn0
    exact_mod_cast this.ne'
  have hpos : 0 < ∑ i, if C i then (1 : ℝ) else 0 := by
    obtain ⟨i, hi⟩ := hC
    refine Finset.sum_pos' (fun j _ ↦ by split_ifs <;> norm_num) ⟨i, mem_univ i, by simp [hi]⟩
  simp only [div_eq_mul_inv _ (appRate C)]
  rw [FiniteDesign.E_mul_const, E_itt n₁ hn1 hn0, appRate, tot]
  have hsum : ∑ i, (assignedOutcome C Y1 Y0 i - Y0 i) = ∑ i, if C i then Y1 i - Y0 i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by unfold assignedOutcome; split_ifs <;> ring
  rw [hsum]
  field_simp

/-- The treated group's application rate is unbiased for the population rate (footnote 7). -/
theorem E_treated_rate (n₁ : ℕ) (hn1 : 0 < n₁) (hn : n₁ ≤ Fintype.card U) (C : U → Bool) :
    (completeRandomization n₁ hn).E (treatedMean n₁ fun i ↦ if C i then (1 : ℝ) else 0) =
      appRate C :=
  E_treatedMean n₁ hn hn1 _

/-- The three-subject example: subjects 0 and 1 would be treated, subject 2 would not. -/
def exC : Fin 3 → Bool := ![true, true, false]

/-- Outcomes in the example, with or without treatment: only subject 2 has a nonzero outcome. -/
def exY : Fin 3 → ℝ := ![0, 0, 1]

/-- **Equation (4) is not unbiased.** Assign two of three subjects to treatment, when two would be
treated and treatment does nothing. Some assigned subject is always treated, so the estimator is
always defined, but its mean is `1/3` and the effect on the treated is `0`. -/
theorem ratioEst_biased :
    (∀ S : {S : Finset (Fin 3) // S.card = 2},
        treatedMean 2 (fun i ↦ if exC i then (1 : ℝ) else 0) S ≠ 0) ∧
      (completeRandomization 2 (by simp : 2 ≤ Fintype.card (Fin 3))).E
        (ratioEst 2 exC exY exY) = 1 / 3 ∧
      tot exC exY exY = 0 := by
  have hu : (univ : Finset {S : Finset (Fin 3) // S.card = 2}) =
      {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{1, 2}, by decide⟩} := by decide
  have hall : ∀ S : {S : Finset (Fin 3) // S.card = 2},
      S = ⟨{0, 1}, by decide⟩ ∨ S = ⟨{0, 2}, by decide⟩ ∨ S = ⟨{1, 2}, by decide⟩ := by decide
  refine ⟨fun S ↦ ?_, ?_, ?_⟩
  · rcases hall S with rfl | rfl | rfl <;>
      norm_num [treatedMean, exC, Fin.sum_univ_three]
  · have hp : ∀ S, (completeRandomization 2 (by simp : 2 ≤ Fintype.card (Fin 3))).p S = 1 / 3 := by
      intro S
      simp [completeRandomization]
    rw [FiniteDesign.E, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hp, hp, hp]
    norm_num [ratioEst, diffInMeans, treatedMean, controlMean, assignedOutcome, exC, exY,
      Fin.sum_univ_three]
  · simp [tot, exY]

end Design

/-! ### The placebo comparison -/

section Placebo

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The observed outcome in a placebo-controlled experiment. A subject assigned to treatment
(`Z = true`) has outcome `Y1`, and one assigned to the placebo has outcome `YP`; only subjects who
complete their regime are analyzed, so outcomes of the others are not modeled. -/
def placeboOutcome (Z : Ω → Bool) (Y1 YP : Ω → ℝ) (ω : Ω) : ℝ := if Z ω then Y1 ω else YP ω

/-- Mean outcome of those who complete the treatment (`CT`) minus that of those who complete the
placebo (`CP`). -/
noncomputable def placeboContrast (μ : Measure Ω) (Z CT CP : Ω → Bool) (Y1 YP : Ω → ℝ) : ℝ :=
  (⨍ ω in {ω | Z ω = true} ∩ {ω | CT ω = true}, placeboOutcome Z Y1 YP ω ∂μ) -
    ⨍ ω in {ω | Z ω = false} ∩ {ω | CP ω = true}, placeboOutcome Z Y1 YP ω ∂μ

/-- **What the placebo comparison measures.** With random assignment, it is the effect on those
who complete the treatment, plus the difference in untreated outcomes between the two groups of
completers, minus the placebo's own effect. -/
theorem placeboContrast_eq [IsProbabilityMeasure μ] {Z CT CP : Ω → Bool} {Y1 Y0 YP : Ω → ℝ}
    (hZ : Measurable Z) (hCT : Measurable CT) (hCP : Measurable CP) (hY1 : Measurable Y1)
    (hYP : Measurable YP) (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ)
    (hYPi : Integrable YP μ) (hindT : IndepFun Z (fun ω ↦ (Y1 ω, CT ω)) μ)
    (hindP : IndepFun Z (fun ω ↦ (YP ω, CP ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hP : μ {ω | Z ω = false} ≠ 0) :
    placeboContrast μ Z CT CP Y1 YP =
      (⨍ ω in {ω | CT ω = true}, (Y1 ω - Y0 ω) ∂μ) +
        ((⨍ ω in {ω | CT ω = true}, Y0 ω ∂μ) - ⨍ ω in {ω | CP ω = true}, Y0 ω ∂μ) -
        ⨍ ω in {ω | CP ω = true}, (YP ω - Y0 ω) ∂μ := by
  have arm : ∀ {z : Bool} {Y : Ω → ℝ} {C : Ω → Bool}, Measurable Y → Measurable C →
      IndepFun Z (fun ω ↦ (Y ω, C ω)) μ → μ {ω | Z ω = z} ≠ 0 →
      ⨍ ω in {ω | Z ω = z} ∩ {ω | C ω = true}, Y ω ∂μ = ⨍ ω in {ω | C ω = true}, Y ω ∂μ := by
    intro z Y C hY hC hind hz
    exact setAverage_preimage_inter_of_indepFun hind hZ (hY.prodMk hC) (A := {z})
      (B := {p : ℝ × Bool | p.2 = true}) (measurableSet_singleton z)
      (measurable_snd (measurableSet_singleton true)) (g := Prod.fst) measurable_fst hz
  have hZs : ∀ z, MeasurableSet {ω | Z ω = z} := fun z ↦ hZ (measurableSet_singleton z)
  have hCTs : MeasurableSet {ω | CT ω = true} := hCT (measurableSet_singleton true)
  have hCPs : MeasurableSet {ω | CP ω = true} := hCP (measurableSet_singleton true)
  have h1 : ⨍ ω in {ω | Z ω = true} ∩ {ω | CT ω = true}, placeboOutcome Z Y1 YP ω ∂μ =
      ⨍ ω in {ω | CT ω = true}, Y1 ω ∂μ := by
    rw [← arm hY1 hCT hindT hT]
    refine setAverage_congr_fun ((hZs true).inter hCTs) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have : Z ω = true := hω.1
    simp [placeboOutcome, this]
  have h0 : ⨍ ω in {ω | Z ω = false} ∩ {ω | CP ω = true}, placeboOutcome Z Y1 YP ω ∂μ =
      ⨍ ω in {ω | CP ω = true}, YP ω ∂μ := by
    rw [← arm hYP hCP hindP hP]
    refine setAverage_congr_fun ((hZs false).inter hCPs)
      (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have : Z ω = false := hω.1
    simp [placeboOutcome, this]
  have s1 : ⨍ ω in {ω | CT ω = true}, (Y1 ω - Y0 ω) ∂μ =
      (⨍ ω in {ω | CT ω = true}, Y1 ω ∂μ) - ⨍ ω in {ω | CT ω = true}, Y0 ω ∂μ :=
    average_sub hY1i.integrableOn hY0i.integrableOn
  have s2 : ⨍ ω in {ω | CP ω = true}, (YP ω - Y0 ω) ∂μ =
      (⨍ ω in {ω | CP ω = true}, YP ω ∂μ) - ⨍ ω in {ω | CP ω = true}, Y0 ω ∂μ :=
    average_sub hYPi.integrableOn hY0i.integrableOn
  rw [placeboContrast, h1, h0, s1, s2]
  ring

/-- **Section 6.** If the same subjects complete the treatment and the placebo (assumptions 1 and
3) and the placebo does not affect the outcome (assumption 2), then with random assignment the
placebo comparison is the effect on the treated. -/
theorem placeboContrast_eq_tot [IsProbabilityMeasure μ] {Z CT CP : Ω → Bool} {Y1 Y0 YP : Ω → ℝ}
    (hZ : Measurable Z) (hCT : Measurable CT) (hY1 : Measurable Y1) (hY0 : Measurable Y0)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, CT ω)) μ)
    (hsame : CP = CT) (hplacebo : YP = Y0)
    (hT : μ {ω | Z ω = true} ≠ 0) (hP : μ {ω | Z ω = false} ≠ 0) :
    placeboContrast μ Z CT CP Y1 YP = ⨍ ω in {ω | CT ω = true}, (Y1 ω - Y0 ω) ∂μ := by
  subst hsame hplacebo
  rw [placeboContrast_eq hZ hCT hCT hY1 hY0 hY1i hY0i hY0i
    (hind.comp measurable_id (by fun_prop : Measurable fun p : ℝ × ℝ × Bool ↦ (p.1, p.2.2)))
    (hind.comp measurable_id (by fun_prop : Measurable fun p : ℝ × ℝ × Bool ↦ (p.2.1, p.2.2)))
    hT hP]
  simp

/-- Why the same people must complete both regimes. When neither regime has any effect, the
contrast is the gap in untreated outcomes between the two groups of completers, which equal
completion rates alone do not make zero. -/
theorem placeboContrast_composition [IsProbabilityMeasure μ] {Z CT CP : Ω → Bool} {Y0 : Ω → ℝ}
    (hZ : Measurable Z) (hCT : Measurable CT) (hCP : Measurable CP) (hY0 : Measurable Y0)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (fun ω ↦ (Y0 ω, CT ω, CP ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hP : μ {ω | Z ω = false} ≠ 0) :
    placeboContrast μ Z CT CP Y0 Y0 =
      (⨍ ω in {ω | CT ω = true}, Y0 ω ∂μ) - ⨍ ω in {ω | CP ω = true}, Y0 ω ∂μ := by
  rw [placeboContrast_eq (Y0 := Y0) hZ hCT hCP hY0 hY0 hY0i hY0i hY0i
    (hind.comp measurable_id (by fun_prop : Measurable fun p : ℝ × Bool × Bool ↦ (p.1, p.2.1)))
    (hind.comp measurable_id (by fun_prop : Measurable fun p : ℝ × Bool × Bool ↦ (p.1, p.2.2)))
    hT hP]
  simp

end Placebo

end ExperimentLib.Nickerson2005
