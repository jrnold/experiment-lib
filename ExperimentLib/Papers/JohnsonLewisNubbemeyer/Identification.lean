/-
# Ghost Ads: identification of the effect of ad exposure on the exposed

Johnson, Lewis and Nubbemeyer (2017) compare three ways of measuring the average effect of ad
exposure on the exposed consumers (ATET) in a randomized experiment where exposure is
one-sided (`D(C) = 0`): a placebo (PSA) control, ghost ads, and intent to treat. This file
proves the identification results of Sections 2 to 4.

The setting is a probability space `(Ω, μ)`, a consumer `ω`, an assignment `Z ω`
(`true` = treatment `T`, `false` = control), potential outcomes `Y1 ω = Y(1)`, `Y0 ω = Y(0)`,
`YP ω = Y(P)`, potential exposure `DT ω = D(T)`, and pre-treatment variables (the eligibility
`ξ`, the predicted exposure `D̂`). Conditional expectations given an event are set averages
`⨍ ω in s, f ω ∂μ`, and `Pr[t | s] = μ(s ∩ t)/μ(s)`. Randomization is the independence of `Z`
from the tuple of potential outcomes and pre-treatment variables, jointly.

## Main definitions

* `exposed`, `outcome`: realized exposure `D = D(Z)` and outcome `Y = Y(D)` in the
  treatment/control design.
* `atet`: `ATET = E[Y(1) - Y(0) | D = 1]`.
* `Exposure`, `exposureP`, `outcomeP`, `atetP`: the same in the placebo design
  `Z ∈ {T, C^P}`, where `D(C^P) ∈ {0, P}`.
* `itt`: equation (2), `ITT = E[Y | Z = T, ξ = 1] - E[Y | Z = C, ξ = 1]`.
* `latePGA`, `lateUnder`: the two local effects of Lemma 3.

## Main results

* `atet_eq_of_indep`: the display on p. 9, `ATET = E[Y(1) | Z = T, D(T) = 1] -
  E[Y(0) | Z = C, D(T) = 1]`.
* `atet_eq_placebo_contrast`: Lemma 1 (and equation (1) for the PSA).
* `atet_eq_ghostAd_contrast`: equation (4).
* `atetPSA_eq_atet_sub`, `atetPSA_lt_atet_iff`, `atet_lt_atetPSA_iff`: the PSA bias of
  Section 3.1.3.
* `atet_eq_itt_div`: equation (3), `ATET = ITT / Pr(D = 1 | Z = T, ξ = 1)`.
* `atet_eq_latePGA_mul_add`: Lemma 3.
* `latePGA_eq_wald`: Lemma 4, equation (5).

## References

* [johnson2017ghost] Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of
  Measuring Online Ad Effectiveness", SSRN 2620078, January 12, 2017.
-/
module

public import ExperimentLib.ForMathlib.Probability.Independence.SetAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace ExperimentLib.JohnsonLewisNubbemeyer

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Pr[t | s] = μ(s ∩ t) / μ(s)`, the conditional probability of `t` given `s`. -/
noncomputable def prob (μ : Measure Ω) (t s : Set Ω) : ℝ := μ.real (s ∩ t) / μ.real s

/-! ### The treatment/control design -/

/-- Realized exposure `D = D(Z)` in the treatment/control design: a consumer is exposed only if
assigned to treatment and `D(T) = 1`, since `D(C) = 0`. -/
def exposed (Z DT : Ω → Bool) (ω : Ω) : Bool := Z ω && DT ω

/-- Realized outcome `Y = Y(D)` (the exclusion restriction and SUTVA). -/
def outcome (Z DT : Ω → Bool) (Y1 Y0 : Ω → ℝ) (ω : Ω) : ℝ :=
  if exposed Z DT ω then Y1 ω else Y0 ω

/-- `ATET = E[Y(1) - Y(0) | D = 1]`, the average effect of exposure on the exposed. -/
noncomputable def atet (μ : Measure Ω) (Z DT : Ω → Bool) (Y1 Y0 : Ω → ℝ) : ℝ :=
  ⨍ ω in {ω | exposed Z DT ω = true}, (Y1 ω - Y0 ω) ∂μ

/-- Equation (2): `ITT = E[Y | Z = T, ξ = 1] - E[Y | Z = C, ξ = 1]` for an eligibility
indicator `ξ` and an outcome `Y`. -/
noncomputable def itt (μ : Measure Ω) (Z ξ : Ω → Bool) (Y : Ω → ℝ) : ℝ :=
  (⨍ ω in {ω | Z ω = true} ∩ {ω | ξ ω = true}, Y ω ∂μ) -
    ⨍ ω in {ω | Z ω = false} ∩ {ω | ξ ω = true}, Y ω ∂μ

/-- Lemma 3: `LATE_PGA = E[Y | Z = T, D = 1, D̂ = 1] - E[Y(0) | Z = C, D(T) = 1, D̂ = 1]`. -/
noncomputable def latePGA (μ : Measure Ω) (Z DT Dh : Ω → Bool) (Y1 Y0 : Ω → ℝ) : ℝ :=
  (⨍ ω in {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} ∩ {ω | Dh ω = true},
      outcome Z DT Y1 Y0 ω ∂μ) -
    ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true} ∩ {ω | Dh ω = true}, Y0 ω ∂μ

/-- Lemma 3: `LATE_{D̂=0} = E[Y | Z = T, D = 1, D̂ = 0] - E[Y(0) | Z = C, D(T) = 1, D̂ = 0]`,
the effect on the under-predicted. -/
noncomputable def lateUnder (μ : Measure Ω) (Z DT Dh : Ω → Bool) (Y1 Y0 : Ω → ℝ) : ℝ :=
  (⨍ ω in {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} ∩ {ω | Dh ω = false},
      outcome Z DT Y1 Y0 ω ∂μ) -
    ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true} ∩ {ω | Dh ω = false}, Y0 ω ∂μ

/-! ### Transport across arms

The potential outcomes and one extra Boolean pre-treatment variable `X` form the tuple
`W = (Y(1), Y(0), D(T), X)`. Under `Z ⫫ W`, a conditional mean of a function of `W` given
`{Z = z} ∩ {W ∈ B}` does not depend on `z`. -/

section Transport

variable {μ : Measure Ω} {Z DT X : Ω → Bool} {Y1 Y0 : Ω → ℝ}

/-- The tuple `(Y(1), Y(0), D(T), X)`. -/
def tuple (Y1 Y0 : Ω → ℝ) (DT X : Ω → Bool) (ω : Ω) : ℝ × ℝ × Bool × Bool :=
  (Y1 ω, Y0 ω, DT ω, X ω)

/-- The Boolean part `(D(T), X)` of the tuple. -/
def boolPart (w : ℝ × ℝ × Bool × Bool) : Bool × Bool := (w.2.2.1, w.2.2.2)

lemma measurable_boolPart : Measurable boolPart := by
  unfold boolPart; fun_prop

lemma measurable_tuple (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hDT : Measurable DT)
    (hX : Measurable X) : Measurable (tuple Y1 Y0 DT X) := by
  unfold tuple; fun_prop

/-- Any event in `(D(T), X)` is a measurable event of the tuple. -/
lemma measurableSet_boolPart (S : Set (Bool × Bool)) :
    MeasurableSet (boolPart ⁻¹' S) :=
  measurable_boolPart (MeasurableSet.of_discrete)

/-- The conditional mean of `g(W)` given `{Z = z} ∩ {(D(T), X) ∈ S}` is the one given
`{(D(T), X) ∈ S}`. -/
lemma setAverage_arm [IsProbabilityMeasure μ] (hZ : Measurable Z) (hY1 : Measurable Y1)
    (hY0 : Measurable Y0) (hDT : Measurable DT) (hX : Measurable X)
    (hind : IndepFun Z (tuple Y1 Y0 DT X) μ) {z : Bool} (hz : μ {ω | Z ω = z} ≠ 0)
    (S : Set (Bool × Bool)) {g : ℝ × ℝ × Bool × Bool → ℝ} (hg : Measurable g) :
    ⨍ ω in {ω | Z ω = z} ∩ {ω | (DT ω, X ω) ∈ S}, g (tuple Y1 Y0 DT X ω) ∂μ =
      ⨍ ω in {ω | (DT ω, X ω) ∈ S}, g (tuple Y1 Y0 DT X ω) ∂μ :=
  setAverage_preimage_inter_of_indepFun hind hZ (measurable_tuple hY1 hY0 hDT hX)
    (A := {z}) (B := boolPart ⁻¹' S) (measurableSet_singleton z) (measurableSet_boolPart S) hg hz

/-- `Pr[(D(T), X) ∈ S' | Z = z, (D(T), X) ∈ S] = Pr[(D(T), X) ∈ S' | (D(T), X) ∈ S]`. -/
lemma prob_arm [IsProbabilityMeasure μ] (hind : IndepFun Z (tuple Y1 Y0 DT X) μ) {z : Bool}
    (hz : μ {ω | Z ω = z} ≠ 0) (S S' : Set (Bool × Bool)) :
    prob μ {ω | (DT ω, X ω) ∈ S'} ({ω | Z ω = z} ∩ {ω | (DT ω, X ω) ∈ S}) =
      prob μ {ω | (DT ω, X ω) ∈ S'} {ω | (DT ω, X ω) ∈ S} :=
  condReal_preimage_inter_of_indepFun hind (A := {z}) (B := boolPart ⁻¹' S)
    (C := boolPart ⁻¹' S') (measurableSet_singleton z) (measurableSet_boolPart S)
    (measurableSet_boolPart S') hz

/-- The outcome under assignment to treatment, `Y(D(T))`, as a function of the tuple. -/
def outcomeT (w : ℝ × ℝ × Bool × Bool) : ℝ := if w.2.2.1 then w.1 else w.2.1

lemma measurable_outcomeT : Measurable outcomeT := by
  unfold outcomeT
  refine Measurable.ite ?_ measurable_fst measurable_snd.fst
  exact measurableSet_boolPart {p | p.1 = true}

lemma integrable_outcomeT (hDT : Measurable DT) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) : Integrable (fun ω ↦ outcomeT (tuple Y1 Y0 DT X ω)) μ := by
  have hm : MeasurableSet {ω | DT ω = true} := hDT (measurableSet_singleton true)
  have heq : (fun ω ↦ outcomeT (tuple Y1 Y0 DT X ω)) =
      {ω | DT ω = true}.indicator Y1 + {ω | DT ω = true}ᶜ.indicator Y0 := by
    ext ω; by_cases h : DT ω = true <;> simp [outcomeT, tuple, h, Set.indicator]
  rw [heq]
  exact (hY1i.indicator hm).add (hY0i.indicator hm.compl)

omit [MeasurableSpace Ω] in
lemma setOf_exposed (Z DT : Ω → Bool) :
    {ω | exposed Z DT ω = true} = {ω | Z ω = true} ∩ {ω | DT ω = true} := by
  ext ω; simp [exposed]

lemma average_sub_on {f g : Ω → ℝ} {s : Set Ω} (hf : IntegrableOn f s μ)
    (hg : IntegrableOn g s μ) :
    ⨍ ω in s, (f ω - g ω) ∂μ = (⨍ ω in s, f ω ∂μ) - ⨍ ω in s, g ω ∂μ :=
  average_sub hf hg

/-- **The intent-to-treat contrast among `X = 1`.** If `Z ⫫ (Y(1), Y(0), D(T), X)`, then
`E[Y | Z = T, X = 1] - E[Y | Z = C, X = 1] = E[Y(1) - Y(0) | X = 1, D(T) = 1] ·
Pr[D(T) = 1 | X = 1]`: among the unexposed the two arms have the same outcome `Y(0)`. -/
lemma itt_eq_mul [IsProbabilityMeasure μ] (hZ : Measurable Z) (hY1 : Measurable Y1)
    (hY0 : Measurable Y0) (hDT : Measurable DT) (hX : Measurable X) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (tuple Y1 Y0 DT X) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    itt μ Z X (outcome Z DT Y1 Y0) =
      (⨍ ω in {ω | X ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ) *
        prob μ {ω | DT ω = true} {ω | X ω = true} := by
  have hXm : MeasurableSet {ω | X ω = true} := hX (measurableSet_singleton true)
  have hDTm : MeasurableSet {ω | DT ω = true} := hDT (measurableSet_singleton true)
  have hZT : MeasurableSet ({ω | Z ω = true} ∩ {ω | X ω = true}) :=
    (hZ (measurableSet_singleton true)).inter hXm
  have hZC : MeasurableSet ({ω | Z ω = false} ∩ {ω | X ω = true}) :=
    (hZ (measurableSet_singleton false)).inter hXm
  -- treatment arm: `Y = Y(D(T))`
  have e1 : ⨍ ω in {ω | Z ω = true} ∩ {ω | X ω = true}, outcomeT (tuple Y1 Y0 DT X ω) ∂μ =
      ⨍ ω in {ω | X ω = true}, outcomeT (tuple Y1 Y0 DT X ω) ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hX hind hT {p | p.2 = true} measurable_outcomeT
  have h1 : ⨍ ω in {ω | Z ω = true} ∩ {ω | X ω = true}, outcome Z DT Y1 Y0 ω ∂μ =
      ⨍ ω in {ω | X ω = true}, outcomeT (tuple Y1 Y0 DT X ω) ∂μ := by
    rw [← e1]
    refine setAverage_congr_fun hZT (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = true := hω.1
    by_cases hd : DT ω = true <;> simp [outcome, outcomeT, exposed, tuple, hz, hd]
  -- control arm: `Y = Y(0)`
  have e0 : ⨍ ω in {ω | Z ω = false} ∩ {ω | X ω = true}, Y0 ω ∂μ =
      ⨍ ω in {ω | X ω = true}, Y0 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hX hind hC {p | p.2 = true} (g := fun w ↦ w.2.1)
      measurable_snd.fst
  have h0 : ⨍ ω in {ω | Z ω = false} ∩ {ω | X ω = true}, outcome Z DT Y1 Y0 ω ∂μ =
      ⨍ ω in {ω | X ω = true}, Y0 ω ∂μ := by
    rw [← e0]
    refine setAverage_congr_fun hZC (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = false := hω.1
    simp [outcome, exposed, hz]
  -- the law of total expectation over `D(T)`
  have hdiff : IntegrableOn (fun ω ↦ outcomeT (tuple Y1 Y0 DT X ω) - Y0 ω)
      {ω | X ω = true} μ :=
    ((integrable_outcomeT hDT hY1i hY0i).sub hY0i).integrableOn
  have htot := setAverage_eq_add_sdiff hDTm hdiff
  have hzero : ⨍ ω in {ω | X ω = true} \ {ω | DT ω = true},
      (outcomeT (tuple Y1 Y0 DT X ω) - Y0 ω) ∂μ = 0 := by
    rw [setAverage_congr_fun (hXm.diff hDTm) (g := fun _ ↦ (0 : ℝ))
      (Filter.Eventually.of_forall fun ω hω ↦ by
        have : DT ω = false := by simpa using hω.2
        simp [outcomeT, tuple, this])]
    simp
  have hone : ⨍ ω in {ω | X ω = true} ∩ {ω | DT ω = true},
      (outcomeT (tuple Y1 Y0 DT X ω) - Y0 ω) ∂μ =
      ⨍ ω in {ω | X ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ := by
    refine setAverage_congr_fun (hXm.inter hDTm) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hd : DT ω = true := hω.2
    simp [outcomeT, tuple, hd]
  rw [itt, h1, h0, ← average_sub_on (integrable_outcomeT hDT hY1i hY0i).integrableOn
    hY0i.integrableOn, htot, hzero, hone, zero_mul, add_zero, prob]

/-- `Z ⫫ (Y(1), Y(0), D(T))` gives the tuple independence with `X = D(T)`. -/
lemma indepFun_tuple_self (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω)) μ) :
    IndepFun Z (tuple Y1 Y0 DT DT) μ :=
  hind.comp measurable_id
    (by fun_prop : Measurable fun t : ℝ × ℝ × Bool ↦ (t.1, t.2.1, t.2.2, t.2.2))

/-! ### The display on p. 9 and equation (4) -/

/-- **The display on p. 9.** With random assignment (`Z ⫫ (Y(1), Y(0), D(T))`),
`ATET = E[Y(1) | Z = T, D(T) = 1] - E[Y(0) | Z = C, D(T) = 1]`. -/
theorem atet_eq_of_indep [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    atet μ Z DT Y1 Y0 =
      (⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, Y1 ω ∂μ) -
        ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, Y0 ω ∂μ := by
  have hind' := indepFun_tuple_self hind
  have ed : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ =
      ⨍ ω in {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDT hind' hT {p | p.1 = true} (g := fun w ↦ w.1 - w.2.1)
      (by fun_prop)
  have e1 : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, Y1 ω ∂μ =
      ⨍ ω in {ω | DT ω = true}, Y1 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDT hind' hT {p | p.1 = true} (g := fun w ↦ w.1)
      measurable_fst
  have e0 : ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, Y0 ω ∂μ =
      ⨍ ω in {ω | DT ω = true}, Y0 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDT hind' hC {p | p.1 = true} (g := fun w ↦ w.2.1)
      measurable_snd.fst
  rw [atet, setOf_exposed, ed, e1, e0]
  exact average_sub_on hY1i.integrableOn hY0i.integrableOn

/-- The ghost-ad indicator `GA`: a control consumer for whom the simulated auction would have
shown the focal ad, that is, with `Z = C` and `D(T) = 1`. -/
def ghostAd (Z DT : Ω → Bool) (ω : Ω) : Bool := !Z ω && DT ω

/-- **Equation (4).** In the ghost-ad design, control consumers see the ads of the ITT control
group (so their outcome is `Y(0)`, Assumption A2) and the ghost-ad log records `GA` exactly
when `D(T) = 1` (Assumption A1 by construction). Then
`ATET = E[Y | Z = T, D = 1] - E[Y | Z = C, GA = 1]`. -/
theorem atet_eq_ghostAd_contrast [IsProbabilityMeasure μ] (hZ : Measurable Z)
    (hDT : Measurable DT) (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    atet μ Z DT Y1 Y0 =
      (⨍ ω in {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true}, outcome Z DT Y1 Y0 ω ∂μ) -
        ⨍ ω in {ω | Z ω = false} ∩ {ω | ghostAd Z DT ω = true}, outcome Z DT Y1 Y0 ω ∂μ := by
  have hsT : {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} =
      {ω | Z ω = true} ∩ {ω | DT ω = true} := by
    ext ω; simp [exposed]
  have hsC : {ω | Z ω = false} ∩ {ω | ghostAd Z DT ω = true} =
      {ω | Z ω = false} ∩ {ω | DT ω = true} := by
    ext ω; simp [ghostAd]
  have hmT : MeasurableSet ({ω | Z ω = true} ∩ {ω | DT ω = true}) :=
    (hZ (measurableSet_singleton true)).inter (hDT (measurableSet_singleton true))
  have hmC : MeasurableSet ({ω | Z ω = false} ∩ {ω | DT ω = true}) :=
    (hZ (measurableSet_singleton false)).inter (hDT (measurableSet_singleton true))
  have eT : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, outcome Z DT Y1 Y0 ω ∂μ =
      ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, Y1 ω ∂μ := by
    refine setAverage_congr_fun hmT (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = true := hω.1
    have hd : DT ω = true := hω.2
    simp [outcome, exposed, hz, hd]
  have eC : ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, outcome Z DT Y1 Y0 ω ∂μ =
      ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, Y0 ω ∂μ := by
    refine setAverage_congr_fun hmC (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = false := hω.1
    simp [outcome, exposed, hz]
  rw [hsT, hsC, eT, eC]
  exact atet_eq_of_indep hZ hDT hY1 hY0 hY1i hY0i hind hT hC

/-! ### Equation (3) -/

/-- **Equation (3)** (Imbens and Angrist 1994; Bloom 1984 for one-sided noncompliance). If
eligibility is a precondition of exposure (`D(T) = 1 → ξ = 1`) and `Z ⫫ (Y(1), Y(0), D(T), ξ)`,
then `ATET = ITT / Pr(D = 1 | Z = T, ξ = 1)`. -/
theorem atet_eq_itt_div [IsProbabilityMeasure μ] {ξ : Ω → Bool} (hZ : Measurable Z)
    (hDT : Measurable DT) (hξ : Measurable ξ) (hY1 : Measurable Y1) (hY0 : Measurable Y0)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω, ξ ω)) μ)
    (hprec : ∀ ω, DT ω = true → ξ ω = true)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0)
    (hα : prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | ξ ω = true}) ≠ 0) :
    atet μ Z DT Y1 Y0 =
      itt μ Z ξ (outcome Z DT Y1 Y0) /
        prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | ξ ω = true}) := by
  have hind' : IndepFun Z (tuple Y1 Y0 DT ξ) μ := hind
  have hsub : {ω | ξ ω = true} ∩ {ω | DT ω = true} = {ω | DT ω = true} := by
    ext ω; constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨hprec ω h, h⟩
  have harm : prob μ {ω | DT ω = true} ({ω | Z ω = true} ∩ {ω | ξ ω = true}) =
      prob μ {ω | DT ω = true} {ω | ξ ω = true} :=
    prob_arm (Y1 := Y1) (Y0 := Y0) hind' hT {p | p.2 = true} {p | p.1 = true}
  have hprob : prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | ξ ω = true}) =
      prob μ {ω | DT ω = true} {ω | ξ ω = true} := by
    rw [← harm]
    unfold prob
    congr 2
    ext ω; simp [exposed]; tauto
  have ed : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ =
      ⨍ ω in {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hξ hind' hT {p | p.1 = true} (g := fun w ↦ w.1 - w.2.1)
      (by fun_prop)
  rw [hprob] at hα ⊢
  rw [itt_eq_mul hZ hY1 hY0 hDT hξ hY1i hY0i hind' hT hC, hsub, mul_div_assoc,
    div_self hα, mul_one, atet, setOf_exposed, ed]

/-! ### Lemmas 3 and 4: Predicted Ghost Ads -/

section Predicted

variable {Dh : Ω → Bool}

/-- Under `Z ⫫ (Y(1), Y(0), D(T), D̂)`, `LATE_PGA = E[Y(1) - Y(0) | D(T) = 1, D̂ = 1]`. -/
lemma latePGA_eq_setAverage [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hDh : Measurable Dh) (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (tuple Y1 Y0 DT Dh) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) (b : Bool) :
    (⨍ ω in {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} ∩ {ω | Dh ω = b},
        outcome Z DT Y1 Y0 ω ∂μ) -
      ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true} ∩ {ω | Dh ω = b}, Y0 ω ∂μ =
      ⨍ ω in {ω | DT ω = true} ∩ {ω | Dh ω = b}, (Y1 ω - Y0 ω) ∂μ := by
  have hsT : {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} ∩ {ω | Dh ω = b} =
      {ω | Z ω = true} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}) := by
    ext ω; simp [exposed]; tauto
  have hsC : {ω | Z ω = false} ∩ {ω | DT ω = true} ∩ {ω | Dh ω = b} =
      {ω | Z ω = false} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}) := Set.inter_assoc _ _ _
  have hm : MeasurableSet ({ω | Z ω = true} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b})) :=
    (hZ (measurableSet_singleton true)).inter
      ((hDT (measurableSet_singleton true)).inter (hDh (measurableSet_singleton b)))
  have eY : ⨍ ω in {ω | Z ω = true} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}),
      outcome Z DT Y1 Y0 ω ∂μ =
      ⨍ ω in {ω | Z ω = true} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}), Y1 ω ∂μ := by
    refine setAverage_congr_fun hm (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = true := hω.1
    have hd : DT ω = true := hω.2.1
    simp [outcome, exposed, hz, hd]
  have e1 : ⨍ ω in {ω | Z ω = true} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}), Y1 ω ∂μ =
      ⨍ ω in {ω | DT ω = true} ∩ {ω | Dh ω = b}, Y1 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDh hind hT {p | p.1 = true ∧ p.2 = b} (g := fun w ↦ w.1)
      measurable_fst
  have e0 : ⨍ ω in {ω | Z ω = false} ∩ ({ω | DT ω = true} ∩ {ω | Dh ω = b}), Y0 ω ∂μ =
      ⨍ ω in {ω | DT ω = true} ∩ {ω | Dh ω = b}, Y0 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDh hind hC {p | p.1 = true ∧ p.2 = b}
      (g := fun w ↦ w.2.1) measurable_snd.fst
  rw [hsT, hsC, eY, e1, e0]
  exact (average_sub_on hY1i.integrableOn hY0i.integrableOn).symm

/-- Under `Z ⫫ (Y(1), Y(0), D(T), D̂)`,
`Pr[D̂ = b | Z = T, D = 1] = Pr[D̂ = b | D(T) = 1]`. -/
lemma prob_dh_exposed [IsProbabilityMeasure μ] (hind : IndepFun Z (tuple Y1 Y0 DT Dh) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (b : Bool) :
    prob μ {ω | Dh ω = b} ({ω | Z ω = true} ∩ {ω | exposed Z DT ω = true}) =
      μ.real ({ω | DT ω = true} ∩ {ω | Dh ω = b}) / μ.real {ω | DT ω = true} := by
  have h : prob μ {ω | Dh ω = b} ({ω | Z ω = true} ∩ {ω | DT ω = true}) =
      prob μ {ω | Dh ω = b} {ω | DT ω = true} :=
    prob_arm (Y1 := Y1) (Y0 := Y0) hind hT {p | p.1 = true} {p | p.2 = b}
  have hs : {ω | Z ω = true} ∩ {ω | exposed Z DT ω = true} =
      {ω | Z ω = true} ∩ {ω | DT ω = true} := by
    ext ω; simp [exposed]
  rw [hs, h, prob]

/-- **Lemma 3.** If `Z` is independent of `(Y(1), Y(0), D(T), D̂)` (Assumption A3, read jointly;
see the note), then `ATET = LATE_PGA · Pr[D̂ = 1 | Z = T, D = 1] + ε` with
`ε = LATE_{D̂=0} · Pr[D̂ = 0 | Z = T, D = 1]`. -/
theorem atet_eq_latePGA_mul_add [IsProbabilityMeasure μ] (hZ : Measurable Z)
    (hDT : Measurable DT) (hDh : Measurable Dh) (hY1 : Measurable Y1) (hY0 : Measurable Y0)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω, Dh ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    atet μ Z DT Y1 Y0 =
      latePGA μ Z DT Dh Y1 Y0 *
          prob μ {ω | Dh ω = true} ({ω | Z ω = true} ∩ {ω | exposed Z DT ω = true}) +
        lateUnder μ Z DT Dh Y1 Y0 *
          prob μ {ω | Dh ω = false} ({ω | Z ω = true} ∩ {ω | exposed Z DT ω = true}) := by
  have hind' : IndepFun Z (tuple Y1 Y0 DT Dh) μ := hind
  have hDTm : MeasurableSet {ω | DT ω = true} := hDT (measurableSet_singleton true)
  have hDhm : MeasurableSet {ω | Dh ω = true} := hDh (measurableSet_singleton true)
  have ed : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ =
      ⨍ ω in {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDh hind' hT {p | p.1 = true} (g := fun w ↦ w.1 - w.2.1)
      (by fun_prop)
  have htot := setAverage_eq_add_sdiff (s := {ω | DT ω = true}) (f := fun ω ↦ Y1 ω - Y0 ω)
    hDhm (hY1i.sub hY0i).integrableOn
  have hdiff : {ω | DT ω = true} \ {ω | Dh ω = true} =
      {ω | DT ω = true} ∩ {ω | Dh ω = false} := by
    ext ω; simp
  rw [hdiff] at htot
  rw [latePGA, lateUnder,
    latePGA_eq_setAverage hZ hDT hDh hY1 hY0 hY1i hY0i hind' hT hC true,
    latePGA_eq_setAverage hZ hDT hDh hY1 hY0 hY1i hY0i hind' hT hC false,
    prob_dh_exposed hind' hT true, prob_dh_exposed hind' hT false,
    atet, setOf_exposed, ed, htot]

/-- **Lemma 4, equation (5).** If `Z` is independent of `(Y(1), Y(0), D(T), D̂)` and
`Pr[D = 1 | Z = T, D̂ = 1] ≠ 0`, then
`LATE_PGA = (E[Y | Z = T, D̂ = 1] - E[Y | Z = C, D̂ = 1]) / Pr[D = 1 | Z = T, D̂ = 1]`.
The numerator is the ITT contrast of equation (2) with eligibility `D̂`. -/
theorem latePGA_eq_wald [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hDh : Measurable Dh) (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hY1i : Integrable Y1 μ)
    (hY0i : Integrable Y0 μ) (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, DT ω, Dh ω)) μ)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0)
    (hden : prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | Dh ω = true}) ≠ 0) :
    latePGA μ Z DT Dh Y1 Y0 =
      itt μ Z Dh (outcome Z DT Y1 Y0) /
        prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | Dh ω = true}) := by
  have hind' : IndepFun Z (tuple Y1 Y0 DT Dh) μ := hind
  have harm : prob μ {ω | DT ω = true} ({ω | Z ω = true} ∩ {ω | Dh ω = true}) =
      prob μ {ω | DT ω = true} {ω | Dh ω = true} :=
    prob_arm (Y1 := Y1) (Y0 := Y0) hind' hT {p | p.2 = true} {p | p.1 = true}
  have hprob : prob μ {ω | exposed Z DT ω = true} ({ω | Z ω = true} ∩ {ω | Dh ω = true}) =
      prob μ {ω | DT ω = true} {ω | Dh ω = true} := by
    rw [← harm]
    unfold prob
    congr 2
    ext ω; simp [exposed]; tauto
  rw [hprob] at hden ⊢
  rw [itt_eq_mul hZ hY1 hY0 hDT hDh hY1i hY0i hind' hT hC, mul_div_assoc, div_self hden,
    mul_one, latePGA, latePGA_eq_setAverage hZ hDT hDh hY1 hY0 hY1i hY0i hind' hT hC true,
    Set.inter_comm]

end Predicted

end Transport

/-! ### The placebo design: Lemma 1 and the PSA bias -/

/-- Realized exposure in the placebo design `Z ∈ {T, C^P}`: the focal ad, the placebo, or
nothing. -/
inductive Exposure
  | none
  | focal
  | placebo
  deriving DecidableEq

/-- Realized exposure `D = D(Z)` in the placebo design: `D(T) ∈ {0, 1}`, `D(C^P) ∈ {0, P}`.
`Z ω = true` is the treatment group, `false` the placebo control group `C^P`. -/
def exposureP (Z DT DP : Ω → Bool) (ω : Ω) : Exposure :=
  if Z ω then (if DT ω then .focal else .none) else (if DP ω then .placebo else .none)

/-- Realized outcome `Y = Y(D)` in the placebo design, with potential outcomes
`Y(1), Y(0), Y(P)`. -/
def outcomeP (Z DT DP : Ω → Bool) (Y1 Y0 YP : Ω → ℝ) (ω : Ω) : ℝ :=
  match exposureP Z DT DP ω with
  | .focal => Y1 ω
  | .placebo => YP ω
  | .none => Y0 ω

/-- `ATET = E[Y(1) - Y(0) | D = 1]` in the placebo design. -/
noncomputable def atetP (μ : Measure Ω) (Z DT DP : Ω → Bool) (Y1 Y0 : Ω → ℝ) : ℝ :=
  ⨍ ω in {ω | exposureP Z DT DP ω = .focal}, (Y1 ω - Y0 ω) ∂μ

/-- The placebo contrast `E[Y | Z = T, D = 1] - E[Y | Z = C^P, D = P]` of Lemma 1 and
equation (1). -/
noncomputable def placeboContrast (μ : Measure Ω) (Z DT DP : Ω → Bool) (Y1 Y0 YP : Ω → ℝ) :
    ℝ :=
  (⨍ ω in {ω | Z ω = true} ∩ {ω | exposureP Z DT DP ω = .focal}, outcomeP Z DT DP Y1 Y0 YP ω ∂μ) -
    ⨍ ω in {ω | Z ω = false} ∩ {ω | exposureP Z DT DP ω = .placebo},
      outcomeP Z DT DP Y1 Y0 YP ω ∂μ

section Placebo

variable {μ : Measure Ω} {Z DT DP : Ω → Bool} {Y1 Y0 YP : Ω → ℝ}

/-- **The PSA bias (Section 3.1.3).** Under perfect blinding (A1) but without A2, the placebo
contrast misses the effect of the displaced ads:
`ATET_PSA = ATET - E[Y(P) - Y(0) | D(T) = 1]`. -/
theorem atetPSA_eq_atet_sub [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hYP : Measurable YP)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ) (hYPi : Integrable YP μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, YP ω, DT ω, DP ω)) μ)
    (hA1 : ∀ ω, (DP ω = true ∧ DT ω = true) ∨ (DP ω = false ∧ DT ω = false))
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    placeboContrast μ Z DT DP Y1 Y0 YP =
      atetP μ Z DT DP Y1 Y0 - ⨍ ω in {ω | DT ω = true}, (YP ω - Y0 ω) ∂μ := by
  have hW : IndepFun Z (tuple Y1 Y0 DT DT) μ :=
    hind.comp measurable_id (by fun_prop :
      Measurable fun t : ℝ × ℝ × ℝ × Bool × Bool ↦ (t.1, t.2.1, t.2.2.2.1, t.2.2.2.1))
  have hWP : IndepFun Z (tuple Y1 YP DT DT) μ :=
    hind.comp measurable_id (by fun_prop :
      Measurable fun t : ℝ × ℝ × ℝ × Bool × Bool ↦ (t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.1))
  have hDPeq : ∀ ω, DP ω = DT ω := fun ω ↦ by
    rcases hA1 ω with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  have hfocal : {ω | exposureP Z DT DP ω = .focal} = {ω | Z ω = true} ∩ {ω | DT ω = true} := by
    ext ω; unfold exposureP
    cases hz : Z ω <;> cases hd : DT ω <;> cases hp : DP ω <;> simp [hz, hd, hp]
  have hTset : {ω | Z ω = true} ∩ {ω | exposureP Z DT DP ω = .focal} =
      {ω | Z ω = true} ∩ {ω | DT ω = true} := by
    rw [hfocal, ← Set.inter_assoc, Set.inter_self]
  have hCset : {ω | Z ω = false} ∩ {ω | exposureP Z DT DP ω = .placebo} =
      {ω | Z ω = false} ∩ {ω | DT ω = true} := by
    ext ω; unfold exposureP
    have := hDPeq ω
    cases hz : Z ω <;> cases hd : DT ω <;> cases hp : DP ω <;> simp_all
  have hmT : MeasurableSet ({ω | Z ω = true} ∩ {ω | DT ω = true}) :=
    (hZ (measurableSet_singleton true)).inter (hDT (measurableSet_singleton true))
  have hmC : MeasurableSet ({ω | Z ω = false} ∩ {ω | DT ω = true}) :=
    (hZ (measurableSet_singleton false)).inter (hDT (measurableSet_singleton true))
  have eT : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, outcomeP Z DT DP Y1 Y0 YP ω ∂μ =
      ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, Y1 ω ∂μ := by
    refine setAverage_congr_fun hmT (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = true := hω.1
    have hd : DT ω = true := hω.2
    simp [outcomeP, exposureP, hz, hd]
  have eC : ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, outcomeP Z DT DP Y1 Y0 YP ω ∂μ =
      ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, YP ω ∂μ := by
    refine setAverage_congr_fun hmC (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    have hz : Z ω = false := hω.1
    have hd : DT ω = true := hω.2
    have hp : DP ω = true := (hDPeq ω).trans hd
    simp [outcomeP, exposureP, hz, hp]
  have ed : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ =
      ⨍ ω in {ω | DT ω = true}, (Y1 ω - Y0 ω) ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDT hW hT {p | p.1 = true} (g := fun w ↦ w.1 - w.2.1)
      (by fun_prop)
  have e1 : ⨍ ω in {ω | Z ω = true} ∩ {ω | DT ω = true}, Y1 ω ∂μ =
      ⨍ ω in {ω | DT ω = true}, Y1 ω ∂μ :=
    setAverage_arm hZ hY1 hY0 hDT hDT hW hT {p | p.1 = true} (g := fun w ↦ w.1) measurable_fst
  have eP : ⨍ ω in {ω | Z ω = false} ∩ {ω | DT ω = true}, YP ω ∂μ =
      ⨍ ω in {ω | DT ω = true}, YP ω ∂μ :=
    setAverage_arm hZ hY1 hYP hDT hDT hWP hC {p | p.1 = true} (g := fun w ↦ w.2.1)
      measurable_snd.fst
  rw [placeboContrast, atetP, hTset, hCset, hfocal, eT, eC, ed, e1, eP,
    average_sub_on hY1i.integrableOn hY0i.integrableOn,
    average_sub_on hYPi.integrableOn hY0i.integrableOn]
  ring

/-- **Lemma 1.** Under randomization (`Z ⫫ (Y(1), Y(0), Y(P), D(T), D(C^P))`), perfect blinding
(A1: `D(C^P) = P` and `D(T) = 1`, or `D(C^P) = 0 = D(T)`) and no placebo effect
(A2: `Y(P) = Y(0)`), `ATET = E[Y | Z = T, D = 1] - E[Y | Z = C^P, D = P]`. -/
theorem atet_eq_placebo_contrast [IsProbabilityMeasure μ] (hZ : Measurable Z)
    (hDT : Measurable DT) (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hYP : Measurable YP)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, YP ω, DT ω, DP ω)) μ)
    (hA1 : ∀ ω, (DP ω = true ∧ DT ω = true) ∨ (DP ω = false ∧ DT ω = false))
    (hA2 : ∀ ω, YP ω = Y0 ω)
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    atetP μ Z DT DP Y1 Y0 = placeboContrast μ Z DT DP Y1 Y0 YP := by
  have hYPi : Integrable YP μ := by
    have : YP = Y0 := funext hA2
    rwa [this]
  rw [atetPSA_eq_atet_sub hZ hDT hY1 hY0 hYP hY1i hY0i hYPi hind hA1 hT hC]
  simp [hA2]

/-- **The sign of the PSA bias (Section 3.1.3).** If competing advertisers pull customers away
on net (`E[Y(P) - Y(0) | D(T) = 1] > 0`), PSA estimates are too low. -/
theorem atetPSA_lt_atet_iff [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hYP : Measurable YP)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ) (hYPi : Integrable YP μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, YP ω, DT ω, DP ω)) μ)
    (hA1 : ∀ ω, (DP ω = true ∧ DT ω = true) ∨ (DP ω = false ∧ DT ω = false))
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    placeboContrast μ Z DT DP Y1 Y0 YP < atetP μ Z DT DP Y1 Y0 ↔
      0 < ⨍ ω in {ω | DT ω = true}, (YP ω - Y0 ω) ∂μ := by
  rw [atetPSA_eq_atet_sub hZ hDT hY1 hY0 hYP hY1i hY0i hYPi hind hA1 hT hC]
  constructor <;> intro h <;> linarith

/-- **The sign of the PSA bias (Section 3.1.3).** If the displaced ads have positive spillovers
(`E[Y(P) - Y(0) | D(T) = 1] < 0`), PSA estimates are too high. -/
theorem atet_lt_atetPSA_iff [IsProbabilityMeasure μ] (hZ : Measurable Z) (hDT : Measurable DT)
    (hY1 : Measurable Y1) (hY0 : Measurable Y0) (hYP : Measurable YP)
    (hY1i : Integrable Y1 μ) (hY0i : Integrable Y0 μ) (hYPi : Integrable YP μ)
    (hind : IndepFun Z (fun ω ↦ (Y1 ω, Y0 ω, YP ω, DT ω, DP ω)) μ)
    (hA1 : ∀ ω, (DP ω = true ∧ DT ω = true) ∨ (DP ω = false ∧ DT ω = false))
    (hT : μ {ω | Z ω = true} ≠ 0) (hC : μ {ω | Z ω = false} ≠ 0) :
    atetP μ Z DT DP Y1 Y0 < placeboContrast μ Z DT DP Y1 Y0 YP ↔
      ⨍ ω in {ω | DT ω = true}, (YP ω - Y0 ω) ∂μ < 0 := by
  rw [atetPSA_eq_atet_sub hZ hDT hY1 hY0 hYP hY1i hY0i hYPi hind hA1 hT hC]
  constructor <;> intro h <;> linarith

end Placebo

end ExperimentLib.JohnsonLewisNubbemeyer
