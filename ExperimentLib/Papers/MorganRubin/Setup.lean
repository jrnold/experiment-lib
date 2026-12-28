module

public import ExperimentLib.Statistics.DesignBased.Reweight
public import PaperLib.Probability.CentralLimitTheorem.FinitePopulationMoments

/-!
# Morgan and Rubin (2012): the setting

Units are the elements of a finite type `ι`, an assignment is `w : ι → Bool`, and the covariates and
potential outcomes are fixed. Rerandomization is the initial randomization `D` conditioned on the
event `φ w` that the assignment is acceptable (Section 2.1).

## Main definitions

* `rerandomized D φ h`: the initial randomization given that the criterion holds.
* `ate`, `effectHat`: `τ` and `τ̂`, the difference between the two groups' means.
* `Swappable D`: `W` and `1 - W` have the same distribution.

## Main results

* `expect_comp`: means do not change under a relabelling that keeps the design.
* `effectHat_add_effectHat_compl`: with groups of equal size, `τ̂(W) + τ̂(1 - W) = 2 τ`.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Finset ProbabilityTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.MorganRubin

section Design

variable {Ω : Type*} [Fintype Ω]

/-- The initial randomization `D` given that the criterion `φ` holds. -/
noncomputable def rerandomized (D : FiniteDesign Ω) (φ : Ω → Prop) [DecidablePred φ]
    (h : 0 < D.Pr φ) : FiniteDesign Ω :=
  condOnDesign D φ h

/-- Means agree when the variables agree on the outcomes of positive probability. -/
lemma expect_congr_support (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ ω, D.p ω ≠ 0 → X ω = Y ω) : D.E X = D.E Y := by
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases h0 : D.p ω = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h ω h0]

lemma pr_not (D : FiniteDesign Ω) (C : Ω → Prop) [DecidablePred C] :
    D.Pr (fun w ↦ ¬ C w) = 1 - D.Pr C := by
  have h := D.Pr_split (fun _ ↦ True) C
  have h1 : D.Pr (fun _ ↦ True) = 1 := by
    rw [FiniteDesign.Pr, D.E_congr (Y := fun _ ↦ 1) fun _ ↦ by simp [FiniteDesign.ind],
      FiniteDesign.E_const]
  simp only [true_and] at h
  linarith

/-- A relabelling that keeps the probabilities keeps the means. -/
lemma expect_comp (D : FiniteDesign Ω) (e : Ω ≃ Ω) (h : ∀ ω, D.p (e ω) = D.p ω) (X : Ω → ℝ) :
    D.E (fun ω ↦ X (e ω)) = D.E X := by
  unfold FiniteDesign.E
  rw [← Equiv.sum_comp e fun ω ↦ D.p ω * X ω]
  exact sum_congr rfl fun ω _ ↦ by rw [h]

lemma rerandomized_p_ne_zero {D : FiniteDesign Ω} {φ : Ω → Prop} [DecidablePred φ]
    {h : 0 < D.Pr φ} {ω : Ω} (hω : (rerandomized D φ h).p ω ≠ 0) : φ ω ∧ D.p ω ≠ 0 := by
  rw [rerandomized, condOnDesign_p] at hω
  by_cases hφ : φ ω
  · refine ⟨hφ, fun h0 ↦ hω ?_⟩
    rw [h0, zero_div, ite_self]
  · exact absurd (ite_eq_right hφ) hω

/-- Conditioning on a criterion that a relabelling keeps gives a design that it keeps. -/
lemma rerandomized_p_comp {D : FiniteDesign Ω} {φ : Ω → Prop} [DecidablePred φ]
    (h : 0 < D.Pr φ) (e : Ω → Ω) (hD : ∀ ω, D.p (e ω) = D.p ω) (hφ : ∀ ω, φ (e ω) ↔ φ ω) (ω : Ω) :
    (rerandomized D φ h).p (e ω) = (rerandomized D φ h).p ω := by
  rw [rerandomized, condOnDesign_p, condOnDesign_p, hD]
  simp only [hφ]

end Design

section Units

variable {ι : Type*} [Fintype ι]

/-- `τ`, the average treatment effect. -/
noncomputable def ate (y1 y0 : ι → ℝ) : ℝ := fpMean y1 - fpMean y0

/-- `τ̂`, the difference between the mean outcomes of the treated and the control units. -/
noncomputable def effectHat (y1 y0 : ι → ℝ) (w : ι → Bool) : ℝ :=
  armMean w y1 true - armMean w y0 false

/-- `W` and `1 - W` have the same distribution. -/
def Swappable [DecidableEq ι] (D : FiniteDesign (ι → Bool)) : Prop :=
  ∀ w, D.p (creCompl w) = D.p w

/-- The two groups have the same number of units. -/
def EqualGroups (w : ι → Bool) : Prop := #(armSet w true) = #(armSet w false)

lemma sum_armSet_add_compl (w : ι → Bool) (y : ι → ℝ) (b : Bool) :
    ∑ i ∈ armSet w b, y i + ∑ i ∈ armSet w (!b), y i = ∑ i, y i := by
  have h : armSet w (!b) = ({i | ¬ w i = b} : Finset ι) := by
    ext i
    cases hw : w i <;> cases b <;> simp [hw]
  rw [h, armSet_def, sum_filter_add_sum_filter_not]

/-- With groups of equal size, the group mean of `W` and that of `1 - W` average to the mean. -/
lemma armMean_add_compl {w : ι → Bool} (h : EqualGroups w) (y : ι → ℝ) (b : Bool) :
    armMean w y b + armMean (creCompl w) y b = 2 * fpMean y := by
  have hc : #(armSet w (!b)) = #(armSet w b) := by
    cases b
    · exact h
    · exact h.symm
  have hn := card_armSet_add_card_armSet_not w b
  rw [hc] at hn
  have hn' : (Fintype.card ι : ℝ) = 2 * #(armSet w b) := by rw [← hn]; push_cast; ring
  rw [armMean_creCompl, armMean_def, armMean_def, hc, ← add_div, sum_armSet_add_compl, fpMean_def,
    hn', mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

/-- With groups of equal size, the estimates from `W` and from `1 - W` average to `τ`. -/
lemma effectHat_add_effectHat_compl {w : ι → Bool} (h : EqualGroups w) (y1 y0 : ι → ℝ) :
    effectHat y1 y0 w + effectHat y1 y0 (creCompl w) = 2 * ate y1 y0 := by
  have h1 := armMean_add_compl h y1 true
  have h0 := armMean_add_compl h y0 false
  rw [effectHat, effectHat, ate]
  linarith

end Units

end ExperimentLib.MorganRubin
