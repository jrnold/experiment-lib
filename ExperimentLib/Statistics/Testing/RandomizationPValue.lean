module

public import Causalean.Experimentation.DesignBased.InProb

/-!
# Randomization p-values and conditional randomization p-values

For a finite design and any statistic, the probability that the randomization p-value is at most
`α` is at most `α`. The same holds for the p-value computed within the fibers of a map `κ` of the
assignment: conditionally on each fiber, and overall.

## Main definitions

* `pval D S ω`: the probability that `S` is at least `S ω`.
* `pvalTwo D S ω`: twice the smaller one-sided p-value.
* `condPval D κ S ω`: the same probability given that `κ` takes its value at `ω`.

## Main results

* `pval_valid`, `pvalTwo_valid`: validity of the two p-values.
* `condPval_valid_fiber`: validity given the fiber.
* `condPval_valid`: validity over the whole design.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.Testing

variable {Ω V : Type*} [Fintype Ω]

/-- The probability under `D` that `S` is at least its value at `ω`. -/
noncomputable def pval (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) : ℝ := by
  classical exact D.Pr fun ω' ↦ S ω ≤ S ω'

/-- Twice the smaller of the two one-sided p-values. -/
noncomputable def pvalTwo (D : FiniteDesign Ω) (S : Ω → ℝ) (ω : Ω) : ℝ :=
  2 * min (pval D S ω) (pval D (fun ω' ↦ -S ω') ω)

/-- The probability of the fiber of `κ` through `ω`. -/
noncomputable def fiberProb (D : FiniteDesign Ω) (κ : Ω → V) (v : V) : ℝ := by
  classical exact ∑ ω with κ ω = v, D.p ω

/-- The conditional probability, given `κ = κ ω`, that `S` is at least its value at `ω`. -/
noncomputable def condPval (D : FiniteDesign Ω) (κ : Ω → V) (S : Ω → ℝ) (ω : Ω) : ℝ := by
  classical exact (∑ ω' with κ ω' = κ ω ∧ S ω ≤ S ω', D.p ω') / fiberProb D κ (κ ω)

lemma fiberProb_nonneg (D : FiniteDesign Ω) (κ : Ω → V) (v : V) : 0 ≤ fiberProb D κ v :=
  Finset.sum_nonneg fun ω _ ↦ D.p_nonneg ω

/-- **Validity given the fiber**: within each fiber of `κ`, the mass of the assignments whose
conditional p-value is at most `α` is at most `α` times the mass of the fiber. -/
theorem condPval_valid_fiber (D : FiniteDesign Ω) (κ : Ω → V) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (v : V) : (by classical exact ∑ ω with κ ω = v ∧ condPval D κ S ω ≤ α, D.p ω) ≤
      α * fiberProb D κ v := by
  classical
  set A := univ.filter fun ω ↦ κ ω = v ∧ condPval D κ S ω ≤ α
  rcases A.eq_empty_or_nonempty with hA | hA
  · rw [hA, sum_empty]
    exact mul_nonneg hα (fiberProb_nonneg D κ v)
  · obtain ⟨ω₀, h₀, hmin⟩ := A.exists_min_image S hA
    obtain ⟨hv, hp⟩ := (mem_filter.1 h₀).2
    have hle : ∑ ω ∈ A, D.p ω ≤ ∑ ω with κ ω = κ ω₀ ∧ S ω₀ ≤ S ω, D.p ω := by
      refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ D.p_nonneg ω
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2.1.trans hv.symm, hmin ω hω⟩
    rcases (fiberProb_nonneg D κ v).eq_or_lt with h0 | h0
    · refine le_of_le_of_eq (hle.trans ?_) (by rw [← h0, mul_zero])
      rw [h0, ← hv]
      refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦ D.p_nonneg ω
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2.1⟩
    · refine hle.trans ?_
      rw [← hv] at h0 ⊢
      exact (div_le_iff₀ h0).1 hp

/-- **Conditional randomization tests are valid** over the whole design. -/
theorem condPval_valid (D : FiniteDesign Ω) (κ : Ω → V) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr fun ω ↦ condPval D κ S ω ≤ α) ≤ α := by
  classical
  have h1 : (D.Pr fun ω ↦ condPval D κ S ω ≤ α) =
      ∑ v ∈ univ.image κ, ∑ ω with κ ω = v ∧ condPval D κ S ω ≤ α, D.p ω := by
    unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (s := univ.filter _) (t := univ.image κ) (g := κ)
      fun ω _ ↦ mem_image_of_mem κ (mem_univ ω)]
    refine sum_congr rfl fun v _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext ω
    simp [and_comm]
  have h2 : ∑ v ∈ univ.image κ, fiberProb D κ v = 1 := by
    unfold fiberProb
    rw [sum_fiberwise_of_maps_to fun ω _ ↦ mem_image_of_mem κ (mem_univ ω), D.p_sum]
  rw [h1]
  calc _ ≤ ∑ v ∈ univ.image κ, α * fiberProb D κ v :=
        sum_le_sum fun v _ ↦ condPval_valid_fiber D κ S hα v
    _ = α := by rw [← mul_sum, h2, mul_one]

/-- With a constant `κ` the conditional p-value is the p-value. -/
lemma condPval_const (D : FiniteDesign Ω) (v : V) (S : Ω → ℝ) (ω : Ω) :
    condPval D (fun _ ↦ v) S ω = pval D S ω := by
  classical
  unfold condPval fiberProb pval FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  simp [sum_filter, D.p_sum]

/-- **Randomization tests are valid.** -/
theorem pval_valid (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr fun ω ↦ pval D S ω ≤ α) ≤ α := by
  simpa only [condPval_const] using condPval_valid D (fun _ ↦ ()) S hα

/-- **Two-sided randomization tests are valid.** -/
theorem pvalTwo_valid (D : FiniteDesign Ω) (S : Ω → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr fun ω ↦ pvalTwo D S ω ≤ α) ≤ α := by
  classical
  have h1 := pval_valid D S (div_nonneg hα zero_le_two)
  have h2 := pval_valid D (fun ω ↦ -S ω) (div_nonneg hα zero_le_two)
  have h3 : (D.Pr fun ω ↦ pvalTwo D S ω ≤ α) ≤
      D.Pr fun ω ↦ pval D S ω ≤ α / 2 ∨ pval D (fun ω' ↦ -S ω') ω ≤ α / 2 := by
    refine D.Pr_mono _ _ fun ω hω ↦ ?_
    unfold pvalTwo at hω
    exact min_le_iff.1 (by linarith)
  have h4 := FiniteDesign.Pr_or_le D (fun ω ↦ pval D S ω ≤ α / 2)
    fun ω ↦ pval D (fun ω' ↦ -S ω') ω ≤ α / 2
  linarith

end ExperimentLib.Statistics.Testing
