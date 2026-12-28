module

public import ExperimentLib.Papers.AtheyEcklesImbens.Hypotheses
public import ExperimentLib.Statistics.DesignBased.CompleteRandomizationMass
public import ExperimentLib.Statistics.Testing.MonteCarloPValue
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib

/-!
# Athey, Eckles, and Imbens (2015): complete and clustered randomization, and Monte Carlo p-values

Sections 3.1, 5.1.1, 5.2, and 5.5 of arXiv:1506.02084.

## Main results

* `crdOn_p`: Assumption 5.1, the mass function of complete randomization.
* `artificialMass_noSpillovers`: in the artificial experiment for no spillovers every assignment of
  the remaining `M - M_F` treatments to the `N - N_F` auxiliary units is equally likely.
  `artificialMass_dyads`: the same with dyads.
* `eq_of_mem_stratum_cluster`: with clustered assignment the treatments of the units in the
  clusters of the focal units do not vary within a stratum.
* `Statistics.Testing.integral_monteCarlo`, `Statistics.Testing.variance_monteCarlo_le` (in
  `Statistics/Testing/MonteCarloPValue.lean`): the simulated p-value is unbiased, with variance
  at most `1 / (4 B)`.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.Testing

namespace ExperimentLib.AtheyEcklesImbens

section Complete

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of treated units. -/
def treated (w : ι → Bool) : ℕ := #{i | w i = true}

/-- **Assumption 5.1**: under complete randomization each assignment with `M` treated units has
probability `1 / (N choose M)`, and the others have probability zero. -/
theorem crdOn_p (M : ℕ) (hM : M ≤ Fintype.card ι) (w : ι → Bool) :
    (crdOn M hM).p w = if treated w = M then 1 / ((Fintype.card ι).choose M : ℝ) else 0 :=
  Statistics.DesignBased.crdOn_p M hM w

/-- The number of assignments that agree with `w` on `F` and treat as many units as `w`. -/
lemma card_agree (F : Finset ι) (w : ι → Bool) :
    #{w' : ι → Bool | (∀ i ∈ F, w' i = w i) ∧ treated w' = treated w} =
      (Fintype.card ι - #F).choose (treated w - #{i ∈ F | w i = true}) := by
  rw [← card_compl, ← card_powersetCard]
  have hsplit : ∀ u : ι → Bool, treated u = #{i ∈ F | u i = true} + #{i ∈ Fᶜ | u i = true} := by
    intro u
    rw [treated, ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right),
      ← filter_union, union_compl]
  refine card_nbij' (fun w' ↦ {i ∈ Fᶜ | w' i = true})
    (fun S i ↦ if i ∈ F then w i else decide (i ∈ S)) ?_ ?_ ?_ ?_
  · intro w' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    simp only [mem_coe, mem_powersetCard]
    refine ⟨filter_subset _ _, ?_⟩
    have h1 : #{i ∈ F | w' i = true} = #{i ∈ F | w i = true} :=
      congrArg card (filter_congr fun i hi ↦ by rw [h.1 i hi])
    have h2 := hsplit w'
    omega
  · intro S h
    simp only [mem_coe, mem_powersetCard] at h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun i hi ↦ by simp [hi], ?_⟩
    rw [hsplit, hsplit w]
    have h1 : ({i ∈ F | (if i ∈ F then w i else decide (i ∈ S)) = true}) = {i ∈ F | w i = true} :=
      filter_congr fun i hi ↦ by simp [hi]
    have h2 : ({i ∈ Fᶜ | (if i ∈ F then w i else decide (i ∈ S)) = true}) = S := by
      ext i
      simp only [mem_filter, mem_compl]
      constructor
      · rintro ⟨hi, h'⟩; simpa [hi] using h'
      · intro hi
        have := mem_compl.1 (h.1 hi)
        exact ⟨this, by simpa [this] using hi⟩
    rw [h1, h2, h.2, hsplit w]
    omega
  · intro w' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    funext i
    by_cases hi : i ∈ F
    · simp [hi, h.1 i hi]
    · simp [hi]
  · intro S h
    simp only [mem_coe, mem_powersetCard] at h
    ext i
    simp only [mem_filter, mem_compl]
    constructor
    · rintro ⟨hi, h'⟩; simpa [hi] using h'
    · intro hi
      have := mem_compl.1 (h.1 hi)
      exact ⟨this, by simpa [this] using hi⟩

/-- **Sections 5.1.1 and 5.2**: the assignment mechanism of the artificial experiment for no
spillovers. `w₀` is the realized assignment, with `M` treated units of which `M_F` are focal. -/
theorem artificialMass_noSpillovers {𝒴 : Type*} [Nontrivial 𝒴] (M : ℕ)
    (hM : M ≤ Fintype.card ι) (F : Finset ι) {w₀ : ι → Bool} (h₀ : treated w₀ = M)
    (w : ι → Bool) :
    artificialMass (crdOn M hM) (stratum (noSpillovers ι 𝒴) F w₀) w =
      if (∀ i ∈ F, w i = w₀ i) ∧ treated w = M then
        1 / ((Fintype.card ι - #F).choose (M - #{i ∈ F | w₀ i = true}) : ℝ) else 0 := by
  classical
  have hc : ((Fintype.card ι).choose M : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hM).ne'
  have hp : prob (crdOn M hM) (stratum (noSpillovers ι 𝒴) F w₀) =
      ((Fintype.card ι - #F).choose (M - #{i ∈ F | w₀ i = true}) : ℝ) /
        (Fintype.card ι).choose M := by
    have hcard := card_agree F w₀
    rw [h₀] at hcard
    rw [← hcard, prob]
    simp only [crdOn_p]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, filter_filter]
    congr 3
    ext w'
    simp [stratum_noSpillovers]
  rw [artificialMass, hp, crdOn_p]
  simp only [stratum_noSpillovers, Set.mem_ofPred_eq, mem_coe]
  by_cases h1 : ∀ i ∈ F, w i = w₀ i <;> by_cases h2 : treated w = M <;> simp [h1, h2]
  field_simp

/-- **Section 5.1.1**: with dyads half of the units are focal. -/
theorem artificialMass_dyads {𝒴 : Type*} [Nontrivial 𝒴] (M : ℕ) (hM : M ≤ Fintype.card ι)
    (F : Finset ι) (hF : 2 * #F = Fintype.card ι) {w₀ : ι → Bool} (h₀ : treated w₀ = M)
    (w : ι → Bool) :
    artificialMass (crdOn M hM) (stratum (noSpillovers ι 𝒴) F w₀) w =
      if (∀ i ∈ F, w i = w₀ i) ∧ treated w = M then
        1 / ((Fintype.card ι / 2).choose (M - #{i ∈ F | w₀ i = true}) : ℝ) else 0 := by
  rw [artificialMass_noSpillovers M hM F h₀, show Fintype.card ι - #F = Fintype.card ι / 2 by omega]

end Complete

/-- **Section 5.5**: when treatment is assigned by cluster, two assignments in one stratum for no
spillovers agree on every unit in the cluster of a focal unit. -/
theorem eq_of_mem_stratum_cluster {ι κ 𝒴 : Type*} [Nontrivial 𝒴] (c : ι → κ) {F : Set ι}
    {z z' : κ → Bool} (h : z' ∘ c ∈ stratum (noSpillovers ι 𝒴) F (z ∘ c)) {i j : ι} (hi : i ∈ F)
    (hj : c j = c i) : (z' ∘ c) j = (z ∘ c) j := by
  rw [stratum_noSpillovers] at h
  simpa [hj] using h i hi

section MonteCarlo

@[deprecated (since := "2026-12-27")]
alias monteCarlo := Statistics.Testing.monteCarlo

@[deprecated (since := "2026-12-27")]
alias integral_indicator_draw := Statistics.Testing.integral_indicator_draw

@[deprecated (since := "2026-12-27")]
alias integral_monteCarlo := Statistics.Testing.integral_monteCarlo

@[deprecated (since := "2026-12-27")]
alias variance_monteCarlo_le := Statistics.Testing.variance_monteCarlo_le

end MonteCarlo

end ExperimentLib.AtheyEcklesImbens
