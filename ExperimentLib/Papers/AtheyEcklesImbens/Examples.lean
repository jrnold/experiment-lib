module

public import ExperimentLib.Papers.AtheyEcklesImbens.Focal

/-!
# Athey, Eckles, and Imbens (2015): examples and the second-order score statistic

## Main results

* `noHeterogeneity_ssubset`: Hypothesis 7 is stronger than Hypothesis 3, also when it allows the
  own treatment to matter.
* `threeUnits`: the example of Section 6.
* `IsScoreHigh`, `elcHigh`, `IsScoreCompeting`, `elcCompeting`, `IsScoreDegree`: the statistics of
  Sections 6.1, 7, and 8.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset

namespace ExperimentLib.AtheyEcklesImbens

/-! ### Peer effect heterogeneity -/

/-- Hypothesis 7, with or without a role for the own treatment, implies Hypothesis 3, and on a path
of three units it is strictly stronger: it excludes an effect of only one of two neighbors. -/
theorem noHeterogeneity_ssubset :
    (∀ (ι : Type) [DecidableEq ι] (G : Graph ι),
      noHeterogeneity ℝ G ⊆ noHeterogeneityOwn ℝ G ∧ noHeterogeneityOwn ℝ G ⊆ noSecondOrder ℝ G) ∧
      ∃ Y ∈ noSecondOrder ℝ path3, Y ∉ noHeterogeneityOwn ℝ path3 := by
  refine ⟨fun ι _ G ↦ ⟨noHeterogeneity_subset_own G, fun Y hY i w w' h ↦ hY i w w' ⟨?_, ?_⟩⟩, ?_⟩
  · exact h i (hopLT_two.2 (Or.inl rfl))
  · refine congrArg card (filter_congr fun j hj ↦ ?_)
    rw [h j (hopLT_two.2 (Or.inr hj))]
  · refine ⟨fun w i ↦ if i = 1 then ind (w 0) else 0, fun i w w' h ↦ ?_, fun h ↦ ?_⟩
    · by_cases hi : i = 1
      · subst hi
        have := h 0 (hopLT_two.2 (Or.inr (by decide)))
        simp [this]
      · simp [hi]
    · have := h 1 ![true, false, false] ![false, false, true] ⟨by decide, by decide⟩
      simp [ind] at this

/-! ### Three units -/

/-- Three units with one edge, between the first two. -/
def edge3 : Graph (Fin 3) where
  N := ![{1}, {0}, ∅]
  symm := by decide
  irrefl := by decide

/-- **Section 6**: with the first unit focal, the second is a buffer unit and the third is
auxiliary. If nobody is treated, the restricted set of assignments is `{(0,0,0), (0,0,1)}`. -/
theorem threeUnits :
    buffer edge3 {0} = {1} ∧ auxiliary edge3 {0} = {2} ∧
      stratum (noSecondOrder ℝ edge3) {0} (fun _ ↦ false) =
        {![false, false, false], ![false, false, true]} := by
  have hb : buffer edge3 {0} = {1} := by
    ext i
    simp only [buffer, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert i
    decide
  refine ⟨hb, ?_, ?_⟩
  · ext i
    simp only [auxiliary, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert i
    decide
  · rw [stratum_noSecondOrder, hb]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff,
      forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨h0, h1⟩
      cases h2 : w 2
      · refine Or.inl (funext fun i ↦ ?_)
        fin_cases i <;> simp [h0, h1, h2]
      · refine Or.inr (funext fun i ↦ ?_)
        fin_cases i <;> simp [h0, h1, h2]
    · rintro (rfl | rfl) <;> simp

/-! ### The second-order score statistic -/

variable {ι : Type*} [DecidableEq ι]

/-- The fraction of treated second-order neighbors, `0` for a unit without any. -/
noncomputable def treatedFrac₂ (G : Graph ι) (w : ι → Bool) (i : ι) : ℝ :=
  (∑ j ∈ nbrs₂ G i, ind (w j)) / #(nbrs₂ G i)

/-- `(α, τ_d, τ_s)` are least-squares coefficients of the focal units' outcomes on the own treatment
and the fraction of treated neighbors. -/
def IsLeastSquares (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (α τd τs : ℝ) : Prop :=
  ∀ α' τd' τs' : ℝ, ∑ i ∈ F, (y i - α - τd * ind (w i) - τs * treatedFrac G w i) ^ 2 ≤
    ∑ i ∈ F, (y i - α' - τd' * ind (w i) - τs' * treatedFrac G w i) ^ 2

/-- `t` is the covariance, over the units `s`, of the least-squares residual and `x`. -/
def IsResidualCov (G : Graph ι) (F s : Finset ι) (w : ι → Bool) (y x : ι → ℝ) (t : ℝ) : Prop :=
  ∃ α τd τs : ℝ, IsLeastSquares G F w y α τd τs ∧
    t = cov s (fun i ↦ y i - α - τd * ind (w i) - τs * treatedFrac G w i) x

/-- **Section 6.1**: `t` is the score statistic, the covariance, over the focal units with
second-order neighbors, of the least-squares residual and the fraction of treated second-order
neighbors. -/
def IsScoreHigh (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (t : ℝ) : Prop :=
  IsResidualCov G F {i ∈ F | (nbrs₂ G i).Nonempty} w y (treatedFrac₂ G w) t

/-- **Section 7**: the score statistic for a second network, with the covariance over the focal
units with neighbors in it. -/
def IsScoreCompeting (G₁ G₂ : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (t : ℝ) : Prop :=
  IsResidualCov G₁ F {i ∈ F | (G₂.N i).Nonempty} w y (treatedFrac G₂ w) t

/-- The fraction of treated neighbors, with neighbors weighted by their degrees. -/
noncomputable def treatedFracDeg (G : Graph ι) (w : ι → Bool) (i : ι) : ℝ :=
  (∑ j ∈ G.N i, ind (w j) * #(G.N j)) / ∑ j ∈ G.N i, (#(G.N j) : ℝ)

/-- **Section 8**: the score statistic when the effect of a neighbor is proportional to its
degree. -/
def IsScoreDegree (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) (t : ℝ) : Prop :=
  IsResidualCov G F {i ∈ F | 0 < ∑ j ∈ G.N i, #(G.N j)} w y (treatedFracDeg G w) t

/-- The mean outcome of the focal units over the pairs `(i, j)`, `j ∈ E i`, with `j` treated,
minus that over the pairs with `j` in the control group. -/
noncomputable def pairContrast (E : ι → Finset ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  (∑ i ∈ F, ∑ j ∈ E i, ind (w j) * y i) / (∑ i ∈ F, ∑ j ∈ E i, ind (w j)) -
    (∑ i ∈ F, ∑ j ∈ E i, (1 - ind (w j)) * y i) / (∑ i ∈ F, ∑ j ∈ E i, (1 - ind (w j)))

/-- **Section 6.1**: the edge-level contrast over focal units and auxiliary second-order
neighbors. -/
noncomputable def elcHigh (G : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  pairContrast (fun i ↦ {j ∈ nbrs₂ G i | IsAux G F j}) F w y

/-- **Section 7**: the edge-level contrast over focal units and their neighbors in the second
network that are auxiliary for the first. -/
noncomputable def elcCompeting (G₁ G₂ : Graph ι) (F : Finset ι) (w : ι → Bool) (y : ι → ℝ) : ℝ :=
  pairContrast (fun i ↦ {j ∈ G₂.N i | IsAux G₁ F j}) F w y

end ExperimentLib.AtheyEcklesImbens
