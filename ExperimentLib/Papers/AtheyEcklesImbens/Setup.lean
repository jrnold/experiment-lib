module

public import ExperimentLib.Statistics.Testing.RandomizationPValue
public import ExperimentLib.Core.GraphBall
public import Mathlib.Order.Setoid.Partition

/-!
# Athey, Eckles, and Imbens (2015): null hypotheses, level sets, and artificial experiments

Sections 3 and 4 of arXiv:1506.02084. `Ω` is the set of assignments, `ι` the population, and `𝒴`
the set of outcome values. A potential outcome function is a map `Y : Ω → ι → 𝒴`, and a null
hypothesis is a set of such maps.

## Main definitions

* `levelSet H i w`: the assignments that give unit `i` the outcome it has under `w`, whatever the
  potential outcome function in `H`.
* `stratum H F w`: the intersection of the level sets over the focal units `F`.
* `IsSharp H F A`: under `H`, the outcomes of the units in `F` under one assignment in `A`
  determine their outcomes under every assignment in `A`.
* `invariant R`: the null hypothesis that unit `i` has equal outcomes under `R i`-related
  assignments. The hypotheses of the paper have this form.
* `artificialMass`, `artificialPval`: the assignment mechanism `p'` and the p-value of the
  artificial experiment.

## Main results

* `isPartition_strata`: Proposition 4.1.
* `isSharp_stratum`: the null hypothesis is sharp in the artificial experiment.
* `artificialPval_valid_stratum`, `artificialPval_valid`: the p-value is valid.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.Testing

namespace ExperimentLib.AtheyEcklesImbens

variable {Ω ι 𝒴 : Type*}

/-- **Definition 1**: a null hypothesis is a set of potential outcome functions. -/
abbrev Null (Ω ι 𝒴 : Type*) : Type _ := Set (Ω → ι → 𝒴)

/-- **Definition 2**, for the units in `F` and the assignments in `A`: two potential outcome
functions in `H` that agree on `F` at one assignment in `A` agree on `F` at all of them. -/
def IsSharp (H : Null Ω ι 𝒴) (F : Set ι) (A : Set Ω) : Prop :=
  ∀ w ∈ A, ∀ Y ∈ H, ∀ Y' ∈ H, (∀ i ∈ F, Y w i = Y' w i) → ∀ w' ∈ A, ∀ i ∈ F, Y w' i = Y' w' i

/-- **Definition 3**: the level set `V(i, w, H₀)`. -/
def levelSet (H : Null Ω ι 𝒴) (i : ι) (w : Ω) : Set Ω := {w' | ∀ Y ∈ H, Y w' i = Y w i}

/-- The intersection of the level sets over the focal units. -/
def stratum (H : Null Ω ι 𝒴) (F : Set ι) (w : Ω) : Set Ω := ⋂ i ∈ F, levelSet H i w

/-- The set `𝒮` of strata. -/
def strata (H : Null Ω ι 𝒴) (F : Set ι) : Set (Set Ω) := Set.range (stratum H F)

lemma mem_stratum {H : Null Ω ι 𝒴} {F : Set ι} {w w' : Ω} :
    w' ∈ stratum H F w ↔ ∀ i ∈ F, ∀ Y ∈ H, Y w' i = Y w i := by
  simp [stratum, levelSet]

/-- Equality of the outcomes of the focal units under every function in `H`. -/
def stratumSetoid (H : Null Ω ι 𝒴) (F : Set ι) : Setoid Ω where
  r w' w := w' ∈ stratum H F w
  iseqv :=
    { refl := fun _ ↦ mem_stratum.2 fun _ _ _ _ ↦ rfl
      symm := fun h ↦ mem_stratum.2 fun i hi Y hY ↦ (mem_stratum.1 h i hi Y hY).symm
      trans := fun h h' ↦ mem_stratum.2 fun i hi Y hY ↦
        (mem_stratum.1 h i hi Y hY).trans (mem_stratum.1 h' i hi Y hY) }

lemma mem_stratum_self (H : Null Ω ι 𝒴) (F : Set ι) (w : Ω) : w ∈ stratum H F w :=
  (stratumSetoid H F).refl w

/-- Two assignments have the same stratum if and only if one is in the stratum of the other. -/
lemma stratum_eq_iff {H : Null Ω ι 𝒴} {F : Set ι} {w w' : Ω} :
    stratum H F w' = stratum H F w ↔ w' ∈ stratum H F w := by
  refine ⟨fun h ↦ h ▸ mem_stratum_self H F w', fun h ↦ Set.ext fun u ↦ ?_⟩
  exact ⟨fun hu ↦ (stratumSetoid H F).trans hu h,
    fun hu ↦ (stratumSetoid H F).trans hu ((stratumSetoid H F).symm h)⟩

/-- **Proposition 4.1**: the strata partition the set of assignments. -/
theorem isPartition_strata (H : Null Ω ι 𝒴) (F : Set ι) : Setoid.IsPartition (strata H F) := by
  have h : strata H F = (stratumSetoid H F).classes := by
    ext s
    simp only [strata, Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩
  rw [h]
  exact Setoid.isPartition_classes _

/-- The level sets of one unit partition the set of assignments. -/
theorem isPartition_levelSet (H : Null Ω ι 𝒴) (i : ι) :
    Setoid.IsPartition (Set.range (levelSet H i)) := by
  have h : levelSet H i = stratum H {i} := by ext w w'; simp [stratum]
  rw [h]
  exact isPartition_strata H {i}

/-- The null hypothesis is sharp for the focal units and the assignments in one stratum. -/
theorem isSharp_stratum (H : Null Ω ι 𝒴) (F : Set ι) (w₀ : Ω) :
    IsSharp H F (stratum H F w₀) := by
  intro w hw Y hY Y' hY' h w' hw' i hi
  have h1 := mem_stratum.1 hw i hi
  have h2 := mem_stratum.1 hw' i hi
  rw [h2 Y hY, h2 Y' hY', ← h1 Y hY, ← h1 Y' hY', h i hi]

/-! ### Hypotheses that make outcomes invariant -/

/-- The hypothesis that `Y_i(w) = Y_i(w')` whenever `R i w w'`. -/
def invariant (𝒴 : Type*) (R : ι → Ω → Ω → Prop) : Null Ω ι 𝒴 :=
  {Y | ∀ i w w', R i w w' → Y w i = Y w' i}

/-- If the relations are equivalences and there are two outcome values, the level sets of
`invariant 𝒴 R` are the equivalence classes. -/
theorem levelSet_invariant [Nontrivial 𝒴] {R : ι → Ω → Ω → Prop} (hR : ∀ i, Equivalence (R i))
    (i : ι) (w : Ω) : levelSet (invariant 𝒴 R) i w = {w' | R i w' w} := by
  classical
  refine Set.Subset.antisymm (fun w' h ↦ ?_) fun w' h Y hY ↦ hY i w' w h
  obtain ⟨a, b, hab⟩ := exists_pair_ne 𝒴
  by_contra hn
  have hY : (fun u j ↦ if R j u w then a else b) ∈ invariant 𝒴 R := by
    intro j u v huv
    have : R j u w ↔ R j v w :=
      ⟨fun h ↦ (hR j).trans ((hR j).symm huv) h, fun h ↦ (hR j).trans huv h⟩
    simp only [this]
  have := h _ hY
  simp only [Set.mem_ofPred_eq] at hn
  simp only [hn, (hR i).refl w, ite_true, ite_false] at this
  exact hab this.symm

/-- The strata of an invariance hypothesis. -/
theorem stratum_invariant [Nontrivial 𝒴] {R : ι → Ω → Ω → Prop} (hR : ∀ i, Equivalence (R i))
    (F : Set ι) (w : Ω) : stratum (invariant 𝒴 R) F w = {w' | ∀ i ∈ F, R i w' w} := by
  ext w'
  simp [stratum, levelSet_invariant hR]

/-- Without restrictions the level sets are singletons. -/
theorem levelSet_univ [Nontrivial 𝒴] (i : ι) (w : Ω) :
    levelSet (Set.univ : Null Ω ι 𝒴) i w = {w} := by
  have h : (Set.univ : Null Ω ι 𝒴) = invariant 𝒴 fun _ ↦ Eq :=
    (Set.eq_univ_of_forall fun Y _ _ _ h ↦ h ▸ rfl).symm
  rw [h, levelSet_invariant fun _ ↦ eq_equivalence]
  rfl

/-! ### The artificial experiment -/

section Artificial

variable [Fintype Ω]

/-- The probability that the assignment is in `A`. -/
noncomputable def prob (D : FiniteDesign Ω) (A : Set Ω) : ℝ := by
  classical exact ∑ w with w ∈ A, D.p w

/-- The assignment mechanism `p'` of the artificial experiment given the stratum `A`. -/
noncomputable def artificialMass (D : FiniteDesign Ω) (A : Set Ω) (w : Ω) : ℝ := by
  classical exact if w ∈ A then D.p w / prob D A else 0

/-- Drawing the stratum and then the assignment by `p'` gives the original mechanism. -/
theorem sum_mul_artificialMass (D : FiniteDesign Ω) (A : Set Ω) {w : Ω} (hw : w ∈ A) :
    prob D A * artificialMass D A w = D.p w := by
  classical
  simp only [artificialMass, ite_eq_left hw, prob]
  by_cases h0 : ∑ w' with w' ∈ A, D.p w' = 0
  · have := (sum_eq_zero_iff_of_nonneg fun u _ ↦ D.p_nonneg u).1 h0 w
      (mem_filter.2 ⟨mem_univ w, hw⟩)
    rw [h0, this, zero_mul]
  · exact mul_div_cancel₀ _ h0

/-- On a stratum of positive probability `p'` is a probability mass function. -/
theorem sum_artificialMass (D : FiniteDesign Ω) (A : Set Ω)
    (hA : prob D A ≠ 0) :
    ∑ w, artificialMass D A w = 1 := by
  classical
  simp only [artificialMass]
  rw [← sum_filter, ← sum_div]
  exact div_self hA

/-- The p-value computed from the observed assignment `w` and the observed outcomes `y` of the
focal units: the probability under `p'` that `|T(y, w')|` is at least `|T(y, w)|`. -/
noncomputable def artificialPval (D : FiniteDesign Ω) (H : Null Ω ι 𝒴) (F : Set ι)
    (T : (F → 𝒴) → Ω → ℝ) (y : F → 𝒴) (w : Ω) : ℝ := by
  classical
  exact ∑ w' with |T y w| ≤ |T y w'|, artificialMass D (stratum H F w) w'

/-- Under the null hypothesis the imputed p-value is the conditional p-value of the statistic
given the stratum. -/
theorem artificialPval_eq_condPval (D : FiniteDesign Ω) {H : Null Ω ι 𝒴} (F : Set ι)
    (T : (F → 𝒴) → Ω → ℝ) {Y : Ω → ι → 𝒴} (hY : Y ∈ H) (w : Ω) :
    artificialPval D H F T (fun i ↦ Y w i) w =
      condPval D (stratum H F) (fun u ↦ |T (fun i ↦ Y u i) u|) w := by
  classical
  unfold artificialPval condPval fiberProb artificialMass prob
  simp only [stratum_eq_iff]
  rw [← sum_filter, filter_filter, sum_div]
  refine sum_congr (filter_congr fun u _ ↦ ?_) fun _ _ ↦ rfl
  rw [and_comm]
  refine and_congr_right fun hu ↦ ?_
  have : (fun i : F ↦ Y u i) = fun i : F ↦ Y w i :=
    funext fun i ↦ mem_stratum.1 hu i i.2 Y hY
  rw [this]

/-- **Validity given the stratum** (Section 4). -/
theorem artificialPval_valid_stratum (D : FiniteDesign Ω) {H : Null Ω ι 𝒴} (F : Set ι)
    (T : (F → 𝒴) → Ω → ℝ) {Y : Ω → ι → 𝒴} (hY : Y ∈ H) {α : ℝ} (hα : 0 ≤ α) (w₀ : Ω)
    (h0 : prob D (stratum H F w₀) ≠ 0) :
    (by classical exact ∑ w with artificialPval D H F T (fun i ↦ Y w i) w ≤ α,
      artificialMass D (stratum H F w₀) w) ≤ α := by
  classical
  have h := condPval_valid_fiber D (stratum H F) (fun u ↦ |T (fun i ↦ Y u i) u|) hα
    (stratum H F w₀)
  unfold fiberProb at h
  simp only [stratum_eq_iff, ← artificialPval_eq_condPval D F T hY] at h
  have hpos : 0 < prob D (stratum H F w₀) :=
    lt_of_le_of_ne (sum_nonneg fun w _ ↦ D.p_nonneg w) (Ne.symm h0)
  unfold artificialMass
  rw [← sum_filter, filter_filter, ← sum_div, div_le_iff₀ hpos]
  simpa only [and_comm, prob] using h

/-- **Validity over the original experiment** (Section 4). -/
theorem artificialPval_valid (D : FiniteDesign Ω) {H : Null Ω ι 𝒴} (F : Set ι)
    (T : (F → 𝒴) → Ω → ℝ) {Y : Ω → ι → 𝒴} (hY : Y ∈ H) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact D.Pr fun w ↦ artificialPval D H F T (fun i ↦ Y w i) w ≤ α) ≤ α := by
  simpa only [artificialPval_eq_condPval D F T hY] using
    condPval_valid D (stratum H F) (fun u ↦ |T (fun i ↦ Y u i) u|) hα

end Artificial

end ExperimentLib.AtheyEcklesImbens
