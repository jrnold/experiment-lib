module

public import ExperimentLib.Papers.AtheyEcklesImbens.Setup

/-!
# Athey, Eckles, and Imbens (2015): the hypotheses on spillovers

Hypotheses 1 to 8 of arXiv:1506.02084 for a binary treatment, with their level sets and the strata
they give for a set of focal units (Sections 3.2 to 3.4, 5, 6, 7, and 8).

## Main definitions

* `noEffects`, `noSpillovers`, `noSecondOrder`, `noKthOrder`, `noDirect`, `sparse`,
  `noHeterogeneity`, `threshold`: Hypotheses 1 to 8.
* `sparseOwn`, `noHeterogeneityOwn`: Hypotheses 6 and 7 with the own treatment added to the
  condition, which is what the level sets of Sections 7 and 8 describe.
* `buffer`: the units that are not focal and have a focal neighbor.

## Main results

* `noKthOrder_zero`, `noKthOrder_one`, `noKthOrder_two`: Hypothesis 4 contains Hypotheses 1 to 3.
* `isSharp_noEffects`, `not_isSharp_noSpillovers`: sharpness in the original experiment.
* `stratum_noSpillovers`, `stratum_noSecondOrder`: the restricted sets of Sections 5 and 6.
* `levelSet_sparse`, `levelSet_sparseOwn`, `levelSet_sparse_ne`: the level sets of Section 7 are
  those of `sparseOwn`, and are too small for Hypothesis 6 as printed. The same for Section 8.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset

namespace ExperimentLib.AtheyEcklesImbens

variable {ι : Type*} [DecidableEq ι] {𝒴 : Type*}

/-- `d(i, j) < k`. -/
def HopLT (G : Graph ι) (k : ℕ) (i j : ι) : Prop := ∃ r < k, j ∈ G.ball r i

/-- The number of treated neighbors. -/
def treatedNbrs (G : Graph ι) (w : ι → Bool) (i : ι) : ℕ := #{j ∈ G.N i | w j = true}

/-- **Hypothesis 1**: no treatment effects. -/
def noEffects (ι 𝒴 : Type*) : Null (ι → Bool) ι 𝒴 := invariant 𝒴 fun _ _ _ ↦ True

/-- **Hypothesis 2**: no spillovers. -/
def noSpillovers (ι 𝒴 : Type*) : Null (ι → Bool) ι 𝒴 := invariant 𝒴 fun i w w' ↦ w i = w' i

/-- **Hypothesis 3**: no second-order and higher-order spillovers. -/
def noSecondOrder (𝒴 : Type*) (G : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ ∀ j, HopLT G 2 i j → w j = w' j

/-- **Hypothesis 4**: no `k`-th and higher-order spillovers. -/
def noKthOrder (𝒴 : Type*) (G : Graph ι) (k : ℕ) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ ∀ j, HopLT G k i j → w j = w' j

/-- **Hypothesis 5**: no direct effects. The condition is on the units at distance one. -/
def noDirect (𝒴 : Type*) (G : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ ∀ j, HopLT G 2 i j ∧ ¬HopLT G 1 i j → w j = w' j

/-- **Hypothesis 6**, as printed: only the treatments of the neighbors in the first network
matter. -/
def sparse (𝒴 : Type*) (G₁ : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ ∀ j ∈ G₁.N i, w j = w' j

/-- **Hypothesis 7**, as printed: only the number of treated neighbors matters. -/
def noHeterogeneity (𝒴 : Type*) (G : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ treatedNbrs G w i = treatedNbrs G w' i

/-- **Hypothesis 8**, as printed: only the presence of a treated neighbor matters. -/
def threshold (𝒴 : Type*) (G : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ (0 < treatedNbrs G w i ↔ 0 < treatedNbrs G w' i)

/-- Hypothesis 6 with the own treatment allowed to matter. -/
def sparseOwn (𝒴 : Type*) (G₁ : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ w i = w' i ∧ ∀ j ∈ G₁.N i, w j = w' j

/-- Hypothesis 7 with the own treatment allowed to matter. -/
def noHeterogeneityOwn (𝒴 : Type*) (G : Graph ι) : Null (ι → Bool) ι 𝒴 :=
  invariant 𝒴 fun i w w' ↦ w i = w' i ∧ treatedNbrs G w i = treatedNbrs G w' i

/-! ### Distances below one and two -/

lemma not_hopLT_zero (G : Graph ι) (i j : ι) : ¬HopLT G 0 i j := by simp [HopLT]

lemma hopLT_one {G : Graph ι} {i j : ι} : HopLT G 1 i j ↔ j = i := by
  simp [HopLT]

lemma hopLT_two {G : Graph ι} {i j : ι} : HopLT G 2 i j ↔ j = i ∨ j ∈ G.N i := by
  constructor
  · rintro ⟨r, hr, h⟩
    have := G.ball_mono (show r ≤ 1 by omega) i h
    rw [G.ball_one] at this
    simpa [Graph.cnbhd] using this
  · intro h
    refine ⟨1, by omega, ?_⟩
    rw [G.ball_one]
    simpa [Graph.cnbhd] using h

lemma hopLT_two_not_one {G : Graph ι} {i j : ι} :
    HopLT G 2 i j ∧ ¬HopLT G 1 i j ↔ j ∈ G.N i := by
  rw [hopLT_two, hopLT_one]
  refine ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, ?_⟩⟩
  rintro rfl
  exact G.irrefl _ h

/-- Hypothesis 4 with `k = 0` is Hypothesis 1. -/
theorem noKthOrder_zero (G : Graph ι) : noKthOrder 𝒴 G 0 = noEffects ι 𝒴 := by
  simp [noKthOrder, noEffects, not_hopLT_zero]

/-- Hypothesis 4 with `k = 1` is Hypothesis 2. -/
theorem noKthOrder_one (G : Graph ι) : noKthOrder 𝒴 G 1 = noSpillovers ι 𝒴 := by
  simp [noKthOrder, noSpillovers, hopLT_one]

/-- Hypothesis 4 with `k = 2` is Hypothesis 3. -/
theorem noKthOrder_two (G : Graph ι) : noKthOrder 𝒴 G 2 = noSecondOrder 𝒴 G := rfl

/-- Hypothesis 7 implies Hypothesis 3. -/
theorem noHeterogeneity_subset (G : Graph ι) :
    noHeterogeneity 𝒴 G ⊆ noSecondOrder 𝒴 G := by
  intro Y hY i w w' h
  refine hY i w w' (congrArg card (filter_congr fun j hj ↦ ?_))
  rw [h j (hopLT_two.2 (Or.inr hj))]

/-! ### Level sets -/

section LevelSets

variable [Nontrivial 𝒴]

omit [DecidableEq ι] in
theorem levelSet_noEffects (i : ι) (w : ι → Bool) :
    levelSet (noEffects ι 𝒴) i w = Set.univ := by
  rw [noEffects, levelSet_invariant fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩]
  rfl

omit [DecidableEq ι] in
theorem levelSet_noSpillovers (i : ι) (w : ι → Bool) :
    levelSet (noSpillovers ι 𝒴) i w = {w' | w' i = w i} :=
  levelSet_invariant (R := fun (i : ι) (w w' : ι → Bool) ↦ w i = w' i)
    (fun _ ↦ ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩) i w

omit [DecidableEq ι] in
/-- Under no spillovers the level sets of a unit are two in number. -/
theorem ncard_levelSet_noSpillovers (i : ι) :
    (Set.range (levelSet (noSpillovers ι 𝒴) i)).ncard = 2 := by
  have h : Set.range (levelSet (noSpillovers ι 𝒴) i) =
      {{w' | w' i = true}, {w' | w' i = false}} := by
    ext s
    simp only [Set.mem_range, levelSet_noSpillovers, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      cases w i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨fun _ ↦ true, rfl⟩
      · exact ⟨fun _ ↦ false, rfl⟩
  rw [h, Set.ncard_pair]
  intro h
  have : (fun _ ↦ true : ι → Bool) ∈ {w' : ι → Bool | w' i = false} := h ▸ rfl
  simp at this

theorem levelSet_noSecondOrder (G : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (noSecondOrder 𝒴 G) i w = {w' | w' i = w i ∧ ∀ j ∈ G.N i, w' j = w j} := by
  rw [noSecondOrder, levelSet_invariant fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h j hj ↦ (h j hj).symm,
    fun h h' j hj ↦ (h j hj).trans (h' j hj)⟩]
  ext w'
  simp [hopLT_two, or_imp, forall_and]

/-- The level sets of Hypothesis 6 as printed: the own treatment is free. -/
theorem levelSet_sparse (G₁ : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (sparse 𝒴 G₁) i w = {w' | ∀ j ∈ G₁.N i, w' j = w j} :=
  levelSet_invariant (fun _ ↦ ⟨fun _ _ _ ↦ rfl, fun h j hj ↦ (h j hj).symm,
    fun h h' j hj ↦ (h j hj).trans (h' j hj)⟩) i w

/-- The level sets printed in Section 7 are those of `sparseOwn`. -/
theorem levelSet_sparseOwn (G₁ : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (sparseOwn 𝒴 G₁) i w = {w' | w' i = w i ∧ ∀ j ∈ G₁.N i, w' j = w j} :=
  levelSet_invariant (fun _ ↦ ⟨fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩,
    fun h ↦ ⟨h.1.symm, fun j hj ↦ (h.2 j hj).symm⟩,
    fun h h' ↦ ⟨h.1.trans h'.1, fun j hj ↦ (h.2 j hj).trans (h'.2 j hj)⟩⟩) i w

/-- The level sets of Hypothesis 7 as printed: the own treatment is free. -/
theorem levelSet_noHeterogeneity (G : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (noHeterogeneity 𝒴 G) i w = {w' | treatedNbrs G w' i = treatedNbrs G w i} :=
  levelSet_invariant (R := fun i w w' ↦ treatedNbrs G w i = treatedNbrs G w' i)
    (fun _ ↦ ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩) i w

/-- The level sets printed in Section 8 are those of `noHeterogeneityOwn`. -/
theorem levelSet_noHeterogeneityOwn (G : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (noHeterogeneityOwn 𝒴 G) i w =
      {w' | w' i = w i ∧ treatedNbrs G w' i = treatedNbrs G w i} :=
  levelSet_invariant (fun _ ↦ ⟨fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩,
    fun h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩) i w

lemma update_not_mem {G : Graph ι} {i j : ι} (hj : j ∈ G.N i) (w : ι → Bool) (b : Bool) :
    Function.update w i b j = w j :=
  Function.update_of_ne (by rintro rfl; exact G.irrefl _ hj) _ _

/-- Under Hypothesis 6 as printed, the set printed in Section 7 is never the level set. -/
theorem levelSet_sparse_ne (G₁ : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (sparse 𝒴 G₁) i w ≠ {w' | w' i = w i ∧ ∀ j ∈ G₁.N i, w' j = w j} := by
  rw [levelSet_sparse]
  intro h
  have : Function.update w i (!w i) ∈ {w' : ι → Bool | w' i = w i ∧ ∀ j ∈ G₁.N i, w' j = w j} :=
    h ▸ fun j hj ↦ update_not_mem hj w _
  simpa using this.1

/-- Under Hypothesis 7 as printed, the set printed in Section 8 is never the level set. -/
theorem levelSet_noHeterogeneity_ne (G : Graph ι) (i : ι) (w : ι → Bool) :
    levelSet (noHeterogeneity 𝒴 G) i w ≠
      {w' | w' i = w i ∧ treatedNbrs G w' i = treatedNbrs G w i} := by
  rw [levelSet_noHeterogeneity]
  intro h
  have : Function.update w i (!w i) ∈
      {w' : ι → Bool | w' i = w i ∧ treatedNbrs G w' i = treatedNbrs G w i} :=
    h ▸ congrArg card (filter_congr fun j hj ↦ by rw [update_not_mem hj])
  simpa using this.1

end LevelSets

/-- Hypothesis 6 as printed implies the hypothesis that Section 7 tests, so its test is valid. -/
theorem sparse_subset (G₁ : Graph ι) : sparse 𝒴 G₁ ⊆ sparseOwn 𝒴 G₁ :=
  fun _ hY i w w' h ↦ hY i w w' h.2

/-- Hypothesis 7 as printed implies the hypothesis that Section 8 tests. -/
theorem noHeterogeneity_subset_own (G : Graph ι) :
    noHeterogeneity 𝒴 G ⊆ noHeterogeneityOwn 𝒴 G :=
  fun _ hY i w w' h ↦ hY i w w' h.2

/-! ### Sharpness in the original experiment -/

omit [DecidableEq ι] in
/-- Hypothesis 1 is sharp. -/
theorem isSharp_noEffects : IsSharp (noEffects ι 𝒴) Set.univ Set.univ := by
  intro w _ Y hY Y' hY' h w' _ i hi
  rw [hY i w' w trivial, hY' i w' w trivial, h i hi]

omit [DecidableEq ι] in
/-- Hypothesis 2 is not sharp. -/
theorem not_isSharp_noSpillovers [Nonempty ι] [Nontrivial 𝒴] :
    ¬IsSharp (noSpillovers ι 𝒴) Set.univ Set.univ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne 𝒴
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  refine hab (h (fun _ ↦ false) trivial (fun _ _ ↦ a) (fun _ _ _ _ ↦ rfl)
    (fun w j ↦ if w j then b else a) (fun j w w' hw ↦ ?_) (fun j _ ↦ ?_) (fun _ ↦ true) trivial i
    trivial)
  · simp [hw]
  · simp

/-! ### Strata -/

section Strata

variable [Nontrivial 𝒴]

omit [DecidableEq ι] in
/-- Section 5: the restricted set fixes the treatments of the focal units. -/
theorem stratum_noSpillovers (F : Set ι) (w : ι → Bool) :
    stratum (noSpillovers ι 𝒴) F w = {w' | ∀ i ∈ F, w' i = w i} := by
  ext w'
  simp [stratum, levelSet_noSpillovers]

/-- The buffer units: not focal, with a focal neighbor. -/
def buffer (G : Graph ι) (F : Set ι) : Set ι := {i | i ∉ F ∧ ∃ j ∈ G.N i, j ∈ F}

/-- The auxiliary units: not focal, without a focal neighbor. -/
def auxiliary (G : Graph ι) (F : Set ι) : Set ι := {i | i ∉ F ∧ ∀ j ∈ G.N i, j ∉ F}

/-- The focal, buffer, and auxiliary units make up the population. -/
theorem focal_buffer_auxiliary (G : Graph ι) (F : Set ι) :
    (F ∪ buffer G F)ᶜ = auxiliary G F := by
  ext i
  simp only [buffer, auxiliary, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
    not_and, not_exists]
  exact and_congr_right fun h ↦ ⟨fun h' ↦ h' h, fun h' _ ↦ h'⟩

/-- Units outside `F ∪ buffer G F` are the only ones whose treatments vary. -/
lemma forall_focal_iff (G : Graph ι) (F : Set ι) (w w' : ι → Bool) :
    (∀ i ∈ F, w' i = w i ∧ ∀ j ∈ G.N i, w' j = w j) ↔ ∀ i ∈ F ∪ buffer G F, w' i = w i := by
  constructor
  · rintro h i (hi | ⟨_, j, hj, hjF⟩)
    · exact (h i hi).1
    · exact (h j hjF).2 i ((G.symm i j).1 hj)
  · refine fun h i hi ↦ ⟨h i (Or.inl hi), fun j hj ↦ ?_⟩
    by_cases hjF : j ∈ F
    · exact h j (Or.inl hjF)
    · exact h j (Or.inr ⟨hjF, i, (G.symm i j).1 hj, hi⟩)

/-- Section 6: the restricted set fixes the treatments of the focal and the buffer units. -/
theorem stratum_noSecondOrder (G : Graph ι) (F : Set ι) (w : ι → Bool) :
    stratum (noSecondOrder 𝒴 G) F w = {w' | ∀ i ∈ F ∪ buffer G F, w' i = w i} := by
  ext w'
  refine Iff.trans ?_ (forall_focal_iff _ F w w')
  simp [stratum, levelSet_noSecondOrder]

/-- Section 7: the same with the first network, for the hypothesis that allows direct effects. -/
theorem stratum_sparseOwn (G₁ : Graph ι) (F : Set ι) (w : ι → Bool) :
    stratum (sparseOwn 𝒴 G₁) F w = {w' | ∀ i ∈ F ∪ buffer G₁ F, w' i = w i} := by
  ext w'
  refine Iff.trans ?_ (forall_focal_iff _ F w w')
  simp [stratum, levelSet_sparseOwn]

end Strata

end ExperimentLib.AtheyEcklesImbens
