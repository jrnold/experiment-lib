module

public import ExperimentLib.Papers.YuZhaoLiu.Unbiased

/-!
# Neighborhood exclusion (Section 2.3 and Algorithm 1)

Yu, Zhao, and Liu (2026), Section 2.3. The non-overlap condition `M_{T_k} ∩ O_{*,I_k} = ∅`
holds iff the training set avoids the minimal exclusion set
`E^min_{*,k} = {j : M_j ∩ O_{*,i} ≠ ∅ for some i ∈ I_k}`; the exclusion sets of Algorithm 1
contain it. Under Bernoulli randomization disjoint subvectors of `Z` are independent and
positivity holds, so Algorithm 1 satisfies Assumption 2 and is unbiased for every split law.

## Main definitions

* `exclSet` (`E_{*,k}` of Algorithm 1), `necfTrain` (`T_{*,k} = [n] \ E_{*,k}`), `minExcl`
  (`E^min_{*,k}`), `PureOut`.

## Main results

* `nonoverlap_iff`: non-overlap iff `T_k ∩ E^min_{*,k} = ∅`.
* `not_disjoint_dir_iff`, `not_disjoint_gate_iff`, `not_disjoint_ind_iff`,
  `not_disjoint_ind_self_iff`: the minimal exclusion sets unit by unit.
* `minExcl_subset_exclSet`, `necf_nonoverlap`: Algorithm 1 enforces non-overlap.
* `indepBlocks_bern`, `positivity_bern`: Bernoulli randomization gives Assumption 2 from
  non-overlap.
* `necf_assumption2`, `necf_unbiased`: Algorithm 1 satisfies Assumption 2 and is unbiased.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U] (g : InNbhd U) {K : ℕ}

/-! ### Exclusion sets -/

/-- The [exclusion set of Algorithm 1](goal): `E_{dir,k} = ⋃_{i ∈ I_k} ({i} ∪ N_{i,out})` and
`E_{ind,k} = E_{gate,k} = ⋃_{i ∈ I_k} ({i} ∪ Ñ_i)`. -/
def exclSet : Estimand → (U → Fin K) → Fin K → Finset U
  | .dir, s, k => (fold s k).biUnion fun i => insert i (outNbhd g i)
  | .ind, s, k => (fold s k).biUnion fun i => insert i (secondNbhd g i)
  | .gate, s, k => (fold s k).biUnion fun i => insert i (secondNbhd g i)

/-- The [training sets of Algorithm 1](goal): `T_{*,k} = {1, …, n} \ E_{*,k}`. -/
def necfTrain (est : Estimand) (s : U → Fin K) (k : Fin K) : Finset U :=
  univ \ exclSet g est s k

/-- The [minimal exclusion set](goal) `E^min_{*,k} = {j : M_j ∩ O_{*,i} ≠ ∅ for some i ∈ I_k}`. -/
def minExcl (est : Estimand) (s : U → Fin K) (k : Fin K) : Finset U :=
  univ.filter fun j => ∃ i ∈ fold s k, ¬ Disjoint (assignNbhd g j) (wSet g est i)

/-- [`j` is a pure out-neighbor of `i`](goal): an out-neighbor of `i` that is not an
in-neighbor of `i` and shares no in-neighbor with `i`. -/
def PureOut (i j : U) : Prop := i ∈ g.N j ∧ j ∉ g.N i ∧ Disjoint (g.N i) (g.N j)

/-- **Section 2.3.** [Non-overlap `M_T ∩ O_{*,I_k} = ∅` holds iff `T` avoids the minimal
exclusion set](goal), for [any training set](hyp:T). -/
theorem nonoverlap_iff (est : Estimand) (s : U → Fin K) (k : Fin K) (T : Finset U) :
    Disjoint (nbhdUnion g T) (foldSet g est s k) ↔ ∀ j ∈ T, j ∉ minExcl g est s k := by
  simp only [nbhdUnion, foldSet, disjoint_biUnion_left, disjoint_biUnion_right, minExcl,
    mem_filter, mem_univ, true_and, not_exists, not_and, not_not]
  exact ⟨fun h j hj i hi => h i hi j hj, fun h i hi j hj => h j hj i hi⟩

/-- **Section 2.3, any superset suffices.** [If `T` avoids a superset of the minimal exclusion
set, non-overlap holds](goal). -/
theorem nonoverlap_of_superset (est : Estimand) (s : U → Fin K) (k : Fin K) {T E : Finset U}
    (hE : minExcl g est s k ⊆ E) (hT : Disjoint T E) :
    Disjoint (nbhdUnion g T) (foldSet g est s k) :=
  (nonoverlap_iff g est s k T).mpr fun _ hj hm =>
    disjoint_left.mp hT hj (hE hm)

/-- **Section 2.3, direct effect.** [`M_j ∩ {i} ≠ ∅` iff `j` is `i` or an out-neighbor of
`i`](goal). -/
theorem not_disjoint_dir_iff (i j : U) :
    ¬ Disjoint (assignNbhd g j) (wSet g .dir i) ↔ j ∈ insert i (outNbhd g i) := by
  simp only [wSet, disjoint_singleton_right, not_not, assignNbhd, mem_insert, outNbhd,
    mem_filter, mem_univ, true_and]
  tauto

/-- **Section 2.3, GATE.** [`M_j ∩ M_i ≠ ∅` iff `j` is `i` or a second-order neighbor of
`i`](goal). -/
theorem not_disjoint_gate_iff (i j : U) :
    ¬ Disjoint (assignNbhd g j) (wSet g .gate i) ↔ j ∈ insert i (secondNbhd g i) := by
  simp only [wSet, secondNbhd, mem_insert, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr ⟨hji, fun hd => h hd.symm⟩
  · rintro (rfl | ⟨-, h⟩)
    · intro hd
      exact disjoint_left.mp hd (mem_insert_self j _) (mem_insert_self j _)
    · exact fun hd => h hd.symm

/-- **Section 2.3, indirect effect.** For [`j ≠ i`](hyp:hji), [`M_j ∩ N_{i,in} ≠ ∅` iff `j` is
a second-order neighbor of `i` that is not a pure out-neighbor](goal). -/
theorem not_disjoint_ind_iff {i j : U} (hji : j ≠ i) :
    ¬ Disjoint (assignNbhd g j) (wSet g .ind i) ↔ j ∈ secondNbhd g i ∧ ¬ PureOut g i j := by
  simp only [wSet, secondNbhd, PureOut, assignNbhd, mem_filter, mem_univ, true_and,
    not_disjoint_iff, mem_insert]
  constructor
  · rintro ⟨l, hl, hli⟩
    refine ⟨⟨hji, l, Or.inr hli, hl⟩, fun ⟨_, hjN, hd⟩ => ?_⟩
    rcases hl with rfl | hl
    · exact hjN hli
    · exact disjoint_left.mp hd hli hl
  · rintro ⟨⟨-, l, hl1, hl2⟩, hp⟩
    by_cases hj : j ∈ g.N i
    · exact ⟨j, Or.inl rfl, hj⟩
    by_cases hd : Disjoint (g.N i) (g.N j)
    · rcases hl1 with rfl | hl1
      · rcases hl2 with hl2 | hl2
        · exact absurd hl2.symm hji
        · exact absurd ⟨hl2, hj, hd⟩ hp
      · rcases hl2 with rfl | hl2
        · exact absurd hl1 hj
        · exact absurd (disjoint_left.mp hd hl1) (not_not.mpr hl2)
    · obtain ⟨m, hm1, hm2⟩ := not_disjoint_iff.mp hd
      exact ⟨m, Or.inr hm2, hm1⟩

omit [Fintype U] in
/-- **Section 2.3, indirect effect, the evaluation unit itself.** [`i` is in its own minimal
exclusion set iff it has an in-neighbor](goal); training sets exclude it anyway. -/
theorem not_disjoint_ind_self_iff (i : U) :
    ¬ Disjoint (assignNbhd g i) (wSet g .ind i) ↔ (g.N i).Nonempty := by
  simp only [wSet, assignNbhd, not_disjoint_iff, mem_insert]
  constructor
  · rintro ⟨l, -, hl⟩; exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩; exact ⟨l, Or.inr hl, hl⟩

/-- [The exclusion sets of Algorithm 1 contain the minimal exclusion sets](goal). -/
theorem minExcl_subset_exclSet (est : Estimand) (s : U → Fin K) (k : Fin K) :
    minExcl g est s k ⊆ exclSet g est s k := by
  intro j hj
  obtain ⟨i, hi, h⟩ := (mem_filter.mp hj).2
  have hgate : ¬ Disjoint (assignNbhd g j) (wSet g .gate i) → j ∈ insert i (secondNbhd g i) :=
    (not_disjoint_gate_iff g i j).mp
  cases est with
  | dir => exact mem_biUnion.mpr ⟨i, hi, (not_disjoint_dir_iff g i j).mp h⟩
  | ind =>
    refine mem_biUnion.mpr ⟨i, hi, hgate fun hd => h ?_⟩
    exact hd.mono_right (subset_insert i (g.N i))
  | gate => exact mem_biUnion.mpr ⟨i, hi, hgate h⟩

/-- **Algorithm 1 enforces non-overlap**: [`M_{T_{*,k}} ∩ O_{*,I_k} = ∅`](goal). -/
theorem necf_nonoverlap (est : Estimand) (s : U → Fin K) (k : Fin K) :
    Disjoint (nbhdUnion g (necfTrain g est s k)) (foldSet g est s k) :=
  nonoverlap_of_superset g est s k (minExcl_subset_exclSet g est s k) sdiff_disjoint

/-! ### Bernoulli randomization -/

section Bernoulli

variable (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)

/-- Under [Bernoulli randomization](hyp:r), [disjoint subvectors of `Z` are
independent](goal). -/
theorem indepBlocks_bern {S T : Finset U} (hST : Disjoint S T) :
    IndepBlocks (bernUniform U r hr0.le hr1.le) S T := fun _ _ hF hG =>
  E_mul_of_disjoint (α := fun _ => Bool) (fun _ => coinDesign r hr0.le hr1.le) hST hF hG

/-- [An event that contains an outcome of positive mass has positive probability](goal). -/
theorem Pr_pos_of_mem {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop)
    [DecidablePred A] {z0 : Ω} (hz0 : A z0) (hp : 0 < D.p z0) : 0 < D.Pr A := by
  have hle : D.p z0 * FiniteDesign.ind A z0 ≤ D.E (FiniteDesign.ind A) :=
    single_le_sum (f := fun z => D.p z * FiniteDesign.ind A z)
      (fun z _ => mul_nonneg (D.p_nonneg z) (by unfold FiniteDesign.ind; split_ifs <;> norm_num))
      (mem_univ z0)
  have h1 : FiniteDesign.ind A z0 = 1 := by simp [FiniteDesign.ind, hz0]
  rw [h1, mul_one] at hle
  exact lt_of_lt_of_le hp hle

/-- [The constant assignment `b` has positive Bernoulli mass](goal) when `0 < r < 1`. -/
theorem bern_p_const_pos (b : Bool) : 0 < (bernUniform U r hr0.le hr1.le).p (fun _ => b) := by
  change 0 < ∏ _i : U, (coinDesign r hr0.le hr1.le).p b
  refine prod_pos fun _ _ => ?_
  cases b
  · exact sub_pos.mpr hr1
  · exact hr0

/-- Under [Bernoulli randomization with `0 < r < 1`](hyp:hr0,hr1), [positivity (Assumption
2(ii)) holds automatically](goal). -/
theorem positivity_bern (est : Estimand) : Positivity g (bernUniform U r hr0.le hr1.le) est := by
  have hT : ∀ j : U, 0 < (bernUniform U r hr0.le hr1.le).Pr (fun z => z j = true) :=
    fun j => Pr_pos_of_mem _ _ (z0 := fun _ => true) rfl (bern_p_const_pos r hr0 hr1 true)
  have hC : ∀ j : U, 0 < (bernUniform U r hr0.le hr1.le).Pr (fun z => z j = false) :=
    fun j => Pr_pos_of_mem _ _ (z0 := fun _ => false) rfl (bern_p_const_pos r hr0 hr1 false)
  cases est with
  | dir => exact fun i => ⟨hT i, hC i⟩
  | ind => exact fun _ j _ => ⟨hT j, hC j⟩
  | gate =>
    exact fun i => ⟨Pr_pos_of_mem _ _ (z0 := fun _ => true) (fun _ _ => rfl)
        (bern_p_const_pos r hr0 hr1 true),
      Pr_pos_of_mem _ _ (z0 := fun _ => false) (fun _ _ => rfl)
        (bern_p_const_pos r hr0 hr1 false)⟩

/-- **Section 2.3: non-overlap is sufficient for Assumption 2** under [Bernoulli
randomization](hyp:r), for [any split law](hyp:Q) and [training sets](hyp:T) that satisfy
[non-overlap](hyp:hT). -/
theorem assumption2_of_nonoverlap (Q : FiniteDesign (U → Fin K))
    (T : (U → Fin K) → Fin K → Finset U) (est : Estimand)
    (hT : ∀ s, Q.p s ≠ 0 → ∀ k, Disjoint (nbhdUnion g (T s k)) (foldSet g est s k)) :
    Assumption2 g (bernUniform U r hr0.le hr1.le) Q T est := by
  refine ⟨fun s hs k F G hF hG => ?_, positivity_bern g r hr0 hr1 est⟩
  exact indepBlocks_bern r hr0 hr1 (hT s hs k).symm F G hF hG

/-- **Algorithm 1 satisfies Assumption 2** under [Bernoulli randomization](hyp:r) for
[every split law](hyp:Q). -/
theorem necf_assumption2 (Q : FiniteDesign (U → Fin K)) (est : Estimand) :
    Assumption2 g (bernUniform U r hr0.le hr1.le) Q (necfTrain g est) est :=
  assumption2_of_nonoverlap g r hr0 hr1 Q _ est fun s _ k => necf_nonoverlap g est s k

/-- **Algorithm 1 is unbiased.** Under [Assumption 1](hyp:hNIA) and [Bernoulli
randomization](hyp:r), for [every split law](hyp:Q) independent of `Z` and [every fitting rule
that uses only the training data of Algorithm 1](hyp:hfit),
[`E(τ̂*^adj) = τ*`](goal) for each `* ∈ {dir, ind, gate}`. -/
theorem necf_unbiased {X : Type*} (Q : FiniteDesign (U → Fin K))
    (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ) (y : U → (U → Bool) → ℝ) (x : U → X)
    (est : Estimand) (hNIA : NIA g y) (hfit : UsesTrainingData g y (necfTrain g est) fhat) :
    jointE Q (bernUniform U r hr0.le hr1.le) (adjEst g (bernUniform U r hr0.le hr1.le) y x fhat est)
      = tau g (bernUniform U r hr0.le hr1.le) y est :=
  adjEst_unbiased g _ Q _ fhat y x est hNIA (necf_assumption2 g r hr0 hr1 Q est) hfit

end Bernoulli

end ExperimentLib.YuZhaoLiu
