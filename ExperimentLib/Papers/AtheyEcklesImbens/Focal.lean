module

public import ExperimentLib.Papers.AtheyEcklesImbens.Statistics

/-!
# Athey, Eckles, and Imbens (2015): choosing the focal units

Sections 5.4 and 6.2 of arXiv:1506.02084: `ε`-nets, and the change in the number of focal-auxiliary
edges when a unit is added to the focal units.

## Main definitions

* `IsNet G k S`: Definition 4, an `ε`-net with `ε = k`.
* `edges G F`: the number of pairs of a focal unit and an auxiliary neighbor.
* `gain G F i`: `K_{A,i} - K_{F,i}`.
* `edges₂ G F`: the number of pairs of a focal unit and an auxiliary unit at distance two.
* `Step G F i`: `i` has the largest value of `gain / degree`, and it is positive.

## Main results

* `IsNet.indep`, `MaxIndep.isNet`: 2-nets are independent, and maximal independent sets are
  2-nets. `isNet_not_maximal`: a 2-net need not be maximal.
* `edges_insert`, `edges₂_insert`: the two gain formulas.
* `greedy_prefix`: the greedy rule first picks a maximal independent set.
* `maxIndep_of_seeds`: the algorithm of Section 5.4.2 gives a maximal independent set.
* `isNet_dyads`, `edges_dyads`: with dyads, both criteria choose one unit of each dyad.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset

namespace ExperimentLib.AtheyEcklesImbens

variable {ι : Type*} [DecidableEq ι]

/-- **Definition 4**: the units of `S` are at distance at least `k` from each other, and every unit
is within distance `k` of one of them. -/
def IsNet (G : Graph ι) (k : ℕ) (S : Set ι) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬HopLT G k i j) ∧ ∀ j, ∃ i ∈ S, j ∈ G.ball k i

/-- No two units of `S` are neighbors. -/
def Indep (G : Graph ι) (S : Set ι) : Prop := ∀ i ∈ S, ∀ j ∈ S, j ∉ G.N i

/-- `S` is independent, and every unit outside `S` has a neighbor in `S`. -/
def MaxIndep (G : Graph ι) (S : Set ι) : Prop := Indep G S ∧ ∀ j ∉ S, ∃ i ∈ S, j ∈ G.N i

/-- A 2-net is an independent set. -/
theorem IsNet.indep {G : Graph ι} {S : Set ι} (h : IsNet G 2 S) : Indep G S := by
  intro i hi j hj hij
  exact h.1 i hi j hj (by rintro rfl; exact G.irrefl _ hij) (hopLT_two.2 (Or.inr hij))

/-- A maximal independent set is a 2-net. -/
theorem MaxIndep.isNet {G : Graph ι} {S : Set ι} (h : MaxIndep G S) : IsNet G 2 S := by
  refine ⟨fun i hi j hj hij hlt ↦ ?_, fun j ↦ ?_⟩
  · exact (hopLT_two.1 hlt).elim (fun h' ↦ hij h'.symm) (h.1 i hi j hj)
  · by_cases hj : j ∈ S
    · exact ⟨j, hj, G.mem_ball_self 2 j⟩
    · obtain ⟨i, hi, hij⟩ := h.2 j hj
      refine ⟨i, hi, G.ball_subset_succ 1 i ?_⟩
      rw [G.ball_one]
      simpa [Graph.cnbhd] using Or.inr hij

/-- One step of the algorithm of Section 5.4.2: a new seed that is neither focal nor a neighbor of
a focal unit. -/
def Seed (G : Graph ι) (F : Finset ι) (i : ι) : Prop := i ∉ F ∧ ∀ j ∈ F, i ∉ G.N j

/-- **Section 5.4.2**: any run of the algorithm that adds seeds until none is left gives a maximal
independent set, so a 2-net. -/
theorem maxIndep_of_seeds {G : Graph ι} {n : ℕ} {F : ℕ → Finset ι} (h0 : F 0 = ∅)
    (hstep : ∀ m < n, ∃ i, Seed G (F m) i ∧ F (m + 1) = insert i (F m))
    (hstop : ∀ i, ¬Seed G (F n) i) : MaxIndep G (F n) := by
  have hind : ∀ m ≤ n, Indep G (F m) := by
    intro m
    induction m with
    | zero => intro _ i hi; simp [h0] at hi
    | succ m ih =>
      intro hm
      obtain ⟨i, hi, hF⟩ := hstep m (by omega)
      rw [hF]
      intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact G.irrefl _ hab
      · exact hi.2 b hb ((G.symm a b).1 hab)
      · exact hi.2 a ha hab
      · exact ih (by omega) a ha b hb hab
  refine ⟨hind n le_rfl, fun j hj ↦ ?_⟩
  have h := hstop j
  simp only [Seed, not_and, not_forall, not_not] at h
  obtain ⟨i, hi, hij⟩ := h hj
  exact ⟨i, hi, hij⟩

/-- The path `0 - 1 - 2`. -/
def path3 : Graph (Fin 3) where
  N := ![{1}, {0, 2}, {1}]
  symm := by decide
  irrefl := by decide

/-- A 2-net that is not a maximal independent set: one end of a path of three units. -/
theorem isNet_not_maximal : IsNet path3 2 {0} ∧ ¬MaxIndep path3 {0} := by
  refine ⟨⟨fun i hi j hj hij ↦ ?_, fun j ↦ ⟨0, rfl, ?_⟩⟩, fun h ↦ ?_⟩
  · exact absurd (hi.trans hj.symm) hij
  · revert j; decide
  · obtain ⟨i, hi, h2⟩ := h.2 2 (by simp)
    rw [Set.mem_singleton_iff] at hi
    subst hi
    exact absurd h2 (by decide)

/-! ### First-order gains -/

/-- The number `N(F, G)` of focal-auxiliary edges. -/
def edges (G : Graph ι) (F : Finset ι) : ℤ := ∑ i ∈ F, (#(G.N i \ F) : ℤ)

/-- `K_{A,i} - K_{F,i}`: auxiliary neighbors minus focal neighbors. -/
def gain (G : Graph ι) (F : Finset ι) (i : ι) : ℤ := #(G.N i \ F) - #(G.N i ∩ F)

/-- Adding the auxiliary unit `i` to the focal units changes the number of focal-auxiliary edges by
`K_{A,i} - K_{F,i}`. -/
theorem edges_insert (G : Graph ι) {F : Finset ι} {i : ι} (hi : i ∉ F) :
    edges G (insert i F) - edges G F = gain G F i := by
  have h1 : G.N i \ insert i F = G.N i \ F := by
    ext j
    simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by rintro rfl; exact G.irrefl _ h.1, h.2⟩⟩
  have h2 : ∀ k ∈ F, (#(G.N k \ insert i F) : ℤ) = #(G.N k \ F) - if i ∈ G.N k then 1 else 0 := by
    intro k _
    rw [sdiff_insert]
    split_ifs with h
    · rw [card_erase_of_mem (mem_sdiff.2 ⟨h, hi⟩), Nat.cast_sub, Nat.cast_one]
      exact card_pos.2 ⟨i, mem_sdiff.2 ⟨h, hi⟩⟩
    · rw [erase_eq_of_notMem fun h' ↦ h (mem_sdiff.1 h').1, sub_zero]
  have h3 : ∑ k ∈ F, (if i ∈ G.N k then (1 : ℤ) else 0) = #(G.N i ∩ F) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext k
    rw [mem_filter, mem_inter, G.symm i k]
    exact and_comm
  rw [edges, sum_insert hi, h1, sum_congr rfl h2, sum_sub_distrib, h3, edges, gain]
  ring

/-- `δ_{N,i}`: the gain divided by the number of neighbors. -/
def relGain (G : Graph ι) (F : Finset ι) (i : ι) : ℚ := gain G F i / #(G.N i)

/-- In regular graphs `Δ` and `δ` order the units in the same way. -/
theorem relGain_le_relGain_iff {G : Graph ι} {F : Finset ι} {i j : ι} (h : #(G.N i) = #(G.N j))
    (hi : (G.N i).Nonempty) : relGain G F i ≤ relGain G F j ↔ gain G F i ≤ gain G F j := by
  have : (0 : ℚ) < #(G.N j) := by exact_mod_cast h ▸ hi.card_pos
  rw [relGain, relGain, h, div_le_div_iff_of_pos_right this, Int.cast_le]

/-- One step of the greedy rule: add a unit with a neighbor, the largest `δ_{N,i}` among such
auxiliary units, and `δ_{N,i} > 0`. -/
def Step (G : Graph ι) (F : Finset ι) (i : ι) : Prop :=
  i ∉ F ∧ (G.N i).Nonempty ∧ 0 < relGain G F i ∧
    ∀ j ∉ F, (G.N j).Nonempty → relGain G F j ≤ relGain G F i

lemma relGain_le_one (G : Graph ι) (F : Finset ι) (i : ι) : relGain G F i ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h : #(G.N i \ F) ≤ #(G.N i) := card_le_card sdiff_subset
  have : gain G F i ≤ #(G.N i) := by unfold gain; omega
  exact_mod_cast this

/-- The relative gain is one exactly when no neighbor is focal. -/
lemma relGain_eq_one {G : Graph ι} {F : Finset ι} {i : ι} (h : (G.N i).Nonempty) :
    relGain G F i = 1 ↔ Disjoint (G.N i) F := by
  have hp : (#(G.N i) : ℚ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have hc := card_sdiff_add_card_inter (G.N i) F
  rw [relGain, div_eq_one_iff_eq hp, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  constructor
  · intro h'
    have : gain G F i = #(G.N i) := by exact_mod_cast h'
    unfold gain at this
    omega
  · intro h'
    have : gain G F i = #(G.N i) := by unfold gain; omega
    exact_mod_cast this

/-- While the focal units are independent and some auxiliary unit with neighbors has no focal
neighbor, the greedy rule adds a unit without focal neighbors, so the focal units stay
independent. -/
theorem Step.indep {G : Graph ι} {F : Finset ι} {i : ι} (h : Step G F i) (hF : Indep G F)
    (hex : ∃ j ∉ F, (G.N j).Nonempty ∧ Disjoint (G.N j) F) : Indep G (insert i F : Finset ι) := by
  obtain ⟨j, hj, hne, hd⟩ := hex
  have h1 : relGain G F i = 1 := le_antisymm (relGain_le_one G F i)
    ((relGain_eq_one hne).2 hd ▸ h.2.2.2 j hj hne)
  have hdi := (relGain_eq_one h.2.1).1 h1
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact G.irrefl _ hab
  · exact disjoint_left.1 hdi hab hb
  · exact disjoint_left.1 hdi ((G.symm a b).1 hab) ha
  · exact hF a ha b hb hab

/-- When no such unit is left, an independent set of focal units is a 2-net of the units that have
neighbors: every one of them outside `F` has a focal neighbor. -/
theorem covers_of_no_free {G : Graph ι} {F : Finset ι}
    (h : ¬∃ j ∉ F, (G.N j).Nonempty ∧ Disjoint (G.N j) F) {j : ι} (hj : j ∉ F)
    (hne : (G.N j).Nonempty) : ∃ i ∈ F, j ∈ G.N i := by
  push Not at h
  obtain ⟨i, hi, hiF⟩ := not_disjoint_iff.1 (h j hj hne)
  exact ⟨i, hiF, (G.symm j i).1 hi⟩

/-- **The greedy rule passes through a 2-net** (Section 5.4.3). For a finite population in which
every unit has a neighbor, any run of the greedy rule that starts from the empty set and stops when
no unit has a positive gain has an initial segment whose units form a maximal independent set. -/
theorem greedy_prefix [Fintype ι] {G : Graph ι} (hne : ∀ i, (G.N i).Nonempty)
    {n : ℕ} {F : ℕ → Finset ι} (h0 : F 0 = ∅)
    (hstep : ∀ m < n, ∃ i, Step G (F m) i ∧ F (m + 1) = insert i (F m))
    (hstop : ∀ i ∉ F n, relGain G (F n) i ≤ 0) : ∃ m ≤ n, MaxIndep G (F m) ∧ F m ⊆ F n := by
  classical
  have hmono : ∀ m ≤ n, F m ⊆ F n := by
    intro m hm
    induction hk : n - m generalizing m with
    | zero => rw [show m = n by omega]
    | succ k ih =>
      obtain ⟨i, _, hi⟩ := hstep m (by omega)
      exact ((subset_insert i (F m)).trans_eq hi.symm).trans (ih (m + 1) (by omega) (by omega))
  let free : ℕ → Prop := fun m ↦ ∃ j ∉ F m, (G.N j).Nonempty ∧ Disjoint (G.N j) (F m)
  have hn : ¬free n := by
    rintro ⟨j, hj, hj', hd⟩
    have := hstop j hj
    rw [(relGain_eq_one hj').2 hd] at this
    norm_num at this
  have hex : ∃ m, ¬free m := ⟨n, hn⟩
  have hle : Nat.find hex ≤ n := Nat.find_min' hex hn
  have hind : ∀ m ≤ Nat.find hex, Indep G (F m) := by
    intro m
    induction m with
    | zero => intro _ i hi; simp [h0] at hi
    | succ m ih =>
      intro hm
      obtain ⟨i, hi, hF⟩ := hstep m (by omega)
      rw [hF]
      exact hi.indep (ih (by omega)) (not_not.1 (Nat.find_min hex (show m < _ by omega)))
  exact ⟨_, hle, ⟨hind _ le_rfl, fun j hj ↦ covers_of_no_free (Nat.find_spec hex) hj (hne j)⟩,
    hmono _ hle⟩

/-! ### Dyads -/

/-- In a network of dyads, a maximal independent set has one unit of each dyad. -/
theorem maxIndep_dyads {G : Graph ι} {ℓ : ι → ι} (hG : ∀ i, G.N i = {ℓ i}) (F : Finset ι) :
    MaxIndep G F ↔ IsDyads G F ℓ := by
  have hs : ∀ i, ℓ (ℓ i) = i := fun i ↦ by
    have : i ∈ G.N (ℓ i) := (G.symm i (ℓ i)).1 (by simp [hG])
    simpa [hG, eq_comm] using this
  constructor
  · refine fun h ↦ ⟨hG, fun i ↦ ⟨fun hi hl ↦ h.1 i hi (ℓ i) hl (by simp [hG]), fun hl ↦ ?_⟩⟩
    obtain ⟨j, hj, hij⟩ := h.2 (ℓ i) (by simpa using hl)
    rw [hG, mem_singleton] at hij
    rw [← hs i, hij, hs j]
    exact hj
  · refine fun h ↦ ⟨fun i hi j hj hij ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hG, mem_singleton] at hij
      exact (h.focal i).1 hi (hij ▸ hj)
    · refine ⟨ℓ j, ?_, by rw [hG, hs]; exact mem_singleton_self _⟩
      by_contra h'
      exact hj ((h.focal j).2 h')

/-- In a network of dyads a 2-net has one unit of each dyad. -/
theorem isNet_dyads {G : Graph ι} {ℓ : ι → ι} (hG : ∀ i, G.N i = {ℓ i}) (F : Finset ι) :
    IsNet G 2 (F : Set ι) ↔ IsDyads G F ℓ := by
  rw [← maxIndep_dyads hG]
  refine ⟨fun h ↦ ⟨h.indep, fun j hj ↦ ?_⟩, MaxIndep.isNet⟩
  have hs : ∀ i, ℓ (ℓ i) = i := fun i ↦ by
    have : i ∈ G.N (ℓ i) := (G.symm i (ℓ i)).1 (by simp [hG])
    simpa [hG, eq_comm] using this
  obtain ⟨i, hi, hij⟩ := h.2 j
  refine ⟨i, hi, ?_⟩
  have h2 : G.ball 2 i ⊆ {i, ℓ i} := by
    intro k hk
    rw [G.mem_ball_succ, G.ball_one] at hk
    simp only [Graph.cnbhd, mem_insert, hG, mem_singleton] at hk
    obtain ⟨a, ha, hk⟩ := hk
    rw [mem_insert, mem_singleton]
    rcases ha with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [hs]
  have h3 := h2 hij
  rw [mem_insert, mem_singleton] at h3
  rcases h3 with rfl | rfl
  · exact absurd hi hj
  · rw [hG]; exact mem_singleton_self _

/-- In a network of dyads the number of focal-auxiliary edges is the number of dyads with one focal
unit. It is largest exactly when every dyad has one focal unit. -/
theorem edges_dyads [Fintype ι] {G : Graph ι} {ℓ : ι → ι} (hG : ∀ i, G.N i = {ℓ i})
    (F : Finset ι) : 2 * edges G F ≤ Fintype.card ι ∧
      (2 * edges G F = Fintype.card ι ↔ IsDyads G F ℓ) := by
  have hs : ∀ i, ℓ (ℓ i) = i := fun i ↦ by
    have : i ∈ G.N (ℓ i) := (G.symm i (ℓ i)).1 (by simp [hG])
    simpa [hG, eq_comm] using this
  have h1 : edges G F = #{i | i ∈ F ∧ ℓ i ∉ F} := by
    rw [edges, card_eq_sum_ones, sum_filter, Nat.cast_sum]
    rw [← sum_subset (subset_univ F) fun i _ hi ↦ by simp [hi]]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hG]
    by_cases h : ℓ i ∈ F
    · simp [h, sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 h)]
    · simp [h, hi, Finset.sdiff_eq_self_iff_disjoint.2 (disjoint_singleton_left.2 h)]
  have h2 : #{i | i ∈ F ∧ ℓ i ∉ F} = #{i | i ∉ F ∧ ℓ i ∈ F} :=
    card_nbij' ℓ ℓ (fun i hi ↦ by simpa [hs, and_comm] using hi)
      (fun i hi ↦ by simpa [hs, and_comm] using hi) (fun i _ ↦ hs i) fun i _ ↦ hs i
  have h3 : (2 : ℤ) * edges G F = #{i | i ∈ F ↔ ℓ i ∉ F} := by
    have : univ.filter (fun i ↦ i ∈ F ↔ ℓ i ∉ F) =
        univ.filter (fun i ↦ i ∈ F ∧ ℓ i ∉ F) ∪ univ.filter fun i ↦ i ∉ F ∧ ℓ i ∈ F := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      tauto
    rw [this, card_union_of_disjoint, ← h2, h1]
    · push_cast; ring
    · exact disjoint_filter.2 fun i _ h h' ↦ h'.1 h.1
  rw [h3]
  refine ⟨by exact_mod_cast card_le_univ _, ?_⟩
  rw [Nat.cast_inj, card_eq_iff_eq_univ, filter_eq_self]
  exact ⟨fun h ↦ ⟨hG, fun i ↦ h i (mem_univ i)⟩, fun h i _ ↦ h.focal i⟩

/-! ### Second-order gains -/

/-- `H_{ij}`: `j` is a neighbor of a neighbor of `i`, and neither `i` nor a neighbor of `i`. -/
def nbrs₂ (G : Graph ι) (i : ι) : Finset ι := ((G.N i).biUnion G.N \ G.N i).erase i

/-- `A_j`: `j` is not focal and has no focal neighbor. -/
def IsAux (G : Graph ι) (F : Finset ι) (j : ι) : Prop := j ∉ F ∧ Disjoint (G.N j) F

instance (G : Graph ι) (F : Finset ι) (j : ι) : Decidable (IsAux G F j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The number of pairs of a focal and an auxiliary unit that are neighbors of neighbors. -/
def edges₂ (G : Graph ι) (F : Finset ι) : ℤ := ∑ k ∈ F, (#{j ∈ nbrs₂ G k | IsAux G F j} : ℤ)

lemma nbrs₂_symm (G : Graph ι) (i j : ι) : j ∈ nbrs₂ G i ↔ i ∈ nbrs₂ G j := by
  simp only [nbrs₂, mem_erase, mem_sdiff, mem_biUnion, G.symm i j]
  refine and_congr ne_comm (and_congr ⟨?_, ?_⟩ Iff.rfl) <;>
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, (G.symm _ _).1 h2, (G.symm _ _).1 h1⟩

/-- Adding `i` removes `i` and its neighbors from the auxiliary units. -/
lemma isAux_insert {G : Graph ι} {F : Finset ι} {i j : ι} :
    IsAux G (insert i F) j ↔ IsAux G F j ∧ j ≠ i ∧ j ∉ G.N i := by
  simp only [IsAux, mem_insert, not_or, disjoint_insert_right, G.symm i j]
  tauto

/-- **Section 6.2**: the change in the number of comparisons when `i` is added. -/
theorem edges₂_insert (G : Graph ι) {F : Finset ι} {i : ι} (hi : i ∉ F) :
    edges₂ G (insert i F) - edges₂ G F = #{j ∈ nbrs₂ G i | IsAux G F j} -
      ∑ k ∈ F, (#{j ∈ nbrs₂ G k | IsAux G F j ∧ j ∈ G.N i} : ℤ) -
        if IsAux G F i then (#(nbrs₂ G i ∩ F) : ℤ) else 0 := by
  have h1 : ({j ∈ nbrs₂ G i | IsAux G (insert i F) j}) = {j ∈ nbrs₂ G i | IsAux G F j} := by
    refine filter_congr fun j hj ↦ ?_
    simp only [nbrs₂, mem_erase, mem_sdiff] at hj
    rw [isAux_insert]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hj.1, hj.2.2⟩⟩
  have h2 : ∀ k ∈ F, (#{j ∈ nbrs₂ G k | IsAux G (insert i F) j} : ℤ) =
      #{j ∈ nbrs₂ G k | IsAux G F j} - #{j ∈ nbrs₂ G k | IsAux G F j ∧ j ∈ G.N i} -
        if IsAux G F i ∧ i ∈ nbrs₂ G k then 1 else 0 := by
    intro k _
    have e : (if IsAux G F i ∧ i ∈ nbrs₂ G k then (1 : ℤ) else 0) =
        ∑ j ∈ nbrs₂ G k, if IsAux G F j ∧ j = i then 1 else 0 := by
      by_cases h : IsAux G F i ∧ i ∈ nbrs₂ G k
      · rw [ite_eq_left h, sum_eq_single i (fun j _ hj ↦ by simp [hj]) fun h' ↦ absurd h.2 h']
        simp [h.1]
      · rw [ite_eq_right h, eq_comm]
        refine sum_eq_zero fun j hj ↦ ite_eq_right ?_
        rintro ⟨h', rfl⟩
        exact h ⟨h', hj⟩
    simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    rw [e, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [isAux_insert]
    by_cases ha : IsAux G F j <;> by_cases hji : j = i <;> by_cases hN : j ∈ G.N i <;>
      simp_all [G.irrefl]
  have h3 : ∑ k ∈ F, (if IsAux G F i ∧ i ∈ nbrs₂ G k then (1 : ℤ) else 0) =
      if IsAux G F i then (#(nbrs₂ G i ∩ F) : ℤ) else 0 := by
    by_cases h : IsAux G F i
    · simp only [h, true_and, ite_true, sum_boole]
      congr 2
      ext k
      rw [mem_filter, mem_inter, nbrs₂_symm G k i, and_comm]
    · simp [h]
  rw [edges₂, sum_insert hi, h1, sum_congr rfl h2, sum_sub_distrib, sum_sub_distrib, h3, edges₂]
  ring

end ExperimentLib.AtheyEcklesImbens
