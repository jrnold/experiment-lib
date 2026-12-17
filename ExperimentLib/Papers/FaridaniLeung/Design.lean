/-
Faridani & Leung, "Designing Spatial Treatments" (arXiv 2609.08335 v1): the design, conditional on
the proto-sites, and the infeasible estimator `θ̂*`.

Everything here is conditional on the proto-sites `𝒳ₙ`: their positions are a map `X : ι → E`
into a pseudometric space, and the design draws the marks and the coins. Only the order of the
i.i.d. uniform marks matters (ties have probability zero), so the marks are a uniformly random
ranking (`rankDesign`); the lowest mark is the top of the ranking. The coins are i.i.d.
Bernoulli(p), independent of the marks (`flDesign`).

* `IsPotential`: Matérn type II thinning. Site `i` is a potential site (`i ∈ ℳ_r`) iff it is the
  top of its ball `B(Xᵢ, r) ∩ 𝒳ₙ` (`nbhd`), of size `Nᵢ` (`nCount`). Two potential sites are more
  than `r` apart (`not_isPotential_pair`).
* `Pr_isPotential`: `ρᵢ = P(i ∈ ℳ_r) = 1/Nᵢ` (§2.3).
* Pair probabilities (Lemma B.3, case `|S| = 2`): `Pr_isPotential_pair_of_le` (zero within `r`),
  `mul_Pr_isPotential_pair` (eq. `Se2`: `NᵢNⱼ P(i, j ∈ ℳ_r) = (Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ)` beyond
  `r`), `mul_Pr_isPotential_pair_le_two` (the bound `≤ 2` of eq. `Se2`) and
  `Pr_isPotential_pair_indep` (independence beyond `2r`). The engine is `Pr_and_top`: being the
  top of a set `B` is independent of any event that swaps within `B` leave unchanged.
* `E_card_potential` (Remark 2): the expected number of potential sites is `∑ᵢ 1/Nᵢ`.
* `E_thetaStar` (§3.1): the infeasible Horvitz–Thompson estimator `θ̂*` is unbiased for
  `n⁻¹ ∑ τ(Xᵢ)`.

Lemma B.3 for every `|S|` is in `Product.lean`, the bias bound in `Bias.lean`, the exact variance
(eq. `s2e`) and the variance estimator in `Variance.lean`. See
`docs/notes/faridani-leung-proof-check.md`.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Core.Design.RandomRanking
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (E_uniformDesign_comp)

namespace ExperimentLib.FaridaniLeung

/-! ### Rankings: peeling off a top -/

section Rank

variable {T : Type*} [Fintype T] [DecidableEq T]

omit [DecidableEq T] in
/-- Precomposing [a ranking](hyp:θ) with [a permutation that maps `S` onto itself](hyp:hS)
[moves the count of elements above `t` to the count above `τ t`](goal). -/
lemma above_precomp_of_mapsTo (θ : Ranking T) {S : Finset T} {τ : Equiv.Perm T}
    (hS : ∀ s, τ s ∈ S ↔ s ∈ S) (t : T) :
    above (precomp τ θ) S t = above θ S (τ t) := by
  unfold above
  refine Finset.card_nbij' τ τ.symm ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hS s).mpr h1, ?_⟩)
    simpa only [precomp_apply] using h2
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hS (τ.symm s)).mp (by simpa using h1), ?_⟩)
    simpa only [precomp_apply, Equiv.apply_symm_apply] using h2
  · intro s _; simp
  · intro s _; simp

omit [Fintype T] in
lemma swap_mem_iff {S : Finset T} {a b : T} (ha : a ∈ S) (hb : b ∈ S) (s : T) :
    Equiv.swap a b s ∈ S ↔ s ∈ S :=
  ⟨fun h => by simpa using swap_mem ha hb h, fun h => swap_mem ha hb h⟩

omit [DecidableEq T] in
lemma above_mono (θ : Ranking T) {S S' : Finset T} (h : S' ⊆ S) (t : T) :
    above θ S' t ≤ above θ S t :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [DecidableEq T] in
/-- Two elements of `S` with nothing above them are equal. -/
lemma eq_of_above_eq_zero (θ : Ranking T) {S : Finset T} {a b : T} (ha : a ∈ S) (hb : b ∈ S)
    (h1 : above θ S a = 0) (h2 : above θ S b = 0) : a = b := by
  unfold above at h1 h2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1 h2
  exact θ.injective (le_antisymm (not_lt.mp (h2 ha)) (not_lt.mp (h1 hb)))

omit [DecidableEq T] in
/-- Every nonempty set has a top. -/
lemma exists_above_eq_zero (θ : Ranking T) {S : Finset T} (hS : S.Nonempty) :
    ∃ t ∈ S, above θ S t = 0 := by
  have : 0 ∈ S.image (above θ S) := by
    rw [image_above]; exact Finset.mem_range.mpr (Finset.card_pos.mpr hS)
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp this
  exact ⟨t, ht, he⟩

/-- **Peeling off a top.** Under [the uniform ranking](goal), if [an event `Φ` is unchanged by
swapping any two elements of `B`](hyp:hΦ), then the event that [`j ∈ B`](hyp:hj) is the top of
`B` is independent of `Φ`: `P(Φ ∧ j tops B) = P(Φ)/|B|`. -/
theorem Pr_and_top (Φ : Ranking T → Prop) [DecidablePred Φ] {B : Finset T}
    (hΦ : ∀ a ∈ B, ∀ b ∈ B, ∀ θ, Φ (precomp (Equiv.swap a b) θ) ↔ Φ θ) {j : T} (hj : j ∈ B) :
    (rankDesign T).Pr (fun θ => Φ θ ∧ above θ B j = 0) = (rankDesign T).Pr Φ / B.card := by
  have hsym : ∀ j' ∈ B, (rankDesign T).Pr (fun θ => Φ θ ∧ above θ B j' = 0)
      = (rankDesign T).Pr (fun θ => Φ θ ∧ above θ B j = 0) := by
    intro j' hj'
    unfold FiniteDesign.Pr rankDesign
    rw [← E_uniformDesign_comp (precomp (Equiv.swap j j'))]
    refine FiniteDesign.E_congr _ fun θ => ?_
    simp only [FiniteDesign.ind, above_precomp_of_mapsTo θ (swap_mem_iff hj hj'),
      Equiv.swap_apply_right, hΦ j hj j' hj' θ]
  have hsum : ∑ j' ∈ B, (rankDesign T).Pr (fun θ => Φ θ ∧ above θ B j' = 0)
      = (rankDesign T).Pr Φ := by
    unfold FiniteDesign.Pr
    rw [← FiniteDesign.E_sum]
    refine FiniteDesign.E_congr _ fun θ => ?_
    have h1 := sum_ind_above θ B (k := 0) (Finset.card_pos.mpr ⟨j, hj⟩)
    by_cases hθ : Φ θ
    · simp only [FiniteDesign.ind, hθ, true_and] at h1 ⊢
      exact h1
    · simp [FiniteDesign.ind, hθ]
  rw [Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul] at hsum
  have hB : (B.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨j, hj⟩).ne'
  field_simp
  linarith

/-- **Nested tops.** Under [the uniform ranking](goal), for [`i ∈ C`](hyp:hi) and [a subset
`B ⊆ C`](hyp:hBC) [not containing `i`](hyp:hiB) with [`j ∈ B`](hyp:hj), the probability that `i`
tops `C` and `j` tops `B` is `1/(|C|·|B|)`. -/
theorem Pr_top_top {C B : Finset T} {i j : T} (hi : i ∈ C) (hBC : B ⊆ C) (hiB : i ∉ B)
    (hj : j ∈ B) :
    (rankDesign T).Pr (fun θ => above θ C i = 0 ∧ above θ B j = 0)
      = 1 / ((C.card : ℝ) * B.card) := by
  have hΦ : ∀ a ∈ B, ∀ b ∈ B, ∀ θ, above (precomp (Equiv.swap a b) θ) C i = 0
      ↔ above θ C i = 0 := by
    intro a ha b hb θ
    rw [above_precomp_of_mapsTo θ (swap_mem_iff (hBC ha) (hBC hb)),
      Equiv.swap_apply_of_ne_of_ne (fun h : i = a => hiB (h ▸ ha))
        (fun h : i = b => hiB (h ▸ hb))]
  rw [Pr_and_top (fun θ => above θ C i = 0) hΦ hj,
    Pr_above C hi (Finset.card_pos.mpr ⟨i, hi⟩)]
  rw [div_div]

end Rank

/-! ### Matérn type II thinning -/

section Matern

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]

/-- The [proto-sites within distance `r`](goal) of [proto-site `i`](hyp:i), for [positions
`X`](hyp:X) and [a radius](hyp:r): `B(Xᵢ, r) ∩ 𝒳ₙ`, `i` included when `r ≥ 0`. -/
noncomputable def nbhd (X : ι → E) (r : ℝ) (i : ι) : Finset ι :=
  univ.filter fun j => dist (X i) (X j) ≤ r

/-- [`Nᵢ = |B(Xᵢ, r) ∩ 𝒳ₙ|`](goal), for [positions](hyp:X), [a radius](hyp:r) and [a
proto-site](hyp:i). -/
noncomputable def nCount (X : ι → E) (r : ℝ) (i : ι) : ℕ := (nbhd X r i).card

/-- [`mᵢⱼ = |B(Xᵢ, r) ∩ B(Xⱼ, r) ∩ 𝒳ₙ|`](goal), for [positions](hyp:X), [a radius](hyp:r) and
[two proto-sites](hyp:i,j). -/
noncomputable def mCount (X : ι → E) (r : ℝ) (i j : ι) : ℕ := (nbhd X r i ∩ nbhd X r j).card

variable {X : ι → E} {r : ℝ}

omit [DecidableEq ι] in
lemma mem_nbhd {i j : ι} : j ∈ nbhd X r i ↔ dist (X i) (X j) ≤ r := by simp [nbhd]

omit [DecidableEq ι] in
lemma mem_nbhd_self (hr : 0 ≤ r) (i : ι) : i ∈ nbhd X r i := mem_nbhd.mpr (by simpa using hr)

omit [DecidableEq ι] in
lemma nCount_pos (hr : 0 ≤ r) (i : ι) : 0 < nCount X r i :=
  Finset.card_pos.mpr ⟨i, mem_nbhd_self hr i⟩

omit [DecidableEq ι] in
lemma nbhd_disjoint {i j : ι} (hd : 2 * r < dist (X i) (X j)) :
    Disjoint (nbhd X r i) (nbhd X r j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  rw [mem_nbhd] at hki hkj
  have := dist_triangle (X i) (X k) (X j)
  rw [dist_comm (X k) (X j)] at this
  linarith

lemma mCount_eq_zero {i j : ι} (hd : 2 * r < dist (X i) (X j)) : mCount X r i j = 0 := by
  unfold mCount
  rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
  exact nbhd_disjoint hd

/-- [Proto-site `i` is a potential site](goal), `i ∈ ℳ_r`, under [a ranking of the marks](hyp:θ)
(top = lowest mark), for [positions](hyp:X) and [the Matérn radius](hyp:r): no proto-site in its
`r`-ball ranks above it. -/
def IsPotential (X : ι → E) (r : ℝ) (θ : Ranking ι) (i : ι) : Prop := above θ (nbhd X r i) i = 0

noncomputable instance (X : ι → E) (r : ℝ) (θ : Ranking ι) (i : ι) :
    Decidable (IsPotential X r θ i) :=
  inferInstanceAs (Decidable (_ = 0))

omit [DecidableEq ι] in
lemma isPotential_iff {θ : Ranking ι} {i : ι} :
    IsPotential X r θ i ↔ ∀ j ∈ nbhd X r i, ¬ θ i < θ j := by
  unfold IsPotential above
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

omit [DecidableEq ι] in
/-- Two distinct potential sites are more than `r` apart. -/
lemma not_isPotential_pair {θ : Ranking ι} {i j : ι} (hij : i ≠ j) (hd : dist (X i) (X j) ≤ r)
    (hi : IsPotential X r θ i) (hj : IsPotential X r θ j) : False := by
  rw [isPotential_iff] at hi hj
  have h1 := hi j (mem_nbhd.mpr hd)
  have h2 := hj i (mem_nbhd.mpr (by rwa [dist_comm]))
  exact hij (θ.injective (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))

/-- **`ρᵢ = 1/Nᵢ`.** Under [the uniform ranking of the marks](goal), for [`r ≥ 0`](hyp:hr),
[proto-site `i`](hyp:i) is a potential site with probability `1/Nᵢ`. -/
theorem Pr_isPotential (hr : 0 ≤ r) (i : ι) :
    (rankDesign ι).Pr (fun θ => IsPotential X r θ i) = 1 / (nCount X r i : ℝ) :=
  Pr_above (nbhd X r i) (mem_nbhd_self hr i) (nCount_pos hr i)

/-- **Pairs within `r`** (Lemma `lprod`, `|S| = 2`). For [distinct proto-sites](hyp:hij) [at
most `r` apart](hyp:hd), [both are potential sites with probability zero](goal). -/
theorem Pr_isPotential_pair_of_le {i j : ι} (hij : i ≠ j) (hd : dist (X i) (X j) ≤ r) :
    (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) = 0 := by
  unfold FiniteDesign.Pr
  rw [FiniteDesign.E_congr _ (fun θ => (?_ : FiniteDesign.ind _ θ = 0)),
    FiniteDesign.E_const]
  simp only [FiniteDesign.ind, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  exact fun hi hj => not_isPotential_pair hij hd hi hj

/-- **Eq. (Se2).** For [`r ≥ 0`](hyp:hr) and proto-sites [more than `r` apart](hyp:hd),
[`NᵢNⱼ·P(i, j ∈ ℳ_r) = (Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ)`](goal). Beyond `2r` the balls are disjoint,
`mᵢⱼ = 0`, and this is `1`. -/
theorem mul_Pr_isPotential_pair (hr : 0 ≤ r) {i j : ι} (hd : r < dist (X i) (X j)) :
    (nCount X r i : ℝ) * nCount X r j *
        (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j)
      = ((nCount X r i : ℝ) + nCount X r j) /
          ((nCount X r i : ℝ) + nCount X r j - mCount X r i j) := by
  set Bi := nbhd X r i
  set Bj := nbhd X r j
  set C := Bi ∪ Bj
  have hiBi : i ∈ Bi := mem_nbhd_self hr i
  have hjBj : j ∈ Bj := mem_nbhd_self hr j
  have hiBj : i ∉ Bj := fun h => by
    rw [mem_nbhd, dist_comm] at h; linarith
  have hjBi : j ∉ Bi := fun h => by
    rw [mem_nbhd] at h; linarith
  have hiC : i ∈ C := Finset.mem_union_left _ hiBi
  have hjC : j ∈ C := Finset.mem_union_right _ hjBj
  have hij : i ≠ j := fun h => hjBi (h ▸ hiBi)
  -- the event splits by which of `i`, `j` tops `C`
  have hsplit : ∀ θ : Ranking ι, FiniteDesign.ind
      (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) θ
      = FiniteDesign.ind (fun θ => above θ C i = 0 ∧ above θ Bj j = 0) θ
        + FiniteDesign.ind (fun θ => above θ C j = 0 ∧ above θ Bi i = 0) θ := by
    intro θ
    have hmono : ∀ {S : Finset ι} {t : ι}, S ⊆ C → above θ C t = 0 → above θ S t = 0 :=
      fun hS h => Nat.eq_zero_of_le_zero ((above_mono θ hS _).trans h.le)
    by_cases hA : above θ C i = 0 ∧ above θ Bj j = 0
    · have hB : ¬ (above θ C j = 0 ∧ above θ Bi i = 0) := fun hB =>
        hij (eq_of_above_eq_zero θ hiC hjC hA.1 hB.1)
      have hP : IsPotential X r θ i ∧ IsPotential X r θ j :=
        ⟨hmono Finset.subset_union_left hA.1, hA.2⟩
      simp [FiniteDesign.ind, hA, hB, hP]
    · by_cases hB : above θ C j = 0 ∧ above θ Bi i = 0
      · have hP : IsPotential X r θ i ∧ IsPotential X r θ j :=
          ⟨hB.2, hmono Finset.subset_union_right hB.1⟩
        simp [FiniteDesign.ind, hA, hB, hP]
      · have hP : ¬ (IsPotential X r θ i ∧ IsPotential X r θ j) := by
          rintro ⟨hpi, hpj⟩
          obtain ⟨t, htC, ht⟩ := exists_above_eq_zero θ ⟨i, hiC⟩
          rcases Finset.mem_union.mp htC with htB | htB
          · have := eq_of_above_eq_zero θ htB hiBi
              (hmono Finset.subset_union_left ht) hpi
            subst this
            exact hA ⟨ht, hpj⟩
          · have := eq_of_above_eq_zero θ htB hjBj
              (hmono Finset.subset_union_right ht) hpj
            subst this
            exact hB ⟨ht, hpi⟩
        simp [FiniteDesign.ind, hA, hB, hP]
  have hP : (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j)
      = 1 / ((C.card : ℝ) * Bj.card) + 1 / ((C.card : ℝ) * Bi.card) := by
    unfold FiniteDesign.Pr
    rw [FiniteDesign.E_congr _ hsplit, FiniteDesign.E_add]
    exact congrArg₂ (· + ·)
      (Pr_top_top hiC Finset.subset_union_right hiBj hjBj)
      (Pr_top_top hjC Finset.subset_union_left hjBi hiBi)
  have hCcard : (C.card : ℝ) = (nCount X r i : ℝ) + nCount X r j - mCount X r i j := by
    have := Finset.card_union_add_card_inter Bi Bj
    unfold nCount mCount
    rw [eq_sub_iff_add_eq]
    exact_mod_cast this
  have hNi : (Bi.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hiBi⟩).ne'
  have hNj : (Bj.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨j, hjBj⟩).ne'
  have hC : (C.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hiC⟩).ne'
  rw [hP, ← hCcard]
  unfold nCount
  field_simp
  ring

/-- **Independence beyond `2r`.** For [`r ≥ 0`](hyp:hr) and proto-sites [more than `2r`
apart](hyp:hd), [the potential-site events are independent](goal). -/
theorem Pr_isPotential_pair_indep (hr : 0 ≤ r) {i j : ι} (hd : 2 * r < dist (X i) (X j)) :
    (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j)
      = (rankDesign ι).Pr (fun θ => IsPotential X r θ i) *
          (rankDesign ι).Pr (fun θ => IsPotential X r θ j) := by
  have h := mul_Pr_isPotential_pair hr (by linarith : r < dist (X i) (X j))
  rw [mCount_eq_zero hd, Nat.cast_zero, sub_zero] at h
  have hNi : (nCount X r i : ℝ) ≠ 0 := by exact_mod_cast (nCount_pos hr i).ne'
  have hNj : (nCount X r j : ℝ) ≠ 0 := by exact_mod_cast (nCount_pos hr j).ne'
  have hS : (nCount X r i : ℝ) + nCount X r j ≠ 0 := by positivity
  rw [div_self hS] at h
  rw [Pr_isPotential hr, Pr_isPotential hr]
  field_simp
  linear_combination h

end Matern

/-! ### Expectation helpers -/

section Helpers

variable {Ω : Type*} [Fintype Ω]

end Helpers

/-! ### The design and the infeasible estimator `θ̂*` -/

section Design

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]

/-- The [design](goal) for [proto-sites `ι`](hyp:ι) and [a treatment probability](hyp:p) [in
`[0, 1]`](hyp:hp0,hp1): a uniformly random ranking of the proto-sites (the order of the i.i.d.
uniform marks) and, independently, i.i.d. Bernoulli(p) coins `Dᵢ`. -/
noncomputable def flDesign (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : FiniteDesign (Ranking ι × (ι → Bool)) :=
  mixDesign (rankDesign ι) fun _ => bernoulliDesign (fun _ => p) (fun _ => hp0) (fun _ => hp1)

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

lemma E_flDesign_rank (f : Ranking ι → ℝ) :
    (flDesign ι p hp0 hp1).E (fun ω => f ω.1) = (rankDesign ι).E f := by
  unfold flDesign
  rw [E_mixDesign]
  dsimp only
  simp only [FiniteDesign.E_const]

/-- Under [the design](goal), a function of the ranking times a function of coin `i` factors. -/
lemma E_flDesign_coin (f : Ranking ι → ℝ) (g : Bool → ℝ) (i : ι) :
    (flDesign ι p hp0 hp1).E (fun ω => f ω.1 * g (ω.2 i))
      = (rankDesign ι).E f * (p * g true + (1 - p) * g false) := by
  unfold flDesign
  rw [E_mixDesign]
  dsimp only
  have h : ∀ θ : Ranking ι, (bernoulliDesign (fun _ : ι => p) (fun _ => hp0) (fun _ => hp1)).E
      (fun z => f θ * g (z i)) = f θ * (p * g true + (1 - p) * g false) := by
    intro θ
    rw [FiniteDesign.E_const_mul, bernoulliDesign_E_treatInd]
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_mul_const]

/-- Under [the design](goal), a function of the ranking times functions of [two distinct
coins](hyp:hij) factors. -/
lemma E_flDesign_coin₂ (f : Ranking ι → ℝ) (g h : Bool → ℝ) {i j : ι} (hij : i ≠ j) :
    (flDesign ι p hp0 hp1).E (fun ω => f ω.1 * (g (ω.2 i) * h (ω.2 j)))
      = (rankDesign ι).E f *
          ((p * g true + (1 - p) * g false) * (p * h true + (1 - p) * h false)) := by
  unfold flDesign
  rw [E_mixDesign]
  dsimp only
  have hz : ∀ θ : Ranking ι, (bernoulliDesign (fun _ : ι => p) (fun _ => hp0) (fun _ => hp1)).E
      (fun z => f θ * (g (z i) * h (z j)))
        = f θ * ((p * g true + (1 - p) * g false) * (p * h true + (1 - p) * h false)) := by
    intro θ
    rw [FiniteDesign.E_const_mul]
    congr 1
    unfold bernoulliDesign
    rw [FiniteDesign.E_prod_apply₂ _ hij, coinDesign_E, coinDesign_E]
  rw [FiniteDesign.E_congr _ hz, FiniteDesign.E_mul_const]

/-- The [Horvitz–Thompson arm weight](goal) for [a treatment probability](hyp:p), [a treated
value](hyp:a), [a control value](hyp:b) and [a coin](hyp:d): `a·D/p − b·(1 − D)/(1 − p)`. -/
noncomputable def armW (p a b : ℝ) (d : Bool) : ℝ := if d then a / p else -(b / (1 - p))

/-- [The potential-site indicator `Mᵢ = 1{i ∈ ℳ_r}`](goal) for [positions](hyp:X), [the
radius](hyp:r) and [a proto-site](hyp:i). -/
noncomputable def mInd (X : ι → E) (r : ℝ) (i : ι) : Ranking ι → ℝ :=
  FiniteDesign.ind (fun θ => IsPotential X r θ i)

/-- The [summand `Mᵢ/ρᵢ · (μ¹ᵢDᵢ/p − μ⁰ᵢ(1 − Dᵢ)/(1 − p))` of `n θ̂*`](goal), for
[positions](hyp:X), [the radius](hyp:r), [the treatment probability](hyp:p), [the uncontaminated
means `μ¹ᵢ = μ(Xᵢ, {Xᵢ})` and `μ⁰ᵢ = μ(Xᵢ, ∅)`](hyp:μ1,μ0) and [a proto-site](hyp:i). -/
noncomputable def wStar (X : ι → E) (r p : ℝ) (μ1 μ0 : ι → ℝ) (i : ι)
    (ω : Ranking ι × (ι → Bool)) : ℝ :=
  mInd X r i ω.1 * nCount X r i * armW p (μ1 i) (μ0 i) (ω.2 i)

/-- The [infeasible estimator `θ̂* = n⁻¹ ∑ᵢ wStarᵢ`](goal) for [positions](hyp:X), [the
radius](hyp:r), [the treatment probability](hyp:p) and [uncontaminated means](hyp:μ1,μ0). -/
noncomputable def thetaStar (X : ι → E) (r p : ℝ) (μ1 μ0 : ι → ℝ)
    (ω : Ranking ι × (ι → Bool)) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i, wStar X r p μ1 μ0 i ω

variable {X : ι → E} {r : ℝ}

lemma E_mInd (hr : 0 ≤ r) (i : ι) : (rankDesign ι).E (mInd X r i) = 1 / (nCount X r i : ℝ) :=
  Pr_isPotential hr i

lemma mInd_mul_nCount (hr : 0 ≤ r) (i : ι) :
    (rankDesign ι).E (fun θ => mInd X r i θ * nCount X r i) = 1 := by
  rw [FiniteDesign.E_mul_const, E_mInd hr]
  have : (nCount X r i : ℝ) ≠ 0 := by exact_mod_cast (nCount_pos hr i).ne'
  field_simp

omit hp0 hp1 in
/-- `E wStarᵢ = τᵢ`: for [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1), [each summand of `θ̂*`
has mean `μ¹ᵢ − μ⁰ᵢ`](goal). -/
lemma E_wStar (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) (i : ι) :
    (flDesign ι p hp0.le hp1.le).E (wStar X r p μ1 μ0 i) = μ1 i - μ0 i := by
  have h := E_flDesign_coin p hp0.le hp1.le (fun θ => mInd X r i θ * (nCount X r i : ℝ))
    (armW p (μ1 i) (μ0 i)) i
  unfold wStar
  rw [h, mInd_mul_nCount hr]
  have h1 : 1 - p ≠ 0 := by linarith
  simp only [armW, if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

omit hp0 hp1 in
/-- **`θ̂*` is unbiased** (Section 3.1). For [`r ≥ 0`](hyp:hr) and [`0 < p < 1`](hyp:hp0,hp1),
[`E[θ̂* | 𝒳ₙ] = n⁻¹ ∑ᵢ (μ¹ᵢ − μ⁰ᵢ)`](goal), exactly: the Matérn weights `1/ρᵢ = Nᵢ` undo the
thinning. -/
theorem E_thetaStar (hr : 0 ≤ r) (hp0 : 0 < p) (hp1 : p < 1) (μ1 μ0 : ι → ℝ) :
    (flDesign ι p hp0.le hp1.le).E (thetaStar X r p μ1 μ0)
      = (1 / (Fintype.card ι : ℝ)) * ∑ i, (μ1 i - μ0 i) := by
  unfold thetaStar
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_wStar p hr hp0 hp1]

end Design

/-! ### Additions: the bound in eq. `Se2` and Remark 2 -/

section Extra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [PseudoMetricSpace E]
variable {X : ι → E} {r : ℝ}

lemma mCount_le_left (i j : ι) : mCount X r i j ≤ nCount X r i :=
  Finset.card_le_card Finset.inter_subset_left

lemma mCount_le_right (i j : ι) : mCount X r i j ≤ nCount X r j :=
  Finset.card_le_card Finset.inter_subset_right

lemma union_card_pos (hr : 0 ≤ r) (i j : ι) :
    (0 : ℝ) < (nCount X r i : ℝ) + nCount X r j - mCount X r i j := by
  have h1 : (mCount X r i j : ℝ) ≤ nCount X r i := by exact_mod_cast mCount_le_left i j
  have h2 : (1 : ℝ) ≤ nCount X r j := by exact_mod_cast nCount_pos hr j
  linarith

/-- **Eq. (Se2), the bound.** For [`r ≥ 0`](hyp:hr) and [distinct proto-sites](hyp:hij),
[`NᵢNⱼ·P(i, j ∈ ℳ_r) ≤ 2`](goal): zero within `r`, and `(Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ) ≤ 2` beyond,
since `mᵢⱼ ≤ min(Nᵢ, Nⱼ)`. -/
theorem mul_Pr_isPotential_pair_le_two (hr : 0 ≤ r) {i j : ι} (hij : i ≠ j) :
    (nCount X r i : ℝ) * nCount X r j *
        (rankDesign ι).Pr (fun θ => IsPotential X r θ i ∧ IsPotential X r θ j) ≤ 2 := by
  by_cases hd : dist (X i) (X j) ≤ r
  · rw [Pr_isPotential_pair_of_le hij hd, mul_zero]; norm_num
  · rw [mul_Pr_isPotential_pair hr (lt_of_not_ge hd)]
    have hC := union_card_pos (X := X) hr i j
    have h1 : (mCount X r i j : ℝ) ≤ nCount X r i := by exact_mod_cast mCount_le_left i j
    have h2 : (mCount X r i j : ℝ) ≤ nCount X r j := by exact_mod_cast mCount_le_right i j
    rw [div_le_iff₀ hC]
    linarith

/-- **Remark 2.** For [`r ≥ 0`](hyp:hr), [the expected number of potential sites is
`E|ℳ_r| = ∑ᵢ 1/Nᵢ = ∑ᵢ ρᵢ`](goal). -/
theorem E_card_potential (hr : 0 ≤ r) :
    (rankDesign ι).E (fun θ => ∑ i, mInd X r i θ) = ∑ i, 1 / (nCount X r i : ℝ) := by
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun i _ => E_mInd hr i

end Extra

end ExperimentLib.FaridaniLeung
