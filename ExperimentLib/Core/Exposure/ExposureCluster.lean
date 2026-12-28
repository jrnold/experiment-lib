/-
Exposure probabilities under graph cluster randomization.

Paper-independent facts about the exposure conditions of `Exposure.lean` when clusters are
treated independently with a common probability `p` (the design `design p` of
`Estimator.lean`, unit assignment `lift clus`). The cluster set `Sᵢ = clusSet G clus i` is the
set of clusters meeting `i`'s closed neighborhood, the `Sᵢ` of Ugander et al. (2013, §3).

* Full neighborhood exposure: `expProb_fullExp_true` (`p^|Sᵢ|`), `expProb_fullExp_false`
  (`(1−p)^|Sᵢ|`); joint probabilities `jointProb_fullExp_true_true` (`p^|Sᵢ ∪ Sⱼ|`),
  `jointProb_fullExp_false_false`, `jointProb_fullExp_true_false` (`p^|Sᵢ|(1−p)^|Sⱼ|` when
  `Sᵢ ∩ Sⱼ = ∅`, else `0`).
* Threshold exposure (absolute and fractional): `Pr_wsum_ge`, the weighted Poisson-binomial tail
  as the dynamic program `tailProb` (proved equal to the direct sum over assignments), and
  `expProb_threshExp_true`, `expProb_threshExp_false` (§3's Proposition 3.1, with the base case
  corrected).
* Locality: `cov_htUnit_eq_zero` (units with disjoint cluster sets have uncorrelated HT terms),
  and the probability bounds used by the variance theorems.
-/
module

public import ExperimentLib.Core.Exposure.Exposure
public import ExperimentLib.Core.Exposure.ClusterIndicators
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i), the [set `Sᵢ` of
clusters that contain `i` or a neighbor of `i`](goal) ("the set of clusters to which `i` is
connected", §3). -/
def clusSet (G : Graph U) (clus : U → C) (i : U) : Finset C := (G.cnbhd i).image clus

omit [Fintype C] in
lemma own_mem_clusSet (G : Graph U) (clus : U → C) (i : U) : clus i ∈ clusSet G clus i :=
  Finset.mem_image_of_mem _ (G.mem_cnbhd_self i)

omit [Fintype C] in
lemma fullExp_lift_iff (G : Graph U) (clus : U → C) (x : Bool) (i : U) (z : C → Bool) :
    fullExp G x i (lift clus z) ↔ ∀ c ∈ clusSet G clus i, z c = x := by
  unfold fullExp clusSet lift
  simp

section Probabilities

variable [Fintype U] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Under the cluster design, all of a set `S` of clusters are treated with probability
`p^|S|`. -/
lemma Pr_all_true (S : Finset C) :
    (design (C := C) p hp0 hp1).Pr (fun z => ∀ c ∈ S, z c = true) = p ^ S.card := by
  rw [← E_T1 p hp0 hp1 S]
  refine FiniteDesign.E_congr _ fun z => ?_
  unfold FiniteDesign.ind
  rcases T1_eq_one_or_zero S z with ⟨h, hall⟩ | h
  · rw [if_pos hall, h]
  · rw [h, if_neg]
    intro hall
    rw [T1, Finset.prod_eq_one fun c hc => by simp [hall c hc]] at h
    exact one_ne_zero h

/-- Under the cluster design, all of a set `S` of clusters are in control with probability
`(1 − p)^|S|`. -/
lemma Pr_all_false (S : Finset C) :
    (design (C := C) p hp0 hp1).Pr (fun z => ∀ c ∈ S, z c = false) = (1 - p) ^ S.card := by
  rw [← E_T0 p hp0 hp1 S]
  refine FiniteDesign.E_congr _ fun z => ?_
  unfold FiniteDesign.ind
  rcases T0_eq_one_or_zero S z with ⟨h, hall⟩ | h
  · rw [if_pos hall, h]
  · rw [h, if_neg]
    intro hall
    rw [T0, Finset.prod_eq_one fun c hc => by simp [hall c hc]] at h
    exact one_ne_zero h

omit [Fintype U] in
/-- **Full neighborhood exposure to treatment** (§3.1): `Pr(Z ∈ σ¹ᵢ) = p^|Sᵢ|` — [the
probability](goal) for [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i). (The
paper swaps the labels `σ⁰`/`σ¹` in this sentence.) -/
theorem expProb_fullExp_true (G : Graph U) (clus : U → C) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) i
      = p ^ (clusSet G clus i).card := by
  unfold expProb
  rw [← Pr_all_true p hp0 hp1]
  exact FiniteDesign.Pr_congr _ _ _ fun z => fullExp_lift_iff G clus true i z

omit [Fintype U] in
/-- **Full neighborhood exposure to control** (§3.1): `Pr(Z ∈ σ⁰ᵢ) = (1 − p)^|Sᵢ|` — [the
probability](goal) for [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i). -/
theorem expProb_fullExp_false (G : Graph U) (clus : U → C) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) i
      = (1 - p) ^ (clusSet G clus i).card := by
  unfold expProb
  rw [← Pr_all_false p hp0 hp1]
  exact FiniteDesign.Pr_congr _ _ _ fun z => fullExp_lift_iff G clus false i z

omit [Fintype U] in
/-- [The joint probability that two units are both fully exposed to treatment](goal) is
`p^|Sᵢ ∪ Sⱼ|`, for [a graph](hyp:G), [a clustering](hyp:clus) and [units](hyp:i,j). -/
theorem jointProb_fullExp_true_true (G : Graph U) (clus : U → C) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) (fullExp G true) i j
      = p ^ (clusSet G clus i ∪ clusSet G clus j).card := by
  unfold jointProb
  rw [← Pr_all_true p hp0 hp1]
  refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
  rw [fullExp_lift_iff, fullExp_lift_iff]
  simp only [Finset.mem_union]
  exact ⟨fun h c hc => hc.elim (h.1 c) (h.2 c), fun h => ⟨fun c hc => h c (Or.inl hc),
    fun c hc => h c (Or.inr hc)⟩⟩

omit [Fintype U] in
/-- [The joint probability that two units are both fully exposed to control](goal) is
`(1 − p)^|Sᵢ ∪ Sⱼ|`, for [a graph](hyp:G), [a clustering](hyp:clus) and [units](hyp:i,j). -/
theorem jointProb_fullExp_false_false (G : Graph U) (clus : U → C) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) (fullExp G false) i j
      = (1 - p) ^ (clusSet G clus i ∪ clusSet G clus j).card := by
  unfold jointProb
  rw [← Pr_all_false p hp0 hp1]
  refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
  rw [fullExp_lift_iff, fullExp_lift_iff]
  simp only [Finset.mem_union]
  exact ⟨fun h c hc => hc.elim (h.1 c) (h.2 c), fun h => ⟨fun c hc => h c (Or.inl hc),
    fun c hc => h c (Or.inr hc)⟩⟩

omit [Fintype U] in
/-- [The joint probability that unit `i` is fully exposed to treatment and unit `j` to
control](goal) is `p^|Sᵢ|(1 − p)^|Sⱼ|` if `Sᵢ ∩ Sⱼ = ∅` and zero otherwise, for [a
graph](hyp:G), [a clustering](hyp:clus) and [units](hyp:i,j). -/
theorem jointProb_fullExp_true_false (G : Graph U) (clus : U → C) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) (fullExp G false) i j
      = if Disjoint (clusSet G clus i) (clusSet G clus j)
        then p ^ (clusSet G clus i).card * (1 - p) ^ (clusSet G clus j).card else 0 := by
  set D := design (C := C) p hp0 hp1
  unfold jointProb
  split_ifs with hd
  · rw [← E_T1 p hp0 hp1, ← E_T0 p hp0 hp1, ← E_mul_block p hp0 hp1 (clusSet G clus i)
      (T1 (clusSet G clus i)) (T0 (clusSet G clus j))
      (fun z z' h => Finset.prod_congr rfl fun c hc => by rw [h c hc])
      (fun z z' h => Finset.prod_congr rfl fun c hc => by
        rw [h c fun hci => Finset.disjoint_left.mp hd hci hc])]
    refine FiniteDesign.E_congr _ fun z => ?_
    unfold FiniteDesign.ind
    simp only [fullExp_lift_iff]
    rcases T1_eq_one_or_zero (clusSet G clus i) z with ⟨h1, hall1⟩ | h1 <;>
      rcases T0_eq_one_or_zero (clusSet G clus j) z with ⟨h0, hall0⟩ | h0
    · rw [if_pos ⟨hall1, hall0⟩, h1, h0, one_mul]
    · rw [h0, mul_zero, if_neg]
      rintro ⟨-, h⟩
      rw [T0, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h0
      exact one_ne_zero h0
    · rw [h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      rw [T1, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h1
      exact one_ne_zero h1
    · rw [h1, zero_mul, if_neg]
      rintro ⟨h, -⟩
      rw [T1, Finset.prod_eq_one fun c hc => by simp [h c hc]] at h1
      exact one_ne_zero h1
  · rw [Finset.not_disjoint_iff] at hd
    obtain ⟨c, hci, hcj⟩ := hd
    unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 0) fun z => by
      unfold FiniteDesign.ind
      rw [if_neg]
      rintro ⟨h1, h0⟩
      rw [fullExp_lift_iff] at h1 h0
      have := (h1 c hci).symm.trans (h0 c hcj)
      exact Bool.noConfusion this]
    exact D.E_const 0

omit [Fintype C] in
lemma card_union_le_add (S T : Finset C) : (S ∪ T).card ≤ S.card + T.card :=
  Finset.card_union_le S T

omit [Fintype U] in
/-- Full neighborhood exposures to treatment are positively associated: `π¹ᵢπ¹ⱼ ≤ π¹¹ᵢⱼ`. -/
theorem fullExp_assoc_true (G : Graph U) (clus : U → C) (i j : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) i
        * expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) j
      ≤ jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) (fullExp G true)
          i j := by
  rw [expProb_fullExp_true, expProb_fullExp_true, jointProb_fullExp_true_true, ← pow_add]
  exact pow_le_pow_of_le_one hp0 hp1 (Finset.card_union_le _ _)

omit [Fintype U] in
/-- Full neighborhood exposures to control are positively associated: `π⁰ᵢπ⁰ⱼ ≤ π⁰⁰ᵢⱼ`. -/
theorem fullExp_assoc_false (G : Graph U) (clus : U → C) (i j : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) i
        * expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) j
      ≤ jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) (fullExp G false)
          i j := by
  rw [expProb_fullExp_false, expProb_fullExp_false, jointProb_fullExp_false_false, ← pow_add]
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (Finset.card_union_le _ _)

omit [Fintype U] in
/-- Opposite full neighborhood exposures are negatively associated: `π¹⁰ᵢⱼ ≤ π¹ᵢπ⁰ⱼ`. -/
theorem fullExp_assoc_cross (G : Graph U) (clus : U → C) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) (fullExp G false) i j
      ≤ expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) i
        * expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) j := by
  rw [expProb_fullExp_true, expProb_fullExp_false, jointProb_fullExp_true_false]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

omit [Fintype U] in
/-- Same, with the roles of treatment and control exchanged: `π⁰¹ᵢⱼ ≤ π⁰ᵢπ¹ⱼ`. -/
theorem fullExp_assoc_cross' (G : Graph U) (clus : U → C) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) (fullExp G true) i j
      ≤ expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) i
        * expProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true) j := by
  have h := fullExp_assoc_cross p hp0 hp1 G clus j i
  have e : jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G false) (fullExp G true)
      i j = jointProb (design (C := C) p hp0 hp1) (lift clus) (fullExp G true)
      (fullExp G false) j i :=
    FiniteDesign.Pr_congr _ _ _ fun _ => and_comm
  rw [e, mul_comm]; exact h

end Probabilities

/-! ### Threshold exposure: the dynamic program of Proposition 3.1 -/

/-- The [weighted Poisson-binomial upper tail](goal) `Pr[∑ⱼ wⱼXⱼ ≥ T]` for independent
Bernoulli(`p`) coins with [weights](hyp:ws) and [threshold](hyp:T), computed by the paper's
recursion `f(j, T) = p f(j−1, T − w_j) + (1 − p) f(j−1, T)`, peeling the head of the list, with
the base case `f(0, T) = 1[T ≤ 0]` (the paper's base case `f(1, T) = p 1[T < w₁]` is wrong;
see `published_expProb_counterexample` in
`Papers/UganderKarrerBackstromKleinberg/Ugander.lean`). -/
noncomputable def tailProb (p : ℝ) : List ℕ → ℤ → ℝ
  | [], T => if T ≤ 0 then 1 else 0
  | w :: ws, T => p * tailProb p ws (T - w) + (1 - p) * tailProb p ws T

/-- The [weighted count of treated clusters](goal) `∑_{c ∈ cs} w_c 1[z c]` over [a list of
clusters](hyp:cs) with [weights](hyp:w) under [an assignment](hyp:z). -/
def wsum (cs : List C) (w : C → ℕ) (z : C → Bool) : ℤ :=
  (cs.map fun c => if z c then (w c : ℤ) else 0).sum

omit [Fintype C] [DecidableEq C] in
lemma wsum_congr (cs : List C) (w : C → ℕ) (z z' : C → Bool) (h : ∀ c ∈ cs, z c = z' c) :
    wsum cs w z = wsum cs w z' := by
  unfold wsum
  congr 1
  exact List.map_congr_left fun c hc => by rw [h c hc]

lemma Pr_true (Ω : Type*) [Fintype Ω] (D : FiniteDesign Ω) (P : Prop) [Decidable P] :
    D.Pr (fun _ => P) = if P then 1 else 0 := by
  unfold FiniteDesign.Pr FiniteDesign.ind
  split_ifs <;> simp [D.E_const]

lemma Pr_not {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A] :
    D.Pr (fun ω => ¬ A ω) = 1 - D.Pr A := by
  have h := D.Pr_split (fun _ => True) A
  rw [Pr_true Ω D True, if_pos trivial] at h
  have e1 : D.Pr (fun ω => True ∧ A ω) = D.Pr A := D.Pr_congr _ _ fun _ => Iff.of_eq (true_and _)
  have e2 : D.Pr (fun ω => True ∧ ¬ A ω) = D.Pr (fun ω => ¬ A ω) :=
    D.Pr_congr _ _ fun _ => Iff.of_eq (true_and _)
  linarith

variable [Fintype U]

/-- **The dynamic program is the tail probability.** For [a list of distinct clusters](hyp:hcs)
with [weights](hyp:w), [the design probability that the weighted count of treated clusters is
at least `T`](goal) equals `tailProb p (cs.map w) T`: the recursion of §3 computes the direct sum
over all cluster assignments. -/
theorem Pr_wsum_ge (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (cs : List C) (hcs : cs.Nodup)
    (w : C → ℕ) (T : ℤ) :
    (design (C := C) p hp0 hp1).Pr (fun z => T ≤ wsum cs w z) = tailProb p (cs.map w) T := by
  set D := design (C := C) p hp0 hp1
  induction cs generalizing T with
  | nil =>
    simp only [wsum, List.map_nil, List.sum_nil, tailProb]
    exact Pr_true _ D _
  | cons c cs ih =>
    rw [List.nodup_cons] at hcs
    have ih' := fun T => ih hcs.2 T
    simp only [List.map_cons, tailProb]
    rw [← ih' (T - w c), ← ih' T]
    -- split on the coin of cluster `c`
    set X : (C → Bool) → ℝ := fun z => if z c then 1 else 0
    have hind : ∀ S : ℤ, D.E (fun z => X z * FiniteDesign.ind (fun z => S ≤ wsum cs w z) z)
        = p * D.Pr (fun z => S ≤ wsum cs w z) := by
      intro S
      rw [E_mul_block p hp0 hp1 {c} X _ (fun z z' h => by
          simp only [X]; rw [h c (Finset.mem_singleton_self c)])
        (fun z z' h => by
          unfold FiniteDesign.ind
          beta_reduce
          rw [wsum_congr cs w z z' fun d hd => h d fun hdc =>
            hcs.1 (Finset.mem_singleton.mp hdc ▸ hd)]),
        E_ind p hp0 hp1 c]
      rfl
    have hsplit : ∀ z, FiniteDesign.ind (fun z => T ≤ wsum (c :: cs) w z) z
        = X z * FiniteDesign.ind (fun z => T - w c ≤ wsum cs w z) z
          + FiniteDesign.ind (fun z => T ≤ wsum cs w z) z
          - X z * FiniteDesign.ind (fun z => T ≤ wsum cs w z) z := by
      intro z
      have hw : wsum (c :: cs) w z = (if z c then (w c : ℤ) else 0) + wsum cs w z := by
        simp [wsum]
      unfold FiniteDesign.ind
      simp only [X, hw]
      by_cases hz : z c
      · simp only [hz, if_true, one_mul]
        by_cases h1 : T - w c ≤ wsum cs w z
        · rw [if_pos (by linarith), if_pos h1]; ring
        · rw [if_neg (by linarith), if_neg h1]; ring
      · simp [hz]
    unfold FiniteDesign.Pr
    rw [D.E_congr hsplit, FiniteDesign.E_sub, FiniteDesign.E_add, hind, hind]
    unfold FiniteDesign.Pr
    ring

/-- For [a graph](hyp:G), [a clustering](hyp:clus), [a unit](hyp:i) and [a cluster](hyp:c), the
[number `w_{ic}` of `i`'s neighbors in cluster `c`](goal). -/
def nbrWeight (G : Graph U) (clus : U → C) (i : U) (c : C) : ℕ :=
  ((G.N i).filter (fun j => clus j = c)).card

omit [Fintype U] [Fintype C] in
/-- The number of treated neighbors is the weighted count of treated clusters in `Sᵢ`. -/
lemma nbrCount_lift_true (G : Graph U) (clus : U → C) (i : U) (z : C → Bool) :
    (nbrCount G true (lift clus z) i : ℤ)
      = ∑ c ∈ clusSet G clus i, if z c then (nbrWeight G clus i c : ℤ) else 0 := by
  unfold nbrCount lift nbrWeight
  rw [Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := G.N i) (t := clusSet G clus i) (g := clus)
    (fun j hj => Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hj))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hin : ∀ j ∈ (G.N i).filter (fun j => clus j = c),
      (((if z (clus j) = true then 1 else 0 : ℕ)) : ℤ) = ((if z c = true then 1 else 0 : ℕ) : ℤ) :=
    fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
  split_ifs <;> simp

/-- The [clusters of `Sᵢ` other than `i`'s own](goal), as a list, for [a graph](hyp:G), [a
clustering](hyp:clus) and [a unit](hyp:i) (the paper's clusters `1, …, s − 1`). -/
noncomputable def otherClus (G : Graph U) (clus : U → C) (i : U) : List C :=
  ((clusSet G clus i).erase (clus i)).toList

omit [Fintype U] [Fintype C] in
lemma wsum_otherClus (G : Graph U) (clus : U → C) (i : U) (z : C → Bool) :
    wsum (otherClus G clus i) (nbrWeight G clus i) z
      = ∑ c ∈ (clusSet G clus i).erase (clus i),
          if z c then (nbrWeight G clus i c : ℤ) else 0 := by
  unfold wsum otherClus
  exact Finset.sum_map_toList _ _

omit [Fintype U] [Fintype C] in
lemma nbrCount_lift_true_split (G : Graph U) (clus : U → C) (i : U) (z : C → Bool) :
    (nbrCount G true (lift clus z) i : ℤ)
      = (if z (clus i) then (nbrWeight G clus i (clus i) : ℤ) else 0)
        + wsum (otherClus G clus i) (nbrWeight G clus i) z := by
  rw [nbrCount_lift_true, wsum_otherClus, ← Finset.add_sum_erase _ _ (own_mem_clusSet G clus i)]

omit [Fintype U] [Fintype C] in
lemma nbrCount_false_add_true (G : Graph U) (z : U → Bool) (i : U) :
    nbrCount G false z i + nbrCount G true z i = G.deg i := by
  unfold nbrCount Graph.deg
  rw [add_comm]
  convert Finset.card_filter_add_card_filter_not (s := G.N i) (fun j => z j = true) using 3
  simp

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma le_natCast_iff_ceil_le (t : ℝ) (n : ℕ) : t ≤ (n : ℝ) ↔ ⌈t⌉ ≤ (n : ℤ) := by
  rw [Int.ceil_le]; norm_cast

omit [Fintype U] [Fintype C] in
lemma otherClus_block (G : Graph U) (clus : U → C) (i : U) (T : ℤ) (z z' : C → Bool)
    (h : ∀ c ∉ ({clus i} : Finset C), z c = z' c) :
    FiniteDesign.ind (fun z => T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z) z
      = FiniteDesign.ind (fun z => T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z) z' := by
  unfold FiniteDesign.ind
  beta_reduce
  rw [wsum_congr _ _ z z' fun c hc => h c fun hci => by
    rw [Finset.mem_singleton.mp hci] at hc
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1 rfl]

omit [Fintype U] in
/-- **Proposition 3.1 (treatment), corrected.** Under the cluster design with [probability
`p`](hyp:hp0,hp1), [threshold exposure to treatment](hyp:t) of [unit `i`](hyp:i) in [a
graph](hyp:G) with [a clustering](hyp:clus) has [probability `p · f(s − 1, ⌈tᵢ⌉ − w_{is})`](goal),
where `f = tailProb` runs over the other clusters of `Sᵢ` with the neighbor counts `w_{ic}` and
`w_{is}` counts `i`'s neighbors in its own cluster. -/
theorem expProb_threshExp_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph U)
    (clus : U → C) (t : U → ℝ) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t true) i
      = p * tailProb p ((otherClus G clus i).map (nbrWeight G clus i))
          (⌈t i⌉ - nbrWeight G clus i (clus i)) := by
  have hnd : (otherClus G clus i).Nodup := Finset.nodup_toList _
  set T : ℤ := ⌈t i⌉ - nbrWeight G clus i (clus i)
  have key : expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t true) i
      = (design (C := C) p hp0 hp1).E (fun z => (if z (clus i) then (1 : ℝ) else 0)
          * FiniteDesign.ind
              (fun z => T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z) z) := by
    refine FiniteDesign.E_congr _ fun z => ?_
    have hiff : threshExp G t true i (lift clus z)
        ↔ z (clus i) = true ∧ T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z := by
      have hc := nbrCount_lift_true_split G clus i z
      unfold threshExp
      change z (clus i) = true ∧ _ ↔ _
      by_cases hz : z (clus i) = true
      · rw [hz, if_pos rfl] at hc
        simp only [hz, true_and]
        rw [le_natCast_iff_ceil_le]; simp only [T]; constructor <;> intro <;> omega
      · simp [hz]
    unfold FiniteDesign.ind
    beta_reduce
    simp only [hiff]
    by_cases hz : z (clus i) = true <;> simp [hz]
  rw [key, E_mul_block p hp0 hp1 {clus i} _ _ (fun z z' h => by
      rw [h _ (Finset.mem_singleton_self _)]) (otherClus_block G clus i T),
    E_ind p hp0 hp1, ← Pr_wsum_ge p hp0 hp1 _ hnd]
  rfl

omit [Fintype U] in
/-- **Proposition 3.1 (control), corrected.** [Threshold exposure to control](hyp:t) of [unit
`i`](hyp:i) has [probability `(1 − p)[1 − f(s − 1, dᵢ − ⌈tᵢ⌉ + 1)]`](goal), with `f = tailProb`
over the other clusters of `Sᵢ`. -/
theorem expProb_threshExp_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph U)
    (clus : U → C) (t : U → ℝ) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t false) i
      = (1 - p) * (1 - tailProb p ((otherClus G clus i).map (nbrWeight G clus i))
          ((G.deg i : ℤ) - ⌈t i⌉ + 1)) := by
  have hnd : (otherClus G clus i).Nodup := Finset.nodup_toList _
  set T : ℤ := (G.deg i : ℤ) - ⌈t i⌉ + 1
  have key : expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t false) i
      = (design (C := C) p hp0 hp1).E (fun z => (1 - if z (clus i) then (1 : ℝ) else 0)
          * FiniteDesign.ind
              (fun z => ¬ T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z) z) := by
    refine FiniteDesign.E_congr _ fun z => ?_
    have hiff : threshExp G t false i (lift clus z)
        ↔ z (clus i) = false ∧ ¬ T ≤ wsum (otherClus G clus i) (nbrWeight G clus i) z := by
      have hc := nbrCount_lift_true_split G clus i z
      have hfd := nbrCount_false_add_true G (lift clus z) i
      unfold threshExp
      change z (clus i) = false ∧ _ ↔ _
      by_cases hz : z (clus i) = false
      · rw [hz] at hc
        simp only [Bool.false_eq_true, if_false, zero_add] at hc
        simp only [hz, true_and]
        rw [le_natCast_iff_ceil_le]; simp only [T]; constructor <;> intro <;> omega
      · simp [hz]
    unfold FiniteDesign.ind
    beta_reduce
    simp only [hiff]
    by_cases hz : z (clus i) = true <;> simp [hz]
  have hX : (design (C := C) p hp0 hp1).E (fun z => 1 - if z (clus i) then (1 : ℝ) else 0)
      = 1 - p := by
    rw [FiniteDesign.E_sub, FiniteDesign.E_const, E_ind p hp0 hp1]
  rw [key, E_mul_block p hp0 hp1 {clus i} _ _ (fun z z' h => by
      rw [h _ (Finset.mem_singleton_self _)]) (fun z z' h => by
      unfold FiniteDesign.ind
      beta_reduce
      rw [wsum_congr _ _ z z' fun c hc => h c fun hci => by
        rw [Finset.mem_singleton.mp hci] at hc
        exact (Finset.mem_erase.mp (Finset.mem_toList.mp hc)).1 rfl]),
    hX, ← Pr_wsum_ge p hp0 hp1 _ hnd, ← Pr_not]
  rfl

/-! ### Locality and dependence -/

/-- [An exposure condition is local](goal) in [a graph](hyp:G) when whether [unit `i`](hyp:σ) is
exposed depends only on the assignments in its closed neighborhood. -/
def LocalExp (G : Graph U) (σ : U → (U → Bool) → Prop) : Prop :=
  ∀ i (z z' : U → Bool), (∀ j ∈ G.cnbhd i, z j = z' j) → (σ i z ↔ σ i z')

omit [Fintype U] in
theorem localExp_threshExp (G : Graph U) (t : U → ℝ) (x : Bool) :
    LocalExp G (threshExp G t x) := by
  intro i z z' h
  unfold threshExp nbrCount
  rw [h i (G.mem_cnbhd_self i), Finset.filter_congr fun j hj => by
    rw [h j (Finset.mem_insert_of_mem hj)]]

omit [Fintype U] in
theorem localExp_fullExp (G : Graph U) (x : Bool) : LocalExp G (fullExp G x) := by
  intro i z z' h
  unfold fullExp
  exact ⟨fun hz j hj => (h j hj) ▸ hz j hj, fun hz j hj => (h j hj).symm ▸ hz j hj⟩

omit [Fintype U] [Fintype C] in
lemma lift_local (G : Graph U) (clus : U → C) (σ : U → (U → Bool) → Prop)
    (hσ : LocalExp G σ) (i : U) (z z' : C → Bool)
    (h : ∀ c ∈ clusSet G clus i, z c = z' c) : σ i (lift clus z) ↔ σ i (lift clus z') :=
  hσ i _ _ fun _j hj => h _ (Finset.mem_image_of_mem _ hj)

omit [Fintype U] in
/-- **Dependence only through shared clusters.** For [local exposure conditions](hyp:h1,h0),
[units whose cluster sets are disjoint](hyp:hd) have [uncorrelated HT terms](goal) under the
cluster design. -/
theorem cov_htUnit_eq_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph U) (clus : U → C)
    (σ1 σ0 : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ1 i)] [∀ i, DecidablePred (σ0 i)]
    (h1 : LocalExp G σ1) (h0 : LocalExp G σ0) (y1 y0 : U → ℝ) (i j : U)
    (hd : Disjoint (clusSet G clus i) (clusSet G clus j)) :
    (design (C := C) p hp0 hp1).Cov
      (htUnit (design (C := C) p hp0 hp1) (lift clus) σ1 σ0 y1 y0 i)
      (htUnit (design (C := C) p hp0 hp1) (lift clus) σ1 σ0 y1 y0 j) = 0 := by
  have hloc : ∀ k (z z' : C → Bool), (∀ c ∈ clusSet G clus k, z c = z' c) →
      htUnit (design (C := C) p hp0 hp1) (lift clus) σ1 σ0 y1 y0 k z
        = htUnit (design (C := C) p hp0 hp1) (lift clus) σ1 σ0 y1 y0 k z' := by
    intro k z z' h
    unfold htUnit expInd FiniteDesign.ind
    rw [if_congr (lift_local G clus σ1 h1 k z z' h) rfl rfl,
      if_congr (lift_local G clus σ0 h0 k z z' h) rfl rfl]
  unfold design clusterDesign bernoulliDesign
  exact FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (hloc i) (hloc j)

/-! ### Probability bounds -/

section Bounds

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

omit [Fintype U] in
/-- Threshold exposure to treatment with thresholds at most the degree has probability at least
`p^|Sᵢ|`. -/
theorem pow_le_expProb_threshExp_true (G : Graph U) (clus : U → C) (t : U → ℝ)
    (ht : ∀ i, t i ≤ G.deg i) (i : U) :
    p ^ (clusSet G clus i).card
      ≤ expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t true) i := by
  rw [← expProb_fullExp_true p hp0 hp1 G clus i]
  exact FiniteDesign.Pr_mono _ _ _ fun z => threshExp_of_fullExp G ht true i _

omit [Fintype U] in
/-- Threshold exposure to control with thresholds at most the degree has probability at least
`(1 − p)^|Sᵢ|`. -/
theorem pow_le_expProb_threshExp_false (G : Graph U) (clus : U → C) (t : U → ℝ)
    (ht : ∀ i, t i ≤ G.deg i) (i : U) :
    (1 - p) ^ (clusSet G clus i).card
      ≤ expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t false) i := by
  rw [← expProb_fullExp_false p hp0 hp1 G clus i]
  exact FiniteDesign.Pr_mono _ _ _ fun z => threshExp_of_fullExp G ht false i _

omit [Fintype U] [DecidableEq U] in
/-- A joint probability is at most each marginal: `π_ij ≤ πⱼ`. -/
lemma jointProb_le_right {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)]
    (i j : U) : jointProb D a σ σ' i j ≤ expProb D a σ' j :=
  D.Pr_mono _ _ fun _ h => h.2

omit [Fintype U] [DecidableEq U] in
/-- A joint probability is at most each marginal: `π_ij ≤ πᵢ`. -/
lemma jointProb_le_left {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (σ σ' : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] [∀ i, DecidablePred (σ' i)]
    (i j : U) : jointProb D a σ σ' i j ≤ expProb D a σ i :=
  D.Pr_mono _ _ fun _ h => h.1

omit [Fintype U] in
/-- Exposure to treatment requires the unit's own cluster to be treated: `π_ij ≤ p` ("the two
vertices must depend on at least one cluster", proof of Proposition 4.4). -/
theorem jointProb_threshExp_true_le (G : Graph U) (clus : U → C) (t t' : U → ℝ) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t true)
      (threshExp G t' true) i j ≤ p := by
  have e : (design (C := C) p hp0 hp1).Pr (fun z => z (clus i) = true) = p :=
    E_ind p hp0 hp1 (clus i)
  exact (FiniteDesign.Pr_mono _ _ _ fun z h => h.1.1).trans e.le

omit [Fintype U] in
/-- Exposure to control requires the unit's own cluster to be in control: `π_ij ≤ 1 − p`. -/
theorem jointProb_threshExp_false_le (G : Graph U) (clus : U → C) (t t' : U → ℝ) (i j : U) :
    jointProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G t false)
      (threshExp G t' false) i j ≤ 1 - p := by
  have h := Pr_not (design (C := C) p hp0 hp1) (fun z => z (clus i) = true)
  have e : (design (C := C) p hp0 hp1).Pr (fun z => z (clus i) = true) = p := E_ind p hp0 hp1 _
  rw [e] at h
  rw [← h]
  exact FiniteDesign.Pr_mono _ _ _ fun z hz => by
    have := hz.1.1; simp only [lift] at this; simp [this]

end Bounds

/-! ### Variance bounds under graph cluster randomization -/

/-- For [a graph](hyp:G), [a clustering](hyp:clus) and [a unit](hyp:i), the [units whose
cluster sets meet `Sᵢ`](goal): the only units whose HT terms can be correlated with `i`'s. -/
def depSet (G : Graph U) (clus : U → C) (i : U) : Finset U :=
  Finset.univ.filter fun j => ¬ Disjoint (clusSet G clus i) (clusSet G clus j)

/-- **Variance bound under graph cluster randomization.** For [threshold exposures with
thresholds at most the degree](hyp:ht1,ht0), [cluster sets of size at most `m`](hyp:hm),
[at most `Dn` other units sharing a cluster with each unit's cluster set](hyp:hDn),
[properly specified](hyp:hspec) [outcomes in `[0, Y_M]`](hyp:hy1,hy0) and
[`p ∈ (0,1)`](hyp:hp0,hp1),
[`Var τ̂ ≤ (Y_M²/n)[(p^{-m} − 1) + ((1−p)^{-m} − 1) + 2 +
Dn((p^{-m} − 1) + ((1−p)^{-m} − 1) + 2)]`](goal). -/
theorem var_htExp_cluster_le (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)
    (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i) (ht0 : ∀ i, t0 i ≤ G.deg i)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ)
    (YM : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM)
    (m : ℕ) (hm : ∀ i, (clusSet G clus i).card ≤ m)
    (Dn : ℝ) (hDn : ∀ i, (((depSet G clus i).erase i).card : ℝ) ≤ Dn) :
    (design (C := C) p hp0.le hp1.le).Var
        (htExp (design (C := C) p hp0.le hp1.le) (lift clus) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 / (Fintype.card U : ℝ) *
        ((1 / p ^ m - 1) + (1 / (1 - p) ^ m - 1) + 2
          + Dn * ((1 / p ^ m - 1) + (1 / (1 - p) ^ m - 1) + 2)) := by
  set D := design (C := C) p hp0.le hp1.le
  have hq0 : 0 < 1 - p := by linarith
  have hℓ1 : 0 < p ^ m := pow_pos hp0 m
  have hℓ0 : 0 < (1 - p) ^ m := pow_pos hq0 m
  have hπ1 : ∀ i, p ^ m ≤ expProb D (lift clus) (threshExp G t1 true) i := fun i =>
    (pow_le_pow_of_le_one hp0.le hp1.le (hm i)).trans
      (pow_le_expProb_threshExp_true p hp0.le hp1.le G clus t1 ht1 i)
  have hπ0 : ∀ i, (1 - p) ^ m ≤ expProb D (lift clus) (threshExp G t0 false) i := fun i =>
    (pow_le_pow_of_le_one hq0.le (by linarith) (hm i)).trans
      (pow_le_expProb_threshExp_false p hp0.le hp1.le G clus t0 ht0 i)
  have hβ : ∀ (σ : U → (U → Bool) → Prop) [∀ i, DecidablePred (σ i)] (ℓ : ℝ), 0 < ℓ →
      (∀ i, ℓ ≤ expProb D (lift clus) σ i) → ∀ i j,
      jointProb D (lift clus) σ σ i j
        ≤ 1 / ℓ * (expProb D (lift clus) σ i * expProb D (lift clus) σ j) := by
    intro σ _ ℓ hℓ hπ i j
    have hi : 0 ≤ expProb D (lift clus) σ i := D.Pr_nonneg _
    calc jointProb D (lift clus) σ σ i j ≤ expProb D (lift clus) σ i :=
          jointProb_le_left D (lift clus) σ σ i j
      _ ≤ expProb D (lift clus) σ i * (expProb D (lift clus) σ j / ℓ) := by
          refine le_mul_of_one_le_right hi ?_
          rw [le_div_iff₀ hℓ, one_mul]; exact hπ j
      _ = _ := by ring
  have h1m : 1 ≤ 1 / p ^ m := by
    rw [le_div_iff₀ hℓ1, one_mul]; exact pow_le_one₀ hp0.le hp1.le
  have h0m : 1 ≤ 1 / (1 - p) ^ m := by
    rw [le_div_iff₀ hℓ0, one_mul]; exact pow_le_one₀ hq0.le (by linarith)
  exact var_htExp_le D (lift clus) _ _ μ hspec YM hy1 hy0 _ _ hℓ1 hℓ0 hπ1 hπ0 _ _ h1m h0m
    (fun i j _ => hβ _ _ hℓ1 hπ1 i j) (fun i j _ => hβ _ _ hℓ0 hπ0 i j) (depSet G clus)
    (fun i j hj => cov_htUnit_eq_zero p hp0.le hp1.le G clus _ _ (localExp_threshExp G t1 true)
      (localExp_threshExp G t0 false) _ _ i j (by
        by_contra h
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    Dn hDn

/-- **Variance lower bound under full neighborhood exposure, any clustering.** With
[properly specified](hyp:hspec) [outcomes at least `Y_m ≥ 0`](hyp:hYm,hy1,hy0) and
[`p ∈ (0,1)`](hyp:hp0,hp1), [`Var τ̂ ≥ (Y_m²/n²) ∑ᵢ (p^{-|Sᵢ|} + (1−p)^{-|Sᵢ|})`](goal). -/
theorem var_htExp_fullExp_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (clus : U → C)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false)) :
    (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i,
        Ym ^ 2 * (1 / p ^ (clusSet G clus i).card + 1 / (1 - p) ^ (clusSet G clus i).card)
      ≤ (design (C := C) p hp0.le hp1.le).Var
          (htExp (design (C := C) p hp0.le hp1.le) (lift clus) (fullExp G true)
            (fullExp G false) μ) := by
  have hq0 : 0 < 1 - p := by linarith
  have h := var_htExp_ge (design (C := C) p hp0.le hp1.le) (lift clus) _ _ μ hspec
    (fun i z h => by
      have := (h.1 i (G.mem_cnbhd_self i)).symm.trans (h.2 i (G.mem_cnbhd_self i))
      exact Bool.noConfusion this)
    (fun i => by rw [expProb_fullExp_true]; exact pow_pos hp0 _)
    (fun i => by rw [expProb_fullExp_false]; exact pow_pos hq0 _)
    Ym hYm hy1 hy0 (fun i j _ => fullExp_assoc_true p hp0.le hp1.le G clus i j)
    (fun i j _ => fullExp_assoc_false p hp0.le hp1.le G clus i j)
    (fun i j _ => fullExp_assoc_cross p hp0.le hp1.le G clus i j)
    (fun i j _ => fullExp_assoc_cross' p hp0.le hp1.le G clus i j)
  simp only [expProb_fullExp_true, expProb_fullExp_false] at h
  exact h

end ExperimentLib
