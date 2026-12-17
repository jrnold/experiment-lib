/-
M18h: Ugander & Yin (2023), Lemma B.6 under the paper's complete randomization is false
(arXiv:2009.02297, §3 and Appendix B).

* `cpos`, `pairedArm`, `crDesign`, `crAssign`: the paper's complete randomization at `p = 1/2`
  (§3): sort the clusters by size, largest first, pair the first with the second, the third with
  the fourth, and so on, and treat one cluster of each pair by a fair coin; an odd cluster out
  gets its own coin. Ties in size are broken by an arbitrary `key`, which may depend on the
  ranking; the counterexample holds for every key. `Pr_pairedArm`: each cluster is treated with
  probability `1/2`; `pairedArm_pair_ne`: the two clusters of a pair get opposite arms.
* `Pr_coins`: fair coins take prescribed values on `M` with probability `(1/2)^|M|`.
* `jointProb_cr_far_counterexample`: on a 22-unit graph (a path on three units, two `K₄`s, and
  two `K₅`s joined through a hub), the center `i = 0` of the path and the hub `j = 11` are in
  different components, so `dist(i, j) > 4`, but for both arms
  `Pr(Eᵢ) = 2/11`, `Pr(Eⱼ) = 1/22` and `Pr(Eᵢ ∩ Eⱼ) = 1/66 > 1/121 = Pr(Eᵢ) Pr(Eⱼ)`.

The mechanism: the hub's component forms one cluster (probability `1/11`) or two clusters of
sizes 6 and 5 that are the two largest clusters, so they are paired and `j` cannot be exposed.
The path's clusters (one of size 3, or sizes 2 and 1) come after the two `K₄`s, so whether the
path's two clusters are paired with each other depends on the parity of the number of clusters
above them, which the hub's component sets. Both exposures are possible only when the hub's
component is one cluster, so they are positively correlated however far apart the units are.

See `docs/notes/ugander-yin-proof-check.md` (finding 3).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYin
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The paper's complete randomization at `p = 1/2` -/

/-- The [number of units in the cluster labeled `k`](goal) under [a clustering](hyp:c). -/
def csize (c : U → U) (k : U) : ℕ := (univ.filter fun u => c u = k).card

/-- The [position of cluster `k`](goal) in the size order of [a clustering](hyp:c): the number of
clusters that come before it, larger clusters first and ties broken by [a key](hyp:key). -/
def cpos (c : U → U) (key : U → ℕ) (k : U) : ℕ :=
  ((univ.image c).filter fun k' =>
    csize c k < csize c k' ∨ (csize c k' = csize c k ∧ key k' < key k)).card

lemma cpos_div_two_lt (c : U → U) (key : U → ℕ) (k : U) :
    cpos c key k / 2 < Fintype.card U := by
  have h1 : cpos c key k ≤ Fintype.card U :=
    (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have h2 : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨k⟩
  omega

/-- The [pair](goal) of cluster `k`: positions `0, 1` form pair `0`, positions `2, 3` pair `1`,
and so on. -/
def pairIdx (c : U → U) (key : U → ℕ) (k : U) : Fin (Fintype.card U) :=
  ⟨cpos c key k / 2, cpos_div_two_lt c key k⟩

/-- The [arm of cluster `k`](goal) under [the pair coins `b`](hyp:b): the first cluster of a
pair gets its pair's coin and the second the opposite arm, so each pair has one treated and one
control cluster; an odd cluster out, last in the order, gets its pair's coin. -/
def pairedArm (c : U → U) (key : U → ℕ) (b : Fin (Fintype.card U) → Bool) (k : U) : Bool :=
  if cpos c key k % 2 = 0 then b (pairIdx c key k) else !b (pairIdx c key k)

/-- **RGCR with the paper's complete randomization** (§3, `p = 1/2`): draw [the ranking of the
tokens of `w`](hyp:w) uniformly, then one fair coin per pair of clusters ([the design](goal)). -/
noncomputable def crDesign (w : U → ℕ) :
    FiniteDesign (Ranking (Tok w) × (Fin (Fintype.card U) → Bool)) :=
  mixDesign (rankDesign (Tok w)) fun _ =>
    design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num)

/-- The [unit-level assignment](goal) of RGCR with complete randomization on [a graph](hyp:G)
with [weights](hyp:w): 1-hop-max clusters, paired by size with ties broken by [a key that may
depend on the ranking](hyp:key). -/
noncomputable def crAssign (G : Graph U) (w : U → ℕ) (key : Ranking (Tok w) → U → ℕ) :
    Ranking (Tok w) × (Fin (Fintype.card U) → Bool) → U → Bool :=
  fun x => lift (hopMax G w x.1) (pairedArm (hopMax G w x.1) (key x.1) x.2)

/-- Fair coins: [the coins take prescribed values `v` on a set `M`](goal) with probability
`(1/2)^|M|`. -/
lemma Pr_coins {C : Type*} [Fintype C] [DecidableEq C] (M : Finset C) (v : C → Bool) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Pr (fun b => ∀ m ∈ M, b m = v m)
      = (1 / 2) ^ M.card := by
  unfold FiniteDesign.Pr
  have hind : FiniteDesign.ind (fun b : C → Bool => ∀ m ∈ M, b m = v m)
      = fun b => ∏ m, (fun m (β : Bool) => if m ∈ M then (if β = v m then (1 : ℝ) else 0)
          else 1) m (b m) := by
    funext b
    by_cases h : ∀ m ∈ M, b m = v m
    · simp only [FiniteDesign.ind, if_pos h]
      exact (prod_eq_one fun m _ => by by_cases hm : m ∈ M <;> simp [hm, h m]).symm
    · simp only [FiniteDesign.ind, if_neg h]
      push Not at h
      obtain ⟨m, hm, hne⟩ := h
      exact (prod_eq_zero (mem_univ m) (by simp [hm, hne])).symm
  rw [hind]
  refine (E_prod_coords (1 / 2) (by norm_num) (by norm_num) (fun m (β : Bool) =>
    if m ∈ M then (if β = v m then (1 : ℝ) else 0) else 1)).trans ?_
  rw [show (∏ m, ((1 / 2 : ℝ) * (if m ∈ M then (if true = v m then (1 : ℝ) else 0) else 1)
      + (1 - 1 / 2) * (if m ∈ M then (if false = v m then (1 : ℝ) else 0) else 1)))
      = ∏ m, (if m ∈ M then (1 / 2 : ℝ) else 1) from
    prod_congr rfl fun m _ => by
      by_cases hm : m ∈ M <;> cases v m <;> norm_num [hm]]
  rw [prod_ite_mem, univ_inter, prod_const]

lemma Pr_coins_false {C : Type*} [Fintype C] [DecidableEq C] (A : (C → Bool) → Prop)
    [DecidablePred A] (h : ∀ b, ¬ A b) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Pr A = 0 := by
  rw [FiniteDesign.Pr_congr _ A (fun _ => False) fun b => iff_false_intro (h b)]
  unfold FiniteDesign.Pr FiniteDesign.ind
  simp

/-- Given the ranking, the exposure probability is the probability that the coins put every
cluster of `Sᵢ` in arm `x`. -/
lemma cr_expProb_cond (G : Graph U) (w : U → ℕ) (key : Ranking (Tok w) → U → ℕ) (x : Bool)
    (θ : Ranking (Tok w)) (i : U) :
    expProb (design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num))
        (fun b => crAssign G w key (θ, b)) (fullExp G x) i
      = (design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num)).Pr
          (fun b => ∀ k ∈ clusSet G (hopMax G w θ) i,
            pairedArm (hopMax G w θ) (key θ) b k = x) :=
  FiniteDesign.Pr_congr _ _ _ fun _ => fullExp_lift_iff G _ x i _

lemma cr_jointProb_cond (G : Graph U) (w : U → ℕ) (key : Ranking (Tok w) → U → ℕ) (x : Bool)
    (θ : Ranking (Tok w)) (i j : U) :
    jointProb (design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num))
        (fun b => crAssign G w key (θ, b)) (fullExp G x) (fullExp G x) i j
      = (design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num)).Pr
          (fun b => (∀ k ∈ clusSet G (hopMax G w θ) i,
              pairedArm (hopMax G w θ) (key θ) b k = x) ∧
            ∀ k ∈ clusSet G (hopMax G w θ) j, pairedArm (hopMax G w θ) (key θ) b k = x) :=
  FiniteDesign.Pr_congr _ _ _ fun _ => and_congr (fullExp_lift_iff G _ x i _)
    (fullExp_lift_iff G _ x j _)

/-! ### Positions in the size order -/

lemma csize_eq_of {c : U → U} {k : U} (X : Finset U) (h1 : ∀ v ∈ X, c v = k)
    (h2 : ∀ v, v ∉ X → c v ≠ k) : csize c k = X.card := by
  unfold csize
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => by by_contra hv; exact h2 v hv h, fun h => h1 v h⟩

/-- If the labels split into `L₁` and `L₂` and every cluster of `L₂` comes before `k`, the
position of `k` is the number of clusters of `L₁` before it plus `|L₂|`. -/
lemma cpos_of_split {c : U → U} {key : U → ℕ} {k : U} (L₁ L₂ : Finset U)
    (himg : univ.image c = L₁ ∪ L₂) (hdisj : Disjoint L₁ L₂)
    (hbig : ∀ k' ∈ L₂, csize c k < csize c k') :
    cpos c key k = (L₁.filter fun k' =>
        csize c k < csize c k' ∨ (csize c k' = csize c k ∧ key k' < key k)).card + L₂.card := by
  unfold cpos
  rw [himg, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
  congr 1
  rw [filter_true_of_mem fun k' hk' => Or.inl (hbig k' hk')]

/-- If no cluster of `L₂` comes before `k` (all are smaller), the position of `k` is the number
of clusters of `L₁` before it. -/
lemma cpos_of_split_small {c : U → U} {key : U → ℕ} {k : U} (L₁ L₂ : Finset U)
    (himg : univ.image c = L₁ ∪ L₂) (hsmall : ∀ k' ∈ L₂, csize c k' < csize c k) :
    cpos c key k = (L₁.filter fun k' =>
        csize c k < csize c k' ∨ (csize c k' = csize c k ∧ key k' < key k)).card := by
  unfold cpos
  rw [himg, filter_union, filter_false_of_mem (s := L₂) fun k' hk' h => by
    have := hsmall k' hk'
    rcases h with h | ⟨h, _⟩ <;> omega, union_empty]

/-- The two clusters of a pair get opposite arms. -/
lemma filter_prec_pair {c : U → U} {key : U → ℕ} {a b : U} (hab : a ≠ b)
    (hs : csize c b < csize c a) :
    ({a, b} : Finset U).filter (fun k' =>
        csize c a < csize c k' ∨ (csize c k' = csize c a ∧ key k' < key a)) = ∅ ∧
      ({a, b} : Finset U).filter (fun k' =>
        csize c b < csize c k' ∨ (csize c k' = csize c b ∧ key k' < key b)) = {a} := by
  constructor
  · refine filter_false_of_mem fun k' hk' h => ?_
    rcases mem_insert.mp hk' with rfl | hk'
    · rcases h with h | ⟨_, h⟩ <;> omega
    · rw [mem_singleton.mp hk'] at h; rcases h with h | ⟨h, _⟩ <;> omega
  · rw [filter_insert, if_pos (Or.inl hs), filter_singleton, if_neg (by
      rintro (h | ⟨_, h⟩) <;> omega)]
    rfl

lemma filter_prec_self {c : U → U} {key : U → ℕ} (a : U) :
    ({a} : Finset U).filter (fun k' =>
        csize c a < csize c k' ∨ (csize c k' = csize c a ∧ key k' < key a)) = ∅ := by
  rw [filter_singleton, if_neg (by rintro (h | ⟨_, h⟩) <;> omega)]

/-- The arm of a cluster at a known position `n`: the coin of pair `n / 2`, flipped if `n` is
odd. -/
lemma pairedArm_of_cpos {c : U → U} {key : U → ℕ} {k : U} {n : ℕ} (h : cpos c key k = n)
    (b : Fin (Fintype.card U) → Bool) (m : Fin (Fintype.card U)) (hm : m.val = n / 2) :
    pairedArm c key b k = if n % 2 = 0 then b m else !b m := by
  have hidx : pairIdx c key k = m := Fin.ext (by simp [pairIdx, h, hm])
  unfold pairedArm
  rw [hidx, h]

/-! ### 1-hop-max with unit weights -/

/-- The [token](goal) of [unit `t`](hyp:t) under unit weights. -/
def utok (t : U) : Tok (unitW : U → ℕ) := ⟨t, ⟨0, unitW_pos t⟩⟩

omit [Fintype U] [DecidableEq U] in
lemma utok_fst (t : Tok (unitW : U → ℕ)) : utok t.1 = t := by
  obtain ⟨t, a⟩ := t
  have h0 : a.val = 0 := by
    have h := a.isLt
    change a.val < 1 at h
    omega
  have : a = ⟨0, unitW_pos t⟩ := Fin.ext h0
  subst this
  rfl

/-- If [`t` is the top unit of a set `S`](hyp:htop) that [contains `u`'s closed
neighborhood](hyp:hsub), and [`t` is in that neighborhood](hyp:ht), then [`u` joins `t`'s
cluster](goal). -/
lemma hopMax_eq_of_above (G : Graph U) (θ : Ranking (Tok (unitW : U → ℕ))) {S : Finset U}
    {t u : U} (hsub : G.cnbhd u ⊆ S) (ht : t ∈ G.cnbhd u)
    (htop : above θ (tok unitW S) (utok t) = 0) : hopMax G unitW θ u = t := by
  have hmem : utok t ∈ tok unitW (G.cnbhd u) := mem_tok.mpr ht
  have hle : above θ (tok unitW (G.cnbhd u)) (utok t) ≤ above θ (tok unitW S) (utok t) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (tok_mono hsub))
  rw [hopMax_eq G unitW_pos, (maxTok_eq_iff θ _ _ hmem).mpr (by omega)]
  rfl

/-- Units with the same closed neighborhood have the same cluster. -/
lemma hopMax_congr (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (θ : Ranking (Tok w))
    {u v : U} (h : G.cnbhd u = G.cnbhd v) : hopMax G w θ u = hopMax G w θ v := by
  have key : ∀ (S S' : Finset (Tok w)) (hS : S.Nonempty) (hS' : S'.Nonempty), S = S' →
      maxTok θ S hS = maxTok θ S' hS' := by
    rintro S _ hS hS' rfl; rfl
  rw [hopMax_eq G hw, hopMax_eq G hw, key _ _ _ _ (by rw [h])]

omit [DecidableEq U] in
/-- The [top unit of a nonempty set](goal) lies in the set and has nothing above it. -/
lemma top_spec (θ : Ranking (Tok (unitW : U → ℕ))) (S : Finset U) (hS : (tok unitW S).Nonempty) :
    (maxTok θ (tok unitW S) hS).1 ∈ S ∧
      above θ (tok unitW S) (utok (maxTok θ (tok unitW S) hS).1) = 0 := by
  refine ⟨mem_tok.mp (maxTok_mem θ _ hS), ?_⟩
  rw [utok_fst, ← maxTok_eq_iff θ _ hS (maxTok_mem θ _ hS)]

lemma arm_even {c : U → U} {key : U → ℕ} {k : U} {n : ℕ} (h : cpos c key k = n)
    (he : n % 2 = 0) (m : Fin (Fintype.card U)) (hm : m.val = n / 2)
    (b : Fin (Fintype.card U) → Bool) (x : Bool) : pairedArm c key b k = x ↔ b m = x := by
  rw [pairedArm_of_cpos h b m hm, if_pos he]

lemma arm_odd {c : U → U} {key : U → ℕ} {k : U} {n : ℕ} (h : cpos c key k = n)
    (ho : n % 2 = 1) (m : Fin (Fintype.card U)) (hm : m.val = n / 2)
    (b : Fin (Fintype.card U) → Bool) (x : Bool) : pairedArm c key b k = x ↔ b m = !x := by
  rw [pairedArm_of_cpos h b m hm, if_neg (by omega)]
  cases b m <;> cases x <;> decide

section Coins

variable {C : Type*} [Fintype C] [DecidableEq C]

lemma Pr_coin1 (m : C) (β : Bool) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Pr (fun b => b m = β) = 1 / 2 := by
  rw [FiniteDesign.Pr_congr _ _ (fun b => ∀ m' ∈ ({m} : Finset C), b m' = (fun _ => β) m')
    fun b => by simp, Pr_coins]
  simp

lemma Pr_coin2 {m m' : C} (h : m ≠ m') (β β' : Bool) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Pr (fun b => b m = β ∧ b m' = β')
      = 1 / 4 := by
  rw [FiniteDesign.Pr_congr _ _ (fun b => ∀ z ∈ ({m, m'} : Finset C),
    b z = (fun z => if z = m then β else β') z) fun b => by simp [h.symm], Pr_coins,
    card_pair h]
  norm_num

lemma Pr_coin3 {m m' m'' : C} (h1 : m ≠ m') (h2 : m ≠ m'') (h3 : m' ≠ m'') (β β' β'' : Bool) :
    (design (C := C) (1 / 2) (by norm_num) (by norm_num)).Pr
        (fun b => b m = β ∧ b m' = β' ∧ b m'' = β'') = 1 / 8 := by
  rw [FiniteDesign.Pr_congr _ _ (fun b => ∀ z ∈ ({m, m', m''} : Finset C),
    b z = (fun z => if z = m then β else if z = m' then β' else β'') z)
    fun b => by simp [h1.symm, h2.symm, h3.symm], Pr_coins,
    card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
  norm_num

omit [Fintype C] [DecidableEq C] in
lemma not_both {m : C} {β : Bool} (b : C → Bool) : ¬ (b m = β ∧ b m = !β) := by
  rintro ⟨h1, h2⟩; rw [h1] at h2; cases β <;> simp at h2

end Coins

/-- **The design is a complete randomization with marginal `1/2`**: under the pair coins,
[each cluster gets arm `x` with probability `1/2`](goal), whatever [the clustering](hyp:c) and
[tie-breaking key](hyp:key). So Theorem 4.2's bound (`expProb_rgcr_unit_ge_of_marginal`) applies. -/
lemma Pr_pairedArm (c : U → U) (key : U → ℕ) (k : U) (x : Bool) :
    (design (C := Fin (Fintype.card U)) (1 / 2) (by norm_num) (by norm_num)).Pr
      (fun b => pairedArm c key b k = x) = 1 / 2 := by
  by_cases h : cpos c key k % 2 = 0
  · rw [FiniteDesign.Pr_congr _ _ (fun b => b (pairIdx c key k) = x) fun b => by
      simp only [pairedArm, if_pos h], Pr_coin1]
  · rw [FiniteDesign.Pr_congr _ _ (fun b => b (pairIdx c key k) = !x) fun b => by
      simp only [pairedArm, if_neg h]; cases b (pairIdx c key k) <;> cases x <;> decide,
      Pr_coin1]

/-- **The two clusters of a pair get opposite arms**: if [`k` and `k'` hold different positions
of the same pair](hyp:hpair,hne), then [their arms differ for every draw of the coins](goal). -/
lemma pairedArm_pair_ne {c : U → U} {key : U → ℕ} {k k' : U}
    (hpair : cpos c key k / 2 = cpos c key k' / 2) (hne : cpos c key k ≠ cpos c key k')
    (b : Fin (Fintype.card U) → Bool) : pairedArm c key b k ≠ pairedArm c key b k' := by
  have hidx : pairIdx c key k = pairIdx c key k' := Fin.ext hpair
  unfold pairedArm
  rw [hidx]
  by_cases h : cpos c key k % 2 = 0 <;> by_cases h' : cpos c key k' % 2 = 0
  · omega
  · rw [if_pos h, if_neg h']; cases b (pairIdx c key k') <;> decide
  · rw [if_neg h, if_pos h']; cases b (pairIdx c key k') <;> decide
  · omega

/-! ### The counterexample graph -/

namespace B6Complete

/-- The block of each unit: the path's center `0`, its ends `1, 2`, the `K₄`s `3–6` and `7–10`,
the hub `11`, and the `K₅`s `12–16` and `17–21`. -/
def blk (u : Fin 22) : ℕ :=
  if u.val = 0 then 0 else if u.val < 3 then 1 else if u.val < 7 then 2 else if u.val < 11 then 3
  else if u.val = 11 then 4 else if u.val < 17 then 5 else 6

/-- Which blocks are joined. -/
def badj : ℕ → ℕ → Bool
  | 0, 1 | 1, 0 | 2, 2 | 3, 3 | 4, 5 | 5, 4 | 4, 6 | 6, 4 | 5, 5 | 6, 6 => true
  | _, _ => false

/-- Adjacency. -/
def adj (u v : Fin 22) : Bool := u != v && badj (blk u) (blk v)

lemma adj_symm : ∀ u v : Fin 22, adj u v = adj v u := by decide

/-- **The counterexample graph** on 22 units: the path `1 — 0 — 2`, two `K₄`s, and two `K₅`s
(`12–16`, `17–21`) whose ten units are all joined to the hub `11`. -/
def graph : Graph (Fin 22) where
  N u := univ.filter fun v => adj u v = true
  symm u v := by simp only [mem_filter, mem_univ, true_and]; rw [adj_symm]
  irrefl u := by simp [adj]

/-- The component of each unit. -/
def comp (u : Fin 22) : ℕ := if u.val < 3 then 0 else if u.val < 7 then 1 else if u.val < 11 then 2
  else 3

/-- The three units of the path component. -/
def P3 : Finset (Fin 22) := {0, 1, 2}
/-- The first `K₄` component. -/
def K4a : Finset (Fin 22) := {3, 4, 5, 6}
/-- The second `K₄` component. -/
def K4b : Finset (Fin 22) := {7, 8, 9, 10}
/-- The five units `12`–`16`. -/
def A : Finset (Fin 22) := {12, 13, 14, 15, 16}
/-- The five units `17`–`21`. -/
def Cc : Finset (Fin 22) := {17, 18, 19, 20, 21}
/-- The units of the last component, `11`–`21`. -/
def J : Finset (Fin 22) := {11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21}

lemma comp_cnbhd : ∀ u, ∀ v ∈ graph.cnbhd u, comp v = comp u := by decide

lemma cnbhd_0 : graph.cnbhd 0 = P3 := by decide
lemma cnbhd_1 : graph.cnbhd 1 = {0, 1} := by decide
lemma cnbhd_2 : graph.cnbhd 2 = {0, 2} := by decide
lemma cnbhd_K4a : ∀ u ∈ K4a, graph.cnbhd u = K4a := by decide
lemma cnbhd_K4b : ∀ u ∈ K4b, graph.cnbhd u = K4b := by decide
lemma cnbhd_11 : graph.cnbhd 11 = J := by decide
lemma cnbhd_A : ∀ u ∈ A, graph.cnbhd u = insert 11 A := by decide
lemma cnbhd_C : ∀ u ∈ Cc, graph.cnbhd u = insert 11 Cc := by decide

lemma cnbhd_sub_P3 : ∀ u ∈ P3, graph.cnbhd u ⊆ P3 := by decide
lemma cnbhd_sub_J : ∀ u ∈ J, graph.cnbhd u ⊆ J := by decide
lemma zero_mem_cnbhd : ∀ u ∈ P3, (0 : Fin 22) ∈ graph.cnbhd u := by decide
lemma eleven_mem_cnbhd : ∀ u ∈ J, (11 : Fin 22) ∈ graph.cnbhd u := by decide
lemma comp_P3 : ∀ u, u ∈ P3 ↔ comp u = 0 := by decide
lemma comp_J : ∀ u, u ∈ J ↔ comp u = 3 := by decide
lemma comp_K4a : ∀ u, u ∈ K4a ↔ comp u = 1 := by decide
lemma comp_K4b : ∀ u, u ∈ K4b ↔ comp u = 2 := by decide
lemma univ_split : (univ : Finset (Fin 22)) = P3 ∪ (K4a ∪ (K4b ∪ J)) := by decide

/-- `11` is more than four hops from `0`: every ball around `0` stays in the path. -/
lemma ball_subset_P3 (r : ℕ) : graph.ball r 0 ⊆ P3 := by
  induction r with
  | zero => intro v hv; rw [Graph.ball_zero, mem_singleton] at hv; rw [hv]; decide
  | succ r ih =>
    intro v hv
    obtain ⟨u, hu, hv⟩ := (Graph.mem_ball_succ graph).mp hv
    exact cnbhd_sub_P3 u (ih hu) hv

lemma eleven_not_mem_ball : (11 : Fin 22) ∉ graph.ball 4 0 := fun h =>
  absurd (ball_subset_P3 4 h) (by decide)

/-! ### The clustering, case by case -/

/-- A ranking of the 22 unit tokens. -/
abbrev Θ := Ranking (Tok (unitW : Fin 22 → ℕ))

/-- The 1-hop-max clustering. -/
noncomputable def cl (θ : Θ) : Fin 22 → Fin 22 := hopMax graph unitW θ

/-- The hub is the top unit of its component: the component is one cluster. -/
abbrev jm (θ : Θ) : Prop := above θ (tok unitW J) (utok 11) = 0

/-- The path's center is the top unit of the path: the path is one cluster. -/
abbrev pm (θ : Θ) : Prop := above θ (tok unitW P3) (utok 0) = 0

lemma comp_cl (θ : Θ) (u : Fin 22) : comp (cl θ u) = comp u :=
  comp_cnbhd u _ (hopMax_mem_cnbhd graph unitW_pos θ u)

lemma cl_K4a (θ : Θ) : ∀ u ∈ K4a, cl θ u = cl θ 3 := fun u hu =>
  hopMax_congr graph unitW_pos θ ((cnbhd_K4a u hu).trans (cnbhd_K4a 3 (by decide)).symm)

lemma cl_K4b (θ : Θ) : ∀ u ∈ K4b, cl θ u = cl θ 7 := fun u hu =>
  hopMax_congr graph unitW_pos θ ((cnbhd_K4b u hu).trans (cnbhd_K4b 7 (by decide)).symm)

lemma csize_K4a (θ : Θ) : csize (cl θ) (cl θ 3) = 4 := by
  rw [csize_eq_of K4a (cl_K4a θ) fun v hv h => hv ((comp_K4a v).mpr (by
    rw [← comp_cl θ v, h, comp_cl]; rfl))]
  rfl

lemma csize_K4b (θ : Θ) : csize (cl θ) (cl θ 7) = 4 := by
  rw [csize_eq_of K4b (cl_K4b θ) fun v hv h => hv ((comp_K4b v).mpr (by
    rw [← comp_cl θ v, h, comp_cl]; rfl))]
  rfl

lemma image_of_const {θ : Θ} {X : Finset (Fin 22)} {k : Fin 22} (hX : X.Nonempty)
    (h : ∀ u ∈ X, cl θ u = k) : X.image (cl θ) = {k} := by
  ext k'
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact h u hu
  · rintro rfl; obtain ⟨u, hu⟩ := hX; exact ⟨u, hu, h u hu⟩

lemma image_univ (θ : Θ) : univ.image (cl θ)
    = P3.image (cl θ) ∪ insert (cl θ 3) (insert (cl θ 7) (J.image (cl θ))) := by
  rw [univ_split, image_union, image_union, image_union,
    image_of_const ⟨3, by decide⟩ (cl_K4a θ), image_of_const ⟨7, by decide⟩ (cl_K4b θ),
    insert_eq, insert_eq]

lemma image_univ' (θ : Θ) : univ.image (cl θ)
    = J.image (cl θ) ∪ (P3.image (cl θ) ∪ {cl θ 3, cl θ 7}) := by
  rw [image_univ]
  ext k
  simp only [mem_union, mem_insert, mem_singleton]
  constructor
  · rintro (h | h | h | h)
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h)), Or.inl h]
  · rintro (h | h | h | h)
    exacts [Or.inr (Or.inr (Or.inr h)), Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]

lemma comp_of_mem_image {θ : Θ} {X : Finset (Fin 22)} {k : Fin 22} (h : k ∈ X.image (cl θ)) :
    ∃ u ∈ X, comp k = comp u := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp h
  exact ⟨u, hu, comp_cl θ u⟩

lemma comp_image_P3 {θ : Θ} {k : Fin 22} (h : k ∈ P3.image (cl θ)) : comp k = 0 := by
  obtain ⟨u, hu, e⟩ := comp_of_mem_image h; rw [e]; exact (comp_P3 u).mp hu

lemma comp_image_J {θ : Θ} {k : Fin 22} (h : k ∈ J.image (cl θ)) : comp k = 3 := by
  obtain ⟨u, hu, e⟩ := comp_of_mem_image h; rw [e]; exact (comp_J u).mp hu

lemma comp_cl3 (θ : Θ) : comp (cl θ 3) = 1 := by rw [comp_cl]; rfl
lemma comp_cl7 (θ : Θ) : comp (cl θ 7) = 2 := by rw [comp_cl]; rfl

lemma disj_P3 (θ : Θ) :
    Disjoint (P3.image (cl θ)) (insert (cl θ 3) (insert (cl θ 7) (J.image (cl θ)))) := by
  rw [disjoint_left]
  intro k hk hk'
  have h0 := comp_image_P3 hk
  rcases mem_insert.mp hk' with rfl | hk'
  · rw [comp_cl3] at h0; exact absurd h0 (by decide)
  rcases mem_insert.mp hk' with rfl | hk'
  · rw [comp_cl7] at h0; exact absurd h0 (by decide)
  · rw [comp_image_J hk'] at h0; exact absurd h0 (by decide)

lemma card_right (θ : Θ) :
    (insert (cl θ 3) (insert (cl θ 7) (J.image (cl θ)))).card = (J.image (cl θ)).card + 2 := by
  have h7 : cl θ 7 ∉ J.image (cl θ) := fun h => by
    have := comp_image_J h; rw [comp_cl7] at this; exact absurd this (by decide)
  have h3 : cl θ 3 ∉ insert (cl θ 7) (J.image (cl θ)) := fun h => by
    rcases mem_insert.mp h with h | h
    · have := comp_cl3 θ; rw [h, comp_cl7] at this; exact absurd this (by decide)
    · have := comp_image_J h; rw [comp_cl3] at this; exact absurd this (by decide)
  rw [card_insert_of_notMem h3, card_insert_of_notMem h7]

lemma csize_le_three (θ : Θ) {k : Fin 22} (hk : comp k = 0) : csize (cl θ) k ≤ 3 := by
  unfold csize
  calc (univ.filter fun u => cl θ u = k).card ≤ P3.card := card_le_card fun v hv => by
        rw [mem_filter] at hv
        rw [comp_P3, ← comp_cl θ v, hv.2, hk]
    _ = 3 := rfl

/-! #### The hub's component -/

lemma J_merged {θ : Θ} (h : jm θ) :
    J.image (cl θ) = {11} ∧ csize (cl θ) 11 = 11 := by
  have hc : ∀ u ∈ J, cl θ u = 11 := fun u hu =>
    hopMax_eq_of_above graph θ (cnbhd_sub_J u hu) (eleven_mem_cnbhd u hu) h
  refine ⟨image_of_const ⟨11, by decide⟩ hc, ?_⟩
  rw [csize_eq_of J hc fun v hv h' => hv ((comp_J v).mpr (by rw [← comp_cl θ v, h']; rfl))]
  rfl

/-- One blob holds the top unit `T` of the hub's component: `T`'s cluster is that blob and the
hub (six units), and the other blob is a cluster of five. -/
lemma J_split_of {θ : Θ} {X Y : Finset (Fin 22)} {y₀ T : Fin 22}
    (hX : ∀ u ∈ X, graph.cnbhd u = insert 11 X) (hY : ∀ u ∈ Y, graph.cnbhd u = insert 11 Y)
    (hy₀ : y₀ ∈ Y) (hJ : J = insert 11 X ∪ Y) (hXY : Disjoint X (insert 11 Y))
    (hcX : (insert 11 X).card = 6) (hcY : Y.card = 5)
    (hT : T ∈ X) (htop : above θ (tok unitW J) (utok T) = 0) :
    ∃ T' m, T' ≠ m ∧ J.image (cl θ) = {T', m} ∧ csize (cl θ) T' = 6 ∧ csize (cl θ) m = 5 := by
  have hsubJ : insert 11 X ⊆ J := hJ ▸ subset_union_left
  have hYJ : Y ⊆ J := hJ ▸ subset_union_right
  have hTJ : T ∈ J := hsubJ (mem_insert_of_mem hT)
  have hc1 : ∀ u ∈ insert 11 X, cl θ u = T := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hopMax_eq_of_above graph θ (by rw [cnbhd_11]) (by rw [cnbhd_11]; exact hTJ) htop
    · exact hopMax_eq_of_above graph θ (by rw [hX u hu]; exact hsubJ)
        (by rw [hX u hu]; exact mem_insert_of_mem hT) htop
  have hc2 : ∀ v ∈ Y, cl θ v = cl θ y₀ := fun v hv =>
    hopMax_congr graph unitW_pos θ ((hY v hv).trans (hY y₀ hy₀).symm)
  have hy₀mem : cl θ y₀ ∈ insert 11 Y := by
    rw [← hY y₀ hy₀]; exact hopMax_mem_cnbhd graph unitW_pos θ y₀
  have hne : T ≠ cl θ y₀ := fun h => disjoint_left.mp hXY hT (h ▸ hy₀mem)
  have hcompT : comp T = 3 := (comp_J T).mp hTJ
  have hcompy : comp (cl θ y₀) = 3 := by rw [comp_cl]; exact (comp_J y₀).mp (hYJ hy₀)
  refine ⟨T, cl θ y₀, hne, ?_, ?_, ?_⟩
  · rw [hJ, image_union, image_of_const ⟨11, mem_insert_self _ _⟩ hc1,
      image_of_const ⟨y₀, hy₀⟩ hc2]
    rfl
  · rw [csize_eq_of (insert 11 X) hc1 fun v hv h => ?_, hcX]
    by_cases hvY : v ∈ Y
    · exact hne (h.symm.trans (hc2 v hvY))
    · have hvJ : v ∉ J := by rw [hJ, mem_union, not_or]; exact ⟨hv, hvY⟩
      exact hvJ ((comp_J v).mpr (by rw [← comp_cl θ v, h, hcompT]))
  · rw [csize_eq_of Y hc2 fun v hv h => ?_, hcY]
    by_cases hvX : v ∈ insert 11 X
    · exact hne (by rw [← hc1 v hvX, h])
    · have hvJ : v ∉ J := by rw [hJ, mem_union, not_or]; exact ⟨hvX, hv⟩
      exact hvJ ((comp_J v).mpr (by rw [← comp_cl θ v, h, hcompy]))

lemma J_split {θ : Θ} (h : ¬ jm θ) :
    ∃ T' m, T' ≠ m ∧ J.image (cl θ) = {T', m} ∧ csize (cl θ) T' = 6 ∧ csize (cl θ) m = 5 := by
  have hJne : (tok unitW J).Nonempty := tok_nonempty unitW_pos ⟨11, by decide⟩
  obtain ⟨hTJ, htop⟩ := top_spec θ J hJne
  set T := (maxTok θ (tok unitW J) hJne).1
  have hT11 : T ≠ 11 := fun e =>
    h (by show above θ (tok unitW J) (utok 11) = 0; rw [← e]; exact htop)
  have hcases : ∀ t ∈ J, t ≠ 11 → t ∈ A ∨ t ∈ Cc := by decide
  rcases hcases T hTJ hT11 with hA | hC
  · exact J_split_of cnbhd_A cnbhd_C (y₀ := 17) (by decide) (by decide) (by decide) (by decide)
      (by decide) hA htop
  · exact J_split_of cnbhd_C cnbhd_A (y₀ := 12) (by decide) (by decide) (by decide) (by decide)
      (by decide) hC htop

/-! #### The path -/

lemma P_merged {θ : Θ} (h : pm θ) :
    P3.image (cl θ) = {0} ∧ csize (cl θ) 0 = 3 := by
  have hc : ∀ u ∈ P3, cl θ u = 0 := fun u hu =>
    hopMax_eq_of_above graph θ (cnbhd_sub_P3 u hu) (zero_mem_cnbhd u hu) h
  refine ⟨image_of_const ⟨0, by decide⟩ hc, ?_⟩
  rw [csize_eq_of P3 hc fun v hv h' => hv ((comp_P3 v).mpr (by rw [← comp_cl θ v, h']; rfl))]
  rfl

/-- An end `t` of the path is its top unit: `t`'s cluster is `{0, t}` and the other end `o` is a
cluster of one. -/
lemma P_split_of {θ : Θ} {t o : Fin 22} (ht : graph.cnbhd t = {0, t})
    (ho : graph.cnbhd o = {0, o}) (hP : P3 = {0, t, o}) (hto : t ∉ ({0, o} : Finset (Fin 22)))
    (htP : t ∈ P3) (hoP : o ∈ P3) (ht0 : t ≠ 0)
    (htop : above θ (tok unitW P3) (utok t) = 0) :
    ∃ T m, T ≠ m ∧ P3.image (cl θ) = {T, m} ∧ csize (cl θ) T = 2 ∧ csize (cl θ) m = 1 := by
  have hc0 : cl θ 0 = t := hopMax_eq_of_above graph θ (by rw [cnbhd_0]) (by rw [cnbhd_0]; exact htP)
    htop
  have hct : cl θ t = t := hopMax_eq_of_above graph θ (cnbhd_sub_P3 t htP)
    (by rw [ht]; exact mem_insert_of_mem (mem_singleton_self t)) htop
  have hmo : cl θ o ∈ ({0, o} : Finset (Fin 22)) := by
    rw [← ho]; exact hopMax_mem_cnbhd graph unitW_pos θ o
  have hne : t ≠ cl θ o := fun h => hto (h ▸ hmo)
  have hcompt : comp t = 0 := (comp_P3 t).mp htP
  have hcompm : comp (cl θ o) = 0 := by rw [comp_cl]; exact (comp_P3 o).mp hoP
  have hc1 : ∀ u ∈ ({0, t} : Finset (Fin 22)), cl θ u = t := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hc0
    · rw [mem_singleton.mp hu]; exact hct
  refine ⟨t, cl θ o, hne, ?_, ?_, ?_⟩
  · rw [hP, image_insert, image_insert, image_singleton, hc0, hct, insert_eq_of_mem
      (mem_insert_self _ _)]
  · rw [csize_eq_of ({0, t} : Finset (Fin 22)) hc1 fun v hv h => ?_]
    · rw [card_insert_of_notMem (by rw [mem_singleton]; exact fun e => ht0 e.symm), card_singleton]
    by_cases hvo : v = o
    · exact hne (by rw [← h, hvo])
    · have hvP : v ∉ P3 := by
        rw [hP, mem_insert, mem_insert, mem_singleton]
        rintro (e | e | e)
        · exact hv (mem_insert.mpr (Or.inl e))
        · exact hv (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))
        · exact hvo e
      exact hvP ((comp_P3 v).mpr (by rw [← comp_cl θ v, h, hcompt]))
  · rw [csize_eq_of ({o} : Finset (Fin 22)) (fun v hv => by rw [mem_singleton.mp hv])
      fun v hv h => ?_, card_singleton]
    by_cases hv0t : v ∈ ({0, t} : Finset (Fin 22))
    · exact hne (by rw [← hc1 v hv0t, h])
    · have hvP : v ∉ P3 := by
        rw [hP, mem_insert, mem_insert, mem_singleton]
        rintro (e | e | e)
        · exact hv0t (mem_insert.mpr (Or.inl e))
        · exact hv0t (mem_insert.mpr (Or.inr (mem_singleton.mpr e)))
        · exact hv (mem_singleton.mpr e)
      exact hvP ((comp_P3 v).mpr (by rw [← comp_cl θ v, h, hcompm]))

lemma P_split {θ : Θ} (h : ¬ pm θ) :
    ∃ T m, T ≠ m ∧ P3.image (cl θ) = {T, m} ∧ csize (cl θ) T = 2 ∧ csize (cl θ) m = 1 := by
  have hPne : (tok unitW P3).Nonempty := tok_nonempty unitW_pos ⟨0, by decide⟩
  obtain ⟨hTP, htop⟩ := top_spec θ P3 hPne
  set T := (maxTok θ (tok unitW P3) hPne).1
  have hT0 : T ≠ 0 := fun e => h (by show above θ (tok unitW P3) (utok 0) = 0; rw [← e]; exact htop)
  have hcases : ∀ t ∈ P3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
  rcases hcases T hTP hT0 with h1 | h2
  · rw [h1] at htop
    exact P_split_of cnbhd_1 cnbhd_2 (by decide) (by decide) (by decide) (by decide) (by decide)
      htop
  · rw [h2] at htop
    exact P_split_of cnbhd_2 cnbhd_1 (by decide) (by decide) (by decide) (by decide) (by decide)
      htop


/-! #### Positions -/

/-- A cluster of the hub's component of size at least five has only the hub's component's
clusters before it. -/
lemma cpos_J_label {θ : Θ} {key : Fin 22 → ℕ} {k : Fin 22} (hk : 5 ≤ csize (cl θ) k) :
    cpos (cl θ) key k = ((J.image (cl θ)).filter fun k' =>
      csize (cl θ) k < csize (cl θ) k' ∨
        (csize (cl θ) k' = csize (cl θ) k ∧ key k' < key k)).card := by
  refine cpos_of_split_small _ _ (image_univ' θ) fun k' hk' => ?_
  rcases mem_union.mp hk' with h | h
  · have := csize_le_three θ (comp_image_P3 h); omega
  · rcases mem_insert.mp h with rfl | h
    · rw [csize_K4a]; omega
    · rw [mem_singleton.mp h, csize_K4b]; omega

/-- A cluster of the path (size at most three) has every `K₄` and hub-component cluster before
it. -/
lemma cpos_P3_label {θ : Θ} {key : Fin 22 → ℕ} {k : Fin 22} (hk : csize (cl θ) k ≤ 3)
    (hJ : ∀ k' ∈ J.image (cl θ), 5 ≤ csize (cl θ) k') :
    cpos (cl θ) key k = ((P3.image (cl θ)).filter fun k' =>
      csize (cl θ) k < csize (cl θ) k' ∨
        (csize (cl θ) k' = csize (cl θ) k ∧ key k' < key k)).card
      + ((J.image (cl θ)).card + 2) := by
  rw [cpos_of_split _ _ (image_univ θ) (disj_P3 θ) fun k' hk' => ?_, card_right]
  rcases mem_insert.mp hk' with rfl | hk'
  · rw [csize_K4a]; omega
  rcases mem_insert.mp hk' with rfl | hk'
  · rw [csize_K4b]; omega
  · have := hJ k' hk'; omega

lemma J5_merged {θ : Θ} (h : jm θ) : ∀ k' ∈ J.image (cl θ), 5 ≤ csize (cl θ) k' := by
  rw [(J_merged h).1]; intro k' hk'; rw [mem_singleton.mp hk', (J_merged h).2]; omega

/-- The four cases: which components are one cluster, and where their clusters sit. -/
lemma case_mm {θ : Θ} (key : Fin 22 → ℕ) (hj : jm θ) (hp : pm θ) :
    P3.image (cl θ) = {0} ∧ J.image (cl θ) = {11} ∧ cpos (cl θ) key 0 = 3 ∧
      cpos (cl θ) key 11 = 0 := by
  obtain ⟨hJi, hs11⟩ := J_merged hj
  obtain ⟨hPi, hs0⟩ := P_merged hp
  refine ⟨hPi, hJi, ?_, ?_⟩
  · rw [cpos_P3_label hs0.le (J5_merged hj), hPi, filter_prec_self, hJi]; rfl
  · rw [cpos_J_label (by omega), hJi, filter_prec_self]; rfl

lemma case_ms {θ : Θ} (key : Fin 22 → ℕ) (hj : jm θ) (hp : ¬ pm θ) :
    ∃ T m, T ≠ m ∧ P3.image (cl θ) = {T, m} ∧ J.image (cl θ) = {11} ∧
      cpos (cl θ) key T = 3 ∧ cpos (cl θ) key m = 4 ∧ cpos (cl θ) key 11 = 0 := by
  obtain ⟨hJi, hs11⟩ := J_merged hj
  obtain ⟨T, m, hne, hPi, hsT, hsm⟩ := P_split hp
  have hpair := filter_prec_pair (key := key) hne (by omega : csize (cl θ) m < csize (cl θ) T)
  refine ⟨T, m, hne, hPi, hJi, ?_, ?_, ?_⟩
  · rw [cpos_P3_label (by omega) (J5_merged hj), hPi, hpair.1, hJi]; rfl
  · rw [cpos_P3_label (by omega) (J5_merged hj), hPi, hpair.2, hJi]; rfl
  · rw [cpos_J_label (by omega), hJi, filter_prec_self]; rfl

lemma case_sm {θ : Θ} (key : Fin 22 → ℕ) (hj : ¬ jm θ) (hp : pm θ) :
    ∃ T m, T ≠ m ∧ P3.image (cl θ) = {0} ∧ J.image (cl θ) = {T, m} ∧
      cpos (cl θ) key 0 = 4 ∧ cpos (cl θ) key T = 0 ∧ cpos (cl θ) key m = 1 := by
  obtain ⟨T, m, hne, hJi, hsT, hsm⟩ := J_split hj
  obtain ⟨hPi, hs0⟩ := P_merged hp
  have hJ5 : ∀ k' ∈ J.image (cl θ), 5 ≤ csize (cl θ) k' := by
    rw [hJi]; intro k' hk'
    rcases mem_insert.mp hk' with rfl | hk'
    · omega
    · rw [mem_singleton.mp hk']; omega
  have hpair := filter_prec_pair (key := key) hne (by omega : csize (cl θ) m < csize (cl θ) T)
  refine ⟨T, m, hne, hPi, hJi, ?_, ?_, ?_⟩
  · rw [cpos_P3_label hs0.le hJ5, hPi, filter_prec_self, hJi, card_pair hne]; rfl
  · rw [cpos_J_label (by omega), hJi, hpair.1]; rfl
  · rw [cpos_J_label (by omega), hJi, hpair.2]; rfl

lemma case_ss {θ : Θ} (key : Fin 22 → ℕ) (hj : ¬ jm θ) (hp : ¬ pm θ) :
    ∃ T m T' m', P3.image (cl θ) = {T, m} ∧ J.image (cl θ) = {T', m'} ∧
      cpos (cl θ) key T = 4 ∧ cpos (cl θ) key m = 5 ∧ cpos (cl θ) key T' = 0 ∧
      cpos (cl θ) key m' = 1 := by
  obtain ⟨T', m', hne', hJi, hsT', hsm'⟩ := J_split hj
  obtain ⟨T, m, hne, hPi, hsT, hsm⟩ := P_split hp
  have hJ5 : ∀ k' ∈ J.image (cl θ), 5 ≤ csize (cl θ) k' := by
    rw [hJi]; intro k' hk'
    rcases mem_insert.mp hk' with rfl | hk'
    · omega
    · rw [mem_singleton.mp hk']; omega
  have hpair := filter_prec_pair (key := key) hne (by omega : csize (cl θ) m < csize (cl θ) T)
  have hpair' := filter_prec_pair (key := key) hne'
    (by omega : csize (cl θ) m' < csize (cl θ) T')
  refine ⟨T, m, T', m', hPi, hJi, ?_, ?_, ?_, ?_⟩
  · rw [cpos_P3_label (by omega) hJ5, hPi, hpair.1, hJi, card_pair hne']; rfl
  · rw [cpos_P3_label (by omega) hJ5, hPi, hpair.2, hJi, card_pair hne']; rfl
  · rw [cpos_J_label (by omega), hJi, hpair'.1]; rfl
  · rw [cpos_J_label (by omega), hJi, hpair'.2]; rfl


/-! #### Conditional exposure probabilities -/

/-- The pair coins. -/
noncomputable abbrev Dc : FiniteDesign (Fin (Fintype.card (Fin 22)) → Bool) :=
  design (C := Fin (Fintype.card (Fin 22))) (1 / 2) (by norm_num) (by norm_num)

/-- The coins of pairs `0`, `1`, `2`. -/
def m0 : Fin (Fintype.card (Fin 22)) := ⟨0, by decide⟩
/-- The coin of pair `1`. -/
def m1 : Fin (Fintype.card (Fin 22)) := ⟨1, by decide⟩
/-- The coin of pair `2`. -/
def m2 : Fin (Fintype.card (Fin 22)) := ⟨2, by decide⟩

lemma m01 : m0 ≠ m1 := by decide
lemma m02 : m0 ≠ m2 := by decide
lemma m12 : m1 ≠ m2 := by decide

/-- Unit `0` is exposed to arm `x`: every cluster of the path gets `x`. -/
abbrev EvI (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) (b : Fin (Fintype.card (Fin 22)) → Bool) :
    Prop :=
  ∀ k ∈ P3.image (cl θ), pairedArm (cl θ) (key θ) b k = x

/-- Unit `11` is exposed to arm `x`: every cluster of the hub's component gets `x`. -/
abbrev EvJ (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) (b : Fin (Fintype.card (Fin 22)) → Bool) :
    Prop :=
  ∀ k ∈ J.image (cl θ), pairedArm (cl θ) (key θ) b k = x

/-- The conditional exposure probability of `0` given the ranking. -/
noncomputable def fI (θ : Θ) : ℝ :=
  if jm θ then (if pm θ then 1 / 2 else 1 / 4) else (if pm θ then 1 / 2 else 0)

/-- The conditional exposure probability of `11` given the ranking. -/
noncomputable def fJ (θ : Θ) : ℝ := if jm θ then 1 / 2 else 0

/-- The conditional joint exposure probability given the ranking. -/
noncomputable def fIJ (θ : Θ) : ℝ := if jm θ then (if pm θ then 1 / 4 else 1 / 8) else 0

lemma cond (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) :
    Dc.Pr (EvI key x θ) = fI θ ∧ Dc.Pr (EvJ key x θ) = fJ θ ∧
      Dc.Pr (fun b => EvI key x θ b ∧ EvJ key x θ b) = fIJ θ := by
  unfold fI fJ fIJ
  by_cases hj : jm θ <;> by_cases hp : pm θ
  · obtain ⟨hPi, hJi, h0, h11⟩ := case_mm (key θ) hj hp
    have e0 := arm_odd h0 (by norm_num) m1 rfl
    have e11 := arm_even h11 (by norm_num) m0 rfl
    simp only [if_pos hj, if_pos hp]
    refine ⟨?_, ?_, ?_⟩
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m1 = !x) fun b => by
        simp only [EvI, hPi, mem_singleton, forall_eq]; exact e0 b x, Pr_coin1]
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m0 = x) fun b => by
        simp only [EvJ, hJi, mem_singleton, forall_eq]; exact e11 b x, Pr_coin1]
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m0 = x ∧ b m1 = !x) fun b => by
        simp only [EvI, EvJ, hPi, hJi, mem_singleton, forall_eq]
        rw [e0 b x, e11 b x]; exact and_comm, Pr_coin2 m01]
  · obtain ⟨T, m, hne, hPi, hJi, hT, hm, h11⟩ := case_ms (key θ) hj hp
    have eT := arm_odd hT (by norm_num) m1 rfl
    have em := arm_even hm (by norm_num) m2 rfl
    have e11 := arm_even h11 (by norm_num) m0 rfl
    simp only [if_pos hj, if_neg hp]
    refine ⟨?_, ?_, ?_⟩
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m1 = !x ∧ b m2 = x) fun b => by
        simp only [EvI, hPi, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        rw [eT b x, em b x], Pr_coin2 m12]
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m0 = x) fun b => by
        simp only [EvJ, hJi, mem_singleton, forall_eq]; exact e11 b x, Pr_coin1]
    · rw [FiniteDesign.Pr_congr _ _ (fun b => b m0 = x ∧ b m1 = !x ∧ b m2 = x) fun b => by
        simp only [EvI, EvJ, hPi, hJi, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
        rw [eT b x, em b x, e11 b x]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩,
        Pr_coin3 m01 m02 m12]
  · obtain ⟨T, m, hne, hPi, hJi, h0, hT, hm⟩ := case_sm (key θ) hj hp
    have e0 := arm_even h0 (by norm_num) m2 rfl
    have eT := arm_even hT (by norm_num) m0 rfl
    have em := arm_odd hm (by norm_num) m0 rfl
    have hJno : ∀ b, ¬ EvJ key x θ b := fun b hb => by
      simp only [EvJ, hJi, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hb
      rw [eT b x, em b x] at hb
      exact not_both b hb
    simp only [if_neg hj, if_pos hp]
    refine ⟨?_, Pr_coins_false _ hJno, Pr_coins_false _ fun b hb => hJno b hb.2⟩
    rw [FiniteDesign.Pr_congr _ _ (fun b => b m2 = x) fun b => by
      simp only [EvI, hPi, mem_singleton, forall_eq]; exact e0 b x, Pr_coin1]
  · obtain ⟨T, m, T', m', hPi, hJi, hT, hm, hT', hm'⟩ := case_ss (key θ) hj hp
    have eT := arm_even hT (by norm_num) m2 rfl
    have em := arm_odd hm (by norm_num) m2 rfl
    have eT' := arm_even hT' (by norm_num) m0 rfl
    have em' := arm_odd hm' (by norm_num) m0 rfl
    have hIno : ∀ b, ¬ EvI key x θ b := fun b hb => by
      simp only [EvI, hPi, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hb
      rw [eT b x, em b x] at hb
      exact not_both b hb
    have hJno : ∀ b, ¬ EvJ key x θ b := fun b hb => by
      simp only [EvJ, hJi, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hb
      rw [eT' b x, em' b x] at hb
      exact not_both b hb
    simp only [if_neg hj, if_neg hp]
    exact ⟨Pr_coins_false _ hIno, Pr_coins_false _ hJno, Pr_coins_false _ fun b hb => hIno b hb.1⟩


/-! #### Averaging over the ranking -/

lemma utok11_mem : utok (11 : Fin 22) ∈ tok unitW J := mem_tok.mpr (by decide)
lemma utok0_mem : utok (0 : Fin 22) ∈ tok unitW P3 := mem_tok.mpr (by decide)
lemma card_tok_J : (tok (unitW : Fin 22 → ℕ) J).card = 11 := by rw [card_tok]; rfl
lemma card_tok_P3 : (tok (unitW : Fin 22 → ℕ) P3).card = 3 := by rw [card_tok]; rfl

/-- The hub's component is one cluster with probability `1/11`. -/
lemma Pr_jm : (rankDesign (Tok (unitW : Fin 22 → ℕ))).Pr jm = 1 / 11 := by
  rw [Pr_above (tok unitW J) utok11_mem (by rw [card_tok_J]; omega), card_tok_J]
  norm_num

/-- The path is one cluster with probability `1/3`. -/
lemma Pr_pm : (rankDesign (Tok (unitW : Fin 22 → ℕ))).Pr pm = 1 / 3 := by
  rw [Pr_above (tok unitW P3) utok0_mem (by rw [card_tok_P3]; omega), card_tok_P3]
  norm_num

/-- The two components are clustered independently (block independence). -/
lemma E_jm_pm : (rankDesign (Tok (unitW : Fin 22 → ℕ))).E
    (fun θ => FiniteDesign.ind jm θ * FiniteDesign.ind pm θ) = 1 / 11 * (1 / 3) := by
  rw [E_mul_of_orderLocal (A := tok unitW J) (B := tok unitW P3) (tok_disjoint (by decide))
    (fun θ θ' h => by simp only [FiniteDesign.ind, jm, above_congr h utok11_mem])
    (fun θ θ' h => by simp only [FiniteDesign.ind, pm, above_congr h utok0_mem]),
    FiniteDesign.E_ind, FiniteDesign.E_ind, Pr_jm, Pr_pm]

lemma fI_eq (θ : Θ) : fI θ = 1 / 2 * FiniteDesign.ind pm θ + 1 / 4 * FiniteDesign.ind jm θ
    - 1 / 4 * (FiniteDesign.ind jm θ * FiniteDesign.ind pm θ) := by
  unfold fI FiniteDesign.ind; split_ifs <;> norm_num

lemma fJ_eq (θ : Θ) : fJ θ = 1 / 2 * FiniteDesign.ind jm θ := by
  unfold fJ FiniteDesign.ind; split_ifs <;> norm_num

lemma fIJ_eq (θ : Θ) : fIJ θ = 1 / 8 * FiniteDesign.ind jm θ
    + 1 / 8 * (FiniteDesign.ind jm θ * FiniteDesign.ind pm θ) := by
  unfold fIJ FiniteDesign.ind; split_ifs <;> norm_num

lemma clusSet_0 (θ : Θ) : clusSet graph (hopMax graph unitW θ) 0 = P3.image (cl θ) := by
  rw [clusSet, cnbhd_0]; rfl

lemma clusSet_11 (θ : Θ) : clusSet graph (hopMax graph unitW θ) 11 = J.image (cl θ) := by
  rw [clusSet, cnbhd_11]; rfl

/-- `Pr_congr` with the decidability instances read off the goal. -/
lemma Pr_congr_inst {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {A B : Ω → Prop}
    (iA : DecidablePred A) (iB : DecidablePred B) (h : ∀ z, A z ↔ B z) :
    @FiniteDesign.Pr Ω _ D A iA = @FiniteDesign.Pr Ω _ D B iB :=
  @FiniteDesign.Pr_congr Ω _ D A B iA iB h

lemma condI (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) :
    expProb Dc (fun b => crAssign graph unitW key (θ, b)) (fullExp graph x) 0 = fI θ := by
  rw [cr_expProb_cond, ← (cond key x θ).1]
  exact Pr_congr_inst _ _ _ fun b => by rw [clusSet_0]; exact Iff.rfl

lemma condJ (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) :
    expProb Dc (fun b => crAssign graph unitW key (θ, b)) (fullExp graph x) 11 = fJ θ := by
  rw [cr_expProb_cond, ← (cond key x θ).2.1]
  exact Pr_congr_inst _ _ _ fun b => by rw [clusSet_11]; exact Iff.rfl

lemma condIJ (key : Θ → Fin 22 → ℕ) (x : Bool) (θ : Θ) :
    jointProb Dc (fun b => crAssign graph unitW key (θ, b)) (fullExp graph x) (fullExp graph x)
      0 11 = fIJ θ := by
  rw [cr_jointProb_cond, ← (cond key x θ).2.2]
  exact Pr_congr_inst _ _ _ fun b => by rw [clusSet_0, clusSet_11]; exact Iff.rfl

end B6Complete

open B6Complete in
/-- **Lemma B.6 fails under the paper's complete randomization.** Under RGCR with 1-hop-max and
complete randomization at `p = 1/2` (clusters paired by size, ties broken by [any key](hyp:key)),
on [the 22-unit graph `B6Complete.graph`](goal) the path's center `0` and the hub `11` are more
than four hops apart (different components), yet for [either arm](hyp:x)
`Pr(E₀) = 2/11`, `Pr(E₁₁) = 1/22` and `Pr(E₀ ∩ E₁₁) = 1/66 > 1/121 = Pr(E₀) Pr(E₁₁)`. The
paper's claim `Pr(Eᵢ ∩ Eⱼ) ≤ Pr(Eᵢ) Pr(Eⱼ)` for `dist(i, j) > 4` is false. -/
theorem jointProb_cr_far_counterexample (key : Θ → Fin 22 → ℕ) (x : Bool) :
    (11 : Fin 22) ∉ graph.ball 4 0 ∧
      expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 0 = 2 / 11 ∧
      expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 11 = 1 / 22 ∧
      jointProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) (fullExp graph x)
        0 11 = 1 / 66 ∧
      expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 0
          * expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 11
        < jointProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x)
          (fullExp graph x) 0 11 := by
  have hI : expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 0
      = 2 / 11 := by
    unfold crDesign
    rw [expProb_mixDesign]
    refine (FiniteDesign.E_congr _ (condI key x)).trans ?_
    rw [FiniteDesign.E_congr _ fI_eq, FiniteDesign.E_sub, FiniteDesign.E_add,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
      FiniteDesign.E_ind, FiniteDesign.E_ind, Pr_jm, Pr_pm, E_jm_pm]
    norm_num
  have hJ : expProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x) 11
      = 1 / 22 := by
    unfold crDesign
    rw [expProb_mixDesign]
    refine (FiniteDesign.E_congr _ (condJ key x)).trans ?_
    rw [FiniteDesign.E_congr _ fJ_eq, FiniteDesign.E_const_mul, FiniteDesign.E_ind, Pr_jm]
    norm_num
  have hIJ : jointProb (crDesign unitW) (crAssign graph unitW key) (fullExp graph x)
      (fullExp graph x) 0 11 = 1 / 66 := by
    unfold crDesign
    rw [jointProb_mixDesign]
    refine (FiniteDesign.E_congr _ (condIJ key x)).trans ?_
    rw [FiniteDesign.E_congr _ fIJ_eq, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul, FiniteDesign.E_ind, Pr_jm, E_jm_pm]
    norm_num
  refine ⟨eleven_not_mem_ball, hI, hJ, hIJ, ?_⟩
  rw [hI, hJ, hIJ]
  norm_num

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias lemma_B_6_complete_counterexample := jointProb_cr_far_counterexample

end ExperimentLib
