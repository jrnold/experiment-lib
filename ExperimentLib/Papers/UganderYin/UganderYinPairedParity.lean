/-
JRN-559: Ugander & Yin (2023), Theorems 4.6 and 4.9 fail for the paper's complete randomization
when ties in cluster size are broken by label index (arXiv:2009.02297, §3–4).

The family: `m` copies of a four-unit component with units `a = 0`, `c = 1`, `b₁ = 2`, `b₂ = 3`
and edges `a - c`, `c - b₁`, `c - b₂`, `b₁ - b₂` (`graph m` on `Fin m × Fin 4`), unit weights,
RGCR with 1-hop-max and the paper's paired complete randomization (`crDesign`, `crAssign` from
`UganderYinComplete`), ties broken by the label's index `4k + j` (`idx`, a constant key).

* `valid_cases`: a component is one cluster of four (top draw at `c`), clusters of three and one
  (top at `b₁` or `b₂`), or two clusters of two (top at `a`).
* `cpos_A0`, `cpos_A1`: the two size-2 clusters of an `a`-top component sit at positions `p` and
  `p + 1` with `p = nN + 2 · #(earlier a-top components)`, where `nN` counts the components whose
  top is not `a`. `condB`: given the ranking, `b₁` and `b₂` are exposed with probability `1/2`
  if `a` is not the top, else `1/4` or `0` as `nN` is odd or even (`ub`): one parity bit shared
  by every component.
* `E_top`, `E_prod_top`: under the uniform ranking the components' top units are i.i.d. uniform
  (rotating each component's tokens is a bijection of rankings).
* `var_hatY_ge_exact`: with responses `1` at `b₁, b₂` and `0` at `a, c` (`yb`), for either arm,
  `Var Ŷ ≥ (Cov(u_b, V)/π_b)²` with `V = 1[nN odd]`, `ρ = (-1/2)ᵐ`,
  `Cov(u_b, V) = 1/64 − 9ρ/64 + ρ²/32` and `π_b = 13/32 + ρ/16` (law of total variance, then
  `Var Z ≥ 4 Cov(Z, V)²` since `Var V ≤ 1/4`). The limit is `1/676`.
* `var_hatY_ge`: `Var Ŷ ≥ 1/4000` for every `m ≥ 1` (`≥ 1/1400` for `m ≥ 5`), so `Var Ŷ` does not
  tend to zero on this bounded-degree family.
* `var_hatY_bound_counterexample`: for `m ≥ 11201`, `Var Ŷ` exceeds Theorem 4.6's bound
  `(1/n²) ∑ᵢ Ȳ² |B₄(i)|/πᵢ ≤ 8/m` (`sum_ball_div_expProb_le`, from `|B₄(i)| ≤ 4` and `πᵢ ≥ 1/8`,
  `expProb_ge`). The threshold is loose: for these responses the conditional-variance lower bound
  already exceeds the bound from `m = 1854`, and with responses also at `c` from `m = 650`
  (Python, `experiments/ugander_yin_paired_exact.py`).
* `var_htExp_consistency_counterexample`: the family has maximum degree 3 and restricted growth
  `κ = 4`, and with `Yᵢ(1) = yᵢ`, `Yᵢ(0) = 0` (properly specified, in `[0, 1]`) the HT estimator of
  the global effect is `Ŷ¹`, so `Var τ̂ ≥ 1/4000` while Theorem 4.9 claims `Var τ̂ → 0`. Theorems
  4.7–4.8 (variance `O(1/n)`) fail with it.
* `var_hatY_spectral_counterexample`, `var_htExp_spectral_counterexample`: every 2-ball is the
  whole component, so the spectral weights are uniform (`λ* = 4`), and the bounds of Theorems
  4.14–4.15, `512/m` and `2048/m`, fail for `m ≥ 716801` and `m ≥ 2867201`.

Not covered: ties broken at random (here the parity effect vanishes; finding 3d of the note shows
that Theorem 4.6 fails for every tie rule on another family, not in Lean), and the paper's
independent randomization, for which Theorems 4.6–4.9 hold (`UganderYinVariance`,
`UganderYinAsymptotic`).

See `docs/notes/ugander-yin-proof-check.md` (findings 3a and 3d) and
`experiments/ugander_yin_paired_exact.py`.
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYinComplete
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (E_uniformDesign_comp)

namespace ExperimentLib

namespace PairedParity

variable {m : ℕ}

/-! ### The graph: `m` copies of a four-unit component -/

/-- Adjacency inside a component, with units `a = 0`, `c = 1`, `b₁ = 2`, `b₂ = 3`: the edges are
`a - c`, `c - b₁`, `c - b₂` and `b₁ - b₂`. -/
def ladj (i j : Fin 4) : Bool := decide (i ≠ j ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1))

lemma ladj_symm : ∀ i j : Fin 4, ladj i j = ladj j i := by decide

/-- The closed neighborhood of a unit inside its component. -/
def lnb (j : Fin 4) : Finset (Fin 4) := univ.filter fun l => l = j ∨ ladj j l = true

lemma lnb_symm : ∀ j l : Fin 4, l ∈ lnb j ↔ j ∈ lnb l := by decide

lemma lnb_self : ∀ j : Fin 4, j ∈ lnb j := by decide

lemma lnb_two_eq_three : lnb 2 = lnb 3 := by decide

/-- **The graph** on `Fin m × Fin 4`: unit `(k, j)` is unit `j` of component `k`. -/
def graph (m : ℕ) : Graph (Fin m × Fin 4) where
  N u := univ.filter fun v => v.1 = u.1 ∧ ladj u.2 v.2 = true
  symm u v := by
    simp only [mem_filter, mem_univ, true_and]
    rw [ladj_symm]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  irrefl u := by simp [ladj]

lemma mem_cnbhd_iff {u v : Fin m × Fin 4} :
    v ∈ (graph m).cnbhd u ↔ v.1 = u.1 ∧ v.2 ∈ lnb u.2 := by
  rw [Graph.mem_cnbhd]
  simp only [graph, lnb, mem_filter, mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr ⟨h1, h2⟩

/-- The units of component `k`. -/
def blk (k : Fin m) : Finset (Fin m × Fin 4) := ({k} : Finset (Fin m)) ×ˢ univ

lemma mem_blk {k : Fin m} {u : Fin m × Fin 4} : u ∈ blk k ↔ u.1 = k := by
  rw [blk, mem_product]; simp

lemma card_blk (k : Fin m) : (blk k).card = 4 := by simp [blk]

lemma cnbhd_sub_blk (u : Fin m × Fin 4) : (graph m).cnbhd u ⊆ blk u.1 := fun _ hv =>
  mem_blk.mpr (mem_cnbhd_iff.mp hv).1

/-- Every ball stays inside its component. -/
lemma ball_sub_blk (r : ℕ) (u : Fin m × Fin 4) : (graph m).ball r u ⊆ blk u.1 := by
  induction r with
  | zero => intro _ hv; rw [Graph.ball_zero, mem_singleton] at hv; rw [hv]; exact mem_blk.mpr rfl
  | succ r ih =>
    intro v hv
    obtain ⟨w, hw, hv⟩ := (Graph.mem_ball_succ _).mp hv
    have h1 := mem_blk.mp (ih hw)
    have h2 := (mem_cnbhd_iff.mp hv).1
    exact mem_blk.mpr (h2.trans h1)

lemma card_ball_le (r : ℕ) (u : Fin m × Fin 4) : ((graph m).ball r u).card ≤ 4 :=
  (card_le_card (ball_sub_blk r u)).trans (card_blk u.1).le

/-! ### The top unit of each component -/

/-- A ranking of the unit tokens. -/
abbrev Θ (m : ℕ) := Ranking (Tok (unitW : Fin m × Fin 4 → ℕ))

lemma tok_blk_nonempty (k : Fin m) : (tok (unitW : Fin m × Fin 4 → ℕ) (blk k)).Nonempty :=
  tok_nonempty unitW_pos ⟨(k, 0), mem_blk.mpr rfl⟩

lemma card_tok_blk (k : Fin m) : (tok (unitW : Fin m × Fin 4 → ℕ) (blk k)).card = 4 := by
  rw [card_tok]; simp [unitW, card_blk]

/-- The [position of the top-ranked unit of component `k`](goal) under [a ranking](hyp:θ). -/
noncomputable def top (θ : Θ m) (k : Fin m) : Fin 4 :=
  (maxTok θ (tok unitW (blk k)) (tok_blk_nonempty k)).1.2

lemma top_unit (θ : Θ m) (k : Fin m) :
    (maxTok θ (tok unitW (blk k)) (tok_blk_nonempty k)).1 = (k, top θ k) := by
  have h := mem_blk.mp (mem_tok.mp (maxTok_mem θ _ (tok_blk_nonempty k)))
  exact Prod.ext h rfl

/-- [`top θ k = j`](goal) exactly when unit `(k, j)` has nothing above it in its component. -/
lemma top_iff (θ : Θ m) (k : Fin m) (j : Fin 4) :
    top θ k = j ↔ above θ (tok unitW (blk k)) (utok (k, j)) = 0 := by
  have hmem : utok (k, j) ∈ tok (unitW : Fin m × Fin 4 → ℕ) (blk k) :=
    mem_tok.mpr (mem_blk.mpr rfl)
  rw [← maxTok_eq_iff θ _ (tok_blk_nonempty k) hmem]
  constructor
  · intro h
    rw [← utok_fst (maxTok θ _ _), top_unit, h]
  · intro h
    unfold top; rw [h]; rfl

lemma top_above (θ : Θ m) (k : Fin m) :
    above θ (tok unitW (blk k)) (utok (k, top θ k)) = 0 := (top_iff θ k _).mp rfl

/-! ### The clustering, component by component -/

/-- The 1-hop-max clustering. -/
noncomputable abbrev cl (θ : Θ m) : Fin m × Fin 4 → Fin m × Fin 4 := hopMax (graph m) unitW θ

/-- The [local pattern of component `k`](goal): unit `j` joins the cluster labeled
`(k, pat θ k j)`. -/
noncomputable def pat (θ : Θ m) (k : Fin m) (j : Fin 4) : Fin 4 := (cl θ (k, j)).2

lemma cl_eq (θ : Θ m) (k : Fin m) (j : Fin 4) : cl θ (k, j) = (k, pat θ k j) := by
  have h := mem_cnbhd_iff.mp (hopMax_mem_cnbhd (graph m) unitW_pos θ (k, j))
  exact Prod.ext h.1 rfl

lemma pat_mem (θ : Θ m) (k : Fin m) (j : Fin 4) : pat θ k j ∈ lnb j :=
  (mem_cnbhd_iff.mp (hopMax_mem_cnbhd (graph m) unitW_pos θ (k, j))).2

lemma pat_top (θ : Θ m) (k : Fin m) (j : Fin 4) (h : top θ k ∈ lnb j) :
    pat θ k j = top θ k := by
  have := hopMax_eq_of_above (graph m) θ (t := (k, top θ k)) (u := (k, j))
    (cnbhd_sub_blk (k, j)) (mem_cnbhd_iff.mpr ⟨rfl, h⟩) (top_above θ k)
  unfold pat cl; rw [this]

lemma pat_23 (θ : Θ m) (k : Fin m) : pat θ k 2 = pat θ k 3 := by
  have : (graph m).cnbhd (k, 2) = (graph m).cnbhd (k, 3) := by
    ext v; rw [mem_cnbhd_iff, mem_cnbhd_iff, lnb_two_eq_three]
  unfold pat cl; rw [hopMax_congr (graph m) unitW_pos θ this]

/-- The local patterns a clustering can produce, given the top unit `t` of the component. -/
def Valid (t : Fin 4) (P : Fin 4 → Fin 4) : Prop :=
  (∀ j, P j ∈ lnb j) ∧ (∀ j, t ∈ lnb j → P j = t) ∧ P 2 = P 3

lemma valid_pat (θ : Θ m) (k : Fin m) : Valid (top θ k) (pat θ k) :=
  ⟨pat_mem θ k, pat_top θ k, pat_23 θ k⟩

lemma fin4_cases (P : Fin 4 → Fin 4) : P = ![P 0, P 1, P 2, P 3] := by
  funext j; fin_cases j <;> rfl

/-- **The eight patterns.** Top at `c`: one cluster of four. Top at `b₁` or `b₂`: clusters of
three and one. Top at `a`: two clusters of two. -/
lemma valid_cases {t : Fin 4} {P : Fin 4 → Fin 4} (h : Valid t P) :
    (t = 1 ∧ P = ![1, 1, 1, 1]) ∨
    (t = 2 ∧ (P = ![0, 2, 2, 2] ∨ P = ![1, 2, 2, 2])) ∨
    (t = 3 ∧ (P = ![0, 3, 3, 3] ∨ P = ![1, 3, 3, 3])) ∨
    (t = 0 ∧ (P = ![0, 0, 1, 1] ∨ P = ![0, 0, 2, 2] ∨ P = ![0, 0, 3, 3])) := by
  obtain ⟨hmem, htop, h23⟩ := h
  rw [fin4_cases P]
  have m0 := hmem 0
  have m2 := hmem 2
  have l0 : lnb 0 = {0, 1} := by decide
  have l2 : lnb 2 = {1, 2, 3} := by decide
  rw [l0] at m0; rw [l2] at m2
  simp only [mem_insert, mem_singleton] at m0 m2
  fin_cases t
  · have e0 := htop 0 (by decide); have e1 := htop 1 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at e0 e1
    rw [e0, e1, ← h23]
    rcases m2 with e | e | e <;> rw [e] <;> simp
  · have e0 := htop 0 (by decide); have e1 := htop 1 (by decide)
    have e2 := htop 2 (by decide); have e3 := htop 3 (by decide)
    simp only [Fin.mk_one, Fin.isValue] at e0 e1 e2 e3
    rw [e0, e1, e2, e3]; simp
  · have e1 := htop 1 (by decide); have e2 := htop 2 (by decide); have e3 := htop 3 (by decide)
    simp only [Fin.reduceFinMk, Fin.isValue] at e1 e2 e3
    rw [e1, e2, e3]
    rcases m0 with e | e <;> rw [e] <;> simp
  · have e1 := htop 1 (by decide); have e2 := htop 2 (by decide); have e3 := htop 3 (by decide)
    simp only [Fin.reduceFinMk, Fin.isValue] at e1 e2 e3
    rw [e1, e2, e3]
    rcases m0 with e | e <;> rw [e] <;> simp


/-! ### Cluster sizes and positions in the size order -/

/-- The [number of units of a local pattern in cluster `l`](goal). -/
def lcount (P : Fin 4 → Fin 4) (l : Fin 4) : ℕ := (univ.filter fun j => P j = l).card

lemma csize_eq (θ : Θ m) (k : Fin m) (l : Fin 4) :
    csize (cl θ) (k, l) = lcount (pat θ k) l := by
  unfold csize lcount
  refine card_nbij' (fun v => v.2) (fun j => (k, j)) ?_ ?_ ?_ ?_
  · rintro ⟨k', j⟩ hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv ⊢
    rw [cl_eq, Prod.mk.injEq] at hv
    obtain ⟨rfl, h⟩ := hv; exact h
  · intro j hj
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    rw [cl_eq, hj]
  · rintro ⟨k', j⟩ hv
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hv
    rw [cl_eq, Prod.mk.injEq] at hv
    rw [hv.1]
  · intro j _; rfl

lemma image_cl (θ : Θ m) :
    univ.image (cl θ) = univ.biUnion fun k => (univ.image (pat θ k)).image (Prod.mk k) := by
  ext ⟨k, l⟩
  simp only [mem_image, mem_univ, true_and, mem_biUnion]
  constructor
  · rintro ⟨⟨k', j⟩, h⟩
    rw [cl_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨k', pat θ k' j, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨k', l', ⟨j, rfl⟩, h⟩
    exact ⟨(k', j), by rw [cl_eq, h]⟩

/-- Counting labels component by component. -/
lemma card_filter_image_cl (θ : Θ m) (Q : Fin m × Fin 4 → Prop) [DecidablePred Q] :
    ((univ.image (cl θ)).filter Q).card
      = ∑ k, ((univ.image (pat θ k)).filter fun l => Q (k, l)).card := by
  rw [image_cl, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [filter_image, card_image_of_injective _ fun a b h => (Prod.mk.inj h).2]
  · intro k _ k' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_image] at hu hu'
    obtain ⟨⟨l, _, rfl⟩, _⟩ := hu
    obtain ⟨⟨l', _, h⟩, _⟩ := hu'
    exact hne (Prod.mk.inj h).1.symm

/-- **Ties broken by label index**: the key of unit `(k, j)` is its index `4k + j`. -/
def idx (u : Fin m × Fin 4) : ℕ := 4 * u.1.val + u.2.val

/-- The number of clusters of a component that come before a size-2 cluster, given whether the
component comes before it in the index order: a component with top at `c` or `b` has one bigger
cluster, a component with top at `a` has two clusters of size 2. -/
def cntv (t : Fin 4) (before : Bool) : ℕ := if t = 0 then (if before then 2 else 0) else 1

lemma cnt_eq {t : Fin 4} {P : Fin 4 → Fin 4} (h : Valid t P) (b : Bool) :
    ((univ.image P).filter fun l => 2 < lcount P l ∨ (lcount P l = 2 ∧ b = true)).card
      = cntv t b := by
  rcases valid_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ <;> cases b <;> decide

lemma A_facts {P : Fin 4 → Fin 4} (h : Valid 0 P) :
    P 2 ≠ 0 ∧ lcount P 0 = 2 ∧ lcount P (P 2) = 2 ∧
      ((univ.image P).filter fun l => 2 < lcount P l ∨
        (lcount P l = 2 ∧ l.val < (P 2).val)).card = 1 ∧
      (lnb 2).image P = {0, P 2} := by
  rcases valid_cases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl | rfl | rfl⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  all_goals decide

lemma N_image {t : Fin 4} {P : Fin 4 → Fin 4} (h : Valid t P) (ht : t ≠ 0) :
    (lnb 2).image P = {t} := by
  rcases valid_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, -⟩
  all_goals first | decide | exact absurd rfl ht

/-- The [number of components whose top unit is not `a`](goal): each has one cluster of size
at least three. -/
noncomputable def nN (θ : Θ m) : ℕ := (univ.filter fun k => top θ k ≠ 0).card

/-- The number of components before `k` whose top unit is `a`. -/
noncomputable def nBefore (θ : Θ m) (k : Fin m) : ℕ :=
  (univ.filter fun k' => top θ k' = 0 ∧ k' < k).card

lemma sum_cntv (θ : Θ m) (k : Fin m) :
    ∑ k', cntv (top θ k') (decide (k' < k)) = nN θ + 2 * nBefore θ k := by
  unfold nN nBefore
  rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k' _ => ?_
  unfold cntv
  by_cases h0 : top θ k' = 0 <;> by_cases hk : k' < k <;> simp [h0, hk]

lemma idx_lt_iff {k k' : Fin m} {l l' : Fin 4} (hne : k' ≠ k) :
    idx (k', l) < idx (k, l') ↔ k' < k := by
  unfold idx
  have := l.isLt; have := l'.isLt
  have : k'.val ≠ k.val := fun h => hne (Fin.ext h)
  rw [Fin.lt_def]
  simp only
  omega

/-- **Position of the first size-2 cluster** of a component whose top unit is `a`: the components
with a bigger cluster, then two clusters for each earlier `a`-top component. -/
lemma cpos_A0 (θ : Θ m) (k : Fin m) (ht : top θ k = 0) :
    cpos (cl θ) idx (k, 0) = nN θ + 2 * nBefore θ k := by
  have hv := valid_pat θ k
  rw [ht] at hv
  obtain ⟨-, h0, -, -, -⟩ := A_facts hv
  rw [← sum_cntv]
  unfold cpos
  rw [card_filter_image_cl]
  refine sum_congr rfl fun k' _ => ?_
  rw [← cnt_eq (valid_pat θ k')]
  refine congrArg card (filter_congr fun l _ => ?_)
  rw [csize_eq, csize_eq, h0]
  by_cases hk : k' = k
  · subst hk
    have : ¬ idx (k', l) < idx (k', 0) := by unfold idx; simp
    simp only [this, and_false, lt_self_iff_false, decide_false, Bool.false_eq_true]
  · rw [idx_lt_iff hk]
    simp only [decide_eq_true_eq]

/-- The second size-2 cluster of that component comes right after the first. -/
lemma cpos_A1 (θ : Θ m) (k : Fin m) (ht : top θ k = 0) :
    cpos (cl θ) idx (k, pat θ k 2) = cpos (cl θ) idx (k, 0) + 1 := by
  have hv := valid_pat θ k
  rw [ht] at hv
  obtain ⟨-, h0, h2, hown, -⟩ := A_facts hv
  unfold cpos
  rw [card_filter_image_cl, card_filter_image_cl,
    show (1 : ℕ) = ∑ k' : Fin m, if k' = k then 1 else 0 by simp, ← sum_add_distrib]
  refine sum_congr rfl fun k' _ => ?_
  by_cases hk : k' = k
  · subst hk
    rw [if_pos rfl]
    have e1 : ((univ.image (pat θ k')).filter fun l =>
        csize (cl θ) (k', pat θ k' 2) < csize (cl θ) (k', l) ∨
          (csize (cl θ) (k', l) = csize (cl θ) (k', pat θ k' 2) ∧
            idx (k', l) < idx (k', pat θ k' 2))).card = 1 := by
      rw [← hown]
      refine congrArg card (filter_congr fun l _ => ?_)
      rw [csize_eq, csize_eq, h2]
      have : idx (k', l) < idx (k', pat θ k' 2) ↔ l.val < (pat θ k' 2).val := by
        unfold idx; simp only; omega
      rw [this]
    have e0 : ((univ.image (pat θ k')).filter fun l =>
        csize (cl θ) (k', 0) < csize (cl θ) (k', l) ∨
          (csize (cl θ) (k', l) = csize (cl θ) (k', 0) ∧ idx (k', l) < idx (k', 0))).card
        = 0 := by
      rw [show (0 : ℕ) = cntv 0 false by rfl, ← cnt_eq hv false]
      refine congrArg card (filter_congr fun l _ => ?_)
      rw [csize_eq, csize_eq, h0]
      have : ¬ idx (k', l) < idx (k', 0) := by unfold idx; simp
      simp only [this, and_false, Bool.false_eq_true]
    rw [e1, e0]
  · rw [if_neg hk, add_zero]
    refine congrArg card (filter_congr fun l _ => ?_)
    rw [csize_eq, csize_eq, csize_eq, h0, h2, idx_lt_iff hk, idx_lt_iff hk]

lemma cpos_A0_mod (θ : Θ m) (k : Fin m) (ht : top θ k = 0) :
    cpos (cl θ) idx (k, 0) % 2 = nN θ % 2 := by
  rw [cpos_A0 θ k ht]; omega

/-! ### Exposure probabilities given the ranking -/

/-- The pair coins. -/
noncomputable abbrev Dc (m : ℕ) : FiniteDesign (Fin (Fintype.card (Fin m × Fin 4)) → Bool) :=
  design (C := Fin (Fintype.card (Fin m × Fin 4))) (1 / 2) (by norm_num) (by norm_num)

/-- The assignment given the ranking, with ties broken by label index. -/
noncomputable abbrev asg (θ : Θ m) : (Fin (Fintype.card (Fin m × Fin 4)) → Bool) →
    Fin m × Fin 4 → Bool :=
  fun b => crAssign (graph m) unitW (fun _ => idx) (θ, b)

/-- The [exposure probability of `b₁` or `b₂` of component `k` given the ranking](goal): `1/2`
unless `a` is the component's top unit, and then `1/4` or `0` by the parity of `nN`. -/
noncomputable def ub (θ : Θ m) (k : Fin m) : ℝ :=
  if top θ k ≠ 0 then 1 / 2 else if nN θ % 2 = 1 then 1 / 4 else 0

lemma clusSet_b (θ : Θ m) (k : Fin m) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    clusSet (graph m) (cl θ) (k, j) = ((lnb 2).image (pat θ k)).image (Prod.mk k) := by
  have hl : lnb j = lnb 2 := by rcases hj with rfl | rfl; rfl; exact lnb_two_eq_three.symm
  unfold clusSet
  ext ⟨k', l⟩
  simp only [mem_image, mem_cnbhd_iff, hl]
  constructor
  · rintro ⟨⟨k'', j'⟩, ⟨h1, h2⟩, h⟩
    simp only at h1 h2
    rw [cl_eq] at h
    exact ⟨pat θ k j', ⟨j', h2, rfl⟩, by rw [← h, h1]⟩
  · rintro ⟨l', ⟨j', h2, rfl⟩, h⟩
    exact ⟨(k, j'), ⟨rfl, h2⟩, by rw [cl_eq, h]⟩

lemma condB (x : Bool) (θ : Θ m) (k : Fin m) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    expProb (Dc m) (asg θ) (fullExp (graph m) x) (k, j) = ub θ k := by
  rw [cr_expProb_cond, clusSet_b θ k hj]
  unfold ub
  have hv := valid_pat θ k
  by_cases ht : top θ k = 0
  · rw [if_neg (not_not.mpr ht)]
    rw [ht] at hv
    obtain ⟨h2, -, -, -, himg⟩ := A_facts hv
    rw [himg]
    set p := cpos (cl θ) idx (k, 0)
    have hp1 : cpos (cl θ) idx (k, pat θ k 2) = p + 1 := cpos_A1 θ k ht
    have hpm : p % 2 = nN θ % 2 := cpos_A0_mod θ k ht
    by_cases hodd : nN θ % 2 = 1
    · rw [if_pos hodd]
      set m0 := pairIdx (cl θ) idx (k, 0)
      set m1 := pairIdx (cl θ) idx (k, pat θ k 2)
      have hm0 : m0.val = p / 2 := rfl
      have hm1 : m1.val = (p + 1) / 2 := by
        show cpos (cl θ) idx (k, pat θ k 2) / 2 = _; rw [hp1]
      have hne : m0 ≠ m1 := fun h => by
        have := congrArg Fin.val h; rw [hm0, hm1] at this; omega
      have e0 := arm_odd (rfl : cpos (cl θ) idx (k, 0) = p) (by omega) m0 hm0
      have e1 := arm_even hp1 (by omega) m1 hm1
      rw [FiniteDesign.Pr_congr _ _ (fun b => b m0 = !x ∧ b m1 = x) fun b => by
        simp only [image_insert, image_singleton, mem_insert, mem_singleton,
          forall_eq_or_imp, forall_eq]
        rw [e0 b x, e1 b x], Pr_coin2 hne]
    · rw [if_neg hodd]
      refine Pr_coins_false _ fun b hb => ?_
      simp only [image_insert, image_singleton, mem_insert, mem_singleton,
        forall_eq_or_imp, forall_eq] at hb
      refine pairedArm_pair_ne (c := cl θ) (key := idx) (k := (k, 0)) (k' := (k, pat θ k 2))
        ?_ ?_ b (hb.1.trans hb.2.symm)
      · show p / 2 = cpos (cl θ) idx (k, pat θ k 2) / 2; rw [hp1]; omega
      · show p ≠ cpos (cl θ) idx (k, pat θ k 2); rw [hp1]; omega
  · rw [if_pos ht, N_image hv ht]
    rw [FiniteDesign.Pr_congr _ _ (fun b => pairedArm (cl θ) idx b (k, top θ k) = x) fun b => by
      simp only [image_singleton, mem_singleton, forall_eq], Pr_pairedArm]

/-- If [unit `i` is the top unit of its component](hyp:h), its whole closed neighborhood is one
cluster and [`i` is exposed given the ranking with probability `1/2`](goal). -/
lemma cond_top (x : Bool) (θ : Θ m) (i : Fin m × Fin 4) (h : top θ i.1 = i.2) :
    expProb (Dc m) (asg θ) (fullExp (graph m) x) i = 1 / 2 := by
  rw [cr_expProb_cond]
  have hS : clusSet (graph m) (cl θ) i = {i} := by
    unfold clusSet
    ext ⟨k', l⟩
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨k'', j'⟩, hv, hc⟩
      obtain ⟨h1, h2⟩ := mem_cnbhd_iff.mp hv
      simp only at h1 h2
      rw [cl_eq, pat_top θ k'' j' (by rw [h1, h]; exact (lnb_symm _ _).mp h2)] at hc
      rw [← hc, h1, h]
    · rintro rfl
      exact ⟨(k', l), (graph m).mem_cnbhd_self _, by
        rw [cl_eq, pat_top θ _ _ (by rw [h]; exact lnb_self l), h]⟩
  rw [FiniteDesign.Pr_congr _ _ (fun b => pairedArm (cl θ) idx b i = x) fun b => by
    simp only [hS, mem_singleton, forall_eq], Pr_pairedArm]

/-! ### The top units of the components are i.i.d. uniform -/

/-- [Rotating the units of each component](goal) by [`r`](hyp:r). -/
def rot (r : Fin m → Fin 4) : Equiv.Perm (Fin m × Fin 4) where
  toFun u := (u.1, u.2 + r u.1)
  invFun u := (u.1, u.2 - r u.1)
  left_inv u := by simp
  right_inv u := by simp

/-- [The induced permutation of the unit tokens](goal). -/
def tokPerm (r : Fin m → Fin 4) : Equiv.Perm (Tok (unitW : Fin m × Fin 4 → ℕ)) where
  toFun t := utok (rot r t.1)
  invFun t := utok ((rot r).symm t.1)
  left_inv t := by
    show utok ((rot r).symm (rot r t.1)) = t
    rw [Equiv.symm_apply_apply, utok_fst]
  right_inv t := by
    show utok ((rot r) ((rot r).symm t.1)) = t
    rw [Equiv.apply_symm_apply, utok_fst]

lemma tokPerm_mem {r : Fin m → Fin 4} {k : Fin m} {t : Tok (unitW : Fin m × Fin 4 → ℕ)} :
    tokPerm r t ∈ tok unitW (blk k) ↔ t ∈ tok unitW (blk k) := by
  rw [mem_tok, mem_tok, mem_blk, mem_blk]; rfl

lemma tokPerm_symm_mem {r : Fin m → Fin 4} {k : Fin m}
    {t : Tok (unitW : Fin m × Fin 4 → ℕ)} :
    (tokPerm r).symm t ∈ tok unitW (blk k) ↔ t ∈ tok unitW (blk k) := by
  rw [mem_tok, mem_tok, mem_blk, mem_blk]; rfl

lemma above_tokPerm (r : Fin m → Fin 4) (θ : Θ m) (k : Fin m) (u : Fin m × Fin 4) :
    above (precomp (tokPerm r) θ) (tok unitW (blk k)) (utok u)
      = above θ (tok unitW (blk k)) (utok (rot r u)) := by
  unfold above
  refine card_nbij' (tokPerm r) (tokPerm r).symm ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_coe, mem_filter] at hs ⊢
    exact ⟨tokPerm_mem.mpr hs.1, hs.2⟩
  · intro s hs
    rw [mem_coe, mem_filter] at hs ⊢
    refine ⟨tokPerm_symm_mem.mpr hs.1, ?_⟩
    show θ (tokPerm r (utok u)) < θ (tokPerm r ((tokPerm r).symm s))
    rw [Equiv.apply_symm_apply]; exact hs.2
  · intro s _; simp
  · intro s _; simp

/-- Rotating the tokens rotates the top units: `top (θ ∘ τ_r) = top θ − r`. -/
lemma top_precomp (r : Fin m → Fin 4) (θ : Θ m) (k : Fin m) :
    top (precomp (tokPerm r) θ) k = top θ k - r k := by
  have h := top_above (precomp (tokPerm r) θ) k
  rw [above_tokPerm] at h
  have h' := (top_iff θ k _).mpr h
  exact eq_sub_of_add_eq h'.symm

/-- **The top units are i.i.d. uniform.** Under the uniform ranking, [the vector of top units of
the components](goal) is uniform on `(Fin 4)ᵐ`: `E[F(top)] = 4⁻ᵐ ∑ᵥ F(v)`. -/
theorem E_top (F : (Fin m → Fin 4) → ℝ) :
    (rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ))).E (fun θ => F (fun k => top θ k))
      = (1 / 4 ^ m) * ∑ v, F v := by
  set D := rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ))
  have hinv : ∀ r : Fin m → Fin 4, D.E (fun θ => F (fun k => top θ k))
      = D.E (fun θ => F ((fun k => top θ k) - r)) := by
    intro r
    simp only [D, rankDesign]
    rw [← E_uniformDesign_comp (precomp (tokPerm r))]
    refine FiniteDesign.E_congr _ fun θ => ?_
    congr 1
    funext k
    rw [top_precomp, Pi.sub_apply]
  have hsum : ∑ r : Fin m → Fin 4, D.E (fun θ => F ((fun k => top θ k) - r))
      = ∑ v, F v := by
    rw [← FiniteDesign.E_sum]
    refine (FiniteDesign.E_congr _ (Y := fun _ => ∑ v, F v) fun θ => ?_).trans
      (FiniteDesign.E_const _ _)
    exact Fintype.sum_equiv (Equiv.subLeft (fun k => top θ k)) _ _ fun r => rfl
  rw [← Finset.sum_congr rfl fun r _ => hinv r, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hc : (Fintype.card (Fin m → Fin 4) : ℝ) = 4 ^ m := by simp
  rw [hc] at hsum
  rw [← hsum]
  field_simp

/-- **Independence across components**:
[`E[∏ₖ fₖ(topₖ)] = ∏ₖ (1/4) ∑ⱼ fₖ(j)`](goal). -/
theorem E_prod_top (f : Fin m → Fin 4 → ℝ) :
    (rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ))).E (fun θ => ∏ k, f k (top θ k))
      = ∏ k, (1 / 4 * ∑ j, f k j) := by
  rw [E_top (fun v => ∏ k, f k (v k)), ← Fintype.prod_sum, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, one_div_pow]

/-! ### Moments of the parity -/

/-- The sign `+1` when `a` is a component's top unit, `-1` otherwise. -/
def sg1 (j : Fin 4) : ℝ := if j = 0 then 1 else -1

/-- The sign of component `k`. -/
noncomputable def sg (θ : Θ m) (k : Fin m) : ℝ := sg1 (top θ k)

/-- The [parity sign `(-1)^nN`](goal), a product over components. -/
noncomputable def Pp (θ : Θ m) : ℝ := ∏ k, sg θ k

lemma Pp_eq (θ : Θ m) : Pp θ = (-1) ^ nN θ := by
  unfold Pp sg sg1 nN
  rw [prod_ite]
  simp

lemma prod_ite_one (k₀ : Fin m) (g : Fin m → ℝ) :
    ∏ k, (if k = k₀ then g k else 1) = g k₀ := by
  rw [prod_ite_eq']; simp

lemma prod_ite_const (k₀ : Fin m) (a b : ℝ) :
    ∏ k, (if k = k₀ then a else b) = a * b ^ (m - 1) := by
  rw [← mul_prod_erase univ _ (mem_univ k₀), if_pos rfl,
    prod_congr rfl fun k hk => if_neg (ne_of_mem_erase hk), prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma sum_sg1 : ∑ j, sg1 j = -2 := by
  simp [Fin.sum_univ_four, sg1]; norm_num

lemma sum_sg1_sq : ∑ j, sg1 j * sg1 j = 4 := by
  simp [Fin.sum_univ_four, sg1]; norm_num

local notation "Dθ" m => rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ))

lemma E_sg (k : Fin m) : (Dθ m).E (fun θ => sg θ k) = -1 / 2 := by
  unfold sg
  rw [FiniteDesign.E_congr _ fun θ => (prod_ite_one k fun k' => sg1 (top θ k')).symm]
  rw [FiniteDesign.E_congr _ fun θ => prod_congr rfl fun k' _ =>
    (apply_ite (fun g : Fin 4 → ℝ => g (top θ k')) (k' = k) sg1 (fun _ => 1)).symm]
  rw [E_prod_top (fun k' => if k' = k then sg1 else fun _ => 1)]
  rw [prod_congr rfl fun k' _ => show 1 / 4 * ∑ j, (if k' = k then sg1 else fun _ => (1 : ℝ)) j
      = if k' = k then -1 / 2 else 1 by
    split_ifs
    · rw [sum_sg1]; norm_num
    · simp]
  rw [prod_ite_const]; simp

lemma E_Pp : (Dθ m).E Pp = (-1 / 2) ^ m := by
  unfold Pp sg
  rw [E_prod_top (fun _ => sg1), prod_const, card_univ, Fintype.card_fin, sum_sg1]
  norm_num

lemma E_sg_Pp (k : Fin m) :
    (Dθ m).E (fun θ => sg θ k * Pp θ) = (-1 / 2) ^ (m - 1) := by
  have hpt : ∀ θ : Θ m, sg θ k * Pp θ
      = ∏ k', (if k' = k then fun j => sg1 j * sg1 j else sg1) (top θ k') := by
    intro θ
    rw [← prod_ite_one k fun k' => sg θ k', Pp, ← prod_mul_distrib]
    refine prod_congr rfl fun k' _ => ?_
    split_ifs <;> simp [sg]
  rw [FiniteDesign.E_congr _ hpt, E_prod_top]
  rw [prod_congr rfl fun k' _ => show 1 / 4 * ∑ j,
      (if k' = k then fun j => sg1 j * sg1 j else sg1) j
      = if k' = k then 1 else -1 / 2 by
    split_ifs
    · rw [sum_sg1_sq]; norm_num
    · rw [sum_sg1]; norm_num]
  rw [prod_ite_const]; ring

/-- The [indicator that `nN` is odd](goal): the parity bit shared by all components. -/
noncomputable def V (θ : Θ m) : ℝ := if nN θ % 2 = 1 then 1 else 0

lemma Pp_odd {θ : Θ m} (h : nN θ % 2 = 1) : Pp θ = -1 := by
  rw [Pp_eq]; exact Odd.neg_one_pow (Nat.odd_iff.mpr h)

lemma Pp_even {θ : Θ m} (h : ¬ nN θ % 2 = 1) : Pp θ = 1 := by
  rw [Pp_eq]; exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))

lemma V_eq (θ : Θ m) : V θ = 1 / 2 + (-1 / 2) * Pp θ := by
  unfold V
  split_ifs with h
  · rw [Pp_odd h]; norm_num
  · rw [Pp_even h]; norm_num

lemma ub_eq (θ : Θ m) (k : Fin m) :
    ub θ k = 5 / 16 + (-3 / 16) * sg θ k + (-1 / 16) * Pp θ + (-1 / 16) * (sg θ k * Pp θ) := by
  unfold ub sg sg1
  by_cases ht : top θ k = 0 <;> by_cases h : nN θ % 2 = 1
  · rw [if_neg (not_not.mpr ht), if_pos h, if_pos ht, Pp_odd h]; norm_num
  · rw [if_neg (not_not.mpr ht), if_neg h, if_pos ht, Pp_even h]; norm_num
  · rw [if_pos ht, if_neg ht]; ring
  · rw [if_pos ht, if_neg ht]; ring

lemma ubV_eq (θ : Θ m) (k : Fin m) :
    ub θ k * V θ
      = 3 / 16 + (-1 / 16) * sg θ k + (-3 / 16) * Pp θ + (1 / 16) * (sg θ k * Pp θ) := by
  unfold ub V sg sg1
  by_cases ht : top θ k = 0 <;> by_cases h : nN θ % 2 = 1
  · rw [if_neg (not_not.mpr ht), if_pos h, if_pos ht, if_pos h, Pp_odd h]; norm_num
  · rw [if_neg (not_not.mpr ht), if_neg h, if_pos ht, if_neg h, Pp_even h]; norm_num
  · rw [if_pos ht, if_neg ht, if_pos h, Pp_odd h]; norm_num
  · rw [if_pos ht, if_neg ht, if_neg h, Pp_even h]; norm_num

lemma V_sq (θ : Θ m) : V θ ^ 2 = V θ := by unfold V; split_ifs <;> norm_num

/-- `ρ = (-1/2)ᵐ`, the bias of the parity bit. -/
noncomputable abbrev ρ (m : ℕ) : ℝ := (-1 / 2) ^ m

lemma E_sg_Pp' (hm : 1 ≤ m) (k : Fin m) :
    (Dθ m).E (fun θ => sg θ k * Pp θ) = -2 * ρ m := by
  rw [E_sg_Pp, ρ, show m = m - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]; ring

lemma lin_E (hm : 1 ≤ m) (k : Fin m) (a b c d : ℝ) :
    (Dθ m).E (fun θ => a + b * sg θ k + c * Pp θ + d * (sg θ k * Pp θ))
      = a + b * (-1 / 2) + c * ρ m + d * (-2 * ρ m) := by
  rw [FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, E_sg, E_Pp,
    E_sg_Pp' hm]

lemma E_ub (hm : 1 ≤ m) (k : Fin m) : (Dθ m).E (fun θ => ub θ k) = 13 / 32 + ρ m / 16 := by
  rw [FiniteDesign.E_congr _ fun θ => ub_eq θ k, lin_E hm]; ring

lemma E_V : (Dθ m).E V = 1 / 2 - ρ m / 2 := by
  rw [FiniteDesign.E_congr _ V_eq, FiniteDesign.E_add, FiniteDesign.E_const,
    FiniteDesign.E_const_mul, E_Pp]; ring

lemma E_ubV (hm : 1 ≤ m) (k : Fin m) :
    (Dθ m).E (fun θ => ub θ k * V θ) = 7 / 32 - 5 * ρ m / 16 := by
  rw [FiniteDesign.E_congr _ fun θ => ubV_eq θ k, lin_E hm]; ring

lemma Var_V_le : (Dθ m).Var V ≤ 1 / 4 := by
  rw [FiniteDesign.Var_eq, FiniteDesign.E_congr _ V_sq]
  nlinarith [sq_nonneg ((Dθ m).E V - 1 / 2)]

/-! ### The variance of the HT estimator -/

/-- **Variance from a covariance with a bounded-variance statistic**: if [`Var W ≤ 1/4`](hyp:hW),
then [`Var Z ≥ 4 Cov(Z, W)²`](goal). -/
lemma var_ge_four_cov_sq {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (Z W : Ω → ℝ)
    (hW : D.Var W ≤ 1 / 4) : 4 * D.Cov Z W ^ 2 ≤ D.Var Z := by
  have h0 : 0 ≤ D.Var (fun z => Z z - (4 * D.Cov Z W) * W z) := by
    unfold FiniteDesign.Var; exact D.E_nonneg fun _ => sq_nonneg _
  rw [D.Var_sub, D.Var_const_mul, D.Cov_const_mul_right] at h0
  nlinarith [mul_le_mul_of_nonneg_left hW (sq_nonneg (D.Cov Z W))]

/-- The [responses](goal): `1` at `b₁` and `b₂`, `0` at `a` and `c`. -/
def yb (i : Fin m × Fin 4) : ℝ := if i.2 = 2 ∨ i.2 = 3 then 1 else 0

lemma yb_mem (i : Fin m × Fin 4) : 0 ≤ yb i ∧ yb i ≤ 1 := by
  unfold yb; split_ifs <;> norm_num

/-- The [tie-breaking key](goal): label index, whatever the ranking. -/
abbrev key : Θ m → Fin m × Fin 4 → ℕ := fun _ => idx

/-- The exposure probability `π_b = 13/32 + ρ/16` of `b₁` and `b₂`. -/
noncomputable abbrev πb (m : ℕ) : ℝ := 13 / 32 + ρ m / 16

lemma abs_ρ_le (hm : 1 ≤ m) : |ρ m| ≤ 1 / 2 := by
  rw [ρ, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

lemma πb_pos (hm : 1 ≤ m) : 0 < πb m := by
  have := abs_le.mp (abs_ρ_le hm); unfold πb; linarith

/-- **The marginal exposure probability of `b₁` and `b₂`** under the paired design. -/
lemma expProb_b (hm : 1 ≤ m) (x : Bool) (k : Fin m) {j : Fin 4} (hj : j = 2 ∨ j = 3) :
    expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) (k, j)
      = πb m := by
  unfold crDesign
  rw [expProb_mixDesign]
  exact (FiniteDesign.E_congr _ fun θ => condB x θ k hj).trans (E_ub hm k)

/-- **Every unit is exposed with probability at least `1/8`**: it is the top unit of its
component with probability `1/4`, and then exposed with probability `1/2`. -/
lemma expProb_ge (x : Bool) (i : Fin m × Fin 4) :
    1 / 8 ≤ expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) i := by
  unfold crDesign
  rw [expProb_mixDesign]
  have hpr : (Dθ m).Pr (fun θ => top θ i.1 = i.2) = 1 / 4 := by
    rw [FiniteDesign.Pr_congr _ _ (fun θ => above θ (tok unitW (blk i.1)) (utok (i.1, i.2)) = 0)
      fun θ => top_iff θ _ _]
    rw [Pr_above (tok unitW (blk i.1)) (t := utok (i.1, i.2)) (k := 0)
      (mem_tok.mpr (mem_blk.mpr rfl)) (by rw [card_tok_blk]; norm_num), card_tok_blk]
    norm_num
  have hle : ∀ θ : Θ m, 1 / 2 * FiniteDesign.ind (fun θ : Θ m => top θ i.1 = i.2) θ
      ≤ expProb (Dc m) (asg θ) (fullExp (graph m) x) i := by
    intro θ
    unfold FiniteDesign.ind
    split_ifs with h
    · rw [cond_top x θ i h]; norm_num
    · rw [mul_zero]; exact FiniteDesign.Pr_nonneg _ _
  calc (1 / 8 : ℝ)
        = (Dθ m).E (fun θ => 1 / 2 * FiniteDesign.ind (fun θ : Θ m => top θ i.1 = i.2) θ) := by
          rw [FiniteDesign.E_const_mul, FiniteDesign.E_ind, hpr]; norm_num
    _ ≤ _ := by
        unfold FiniteDesign.E
        exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hle θ) ((Dθ m).p_nonneg θ)

/-- The [mean of `Ŷ` given the ranking](goal). -/
noncomputable def Zc (x : Bool) (θ : Θ m) : ℝ :=
  (Dc m).E (fun ω => hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x)
    yb (θ, ω))

lemma term_eq (hm : 1 ≤ m) (x : Bool) (θ : Θ m) (i : Fin m × Fin 4) :
    yb i * expProb (Dc m) (asg θ) (fullExp (graph m) x) i
        / expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) i
      = if i.2 = 2 ∨ i.2 = 3 then ub θ i.1 / πb m else 0 := by
  obtain ⟨k, j⟩ := i
  unfold yb
  split_ifs with h
  · rw [condB x θ k h, expProb_b hm x k h, one_mul]
  · rw [zero_mul, zero_div]

/-- **The conditional mean** `E[Ŷ | θ] = (1/(2m π_b)) ∑ₖ u_b(θ, k)`. -/
lemma Zc_eq (hm : 1 ≤ m) (x : Bool) (θ : Θ m) :
    Zc x θ = 1 / (2 * m * πb m) * ∑ k, ub θ k := by
  have h := E_hatY_mixDesign_cond (rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ)))
    (fun _ => design (C := Fin (Fintype.card (Fin m × Fin 4))) (1 / 2) (by norm_num)
      (by norm_num)) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb θ
  refine h.trans ((congrArg (HMul.hMul _) (sum_congr rfl fun i _ => term_eq hm x θ i)).trans ?_)
  have hk : ∀ k : Fin m, ∑ j : Fin 4,
      (if (k, j).2 = 2 ∨ (k, j).2 = 3 then ub θ (k, j).1 / πb m else 0)
        = 2 * ub θ k / πb m := by
    intro k; simp [Fin.sum_univ_four]; ring
  rw [Fintype.sum_prod_type, sum_congr rfl fun k _ => hk k, ← sum_div, ← mul_sum]
  have hπ := (πb_pos hm).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- The covariance `Cov(u_b, V) = 1/64 − 9ρ/64 + ρ²/32` of one component's exposure
probability with the parity bit. -/
noncomputable abbrev covB (m : ℕ) : ℝ := 1 / 64 - 9 * ρ m / 64 + ρ m ^ 2 / 32

/-- **The exact lower bound.** On [`m ≥ 1` copies of the component](hyp:hm), under RGCR with
1-hop-max and the paper's complete randomization with ties broken by label index, for [either
arm](hyp:x) and responses `1` at `b₁, b₂` and `0` at `a, c`,
[`Var Ŷ ≥ (Cov(u_b, V)/π_b)²`](goal), with `ρ = (-1/2)ᵐ`,
`Cov(u_b, V) = 1/64 − 9ρ/64 + ρ²/32` and `π_b = 13/32 + ρ/16`. -/
theorem var_hatY_ge_exact (hm : 1 ≤ m) (x : Bool) :
    (covB m / πb m) ^ 2 ≤ (crDesign unitW).Var
      (hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb) := by
  refine le_trans ?_ (var_mixDesign_ge (rankDesign (Tok (unitW : Fin m × Fin 4 → ℕ)))
    (fun _ => design (C := Fin (Fintype.card (Fin m × Fin 4))) (1 / 2) (by norm_num)
      (by norm_num)) _)
  refine le_trans ?_ (var_ge_four_cov_sq _ (Zc x) V Var_V_le)
  set c := 1 / (2 * m * πb m)
  have hZ : ∀ θ, Zc x θ = c * ∑ k, ub θ k := Zc_eq hm x
  have hZV : (Dθ m).E (fun θ => Zc x θ * V θ) = c * (m * (7 / 32 - 5 * ρ m / 16)) := by
    rw [FiniteDesign.E_congr _ fun θ => (show Zc x θ * V θ = c * ∑ k, ub θ k * V θ by
      rw [hZ, mul_assoc, sum_mul]), FiniteDesign.E_const_mul, FiniteDesign.E_sum,
      sum_congr rfl fun k _ => E_ubV hm k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hZ1 : (Dθ m).E (Zc x) = c * (m * (13 / 32 + ρ m / 16)) := by
    rw [FiniteDesign.E_congr _ hZ, FiniteDesign.E_const_mul, FiniteDesign.E_sum,
      sum_congr rfl fun k _ => E_ub hm k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq
  rw [FiniteDesign.Cov_eq, hZV, hZ1, E_V]
  have hπ := (πb_pos hm).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [c, covB, πb] at hπ ⊢
  field_simp
  ring

lemma bound_small {r : ℝ} (hr : |r| ≤ 1 / 32) :
    1 / 1400 ≤ ((1 / 64 - 9 * r / 64 + r ^ 2 / 32) / (13 / 32 + r / 16)) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hr
  have hπ : 0 < 13 / 32 + r / 16 := by linarith
  have hq : 1 / 37 ≤ (1 / 64 - 9 * r / 64 + r ^ 2 / 32) / (13 / 32 + r / 16) := by
    rw [le_div_iff₀ hπ]; nlinarith [sq_nonneg r]
  calc (1 / 1400 : ℝ) ≤ (1 / 37) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hq 2

lemma abs_ρ_le_five (hm : 5 ≤ m) : |ρ m| ≤ 1 / 32 := by
  rw [ρ, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = 1 / 32 := by norm_num

/-- **`Var Ŷ` does not vanish** (refutes Theorem 4.9's `Var → 0` and the `O(1/n)` rates of
Theorems 4.7–4.8 for the paper's complete randomization). For [every `m ≥ 1`](hyp:hm) and
[either arm](hyp:x), on `m` copies of the component under RGCR with 1-hop-max and the paper's
complete randomization with ties broken by label index, with responses in `[0, 1]`,
[`Var Ŷ ≥ 1/4000`](goal); for `m ≥ 5`, `Var Ŷ ≥ 1/1400`. -/
theorem var_hatY_ge (hm : 1 ≤ m) (x : Bool) :
    (∀ i : Fin m × Fin 4, 0 ≤ yb i ∧ yb i ≤ 1) ∧
      1 / 4000 ≤ (crDesign unitW).Var
        (hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb) ∧
      (5 ≤ m → 1 / 1400 ≤ (crDesign unitW).Var
        (hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb)) := by
  refine ⟨yb_mem, ?_, fun h5 => (bound_small (abs_ρ_le_five h5)).trans
    (var_hatY_ge_exact hm x)⟩
  refine le_trans ?_ (var_hatY_ge_exact hm x)
  rcases Nat.lt_or_ge m 5 with h | h5
  · interval_cases m <;> norm_num [covB, πb, ρ]
  · exact le_trans (by norm_num) (bound_small (abs_ρ_le_five h5))

/-- The right side of Theorem 4.6 is at most `8/m`: each of the `4m` units has `|B₄(i)| ≤ 4` and
`πᵢ ≥ 1/8`. -/
lemma sum_ball_div_expProb_le (hm : 1 ≤ m) (x : Bool) :
    (1 / (Fintype.card (Fin m × Fin 4) : ℝ)) ^ 2 *
        ∑ i, (1 : ℝ) ^ 2 * ((graph m).ball 4 i).card
        / expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) i
      ≤ 8 / m := by
  have hterm : ∀ i, (1 : ℝ) ^ 2 * ((graph m).ball 4 i).card
      / expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) i
        ≤ 32 := by
    intro i
    have hπ := expProb_ge x i
    have hc : (((graph m).ball 4 i).card : ℝ) ≤ 4 := by exact_mod_cast card_ball_le 4 i
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ (1 / (Fintype.card (Fin m × Fin 4) : ℝ)) ^ 2 *
          ∑ _i : Fin m × Fin 4, (32 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hterm i) (sq_nonneg _)
    _ = 8 / m := by
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring

/-- **Theorem 4.6 fails under the paper's complete randomization.** For [every `m ≥ 11201`
copies of the component](hyp:hm) (so `n ≥ 44804`) and [either arm](hyp:x), with responses in
`[0, Ȳ] = [0, 1]`, [the variance of `Ŷ` exceeds Theorem 4.6's bound
`(1/n²) ∑ᵢ Ȳ² |B₄(i)|/πᵢ`](goal). (The threshold is not sharp. The Python computation in
`experiments/ugander_yin_paired_exact.py --responses b` puts the crossing of the same lower
bound at `m = 1854`; with responses also at `c` it is `m = 650`.) -/
theorem var_hatY_bound_counterexample (hm : 11201 ≤ m) (x : Bool) :
    (∀ i : Fin m × Fin 4, 0 ≤ yb i ∧ yb i ≤ 1) ∧
      (1 / (Fintype.card (Fin m × Fin 4) : ℝ)) ^ 2 *
          ∑ i, (1 : ℝ) ^ 2 * ((graph m).ball 4 i).card
          / expProb (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) i
        < (crDesign unitW).Var
          (hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb) := by
  refine ⟨yb_mem, lt_of_le_of_lt (sum_ball_div_expProb_le (by omega) x) (lt_of_lt_of_le ?_
    ((var_hatY_ge (by omega) x).2.2 (by omega)))⟩
  have : (11201 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-! ### The global-effect estimator and the hypotheses of Theorem 4.9 -/

/-- Every unit has at most three neighbors. -/
lemma deg_le_three (u : Fin m × Fin 4) : (graph m).deg u ≤ 3 := by
  have hsub : (graph m).N u ⊆ (blk u.1).erase u := fun v hv => by
    rw [mem_erase]
    exact ⟨fun h => (graph m).irrefl u (h ▸ hv),
      cnbhd_sub_blk u (Finset.mem_insert_of_mem hv)⟩
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_blk.mpr rfl), card_blk] at this
  exact this

/-- Restricted growth with `κ = 4`: every ball has between one and four units. -/
lemma restrictedGrowth : (graph m).RestrictedGrowth 4 := by
  intro v r _
  have h1 : (((graph m).ball (r + 1) v).card : ℝ) ≤ 4 := by exact_mod_cast card_ball_le _ v
  have h2 : (1 : ℝ) ≤ ((graph m).ball r v).card := by
    exact_mod_cast card_pos.mpr ⟨v, (graph m).mem_ball_self r v⟩
  nlinarith

/-- The potential outcomes: `Yᵢ(z) = yᵢ` if `i` is treated, `0` if not. -/
noncomputable def μ (i : Fin m × Fin 4) (z : Fin m × Fin 4 → Bool) : ℝ :=
  if z i then yb i else 0

lemma μ_spec : ExposureSpec (fullExp (graph m) true) (fullExp (graph m) false) μ := by
  intro i z
  have hi : i ∈ (graph m).cnbhd i := (graph m).mem_cnbhd_self i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [μ, h i hi]
  · simp [μ, h i hi]

lemma htExp_eq (ω : Θ m × (Fin (Fintype.card (Fin m × Fin 4)) → Bool)) :
    htExp (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) true)
        (fullExp (graph m) false) μ ω
      = hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) true) yb ω := by
  unfold htExp hatY
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hi : i ∈ (graph m).cnbhd i := (graph m).mem_cnbhd_self i
  unfold expInd FiniteDesign.ind μ
  by_cases h1 : fullExp (graph m) true i (crAssign (graph m) unitW key ω)
  · have h0 : ¬ fullExp (graph m) false i (crAssign (graph m) unitW key ω) := fun h0 => by
      have := (h0 i hi).symm.trans (h1 i hi); exact Bool.false_ne_true this
    rw [if_pos h1, if_neg h0, if_pos (h1 i hi)]; ring
  · rw [if_neg h1]
    by_cases h0 : fullExp (graph m) false i (crAssign (graph m) unitW key ω)
    · rw [if_pos h0, if_neg (by rw [h0 i hi]; decide)]; ring
    · rw [if_neg h0]; ring

/-- **Theorem 4.9 fails under the paper's complete randomization.** The family has [maximum
degree 3, restricted growth `κ = 4`, properly specified outcomes in `[0, 1]`](goal), so
`(d_max + 1)² κ⁴/n = 4096/(4m) → 0` and Theorem 4.9 claims `Var τ̂ → 0`; yet for
[every `m ≥ 1`](hyp:hm), with ties broken by label index, [`Var τ̂ ≥ 1/4000`](goal). -/
theorem var_htExp_consistency_counterexample (hm : 1 ≤ m) :
    (∀ u, (graph m).deg u ≤ 3) ∧ (graph m).RestrictedGrowth 4 ∧
      ExposureSpec (fullExp (graph m) true) (fullExp (graph m) false) μ ∧
      (∀ i : Fin m × Fin 4, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ 1) ∧
      (∀ i : Fin m × Fin 4, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ 1) ∧
      1 / 4000 ≤ (crDesign unitW).Var
        (htExp (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) true)
          (fullExp (graph m) false) μ) := by
  refine ⟨deg_le_three, restrictedGrowth, μ_spec, fun i => by simpa [μ] using yb_mem i,
    fun i => by simp [μ], ?_⟩
  rw [FiniteDesign.Var_congr _ htExp_eq]
  exact (var_hatY_ge hm true).2.1

/-! ### Spectral weights (Theorems 4.14 and 4.15)

Every 2-ball is the unit's whole component, so the 2-hop matrix is block diagonal with all-ones
`4 × 4` blocks, `λ* = 4`, and every Perron vector is constant on each component. Weights that
are constant on a component give the same 1-hop-max clustering there as unit weights, so the
spectral-weighted design is the unweighted one, and unit weights satisfy the condition
`∑_{j ∈ B₂(i)} wⱼ ≤ λ wᵢ` that the Lean forms of Theorems 4.13–4.15 assume. -/

/-- Unit weights satisfy the spectral condition with `λ = 4`. -/
lemma ball_two_sum_le (i : Fin m × Fin 4) :
    ∑ j ∈ (graph m).ball 2 i, ((unitW : Fin m × Fin 4 → ℕ) j : ℝ)
      ≤ 4 * ((unitW : Fin m × Fin 4 → ℕ) i : ℝ) := by
  simp only [unitW, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_ball_le 2 i

/-- **Theorem 4.14 fails under the paper's complete randomization.** On [`m ≥ 716801` copies of
the component](hyp:hm), with ties broken by label index, for [either arm](hyp:x): [unit weights
satisfy `∑_{j ∈ B₂(i)} wⱼ ≤ λ wᵢ` with `λ = 4`, the degree is at most `3`, the growth coefficient
is `4`, and the responses lie in `[0, 1]`](goal), yet [`Var Ŷ` exceeds Theorem 4.14's bound
`Ȳ² λ (d_max + 1) κ³ / (p n) = 512/m`](goal). -/
theorem var_hatY_spectral_counterexample (hm : 716801 ≤ m) (x : Bool) :
    (∀ i, ∑ j ∈ (graph m).ball 2 i, ((unitW : Fin m × Fin 4 → ℕ) j : ℝ)
        ≤ 4 * ((unitW : Fin m × Fin 4 → ℕ) i : ℝ)) ∧
      (∀ u, (graph m).deg u ≤ 3) ∧ (graph m).RestrictedGrowth 4 ∧
      (∀ i : Fin m × Fin 4, 0 ≤ yb i ∧ yb i ≤ 1) ∧
      (1 : ℝ) ^ 2 * 4 * (((3 : ℕ) : ℝ) + 1) * 4 ^ 3 / armProb (1 / 2) x
          / (Fintype.card (Fin m × Fin 4) : ℝ)
        < (crDesign unitW).Var
          (hatY (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) x) yb) := by
  refine ⟨ball_two_sum_le, deg_le_three, restrictedGrowth, yb_mem,
    lt_of_lt_of_le ?_ ((var_hatY_ge (by omega) x).2.2 (by omega))⟩
  have hp : armProb (1 / 2 : ℝ) x = 1 / 2 := by cases x <;> norm_num [armProb]
  have : (716801 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hp]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Theorem 4.15 fails under the paper's complete randomization.** On [`m ≥ 2867201`
copies of the component](hyp:hm), with ties broken by label index and properly specified
outcomes `Yᵢ(1) = yᵢ`, `Yᵢ(0) = 0` in `[0, 1]`: [unit weights satisfy the spectral condition
with `λ = 4`, the degree is at most `3` and the growth coefficient is `4`](goal), yet [`Var τ̂`
exceeds Theorem 4.15's bound `(2/n) Ȳ² λ (d_max + 1) κ³ (1/p + 1/(1 − p)) = 2048/m`](goal). -/
theorem var_htExp_spectral_counterexample (hm : 2867201 ≤ m) :
    (∀ i, ∑ j ∈ (graph m).ball 2 i, ((unitW : Fin m × Fin 4 → ℕ) j : ℝ)
        ≤ 4 * ((unitW : Fin m × Fin 4 → ℕ) i : ℝ)) ∧
      (∀ u, (graph m).deg u ≤ 3) ∧ (graph m).RestrictedGrowth 4 ∧
      ExposureSpec (fullExp (graph m) true) (fullExp (graph m) false) μ ∧
      (∀ i : Fin m × Fin 4, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ 1) ∧
      (∀ i : Fin m × Fin 4, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ 1) ∧
      2 / (Fintype.card (Fin m × Fin 4) : ℝ) * 1 ^ 2 * 4 * (((3 : ℕ) : ℝ) + 1) * 4 ^ 3
          * (1 / (1 / 2) + 1 / (1 - 1 / 2))
        < (crDesign unitW).Var
          (htExp (crDesign unitW) (crAssign (graph m) unitW key) (fullExp (graph m) true)
            (fullExp (graph m) false) μ) := by
  refine ⟨ball_two_sum_le, deg_le_three, restrictedGrowth, μ_spec,
    fun i => by simpa [μ] using yb_mem i, fun i => by simp [μ], ?_⟩
  rw [FiniteDesign.Var_congr _ htExp_eq]
  refine lt_of_lt_of_le ?_ ((var_hatY_ge (by omega) true).2.2 (by omega))
  have : (2867201 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

end PairedParity

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.PairedParity

@[deprecated (since := "2026-12-13")] alias thm_4_6_rhs_le := sum_ball_div_expProb_le
@[deprecated (since := "2026-12-13")] alias thm_4_6_fails := var_hatY_bound_counterexample
@[deprecated (since := "2026-12-13")] alias thm_4_9_fails := var_htExp_consistency_counterexample

end ExperimentLib.PairedParity
