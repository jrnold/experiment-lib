/-
Jia, Kallus & Yu, "Clustered Switchback Designs for Experimentation Under Spatio-temporal
Interference" (arXiv:2312.15574v6), §2.3–2.5: the Bernoulli clustered switchback design and the
radius-`r` truncated exposure.

* `Setup`: `N` units, a horizon of `T` rounds (`Fin T`, 0-indexed), a clustering `clus`, closed
  interference neighbourhoods `nb` (`i ∈ nb i`), time blocks of length `ℓ ≥ 1` (`blk t = ⌊t/ℓ⌋`),
  and a treatment probability `q ∈ (0, 1)`. The paper's design (Definition 4) is `q = 1/2`; any
  `q` is allowed here.
* `design`: independent `Bernoulli(q)` coins on the cluster × time-block cells (`K × Fin T`; cells
  `(C, b)` with `b` beyond the last block are drawn but never read).
  `treat A i t = A (clus i, blk t)`.
* `Exposed`, `X`: the radius-`r` truncated exposure `X^r_{ita}` (eq. `eq:def_X`): every unit of
  `nb i` has treatment `a` at every time of the window `[t − r, t]` (truncated at time `0`).
* `cells`, `exposed_treat_iff`: the exposure reads exactly the cells `(clus j, blk s)` with
  `j ∈ nb i`, `s` in the window. `expProb_eq`: `p^r_{ita} = q_a^{|cells|}` with `q₁ = q`,
  `q₀ = 1 − q`.
* `numBlocks_le`, `card_cells_le`, `expProb_ge`: the window meets at most `1 + ⌈r/ℓ⌉` blocks, so
  `p^r_{ita} ≥ q_a^{d_Π(i)(1 + ⌈r/ℓ⌉)}` with `d_Π(i)` the cluster degree (`cdeg`). The paper's
  eq. `eq:p_min` states this with `=`; it is an equality when the window meets `1 + ⌈r/ℓ⌉`
  blocks, and only `≥` holds when it is truncated at round 0 (`ExPmin.pmin_ne`).
* `Dep` (the dependence graph `E_Π`, Definition 7): `i ≁ i'` iff some cluster meets both
  neighbourhoods. `dep_refl`, `dep_symm`; `card_dep_le` (the count in Corollary 4's proof, with
  `D + 1`): with symmetric neighbourhoods of size at most `D + 1` and clusters of size at most
  `N_c`, `|{i' : i ≁ i'}| ≤ d_Π(i) · N_c · (D + 1)`; the paper writes `D` for `D + 1`
  (`card_dep_bound_counterexample`).
* Reading lemmas for the product design (`Statistics.DesignBased.ReadsOnly`): the exposure
  reads `cells`, and a function of the treatments of `nb i` up to time `t` reads only cells of
  clusters meeting `nb i` (`readsOnly_nbhd`) and of blocks at most `blk t` (`readsOnly_past`).
-/
module

public import ExperimentLib.Core.Design.SaturationDesign
public import Causalean.Experimentation.DesignBased.Designs.Bernoulli

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace JiaKallusYu

/-- The [clustered switchback setting](goal): [a horizon `T`](hyp:T), [a block length
`ℓ ≥ 1`](hyp:ℓ,hℓ), [a clustering](hyp:clus), [closed interference neighbourhoods](hyp:nb,self_mem)
and [a treatment probability in `(0, 1)`](hyp:q,hq0,hq1). -/
structure Setup (U K : Type*) where
  /-- The horizon: the number of rounds. -/
  T : ℕ
  /-- The block length of the switchback. -/
  ℓ : ℕ
  hℓ : 0 < ℓ
  /-- The cluster of each unit. -/
  clus : U → K
  /-- The closed interference neighbourhood of each unit. -/
  nb : U → Finset U
  self_mem : ∀ i, i ∈ nb i
  /-- The treatment probability. -/
  q : ℝ
  hq0 : 0 < q
  hq1 : q < 1

namespace Setup

variable {U K : Type*} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] (S : Setup U K)

/-- The [time block of round `t`](goal): `⌊t/ℓ⌋`. -/
def blk (t : Fin S.T) : Fin S.T := ⟨t.val / S.ℓ, lt_of_le_of_lt (Nat.div_le_self _ _) t.isLt⟩

/-- The [unit-by-round treatment matrix](goal) `W_{it} = A_{C B}` of [a cell assignment](hyp:A). -/
def treat (A : K × Fin S.T → Bool) : U → Fin S.T → Bool := fun j s => A (S.clus j, S.blk s)

/-- The [window `[t − r, t]`](goal) of [radius `r`](hyp:r) at [round `t`](hyp:t), truncated at 0. -/
def window (r : ℕ) (t : Fin S.T) : Finset (Fin S.T) :=
  univ.filter (fun s => t.val - r ≤ s.val ∧ s.val ≤ t.val)

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma mem_window {r : ℕ} {t s : Fin S.T} :
    s ∈ S.window r t ↔ t.val - r ≤ s.val ∧ s.val ≤ t.val := by
  simp [window]

/-- [Unit `i` is exposed to arm `a` at round `t` with radius `r`](goal) under [a treatment
matrix](hyp:w): all of `nb i` has treatment `a` throughout the window. -/
def Exposed (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : Prop :=
  ∀ j ∈ S.nb i, ∀ s ∈ S.window r t, w j s = a

instance (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    Decidable (S.Exposed r a i t w) := by
  unfold Exposed; infer_instance

/-- The [truncated exposure indicator `X^r_{ita}`](goal) (eq. `eq:def_X`). -/
def X (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) : ℝ :=
  if S.Exposed r a i t w then 1 else 0

omit [Fintype K] [DecidableEq K] in
lemma X_nonneg (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    0 ≤ S.X r a i t w := by unfold X; split_ifs <;> norm_num

omit [Fintype K] [DecidableEq K] in
lemma X_le_one (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    S.X r a i t w ≤ 1 := by unfold X; split_ifs <;> norm_num

omit [Fintype K] [DecidableEq K] in
lemma X_sq (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    S.X r a i t w ^ 2 = S.X r a i t w := by unfold X; split_ifs <;> norm_num

omit [Fintype K] [DecidableEq K] in
/-- [Unit `i` cannot be exposed to both arms at once](goal): its own treatment at round `t` is
in the window. -/
lemma X_true_mul_X_false (r : ℕ) (i : U) (t : Fin S.T) (w : U → Fin S.T → Bool) :
    S.X r true i t w * S.X r false i t w = 0 := by
  unfold X
  have ht : t ∈ S.window r t := by rw [mem_window]; omega
  by_cases h1 : S.Exposed r true i t w
  · have h0 : ¬ S.Exposed r false i t w := by
      intro h0
      have := h1 i (S.self_mem i) t ht
      have := h0 i (S.self_mem i) t ht
      simp_all
    simp [h1, h0]
  · simp [h1]

/-- The [cells read by the exposure of `(i, t)`](goal). -/
def cells (r : ℕ) (i : U) (t : Fin S.T) : Finset (K × Fin S.T) :=
  ((S.nb i) ×ˢ (S.window r t)).image (fun x => (S.clus x.1, S.blk x.2))

omit [Fintype U] [DecidableEq U] [Fintype K] in
lemma exposed_treat_iff (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) (A : K × Fin S.T → Bool) :
    S.Exposed r a i t (S.treat A) ↔ ∀ c ∈ S.cells r i t, A c = a := by
  constructor
  · intro h c hc
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at hjs
    exact h j hjs.1 s hjs.2
  · intro h j hj s hs
    exact h _ (Finset.mem_image.mpr ⟨(j, s), Finset.mem_product.mpr ⟨hj, hs⟩, rfl⟩)

/-- The [probability of a single cell taking arm `a`](goal): `q` or `1 − q`. -/
def prob (a : Bool) : ℝ := if a then S.q else 1 - S.q

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma prob_pos (a : Bool) : 0 < S.prob a := by
  unfold prob; cases a <;> simp [S.hq0, S.hq1]

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma prob_le_one (a : Bool) : S.prob a ≤ 1 := by
  unfold prob; cases a <;> simp <;> linarith [S.hq0, S.hq1]

/-- The [clustered switchback design](goal) (Definition 4 with `Ber(q)` coins). -/
noncomputable def design : FiniteDesign (K × Fin S.T → Bool) :=
  bernoulliDesign (fun _ => S.q) (fun _ => S.hq0.le) (fun _ => S.hq1.le)

omit [Fintype U] [DecidableEq U] in
lemma design_eq : S.design = prodDesign (fun _ : K × Fin S.T => coinDesign S.q S.hq0.le S.hq1.le) :=
  rfl

/-- The [exposure probability `p^r_{ita}`](goal) (eq. `eq:def_p`). -/
noncomputable def expProb (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) : ℝ :=
  S.design.E (fun A => S.X r a i t (S.treat A))

/-- **Exposure probability.** [`p^r_{ita} = q_a^{|cells(i,t)|}`](goal). -/
theorem expProb_eq (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    S.expProb r a i t = S.prob a ^ (S.cells r i t).card := by
  have hX : ∀ A : K × Fin S.T → Bool, S.X r a i t (S.treat A)
      = ∏ c, (fun c (b : Bool) => if c ∈ S.cells r i t then (if b = a then (1 : ℝ) else 0)
          else 1) c (A c) := by
    intro A
    unfold X
    rw [if_congr (S.exposed_treat_iff r a i t A) rfl rfl]
    by_cases h : ∀ c ∈ S.cells r i t, A c = a
    · rw [if_pos h]
      symm
      refine Finset.prod_eq_one fun c _ => ?_
      by_cases hc : c ∈ S.cells r i t
      · simp [hc, h c hc]
      · simp [hc]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨c, hc, hca⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hca])
  unfold expProb
  rw [S.design_eq, FiniteDesign.E_congr _ hX,
    FiniteDesign.E_prod_prod (fun _ => coinDesign S.q S.hq0.le S.hq1.le)
      (fun c (b : Bool) => if c ∈ S.cells r i t then (if b = a then (1 : ℝ) else 0) else 1)]
  have hc : ∀ c, (coinDesign S.q S.hq0.le S.hq1.le).E
      (fun b : Bool => if c ∈ S.cells r i t then (if b = a then (1 : ℝ) else 0) else 1)
      = if c ∈ S.cells r i t then S.prob a else 1 := by
    intro c
    rw [coinDesign_E]
    by_cases hc : c ∈ S.cells r i t
    · simp only [hc, if_true]; unfold prob; cases a <;> simp
    · simp [hc]
  simp_rw [hc]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma expProb_pos (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) : 0 < S.expProb r a i t := by
  rw [expProb_eq]; exact pow_pos (S.prob_pos a) _

/-- The [cluster degree `d_Π(i)`](goal) (Definition 8): the number of clusters meeting `nb i`. -/
def cdeg (i : U) : ℕ := ((S.nb i).image S.clus).card

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
/-- **Blocks met by a window.** [The window `[t − r, t]` meets at most `1 + ⌈r/ℓ⌉`
blocks](goal): every block index lies in `[⌊(t−r)/ℓ⌋, ⌊(t−r)/ℓ⌋ + ⌈r/ℓ⌉]`. -/
theorem numBlocks_le (r : ℕ) (t : Fin S.T) :
    ((S.window r t).image S.blk).card ≤ (r + S.ℓ - 1) / S.ℓ + 1 := by
  set c := (r + S.ℓ - 1) / S.ℓ
  set b0 := (t.val - r) / S.ℓ
  have hcl : r ≤ c * S.ℓ := by
    have h1 := Nat.div_add_mod (r + S.ℓ - 1) S.ℓ
    have h2 := Nat.mod_lt (r + S.ℓ - 1) S.hℓ
    have h3 : c * S.ℓ = S.ℓ * ((r + S.ℓ - 1) / S.ℓ) := Nat.mul_comm _ _
    rw [h3]
    generalize S.ℓ * ((r + S.ℓ - 1) / S.ℓ) = M at h1
    have := S.hℓ
    omega
  set F : Finset (Fin S.T) := univ.filter (fun b => b0 ≤ b.val ∧ b.val ≤ b0 + c)
  have hsub : (S.window r t).image S.blk ⊆ F := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_window] at hs
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Nat.div_le_div_right hs.1, ?_⟩
    have h1 : s.val ≤ (t.val - r) + c * S.ℓ := by omega
    calc s.val / S.ℓ ≤ ((t.val - r) + c * S.ℓ) / S.ℓ := Nat.div_le_div_right h1
      _ = b0 + c := by rw [Nat.add_mul_div_right _ _ S.hℓ]
  have hmap : F.map Fin.valEmbedding ⊆ Finset.Icc b0 (b0 + c) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_Icc, Fin.valEmbedding_apply]
    exact hy
  calc ((S.window r t).image S.blk).card ≤ F.card := Finset.card_le_card hsub
    _ = (F.map Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.Icc b0 (b0 + c)).card := Finset.card_le_card hmap
    _ = c + 1 := by rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]

omit [Fintype U] [DecidableEq U] [Fintype K] in
/-- [`|cells(i,t)| ≤ d_Π(i)(1 + ⌈r/ℓ⌉)`](goal). -/
theorem card_cells_le (r : ℕ) (i : U) (t : Fin S.T) :
    (S.cells r i t).card ≤ S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1) := by
  have hsub : S.cells r i t ⊆ ((S.nb i).image S.clus) ×ˢ ((S.window r t).image S.blk) := by
    intro c hc
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_product] at hjs ⊢
    exact ⟨Finset.mem_image_of_mem _ hjs.1, Finset.mem_image_of_mem _ hjs.2⟩
  calc (S.cells r i t).card ≤ _ := Finset.card_le_card hsub
    _ = S.cdeg i * ((S.window r t).image S.blk).card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (S.numBlocks_le r t)

/-- **Minimum exposure probability (eq. `eq:p_min`, as an inequality).**
[`p^r_{ita} ≥ q_a^{d_Π(i)(1 + ⌈r/ℓ⌉)}`](goal); for the fair design this is
`2^{−d_Π(i)(1 + ⌈r/ℓ⌉)}`. -/
theorem expProb_ge (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    S.prob a ^ (S.cdeg i * ((r + S.ℓ - 1) / S.ℓ + 1)) ≤ S.expProb r a i t := by
  rw [expProb_eq]
  exact pow_le_pow_of_le_one (S.prob_pos a).le (S.prob_le_one a) (S.card_cells_le r i t)

/-- The [dependence graph `E_Π`](goal) (Definition 7): [`i ≁ i'`](goal) iff some cluster meets
both `nb i` and `nb i'`. -/
def Dep (i i' : U) : Prop := ¬ Disjoint ((S.nb i).image S.clus) ((S.nb i').image S.clus)

instance (i i' : U) : Decidable (S.Dep i i') := by unfold Dep; infer_instance

omit [Fintype U] [DecidableEq U] [Fintype K] in
lemma dep_refl (i : U) : S.Dep i i := by
  unfold Dep
  rw [Finset.not_disjoint_iff]
  exact ⟨S.clus i, Finset.mem_image_of_mem _ (S.self_mem i),
    Finset.mem_image_of_mem _ (S.self_mem i)⟩

omit [Fintype U] [DecidableEq U] [Fintype K] in
lemma dep_symm {i i' : U} (h : S.Dep i i') : S.Dep i' i := by
  unfold Dep at *; exact fun hd => h hd.symm

omit [Fintype U] [DecidableEq U] [Fintype K] in
lemma ne_of_not_dep {i i' : U} (h : ¬ S.Dep i i') : i ≠ i' := by
  rintro rfl; exact h (S.dep_refl i)

omit [Fintype K] in
/-- **Dependent-pair count (proof of Corollary 4, with `D + 1`).** If [neighbourhoods are
symmetric](hyp:hsymm), [have at most `D + 1` members](hyp:hD) and [clusters have at most `Nc`
units](hyp:hNc), then [`|{i' : i ≁ i'}| ≤ d_Π(i) · Nc · (D + 1)`](goal). -/
theorem card_dep_le (D Nc : ℕ) (hsymm : ∀ i j, j ∈ S.nb i ↔ i ∈ S.nb j)
    (hD : ∀ i, (S.nb i).card ≤ D + 1)
    (hNc : ∀ c, (univ.filter (fun j => S.clus j = c)).card ≤ Nc) (i : U) :
    (univ.filter (fun i' => S.Dep i i')).card ≤ S.cdeg i * Nc * (D + 1) := by
  have hsub : univ.filter (fun i' => S.Dep i i') ⊆
      ((S.nb i).image S.clus).biUnion
        (fun c => (univ.filter (fun j => S.clus j = c)).biUnion S.nb) := by
    intro i' hi'
    rw [Finset.mem_filter] at hi'
    have hd := hi'.2
    unfold Dep at hd
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨c, hc, hc'⟩ := hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.mem_biUnion]
    refine ⟨S.clus j, hc, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨j, by simp, (hsymm j i').mpr hj⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ (S.nb i).image S.clus,
          ((univ.filter (fun j => S.clus j = c)).biUnion S.nb).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ (S.nb i).image S.clus, Nc * (D + 1) := by
        refine Finset.sum_le_sum fun c _ => ?_
        calc _ ≤ ∑ j ∈ univ.filter (fun j => S.clus j = c), (S.nb j).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ univ.filter (fun j => S.clus j = c), (D + 1) :=
              Finset.sum_le_sum fun j _ => hD j
          _ = (univ.filter (fun j => S.clus j = c)).card * (D + 1) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Nc * (D + 1) := Nat.mul_le_mul_right _ (hNc c)
    _ = S.cdeg i * Nc * (D + 1) := by rw [Finset.sum_const, smul_eq_mul, cdeg, mul_assoc]

/-! ### What the statistics read -/

open ExperimentLib.Saturation
open ExperimentLib.Statistics.DesignBased (ReadsOnly E_mul_of_disjoint Cov_eq_zero_of_disjoint)

/-- [The exposure of `(i, t)` reads only `cells(i, t)`](goal). -/
lemma readsOnly_X (r : ℕ) (a : Bool) (i : U) (t : Fin S.T) :
    ReadsOnly (α := fun _ : K × Fin S.T => Bool) (S.cells r i t)
      (fun A => S.X r a i t (S.treat A)) := by
  intro A A' h
  show S.X r a i t (S.treat A) = S.X r a i t (S.treat A')
  unfold X
  rw [if_congr (S.exposed_treat_iff r a i t A) rfl rfl,
    if_congr (S.exposed_treat_iff r a i t A') rfl rfl]
  have : (∀ c ∈ S.cells r i t, A c = a) ↔ (∀ c ∈ S.cells r i t, A' c = a) :=
    ⟨fun h' c hc => h c hc ▸ h' c hc, fun h' c hc => (h c hc).symm ▸ h' c hc⟩
  rw [if_congr this rfl rfl]

/-- The [cells of the clusters meeting `nb i`](goal). -/
def nbCells (i : U) : Finset (K × Fin S.T) := univ.filter (fun c => c.1 ∈ (S.nb i).image S.clus)

/-- The [cells of blocks `≤ b`](goal). -/
def pastCells (b : ℕ) : Finset (K × Fin S.T) := univ.filter (fun c => c.2.val ≤ b)

/-- The [cells of blocks `> b`](goal). -/
def futureCells (b : ℕ) : Finset (K × Fin S.T) := univ.filter (fun c => b < c.2.val)

omit [Fintype U] [DecidableEq U] [DecidableEq K] in
lemma disjoint_past_future (b : ℕ) : Disjoint (S.pastCells b) (S.futureCells b) := by
  rw [Finset.disjoint_left]
  intro c h1 h2
  simp only [pastCells, futureCells, Finset.mem_filter] at h1 h2
  omega

omit [Fintype U] [DecidableEq U] in
lemma cells_subset_nbCells (r : ℕ) (i : U) (t : Fin S.T) : S.cells r i t ⊆ S.nbCells i := by
  intro c hc
  obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_product] at hjs
  simp [nbCells]
  exact ⟨j, hjs.1, rfl⟩

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
lemma blk_mono {s t : Fin S.T} (h : s.val ≤ t.val) : (S.blk s).val ≤ (S.blk t).val :=
  Nat.div_le_div_right h

omit [Fintype U] [DecidableEq U] in
lemma cells_subset_pastCells (r : ℕ) (i : U) (t : Fin S.T) :
    S.cells r i t ⊆ S.pastCells (S.blk t).val := by
  intro c hc
  obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_product, mem_window] at hjs
  simp only [pastCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact S.blk_mono hjs.2.2

omit [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K] in
/-- A round `s ≥ t + ℓ` lies in a [later block than `t`](goal). -/
lemma blk_lt_of_le {s t : Fin S.T} (h : t.val + S.ℓ ≤ s.val) : (S.blk t).val < (S.blk s).val := by
  show t.val / S.ℓ < s.val / S.ℓ
  calc t.val / S.ℓ < t.val / S.ℓ + 1 := Nat.lt_succ_self _
    _ = (t.val + S.ℓ) / S.ℓ := by rw [Nat.add_div_right _ S.hℓ]
    _ ≤ s.val / S.ℓ := Nat.div_le_div_right h

omit [Fintype U] [DecidableEq U] in
lemma cells_subset_futureCells (r : ℕ) (i : U) {t t' : Fin S.T}
    (h : t.val + S.ℓ + r ≤ t'.val) : S.cells r i t' ⊆ S.futureCells (S.blk t).val := by
  intro c hc
  obtain ⟨⟨j, s⟩, hjs, rfl⟩ := Finset.mem_image.mp hc
  simp only [Finset.mem_product, mem_window] at hjs
  simp only [futureCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact S.blk_lt_of_le (s := s) (by omega)

omit [Fintype U] [DecidableEq U] in
/-- A [function of the treatments of `nb i`](hyp:hf) [reads only the cells of clusters meeting
`nb i`](goal). -/
lemma readsOnly_nbhd (i : U) {β : Type*} (f : (U → Fin S.T → Bool) → β)
    (hf : ∀ w w', (∀ j ∈ S.nb i, ∀ s, w j s = w' j s) → f w = f w') :
    ReadsOnly (α := fun _ : K × Fin S.T => Bool) (S.nbCells i) (fun A => f (S.treat A)) := by
  intro A A' h
  apply hf
  intro j hj s
  exact h _ (by simp [nbCells]; exact ⟨j, hj, rfl⟩)

omit [Fintype U] [DecidableEq U] [DecidableEq K] in
/-- A [function of the treatments up to round `t`](hyp:hf) [reads only the cells of blocks
`≤ blk t`](goal). -/
lemma readsOnly_past (t : Fin S.T) {β : Type*} (f : (U → Fin S.T → Bool) → β)
    (hf : ∀ w w', (∀ j s, s.val ≤ t.val → w j s = w' j s) → f w = f w') :
    ReadsOnly (α := fun _ : K × Fin S.T => Bool) (S.pastCells (S.blk t).val)
      (fun A => f (S.treat A)) := by
  intro A A' h
  apply hf
  intro j s hs
  exact h _ (by simp [pastCells]; exact S.blk_mono hs)

end Setup

end JiaKallusYu
