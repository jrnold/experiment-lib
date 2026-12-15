/-
M18c: Ugander & Yin (2023), randomized graph cluster randomization (RGCR): the 1-hop-max
clustering and its exposure probabilities (arXiv:2009.02297; J. Causal Inference 11(1)).

* `hopMax` (Algorithms 2 and 3): every unit joins the cluster of the top-ranked unit in its
  closed neighborhood. The ranking is `rankDesign (Tok w)`: unit `i` holds `w i` tokens and a
  unit's score is its best token, which is the order of independent `Beta(wᵢ, 1)` draws for
  integer weights; `w ≡ 1` (`unitW`) is the unweighted algorithm (i.i.d. `U(0,1)` draws).
* `rgcrDesign`: RGCR (§3) with independent cluster randomization, as a `mixDesign` of M15's
  cluster design over the random clustering; `rgcrAssign` is the unit assignment. The estimators
  are M15's `hatY` and `htExp` under this design; `rgcr_unbiased` is §3's unbiasedness.
* `rgcr_expProb` (eq. (3.1)): `πᵢ = E_θ[q^|Sᵢ(θ)|]` with `q = p` (treatment) or `1 − p`.
* `hopMax_eq_of_top`: a unit ranked first in `B₂(i)` captures all of `B₁(i)` (proof of
  Theorem 4.2). `expProb_rgcr_ge` (weighted), `expProb_rgcr_unit_ge` (unweighted) and
  `expProb_rgcr_ge_of_ball_sum_le` (weights with `∑_{B₂(i)} w ≤ λ wᵢ`): the lower bounds
  `q wᵢ/∑_{B₂(i)} w`, `q/|B₂(i)| ≥ q/((1 + d_max)κ)` and `q/λ`, for every cluster-level design
  in which each cluster gets the arm with probability `q` (`_of_marginal` versions), so for
  complete randomization as well.
* Theorem 4.3: `expProb_rgcr_unit_ge_geom` (the exact bound its proof gives),
  `expProb_rgcr_treat_ge` (as stated), `expProb_rgcr_control_ge` (corrected: the
  condition must be `|B₂(i)| − dᵢ ≥ 1/p`); **the control half as stated is false**:
  `rgcr_control_bound_counterexample` (a path on three units at `p = 1/10`, where the claimed bound
  is `3`).

See `docs/notes/ugander-yin-proof-check.md`.
-/
module

public import ExperimentLib.Core.Design.RandomRanking
public import ExperimentLib.Core.Exposure.ExposureCluster
public import ExperimentLib.Core.GraphBall
public import ExperimentLib.Core.Probability.Harris
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### The 1-hop-max clustering (Algorithms 2 and 3) -/

/-- **1-hop-max** (Algorithm 2; weighted: Algorithm 3). Under [the ranking `θ`](hyp:θ) of the
tokens of [weights `w`](hyp:w), [unit `i`'s cluster](goal) is labeled by the owner of the top
token in `i`'s closed neighborhood in [the graph](hyp:G): `cᵢ = argmax_{j ∈ B₁(i)} Xⱼ`. -/
noncomputable def hopMax (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) (i : U) : U :=
  if h : (tok w (G.cnbhd i)).Nonempty then (maxTok θ (tok w (G.cnbhd i)) h).1 else i

/-- The [unit weights](goal): every unit holds one token (unweighted 1-hop-max). -/
def unitW : U → ℕ := fun _ => 1

omit [Fintype U] [DecidableEq U] in
lemma unitW_pos (i : U) : 0 < (unitW : U → ℕ) i := Nat.one_pos

section Clustering

variable (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
include hw

omit [Fintype U] in
lemma tok_cnbhd_nonempty (i : U) : (tok w (G.cnbhd i)).Nonempty :=
  tok_nonempty hw ⟨i, G.mem_cnbhd_self i⟩

lemma hopMax_eq (θ : Ranking (Tok w)) (i : U) :
    hopMax G w θ i = (maxTok θ (tok w (G.cnbhd i)) (tok_cnbhd_nonempty G hw i)).1 := by
  unfold hopMax; rw [dif_pos (tok_cnbhd_nonempty G hw i)]

/-- The cluster label of `i` is a unit of `B₁(i)`. -/
lemma hopMax_mem_cnbhd (θ : Ranking (Tok w)) (i : U) : hopMax G w θ i ∈ G.cnbhd i := by
  rw [hopMax_eq G hw]
  exact mem_tok.mp (maxTok_mem θ _ _)

omit [Fintype U] hw in
lemma cnbhd_subset_ball_two {i j : U} (hj : j ∈ G.cnbhd i) : G.cnbhd j ⊆ G.ball 2 i := by
  intro k hk
  have h1 : j ∈ G.ball 1 i := by rw [Graph.ball_one]; exact hj
  have h2 : k ∈ G.ball 1 j := by rw [Graph.ball_one]; exact hk
  exact G.mem_ball_trans h1 h2

/-- **The clusters meeting `B₁(i)` are labeled by units of `B₂(i)`.** -/
lemma clusSet_hopMax_subset (θ : Ranking (Tok w)) (i : U) :
    clusSet G (hopMax G w θ) i ⊆ G.ball 2 i := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  exact cnbhd_subset_ball_two G hj (hopMax_mem_cnbhd G hw θ j)

/-- **The interior event** (proof of Theorem 4.2). If one of [unit `i`'s tokens](hyp:a) is
[ranked first among the tokens of `B₂(i)`](hyp:htop), then [every unit of `B₁(i)` joins `i`'s
cluster](goal). -/
lemma hopMax_eq_of_top (θ : Ranking (Tok w)) (i : U) (a : Fin (w i))
    (htop : above θ (tok w (G.ball 2 i)) ⟨i, a⟩ = 0) (j : U) (hj : j ∈ G.cnbhd i) :
    hopMax G w θ j = i := by
  have hsub : tok w (G.cnbhd j) ⊆ tok w (G.ball 2 i) := tok_mono (cnbhd_subset_ball_two G hj)
  have hmem : (⟨i, a⟩ : Tok w) ∈ tok w (G.cnbhd j) := mem_tok.mpr (G.mem_cnbhd_comm.mp hj)
  have hle : above θ (tok w (G.cnbhd j)) ⟨i, a⟩ ≤ above θ (tok w (G.ball 2 i)) ⟨i, a⟩ :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  rw [hopMax_eq G hw, (maxTok_eq_iff θ _ _ hmem).mpr (by omega)]

lemma clusSet_hopMax_of_top (θ : Ranking (Tok w)) (i : U) (a : Fin (w i))
    (htop : above θ (tok w (G.ball 2 i)) ⟨i, a⟩ = 0) :
    clusSet G (hopMax G w θ) i = {i} := by
  ext c
  simp only [clusSet, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hopMax_eq_of_top G hw θ i a htop j hj
  · intro h; rw [h]
    exact ⟨i, G.mem_cnbhd_self i, hopMax_eq_of_top G hw θ i a htop i (G.mem_cnbhd_self i)⟩

end Clustering

/-! ### The RGCR design (§3) -/

/-- **RGCR with independent cluster randomization** (§3, "Design"): draw [the ranking of the
tokens of `w`](hyp:w) uniformly, then treat each cluster independently with [probability
`p`](hyp:p,hp0,hp1) ([the design](goal)). Cluster labels are units, so the second stage is M15's
`design (C := U) p`; labels that label no cluster are never used. -/
noncomputable def rgcrDesign (w : U → ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteDesign (Ranking (Tok w) × (U → Bool)) :=
  mixDesign (rankDesign (Tok w)) fun _ => design (C := U) p hp0 hp1

/-- The [unit-level assignment](goal) of RGCR on [a graph](hyp:G) with [weights](hyp:w): each unit
takes its 1-hop-max cluster's arm. -/
noncomputable def rgcrAssign (G : Graph U) (w : U → ℕ) : Ranking (Tok w) × (U → Bool) → U → Bool :=
  fun x => lift (hopMax G w x.1) x.2

lemma rgcrAssign_eta (G : Graph U) (w : U → ℕ) (θ : Ranking (Tok w)) :
    (fun ω => rgcrAssign G w (θ, ω)) = lift (hopMax G w θ) := rfl

/-- The arm probability `q = p` for treatment and `1 − p` for control. -/
def armProb (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

lemma armProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Bool) : 0 < armProb p x := by
  cases x <;> simp [armProb] <;> linarith

lemma armProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) : armProb p x ≤ 1 := by
  cases x <;> simp [armProb] <;> linarith

lemma expProb_design_fullExp (G : Graph U) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (clus : U → U) (x : Bool) (i : U) :
    expProb (design (C := U) p hp0 hp1) (lift clus) (fullExp G x) i
      = armProb p x ^ (clusSet G clus i).card := by
  cases x
  · exact expProb_fullExp_false p hp0 hp1 G clus i
  · exact expProb_fullExp_true p hp0 hp1 G clus i

lemma jointProb_design_fullExp (G : Graph U) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (clus : U → U) (x : Bool) (i j : U) :
    jointProb (design (C := U) p hp0 hp1) (lift clus) (fullExp G x) (fullExp G x) i j
      = armProb p x ^ (clusSet G clus i ∪ clusSet G clus j).card := by
  cases x
  · exact jointProb_fullExp_false_false p hp0 hp1 G clus i j
  · exact jointProb_fullExp_true_true p hp0 hp1 G clus i j

/-- **Eq. (3.1) for 1-hop-max.** Under RGCR on [a graph](hyp:G) with [weights](hyp:w) and
[independent cluster randomization](hyp:p,hp0,hp1), [the full neighborhood exposure probability
of unit `i` to arm `x`](goal) is `E_θ[q^|Sᵢ(θ)|]`, the average over clusterings of the GCR
probability. -/
theorem rgcr_expProb (G : Graph U) (w : U → ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool)
    (i : U) :
    expProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) i
      = (rankDesign (Tok w)).E
          (fun θ => armProb p x ^ (clusSet G (hopMax G w θ) i).card) := by
  unfold rgcrDesign
  rw [expProb_mixDesign]
  refine FiniteDesign.E_congr _ fun θ => ?_
  rw [rgcrAssign_eta]
  exact expProb_design_fullExp G p hp0 hp1 _ x i

/-- The same for [joint exposure probabilities](goal). -/
theorem rgcr_jointProb (G : Graph U) (w : U → ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Bool) (i j : U) :
    jointProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
      = (rankDesign (Tok w)).E (fun θ => armProb p x ^
          (clusSet G (hopMax G w θ) i ∪ clusSet G (hopMax G w θ) j).card) := by
  unfold rgcrDesign
  rw [jointProb_mixDesign]
  refine FiniteDesign.E_congr _ fun θ => ?_
  rw [rgcrAssign_eta]
  exact jointProb_design_fullExp G p hp0 hp1 _ x i j

/-! ### Exposure lower bounds (Theorems 4.2, 4.11, 4.13) -/

omit [Fintype U] [DecidableEq U] in
lemma sum_tok_singleton (w : U → ℕ) (i : U) (f : Tok w → ℝ) :
    ∑ t ∈ tok w {i}, f t = ∑ a : Fin (w i), f ⟨i, a⟩ := by
  unfold tok
  rw [Finset.sum_sigma, Finset.sum_singleton]

omit [Fintype U] in
lemma tok_singleton_subset (G : Graph U) (w : U → ℕ) (i : U) : tok w {i} ⊆ tok w (G.ball 2 i) :=
  tok_mono (Finset.singleton_subset_iff.mpr (G.mem_ball_self 2 i))

/-- **Theorem 4.11 for any cluster-level design.** Let [the second stage `Dc θ`](hyp:Dc) be any
cluster-level design in which [each cluster receives arm `x` with probability `q`](hyp:hmarg)
(independent randomization, or complete randomization with marginal `q`). Under RGCR with
1-hop-max and [positive weights](hyp:hw), [`Pr(Eᵢˣ) ≥ q wᵢ/∑_{j∈B₂(i)} wⱼ`](goal). -/
theorem expProb_rgcr_ge_of_marginal (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
    (Dc : Ranking (Tok w) → FiniteDesign (U → Bool)) (x : Bool) (q : ℝ) (hq : 0 ≤ q)
    (hmarg : ∀ θ c, (Dc θ).Pr (fun z => z c = x) = q) (i : U) :
    q * ((w i : ℝ) / ∑ j ∈ G.ball 2 i, (w j : ℝ))
      ≤ expProb (mixDesign (rankDesign (Tok w)) Dc) (rgcrAssign G w) (fullExp G x) i := by
  rw [expProb_mixDesign, ← Pr_top_owner w (G.mem_ball_self 2 i)]
  unfold FiniteDesign.Pr
  rw [← FiniteDesign.E_sum, ← FiniteDesign.E_const_mul]
  unfold FiniteDesign.E
  refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ ((rankDesign _).p_nonneg θ)
  beta_reduce
  set S := tok w (G.ball 2 i)
  have hS : 0 < S.card :=
    Finset.card_pos.mpr ⟨⟨i, ⟨0, hw i⟩⟩, mem_tok.mpr (G.mem_ball_self 2 i)⟩
  by_cases h : ∃ a : Fin (w i), above θ S ⟨i, a⟩ = 0
  · obtain ⟨a, ha⟩ := h
    have hexp : expProb (Dc θ) (fun z => rgcrAssign G w (θ, z)) (fullExp G x) i = q := by
      rw [← hmarg θ i]
      refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
      change fullExp G x i (lift (hopMax G w θ) z) ↔ _
      rw [fullExp_lift_iff, clusSet_hopMax_of_top G hw θ i a ha]
      simp
    rw [hexp]
    have hle : ∑ a : Fin (w i), FiniteDesign.ind
        (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ ≤ 1 := by
      rw [← sum_tok_singleton w i (fun t => FiniteDesign.ind
        (fun θ : Ranking (Tok w) => above θ S t = 0) θ)]
      exact sum_ind_above_le θ (tok_singleton_subset G w i) hS
    nlinarith
  · push Not at h
    have : ∑ a : Fin (w i), FiniteDesign.ind
        (fun θ : Ranking (Tok w) => above θ S ⟨i, a⟩ = 0) θ = 0 :=
      Finset.sum_eq_zero fun a _ => by simp [FiniteDesign.ind, h a]
    rw [this, mul_zero]
    exact FiniteDesign.Pr_nonneg _ _

lemma design_Pr_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) (c : U) :
    (design (C := U) p hp0 hp1).Pr (fun z => z c = x) = armProb p x := by
  have h : ∀ z : U → Bool, z c = x ↔ ∀ c' ∈ ({c} : Finset U), z c' = x := fun z => by simp
  cases x
  · rw [FiniteDesign.Pr_congr _ _ _ h, Pr_all_false]; simp [armProb]
  · rw [FiniteDesign.Pr_congr _ _ _ h, Pr_all_true]; simp [armProb]

/-- **Theorem 4.11** (weighted 1-hop-max, independent cluster randomization). For [a
graph](hyp:G), [positive weights](hyp:hw) and [`p ∈ [0, 1]`](hyp:hp0,hp1), [`Pr(Eᵢ¹) ≥
p wᵢ/∑_{j∈B₂(i)} wⱼ` and `Pr(Eᵢ⁰) ≥ (1 − p) wᵢ/∑_{j∈B₂(i)} wⱼ`](goal). -/
theorem expProb_rgcr_ge (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) (i : U) :
    armProb p x * ((w i : ℝ) / ∑ j ∈ G.ball 2 i, (w j : ℝ))
      ≤ expProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) i :=
  expProb_rgcr_ge_of_marginal G hw _ x _
    (by cases x <;> simp [armProb] <;> linarith) (fun _ c => design_Pr_eq p hp0 hp1 x c) i

omit [Fintype U] [DecidableEq U] in
lemma sum_unitW (A : Finset U) : ∑ j ∈ A, ((unitW : U → ℕ) j : ℝ) = A.card := by
  simp [unitW]

/-- **Theorem 4.2 for any cluster-level design with marginal `q`** (unweighted 1-hop-max):
[`Pr(Eᵢˣ) ≥ q/|B₂(i)|`](goal) for [a graph](hyp:G) and [a cluster-level design giving each
cluster arm `x` with probability `q`](hyp:hmarg). -/
theorem expProb_rgcr_unit_ge_of_marginal (G : Graph U)
    (Dc : Ranking (Tok (unitW : U → ℕ)) → FiniteDesign (U → Bool)) (x : Bool) (q : ℝ)
    (hq : 0 ≤ q) (hmarg : ∀ θ c, (Dc θ).Pr (fun z => z c = x) = q) (i : U) :
    q / (G.ball 2 i).card
      ≤ expProb (mixDesign (rankDesign (Tok unitW)) Dc) (rgcrAssign G unitW) (fullExp G x) i := by
  have h := expProb_rgcr_ge_of_marginal G unitW_pos Dc x q hq hmarg i
  rwa [sum_unitW, show ((unitW : U → ℕ) i : ℝ) = 1 by simp [unitW], ← div_eq_mul_one_div] at h

/-- **Theorem 4.2** (unweighted 1-hop-max, independent cluster randomization). For [a
graph](hyp:G) with [maximum degree `d_max`](hyp:hdeg) and [restricted growth `κ`](hyp:hG), and
[`p ∈ [0, 1]`](hyp:hp0,hp1), [`Pr(Eᵢˣ) ≥ q/|B₂(i)| ≥ q/((1 + d_max)κ)`](goal) with `q = p` for
treatment and `1 − p` for control. -/
theorem expProb_rgcr_unit_ge (G : Graph U) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool)
    (i : U) (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ) :
    armProb p x / ((1 + dmax) * κ) ≤ armProb p x / (G.ball 2 i).card ∧
      armProb p x / (G.ball 2 i).card
        ≤ expProb (rgcrDesign unitW p hp0 hp1) (rgcrAssign G unitW) (fullExp G x) i := by
  refine ⟨?_, expProb_rgcr_unit_ge_of_marginal G _ x _
    (by cases x <;> simp [armProb] <;> linarith) (fun _ c => design_Pr_eq p hp0 hp1 x c) i⟩
  have hq : 0 ≤ armProb p x := by cases x <;> simp [armProb] <;> linarith
  have hpos : (0 : ℝ) < (G.ball 2 i).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, G.mem_ball_self 2 i⟩
  have hb := G.card_ball_le_pow hG i 1
  rw [Graph.ball_one, G.card_cnbhd, pow_one] at hb
  have hd : ((G.deg i + 1 : ℕ) : ℝ) ≤ 1 + dmax := by
    have := hdeg i; push_cast; linarith [(Nat.cast_le (α := ℝ)).mpr this]
  have hκ := G.nonneg_of_restrictedGrowth hG i
  have : ((G.ball 2 i).card : ℝ) ≤ (1 + dmax) * κ := by
    calc ((G.ball 2 i).card : ℝ) ≤ κ * ((G.deg i + 1 : ℕ) : ℝ) := hb
      _ ≤ κ * (1 + dmax) := mul_le_mul_of_nonneg_left hd hκ
      _ = (1 + dmax) * κ := by ring
  exact div_le_div_of_nonneg_left hq hpos this

/-- **Theorem 4.13** (weights that nearly solve eq. (4.2)). If [the weights satisfy
`∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ` for every `i`](hyp:hlam) — the spectral weights `w*` with `λ = λ*` do, with
equality — then [every unit has `Pr(Eᵢˣ) ≥ q/λ`](goal), a lower bound common to all units. -/
theorem expProb_rgcr_ge_of_ball_sum_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) (lam : ℝ)
    (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i) (i : U) :
    armProb p x / lam ≤ expProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) i := by
  have h := expProb_rgcr_ge G hw p hp0 hp1 x i
  have hq : 0 ≤ armProb p x := by cases x <;> simp [armProb] <;> linarith
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hS : (0 : ℝ) < ∑ j ∈ G.ball 2 i, (w j : ℝ) :=
    lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
  have hlpos : 0 < lam := by
    by_contra hl; push Not at hl
    have := hlam i; nlinarith
  refine le_trans ?_ h
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hq
  rw [div_le_div_iff₀ hlpos hS]
  linarith [hlam i]

/-- **Positivity** (§4.1.2): under RGCR with 1-hop-max, [positive weights](hyp:hw) and
[`0 < p < 1`](hyp:hp0,hp1), [every exposure probability is positive](goal), so the HT estimator
is well defined. -/
theorem rgcr_expProb_pos (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (x : Bool) (i : U) :
    0 < expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i := by
  refine lt_of_lt_of_le ?_ (expProb_rgcr_ge G hw p hp0.le hp1.le x i)
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hS : (0 : ℝ) < ∑ j ∈ G.ball 2 i, (w j : ℝ) :=
    lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
      (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
  exact mul_pos (armProb_pos hp0 hp1 x) (div_pos hwi hS)

/-- **Unbiasedness under RGCR** (§3, "Analysis"; Aronow & Samii). For [a graph](hyp:G),
[positive weights](hyp:hw), [`0 < p < 1`](hyp:hp0,hp1) and [potential outcomes for which full
neighborhood exposure is properly specified](hyp:hspec), [the HT estimator `τ̂_P` with the
unconditional exposure probabilities is unbiased for the GATE](goal). -/
theorem rgcr_unbiased (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (μ : U → (U → Bool) → ℝ)
    (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ) :
    (rgcrDesign w p hp0.le hp1.le).E
        (htExp (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G true)
          (fullExp G false) μ) = gate μ :=
  E_htExp _ _ _ _ μ hspec (fun i => (rgcr_expProb_pos G hw p hp0 hp1 true i).ne')
    (fun i => (rgcr_expProb_pos G hw p hp0 hp1 false i).ne')

/-! ### Theorem 4.3 -/

/-- If unit `i` has [`k` tokens of `B₂(i)` above it](hyp:hk) (unweighted), [at most `k + 1`
clusters meet `B₁(i)`](goal) (proof of Theorem 4.3). -/
lemma card_clusSet_le_above (G : Graph U) (θ : Ranking (Tok (unitW : U → ℕ))) (i : U) :
    (clusSet G (hopMax G unitW θ) i).card
      ≤ above θ (tok unitW (G.ball 2 i)) ⟨i, ⟨0, Nat.one_pos⟩⟩ + 1 := by
  set S := tok (unitW : U → ℕ) (G.ball 2 i)
  set ti : Tok (unitW : U → ℕ) := ⟨i, ⟨0, Nat.one_pos⟩⟩
  -- every label is the owner of a token of `S` ranked at least as high as `i`'s token
  have hsub : clusSet G (hopMax G unitW θ) i
      ⊆ (insert ti (S.filter fun s => θ ti < θ s)).image Sigma.fst := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    rw [hopMax_eq G unitW_pos]
    set m := maxTok θ (tok unitW (G.cnbhd j)) (tok_cnbhd_nonempty G unitW_pos j)
    have hti : ti ∈ tok (unitW : U → ℕ) (G.cnbhd j) := mem_tok.mpr (G.mem_cnbhd_comm.mp hj)
    have hmS : m ∈ S := tok_mono (cnbhd_subset_ball_two G hj) (maxTok_mem θ _ _)
    have hle : θ ti ≤ θ m := le_maxTok θ _ _ hti
    refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmS, hlt⟩)
    · rw [θ.injective heq]; exact Finset.mem_insert_self _ _
  calc (clusSet G (hopMax G unitW θ) i).card
      ≤ ((insert ti (S.filter fun s => θ ti < θ s)).image Sigma.fst).card :=
        Finset.card_le_card hsub
    _ ≤ (insert ti (S.filter fun s => θ ti < θ s)).card := Finset.card_image_le
    _ ≤ (S.filter fun s => θ ti < θ s).card + 1 := Finset.card_insert_le _ _

omit [Fintype U] in
lemma card_clusSet_le_deg (G : Graph U) (clus : U → U) (i : U) :
    (clusSet G clus i).card ≤ G.deg i + 1 := by
  rw [← G.card_cnbhd]; exact Finset.card_image_le

omit [Fintype U] in
lemma card_ball_two_ge (G : Graph U) (i : U) : G.deg i + 1 ≤ (G.ball 2 i).card := by
  rw [← G.card_cnbhd]
  refine Finset.card_le_card fun j hj => ?_
  have : j ∈ G.ball 1 i := by rw [Graph.ball_one]; exact hj
  exact G.ball_mono (by norm_num) i this

/-- **Theorem 4.3, the bound its proof gives** (unweighted 1-hop-max, independent cluster
randomization). With `m = |B₂(i)|`, `d = dᵢ` and [`q ∈ [0, 1]`](hyp:hq0,hq1) the arm probability,
[`Pr(Eᵢˣ) ≥ (1/m) ∑_{k<m} q^{min(k+1, d+1)}`](goal): unit `i` holds each rank `k` in `B₂(i)` with
probability `1/m`, and then meets at most `min(k + 1, d + 1)` clusters. -/
theorem expProb_rgcr_unit_ge_sum (G : Graph U) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool)
    (i : U) :
    (1 / ((G.ball 2 i).card : ℝ)) *
        ∑ k ∈ range (G.ball 2 i).card, armProb p x ^ min (k + 1) (G.deg i + 1)
      ≤ expProb (rgcrDesign unitW p hp0 hp1) (rgcrAssign G unitW) (fullExp G x) i := by
  set q := armProb p x
  have hq0 : 0 ≤ q := by cases x <;> simp [q, armProb] <;> linarith
  have hq1 : q ≤ 1 := armProb_le_one hp0 hp1 x
  set S := tok (unitW : U → ℕ) (G.ball 2 i)
  set ti : Tok (unitW : U → ℕ) := ⟨i, ⟨0, Nat.one_pos⟩⟩
  have hti : ti ∈ S := mem_tok.mpr (G.mem_ball_self 2 i)
  have hcardS : S.card = (G.ball 2 i).card := by
    rw [card_tok]; simp [unitW]
  rw [rgcr_expProb]
  -- pointwise: `q^|Sᵢ(θ)| ≥ q^{min(above + 1, d + 1)} = ∑ₖ q^{min(k+1, d+1)} 1[above = k]`
  have hpt : ∀ θ : Ranking (Tok (unitW : U → ℕ)),
      ∑ k ∈ range (G.ball 2 i).card, q ^ min (k + 1) (G.deg i + 1) *
          FiniteDesign.ind (fun θ => above θ S ti = k) θ
        ≤ q ^ (clusSet G (hopMax G unitW θ) i).card := by
    intro θ
    have hlt : above θ S ti < (G.ball 2 i).card := hcardS ▸ above_lt_card θ hti
    rw [Finset.sum_eq_single_of_mem (above θ S ti) (Finset.mem_range.mpr hlt)]
    · simp only [FiniteDesign.ind, if_true, mul_one]
      exact pow_le_pow_of_le_one hq0 hq1 (le_min (card_clusSet_le_above G θ i)
        (card_clusSet_le_deg G _ i))
    · intro k _ hk
      simp [FiniteDesign.ind, Ne.symm hk]
  have hE := FiniteDesign.E_mono (rankDesign (Tok (unitW : U → ℕ))) hpt
  refine le_trans (le_of_eq ?_) hE
  rw [FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_ind,
    Pr_above S hti (hcardS ▸ Finset.mem_range.mp hk), hcardS]
  ring

/-- **The closed form of the sum in Theorem 4.3's proof**:
`∑_{k<m} q^{min(k+1, d+1)} = q(1 − q^d)/(1 − q) + (m − d) q^{d+1}` for [`d + 1 ≤ m`](hyp:hdm)
and [`q ≠ 1`](hyp:hq). -/
lemma sum_pow_min (q : ℝ) (hq : q ≠ 1) (d m : ℕ) (hdm : d + 1 ≤ m) :
    ∑ k ∈ range m, q ^ min (k + 1) (d + 1)
      = q * (1 - q ^ d) / (1 - q) + ((m : ℝ) - d) * q ^ (d + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = d + r := ⟨m - d, by omega⟩
  rw [Finset.sum_range_add]
  have h1 : ∑ k ∈ range d, q ^ min (k + 1) (d + 1) = q * ∑ k ∈ range d, q ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [min_eq_left (by have := Finset.mem_range.mp hk; omega), pow_succ]; ring
  have h2 : ∑ k ∈ range r, q ^ min (d + k + 1) (d + 1) = r * q ^ (d + 1) := by
    rw [Finset.sum_congr rfl fun k _ => by rw [min_eq_right (by omega)]]
    simp
  have hg : (∑ k ∈ range d, q ^ k) * (1 - q) = 1 - q ^ d := geom_sum_mul_neg q d
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [h1, h2]
  push_cast
  field_simp
  rw [← hg]
  ring

/-- **Theorem 4.3, general form** (unweighted 1-hop-max, independent cluster randomization,
[`0 < p < 1`](hyp:hp0,hp1)). With `q` the arm probability, `m = |B₂(i)|` and `d = dᵢ`,
[`Pr(Eᵢˣ) ≥ (q/m)[(1 − q^d)/(1 − q) + q^d (m − d)]`](goal) — the last display of the paper's
proof. -/
theorem expProb_rgcr_unit_ge_geom (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (x : Bool) (i : U) :
    armProb p x / (G.ball 2 i).card *
        ((1 - armProb p x ^ G.deg i) / (1 - armProb p x)
          + armProb p x ^ G.deg i * ((G.ball 2 i).card - G.deg i))
      ≤ expProb (rgcrDesign unitW p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G x) i := by
  refine le_trans (le_of_eq ?_) (expProb_rgcr_unit_ge_sum G p hp0.le hp1.le x i)
  have hq1 : armProb p x ≠ 1 := by cases x <;> simp [armProb] <;> linarith
  rw [sum_pow_min _ hq1 _ _ (card_ball_two_ge G i)]
  have h1q : 1 - armProb p x ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  field_simp
  ring

/-- The algebraic step of Theorem 4.3: [the general bound is at least `q/((1 − q) m)`](goal)
when [`m − d ≥ 1/(1 − q)`](hyp:hcond). -/
lemma div_le_geom_bound_of_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (d : ℕ) (m : ℝ) (hm : 0 < m)
    (hcond : 1 / (1 - q) ≤ m - d) :
    q / ((1 - q) * m) ≤ q / m * ((1 - q ^ d) / (1 - q) + q ^ d * (m - d)) := by
  have h1q : 0 < 1 - q := by linarith
  have hqd : 0 ≤ q ^ d := pow_nonneg hq0 d
  have key : 1 / (1 - q) ≤ (1 - q ^ d) / (1 - q) + q ^ d * (m - d) := by
    have := mul_le_mul_of_nonneg_left hcond hqd
    have e : (1 - q ^ d) / (1 - q) + q ^ d * (1 / (1 - q)) = 1 / (1 - q) := by
      field_simp; ring
    linarith
  calc q / ((1 - q) * m) = q / m * (1 / (1 - q)) := by field_simp
    _ ≤ q / m * ((1 - q ^ d) / (1 - q) + q ^ d * (m - d)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg hq0 hm.le)

/-- **Theorem 4.3, treatment** (as stated). Under unweighted 1-hop-max RGCR with independent
cluster randomization and [`0 < p < 1`](hyp:hp0,hp1), if [`|B₂(i)| − dᵢ ≥ 1/(1 − p)`](hyp:hcond)
then [`Pr(Eᵢ¹) ≥ (1/|B₂(i)|) · p/(1 − p)`](goal). -/
theorem expProb_rgcr_treat_ge (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : U)
    (hcond : 1 / (1 - p) ≤ ((G.ball 2 i).card : ℝ) - G.deg i) :
    1 / ((G.ball 2 i).card : ℝ) * (p / (1 - p))
      ≤ expProb (rgcrDesign unitW p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G true) i := by
  have hm : (0 : ℝ) < (G.ball 2 i).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, G.mem_ball_self 2 i⟩
  refine le_trans (le_of_eq ?_)
    (le_trans (div_le_geom_bound_of_le p hp0.le hp1 (G.deg i) _ hm hcond)
      (expProb_rgcr_unit_ge_geom G p hp0 hp1 true i))
  have : (1 - p) ≠ 0 := by linarith
  field_simp

/-- **Theorem 4.3, control, corrected.** The control bound
[`Pr(Eᵢ⁰) ≥ (1/|B₂(i)|)(1 − p)/p`](goal) holds when [`|B₂(i)| − dᵢ ≥ 1/p`](hyp:hcond): the
paper's condition `1/(1 − p)` is the treatment one, and the proof's last step needs `1/(1 − q)`
with `q = 1 − p`. -/
theorem expProb_rgcr_control_ge (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : U)
    (hcond : 1 / p ≤ ((G.ball 2 i).card : ℝ) - G.deg i) :
    1 / ((G.ball 2 i).card : ℝ) * ((1 - p) / p)
      ≤ expProb (rgcrDesign unitW p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G false) i := by
  have hm : (0 : ℝ) < (G.ball 2 i).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, G.mem_ball_self 2 i⟩
  have hc : 1 / (1 - (1 - p)) ≤ ((G.ball 2 i).card : ℝ) - G.deg i := by
    rwa [sub_sub_cancel]
  refine le_trans (le_of_eq ?_)
    (le_trans (div_le_geom_bound_of_le (1 - p) (by linarith) (by linarith) (G.deg i) _ hm hc)
      (expProb_rgcr_unit_ge_geom G p hp0 hp1 false i))
  have : p ≠ 0 := hp0.ne'
  simp only [sub_sub_cancel]
  field_simp

/-- The path `0 — 1 — 2`. -/
def path3 : Graph (Fin 3) where
  N i := Finset.univ.filter fun j => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm i j := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  irrefl i := by simp

/-- **Theorem 4.3's control half is false as stated.** On [the path `0 — 1 — 2` at
`p = 1/10`](goal), unit `0` has `|B₂(0)| − d₀ = 2 ≥ 1/(1 − p) = 10/9`, the paper's condition, but
the claimed bound `(1/|B₂(0)|)(1 − p)/p = 3` exceeds one, so it exceeds the exposure probability. -/
theorem rgcr_control_bound_counterexample :
    let p : ℝ := 1 / 10
    1 / (1 - p) ≤ ((path3.ball 2 0).card : ℝ) - path3.deg 0 ∧
      expProb (rgcrDesign unitW p (by norm_num) (by norm_num)) (rgcrAssign path3 unitW)
          (fullExp path3 false) 0
        < 1 / ((path3.ball 2 0).card : ℝ) * ((1 - p) / p) := by
  intro p
  have hb : (path3.ball 2 0).card = 3 := by decide
  have hd : path3.deg 0 = 1 := by decide
  rw [hb, hd]
  refine ⟨by norm_num [p], ?_⟩
  exact lt_of_le_of_lt (FiniteDesign.Pr_le_one _ _) (by norm_num [p])

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_11_of_marginal := expProb_rgcr_ge_of_marginal
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_11 := expProb_rgcr_ge
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_2_of_marginal := expProb_rgcr_unit_ge_of_marginal
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_2 := expProb_rgcr_unit_ge
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_13 := expProb_rgcr_ge_of_ball_sum_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_3_sum := expProb_rgcr_unit_ge_sum
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_3_general := expProb_rgcr_unit_ge_geom
@[deprecated (since := "2026-12-13")] alias thm_4_3_step := div_le_geom_bound_of_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_3_treat := expProb_rgcr_treat_ge
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_3_control := expProb_rgcr_control_ge
@[deprecated (since := "2026-12-13")]
alias thm_4_3_control_counterexample := rgcr_control_bound_counterexample

end ExperimentLib
