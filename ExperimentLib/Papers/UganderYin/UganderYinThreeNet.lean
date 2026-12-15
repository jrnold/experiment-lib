/-
M18f: Ugander & Yin (2023), randomized 3-net clustering (Algorithms 1 and 4) and its exposure
lower bound (Theorems 4.2 and 4.11 for 3-net; arXiv:2009.02297).

* `greedySeeds`: the greedy seed set of Algorithm 1 (weighted: Algorithm 4). Tokens are
  processed from the top rank down; a token's owner becomes a seed unless it is already
  marked, i.e. within two hops of an earlier seed. Unweighted weights (`unitW`) give a uniformly
  random order of the units (Algorithm 1); integer weights give the `Beta(wᵢ, 1)` order of
  Algorithm 4.
* `greedySeeds_sep`, `greedySeeds_cover`: the seeds form a maximal 2-separated set, so
  `threeNetOf` is an M15 `ThreeNet` (every unit joins a nearest seed, ties broken arbitrarily).
  `mem_greedySeeds_of_top`: a unit whose token tops `B₂(i)` is a seed.
* `ThreeNet.assign_eq_of_center`: a center's closed neighborhood lies in its own cluster.
* `expProb_rgcr3_ge_of_marginal` (and `_thm_4_2_threeNet`): under RGCR with randomized
  (weighted) 3-net and any cluster-level design giving each cluster arm `x` with probability
  `q`, `Pr(Eᵢˣ) ≥ q wᵢ/∑_{j∈B₂(i)} wⱼ` (unweighted: `q/|B₂(i)|`).
-/
module

public import ExperimentLib.Papers.UganderYin.UganderYin
public import ExperimentLib.Core.Exposure.ThreeNet
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### 3-nets from a separated covering set -/

namespace ThreeNet

omit [Fintype U] in
/-- **A center's closed neighborhood is in its cluster** (proof of Theorem 4.2: "seed nodes are
guaranteed to be in the interior of a cluster"). For [a 3-net](hyp:N), [a center `i`](hyp:hi)
and [a unit `j` of `B₁(i)`](hyp:hj), [`j` is assigned to `i`](goal). -/
theorem assign_eq_of_center {G : Graph U} (N : ThreeNet G) {i j : U} (hi : i ∈ N.centers)
    (hj : j ∈ G.cnbhd i) : N.assign j = i := by
  have h1 : j ∈ G.ball 1 i := by rw [Graph.ball_one]; exact hj
  have h2 : j ∈ G.ball 1 (N.assign j) := N.nearest j i hi 1 h1
  have h3 : N.assign j ∈ G.ball 2 i :=
    G.mem_ball_trans h1 (G.mem_ball_comm.mp h2)
  by_contra hne
  exact N.sep i hi (N.assign j) (N.assign_mem j) (Ne.symm hne) h3

/-- [The 3-net with centers `S`](goal), for [a 2-separated](hyp:hsep) [covering](hyp:hcov) set
of centers: every unit joins a nearest center (ties broken by choice). -/
noncomputable def ofCenters (G : Graph U) (S : Finset U)
    (hsep : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → v' ∉ G.ball 2 v)
    (hcov : ∀ w, ∃ v ∈ S, w ∈ G.ball 2 v) : ThreeNet G := by
  classical
  have hex : ∀ w, ∃ r, ∃ v ∈ S, w ∈ G.ball r v := fun w => ⟨2, hcov w⟩
  exact
    { centers := S
      assign := fun w => (Nat.find_spec (hex w)).choose
      assign_mem := fun w => (Nat.find_spec (hex w)).choose_spec.1
      sep := hsep
      cover := hcov
      nearest := fun w v hv r hw =>
        G.ball_mono (Nat.find_min' (hex w) ⟨v, hv, hw⟩) _
          (Nat.find_spec (hex w)).choose_spec.2 }

omit [Fintype U] in
@[simp] lemma ofCenters_centers (G : Graph U) (S : Finset U) (hsep) (hcov) :
    (ofCenters G S hsep hcov).centers = S := rfl

end ThreeNet

/-! ### The greedy seed set (Algorithms 1 and 4) -/

section Greedy

variable (G : Graph U) {w : U → ℕ} (θ : Ranking (Tok w))

/-- [Unit `v` is marked by the seeds `S`](goal): within two hops of one of them. -/
def Marked (S : Finset U) (v : U) : Prop := ∃ s ∈ S, v ∈ G.ball 2 s

instance (S : Finset U) (v : U) : Decidable (Marked G S v) := by
  unfold Marked; infer_instance

/-- The token of rank `|T| − 1 − k` (the `k`-th from the top), for `k < |T|`. -/
noncomputable def kthTok (k : ℕ) (hk : k < Fintype.card (Tok w)) : Tok w :=
  θ.symm ⟨Fintype.card (Tok w) - 1 - k, by omega⟩

/-- [The seeds after processing the top `k` tokens](goal) under [the ranking `θ`](hyp:θ). -/
noncomputable def greedyStep : ℕ → Finset U
  | 0 => ∅
  | k + 1 =>
    if hk : k < Fintype.card (Tok w) then
      if Marked G (greedyStep k) (kthTok θ k hk).1 then greedyStep k
      else insert (kthTok θ k hk).1 (greedyStep k)
    else greedyStep k

/-- **The randomized 3-net seed set** (Algorithm 1, lines 1–7; weighted: Algorithm 4). -/
noncomputable def greedySeeds : Finset U := greedyStep G θ (Fintype.card (Tok w))

lemma greedyStep_mono {k l : ℕ} (h : k ≤ l) : greedyStep G θ k ⊆ greedyStep G θ l := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih =>
    refine ih.trans ?_
    simp only [greedyStep]
    split_ifs
    · exact subset_rfl
    · exact Finset.subset_insert _ _
    · exact subset_rfl

/-- Seeds after `k` steps own tokens among the top `k`. -/
lemma greedyStep_owner {k : ℕ} {s : U} (hs : s ∈ greedyStep G θ k) :
    ∃ t : Tok w, t.1 = s ∧ Fintype.card (Tok w) - k ≤ (θ t : ℕ) := by
  induction k with
  | zero => simp [greedyStep] at hs
  | succ k ih =>
    simp only [greedyStep] at hs
    split_ifs at hs with hk hm
    · obtain ⟨t, h1, h2⟩ := ih hs; exact ⟨t, h1, by omega⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · refine ⟨kthTok θ k hk, rfl, ?_⟩
        simp only [kthTok, Equiv.apply_symm_apply]
        omega
      · obtain ⟨t, h1, h2⟩ := ih hs; exact ⟨t, h1, by omega⟩
    · obtain ⟨t, h1, h2⟩ := ih hs; exact ⟨t, h1, by omega⟩

/-- The seeds are 2-separated at every step. -/
lemma greedyStep_sep (k : ℕ) :
    ∀ v ∈ greedyStep G θ k, ∀ v' ∈ greedyStep G θ k, v ≠ v' → v' ∉ G.ball 2 v := by
  induction k with
  | zero => simp [greedyStep]
  | succ k ih =>
    simp only [greedyStep]
    split_ifs with hk hm
    · exact ih
    · intro v hv v' hv' hne
      rcases Finset.mem_insert.mp hv with rfl | hv <;>
        rcases Finset.mem_insert.mp hv' with rfl | hv'
      · exact absurd rfl hne
      · exact fun h => hm ⟨v', hv', G.mem_ball_comm.mp h⟩
      · exact fun h => hm ⟨v, hv, h⟩
      · exact ih v hv v' hv' hne
    · exact ih

/-- After the step that processes a token, its owner is marked. -/
lemma marked_after {k : ℕ} (hk : k < Fintype.card (Tok w)) :
    Marked G (greedyStep G θ (k + 1)) (kthTok θ k hk).1 := by
  simp only [greedyStep, dif_pos hk]
  split_ifs with hm
  · exact hm
  · exact ⟨_, Finset.mem_insert_self _ _, G.mem_ball_self 2 _⟩

omit [Fintype U] in
lemma Marked.mono {S S' : Finset U} (h : S ⊆ S') {v : U} (hv : Marked G S v) : Marked G S' v :=
  let ⟨s, hs, hv⟩ := hv; ⟨s, h hs, hv⟩

lemma greedySeeds_sep :
    ∀ v ∈ greedySeeds G θ, ∀ v' ∈ greedySeeds G θ, v ≠ v' → v' ∉ G.ball 2 v :=
  greedyStep_sep G θ _

/-- **Every unit is within two hops of a seed**, for [positive weights](hyp:hw) (every unit owns a
token). -/
lemma greedySeeds_cover (hw : ∀ i, 0 < w i) (v : U) : ∃ s ∈ greedySeeds G θ, v ∈ G.ball 2 s := by
  set t : Tok w := ⟨v, ⟨0, hw v⟩⟩
  have hn : 0 < Fintype.card (Tok w) := Fintype.card_pos_iff.mpr ⟨t⟩
  set k := Fintype.card (Tok w) - 1 - (θ t : ℕ)
  have hk : k < Fintype.card (Tok w) := by omega
  have ht : kthTok θ k hk = t := by
    unfold kthTok
    rw [Equiv.symm_apply_eq]
    ext; simp only [k]; have := (θ t).isLt; omega
  have := marked_after G θ hk
  rw [ht] at this
  exact Marked.mono G (greedyStep_mono G θ (by omega : k + 1 ≤ Fintype.card (Tok w))) this

/-- **A unit ranked first in its 2-ball is a seed** (proof of Theorem 4.2: "if node `i` ranks first
among `B₂(i)` … it is left unmarked and will be added as a seed"). -/
lemma mem_greedySeeds_of_top (i : U) (a : Fin (w i))
    (htop : above θ (tok w (G.ball 2 i)) ⟨i, a⟩ = 0) : i ∈ greedySeeds G θ := by
  set t : Tok w := ⟨i, a⟩
  have hn : 0 < Fintype.card (Tok w) := Fintype.card_pos_iff.mpr ⟨t⟩
  set k := Fintype.card (Tok w) - 1 - (θ t : ℕ)
  have hk : k < Fintype.card (Tok w) := by omega
  have ht : kthTok θ k hk = t := by
    unfold kthTok
    rw [Equiv.symm_apply_eq]
    ext; simp only [k]; have := (θ t).isLt; omega
  -- `i` is not marked before its top token is processed
  have hnm : ¬ Marked G (greedyStep G θ k) i := by
    rintro ⟨s, hs, hi⟩
    obtain ⟨t', rfl, hrank⟩ := greedyStep_owner G θ hs
    have ht'mem : t' ∈ tok w (G.ball 2 i) := mem_tok.mpr (G.mem_ball_comm.mp hi)
    have hgt : θ t < θ t' := by
      rw [Fin.lt_def]; have := (θ t).isLt; omega
    have : 0 < above θ (tok w (G.ball 2 i)) t :=
      Finset.card_pos.mpr ⟨t', Finset.mem_filter.mpr ⟨ht'mem, hgt⟩⟩
    omega
  have hstep : i ∈ greedyStep G θ (k + 1) := by
    simp only [greedyStep, dif_pos hk, ht]
    rw [if_neg hnm]
    exact Finset.mem_insert_self _ _
  exact greedyStep_mono G θ (by omega) hstep

/-- **The randomized (weighted) 3-net clustering** (Algorithms 1 and 4) under [the ranking
`θ`](hyp:θ) of the tokens of [positive weights](hyp:hw) ([the 3-net](goal)). -/
noncomputable def threeNetOf (hw : ∀ i, 0 < w i) : ThreeNet G :=
  ThreeNet.ofCenters G (greedySeeds G θ) (greedySeeds_sep G θ) (greedySeeds_cover G θ hw)

end Greedy

/-! ### Theorems 4.2 and 4.11 for randomized 3-net -/

/-- The unit assignment of RGCR with randomized 3-net: each unit takes its 3-net cluster's arm. -/
noncomputable def rgcr3Assign (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) :
    Ranking (Tok w) × (U → Bool) → U → Bool :=
  fun x => lift (threeNetOf G x.1 hw).assign x.2

/-- **Theorem 4.11 for weighted 3-net** (and Theorem 4.2 with `w ≡ 1`). Under RGCR with the
randomized weighted 3-net clustering of [a graph](hyp:G) with [positive weights](hyp:hw) and [any
cluster-level design giving each cluster arm `x` with probability `q`](hyp:hmarg) (independent or
complete randomization), [`Pr(Eᵢˣ) ≥ q wᵢ/∑_{j∈B₂(i)} wⱼ`](goal). -/
theorem expProb_rgcr3_ge_of_marginal (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i)
    (Dc : Ranking (Tok w) → FiniteDesign (U → Bool)) (x : Bool) (q : ℝ) (hq : 0 ≤ q)
    (hmarg : ∀ θ c, (Dc θ).Pr (fun z => z c = x) = q) (i : U) :
    q * ((w i : ℝ) / ∑ j ∈ G.ball 2 i, (w j : ℝ))
      ≤ expProb (mixDesign (rankDesign (Tok w)) Dc) (rgcr3Assign G hw) (fullExp G x) i := by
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
    have hi : i ∈ (threeNetOf G θ hw).centers := mem_greedySeeds_of_top G θ i a ha
    have hexp : expProb (Dc θ) (fun z => rgcr3Assign G hw (θ, z)) (fullExp G x) i = q := by
      rw [← hmarg θ i]
      refine FiniteDesign.Pr_congr _ _ _ fun z => ?_
      change fullExp G x i (lift (threeNetOf G θ hw).assign z) ↔ _
      rw [fullExp_lift_iff]
      have hset : clusSet G (threeNetOf G θ hw).assign i = {i} := by
        ext c
        simp only [clusSet, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ThreeNet.assign_eq_of_center _ hi hj
        · intro hc; rw [hc]
          exact ⟨i, G.mem_cnbhd_self i,
            ThreeNet.assign_eq_of_center _ hi (G.mem_cnbhd_self i)⟩
      rw [hset]; simp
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

/-- **Theorem 4.2 for randomized 3-net** (unweighted, independent cluster randomization with
[`p ∈ [0, 1]`](hyp:hp0,hp1)): [`Pr(Eᵢˣ) ≥ q/|B₂(i)|`](goal) on [any graph](hyp:G). -/
theorem expProb_rgcr3_unit_ge (G : Graph U) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Bool) (i : U) :
    armProb p x / (G.ball 2 i).card
      ≤ expProb (rgcrDesign (unitW : U → ℕ) p hp0 hp1) (rgcr3Assign G unitW_pos)
          (fullExp G x) i := by
  have h := expProb_rgcr3_ge_of_marginal G unitW_pos (fun _ => design (C := U) p hp0 hp1) x
    (armProb p x) (by cases x <;> simp [armProb] <;> linarith)
    (fun _ c => design_Pr_eq p hp0 hp1 x c) i
  rwa [sum_unitW, show ((unitW : U → ℕ) i : ℝ) = 1 by simp [unitW],
    ← div_eq_mul_one_div] at h

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_11_threeNet := expProb_rgcr3_ge_of_marginal
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_2_threeNet := expProb_rgcr3_unit_ge

end ExperimentLib
