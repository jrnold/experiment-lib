/-
M18d: Ugander & Yin (2023), §4.1.3–§4.2: local dependence and the HT variance bounds under RGCR
with 1-hop-max (arXiv:2009.02297).

* `hopMax_local` (Lemma 4.1): the clusters of `B₁(i)` depend only on how the ranking orders the
  tokens of `B₂(i)`.
* `jointProb_rgcr_eq_mul_of_far` (Lemma B.6, independent cluster randomization): units more than
  four hops apart have independent exposures, `πᵢⱼ = πᵢπⱼ`.
* `var_hatY_rgcr_le`: `Var Ŷˣ ≤ (Ȳ²/n²) ∑ᵢ |B₄(i)|/πᵢ`, for any positive weights.
* `var_hatY_rgcr_le_growth` (`Var Ŷˣ ≤ Ȳ²(d_max+1)²κ⁴/(nq)`), `var_htExp_rgcr_le`
  (`Var τ̂ ≤ (2/n)Ȳ²(d_max+1)²κ⁴(1/p + 1/(1−p))`), and the weighted versions
  `var_hatY_rgcr_le_of_ball_sum_le`, `var_htExp_rgcr_le_of_ball_sum_le` (`λ(d_max+1)κ³` in place of
  `(d_max+1)²κ⁴`). Compare M15's `var_htExp_threeNet_le` for a fixed 3-net, whose constant is
  exponential in `κ`.
* `E_mcProb_relErr_sq_le_unit`, `E_mcProb_relErr_sq_le`: the Monte Carlo relative-error bounds.
* `sum_card_ball_le_sum_weight_ratio`: uniform weights minimize the variance proxy `H̄(w)` (eq.
  (4.4)).
* `var_sub_le`: `Var(X − Y) ≤ 2 Var X + 2 Var Y`, the step in the proof of Theorem 4.8.

The paper's Lemma B.6 and Theorems 4.6–4.8 also claim the complete-randomization case. Its proof
uses that `Pr(Eᵢ | C)` depends only on the clusters near `i`, which fails for complete
randomization (the number of clusters, and the pairing of clusters by size, are global). For the
paper's size-paired design Lemma B.6 is false (`jointProb_cr_far_counterexample` in
`UganderYinComplete.lean`), so Theorems 4.6–4.8 are unproved there; see the note.
-/
module

public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.UganderYin.UganderYin
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Local dependence (Lemma 4.1, Lemma B.6) -/

/-- **Lemma 4.1 (local dependence).** For [a graph](hyp:G) and [positive weights](hyp:hw), if
[two rankings order the tokens of `B₂(i)` the same way](hyp:h), then [they give every unit of
`B₁(i)` the same cluster](goal). So the joint law of `C_{B₁(i)}` is determined by the graph on
`B₂(i)`. -/
theorem hopMax_local (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (i : U)
    {θ θ' : Ranking (Tok w)} (h : SameOrderOn (tok w (G.ball 2 i)) θ θ') (j : U)
    (hj : j ∈ G.cnbhd i) : hopMax G w θ j = hopMax G w θ' j := by
  rw [hopMax_eq G hw, hopMax_eq G hw,
    maxTok_congr _ (h.mono (tok_mono (cnbhd_subset_ball_two G hj)))]

lemma clusSet_local (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (i : U)
    {θ θ' : Ranking (Tok w)} (h : SameOrderOn (tok w (G.ball 2 i)) θ θ') :
    clusSet G (hopMax G w θ) i = clusSet G (hopMax G w θ') i :=
  Finset.image_congr fun j hj => hopMax_local G hw i h j hj

lemma orderLocal_pow_clusSet (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (i : U) (r : ℝ) :
    OrderLocal (tok w (G.ball 2 i)) (fun θ => r ^ (clusSet G (hopMax G w θ) i).card) :=
  fun _ _ h => by simp only [clusSet_local G hw i h]

omit [Fintype U] in
/-- Units more than four hops apart have disjoint 2-balls. -/
lemma disjoint_ball_two (G : Graph U) {i j : U} (hij : j ∉ G.ball 4 i) :
    Disjoint (G.ball 2 i) (G.ball 2 j) := by
  refine Finset.disjoint_left.mpr fun k hki hkj => hij ?_
  exact G.mem_ball_trans hki (G.mem_ball_comm.mp hkj)

/-- **Lemma B.6** (independent cluster randomization). Under RGCR with 1-hop-max on [a
graph](hyp:G) with [positive weights](hyp:hw), [units more than four hops apart](hyp:hij) are
[exposed independently](goal): `Pr(Eᵢˣ ∩ Eⱼˣ) = Pr(Eᵢˣ) Pr(Eⱼˣ)`. -/
theorem jointProb_rgcr_eq_mul_of_far (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Bool) {i j : U} (hij : j ∉ G.ball 4 i) :
    jointProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
      = expProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) i
        * expProb (rgcrDesign w p hp0 hp1) (rgcrAssign G w) (fullExp G x) j := by
  rw [rgcr_jointProb, rgcr_expProb, rgcr_expProb]
  have hdisj := disjoint_ball_two G hij
  rw [FiniteDesign.E_congr _ fun θ => by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
      (clusSet_hopMax_subset G hw θ i) (Finset.disjoint_of_subset_right
        (clusSet_hopMax_subset G hw θ j) hdisj)), pow_add]]
  exact E_mul_of_orderLocal (tok_disjoint hdisj) (orderLocal_pow_clusSet G hw i _)
    (orderLocal_pow_clusSet G hw j _)

/-! ### Theorem 4.6 -/

/-- **Theorem 4.6.** Under RGCR with 1-hop-max on [a graph](hyp:G) with [positive
weights](hyp:hw) and independent cluster randomization with [`0 < p < 1`](hyp:hp0,hp1), for
[responses in `[0, Ȳ]`](hyp:hy), [the HT estimator of the mean outcome under arm `x`
satisfies `Var Ŷˣ ≤ (1/n²) ∑ᵢ Ȳ² |B₄(i)|/πᵢ`](goal). (The paper states it for `x = 1`.) -/
theorem var_hatY_rgcr_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (x : Bool) (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (rgcrDesign w p hp0.le hp1.le).Var
        (hatY (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, Ybar ^ 2 * (G.ball 4 i).card
          / expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i := by
  set D := rgcrDesign w p hp0.le hp1.le
  set π := fun i => expProb D (rgcrAssign G w) (fullExp G x) i
  have hπ : ∀ i, 0 < π i := fun i => rgcr_expProb_pos G hw p hp0 hp1 x i
  have hπ1 : ∀ i, π i ≤ 1 := fun i => D.Pr_le_one _
  rw [var_hatY D _ _ y fun i => (hπ i).ne', ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
  set K := (1 - π i) / π i * Ybar ^ 2
  have hY : 0 ≤ Ybar := (hy i).1.trans (hy i).2
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (by linarith [hπ1 i]) (hπ i).le) (sq_nonneg _)
  have hyy : ∀ j, 0 ≤ y i * y j ∧ y i * y j ≤ Ybar ^ 2 := fun j =>
    ⟨mul_nonneg (hy i).1 (hy j).1, by
      rw [sq]; exact mul_le_mul (hy i).2 (hy j).2 (hy j).1 hY⟩
  -- off-diagonal terms: zero beyond four hops, at most `K` within
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (jointProb D (rgcrAssign G w) (fullExp G x) (fullExp G x) i j - π i * π j)
          / (π i * π j) * y i * y j
        ≤ if j ∈ G.ball 4 i then K else 0 := by
    intro j _
    split_ifs with hj
    · have hjoint : jointProb D (rgcrAssign G w) (fullExp G x) (fullExp G x) i j ≤ π j :=
        D.Pr_mono _ _ fun ω h => h.2
      have hc : (jointProb D (rgcrAssign G w) (fullExp G x) (fullExp G x) i j - π i * π j)
          / (π i * π j) ≤ (1 - π i) / π i := by
        rw [div_le_div_iff₀ (mul_pos (hπ i) (hπ j)) (hπ i)]
        nlinarith [hπ i, hπ j]
      have hc0 : 0 ≤ (1 - π i) / π i := div_nonneg (by linarith [hπ1 i]) (hπ i).le
      calc _ = (jointProb D (rgcrAssign G w) (fullExp G x) (fullExp G x) i j - π i * π j)
              / (π i * π j) * (y i * y j) := by ring
        _ ≤ (1 - π i) / π i * (y i * y j) := by
            rcases le_or_gt 0 ((jointProb D (rgcrAssign G w) (fullExp G x) (fullExp G x) i j
              - π i * π j) / (π i * π j)) with h0 | h0
            · exact mul_le_mul_of_nonneg_right hc (hyy j).1
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0.le (hyy j).1)
                (mul_nonneg hc0 (hyy j).1)
        _ ≤ K := mul_le_mul_of_nonneg_left (hyy j).2 hc0
    · rw [jointProb_rgcr_eq_mul_of_far G hw p hp0.le hp1.le x hj]
      change (π i * π j - π i * π j) / (π i * π j) * y i * y j ≤ 0
      simp
  have hoff := Finset.sum_le_sum hterm
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul] at hoff
  have hcard : ((Finset.univ.erase i ∩ G.ball 4 i).card : ℝ) = (G.ball 4 i).card - 1 := by
    rw [Finset.erase_inter, Finset.univ_inter, Finset.card_erase_of_mem (G.mem_ball_self 4 i)]
    have : 1 ≤ (G.ball 4 i).card := Finset.card_pos.mpr ⟨i, G.mem_ball_self 4 i⟩
    push_cast [this]; ring
  rw [hcard] at hoff
  have hdiag : (1 - π i) / π i * y i ^ 2 ≤ K := by
    have := (hyy i).2
    rw [← sq] at this
    exact mul_le_mul_of_nonneg_left this (div_nonneg (by linarith [hπ1 i]) (hπ i).le)
  have hK' : K ≤ Ybar ^ 2 / π i := by
    simp only [K]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (hπ i)]
    nlinarith [sq_nonneg Ybar, hπ i]
  have hfin : K * (G.ball 4 i).card ≤ Ybar ^ 2 * (G.ball 4 i).card / π i := by
    calc K * (G.ball 4 i).card ≤ Ybar ^ 2 / π i * (G.ball 4 i).card :=
          mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg _)
      _ = Ybar ^ 2 * (G.ball 4 i).card / π i := by ring
  have := add_le_add hdiag hoff
  nlinarith

/-! ### Theorems 4.7, 4.8, 4.14, 4.15 -/

/-- `Var(X − Y) ≤ 2 Var X + 2 Var Y` (the proof of Theorem 4.8). -/
theorem var_sub_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (X Y : Ω → ℝ) :
    D.Var (fun ω => X ω - Y ω) ≤ 2 * D.Var X + 2 * D.Var Y :=
  ExperimentLib.Statistics.DesignBased.Var_sub_le D X Y

omit [Fintype U] in
lemma card_ball_le (G : Graph U) {κ : ℝ} (hG : G.RestrictedGrowth κ) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (i : U) (m : ℕ) :
    ((G.ball (m + 1) i).card : ℝ) ≤ κ ^ m * (dmax + 1) := by
  have hb := G.card_ball_le_pow hG i m
  rw [Graph.ball_one, G.card_cnbhd] at hb
  have hκ := G.nonneg_of_restrictedGrowth hG i
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hκ m))
  push_cast
  linarith [(Nat.cast_le (α := ℝ)).mpr (hdeg i)]

/-- Theorem 4.6 turned into a closed bound from a per-unit bound `Ȳ²|B₄(i)|/πᵢ ≤ c`. -/
lemma var_le_of_unit_bound (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (x : Bool) (y : U → ℝ) (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) (c : ℝ)
    (hc : ∀ i, Ybar ^ 2 * (G.ball 4 i).card
      / expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i ≤ c) :
    (rgcrDesign w p hp0.le hp1.le).Var
        (hatY (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) y)
      ≤ c / (Fintype.card U : ℝ) := by
  refine (var_hatY_rgcr_le G hw p hp0 hp1 x y Ybar hy).trans ?_
  calc _ ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ _i : U, c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hc i) (sq_nonneg _)
    _ = c / (Fintype.card U : ℝ) := inv_card_sq_mul_sum_const c

/-- **Theorem 4.7.** Under RGCR with unweighted 1-hop-max and independent cluster randomization
with [`0 < p < 1`](hyp:hp0,hp1), on [a graph](hyp:G) with [maximum degree `d_max`](hyp:hdeg)
and [restricted growth `κ`](hyp:hG), for [responses in `[0, Ȳ]`](hyp:hy),
[`Var Ŷˣ ≤ Ȳ²(d_max + 1)²κ⁴/(n q)`](goal) with `q = p` for treatment and `1 − p` for control. -/
theorem var_hatY_rgcr_le_growth (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : Bool)
    (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ) (y : U → ℝ)
    (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le).Var
        (hatY (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G x) y)
      ≤ Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 / armProb p x / (Fintype.card U : ℝ) := by
  refine var_le_of_unit_bound G unitW_pos p hp0 hp1 x y Ybar hy _ fun i => ?_
  have hq := armProb_pos hp0 hp1 x
  have hπ := (expProb_rgcr_unit_ge G p hp0.le hp1.le x i dmax hdeg κ hG).2
  have hπpos := rgcr_expProb_pos G unitW_pos p hp0 hp1 x i
  have hb2 := card_ball_le G hG dmax hdeg i 1
  have hb4 := card_ball_le G hG dmax hdeg i 3
  have hκ := G.nonneg_of_restrictedGrowth hG i
  have hB2pos : (0 : ℝ) < (G.ball 2 i).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, G.mem_ball_self 2 i⟩
  -- `1/πᵢ ≤ |B₂(i)|/q`
  have hinv : 1 / expProb (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW)
      (fullExp G x) i ≤ (G.ball 2 i).card / armProb p x := by
    rw [div_le_div_iff₀ hπpos hq]
    rw [div_le_iff₀ hB2pos] at hπ
    linarith
  have hY : 0 ≤ Ybar ^ 2 * ((G.ball 4 i).card : ℝ) := by positivity
  calc Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
        / expProb (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G x) i
      = Ybar ^ 2 * (G.ball 4 i).card * (1 / expProb (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le)
          (rgcrAssign G unitW) (fullExp G x) i) := by ring
    _ ≤ Ybar ^ 2 * (G.ball 4 i).card * ((G.ball 2 i).card / armProb p x) :=
        mul_le_mul_of_nonneg_left hinv hY
    _ ≤ Ybar ^ 2 * (κ ^ 3 * (dmax + 1)) * (κ ^ 1 * (dmax + 1) / armProb p x) := by
        gcongr
    _ = Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 / armProb p x := by ring

/-- **Theorem 4.8.** Under the conditions of Theorem 4.7, with [properly specified potential
outcomes](hyp:hspec) in [`[0, Ȳ]`](hyp:hy1,hy0), [the HT estimator of the GATE satisfies
`Var τ̂ ≤ (2/n)Ȳ²(d_max + 1)²κ⁴(1/p + 1/(1 − p))`](goal). -/
theorem var_htExp_rgcr_le (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (dmax : ℕ)
    (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le).Var
        (htExp (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G true)
          (fullExp G false) μ)
      ≤ 2 / (Fintype.card U : ℝ) * Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 * (1 / p + 1 / (1 - p)) := by
  set D := rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le
  have h1 := var_hatY_rgcr_le_growth G p hp0 hp1 true dmax hdeg κ hG _ Ybar hy1
  have h0 := var_hatY_rgcr_le_growth G p hp0 hp1 false dmax hdeg κ hG _ Ybar hy0
  simp only [armProb, if_true, Bool.false_eq_true, if_false] at h1 h0
  rw [var_htExp_decomp D _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le D _ _).trans ?_
  have e : 2 / (Fintype.card U : ℝ) * Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 * (1 / p + 1 / (1 - p))
      = 2 * (Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 / p / (Fintype.card U : ℝ))
        + 2 * (Ybar ^ 2 * (dmax + 1) ^ 2 * κ ^ 4 / (1 - p) / (Fintype.card U : ℝ)) := by ring
  rw [e]
  linarith

/-- **Theorem 4.14** (weighted 1-hop-max). With [positive weights satisfying
`∑_{j∈B₂(i)} wⱼ ≤ λ wᵢ`](hyp:hlam) (Theorem 4.13's condition) and otherwise the conditions of
Theorem 4.7, [`Var Ŷˣ ≤ Ȳ² λ (d_max + 1) κ³/(n q)`](goal). -/
theorem var_hatY_rgcr_le_of_ball_sum_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (x : Bool) (lam : ℝ)
    (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i)
    (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ) (y : U → ℝ)
    (Ybar : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ Ybar) :
    (rgcrDesign w p hp0.le hp1.le).Var
        (hatY (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) y)
      ≤ Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 / armProb p x / (Fintype.card U : ℝ) := by
  refine var_le_of_unit_bound G hw p hp0 hp1 x y Ybar hy _ fun i => ?_
  have hq := armProb_pos hp0 hp1 x
  have hπ := expProb_rgcr_ge_of_ball_sum_le G hw p hp0.le hp1.le x lam hlam i
  have hπpos := rgcr_expProb_pos G hw p hp0 hp1 x i
  have hb4 := card_ball_le G hG dmax hdeg i 3
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hlpos : 0 < lam := by
    have hS : (0 : ℝ) < ∑ j ∈ G.ball 2 i, (w j : ℝ) :=
      lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
        (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
    by_contra hl; push Not at hl
    have := hlam i; nlinarith
  have hinv : 1 / expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i
      ≤ lam / armProb p x := by
    rw [div_le_div_iff₀ hπpos hq]
    rw [div_le_iff₀ hlpos] at hπ
    linarith
  have hY : 0 ≤ Ybar ^ 2 * ((G.ball 4 i).card : ℝ) := by positivity
  calc Ybar ^ 2 * ((G.ball 4 i).card : ℝ)
        / expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i
      = Ybar ^ 2 * (G.ball 4 i).card * (1 / expProb (rgcrDesign w p hp0.le hp1.le)
          (rgcrAssign G w) (fullExp G x) i) := by ring
    _ ≤ Ybar ^ 2 * (G.ball 4 i).card * (lam / armProb p x) :=
        mul_le_mul_of_nonneg_left hinv hY
    _ ≤ Ybar ^ 2 * (κ ^ 3 * (dmax + 1)) * (lam / armProb p x) := by
        gcongr
    _ = Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 / armProb p x := by ring

/-- **Theorem 4.15** (weighted 1-hop-max, the GATE). Under the conditions of Theorem 4.14 with
[properly specified potential outcomes](hyp:hspec) in [`[0, Ȳ]`](hyp:hy1,hy0),
[`Var τ̂ ≤ (2/n)Ȳ² λ (d_max + 1) κ³ (1/p + 1/(1 − p))`](goal). -/
theorem var_htExp_rgcr_le_of_ball_sum_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (lam : ℝ) (hlam : ∀ i, ∑ j ∈ G.ball 2 i, (w j : ℝ) ≤ lam * w i)
    (dmax : ℕ) (hdeg : ∀ v, G.deg v ≤ dmax) (κ : ℝ) (hG : G.RestrictedGrowth κ)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ybar : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ Ybar)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ Ybar) :
    (rgcrDesign w p hp0.le hp1.le).Var
        (htExp (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G true)
          (fullExp G false) μ)
      ≤ 2 / (Fintype.card U : ℝ) * Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 * (1 / p + 1 / (1 - p)) := by
  set D := rgcrDesign w p hp0.le hp1.le
  have h1 := var_hatY_rgcr_le_of_ball_sum_le G hw p hp0 hp1 true lam hlam dmax hdeg κ hG _ Ybar hy1
  have h0 := var_hatY_rgcr_le_of_ball_sum_le G hw p hp0 hp1 false lam hlam dmax hdeg κ hG _ Ybar hy0
  simp only [armProb, if_true, Bool.false_eq_true, if_false] at h1 h0
  rw [var_htExp_decomp D _ _ _ μ hspec, ← FiniteDesign.Var_sub]
  refine (var_sub_le D _ _).trans ?_
  have e : 2 / (Fintype.card U : ℝ) * Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 * (1 / p + 1 / (1 - p))
      = 2 * (Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 / p / (Fintype.card U : ℝ))
        + 2 * (Ybar ^ 2 * lam * (dmax + 1) * κ ^ 3 / (1 - p) / (Fintype.card U : ℝ)) := by ring
  rw [e]
  linarith

/-! ### Monte Carlo estimation (Theorems 4.5 and 4.12) -/

/-- **Theorem 4.12.** Estimate [unit `i`'s exposure probability](hyp:i) under RGCR with [weighted
1-hop-max](hyp:hw) by averaging the GCR probabilities of [`K ≥ 1` independent
clusterings](hyp:hK) (eq. (4.1)). [The relative error has mean square at most
`(1/(Kq)) ∑_{j∈B₂(i)} wⱼ/wᵢ`](goal). -/
theorem E_mcProb_relErr_sq_le (G : Graph U) {w : U → ℕ} (hw : ∀ i, 0 < w i) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (x : Bool) (i : U) {K : ℕ} (hK : 0 < K) :
    (prodDesign fun _ : Fin K => rankDesign (Tok w)).E
        (fun θs => ((mcProb (fun _ : Ranking (Tok w) => design (C := U) p hp0.le hp1.le)
            (fun ξ => fullExp G x i (rgcrAssign G w ξ)) θs
          - expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i)
          / expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i) ^ 2)
      ≤ 1 / (K * armProb p x) * ((∑ j ∈ G.ball 2 i, (w j : ℝ)) / w i) := by
  have hπpos := rgcr_expProb_pos G hw p hp0 hp1 x i
  have h := mse_rel_mcProb_le hK (rankDesign (Tok w)) (fun _ => design (C := U) p hp0.le hp1.le)
    (fun ξ => fullExp G x i (rgcrAssign G w ξ)) hπpos
  refine h.trans ?_
  have hπ := expProb_rgcr_ge G hw p hp0.le hp1.le x i
  have hq := armProb_pos hp0 hp1 x
  have hwi : (0 : ℝ) < w i := by exact_mod_cast hw i
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set π := (mixDesign (rankDesign (Tok w)) fun _ => design (C := U) p hp0.le hp1.le).Pr
    (fun ξ => fullExp G x i (rgcrAssign G w ξ))
  have hπeq : π = expProb (rgcrDesign w p hp0.le hp1.le) (rgcrAssign G w) (fullExp G x) i := rfl
  rw [← hπeq] at hπ hπpos
  set S := ∑ j ∈ G.ball 2 i, (w j : ℝ)
  have hS : 0 < S := lt_of_lt_of_le hwi (Finset.single_le_sum (f := fun j => (w j : ℝ))
    (fun j _ => Nat.cast_nonneg _) (G.mem_ball_self 2 i))
  -- `(1 − π)/(Kπ) ≤ 1/(Kπ) ≤ S/(K q wᵢ)`
  have h1 : (1 - π) / (K * π) ≤ 1 / (K * π) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine h1.trans ?_
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : armProb p x * (w i / S) ≤ π := hπ
  rw [mul_div_assoc'] at this
  rw [div_le_iff₀ hS] at this
  nlinarith

/-- **Theorem 4.5** (unweighted 1-hop-max): [the Monte Carlo relative error has mean square at
most `|B₂(i)|/(Kq)`](goal) with [`K ≥ 1` draws](hyp:hK). -/
theorem E_mcProb_relErr_sq_le_unit (G : Graph U) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : Bool)
    (i : U) {K : ℕ} (hK : 0 < K) :
    (prodDesign fun _ : Fin K => rankDesign (Tok (unitW : U → ℕ))).E
        (fun θs =>
        ((mcProb (fun _ : Ranking (Tok (unitW : U → ℕ)) => design (C := U) p hp0.le hp1.le)
            (fun ξ => fullExp G x i (rgcrAssign G unitW ξ)) θs
          - expProb (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G x)
          i)
          / expProb (rgcrDesign (unitW : U → ℕ) p hp0.le hp1.le) (rgcrAssign G unitW) (fullExp G x)
          i) ^ 2)
      ≤ (G.ball 2 i).card / (K * armProb p x) := by
  refine (E_mcProb_relErr_sq_le G unitW_pos p hp0 hp1 x i hK).trans (le_of_eq ?_)
  rw [sum_unitW]
  simp [unitW]
  ring

/-! ### Theorem 4.16 -/

/-- **Theorem 4.16.** For [a graph](hyp:G), [`p > 0`](hyp:hp) and [any positive real
weights](hyp:hw), [the variance proxy `H̄(w) = (1/p) ∑ᵢ ∑_{j∈B₂(i)} wⱼ/wᵢ` (eq. (4.4)) is at
least its value `(1/p) ∑ᵢ |B₂(i)|` at uniform weights](goal). -/
theorem sum_card_ball_le_sum_weight_ratio (G : Graph U) (p : ℝ) (hp : 0 < p) (w : U → ℝ)
    (hw : ∀ i, 0 < w i) :
    1 / p * ∑ i, ((G.ball 2 i).card : ℝ) ≤ 1 / p * ∑ i, ∑ j ∈ G.ball 2 i, w j / w i := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set f : U → U → ℝ := fun i j => if j ∈ G.ball 2 i then w j / w i else 0
  have hS : ∑ i, ∑ j ∈ G.ball 2 i, w j / w i = ∑ i, ∑ j, f i j :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hS' : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := Finset.sum_comm
  have hC : ∑ i, ((G.ball 2 i).card : ℝ)
      = ∑ i, ∑ j, if j ∈ G.ball 2 i then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hS, hC]
  have key : ∀ i j, 2 * (if j ∈ G.ball 2 i then (1 : ℝ) else 0) ≤ f i j + f j i := by
    intro i j
    simp only [f, G.mem_ball_comm (v := j) (u := i)]
    split_ifs
    · have hi := hw i; have hj := hw j
      rw [div_add_div _ _ hi.ne' hj.ne', le_div_iff₀ (mul_pos hi hj)]
      nlinarith [sq_nonneg (w i - w j)]
    · norm_num
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key i j
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at this
  linarith

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_6 := var_hatY_rgcr_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_7 := var_hatY_rgcr_le_growth
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_8 := var_htExp_rgcr_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_14 := var_hatY_rgcr_le_of_ball_sum_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_15 := var_htExp_rgcr_le_of_ball_sum_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_12 := E_mcProb_relErr_sq_le
@[deprecated (since := "2026-12-13")] alias ugander_yin_thm_4_5 := E_mcProb_relErr_sq_le_unit
@[deprecated (since := "2026-12-13")]
alias ugander_yin_thm_4_16 := sum_card_ball_le_sum_weight_ratio
@[deprecated (since := "2026-12-13")] alias ugander_yin_lemma_B_6 := jointProb_rgcr_eq_mul_of_far

end ExperimentLib
