/-
M15d: Ugander, Karrer, Backstrom & Kleinberg (2013), "Graph cluster randomization: network
exposure to multiple universes", KDD 2013 (arXiv:1305.6979), §3 and Proposition 4.3.

The generic machinery is in `Exposure.lean` and `ExposureCluster.lean`; this file states the
paper's results and records its errors.

* Proposition 3.1 (exposure probabilities by dynamic programming): the published base case
  `f(1, T) = p·1[T < w_{i1}]` is wrong. `paperF` is the recursion as printed;
  `published_expProb_counterexample` exhibits a two-vertex graph where it gives `0` for a
  probability `p²` (treatment) and `1 − p` for `(1 − p)²` (control). The corrected statement,
  with `f(0, T) = 1[T ≤ 0]`, is `expProb_threshExp_treat_eq` / `expProb_threshExp_control_eq`
  (`expProb_threshExp_true`/`false`), and `Pr_wsum_ge` proves the recursion equals the direct sum.
* Proposition 3.2 (core exposure is rarer than neighborhood exposure):
  `expProb_coreExp_le_threshExp`.
* Proposition 3.3 (bounded degree and bounded cluster size give `O(1/n)` variance), as an
  explicit finite-sample bound: `var_htExp_le_of_bounded_degree`. The proof's claim "`π_ij = πᵢπⱼ`
  iff `Sᵢ ∩ Sⱼ = ∅`" fails for absolute-`k` exposure (`shared_cluster_indep_counterexample`); the
  proposition does not need it.
* Proposition 4.3 (vertex randomization has variance exponential in the degree):
  `le_var_htExp_fullExp`, which is stronger than both the stated bound (`… − 1`) and the proof's
  (`… − 2`): `le_var_htExp_fullExp_sub_one`, `le_var_htExp_fullExp_sub_two`. `var_fullExp_vertex_ge`
  is the version for arbitrary degrees.

See `docs/notes/ugander-proof-check.md`.
-/
module

public import ExperimentLib.Core.Exposure.ExposureCluster
public import ExperimentLib.Core.GraphExamples
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### Proposition 3.1 -/

/-- The paper's recursion for [the weighted tail probability](goal), exactly as printed in
Proposition 3.1, for [a probability](hyp:p) and [weights `w₁, w₂, …`](hyp:w):
`f(1, T) = p·1[T < w₁]`, `f(j, T) = p f(j − 1, T − w_j) + (1 − p) f(j − 1, T)`
(`f(0, ·)` is not defined in the paper; it is set to `0` here and never used below). -/
noncomputable def paperF (p : ℝ) (w : ℕ → ℕ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, T => p * (if T < w 1 then 1 else 0)
  | j + 2, T => p * paperF p w (j + 1) (T - w (j + 2)) + (1 - p) * paperF p w (j + 1) T

/-- **Proposition 3.1 as published is false.** On the graph with two adjacent vertices, each
its own cluster ([`p ∈ (0, 1]`](hyp:hp0,hp1)), vertex `0` has `s = 2` connected clusters, no
neighbor in its own cluster (`w_{is} = 0`) and one neighbor in the other (`w_{i1} = 1`). For
absolute `k = 1` exposure, [the treatment probability is `p²` but the published formula
`p f(s − 1, k − w_{is}) = p f(1, 1)` gives `0`; the control probability is `(1 − p)²` but
`(1 − p)[1 − f(s − 1, dᵢ − k + 1)] = (1 − p)[1 − f(1, 1)]` gives `1 − p`](goal). The corrected
recursion (`tailProb`, base case `f(0, T) = 1[T ≤ 0]`) gives the right values. -/
theorem published_expProb_counterexample (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    expProb (design (C := Fin 2) p hp0.le hp1) (lift id) (absExp pairGraph 1 true) 0 = p ^ 2
    ∧ p * paperF p (fun _ => 1) 1 (1 - 0) = 0
    ∧ expProb (design (C := Fin 2) p hp0.le hp1) (lift id) (absExp pairGraph 1 false) 0
        = (1 - p) ^ 2
    ∧ (1 - p) * (1 - paperF p (fun _ => 1) 1 (1 - 1 + 1)) = 1 - p
    ∧ p * tailProb p [1] (1 - 0) = p ^ 2
    ∧ (1 - p) * (1 - tailProb p [1] (1 - 1 + 1)) = (1 - p) ^ 2 := by
  have hdeg : pairGraph.deg 0 = 1 := by decide
  have hS : (clusSet pairGraph (id : Fin 2 → Fin 2) 0).card = 2 := by decide
  refine ⟨?_, by simp [paperF], ?_, by simp [paperF], by simp [tailProb]; ring,
    by simp [tailProb]; ring⟩
  · have e := expProb_fullExp_true p hp0.le hp1 pairGraph (id : Fin 2 → Fin 2) 0
    rw [hS] at e
    exact (FiniteDesign.Pr_congr _ _ _ fun z =>
      absExp_of_deg_le pairGraph 1 true 0 hdeg.le _).trans e
  · have e := expProb_fullExp_false p hp0.le hp1 pairGraph (id : Fin 2 → Fin 2) 0
    rw [hS] at e
    exact (FiniteDesign.Pr_congr _ _ _ fun z =>
      absExp_of_deg_le pairGraph 1 false 0 hdeg.le _).trans e

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

omit [Fintype U] in
/-- **Proposition 3.1 (treatment), corrected.** "The probability that vertex `i` is treated and
`≥ k` neighboring vertices are treated under independent cluster randomization is given by
`Pr[Z ∈ σ¹ᵢ] = p f(s − 1, k − w_{is}; p, w)`." For [threshold `k`](hyp:k) and [a unit](hyp:i) of
[a graph](hyp:G) under [a clustering](hyp:clus), [this holds with `f = tailProb`](goal) (base
case `f(0, T) = 1[T ≤ 0]`) over the other clusters of `Sᵢ`. -/
theorem expProb_threshExp_treat_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph U)
    (clus : U → C) (k : U → ℝ) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G k true) i
      = p * tailProb p ((otherClus G clus i).map (nbrWeight G clus i))
          (⌈k i⌉ - nbrWeight G clus i (clus i)) :=
  expProb_threshExp_true p hp0 hp1 G clus k i

omit [Fintype U] in
/-- **Proposition 3.1 (control), corrected.** "`Pr[Z ∈ σ⁰ᵢ] = (1 − p)[1 − f(s − 1,
dᵢ − k + 1; p, w)]`" — [this holds with `f = tailProb`](goal) for [threshold `k`](hyp:k), [a
unit](hyp:i) of [a graph](hyp:G) and [a clustering](hyp:clus). -/
theorem expProb_threshExp_control_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : Graph U)
    (clus : U → C) (k : U → ℝ) (i : U) :
    expProb (design (C := C) p hp0 hp1) (lift clus) (threshExp G k false) i
      = (1 - p) * (1 - tailProb p ((otherClus G clus i).map (nbrWeight G clus i))
          ((G.deg i : ℤ) - ⌈k i⌉ + 1)) :=
  expProb_threshExp_false p hp0 hp1 G clus k i

/-! ### Proposition 3.2 -/

noncomputable instance (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) :
    DecidablePred (coreExp G t x i) := Classical.decPred _

omit [Fintype U] in
/-- **Proposition 3.2.** "The probability vertex `i` is network exposed to a treatment condition
under core exposure is less than or equal to the probability under the analogous neighborhood
exposure." For [any design](hyp:D) and [thresholds](hyp:t), [`Pr(core) ≤ Pr(neighborhood)`](goal).
-/
theorem expProb_coreExp_le_threshExp {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (G : Graph U) (t : U → ℝ) (x : Bool) (i : U) :
    expProb D a (coreExp G t x) i ≤ expProb D a (threshExp G t x) i :=
  D.Pr_mono _ _ fun ω => threshExp_of_coreExp G t x i (a ω)

/-! ### Proposition 3.3 -/

omit [Fintype C] in
lemma depSet_subset_biUnion (G : Graph U) (clus : U → C) (i : U) :
    depSet G clus i ⊆
      (Finset.univ.filter fun u => clus u ∈ clusSet G clus i).biUnion G.cnbhd := by
  intro j hj
  obtain ⟨c, hci, hcj⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcj
  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩,
    G.mem_cnbhd_comm.mp hu⟩

omit [Fintype C] in
/-- With [degrees at most `Δ`](hyp:hΔ) and [clusters of at most `c` units](hyp:hc), [each unit
shares a connected cluster with at most `(Δ + 1)² c` units](goal) (the counting step of the
proof of Proposition 3.3). -/
theorem card_depSet_le_bounded (G : Graph U) (clus : U → C) (Δ cmax : ℕ)
    (hΔ : ∀ i, G.deg i ≤ Δ) (hc : ∀ c, (Finset.univ.filter fun u => clus u = c).card ≤ cmax)
    (i : U) : (depSet G clus i).card ≤ (Δ + 1) * cmax * (Δ + 1) := by
  have hS : (clusSet G clus i).card ≤ Δ + 1 :=
    Finset.card_image_le.trans ((G.card_cnbhd i).le.trans (by have := hΔ i; omega))
  have hF : (Finset.univ.filter fun u => clus u ∈ clusSet G clus i).card ≤ (Δ + 1) * cmax := by
    have hsub : (Finset.univ.filter fun u => clus u ∈ clusSet G clus i)
        ⊆ (clusSet G clus i).biUnion fun c => Finset.univ.filter fun u => clus u = c := by
      intro u hu
      exact Finset.mem_biUnion.mpr ⟨clus u, (Finset.mem_filter.mp hu).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ cmax fun c _ => hc c).trans ?_
    rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hS
  refine (Finset.card_le_card (depSet_subset_biUnion G clus i)).trans
    (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (Δ + 1) fun u _ => ?_).trans ?_
  · rw [G.card_cnbhd]; have := hΔ u; omega
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hF

/-- **Proposition 3.3**, finite-sample form. "Assume the potential outcomes `Yᵢ(·)` are all
`O(1)` in `n`. If `G` has maximum degree `O(1)` and the size of each cluster is `O(1)`, then the
variance of the Horvitz–Thompson estimator for full, `k`-neighborhood, and `q`-fractional
neighborhood exposure under graph cluster randomization is `O(1/n)`." With [degrees at most
`Δ`](hyp:hΔ), [clusters of at most `c` units](hyp:hc), [threshold exposures with thresholds at
most the degree](hyp:ht1,ht0), [properly specified](hyp:hspec) [outcomes in
`[0, Y_M]`](hyp:hy1,hy0) and [`p ∈ (0,1)`](hyp:hp0,hp1), [`Var τ̂ ≤ K/n`](goal) with
`K = Y_M²((Δ + 1)² c + 1)[(p^{-(Δ+1)} − 1) + ((1−p)^{-(Δ+1)} − 1) + 2]`. -/
theorem var_htExp_le_of_bounded_degree (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U)
    (clus : U → C)
    (Δ cmax : ℕ) (hΔ : ∀ i, G.deg i ≤ Δ)
    (hc : ∀ c, (Finset.univ.filter fun u => clus u = c).card ≤ cmax)
    (t1 t0 : U → ℝ) (ht1 : ∀ i, t1 i ≤ G.deg i) (ht0 : ∀ i, t0 i ≤ G.deg i)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (threshExp G t1 true) (threshExp G t0 false) μ)
    (YM : ℝ) (hy1 : ∀ i, 0 ≤ μ i (fun _ => true) ∧ μ i (fun _ => true) ≤ YM)
    (hy0 : ∀ i, 0 ≤ μ i (fun _ => false) ∧ μ i (fun _ => false) ≤ YM) :
    (design (C := C) p hp0.le hp1.le).Var
        (htExp (design (C := C) p hp0.le hp1.le) (lift clus) (threshExp G t1 true)
          (threshExp G t0 false) μ)
      ≤ YM ^ 2 * (((Δ + 1) ^ 2 * cmax + 1) *
          ((1 / p ^ (Δ + 1) - 1) + (1 / (1 - p) ^ (Δ + 1) - 1) + 2)) / (Fintype.card U : ℝ) := by
  have hm : ∀ i, (clusSet G clus i).card ≤ Δ + 1 := fun i =>
    Finset.card_image_le.trans ((G.card_cnbhd i).le.trans (by have := hΔ i; omega))
  have hD : ∀ i, (((depSet G clus i).erase i).card : ℝ) ≤ (Δ + 1) ^ 2 * cmax := by
    intro i
    have h := card_depSet_le_bounded G clus Δ cmax hΔ hc i
    have h' : ((depSet G clus i).erase i).card ≤ (Δ + 1) * cmax * (Δ + 1) :=
      (Finset.card_erase_le).trans h
    calc (((depSet G clus i).erase i).card : ℝ) ≤ (((Δ + 1) * cmax * (Δ + 1) : ℕ) : ℝ) := by
          exact_mod_cast h'
      _ = (Δ + 1) ^ 2 * cmax := by push_cast; ring
  refine (var_htExp_cluster_le p hp0 hp1 G clus t1 t0 ht1 ht0 μ hspec YM hy1 hy0 (Δ + 1) hm
    _ hD).trans (le_of_eq ?_)
  ring

/-- **The proof of Proposition 3.3 overstates dependence.** It claims "`π^{xx}_{ij} = πˣᵢπˣⱼ`
if and only if `i` and `j` have no common cluster neighbors" and "whenever `|Sᵢ ∩ Sⱼ| > 0`,
`π^{xx}_{ij} > πˣᵢπˣⱼ` for full, `k`-neighborhood, and `q`-fractional neighborhood exposure".
For absolute `k = 0` exposure on two adjacent vertices in singleton clusters
([`p ∈ (0, 1]`](hyp:hp0,hp1)), [`S₀ ∩ S₁ ≠ ∅` yet `π¹¹₀₁ = π¹₀π¹₁`](goal). The proposition
itself only needs the "if" direction. -/
theorem shared_cluster_indep_counterexample (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ Disjoint (clusSet pairGraph (id : Fin 2 → Fin 2) 0) (clusSet pairGraph id 1)
    ∧ jointProb (design (C := Fin 2) p hp0.le hp1) (lift id) (absExp pairGraph 0 true)
        (absExp pairGraph 0 true) 0 1
      = expProb (design (C := Fin 2) p hp0.le hp1) (lift id) (absExp pairGraph 0 true) 0
        * expProb (design (C := Fin 2) p hp0.le hp1) (lift id) (absExp pairGraph 0 true) 1 := by
  refine ⟨by decide, ?_⟩
  set D := design (C := Fin 2) p hp0.le hp1
  have hk : ∀ (i : Fin 2) (z : Fin 2 → Bool), absExp pairGraph 0 true i (lift id z) ↔
      z i = true := by
    intro i z; simp [absExp, threshExp, lift]
  have h1 : ∀ i : Fin 2, expProb D (lift id) (absExp pairGraph 0 true) i = p := by
    intro i
    have e : D.Pr (fun z => z i = true) = p := E_ind p hp0.le hp1 i
    rw [← e]; exact D.Pr_congr _ _ fun z => hk i z
  have h2 : jointProb D (lift id) (absExp pairGraph 0 true) (absExp pairGraph 0 true) 0 1
      = p ^ 2 := by
    have e := Pr_all_true (C := Fin 2) p hp0.le hp1 {0, 1}
    rw [show ({0, 1} : Finset (Fin 2)).card = 2 by decide] at e
    have hc := D.Pr_congr
      (fun z => absExp pairGraph 0 true 0 (lift id z) ∧ absExp pairGraph 0 true 1 (lift id z))
      (fun z => ∀ c ∈ ({0, 1} : Finset (Fin 2)), z c = true) fun z => by
        constructor
        · rintro ⟨h0, h1⟩ c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact (hk 0 z).mp h0
          · rw [Finset.mem_singleton.mp hc]; exact (hk 1 z).mp h1
        · intro h
          exact ⟨(hk 0 z).mpr (h 0 (by simp)), (hk 1 z).mpr (h 1 (by simp))⟩
    exact hc.trans (by convert e)
  rw [h1, h1, h2, sq]

/-! ### Proposition 4.3 -/

/-- **Proposition 4.3, any degrees.** Under vertex randomization (every vertex its own cluster),
full neighborhood exposure, [properly specified](hyp:hspec) [outcomes at least
`Y_m ≥ 0`](hyp:hYm,hy1,hy0) and [`p ∈ (0,1)`](hyp:hp0,hp1),
[`Var τ̂ ≥ (Y_m²/n²) ∑ᵢ (p^{-(dᵢ+1)} + (1−p)^{-(dᵢ+1)})`](goal). -/
theorem var_fullExp_vertex_ge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false)) :
    (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i,
        Ym ^ 2 * (1 / p ^ (G.deg i + 1) + 1 / (1 - p) ^ (G.deg i + 1))
      ≤ (design (C := U) p hp0.le hp1.le).Var
          (htExp (design (C := U) p hp0.le hp1.le) (lift id) (fullExp G true)
            (fullExp G false) μ) := by
  have h := var_htExp_fullExp_ge p hp0 hp1 G (id : U → U) μ hspec Ym hYm hy1 hy0
  have hS : ∀ i, (clusSet G (id : U → U) i).card = G.deg i + 1 := fun i => by
    rw [clusSet, Finset.image_id, G.card_cnbhd]
  simp only [hS] at h
  exact h

/-- **Proposition 4.3.** "The variance of the HT estimator under full neighborhood exposure for
vertex randomization of a graph with `n` vertices is lower bounded by an exponential function in
the degree `d` of the graph." For [a `d`-regular graph](hyp:hreg), [properly
specified](hyp:hspec) [outcomes at least `Y_m ≥ 0`](hyp:hYm,hy1,hy0) and [`p ∈ (0,1)`](hyp:hp0,hp1),
[`Var τ̂ ≥ (Y_m²/n)(p^{-(d+1)} + (1−p)^{-(d+1)})`](goal). -/
theorem le_var_htExp_fullExp (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (d : ℕ)
    (hreg : ∀ i, G.deg i = d)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false)) :
    Ym ^ 2 / (Fintype.card U : ℝ) * (1 / p ^ (d + 1) + 1 / (1 - p) ^ (d + 1))
      ≤ (design (C := U) p hp0.le hp1.le).Var
          (htExp (design (C := U) p hp0.le hp1.le) (lift id) (fullExp G true)
            (fullExp G false) μ) := by
  have h := var_fullExp_vertex_ge p hp0 hp1 G μ hspec Ym hYm hy1 hy0
  simp only [hreg] at h
  rw [inv_card_sq_mul_sum_const] at h
  refine le_of_eq_of_le ?_ h
  ring

/-- Proposition 4.3 with the constant as stated, `p^{-(d+1)} + (1−p)^{-(d+1)} − 1` ([the
bound](goal)), for [a `d`-regular graph](hyp:hreg). -/
theorem le_var_htExp_fullExp_sub_one (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (d : ℕ)
    (hreg : ∀ i, G.deg i = d)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false)) :
    Ym ^ 2 / (Fintype.card U : ℝ) * (1 / p ^ (d + 1) + 1 / (1 - p) ^ (d + 1) - 1)
      ≤ (design (C := U) p hp0.le hp1.le).Var
          (htExp (design (C := U) p hp0.le hp1.le) (lift id) (fullExp G true)
            (fullExp G false) μ) := by
  refine le_trans ?_ (le_var_htExp_fullExp p hp0 hp1 G d hreg μ hspec Ym hYm hy1 hy0)
  have : 0 ≤ Ym ^ 2 / (Fintype.card U : ℝ) := by positivity
  nlinarith

/-- Proposition 4.3 with the constant of its proof, `p^{-(d+1)} + (1−p)^{-(d+1)} − 2` ([the
bound](goal)), for [a `d`-regular graph](hyp:hreg). -/
theorem le_var_htExp_fullExp_sub_two (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (G : Graph U) (d : ℕ)
    (hreg : ∀ i, G.deg i = d)
    (μ : U → (U → Bool) → ℝ) (hspec : ExposureSpec (fullExp G true) (fullExp G false) μ)
    (Ym : ℝ) (hYm : 0 ≤ Ym) (hy1 : ∀ i, Ym ≤ μ i (fun _ => true))
    (hy0 : ∀ i, Ym ≤ μ i (fun _ => false)) :
    Ym ^ 2 / (Fintype.card U : ℝ) * (1 / p ^ (d + 1) + 1 / (1 - p) ^ (d + 1) - 2)
      ≤ (design (C := U) p hp0.le hp1.le).Var
          (htExp (design (C := U) p hp0.le hp1.le) (lift id) (fullExp G true)
            (fullExp G false) μ) := by
  refine le_trans ?_ (le_var_htExp_fullExp_sub_one p hp0 hp1 G d hreg μ hspec Ym hYm hy1 hy0)
  have : 0 ≤ Ym ^ 2 / (Fintype.card U : ℝ) := by positivity
  nlinarith

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")]
alias prop_3_1_published_counterexample := published_expProb_counterexample
@[deprecated (since := "2026-12-13")] alias ugander_prop_3_1_treat := expProb_threshExp_treat_eq
@[deprecated (since := "2026-12-13")] alias ugander_prop_3_1_control := expProb_threshExp_control_eq
@[deprecated (since := "2026-12-13")] alias ugander_prop_3_2 := expProb_coreExp_le_threshExp
@[deprecated (since := "2026-12-13")] alias ugander_prop_3_3 := var_htExp_le_of_bounded_degree
@[deprecated (since := "2026-12-13")]
alias prop_3_3_proof_counterexample := shared_cluster_indep_counterexample
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_3 := le_var_htExp_fullExp
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_3_stated := le_var_htExp_fullExp_sub_one
@[deprecated (since := "2026-12-13")] alias ugander_prop_4_3_proof := le_var_htExp_fullExp_sub_two

end ExperimentLib
