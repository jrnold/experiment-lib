module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighborsCLT
public import ExperimentLib.Papers.DifferencesInNeighbors.VarianceBounds

/-!
# Counterexamples to the variance claims

Peng, Ye & Zheng (arXiv:2503.02271): the printed variance bounds that fail. See
`docs/notes/differences-in-neighbors-proof-check.md`.

* **Theorem 4** (`dnCluster_variance_counterexample`). The graph `hub m` has `m + 1` clusters of
  `m` units: a hub cluster `{h₁, …, h_m}` and leaf clusters `B₁, …, B_m`, with `h_l` adjacent to
  every unit of `B_l`. Every unit has one cluster neighbor, so `d_C = 1`. With `Y ≡ 1` and
  `p = 1/2` the estimator is `η_H + (1/m) ∑_l η_l` and `Var(DN-Cluster) = 4 + 4/m`
  (`var_dnCluster_hub`), while the printed bound is a constant times `5/(m + 1)`.
* **The DM variance** (§5 and Table 1). On the complete graph on `n` units with
  `yᵢ = ∏_{j ≠ i} sⱼ`, `sⱼ = 2zⱼ − 1`, and `p = 1/2`, `Var(DM) = 4` for every `n ≥ 1`
  (`var_dm_complete`), against `Y²/(N p(1 − p)) = 4/n`.
* **The HT variance** (Table 1). On the complete graph with `Y ≡ 1` and `p = 1/2`, the repaired
  estimator has variance `2^{n+1}` (`var_htClosed_complete`), against the order `2^{n−1}/n`.
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace DiffNbrs

/-! ### Theorem 4 -/

/-- The variance of a weighted sum of the coins' `η` is `∑ a_c² / (p(1 − p))`. -/
lemma var_sum_eta {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp0' : 0 < p) (hp1' : p < 1) (a : C → ℝ) :
    (bern C p hp0 hp1).Var (fun Z => ∑ c, a c * eta p (Z c))
      = (∑ c, a c ^ 2) * (1 / (p * (1 - p))) := by
  rw [FiniteDesign.Var_linear_comb]
  have hcov : ∀ c c' : C, (bern C p hp0 hp1).Cov (fun Z => eta p (Z c)) (fun Z => eta p (Z c'))
      = if c = c' then 1 / (p * (1 - p)) else 0 := by
    intro c c'
    have hE : ∀ e : C, (bern C p hp0 hp1).E (fun Z => eta p (Z e)) = 0 := fun e => by
      rw [← coin_eta hp0' hp1', coinMean]
      exact Statistics.DesignBased.bernUniform_E_eval p hp0 hp1 e (eta p)
    split_ifs with h
    · subst h
      rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq, hE, E_eta_sq hp0 hp1 hp0' hp1']
      ring
    · exact cov_eq_zero_of_disjoint hp0 hp1 (S := {c}) (S' := {c'})
        (Finset.disjoint_singleton.mpr h) _ _ (fun z z' hz => by rw [hz c (by simp)])
        (fun z z' hz => by rw [hz c' (by simp)])
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [hcov, if_neg hc'.symm, mul_zero]) (by simp),
    hcov, if_pos rfl]
  ring

/-- The [hub graph](goal) with [`m`](hyp:m) leaf clusters: units are pairs `(c, l)` of a cluster
`c ∈ {none} ∪ Fin m` and an index `l`; the hub unit `(none, l)` is adjacent to every unit
`(some l, j)` of leaf cluster `l`, and there are no other edges. -/
def hub (m : ℕ) : Graph (Option (Fin m) × Fin m) where
  N u := univ.filter fun v => (u.1 = none ∧ v.1 = some u.2) ∨ (v.1 = none ∧ u.1 = some v.2)
  symm u v := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact or_comm
  irrefl u := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1] at h2

lemma nbrClusters_hub_none (m : ℕ) (l : Fin m) :
    nbrClusters (hub m) Prod.fst (none, l) = {some l} := by
  ext c
  simp only [nbrClusters, hub, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, v, hv, rfl⟩
    rcases hv with hv | ⟨_, hv⟩
    · exact hv
    · simp at hv
  · rintro rfl
    exact ⟨by simp, (some l, l), Or.inl rfl, rfl⟩

lemma nbrClusters_hub_some (m : ℕ) (l j : Fin m) :
    nbrClusters (hub m) Prod.fst (some l, j) = {none} := by
  ext c
  simp only [nbrClusters, hub, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, v, hv, rfl⟩
    rcases hv with ⟨hv, _⟩ | ⟨hv, _⟩
    · simp at hv
    · exact hv
  · rintro rfl
    exact ⟨by simp, (none, l), Or.inr ⟨rfl, rfl⟩, rfl⟩

lemma card_nbrClusters_hub (m : ℕ) (u : Option (Fin m) × Fin m) :
    (nbrClusters (hub m) Prod.fst u).card = 1 := by
  obtain ⟨_ | l, j⟩ := u
  · rw [nbrClusters_hub_none, Finset.card_singleton]
  · rw [nbrClusters_hub_some, Finset.card_singleton]

/-- **The variance on the hub graph.** With `m ≥ 1` leaf clusters, `Y ≡ 1` and `p = 1/2`,
`Var(DN-Cluster) = 4 + 4/m`. -/
theorem var_dnCluster_hub (m : ℕ) (hm : 1 ≤ m) :
    (bern (Option (Fin m)) (1 / 2) (by norm_num) (by norm_num)).Var
        (dnCluster Prod.fst (1 / 2) (fun _ _ => 1) (nbrClusters (hub m) Prod.fst))
      = 4 + 4 / m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hpt : ∀ Z : Option (Fin m) → Bool,
      dnCluster Prod.fst (1 / 2) (fun _ _ => 1) (nbrClusters (hub m) Prod.fst) Z
        = ∑ c, (match c with | none => (1 : ℝ) | some _ => 1 / m) * eta (1 / 2) (Z c) := by
    intro Z
    simp only [dnCluster, Fintype.sum_prod_type, Fintype.sum_option, nbrClusters_hub_none,
      nbrClusters_hub_some, dnWeight, Finset.sum_singleton, xi_half, one_mul, mul_one,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [FiniteDesign.Var_congr _ hpt,
    var_sum_eta (by norm_num) (by norm_num) (by norm_num) (by norm_num), Fintype.sum_option]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Theorem 4 is false.** No constant `K` makes
`Var(DN-Cluster) ≤ K Y²/|C| (d_C⁴ + d_C³/(p(1 − p)))` hold at `p = 1/2` for every graph, every
partition into nonempty clusters of equal size, and every outcome with neighborhood interference
bounded by `Y`. The cluster neighbors are the appendix's; `d` bounds their number. -/
theorem dnCluster_variance_counterexample :
    ¬ ∃ K : ℝ, ∀ (U C : Type) [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
      (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ) (d : ℕ) (Y : ℝ),
      Function.Surjective clus →
      (∀ c c', (clusterBlock clus c).card = (clusterBlock clus c').card) →
      NbrInterference G y → (∀ i, (nbrClusters G clus i).card ≤ d) → (∀ i z, |y i z| ≤ Y) →
      (bern C (1 / 2) (by norm_num) (by norm_num)).Var
          (dnCluster clus (1 / 2) y (nbrClusters G clus))
        ≤ K * (Y ^ 2 / (Fintype.card C : ℝ)
            * ((d : ℝ) ^ 4 + (d : ℝ) ^ 3 / (1 / 2 * (1 - 1 / 2)))) := by
  rintro ⟨K, hK⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (5 * K / 4))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmK : 5 * K / 4 < m := (le_max_right _ _).trans_lt hm
  have hm1' : 1 ≤ m := by exact_mod_cast hm1.le
  have hblock : ∀ c : Option (Fin m),
      (clusterBlock (Prod.fst : Option (Fin m) × Fin m → _) c).card = m := by
    intro c
    have : clusterBlock (Prod.fst : Option (Fin m) × Fin m → _) c = {c} ×ˢ univ := by
      ext ⟨a, b⟩; simp [clusterBlock, eq_comm]
    rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_fin]
  have h := hK (Option (Fin m) × Fin m) (Option (Fin m)) (hub m) Prod.fst (fun _ _ => 1) 1 1
    (fun c => ⟨(c, ⟨0, hm1'⟩), rfl⟩) (fun c c' => by rw [hblock, hblock])
    (fun _ _ _ _ => rfl) (fun u => (card_nbrClusters_hub m u).le) (fun _ _ => by simp)
  rw [var_dnCluster_hub m hm1'] at h
  simp only [Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) ≤ 4 / (m : ℝ) := by positivity
  have h5 : (4 : ℝ) ≤ 5 * K / ((m : ℝ) + 1) := by
    calc (4 : ℝ) ≤ 4 + 4 / m := by linarith
      _ ≤ _ := h
      _ = _ := by norm_num; ring
  rw [le_div_iff₀ hpos] at h5
  linarith

/-! ### DM and HT on the complete graph -/

/-- The [complete graph](goal) on `n` units. -/
def complete (n : ℕ) : Graph (Fin n) where
  N i := univ.erase i
  symm i j := by simp [ne_comm]
  irrefl i := by simp

/-- The [sign of a coin](goal): `1` if treated, `−1` if not. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The [product outcome](goal) on the complete graph: `yᵢ = ∏_{j ≠ i} sⱼ`. -/
def signOutcome (n : ℕ) (i : Fin n) (z : Fin n → Bool) : ℝ := ∏ j ∈ univ.erase i, sgn (z j)

lemma signOutcome_nbr (n : ℕ) : NbrInterference (complete n) (signOutcome n) := by
  intro i z z' h
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Or.inr hj)]

lemma abs_signOutcome (n : ℕ) (i : Fin n) (z : Fin n → Bool) : |signOutcome n i z| = 1 := by
  rw [signOutcome, Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ => by cases z j <;> simp [sgn]

/-- **The DM variance does not vanish on complete graphs.** With `n ≥ 1` units, all adjacent,
`yᵢ = ∏_{j ≠ i} sⱼ` (so `|yᵢ| = 1`) and `p = 1/2`, `Var(DM) = 4` for every `n`. The outcome has
neighborhood interference. §5 bounds this variance by `Y²/(N p(1 − p)) = 4/n`, and Table 1 gives
its order as `1/N`. -/
theorem var_dm_complete (n : ℕ) (hn : 1 ≤ n) :
    NbrInterference (complete n) (signOutcome n) ∧ (∀ i z, |signOutcome n i z| ≤ 1) ∧
      (bern (Fin n) (1 / 2) (by norm_num) (by norm_num)).Var (dm (1 / 2) (signOutcome n)) = 4 := by
  refine ⟨signOutcome_nbr n, fun i z => (abs_signOutcome n i z).le, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpt : ∀ z, dm (1 / 2) (signOutcome n) z = 2 * ∏ j, sgn (z j) := by
    intro z
    have : ∀ i, eta (1 / 2) (z i) * signOutcome n i z = 2 * ∏ j, sgn (z j) := by
      intro i
      rw [signOutcome, ← Finset.mul_prod_erase univ (fun j => sgn (z j)) (Finset.mem_univ i),
        ← mul_assoc]
      congr 1
      cases z i <;> norm_num [eta, sgn]
    simp only [dm, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hE : (bern (Fin n) (1 / 2) (by norm_num) (by norm_num)).E
      (fun z => 2 * ∏ j, sgn (z j)) = 0 := by
    rw [FiniteDesign.E_const_mul,
      Statistics.DesignBased.bernUniform_E_prod (1 / 2) _ _ (fun _ => sgn),
      Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (by norm_num [sgn]), mul_zero]
  have hsq : ∀ z : Fin n → Bool, (2 * ∏ j, sgn (z j)) ^ 2 = 4 := by
    intro z
    have : (∏ j, sgn (z j)) ^ 2 = 1 := by
      rw [sq, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => sgn_mul_self _
    rw [mul_pow, this]; norm_num
  rw [FiniteDesign.Var_congr _ hpt, FiniteDesign.Var_eq, hE, FiniteDesign.E_congr _ hsq,
    FiniteDesign.E_const]
  norm_num

/-- **The DM variance bound of §5 is false.** On the triangle, the ring `G(3, 2, 0)`, an outcome
with neighborhood interference and `|yᵢ| ≤ 1` has `Var(DM) = 4` at `p = 1/2`, and
`Y²/(N p(1 − p)) = 4/3`. -/
theorem dm_variance_counterexample :
    NbrInterference (complete 3) (signOutcome 3) ∧ (∀ i z, |signOutcome 3 i z| ≤ 1) ∧
      (1 : ℝ) ^ 2 / ((Fintype.card (Fin 3) : ℝ) * (1 / 2 * (1 - 1 / 2)))
        < (bern (Fin 3) (1 / 2) (by norm_num) (by norm_num)).Var (dm (1 / 2) (signOutcome 3)) := by
  obtain ⟨h1, h2, h3⟩ := var_dm_complete 3 (by norm_num)
  refine ⟨h1, h2, ?_⟩
  rw [h3]; norm_num

/-- **The HT variance has a degree factor.** On the complete graph on `n ≥ 1` units, where the
degree is `d = n − 1`, with `Y ≡ 1` and `p = 1/2`, the estimator with products over `Nᵢ ∪ {i}` has
variance `2^{n+1} = 4 · 2^d`. Table 1 gives its order as `2^d/N`. -/
theorem var_htClosed_complete (n : ℕ) (hn : 1 ≤ n) :
    (bern (Fin n) (1 / 2) (by norm_num) (by norm_num)).Var
        (htClosed (complete n) (1 / 2) (fun _ _ => 1)) = 2 ^ (n + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set P : Bool → (Fin n → Bool) → ℝ := fun b z => ∏ j, ipw (1 / 2) b (z j) with hP
  have hpt : ∀ z, htClosed (complete n) (1 / 2) (fun _ _ => 1) z = P true z - P false z := by
    intro z
    have : ∀ i : Fin n, insert i ((complete n).N i) = univ := fun i =>
      Finset.insert_erase (Finset.mem_univ i)
    simp only [htClosed, htEstS, this, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, P]
    field_simp
  have hE : ∀ b, (bern (Fin n) (1 / 2) (by norm_num) (by norm_num)).E (P b) = 1 := by
    intro b
    have := E_prod_ipw_mul (p := 1 / 2) (V := Fin n) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) b univ (fun _ => 1)
    simpa [P] using this
  have hsq : ∀ b z, P b z ^ 2 = 2 ^ n * P b z := by
    intro b z
    simp only [P]
    rw [← Finset.prod_pow]
    have : ∀ x, ipw (1 / 2) b x ^ 2 = 2 * ipw (1 / 2) b x := by
      intro x; cases b <;> cases x <;> norm_num [ipw, coinW]
    rw [Finset.prod_congr rfl fun j _ => this (z j), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hcross : ∀ z, P true z * P false z = 0 := by
    intro z
    simp only [P]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
    cases z ⟨0, hn⟩ <;> simp [ipw]
  have hsq' : ∀ z, (P true z - P false z) ^ 2 = 2 ^ n * P true z + 2 ^ n * P false z := by
    intro z
    have := hcross z
    rw [← hsq, ← hsq]; nlinarith
  rw [FiniteDesign.Var_congr _ hpt, FiniteDesign.Var_eq, FiniteDesign.E_congr _ hsq',
    FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_sub,
    hE, hE]
  ring

end DiffNbrs
end ExperimentLib
