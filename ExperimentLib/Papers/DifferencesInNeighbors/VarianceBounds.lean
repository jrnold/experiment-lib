module

public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighborsCLT
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Variance bounds for DM, DN, and Horvitz–Thompson

Peng, Ye & Zheng (arXiv:2503.02271): variance bounds for the DM, DN and Horvitz–Thompson
estimators under unit and cluster randomization, with the degree factors that Tables 1 and 2, §5
and Theorem 4 omit. See `docs/notes/differences-in-neighbors-proof-check.md`.

* `var_avg_le_of_sets`: the common step. If term `i` depends only on the coins in `Sᵢ`, each `Sᵢ`
  has at most `s` coins, each coin lies in at most `n` of the sets, and `E Tᵢ² ≤ V`, then
  `Var((1/N) ∑ Tᵢ) ≤ s n V/N`.
* Second moments of one term (`E_sq_dm_le`, `E_sq_dn_le`, `E_sq_ht_le`), with `q = 1/(p(1 − p))`.
* Unit level, degrees at most `d`: `Var(DM) ≤ (d + 1)² q Y²/N` (`var_dm_le`),
  `Var(DN) ≤ (d + 1)⁴ q² Y²/N` (`var_dn_le_sq`), and
  `Var(HT) ≤ (d + 1)² (p^{−(d+1)} + (1 − p)^{−(d+1)}) Y²/N` (`var_htClosed_le`).
* Cluster level, at most `d` cluster neighbors per unit and at most `n` units whose closed cluster
  neighborhood contains one cluster: `Var(DN-Cluster) ≤ (d + 1)³ q² Y² n/N`
  (`var_dnCluster_le`, the repair of Theorem 4), and the DM and HT analogues.
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace DiffNbrs

/-! ### The common step -/

section Sets

variable {U C : Type*} [Fintype U] [Fintype C] [DecidableEq C]
variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- Terms that depend on disjoint sets of coins are uncorrelated under a Bernoulli design. -/
lemma cov_eq_zero_of_disjoint {S S' : Finset C} (hS : Disjoint S S') (X X' : (C → Bool) → ℝ)
    (hX : ∀ z z', (∀ c ∈ S, z c = z' c) → X z = X z')
    (hX' : ∀ z z', (∀ c ∈ S', z c = z' c) → X' z = X' z') :
    (bern C p hp0 hp1).Cov X X' = 0 := by
  rw [FiniteDesign.Cov_eq]
  have h := FiniteDesign.E_prod_block_mul (fun _ : C => coinDesign p hp0 hp1) S X X' hX
    (fun w w' hw => hX' w w' fun k hk => hw k fun hki => Finset.disjoint_left.mp hS hki hk)
  have h' : (bern C p hp0 hp1).E (fun z => X z * X' z)
      = (bern C p hp0 hp1).E X * (bern C p hp0 hp1).E X' := h
  rw [h', sub_self]

/-- **Variance of an average of local terms.** If `Tᵢ` depends only on the coins in `Sᵢ`,
`|Sᵢ| ≤ s`, every coin lies in at most `n` of the `Sᵢ`, and `E Tᵢ² ≤ V`, then
`Var((1/N) ∑ᵢ Tᵢ) ≤ s n V/N`. -/
theorem var_avg_le_of_sets (S : U → Finset C) (T : U → (C → Bool) → ℝ)
    (hT : ∀ i z z', (∀ c ∈ S i, z c = z' c) → T i z = T i z') (s n : ℕ)
    (hs : ∀ i, (S i).card ≤ s) (hn : ∀ c, (univ.filter fun i => c ∈ S i).card ≤ n) (V : ℝ)
    (hV : ∀ i, (bern C p hp0 hp1).E (fun z => T i z ^ 2) ≤ V) :
    (bern C p hp0 hp1).Var (fun z => (1 / (Fintype.card U : ℝ)) * ∑ i, T i z)
      ≤ (s : ℝ) * n * V / (Fintype.card U : ℝ) := by
  set D := bern C p hp0 hp1
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · have := Statistics.DesignBased.Var_le_E_sq D (fun _ => (0 : ℝ))
    simpa [h0, FiniteDesign.E_const] using this
  have hN : (0 : ℝ) < Fintype.card U := by exact_mod_cast hpos
  have hV0 : 0 ≤ V := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
    exact (FiniteDesign.E_nonneg D fun z => sq_nonneg (T i z)).trans (hV i)
  set N : U → Finset U := fun i => univ.filter fun j => ¬ Disjoint (S i) (S j) with hNdef
  have hcard : ∀ i, (N i).card ≤ s * n := by
    classical
    intro i
    have hsub : N i ⊆ (S i).biUnion fun c => univ.filter fun j => c ∈ S j := by
      intro j hj
      obtain ⟨c, hc, hc'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
      refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
      simpa using hc'
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum fun c _ => hn c).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hs i)
  have hvar := Statistics.DesignBased.Var_sum_le_sum_card_mul_Var D T N
    (fun i j hj => by
      rw [hNdef, Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, fun h => hj.2 h.symm⟩)
    (fun i j hj => cov_eq_zero_of_disjoint hp0 hp1
      (by simpa [hNdef] using hj) (T i) (T j) (hT i) (hT j))
  have hsum : ∑ i, ((N i).card : ℝ) * D.Var (T i) ≤ (Fintype.card U : ℝ) * ((s : ℝ) * n * V) := by
    have hrow : ∀ i ∈ univ, ((N i).card : ℝ) * D.Var (T i) ≤ (s : ℝ) * n * V := by
      intro i _
      have h1 : D.Var (T i) ≤ V := (Statistics.DesignBased.Var_le_E_sq D (T i)).trans (hV i)
      have h2 : ((N i).card : ℝ) ≤ (s : ℝ) * n := by exact_mod_cast hcard i
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right h2 hV0)
    refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [FiniteDesign.Var_const_mul]
  calc (1 / (Fintype.card U : ℝ)) ^ 2 * D.Var (fun z => ∑ i, T i z)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ((Fintype.card U : ℝ) * ((s : ℝ) * n * V)) :=
        mul_le_mul_of_nonneg_left (hvar.trans hsum) (by positivity)
    _ = _ := by field_simp

end Sets

/-! ### Second moments of one term -/

section Moments

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

lemma one_le_q : 1 ≤ 1 / (p * (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma E_eta_sq (o : V) : (bern V p hp0 hp1).E (fun z => eta p (z o) ^ 2) = 1 / (p * (1 - p)) := by
  rw [← coin_eta_sq hp0' hp1', coinMean]
  exact Statistics.DesignBased.bernUniform_E_eval p hp0 hp1 o (fun b => eta p b ^ 2)

/-- `E[ξₒ² ηᵥ²] ≤ q²` for `v ≠ o`, with `q = 1/(p(1 − p))`. -/
lemma E_xi_sq_eta_sq_le {o v : V} (hvo : v ≠ o) :
    (bern V p hp0 hp1).E (fun z => xi p (z o) ^ 2 * eta p (z v) ^ 2)
      ≤ (1 / (p * (1 - p))) ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  have hpt : ∀ z : V → Bool, xi p (z o) ^ 2 * eta p (z v) ^ 2
      = (if z o then xi p true ^ 2 else xi p false ^ 2) * eta p (z v) ^ 2 := by
    intro z; cases z o <;> simp
  rw [FiniteDesign.E_congr _ hpt, E_bool_mul hp0 hp1]
  simp only [Function.update_of_ne hvo, E_eta_sq hp0 hp1 hp0' hp1']
  have hxi : p * xi p true ^ 2 + (1 - p) * xi p false ^ 2 ≤ 1 / (p * (1 - p)) := by
    have := coin_xi_sq hp0' hp1'
    simp only [coinMean] at this
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hq0 : 0 ≤ 1 / (p * (1 - p)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hxi hq0]

/-- One DM term: `E[(ηₒ X)²] ≤ q Y²` when `|X| ≤ Y`. -/
lemma E_sq_dm_le (o : V) (X : (V → Bool) → ℝ) (Y : ℝ) (hX : ∀ z, |X z| ≤ Y) :
    (bern V p hp0 hp1).E (fun z => (eta p (z o) * X z) ^ 2) ≤ 1 / (p * (1 - p)) * Y ^ 2 := by
  rw [← E_eta_sq hp0 hp1 hp0' hp1' o, ← FiniteDesign.E_mul_const]
  refine FiniteDesign.E_mono _ fun z => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp (hX z)).1 (abs_le.mp (hX z)).2)
    (sq_nonneg _)

/-- One DN term: `E[(w X)²] ≤ (|S| + 1)² q² Y²` for the DN weight `w = ηₒ + ξₒ ∑_{v ∈ S} ηᵥ` with
`o ∉ S`, when `|X| ≤ Y`. -/
lemma E_sq_dn_le (o : V) (S : Finset V) (ho : o ∉ S) (X : (V → Bool) → ℝ) (Y : ℝ)
    (hX : ∀ z, |X z| ≤ Y) :
    (bern V p hp0 hp1).E (fun z => (dnWeight p o S z * X z) ^ 2)
      ≤ ((S.card : ℝ) + 1) ^ 2 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2 := by
  set q := 1 / (p * (1 - p)) with hq
  have hq1 : 1 ≤ q := one_le_q hp0' hp1'
  have hcs : ∀ z, dnWeight p o S z ^ 2
      ≤ ((S.card : ℝ) + 1) * (eta p (z o) ^ 2 + ∑ v ∈ S, xi p (z o) ^ 2 * eta p (z v) ^ 2) := by
    intro z
    have h := sq_sum_le_card_mul_sum_sq (s := insert o S)
      (f := fun u => if u = o then eta p (z o) else xi p (z o) * eta p (z u))
    have hne : ∀ v ∈ S, v ≠ o := fun v hv e => ho (e ▸ hv)
    have e1 : ∑ u ∈ S, (if u = o then eta p (z o) else xi p (z o) * eta p (z u))
        = xi p (z o) * ∑ u ∈ S, eta p (z u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv => by simp only [hne v hv, ite_false]
    have e2 : ∑ u ∈ S, (if u = o then eta p (z o) else xi p (z o) * eta p (z u)) ^ 2
        = ∑ u ∈ S, xi p (z o) ^ 2 * eta p (z u) ^ 2 :=
      Finset.sum_congr rfl fun v hv => by simp only [hne v hv, ite_false, mul_pow]
    rw [Finset.sum_insert ho, Finset.sum_insert ho, Finset.card_insert_of_notMem ho, e1, e2] at h
    simp only [ite_true] at h
    push_cast at h
    exact h
  have hpt : ∀ z, (dnWeight p o S z * X z) ^ 2
      ≤ (((S.card : ℝ) + 1) * Y ^ 2)
          * (eta p (z o) ^ 2 + ∑ v ∈ S, xi p (z o) ^ 2 * eta p (z v) ^ 2) := by
    intro z
    have hXY : X z ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.mp (hX z)).1 (abs_le.mp (hX z)).2
    calc (dnWeight p o S z * X z) ^ 2 = dnWeight p o S z ^ 2 * X z ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul (hcs z) hXY (sq_nonneg _) (by positivity)
      _ = _ := by ring
  refine (FiniteDesign.E_mono _ hpt).trans ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_sum,
    E_eta_sq hp0 hp1 hp0' hp1']
  have hsum : ∑ v ∈ S, (bern V p hp0 hp1).E (fun z => xi p (z o) ^ 2 * eta p (z v) ^ 2)
      ≤ (S.card : ℝ) * q ^ 2 := by
    refine (Finset.sum_le_sum fun v hv =>
      E_xi_sq_eta_sq_le hp0 hp1 hp0' hp1' (ne_of_mem_of_not_mem hv ho)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hqq : q ≤ q ^ 2 := by nlinarith
  calc ((S.card : ℝ) + 1) * Y ^ 2 * (1 / (p * (1 - p)) + _)
      ≤ ((S.card : ℝ) + 1) * Y ^ 2 * (q ^ 2 + (S.card : ℝ) * q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hqq hsum) (by positivity)
    _ = _ := by ring

omit [Fintype V] [DecidableEq V] hp0' hp1' in
/-- A product of inverse-propensity indicators depends only on the coins of its block. -/
lemma prod_ipw_congr (b : Bool) {S : Finset V} {z z' : V → Bool} (h : ∀ j ∈ S, z j = z' j) :
    ∏ j ∈ S, ipw p b (z j) = ∏ j ∈ S, ipw p b (z' j) :=
  Finset.prod_congr rfl fun j hj => by rw [h j hj]

/-- One Horvitz–Thompson term: with `|S| ≤ s` and `S` nonempty or not, the weight
`∏_{S} zⱼ/p − ∏_{S} (1 − zⱼ)/(1 − p)` times `X`, `|X| ≤ Y`, has second moment at most
`(p^{−s} + (1 − p)^{−s}) Y²`. -/
lemma E_sq_ht_le (S : Finset V) (s : ℕ) (hs : S.card ≤ s) (X : (V → Bool) → ℝ) (Y : ℝ)
    (hX : ∀ z, |X z| ≤ Y) :
    (bern V p hp0 hp1).E
        (fun z => (((∏ j ∈ S, ipw p true (z j)) - ∏ j ∈ S, ipw p false (z j)) * X z) ^ 2)
      ≤ ((1 / p) ^ s + (1 / (1 - p)) ^ s) * Y ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  have hw : ∀ b, 0 < coinW p b := by intro b; cases b <;> simp [coinW] <;> linarith
  have hnn : ∀ b x, 0 ≤ ipw p b x := by
    intro b x; unfold ipw
    exact div_nonneg (by split_ifs <;> norm_num) (hw b).le
  have hsqb : ∀ b x, ipw p b x ^ 2 = 1 / coinW p b * ipw p b x := by
    intro b x; unfold ipw
    have := (hw b).ne'
    split_ifs
    · field_simp
    · simp
  have hPsq : ∀ b (z : V → Bool), (∏ j ∈ S, ipw p b (z j)) ^ 2
      = (1 / coinW p b) ^ S.card * ∏ j ∈ S, ipw p b (z j) := by
    intro b z
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun j _ => hsqb b (z j), Finset.prod_mul_distrib,
      Finset.prod_const]
  have hE : ∀ b, (bern V p hp0 hp1).E (fun z => ∏ j ∈ S, ipw p b (z j)) = 1 := by
    intro b
    have := E_prod_ipw_mul hp0 hp1 hp0' hp1' b S (fun _ => 1)
    simpa using this
  have hpt : ∀ z, (((∏ j ∈ S, ipw p true (z j)) - ∏ j ∈ S, ipw p false (z j)) * X z) ^ 2
      ≤ Y ^ 2 * ((1 / coinW p true) ^ S.card * ∏ j ∈ S, ipw p true (z j)
          + (1 / coinW p false) ^ S.card * ∏ j ∈ S, ipw p false (z j)) := by
    intro z
    rw [← hPsq, ← hPsq, mul_pow, mul_comm]
    have hXY : X z ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.mp (hX z)).1 (abs_le.mp (hX z)).2
    refine mul_le_mul hXY ?_ (sq_nonneg _) (sq_nonneg _)
    have := mul_nonneg (Finset.prod_nonneg fun j (_ : j ∈ S) => hnn true (z j))
      (Finset.prod_nonneg fun j (_ : j ∈ S) => hnn false (z j))
    nlinarith
  refine (FiniteDesign.E_mono _ hpt).trans ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, hE, hE, mul_one, mul_one, mul_comm]
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _)
  · simp only [coinW, ite_true]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hp0']; linarith) hs
  · simp only [coinW, Bool.false_eq_true, ite_false]
    exact pow_le_pow_right₀ (by rw [le_div_iff₀ hq]; linarith) hs

end Moments

/-! ### Unit-level randomization -/

section Unit

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [difference-in-means estimator](goal) (eq. naive) `(1/N) ∑ᵢ ηᵢ Yᵢ`, for [treatment
probability](hyp:p), [potential outcomes](hyp:y) and [an assignment](hyp:z). -/
noncomputable def dm (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, eta p (z i) * y i z

lemma card_mem_closedNbhd_le (G : Graph U) (d : ℕ) (hd : ∀ i, (G.N i).card ≤ d) (c : U) :
    (univ.filter fun i => c ∈ closedNbhd G i).card ≤ d + 1 := by
  have : (univ.filter fun i => c ∈ closedNbhd G i) = closedNbhd G c := by
    ext i; simp [mem_closedNbhd_comm G (j := i) (k := c)]
  rw [this]
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd c) 1)

omit [Fintype U] in
lemma outcome_dep (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (i : U)
    (z z' : U → Bool) (h : ∀ j ∈ closedNbhd G i, z j = z' j) : y i z = y i z' :=
  hy i z z' fun j hj => h j (by
    rcases hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hj)

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- **The DM variance with its degree factor** (§5 and Table 1, repaired). Under neighborhood
interference, with degrees at most `d` and outcomes bounded by `Y`,
`Var(DM) ≤ (d + 1)² Y²/(N p (1 − p))`. -/
theorem var_dm_le (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (d : ℕ)
    (hd : ∀ i, (G.N i).card ≤ d) (Y : ℝ) (hY : ∀ i z, |y i z| ≤ Y) :
    (bern U p hp0 hp1).Var (dm p y)
      ≤ ((d : ℝ) + 1) ^ 2 * (Y ^ 2 / ((Fintype.card U : ℝ) * (p * (1 - p)))) := by
  refine (var_avg_le_of_sets hp0 hp1 (closedNbhd G) (fun i z => eta p (z i) * y i z)
    (fun i z z' h => by
      show eta p (z i) * y i z = eta p (z' i) * y i z'
      rw [h i (Finset.mem_insert_self _ _), outcome_dep G y hy i z z' h])
    (d + 1) (d + 1) (fun i => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1))
    (card_mem_closedNbhd_le G d hd) (1 / (p * (1 - p)) * Y ^ 2)
    (fun i => E_sq_dm_le hp0 hp1 hp0' hp1' i (y i) Y (hY i))).trans (le_of_eq ?_)
  push_cast
  have h1 : p ≠ 0 := hp0'.ne'
  have h2 : 1 - p ≠ 0 := by linarith
  rcases eq_or_ne (Fintype.card U : ℝ) 0 with h | h
  · simp [h]
  · field_simp

/-- **Theorem 2 with a sharper dependence on `p`.** Under neighborhood interference, with degrees
at most `d` and outcomes bounded by `Y`, `Var(DN) ≤ (d + 1)⁴ q² Y²/N`, `q = 1/(p(1 − p))`. For a
fixed `d` this has the printed bound's order `q²`; for growing `d` it does not separate the terms
`d⁴`, `d³ q` and `d q²`. -/
theorem var_dn_le_sq (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (d : ℕ)
    (hd : ∀ i, (G.N i).card ≤ d) (Y : ℝ) (hY : ∀ i z, |y i z| ≤ Y) :
    (bern U p hp0 hp1).Var (dn G p y)
      ≤ ((d : ℝ) + 1) ^ 4 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2 / (Fintype.card U : ℝ) := by
  refine (var_avg_le_of_sets hp0 hp1 (closedNbhd G) (dnTerm G p y)
    (fun i z z' h => dnTerm_dep G p y hy i z z' h)
    (d + 1) (d + 1) (fun i => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1))
    (card_mem_closedNbhd_le G d hd)
    (((d : ℝ) + 1) ^ 2 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2)
    (fun i => ?_)).trans (le_of_eq ?_)
  · refine (E_sq_dn_le hp0 hp1 hp0' hp1' i (G.N i) (G.irrefl i) (y i) Y (hY i)).trans ?_
    have : ((G.N i).card : ℝ) ≤ d := by exact_mod_cast hd i
    gcongr
  · push_cast
    ring

/-- **The Horvitz–Thompson variance with its degree factor** (Table 1, repaired), for the
estimator with products over `Nᵢ ∪ {i}`:
`Var(HT) ≤ (d + 1)² (p^{−(d+1)} + (1 − p)^{−(d+1)}) Y²/N`. -/
theorem var_htClosed_le (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (d : ℕ)
    (hd : ∀ i, (G.N i).card ≤ d) (Y : ℝ) (hY : ∀ i z, |y i z| ≤ Y) :
    (bern U p hp0 hp1).Var (htClosed G p y)
      ≤ ((d : ℝ) + 1) ^ 2 * ((1 / p) ^ (d + 1) + (1 / (1 - p)) ^ (d + 1)) * Y ^ 2
          / (Fintype.card U : ℝ) := by
  have hc : ∀ i, (closedNbhd G i).card ≤ d + 1 := fun i =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)
  refine (var_avg_le_of_sets hp0 hp1 (closedNbhd G)
    (fun i z => ((∏ j ∈ closedNbhd G i, ipw p true (z j))
      - ∏ j ∈ closedNbhd G i, ipw p false (z j)) * y i z)
    (fun i z z' h => by
      show ((∏ j ∈ closedNbhd G i, ipw p true (z j)) - ∏ j ∈ closedNbhd G i, ipw p false (z j))
          * y i z = ((∏ j ∈ closedNbhd G i, ipw p true (z' j))
            - ∏ j ∈ closedNbhd G i, ipw p false (z' j)) * y i z'
      rw [outcome_dep G y hy i z z' h, prod_ipw_congr true h, prod_ipw_congr false h])
    (d + 1) (d + 1) hc (card_mem_closedNbhd_le G d hd) _
    (fun i => E_sq_ht_le hp0 hp1 hp0' hp1' (closedNbhd G i) (d + 1) (hc i) (y i) Y
      (hY i))).trans (le_of_eq ?_)
  push_cast
  ring

end Unit

/-! ### Cluster-level randomization -/

section Cluster

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- The [closed cluster neighborhood of unit `i`](goal): its own cluster and its cluster
neighbors (the appendix's `N_i^C`), for [a graph](hyp:G) and [a clustering](hyp:clus). -/
def closedClusters (G : Graph U) (clus : U → C) (i : U) : Finset C :=
  insert (clus i) (nbrClusters G clus i)

/-- The [cluster-level difference-in-means estimator](goal) `(1/N) ∑ᵢ η_{c(i)} Yᵢ`, for [a
clustering](hyp:clus), [treatment probability](hyp:p), [potential outcomes](hyp:y) and [a cluster
assignment](hyp:Z). -/
noncomputable def dmCluster (clus : U → C) (p : ℝ) (y : U → (U → Bool) → ℝ) (Z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, eta p (Z (clus i)) * y i (lift clus Z)

/-- The [cluster-level Horvitz–Thompson estimator](goal), with products over the closed cluster
neighborhood, for [a graph](hyp:G), [a clustering](hyp:clus), [treatment probability](hyp:p),
[potential outcomes](hyp:y) and [a cluster assignment](hyp:Z). -/
noncomputable def htCluster (G : Graph U) (clus : U → C) (p : ℝ) (y : U → (U → Bool) → ℝ)
    (Z : C → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ((∏ c ∈ closedClusters G clus i, ipw p true (Z c))
    - ∏ c ∈ closedClusters G clus i, ipw p false (Z c)) * y i (lift clus Z)

omit [Fintype U] [Fintype C] in
/-- Under neighborhood interference, unit `i`'s outcome depends only on the coins of its closed
cluster neighborhood. -/
lemma outcome_lift_dep (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (i : U) (Z Z' : C → Bool)
    (h : ∀ c ∈ closedClusters G clus i, Z c = Z' c) : y i (lift clus Z) = y i (lift clus Z') := by
  refine hy i _ _ fun j hj => h (clus j) ?_
  by_cases hc : clus j = clus i
  · rw [hc]; exact Finset.mem_insert_self _ _
  · rcases hj with rfl | hj
    · exact absurd rfl hc
    · exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem clus hj⟩)

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

/-- **Theorem 4, repaired.** Let every unit have at most `d` cluster neighbors, and let every
cluster lie in the closed cluster neighborhood of at most `n` units. Under neighborhood
interference, with outcomes bounded by `Y`,
`Var(DN-Cluster) ≤ (d + 1)³ Y²/(p(1 − p))² · n/N`. -/
theorem var_dnCluster_le (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (d n : ℕ) (hd : ∀ i, (nbrClusters G clus i).card ≤ d)
    (hn : ∀ c, (univ.filter fun i => c ∈ closedClusters G clus i).card ≤ n) (Y : ℝ)
    (hY : ∀ i z, |y i z| ≤ Y) :
    (bern C p hp0 hp1).Var (dnCluster clus p y (nbrClusters G clus))
      ≤ ((d : ℝ) + 1) ^ 3 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2 * (n / (Fintype.card U : ℝ)) := by
  refine (var_avg_le_of_sets hp0 hp1 (closedClusters G clus)
    (fun i Z => dnWeight p (clus i) (nbrClusters G clus i) Z * y i (lift clus Z))
    (fun i Z Z' h => by
      show dnWeight p (clus i) (nbrClusters G clus i) Z * y i (lift clus Z)
        = dnWeight p (clus i) (nbrClusters G clus i) Z' * y i (lift clus Z')
      unfold dnWeight
      rw [outcome_lift_dep G clus y hy i Z Z' h, h _ (Finset.mem_insert_self _ _),
        Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_insert_of_mem hc)]])
    (d + 1) n (fun i => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)) hn
    (((d : ℝ) + 1) ^ 2 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2)
    (fun i => ?_)).trans (le_of_eq ?_)
  · refine (E_sq_dn_le hp0 hp1 hp0' hp1' (clus i) (nbrClusters G clus i)
      (own_not_mem_nbrClusters G clus i) (fun Z => y i (lift clus Z)) Y
      (fun Z => hY i _)).trans ?_
    have : ((nbrClusters G clus i).card : ℝ) ≤ d := by exact_mod_cast hd i
    gcongr
  · push_cast
    ring

/-- **Theorem 4 with balanced exposure.** If in addition no cluster is seen by more than `K` times
the average cluster size, `n ≤ K N/|C|`, then the variance has the printed order `1/|C|`:
`Var(DN-Cluster) ≤ K (d + 1)³ Y²/((p(1 − p))² |C|)`. -/
theorem var_dnCluster_le_card (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (d n : ℕ) (hd : ∀ i, (nbrClusters G clus i).card ≤ d)
    (hn : ∀ c, (univ.filter fun i => c ∈ closedClusters G clus i).card ≤ n) (Y : ℝ)
    (hY : ∀ i z, |y i z| ≤ Y) (K : ℝ)
    (hK : (n : ℝ) / (Fintype.card U : ℝ) ≤ K / (Fintype.card C : ℝ)) :
    (bern C p hp0 hp1).Var (dnCluster clus p y (nbrClusters G clus))
      ≤ ((d : ℝ) + 1) ^ 3 * (1 / (p * (1 - p))) ^ 2 * Y ^ 2 * (K / (Fintype.card C : ℝ)) :=
  (var_dnCluster_le hp0 hp1 hp0' hp1' G clus y hy d n hd hn Y hY).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))

/-- **The cluster DM variance** (Table 2, repaired): `Var(DM) ≤ (d + 1) Y²/(p(1 − p)) · n/N`, with
`d` and `n` as in `var_dnCluster_le`. -/
theorem var_dmCluster_le (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (d n : ℕ) (hd : ∀ i, (nbrClusters G clus i).card ≤ d)
    (hn : ∀ c, (univ.filter fun i => c ∈ closedClusters G clus i).card ≤ n) (Y : ℝ)
    (hY : ∀ i z, |y i z| ≤ Y) :
    (bern C p hp0 hp1).Var (dmCluster clus p y)
      ≤ ((d : ℝ) + 1) * (1 / (p * (1 - p))) * Y ^ 2 * (n / (Fintype.card U : ℝ)) := by
  refine (var_avg_le_of_sets hp0 hp1 (closedClusters G clus)
    (fun i Z => eta p (Z (clus i)) * y i (lift clus Z))
    (fun i Z Z' h => by
      show eta p (Z (clus i)) * y i (lift clus Z) = eta p (Z' (clus i)) * y i (lift clus Z')
      rw [outcome_lift_dep G clus y hy i Z Z' h, h _ (Finset.mem_insert_self _ _)])
    (d + 1) n (fun i => (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)) hn
    (1 / (p * (1 - p)) * Y ^ 2)
    (fun i => E_sq_dm_le hp0 hp1 hp0' hp1' (clus i) (fun Z => y i (lift clus Z)) Y
      (fun Z => hY i _))).trans (le_of_eq ?_)
  push_cast
  ring

/-- **The cluster Horvitz–Thompson variance** (Table 2, repaired):
`Var(HT) ≤ (d + 1) (p^{−(d+1)} + (1 − p)^{−(d+1)}) Y² · n/N`, with `d` and `n` as in
`var_dnCluster_le` and products over the closed cluster neighborhood. -/
theorem var_htCluster_le (G : Graph U) (clus : U → C) (y : U → (U → Bool) → ℝ)
    (hy : NbrInterference G y) (d n : ℕ) (hd : ∀ i, (nbrClusters G clus i).card ≤ d)
    (hn : ∀ c, (univ.filter fun i => c ∈ closedClusters G clus i).card ≤ n) (Y : ℝ)
    (hY : ∀ i z, |y i z| ≤ Y) :
    (bern C p hp0 hp1).Var (htCluster G clus p y)
      ≤ ((d : ℝ) + 1) * ((1 / p) ^ (d + 1) + (1 / (1 - p)) ^ (d + 1)) * Y ^ 2
          * (n / (Fintype.card U : ℝ)) := by
  have hc : ∀ i, (closedClusters G clus i).card ≤ d + 1 := fun i =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd i) 1)
  refine (var_avg_le_of_sets hp0 hp1 (closedClusters G clus)
    (fun i Z => ((∏ c ∈ closedClusters G clus i, ipw p true (Z c))
      - ∏ c ∈ closedClusters G clus i, ipw p false (Z c)) * y i (lift clus Z))
    (fun i Z Z' h => by
      show ((∏ c ∈ closedClusters G clus i, ipw p true (Z c))
          - ∏ c ∈ closedClusters G clus i, ipw p false (Z c)) * y i (lift clus Z)
        = ((∏ c ∈ closedClusters G clus i, ipw p true (Z' c))
          - ∏ c ∈ closedClusters G clus i, ipw p false (Z' c)) * y i (lift clus Z')
      rw [outcome_lift_dep G clus y hy i Z Z' h, prod_ipw_congr true h, prod_ipw_congr false h])
    (d + 1) n hc hn _
    (fun i => E_sq_ht_le hp0 hp1 hp0' hp1' (closedClusters G clus i) (d + 1) (hc i)
      (fun Z => y i (lift clus Z)) Y (fun Z => hY i _))).trans (le_of_eq ?_)
  push_cast
  ring

end Cluster

end DiffNbrs
end ExperimentLib
