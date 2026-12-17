/-
JRN-670: Theorem 4 of arXiv:2505.20780v2, the central limit theorem for the pair
Horvitz–Thompson estimator under Bernoulli assignment. See `docs/notes/dyadic-proof-check.md`
("paper B").

* **Pair terms** (`pairR`): `τ̂_HT − τ = (1/n) ∑ R_ij` with
  `R_ij = (Z_ij/p_ij − Z̄_ij/q_ij) Y_ij − τ_ij` (`pairHTb_sub_tauP_eq`). `R_ij` reads only `z_i` and
  `z_j` (`pairR_dep`), and vanishes unless `Y_ij(1,1) ≠ 0` or `Y_ij(0,0) ≠ 0` (`pairR_eq_zero`),
  so the sum runs over the observed pairs `Edge Y` (`sum_pairs_eq_sum_edge`).
* **Dependency graph** (`pairDepGraph`): two pairs are adjacent when they share a unit; pairs
  that share none are independent under Bernoulli assignment. A unit is an endpoint of at most
  `2 |N_i(1) ∪ N_i(0)|` observed pairs (`card_touch_le`), so a closed neighborhood has at most
  `4 · 2 d_∞` members (`card_nbhd_le`), and there are at most `n · 2 d_∞` observed pairs
  (`card_edge_le`), with `d_∞ ≥ max_b max_i |N_i(b)|`.
* **Theorem 4 for `τ̂_HT`** (`pairHTb_clt`): with probabilities in `[c, 1 − c]`, outcomes bounded
  by `K`, `Var(τ̂_HT) > 0` and Assumption 4, `d_∞ n^{-2/3} / sd(τ̂_HT) → 0`, the CDF of
  `(τ̂_HT − τ)/sd(τ̂_HT)` converges pointwise to `Φ`. The proof is the growing-degree
  dependency-graph CLT (`Deps.stein_cdf_clt_of_depGraph_growing`), whose two rate conditions are
  `(d_∞ n^{-2/3}/σ)³` and `(d_∞ n^{-3/4}/σ)⁴` up to constants. `pairHTb_clt_of_cube_rate` takes the
  assumption in the cube form `d_∞³/(n² σ³) → 0`.

Not here: the Hájek estimator (not defined in the library).
-/
module

public import ExperimentLib.Statistics.DesignBased.GrowingDegreeCLT
public import ExperimentLib.Papers.LiMiao.LiMiaoDyadic
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import Causalean.Stat.FiniteDesign.ProductMeasure
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Pair terms -/

/-- The [centered term of the ordered pair `(i, j)`](goal)
`R_ij = (Z_ij/(p_i p_j) − Z̄_ij/(q_i q_j)) Y_ij − τ_ij`. -/
noncomputable def pairR (p : U → ℝ) (Y : PairOut U) (i j : U) (z : U → Bool) : ℝ :=
  (bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j))) * Y i j (z i) (z j)
    - pairTau Y i j

omit [Fintype U] in
/-- `R_ij` reads only `z_i` and `z_j`. -/
lemma pairR_dep (p : U → ℝ) (Y : PairOut U) (i j : U) (z z' : U → Bool)
    (h : ∀ k ∈ ({i, j} : Finset U), z k = z' k) : pairR p Y i j z = pairR p Y i j z' := by
  classical
  have hi := h i (by simp)
  have hj := h j (by simp)
  simp only [pairR, bothT, bothC, treatInd, hi, hj]

omit [Fintype U] [DecidableEq U] in
/-- `R_ij` vanishes on a pair with no observed outcome in either regime. -/
lemma pairR_eq_zero (p : U → ℝ) (Y : PairOut U) (i j : U) (h1 : Y i j true true = 0)
    (h0 : Y i j false false = 0) (z : U → Bool) : pairR p Y i j z = 0 := by
  unfold pairR bothT bothC treatInd pairTau
  cases hzi : z i <;> cases hzj : z j <;> simp [h1, h0]

/-- `τ̂_HT − τ = (1/n) ∑_{i ≠ j} R_ij`. -/
lemma pairHTb_sub_tauP_eq (p : U → ℝ) (Y : PairOut U) (z : U → Bool) :
    pairHTb p Y z - tauP Y = pairMean fun i j => pairR p Y i j z := by
  unfold pairHTb pairHT tauP
  rw [← pairMean_sub]
  rfl

omit [Fintype U] [DecidableEq U] in
/-- `|R_ij| ≤ K/c² + 2K` when [outcomes are bounded by `K`](hyp:hK) and [probabilities lie in
`[c, 1 − c]`](hyp:hc,hcp,hcq). -/
lemma abs_pairR_le (p : U → ℝ) (Y : PairOut U) (K c : ℝ) (hc : 0 < c) (hcp : ∀ i, c ≤ p i)
    (hcq : ∀ i, c ≤ 1 - p i) (hK : ∀ i j b, |Y i j b b| ≤ K) (i j : U) (z : U → Bool) :
    |pairR p Y i j z| ≤ K / c ^ 2 + 2 * K := by
  have hpi := hcp i
  have hpj := hcp j
  have hqi := hcq i
  have hqj := hcq j
  have hτ : |pairTau Y i j| ≤ 2 * K := by
    unfold pairTau
    calc |Y i j true true - Y i j false false| ≤ |Y i j true true| + |Y i j false false| :=
          abs_sub _ _
      _ ≤ 2 * K := by linarith [hK i j true, hK i j false]
  have hc2 : 0 < c ^ 2 := by positivity
  have key : ∀ (d a : ℝ), c ^ 2 ≤ d → |a| ≤ K → |1 / d * a| ≤ K / c ^ 2 := by
    intro d a hd ha
    have hd0 : 0 < d := lt_of_lt_of_le hc2 hd
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hd0)]
    calc 1 / d * |a| ≤ 1 / c ^ 2 * K :=
          mul_le_mul (one_div_le_one_div_of_le hc2 hd) ha (abs_nonneg _) (by positivity)
      _ = K / c ^ 2 := by ring
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK i j true)
  have hpp : c ^ 2 ≤ p i * p j := by nlinarith
  have hqq : c ^ 2 ≤ (1 - p i) * (1 - p j) := by nlinarith
  have hmain : |(bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
      * Y i j (z i) (z j)| ≤ K / c ^ 2 := by
    rcases Bool.eq_false_or_eq_true (z i) with hzi | hzi <;>
      rcases Bool.eq_false_or_eq_true (z j) with hzj | hzj
    · have e : (bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
          * Y i j (z i) (z j) = 1 / (p i * p j) * Y i j true true := by
        simp only [bothT, bothC, treatInd, hzi, hzj]; norm_num
      rw [e]; exact key _ _ hpp (hK i j true)
    · have e : (bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
          * Y i j (z i) (z j) = 0 := by
        simp only [bothT, bothC, treatInd, hzi, hzj]; norm_num
      rw [e, abs_zero]; positivity
    · have e : (bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
          * Y i j (z i) (z j) = 0 := by
        simp only [bothT, bothC, treatInd, hzi, hzj]; norm_num
      rw [e, abs_zero]; positivity
    · have e : (bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
          * Y i j (z i) (z j) = 1 / ((1 - p i) * (1 - p j)) * (-Y i j false false) := by
        simp only [bothT, bothC, treatInd, hzi, hzj]; norm_num
      rw [e]; exact key _ _ hqq (by rw [abs_neg]; exact hK i j false)
  unfold pairR
  calc |(bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j))) * Y i j (z i) (z j)
        - pairTau Y i j|
      ≤ |(bothT i j z / (p i * p j) - bothC i j z / ((1 - p i) * (1 - p j)))
          * Y i j (z i) (z j)| + |pairTau Y i j| := abs_sub _ _
    _ ≤ K / c ^ 2 + 2 * K := add_le_add hmain hτ

/-! ### Observed pairs and the dependency count -/

open scoped Classical in
/-- The [ordered pairs with an outcome in either regime](goal):
`i ≠ j` and `Y_ij(1,1) ≠ 0` or `Y_ij(0,0) ≠ 0`. -/
def Edge (Y : PairOut U) : Type _ :=
  {e : U × U // e.1 ≠ e.2 ∧ (Y e.1 e.2 true true ≠ 0 ∨ Y e.1 e.2 false false ≠ 0)}

open scoped Classical in
noncomputable instance (Y : PairOut U) : Fintype (Edge Y) := by
  unfold Edge; infer_instance

open scoped Classical in
noncomputable instance (Y : PairOut U) : DecidableEq (Edge Y) := by
  unfold Edge; infer_instance

open scoped Classical in
/-- A [sum over ordered pairs of distinct units of a function vanishing off the observed
pairs](goal) is the sum over `Edge Y`. -/
lemma sum_pairs_eq_sum_edge (Y : PairOut U) (f : U → U → ℝ)
    (hf : ∀ i j, Y i j true true = 0 → Y i j false false = 0 → f i j = 0) :
    ∑ i, ∑ j ∈ univ.erase i, f i j = ∑ e : Edge Y, f e.1.1 e.1.2 := by
  set P : U × U → Prop := fun e => e.1 ≠ e.2 ∧ (Y e.1 e.2 true true ≠ 0 ∨ Y e.1 e.2 false false ≠ 0)
  have h1 : ∑ e : Edge Y, f e.1.1 e.1.2 = ∑ x ∈ univ.filter P, f x.1 x.2 :=
    (Finset.sum_subtype (univ.filter P) (fun x => by simp [P]) (fun x => f x.1 x.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_erase_ite]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    have hP : ¬ P (j, j) := fun h => h.1 rfl
    rw [if_pos rfl, if_neg hP]
  · by_cases hs : Y i j true true ≠ 0 ∨ Y i j false false ≠ 0
    · have : P (i, j) := ⟨Ne.symm hji, hs⟩
      rw [if_neg hji, if_pos this]
    · push Not at hs
      have hP : ¬ P (i, j) := fun h => by
        rcases h.2 with h' | h'
        · exact h' hs.1
        · exact h' hs.2
      rw [if_neg hji, if_neg hP, hf i j hs.1 hs.2]

open scoped Classical in
/-- The [partners of unit `u` in either regime](goal), `N_u(1) ∪ N_u(0)`. -/
noncomputable def nbrAll (Y : PairOut U) (u : U) : Finset U :=
  (univ.erase u).filter fun v => (Y u v true true ≠ 0 ∨ Y v u true true ≠ 0)
    ∨ (Y u v false false ≠ 0 ∨ Y v u false false ≠ 0)

open scoped Classical in
lemma card_nbrAll_le (Y : PairOut U) (u : U) :
    (nbrAll Y u).card ≤ nbrD Y u true + nbrD Y u false := by
  unfold nbrAll nbrD
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

open scoped Classical in
/-- The [observed pairs with endpoint `u`](goal). -/
noncomputable def touch (Y : PairOut U) (u : U) : Finset (Edge Y) :=
  univ.filter fun e => e.1.1 = u ∨ e.1.2 = u

open scoped Classical in
/-- A unit is an endpoint of at most `2 |N_u(1) ∪ N_u(0)|` observed pairs. -/
lemma card_touch_le (Y : PairOut U) (u : U) : (touch Y u).card ≤ 2 * (nbrAll Y u).card := by
  let φ : Edge Y → U × Bool := fun e => if e.1.1 = u then (e.1.2, true) else (e.1.1, false)
  have hmaps : ∀ e ∈ touch Y u, φ e ∈ (nbrAll Y u) ×ˢ (univ : Finset Bool) := by
    intro e he
    obtain ⟨hne, hs⟩ := e.2
    have he' := (Finset.mem_filter.mp he).2
    simp only [Finset.mem_product, Finset.mem_univ, and_true, φ]
    split_ifs with h
    · unfold nbrAll
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h' => hne (h.trans h'.symm), Finset.mem_univ _⟩, ?_⟩
      rw [← h]
      rcases hs with hs | hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inr (Or.inl hs)
    · have h2 : e.1.2 = u := he'.resolve_left h
      unfold nbrAll
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, ?_⟩
      rw [← h2]
      rcases hs with hs | hs
      · exact Or.inl (Or.inr hs)
      · exact Or.inr (Or.inr hs)
  have hinj : Set.InjOn φ (touch Y u) := by
    intro e he e' he' hφ
    have hu := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
    apply Subtype.ext
    simp only [φ] at hφ
    split_ifs at hφ with h1 h2 h2
    · exact Prod.ext (h1.trans h2.symm) (Prod.mk.inj hφ).1
    · exact absurd (Prod.mk.inj hφ).2 (by simp)
    · exact absurd (Prod.mk.inj hφ).2 (by simp)
    · exact Prod.ext (Prod.mk.inj hφ).1 ((hu.resolve_left h1).trans (hu'.resolve_left h2).symm)
  calc (touch Y u).card ≤ ((nbrAll Y u) ×ˢ (univ : Finset Bool)).card :=
        Finset.card_le_card_of_injOn φ hmaps hinj
    _ = 2 * (nbrAll Y u).card := by rw [Finset.card_product]; simp [mul_comm]

open scoped Classical in
/-- There are at most `∑_u |N_u(1) ∪ N_u(0)|` observed pairs. -/
lemma card_edge_le (Y : PairOut U) (D : ℕ) (hD : ∀ u, (nbrAll Y u).card ≤ D) :
    Fintype.card (Edge Y) ≤ Fintype.card U * D := by
  let S : Finset (U × U) := univ.biUnion fun u => (nbrAll Y u).image fun v => (u, v)
  have hmaps : ∀ e ∈ (univ : Finset (Edge Y)), (Subtype.val e) ∈ S := by
    intro e _
    obtain ⟨hne, hs⟩ := e.2
    refine Finset.mem_biUnion.mpr ⟨e.1.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨e.1.2, ?_, rfl⟩⟩
    unfold nbrAll
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, ?_⟩
    rcases hs with hs | hs
    · exact Or.inl (Or.inl hs)
    · exact Or.inr (Or.inl hs)
  calc Fintype.card (Edge Y) = (univ : Finset (Edge Y)).card := Finset.card_univ.symm
    _ ≤ S.card := Finset.card_le_card_of_injOn Subtype.val hmaps
        (fun a _ b _ h => Subtype.ext h)
    _ ≤ ∑ u, ((nbrAll Y u).image fun v => (u, v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : U, D := Finset.sum_le_sum fun u _ => Finset.card_image_le.trans (hD u)
    _ = Fintype.card U * D := by simp

/-! ### The dependency graph -/

open MeasureTheory ProbabilityTheory in
/-- The [dependency graph of the pair terms](goal) under Bernoulli assignment, for [a family on
the observed pairs](hyp:X) in which [each term reads only its endpoints](hyp:hX): two pairs are
adjacent iff they share a unit. -/
noncomputable def pairDepGraph (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (Y : PairOut U) (X : Edge Y → (U → Bool) → ℝ)
    (hX : ∀ e (z z' : U → Bool), (∀ k ∈ ({e.1.1, e.1.2} : Finset U), z k = z' k) → X e z = X e z') :
    Causalean.Mathlib.Probability.SteinMethod.DepGraph X (bd p hp0 hp1).toMeasure where
  G e e' := ¬ Disjoint ({e.1.1, e.1.2} : Finset U) {e'.1.1, e'.1.2}
  decG := Classical.decRel _
  refl e := Finset.not_disjoint_iff.mpr ⟨e.1.1, by simp, by simp⟩
  symm e e' h := fun hd => h hd.symm
  meas e := measurable_of_countable _
  indep A B hAB := by
    classical
    have hdisj : Disjoint (A.biUnion fun e => ({e.1.1, e.1.2} : Finset U))
        (B.biUnion fun e => ({e.1.1, e.1.2} : Finset U)) := by
      rw [Finset.disjoint_biUnion_left]
      intro a ha
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      have := hAB a ha b hb
      push Not at this
      exact this
    unfold bd bernoulliDesign
    exact indepFun_prodDesign_of_depends_on_disjoint_blocks _ hdisj _ _
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))
      (fun w w' h => funext fun k => hX k w w' fun c hc =>
        h c (Finset.mem_biUnion.mpr ⟨k, k.2, hc⟩))

open scoped Classical in
/-- A [closed neighborhood](goal) of the pair dependency graph has at most `4D` members when
[every unit has at most `D` partners in either regime](hyp:hD). -/
lemma card_nbhd_le (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
    (X : Edge Y → (U → Bool) → ℝ)
    (hX : ∀ e (z z' : U → Bool), (∀ k ∈ ({e.1.1, e.1.2} : Finset U), z k = z' k) → X e z = X e z')
    (D : ℕ) (hD : ∀ u, (nbrAll Y u).card ≤ D) (e : Edge Y) :
    ((pairDepGraph p hp0 hp1 Y X hX).nbhd e).card ≤ 4 * D := by
  have hsub : (pairDepGraph p hp0 hp1 Y X hX).nbhd e ⊆ touch Y e.1.1 ∪ touch Y e.1.2 := by
    intro e' he'
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at he'
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rw [Finset.mem_union]
    unfold touch
    rcases hx with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.imp Eq.symm Eq.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.imp Eq.symm Eq.symm⟩)
  calc ((pairDepGraph p hp0 hp1 Y X hX).nbhd e).card
      ≤ (touch Y e.1.1 ∪ touch Y e.1.2).card := Finset.card_le_card hsub
    _ ≤ (touch Y e.1.1).card + (touch Y e.1.2).card := Finset.card_union_le _ _
    _ ≤ 2 * D + 2 * D := add_le_add ((card_touch_le Y _).trans (by linarith [hD e.1.1]))
        ((card_touch_le Y _).trans (by linarith [hD e.1.2]))
    _ = 4 * D := by ring

/-! ### Mean of a pair term -/

/-- Under Bernoulli assignment, [each pair term has mean zero](goal). -/
lemma E_pairR (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
    {i j : U} (hij : i ≠ j) : (bd p hp0 hp1).E (pairR p Y i j) = 0 := by
  set h : Bool → Bool → ℝ := fun s t =>
    ((if s then (1 : ℝ) else 0) * (if t then 1 else 0) / (p i * p j)
      - (1 - if s then (1 : ℝ) else 0) * (1 - if t then 1 else 0) / ((1 - p i) * (1 - p j)))
      * Y i j s t - pairTau Y i j
  have hpt : ∀ z, pairR p Y i j z = h (z i) (z j) := fun z => rfl
  rw [FiniteDesign.E_congr _ hpt, E_two]
  have hpi := (hp0 i).ne'
  have hpj := (hp0 j).ne'
  have hqi : 1 - p i ≠ 0 := by linarith [hp1 i]
  have hqj : 1 - p j ≠ 0 := by linarith [hp1 j]
  simp only [cell_bernoulli p _ _ hij, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton, h, coinW, pairTau]
  simp only [if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

/-! ### Theorem 4 -/

open MeasureTheory ProbabilityTheory Filter Topology
open Causalean.Mathlib.Probability.SteinMethod (depSum tendsto_zero_of_pow_tendsto_zero)

/-- **Theorem 4 for `τ̂_HT`, with Assumption 4 in cube form.** Take populations `U n` with
[probabilities in `[c, 1 − c]`](hyp:hc,hcp,hcq) (and so [in `(0, 1)`](hyp:hp0,hp1)), [outcomes
bounded by `K`](hyp:hK) (Assumption 2), [every counterfactual degree at most `d_∞(n)`](hyp:hd),
[positive variance](hyp:hσ) and [`d_∞³/(n² sd(τ̂_HT)³) → 0`](hyp:hrate), the cube of Assumption 4.
Then [the CDF of `(τ̂_HT − τ)/sd(τ̂_HT)` converges pointwise to `Φ`](goal). -/
theorem pairHTb_clt_of_cube_rate {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [hne : ∀ n, Nonempty (U n)]
    (p : ∀ n, U n → ℝ) (hp0 : ∀ n i, 0 < p n i) (hp1 : ∀ n i, p n i < 1)
    (c : ℝ) (hc : 0 < c) (hcp : ∀ n i, c ≤ p n i) (hcq : ∀ n i, c ≤ 1 - p n i)
    (Y : ∀ n, PairOut (U n)) (K : ℝ) (hK : ∀ n i j b, |Y n i j b b| ≤ K)
    (dInf : ℕ → ℕ) (hd : ∀ n i b, nbrD (Y n) i b ≤ dInf n)
    (hσ : ∀ n, 0 < (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)))
    (hrate : Tendsto (fun n => (dInf n : ℝ) ^ 3 / ((Fintype.card (U n) : ℝ) ^ 2
        * Real.sqrt ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ^ 3)) atTop (𝓝 0)) :
    ∀ x : ℝ, Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z =>
        (pairHTb (p n) (Y n) z - tauP (Y n))
          / Real.sqrt ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ≤ x))
      atTop (𝓝 (stdNormalCDF x)) := by
  classical
  set Dn := fun n => bd (p n) (hp0 n) (hp1 n)
  set T : ∀ n, (U n → Bool) → ℝ := fun n => pairHTb (p n) (Y n)
  set sd : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (T n))
  set N : ℕ → ℝ := fun n => (Fintype.card (U n) : ℝ)
  set C : ℝ := K / c ^ 2 + 2 * K
  have hN1 : ∀ n, 1 ≤ N n := fun n => by
    have := Fintype.card_pos (α := U n); simp only [N]; exact_mod_cast this
  have hN : ∀ n, 0 < N n := fun n => by linarith [hN1 n]
  have hsd : ∀ n, 0 < sd n := fun n => Real.sqrt_pos.mpr (hσ n)
  have hK0 : 0 ≤ K := by
    obtain ⟨i⟩ := hne 0
    exact (abs_nonneg _).trans (hK 0 i i true)
  have hC0 : 0 ≤ C := by positivity
  -- the standardized pair terms
  set X' : ∀ n, Edge (Y n) → (U n → Bool) → ℝ :=
    fun n e z => pairR (p n) (Y n) e.1.1 e.1.2 z / (N n * sd n)
  have hX'dep : ∀ n e (z z' : U n → Bool),
      (∀ k ∈ ({e.1.1, e.1.2} : Finset (U n)), z k = z' k) → X' n e z = X' n e z' :=
    fun n e z z' h => by simp only [X']; rw [pairR_dep (p n) (Y n) e.1.1 e.1.2 z z' h]
  set DG := fun n => pairDepGraph (p n) (hp0 n) (hp1 n) (Y n) (X' n) (hX'dep n)
  set m : ℕ → ℕ := fun n => 4 * (2 * dInf n)
  have hD : ∀ n u, (nbrAll (Y n) u).card ≤ 2 * dInf n := fun n u =>
    (card_nbrAll_le (Y n) u).trans (by linarith [hd n u true, hd n u false])
  have hdeg : ∀ n e, ((DG n).nbhd e).card ≤ m n := fun n e =>
    card_nbhd_le (p n) (hp0 n) (hp1 n) (Y n) (X' n) (hX'dep n) (2 * dInf n) (hD n) e
  set B : ℕ → ℝ := fun n => C / (N n * sd n)
  have hB : ∀ n, 0 ≤ B n := fun n => by have := hN n; have := hsd n; positivity
  have hbound : ∀ n e z, |X' n e z| ≤ B n := fun n e z => by
    have h := abs_pairR_le (p n) (Y n) K c hc (hcp n) (hcq n) (hK n) e.1.1 e.1.2 z
    have hden : 0 < N n * sd n := mul_pos (hN n) (hsd n)
    simp only [X', B]
    rw [abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right h hden.le
  -- the standardized sum
  have hsum : ∀ n z, depSum (X' n) z = (T n z - tauP (Y n)) / sd n := fun n z => by
    have h1 : ∑ e : Edge (Y n), pairR (p n) (Y n) e.1.1 e.1.2 z
        = ∑ i, ∑ j ∈ univ.erase i, pairR (p n) (Y n) i j z :=
      (sum_pairs_eq_sum_edge (Y n) (fun i j => pairR (p n) (Y n) i j z)
        fun i j h1 h0 => pairR_eq_zero (p n) (Y n) i j h1 h0 z).symm
    have h2 : T n z - tauP (Y n) = 1 / N n * ∑ i, ∑ j ∈ univ.erase i, pairR (p n) (Y n) i j z := by
      simp only [T]; rw [pairHTb_sub_tauP_eq]; rfl
    simp only [depSum, X']
    rw [← Finset.sum_div, h1, h2]
    have := (hN n).ne'
    have := (hsd n).ne'
    field_simp
  have hET : ∀ n, (Dn n).E (T n) = tauP (Y n) := fun n =>
    E_pairHT_bernoulli (p n) (hp0 n) (hp1 n) (Y n)
  have hmean : ∀ n e, (Dn n).E (X' n e) = 0 := fun n e => by
    simp only [X', div_eq_mul_inv]
    have h0 : (Dn n).E (pairR (p n) (Y n) e.1.1 e.1.2) = 0 :=
      E_pairR (p n) (hp0 n) (hp1 n) (Y n) e.2.1
    rw [FiniteDesign.E_mul_const, h0, zero_mul]
  -- the number of observed pairs
  have hcardE : ∀ n, (Fintype.card (Edge (Y n)) : ℝ) ≤ N n * (2 * dInf n) := fun n => by
    have := card_edge_le (Y n) (2 * dInf n) (hD n)
    simp only [N]; exact_mod_cast this
  -- the rates
  set x : ℕ → ℝ := fun n => (dInf n : ℝ) ^ 3 / (N n ^ 2 * sd n ^ 3)
  have hx0 : ∀ n, 0 ≤ x n := fun n => by have := hN n; have := hsd n; positivity
  have hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (Edge (Y n)) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => 128 * C ^ 3 * x n) atTop (𝓝 0) := by
      simpa using hrate.const_mul (128 * C ^ 3)
    refine squeeze_zero (fun n => by have := hB n; positivity) (fun n => ?_) hlim
    have hN0 := hN n
    have hs0 := hsd n
    have hm : (m n : ℝ) = 8 * dInf n := by simp only [m]; push_cast; ring
    rw [hm]
    calc (8 * (dInf n : ℝ)) ^ 2 * (Fintype.card (Edge (Y n)) : ℝ) * B n ^ 3
        ≤ (8 * (dInf n : ℝ)) ^ 2 * (N n * (2 * dInf n)) * B n ^ 3 := by
          gcongr; exact hcardE n
      _ = 128 * C ^ 3 * x n := by
          simp only [B, x]; field_simp; ring
  have hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (Edge (Y n)) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0) := by
    set y : ℕ → ℝ := fun n => (dInf n : ℝ) ^ 4 / (N n ^ 3 * sd n ^ 4)
    have hy0 : ∀ n, 0 ≤ y n := fun n => by have := hN n; have := hsd n; positivity
    have hy : Tendsto y atTop (𝓝 0) := by
      refine tendsto_zero_of_pow_tendsto_zero (p := 3) (by norm_num) hy0 ?_
      have hx4 : Tendsto (fun n => x n ^ 4) atTop (𝓝 0) := by
        simpa using hrate.pow 4
      refine squeeze_zero (fun n => pow_nonneg (hy0 n) 3) (fun n => ?_) hx4
      have hN0 := hN n
      have hs0 := hsd n
      have h1 := hN1 n
      simp only [y, x]
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : ((dInf n : ℝ) ^ 4) ^ 3 = ((dInf n : ℝ) ^ 3) ^ 4 := by ring
      rw [e1]
      have hd0 : 0 ≤ ((dInf n : ℝ) ^ 3) ^ 4 := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hd0
      have e2 : (N n ^ 3 * sd n ^ 4) ^ 3 = N n * (N n ^ 2 * sd n ^ 3) ^ 4 := by ring
      rw [e2]
      have : 0 ≤ (N n ^ 2 * sd n ^ 3) ^ 4 := by positivity
      nlinarith
    have hlim : Tendsto (fun n => 1024 * C ^ 4 * y n) atTop (𝓝 0) := by
      simpa using hy.const_mul (1024 * C ^ 4)
    refine squeeze_zero (fun n => by have := hB n; positivity) (fun n => ?_) hlim
    have hN0 := hN n
    have hs0 := hsd n
    have hm : (m n : ℝ) = 8 * dInf n := by simp only [m]; push_cast; ring
    rw [hm]
    calc (8 * (dInf n : ℝ)) ^ 3 * (Fintype.card (Edge (Y n)) : ℝ) * B n ^ 4
        ≤ (8 * (dInf n : ℝ)) ^ 3 * (N n * (2 * dInf n)) * B n ^ 4 := by
          gcongr; exact hcardE n
      _ = 1024 * C ^ 4 * y n := by
          simp only [B, y]; field_simp; ring
  have hclt := Statistics.DesignBased.design_cdf_clt_of_depGraph_growing Dn T
    (fun n => Real.sqrt_pos.mp (hsd n)) X' DG m hdeg B hB hbound hrate1 hrate2
    hmean (fun n z => by rw [hET n]; exact hsum n z)
  intro x0
  simpa only [hET] using hclt x0

/-- **Theorem 4 for `τ̂_HT`** (Bernoulli assignment), with Assumption 4 as printed for `σ_HT`:
under the hypotheses of `pairHTb_clt_of_cube_rate` with [`d_∞ n^{-2/3}/sd(τ̂_HT) → 0`](hyp:hA4) in
place of its cube, [the CDF of `(τ̂_HT − τ)/sd(τ̂_HT)` converges pointwise to `Φ`](goal). -/
theorem pairHTb_clt {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)]
    [∀ n, Nonempty (U n)]
    (p : ∀ n, U n → ℝ) (hp0 : ∀ n i, 0 < p n i) (hp1 : ∀ n i, p n i < 1)
    (c : ℝ) (hc : 0 < c) (hcp : ∀ n i, c ≤ p n i) (hcq : ∀ n i, c ≤ 1 - p n i)
    (Y : ∀ n, PairOut (U n)) (K : ℝ) (hK : ∀ n i j b, |Y n i j b b| ≤ K)
    (dInf : ℕ → ℕ) (hd : ∀ n i b, nbrD (Y n) i b ≤ dInf n)
    (hσ : ∀ n, 0 < (bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)))
    (hA4 : Tendsto (fun n => (dInf n : ℝ) * (Fintype.card (U n) : ℝ) ^ (-(2 / 3 : ℝ))
        / Real.sqrt ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)))) atTop (𝓝 0)) :
    ∀ x : ℝ, Tendsto (fun n => (bd (p n) (hp0 n) (hp1 n)).Pr (fun z =>
        (pairHTb (p n) (Y n) z - tauP (Y n))
          / Real.sqrt ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n))) ≤ x))
      atTop (𝓝 (stdNormalCDF x)) := by
  refine pairHTb_clt_of_cube_rate p hp0 hp1 c hc hcp hcq Y K hK dInf hd hσ ?_
  refine (by simpa using hA4.pow 3 : Tendsto (fun n => ((dInf n : ℝ)
    * (Fintype.card (U n) : ℝ) ^ (-(2 / 3 : ℝ))
      / Real.sqrt ((bd (p n) (hp0 n) (hp1 n)).Var (pairHTb (p n) (Y n)))) ^ 3) atTop (𝓝 0)).congr
    fun n => ?_
  have hN : (0 : ℝ) ≤ Fintype.card (U n) := Nat.cast_nonneg _
  have hr : ((Fintype.card (U n) : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = ((Fintype.card (U n) : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN]
    norm_num
  rw [div_pow, mul_pow, hr]
  ring

end Dyadic
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Dyadic

@[deprecated (since := "2026-12-13")] alias lm_theorem4_cube := pairHTb_clt_of_cube_rate
@[deprecated (since := "2026-12-13")] alias lm_theorem4 := pairHTb_clt

end ExperimentLib.Dyadic
