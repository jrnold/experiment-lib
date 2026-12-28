/-
M36 (continued): variance and asymptotic normality of the Differences-in-Neighbors estimator
(Peng, Ye & Zheng, arXiv:2503.02271, Theorem `dn-variance`). See
`docs/notes/differences-in-neighbors-proof-check.md`.

* `dnTerm_dep`: under neighborhood interference, unit `i`'s DN term depends only on the coins of
  its closed neighborhood `{i} ∪ Nᵢ`; `abs_dnTerm_le`: with degree at most `d` and outcomes
  bounded by `Y`, `|termᵢ| ≤ (d + 1) κ² Y`, `κ = 1/p + 1/(1 − p)`.
* **Theorem `dn-variance` at fixed `p`** (`var_dn_le`): `Var(DN) ≤ (d + 1)⁴ κ⁴ Y²/N`. Two terms
  are uncorrelated unless their closed neighborhoods meet, and each term meets at most
  `(d + 1)²` others. The paper's bound is `O(Y²/N (d⁴ + d³/(p(1−p)) + d/(p(1−p))²))`; at fixed
  `p` the order in `d` and `N` is the same, the dependence on `p` is cruder here
  (`var_dn_le_sq` in `VarianceBounds.lean` improves it).
* The main-text sketch's claim that terms of units sharing no neighbor are uncorrelated is false:
  two adjacent units with no common neighbor have `Cov = 3` at `p = 1/2`
  (`cov_adjacent_counterexample`). The appendix proof treats adjacent pairs separately and is not
  affected. `card_depSet_le` bounds the units with meeting closed neighborhoods by `(d + 1)²`; the
  paper's count of at most `d²` other units is sharper.
* **Asymptotic normality** (`dn_clt`, not stated in the paper): for a sequence of graphs with
  `N = n + 1` units, fixed `p`, bounded outcomes, degrees `dₙ` with `(dₙ + 1)¹⁴/N → 0`, and
  `sd(√N · DN) ≥ σ_min > 0`, `(DN − E DN)/sd(DN) ⇒ N(0, 1)`. The proof is the growing-degree
  dependency-graph CLT of `Core/Probability/GrowingDegreeCLT.lean`.
-/
module

public import ExperimentLib.Statistics.DesignBased.GrowingDegreeCLT
public import ExperimentLib.Statistics.DesignBased.BernoulliDepGraph
public import ExperimentLib.Statistics.DesignBased.Variance
public import ExperimentLib.Papers.DifferencesInNeighbors.DifferencesInNeighbors
public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace DiffNbrs

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Locality and boundedness of the summands -/

/-- The [closed neighborhood](goal) `{i} ∪ Nᵢ` of [a unit](hyp:i) in [a graph](hyp:G). -/
def closedNbhd (G : Graph U) (i : U) : Finset U := insert i (G.N i)

/-- [Unit `i`'s DN term](goal) `(ηᵢ + ξᵢ ∑_{j ∈ Nᵢ} ηⱼ) Yᵢ`, for [a graph](hyp:G), [treatment
probability](hyp:p), [potential outcomes](hyp:y) and [an assignment](hyp:z). -/
noncomputable def dnTerm (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (i : U) (z : U → Bool) :
    ℝ := dnWeight p i (G.N i) z * y i z

lemma dn_eq_sum (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    dn G p y z = (1 / (Fintype.card U : ℝ)) * ∑ i, dnTerm G p y i z := rfl

omit [Fintype U] in
/-- Under neighborhood interference, `termᵢ` depends only on the coins of `{i} ∪ Nᵢ`. -/
lemma dnTerm_dep (G : Graph U) (p : ℝ) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    (i : U) (z z' : U → Bool) (h : ∀ j ∈ closedNbhd G i, z j = z' j) :
    dnTerm G p y i z = dnTerm G p y i z' := by
  unfold dnTerm dnWeight
  rw [h i (Finset.mem_insert_self _ _),
    Finset.sum_congr rfl fun v hv => by rw [h v (Finset.mem_insert_of_mem hv)],
    hy i z z' fun j hj => h j (by
      rcases hj with rfl | hj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hj)]

/-- The [weight bound](goal) `κ = 1/p + 1/(1 − p)` for [treatment probability](hyp:p). -/
noncomputable def kp (p : ℝ) : ℝ := 1 / p + 1 / (1 - p)

section Bounds

variable {p : ℝ} (hp0' : 0 < p) (hp1' : p < 1)
include hp0' hp1'

lemma one_le_kp : 1 ≤ kp p := by
  have hq : 0 < 1 - p := by linarith
  have h1 : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0']; linarith
  have h2 : 0 ≤ 1 / (1 - p) := by positivity
  unfold kp; linarith

lemma abs_eta_le (b : Bool) : |eta p b| ≤ kp p := by
  have hq : 0 < 1 - p := by linarith
  have h1 : 0 < 1 / p := by positivity
  have h2 : 0 < 1 / (1 - p) := by positivity
  cases b
  · simp only [eta, Bool.false_eq_true, if_false]
    rw [abs_neg, abs_of_pos h2]; unfold kp; linarith
  · simp only [eta, if_true]
    rw [abs_of_pos h1]; unfold kp; linarith

lemma abs_xi_le (b : Bool) : |xi p b| ≤ kp p := by
  have hq : 0 < 1 - p := by linarith
  have h1 : (1 - p) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith) hp0'.le
  have h2 : p / (1 - p) ≤ 1 / (1 - p) := div_le_div_of_nonneg_right (by linarith) hq.le
  have h3 : 0 < 1 / p := by positivity
  have h4 : 0 < 1 / (1 - p) := by positivity
  cases b
  · simp only [xi, Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (by positivity)]; unfold kp; linarith
  · simp only [xi, if_true]
    rw [abs_of_nonneg (div_nonneg (by linarith) hp0'.le)]; unfold kp; linarith

omit [Fintype U] in
/-- With degree at most `d` and outcomes bounded by `Y`, `|termᵢ| ≤ (d + 1) κ² Y`. -/
lemma abs_dnTerm_le (G : Graph U) (y : U → (U → Bool) → ℝ) (i : U) (d : ℕ)
    (hd : (G.N i).card ≤ d) (Y : ℝ) (hY : ∀ z, |y i z| ≤ Y) (z : U → Bool) :
    |dnTerm G p y i z| ≤ ((d : ℝ) + 1) * kp p ^ 2 * Y := by
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY z)
  have hk1 := one_le_kp hp0' hp1'
  have hsum : |∑ v ∈ G.N i, eta p (z v)| ≤ d * kp p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => abs_eta_le hp0' hp1' (z v)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
  have hw : |dnWeight p i (G.N i) z| ≤ ((d : ℝ) + 1) * kp p ^ 2 := by
    unfold dnWeight
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have he := abs_eta_le hp0' hp1' (z i)
    have hx := abs_xi_le hp0' hp1' (z i)
    have : |xi p (z i)| * |∑ v ∈ G.N i, eta p (z v)| ≤ kp p * (d * kp p) :=
      mul_le_mul hx hsum (abs_nonneg _) (by linarith)
    have hkk : kp p ≤ kp p ^ 2 := by nlinarith
    nlinarith
  unfold dnTerm
  rw [abs_mul]
  exact mul_le_mul hw (hY z) (abs_nonneg _) (by positivity)

end Bounds

/-! ### Theorem `dn-variance` -/

/-- [The units whose closed neighborhoods meet unit `i`'s](goal), as a superset:
`⋃_{k ∈ {i} ∪ Nᵢ} ({k} ∪ N_k)`, for [a graph](hyp:G). -/
def depSet (G : Graph U) (i : U) : Finset U := (closedNbhd G i).biUnion (closedNbhd G)

omit [Fintype U] in
lemma mem_closedNbhd_comm (G : Graph U) {j k : U} : k ∈ closedNbhd G j ↔ j ∈ closedNbhd G k := by
  unfold closedNbhd
  simp only [Finset.mem_insert]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((G.symm _ _).mp h)
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ((G.symm _ _).mp h)

omit [Fintype U] in
lemma disjoint_of_not_mem_depSet (G : Graph U) {i j : U} (hj : j ∉ depSet G i) :
    Disjoint (closedNbhd G i) (closedNbhd G j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  exact hj (Finset.mem_biUnion.mpr ⟨k, hki, (mem_closedNbhd_comm G).mp hkj⟩)

omit [Fintype U] in
lemma card_depSet_le (G : Graph U) (d : ℕ) (hd : ∀ i, (G.N i).card ≤ d) (i : U) :
    (depSet G i).card ≤ (d + 1) * (d + 1) := by
  have hc : ∀ k, (closedNbhd G k).card ≤ d + 1 := fun k =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hd k) 1)
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum fun k _ => hc k).trans ?_
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hc i)

/-- `|Cov(X, Y)| ≤ B²` when `|X|, |Y| ≤ B`. -/
lemma abs_Cov_le {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ} {B : ℝ}
    (hX : ∀ z, |X z| ≤ B) (hY : ∀ z, |Y z| ≤ B) : |D.Cov X Y| ≤ B ^ 2 := by
  have hvar : ∀ W : Ω → ℝ, (∀ z, |W z| ≤ B) → D.Var W ≤ B ^ 2 := by
    intro W hW
    rw [FiniteDesign.Var_eq]
    have : D.E (fun z => W z ^ 2) ≤ B ^ 2 := by
      have := FiniteDesign.abs_E_le D (X := fun z => W z ^ 2) (M := B ^ 2) fun z => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW z) 2
      exact (le_abs_self _).trans this
    nlinarith [sq_nonneg (D.E W)]
  have hc : |D.Cov X Y| ≤ (D.Var X + D.Var Y) / 2 := by
    unfold FiniteDesign.Cov
    refine (Statistics.DesignBased.abs_E_le_E D
      (Y := fun z => ((X z - D.E X) ^ 2 + (Y z - D.E Y) ^ 2) / 2) fun z => ?_).trans (le_of_eq ?_)
    · rw [abs_mul]
      nlinarith [sq_nonneg (|X z - D.E X| - |Y z - D.E Y|), sq_abs (X z - D.E X),
        sq_abs (Y z - D.E Y)]
    · unfold FiniteDesign.Var
      rw [show (fun z => ((X z - D.E X) ^ 2 + (Y z - D.E Y) ^ 2) / 2)
          = fun z => (1 / 2) * ((X z - D.E X) ^ 2 + (Y z - D.E Y) ^ 2) from by
            funext z; ring, FiniteDesign.E_const_mul, FiniteDesign.E_add]
      ring
  linarith [hvar X hX, hvar Y hY]

/-- `Var(DN) = (1/N)² ∑ᵢ ∑ⱼ Cov(termᵢ, termⱼ)`, under any design. -/
lemma var_dn_eq_sum_cov (D : FiniteDesign (U → Bool)) (G : Graph U) (p : ℝ)
    (y : U → (U → Bool) → ℝ) :
    D.Var (dn G p y)
      = (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, D.Cov (dnTerm G p y i) (dnTerm G p y j) := by
  rw [show dn G p y = fun z => (1 / (Fintype.card U : ℝ)) * ∑ i, dnTerm G p y i z from rfl,
    FiniteDesign.Var_const_mul, ← FiniteDesign.Cov_self, FiniteDesign.Cov_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.Cov_sum_right]

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp0' : 0 < p) (hp1' : p < 1)

/-- Terms whose closed neighborhoods are disjoint are uncorrelated. -/
lemma cov_dnTerm_eq_zero (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y)
    {i j : U} (hij : Disjoint (closedNbhd G i) (closedNbhd G j)) :
    (bern U p hp0 hp1).Cov (dnTerm G p y i) (dnTerm G p y j) = 0 := by
  rw [FiniteDesign.Cov_eq]
  have h := FiniteDesign.E_prod_block_mul (fun _ : U => coinDesign p hp0 hp1) (closedNbhd G i)
    (dnTerm G p y i) (dnTerm G p y j)
    (fun w w' hw => dnTerm_dep G p y hy i w w' hw)
    (fun w w' hw => dnTerm_dep G p y hy j w w' fun k hk =>
      hw k fun hki => Finset.disjoint_left.mp hij hki hk)
  have h' : (bern U p hp0 hp1).E (fun z => dnTerm G p y i z * dnTerm G p y j z)
      = (bern U p hp0 hp1).E (dnTerm G p y i) * (bern U p hp0 hp1).E (dnTerm G p y j) := h
  rw [h', sub_self]

include hp0' hp1' in
/-- **Theorem `dn-variance` at fixed `p`.** Under neighborhood interference, with degrees at most
`d` and outcomes bounded by `Y`, `Var(DN) ≤ (d + 1)⁴ κ⁴ Y²/N` with `κ = 1/p + 1/(1 − p)`. -/
theorem var_dn_le (G : Graph U) (y : U → (U → Bool) → ℝ) (hy : NbrInterference G y) (d : ℕ)
    (hd : ∀ i, (G.N i).card ≤ d) (Y : ℝ) (hY : ∀ i z, |y i z| ≤ Y) :
    (bern U p hp0 hp1).Var (dn G p y)
      ≤ ((d : ℝ) + 1) ^ 4 * kp p ^ 4 * Y ^ 2 / (Fintype.card U : ℝ) := by
  set D := bern U p hp0 hp1
  set B : ℝ := ((d : ℝ) + 1) * kp p ^ 2 * Y with hB
  have hT : ∀ i z, |dnTerm G p y i z| ≤ B := fun i z =>
    abs_dnTerm_le hp0' hp1' G y i d (hd i) Y (hY i) z
  have hvar := var_dn_eq_sum_cov D G p y
  have hsum : ∑ i, ∑ j, D.Cov (dnTerm G p y i) (dnTerm G p y j)
      ≤ (Fintype.card U : ℝ) * (((d : ℝ) + 1) ^ 2 * B ^ 2) := by
    have hrow : ∀ i, ∑ j, D.Cov (dnTerm G p y i) (dnTerm G p y j)
        ≤ ((d : ℝ) + 1) ^ 2 * B ^ 2 := by
      intro i
      have hsplit : ∑ j, D.Cov (dnTerm G p y i) (dnTerm G p y j)
          = ∑ j ∈ depSet G i, D.Cov (dnTerm G p y i) (dnTerm G p y j) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
        exact cov_dnTerm_eq_zero hp0 hp1 G y hy (disjoint_of_not_mem_depSet G hj)
      rw [hsplit]
      refine (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (abs_Cov_le D (hT i) (hT j))).trans
        ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : ((depSet G i).card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
        have := card_depSet_le G d hd i
        rw [sq]; exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hvar]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card U := by exact_mod_cast hpos
    calc (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ∑ j, D.Cov (dnTerm G p y i) (dnTerm G p y j)
        ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ((Fintype.card U : ℝ) * (((d : ℝ) + 1) ^ 2 * B ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((d : ℝ) + 1) ^ 4 * kp p ^ 4 * Y ^ 2 / (Fintype.card U : ℝ) := by
          rw [hB]; field_simp

/-! #### The main-text sketch's dependency claim -/

lemma edge2_N0 : edge2.N 0 = {1} := by decide

lemma edge2_N1 : edge2.N 1 = {0} := by decide

/-- **The variance sketch's dependency claim fails.** The main-text sketch of Theorem
`dn-variance` says two terms are uncorrelated when `i` and `j` share no neighbor. On one edge
(`N₀ ∩ N₁ = ∅`) with `yᵢ = zᵢ` and `p = 1/2`, `Cov(term₀, term₁) = 3`. The correct condition is
that the closed neighborhoods `{i} ∪ Nᵢ` and `{j} ∪ Nⱼ` are disjoint (`cov_dnTerm_eq_zero`). -/
theorem cov_adjacent_counterexample :
    edge2.N 0 ∩ edge2.N 1 = ∅ ∧
      (bern (Fin 2) (1 / 2) (by norm_num) (by norm_num)).Cov
        (dnTerm edge2 (1 / 2) ownOutcome 0) (dnTerm edge2 (1 / 2) ownOutcome 1) = 3 := by
  refine ⟨by decide, ?_⟩
  have hboth : ∀ (i : Fin 2) (z : Fin 2 → Bool), dnTerm edge2 (1 / 2) ownOutcome i z
      = (if z 0 then 1 else 0) * ((if z 1 then (4 : ℝ) else 0) * 1) := by
    intro i z
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;>
    · simp only [dnTerm, dnWeight, edge2_N0, edge2_N1, Finset.sum_singleton, ownOutcome, eta,
        xi_half, one_mul]
      rcases Bool.eq_false_or_eq_true (z 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (z 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  have hprod : ∀ z : Fin 2 → Bool,
      dnTerm edge2 (1 / 2) ownOutcome 0 z * dnTerm edge2 (1 / 2) ownOutcome 1 z
        = (if z 0 then 1 else 0) * ((if z 1 then (16 : ℝ) else 0) * 1) := by
    intro z
    rw [hboth 0, hboth 1]
    rcases Bool.eq_false_or_eq_true (z 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (z 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  have hE : ∀ a : ℝ, (bern (Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
      (fun z => (if z 0 then 1 else 0) * ((if z 1 then a else 0) * 1)) = a / 4 := by
    intro a
    rw [E_bool_mul]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Function.update_of_ne h10]
    rw [E_bool_mul]
    simp
    ring
  rw [FiniteDesign.Cov_eq, FiniteDesign.E_congr _ hprod, FiniteDesign.E_congr _ (hboth 0),
    FiniteDesign.E_congr _ (hboth 1), hE, hE]
  norm_num

/-! ### Asymptotic normality -/

open MeasureTheory ProbabilityTheory Filter Topology in
/-- **Asymptotic normality of DN** (not in the paper). Consider [`n + 1` units](hyp:hcard), [a
fixed `p ∈ (0, 1)`](hyp:hp0',hp1'), graphs with [degrees at most `dₙ`](hyp:hd) where
[`(dₙ + 1)¹⁴/(n + 1) → 0`](hyp:hrate), outcomes satisfying [neighborhood
interference](hyp:hy) and [bounded by `Y`](hyp:hY), and
[`sd(√(n + 1) DN) ≥ σ_min > 0`](hyp:hσmin,hσ). Then [`(DN − E DN)/sd(DN) ⇒ N(0, 1)`](goal): its CDF
converges pointwise to `Φ`. -/ theorem dn_clt {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, DecidableEq
(U n)]
    (hcard : ∀ n, Fintype.card (U n) = n + 1) (G : ∀ n, Graph (U n))
    (y : ∀ n, U n → (U n → Bool) → ℝ) (hy : ∀ n, NbrInterference (G n) (y n))
    (Y : ℝ) (hY : ∀ n i z, |y n i z| ≤ Y)
    (d : ℕ → ℕ) (hd : ∀ n i, ((G n).N i).card ≤ d n)
    (hrate : Tendsto (fun n => ((d n : ℝ) + 1) ^ 14 / ((n : ℝ) + 1)) atTop (𝓝 0))
    (σmin : ℝ) (hσmin : 0 < σmin)
    (hσ : ∀ n, σmin ≤ Real.sqrt ((bern (U n) p hp0'.le hp1'.le).Var
      (fun z => Real.sqrt ((n : ℝ) + 1) * dn (G n) p (y n) z))) :
    ∀ x : ℝ, Tendsto (fun n => (bern (U n) p hp0'.le hp1'.le).Pr (fun ω =>
      (dn (G n) p (y n) ω - (bern (U n) p hp0'.le hp1'.le).E (dn (G n) p (y n)))
        / Real.sqrt ((bern (U n) p hp0'.le hp1'.le).Var (dn (G n) p (y n))) ≤ x))
      atTop (𝓝 (ProbabilityTheory.stdNormalCDF x)) := by
  set Dn := fun n => bern (U n) p hp0'.le hp1'.le
  set T : ∀ n, (U n → Bool) → ℝ := fun n => dn (G n) p (y n)
  set L : ∀ n, U n → (U n → Bool) → ℝ := fun n => dnTerm (G n) p (y n)
  set N : ℕ → ℝ := fun n => (n : ℝ) + 1
  set sd : ℕ → ℝ := fun n => Real.sqrt ((Dn n).Var (T n))
  set κ : ℝ := kp p
  have hN : ∀ n, 0 < N n := fun n => by positivity
  have hcardR : ∀ n, (Fintype.card (U n) : ℝ) = N n := fun n => by
    simp only [N, hcard n]; push_cast; ring
  have hY0 : 0 ≤ Y := by
    have : Nonempty (U 0) := Fintype.card_pos_iff.mp (by rw [hcard 0]; norm_num)
    obtain ⟨i⟩ := this
    exact (abs_nonneg _).trans (hY 0 i (fun _ => true))
  have hκ : 1 ≤ κ := one_le_kp hp0' hp1'
  -- the standard deviation is at least `σmin/√N`
  have hlow : ∀ n, σmin ≤ Real.sqrt (N n) * sd n := by
    intro n
    have h := hσ n
    rw [FiniteDesign.Var_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (Real.sqrt_nonneg _)] at h
    exact h
  have hsd : ∀ n, 0 < sd n := fun n => by
    have h1 := hlow n
    have h3 : 0 ≤ sd n := Real.sqrt_nonneg _
    rcases h3.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1; linarith
  have hT : ∀ n ω, T n ω = (1 / N n) * ∑ i, L n i ω := fun n ω => by
    simp only [T, L]; rw [dn_eq_sum, hcardR]
  have hET : ∀ n, (Dn n).E (T n) = (1 / N n) * ∑ i, (Dn n).E (L n i) := fun n => by
    rw [(Dn n).E_congr (hT n), FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  -- the standardized summands
  set X' : ∀ n, U n → (U n → Bool) → ℝ :=
    fun n i ω => (L n i ω - (Dn n).E (L n i)) / (N n * sd n)
  have hX'dep : ∀ n i (ω ω' : U n → Bool),
      (∀ x ∈ closedNbhd (G n) i, ω x = ω' x) → X' n i ω = X' n i ω' :=
    fun n i ω ω' h => by
      simp only [X', L]
      rw [dnTerm_dep (G n) p (y n) (hy n) i ω ω' h]
  have hne : ∀ n i, (closedNbhd (G n) i).Nonempty := fun n i =>
    ⟨i, Finset.mem_insert_self _ _⟩
  set DG := fun n => Statistics.DesignBased.bernDepGraph hp0'.le hp1'.le (closedNbhd (G n)) (hne n)
    (X' n) (hX'dep n)
  set m : ℕ → ℕ := fun n => (d n + 1) * (d n + 1)
  have hdeg : ∀ n i, ((DG n).nbhd i).card ≤ m n := fun n i => by
    refine le_trans (Finset.card_le_card fun j hj => ?_) (card_depSet_le (G n) (d n) (hd n) i)
    rw [Causalean.Mathlib.Probability.SteinMethod.DepGraph.mem_nbhd_iff] at hj
    obtain ⟨k, hki, hkj⟩ := Finset.not_disjoint_iff.mp hj
    exact Finset.mem_biUnion.mpr ⟨k, hki, (mem_closedNbhd_comm (G n)).mp hkj⟩
  set K : ℕ → ℝ := fun n => ((d n : ℝ) + 1) * κ ^ 2 * Y
  set B : ℕ → ℝ := fun n => 2 * K n / (σmin * Real.sqrt (N n))
  have hB : ∀ n, 0 ≤ B n := fun n => by positivity
  have hbound : ∀ n i ω, |X' n i ω| ≤ B n := by
    intro n i ω
    have hL : ∀ ω, |L n i ω| ≤ K n := fun ω =>
      abs_dnTerm_le hp0' hp1' (G n) (y n) i (d n) (hd n i) Y (hY n i) ω
    have hEL : |(Dn n).E (L n i)| ≤ K n := FiniteDesign.abs_E_le _ hL
    have hnum : |L n i ω - (Dn n).E (L n i)| ≤ 2 * K n :=
      (abs_sub _ _).trans (by linarith [hL ω])
    have hden : 0 < N n * sd n := mul_pos (hN n) (hsd n)
    simp only [X', B]
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by
      have := Real.sqrt_pos.mpr (hN n); positivity)]
    have hl := hlow n
    have hs0 : 0 ≤ Real.sqrt (N n) := Real.sqrt_nonneg _
    have hK0 : 0 ≤ K n := by positivity
    calc |L n i ω - (Dn n).E (L n i)| * (σmin * Real.sqrt (N n))
        ≤ 2 * K n * (σmin * Real.sqrt (N n)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 2 * K n * (Real.sqrt (N n) * σmin) := by ring
      _ ≤ 2 * K n * (Real.sqrt (N n) * (Real.sqrt (N n) * sd n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hs0) (by positivity)
      _ = 2 * K n * (N n * sd n) := by
          rw [← mul_assoc (Real.sqrt (N n)), Real.mul_self_sqrt (hN n).le]
  have hsum : ∀ n ω, Causalean.Mathlib.Probability.SteinMethod.depSum (X' n) ω
      = (T n ω - (Dn n).E (T n)) / sd n := fun n ω => by
    simp only [Causalean.Mathlib.Probability.SteinMethod.depSum, X']
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hT n ω, hET n]
    have := (hN n).ne'
    have := (hsd n).ne'
    field_simp
  have hmean : ∀ n i, (Dn n).E (X' n i) = 0 := fun n i => by
    simp only [X', div_eq_mul_inv]
    rw [FiniteDesign.E_mul_const, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, zero_mul]
  -- the rates
  set c1 : ℝ := (2 * κ ^ 2 * Y / σmin) ^ 4
  set c2 : ℝ := (2 * κ ^ 2 * Y / σmin) ^ 3
  have hmR : ∀ n, (m n : ℝ) = ((d n : ℝ) + 1) ^ 2 := fun n => by
    simp only [m]; push_cast; ring
  have hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (U n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c1 * (((d n : ℝ) + 1) ^ 14 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hrate.const_mul c1
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    rw [hmR, hcardR]
    have hsN : Real.sqrt (N n) ^ 4 = N n ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hN n).le]
    have h1 : (1 : ℝ) ≤ (d n : ℝ) + 1 := by linarith [(Nat.cast_nonneg (d n) : (0 : ℝ) ≤ d n)]
    have h10 : ((d n : ℝ) + 1) ^ 10 ≤ ((d n : ℝ) + 1) ^ 14 :=
      pow_le_pow_right₀ h1 (by norm_num)
    have heq : (((d n : ℝ) + 1) ^ 2) ^ 3 * N n * B n ^ 4
        = c1 * (((d n : ℝ) + 1) ^ 10 / N n) := by
      simp only [B, K, c1, div_pow, mul_pow, hsN]
      have := (hN n).ne'
      have := hσmin.ne'
      field_simp
    rw [heq]
    have hc1 : 0 ≤ c1 := by positivity
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h10 (hN n).le) hc1
  have hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (U n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => c2 * Real.sqrt (((d n : ℝ) + 1) ^ 14 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hrate).const_mul c2
      simpa using this
    refine hlim.congr fun n => ?_
    rw [hmR, hcardR]
    have hsN : Real.sqrt (N n) ^ 3 = N n * Real.sqrt (N n) := by
      rw [pow_succ, sq, Real.mul_self_sqrt (hN n).le]
    have hsq14 : Real.sqrt (((d n : ℝ) + 1) ^ 14 / N n)
        = ((d n : ℝ) + 1) ^ 7 / Real.sqrt (N n) := by
      rw [Real.sqrt_div' _ (hN n).le, show ((d n : ℝ) + 1) ^ 14 = (((d n : ℝ) + 1) ^ 7) ^ 2 by
        ring, Real.sqrt_sq (by positivity)]
    simp only [N] at hsq14 hsN ⊢
    rw [hsq14]
    simp only [B, K, c2, N, div_pow, mul_pow, hsN]
    have := (hN n).ne'
    have := Real.sqrt_pos.mpr (hN n)
    have := hσmin.ne'
    field_simp
  have hclt := Statistics.DesignBased.design_cdf_clt_of_depGraph_growing Dn T
    (fun n => Real.sqrt_pos.mp (hsd n)) X' DG m hdeg B hB hbound hrate1 hrate2
    hmean hsum
  intro x
  exact hclt x

end DiffNbrs
end ExperimentLib

/-! ### Deprecated names -/

namespace ExperimentLib.DiffNbrs

@[deprecated (since := "2026-12-13")]
alias bernDepGraph := ExperimentLib.Statistics.DesignBased.bernDepGraph

end ExperimentLib.DiffNbrs
