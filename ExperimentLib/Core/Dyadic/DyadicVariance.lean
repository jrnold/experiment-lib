/-
Exact design variance of the pair estimator `pairHTb` of `Dyadic.lean` under independent assignment
with unit probabilities `p_i ∈ (0, 1)`, and the exact expectations of two plug-in variance
estimators (paper-independent; used by M29).

With `S_ij(b) = Y_ij(b,b) + Y_ji(b,b)` (`pairS`), `T_ij = S_ij(1) − S_ij(0)` (`pairT`),
`q_i = 1 − p_i`:

* **Decomposition** (`pairHTb_sub_tauP`): `n (τ̂ − τ)` is a sum of centered coins plus a sum of
  products of two centered coins. The terms are orthogonal (Causalean's
  `bernoulliDesign_E_centeredMonomial_mul`), so `E_chaos_sq` gives `var_pairHTb_hoeffding`:
  `n² Var = ∑ᵢ (∑_{j≠i} (q_i S_ij(1) + p_i S_ij(0)))²/(p_i q_i)
     + ½ ∑_{i≠j} (q_i q_j S_ij(1) − p_i p_j S_ij(0))²/(p_i q_i p_j q_j)`.
* **The usual display** (`sigma2`, `var_pairHTb`): own-pair terms plus covariances of pairs that
  share a unit.
* **Plug-in estimator** `varHat`: `E_varHat`, and its exact bias at every `n`, `bias_varHat`:
  `n⁻² ∑ᵢ {½ ∑ⱼ T_ij² + ∑_{j≠k} T_ij T_ik}`. Nonnegative when all `T_ij ≥ 0`
  (`varHat_conservative_of_nonneg`). `bias_varHat_total` writes it with each unit's total effect.
* **Adjusted estimator** `varHatAdj Δ`: exact bias for every `Δ` (`bias_varHatAdj`). If
  `Δ² ≥ d_i(1) d_i(0)` for every `i`, with `d_i(b)` the number of partners with `S_ij(b) ≠ 0`
  (`degS`), the expectation exceeds the variance by at least `n⁻² ∑_{i≠j} T_ij²/2`
  (`varHatAdj_excess_ge`), so it is conservative in expectation at every `n`
  (`varHatAdj_conservative`; with the maximum of the counts, `varHatAdj_conservative_max`; with
  zero control outcomes, `Δ = 0` is enough, `varHatAdj_zero_conservative`).
-/
module

public import ExperimentLib.Core.Dyadic.Dyadic
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*}

/-- The [symmetrized pair outcome](goal) `S_ij(b) = Y_ij(b,b) + Y_ji(b,b)` when both endpoints have
treatment `b`. -/
def pairS (Y : PairOut U) (i j : U) (b : Bool) : ℝ := Y i j b b + Y j i b b

/-- The [symmetrized pair effect](goal) `T_ij = S_ij(1) − S_ij(0) = τ_ij + τ_ji`. -/
def pairT (Y : PairOut U) (i j : U) : ℝ := pairS Y i j true - pairS Y i j false

lemma pairS_symm (Y : PairOut U) (i j : U) (b : Bool) : pairS Y i j b = pairS Y j i b :=
  add_comm _ _

lemma pairT_symm (Y : PairOut U) (i j : U) : pairT Y i j = pairT Y j i := by
  unfold pairT; rw [pairS_symm, pairS_symm Y i j]

lemma pairT_eq (Y : PairOut U) (i j : U) : pairT Y i j = pairTau Y i j + pairTau Y j i := by
  unfold pairT pairS pairTau; ring

variable [Fintype U] [DecidableEq U]

/-! ### Sums and orthogonality -/

omit [Fintype U] in
/-- The square of a sum, with the diagonal split off. -/
lemma sq_sum_split (s : Finset U) (f : U → ℝ) :
    (∑ j ∈ s, f j) ^ 2 = ∑ j ∈ s, (f j ^ 2 + ∑ k ∈ s.erase j, f j * f k) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.add_sum_erase s (fun k => f j * f k) hj, sq]

/-- Symmetrizing a sum over ordered pairs. -/
lemma sum_pair_symm (g : U → U → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, g i j = ∑ i, ∑ j ∈ univ.erase i, (g i j + g j i) / 2 := by
  have h := sum_sum_erase_swap g
  simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [h]; ring

omit [Fintype U] [DecidableEq U] in
/-- The [centered treatment](goal) `x_i = z_i − p_i`. -/
def cx (p : U → ℝ) (i : U) (z : U → Bool) : ℝ := treatInd i z - p i

section Orthogonal

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)

lemma E_cx_mul (i j : U) :
    (bd p hp0 hp1).E (fun z => cx p i z * cx p j z) = if i = j then p i * (1 - p i) else 0 := by
  have h := bernoulliDesign_E_centeredMonomial_mul p (fun i => (hp0 i).le) (fun i => (hp1 i).le)
    {i} {j}
  simp only [centeredMonomial, Finset.prod_singleton, Finset.singleton_inj] at h
  exact h

lemma E_cx_mul_pair (i : U) {k l : U} (hkl : k ≠ l) :
    (bd p hp0 hp1).E (fun z => cx p i z * (cx p k z * cx p l z)) = 0 := by
  have h := bernoulliDesign_E_centeredMonomial_mul p (fun i => (hp0 i).le) (fun i => (hp1 i).le)
    {i} {k, l}
  have hne : ({i} : Finset U) ≠ {k, l} := fun h => by
    have := congrArg Finset.card h
    rw [Finset.card_singleton, Finset.card_pair hkl] at this
    omega
  simp only [centeredMonomial, Finset.prod_singleton, Finset.prod_pair hkl, if_neg hne] at h
  exact h

lemma E_pair_mul_pair {i j k l : U} (hij : i ≠ j) (hkl : k ≠ l) :
    (bd p hp0 hp1).E (fun z => (cx p i z * cx p j z) * (cx p k z * cx p l z))
      = (if k = i ∧ l = j then p i * (1 - p i) * (p j * (1 - p j)) else 0)
        + (if k = j ∧ l = i then p i * (1 - p i) * (p j * (1 - p j)) else 0) := by
  have h := bernoulliDesign_E_centeredMonomial_mul p (fun i => (hp0 i).le) (fun i => (hp1 i).le)
    {i, j} {k, l}
  simp only [centeredMonomial, Finset.prod_pair hij, Finset.prod_pair hkl] at h
  refine h.trans ?_
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hij]
  · by_cases h2 : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h2
      simp [Finset.pair_comm, hij]
    · rw [if_neg h1, if_neg h2, if_neg, add_zero]
      intro he
      have hk : k ∈ ({i, j} : Finset U) := by rw [he]; simp
      have hl : l ∈ ({i, j} : Finset U) := by rw [he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
      rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all

/-- **Second moment of a quadratic form in independent centered coins.** For [linear coefficients
`α`](hyp:α) and [pair coefficients `μ`](hyp:μ) (not necessarily symmetric), [the linear and pair
terms are orthogonal, and only the pairs `(i, j)` and `(j, i)` are correlated](goal). -/
theorem E_chaos_sq (α : U → ℝ) (μ : U → U → ℝ) :
    (bd p hp0 hp1).E (fun z => (∑ i, α i * cx p i z
        + ∑ i, ∑ j ∈ univ.erase i, μ i j * (cx p i z * cx p j z)) ^ 2)
      = ∑ i, α i ^ 2 * (p i * (1 - p i))
        + ∑ i, ∑ j ∈ univ.erase i,
            μ i j * (μ i j + μ j i) * (p i * (1 - p i) * (p j * (1 - p j))) := by
  set D := bd p hp0 hp1 with hD
  set A : (U → Bool) → ℝ := fun z => ∑ i, α i * cx p i z with hA
  set B : (U → Bool) → ℝ := fun z => ∑ i, ∑ j ∈ univ.erase i, μ i j * (cx p i z * cx p j z) with hB
  have hexp : ∀ z, (A z + B z) ^ 2 = A z * A z + (2 * (A z * B z) + B z * B z) := fun z => by ring
  have hAA : D.E (fun z => A z * A z) = ∑ i, α i ^ 2 * (p i * (1 - p i)) := by
    have hpt : ∀ z, A z * A z = ∑ i, ∑ k, α i * α k * (cx p i z * cx p k z) := fun z => by
      rw [hA, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FiniteDesign.E_sum]
    simp only [FiniteDesign.E_const_mul, hD, E_cx_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    ring
  have hAB : D.E (fun z => A z * B z) = 0 := by
    have hpt : ∀ z, A z * B z = ∑ i, ∑ k, ∑ l ∈ univ.erase k,
        α i * μ k l * (cx p i z * (cx p k z * cx p l z)) := fun z => by
      rw [hA, hB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [FiniteDesign.E_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [FiniteDesign.E_const_mul, hD, E_cx_mul_pair p hp0 hp1 i (Finset.ne_of_mem_erase hl).symm,
      mul_zero]
  have hBB : D.E (fun z => B z * B z) = ∑ i, ∑ j ∈ univ.erase i,
      μ i j * (μ i j + μ j i) * (p i * (1 - p i) * (p j * (1 - p j))) := by
    have hpt : ∀ z, B z * B z = ∑ i, ∑ j ∈ univ.erase i, ∑ k, ∑ l ∈ univ.erase k,
        μ i j * μ k l * ((cx p i z * cx p j z) * (cx p k z * cx p l z)) := fun z => by
      rw [hB, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [FiniteDesign.E_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [FiniteDesign.E_sum]
    set v := p i * (1 - p i) * (p j * (1 - p j)) with hv
    have hin : ∀ k, D.E (fun z => ∑ l ∈ univ.erase k,
        μ i j * μ k l * ((cx p i z * cx p j z) * (cx p k z * cx p l z)))
        = (if k = i then μ i j * μ i j * v else 0) + (if k = j then μ i j * μ j i * v else 0) := by
      intro k
      rw [FiniteDesign.E_sum]
      have hl : ∀ l ∈ univ.erase k,
          D.E (fun z => μ i j * μ k l * ((cx p i z * cx p j z) * (cx p k z * cx p l z)))
          = (if l = j then (if k = i then μ i j * μ k l * v else 0) else 0)
            + (if l = i then (if k = j then μ i j * μ k l * v else 0) else 0) := by
        intro l hl
        rw [FiniteDesign.E_const_mul, hD,
          E_pair_mul_pair p hp0 hp1 hij (Finset.ne_of_mem_erase hl).symm]
        rw [mul_add]
        congr 1
        · by_cases h1 : k = i <;> by_cases h2 : l = j <;> simp [h1, h2, hv]
        · by_cases h1 : k = j <;> by_cases h2 : l = i <;> simp [h1, h2, hv]
      rw [Finset.sum_congr rfl hl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases h1 : k = i
      · subst h1; simp [hij, hij.symm]
      · by_cases h3 : k = j
        · subst h3; simp [h1, hij]
        · simp [h1, h3]
    simp only [hin, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hAB' : ∀ z, (∑ i, α i * cx p i z
      + ∑ i, ∑ j ∈ univ.erase i, μ i j * (cx p i z * cx p j z)) ^ 2
      = A z * A z + (2 * (A z * B z) + B z * B z) := hexp
  rw [FiniteDesign.E_congr _ hAB', FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    hAA, hAB, hBB]
  ring

end Orthogonal

/-! ### The variance of the pair estimator -/

section Variance

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

/-- The [coefficient of the pair `(i, j)` in unit `i`'s main effect](goal),
`q_i S_ij(1) + p_i S_ij(0)`. -/
def mainCoef (i j : U) : ℝ := (1 - p i) * pairS Y i j true + p i * pairS Y i j false

/-- The [coefficient of the product of two centered coins](goal),
`q_i q_j S_ij(1) − p_i p_j S_ij(0)`. -/
def prodCoef (i j : U) : ℝ :=
  (1 - p i) * (1 - p j) * pairS Y i j true - p i * p j * pairS Y i j false

include hp0 hp1 in
/-- **Decomposition of the pair estimator's error**, on every assignment: [a sum of centered coins
plus a sum of products of two](goal). -/
theorem pairHTb_sub_tauP (z : U → Bool) :
    pairHTb p Y z - tauP Y
      = (1 / (Fintype.card U : ℝ))
        * (∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) / (p i * (1 - p i)) * cx p i z
          + ∑ i, ∑ j ∈ univ.erase i, prodCoef p Y i j
              / (2 * (p i * (1 - p i) * (p j * (1 - p j)))) * (cx p i z * cx p j z)) := by
  have hmain : ∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) / (p i * (1 - p i)) * cx p i z
      = ∑ i, ∑ j ∈ univ.erase i, mainCoef p Y i j / (p i * (1 - p i)) * cx p i z :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_div, Finset.sum_mul]
  unfold pairHTb pairHT tauP
  rw [← pairMean_sub, hmain]
  unfold pairMean
  congr 1
  rw [sum_pair_symm, sum_pair_symm fun i j => mainCoef p Y i j / (p i * (1 - p i)) * cx p i z,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (hp0 i).ne'
  have h2 := (hp0 j).ne'
  have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
  have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
  unfold mainCoef prodCoef bothT bothC cx treatInd pairS pairTau
  cases z i <;> cases z j <;> simp <;> field_simp <;> ring

/-- **The exact variance of the pair estimator, main effects and pair products.** With
[probabilities in `(0, 1)`](hyp:hp0,hp1), [`n² Var` is the sum of the units' squared main effects
over `p_i q_i` plus half the sum over ordered pairs of the squared product coefficients over
`p_i q_i p_j q_j`](goal). -/
theorem var_pairHTb_hoeffding :
    (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2)
        * (∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) ^ 2 / (p i * (1 - p i))
          + (1 / 2) * ∑ i, ∑ j ∈ univ.erase i,
              prodCoef p Y i j ^ 2 / (p i * (1 - p i) * (p j * (1 - p j)))) := by
  unfold FiniteDesign.Var
  rw [E_pairHT_bernoulli]
  have hpt : ∀ z, (pairHTb p Y z - tauP Y) ^ 2
      = (1 / (Fintype.card U : ℝ) ^ 2)
        * (∑ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) / (p i * (1 - p i)) * cx p i z
          + ∑ i, ∑ j ∈ univ.erase i, prodCoef p Y i j
              / (2 * (p i * (1 - p i) * (p j * (1 - p j)))) * (cx p i z * cx p j z)) ^ 2 := by
    intro z
    rw [pairHTb_sub_tauP p hp0 hp1, mul_pow, one_div_pow]
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_const_mul,
    E_chaos_sq p hp0 hp1 (fun i => (∑ j ∈ univ.erase i, mainCoef p Y i j) / (p i * (1 - p i)))
      fun i j => prodCoef p Y i j / (2 * (p i * (1 - p i) * (p j * (1 - p j))))]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := (hp0 i).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    field_simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hp0 i).ne'
    have h2 := (hp0 j).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
    have hs : prodCoef p Y j i = prodCoef p Y i j := by
      unfold prodCoef; rw [pairS_symm Y j i, pairS_symm Y j i]; ring
    rw [hs]
    field_simp
    ring

/-- The [variance display](goal) `σ²_HT` (eq. (6) of arXiv:2505.20780v2): own-pair terms
`½ (S_ij(1)²/(p_i p_j) + S_ij(0)²/(q_i q_j) − T_ij²)` plus, for every pair `(i, j)`, `(i, k)`
sharing unit `i`, `S_ij(1) S_ik(1)/p_i + S_ij(0) S_ik(0)/q_i − T_ij T_ik`, summed and divided by
`n²`. -/
noncomputable def sigma2 : ℝ :=
  (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
    (1 / 2 * (pairS Y i j true ^ 2 / (p i * p j) + pairS Y i j false ^ 2 / ((1 - p i) * (1 - p j))
        - pairT Y i j ^ 2)
      + ∑ k ∈ (univ.erase i).erase j,
          (pairS Y i j true * pairS Y i k true / p i
            + pairS Y i j false * pairS Y i k false / (1 - p i) - pairT Y i j * pairT Y i k))

/-- **The exact variance of the pair estimator**, for [any probabilities in `(0, 1)`](hyp:hp0,hp1):
[`Var(τ̂_HT) = σ²_HT`](goal). -/
theorem var_pairHTb : (bd p hp0 hp1).Var (pairHTb p Y) = sigma2 p Y := by
  rw [var_pairHTb_hoeffding, sigma2]
  congr 1
  have hsq : ∀ i, (∑ j ∈ univ.erase i, mainCoef p Y i j) ^ 2 / (p i * (1 - p i))
      = ∑ j ∈ univ.erase i, (mainCoef p Y i j ^ 2 / (p i * (1 - p i))
        + ∑ k ∈ (univ.erase i).erase j,
            mainCoef p Y i j * mainCoef p Y i k / (p i * (1 - p i))) := by
    intro i
    rw [sq_sum_split, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [add_div, Finset.sum_div]
  simp only [hsq, Finset.sum_add_distrib]
  rw [sum_pair_symm fun i j => mainCoef p Y i j ^ 2 / (p i * (1 - p i)), add_right_comm]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hp0 i).ne'
    have h2 := (hp0 j).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
    unfold mainCoef prodCoef pairT
    rw [pairS_symm Y j i, pairS_symm Y j i]
    field_simp
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have h1 := (hp0 i).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    unfold mainCoef pairT
    field_simp
    ring

end Variance

/-! ### The plug-in variance estimators -/

/-- The [observed symmetrized pair outcome](goal) `S_ij = Y_ij + Y_ji`. -/
def obsS (Y : PairOut U) (i j : U) (z : U → Bool) : ℝ := Y i j (z i) (z j) + Y j i (z j) (z i)

/-- [All three units treated](goal). -/
def triT (i j k : U) (z : U → Bool) : ℝ := treatInd i z * treatInd j z * treatInd k z

/-- [All three units in control](goal). -/
def triC (i j k : U) (z : U → Bool) : ℝ :=
  (1 - treatInd i z) * (1 - treatInd j z) * (1 - treatInd k z)

/-- The [plug-in variance estimator](goal) `σ̂²` (eq. (7) of arXiv:2505.20780v2): the variance
display with the `T` terms dropped and every squared or cross product of potential outcomes replaced
by its inverse-probability-weighted observed value. -/
noncomputable def varHat (p : U → ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
    (1 / 2 * (bothT i j z / (p i * p j) ^ 2 + bothC i j z / ((1 - p i) * (1 - p j)) ^ 2)
        * obsS Y i j z ^ 2
      + ∑ k ∈ (univ.erase i).erase j,
          (triT i j k z / (p i * p j * (p i * p k))
            + triC i j k z / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
          * (obsS Y i j z * obsS Y i k z))

/-- The [adjusted variance estimator](goal) `σ̂²(Δ)` (eq. (8) of arXiv:2505.20780v2), for [an
adjustment `Δ`](hyp:Δ): the cross terms are damped by `q_i` and `p_i`, and
`Δ (Z_ij/p_ij + Z̄_ij/q_ij) S_ij²` is added. -/
noncomputable def varHatAdj (p : U → ℝ) (Δ : ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
    (1 / 2 * (bothT i j z / (p i * p j) ^ 2 + bothC i j z / ((1 - p i) * (1 - p j)) ^ 2)
        * obsS Y i j z ^ 2
      + Δ * (bothT i j z / (p i * p j) + bothC i j z / ((1 - p i) * (1 - p j))) * obsS Y i j z ^ 2
      + ∑ k ∈ (univ.erase i).erase j,
          ((1 - p i) * triT i j k z / (p i * p j * (p i * p k))
            + p i * triC i j k z / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
          * (obsS Y i j z * obsS Y i k z))

section PlugIn

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

omit [Fintype U] [DecidableEq U] in
lemma bothT_obsS (i j : U) (z : U → Bool) :
    bothT i j z * obsS Y i j z ^ 2 = pairS Y i j true ^ 2 * bothT i j z := by
  unfold bothT obsS pairS treatInd; cases z i <;> cases z j <;> simp

omit [Fintype U] [DecidableEq U] in
lemma bothC_obsS (i j : U) (z : U → Bool) :
    bothC i j z * obsS Y i j z ^ 2 = pairS Y i j false ^ 2 * bothC i j z := by
  unfold bothC obsS pairS treatInd; cases z i <;> cases z j <;> simp

omit [Fintype U] [DecidableEq U] in
lemma triT_obsS (i j k : U) (z : U → Bool) :
    triT i j k z * (obsS Y i j z * obsS Y i k z)
      = pairS Y i j true * pairS Y i k true * triT i j k z := by
  unfold triT obsS pairS treatInd; cases z i <;> cases z j <;> cases z k <;> simp

omit [Fintype U] [DecidableEq U] in
lemma triC_obsS (i j k : U) (z : U → Bool) :
    triC i j k z * (obsS Y i j z * obsS Y i k z)
      = pairS Y i j false * pairS Y i k false * triC i j k z := by
  unfold triC obsS pairS treatInd; cases z i <;> cases z j <;> cases z k <;> simp

lemma E_bothT {i j : U} (hij : i ≠ j) : (bd p hp0 hp1).E (bothT i j) = p i * p j := by
  have h := bernoulliDesign_E_treatInd_prod p (fun i => (hp0 i).le) (fun i => (hp1 i).le) {i, j}
  simp only [Finset.prod_pair hij] at h
  exact h

lemma E_bothC {i j : U} (hij : i ≠ j) :
    (bd p hp0 hp1).E (bothC i j) = (1 - p i) * (1 - p j) := by
  have h := bernoulliDesign_E_ctrlInd_prod p (fun i => (hp0 i).le) (fun i => (hp1 i).le) {i, j}
  simp only [Finset.prod_pair hij] at h
  exact h

lemma E_triT {i j k : U} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (bd p hp0 hp1).E (triT i j k) = p i * p j * p k := by
  have h := bernoulliDesign_E_treatInd_prod p (fun i => (hp0 i).le) (fun i => (hp1 i).le) {i, j, k}
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk] at h
  rw [mul_assoc, ← h]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk, triT, mul_assoc]

lemma E_triC {i j k : U} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (bd p hp0 hp1).E (triC i j k) = (1 - p i) * (1 - p j) * (1 - p k) := by
  have h := bernoulliDesign_E_ctrlInd_prod p (fun i => (hp0 i).le) (fun i => (hp1 i).le) {i, j, k}
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk] at h
  rw [mul_assoc, ← h]
  refine FiniteDesign.E_congr _ fun z => ?_
  rw [Finset.prod_insert (by simp [hij, hik]), Finset.prod_pair hjk, triC, mul_assoc]

/-- The general plug-in expectation: own-pair weights `a, b` and cross weights `c, d` on treated and
control observations. -/
lemma E_plugin (a b : U → U → ℝ) (c d : U → U → U → ℝ) :
    (bd p hp0 hp1).E (fun z => (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        ((a i j * bothT i j z + b i j * bothC i j z) * obsS Y i j z ^ 2
          + ∑ k ∈ (univ.erase i).erase j, (c i j k * triT i j k z + d i j k * triC i j k z)
              * (obsS Y i j z * obsS Y i k z)))
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        (a i j * pairS Y i j true ^ 2 * (p i * p j)
            + b i j * pairS Y i j false ^ 2 * ((1 - p i) * (1 - p j))
          + ∑ k ∈ (univ.erase i).erase j,
              (c i j k * (pairS Y i j true * pairS Y i k true) * (p i * p j * p k)
                + d i j k * (pairS Y i j false * pairS Y i k false)
                  * ((1 - p i) * (1 - p j) * (1 - p k)))) := by
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [FiniteDesign.E_add, FiniteDesign.E_sum]
  congr 1
  · have hpt : ∀ z, (a i j * bothT i j z + b i j * bothC i j z) * obsS Y i j z ^ 2
        = a i j * pairS Y i j true ^ 2 * bothT i j z
          + b i j * pairS Y i j false ^ 2 * bothC i j z := fun z => by
      linear_combination a i j * bothT_obsS Y i j z + b i j * bothC_obsS Y i j z
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul]
    rw [show (bd p hp0 hp1).E (fun z => bothT i j z) = p i * p j from E_bothT p hp0 hp1 hij,
      show (bd p hp0 hp1).E (fun z => bothC i j z) = (1 - p i) * (1 - p j)
        from E_bothC p hp0 hp1 hij]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hpt : ∀ z, (c i j k * triT i j k z + d i j k * triC i j k z)
          * (obsS Y i j z * obsS Y i k z)
        = c i j k * (pairS Y i j true * pairS Y i k true) * triT i j k z
          + d i j k * (pairS Y i j false * pairS Y i k false) * triC i j k z := fun z => by
      linear_combination c i j k * triT_obsS Y i j k z + d i j k * triC_obsS Y i j k z
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul]
    rw [show (bd p hp0 hp1).E (fun z => triT i j k z) = p i * p j * p k
        from E_triT p hp0 hp1 hij hki.symm hkj.symm,
      show (bd p hp0 hp1).E (fun z => triC i j k z) = (1 - p i) * (1 - p j) * (1 - p k)
        from E_triC p hp0 hp1 hij hki.symm hkj.symm]

/-- **Expectation of the plug-in estimator**: [the variance display without the `T` terms](goal). -/
theorem E_varHat :
    (bd p hp0 hp1).E (varHat p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        (1 / 2 * (pairS Y i j true ^ 2 / (p i * p j)
            + pairS Y i j false ^ 2 / ((1 - p i) * (1 - p j)))
          + ∑ k ∈ (univ.erase i).erase j, (pairS Y i j true * pairS Y i k true / p i
              + pairS Y i j false * pairS Y i k false / (1 - p i))) := by
  have h := E_plugin p hp0 hp1 Y (fun i j => 1 / (2 * (p i * p j) ^ 2))
    (fun i j => 1 / (2 * ((1 - p i) * (1 - p j)) ^ 2)) (fun i j k => 1 / (p i * p j * (p i * p k)))
    (fun i j k => 1 / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
  refine Eq.trans (FiniteDesign.E_congr _ fun z => ?_) (h.trans ?_)
  · unfold varHat
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · congr 1
      rw [mul_add, one_div_mul_eq_div, one_div_mul_eq_div, div_div, div_div, one_div_mul_eq_div,
        one_div_mul_eq_div, mul_comm (2 : ℝ), mul_comm (2 : ℝ)]
    · exact Finset.sum_congr rfl fun k _ => by rw [one_div_mul_eq_div, one_div_mul_eq_div]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hp0 i).ne'
    have h2 := (hp0 j).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h5 := (hp0 k).ne'
      have h6 : 1 - p k ≠ 0 := by linarith [hp1 k]
      field_simp

/-- **Exact bias of the plug-in estimator at every `n`**, for [any probabilities in
`(0, 1)`](hyp:hp0,hp1): [`E σ̂² − σ² = n⁻² ∑ᵢ {½ ∑ⱼ T_ij² + ∑_{j≠k} T_ij T_ik}`](goal). It does not
depend on the probabilities. -/
theorem bias_varHat :
    (bd p hp0 hp1).E (varHat p Y) - (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, (1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2
          + ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, pairT Y i j * pairT Y i k) := by
  rw [E_varHat, var_pairHTb, sigma2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib]
  ring

/-- The same bias in terms of each unit's total: [`n⁻² ∑ᵢ {(∑ⱼ T_ij)² − ½ ∑ⱼ T_ij²}`](goal). It is
negative when the pair effects of most units cancel. -/
theorem bias_varHat_total :
    (bd p hp0 hp1).E (varHat p Y) - (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ((∑ j ∈ univ.erase i, pairT Y i j) ^ 2
          - 1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2) := by
  rw [bias_varHat]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq_sum_split, Finset.sum_add_distrib]
  ring

/-- When [all symmetrized pair effects have the same sign](hyp:hT) (here nonnegative), [the plug-in
estimator is conservative in expectation at every `n`](goal). -/
theorem varHat_conservative_of_nonneg (hT : ∀ i j, i ≠ j → 0 ≤ pairT Y i j) :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ (bd p hp0 hp1).E (varHat p Y) := by
  rw [← sub_nonneg, bias_varHat]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_)
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  · exact Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk =>
      mul_nonneg (hT i j (Finset.ne_of_mem_erase hj).symm)
        (hT i k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm)

/-- **Expectation of the adjusted estimator**, for any `Δ`. -/
theorem E_varHatAdj (Δ : ℝ) :
    (bd p hp0 hp1).E (varHatAdj p Δ Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        (1 / 2 * (pairS Y i j true ^ 2 / (p i * p j)
            + pairS Y i j false ^ 2 / ((1 - p i) * (1 - p j)))
          + Δ * (pairS Y i j true ^ 2 + pairS Y i j false ^ 2)
          + ∑ k ∈ (univ.erase i).erase j, ((1 - p i) * (pairS Y i j true * pairS Y i k true) / p i
              + p i * (pairS Y i j false * pairS Y i k false) / (1 - p i))) := by
  have h := E_plugin p hp0 hp1 Y (fun i j => 1 / (2 * (p i * p j) ^ 2) + Δ / (p i * p j))
    (fun i j => 1 / (2 * ((1 - p i) * (1 - p j)) ^ 2) + Δ / ((1 - p i) * (1 - p j)))
    (fun i j k => (1 - p i) / (p i * p j * (p i * p k)))
    (fun i j k => p i / ((1 - p i) * (1 - p j) * ((1 - p i) * (1 - p k))))
  refine Eq.trans (FiniteDesign.E_congr _ fun z => ?_) (h.trans ?_)
  · unfold varHatAdj
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · rw [← add_mul]
      congr 1
      have e1 : 1 / (2 * (p i * p j) ^ 2) = 1 / 2 * (1 / (p i * p j) ^ 2) := by
        rw [one_div_mul_one_div]
      have e2 : 1 / (2 * ((1 - p i) * (1 - p j)) ^ 2)
          = 1 / 2 * (1 / ((1 - p i) * (1 - p j)) ^ 2) := by rw [one_div_mul_one_div]
      rw [e1, e2]
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := (hp0 i).ne'
    have h2 := (hp0 j).ne'
    have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
    have h4 : 1 - p j ≠ 0 := by linarith [hp1 j]
    congr 1
    · field_simp
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h5 := (hp0 k).ne'
      have h6 : 1 - p k ≠ 0 := by linarith [hp1 k]
      field_simp

/-- **Exact bias of the adjusted estimator at every `n` and for every `Δ`**: [`E σ̂²(Δ) − σ² = n⁻²
∑ᵢ {½ ∑ⱼ T_ij² + Δ ∑ⱼ (S_ij(1)² + S_ij(0)²) − ∑_{j≠k} (S_ij(1) S_ik(0) + S_ij(0) S_ik(1))}`](goal).
-/
theorem bias_varHatAdj (Δ : ℝ) :
    (bd p hp0 hp1).E (varHatAdj p Δ Y) - (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, (1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2
          + Δ * ∑ j ∈ univ.erase i, (pairS Y i j true ^ 2 + pairS Y i j false ^ 2)
          - ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
              (pairS Y i j true * pairS Y i k false + pairS Y i j false * pairS Y i k true)) := by
  rw [E_varHatAdj, var_pairHTb, sigma2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (hp0 i).ne'
  have h3 : 1 - p i ≠ 0 := by linarith [hp1 i]
  have hk : ∑ k ∈ (univ.erase i).erase j, ((1 - p i) * (pairS Y i j true * pairS Y i k true) / p i
        + p i * (pairS Y i j false * pairS Y i k false) / (1 - p i))
      - ∑ k ∈ (univ.erase i).erase j, (pairS Y i j true * pairS Y i k true / p i
          + pairS Y i j false * pairS Y i k false / (1 - p i) - pairT Y i j * pairT Y i k)
      = -∑ k ∈ (univ.erase i).erase j,
          (pairS Y i j true * pairS Y i k false + pairS Y i j false * pairS Y i k true) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pairT
    field_simp
    ring
  linear_combination hk

/-- The same bias in terms of each unit's totals: [`n⁻² ∑ᵢ {½ ∑ⱼ T_ij² + Δ ∑ⱼ (S_ij(1)² + S_ij(0)²)
− 2 (∑ⱼ S_ij(1))(∑ⱼ S_ij(0)) + 2 ∑ⱼ S_ij(1) S_ij(0)}`](goal). -/
theorem bias_varHatAdj_total (Δ : ℝ) :
    (bd p hp0 hp1).E (varHatAdj p Δ Y) - (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, (1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2
          + Δ * ∑ j ∈ univ.erase i, (pairS Y i j true ^ 2 + pairS Y i j false ^ 2)
          - 2 * (∑ j ∈ univ.erase i, pairS Y i j true) * (∑ j ∈ univ.erase i, pairS Y i j false)
          + 2 * ∑ j ∈ univ.erase i, pairS Y i j true * pairS Y i j false) := by
  rw [bias_varHatAdj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  set A : U → ℝ := fun j => pairS Y i j true
  set B : U → ℝ := fun j => pairS Y i j false
  have h : ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, (A j * B k + B j * A k)
      = 2 * (∑ j ∈ univ.erase i, A j) * (∑ j ∈ univ.erase i, B j)
        - 2 * ∑ j ∈ univ.erase i, A j * B j := by
    have h1 : ∀ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j, (A j * B k + B j * A k)
        = ∑ k ∈ univ.erase i, (A j * B k + B j * A k) - 2 * (A j * B j) := fun j hj => by
      rw [Finset.sum_erase_eq_sub hj]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    ring
  linear_combination -h

end PlugIn

/-! ### When the adjusted estimator is conservative -/

open scoped Classical in
/-- The [number of partners of unit `i` with a nonzero symmetrized outcome](goal), `S_ij(b) ≠ 0`,
when everyone has treatment `b`. -/
noncomputable def degS (Y : PairOut U) (i : U) (b : Bool) : ℕ :=
  ((univ.erase i).filter fun j => pairS Y i j b ≠ 0).card

omit [Fintype U] [DecidableEq U] in
open scoped Classical in
/-- Cauchy–Schwarz on the support. -/
lemma sq_sum_abs_le (s : Finset U) (A : U → ℝ) :
    (∑ j ∈ s, |A j|) ^ 2 ≤ ((s.filter fun j => A j ≠ 0).card : ℝ) * ∑ j ∈ s, A j ^ 2 := by
  have h1 : ∑ j ∈ s, |A j| = ∑ j ∈ s.filter (fun j => A j ≠ 0), |A j| := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : A j = 0 <;> simp [h]
  have h2 : ∑ j ∈ s, A j ^ 2 = ∑ j ∈ s.filter (fun j => A j ≠ 0), |A j| ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : A j = 0 <;> simp [h]
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

omit [Fintype U] in
open scoped Classical in
/-- **The cross-arm products are bounded by the squares.** If [`Δ ≥ 0`](hyp:hΔ) and [`Δ²` is at
least the product of the numbers of nonzero `A` and nonzero `B`](hyp:h), then
[`∑_{j≠k} (A_j B_k + B_j A_k) ≤ Δ ∑ⱼ (A_j² + B_j²)`](goal). -/
lemma cross_le (s : Finset U) (A B : U → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (h : ((s.filter fun j => A j ≠ 0).card : ℝ) * ((s.filter fun j => B j ≠ 0).card : ℝ) ≤ Δ ^ 2) :
    ∑ j ∈ s, ∑ k ∈ s.erase j, (A j * B k + B j * A k) ≤ Δ * ∑ j ∈ s, (A j ^ 2 + B j ^ 2) := by
  set α := ∑ j ∈ s, |A j| with hα
  set β := ∑ j ∈ s, |B j| with hβ
  set X := ∑ j ∈ s, A j ^ 2 with hX
  set W := ∑ j ∈ s, B j ^ 2 with hW
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcross : ∑ j ∈ s, ∑ k ∈ s.erase j, (A j * B k + B j * A k) ≤ 2 * (α * β) := by
    have h1 : ∑ j ∈ s, ∑ k ∈ s.erase j, (A j * B k + B j * A k)
        ≤ ∑ j ∈ s, ∑ k ∈ s, (|A j| * |B k| + |B j| * |A k|) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ k ∈ s.erase j, (A j * B k + B j * A k)
          ≤ ∑ k ∈ s.erase j, (|A j| * |B k| + |B j| * |A k|) :=
            Finset.sum_le_sum fun k _ => add_le_add
              (by rw [← abs_mul]; exact le_abs_self _) (by rw [← abs_mul]; exact le_abs_self _)
        _ ≤ ∑ k ∈ s, (|A j| * |B k| + |B j| * |A k|) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun k _ _ => by positivity
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← hα, ← hβ]
    ring
  have hsq : (α * β) ^ 2 ≤ (Δ * (X + W) / 2) ^ 2 := by
    have e1 := sq_sum_abs_le s A
    have e2 := sq_sum_abs_le s B
    rw [← hα, ← hX] at e1
    rw [← hβ, ← hW] at e2
    calc (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
      _ ≤ (((s.filter fun j => A j ≠ 0).card : ℝ) * X)
          * (((s.filter fun j => B j ≠ 0).card : ℝ) * W) :=
          mul_le_mul e1 e2 (sq_nonneg _) (by positivity)
      _ = (((s.filter fun j => A j ≠ 0).card : ℝ) * ((s.filter fun j => B j ≠ 0).card : ℝ))
          * (X * W) := by ring
      _ ≤ Δ ^ 2 * (X * W) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (Δ * (X + W) / 2) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg Δ) (sq_nonneg (X - W))]
  have hle : α * β ≤ Δ * (X + W) / 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  rw [Finset.sum_add_distrib, ← hX, ← hW]
  linarith

section Conservative

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

/-- **The adjusted estimator overstates the variance in expectation, at every `n`.** If
[`Δ ≥ 0`](hyp:hΔ) and [`Δ² ≥ d_i(1) d_i(0)` for every unit](hyp:h), with `d_i(b)` the number of
partners with `S_ij(b) ≠ 0`, then [`E σ̂²(Δ) − σ² ≥ n⁻² ∑_{i≠j} T_ij²/2`](goal). -/
theorem varHatAdj_excess_ge (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (h : ∀ i, (degS Y i true : ℝ) * (degS Y i false : ℝ) ≤ Δ ^ 2) :
    (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, 1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2
      ≤ (bd p hp0 hp1).E (varHatAdj p Δ Y) - (bd p hp0 hp1).Var (pairHTb p Y) := by
  rw [bias_varHatAdj]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have := cross_le (univ.erase i) (fun j => pairS Y i j true) (fun j => pairS Y i j false) Δ hΔ
    (h i)
  linarith

/-- **The adjusted estimator is conservative in expectation at every `n`**:
[`Var(τ̂_HT) ≤ E σ̂²(Δ)`](goal) when [`Δ ≥ 0`](hyp:hΔ) and [`Δ² ≥ d_i(1) d_i(0)` for every
unit](hyp:h). -/
theorem varHatAdj_conservative (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (h : ∀ i, (degS Y i true : ℝ) * (degS Y i false : ℝ) ≤ Δ ^ 2) :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ (bd p hp0 hp1).E (varHatAdj p Δ Y) := by
  have h1 := varHatAdj_excess_ge p hp0 hp1 Y Δ hΔ h
  have h2 : 0 ≤ (1 / (Fintype.card U : ℝ) ^ 2)
      * ∑ i, 1 / 2 * ∑ j ∈ univ.erase i, pairT Y i j ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _))
  linarith

/-- The condition with the larger count: [`Δ` at least the number of partners with `S_ij(1) ≠ 0` and
the number with `S_ij(0) ≠ 0`, for every unit](hyp:h1,h0). -/
theorem varHatAdj_conservative_max [Nonempty U] (Δ : ℝ) (h1 : ∀ i, (degS Y i true : ℝ) ≤ Δ)
    (h0 : ∀ i, (degS Y i false : ℝ) ≤ Δ) :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ (bd p hp0 hp1).E (varHatAdj p Δ Y) := by
  have hΔ : 0 ≤ Δ := le_trans (Nat.cast_nonneg _) (h1 (Classical.arbitrary U))
  refine varHatAdj_conservative p hp0 hp1 Y Δ hΔ fun i => ?_
  rw [sq]
  exact mul_le_mul (h1 i) (h0 i) (Nat.cast_nonneg _) hΔ

/-- **No adjustment is needed when the control outcomes are zero** (a new feature): if
[`S_ij(0) = 0` for every pair](hyp:h), [`σ̂²(0)` is conservative in expectation](goal). `σ̂²(0)` is
not `σ̂²`: its cross terms carry the factors `q_i` and `p_i`. -/
theorem varHatAdj_zero_conservative (h : ∀ i j, i ≠ j → pairS Y i j false = 0) :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ (bd p hp0 hp1).E (varHatAdj p 0 Y) := by
  refine varHatAdj_conservative p hp0 hp1 Y 0 le_rfl fun i => ?_
  have hd : degS Y i false = 0 := by
    rw [degS, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj hne => hne (h i j (Finset.ne_of_mem_erase hj).symm)
  rw [hd]; simp

end Conservative

end Dyadic
end ExperimentLib
