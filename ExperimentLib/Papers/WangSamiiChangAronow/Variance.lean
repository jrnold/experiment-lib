/-
Wang, Samii, Chang & Aronow (arXiv:2010.13599v5): the finite-sample variance results. Lemma A.2,
Proposition 6 (the SAH bound, printed form false, corrected form proved), Proposition 7 (HT
against the linearized Hájek estimator) and the positive-definite HAC estimator of Section 5. See
`docs/notes/wang-samii-chang-aronow-proof-check.md`.

* **Independence.** If `i` and `j` share no interfering node (`s_{ij}(d) = 0`), the HT summands
  of any shifted circle averages are uncorrelated (`Cov_shift_zero`).
* **A general neighborhood bound.** If `Cov[Xᵢ, X_j] = 0` outside a symmetric neighborhood
  `B(i)`, then `Var[∑ Xᵢ] ≤ ∑ᵢ |B(i)| Var[Xᵢ]` (`var_sum_le_nbhd`), the step in the proof of
  Proposition 6.
* **Lemma A.2.** `Var[τ̂_HT] ≤ (1/N²)[∑ᵢ (E[μᵢ(1)²]/p + E[μᵢ(0)²]/(1 − p)) + ∑ᵢ ∑_{j ≠ i, s_ij = 1}
  Cov]` (`var_htEst_le`). The paper sums `j ∈ B(i; d)` without excluding `j = i`.
* **Proposition 6, corrected.** For the linearized Hájek estimator (HT on outcomes shifted by
  constants `m₁`, `m₀`), `Var ≤ (1/N²) ∑ᵢ cᵢ (E[(μᵢ(1) − m₁)²]/p + E[(μᵢ(0) − m₀)²]/(1 − p))`
  (`var_htEst_shiftY_le`), exactly, with no limit. The printed `V̄` uses `μᵢ(1)` with `μ̄⁰` and
  squares the expectation in its second term; then the bound fails (`printedVbar_counterexample`:
  variance `9/2`, printed bound `2`).
* **Proposition 7.** `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N` (`tauHat_eq`), so
  `Var[τ̂(m₁, m₀)] = (p(1 − p)/N)(m₁/p + m₀/(1 − p) − K)² + C` with
  `K = Cov[τ̂_HT, N₁]/(p(1 − p))` (`var_tauHat_eq`); the paper's `K` writes this covariance through
  `Δ(1)` (checked by enumeration in `tests/test_exact_wang_samii_chang_aronow.py`).
* **HAC-PD (Section 5).** `K^PD = Q max(Λ, 0) Q'` gives a nonnegative quadratic form that
  dominates the plain HAC form for every residual vector (`hacPD_nonneg`, `hacPD_ge`).
-/
module

public import Causalean.Experimentation.TwoStageInterference.Variance
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import ExperimentLib.Papers.WangSamiiChangAronow.Estimand
public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.PosPart

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference

namespace ExperimentLib
namespace WangSamiiChangAronow

attribute [local instance low] Classical.propDecidable

/-! ### General covariance bounds -/

section General

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (D : FiniteDesign Ω)

@[deprecated (since := "2026-12-13")]
alias Cov_le_avg := ExperimentLib.Statistics.DesignBased.Cov_le_avg

/-- **The neighborhood variance bound.** If [`Cov[Xᵢ, X_j] = 0` whenever `j ∉ B(i)`](hyp:hcov) for
[a symmetric neighborhood system](hyp:hsymm), then [`Var[∑ Xᵢ] ≤ ∑ᵢ |B(i)| Var[Xᵢ]`](goal), for
[any design](hyp:D) and [statistics](hyp:X). -/
theorem var_sum_le_nbhd (X : ι → Ω → ℝ) (B : ι → Finset ι)
    (hsymm : ∀ i j, j ∈ B i → i ∈ B j) (hcov : ∀ i j, j ∉ B i → D.Cov (X i) (X j) = 0) :
    D.Var (fun ω => ∑ i, X i ω) ≤ ∑ i, ((B i).card : ℝ) * D.Var (X i) :=
  Statistics.DesignBased.Var_sum_le_sum_card_mul_Var D X B hsymm hcov

end General

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Shifted outcomes and the dependency structure -/

/-- [Circle averages shifted by an arm-specific constant](goal): `μᵢ − m₁` if `i` is treated,
`μᵢ − m₀` otherwise, for [circle averages](hyp:y) and [constants](hyp:m1,m0). HT on these is the
paper's `τ̂(m₁, m₀) − (m₁ − m₀)`. -/
def shiftY (y : U → (U → Bool) → ℝ) (m1 m0 : ℝ) : U → (U → Bool) → ℝ :=
  fun i z => y i z - if z i then m1 else m0

omit [Fintype U] [DecidableEq U] in
/-- [Shifting by zero changes nothing](goal). -/
theorem shiftY_zero (y : U → (U → Bool) → ℝ) : shiftY y 0 0 = y := by
  funext i z; simp [shiftY]

/-- The [set of nodes that interfere with node `i`'s circle average](goal), `{ℓ : I_{iℓ}(d) = 1}`,
for [circle averages](hyp:y). -/
noncomputable def interfSet (y : U → (U → Bool) → ℝ) (i : U) : Finset U :=
  univ.filter (fun ℓ => Interferes y ℓ i)

/-- [The HT summand of shifted circle averages depends only on the nodes interfering with
`i`](goal), for [any propensities](hyp:P), [circle averages](hyp:y) and [shifts](hyp:m1,m0). -/
theorem htSummand_shift_dep (P : U → ℝ) (y : U → (U → Bool) → ℝ) (m1 m0 : ℝ) (i : U)
    (z z' : U → Bool) (h : ∀ ℓ ∈ interfSet y i, z ℓ = z' ℓ) :
    htSummand P (shiftY y m1 m0) i z = htSummand P (shiftY y m1 m0) i z' := by
  have hy : y i z = y i z' :=
    y_eq_of_agree_on_interferers y i z z' fun ℓ hℓ => h ℓ (Finset.mem_filter.mpr ⟨mem_univ _, hℓ⟩)
  have hi : z i = z' i := h i (Finset.mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩)
  simp only [htSummand, shiftY, hy, hi]

omit [DecidableEq U] in
/-- [`τ̂_HT` is `(1/N) ∑ᵢ` of its summands](goal). -/
theorem htEst_eq_mul_sum (P : U → ℝ) (y : U → (U → Bool) → ℝ) :
    htEst P y = fun z => (1 / (Fintype.card U : ℝ)) * ∑ i, htSummand P y i z := by
  funext z; rw [htEst, div_eq_inv_mul, one_div]

section Bernoulli

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

/-- **Local independence (C3).** If [nodes `i` and `j` share no interfering node](hyp:h)
(`s_{ij}(d) = 0`), then under [Bernoulli(`p`)](hyp:hp0,hp1) [their HT summands are
uncorrelated](goal), for [circle averages](hyp:y) shifted by [any constants](hyp:m1,m0). -/
theorem Cov_shift_zero (y : U → (U → Bool) → ℝ) (m1 m0 : ℝ) {i j : U} (h : ¬ InterfDep y i j) :
    (bd p hp0 hp1).Cov (htSummand (fun _ => p) (shiftY y m1 m0) i)
      (htSummand (fun _ => p) (shiftY y m1 m0) j) = 0 := by
  refine FiniteDesign.Cov_prod_disjoint_zero (fun _ : U => coinDesign p hp0.le hp1.le)
    (interfSet y i) (interfSet y j) ?_ _ _
    (fun w w' hw => htSummand_shift_dep _ y m1 m0 i w w' hw)
    (fun w w' hw => htSummand_shift_dep _ y m1 m0 j w w' hw)
  rw [Finset.disjoint_left]
  intro ℓ hi hj
  exact h ⟨ℓ, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-- [The second moment of an HT summand is `E[μᵢ(1, Z_{-i})²]/p + E[μᵢ(0, Z_{-i})²]/(1 − p)`](goal)
under [Bernoulli(`p`)](hyp:hp0,hp1), for [any outcome schedule](hyp:y) and [node](hyp:i). -/
theorem E_sq_htSummand (y : U → (U → Bool) → ℝ) (i : U) :
    (bd p hp0 hp1).E (fun z => (htSummand (fun _ => p) y i z) ^ 2)
      = (bd p hp0 hp1).E (fun z => (y i (Function.update z i true)) ^ 2) / p
        + (bd p hp0 hp1).E (fun z => (y i (Function.update z i false)) ^ 2) / (1 - p) := by
  have hp' : (1 - p) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hpt : ∀ z : U → Bool, (htSummand (fun _ => p) y i z) ^ 2
      = (if z i then (1 : ℝ) else 0) * ((y i z) ^ 2 * (1 / p ^ 2))
        + (if z i then (0 : ℝ) else 1) * ((y i z) ^ 2 * (1 / (1 - p) ^ 2)) := by
    intro z
    unfold htSummand
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz <;> simp only [hz] <;> field_simp <;>
      (try simp)
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, E_ite_mul_eq_update_true hp0 hp1 i
    (fun z => (y i z) ^ 2 * (1 / p ^ 2)), E_ite_mul_eq_update_false hp0 hp1 i
    (fun z => (y i z) ^ 2 * (1 / (1 - p) ^ 2)), FiniteDesign.E_mul_const,
    FiniteDesign.E_mul_const]
  field_simp

/-- **Lemma A.2.** Under [Bernoulli(`p`)](hyp:hp0,hp1), [`Var[τ̂_HT] ≤ (1/N²)[∑ᵢ (E[μᵢ(1)²]/p +
E[μᵢ(0)²]/(1 − p)) + ∑ᵢ ∑_{j ≠ i, s_ij = 1} Cov]`](goal) for [any circle averages](hyp:y). By
Lemma A.1 each covariance is the paper's `∑_{a,b} (−1)^{a+b}(E[μᵢ^{ab} μⱼ^{ab}] − E[μᵢ^a] E[μⱼ^b])`.
-/ theorem var_htEst_le (y : U → (U → Bool) → ℝ) :
    (bd p hp0 hp1).Var (htEst (fun _ => p) y)
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * (∑ i, ((bd p hp0 hp1).E
            (fun z => (y i (Function.update z i true)) ^ 2) / p
          + (bd p hp0 hp1).E (fun z => (y i (Function.update z i false)) ^ 2) / (1 - p))
        + ∑ i, ∑ j ∈ univ.filter (fun j => j ≠ i ∧ InterfDep y i j),
            (bd p hp0 hp1).Cov (htSummand (fun _ => p) y i) (htSummand (fun _ => p) y j)) := by
  set D := bd (U := U) p hp0 hp1
  rw [htEst_eq_mul_sum, FiniteDesign.Var_const_mul,
    Statistics.DesignBased.Var_sum_eq_sum_Cov]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsplit : ∀ i, ∑ j, D.Cov (htSummand (fun _ => p) y i) (htSummand (fun _ => p) y j)
      = D.Var (htSummand (fun _ => p) y i)
        + ∑ j ∈ univ.filter (fun j => j ≠ i ∧ InterfDep y i j),
          D.Cov (htSummand (fun _ => p) y i) (htSummand (fun _ => p) y j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (mem_univ i), FiniteDesign.Cov_self]
    congr 1
    refine (Finset.sum_subset (fun j hj => ?_) (fun j hj hnot => ?_)).symm
    · have := (Finset.mem_filter.mp hj).2.1
      exact Finset.mem_erase.mpr ⟨this, mem_univ _⟩
    · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hnd : ¬ InterfDep y i j := fun hd => hnot (Finset.mem_filter.mpr ⟨mem_univ _, hji, hd⟩)
      have := Cov_shift_zero hp0 hp1 y 0 0 hnd
      rwa [shiftY_zero] at this
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
  exact (Statistics.DesignBased.Var_le_E_sq D _).trans (le_of_eq (E_sq_htSummand hp0 hp1 y i))

/-- **Proposition 6, corrected.** Let [`B(i)` be a symmetric neighborhood system](hyp:hsymm)
[containing every node that shares an interfering node with `i`](hyp:hB) (C3 with
`B(i; d) = {j : d_ij ≤ h(d)}`), `cᵢ = |B(i)|`. Under [Bernoulli(`p`)](hyp:hp0,hp1), for [circle
averages](hyp:y) and [any constants `m₁`, `m₀`](hyp:m1,m0) (the paper takes `μ̄¹`, `μ̄⁰`), [the
linearized Hájek estimator satisfies `Var ≤ (1/N²) ∑ᵢ cᵢ (E[(μᵢ(1) − m₁)²]/p + E[(μᵢ(0) − m₀)²]/(1
− p))`](goal). -/
theorem var_htEst_shiftY_le (y : U → (U → Bool) → ℝ) (B : U → Finset U)
    (hsymm : ∀ i j, j ∈ B i → i ∈ B j) (hB : ∀ i j, InterfDep y i j → j ∈ B i) (m1 m0 : ℝ) :
    (bd p hp0 hp1).Var (htEst (fun _ => p) (shiftY y m1 m0))
      ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, ((B i).card : ℝ) *
        ((bd p hp0 hp1).E (fun z => (y i (Function.update z i true) - m1) ^ 2) / p
          + (bd p hp0 hp1).E (fun z => (y i (Function.update z i false) - m0) ^ 2) / (1 - p)) := by
  rw [htEst_eq_mul_sum, FiniteDesign.Var_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (var_sum_le_nbhd _ _ B hsymm fun i j hj =>
    Cov_shift_zero hp0 hp1 y m1 m0 fun h => hj (hB i j h)).trans ?_
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (Statistics.DesignBased.Var_le_E_sq _ _).trans (le_of_eq ?_)
  rw [E_sq_htSummand hp0 hp1]
  simp [shiftY]

/-- [The variance of a sum of single-coordinate functions](goal) `∑ᵢ gᵢ(zᵢ)` under
[Bernoulli(`p`)](hyp:hp0,hp1) is the sum of the coin variances, for [any functions](hyp:g). -/
theorem var_sum_coord (g : U → Bool → ℝ) :
    (bd p hp0 hp1).Var (fun z => ∑ i, g i (z i))
      = ∑ i,
      (p * g i true ^ 2 + (1 - p) * g i false ^ 2 - (p * g i true + (1 - p) * g i false) ^ 2) := by
  rw [Statistics.DesignBased.Var_sum_eq_sum_Cov]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [FiniteDesign.Cov_self, FiniteDesign.Var_eq]
    erw [bernoulliDesign_E_treatInd (fun _ : U => p) (fun _ => hp0.le) (fun _ => hp1.le) i
      (fun b => g i b ^ 2), bernoulliDesign_E_treatInd (fun _ : U => p) (fun _ => hp0.le)
      (fun _ => hp1.le) i (g i)]
  · intro j _ hji
    exact FiniteDesign.Cov_prod_disjoint_zero (fun _ : U => coinDesign p hp0.le hp1.le) {i} {j}
      (Finset.disjoint_singleton.mpr (Ne.symm hji)) _ _
      (fun w w' hw => by simp only [hw i (Finset.mem_singleton_self i)])
      (fun w w' hw => by simp only [hw j (Finset.mem_singleton_self j)])
  · simp

end Bernoulli

/-! ### Proposition 6: the printed bound fails -/

/-- Circle averages of the counterexample: node `0` has `μ(1) = 1`, `μ(0) = 2`; node `1` has
`μ(1) = −1`, `μ(0) = −2`; no interference. -/
def twoNodeY : Fin 2 → (Fin 2 → Bool) → ℝ := fun i z => if z i then ![1, -1] i else ![2, -2] i

/-- The HT summands of `twoNodeY` at `p = 1/2` as functions of the node's own coin. -/
def twoNodeG : Fin 2 → Bool → ℝ := fun i b => if b then 2 * ![1, -1] i else -2 * ![2, -2] i

/-- The [bound `V̄_HA` as printed in Proposition 6](goal): `(1/N²) ∑ᵢ cᵢ E[(μᵢ(1) − μ̄¹)²]/p +
(1/N²) ∑ᵢ cᵢ E[(μᵢ(1) − μ̄⁰)²]²/(1 − p)`, for [a design](hyp:D), [`p`](hyp:p), [circle
averages](hyp:y), [neighborhood sizes](hyp:c) and [the arm means](hyp:m1,m0). -/
noncomputable def printedVbar {U : Type*} [Fintype U] [DecidableEq U] (D : FiniteDesign (U → Bool))
    (p : ℝ) (y : U → (U → Bool) → ℝ) (c : U → ℝ) (m1 m0 : ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, c i
      * D.E (fun z => (y i (Function.update z i true) - m1) ^ 2) / p
    + (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ i, c i
      * (D.E (fun z => (y i (Function.update z i true) - m0) ^ 2)) ^ 2 / (1 - p)

/-- **Proposition 6's printed bound is false.** Two non-interfering nodes (`cᵢ = 1`), `p = 1/2`,
circle averages `twoNodeY`, so `μ̄¹ = μ̄⁰ = 0`: [the linearized Hájek estimator has variance `9/2`,
the printed `V̄_HA` is `2`, and the corrected bound is `5`](goal). -/
theorem printedVbar_counterexample :
    (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).Var
        (htEst (fun _ => 1 / 2) (shiftY twoNodeY 0 0)) = 9 / 2
      ∧ printedVbar (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)) (1 / 2) twoNodeY
          (fun _ => 1) 0 0 = 2
      ∧ (1 / 2 : ℝ) ^ 2 * ∑ i : Fin 2, (1 : ℝ) *
          ((bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i true) - 0) ^ 2) / (1 / 2)
            + (bd (U := Fin 2) (1 / 2) (by norm_num) (by norm_num)).E
              (fun z => (twoNodeY i (Function.update z i false) - 0) ^ 2) / (1 - 1 / 2)) = 5 := by
  have hupd : ∀ (i : Fin 2) (b : Bool) (z : Fin 2 → Bool),
      twoNodeY i (Function.update z i b) = if b then ![1, -1] i else ![2, -2] i := by
    intro i b z; simp [twoNodeY]
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftY_zero, htEst_eq_mul_sum, FiniteDesign.Var_const_mul]
    have hpt : (fun z : Fin 2 → Bool => ∑ i, htSummand (fun _ => (1 / 2 : ℝ)) twoNodeY i z)
        = fun z => ∑ i, twoNodeG i (z i) := by
      funext z
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [htSummand, twoNodeY, twoNodeG]
      cases z i <;> simp <;> ring
    rw [hpt, var_sum_coord]
    simp [Fin.sum_univ_two, twoNodeG]
    norm_num
  · simp only [printedVbar, hupd, ite_true, FiniteDesign.E_const, Fin.sum_univ_two,
      Fintype.card_fin]
    norm_num
  · simp only [hupd, ite_true, Bool.false_eq_true, ite_false, FiniteDesign.E_const,
      Fin.sum_univ_two]
    norm_num

/-! ### Proposition 7: HT against the linearized Hájek estimator -/

/-- The [arm-intercept estimator](goal) `τ̂(m₁, m₀) = m₁ − m₀ + (1/(Np)) ∑ Zᵢ(μᵢ − m₁) − (1/(N(1 −
p))) ∑ (1 − Zᵢ)(μᵢ − m₀)` for [`p`](hyp:p), [circle averages](hyp:y), [intercepts](hyp:m1,m0) and
[an assignment](hyp:z). `τ̂(0, 0)` is HT and `τ̂(μ̄¹, μ̄⁰)` the linearized Hájek estimator. -/
noncomputable def tauHat (p : ℝ) (y : U → (U → Bool) → ℝ) (m1 m0 : ℝ) (z : U → Bool) : ℝ :=
  m1 - m0 + htEst (fun _ => p) (shiftY y m1 m0) z

/-- The [number of treated nodes](goal) `N₁` under [an assignment](hyp:z). -/
def nTreat (z : U → Bool) : ℝ := ∑ i, if z i then (1 : ℝ) else 0

omit [DecidableEq U] in
/-- **Proposition 7, the estimator.** For [`p ∈ (0, 1)`](hyp:hp0,hp1), [a nonempty set of
nodes](hyp:U), [circle averages](hyp:y) and [intercepts](hyp:m1,m0), [`τ̂(m₁, m₀) = τ̂_HT −
(m₁/p + m₀/(1 − p))(N₁ − Np)/N`](goal) at [every assignment](hyp:z). -/
theorem tauHat_eq [Nonempty U] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : U → (U → Bool) → ℝ)
    (m1 m0 : ℝ) (z : U → Bool) :
    tauHat p y m1 m0 z = htEst (fun _ => p) y z
      - (m1 / p + m0 / (1 - p)) / (Fintype.card U : ℝ) * (nTreat z - Fintype.card U * p) := by
  have hp' : (1 - p) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ i, htSummand (fun _ => p) (shiftY y m1 m0) i z
      = htSummand (fun _ => p) y i z
        - ((if z i then (1 : ℝ) else 0) * (m1 / p + m0 / (1 - p)) - m0 / (1 - p)) := by
    intro i
    unfold htSummand shiftY
    rcases Bool.eq_false_or_eq_true (z i) with hz | hz <;> simp [hz] <;> (try field_simp) <;>
      (try ring)
  unfold tauHat htEst nTreat
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- **Proposition 7, the variance.** Under [Bernoulli(`p`)](hyp:hp0,hp1) with [`N ≥ 1`
nodes](hyp:U), for [circle averages](hyp:y) and [intercepts](hyp:m1,m0), [`Var[τ̂(m₁, m₀)] =
(p(1 − p)/N)(m₁/p + m₀/(1 − p) − K)² + C`](goal) with `K = Cov[τ̂_HT, N₁]/(p(1 − p))` and
`C = Var[τ̂_HT] − Cov[τ̂_HT, N₁]²/(N p(1 − p))`, neither depending on `(m₁, m₀)`. -/
theorem var_tauHat_eq [Nonempty U] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : U → (U → Bool) → ℝ)
    (m1 m0 : ℝ) :
    (bd p hp0 hp1).Var (tauHat p y m1 m0)
      = p * (1 - p) / (Fintype.card U : ℝ) * (m1 / p + m0 / (1 - p)
          - (bd p hp0 hp1).Cov (htEst (fun _ => p) y) nTreat / (p * (1 - p))) ^ 2
        + ((bd p hp0 hp1).Var (htEst (fun _ => p) y)
          - (bd p hp0 hp1).Cov (htEst (fun _ => p) y) nTreat ^ 2
            / ((Fintype.card U : ℝ) * (p * (1 - p)))) := by
  have hp' : (1 - p) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (nTreat (U := U) : (U → Bool) → ℝ)
      = fun z => ∑ i, (fun (_ : U) (b : Bool) => if b then (1 : ℝ) else 0) i (z i) := rfl
  have hVS : (bd (U := U) p hp0 hp1).Var nTreat = (Fintype.card U : ℝ) * (p * (1 - p)) := by
    rw [hn]
    refine (var_sum_coord hp0 hp1 (fun (_ : U) (b : Bool) => if b then (1 : ℝ) else 0)).trans ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hfun : tauHat p y m1 m0 = fun z => (htEst (fun _ => p) y z
      - ((m1 / p + m0 / (1 - p)) / (Fintype.card U : ℝ)) * nTreat z)
      + ((m1 / p + m0 / (1 - p)) / (Fintype.card U : ℝ)) * ((Fintype.card U : ℝ) * p) := by
    funext z; rw [tauHat_eq hp0 hp1]; ring
  rw [hfun, Causalean.Experimentation.TwoStageInterference.FiniteDesign.Var_add_const,
    FiniteDesign.Var_sub, FiniteDesign.Var_const_mul,
    FiniteDesign.Cov_const_mul_right, hVS]
  generalize (bd p hp0 hp1).Var (htEst (fun _ => p) y) = V
  generalize (bd p hp0 hp1).Cov (htEst (fun _ => p) y) nTreat = C
  generalize (Fintype.card U : ℝ) = N at hN ⊢
  have hp0' : p ≠ 0 := hp0.ne'
  field_simp
  ring

/-! ### Section 5: the positive-definite HAC estimator -/

section HACPD

variable {ι : Type*} [Fintype ι]

/-- [The quadratic form is linear in the matrix](goal): `v'(A − B)v = v'Av − v'Bv` for
[matrices](hyp:A,B) and [a vector](hyp:v). -/
theorem quadForm_sub (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm (A - B) v = quadForm A v - quadForm B v := by
  unfold quadForm
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- **HAC-PD is nonnegative.** For [a symmetric kernel matrix](hyp:hK) and [any vector](hyp:v)
(the products `cᵢ êᵢ` of the Hájek row weights `cᵢ = Zᵢ/N₁ − (1 − Zᵢ)/N₀` and the residuals),
[`v' K^PD v ≥ 0`](goal). -/
theorem hacPD_nonneg {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (v : ι → ℝ) :
    0 ≤ quadForm (posPart hK) v :=
  quadForm_nonneg (posPart_posSemidef hK) v

/-- **HAC-PD dominates HAC.** For [a symmetric kernel matrix](hyp:hK) and [any vector](hyp:v),
[`v' K^PD v ≥ v' K v`](goal). -/
theorem hacPD_ge {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (v : ι → ℝ) :
    quadForm K v ≤ quadForm (posPart hK) v := by
  have h := quadForm_nonneg (posPart_sub_posSemidef hK) v
  rw [quadForm_sub] at h
  linarith

end HACPD

end WangSamiiChangAronow
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangSamiiChangAronow

@[deprecated (since := "2026-12-13")] alias prop6_corrected := var_htEst_shiftY_le
@[deprecated (since := "2026-12-13")] alias prop6_counterexample := printedVbar_counterexample
@[deprecated (since := "2026-12-13")] alias prop7_var := var_tauHat_eq
@[deprecated (since := "2026-12-13")] alias lemmaA2 := var_htEst_le
@[deprecated (since := "2026-12-13")] alias p6y := twoNodeY
@[deprecated (since := "2026-12-13")] alias p6g := twoNodeG

end ExperimentLib.WangSamiiChangAronow
