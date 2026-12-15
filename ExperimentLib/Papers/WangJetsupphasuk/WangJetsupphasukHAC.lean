/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): the covariance step in the proof of Lemma B.2 and the
finite core of Theorem 2 (the HAC variance estimator with `K⁺`). See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

* The IPW AMR estimator is linear in outcomes, `μ̂(a; d) = ∑ᵢ Yᵢ Qᵢ` with
  `Qᵢ = (1/N) ∑_{k : i ∈ Ω_k} 1{A_k = a}/(π_k |Ω_k|)` (`ipwAMR_eq_sum_qWeight`); for `T = 1` and
  `m = (1, a)` this `Qᵢ` is `1/N` times the `(2, 2)` entry of the paper's `Qᵢ(d)`.
* **Covariance step, corrected.** Under a product design, if every proximity set lies within `d`
  hops (`Ω_k ⊆ B_d(k)`), then `Cov[Qᵢ, Q_j] = 0` when `d_ij > 2d` (`wj_cov_Q_zero`). The proof
  of Lemma B.2 states it for `d_ij ≥ 2d`; that is false (`wj_covQ_counterexample`: path
  `0 — 1 — 2`, `d = 1`, `d₀₂ = 2`, covariance `1/36`). The main-text footnote's strict form is
  right.
* **Theorem 2, finite core.** For unit-level terms `Xᵢ` and a kernel `K` with `K_ij = 1` whenever
  `Cov[Xᵢ, X_j] ≠ 0`, every `K'` with `K'` and `K' − K` positive semidefinite gives a
  conservative estimator: `Var[∑ Xᵢ] ≤ E[X'K'X]` (`hac_conservative`). The paper's
  `K⁺ = Q max(Λ, 0) Q'` is such a `K'` (`posPart_posSemidef`, `posPart_sub_posSemidef`, in
  `ForMathlib/LinearAlgebra/Matrix/PosPart.lean` with `quadForm`), so
  `X'K⁺X` is conservative (`hacEst_posPart_conservative`). The bias is
  `∑ (K⁺ − K)_ij Cov_ij + μ'K⁺μ` (`E_hacEst`).
* Without the `K⁺` step the estimator can be anticonservative (`hac_plain_anticonservative`:
  eigenvalues `1, 1 ± √2`, expectation `0` against variance `1`).

Not here: the plug-in residuals `ε̂` (the paper's terms involve the unknown `β(d)`), the
truncation of the variance at the bandwidth, and the propensity-estimation term; all three are
asymptotic and are discussed in the proof-check note.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasuk
public import ExperimentLib.Core.GraphBall
public import ExperimentLib.Statistics.DesignBased.DependencyVariance
public import Causalean.Experimentation.DesignBased.Variance.Conservative
public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.PosPart

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-! ### The estimator as a linear form in outcomes, and the covariance lemma -/

section CovQ

variable {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α] [DecidableEq α]

/-- The [outcome weight of unit `i`](goal) `Qᵢ = ∑_{k : i ∈ Ω_k} g_k(A_k)`, for [proximity
sets](hyp:Ω), [per-source weight functions](hyp:g), [a unit](hyp:i) and [an assignment](hyp:z). -/
def qWeight (Ω : U → Finset U) (g : U → α → ℝ) (i : U) (z : U → α) : ℝ :=
  ∑ k ∈ univ.filter (fun k => i ∈ Ω k), g k (z k)

/-- The [IPW weight function](goal) `g_k(b) = 1{b = a}/(N π_k(a) |Ω_k|)` of [a design](hyp:D),
[proximity sets](hyp:Ω) and [a cell](hyp:a). -/
noncomputable def ipwG (D : FiniteDesign (U → α)) (Ω : U → Finset U) (a : α) (k : U)
    (b : α) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ((if b = a then 1 else 0) / ownProb D k a / (Ω k).card)

/-- [The IPW AMR estimator is `∑ᵢ Yᵢ Qᵢ`](goal) with `Qᵢ` built from `ipwG`. -/
theorem ipwAMR_eq_sum_qWeight (D : FiniteDesign (U → α)) (Ω : U → Finset U)
    (y : U → (U → α) → ℝ) (a : α) (z : U → α) :
    ipwAMR D Ω y a z = ∑ i, y i z * qWeight Ω (ipwG D Ω a) i z := by
  unfold ipwAMR ipwTerm transOutcome proxAvg qWeight ipwG
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => arg 2; ext x; rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div, Finset.mul_sum, Finset.sum_div,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq α] in
/-- **The covariance step of Lemma B.2, corrected.** Under [a product design](hyp:Dk), if
[every proximity set lies within `d` hops of its source](hyp:hΩ) in [a graph](hyp:G) and [unit
`j` is more than `2d` hops from unit `i`](hyp:hij), then [`Cov[Qᵢ, Q_j] = 0`](goal) for
[every choice of weight functions](hyp:g). -/
theorem wj_cov_Q_zero (G : Graph U) (d : ℕ) (Ω : U → Finset U) (hΩ : ∀ k, Ω k ⊆ G.ball d k)
    (Dk : U → FiniteDesign α) (g : U → α → ℝ) {i j : U} (hij : j ∉ G.ball (2 * d) i) :
    (prodDesign Dk).Cov (qWeight Ω g i) (qWeight Ω g j) = 0 := by
  refine FiniteDesign.Cov_prod_disjoint_zero Dk (univ.filter (fun k => i ∈ Ω k))
    (univ.filter (fun k => j ∈ Ω k)) ?_ _ _ ?_ ?_
  · rw [Finset.disjoint_left]
    intro k hki hkj
    have hi : i ∈ G.ball d k := hΩ k (Finset.mem_filter.mp hki).2
    have hj : j ∈ G.ball d k := hΩ k (Finset.mem_filter.mp hkj).2
    exact hij (two_mul d ▸ G.mem_ball_trans (G.mem_ball_comm.mp hi) hj)
  · intro w w' h
    exact Finset.sum_congr rfl fun k hk => by rw [h k hk]
  · intro w w' h
    exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- The path `0 — 1 — 2`. -/
def wjPath : Graph (Fin 3) where
  N i := Finset.univ.filter fun j => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm i j := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  irrefl i := by simp

/-- **The covariance lemma fails at `d_ij = 2d`.** On the path `0 — 1 — 2` with `d = 1`, the
proximity sets `Ω_k = N(k)` (distance exactly one, inside `B₁(k)`), Bernoulli(1/2) assignment
and the IPW weights for `a = 1`: [units `0` and `2` are exactly `2d = 2` hops apart, yet
`Cov[Q₀, Q₂] = 1/36`](goal) (`(1 − π)/(4πN²)` in general), since both outcomes enter through unit `1`'s proximity set. -/
theorem wj_covQ_counterexample :
    (∀ k, wjPath.N k ⊆ wjPath.ball 1 k) ∧ (2 : Fin 3) ∉ wjPath.ball 1 0
      ∧ (2 : Fin 3) ∈ wjPath.ball 2 0
      ∧ (bernoulliDesign (fun _ : Fin 3 => (1 / 2 : ℝ)) (fun _ => by norm_num)
          (fun _ => by norm_num)).Cov
          (qWeight wjPath.N (ipwG (bernoulliDesign (fun _ : Fin 3 => (1 / 2 : ℝ))
            (fun _ => by norm_num) (fun _ => by norm_num)) wjPath.N true) 0)
          (qWeight wjPath.N (ipwG (bernoulliDesign (fun _ : Fin 3 => (1 / 2 : ℝ))
            (fun _ => by norm_num) (fun _ => by norm_num)) wjPath.N true) 2) = 1 / 36 := by
  set D := bernoulliDesign (fun _ : Fin 3 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num)
  have hD : D = prodDesign (fun _ : Fin 3 => coinDesign (1 / 2) (by norm_num) (by norm_num)) :=
    rfl
  have hown : ∀ k, ownProb D k true = 1 / 2 := fun k => by rw [hD, ownProb_prod]; rfl
  have hQ : ∀ i ∈ ({0, 2} : Finset (Fin 3)),
      qWeight wjPath.N (ipwG D wjPath.N true) i = fun z => (1 / 3) * (if z 1 then 1 else 0) := by
    intro i hi
    funext z
    have hf : univ.filter (fun k => i ∈ wjPath.N k) = {1} := by
      fin_cases i <;> simp at hi <;> decide
    have hc : (wjPath.N 1).card = 2 := by decide
    rw [qWeight, hf, Finset.sum_singleton, ipwG, hown, hc]
    cases z 1 <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; rw [Graph.ball_one]; exact Finset.subset_insert _ _
  · rw [Graph.ball_one]; decide
  · decide
  · rw [hQ 0 (by simp), hQ 2 (by simp), FiniteDesign.Cov_eq]
    have hE : ∀ f : Bool → ℝ, D.E (fun z => f (z 1)) = 1 / 2 * f true + 1 / 2 * f false := by
      intro f
      rw [hD, FiniteDesign.E_prod_apply (fun _ : Fin 3 => coinDesign (1 / 2) (by norm_num)
        (by norm_num)) (1 : Fin 3) f, coinDesign_E]; ring
    rw [hE (fun b => 1 / 3 * (if b then 1 else 0) * (1 / 3 * (if b then 1 else 0))),
      hE (fun b => 1 / 3 * (if b then 1 else 0))]
    norm_num

end CovQ

/-! ### The HAC estimator with `K⁺` -/

section HAC

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- The [HAC estimator](goal) `X'KX` for [a kernel](hyp:K) and [unit-level terms](hyp:X). -/
def hacEst (K : Matrix ι ι ℝ) (X : ι → Ω → ℝ) (ω : Ω) : ℝ := quadForm K (fun i => X i ω)

lemma E_quadForm_centered (D : FiniteDesign Ω) (M : Matrix ι ι ℝ) (X : ι → Ω → ℝ) :
    D.E (fun ω => quadForm M (fun i => X i ω - D.E (X i)))
      = ∑ i, ∑ j, M i j * D.Cov (X i) (X j) := by
  unfold quadForm FiniteDesign.Cov
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← FiniteDesign.E_const_mul]
  exact FiniteDesign.E_congr _ fun ω => by ring

/-- [The HAC estimator has expectation `∑_ij K_ij Cov[Xᵢ, X_j] + μ'Kμ`](goal) under [any
design](hyp:D), with `μᵢ = E[Xᵢ]`. -/
theorem E_hacEst (D : FiniteDesign Ω) (K : Matrix ι ι ℝ) (X : ι → Ω → ℝ) :
    D.E (hacEst K X) = ∑ i, ∑ j, K i j * D.Cov (X i) (X j) + quadForm K (fun i => D.E (X i)) := by
  unfold hacEst quadForm
  rw [FiniteDesign.E_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FiniteDesign.Cov_eq, show (fun ω => K i j * X i ω * X j ω)
    = fun ω => K i j * (X i ω * X j ω) from funext fun ω => by ring, FiniteDesign.E_const_mul]
  ring

@[deprecated (since := "2026-12-13")]
alias Var_sum_eq := ExperimentLib.Statistics.DesignBased.Var_sum_eq_sum_Cov

/-- **Theorem 2, finite core.** Under [any design](hyp:D), for [unit-level terms](hyp:X) and
[a kernel](hyp:K) that [is `1` on every correlated pair](hyp:hcov), every [positive
semidefinite](hyp:hKp) `K'` [dominating `K`](hyp:hdiff) gives [a conservative estimator:
`Var[∑ Xᵢ] ≤ E[X'K'X]`](goal). The bias is `∑ (K' − K)_ij Cov_ij + μ'K'μ ≥ 0`. -/
theorem hac_conservative (D : FiniteDesign Ω) (X : ι → Ω → ℝ) (K Kp : Matrix ι ι ℝ)
    (hcov : ∀ i j, D.Cov (X i) (X j) ≠ 0 → K i j = 1) (hKp : Kp.PosSemidef)
    (hdiff : (Kp - K).PosSemidef) :
    D.IsConservativeVarEst (hacEst Kp X) (fun ω => ∑ i, X i ω) := by
  unfold FiniteDesign.IsConservativeVarEst
  rw [E_hacEst, Statistics.DesignBased.Var_sum_eq_sum_Cov]
  have hK : ∑ i, ∑ j, D.Cov (X i) (X j) = ∑ i, ∑ j, K i j * D.Cov (X i) (X j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : D.Cov (X i) (X j) = 0
    · rw [h, mul_zero]
    · rw [hcov i j h, one_mul]
  have hsplit : ∑ i, ∑ j, Kp i j * D.Cov (X i) (X j)
      = ∑ i, ∑ j, K i j * D.Cov (X i) (X j)
        + ∑ i, ∑ j, (Kp - K) i j * D.Cov (X i) (X j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply]; ring
  have h1 : 0 ≤ ∑ i, ∑ j, (Kp - K) i j * D.Cov (X i) (X j) := by
    rw [← E_quadForm_centered]
    exact D.E_nonneg fun ω => quadForm_nonneg hdiff _
  have h2 := quadForm_nonneg hKp (fun i => D.E (X i))
  rw [hK, hsplit]
  linarith

variable [DecidableEq ι]

/-- **Theorem 2 (finite core): the `K⁺` HAC estimator is conservative.** Under [any
design](hyp:D), for [unit-level terms](hyp:X) and [a symmetric kernel](hyp:hK) that [is `1` on
every correlated pair](hyp:hcov), [`Var[∑ Xᵢ] ≤ E[X'K⁺X]`](goal). -/
theorem hacEst_posPart_conservative (D : FiniteDesign Ω) (X : ι → Ω → ℝ) {K : Matrix ι ι ℝ}
    (hK : K.IsHermitian) (hcov : ∀ i j, D.Cov (X i) (X j) ≠ 0 → K i j = 1) :
    D.IsConservativeVarEst (hacEst (posPart hK) X) (fun ω => ∑ i, X i ω) :=
  hac_conservative D X K _ hcov (posPart_posSemidef hK) (posPart_sub_posSemidef hK)

end HAC

/-- The kernel of the anticonservative example, eigenvalues `1` and `1 ± √2`. -/
def hacCexK : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

/-- Unit terms of the anticonservative example: `X = (1, −1 ± 1, 1)` with a fair coin. -/
def hacCexX : Fin 3 → Bool → ℝ := fun i b => ![1, if b then 0 else -2, 1] i

/-- **Without `K⁺` the HAC estimator can be anticonservative.** With a fair coin, `X = (1, −1 ±
1, 1)` and the indefinite kernel `K = [[1,1,0],[1,1,1],[0,1,1]]`, which [is symmetric and `1` on
every correlated pair](goal), [`E[X'KX] = 0 < 1 = Var[∑ Xᵢ]`](goal): the term `μ'Kμ = −1`
outweighs the covariances. -/
theorem hac_plain_anticonservative :
    hacCexK.IsHermitian
      ∧ (∀ i j, (coinDesign (1 / 2) (by norm_num) (by norm_num)).Cov (hacCexX i) (hacCexX j) ≠ 0
          → hacCexK i j = 1)
      ∧ (coinDesign (1 / 2) (by norm_num) (by norm_num)).E (hacEst hacCexK hacCexX) = 0
      ∧ (coinDesign (1 / 2) (by norm_num) (by norm_num)).Var (fun b => ∑ i, hacCexX i b) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; apply h; simp [FiniteDesign.Cov_eq, coinDesign_E, hacCexX])
  · simp [coinDesign_E, hacEst, quadForm, hacCexK, hacCexX, Fin.sum_univ_three]
    norm_num
  · simp [FiniteDesign.Var, coinDesign_E, hacCexX, Fin.sum_univ_three]
    norm_num

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias wj_theorem2_finite := hacEst_posPart_conservative

end ExperimentLib
