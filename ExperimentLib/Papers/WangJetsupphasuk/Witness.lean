/-
Non-vacuity witnesses for Wang & Jetsupphasuk (arXiv:2106.15074v5): concrete designs in which the
hypotheses of the formal results hold together. See `docs/notes/wang-jetsupphasuk-proof-check.md`.

* `witness_ownPastSeq_ipwAMR`: two units over two periods, each treated with probability `1/2` in
  period 1 and `3/4` or `1/4` in period 2 depending on its own period-1 treatment (`ownPastSeq`).
  The kernels read the unit's own past, so there is no feedback; they are positive, and the
  sequential IPW estimator is unbiased for the AMR with the Gram term centered at `∑_h m(h)m(h)'`.
* `witness_diffDesign_E_div_prop`: the confounder-spillover design `diffDesign` is positive, so
  Lemma B.1 holds there even though unit 1's kernel reads unit 0's history.
* `witness_cov_qWeight_far_zero`: on the path `0–1–2–3` with `d = 1` and `Ω_k = N(k)`, units `0` and
  `3` are more than `2d` apart and their IPW outcome weights are uncorrelated.
* `witness_wls`, `witness_msm2_interaction`: a two-unit WLS fit with positive weights and distinct
  cells, and the two-period MSM fitting a pure interaction.
* `witness_hacEst_conservative`: three fair coins with terms `X₀ = Z₀`, `X₁ = Z₀ + Z₁ + Z₂`,
  `X₂ = Z₂` and the indefinite kernel `hacCexK` (eigenvalues `1`, `1 ± √2`), which is `1` on every
  correlated pair; the `K⁺` HAC estimator is conservative.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasukSeq
public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasukHAC
public import ExperimentLib.Papers.WangJetsupphasuk.Estimation

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace WangJetsupphasukWitness

/-! ### Proposition 1 and the Theorem 1 centering -/

/-- The treatment probability of `ownPastSeq` in [period `t`](hyp:t) given [the unit's own
period-1 treatment](hyp:x): `1/2` in period 1, then `3/4` or `1/4`. -/
noncomputable def opq (t : Fin 2) (x : Bool) : ℝ :=
  if t = 0 then 1 / 2 else if x then 3 / 4 else 1 / 4

/-- [An own-past sequential design](goal) for [any units](hyp:U) over two periods: each unit is
treated with probability `1/2` in period 1 and `3/4` or `1/4` in period 2, depending on its own
period-1 treatment. -/
noncomputable def ownPastSeq (U : Type*) [Fintype U] [DecidableEq U] : SeqDesign U 2 where
  κ k t ω b := if b then opq t (ω k 0) else 1 - opq t (ω k 0)
  nonneg k t ω b := by unfold opq; split_ifs <;> norm_num
  sum_one k t ω := by simp only [if_true, Bool.false_eq_true, if_false]; ring
  adapted k t ω ω' h := by
    funext b
    fin_cases t
    · simp [opq]
    · rw [h k 0 (by decide)]

/-- [`ownPastSeq` reads only each unit's own past](goal). -/
theorem ownPastSeq_ownPast (U : Type*) [Fintype U] [DecidableEq U] :
    (ownPastSeq U).OwnPast := fun k t ω ω' h => by
  funext b
  simp only [ownPastSeq, h]

/-- [`ownPastSeq` is positive](goal). -/
theorem ownPastSeq_positive (U : Type*) [Fintype U] [DecidableEq U] :
    (ownPastSeq U).Positive := fun k t ω b => by
  simp only [ownPastSeq, opq]
  cases b <;> split_ifs <;> norm_num

/-- **Non-vacuity of Proposition 1 and the Theorem 1 centering.** For two units over two periods
under `ownPastSeq`: [the period-2 kernel depends on the unit's past (`3/4` against `1/4`), the
kernels read only the unit's own past and are positive, there is no feedback, the sequential IPW
estimator is unbiased for the AMR at every history, and the expected Gram matrix is
`∑_h m(h)m(h)'`](goal), for [every proximity structure](hyp:Ω) and [every outcome
schedule](hyp:y), interference included. -/
theorem witness_ownPastSeq_ipwAMR (Ω : Fin 2 → Finset (Fin 2)) (y : Fin 2 →
    (Fin 2 → Fin 2 → Bool) → ℝ) :
    (ownPastSeq (Fin 2)).κ 0 1 (fun _ _ => true) true = 3 / 4
      ∧ (ownPastSeq (Fin 2)).κ 0 1 (fun _ _ => false) true = 1 / 4
      ∧ (ownPastSeq (Fin 2)).OwnPast ∧ (ownPastSeq (Fin 2)).Positive
      ∧ (∀ j, (ownPastSeq (Fin 2)).NoFeedback j)
      ∧ (∀ a, (ownPastSeq (Fin 2)).design.E ((ownPastSeq (Fin 2)).ipwAMRseq Ω y a)
          = amr (ownPastSeq (Fin 2)).design y Ω a)
      ∧ (∀ P P' : Finset (Fin 2), (ownPastSeq (Fin 2)).design.E (fun ω =>
          (1 / (Fintype.card (Fin 2) : ℝ)) * ∑ j, SeqDesign.msmReg P (ω j)
            * SeqDesign.msmReg P' (ω j) / (ownPastSeq (Fin 2)).prop j (ω j) ω)
          = ∑ h, SeqDesign.msmReg P h * SeqDesign.msmReg P' h) := by
  have hnf : ∀ j, (ownPastSeq (Fin 2)).NoFeedback j :=
    (ownPastSeq (Fin 2)).noFeedback_of_ownPast (ownPastSeq_ownPast _)
  refine ⟨by norm_num [ownPastSeq, opq], by norm_num [ownPastSeq, opq], ownPastSeq_ownPast _,
    ownPastSeq_positive _, hnf, fun a => ?_, fun P P' => ?_⟩
  · exact (ownPastSeq (Fin 2)).E_ipwAMRseq_eq_amr hnf a
      (fun j t ω => ownPastSeq_positive _ j t ω _) Ω y
  · exact (ownPastSeq (Fin 2)).E_gram_seq (ownPastSeq_positive _) P P'

/-! ### Lemma B.1 -/

/-- **Non-vacuity of Lemma B.1 with feedback.** [The confounder-spillover design is positive, and
Lemma B.1 holds in it](goal) for [every function of the two histories](hyp:g). -/
theorem witness_diffDesign_E_div_prop (g : (Fin 2 → Bool) → (Fin 2 → Bool) → ℝ) :
    diffDesign.Positive
      ∧ diffDesign.design.E (fun ω => g (ω 0) (ω 1)
          / (diffDesign.prop 0 (ω 0) ω * diffDesign.prop 1 (ω 1) ω)) = ∑ h, ∑ h', g h h' := by
  have hpos : diffDesign.Positive := by
    intro k t ω b
    simp only [diffDesign]
    split_ifs <;> norm_num
  exact ⟨hpos, diffDesign.E_div_prop_mul_prop_seq (by decide) hpos g⟩

/-! ### Lemma B.2 -/

/-- The path `0–1–2–3`. -/
def wjPath4 : Graph (Fin 4) where
  N i := Finset.univ.filter fun j => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  symm i j := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  irrefl i := by simp

/-- The four-unit Bernoulli(1/2) design. -/
noncomputable def coin4 : FiniteDesign (Fin 4 → Bool) :=
  prodDesign (fun _ : Fin 4 => coinDesign (1 / 2) (by norm_num) (by norm_num))

/-- **Non-vacuity of the covariance step of Lemma B.2.** On the path `0–1–2–3` with `d = 1`
and proximity sets `Ω_k = N(k)`: [every proximity set lies within one hop of its source, units
`0` and `3` are more than `2d = 2` hops apart, and their IPW outcome weights for `a = 1` are
uncorrelated under Bernoulli(1/2)](goal). -/
theorem witness_cov_qWeight_far_zero :
    (∀ k, wjPath4.N k ⊆ wjPath4.ball 1 k) ∧ (3 : Fin 4) ∉ wjPath4.ball (2 * 1) 0
      ∧ coin4.Cov (qWeight wjPath4.N (ipwG coin4 wjPath4.N true) 0)
          (qWeight wjPath4.N (ipwG coin4 wjPath4.N true) 3) = 0 := by
  have hΩ : ∀ k, wjPath4.N k ⊆ wjPath4.ball 1 k := fun k => by
    rw [Graph.ball_one]; exact Finset.subset_insert _ _
  have hfar : (3 : Fin 4) ∉ wjPath4.ball (2 * 1) 0 := by decide
  exact ⟨hΩ, hfar, wj_cov_Q_zero wjPath4 1 wjPath4.N hΩ _ _ hfar⟩

/-! ### Eq. (8) and Table 1 -/

/-- **Non-vacuity of `wls_saturated`.** Two units with [positive weights `(2, 3)`, responses
`(5, 7)` and histories `∅` (never treated) and `{0}` (treated in the single period): the
weighted cell means are `5` and `7`, and the saturated fit attains them and minimizes the WLS
objective](goal). -/
theorem witness_wls :
    (∀ j, (0 : ℝ) ≤ ![2, 3] j)
      ∧ cellMean ![(2 : ℝ), 3] ![5, 7] ![(∅ : Finset (Fin 1)), {0}] ∅ = 5
      ∧ cellMean ![(2 : ℝ), 3] ![5, 7] ![(∅ : Finset (Fin 1)), {0}] {0} = 7
      ∧ ∀ β : Finset (Fin 1) → ℝ, ∃ βhat, msmEval βhat = cellMean ![(2 : ℝ), 3] ![5, 7]
            ![(∅ : Finset (Fin 1)), {0}]
          ∧ wlsObj ![(2 : ℝ), 3] ![5, 7] ![(∅ : Finset (Fin 1)), {0}] (msmEval βhat)
            ≤ wlsObj ![(2 : ℝ), 3] ![5, 7] ![(∅ : Finset (Fin 1)), {0}] (msmEval β) := by
  have hw : ∀ j, (0 : ℝ) ≤ ![2, 3] j := fun j => by fin_cases j <;> norm_num
  refine ⟨hw, ?_, ?_, fun β => wls_saturated _ _ hw _ β⟩ <;>
    simp [cellMean, cellW, Finset.sum_filter, Fin.sum_univ_two,
      (Finset.singleton_ne_empty (0 : Fin 1)).symm] <;> norm_num

/-- **Non-vacuity of Table 1.** [The two-period MSM with `β = (0, 0, 0, 1)` fits the pure
interaction `μ(a¹, a²) = a¹a²`](goal), as Table 1 predicts (`β₃ = μ₁₁ − μ₁₀ − μ₀₁ + μ₀₀ = 1`). -/
theorem witness_msm2_interaction :
    ∀ a1 a2 : Bool, msm2 ![0, 0, 0, 1] a1 a2 = if a1 && a2 then 1 else 0 := by
  intro a1 a2; cases a1 <;> cases a2 <;> simp [msm2]

/-! ### Theorem 2 -/

/-- The three-unit Bernoulli(1/2) design. -/
noncomputable def coin3 : FiniteDesign (Fin 3 → Bool) :=
  prodDesign (fun _ : Fin 3 => coinDesign (1 / 2) (by norm_num) (by norm_num))

/-- Unit terms `X₀ = Z₀`, `X₁ = Z₀ + Z₁ + Z₂`, `X₂ = Z₂`: `X₁` is correlated with both ends, the
ends are independent. -/
def X3 (i : Fin 3) (z : Fin 3 → Bool) : ℝ :=
  if i = 1 then (if z 0 then 1 else 0) + (if z 1 then 1 else 0) + (if z 2 then 1 else 0)
  else if z i then 1 else 0

/-- [`hacCexK` is symmetric](goal). -/
theorem hacCexK_isHermitian : hacCexK.IsHermitian := hac_plain_anticonservative.1

/-- **Non-vacuity of Theorem 2 (finite core).** With three independent fair coins and terms
`X₀ = Z₀`, `X₁ = Z₀ + Z₁ + Z₂`, `X₂ = Z₂`: [the indefinite kernel `hacCexK` is symmetric and
`1` on every correlated pair, and the `K⁺` HAC estimator is conservative for
`Var[∑ Xᵢ]`](goal). -/
theorem witness_hacEst_conservative :
    hacCexK.IsHermitian
      ∧ (∀ i j, coin3.Cov (X3 i) (X3 j) ≠ 0 → hacCexK i j = 1)
      ∧ coin3.IsConservativeVarEst (hacEst (posPart hacCexK_isHermitian) X3)
          (fun z => ∑ i, X3 i z) := by
  have h02 : coin3.Cov (X3 0) (X3 2) = 0 :=
    FiniteDesign.Cov_prod_disjoint_zero _ {0} {2} (by decide) _ _
      (fun w w' hw => by simp [X3, hw 0 (Finset.mem_singleton_self _)])
      (fun w w' hw => by simp [X3, hw 2 (Finset.mem_singleton_self _)])
  have h20 : coin3.Cov (X3 2) (X3 0) = 0 := by rw [FiniteDesign.Cov_comm]; exact h02
  have hcov : ∀ i j, coin3.Cov (X3 i) (X3 j) ≠ 0 → hacCexK i j = 1 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; exact h h02)
      | (exfalso; exact h h20)
  exact ⟨hacCexK_isHermitian, hcov, hacEst_posPart_conservative coin3 X3 hacCexK_isHermitian hcov⟩

end WangJetsupphasukWitness
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangJetsupphasukWitness

@[deprecated (since := "2026-12-13")] alias witness_prop1 := witness_ownPastSeq_ipwAMR
@[deprecated (since := "2026-12-13")] alias witness_lemma1_feedback := witness_diffDesign_E_div_prop
@[deprecated (since := "2026-12-13")] alias witness_lemmaB2 := witness_cov_qWeight_far_zero
@[deprecated (since := "2026-12-13")] alias witness_table1 := witness_msm2_interaction
@[deprecated (since := "2026-12-13")] alias witness_thm2 := witness_hacEst_conservative

end ExperimentLib.WangJetsupphasukWitness
