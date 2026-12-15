/-
M29: arXiv:2505.20780, "Causal inference with dyadic data in randomized experiments" (v2; v1's
appendix contains the supplement with the proofs). See `docs/notes/dyadic-proof-check.md`.

The general facts are in `Dyadic.lean` (estimators and expectations), `DyadicWeights.lean`
(unit-level weights in any design) and `DyadicVariance.lean` (the exact variance and the plug-in
estimators).

* **Theorem 1(i)** (received-only and sent-only contrasts are never unbiased for all outcomes):
  `not_exists_recvHT_sentHT_unbiased` under independent assignment with at least two units. As
  printed, for every design with positive treatment probabilities, it has an exception: the design
  that treats everyone or no one (`recvHT_sentHT_unbiased_oneArm`), and no other
  (`recvHT_exists_weights_iff`).
* **Theorem 1(ii)** (the contrast on `received + sent` is unbiased for all outcomes iff
  `p_i = a_i = b_i = 1/2`): true under independent assignment with at least three units,
  `sumHT_unbiased_iff_half`. With two units there are other solutions: `sumHT_unbiased_iff_two`,
  `exists_sumHT_unbiased_two_ne_half` (`p = (0.3, 0.7)`, `a = b = 0.42`). Without independence both
  directions fail: `sumHT_unbiased_iff_fails_crUnits` (complete randomization of half the units).
* **Theorem 2(i)** (unbiasedness of the pair estimator): `E_pairHTb_eq_tauP`,
  `E_pairHT_crUnits_eq_tauP`. With unit outcomes (Discussion): `lm_mixHT`.
* **Section 4.** The variance display `lm_variance`. Theorem 5's bias is exact at every `n`:
  `E_varHat_sub_var_eq`. Theorem 6 in expectation at every `n`, with the paper's degrees:
  `var_pairHTb_le_E_varHatAdj`. The plug-in maximum degree: `lm_dHat_ge`.
* **Witnesses.** The unadjusted estimator can have expectation 0 with variance `1/4`
  (`varHat_anticonservative_witness`) and can be negative (`varHat_negative_witness`). v1's
  supplement bounds the excess of the adjusted estimator below by `n⁻² ∑_{i≠j} T_ij²`; the right
  constant is one half (`supplement_lower_bound_counterexample`).
-/
module

public import ExperimentLib.Core.Dyadic.DyadicWeights
public import ExperimentLib.Core.Dyadic.DyadicVariance
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Theorem 1: unit-level weights -/

section Theorem1

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)

include hp0 hp1 in
lemma cell_bd_mixed_ne {i j : U} (hij : i ≠ j) : cell (bd p hp0 hp1) i j true false ≠ 0 := by
  rw [cell_bernoulli p _ _ hij]
  simp only [coinW, if_true, Bool.false_eq_true, if_false]
  exact mul_ne_zero (hp0 i).ne' (by linarith [hp1 j])

/-- **Theorem 1(i) under independent assignment.** With [at least two units](hyp:h2) and [treatment
probabilities in `(0, 1)`](hyp:hp0,hp1), [no weights make the received-only contrast, or the
sent-only contrast, unbiased for every pair outcome](goal). -/
theorem not_exists_recvHT_sentHT_unbiased (h2 : 1 < Fintype.card U) :
    (¬ ∃ a b : U → ℝ, ∀ Y : PairOut U, (bd p hp0 hp1).E (recvHT a b Y) = tauP Y)
    ∧ ¬ ∃ a b : U → ℝ, ∀ Y : PairOut U, (bd p hp0 hp1).E (sentHT a b Y) = tauP Y := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card h2
  have hpos : ∀ i, 0 < marg (bd p hp0 hp1) i ∧ marg (bd p hp0 hp1) i < 1 := fun i => by
    rw [marg_bernoulli]; exact ⟨hp0 i, hp1 i⟩
  rw [recvHT_exists_weights_iff _ hpos, sentHT_exists_weights_iff _ hpos]
  exact ⟨fun h => cell_bd_mixed_ne p hp0 hp1 hij (h i j hij),
    fun h => cell_bd_mixed_ne p hp0 hp1 hij (h i j hij)⟩

/-- **Theorem 1(ii), for at least three units.** Under independent assignment with [probabilities in
`(0, 1)`](hyp:hp0,hp1) and [three or more units](hyp:h3), the contrast on `received + sent` with any
weights is unbiased for every pair outcome [iff `p_i = a_i = b_i = 1/2` for every unit](goal). -/
theorem sumHT_unbiased_iff_half (h3 : 2 < Fintype.card U) (a b : U → ℝ) :
    (∀ Y : PairOut U, (bd p hp0 hp1).E (sumHT a b Y) = tauP Y)
      ↔ ∀ i, p i = 1 / 2 ∧ a i = 1 / 2 ∧ b i = 1 / 2 := by
  rw [sumHT_unbiased_iff_of_mixed _ a b h3 fun i j hij => cell_bd_mixed_ne p hp0 hp1 hij]
  constructor
  · rintro ⟨c, hc, hm, htt⟩
    have hp : ∀ i, p i = 1 / 2 := fun i => by rw [← hm i, marg_bernoulli]
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
    have h := htt i j hij
    rw [cell_bernoulli p _ _ hij, hp i, hp j] at h
    simp only [coinW, if_true] at h
    have hc2 : c = 1 / 2 := by linarith
    exact fun k => ⟨hp k, (hc k).1.trans hc2, (hc k).2.trans hc2⟩
  · intro h
    refine ⟨1 / 2, fun i => ⟨(h i).2.1, (h i).2.2⟩, fun i => ?_, fun i j hij => ?_⟩
    · rw [marg_bernoulli]; exact (h i).1
    · rw [cell_bernoulli p _ _ hij, (h i).1, (h j).1]
      simp only [coinW, if_true]
      norm_num

end Theorem1

/-- **Theorem 1(ii) with two units.** Under independent assignment with [probabilities in
`(0, 1)`](hyp:hp0,hp1) the contrast on `received + sent` is unbiased for every pair outcome [iff
`p₁ + p₂ = 1`, each unit's treated weight is the other's control weight, and
`1/a₁ + 1/a₂ = 1/(p₁ p₂)`](goal): a two-parameter family, not a single point. -/
theorem sumHT_unbiased_iff_two (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (a b : Fin 2 → ℝ) :
    (∀ Y : PairOut (Fin 2), (bd p hp0 hp1).E (sumHT a b Y) = tauP Y)
      ↔ p 0 + p 1 = 1 ∧ a 0 = b 1 ∧ a 1 = b 0 ∧ 1 / a 0 + 1 / a 1 = 1 / (p 0 * p 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e0 := hp0 0
  have e1 := hp0 1
  have f0 : 0 < 1 - p 0 := by linarith [hp1 0]
  have f1 : 0 < 1 - p 1 := by linarith [hp1 1]
  rw [sumHT_unbiased_iff]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := h 0 1 h01
    simp only [cell_bernoulli p _ _ h01, coinW, if_true, Bool.false_eq_true, if_false]
      at h1 h2 h3 h4
    have ha : a 0 = b 1 := by
      have := (mul_eq_zero.mp h2).resolve_left (mul_pos e0 f1).ne'
      exact inv_injective (by rw [← one_div, ← one_div]; linarith)
    have hb : a 1 = b 0 := by
      have := (mul_eq_zero.mp h3).resolve_left (mul_pos f0 e1).ne'
      exact inv_injective (by rw [← one_div, ← one_div]; linarith)
    rw [← ha, ← hb, add_comm (1 / a 1)] at h4
    have hne : (1 / a 0 + 1 / a 1 : ℝ) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
    have hp : p 0 * p 1 = (1 - p 0) * (1 - p 1) := mul_right_cancel₀ hne (h1.trans h4.symm)
    refine ⟨by linarith, ha, hb, ?_⟩
    rw [eq_div_iff (mul_pos e0 e1).ne', mul_comm]
    exact h1
  · rintro ⟨hp, ha, hb, hs⟩ i j hij
    have hpp : p 0 * p 1 * (1 / a 0 + 1 / a 1) = 1 := by
      rw [hs]; exact mul_one_div_cancel (mul_pos e0 e1).ne'
    have q0 : 1 - p 0 = p 1 := by linarith
    have q1 : 1 - p 1 = p 0 := by linarith
    rw [cell_bernoulli p _ _ hij, cell_bernoulli p _ _ hij, cell_bernoulli p _ _ hij,
      cell_bernoulli p _ _ hij]
    simp only [coinW, if_true, Bool.false_eq_true, if_false]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, ← ha, ← hb, q0, q1, sub_self, mul_zero, true_and]
      exact ⟨hpp, by linarith⟩
    · simp only [Fin.zero_eta, Fin.mk_one, ← ha, ← hb, q0, q1, sub_self, mul_zero, true_and]
      exact ⟨by linarith, by linarith⟩
    · exact absurd rfl hij

/-- **Counterexample to Theorem 1(ii) at `n = 2`.** [With `p = (3/10, 7/10)` and all weights
`21/50`](goal), the contrast on `received + sent` is unbiased for every pair outcome, and
`p₁ ≠ 1/2`. -/
theorem exists_sumHT_unbiased_two_ne_half :
    ∃ (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1),
      (∀ Y : PairOut (Fin 2),
        (bd p hp0 hp1).E (sumHT (fun _ => 21 / 50) (fun _ => 21 / 50) Y) = tauP Y)
      ∧ p 0 ≠ 1 / 2 := by
  refine ⟨fun i => if i = 0 then 3 / 10 else 7 / 10, fun i => by dsimp only; split_ifs <;> norm_num,
    fun i => by dsimp only; split_ifs <;> norm_num, ?_, by norm_num⟩
  rw [sumHT_unbiased_iff_two]
  norm_num

/-- **Theorem 1(ii) needs independent assignment.** Complete randomization of half of `n = 2m ≥ 4`
units treats every unit with probability `1/2`. With weights `1/2` [the mean is
`τ (n − 2)/(n − 1)`](goal), so "if" fails; with weights `(n − 2)/(2(n − 1))` [the estimator is
unbiased for every pair outcome](goal), so "only if" fails too. -/
theorem sumHT_unbiased_iff_fails_crUnits (m : ℕ) (hU : Fintype.card U = 2 * m) (h2 : 2 ≤ m)
    (Y : PairOut U) :
    (∀ i, marg (crUnits (U := U) m (by omega)) i = 1 / 2)
    ∧ (crUnits (U := U) m (by omega)).E (sumHT (fun _ => 1 / 2) (fun _ => 1 / 2) Y)
        = ((Fintype.card U : ℝ) - 2) / ((Fintype.card U : ℝ) - 1) * tauP Y
    ∧ (crUnits (U := U) m (by omega)).E
        (sumHT (fun _ => ((Fintype.card U : ℝ) - 2) / (2 * ((Fintype.card U : ℝ) - 1)))
          (fun _ => ((Fintype.card U : ℝ) - 2) / (2 * ((Fintype.card U : ℝ) - 1))) Y) = tauP Y :=
  ⟨crHalf_marg m hU h2, E_sumHT_half_completeRandomization m hU h2 Y,
    completeRandomization_unbiased m hU h2 Y⟩

/-- [Everyone is treated with probability `p`, no one otherwise](goal). -/
noncomputable def oneArm (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FiniteDesign (U → Bool) :=
  (coinDesign p h0 h1).map fun b _ => b

/-- **The exception to Theorem 1(i).** In the design that treats everyone or no one, which satisfies
the paper's positivity assumption, [the received-only and the sent-only contrast with `a_i = p`,
`b_i = 1 − p` are unbiased for every pair outcome](goal). -/
theorem recvHT_sentHT_unbiased_oneArm (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    (∀ i : U, marg (oneArm p h0.le h1.le) i = p)
    ∧ ∀ Y : PairOut U,
      (oneArm p h0.le h1.le).E (recvHT (fun _ => p) (fun _ => 1 - p) Y) = tauP Y
      ∧ (oneArm p h0.le h1.le).E (sentHT (fun _ => p) (fun _ => 1 - p) Y) = tauP Y := by
  have hcell : ∀ i j : U, ∀ s t, cell (oneArm p h0.le h1.le) i j s t
      = if s = t then (if s then p else 1 - p) else 0 := by
    intro i j s t
    unfold cell oneArm
    rw [FiniteDesign.E_map, coinDesign_E]
    cases s <;> cases t <;> simp
  have e0 := h0.ne'
  have e1 : 1 - p ≠ 0 := by linarith
  refine ⟨fun i => ?_, fun Y => ⟨(recvHT_unbiased_iff _ _ _).mpr (fun i j _ => ?_) Y,
    (sentHT_unbiased_iff _ _ _).mpr (fun i j _ => ?_) Y⟩⟩
  · rw [marg_eq_cell _ i i, hcell, hcell]; simp
  · simp only [hcell]
    simp [e0, e1]
  · simp only [hcell]
    simp [e0, e1]

/-! ### Theorem 2(i): unbiasedness of the pair estimator -/

/-- **Theorem 2(i), independent assignment**, with [any probabilities in `(0, 1)`](hyp:hp0,hp1). -/
theorem E_pairHTb_eq_tauP (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (Y : PairOut U) :
    (bd p hp0 hp1).E (pairHTb p Y) = tauP Y := E_pairHT_bernoulli p hp0 hp1 Y

/-- **Theorem 2(i), complete randomization** of `m` of `n` units, with [at least two
treated](hyp:h2) and [at least two control units](hyp:h2'): `p_ij = m(m − 1)/(n(n − 1))` and
`q_ij = (n − m)(n − m − 1)/(n(n − 1))`. -/
theorem E_pairHT_crUnits_eq_tauP (m : ℕ) (hm : m ≤ Fintype.card U) (h2 : 2 ≤ m)
    (h2' : m + 2 ≤ Fintype.card U) (Y : PairOut U) :
    (crUnits (U := U) m hm).E (pairHT
        (fun _ _ => (m : ℝ) * ((m : ℝ) - 1) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)))
        (fun _ _ => ((Fintype.card U : ℝ) - m) * ((Fintype.card U : ℝ) - m - 1)
          / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1))) Y) = tauP Y := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have hn2 : (m : ℝ) + 2 ≤ Fintype.card U := by exact_mod_cast h2'
  have e1 : (Fintype.card U : ℝ) ≠ 0 := by linarith
  have e2 : (Fintype.card U : ℝ) - 1 ≠ 0 := by linarith
  have hd : (0 : ℝ) < (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  refine E_pairHT _ _ _ (fun i j hij => cell_crUnits m hm hij) (fun i j hij => ?_)
    (fun i j _ => (div_pos (mul_pos (by linarith) (by linarith)) hd).ne')
    (fun i j _ => (div_pos (mul_pos (by linarith) (by linarith)) hd).ne') Y
  have h1 := marg_eq_cell (crUnits (U := U) m hm) i j
  have h3 := marg_eq_cell' (crUnits (U := U) m hm) i j
  have h4 := cell_sum (crUnits (U := U) m hm) i j
  have h5 := cell_crUnits m hm hij
  rw [marg_crUnits] at h1 h3
  have h6 : cell (crUnits (U := U) m hm) i j false false
      = 1 - 2 * ((m : ℝ) / Fintype.card U) + cell (crUnits (U := U) m hm) i j true true := by
    linarith
  rw [h6, h5]
  field_simp
  ring

/-- **The mixed estimator of the Discussion**: with unit outcomes `Y_ii(z_i)` next to the pair
outcomes, [the pair estimator plus the unit Horvitz–Thompson contrast is unbiased for the total
effect](goal). -/
theorem lm_mixHT (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)
    (s : U → Bool → ℝ) :
    (bd p hp0 hp1).E
        (fun z => pairHTb p Y z + contrast p (fun i => 1 - p i) (fun i z => s i (z i)) z)
      = tauP Y + (1 / (Fintype.card U : ℝ)) * ∑ i, (s i true - s i false) := by
  rw [FiniteDesign.E_add]
  have h1 := E_pairHT_bernoulli p hp0 hp1 Y
  have h2 := E_contrast_own p hp0 hp1 s
  exact congrArg₂ (· + ·) h1 h2

/-! ### Section 4: variance -/

section Variance

variable (p : U → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (Y : PairOut U)

/-- **Equation (6)**: the exact variance of the pair estimator, for any probabilities in `(0, 1)`.
The paper's last product is read inside the sum over `k`. -/
theorem lm_variance : (bd p hp0 hp1).Var (pairHTb p Y) = sigma2 p Y := var_pairHTb p hp0 hp1 Y

/-- **Theorem 5 without the asymptotics**: [the bias display is the exact bias of `σ̂²` at every
`n`](goal), in the paper's notation `T_ij = τ_ij + τ_ji`. -/
theorem E_varHat_sub_var_eq :
    (bd p hp0 hp1).E (varHat p Y) - (bd p hp0 hp1).Var (pairHTb p Y)
      = (1 / (Fintype.card U : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i,
        ((pairTau Y i j + pairTau Y j i) ^ 2 / 2
          + ∑ k ∈ (univ.erase i).erase j,
              (pairTau Y i j + pairTau Y j i) * (pairTau Y i k + pairTau Y k i)) := by
  rw [bias_varHat]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pairT_eq]
  ring

open scoped Classical in
/-- The [paper's counterfactual degree](goal) `|N_i(b)|`: partners `j` with `Y_ij(b,b) ≠ 0` or
`Y_ji(b,b) ≠ 0` (with zero as the code for no interaction). -/
noncomputable def nbrD (Y : PairOut U) (i : U) (b : Bool) : ℕ :=
  ((univ.erase i).filter fun j => Y i j b b ≠ 0 ∨ Y j i b b ≠ 0).card

omit [DecidableEq U] in
/-- The symmetrized outcome vanishes when both directed outcomes do. -/
lemma degS_le_nbrD [DecidableEq U] (i : U) (b : Bool) : degS Y i b ≤ nbrD Y i b := by
  classical
  unfold degS nbrD
  refine Finset.card_le_card fun j hj => ?_
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  by_contra h
  push Not at h
  exact hj.2 (by rw [pairS, h.1, h.2, add_zero])

/-- **Theorem 6 in expectation, at every `n`.** If [`Δ` is at least every counterfactual degree,
`Δ ≥ max_b d_∞(b)`](hyp:hΔ), then [`Var(τ̂_HT) ≤ E σ̂²(Δ)`](goal). No boundedness or balance
condition is needed. -/
theorem var_pairHTb_le_E_varHatAdj [Nonempty U] (Δ : ℝ) (hΔ : ∀ i b, (nbrD Y i b : ℝ) ≤ Δ) :
    (bd p hp0 hp1).Var (pairHTb p Y) ≤ (bd p hp0 hp1).E (varHatAdj p Δ Y) :=
  varHatAdj_conservative_max p hp0 hp1 Y Δ
    (fun i => le_trans (by exact_mod_cast degS_le_nbrD Y i true) (hΔ i true))
    (fun i => le_trans (by exact_mod_cast degS_le_nbrD Y i false) (hΔ i false))

open scoped Classical in
/-- The [inverse-probability-weighted degree of unit `i`](goal): observed interacting partners in
the same arm, over the probability of seeing them. -/
noncomputable def degHat (p : U → ℝ) (Y : PairOut U) (i : U) (z : U → Bool) : ℝ :=
  ∑ j ∈ univ.erase i, (if Y i j (z i) (z j) ≠ 0 ∨ Y j i (z j) (z i) ≠ 0 then 1 else 0)
    * (bothT i j z / (p i * p j) + bothC i j z / ((1 - p i) * (1 - p j)))

/-- The [plug-in maximum degree](goal) `d̂_∞ = max_i` of the weighted degrees. -/
noncomputable def dHat [Nonempty U] (p : U → ℝ) (Y : PairOut U) (z : U → Bool) : ℝ :=
  univ.sup' univ_nonempty fun i => degHat p Y i z

/-- Each weighted degree is unbiased for [the sum of the unit's two counterfactual degrees](goal).
-/
lemma E_degHat (i : U) :
    (bd p hp0 hp1).E (degHat p Y i) = (nbrD Y i true : ℝ) + (nbrD Y i false : ℝ) := by
  classical
  unfold degHat nbrD
  rw [FiniteDesign.E_sum, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  have hpt : ∀ z : U → Bool, (if Y i j (z i) (z j) ≠ 0 ∨ Y j i (z j) (z i) ≠ 0 then (1 : ℝ) else 0)
        * (bothT i j z / (p i * p j) + bothC i j z / ((1 - p i) * (1 - p j)))
      = (if Y i j true true ≠ 0 ∨ Y j i true true ≠ 0 then 1 else 0) / (p i * p j) * bothT i j z
        + (if Y i j false false ≠ 0 ∨ Y j i false false ≠ 0 then 1 else 0)
            / ((1 - p i) * (1 - p j)) * bothC i j z := by
    intro z
    unfold bothT bothC treatInd
    cases z i <;> cases z j <;> simp <;> split_ifs <;> simp
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul]
  rw [show (bd p hp0 hp1).E (fun z => bothT i j z) = p i * p j from E_bothT p hp0 hp1 hij,
    show (bd p hp0 hp1).E (fun z => bothC i j z) = (1 - p i) * (1 - p j) from E_bothC p hp0 hp1 hij,
    div_mul_cancel₀ _ (mul_pos (hp0 i) (hp0 j)).ne',
    div_mul_cancel₀ _ (mul_pos (by linarith [hp1 i]) (by linarith [hp1 j])).ne']

/-- **The plug-in maximum degree is large enough in expectation**: [`E d̂_∞ ≥ |N_i(1)| + |N_i(0)|`
for every unit](goal), hence at least the larger maximum counterfactual degree. -/
theorem lm_dHat_ge [Nonempty U] (i : U) :
    (nbrD Y i true : ℝ) + (nbrD Y i false : ℝ) ≤ (bd p hp0 hp1).E (dHat p Y) := by
  rw [← E_degHat p hp0 hp1 Y i, ← sub_nonneg, ← FiniteDesign.E_sub]
  refine FiniteDesign.E_nonneg _ fun z => sub_nonneg.mpr ?_
  exact Finset.le_sup' (fun i => degHat p Y i z) (Finset.mem_univ i)

end Variance

/-! ### Witnesses on a ring of four units -/

/-- [Four units on a ring](goal): the pair `(i, i + 1)` has outcome [`s₁ i` when both are treated
and `s₀ i` when both are in control](hyp:s₁,s₀); all other outcomes are zero. So
`S_{i,i+1}(1) = s₁ i`, `S_{i,i+1}(0) = s₀ i`. -/
def ringPair (s₁ s₀ : Fin 4 → ℝ) : PairOut (Fin 4) := fun i j s t =>
  if j = i + 1 then (if s = t then (if s then s₁ i else s₀ i) else 0) else 0

lemma pairS_ring (s₁ s₀ : Fin 4 → ℝ) (i j : Fin 4) (b : Bool) :
    pairS (ringPair s₁ s₀) i j b
      = (if j = i + 1 then (if b then s₁ i else s₀ i) else 0)
        + if i = j + 1 then (if b then s₁ j else s₀ j) else 0 := by
  simp [pairS, ringPair]

/-- The successor map of the ring. -/
lemma ring_succ : (0 : Fin 4) + 1 = 1 ∧ (1 : Fin 4) + 1 = 2 ∧ (2 : Fin 4) + 1 = 3
    ∧ (3 : Fin 4) + 1 = 0 := by decide

/-- The four units of the ring are distinct. -/
lemma ring_ne : (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 0
    ∧ (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 3
    ∧ (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 := by decide

/-- The [design](goal) of four independent fair coins. -/
noncomputable abbrev coins4 : FiniteDesign (Fin 4 → Bool) :=
  bd (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)

/-- [Alternating signs when treated, nothing in control](goal): `S_{i,i+1}(1) = (−1)^i`. -/
noncomputable def altRing : PairOut (Fin 4) :=
  ringPair (fun i => if i = 0 ∨ i = 2 then 1 else -1) (fun _ => 0)

/-- **The unadjusted estimator can be far too small**: on the ring with alternating signs, [the
variance is `1/4`](goal) and [`E σ̂² = 0`](goal). (The paper says `σ̂²` is not guaranteed to be
conservative; this is a case.)
-/
theorem varHat_anticonservative_witness :
    coins4.Var (pairHTb (fun _ => 1 / 2) altRing) = 1 / 4
    ∧ coins4.E (varHat (fun _ => 1 / 2) altRing) = 0 := by
  have hV : coins4.Var (pairHTb (fun _ => 1 / 2) altRing) = 1 / 4 := by
    rw [var_pairHTb_hoeffding]
    simp only [mainCoef, prodCoef, altRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four,
      ring_succ, ring_ne, if_true, if_false, true_or, or_true, or_self]
    norm_num
  refine ⟨hV, ?_⟩
  have h := bias_varHat_total (fun _ : Fin 4 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun _ => by norm_num) altRing
  rw [hV] at h
  have hb : (1 / (Fintype.card (Fin 4) : ℝ) ^ 2)
      * ∑ i, ((∑ j ∈ univ.erase i, pairT altRing i j) ^ 2
          - 1 / 2 * ∑ j ∈ univ.erase i, pairT altRing i j ^ 2) = -1 / 4 := by
    simp only [pairT, altRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four,
      ring_succ, ring_ne, if_true, if_false, true_or, or_true, or_self]
    norm_num
  rw [hb] at h
  linarith

/-- **The unadjusted estimate can be negative**: on the same ring, [`σ̂² = −4` when everyone is
treated](goal), so its square root is not a standard error. -/
theorem varHat_negative_witness : varHat (fun _ => 1 / 2) altRing (fun _ => true) = -4 := by
  have hobs : ∀ i j : Fin 4, obsS altRing i j (fun _ => true) = pairS altRing i j true :=
    fun i j => rfl
  have htri : ∀ i, ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      pairS altRing i j true * pairS altRing i k true
      = (∑ j ∈ univ.erase i, pairS altRing i j true) ^ 2
        - ∑ j ∈ univ.erase i, pairS altRing i j true ^ 2 := fun i => by
    rw [sq_sum_split, Finset.sum_add_distrib]; ring
  have hsum : varHat (fun _ => 1 / 2) altRing (fun _ => true)
      = (1 / (Fintype.card (Fin 4) : ℝ) ^ 2) * ∑ i,
        (8 * ∑ j ∈ univ.erase i, pairS altRing i j true ^ 2
          + 16 * ∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
              pairS altRing i j true * pairS altRing i k true) := by
    unfold varHat
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hobs, bothT, bothC, triT, triC, treatInd, if_true]
    congr 1
    · norm_num
    · exact Finset.sum_congr rfl fun k _ => by norm_num
  rw [hsum]
  simp only [htri]
  simp only [altRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four,
      ring_succ, ring_ne, if_true, if_false, true_or, or_true, or_self]
  norm_num

/-- [Opposite edges of the ring](goal): `S(1) = 1` on `{0,1}` and `{2,3}`, `S(0) = 1` on `{1,2}` and
`{3,0}`. -/
noncomputable def matchRing : PairOut (Fin 4) :=
  ringPair (fun i => if i = 0 ∨ i = 2 then 1 else 0) (fun i => if i = 1 ∨ i = 3 then 1 else 0)

/-- **The lower bound in v1's supplement is off by a factor of two.** Every unit has one partner
when all are treated and one when all are in control, so [`Δ = 1` is the maximum degree](goal). The
proof of Theorem 6 in v1's supplement claims `E σ̂²(Δ) − σ² ≥ n⁻² ∑_{i≠j} (τ_ij + τ_ji)²`, here
[`1/2`](goal); [the excess is `1/4`](goal), exactly the bound of `varHatAdj_excess_ge`. The theorem
itself is unaffected. -/
theorem supplement_lower_bound_counterexample :
    (∀ i b, nbrD matchRing i b = 1)
    ∧ (1 / (Fintype.card (Fin 4) : ℝ) ^ 2) * ∑ i, ∑ j ∈ univ.erase i, pairT matchRing i j ^ 2
      = 1 / 2
    ∧ coins4.E (varHatAdj (fun _ => 1 / 2) 1 matchRing)
        - coins4.Var (pairHTb (fun _ => 1 / 2) matchRing) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    rw [nbrD, Finset.card_filter, sum_erase_ite, Fin.sum_univ_four]
    fin_cases i <;> cases b <;> simp [matchRing, ringPair, ring_succ]
  · simp only [pairT, matchRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four,
      ring_succ, ring_ne, if_true, if_false, true_or, or_true, or_self]
    norm_num
  · rw [bias_varHatAdj_total]
    simp only [pairT, matchRing, pairS_ring, sum_erase_ite, Fin.sum_univ_four,
      ring_succ, ring_ne, if_true, if_false, true_or, or_true, or_self]
    norm_num

end Dyadic
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Dyadic

@[deprecated (since := "2026-12-13")] alias lm_theorem1_i := not_exists_recvHT_sentHT_unbiased
@[deprecated (since := "2026-12-13")] alias lm_theorem1_ii := sumHT_unbiased_iff_half
@[deprecated (since := "2026-12-13")] alias lm_theorem1_ii_two_iff := sumHT_unbiased_iff_two
@[deprecated (since := "2026-12-13")]
alias lm_theorem1_ii_two_units := exists_sumHT_unbiased_two_ne_half
@[deprecated (since := "2026-12-13")]
alias lm_theorem1_ii_dependent := sumHT_unbiased_iff_fails_crUnits
@[deprecated (since := "2026-12-13")] alias lm_theorem1_i_one_arm := recvHT_sentHT_unbiased_oneArm
@[deprecated (since := "2026-12-13")] alias lm_theorem2_bernoulli := E_pairHTb_eq_tauP
@[deprecated (since := "2026-12-13")] alias lm_theorem2_complete := E_pairHT_crUnits_eq_tauP
@[deprecated (since := "2026-12-13")] alias lm_theorem5_exact := E_varHat_sub_var_eq
@[deprecated (since := "2026-12-13")] alias lm_theorem6_expectation := var_pairHTb_le_E_varHatAdj

end ExperimentLib.Dyadic
