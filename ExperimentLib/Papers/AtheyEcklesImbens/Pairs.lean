module

public import ExperimentLib.Papers.AtheyEcklesImbens.Random
public import ExperimentLib.Papers.AtheyEcklesImbens.Statistics

/-!
# Athey, Eckles, and Imbens (2015): the example of Appendix A, exact results

Section 5.3.1 and Appendix A of arXiv:1506.02084. The population is `N` pairs, `N` of the `2 N`
units are treated, and the outcome of a unit is `1` if it is treated and `0` if not.

## Main definitions

* `bond G w y`: the statistic of Bond et al., the mean outcome over the edges to treated units
  minus that over the edges to control units.
* `pairGraph κ`: the network of pairs on `κ × Bool`.
* `both w`, `neither w`, `mixed w`: the numbers of pairs with two, no, and one treated unit.

## Main results

* `both_eq_neither`, `mixed_eq`: `M₀₀ = M₁₁ = M` and `M₀₁ = N - 2 M`.
* `bond_pairs`: the statistic is `4 (M / N - 1 / 4)`.
* `E_both`: the mean of `M` is `N (N - 1) / (2 (2 N - 1))`; `E_both_ne`: not the printed value.
* `E_bond`: the mean of the statistic is `-1 / (2 N - 1)`, not zero.
* `bond_not_determined`: the null hypothesis of no spillovers does not determine the statistic
  under other assignments.

## References

* [athey2018exact]
-/

@[expose] public section

open Finset
open Causalean.Experimentation.DesignBased Causalean.Experimentation.TwoStageInterference
open ExperimentLib.Statistics.Testing ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.AtheyEcklesImbens

/-- The statistic of Bond et al. -/
noncomputable def bond {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Graph ι) (w : ι → Bool)
    (y : ι → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ G.N i, ind (w j) * y i) / (∑ i, ∑ j ∈ G.N i, ind (w j)) -
    (∑ i, ∑ j ∈ G.N i, (1 - ind (w j)) * y i) / (∑ i, ∑ j ∈ G.N i, (1 - ind (w j)))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The network of pairs: `(k, b)` and `(k, !b)` are neighbors. -/
def pairGraph (κ : Type*) [DecidableEq κ] : Graph (κ × Bool) where
  N i := {(i.1, !i.2)}
  symm := by
    rintro ⟨k, b⟩ ⟨l, c⟩
    simp only [mem_singleton, Prod.mk.injEq]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> simp
  irrefl := by rintro ⟨k, b⟩; simp

/-- The number `M₁₁` of pairs with two treated units. -/
def both (w : κ × Bool → Bool) : ℕ := #{k | w (k, false) = true ∧ w (k, true) = true}

/-- The number `M₀₀` of pairs with two control units. -/
def neither (w : κ × Bool → Bool) : ℕ := #{k | w (k, false) = false ∧ w (k, true) = false}

/-- The number `M₀₁` of pairs with one treated unit. -/
def mixed (w : κ × Bool → Bool) : ℕ := #{k | w (k, false) ≠ w (k, true)}

omit [DecidableEq κ] in
/-- The three kinds of pairs. -/
theorem neither_add_mixed_add_both (w : κ × Bool → Bool) :
    neither w + mixed w + both w = Fintype.card κ := by
  simp only [neither, mixed, both, card_eq_sum_ones, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun k _ ↦ ?_
  cases w (k, false) <;> cases w (k, true) <;> simp

omit [DecidableEq κ] in
/-- The treated units, counted by pairs. -/
theorem treated_eq (w : κ × Bool → Bool) : treated w = 2 * both w + mixed w := by
  simp only [treated, mixed, both, card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_prod_type, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  cases w (k, false) <;> cases w (k, true) <;> simp

omit [DecidableEq κ] in
/-- With half of the units treated `M₀₀ = M₁₁`. -/
theorem both_eq_neither {w : κ × Bool → Bool} (h : treated w = Fintype.card κ) :
    neither w = both w := by
  have := neither_add_mixed_add_both w
  have := treated_eq w
  omega

omit [DecidableEq κ] in
/-- With half of the units treated `M₀₁ = N - 2 M`. -/
theorem mixed_eq {w : κ × Bool → Bool} (h : treated w = Fintype.card κ) :
    (mixed w : ℤ) = Fintype.card κ - 2 * both w := by
  have := treated_eq w
  omega

/-- The outcomes of the example. -/
def exOutcome (w : κ × Bool → Bool) (i : κ × Bool) : ℝ := ind (w i)

omit [Fintype κ] [DecidableEq κ] in
/-- There are no spillovers in the example. -/
lemma exOutcome_mem : (exOutcome : (κ × Bool → Bool) → κ × Bool → ℝ) ∈
    noSpillovers (κ × Bool) ℝ := fun _ _ _ h ↦ congrArg ind h

lemma sum_edges (f : κ × Bool → κ × Bool → ℝ) :
    ∑ i, ∑ j ∈ (pairGraph κ).N i, f i j =
      ∑ k, (f (k, true) (k, false) + f (k, false) (k, true)) := by
  simp only [pairGraph, sum_singleton, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true,
    Bool.not_false]

/-- **Appendix A**: the statistic is `4 (M / N - 1 / 4)`. -/
theorem bond_pairs [Nonempty κ] {w : κ × Bool → Bool} (h : treated w = Fintype.card κ) :
    bond (pairGraph κ) w (exOutcome w) = 4 * ((both w : ℝ) / Fintype.card κ - 1 / 4) := by
  have hN : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : ∑ i, ∑ j ∈ (pairGraph κ).N i, ind (w j) * exOutcome w i = 2 * both w := by
    rw [sum_edges]
    simp only [both, card_eq_sum_ones, sum_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    cases h1 : w (k, false) <;> cases h2 : w (k, true) <;> norm_num [exOutcome, h1, h2]
  have e2 : ∑ i, ∑ j ∈ (pairGraph κ).N i, ind (w j) = Fintype.card κ := by
    rw [sum_edges, ← h, treated_eq]
    simp only [both, mixed, card_eq_sum_ones, sum_filter, Nat.cast_sum, mul_sum,
      ← sum_add_distrib]
    push_cast
    refine sum_congr rfl fun k _ ↦ ?_
    cases h1 : w (k, false) <;> cases h2 : w (k, true) <;> norm_num
  have e3 : ∑ i, ∑ j ∈ (pairGraph κ).N i, (1 - ind (w j)) * exOutcome w i =
      Fintype.card κ - 2 * both w := by
    have : (mixed w : ℝ) = Fintype.card κ - 2 * both w := by exact_mod_cast mixed_eq h
    rw [sum_edges, ← this]
    simp only [mixed, card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    cases h1 : w (k, false) <;> cases h2 : w (k, true) <;> norm_num [exOutcome, h1, h2]
  have e4 : ∑ i, ∑ j ∈ (pairGraph κ).N i, (1 - ind (w j)) = Fintype.card κ := by
    have : ∑ i, ∑ j ∈ (pairGraph κ).N i, (1 : ℝ) = 2 * Fintype.card κ := by
      rw [sum_edges, sum_const, card_univ, nsmul_eq_mul]
      ring
    simp only [sum_sub_distrib] at this ⊢
    rw [this, e2]
    ring
  rw [bond, e1, e2, e3, e4]
  field_simp
  ring

/-- Half of the units of `N` pairs. -/
lemma card_le_pairs (κ : Type*) [Fintype κ] : Fintype.card κ ≤ Fintype.card (κ × Bool) := by
  rw [Fintype.card_prod, Fintype.card_bool]
  omega

/-- The design of the example: `N` of the `2 N` units are treated. -/
noncomputable def pairDesign (κ : Type*) [Fintype κ] [DecidableEq κ] :
    FiniteDesign (κ × Bool → Bool) :=
  crdOn (Fintype.card κ) (card_le_pairs κ)

/-- The exact mean of the number of pairs with two treated units. -/
theorem E_both [Nonempty κ] : (pairDesign κ).E (fun w ↦ (both w : ℝ)) =
    Fintype.card κ * (Fintype.card κ - 1) / (2 * (2 * Fintype.card κ - 1)) := by
  classical
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ w : κ × Bool → Bool, (both w : ℝ) =
      ∑ k, FiniteDesign.ind (fun w ↦ w (k, false) = true ∧ w (k, true) = true) w := by
    intro w
    simp [both, FiniteDesign.ind]
  simp only [h1]
  rw [FiniteDesign.E_sum]
  have h2 : ∀ k : κ, (pairDesign κ).E
      (FiniteDesign.ind fun w ↦ w (k, false) = true ∧ w (k, true) = true) =
      (Fintype.card κ * (Fintype.card κ - 1) : ℝ) /
        (Fintype.card (κ × Bool) * (Fintype.card (κ × Bool) - 1)) := by
    intro k
    exact crdOn_prob_pair (Fintype.card κ) (card_le_pairs κ) (by simp)
  simp only [h2, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
  have h3 : (2 * Fintype.card κ - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card κ * 2 - 1 : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp

/-- The printed mean `N (1 / 2) ((N - 1) / (2 N))` is wrong whenever there are two pairs. -/
theorem E_both_ne (hN : 2 ≤ Fintype.card κ) : (pairDesign κ).E (fun w ↦ (both w : ℝ)) ≠
    Fintype.card κ * (1 / 2) * ((Fintype.card κ - 1) / (2 * Fintype.card κ)) := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  have h : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hN
  have h3 : (2 * Fintype.card κ - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  have h5 : (Fintype.card κ : ℝ) * (1 / 2) * ((Fintype.card κ - 1) / (2 * Fintype.card κ)) =
      (Fintype.card κ - 1) / 4 := by
    field_simp
    ring
  rw [E_both, h5, ne_eq, div_eq_iff (mul_ne_zero two_ne_zero h3)]
  intro h'
  nlinarith

lemma pairDesign_p (w : κ × Bool → Bool) : (pairDesign κ).p w = if treated w = Fintype.card κ then
    1 / ((Fintype.card (κ × Bool)).choose (Fintype.card κ) : ℝ) else 0 :=
  crdOn_p _ _ w

/-- Two statistics that agree when half of the units are treated have the same mean. -/
lemma pairDesign_E_congr {f g : (κ × Bool → Bool) → ℝ}
    (h : ∀ w, treated w = Fintype.card κ → f w = g w) :
    (pairDesign κ).E f = (pairDesign κ).E g := by
  refine sum_congr rfl fun w _ ↦ ?_
  by_cases hw : treated w = Fintype.card κ
  · rw [h w hw]
  · rw [pairDesign_p, ite_eq_right hw, zero_mul, zero_mul]

/-- **Appendix A**: the mean of the statistic is `-1 / (2 N - 1)` though there are no spillovers. -/
theorem E_bond [Nonempty κ] :
    (pairDesign κ).E (fun w ↦ bond (pairGraph κ) w (exOutcome w)) =
      -1 / (2 * Fintype.card κ - 1) := by
  have hN : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h3 : (2 * Fintype.card κ - 1 : ℝ) ≠ 0 := by linarith
  have h4 : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  rw [pairDesign_E_congr fun w hw ↦ bond_pairs hw]
  have h5 : (pairDesign κ).E (fun w ↦ 4 * ((both w : ℝ) / Fintype.card κ - 1 / 4)) =
      4 / Fintype.card κ * (pairDesign κ).E (fun w ↦ (both w : ℝ)) - 1 := by
    have e : (pairDesign κ).E (fun w ↦ 4 / Fintype.card κ * (both w : ℝ) - 1) =
        4 / Fintype.card κ * (pairDesign κ).E (fun w ↦ (both w : ℝ)) - 1 := by
      rw [FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const]
    rw [← e]
    exact FiniteDesign.E_congr _ fun w ↦ by ring
  have h6 : (Fintype.card κ * 2 - 1 : ℝ) ≠ 0 := by linarith
  rw [h5, E_both]
  field_simp
  ring

/-- **Section 5.3.1**: two potential outcome functions without spillovers can agree on all units
at the realized assignment and give the statistic different values at another assignment. -/
theorem bond_not_determined : ∃ (w w' : Fin 2 × Bool → Bool)
    (Y Y' : (Fin 2 × Bool → Bool) → Fin 2 × Bool → ℝ),
    Y ∈ noSpillovers (Fin 2 × Bool) ℝ ∧ Y' ∈ noSpillovers (Fin 2 × Bool) ℝ ∧ Y w = Y' w ∧
      treated w = 2 ∧ treated w' = 2 ∧
      bond (pairGraph (Fin 2)) w' (Y w') ≠ bond (pairGraph (Fin 2)) w' (Y' w') := by
  let w : Fin 2 × Bool → Bool := fun i ↦ i.1 = 0
  let w' : Fin 2 × Bool → Bool := fun i ↦ i.1 = 1
  refine ⟨w, w', exOutcome, fun _ i ↦ ind (w i), exOutcome_mem, fun _ _ _ _ ↦ rfl, rfl,
    by decide, by decide, ?_⟩
  simp only [bond, sum_edges]
  norm_num [w, w', exOutcome, Fin.sum_univ_two, ind]

/-- The p-value of Bond et al.: the outcomes are held fixed when the treatments are reassigned. -/
noncomputable def bondPval (κ : Type*) [Fintype κ] [DecidableEq κ] (w : κ × Bool → Bool)
    (y : κ × Bool → ℝ) : ℝ :=
  pval (pairDesign κ) (fun w' ↦ |bond (pairGraph κ) w' y|) w

end ExperimentLib.AtheyEcklesImbens
