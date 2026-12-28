module

public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.Setting
public import ExperimentLib.Statistics.DesignBased.Conditional
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Saint-Jacques, Sorenson, Chen, and Xu (2019): messages per edge (equation (10))

Equation (10) of [saintjacques2019messaging] says that under a placebo the expected number of
messages per edge, `E(M_ab / N_ab)`, is the same for the four edge classes at every ramp `p`. A
class can be empty, and `M_ab / N_ab` is then undefined, so the display is read conditionally on
the class being nonempty. In that reading each side is `S / (n (n - 1))`, with `S` the total over
ordered pairs `i ≠ j`.

The proof uses only symmetry. The Bernoulli law, the class count, and the event that the class is
nonempty are unchanged when the units are permuted, and permutations carry any ordered pair of
distinct units to any other. So every pair has the same expected share `1{pair in class}/N_ab`.

## Main definitions

* `ClassNonempty a b z`: some ordered pair `i ≠ j` has `z i = a` and `z j = b`.
* `perEdge p m a b`: `E(M_ab / N_ab | N_ab > 0)` under Bernoulli(`p`) and a placebo.

## Main results

* `bern_E_comp_perm`: Bernoulli expectations are unchanged when units are permuted.
* `perEdge_eq`: `perEdge p m a b = S / (n (n - 1))`.
* `eq10_placebo`: equation (10).

## References

* [saintjacques2019messaging]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib ExperimentLib.Dyadic
open ExperimentLib.Statistics.DesignBased (condE)

namespace SaintJacquesSorensonChenXu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- [Class `(a, b)` is nonempty](goal) under [an assignment](hyp:z): some ordered pair of distinct
units has the sender in arm `a` and the recipient in arm `b`. -/
def ClassNonempty (a b : Bool) (z : U → Bool) : Prop := ∃ i j, i ≠ j ∧ z i = a ∧ z j = b

instance (a b : Bool) : DecidablePred (ClassNonempty (U := U) a b) := fun _ => by
  unfold ClassNonempty; infer_instance

/-- [Messages per edge in class `(a, b)`](goal): `E(M_ab / N_ab | N_ab > 0)` for
[placebo messages `m`](hyp:m) under [Bernoulli(`p`)](hyp:hp0,hp1). -/
noncomputable def perEdge (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : U → U → ℝ) (a b : Bool) : ℝ :=
  condE (bern p hp0 hp1) (ClassNonempty a b)
    fun z => classTotal (placebo m) a b z / classCount a b z

/-- **Exchangeability.** [Permuting the units](hyp:σ) leaves [every Bernoulli(`p`) expectation
unchanged](goal). -/
theorem bern_E_comp_perm (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (σ : Equiv.Perm U)
    (f : (U → Bool) → ℝ) : (bern p hp0 hp1).E (fun z => f (z ∘ σ)) = (bern p hp0 hp1).E f := by
  let e : (U → Bool) ≃ (U → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have he : ∀ z, e z = z ∘ σ := fun z => by funext i; simp [e, Equiv.arrowCongr]
  unfold FiniteDesign.E
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun z _ => ?_
  rw [he]
  congr 1
  exact (Equiv.prod_comp σ fun i => (coinDesign p hp0.le hp1.le).p (z i)).symm

/-- The class count as a sum over all pairs with the constraint `i ≠ j` in the summand. -/
lemma classCount_eq_sum (a b : Bool) (z : U → Bool) :
    classCount a b z = ∑ i, ∑ j, if i ≠ j ∧ z i = a ∧ z j = b then (1 : ℝ) else 0 := by
  unfold classCount classTotal
  refine sum_congr rfl fun i _ => ?_
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add]
  exact sum_congr rfl fun j hj => by simp [(ne_of_mem_erase hj).symm]

/-- The class count is unchanged when the units are permuted. -/
lemma classCount_comp_perm (a b : Bool) (σ : Equiv.Perm U) (z : U → Bool) :
    classCount a b (z ∘ σ) = classCount a b z := by
  rw [classCount_eq_sum, classCount_eq_sum]
  rw [← Equiv.sum_comp σ fun i => ∑ j, if i ≠ j ∧ z i = a ∧ z j = b then (1 : ℝ) else 0]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ fun j => if σ i ≠ j ∧ z (σ i) = a ∧ z j = b then (1 : ℝ) else 0]
  simp [σ.injective.eq_iff]

omit [Fintype U] [DecidableEq U] in
/-- Whether a class is nonempty is unchanged when the units are permuted. -/
lemma classNonempty_comp_perm (a b : Bool) (σ : Equiv.Perm U) (z : U → Bool) :
    ClassNonempty a b (z ∘ σ) ↔ ClassNonempty a b z := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨σ i, σ j, σ.injective.ne hij, hi, hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨σ.symm i, σ.symm j, σ.symm.injective.ne hij, by simpa using hi, by simpa using hj⟩

/-- A class is nonempty exactly when its count is positive. -/
lemma classNonempty_iff (a b : Bool) (z : U → Bool) :
    ClassNonempty a b z ↔ 0 < classCount a b z := by
  rw [classCount_eq_sum]
  constructor
  · rintro ⟨i, j, h⟩
    have h0 : ∀ i j, (0 : ℝ) ≤ if i ≠ j ∧ z i = a ∧ z j = b then (1 : ℝ) else 0 := fun i j => by
      split_ifs <;> norm_num
    exact sum_pos' (fun i _ => sum_nonneg fun j _ => h0 i j)
      ⟨i, mem_univ _, sum_pos' (fun j _ => h0 i j) ⟨j, mem_univ _, by simp [h]⟩⟩
  · intro h
    by_contra hne
    refine h.ne' (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right ?_)
    exact fun hij => hne ⟨i, j, hij⟩

/-- **Equation (10), the common value.** For [at least two units](hyp:hn) and
[`p ∈ (0, 1)`](hyp:hp0,hp1), under [a placebo](hyp:m) [every class is nonempty with positive
probability, and its expected messages per edge given that it is nonempty are
`S / (n (n - 1))`](goal), whatever the class and the ramp `p`. -/
theorem perEdge_eq (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : U → U → ℝ) (a b : Bool)
    (hn : 2 ≤ Fintype.card U) :
    0 < (bern (U := U) p hp0 hp1).Pr (ClassNonempty a b) ∧
      perEdge p hp0 hp1 m a b
        = pairTotal m / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  obtain ⟨i₀, j₀, h₀⟩ := Fintype.exists_pair_of_one_lt_card (α := U) (by omega)
  set D := bern (U := U) p hp0 hp1 with hD
  have hPr : 0 < D.Pr (ClassNonempty a b) := by
    rw [← D.E_const 0]
    refine bern_E_lt p hp0 hp1 (fun z => ?_) (fun k => if k = i₀ then a else b) ?_
    · unfold FiniteDesign.ind; split_ifs <;> norm_num
    · have : ClassNonempty a b (fun k => if k = i₀ then a else b) :=
        ⟨i₀, j₀, h₀, by simp, by simp [h₀.symm]⟩
      simp [FiniteDesign.ind, this]
  refine ⟨hPr, ?_⟩
  -- the expected share of the pair `(i, j)` in its class
  let g : U → U → (U → Bool) → ℝ := fun i j z =>
    FiniteDesign.ind (ClassNonempty a b) z *
      ((if z i = a ∧ z j = b then 1 else 0) / classCount a b z)
  have hsym : ∀ i j, i ≠ j → D.E (g i j) = D.E (g i₀ j₀) := fun i j hij => by
    obtain ⟨σ, h1, h2⟩ := (MulAction.is_two_pretransitive_iff (G := Equiv.Perm U) (α := U)).1
      (Equiv.Perm.isMultiplyPretransitive U 2) h₀ hij
    rw [← bern_E_comp_perm p hp0 hp1 σ (g i₀ j₀)]
    refine FiniteDesign.E_congr _ fun z => ?_
    have h1' : σ i₀ = i := h1
    have h2' : σ j₀ = j := h2
    simp only [g, classCount_comp_perm, FiniteDesign.ind, classNonempty_comp_perm,
      Function.comp_apply, h1', h2']
  -- summing the shares against a pair array
  have hsum : ∀ c : U → U → ℝ,
      D.E (fun z => FiniteDesign.ind (ClassNonempty a b) z *
        (classTotal (placebo c) a b z / classCount a b z))
          = pairTotal c * D.E (g i₀ j₀) := fun c => by
    have h1 : ∀ z, FiniteDesign.ind (ClassNonempty a b) z *
        (classTotal (placebo c) a b z / classCount a b z)
        = ∑ i, ∑ j ∈ univ.erase i, c i j * g i j z := fun z => by
      simp only [classTotal, placebo, g, sum_div, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [FiniteDesign.E_congr _ h1, FiniteDesign.E_sum, pairTotal, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [FiniteDesign.E_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [FiniteDesign.E_const_mul, hsym i j (ne_of_mem_erase hj).symm]
  have hone : D.Pr (ClassNonempty a b)
      = (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) * D.E (g i₀ j₀) := by
    rw [← pairTotal_one, ← hsum]
    refine FiniteDesign.E_congr _ fun z => ?_
    by_cases hz : ClassNonempty a b z
    · have hc : classCount a b z ≠ 0 := ((classNonempty_iff a b z).1 hz).ne'
      have : classTotal (placebo fun _ _ : U => (1 : ℝ)) a b z = classCount a b z := rfl
      rw [this, div_self hc, mul_one]
    · simp [FiniteDesign.ind, hz]
  have hk : D.E (g i₀ j₀) ≠ 0 := fun h => by rw [hone, h, mul_zero] at hPr; exact hPr.false
  unfold perEdge condE
  rw [← hD, hsum, hone, mul_div_mul_right _ _ hk]

/-- **Equation (10).** For [at least two units](hyp:hn), under [a placebo](hyp:m) and at
[every ramp `p ∈ (0, 1)`](hyp:hp0,hp1), [the expected messages per edge, given that the class is
nonempty, agree across the four classes](goal). -/
theorem eq10_placebo (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (m : U → U → ℝ)
    (hn : 2 ≤ Fintype.card U) :
    perEdge p hp0 hp1 m true true = perEdge p hp0 hp1 m true false ∧
      perEdge p hp0 hp1 m true false = perEdge p hp0 hp1 m false true ∧
      perEdge p hp0 hp1 m false true = perEdge p hp0 hp1 m false false := by
  simp only [(perEdge_eq p hp0 hp1 m _ _ hn).2, and_self]

end SaintJacquesSorensonChenXu
