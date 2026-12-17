/-
Which unit-level weights make the unit contrasts of `Dyadic.lean` unbiased for every pair outcome?
(paper-independent; used by M29)

For any design `D` and any weights `a, b`, the expectation of the received, sent and summed
contrasts is a linear form in the pair outcomes, so "unbiased for all outcomes" is an equation per
pair and cell (`pairForm_eq_iff`):
* `sumHT_unbiased_iff`: `P₁₁ (1/a_i + 1/a_j) = 1`, `P₁₀ (1/a_i − 1/b_j) = 0`,
  `P₀₁ (1/a_j − 1/b_i) = 0`, `P₀₀ (1/b_i + 1/b_j) = 1` for every `i ≠ j`.
* `recvHT_unbiased_iff`, `sentHT_unbiased_iff`.

Consequences.
* At least three units, mixed cells of positive probability: `sumHT_unbiased_iff_of_mixed`: unbiased
  iff `a = b = c` for one constant `c`, `P(z_i = 1) = 1/2` for all `i` and `P(z_i = z_j = 1) = c/2`
  for all pairs. Complete randomization of half the units qualifies with `c = (n − 2)/(2(n − 1))`
  (`completeRandomization_unbiased`).
* `recvHT_exists_weights_iff`: some weights make the received contrast unbiased iff every pair is
  always in the same arm, i.e. the design treats everyone or no one. The same holds for the sent
  contrast (`sentHT_exists_weights_iff`).
* Weights `1/2` in a design with `P(z_i = 1) = 1/2`: `E_sumHT_half_of_marg`
  (`(1/n) ∑ 4 P(z_i = z_j = 1) τ_ij`), and under complete randomization of half the units
  `τ (n − 2)/(n − 1)` (`E_sumHT_half_completeRandomization`). In an assignment with half the units
  treated the weighted contrast is the difference in means (`contrast_half_eq_dm`).
-/
module

public import ExperimentLib.Core.Dyadic.Dyadic
public import ExperimentLib.Statistics.DesignBased.CompleteRandomization

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Dyadic

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Matching coefficients -/

/-- The pair outcome that is one on [a single pair and cell](hyp:i₀,j₀,s₀,t₀) and zero elsewhere. -/
def unitPair (i₀ j₀ : U) (s₀ t₀ : Bool) : PairOut U :=
  fun i j s t => if i = i₀ ∧ j = j₀ ∧ s = s₀ ∧ t = t₀ then 1 else 0

/-- A sum over pairs supported on one pair. -/
lemma pairMean_eq_single {f : U → U → ℝ} {i₀ j₀ : U} (h₀ : i₀ ≠ j₀)
    (hf : ∀ i j, ¬ (i = i₀ ∧ j = j₀) → f i j = 0) :
    pairMean f = (1 / (Fintype.card U : ℝ)) * f i₀ j₀ := by
  unfold pairMean
  congr 1
  rw [Finset.sum_eq_single i₀]
  · exact Finset.sum_eq_single_of_mem j₀ (Finset.mem_erase.mpr ⟨h₀.symm, Finset.mem_univ _⟩)
      fun j _ hj => hf i₀ j fun h => hj h.2
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ => hf i j fun h => hi h.1
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Coefficient matching.** Two linear forms in the pair outcomes agree on every outcome iff they
have the same coefficient on every ordered pair of distinct units and every cell. -/
theorem pairForm_eq_iff (c d : U → U → Bool → Bool → ℝ) :
    (∀ Y : PairOut U, pairMean (fun i j => ∑ s, ∑ t, c i j s t * Y i j s t)
        = pairMean fun i j => ∑ s, ∑ t, d i j s t * Y i j s t)
      ↔ ∀ i j, i ≠ j → ∀ s t, c i j s t = d i j s t := by
  constructor
  · intro h i₀ j₀ h₀ s₀ t₀
    have hn : (1 / (Fintype.card U : ℝ)) ≠ 0 := by
      have : Nonempty U := ⟨i₀⟩
      exact one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    have key : ∀ e : U → U → Bool → Bool → ℝ,
        pairMean (fun i j => ∑ s, ∑ t, e i j s t * unitPair i₀ j₀ s₀ t₀ i j s t)
          = (1 / (Fintype.card U : ℝ)) * e i₀ j₀ s₀ t₀ := by
      intro e
      rw [pairMean_eq_single h₀ fun i j hij => ?_]
      · congr 1
        unfold unitPair
        cases s₀ <;> cases t₀ <;> simp
      · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
        rw [unitPair, if_neg fun h => hij ⟨h.1, h.2.1⟩, mul_zero]
    have h' := h (unitPair i₀ j₀ s₀ t₀)
    rw [key c, key d] at h'
    exact mul_left_cancel₀ hn h'
  · intro h Y
    exact pairMean_congr fun i j hij => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => by rw [h i j hij]

/-- The coefficients of `τ`. -/
def tauCoef (s t : Bool) : ℝ := if s = t then (if s then 1 else -1) else 0

lemma tauP_eq_form (Y : PairOut U) :
    tauP Y = pairMean fun i j => ∑ s, ∑ t, tauCoef s t * Y i j s t := by
  refine pairMean_congr fun i j _ => ?_
  simp [pairTau, tauCoef]
  ring

section Forms

variable (D : FiniteDesign (U → Bool)) (a b : U → ℝ)

/-- The expectation of the sum estimator, for any design and weights. -/
lemma E_sumHT_form (Y : PairOut U) :
    D.E (sumHT a b Y) = pairMean fun i j =>
      ∑ s, ∑ t, cell D i j s t * (wt a b i s + wt a b j t) * Y i j s t := by
  rw [FiniteDesign.E_congr _ (sumHT_eq a b Y), E_pairMean]
  refine pairMean_congr fun i j _ => ?_
  rw [E_two D i j fun s t => (wt a b i s + wt a b j t) * Y i j s t]
  simp only [mul_assoc]

lemma E_recvHT_form (Y : PairOut U) :
    D.E (recvHT a b Y) = pairMean fun i j =>
      ∑ s, ∑ t, cell D i j s t * wt a b j t * Y i j s t := by
  rw [FiniteDesign.E_congr _ (recvHT_eq a b Y), E_pairMean]
  refine pairMean_congr fun i j _ => ?_
  rw [E_two D i j fun s t => wt a b j t * Y i j s t]
  simp only [mul_assoc]

lemma E_sentHT_form (Y : PairOut U) :
    D.E (sentHT a b Y) = pairMean fun i j =>
      ∑ s, ∑ t, cell D i j s t * wt a b i s * Y i j s t := by
  rw [FiniteDesign.E_congr _ (sentHT_eq a b Y), E_pairMean]
  refine pairMean_congr fun i j _ => ?_
  rw [E_two D i j fun s t => wt a b i s * Y i j s t]
  simp only [mul_assoc]

/-- **When is the sum estimator unbiased for every pair outcome?** For [any design](hyp:D) and [any
weights](hyp:a,b), iff [four equations hold for every ordered pair of distinct units](goal). -/
theorem sumHT_unbiased_iff :
    (∀ Y : PairOut U, D.E (sumHT a b Y) = tauP Y)
      ↔ ∀ i j, i ≠ j →
          cell D i j true true * (1 / a i + 1 / a j) = 1
          ∧ cell D i j true false * (1 / a i - 1 / b j) = 0
          ∧ cell D i j false true * (1 / a j - 1 / b i) = 0
          ∧ cell D i j false false * (1 / b i + 1 / b j) = 1 := by
  simp only [E_sumHT_form, tauP_eq_form]
  rw [pairForm_eq_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [Bool.forall_bool, wt, tauCoef, if_true, Bool.false_eq_true, if_false, reduceCtorEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h4, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, h1⟩

/-- The received contrast is unbiased for every pair outcome iff [these four equations hold for
every ordered pair of distinct units](goal). -/
theorem recvHT_unbiased_iff :
    (∀ Y : PairOut U, D.E (recvHT a b Y) = tauP Y)
      ↔ ∀ i j, i ≠ j →
          cell D i j true true * (1 / a j) = 1 ∧ cell D i j true false * (1 / b j) = 0
          ∧ cell D i j false true * (1 / a j) = 0 ∧ cell D i j false false * (1 / b j) = 1 := by
  simp only [E_recvHT_form, tauP_eq_form]
  rw [pairForm_eq_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [Bool.forall_bool, wt, tauCoef, if_true, Bool.false_eq_true, if_false, reduceCtorEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h4, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, h1⟩

/-- The sent contrast is unbiased for every pair outcome iff [these four equations hold for every
ordered pair of distinct units](goal). -/
theorem sentHT_unbiased_iff :
    (∀ Y : PairOut U, D.E (sentHT a b Y) = tauP Y)
      ↔ ∀ i j, i ≠ j →
          cell D i j true true * (1 / a i) = 1 ∧ cell D i j true false * (1 / a i) = 0
          ∧ cell D i j false true * (1 / b i) = 0 ∧ cell D i j false false * (1 / b i) = 1 := by
  simp only [E_sentHT_form, tauP_eq_form]
  rw [pairForm_eq_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [Bool.forall_bool, wt, tauCoef, if_true, Bool.false_eq_true, if_false, reduceCtorEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h4, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, h1⟩

end Forms

/-! ### Three or more units -/

/-- A third unit. -/
lemma exists_third (h3 : 2 < Fintype.card U) (i j : U) : ∃ k, k ≠ i ∧ k ≠ j := by
  have hc : ({i, j} : Finset U).card < (univ : Finset U).card :=
    lt_of_le_of_lt Finset.card_le_two (by rwa [Finset.card_univ])
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

/-- **Unit-level weights in a general design.** With [at least three units](hyp:h3) and [every pair
split between the arms with positive probability](hyp:hmix), the sum estimator is unbiased for every
pair outcome iff [all weights equal one constant `c`, every unit is treated with probability `1/2`,
and every pair is treated together with probability `c/2`](goal). -/
theorem sumHT_unbiased_iff_of_mixed (D : FiniteDesign (U → Bool)) (a b : U → ℝ)
    (h3 : 2 < Fintype.card U) (hmix : ∀ i j, i ≠ j → cell D i j true false ≠ 0) :
    (∀ Y : PairOut U, D.E (sumHT a b Y) = tauP Y)
      ↔ ∃ c, (∀ i, a i = c ∧ b i = c) ∧ (∀ i, marg D i = 1 / 2)
          ∧ ∀ i j, i ≠ j → cell D i j true true = c / 2 := by
  rw [sumHT_unbiased_iff]
  constructor
  · intro h
    -- the mixed cells force `a_i = b_j` for every `i ≠ j`, hence one constant
    have hab : ∀ i j, i ≠ j → a i = b j := fun i j hij => by
      have h2 := (mul_eq_zero.mp (h i j hij).2.1).resolve_left (hmix i j hij)
      exact inv_injective (by rw [← one_div, ← one_div]; linarith)
    have haEq : ∀ i j, a i = a j := fun i j => by
      obtain ⟨k, hki, hkj⟩ := exists_third h3 i j
      rw [hab i k hki.symm, hab j k hkj.symm]
    have hb : ∀ i j, b i = a j := fun i j => by
      obtain ⟨k, hki, _⟩ := exists_third h3 i j
      rw [← hab k i hki, haEq k j]
    obtain ⟨i₀⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    have htt : ∀ i j, i ≠ j → cell D i j true true = a i₀ / 2 := fun i j hij => by
      have h1 := (h i j hij).1
      rw [haEq i i₀, haEq j i₀] at h1
      have hc : a i₀ ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
      field_simp at h1
      linarith
    have hsum : ∀ i j, i ≠ j → marg D i + marg D j = 1 := fun i j hij => by
      have h4 := (h i j hij).2.2.2
      have h1 := (h i j hij).1
      rw [hb i i₀, hb j i₀] at h4
      rw [haEq i i₀, haEq j i₀] at h1
      have hne : (1 / a i₀ + 1 / a i₀ : ℝ) ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
      have heq : cell D i j true true = cell D i j false false :=
        mul_right_cancel₀ hne (h1.trans h4.symm)
      rw [marg_eq_cell D i j, marg_eq_cell' D i j]
      linarith [cell_sum D i j]
    refine ⟨a i₀, fun i => ⟨haEq i i₀, hb i i₀⟩, fun i => ?_, htt⟩
    obtain ⟨j, hj, _⟩ := exists_third h3 i i
    obtain ⟨k, hki, hkj⟩ := exists_third h3 i j
    linarith [hsum i j hj.symm, hsum i k hki.symm, hsum j k hkj.symm]
  · rintro ⟨c, hc, hm, htt⟩ i j hij
    have hff : cell D i j false false = c / 2 := by
      have h1 := marg_eq_cell D i j
      have h2 := marg_eq_cell' D i j
      rw [hm] at h1 h2
      have h4 := cell_sum D i j
      have h5 := htt i j hij
      linarith
    have hc0 : c ≠ 0 := by
      rintro rfl
      have h1 := htt i j hij
      obtain ⟨k, hki, hkj⟩ := exists_third h3 i j
      -- three units of which no two are ever in the same arm
      have hz : ∀ x y, x ≠ y → cell D x y true true = 0 ∧ cell D x y false false = 0 := by
        intro x y hxy
        have e1 := marg_eq_cell D x y
        have e2 := marg_eq_cell' D x y
        rw [hm] at e1 e2
        have e4 := cell_sum D x y
        have e5 := htt x y hxy
        constructor <;> linarith
      have hone : (1 : ℝ) ≤ (cell D i j true true + cell D i j false false)
          + (cell D i k true true + cell D i k false false)
          + (cell D j k true true + cell D j k false false) := by
        have hE : D.E (fun _ => (1 : ℝ)) = 1 := FiniteDesign.E_const _ _
        rw [← hE]
        unfold cell
        simp only [← FiniteDesign.E_add]
        have := FiniteDesign.E_nonneg D (X := fun z : U → Bool =>
          (((if z i = true ∧ z j = true then (1 : ℝ) else 0)
            + (if z i = false ∧ z j = false then 1 else 0))
          + ((if z i = true ∧ z k = true then 1 else 0)
            + (if z i = false ∧ z k = false then 1 else 0))
          + ((if z j = true ∧ z k = true then 1 else 0)
            + (if z j = false ∧ z k = false then 1 else 0))) - 1) (fun z => by
            cases z i <;> cases z j <;> cases z k <;> norm_num)
        rw [FiniteDesign.E_sub] at this
        linarith
      have q1 := hz i j hij
      have q2 := hz i k hki.symm
      have q3 := hz j k hkj.symm
      linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2]
    rw [(hc i).1, (hc i).2, (hc j).1, (hc j).2, htt i j hij, hff]
    refine ⟨by field_simp; norm_num, by simp, by simp, by field_simp; norm_num⟩

/-! ### The received and sent contrasts on their own -/

/-- **The received contrast can be made unbiased only by designs that treat everyone or no one.**
With [every unit treated with probability strictly between 0 and 1](hyp:hpos), [some weights make
the received contrast unbiased for every pair outcome iff no pair is ever split between the
arms](goal). -/
theorem recvHT_exists_weights_iff (D : FiniteDesign (U → Bool))
    (hpos : ∀ i, 0 < marg D i ∧ marg D i < 1) :
    (∃ a b : U → ℝ, ∀ Y : PairOut U, D.E (recvHT a b Y) = tauP Y)
      ↔ ∀ i j, i ≠ j → cell D i j true false = 0 := by
  constructor
  · rintro ⟨a, b, h⟩ i j hij
    have h' := (recvHT_unbiased_iff D a b).mp h i j hij
    rcases mul_eq_zero.mp h'.2.1 with h0 | h0
    · exact h0
    · rw [h0] at h'; simp at h'
  · intro h
    refine ⟨marg D, fun i => 1 - marg D i, (recvHT_unbiased_iff D _ _).mpr fun i j hij => ?_⟩
    have h10 := h i j hij
    have h01 : cell D i j false true = 0 := by rw [cell_symm]; exact h j i hij.symm
    have hj : cell D i j true true = marg D j := by rw [marg_eq_cell' D i j, h01, add_zero]
    have h00 : cell D i j false false = 1 - marg D j := by linarith [cell_sum D i j]
    have e1 := (hpos j).1.ne'
    have e2 : 1 - marg D j ≠ 0 := by linarith [(hpos j).2]
    rw [hj, h10, h01, h00]
    exact ⟨mul_one_div_cancel e1, zero_mul _, zero_mul _, mul_one_div_cancel e2⟩

/-- The same for the sent contrast. -/
theorem sentHT_exists_weights_iff (D : FiniteDesign (U → Bool))
    (hpos : ∀ i, 0 < marg D i ∧ marg D i < 1) :
    (∃ a b : U → ℝ, ∀ Y : PairOut U, D.E (sentHT a b Y) = tauP Y)
      ↔ ∀ i j, i ≠ j → cell D i j true false = 0 := by
  constructor
  · rintro ⟨a, b, h⟩ i j hij
    have h' := (sentHT_unbiased_iff D a b).mp h i j hij
    rcases mul_eq_zero.mp h'.2.1 with h0 | h0
    · exact h0
    · rw [h0] at h'; simp at h'
  · intro h
    refine ⟨marg D, fun i => 1 - marg D i, (sentHT_unbiased_iff D _ _).mpr fun i j hij => ?_⟩
    have h10 := h i j hij
    have h01 : cell D i j false true = 0 := by rw [cell_symm]; exact h j i hij.symm
    have hi : cell D i j true true = marg D i := by rw [marg_eq_cell D i j, h10, add_zero]
    have h00 : cell D i j false false = 1 - marg D i := by linarith [cell_sum D i j]
    have e1 := (hpos i).1.ne'
    have e2 : 1 - marg D i ≠ 0 := by linarith [(hpos i).2]
    rw [hi, h10, h01, h00]
    exact ⟨mul_one_div_cancel e1, zero_mul _, zero_mul _, mul_one_div_cancel e2⟩

/-! ### Weights `1/2` without independence -/

/-- With weights `1/2` in [any design that treats every unit with probability `1/2`](hyp:hm), the
sum estimator [weights each pair effect by `4 P(z_i = z_j = 1)`](goal). -/
theorem E_sumHT_half_of_marg (D : FiniteDesign (U → Bool)) (hm : ∀ i, marg D i = 1 / 2)
    (Y : PairOut U) :
    D.E (sumHT (fun _ => 1 / 2) (fun _ => 1 / 2) Y)
      = pairMean fun i j => 4 * cell D i j true true * pairTau Y i j := by
  rw [E_sumHT_form]
  refine pairMean_congr fun i j _ => ?_
  have hff : cell D i j false false = cell D i j true true := by
    have h1 := marg_eq_cell D i j
    have h2 := marg_eq_cell' D i j
    rw [hm] at h1 h2
    linarith [cell_sum D i j]
  simp only [Fintype.sum_bool, wt, if_true, Bool.false_eq_true, if_false, hff, pairTau]
  ring

/-- [Complete randomization of `m` units](goal), as a design on treatment vectors: Causalean's
`crdOn`. -/
noncomputable abbrev crUnits (m : ℕ) (hm : m ≤ Fintype.card U) : FiniteDesign (U → Bool) :=
  Causalean.Experimentation.TwoStageInterference.crdOn m hm

lemma marg_crUnits (m : ℕ) (hm : m ≤ Fintype.card U) (i : U) :
    marg (crUnits m hm) i = (m : ℝ) / (Fintype.card U : ℝ) := by
  rw [← completeRandomization_incl m hm i]
  unfold marg
  rw [Statistics.DesignBased.E_crdOn]
  exact FiniteDesign.E_congr _ fun S => by simp [treatInd, FiniteDesign.ind]

lemma cell_crUnits (m : ℕ) (hm : m ≤ Fintype.card U) {i j : U} (hij : i ≠ j) :
    cell (crUnits m hm) i j true true
      = ((m : ℝ) * ((m : ℝ) - 1)) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  rw [← completeRandomization_incl_pair m hm hij]
  unfold cell
  rw [Statistics.DesignBased.E_crdOn]
  exact FiniteDesign.E_congr _ fun S => by simp [FiniteDesign.ind]

section Half

variable (m : ℕ) (hU : Fintype.card U = 2 * m) (h2 : 2 ≤ m)

include hU h2 in
lemma crHalf_marg (i : U) : marg (crUnits (U := U) m (by omega)) i = 1 / 2 := by
  rw [marg_crUnits, hU]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  push_cast
  field_simp

include hU h2 in
lemma crHalf_cell {i j : U} (hij : i ≠ j) :
    cell (crUnits (U := U) m (by omega)) i j true true
      = ((Fintype.card U : ℝ) - 2) / (2 * ((Fintype.card U : ℝ) - 1)) / 2 := by
  rw [cell_crUnits m _ hij, hU]
  have h2' : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have e1 : (m : ℝ) ≠ 0 := by linarith
  have e2 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
  push_cast
  field_simp

include hU h2 in
/-- **Complete randomization of half the units, weights `1/2`**: with [`n = 2m` units](hyp:hU),
[`m ≥ 2`](hyp:h2), [the mean is `τ (n − 2)/(n − 1)`](goal). -/
theorem E_sumHT_half_completeRandomization (Y : PairOut U) :
    (crUnits (U := U) m (by omega)).E (sumHT (fun _ => 1 / 2) (fun _ => 1 / 2) Y)
      = ((Fintype.card U : ℝ) - 2) / ((Fintype.card U : ℝ) - 1) * tauP Y := by
  rw [E_sumHT_half_of_marg _ (crHalf_marg m hU h2), tauP, ← pairMean_const_mul]
  refine pairMean_congr fun i j hij => ?_
  rw [crHalf_cell m hU h2 hij]
  have h2' : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have e2 : ((Fintype.card U : ℝ) - 1) ≠ 0 := by rw [hU]; push_cast; linarith
  field_simp
  ring

include hU h2 in
/-- **Complete randomization of half the units is unbiased with the right weights**,
[`a = b = (n − 2)/(2(n − 1))`](goal), for every pair outcome, with `n = 2m` and `m ≥ 2`. So
independence and `a = b = 1/2` are not necessary. -/
theorem completeRandomization_unbiased (Y : PairOut U) :
    (crUnits (U := U) m (by omega)).E
        (sumHT (fun _ => ((Fintype.card U : ℝ) - 2) / (2 * ((Fintype.card U : ℝ) - 1)))
          (fun _ => ((Fintype.card U : ℝ) - 2) / (2 * ((Fintype.card U : ℝ) - 1))) Y)
      = tauP Y := by
  refine (sumHT_unbiased_iff_of_mixed _ _ _ (by omega) fun i j hij => ?_).mpr
    ⟨_, fun _ => ⟨rfl, rfl⟩, crHalf_marg m hU h2, fun i j hij => crHalf_cell m hU h2 hij⟩ Y
  have h1 := marg_eq_cell (crUnits (U := U) m (by omega)) i j
  rw [crHalf_marg m hU h2, crHalf_cell m hU h2 hij] at h1
  intro h0
  rw [h0, hU] at h1
  have h2' : (2 : ℝ) ≤ m := by exact_mod_cast h2
  have e2 : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
  push_cast at h1
  field_simp at h1
  linarith

end Half

omit [DecidableEq U] in
/-- When exactly half the units are treated, the contrast with weights `1/2` [is the difference in
means](goal): `(1/m) ∑_{treated} v − (1/m) ∑_{control} v` with `n = 2m`. -/
theorem contrast_half_eq_dm (m : ℕ) (hU : Fintype.card U = 2 * m) (v : U → (U → Bool) → ℝ)
    (z : U → Bool) :
    contrast (fun _ => 1 / 2) (fun _ => 1 / 2) v z
      = (1 / (m : ℝ)) * ∑ i ∈ univ.filter (fun i => z i = true), v i z
        - (1 / (m : ℝ)) * ∑ i ∈ univ.filter (fun i => z i = false), v i z := by
  unfold contrast
  rw [hU, Finset.sum_filter, Finset.sum_filter, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  cases z i <;> simp [wt] <;> ring

end Dyadic
end ExperimentLib
