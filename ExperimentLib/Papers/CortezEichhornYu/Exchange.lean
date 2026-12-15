/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): exchangeability. Paper-independent tools for the
completely randomized design and for conditioning the Bernoulli design on realized counts.

A design on per-unit labels `s : U → X` is *permutation invariant* if relabelling the units
does not change any assignment's probability. For such a design, and any statistic `h` that is
itself permutation invariant (for example the indicator that the realized counts equal a given
vector), the mean of `h` times a monomial `∏_{j ∈ S} [P(s_j)]` depends on `S` only through
`|S|`, and averaging over all sets of that size gives

  `C(n, |S|) · E[∏_{j ∈ S} [P(s_j)] · h] = E[C(K, |S|) · h]`, with `K = #{j : P(s_j)}`

(`E_mono_mul_inv`). The proof uses that any two sets of the same size are related by a
permutation (`Equiv.Perm.exists_map_finset_eq`) and that `Σ_{|S'| = m} ∏_{S'} [P] = C(K, m)`
(`sum_mono_powersetCard`).

* `PermInvariant`, `E_comp_perm`.
* `count P s = #{j : P(s_j)}`, `count_comp_perm`.
* `E_mono_mul_inv` (above), and `E_mono_inv` (`h = 1`).
* `E_congr_support`: expectations only see assignments of positive probability.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Model
public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

/-- [Permutation invariance](goal) of [a design on per-unit labels](hyp:D): relabelling units
preserves every assignment's probability. -/
def PermInvariant (D : FiniteDesign (U → X)) : Prop :=
  ∀ (σ : Equiv.Perm U) (s : U → X), D.p (s ∘ σ) = D.p s

/-- Precomposition with a permutation, as an equivalence of label vectors. -/
def precomp (σ : Equiv.Perm U) : (U → X) ≃ (U → X) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext j; simp
  right_inv s := by funext j; simp

omit [DecidableEq X] in
/-- [Expectations are unchanged by relabelling the units](goal) under [a permutation-invariant
design](hyp:hD). -/
theorem E_comp_perm {D : FiniteDesign (U → X)} (hD : PermInvariant D) (σ : Equiv.Perm U)
    (f : (U → X) → ℝ) : D.E (fun s => f (s ∘ σ)) = D.E f := by
  unfold FiniteDesign.E
  calc ∑ s, D.p s * f (s ∘ σ) = ∑ s, D.p (precomp σ s) * f (precomp σ s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        change D.p s * f (s ∘ σ) = D.p (s ∘ σ) * f (s ∘ σ)
        rw [hD σ s]
    _ = ∑ s, D.p s * f s := Equiv.sum_comp (precomp σ) (fun s => D.p s * f s)

/-- The [number of units whose label satisfies `P`](goal). -/
def count (P : X → Prop) [DecidablePred P] (s : U → X) : ℕ := (univ.filter fun j => P (s j)).card

omit [DecidableEq U] [Fintype X] [DecidableEq X] in
theorem count_comp_perm (P : X → Prop) [DecidablePred P] (σ : Equiv.Perm U) (s : U → X) :
    count P (s ∘ σ) = count P s := by
  unfold count
  refine Finset.card_nbij' σ σ.symm ?_ ?_ ?_ ?_
  · intro j hj; simpa using hj
  · intro j hj; simpa using hj
  · intro j _; simp
  · intro j _; simp

omit [Fintype X] [DecidableEq X] in
/-- The [monomial of the labels satisfying `P`](goal) on [a set of units](hyp:S). -/
lemma mono_pred (P : X → Prop) [DecidablePred P] (S : Finset U) (s : U → X) :
    mono S (fun j => decide (P (s j))) = if S ⊆ univ.filter (fun j => P (s j)) then 1 else 0 := by
  unfold mono
  simp only [decide_eq_true_eq]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h j hj; simpa using h j hj
  · intro h j hj; simpa using h hj

omit [Fintype X] [DecidableEq X] in
/-- [`Σ_{|S'| = m} ∏_{j ∈ S'} [P(s_j)] = C(#{j : P(s_j)}, m)`](goal). -/
theorem sum_mono_powersetCard (P : X → Prop) [DecidablePred P] (m : ℕ) (s : U → X) :
    ∑ S' ∈ powersetCard m (univ : Finset U), mono S' (fun j => decide (P (s j)))
      = ((count P s).choose m : ℝ) := by
  simp only [mono_pred]
  rw [Finset.sum_boole]
  have : (powersetCard m (univ : Finset U)).filter (· ⊆ univ.filter fun j => P (s j))
      = powersetCard m (univ.filter fun j => P (s j)) := by
    ext S'
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨⟨Finset.subset_univ _, h1⟩, h2⟩
  rw [this, Finset.card_powersetCard]
  rfl

omit [DecidableEq X] in
/-- **Exchangeability.** Under [a permutation-invariant design](hyp:hD) and for [a
permutation-invariant statistic](hyp:hh), [`C(n, |S|) · E[∏_{j ∈ S} [P(s_j)] · h] =
E[C(#{j : P(s_j)}, |S|) · h]`](goal). -/
theorem E_mono_mul_inv {D : FiniteDesign (U → X)} (hD : PermInvariant D) (P : X → Prop)
    [DecidablePred P] (h : (U → X) → ℝ) (hh : ∀ (σ : Equiv.Perm U) s, h (s ∘ σ) = h s)
    (S : Finset U) :
    ((Fintype.card U).choose S.card : ℝ) * D.E (fun s => mono S (fun j => decide (P (s j))) * h s)
      = D.E (fun s => ((count P s).choose S.card : ℝ) * h s) := by
  -- every set of the same size gives the same mean
  have hsame : ∀ S' ∈ powersetCard S.card (univ : Finset U),
      D.E (fun s => mono S' (fun j => decide (P (s j))) * h s)
        = D.E (fun s => mono S (fun j => decide (P (s j))) * h s) := by
    intro S' hS'
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S' S (Finset.mem_powersetCard.mp hS').2
    rw [← E_comp_perm hD σ (fun s => mono S' (fun j => decide (P (s j))) * h s)]
    refine D.E_congr fun s => ?_
    simp only [Function.comp_apply, hh σ s]
    congr 1
    unfold mono
    rw [← hσ, Finset.prod_map]
    rfl
  have hsum := Finset.sum_congr rfl hsame
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [← hsum, ← FiniteDesign.E_sum]
  refine D.E_congr fun s => ?_
  rw [← Finset.sum_mul, sum_mono_powersetCard]

omit [DecidableEq X] in
/-- The case `h = 1`: [`C(n, |S|) · E[∏_{j ∈ S} [P(s_j)]] = E[C(#{j : P(s_j)}, |S|)]`](goal)
under [a permutation-invariant design](hyp:hD). -/
theorem E_mono_inv {D : FiniteDesign (U → X)} (hD : PermInvariant D) (P : X → Prop)
    [DecidablePred P] (S : Finset U) :
    ((Fintype.card U).choose S.card : ℝ) * D.E (fun s => mono S (fun j => decide (P (s j))))
      = D.E (fun s => ((count P s).choose S.card : ℝ)) := by
  have h := E_mono_mul_inv hD P (fun _ => 1) (fun _ _ => rfl) S
  simpa using h

/-- [Expectations agree](goal) when [the statistics agree wherever the design puts positive
probability](hyp:h). -/
theorem E_congr_support {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {F G : Ω → ℝ}
    (h : ∀ ω, D.p ω ≠ 0 → F ω = G ω) : D.E F = D.E G := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : D.p ω = 0
  · simp [hω]
  · rw [h ω hω]

end CortezEichhornYu
