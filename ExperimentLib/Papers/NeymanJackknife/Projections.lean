/-
Park & Wager (arXiv:2604.24017v2), §5: the Hoeffding-decomposition algebra behind Theorem 11,
Lemma 12 and Propositions 15 and 16, for an abstract family of commuting projections.

`ProjFamily ι V`: a real vector space `V` with a symmetric nonnegative form and self-adjoint maps
`P A`, `A ⊆ ι`, with `P A ∘ P B = P (A ∪ B)` and `P ∅ = id`. The model is `V` = bounded measurable
functions on a product probability space and `P A f = E[f | W_{−A}]` (`General.lean`). The proofs
use nothing else, so they need no integrability bookkeeping.

* `comp B x = ∑_{C ⊆ B} (−1)^{|B|+|C|} P Cᶜ x`, the Hoeffding component: `sum_comp`, `P_comp`,
  `form_comp` (orthogonality), `nsq_sub_P`, `var_eq`.
* `efronStein_subset`: `λ var x ≤ ∑_A q_A ‖x − P_A x‖²` for `λ ≤ ∑_{A ∋ j} q_A`.
* `bias_bounds` (Lemma 12, bias), `oracle_bounds` (Prop 15), `var_sum_le` and
  `sum_var_P_le` (two steps of Prop 16), for local `x : U → V` (`IsLocal`).
-/
module

public import ExperimentLib.Papers.NeymanJackknife.BiasVariance
public import ExperimentLib.Papers.NeymanJackknife.Covariates

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace NeymanJackknife

/-- [A commuting family of self-adjoint projections](goal) `P A`, `A ⊆ ι`, on a real vector space
with a symmetric nonnegative form: `P A` plays `E[· | W_{−A}]`. -/
structure ProjFamily (ι : Type*) [DecidableEq ι] (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The form `⟨x, y⟩ = E[xy]`. -/
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  form_comm : ∀ x y, form x y = form y x
  form_nonneg : ∀ x, 0 ≤ form x x
  /-- The projection `E[· | W_{−A}]`. -/
  P : Finset ι → V →ₗ[ℝ] V
  P_symm : ∀ A x y, form (P A x) y = form x (P A y)
  P_P : ∀ A B x, P A (P B x) = P (A ∪ B) x
  P_empty : ∀ x, P ∅ x = x

namespace ProjFamily

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : ProjFamily ι V)

/-- [The squared norm `⟨x, x⟩`](goal) of [an element](hyp:x). -/
def nsq (x : V) : ℝ := F.form x x

/-- [The variance `‖x − P_ι x‖²`](goal) of [an element](hyp:x). -/
def var (x : V) : ℝ := F.nsq (x - F.P Finset.univ x)

/-- [The Hoeffding component](goal) `x_B = ∑_{C ⊆ B} (−1)^{|B|+|C|} P_{Cᶜ} x`. -/
noncomputable def comp (B : Finset ι) : V →ₗ[ℝ] V :=
  ∑ C ∈ B.powerset, ((-1 : ℝ) ^ (B.card + C.card)) • F.P Cᶜ

omit [Fintype ι] in
lemma nsq_nonneg (x : V) : 0 ≤ F.nsq x := F.form_nonneg x

omit [Fintype ι] in
lemma nsq_smul (c : ℝ) (x : V) : F.nsq (c • x) = c ^ 2 * F.nsq x := by
  simp only [nsq, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

omit [Fintype ι] in
lemma nsq_neg (x : V) : F.nsq (-x) = F.nsq x := by
  simp only [nsq, map_neg, LinearMap.neg_apply, neg_neg]

omit [Fintype ι] in
lemma nsq_add (x y : V) : F.nsq (x + y) = F.nsq x + 2 * F.form x y + F.nsq y := by
  simp only [nsq, map_add, LinearMap.add_apply, F.form_comm y x]; ring

omit [Fintype ι] in
lemma form_le (x y : V) : F.form x y ≤ (F.nsq x + F.nsq y) / 2 := by
  have h := F.nsq_nonneg (x - y)
  rw [sub_eq_add_neg, nsq_add, nsq_neg, map_neg] at h
  linarith

omit [Fintype ι] in
/-- **Cauchy–Schwarz for sums**: [`‖∑_{i ∈ s} y_i‖² ≤ |s| ∑_{i ∈ s} ‖y_i‖²`](goal). -/
lemma nsq_sum_le {U : Type*} (s : Finset U) (y : U → V) :
    F.nsq (∑ i ∈ s, y i) ≤ s.card * ∑ i ∈ s, F.nsq (y i) := by
  have h : F.nsq (∑ i ∈ s, y i) = ∑ i ∈ s, ∑ j ∈ s, F.form (y i) (y j) := by
    simp only [nsq, map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  rw [h]
  calc ∑ i ∈ s, ∑ j ∈ s, F.form (y i) (y j)
      ≤ ∑ i ∈ s, ∑ j ∈ s, (F.nsq (y i) + F.nsq (y j)) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => F.form_le _ _
    _ = s.card * ∑ i ∈ s, F.nsq (y i) := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

omit [Fintype ι] in
/-- **Pythagoras.** If [`P_A g = g`](hyp:hg), then [`‖x − g‖² = ‖x − P_A x‖² + ‖P_A x −
g‖²`](goal). -/
lemma nsq_sub_eq_add (A : Finset ι) (x g : V) (hg : F.P A g = g) :
    F.nsq (x - g) = F.nsq (x - F.P A x) + F.nsq (F.P A x - g) := by
  have h : F.form (x - F.P A x) (F.P A x - g) = 0 := by
    have hd : F.P A (F.P A x - g) = F.P A x - g := by
      rw [map_sub, F.P_P, Finset.union_self, hg]
    have h0 : F.P A (x - F.P A x) = 0 := by rw [map_sub, F.P_P, Finset.union_self, sub_self]
    have := F.P_symm A (x - F.P A x) (F.P A x - g)
    rw [h0, hd, map_zero, LinearMap.zero_apply] at this
    exact this.symm
  have e : x - g = (x - F.P A x) + (F.P A x - g) := by abel
  rw [e, nsq_add, h]; ring

lemma comp_apply (B : Finset ι) (x : V) :
    F.comp B x = ∑ C ∈ B.powerset, ((-1 : ℝ) ^ (B.card + C.card)) • F.P Cᶜ x := by
  simp [comp, LinearMap.sum_apply]

/-- [`x = ∑_B x_B`](goal). -/
theorem sum_comp (x : V) : ∑ B : Finset ι, F.comp B x = x := by
  simp only [comp_apply]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun C => Finset.univ.filter (C ⊆ ·))
    (h := fun B C => by simp [Finset.mem_powerset])]
  have hinner : ∀ C : Finset ι,
      (∑ B ∈ Finset.univ.filter (C ⊆ ·), (-1 : ℝ) ^ (B.card + C.card))
        = if C = Finset.univ then 1 else 0 := by
    intro C
    have hbij : (∑ B ∈ Finset.univ.filter (C ⊆ ·), (-1 : ℝ) ^ (B.card + C.card))
        = ∑ T ∈ (Cᶜ).powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij' (fun B _ => B \ C) (fun T _ => T ∪ C) ?_ ?_ ?_ ?_ ?_
      · intro B _; simp [Finset.mem_powerset, Finset.subset_iff]
      · intro T _; simp
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        exact Finset.sdiff_union_of_subset hB
      · intro T hT
        rw [Finset.mem_powerset] at hT
        exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_of_subset_left hT disjoint_compl_left)
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        have hcard : B.card = (B \ C).card + C.card := by
          rw [Finset.card_sdiff_of_subset hB, Nat.sub_add_cancel (Finset.card_le_card hB)]
        rw [hcard, add_assoc, pow_add, ← two_mul, pow_mul]
        simp
    rw [hbij]
    have hcast : (∑ T ∈ (Cᶜ).powerset, (-1 : ℝ) ^ T.card)
        = ((∑ T ∈ (Cᶜ).powerset, (-1 : ℤ) ^ T.card : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Finset.sum_powerset_neg_one_pow_card (x := Cᶜ)]
    simp [Finset.compl_eq_empty_iff]
  have : ∀ C : Finset ι, (∑ B ∈ Finset.univ.filter (C ⊆ ·),
      ((-1 : ℝ) ^ (B.card + C.card)) • F.P Cᶜ x)
        = (if C = Finset.univ then (1 : ℝ) else 0) • F.P Cᶜ x := by
    intro C; rw [← hinner C, Finset.sum_smul]
  simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.compl_univ, F.P_empty]

/-- [`P_A x_B = x_B` if `A` and `B` are disjoint, and `0` otherwise](goal). -/
theorem P_comp (x : V) (A B : Finset ι) :
    F.P A (F.comp B x) = if Disjoint A B then F.comp B x else 0 := by
  have hexp : F.P A (F.comp B x)
      = ∑ C ∈ B.powerset, ((-1 : ℝ) ^ (B.card + C.card)) • F.P (A ∪ Cᶜ) x := by
    simp only [comp_apply, map_sum, map_smul, F.P_P]
  rw [hexp]
  split_ifs with hAB
  · rw [comp_apply]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_powerset] at hC
    have : A ∪ Cᶜ = Cᶜ := by
      apply Finset.union_eq_right.mpr
      intro i hi
      rw [Finset.mem_compl]
      exact fun hiC => Finset.disjoint_left.mp hAB hi (hC hiC)
    rw [this]
  · obtain ⟨j, hjA, hjB⟩ := Finset.not_disjoint_iff.mp hAB
    refine Finset.sum_involution (fun C _ => if j ∈ C then C.erase j else insert j C)
      ?_ ?_ ?_ ?_
    · intro C hC
      have hset : A ∪ (if j ∈ C then C.erase j else insert j C)ᶜ = A ∪ Cᶜ := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [hjA]
        · split_ifs <;> simp [hij]
      rw [hset, ← add_smul]
      convert zero_smul ℝ _
      split_ifs with hjC
      · have hc : (C.erase j).card + 1 = C.card := Finset.card_erase_add_one hjC
        rw [← hc, ← add_assoc, pow_succ]; ring
      · rw [Finset.card_insert_of_notMem hjC, ← add_assoc, pow_succ]; ring
    · intro C _ _
      split_ifs with hjC
      · exact fun h => Finset.notMem_erase j C (by rw [h]; exact hjC)
      · exact fun h => hjC (by rw [← h]; exact Finset.mem_insert_self j C)
    · intro C hC
      rw [Finset.mem_powerset] at hC ⊢
      split_ifs
      · exact (Finset.erase_subset j C).trans hC
      · exact Finset.insert_subset hjB hC
    · intro C _
      by_cases hjC : j ∈ C
      · rw [ite_eq_left hjC, ite_eq_right (Finset.notMem_erase j C), Finset.insert_erase hjC]
      · rw [ite_eq_right hjC, ite_eq_left (Finset.mem_insert_self j C), Finset.erase_insert hjC]

/-- **Orthogonality**: [`⟨x_B, y_{B'}⟩ = 0`](goal) for [`B ≠ B'`](hyp:hBB). -/
theorem form_comp (x y : V) (B B' : Finset ι) (hBB : B ≠ B') :
    F.form (F.comp B x) (F.comp B' y) = 0 := by
  have key : ∀ (x y : V) (B B' : Finset ι) (j : ι), j ∈ B → j ∉ B' →
      F.form (F.comp B x) (F.comp B' y) = 0 := by
    intro x y B B' j hjB hjB'
    have h1 : F.P {j} (F.comp B' y) = F.comp B' y := by
      rw [P_comp, ite_eq_left (Finset.disjoint_singleton_left.mpr hjB')]
    have h2 : F.P {j} (F.comp B x) = 0 := by
      rw [P_comp, ite_eq_right (fun h => Finset.disjoint_singleton_left.mp h hjB)]
    rw [← h1, ← F.P_symm, h2, map_zero, LinearMap.zero_apply]
  by_cases h : B ⊆ B'
  · obtain ⟨j, hjB', hjB⟩ := Finset.not_subset.mp
      (fun h' : B' ⊆ B => hBB (Finset.Subset.antisymm h h'))
    rw [F.form_comm]
    exact key y x B' B j hjB' hjB
  · obtain ⟨j, hjB, hjB'⟩ := Finset.not_subset.mp h
    exact key x y B B' j hjB hjB'

/-- [`‖∑_{B ∈ T} x_B‖² = ∑_{B ∈ T} ‖x_B‖²`](goal). -/
lemma nsq_sum_comp (x : V) (T : Finset (Finset ι)) :
    F.nsq (∑ B ∈ T, F.comp B x) = ∑ B ∈ T, F.nsq (F.comp B x) := by
  simp only [nsq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_eq_single B]
  · intro B' _ hne; exact F.form_comp x x B' B hne
  · intro h; exact absurd hB h

/-- [`‖x − P_A x‖² = ∑_{B ∩ A ≠ ∅} ‖x_B‖²`](goal). -/
theorem nsq_sub_P (x : V) (A : Finset ι) :
    F.nsq (x - F.P A x)
      = ∑ B ∈ Finset.univ.filter (fun B => ¬ Disjoint A B), F.nsq (F.comp B x) := by
  rw [← nsq_sum_comp]
  congr 1
  have h1 : F.P A x = ∑ B : Finset ι, if Disjoint A B then F.comp B x else 0 := by
    conv_lhs => rw [← F.sum_comp x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun B _ => F.P_comp x A B
  have h2 := F.sum_comp x
  calc x - F.P A x = ∑ B : Finset ι, (F.comp B x - if Disjoint A B then F.comp B x else 0) := by
        rw [Finset.sum_sub_distrib, h2, h1]
    _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases hB : Disjoint A B <;> simp [hB]

/-- [`var x = ∑_{B ≠ ∅} ‖x_B‖²`](goal). -/
theorem var_eq (x : V) :
    F.var x = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty), F.nsq (F.comp B x) := by
  rw [var, nsq_sub_P]
  refine Finset.sum_congr (Finset.filter_congr fun B _ => ?_) fun _ _ => rfl
  simp [Finset.not_disjoint_iff, Finset.Nonempty]

/-- [`‖x‖² = var x + ‖P_ι x‖²`](goal). -/
lemma nsq_eq_var_add (x : V) : F.nsq x = F.var x + F.nsq (F.P Finset.univ x) := by
  have h := F.nsq_sub_eq_add Finset.univ x 0 (map_zero _)
  simpa [var] using h

/-- **The subset Efron–Stein inequality.** For [nonnegative weights](hyp:hq) and [`λ` at most every
inclusion weight](hyp:hlam), [`λ var x ≤ ∑_A q_A ‖x − P_A x‖²`](goal). -/
theorem efronStein_subset (x : V) (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (lam : ℝ)
    (hlam : ∀ j, lam ≤ ∑ A ∈ Finset.univ.filter (j ∈ ·), q A) :
    lam * F.var x ≤ ∑ A, q A * F.nsq (x - F.P A x) := by
  set e : Finset ι → ℝ := fun B => F.nsq (F.comp B x)
  have he : ∀ B, 0 ≤ e B := fun B => F.nsq_nonneg _
  simp only [nsq_sub_P, Finset.mul_sum]
  have hswap : ∑ A : Finset ι, ∑ B ∈ Finset.univ.filter (fun B => ¬ Disjoint A B), q A * e B
      = ∑ B : Finset ι, e B * ∑ A ∈ Finset.univ.filter (fun A => ¬ Disjoint A B), q A := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  rw [hswap, var_eq, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun B _ => ?_
  split_ifs with hB
  · obtain ⟨j, hj⟩ := hB
    have hsub : ∑ A ∈ Finset.univ.filter (j ∈ ·), q A
        ≤ ∑ A ∈ Finset.univ.filter (fun A => ¬ Disjoint A B), q A := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ => hq A
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
      exact Finset.not_disjoint_iff.mpr ⟨j, hA, hj⟩
    calc lam * e B = e B * lam := mul_comm _ _
      _ ≤ e B * ∑ A ∈ Finset.univ.filter (fun A => ¬ Disjoint A B), q A :=
        mul_le_mul_of_nonneg_left ((hlam j).trans hsub) (he B)
  · exact mul_nonneg (he B) (Finset.sum_nonneg fun A _ => hq A)

/-! ### Local elements -/

/-- [`x` is a function of `W_N`](goal): `P_A x = x` whenever `A` misses `N`. -/
def IsLocal (N : Finset ι) (x : V) : Prop := ∀ A, Disjoint A N → F.P A x = x

/-- If [`x` is local to `N`](hyp:hx) and [`B ⊄ N`](hyp:hB), then [`x_B = 0`](goal). -/
theorem comp_eq_zero {N : Finset ι} {x : V} (hx : F.IsLocal N x) {B : Finset ι} (hB : ¬ B ⊆ N) :
    F.comp B x = 0 := by
  obtain ⟨j, hjB, hjN⟩ := Finset.not_subset.mp hB
  have h1 : F.P {j} (F.comp B x) = F.comp B x := by
    simp only [comp_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [F.P_P, Finset.union_comm, ← F.P_P, hx {j} (Finset.disjoint_singleton_left.mpr hjN)]
  rw [← h1, P_comp, ite_eq_right (fun h => Finset.disjoint_singleton_left.mp h hjB)]

omit [Fintype ι] in
lemma IsLocal.P {N : Finset ι} {x : V} (hx : F.IsLocal N x) (A : Finset ι) :
    F.IsLocal N (F.P A x) := fun B hB => by
  rw [F.P_P, Finset.union_comm, ← F.P_P, hx B hB]

section Units

variable {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]
  (N : U → Finset ι) (pt : ι → κ) (x : U → V) (hx : ∀ i, F.IsLocal (N i) (x i))

include hx

omit [DecidableEq U] in
/-- [`‖∑_{i ∈ s} c_i (x_i)_B‖² ≤ h_⋆ ∑_{i ∈ s, B ⊆ N_i} c_i² ‖(x_i)_B‖²`](goal) for [nonempty
`B`](hyp:hB). -/
lemma nsq_sum_comp_le (c : U → ℝ) (s : Finset U) {B : Finset ι} (hB : B.Nonempty) :
    F.nsq (∑ i ∈ s, c i • F.comp B (x i))
      ≤ (hStar N : ℝ) * ∑ i ∈ s.filter (fun i => B ⊆ N i), c i ^ 2 * F.nsq (F.comp B (x i)) := by
  have h1 : ∑ i ∈ s, c i • F.comp B (x i)
      = ∑ i ∈ s.filter (fun i => B ⊆ N i), c i • F.comp B (x i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [F.comp_eq_zero (hx i) h, smul_zero]
  rw [h1]
  refine (F.nsq_sum_le _ _).trans ?_
  simp only [nsq_smul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_subset_le_hStar N s hB)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (F.nsq_nonneg _))

omit [DecidableEq U] in
/-- [`var(∑_{i ∈ s} x_i) ≤ h_⋆ ∑_{i ∈ s} var x_i`](goal) for [local `x_i`](hyp:hx). -/
theorem var_sum_le (s : Finset U) :
    F.var (∑ i ∈ s, x i) ≤ (hStar N : ℝ) * ∑ i ∈ s, F.var (x i) := by
  simp only [var_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun B hB => ?_
  have h := F.nsq_sum_comp_le N x hx (fun _ => 1) s (Finset.mem_filter.mp hB).2
  simp only [one_smul, one_pow, one_mul] at h
  rw [map_sum]
  refine h.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (F.nsq_nonneg _)

/-- [One Hoeffding component of the bias of Lemma 12](goal): for [nonempty `B`](hyp:hB), the
excess lies in `[0, h_⋆ ∑_i c_i ‖(x_i)_B‖²]`, `c_i = biasCoef N pt i`. -/
theorem perB (B : Finset ι) (hB : B.Nonempty) :
    0 ≤ ∑ k, F.nsq (∑ i, coef N pt k i • F.comp B (x i))
        - F.nsq (∑ i, (1 / (Fintype.card U : ℝ)) • F.comp B (x i))
    ∧ ∑ k, F.nsq (∑ i, coef N pt k i • F.comp B (x i))
        - F.nsq (∑ i, (1 / (Fintype.card U : ℝ)) • F.comp B (x i))
      ≤ (hStar N : ℝ) * ∑ i, biasCoef N pt i * F.nsq (F.comp B (x i)) := by
  obtain ⟨j, hj⟩ := id hB
  set S := Finset.univ.filter (fun i : U => B ⊆ N i)
  have hk0 : ∀ i ∈ S, i ∈ halo N (part pt (pt j)) := by
    intro i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_halo_iff]
    exact Finset.not_disjoint_iff.mpr ⟨j, hi hj, (mem_part pt _ j).mpr rfl⟩
  have hfirst : F.nsq (∑ i, coef N pt (pt j) i • F.comp B (x i))
      = F.nsq (∑ i, (1 / (Fintype.card U : ℝ)) • F.comp B (x i)) := by
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : B ⊆ N i
    · rw [coef, ite_eq_left (hk0 i (by simp [S, hi]))]
    · rw [F.comp_eq_zero (hx i) hi, smul_zero, smul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (pt j)), hfirst, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ => F.nsq_nonneg _, ?_⟩
  calc ∑ k ∈ Finset.univ.erase (pt j), F.nsq (∑ i, coef N pt k i • F.comp B (x i))
      ≤ ∑ k ∈ Finset.univ.erase (pt j),
          (hStar N : ℝ) * ∑ i ∈ S, coef N pt k i ^ 2 * F.nsq (F.comp B (x i)) :=
        Finset.sum_le_sum fun k _ => F.nsq_sum_comp_le N x hx (coef N pt k) Finset.univ hB
    _ = (hStar N : ℝ) * ∑ i ∈ S, F.nsq (F.comp B (x i))
          * ∑ k ∈ Finset.univ.erase (pt j), coef N pt k i ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ ≤ (hStar N : ℝ) * ∑ i ∈ S, F.nsq (F.comp B (x i)) * biasCoef N pt i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sum_erase_coef_sq_le N pt i _ (hk0 i hi)) (F.nsq_nonneg _))
          (Nat.cast_nonneg _)
    _ ≤ (hStar N : ℝ) * ∑ i, biasCoef N pt i * F.nsq (F.comp B (x i)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        simp only [mul_comm (F.nsq _) (biasCoef N pt _)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ => mul_nonneg (biasCoef_nonneg N pt i) (F.nsq_nonneg _)

/-- **Lemma 12, bias, abstract form.** For [local `x_i`](hyp:hx) with [`var x_i ≤ C²`](hyp:hC),
`Z_k = ∑_i coef_{k,i} x_i` and `T = n⁻¹ ∑_i x_i`, [`0 ≤ ∑_k ‖Z_k‖² − var T − ∑_k ‖P_ι Z_k‖² ≤ (C²
h_⋆/n²)(∑_i (ν_i − 1)⁺ + ∑_k |D_k|²/(n − |D_k|))`](goal). -/
theorem bias_bounds (C : ℝ) (hC : ∀ i, F.var (x i) ≤ C ^ 2) :
    0 ≤ ∑ k, F.nsq (∑ i, coef N pt k i • x i)
        - F.var (∑ i, (1 / (Fintype.card U : ℝ)) • x i)
        - ∑ k, F.nsq (F.P Finset.univ (∑ i, coef N pt k i • x i))
    ∧ ∑ k, F.nsq (∑ i, coef N pt k i • x i)
        - F.var (∑ i, (1 / (Fintype.card U : ℝ)) • x i)
        - ∑ k, F.nsq (F.P Finset.univ (∑ i, coef N pt k i • x i))
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * (∑ i, ((nu N pt i - 1 : ℕ) : ℝ)
        + ∑ k, ((halo N (part pt k)).card : ℝ) ^ 2
            / ((Fintype.card U : ℝ) - (halo N (part pt k)).card)) := by
  have hgap : ∑ k, F.nsq (∑ i, coef N pt k i • x i)
        - F.var (∑ i, (1 / (Fintype.card U : ℝ)) • x i)
        - ∑ k, F.nsq (F.P Finset.univ (∑ i, coef N pt k i • x i))
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (∑ k, F.nsq (∑ i, coef N pt k i • F.comp B (x i))
            - F.nsq (∑ i, (1 / (Fintype.card U : ℝ)) • F.comp B (x i))) := by
    simp only [F.nsq_eq_var_add (∑ i, coef N pt _ i • x i), var_eq, map_sum, map_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ)]
    ring
  rw [hgap]
  refine ⟨Finset.sum_nonneg fun B hB => (F.perB N pt x hx B (Finset.mem_filter.mp hB).2).1, ?_⟩
  calc _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty), (hStar N : ℝ)
          * ∑ i, biasCoef N pt i * F.nsq (F.comp B (x i)) :=
        Finset.sum_le_sum fun B hB => (F.perB N pt x hx B (Finset.mem_filter.mp hB).2).2
    _ = (hStar N : ℝ) * ∑ i, biasCoef N pt i * F.var (x i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, var_eq]
    _ ≤ (hStar N : ℝ) * ∑ i, biasCoef N pt i * C ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hC i) (biasCoef_nonneg N pt i)) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul, sum_biasCoef]
        ring

omit hx in
omit [Fintype U] [DecidableEq U] in
/-- [`∑_k ‖y − P_{V_k} y‖² − var y = ∑_{B ≠ ∅} (#{k : B ∩ V_k ≠ ∅} − 1) ‖y_B‖²`](goal). -/
theorem oracle_sub_var (y : V) :
    ∑ k, F.nsq (y - F.P (part pt k) y) - F.var y
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          ((partCount pt B : ℝ) - 1) * F.nsq (F.comp B y) := by
  have h : ∑ k, F.nsq (y - F.P (part pt k) y)
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (partCount pt B : ℝ) * F.nsq (F.comp B y) := by
    simp only [nsq_sub_P, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with hB
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB; simp
  rw [h, var_eq, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun B _ => by ring

omit hx in
omit [Fintype U] [DecidableEq U] in
/-- [`var y ≤ ∑_k ‖y − P_{V_k} y‖²`](goal). -/
theorem var_le_oracle (y : V) : F.var y ≤ ∑ k, F.nsq (y - F.P (part pt k) y) := by
  have h := F.oracle_sub_var pt y
  have : 0 ≤ ∑ k, F.nsq (y - F.P (part pt k) y) - F.var y := by
    rw [h]
    refine Finset.sum_nonneg fun B hB => mul_nonneg ?_ (F.nsq_nonneg _)
    have h1 : (1 : ℝ) ≤ partCount pt B := by
      exact_mod_cast one_le_partCount pt (Finset.mem_filter.mp hB).2
    linarith
  linarith

omit [DecidableEq U] in
/-- **Proposition 15, abstract form.** For [local `x_i`](hyp:hx) with [`var x_i ≤ C²`](hyp:hC) and
`T = n⁻¹ ∑_i x_i`, [`0 ≤ ∑_k ‖T − P_{V_k} T‖² − var T ≤ (C² h_⋆/n²) ∑_i (ν_i − 1)⁺`](goal). -/
theorem oracle_bounds (C : ℝ) (hC : ∀ i, F.var (x i) ≤ C ^ 2) (T : V)
    (hT : T = ∑ i, (1 / (Fintype.card U : ℝ)) • x i) :
    0 ≤ ∑ k, F.nsq (T - F.P (part pt k) T) - F.var T
    ∧ ∑ k, F.nsq (T - F.P (part pt k) T) - F.var T
      ≤ C ^ 2 * hStar N / (Fintype.card U : ℝ) ^ 2 * ∑ i, ((nu N pt i - 1 : ℕ) : ℝ) := by
  refine ⟨sub_nonneg.mpr (F.var_le_oracle pt T), ?_⟩
  set n : ℝ := (Fintype.card U : ℝ)
  set h : ℝ := (hStar N : ℝ)
  set t : U → ℝ := fun i => ((nu N pt i - 1 : ℕ) : ℝ)
  have ht : ∀ i, 0 ≤ t i := fun i => Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  rw [oracle_sub_var]
  have hB : ∀ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
      ((partCount pt B : ℝ) - 1) * F.nsq (F.comp B T)
        ≤ (1 / n) ^ 2 * h * ∑ i, t i * F.nsq (F.comp B (x i)) := by
    intro B hBmem
    have hBne := (Finset.mem_filter.mp hBmem).2
    set S := Finset.univ.filter (fun i => B ⊆ N i)
    have h1 := one_le_partCount pt hBne
    have h1' : (0 : ℝ) ≤ (partCount pt B : ℝ) - 1 := by
      have : (1 : ℝ) ≤ partCount pt B := by exact_mod_cast h1
      linarith
    have he : F.nsq (F.comp B T) ≤ h * ∑ i ∈ S, (1 / n) ^ 2 * F.nsq (F.comp B (x i)) := by
      rw [hT, map_sum]
      simp only [map_smul]
      exact F.nsq_sum_comp_le N x hx (fun _ => 1 / n) Finset.univ hBne
    have hct : ∀ i ∈ S, (partCount pt B : ℝ) - 1 ≤ t i := by
      intro i hi
      have hle := partCount_le_nu N pt (Finset.mem_filter.mp hi).2
      have hcast : ((nu N pt i - 1 : ℕ) : ℝ) + 1 = nu N pt i := by
        exact_mod_cast Nat.sub_add_cancel (h1.trans hle)
      have : (partCount pt B : ℝ) ≤ nu N pt i := by exact_mod_cast hle
      simp only [t]; linarith
    calc ((partCount pt B : ℝ) - 1) * F.nsq (F.comp B T)
        ≤ ((partCount pt B : ℝ) - 1) * (h * ∑ i ∈ S, (1 / n) ^ 2 * F.nsq (F.comp B (x i))) :=
          mul_le_mul_of_nonneg_left he h1'
      _ = (1 / n) ^ 2 * h * ∑ i ∈ S, ((partCount pt B : ℝ) - 1) * F.nsq (F.comp B (x i)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (1 / n) ^ 2 * h * ∑ i ∈ S, t i * F.nsq (F.comp B (x i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (hct i hi) (F.nsq_nonneg _)) (by positivity)
      _ ≤ (1 / n) ^ 2 * h * ∑ i, t i * F.nsq (F.comp B (x i)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun i _ _ => mul_nonneg (ht i) (F.nsq_nonneg _))
            (by positivity)
  calc _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (1 / n) ^ 2 * h * ∑ i, t i * F.nsq (F.comp B (x i)) := Finset.sum_le_sum hB
    _ = (1 / n) ^ 2 * h * ∑ i, t i * F.var (x i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [var_eq, Finset.mul_sum]
    _ ≤ (1 / n) ^ 2 * h * ∑ i, t i * C ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hC i) (ht i)) (by positivity)
    _ = C ^ 2 * h / n ^ 2 * ∑ i, t i := by
        rw [← Finset.sum_mul]; ring

omit hx in
omit [Fintype U] [DecidableEq U] in
/-- [`∑_{k : i ∈ D_k} var(P_{V_k} y) ≤ (ν_i − 1) var y`](goal) for [`y` local to
`N_i`](hyp:hy). -/
theorem sum_var_P_le (i : U) (y : V) (hy : F.IsLocal (N i) y) :
    ∑ k ∈ Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k)), F.var (F.P (part pt k) y)
      ≤ ((nu N pt i : ℝ) - 1) * F.var y := by
  set K := Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k))
  have hpy : ∀ A, F.var y = F.nsq (y - F.P A y) + F.var (F.P A y) := fun A => by
    have hu : ∀ z, F.P A (F.P Finset.univ z) = F.P Finset.univ z := fun z => by
      rw [F.P_P, Finset.union_eq_right.mpr (Finset.subset_univ A)]
    have h := F.nsq_sub_eq_add A y (F.P Finset.univ y) (hu y)
    rw [var, h, var, F.P_P, Finset.union_eq_left.mpr (Finset.subset_univ A)]
  have hsum : ∑ k ∈ K, F.var (F.P (part pt k) y)
      = ∑ k ∈ K, (F.var y - F.nsq (y - F.P (part pt k) y)) :=
    Finset.sum_congr rfl fun k _ => by rw [hpy (part pt k)]; ring
  have hK : ∑ k ∈ K, F.nsq (y - F.P (part pt k) y) = ∑ k, F.nsq (y - F.P (part pt k) y) := by
    refine Finset.sum_filter_of_ne fun k _ hk hdis => hk ?_
    rw [hy _ hdis.symm, sub_self]
    simp [nsq]
  have hP := F.var_le_oracle pt y
  rw [hsum, Finset.sum_sub_distrib, hK, Finset.sum_const, nsmul_eq_mul]
  have : (K.card : ℝ) = nu N pt i := rfl
  rw [this]
  linarith

end Units

end ProjFamily

end NeymanJackknife
end ExperimentLib
