/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), §3: the staggered completely randomized design
CRD(`k`) and the unbiasedness half of Theorem `thm:ga_cr_var`.

* `desc k m = ∏_{i < m} (k − i)` and `choose_mul_factorial`: `C(k, m) · m! = desc k m`, so
  `C(k, m)/C(n, m) = [k/n]^m` (the paper's bracket notation, eq. `eq:bracket_def`).
* `crdPoly n m = (1/desc n m) ∏_{i<m} (n X − i)`: a polynomial of degree at most `m` with
  `crdPoly n m (k/n) = [k/n]^m`, value 1 at 1 and 0 at 0 (for `1 ≤ m ≤ n`). So the expected
  outcome curve `F_C(k/n)` is a polynomial of degree at most `β` in the treated fraction.
* `Counts T n`: monotone treatment counts `k_0 ≤ ⋯ ≤ k_T ≤ n`.
* `Counts.design`: the staggered CRD, uniform over entry-stage vectors whose stage-`t` treated
  count is `k_t` for every `t ≤ T` (equivalently: `k_1` units at random, then `k_2 − k_1` more
  among the rest, …). `support_nonempty` builds one such vector.
* `Counts.E_mono`: the stage-`t` marginal is complete randomization, `E[∏_S z^t] = [k_t/n]^{|S|}`.
* `unbiased_crd` (**Theorem `thm:ga_cr_var`, unbiasedness**): with distinct `k_t/n` and a
  model of degree `β ≤ T`, `E[TTÊ_PI(k/n)] = TTE`. As for BRD, `k_0 = 0` and `T = β` are not
  needed.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Exchange
public import ExperimentLib.Papers.CortezEichhornYu.Unbiased
public import Mathlib.Data.Fintype.Fin

@[expose] public section

open scoped BigOperators
open Finset Polynomial
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

/-- The [descending product](goal) `∏_{i < m} (k − i)` of [a real](hyp:k) and [a length](hyp:m). -/
noncomputable def desc (k : ℝ) (m : ℕ) : ℝ := ∏ i ∈ range m, (k - i)

lemma cast_descFactorial (k m : ℕ) : ((k.descFactorial m : ℕ) : ℝ) = desc k m := by
  induction m with
  | zero => simp [desc]
  | succ m ih =>
    rw [Nat.descFactorial_succ, desc, Finset.prod_range_succ, ← desc, ← ih]
    by_cases h : m ≤ k
    · push_cast [Nat.cast_sub h]; ring
    · have h0 : k.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

/-- [`C(k, m) · m! = ∏_{i<m} (k − i)`](goal). -/
lemma choose_mul_factorial (k m : ℕ) : ((k.choose m : ℕ) : ℝ) * m.factorial = desc k m := by
  rw [← cast_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

lemma desc_pos {n m : ℕ} (h : m ≤ n) : 0 < desc n m :=
  Finset.prod_pos fun i hi => by
    have := Finset.mem_range.mp hi
    have : (i : ℝ) < n := by exact_mod_cast (by omega : i < n)
    linarith

/-- [`C(k, m)/C(n, m) = ∏_{i<m} (k − i)/(n − i)`](goal). -/
lemma choose_div_choose (k n m : ℕ) :
    ((k.choose m : ℕ) : ℝ) / (n.choose m : ℕ) = desc k m / desc n m := by
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [← choose_mul_factorial, ← choose_mul_factorial, mul_div_mul_right _ _ hf]

/-- The [CRD moment polynomial](goal) `(1/desc n m) ∏_{i<m} (n X − i)` for [population
size](hyp:n) and [degree](hyp:m). -/
noncomputable def crdPoly (n m : ℕ) : ℝ[X] :=
  C (1 / desc n m) * ∏ i ∈ range m, (C (n : ℝ) * X - C (i : ℝ))

lemma crdPoly_natDegree (n m : ℕ) : (crdPoly n m).natDegree ≤ m := by
  unfold crdPoly
  have hf : ∀ i ∈ range m, (C (n : ℝ) * X - C (i : ℝ)).natDegree ≤ 1 := fun i _ => by
    rw [natDegree_sub_C]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc (C (1 / desc n m) * ∏ i ∈ range m, (C (n : ℝ) * X - C (i : ℝ))).natDegree
      ≤ (∏ i ∈ range m, (C (n : ℝ) * X - C (i : ℝ))).natDegree := natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ range m, (C (n : ℝ) * X - C (i : ℝ)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ range m, 1 :=
        Finset.sum_le_sum (f := fun i : ℕ => (C (n : ℝ) * X - C (i : ℝ)).natDegree) hf
    _ = m := by simp

lemma crdPoly_eval (n m : ℕ) (y : ℝ) :
    (crdPoly n m).eval y = desc (n * y) m / desc n m := by
  unfold crdPoly desc
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

lemma crdPoly_eval_frac {n : ℕ} (hn : n ≠ 0) (m k : ℕ) :
    (crdPoly n m).eval ((k : ℝ) / n) = desc k m / desc n m := by
  rw [crdPoly_eval]
  congr 2
  field_simp

lemma crdPoly_one_sub_zero {n m : ℕ} (hm : m ≤ n) :
    (crdPoly n m).eval 1 - (crdPoly n m).eval 0 = if m = 0 then 0 else 1 := by
  rw [crdPoly_eval, crdPoly_eval, mul_one, mul_zero, div_self (desc_pos hm).ne']
  by_cases h : m = 0
  · subst h; simp [desc]
  · simp only [h, ↓reduceIte]
    have : desc 0 m = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero h)) (by simp)
    rw [this]; simp

/-- [Monotone treatment counts](goal) `k_0 ≤ ⋯ ≤ k_T` for [`T + 1` stages](hyp:T). -/
structure Counts (T : ℕ) where
  /-- The stage-`t` number of treated units. -/
  k : ℕ → ℕ
  k_mono : Monotone k

namespace Counts

variable {T : ℕ}

/-- The [treated count at stage `t`](goal) of [entry stages](hyp:s). -/
def cnt {U : Type*} [Fintype U] (t : ℕ) (s : U → Fin (T + 2)) : ℕ :=
  count (fun v : Fin (T + 2) => (v : ℕ) ≤ t) s

variable (κ : Counts T) (U : Type*) [Fintype U] [DecidableEq U]

/-- The [support of the staggered CRD](goal): entry-stage vectors of [the units](hyp:U) with
[treated count `k_t`](hyp:κ) at every stage `t ≤ T`. -/
def support : Finset (U → Fin (T + 2)) :=
  univ.filter fun s => ∀ t : Fin (T + 1), cnt (t : ℕ) s = κ.k t

/-- The entry stage `#{t ≤ T : k_t ≤ m}` of the unit of rank `m`. -/
def rank (m : ℕ) : ℕ := ((range (T + 1)).filter fun t => κ.k t ≤ m).card

lemma rank_le (m : ℕ) : κ.rank m ≤ T + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma rank_le_iff {m t : ℕ} (ht : t ≤ T) : κ.rank m ≤ t ↔ m < κ.k t := by
  unfold rank
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have hsub : range (t + 1) ⊆ (range (T + 1)).filter fun t' => κ.k t' ≤ m := by
      intro t' ht'
      have := Finset.mem_range.mp ht'
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (κ.k_mono (by omega)).trans hk⟩
    have := Finset.card_le_card hsub
    simp at this
    omega
  · intro h
    have hsub : ((range (T + 1)).filter fun t' => κ.k t' ≤ m) ⊆ range t := by
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_range] at ht' ⊢
      by_contra h'
      have := κ.k_mono (by omega : t ≤ t')
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-- A [vector in the support](goal) when [`k_T ≤ n`](hyp:hκ): rank the units, and give the unit
of rank `m` the entry stage `#{t ≤ T : k_t ≤ m}`. -/
theorem support_nonempty (hκ : κ.k T ≤ Fintype.card U) : (κ.support U).Nonempty := by
  let e := Fintype.equivFin U
  let s : U → Fin (T + 2) := fun j => ⟨κ.rank (e j), by have := κ.rank_le (e j); omega⟩
  refine ⟨s, ?_⟩
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  intro t
  have ht' : (t : ℕ) ≤ T := Nat.lt_succ_iff.mp t.isLt
  unfold cnt count
  have hfilt : (univ.filter fun j => ((s j : Fin (T + 2)) : ℕ) ≤ t)
      = univ.filter fun j => ((e j : Fin (Fintype.card U)) : ℕ) < κ.k t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
    exact κ.rank_le_iff ht'
  rw [hfilt]
  have hcard : (univ.filter fun j => ((e j : Fin (Fintype.card U)) : ℕ) < κ.k t).card
      = (univ.filter fun i : Fin (Fintype.card U) => (i : ℕ) < κ.k t).card := by
    refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro i hi; simpa using hi
    · intro j _; simp
    · intro i _; simp
  rw [hcard, Fin.card_filter_val_lt]
  exact min_eq_right ((κ.k_mono ht').trans hκ)

/-- The [staggered completely randomized design](goal) CRD(`k`) on [the units](hyp:U): uniform
on [the support](hyp:κ), for [`k_T ≤ n`](hyp:hκ). -/
noncomputable def design (hκ : κ.k T ≤ Fintype.card U) : FiniteDesign (U → Fin (T + 2)) where
  p s := if s ∈ κ.support U then 1 / (κ.support U).card else 0
  p_nonneg s := by split_ifs <;> positivity
  p_sum := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have : ((κ.support U).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (κ.support_nonempty U hκ)).ne'
    field_simp

variable {U}

omit [DecidableEq U] in
lemma cnt_comp_perm (t : ℕ) (σ : Equiv.Perm U) (s : U → Fin (T + 2)) :
    cnt t (s ∘ σ) = cnt t s := count_comp_perm _ σ s

variable (hκ : κ.k T ≤ Fintype.card U)

/-- [The staggered CRD is permutation invariant](goal). -/
theorem permInvariant : PermInvariant (κ.design U hκ) := by
  intro σ s
  simp only [design, support, Finset.mem_filter, Finset.mem_univ, true_and, cnt_comp_perm]

lemma mem_support_of_p {s : U → Fin (T + 2)} (h : (κ.design U hκ).p s ≠ 0) :
    s ∈ κ.support U := by
  by_contra hs
  exact h (by simp [design, hs])

/-- **Stage marginals of the staggered CRD.** [`C(n, |S|) E[∏_S z^t] = C(k_t, |S|)`](goal) for
[a stage `t ≤ T`](hyp:ht): the stage-`t` assignment is complete randomization with `k_t`
treated. -/
theorem choose_mul_E_mono (S : Finset U) {t : ℕ} (ht : t ≤ T) :
    ((Fintype.card U).choose S.card : ℝ) * (κ.design U hκ).E (fun s => mono S (treat t s))
      = ((κ.k t).choose S.card : ℝ) := by
  have h := E_mono_inv (κ.permInvariant hκ) (fun v : Fin (T + 2) => (v : ℕ) ≤ t) S
  change _ * (κ.design U hκ).E (fun s => mono S (fun j => decide ((s j : ℕ) ≤ t))) = _
  rw [h, E_congr_support (κ.design U hκ) (G := fun _ => ((κ.k t).choose S.card : ℝ)),
    FiniteDesign.E_const]
  intro s hs
  have hm := κ.mem_support_of_p hκ hs
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  change (((cnt t s).choose S.card : ℕ) : ℝ) = _
  rw [show t = ((⟨t, by omega⟩ : Fin (T + 1)) : ℕ) from rfl, hm ⟨t, by omega⟩]

theorem E_mono [Nonempty U] (S : Finset U) {t : ℕ} (ht : t ≤ T) :
    (κ.design U hκ).E (fun s => mono S (treat t s))
      = (crdPoly (Fintype.card U) S.card).eval ((κ.k t : ℝ) / Fintype.card U) := by
  have hS : S.card ≤ Fintype.card U := Finset.card_le_univ S
  have hc : ((Fintype.card U).choose S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hS).ne'
  rw [crdPoly_eval_frac Fintype.card_ne_zero, ← choose_div_choose,
    ← κ.choose_mul_E_mono hκ S ht]
  field_simp

end Counts

/-- **Theorem `thm:ga_cr_var`, unbiasedness.** Under [the staggered CRD with counts
`k`](hyp:κ) and [`k_T ≤ n`](hyp:hκ), [distinct fractions `k_t/n`](hyp:hx) and [a model of degree at most `β`](hyp:hβ)
with [`β ≤ T`](hyp:hβT), [`E[TTÊ_PI(k/n)] = TTE`](goal), without knowledge of the network. -/
theorem unbiased_crd {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U] {T : ℕ}
    (κ : Counts T) (hκ : κ.k T ≤ Fintype.card U)
    (hx : Distinct (fun t => (κ.k t : ℝ) / Fintype.card U) T)
    (M : Model U) {β : ℕ} (hβ : M.HasDegree β) (hβT : β ≤ T) :
    (κ.design U hκ).E
        (fun s => est M (fun t => (κ.k t : ℝ) / Fintype.card U) T (fun t => treat t s))
      = M.tte :=
  unbiased_of_marginals (κ.design U hκ) (fun t s => treat t s) M hβ hβT hx
    (fun m => crdPoly (Fintype.card U) m) (fun m => crdPoly_natDegree _ m)
    (fun S _ => by
      rw [crdPoly_one_sub_zero (Finset.card_le_univ S)]
      simp [Finset.card_eq_zero])
    (fun t ht S _ => κ.E_mono hκ S ht)

end CortezEichhornYu
