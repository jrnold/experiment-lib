/-
M31 (paper-independent): conditional expectations and the Hoeffding (ANOVA) decomposition under
a product design, and the subset Efron–Stein inequality behind Park & Wager's Theorem 11
(arXiv:2604.24017; see `docs/notes/park-wager-neyman-jackknife-proof-check.md`).

The design is Causalean's `prodDesign D` on `∀ i, α i` (independent coordinates with any finite
alphabets). Everything is a finite sum.

* `mergeOn A v w` (coordinates in `A` from `v`, the rest from `w`); `sum_swapOn` (swapping the
  `A`-coordinates of two independent copies preserves the product weight).
* `intOut A f` (`E[f | W_{−A}]`: integrate out the coordinates in `A`), `DepOutside A g` (`g` is
  a function of `W_{−A}`). `E_mul_intOut` (self-adjoint), `E_intOut` (tower), `intOut_intOut`
  (`P_A P_B = P_{A ∪ B}`), `intOut_of_depOutside`, `E_sq_sub_eq_add_intOut` (Pythagoras), so
  `intOut A f` is the best predictor of `f` from `W_{−A}`.
* `hoeffding f B = ∑_{C ⊆ B} (−1)^{|B|+|C|} E[f | W_C]`: `sum_hoeffding` (`f = ∑_B f_B`),
  `intOut_hoeffding` (`P_A f_B = f_B` if `A ∩ B = ∅`, else `0`), `E_hoeffding_mul` (orthogonal),
  `E_sq_sub_intOut` (`E(f − E[f|W_{−A}])² = ∑_{B ∩ A ≠ ∅} E f_B²`), `Var_eq_sum_hoeffding`.
* `efronStein_subset`: for nonnegative subset weights `q` and any `λ ≤ ∑_{A ∋ j} q_A` for all
  `j`, `λ Var f ≤ ∑_A q_A E(f − E[f | W_{−A}])²`; `efronStein` (the classical inequality).
-/
module

public import Causalean.Stat.FiniteDesign.Product
public import ExperimentLib.Statistics.DesignBased.Locality
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-! ### Merging and swapping coordinates -/

/-- [The assignment that takes the coordinates in `A` from `v` and the others from `w`](goal),
for [a set of coordinates](hyp:A) and [two assignments](hyp:v,w). -/
def mergeOn (A : Finset ι) (v w : ∀ i, α i) : ∀ i, α i := fun i => if i ∈ A then v i else w i

omit [Fintype ι] [∀ i, Fintype (α i)] in
@[simp] lemma mergeOn_mergeOn_swap (A : Finset ι) (v w : ∀ i, α i) :
    mergeOn A (mergeOn A w v) (mergeOn A v w) = w := by
  funext i; by_cases h : i ∈ A <;> simp [mergeOn, h]

omit [Fintype ι] [∀ i, Fintype (α i)] in
lemma mergeOn_eq_outside (A : Finset ι) (v w : ∀ i, α i) (i : ι) (hi : i ∉ A) :
    mergeOn A v w i = w i := by simp [mergeOn, hi]

/-- [The swap of the `A`-coordinates of two assignments](goal), an involution of pairs. -/
def swapOn (A : Finset ι) : ((∀ i, α i) × (∀ i, α i)) ≃ ((∀ i, α i) × (∀ i, α i)) where
  toFun x := (mergeOn A x.1 x.2, mergeOn A x.2 x.1)
  invFun x := (mergeOn A x.1 x.2, mergeOn A x.2 x.1)
  left_inv x := Prod.ext (funext fun i => by by_cases h : i ∈ A <;> simp [mergeOn, h])
    (funext fun i => by by_cases h : i ∈ A <;> simp [mergeOn, h])
  right_inv x := Prod.ext (funext fun i => by by_cases h : i ∈ A <;> simp [mergeOn, h])
    (funext fun i => by by_cases h : i ∈ A <;> simp [mergeOn, h])

variable (D : ∀ i, FiniteDesign (α i))

/-- Swapping the `A`-coordinates of two assignments preserves the product weight. -/
lemma prodDesign_p_mergeOn (A : Finset ι) (v w : ∀ i, α i) :
    (prodDesign D).p (mergeOn A v w) * (prodDesign D).p (mergeOn A w v)
      = (prodDesign D).p v * (prodDesign D).p w := by
  simp only [prodDesign_p, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ A <;> simp [mergeOn, h, mul_comm]

/-- **The swap lemma.** For two independent copies `v, w`, [`(mergeOn A v w, mergeOn A w v)` has
the law of `(v, w)`](goal). -/
lemma sum_swapOn (A : Finset ι) (F : (∀ i, α i) → (∀ i, α i) → ℝ) :
    ∑ v, ∑ w, (prodDesign D).p v * (prodDesign D).p w * F (mergeOn A v w) (mergeOn A w v)
      = ∑ v, ∑ w, (prodDesign D).p v * (prodDesign D).p w * F v w := by
  have h := Equiv.sum_comp (swapOn (α := α) A)
    (fun x => (prodDesign D).p x.1 * (prodDesign D).p x.2 * F x.1 x.2)
  simp only [Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [swapOn, Equiv.coe_fn_mk]
  rw [prodDesign_p_mergeOn]

/-! ### Conditional expectation given `W_{−A}` -/

/-- [`g` is a function of the coordinates outside `A`](goal) (computable from `W_{−A}`). -/
def DepOutside (A : Finset ι) (g : (∀ i, α i) → ℝ) : Prop :=
  ∀ w w', (∀ i, i ∉ A → w i = w' i) → g w = g w'

omit [∀ i, Fintype (α i)] in
/-- [Depending only on the coordinates outside `A`](hyp:A) is [reading only `Aᶜ`](goal), the
library's `Statistics.DesignBased.ReadsOnly`. -/
lemma depOutside_iff_readsOnly_compl (A : Finset ι) (g : (∀ i, α i) → ℝ) :
    DepOutside A g ↔ Statistics.DesignBased.ReadsOnly Aᶜ g := by
  unfold DepOutside Statistics.DesignBased.ReadsOnly
  simp only [Finset.mem_compl]

/-- [`E[f | W_{−A}]`](goal) under [the product design](hyp:D): [integrate out the coordinates in
`A`](hyp:A) of [a statistic](hyp:f). -/
noncomputable def intOut (A : Finset ι) (f : (∀ i, α i) → ℝ) (w : ∀ i, α i) : ℝ :=
  (prodDesign D).E (fun v => f (mergeOn A v w))

lemma depOutside_intOut (A : Finset ι) (f : (∀ i, α i) → ℝ) : DepOutside A (intOut D A f) := by
  intro w w' h
  unfold intOut
  congr 1; funext v; congr 1; funext i
  by_cases hi : i ∈ A
  · simp [mergeOn, hi]
  · simp [mergeOn, hi, h i hi]

lemma intOut_of_depOutside (A : Finset ι) (g : (∀ i, α i) → ℝ) (hg : DepOutside A g) :
    intOut D A g = g := by
  funext w
  unfold intOut
  rw [(prodDesign D).E_congr (fun v => hg _ w (fun i hi => mergeOn_eq_outside A v w i hi)),
    FiniteDesign.E_const]

lemma intOut_mul_left (A : Finset ι) (g f : (∀ i, α i) → ℝ) (hg : DepOutside A g) :
    intOut D A (fun w => g w * f w) = fun w => g w * intOut D A f w := by
  funext w
  unfold intOut
  rw [← FiniteDesign.E_const_mul]
  exact (prodDesign D).E_congr fun v => by
    dsimp only
    rw [hg _ w (fun i hi => mergeOn_eq_outside A v w i hi)]

lemma intOut_add (A : Finset ι) (f g : (∀ i, α i) → ℝ) :
    intOut D A (fun w => f w + g w) = fun w => intOut D A f w + intOut D A g w := by
  funext w; unfold intOut; rw [FiniteDesign.E_add]

lemma intOut_sub (A : Finset ι) (f g : (∀ i, α i) → ℝ) :
    intOut D A (fun w => f w - g w) = fun w => intOut D A f w - intOut D A g w := by
  funext w; unfold intOut; rw [FiniteDesign.E_sub]

lemma intOut_const_mul (A : Finset ι) (c : ℝ) (f : (∀ i, α i) → ℝ) :
    intOut D A (fun w => c * f w) = fun w => c * intOut D A f w := by
  funext w; unfold intOut; rw [FiniteDesign.E_const_mul]

lemma intOut_sum {κ : Type*} (s : Finset κ) (f : κ → (∀ i, α i) → ℝ) :
    ∀ (A : Finset ι), intOut D A (fun w => ∑ k ∈ s, f k w) = fun w => ∑ k ∈ s,
      intOut D A (f k) w := by
  intro A; funext w; unfold intOut; rw [FiniteDesign.E_sum]

lemma intOut_empty (f : (∀ i, α i) → ℝ) : intOut D ∅ f = f := by
  funext w
  have h : ∀ v : ∀ i, α i, mergeOn ∅ v w = w := fun v => funext fun i => by simp [mergeOn]
  unfold intOut
  rw [(prodDesign D).E_congr (fun v => congrArg f (h v)), FiniteDesign.E_const]

lemma intOut_univ (f : (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    intOut D Finset.univ f w = (prodDesign D).E f := by
  have h : ∀ v : ∀ i, α i, mergeOn Finset.univ v w = v := fun v => funext fun i => by simp [mergeOn]
  unfold intOut
  exact (prodDesign D).E_congr (fun v => congrArg f (h v))

/-- **`E[· | W_{−A}]` is self-adjoint**: [`E[g · E[f|W_{−A}]] = E[E[g|W_{−A}] · f]`](goal). -/
theorem E_mul_intOut (A : Finset ι) (f g : (∀ i, α i) → ℝ) :
    (prodDesign D).E (fun w => g w * intOut D A f w)
      = (prodDesign D).E (fun w => intOut D A g w * f w) := by
  simp only [FiniteDesign.E, intOut]
  have lhs : ∑ w, (prodDesign D).p w * (g w * ∑ v, (prodDesign D).p v * f (mergeOn A v w))
      = ∑ v, ∑ w, (prodDesign D).p v * (prodDesign D).p w
          * ((fun a b => f a * g (mergeOn A b a)) (mergeOn A v w) (mergeOn A w v)) := by
    simp only [Finset.mul_sum, mergeOn_mergeOn_swap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  rw [lhs]
  refine (sum_swapOn D A (fun a b => f a * g (mergeOn A b a))).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

/-- **Tower property**: [`E[E[f | W_{−A}]] = E f`](goal). -/
theorem E_intOut (A : Finset ι) (f : (∀ i, α i) → ℝ) :
    (prodDesign D).E (intOut D A f) = (prodDesign D).E f := by
  have h := E_mul_intOut D A f (fun _ => 1)
  rw [intOut_of_depOutside D A (fun _ => (1 : ℝ)) (fun _ _ _ => rfl)] at h
  simpa using h

/-- [Integrating out `B` then `A` integrates out `A ∪ B`](goal). -/
theorem intOut_intOut (A B : Finset ι) (f : (∀ i, α i) → ℝ) :
    intOut D A (intOut D B f) = intOut D (A ∪ B) f := by
  funext w
  set P := prodDesign D
  have hm : ∀ u v, mergeOn B u (mergeOn A v w) = mergeOn (A ∪ B) (mergeOn B u v) w := by
    intro u v; funext i
    by_cases hB : i ∈ B <;> by_cases hA : i ∈ A <;> simp [mergeOn, hA, hB]
  unfold intOut FiniteDesign.E
  simp only [hm, Finset.mul_sum]
  have := sum_swapOn D B (fun a _ => f (mergeOn (A ∪ B) a w))
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x, P.p x * (P.p y * f (mergeOn (A ∪ B) (mergeOn B y x) w))
      = ∑ y, ∑ x, P.p y * P.p x * f (mergeOn (A ∪ B) (mergeOn B y x) w) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ y, ∑ x, P.p y * P.p x * f (mergeOn (A ∪ B) y w) := this
    _ = ∑ y, P.p y * f (mergeOn (A ∪ B) y w) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, P.p_sum, mul_one]

/-- **Pythagoras for `E[· | W_{−A}]`.** For [`g` computable from `W_{−A}`](hyp:hg), [`E(f − g)² =
E(f − E[f|W_{−A}])² + E(E[f|W_{−A}] − g)²`](goal). -/
theorem E_sq_sub_eq_add_intOut (A : Finset ι) (f g : (∀ i, α i) → ℝ) (hg : DepOutside A g) :
    (prodDesign D).E (fun w => (f w - g w) ^ 2)
      = (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2)
        + (prodDesign D).E (fun w => (intOut D A f w - g w) ^ 2) := by
  set P := prodDesign D
  set h : (∀ i, α i) → ℝ := fun w => intOut D A f w - g w
  have hh : DepOutside A h := fun w w' hw => by
    simp only [h]; rw [depOutside_intOut D A f w w' hw, hg w w' hw]
  -- the cross term vanishes
  have hcross : P.E (fun w => (f w - intOut D A f w) * h w) = 0 := by
    have h1 := E_mul_intOut D A f h
    rw [intOut_of_depOutside D A h hh] at h1
    have : P.E (fun w => (f w - intOut D A f w) * h w)
        = P.E (fun w => h w * f w) - P.E (fun w => h w * intOut D A f w) := by
      rw [← FiniteDesign.E_sub]; exact P.E_congr fun w => by ring
    rw [this, h1, sub_self]
  have : P.E (fun w => (f w - g w) ^ 2)
      = P.E (fun w => (f w - intOut D A f w) ^ 2)
        + (P.E (fun w => (intOut D A f w - g w) ^ 2)
          + 2 * P.E (fun w => (f w - intOut D A f w) * h w)) := by
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_add, ← FiniteDesign.E_add]
    exact P.E_congr fun w => by simp only [h]; ring
  rw [this, hcross]; ring

/-! ### The Hoeffding decomposition -/

/-- [The Hoeffding (ANOVA) component of `f` on a set of coordinates](goal), [`f_B = ∑_{C ⊆ B}
(−1)^{|B|+|C|} E[f | W_C]`](hyp:B) (with `E[f | W_C] = intOut Cᶜ f`). -/
noncomputable def hoeffding (f : (∀ i, α i) → ℝ) (B : Finset ι) (w : ∀ i, α i) : ℝ :=
  ∑ C ∈ B.powerset, (-1 : ℝ) ^ (B.card + C.card) * intOut D Cᶜ f w

/-- The components sum to `f`: [`f = ∑_B f_B`](goal). -/
theorem sum_hoeffding (f : (∀ i, α i) → ℝ) (w : ∀ i, α i) :
    ∑ B : Finset ι, hoeffding D f B w = f w := by
  unfold hoeffding
  -- swap the order: ∑_C (∑_{B ⊇ C} (−1)^{|B|+|C|}) E[f | W_C]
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
    have := Finset.sum_powerset_neg_one_pow_card (x := Cᶜ)
    have hcast : (∑ T ∈ (Cᶜ).powerset, (-1 : ℝ) ^ T.card)
        = ((∑ T ∈ (Cᶜ).powerset, (-1 : ℤ) ^ T.card : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, this]
    simp [Finset.compl_eq_empty_iff]
  have : ∀ C : Finset ι, (∑ B ∈ Finset.univ.filter (C ⊆ ·),
      (-1 : ℝ) ^ (B.card + C.card) * intOut D Cᶜ f w)
        = (if C = Finset.univ then 1 else 0) * intOut D Cᶜ f w := by
    intro C; rw [← hinner C, Finset.sum_mul]
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.compl_univ]
  rw [intOut_empty]

/-- [`E[f_B | W_{−A}] = f_B` if `A` and `B` are disjoint, and `0` otherwise](goal). -/
theorem intOut_hoeffding (f : (∀ i, α i) → ℝ) (A B : Finset ι) :
    intOut D A (hoeffding D f B) = if Disjoint A B then hoeffding D f B else 0 := by
  have hexp : intOut D A (hoeffding D f B)
      = fun w => ∑ C ∈ B.powerset, (-1 : ℝ) ^ (B.card + C.card) * intOut D (A ∪ Cᶜ) f w := by
    unfold hoeffding
    rw [intOut_sum]
    funext w
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [intOut_const_mul, intOut_intOut]
  rw [hexp]
  split_ifs with hAB
  · funext w
    unfold hoeffding
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_powerset] at hC
    have : A ∪ Cᶜ = Cᶜ := by
      apply Finset.union_eq_right.mpr
      intro i hi
      rw [Finset.mem_compl]
      exact fun hiC => Finset.disjoint_left.mp hAB hi (hC hiC)
    rw [this]
  · funext w
    obtain ⟨j, hjA, hjB⟩ := Finset.not_disjoint_iff.mp hAB
    simp only [Pi.zero_apply]
    refine Finset.sum_involution (fun C _ => if j ∈ C then C.erase j else insert j C)
      ?_ ?_ ?_ ?_
    · intro C hC
      have hset : A ∪ (if j ∈ C then C.erase j else insert j C)ᶜ = A ∪ Cᶜ := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [hjA]
        · split_ifs <;> simp [hij]
      rw [hset]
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
      · rw [if_pos hjC, if_neg (Finset.notMem_erase j C), Finset.insert_erase hjC]
      · rw [if_neg hjC, if_pos (Finset.mem_insert_self j C), Finset.erase_insert hjC]

/-- **Orthogonality**: [distinct Hoeffding components are uncorrelated](goal),
`E[f_B g_{B'}] = 0` for [`B ≠ B'`](hyp:hBB). -/
theorem E_hoeffding_mul (f g : (∀ i, α i) → ℝ) (B B' : Finset ι) (hBB : B ≠ B') :
    (prodDesign D).E (fun w => hoeffding D f B w * hoeffding D g B' w) = 0 := by
  -- a coordinate in one set but not the other
  have key : ∀ (f g : (∀ i, α i) → ℝ) (B B' : Finset ι) (j : ι), j ∈ B → j ∉ B' →
      (prodDesign D).E (fun w => hoeffding D f B w * hoeffding D g B' w) = 0 := by
    intro f g B B' j hjB hjB'
    have h1 : intOut D {j} (hoeffding D g B') = hoeffding D g B' := by
      rw [intOut_hoeffding, if_pos (Finset.disjoint_singleton_left.mpr hjB')]
    have h2 : intOut D {j} (hoeffding D f B) = 0 := by
      rw [intOut_hoeffding, if_neg (fun h => Finset.disjoint_singleton_left.mp h hjB)]
    have := E_mul_intOut D {j} (hoeffding D g B') (hoeffding D f B)
    rw [h1, h2] at this
    simpa using this
  by_cases h : B ⊆ B'
  · have : ¬ B' ⊆ B := fun h' => hBB (Finset.Subset.antisymm h h')
    obtain ⟨j, hjB', hjB⟩ := Finset.not_subset.mp this
    rw [(prodDesign D).E_congr (fun w => mul_comm (hoeffding D f B w) (hoeffding D g B' w))]
    exact key g f B' B j hjB' hjB
  · obtain ⟨j, hjB, hjB'⟩ := Finset.not_subset.mp h
    exact key f g B B' j hjB hjB'

/-- [`E[f | W_{−A}]` keeps the components that miss `A`](goal). -/
theorem intOut_eq_sum_hoeffding (f : (∀ i, α i) → ℝ) (A : Finset ι) (w : ∀ i, α i) :
    intOut D A f w = ∑ B ∈ Finset.univ.filter (Disjoint A ·), hoeffding D f B w := by
  have hf : f = fun w => ∑ B : Finset ι, hoeffding D f B w := funext fun w =>
    (sum_hoeffding D f w).symm
  conv_lhs => rw [hf]
  rw [intOut_sum]
  simp only [intOut_hoeffding, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> rfl

/-- [The residual `f − E[f | W_{−A}]` is the sum of the components that meet `A`](goal). -/
theorem sub_intOut_eq_sum_hoeffding (f : (∀ i, α i) → ℝ) (A : Finset ι) (w : ∀ i, α i) :
    f w - intOut D A f w = ∑ B ∈ Finset.univ.filter (fun B => ¬ Disjoint A B),
      hoeffding D f B w := by
  rw [intOut_eq_sum_hoeffding, ← sum_hoeffding D f w, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> simp_all

/-- [The second moment of a sum of distinct components is the sum of their second
moments](goal). -/
theorem E_sq_sum_hoeffding (f : (∀ i, α i) → ℝ) (T : Finset (Finset ι)) :
    (prodDesign D).E (fun w => (∑ B ∈ T, hoeffding D f B w) ^ 2)
      = ∑ B ∈ T, (prodDesign D).E (fun w => hoeffding D f B w ^ 2) := by
  have : (fun w => (∑ B ∈ T, hoeffding D f B w) ^ 2)
      = fun w => ∑ B ∈ T, ∑ B' ∈ T, hoeffding D f B w * hoeffding D f B' w := by
    funext w; rw [sq, Finset.sum_mul_sum]
  rw [this, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [FiniteDesign.E_sum, Finset.sum_eq_single B]
  · exact (prodDesign D).E_congr fun w => by ring
  · intro B' _ hne; exact E_hoeffding_mul D f f B B' (Ne.symm hne)
  · intro h; exact absurd hB h

/-- [`E(f − E[f | W_{−A}])² = ∑_{B ∩ A ≠ ∅} E f_B²`](goal). -/
theorem E_sq_sub_intOut (f : (∀ i, α i) → ℝ) (A : Finset ι) :
    (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2)
      = ∑ B ∈ Finset.univ.filter (fun B => ¬ Disjoint A B),
          (prodDesign D).E (fun w => hoeffding D f B w ^ 2) := by
  rw [← E_sq_sum_hoeffding]
  exact (prodDesign D).E_congr fun w => by rw [sub_intOut_eq_sum_hoeffding]

/-- [`Var f = ∑_{B ≠ ∅} E f_B²`](goal). -/
theorem Var_eq_sum_hoeffding (f : (∀ i, α i) → ℝ) :
    (prodDesign D).Var f
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (prodDesign D).E (fun w => hoeffding D f B w ^ 2) := by
  have h := E_sq_sub_intOut D f Finset.univ
  simp only [intOut_univ] at h
  rw [FiniteDesign.Var, h]
  refine Finset.sum_congr (Finset.filter_congr fun B _ => ?_) fun _ _ => rfl
  simp [Finset.not_disjoint_iff, Finset.Nonempty]

/-- **The subset Efron–Stein inequality.** For [nonnegative subset weights](hyp:hq) and [any `λ`
not exceeding every coordinate's inclusion weight `∑_{A ∋ j} q_A`](hyp:hlam), [`λ Var f ≤
∑_A q_A E(f − E[f | W_{−A}])²`](goal). With `q` the law of a random subset `S`, the inclusion
weights are `Pr(j ∈ S)`. -/
theorem efronStein_subset (f : (∀ i, α i) → ℝ) (q : Finset ι → ℝ) (hq : ∀ A, 0 ≤ q A) (lam : ℝ)
    (hlam : ∀ j, lam ≤ ∑ A ∈ Finset.univ.filter (j ∈ ·), q A) :
    lam * (prodDesign D).Var f
      ≤ ∑ A, q A * (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2) := by
  set e : Finset ι → ℝ := fun B => (prodDesign D).E (fun w => hoeffding D f B w ^ 2)
  have he : ∀ B, 0 ≤ e B := fun B => (prodDesign D).E_nonneg fun w => sq_nonneg _
  simp only [E_sq_sub_intOut, Finset.mul_sum]
  -- ∑_A ∑_{B meets A} q_A e_B = ∑_B e_B ∑_{A meets B} q_A
  have hswap : ∑ A : Finset ι, ∑ B ∈ Finset.univ.filter (fun B => ¬ Disjoint A B), q A * e B
      = ∑ B : Finset ι, e B * ∑ A ∈ Finset.univ.filter (fun A => ¬ Disjoint A B), q A := by
    simp only [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
  rw [hswap, Var_eq_sum_hoeffding, Finset.mul_sum, Finset.sum_filter]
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

/-- **The Efron–Stein inequality**: [`Var f ≤ ∑_j E(f − E[f | W_{−j}])²`](goal). -/
theorem efronStein (f : (∀ i, α i) → ℝ) :
    (prodDesign D).Var f ≤ ∑ j, (prodDesign D).E (fun w => (f w - intOut D {j} f w) ^ 2) := by
  set X : Finset ι → ℝ := fun A => (prodDesign D).E (fun w => (f w - intOut D A f w) ^ 2)
  have h := efronStein_subset D f (fun A => if A.card = 1 then 1 else 0)
    (fun A => by split_ifs <;> norm_num) 1 (fun j => by
      have hmem : ({j} : Finset ι) ∈ Finset.univ.filter (j ∈ ·) := by simp
      have := Finset.single_le_sum (f := fun A : Finset ι => if A.card = 1 then (1 : ℝ) else 0)
        (fun A _ => by split_ifs <;> norm_num) hmem
      rw [Finset.card_singleton, if_pos rfl] at this
      exact this)
  rw [one_mul] at h
  refine h.trans (le_of_eq ?_)
  have hfil : (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = 1)
      = Finset.univ.map ⟨fun j => {j}, Finset.singleton_injective⟩ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.card_eq_one]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  calc ∑ A : Finset ι, (if A.card = 1 then (1 : ℝ) else 0) * X A
      = ∑ A ∈ (Finset.univ : Finset (Finset ι)).filter (fun A => A.card = 1), X A := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
    _ = ∑ j, X {j} := by rw [hfil, Finset.sum_map]; rfl

end ExperimentLib
