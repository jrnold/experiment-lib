module

public import ExperimentLib.Papers.YuZhaoLiu.Setting

/-!
# Theorem 1: unbiasedness of the cross-fitted estimator

Yu, Zhao, and Liu (2026), Section 2.2, Theorem 1. Under neighborhood interference
(Assumption 1, `NIA`) and Assumption 2, the cross-fitted estimator `τ̂*^adj` is unbiased for
`τ*`, for `* ∈ {dir, ind, gate}`, whatever the split law and whatever fitting rule uses only the
training data.

## Main results

* `E_omega_eq_zero`: `E(ω_{*,i}) = 0` under positivity.
* `ht_unbiased`: `n⁻¹ ∑ᵢ E(ω_{*,i} Yᵢ) = τ*`, the unbiasedness of the Horvitz–Thompson estimator.
* `adjEst_unbiased`: **Theorem 1**, `E(τ̂*^adj) = τ*`.
-/

@[expose] public section

open scoped BigOperators
open Finset Causalean.Experimentation.DesignBased ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.YuZhaoLiu

variable {U : Type*} [Fintype U] [DecidableEq U]
variable (g : InNbhd U) (D : FiniteDesign (U → Bool))

/-! ### Locality of the weights and of the fitted functions -/

/-- [`ψ_j` reads only unit `j`](goal). -/
theorem dirTerm_dependsOn (j : U) : DependsOnBlock {j} (dirTerm D j) := by
  intro z z' h
  simp only [dirTerm, h j (mem_singleton_self j)]

/-- [`ω_{*,i}` reads only `O_{*,i}`](goal). -/
theorem omega_dependsOn (est : Estimand) (i : U) :
    DependsOnBlock (wSet g est i) (omega g D est i) := by
  intro z z' h
  cases est with
  | dir => exact dirTerm_dependsOn D i z z' (by simpa [wSet] using h)
  | ind =>
    simp only [omega]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ g.N i
    · rw [dirTerm_dependsOn D j z z' (fun l hl => by
        rw [mem_singleton.mp hl]; exact h j (by simpa [wSet] using hj))]
    · simp [adj, hj]
  | gate =>
    have hT : AllTreat (assignNbhd g i) z ↔ AllTreat (assignNbhd g i) z' := by
      simp only [AllTreat]
      exact forall₂_congr fun j hj => by rw [h j (by simpa [wSet] using hj)]
    have hC : AllCtrl (assignNbhd g i) z ↔ AllCtrl (assignNbhd g i) z' := by
      simp only [AllCtrl]
      exact forall₂_congr fun j hj => by rw [h j (by simpa [wSet] using hj)]
    simp only [omega, FiniteDesign.ind, hT, hC]

omit [Fintype U] in
/-- Under [Assumption 1](hyp:hNIA), [a fitted function that uses only the training
data](hyp:hfit) [reads only `M_{T_k}`](goal). -/
theorem fhat_dependsOn {K : ℕ} {X : Type*} {y : U → (U → Bool) → ℝ} (hNIA : NIA g y)
    {T : (U → Fin K) → Fin K → Finset U} {fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ}
    (hfit : UsesTrainingData g y T fhat) (s : U → Fin K) (k : Fin K) (a : X) :
    DependsOnBlock (nbhdUnion g (T s k)) (fun z => fhat s k z a) := by
  intro z z' h
  refine congrFun (hfit s k z z' (fun i hi => ?_) h) a
  have hM : ∀ j ∈ assignNbhd g i, z j = z' j := fun j hj =>
    h j (mem_biUnion.mpr ⟨i, hi, hj⟩)
  exact hNIA i z z' (hM i (mem_insert_self i _)) fun j hj => hM j (mem_insert_of_mem hj)

/-! ### Moments of the weights -/

omit [Fintype U] [DecidableEq U] in
private theorem ite_false_eq (z : U → Bool) (j : U) :
    (if z j = true then (0 : ℝ) else 1) = FiniteDesign.ind (fun z : U → Bool => z j = false) z := by
  unfold FiniteDesign.ind; cases hz : z j <;> simp [hz]

/-- `E(ψ_j Y) = E(Y | Z_j = 1) − E(Y | Z_j = 0)`, for [any statistic](hyp:Y). -/
theorem E_dirTerm_mul (j : U) (Y : (U → Bool) → ℝ) :
    D.E (fun z => dirTerm D j z * Y z)
      = condE D Y (fun z => z j = true) - condE D Y (fun z => z j = false) := by
  have h : ∀ z, dirTerm D j z * Y z
      = FiniteDesign.ind (fun z : U → Bool => z j = true) z * Y z
          * (D.Pr (fun z => z j = true))⁻¹
        - FiniteDesign.ind (fun z : U → Bool => z j = false) z * Y z
          * (D.Pr (fun z => z j = false))⁻¹ := by
    intro z
    simp only [dirTerm, ← ite_false_eq]
    unfold FiniteDesign.ind
    ring
  rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sub, FiniteDesign.E_mul_const,
    FiniteDesign.E_mul_const, condE, condE, div_eq_mul_inv, div_eq_mul_inv]

/-- [`E(ψ_j) = 0`](goal) when [both probabilities are positive](hyp:h1,h0). -/
theorem E_dirTerm (j : U) (h1 : 0 < D.Pr (fun z => z j = true))
    (h0 : 0 < D.Pr (fun z => z j = false)) : D.E (dirTerm D j) = 0 := by
  have := E_dirTerm_mul D j (fun _ => 1)
  simp only [mul_one] at this
  rw [this, condE, condE]
  simp only [mul_one]
  rw [show D.E (FiniteDesign.ind fun z : U → Bool => z j = true)
      = D.Pr (fun z => z j = true) from rfl,
    show D.E (FiniteDesign.ind fun z : U → Bool => z j = false)
      = D.Pr (fun z => z j = false) from rfl, div_self h1.ne', div_self h0.ne', sub_self]

/-- Under [positivity](hyp:hpos), [`E(ω_{*,i}) = 0`](goal). -/
theorem E_omega_eq_zero (est : Estimand) (hpos : Positivity g D est) (i : U) :
    D.E (omega g D est i) = 0 := by
  cases est with
  | dir => exact E_dirTerm D i (hpos i).1 (hpos i).2
  | ind =>
    change D.E (fun z => ∑ j, adj g i j * dirTerm D j z) = 0
    rw [FiniteDesign.E_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [FiniteDesign.E_const_mul]
    by_cases hj : j ∈ g.N i
    · rw [E_dirTerm D j (hpos i j hj).1 (hpos i j hj).2, mul_zero]
    · simp [adj, hj]
  | gate =>
    change D.E (fun z => FiniteDesign.ind (AllTreat (assignNbhd g i)) z
        / D.Pr (AllTreat (assignNbhd g i))
      - FiniteDesign.ind (AllCtrl (assignNbhd g i)) z / D.Pr (AllCtrl (assignNbhd g i))) = 0
    simp only [div_eq_mul_inv]
    rw [FiniteDesign.E_sub, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const]
    change D.Pr _ * _ - D.Pr _ * _ = 0
    rw [mul_inv_cancel₀ (hpos i).1.ne', mul_inv_cancel₀ (hpos i).2.ne', sub_self]

/-- **Horvitz–Thompson unbiasedness** (Section 2.1): under [Assumption 1](hyp:hNIA) and
[positivity](hyp:hpos), [`n⁻¹ ∑ᵢ E(ω_{*,i} Yᵢ) = τ*`](goal). -/
theorem ht_unbiased (y : U → (U → Bool) → ℝ) (hNIA : NIA g y) (est : Estimand)
    (hpos : Positivity g D est) :
    (Fintype.card U : ℝ)⁻¹ * ∑ i, D.E (fun z => omega g D est i z * y i z) = tau g D y est := by
  cases est with
  | dir =>
    simp only [omega, tau]
    congr 1
    exact sum_congr rfl fun i _ => E_dirTerm_mul D i (y i)
  | ind =>
    simp only [omega, tau]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h : ∀ z, (∑ j, adj g i j * dirTerm D j z) * y i z
        = ∑ j, adj g i j * (dirTerm D j z * y i z) := fun z => by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sum]
    exact sum_congr rfl fun j _ => by rw [FiniteDesign.E_const_mul, E_dirTerm_mul D j (y i)]
  | gate =>
    simp only [omega, tau]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hT : ∀ z, FiniteDesign.ind (AllTreat (assignNbhd g i)) z * y i z
        = FiniteDesign.ind (AllTreat (assignNbhd g i)) z * y i (fun _ => true) := by
      intro z
      unfold FiniteDesign.ind
      split_ifs with h
      · have hM : ∀ j ∈ assignNbhd g i, z j = true := h
        rw [hNIA i z _ (hM i (mem_insert_self i _)) fun j hj => hM j (mem_insert_of_mem hj)]
      · simp
    have hC : ∀ z, FiniteDesign.ind (AllCtrl (assignNbhd g i)) z * y i z
        = FiniteDesign.ind (AllCtrl (assignNbhd g i)) z * y i (fun _ => false) := by
      intro z
      unfold FiniteDesign.ind
      split_ifs with h
      · have hM : ∀ j ∈ assignNbhd g i, z j = false := h
        rw [hNIA i z _ (hM i (mem_insert_self i _)) fun j hj => hM j (mem_insert_of_mem hj)]
      · simp
    have h : ∀ z, (FiniteDesign.ind (AllTreat (assignNbhd g i)) z
          / D.Pr (AllTreat (assignNbhd g i))
        - FiniteDesign.ind (AllCtrl (assignNbhd g i)) z / D.Pr (AllCtrl (assignNbhd g i)))
          * y i z
        = FiniteDesign.ind (AllTreat (assignNbhd g i)) z
            * (y i (fun _ => true) * (D.Pr (AllTreat (assignNbhd g i)))⁻¹)
          - FiniteDesign.ind (AllCtrl (assignNbhd g i)) z
            * (y i (fun _ => false) * (D.Pr (AllCtrl (assignNbhd g i)))⁻¹) := fun z => by
      have h1 := hT z
      have h2 := hC z
      rw [sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, h1, h2]
      ring
    rw [FiniteDesign.E_congr _ h, FiniteDesign.E_sub, FiniteDesign.E_mul_const,
      FiniteDesign.E_mul_const]
    change D.Pr _ * _ - D.Pr _ * _ = _
    field_simp [(hpos i).1.ne', (hpos i).2.ne']

/-! ### Theorem 1 -/

omit [DecidableEq U] in
/-- The fold sums regroup into a sum over units: `∑ₖ ∑_{i ∈ I_k} F k i = ∑ᵢ F (s i) i`. -/
theorem sum_fold {K : ℕ} (s : U → Fin K) (F : Fin K → U → ℝ) :
    ∑ k, ∑ i ∈ fold s k, F k i = ∑ i, F (s i) i := by
  have h : ∀ k, ∑ i ∈ fold s k, F k i = ∑ i ∈ fold s k, F (s i) i := fun k =>
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp only [h]
  exact sum_fiberwise univ s (fun i => F (s i) i)

/-- If [`f s = c` whenever `s` has positive probability](hyp:h), [then `E f = c`](goal). -/
theorem FiniteDesign_E_eq_of_ne_zero {Ω : Type*} [Fintype Ω] (Q : FiniteDesign Ω) {f : Ω → ℝ}
    {c : ℝ} (h : ∀ s, Q.p s ≠ 0 → f s = c) : Q.E f = c := by
  rw [← Q.E_const c]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Q.p s = 0
  · simp [hs]
  · rw [h s hs]

/-- **The bias of a cross-fitted estimator.** Under [Assumption 1](hyp:hNIA) and
[positivity](hyp:hpos), for [a fixed split](hyp:s),
[`E(τ̂*^adj | s) = τ* − n⁻¹ ∑ᵢ E{ω_{*,i} f̂_{*,[s i]}(Xᵢ)}`](goal). -/
theorem E_adjEst {K : ℕ} {X : Type*} (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ)
    (y : U → (U → Bool) → ℝ) (x : U → X) (est : Estimand) (hNIA : NIA g y)
    (hpos : Positivity g D est) (s : U → Fin K) :
    D.E (adjEst g D y x fhat est s) = tau g D y est
      - (Fintype.card U : ℝ)⁻¹ * ∑ i, D.E (fun z => omega g D est i z * fhat s (s i) z (x i)) := by
  have hsum : ∀ z, adjEst g D y x fhat est s z = (Fintype.card U : ℝ)⁻¹ *
      ∑ i, (omega g D est i z * y i z - omega g D est i z * fhat s (s i) z (x i)) := by
    intro z
    unfold adjEst
    rw [sum_fold s (fun k i => omega g D est i z * (y i z - fhat s k z (x i)))]
    simp only [mul_sub]
  rw [FiniteDesign.E_congr _ hsum, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [FiniteDesign.E_sub]
  rw [sum_sub_distrib, mul_sub, ht_unbiased g D y hNIA est hpos]

/-- **Theorem 1.** Under [Assumption 1](hyp:hNIA) and [Assumption 2](hyp:hA2), for every
[split law](hyp:Q) independent of `Z` and every [fitting rule that uses only the training
data](hyp:hfit), [the cross-fitted estimator is unbiased: `E(τ̂*^adj) = τ*`](goal), for each
`* ∈ {dir, ind, gate}`. -/
theorem adjEst_unbiased {K : ℕ} {X : Type*} (Q : FiniteDesign (U → Fin K))
    (T : (U → Fin K) → Fin K → Finset U) (fhat : (U → Fin K) → Fin K → (U → Bool) → X → ℝ)
    (y : U → (U → Bool) → ℝ) (x : U → X) (est : Estimand) (hNIA : NIA g y)
    (hA2 : Assumption2 g D Q T est) (hfit : UsesTrainingData g y T fhat) :
    jointE Q D (adjEst g D y x fhat est) = tau g D y est := by
  refine FiniteDesign_E_eq_of_ne_zero Q fun s hs => ?_
  rw [E_adjEst g D fhat y x est hNIA hA2.2 s]
  have hzero : ∀ i, D.E (fun z => omega g D est i z * fhat s (s i) z (x i)) = 0 := by
    intro i
    have hF : DependsOnBlock (foldSet g est s (s i)) (omega g D est i) := by
      intro z z' h
      exact omega_dependsOn g D est i z z' fun j hj =>
        h j (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩, hj⟩)
    rw [hA2.1 s hs (s i) _ _ hF (fhat_dependsOn g hNIA hfit s (s i) (x i)),
      E_omega_eq_zero g D est hA2.2 i, zero_mul]
  simp [hzero]

end ExperimentLib.YuZhaoLiu
