module

public import ExperimentLib.Papers.MorganRubin.Setup
public import Mathlib.Data.Fintype.Perm

/-!
# Morgan and Rubin (2012), Section 2.3: unbiasedness

## Main results

* `expect_effectHat`: **Theorem 2.1**, for any initial randomization under which `W` and `1 - W`
  have the same distribution.
* `expect_covariate`: **Corollary 2.2**.
* `expect_effectHat_additive`: with random group sizes, additivity is enough when `W` and `1 - W`
  have the same distribution. `biased_of_half` shows that `P(W_i = 1) = 1 / 2` for every unit is
  not enough.
* `example_acceptable`, `example_estimates`, `example_unequal`: the example with three units.
* `expect_merged`: Section 5.2, groups of equal size that are merged afterwards.

## References

* [morgan2012rerandomization]
-/

@[expose] public section

open Finset ProbabilityTheory
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.MorganRubin

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma expect_creCompl {D : FiniteDesign (ι → Bool)} (hD : Swappable D) (X : (ι → Bool) → ℝ) :
    D.E (fun w ↦ X (creCompl w)) = D.E X :=
  expect_comp D (creCompl_involutive ι).toPerm hD X

lemma Swappable.rerandomized {D : FiniteDesign (ι → Bool)} (hD : Swappable D)
    {φ : (ι → Bool) → Prop} [DecidablePred φ] (hφ : ∀ w, φ (creCompl w) ↔ φ w)
    (h : 0 < D.Pr φ) : Swappable (rerandomized D φ h) :=
  rerandomized_p_comp h creCompl hD hφ

/-- **Theorem 2.1.** With groups of equal size, an initial randomization that does not distinguish
the groups, and a criterion that does not either, the estimator is unbiased after
rerandomization. -/
theorem expect_effectHat {D : FiniteDesign (ι → Bool)} (hD : Swappable D)
    (hsize : ∀ w, D.p w ≠ 0 → EqualGroups w) {φ : (ι → Bool) → Prop} [DecidablePred φ]
    (hφ : ∀ w, φ (creCompl w) ↔ φ w) (h : 0 < D.Pr φ) (y1 y0 : ι → ℝ) :
    (rerandomized D φ h).E (effectHat y1 y0) = ate y1 y0 := by
  have h1 := expect_creCompl (hD.rerandomized hφ h) (effectHat y1 y0)
  have h2 : (rerandomized D φ h).E (fun w ↦ effectHat y1 y0 w + effectHat y1 y0 (creCompl w)) =
      2 * ate y1 y0 := by
    rw [expect_congr_support _ fun w hw ↦ effectHat_add_effectHat_compl
      (hsize w (rerandomized_p_ne_zero hw).2) y1 y0, FiniteDesign.E_const]
  rw [FiniteDesign.E_add, h1] at h2
  linarith

/-- **Corollary 2.2.** The difference in the means of any covariate has mean zero. -/
theorem expect_covariate {D : FiniteDesign (ι → Bool)} (hD : Swappable D)
    (hsize : ∀ w, D.p w ≠ 0 → EqualGroups w) {φ : (ι → Bool) → Prop} [DecidablePred φ]
    (hφ : ∀ w, φ (creCompl w) ↔ φ w) (h : 0 < D.Pr φ) (v : ι → ℝ) :
    (rerandomized D φ h).E (effectHat v v) = 0 := by
  rw [expect_effectHat hD hsize hφ h, ate, sub_self]

/-- **Section 2.3.** Under additivity the group sizes may be random, as long as no group is empty
and neither the initial randomization nor the criterion distinguishes the groups. -/
theorem expect_effectHat_additive {D : FiniteDesign (ι → Bool)} (hD : Swappable D)
    (hsize : ∀ w, D.p w ≠ 0 → ∀ b, (armSet w b).Nonempty) {φ : (ι → Bool) → Prop}
    [DecidablePred φ] (hφ : ∀ w, φ (creCompl w) ↔ φ w) (h : 0 < D.Pr φ) (y0 : ι → ℝ) (τ : ℝ) :
    (rerandomized D φ h).E (effectHat (fun i ↦ y0 i + τ) y0) = τ := by
  have h1 := expect_creCompl (hD.rerandomized hφ h) (effectHat (fun i ↦ y0 i + τ) y0)
  have h2 : (rerandomized D φ h).E (fun w ↦ effectHat (fun i ↦ y0 i + τ) y0 w +
      effectHat (fun i ↦ y0 i + τ) y0 (creCompl w)) = 2 * τ := by
    rw [expect_congr_support (Y := fun _ ↦ 2 * τ) _ fun w hw ↦ ?_, FiniteDesign.E_const]
    have hne := hsize w (rerandomized_p_ne_zero hw).2
    have hm : ∀ b, armMean w (fun i ↦ y0 i + τ) b = armMean w y0 b + τ := fun b ↦ by
      have hb : (#(armSet w b) : ℝ) ≠ 0 := by exact_mod_cast (hne b).card_pos.ne'
      rw [armMean_def, armMean_def, sum_add_distrib, sum_const, nsmul_eq_mul]
      field_simp
    simp only [effectHat, armMean_creCompl, hm, Bool.not_true, Bool.not_false]
    ring
  rw [FiniteDesign.E_add, h1] at h2
  linarith

/-- The covariate means of the example of Section 2.3 agree between the groups. -/
def exampleCriterion (w : Fin 3 → Bool) : Prop :=
  (armSet w true).Nonempty ∧ (armSet w false).Nonempty ∧
    effectHat (fun i : Fin 3 ↦ (i : ℝ)) (fun i ↦ (i : ℝ)) w = 0

/-- **Section 2.3, example**: for `x = (0, 1, 2)` the only acceptable assignments are `(0, 1, 0)`
and `(1, 0, 1)`. -/
theorem example_acceptable (w : Fin 3 → Bool) :
    exampleCriterion w ↔ w = ![false, true, false] ∨ w = ![true, false, true] := by
  have hw : w = ![w 0, w 1, w 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hw]
  generalize w 0 = a
  generalize w 1 = b
  generalize w 2 = c
  rw [exampleCriterion, ← card_pos, ← card_pos]
  cases a <;> cases b <;> cases c <;>
    simp [-sum_boole, effectHat, armMean_def, armSet_def, sum_filter, card_filter,
      Fin.sum_univ_three] <;> norm_num

/-- **Section 2.3, example**: with `y(1) = (1, 1, 0)` and `y(0) = (0, 0, 1)` both acceptable
assignments give `τ̂ = 1 / 2`, and `τ = 1 / 3`. -/
theorem example_estimates :
    effectHat ![1, 1, 0] ![0, 0, 1] ![false, true, false] = 1 / 2 ∧
      effectHat ![1, 1, 0] ![0, 0, 1] ![true, false, true] = 1 / 2 ∧
      ate ![1, 1, 0] ![0, 0, 1] = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [-sum_boole, effectHat, ate, armMean_def, armSet_def, fpMean_def, sum_filter, card_filter,
      Fin.sum_univ_three] <;> norm_num

/-- **Section 2.3, unequal groups**: with two treated units and one control unit the only acceptable
assignment is `(1, 0, 1)`. Its estimate is `1 / 2`, and `τ = 1 / 3`. -/
theorem example_unequal :
    (∀ w : Fin 3 → Bool, exampleCriterion w ∧ #(armSet w true) = 2 ↔ w = ![true, false, true]) ∧
      effectHat ![1, 1, 0] ![0, 0, 1] ![true, false, true] = 1 / 2 ∧
      ate ![1, 1, 0] ![0, 0, 1] = 1 / 3 := by
  refine ⟨fun w ↦ ?_, example_estimates.2.1, example_estimates.2.2⟩
  rw [example_acceptable]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · simp [-sum_boole, armSet_def, card_filter, Fin.sum_univ_three] at h
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by simp [-sum_boole, armSet_def, card_filter, Fin.sum_univ_three]⟩

end General

section Merge

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The assignment to two groups that comes from treating the units in the groups in `S`. -/
def merged (S : Finset κ) (g : ι → κ) : ι → Bool := fun i ↦ decide (g i ∈ S)

lemma pr_group {D : FiniteDesign (ι → κ)} (hD : ∀ (σ : Equiv.Perm κ) g, D.p (σ ∘ g) = D.p g)
    (i : ι) (k : κ) :
    D.E (fun g ↦ if g i = k then 1 else 0) = 1 / Fintype.card κ := by
  have h1 : ∀ l, D.E (fun g ↦ if g i = l then 1 else 0) =
      D.E (fun g ↦ if g i = k then 1 else 0) := fun l ↦ by
    rw [← expect_comp D (Equiv.arrowCongr (Equiv.refl ι) (Equiv.swap k l))
      (fun g ↦ hD (Equiv.swap k l) g) fun g ↦ if g i = l then 1 else 0]
    refine D.E_congr fun g ↦ ?_
    have h2 : Equiv.swap k l (g i) = l ↔ g i = k := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    simp [Equiv.arrowCongr, h2]
  have h3 : ∑ l, D.E (fun g ↦ if g i = l then 1 else 0) = 1 := by
    rw [← FiniteDesign.E_sum]
    simp
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨k⟩).ne'
  simp only [h1, sum_const, card_univ, nsmul_eq_mul] at h3
  field_simp
  linarith

lemma expect_merged_mean {D : FiniteDesign (ι → κ)}
    (hD : ∀ (σ : Equiv.Perm κ) g, D.p (σ ∘ g) = D.p g) {q : ℕ} (hq : 0 < q)
    (hsize : ∀ g, D.p g ≠ 0 → ∀ k, #{i | g i = k} = q) (y : ι → ℝ) {S : Finset κ}
    (hS : S.Nonempty) : D.E (fun g ↦ (∑ i with g i ∈ S, y i) / #{i | g i ∈ S}) = fpMean y := by
  have hcard : ∀ (T : Finset κ) (g : ι → κ), D.p g ≠ 0 → #{i | g i ∈ T} = #T * q := by
    intro T g hg
    rw [card_eq_sum_card_fiberwise (f := g) (t := T) fun i hi ↦ by simpa using hi,
      sum_congr rfl (g := fun _ ↦ q) fun k hk ↦ ?_, sum_const, smul_eq_mul]
    rw [← hsize g hg k, filter_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk, h⟩⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g, D.p g ≠ 0 := by
    by_contra! h
    have := D.p_sum
    simp [h] at this
  have hn : (Fintype.card ι : ℝ) = Fintype.card κ * q := by
    have h := hcard univ g₀ hg₀
    simp only [mem_univ, filter_true, card_univ] at h
    exact_mod_cast h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hS' : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  have hind : ∀ i, D.E (fun g ↦ if g i ∈ S then 1 else 0) = #S / Fintype.card κ := fun i ↦ by
    have h : ∀ g : ι → κ, (if g i ∈ S then (1 : ℝ) else 0) = ∑ k ∈ S, if g i = k then 1 else 0 :=
      fun g ↦ by simp
    simp only [h]
    rw [FiniteDesign.E_sum, sum_congr rfl fun k _ ↦ pr_group hD i k, sum_const, nsmul_eq_mul,
      mul_one_div]
  rw [expect_congr_support (Y := fun g ↦ ∑ i, y i / (#S * q) * if g i ∈ S then 1 else 0) D
    fun g hg ↦ ?_, FiniteDesign.E_sum]
  · simp only [FiniteDesign.E_const_mul, hind, fpMean_def, hn, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    field_simp
  · rw [hcard S g hg, sum_filter, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast
    split_ifs <;> simp

/-- **Section 5.2**: several groups of equal size are formed by a randomization and a criterion that
do not distinguish the groups, and the groups in `S` are then merged into the treatment group. The
estimator is unbiased, whatever the sizes of the two merged groups. -/
theorem expect_merged {D : FiniteDesign (ι → κ)}
    (hD : ∀ (σ : Equiv.Perm κ) g, D.p (σ ∘ g) = D.p g) {q : ℕ} (hq : 0 < q)
    (hsize : ∀ g, D.p g ≠ 0 → ∀ k, #{i | g i = k} = q) {φ : (ι → κ) → Prop} [DecidablePred φ]
    (hφ : ∀ (σ : Equiv.Perm κ) g, φ (σ ∘ g) ↔ φ g) (h : 0 < D.Pr φ) {S : Finset κ}
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (y1 y0 : ι → ℝ) :
    (rerandomized D φ h).E (fun g ↦ effectHat y1 y0 (merged S g)) = ate y1 y0 := by
  have h1 := fun σ : Equiv.Perm κ ↦ rerandomized_p_comp h (σ ∘ ·) (hD σ) (hφ σ)
  have h2 : ∀ g, (rerandomized D φ h).p g ≠ 0 → ∀ k, #{i | g i = k} = q := fun g hg ↦
    hsize g (rerandomized_p_ne_zero hg).2
  rw [ate, ← expect_merged_mean h1 hq h2 y1 hS, ← expect_merged_mean h1 hq h2 y0 hS',
    ← FiniteDesign.E_sub]
  refine FiniteDesign.E_congr _ fun g ↦ ?_
  simp [effectHat, armMean_def, armSet_def, merged]

end Merge

end ExperimentLib.MorganRubin
