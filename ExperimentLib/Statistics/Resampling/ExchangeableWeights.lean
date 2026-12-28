module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import PaperLib.Statistics.Resampling.Bootstrap

/-!
# Exchangeable bootstrap weights

A bootstrap with random weights replaces the average of `t` items by a weighted average, with
weights `W` drawn independently of the items. This file defines the conditions of Præstgaard and
Wellner on the weights, as conditions on the laws `Q t` of `W` on `Fin t → ℝ`, and verifies them for
the multinomial bootstrap and for sampling without replacement.

## Main definitions

* `IsExchangeableWeights Q c`: the weights are exchangeable, nonnegative, sum to `t`, and have
  `(1/t) ∑ (W τ - 1)² → c²` in probability, with `c > 0`.
* `HasWeightMoment Q p`: for each `t`, the weights have a finite `p`-th moment.
* `HasUniformWeightMoment Q p`: the `p`-th moments are bounded over `t`.
* `multinomialWeights`: sampling with replacement.
* `permutedWeights`: a fixed vector in random order.
* `subsampleWeights α`: sampling `t - ⌊α t⌋` items without replacement.

## Main results

* `isExchangeableWeights_multinomial`: `c = 1`.
* `isExchangeableWeights_subsample`: `c² = α / (1 - α)`.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Definition 5 and Examples 2 and 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib.Statistics.Resampling

/-- [Laws of exchangeable bootstrap weights with limiting variance `c²`](goal): for each sample size
`t` the vector is exchangeable, nonnegative, and sums to `t`, and `(1/t) ∑ (W τ - 1)²` converges to
`c²` in probability. -/
structure IsExchangeableWeights (Q : ∀ t : ℕ, Measure (Fin t → ℝ)) (c : ℝ) : Prop where
  prob : ∀ t, IsProbabilityMeasure (Q t)
  exchangeable : ∀ t (σ : Equiv.Perm (Fin t)), (Q t).map (fun w => w ∘ σ) = Q t
  nonneg : ∀ t, ∀ᵐ w ∂Q t, ∀ τ, 0 ≤ w τ
  sum_eq : ∀ t : ℕ, ∀ᵐ w ∂Q t, ∑ τ, w τ = (t : ℝ)
  tendsto_var : ∀ ε > 0, Tendsto (fun t : ℕ =>
    Q t {w | ε ≤ |(t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 - c ^ 2|}) atTop (𝓝 0)
  pos : 0 < c

/-- [Each weight has a finite `p`-th moment](goal), for each sample size. -/
def HasWeightMoment (Q : ∀ t : ℕ, Measure (Fin t → ℝ)) (p : ℝ) : Prop :=
  ∀ t τ, ∫⁻ w, ENNReal.ofReal (|w τ| ^ p) ∂Q t < ⊤

/-- [The `p`-th moments of the weights are bounded over all sample sizes](goal). -/
def HasUniformWeightMoment (Q : ∀ t : ℕ, Measure (Fin t → ℝ)) (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ t τ, ∫⁻ w, ENNReal.ofReal (|w τ| ^ p) ∂Q t ≤ ENNReal.ofReal C

theorem HasUniformWeightMoment.hasWeightMoment {Q : ∀ t : ℕ, Measure (Fin t → ℝ)} {p : ℝ}
    (h : HasUniformWeightMoment Q p) : HasWeightMoment Q p := fun t τ =>
  let ⟨_, hC⟩ := h
  (hC t τ).trans_lt ENNReal.ofReal_lt_top

/-! ### Finite populations of weight vectors -/

section Finite

variable {κ : Type*} [Fintype κ] [Nonempty κ] {t : ℕ}

theorem ae_empirical {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (x : κ → α)
    {p : α → Prop} (h : ∀ k, p (x k)) :
    ∀ᵐ y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure α), p y := by
  rw [ae_iff]
  by_contra h0
  obtain ⟨k, hk⟩ := TauCeti.Probability.empiricalMeasureOfFintype_pos_iff.mp
    (pos_iff_ne_zero.mpr h0)
  exact hk (h k)

/-- [Reordering the coordinates of the vectors](goal) by a bijection of the population. -/
theorem map_empirical_comp_perm (x : κ → Fin t → ℝ) (σ : Equiv.Perm (Fin t)) (e : κ ≃ κ)
    (h : ∀ k, x k ∘ σ = x (e k)) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (Fin t → ℝ)).map (fun w => w ∘ σ) =
      TauCeti.Probability.empiricalMeasureOfFintype x := by
  have hm : Measurable fun w : Fin t → ℝ => w ∘ σ := by unfold Function.comp; fun_prop
  have h1 := congrArg ProbabilityMeasure.toMeasure
    (TauCeti.Probability.map_empiricalMeasureOfFintype hm x)
  rw [ProbabilityMeasure.toMeasure_map] at h1
  rw [h1, show (fun w : Fin t → ℝ => w ∘ σ) ∘ x = x ∘ e from funext h,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]

end Finite

/-! ### Sampling with replacement -/

instance (t : ℕ) : Nonempty (Fin t → Fin t) := ⟨id⟩

/-- The [law of the multinomial weights](goal): how often each of the `t` items is drawn in `t`
draws with replacement. -/
noncomputable def multinomialWeights (t : ℕ) : Measure (Fin t → ℝ) :=
  TauCeti.Probability.empiricalMeasureOfFintype fun (k : Fin t → Fin t) j => (resampleCount k j : ℝ)

instance isProbabilityMeasure_multinomialWeights (t : ℕ) :
    IsProbabilityMeasure (multinomialWeights t) := by
  unfold multinomialWeights; infer_instance

/-- [An average over all resamples can redraw one of the draws](goal). -/
theorem sum_resample_update {t : ℕ} (m : Fin t) (g : (Fin t → Fin t) → ℝ) :
    ∑ k, ∑ a, g (Function.update k m a) = t * ∑ k, g k := by
  have h : ∀ a₀ : Fin t, ∑ k : Fin t → Fin t, ∑ a, g (Function.update k m a) =
      ∑ k : Fin t → Fin t, ∑ a, g (Function.update k m a) := fun _ => rfl
  rw [← Finset.sum_product']
  have h2 : ∑ p ∈ (univ : Finset ((Fin t → Fin t) × Fin t)), g (Function.update p.1 m p.2) =
      ∑ p ∈ (univ : Finset ((Fin t → Fin t) × Fin t)), g p.1 := by
    refine Finset.sum_nbij' (fun p => (Function.update p.1 m p.2, p.1 m))
      (fun p => (Function.update p.1 m p.2, p.1 m)) (by simp) (by simp) ?_ ?_ (by simp)
    · rintro ⟨k, a⟩ -; simp
    · rintro ⟨k, a⟩ -; simp
  rw [← Finset.univ_product_univ] at h2
  rw [h2, Finset.sum_product]
  simp [Finset.mul_sum]

/-- The centered indicator that draws `p.1` and `p.2` pick the same item. -/
noncomputable def tie {t : ℕ} (p : Fin t × Fin t) (k : Fin t → Fin t) : ℝ :=
  (if k p.1 = k p.2 then 1 else 0) - (t : ℝ)⁻¹

theorem tie_swap {t : ℕ} (p : Fin t × Fin t) (k : Fin t → Fin t) : tie p.swap k = tie p k := by
  simp only [tie, Prod.fst_swap, Prod.snd_swap, eq_comm]

/-- [Ties of different pairs of draws are uncorrelated](goal). -/
theorem sum_tie_mul_tie {t : ℕ} {p q : Fin t × Fin t} (hp : p.1 ≠ p.2) (h1 : q ≠ p)
    (h2 : q ≠ p.swap) (hq : q.1 ≠ q.2) : ∑ k, tie p k * tie q k = 0 := by
  -- one of the two draws of `p` is not a draw of `q`
  have key : ∀ p : Fin t × Fin t, p.1 ≠ p.2 → p.2 ≠ q.1 → p.2 ≠ q.2 →
      ∑ k, tie p k * tie q k = 0 := by
    intro p hp h3 h4
    have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp p.1.pos)
    have h5 := sum_resample_update p.2 fun k => tie p k * tie q k
    have h6 : ∀ k : Fin t → Fin t, ∑ a, tie p (Function.update k p.2 a) *
        tie q (Function.update k p.2 a) = 0 := fun k => by
      have h7 : ∀ a, tie q (Function.update k p.2 a) = tie q k := fun a => by
        simp only [tie, Function.update_of_ne h3.symm, Function.update_of_ne h4.symm]
      simp only [h7, ← Finset.sum_mul]
      have h8 : ∑ a, tie p (Function.update k p.2 a) = 0 := by
        simp only [tie, Function.update_of_ne hp, Function.update_self, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      rw [h8, zero_mul]
    simp only [h6, Finset.sum_const_zero] at h5
    exact (mul_eq_zero.mp h5.symm).resolve_left ht
  by_cases h3 : p.2 ≠ q.1 ∧ p.2 ≠ q.2
  · exact key p hp h3.1 h3.2
  · have h4 : p.1 ≠ q.1 ∧ p.1 ≠ q.2 := by
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      simp only [Prod.swap_prod_mk, ne_eq, Prod.mk.injEq] at h1 h2 h3 hp hq ⊢
      by_cases hbc : b = c
      · subst hbc
        exact ⟨hp, fun h => h2 ⟨rfl, h.symm⟩⟩
      · have hbd : b = d := by
          by_contra hbd; exact h3 ⟨hbc, hbd⟩
        subst hbd
        exact ⟨fun h => h1 ⟨h.symm, rfl⟩, hp⟩
    have := key p.swap hp.symm h4.1 h4.2
    simpa only [tie_swap] using this

/-- [The mean of the squared indicator is at most `1/t`](goal). -/
theorem sum_tie_sq_le {t : ℕ} {p : Fin t × Fin t} (hp : p.1 ≠ p.2) :
    ∑ k, tie p k ^ 2 ≤ (t : ℝ)⁻¹ * (Fintype.card (Fin t → Fin t) : ℝ) := by
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr p.1.pos
  have h5 := sum_resample_update p.2 fun k => tie p k ^ 2
  have h6 : ∀ k : Fin t → Fin t, ∑ a, tie p (Function.update k p.2 a) ^ 2 ≤ 1 := fun k => by
    have h7 : ∀ a, tie p (Function.update k p.2 a) ^ 2 =
        (if k p.1 = a then 1 - 2 * (t : ℝ)⁻¹ else 0) + (t : ℝ)⁻¹ ^ 2 := fun a => by
      simp only [tie, Function.update_of_ne hp, Function.update_self]
      split_ifs <;> ring
    simp only [h7, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : (t : ℝ) * (t : ℝ)⁻¹ ^ 2 = (t : ℝ)⁻¹ := by field_simp
    have h9 : 0 < (t : ℝ)⁻¹ := inv_pos.mpr ht
    rw [h8]; linarith
  have h7 : ∑ k : Fin t → Fin t, ∑ a, tie p (Function.update k p.2 a) ^ 2 ≤
      Fintype.card (Fin t → Fin t) := by
    refine (Finset.sum_le_sum fun k _ => h6 k).trans_eq ?_
    simp
  rw [h5] at h7
  rw [inv_mul_eq_div, le_div_iff₀ ht]
  linarith

/-- [The sum of squared multiplicities counts the pairs of draws that agree](goal). -/
theorem sum_resampleCount_sq {t : ℕ} (k : Fin t → Fin t) :
    ∑ j, (resampleCount k j : ℝ) ^ 2 =
      ∑ p : Fin t × Fin t, if k p.1 = k p.2 then (1 : ℝ) else 0 := by
  have h : ∀ j, (resampleCount k j : ℝ) = ∑ i, if k i = j then (1 : ℝ) else 0 := fun j => by
    rw [resampleCount_def, Finset.sum_boole]
  simp only [h, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp [eq_comm]

/-- [The average squared deviation of the multinomial weights](goal), as a sum over pairs of
draws. -/
theorem multinomial_var_eq {t : ℕ} (ht : t ≠ 0) (k : Fin t → Fin t) :
    (t : ℝ)⁻¹ * ∑ j, ((resampleCount k j : ℝ) - 1) ^ 2 - (1 - (t : ℝ)⁻¹) =
      (t : ℝ)⁻¹ * ∑ p ∈ univ.offDiag, tie p k := by
  have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have h1 : ∑ j, (resampleCount k j : ℝ) = t := by
    rw [← Nat.cast_sum, sum_resampleCount, Fintype.card_fin]
  have h2 : ∑ j, ((resampleCount k j : ℝ) - 1) ^ 2 =
      (∑ j, (resampleCount k j : ℝ) ^ 2) - t := by
    have : ∀ j, ((resampleCount k j : ℝ) - 1) ^ 2 =
        (resampleCount k j : ℝ) ^ 2 - 2 * resampleCount k j + 1 := fun j => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 : ∑ p : Fin t × Fin t, (if k p.1 = k p.2 then (1 : ℝ) else 0) =
      t + ∑ p ∈ univ.offDiag, if k p.1 = k p.2 then (1 : ℝ) else 0 := by
    rw [← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
    simp
  have h4 : ∑ p ∈ (univ : Finset (Fin t)).offDiag, tie p k =
      (∑ p ∈ univ.offDiag, if k p.1 = k p.2 then (1 : ℝ) else 0) - (t - 1) := by
    simp only [tie, Finset.sum_sub_distrib, Finset.sum_const, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (Nat.le_mul_self t)]
    push_cast
    field_simp
  rw [h2, sum_resampleCount_sq, h3, h4]
  field_simp
  ring

/-- [The mean squared error of the average squared deviation is at most `2/t`](goal). -/
theorem multinomial_mse_le {t : ℕ} (ht : t ≠ 0) :
    ∑ k : Fin t → Fin t, ((t : ℝ)⁻¹ * ∑ j, ((resampleCount k j : ℝ) - 1) ^ 2 -
      (1 - (t : ℝ)⁻¹)) ^ 2 ≤ 2 * (t : ℝ)⁻¹ * (Fintype.card (Fin t → Fin t) : ℝ) := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  set N : ℝ := (Fintype.card (Fin t → Fin t) : ℝ)
  simp only [multinomial_var_eq ht, mul_pow, ← Finset.mul_sum]
  have h1 : ∑ k : Fin t → Fin t, (∑ p ∈ univ.offDiag, tie p k) ^ 2 ≤ 2 * t * N := by
    have h2 : ∀ k : Fin t → Fin t, (∑ p ∈ univ.offDiag, tie p k) ^ 2 =
        ∑ p ∈ univ.offDiag, ∑ q ∈ univ.offDiag, tie p k * tie q k := fun k => by
      rw [sq, Finset.sum_mul_sum]
    simp only [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ p ∈ (univ : Finset (Fin t)).offDiag,
        ∑ k : Fin t → Fin t, ∑ q ∈ univ.offDiag, tie p k * tie q k ≤ 2 * ((t : ℝ)⁻¹ * N) := by
      intro p hp
      have hp' : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hps : p ≠ p.swap := fun h => hp' (congrArg Prod.fst h)
      rw [Finset.sum_comm, ← Finset.sum_subset (s₁ := {p, p.swap})]
      · rw [Finset.sum_pair hps]
        simp only [tie_swap, ← sq]
        linarith [sum_tie_sq_le hp']
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hp
        · rw [Finset.mem_singleton.mp hq]
          exact Finset.mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hp'.symm⟩
      · intro q hq hq'
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
        exact sum_tie_mul_tie hp' hq'.1 hq'.2 (Finset.mem_offDiag.mp hq).2.2
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_mul_self t)]
    push_cast
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have : ((t : ℝ) * t - t) * (2 * ((t : ℝ)⁻¹ * N)) = 2 * t * N - 2 * N := by field_simp
    linarith
  calc (t : ℝ)⁻¹ ^ 2 * ∑ k : Fin t → Fin t, (∑ p ∈ univ.offDiag, tie p k) ^ 2
      ≤ (t : ℝ)⁻¹ ^ 2 * (2 * t * N) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 2 * (t : ℝ)⁻¹ * N := by field_simp

theorem cube_le_four_mul_two_pow (n : ℕ) : n ^ 3 ≤ 4 * 2 ^ n := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        nlinarith [Nat.mul_le_mul hn hn, Nat.mul_le_mul_left (n * n) hn]
      rw [pow_succ 2 n]
      omega

/-- [Third moments of the multinomial weights are bounded](goal). -/
theorem sum_resampleCount_cube_le {t : ℕ} (j : Fin t) :
    ∑ k : Fin t → Fin t, (resampleCount k j : ℝ) ^ 3 ≤
      4 * Real.exp 1 * (Fintype.card (Fin t → Fin t) : ℝ) := by
  have ht : (0 : ℝ) < t := Nat.cast_pos.mpr j.pos
  have h1 : ∀ k : Fin t → Fin t, (resampleCount k j : ℝ) ^ 3 ≤
      4 * ∏ i, (if k i = j then (2 : ℝ) else 1) := fun k => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← resampleCount_def]
    exact_mod_cast cube_le_four_mul_two_pow (resampleCount k j)
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  have h2 : ∑ a : Fin t, (if a = j then (2 : ℝ) else 1) = t + 1 := by
    have : ∀ a : Fin t, (if a = j then (2 : ℝ) else 1) = 1 + if a = j then (1 : ℝ) else 0 :=
      fun a => by split_ifs <;> norm_num
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp
  rw [← Finset.mul_sum, ← Fintype.sum_pow (fun a : Fin t => if a = j then (2 : ℝ) else 1) t, h2,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  have h3 : ((t : ℝ) + 1) ^ t ≤ Real.exp 1 * t ^ t := by
    have h4 : (t : ℝ)⁻¹ + 1 ≤ Real.exp (t : ℝ)⁻¹ := Real.add_one_le_exp _
    calc ((t : ℝ) + 1) ^ t = ((t : ℝ)⁻¹ + 1) ^ t * t ^ t := by
          rw [← mul_pow]; congr 1; field_simp; ring
      _ ≤ Real.exp (t : ℝ)⁻¹ ^ t * t ^ t := by gcongr
      _ = Real.exp 1 * t ^ t := by
          rw [← Real.exp_natCast_mul, mul_inv_cancel₀ ht.ne']
  linarith

/-- [A probability under a finite population](goal), bounded by Chebyshev's inequality. -/
theorem empirical_measure_le {κ α : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace α]
    (x : κ → α) {f : α → ℝ} (hf : Measurable f) {ε B : ℝ} (hε : 0 < ε)
    (h : ∑ k, f (x k) ^ 2 ≤ B * Fintype.card κ) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) {y | ε ≤ |f y|} ≤
      ENNReal.ofReal (B / ε ^ 2) := by
  set P : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂P ≤ ENNReal.ofReal B := by
    rw [TauCeti.Probability.lintegral_empiricalMeasureOfFintype (by fun_prop),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hcard, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_le_iff₀ hcard]; linarith
  have h2 := mul_meas_ge_le_lintegral₀ (μ := P)
    (f := fun y => ENNReal.ofReal (f y ^ 2)) (by fun_prop) (ENNReal.ofReal (ε ^ 2))
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hε2, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hε2).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  refine le_trans ?_ (h2.trans h1)
  gcongr
  intro hy
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← sq_abs (f _)]
  exact pow_le_pow_left₀ hε.le hy 2

theorem hasUniformWeightMoment_multinomial : HasUniformWeightMoment multinomialWeights 3 := by
  refine ⟨4 * Real.exp 1, fun t j => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card (Fin t → Fin t) := Nat.cast_pos.mpr Fintype.card_pos
  rw [multinomialWeights, TauCeti.Probability.lintegral_empiricalMeasureOfFintype (by fun_prop),
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hcard, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hcard]
  have h1 : ∀ k : Fin t → Fin t, |(resampleCount k j : ℝ)| ^ (3 : ℝ) =
      (resampleCount k j : ℝ) ^ 3 := fun k => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), ← Real.rpow_natCast]
    norm_num
  simp only [h1]
  linarith [sum_resampleCount_cube_le j]

/-- **Example 2 of Liao and Kroer.** [The multinomial weights are exchangeable bootstrap weights
with `c = 1`, and their third moments are bounded over `t`](goal). -/
theorem isExchangeableWeights_multinomial :
    IsExchangeableWeights multinomialWeights 1 ∧ HasUniformWeightMoment multinomialWeights 3 := by
  refine ⟨⟨fun t => ?_, fun t σ => ?_, fun t => ?_, fun t => ?_, fun ε hε => ?_, one_pos⟩,
    hasUniformWeightMoment_multinomial⟩
  · infer_instance
  · refine map_empirical_comp_perm _ σ (Equiv.arrowCongr (Equiv.refl _) σ.symm) fun k => ?_
    funext j
    simp only [Function.comp_apply, resampleCount_def, Equiv.arrowCongr_apply, Equiv.coe_refl,
      Equiv.refl_symm, Function.comp_id, Equiv.symm_apply_eq]
  · exact ae_empirical _ fun k j => Nat.cast_nonneg _
  · refine ae_empirical _ fun k => ?_
    rw [← Nat.cast_sum, sum_resampleCount, Fintype.card_fin]
  · have hlim : Tendsto (fun t : ℕ => ENNReal.ofReal (8 * (t : ℝ)⁻¹ / ε ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ => 8 * (t : ℝ)⁻¹ / ε ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8 |>.div_const (ε ^ 2)
      simpa using ENNReal.tendsto_ofReal h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => zero_le) ?_
    have h2 : ∀ᶠ t : ℕ in atTop, (t : ℝ)⁻¹ ≤ ε / 2 :=
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (by positivity)
    filter_upwards [h2, eventually_ne_atTop 0] with t h3 ht
    have h4 := empirical_measure_le
      (fun (k : Fin t → Fin t) j => (resampleCount k j : ℝ))
      (f := fun w => (t : ℝ)⁻¹ * ∑ j, (w j - 1) ^ 2 - (1 - (t : ℝ)⁻¹)) (by fun_prop)
      (half_pos hε) (multinomial_mse_le ht)
    have h5 : 2 * (t : ℝ)⁻¹ / (ε / 2) ^ 2 = 8 * (t : ℝ)⁻¹ / ε ^ 2 := by field_simp; ring
    rw [h5] at h4
    refine (measure_mono fun w hw => ?_).trans h4
    rw [Set.mem_ofPred_eq] at hw ⊢
    have h6 : 0 ≤ (t : ℝ)⁻¹ := by positivity
    set x := (t : ℝ)⁻¹ * ∑ j, (w j - 1) ^ 2
    have h7 : |x - 1 ^ 2| ≤ |x - (1 - (t : ℝ)⁻¹)| + (t : ℝ)⁻¹ := by
      have : x - 1 ^ 2 = (x - (1 - (t : ℝ)⁻¹)) + -(t : ℝ)⁻¹ := by ring
      rw [this]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg h6])
    have h8 : (t : ℝ)⁻¹ ≤ ε / 2 := h3
    have h9 : ε ≤ |x - (1 - (t : ℝ)⁻¹)| + (t : ℝ)⁻¹ := le_trans hw h7
    linarith

/-! ### Sampling without replacement -/

/-- The [law of a fixed vector `w` in random order](goal). -/
noncomputable def permutedWeights {t : ℕ} (w : Fin t → ℝ) : Measure (Fin t → ℝ) :=
  TauCeti.Probability.empiricalMeasureOfFintype fun σ : Equiv.Perm (Fin t) => w ∘ σ

theorem permutedWeights_exchangeable {t : ℕ} (w : Fin t → ℝ) (σ : Equiv.Perm (Fin t)) :
    (permutedWeights w).map (fun w => w ∘ σ) = permutedWeights w :=
  map_empirical_comp_perm _ σ (Equiv.mulRight σ) fun _ => rfl

/-- [The weight `t / (t - h)` on the first `t - h` items and `0` on the last `h`](goal), for
`h = ⌊α t⌋`. -/
noncomputable def keepWeight (α : ℝ) (t : ℕ) (τ : Fin t) : ℝ :=
  if (τ : ℕ) < t - ⌊α * t⌋₊ then t / (t - ⌊α * t⌋₊) else 0

/-- The [law of the weights when `⌊α t⌋` of the `t` items, chosen at random, are dropped](goal). -/
noncomputable def subsampleWeights (α : ℝ) (t : ℕ) : Measure (Fin t → ℝ) :=
  permutedWeights (keepWeight α t)

section Subsample

variable {α : ℝ} {t : ℕ}

theorem floor_mul_lt (h0 : 0 < α) (h1 : α < 1) (ht : t ≠ 0) :
    (⌊α * t⌋₊ : ℝ) ≤ α * t ∧ (⌊α * t⌋₊ : ℝ) < t := by
  have ht0 : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
  have h2 := Nat.floor_le (mul_nonneg h0.le ht0.le)
  exact ⟨h2, h2.trans_lt (by nlinarith)⟩

theorem card_keep (h : ℕ) :
    (univ.filter fun τ : Fin t => (τ : ℕ) < t - h).card = t - h := by
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.sub_le t h)]

theorem sum_keepWeight (h0 : 0 < α) (h1 : α < 1) (f : ℝ → ℝ) (ht : t ≠ 0) :
    ∑ τ, f (keepWeight α t τ) =
      (t - ⌊α * t⌋₊) * f (t / (t - ⌊α * t⌋₊)) + ⌊α * t⌋₊ * f 0 := by
  obtain ⟨-, h2⟩ := floor_mul_lt h0 h1 ht
  have h3 : ⌊α * t⌋₊ ≤ t := by exact_mod_cast h2.le
  have h4 : ∀ τ, f (keepWeight α t τ) = if (τ : ℕ) < t - ⌊α * t⌋₊ then
      f (t / (t - ⌊α * t⌋₊)) else f 0 := fun τ => by
    rw [keepWeight]; split_ifs <;> rfl
  simp only [h4]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_keep]
  have h5 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    (fun τ : Fin t => (τ : ℕ) < t - ⌊α * t⌋₊)
  rw [card_keep, Finset.card_univ, Fintype.card_fin] at h5
  have h6 : (univ.filter fun τ : Fin t => ¬(τ : ℕ) < t - ⌊α * t⌋₊).card = ⌊α * t⌋₊ := by omega
  rw [h6, Nat.cast_sub h3]

theorem keepWeight_mem (h0 : 0 < α) (h1 : α < 1) (τ : Fin t) :
    0 ≤ keepWeight α t τ ∧ keepWeight α t τ ≤ 1 / (1 - α) := by
  have hα : 0 < 1 - α := by linarith
  have ht : t ≠ 0 := fun h => by subst h; exact τ.elim0
  obtain ⟨h2, h3⟩ := floor_mul_lt h0 h1 ht
  have h4 : (0 : ℝ) < t - ⌊α * t⌋₊ := by linarith
  rw [keepWeight]
  split_ifs
  · refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ h4 hα]; nlinarith
  · exact ⟨le_rfl, by positivity⟩

instance (α : ℝ) (t : ℕ) : IsProbabilityMeasure (subsampleWeights α t) := by
  unfold subsampleWeights permutedWeights; infer_instance

theorem hasUniformWeightMoment_subsample (h0 : 0 < α) (h1 : α < 1) {p : ℝ} (hp : 0 < p) :
    HasUniformWeightMoment (subsampleWeights α) p := by
  refine ⟨(1 / (1 - α)) ^ p, fun t τ => ?_⟩
  have h2 : ∀ᵐ w ∂subsampleWeights α t,
      ENNReal.ofReal (|w τ| ^ p) ≤ ENNReal.ofReal ((1 / (1 - α)) ^ p) :=
    ae_empirical _ fun σ => by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le)
      rw [Function.comp_apply, abs_of_nonneg (keepWeight_mem h0 h1 _).1]
      exact (keepWeight_mem h0 h1 _).2
  exact (lintegral_mono_ae h2).trans_eq (by simp)

/-- **Example 3 of Liao and Kroer.** For [`0 < α < 1`](hyp:h0,h1), [the weights of sampling without
replacement are exchangeable bootstrap weights with `c² = α / (1 - α)`, and all their moments are
bounded over `t`](goal). -/
theorem isExchangeableWeights_subsample (h0 : 0 < α) (h1 : α < 1) :
    IsExchangeableWeights (subsampleWeights α) √(α / (1 - α)) ∧
      ∀ p > 0, HasUniformWeightMoment (subsampleWeights α) p := by
  have hα : 0 < 1 - α := by linarith
  have hsum : ∀ (t : ℕ) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin t)),
      ∑ τ, f ((keepWeight α t ∘ σ) τ) = ∑ τ, f (keepWeight α t τ) := fun t f σ =>
    Equiv.sum_comp σ fun τ => f (keepWeight α t τ)
  have hbd := fun t => keepWeight_mem h0 h1 (t := t)
  refine ⟨⟨fun t => ?_, fun t σ => permutedWeights_exchangeable _ σ, fun t => ?_, fun t => ?_,
    fun ε hε => ?_, Real.sqrt_pos.mpr (by positivity)⟩,
    fun p hp => hasUniformWeightMoment_subsample h0 h1 hp⟩
  · infer_instance
  · exact ae_empirical _ fun σ τ => (hbd t _).1
  · refine ae_empirical _ fun σ => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h2 := (floor_mul_lt h0 h1 ht).2
      have h4 : (t : ℝ) - ⌊α * t⌋₊ ≠ 0 := by linarith
      rw [hsum t (fun x => x) σ, sum_keepWeight h0 h1 (fun x => x) ht]
      rw [mul_zero, add_zero, mul_div_cancel₀ _ h4]
  · -- the average squared deviation is `h / (t - h)`
    have hlim : Tendsto (fun t : ℕ => (⌊α * t⌋₊ : ℝ) / (t - ⌊α * t⌋₊)) atTop
        (𝓝 (α / (1 - α))) := by
      have h2 : Tendsto (fun t : ℕ => (⌊α * t⌋₊ : ℝ) / t) atTop (𝓝 α) :=
        (tendsto_nat_floor_mul_div_atTop h0.le).comp tendsto_natCast_atTop_atTop
      have h3 := h2.div (h2.const_sub 1) hα.ne'
      refine h3.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
      have h4 : (t : ℝ) - ⌊α * t⌋₊ ≠ 0 := by linarith [(floor_mul_lt h0 h1 ht).2]
      rw [Pi.div_apply]
      field_simp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε, eventually_ne_atTop 0] with t h2 ht
    refine (measure_mono_null (t := {w | ¬|(t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 -
      √(α / (1 - α)) ^ 2| < ε}) (fun w hw => not_lt.mpr hw) ?_).symm
    refine ae_iff.mp (ae_empirical _ fun σ => ?_)
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht
    have h4 : (t : ℝ) - ⌊α * t⌋₊ ≠ 0 := by linarith [(floor_mul_lt h0 h1 ht).2]
    rw [hsum t (fun x => (x - 1) ^ 2) σ, sum_keepWeight h0 h1 (fun x => (x - 1) ^ 2) ht,
      Real.sq_sqrt (by positivity)]
    rw [Real.dist_eq] at h2
    have h5 : (t : ℝ)⁻¹ * (((t : ℝ) - ⌊α * t⌋₊) * (t / (t - ⌊α * t⌋₊) - 1) ^ 2 +
        ⌊α * t⌋₊ * (0 - 1) ^ 2) = ⌊α * t⌋₊ / (t - ⌊α * t⌋₊) := by
      generalize (⌊α * t⌋₊ : ℝ) = h at h4
      field_simp
      ring
    rw [h5]
    exact h2

end Subsample

end ExperimentLib.Statistics.Resampling
