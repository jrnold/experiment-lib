module

public import Causalean.Experimentation.DesignBased.Designs.CompleteRandomization
public import ExperimentLib.Statistics.GeoExperiments.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Chen and Au (2022): the framework for randomized paired geo experiments

Sections 1, 3, and 7 of [chen2022]. A geo's iROAS is the ratio (1.1) of its incremental
response to its incremental spend, and Lemma 1 says that the "uninfluenced response"
`Z_g = R_g - θ_g S_g` is the same under treatment and control. Under complete randomization
(Proposition 1) the treated and control geos then carry the same expected empirical law of `Z_g`.
In a paired design with independent fair signs `A_i` (Proposition 2), the residual
`ε_i(θ*) = Y_i - θ* X_i` equals `(Z_{i1} - Z_{i2}) A_i`, so the `ε_i(θ*)` are independent and
symmetric about 0, even when budgets make the spends depend on the whole assignment.
Equation (3.3) solves the mean estimating equation and agrees with (1.3).

The randomization law is the product of fair coins on `Fin 2` (`assign`): coordinate `0` means
the pair's first geo is treated (`A_i = 1`), coordinate `1` the second (`A_i = -1`).

## Main definitions

- `coin`, `assign`: the fair coin on `Fin 2` and the product law of the `n` pair assignments.
- `sgn2`, `flipOn`: the sign `A_i` of a coordinate, and flipping the coordinates in a set.
- `pairDiff`, `resid`: the differences (3.1) and the residuals (3.2).

## Main results

- `lemma_1`: Lemma 1.
- `prop1_treated`, `prop1_control`: Proposition 1, from Causalean's inclusion probability.
- `prop2_eps_eq`, `prop2_iIndepFun`, `prop2_symm`: Proposition 2.
- `map_flipOn_assign`, `map_neg_eq_of_flip`: sign flips preserve the design.
- `eq_3_3_root_iff`, `eq_3_3_eq_eq_1_3`: Equation (3.3).
- `sec7_virtual_increment`, `sec7_virtual_iroas`: the virtual experiment of Section 7.

## References

- [chen2022] A. Chen and T. C. Au, Robust causal inference for incremental return on ad spend
  with randomized paired geo experiments, Ann. Appl. Stat. 16(1) (2022).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ExperimentLib
namespace ChenAu

/-! ### Lemma 1 -/

/-- **Lemma 1.** With `θ_g` the ratio (1.1), `R^T - θ_g S^T = R^C - θ_g S^C`; the ratio needs
`S^T ≠ S^C`. -/
theorem lemma_1 {RT RC ST SC : ℝ} (hS : ST ≠ SC) :
    RT - (RT - RC) / (ST - SC) * ST = RC - (RT - RC) / (ST - SC) * SC := by
  have h : ST - SC ≠ 0 := sub_ne_zero.mpr hS
  field_simp
  ring

/-! ### Proposition 1: complete randomization -/

section CompleteRandomization

open Causalean.Experimentation.DesignBased

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
private lemma E_const {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (c : ℝ) :
    D.E (fun _ ↦ c) = c := by
  simp [FiniteDesign.E, ← Finset.sum_mul, D.p_sum]

private lemma E_sum_mem (n₁ : ℕ) (hn : n₁ ≤ Fintype.card U) (h : U → ℝ) :
    (completeRandomization n₁ hn).E (fun S ↦ ∑ g ∈ S.val, h g) =
      (n₁ : ℝ) / Fintype.card U * ∑ g, h g := by
  have hsum : (fun S : {S : Finset U // S.card = n₁} ↦ ∑ g ∈ S.val, h g) =
      fun S ↦ ∑ g,
        FiniteDesign.ind (fun S : {S : Finset U // S.card = n₁} ↦ g ∈ S.val) S * h g := by
    funext S
    simp [FiniteDesign.ind, Finset.sum_ite_mem]
  rw [hsum, FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_ind, completeRandomization_incl]

/-- **Proposition 1, treated group.** Under complete randomization with `0 < n₁`, the expected
empirical law of `Z_g` over the treated geos is the population law: for every `h`,
`E[(1/n₁) Σ_{g ∈ T} h(Z_g)] = (1/N) Σ_g h(Z_g)`. -/
theorem prop1_treated (n₁ : ℕ) (hn : n₁ ≤ Fintype.card U) (h0 : 0 < n₁) (Z : U → ℝ)
    (h : ℝ → ℝ) :
    (completeRandomization n₁ hn).E (fun S ↦ (∑ g ∈ S.val, h (Z g)) / n₁) =
      (∑ g, h (Z g)) / Fintype.card U := by
  have hn₁ : (n₁ : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  simp_rw [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, ← div_eq_mul_inv, E_sum_mem n₁ hn (fun g ↦ h (Z g))]
  field_simp

/-- **Proposition 1, control group.** Under complete randomization with `n₁ < N`, the expected
empirical law of `Z_g` over the control geos is the population law too. -/
theorem prop1_control (n₁ : ℕ) (hn : n₁ ≤ Fintype.card U) (h1 : n₁ < Fintype.card U)
    (Z : U → ℝ) (h : ℝ → ℝ) :
    (completeRandomization n₁ hn).E
        (fun S ↦ (∑ g ∈ S.valᶜ, h (Z g)) / ((Fintype.card U : ℝ) - n₁)) =
      (∑ g, h (Z g)) / Fintype.card U := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    have : 0 < Fintype.card U := lt_of_le_of_lt (Nat.zero_le _) h1
    exact_mod_cast this.ne'
  have hd : (Fintype.card U : ℝ) - n₁ ≠ 0 := by
    have : (n₁ : ℝ) < Fintype.card U := by exact_mod_cast h1
    linarith
  have hcompl : (fun S : {S : Finset U // S.card = n₁} ↦
      (∑ g ∈ S.valᶜ, h (Z g)) / ((Fintype.card U : ℝ) - n₁)) =
      fun S ↦ ((∑ g, h (Z g)) - ∑ g ∈ S.val, h (Z g)) * ((Fintype.card U : ℝ) - n₁)⁻¹ := by
    funext S
    rw [← Finset.sum_compl_add_sum S.val, div_eq_mul_inv]
    ring
  rw [hcompl, FiniteDesign.E_mul_const, FiniteDesign.E_sub, E_const,
    E_sum_mem n₁ hn (fun g ↦ h (Z g))]
  field_simp

end CompleteRandomization

/-! ### The paired design -/

/-- The fair coin on `Fin 2`: `0` means the pair's first geo is treated, `1` the second. -/
noncomputable def coin : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, ENNReal.inv_two_add_inv_two]

/-- The law of the `n` pair assignments: independent fair coins. -/
noncomputable def assign (n : ℕ) : Measure (Fin n → Fin 2) := Measure.pi fun _ ↦ coin

instance (n : ℕ) : IsProbabilityMeasure (assign n) := by
  unfold assign
  infer_instance

/-- The sign `A_i` of a coordinate: `1` if the first geo is treated, `-1` otherwise. -/
def sgn2 (a : Fin 2) : ℝ := if a = 0 then 1 else -1

theorem sgn2_rev (a : Fin 2) : sgn2 a.rev = -sgn2 a := by
  fin_cases a <;> simp [sgn2]

theorem abs_sgn2 (a : Fin 2) : |sgn2 a| = 1 := by
  fin_cases a <;> simp [sgn2]

theorem map_rev_coin : coin.map Fin.rev = coin := by
  have hm : Measurable (Fin.rev : Fin 2 → Fin 2) := measurable_of_finite _
  rw [coin, Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, add_comm]
  · rfl
  · exact hm.aemeasurable

/-- Flip the coordinates of an assignment that lie in `F`. -/
def flipOn {n : ℕ} (F : Finset (Fin n)) (A : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ if i ∈ F then (A i).rev else A i

/-- Flipping any set of coordinates preserves the design. -/
theorem map_flipOn_assign {n : ℕ} (F : Finset (Fin n)) : (assign n).map (flipOn F) = assign n := by
  have hf : ∀ i : Fin n, AEMeasurable (fun a : Fin 2 ↦ if i ∈ F then a.rev else a) coin :=
    fun i ↦ (measurable_of_finite _).aemeasurable
  have h := Measure.pi_map_pi (μ := fun _ : Fin n ↦ coin) hf
  have hc : ∀ i : Fin n, coin.map (fun a : Fin 2 ↦ if i ∈ F then a.rev else a) = coin := by
    intro i
    by_cases hi : i ∈ F
    · simpa [hi] using map_rev_coin
    · simp [hi]
  simp only [hc] at h
  exact h

/-- If flipping every coordinate negates `f`, the law of `f` under the design is symmetric
about 0. -/
theorem map_neg_eq_of_flip {n : ℕ} {f : (Fin n → Fin 2) → ℝ}
    (hf : ∀ A, f (flipOn univ A) = -f A) :
    (assign n).map (fun A ↦ -f A) = (assign n).map f := by
  have hfun : (fun A ↦ -f A) = f ∘ flipOn univ := by
    funext A
    simp [hf]
  rw [hfun, ← Measure.map_map (measurable_of_countable f) (measurable_of_countable _),
    map_flipOn_assign]

/-- The observed differences (3.1) of a quantity `V` (spend or response), where `V i j A` is the
value for geo `j` of pair `i` under the assignment `A`; it may depend on the whole assignment. -/
def pairDiff {n : ℕ} (V : Fin n → Fin 2 → (Fin n → Fin 2) → ℝ) (A : Fin n → Fin 2)
    (i : Fin n) : ℝ :=
  (V i 0 A - V i 1 A) * sgn2 (A i)

/-- The residuals (3.2), `ε_i(θ) = Y_i - θ X_i`. -/
def resid {n : ℕ} (X Y : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ := fun i ↦ Y i - θ * X i

/-! ### Proposition 2 -/

section Proposition2

variable {n : ℕ} {S R : Fin n → Fin 2 → (Fin n → Fin 2) → ℝ} {Z : Fin n → Fin 2 → ℝ} {θ : ℝ}

/-- **Proposition 2, the key step.** Under Assumptions 0 and 1 (`R - θ* S = Z` for every geo and
every assignment), `ε_i(θ*) = (Z_{i1} - Z_{i2}) A_i`. -/
theorem prop2_eps_eq (hZ : ∀ A i j, R i j A - θ * S i j A = Z i j) (A : Fin n → Fin 2)
    (i : Fin n) :
    resid (pairDiff S A) (pairDiff R A) θ i = (Z i 0 - Z i 1) * sgn2 (A i) := by
  simp only [resid, pairDiff]
  rw [← hZ A i 0, ← hZ A i 1]
  ring

/-- **Proposition 2, independence.** The residuals `ε_i(θ*)` are mutually independent. -/
theorem prop2_iIndepFun (hZ : ∀ A i j, R i j A - θ * S i j A = Z i j) :
    iIndepFun (fun i A ↦ resid (pairDiff S A) (pairDiff R A) θ i) (assign n) := by
  have h : (fun i A ↦ resid (pairDiff S A) (pairDiff R A) θ i) =
      fun i A ↦ (fun a : Fin 2 ↦ (Z i 0 - Z i 1) * sgn2 a) (A i) := by
    funext i A
    exact prop2_eps_eq hZ A i
  rw [h]
  exact iIndepFun_pi fun i ↦
    (measurable_of_finite (fun a : Fin 2 ↦ (Z i 0 - Z i 1) * sgn2 a)).aemeasurable

/-- **Proposition 2, symmetry.** Each `ε_i(θ*)` has the same law as `-ε_i(θ*)`. -/
theorem prop2_symm (hZ : ∀ A i j, R i j A - θ * S i j A = Z i j) (i : Fin n) :
    (assign n).map (fun A ↦ -resid (pairDiff S A) (pairDiff R A) θ i) =
      (assign n).map (fun A ↦ resid (pairDiff S A) (pairDiff R A) θ i) := by
  refine map_neg_eq_of_flip fun A ↦ ?_
  rw [prop2_eps_eq hZ, prop2_eps_eq hZ]
  simp [flipOn, sgn2_rev]

end Proposition2

/-! ### Equation (3.3) -/

/-- **Equation (3.3).** When `Σ X_i ≠ 0`, `θ` solves `(1/n) Σ ε_i(θ) = 0` exactly when
`θ = Σ Y_i / Σ X_i`. -/
theorem eq_3_3_root_iff {n : ℕ} {X Y : Fin n → ℝ} (hX : ∑ i, X i ≠ 0) (θ : ℝ) :
    (1 / n : ℝ) * ∑ i, resid X Y θ i = 0 ↔ θ = (∑ i, Y i) / ∑ i, X i := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hX
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hsum : ∑ i, resid X Y θ i = ∑ i, Y i - θ * ∑ i, X i := by
    simp [resid, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsum, eq_div_iff hX]
  constructor
  · intro h
    have : ∑ i, Y i - θ * ∑ i, X i = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · simp at h; exact absurd h hn0
      · exact h
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

section Coincidence

open ExperimentLib.Statistics.GeoExperiments

/-- **Equation (3.3) coincides with (1.3).** In the paired design, with `c i` the treated geo of
pair `i`, treated set `T = {(i, c i)}` and control set its complement (so `|T| = |C| = n`), the
difference-in-means ratio (1.3) equals `Σ Y_i / Σ X_i`, where
`X_i = S_{(i, c i)} - S_{(i, other)}` and similarly for `Y_i`. -/
theorem eq_3_3_eq_eq_1_3 {n : ℕ} (c : Fin n → Fin 2) (S R : Fin n × Fin 2 → ℝ) :
    let T := rankGroupTreated c
    ((∑ g ∈ T, R g) / #T - (∑ g ∈ Tᶜ, R g) / #Tᶜ) /
        ((∑ g ∈ T, S g) / #T - (∑ g ∈ Tᶜ, S g) / #Tᶜ) =
      (∑ i, (R (i, c i) - R (i, (c i).rev))) / ∑ i, (S (i, c i) - S (i, (c i).rev)) := by
  intro T
  have hT : #T = n := by simp [T, card_rankGroupTreated]
  have hTc : #Tᶜ = n := by
    rw [Finset.card_compl, hT, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hsT : ∀ V : Fin n × Fin 2 → ℝ, ∑ g ∈ T, V g = ∑ i, V (i, c i) := by
    intro V
    simp only [T, rankGroupTreated]
    rw [Finset.sum_image]
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  have hsTc : ∀ V : Fin n × Fin 2 → ℝ, ∑ g ∈ Tᶜ, V g = ∑ i, V (i, (c i).rev) := by
    intro V
    have hall : ∑ g, V g = ∑ i, (V (i, c i) + V (i, (c i).rev)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_two]
      rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h | h <;> rw [h] <;> simp [add_comm]
    have := Finset.sum_compl_add_sum T V
    rw [hall, hsT, Finset.sum_add_distrib] at this
    linarith
  rw [hT, hTc, hsT, hsT, hsTc, hsTc, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hn]

end Coincidence

/-! ### Section 7: the virtual experiment -/

/-- **Section 7, the incremental spend of the virtual experiment.** With the budget
`B = 0.25 r Σ_g S_g^{(C)}`, doubling it and spreading it over all geos in proportion to their
control spends gives `ΔS_g = 0.5 r S_g^{(C)}`. -/
theorem sec7_virtual_increment {N : ℕ} (Sc : Fin N → ℝ) (r : ℝ) (hS : ∑ g, Sc g ≠ 0)
    (g : Fin N) :
    Sc g * (2 * (1 / 4 * r * ∑ g', Sc g')) / ∑ g', Sc g' = 1 / 2 * r * Sc g := by
  field_simp
  ring

/-- **Section 7, the virtual-experiment iROAS.** With `S_g^{(C)} = 0.01 z_g (1 + 0.25 (-1)^g)`,
`ΔS_g = 0.5 r S_g^{(C)}`, and `θ_g = θ₀ (1 + δ (-1)^g)` for geos `g = 1, ..., N`, the ratio
`Σ θ_g ΔS_g / Σ ΔS_g` of (1.2) equals
`θ₀ + δ θ₀ Σ z_g (0.25 + (-1)^g) / Σ z_g (1 + 0.25 (-1)^g)`. -/
theorem sec7_virtual_iroas {N : ℕ} (z : Fin N → ℝ) (θ₀ δ r : ℝ) (hr : r ≠ 0)
    (hD : ∑ g : Fin N, z g * (1 + 1 / 4 * (-1 : ℝ) ^ ((g : ℕ) + 1)) ≠ 0) :
    let s : Fin N → ℝ := fun g ↦ (-1 : ℝ) ^ ((g : ℕ) + 1)
    let dS : Fin N → ℝ := fun g ↦ 1 / 2 * r * (1 / 100 * z g * (1 + 1 / 4 * s g))
    (∑ g, θ₀ * (1 + δ * s g) * dS g) / ∑ g, dS g =
      θ₀ + δ * θ₀ * (∑ g, z g * (1 / 4 + s g)) / ∑ g, z g * (1 + 1 / 4 * s g) := by
  intro s dS
  have hs : ∀ g, s g ^ 2 = 1 := fun g ↦ by
    simp only [s, ← pow_mul]
    exact Even.neg_one_pow ⟨(g : ℕ) + 1, by ring⟩
  have hnum : ∑ g, θ₀ * (1 + δ * s g) * dS g =
      r / 200 * θ₀ * (∑ g, z g * (1 + 1 / 4 * s g) + δ * ∑ g, z g * (1 / 4 + s g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [dS]
    linear_combination (r * θ₀ * z g * δ / 800) * hs g
  have hden : ∑ g, dS g = r / 200 * ∑ g, z g * (1 + 1 / 4 * s g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [dS]
    ring
  have hD' : ∑ g, z g * (1 + 1 / 4 * s g) ≠ 0 := hD
  have hr' : r / 200 ≠ 0 := by positivity
  rw [hnum, hden, mul_assoc, mul_div_mul_left _ _ hr', mul_add, add_div,
    mul_div_assoc, div_self hD', mul_one]
  ring

end ChenAu
end ExperimentLib
