/-
Faridani & Leung (arXiv 2609.08335 v1), §3.2: the finite core of the minimax lower bound
(Theorem 2) and the rate algebra.

* `paley_zygmund`: the Paley–Zygmund inequality for a finite design,
  `(1 − θ)²(EZ)² ≤ P(Z ≥ θ EZ)·EZ²` for `Z ≥ 0`, proved without square roots.
* Rademacher sums `S = ∑ₖ wₖRₖ` under the uniform design on signs (`radDesign`):
  `E_radSum_sq` (`ES² = ∑ wₖ²`), `E_radSum_four_le` (`ES⁴ ≤ 3(∑ wₖ²)²`, the bound the paper takes
  from Marcinkiewicz–Zygmund), `Pr_radSum_sq_ge` (eq. `pz_bound`: `P(S² ≥ ½∑wₖ²) ≥ 1/12`) and
  `Pr_radSum_ge_of_abs` (Step 2: `P(S ≥ t) ≥ 1/24` whenever `2t²J ≤ (∑|wₖ|)²`). No symmetrization
  `wₖ ↦ |wₖ|` is needed: the moment bounds hold for signed weights.
* `exists_signs` (Step 3): averaging over the signs gives a fixed sign vector `r` with
  `P(∑ₖ wₖ(𝐒)rₖ ≥ t) ≥ P(∑|wₖ(𝐒)| ≥ C)/24`, for any design of `𝐒` and any linear weights.
* `stepY` (Step 1): the paper's outcome `a⁻¹D_{k(x)}`, that is
  `Yₓ(S) = h^{−γ}·1{S ∩ B(k(x), h) ≠ ∅}` with `h = a^{1/γ}`. The cover puts `x` within `h` of
  `k(x)` only near the region, while Assumption 1 is about every point of the space, and for units
  farther away the outcome satisfies it with no constant (`stepY_not_spillover`). Setting the
  outcome to zero at those units (`stepYLocal`) repairs it with `c = 2^γ` (`stepYLocal_spillover`),
  and no smaller constant works for `γ = 1` (`stepYLocal_not_spillover`). Assumption 1 lets the
  proof choose `c`.
* `optBeta_balance` (eq. `optr`): with `β = λ^{−1/(1 + d/(2γ))}`, the bias rate `(βλ)^{−γ}` equals
  the standard-deviation rate `β^{d/2} = λ^{−d/(2 + d/γ)}`. `four_fifths_lt_rate_exp_iff` (Remark
  1): the rate-optimal `β` meets Ross's condition `β = o(n^{−4/(5d)})` when `λ = n^{1/d}` iff `γ >
  2d`.
-/
module

public import ExperimentLib.Papers.FaridaniLeung.Design
public import ExperimentLib.Papers.FaridaniLeung.Setting
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (uniformDesign E_uniformDesign_comp)

namespace ExperimentLib.FaridaniLeung

/-! ### Paley–Zygmund -/

section PZ

variable {Ω : Type*} [Fintype Ω]

/-- **Paley–Zygmund.** For [a finite design](hyp:D), [a nonnegative statistic `Z`](hyp:hZ) and
[`θ ∈ [0, 1]`](hyp:hθ0,hθ1), [`(1 − θ)²(EZ)² ≤ P(Z ≥ θ EZ)·E[Z²]`](goal). -/
theorem paley_zygmund (D : FiniteDesign Ω) (Z : Ω → ℝ) (hZ : ∀ z, 0 ≤ Z z) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * D.E Z ^ 2 ≤ D.Pr (fun z => θ * D.E Z ≤ Z z) * D.E (fun z => Z z ^ 2) := by
  set m := D.E Z with hm_def
  set q := D.E (fun z => Z z ^ 2) with hq_def
  set a := D.Pr (fun z => θ * m ≤ Z z) with ha_def
  have hm : 0 ≤ m := FiniteDesign.E_nonneg D hZ
  have hq : 0 ≤ q := FiniteDesign.E_nonneg D fun z => sq_nonneg _
  have ha : 0 ≤ a := FiniteDesign.Pr_nonneg _ _
  set I := FiniteDesign.ind (fun z => θ * m ≤ Z z) with hI_def
  -- `Z ≤ θm + Z·1_A`
  have h1 : (1 - θ) * m ≤ D.E (fun z => Z z * I z) := by
    have hpt : ∀ z, Z z ≤ θ * m + Z z * I z := by
      intro z
      simp only [hI_def, FiniteDesign.ind]
      split_ifs with h
      · nlinarith [hZ z, mul_nonneg hθ0 hm]
      · push_neg at h; linarith
    have := FiniteDesign.E_mono D hpt
    rw [FiniteDesign.E_add, FiniteDesign.E_const] at this
    linarith
  -- `2Z·1_A ≤ tZ² + 1_A/t`
  have h2 : ∀ t > 0, 2 * D.E (fun z => Z z * I z) ≤ t * q + a * t⁻¹ := by
    intro t ht
    have hpt : ∀ z, 2 * (Z z * I z) ≤ t * Z z ^ 2 + I z * t⁻¹ := by
      intro z
      have hi : I z ^ 2 = I z := by
        simp only [hI_def, FiniteDesign.ind]; split_ifs <;> norm_num
      have key : t * Z z ^ 2 + I z * t⁻¹ - 2 * (Z z * I z)
          = (t * Z z - I z) ^ 2 * t⁻¹ + (I z - I z ^ 2) * t⁻¹ := by
        field_simp
        ring
      rw [hi, sub_self, zero_mul, add_zero] at key
      have : 0 ≤ (t * Z z - I z) ^ 2 * t⁻¹ := by positivity
      linarith
    have := FiniteDesign.E_mono D hpt
    rw [FiniteDesign.E_const_mul, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_mul_const] at this
    exact this
  -- optimize over `t`
  set u := (1 - θ) * m with hu_def
  have hu : 0 ≤ u := mul_nonneg (by linarith) hm
  have hgoal : (1 - θ) ^ 2 * m ^ 2 = u ^ 2 := by rw [hu_def]; ring
  rw [hgoal]
  rcases hu.eq_or_lt with hu0 | hu0
  · rw [← hu0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg ha hq
  rcases ha.eq_or_lt with ha0 | ha0
  · exfalso
    have h := h2 (u / (q + 1)) (by positivity)
    rw [← ha0, zero_mul, add_zero] at h
    have hle : u / (q + 1) * q ≤ u := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have h := h2 (a / u) (by positivity)
    have e : a * (a / u)⁻¹ = u := by field_simp
    rw [e] at h
    have h3 : u ≤ a / u * q := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hu
    rw [show u * (a / u * q) = a * q by field_simp] at h4
    nlinarith

end PZ

/-! ### Rademacher sums -/

section Rademacher

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- [Uniformly random signs](goal) on [an index set](hyp:κ): i.i.d. Rademacher variables. -/
noncomputable def radDesign (κ : Type*) [Fintype κ] [DecidableEq κ] : FiniteDesign (κ → Bool) :=
  uniformDesign (κ → Bool)

/-- [The sign `Rₖ = ±1`](goal) of [coordinate `k`](hyp:k) at [a draw](hyp:z). -/
def rad (z : κ → Bool) (k : κ) : ℝ := if z k then 1 else -1

/-- [The Rademacher sum `∑_{k∈T} wₖRₖ`](goal) for [weights](hyp:w), [an index set](hyp:T) and [a
draw](hyp:z). -/
noncomputable def radSum (w : κ → ℝ) (T : Finset κ) (z : κ → Bool) : ℝ := ∑ k ∈ T, w k * rad z k

/-- [Flip coordinate `a`](goal) of [a draw](hyp:z). -/
def flipAt (a : κ) (z : κ → Bool) : κ → Bool := Function.update z a (!z a)

omit [Fintype κ] in
lemma flipAt_flipAt (a : κ) (z : κ → Bool) : flipAt a (flipAt a z) = z := by
  funext k
  by_cases h : k = a
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update, h]

/-- [Flipping coordinate `a`](goal) as a permutation of the draws. -/
def flipEquiv (a : κ) : Equiv.Perm (κ → Bool) :=
  ⟨flipAt a, flipAt a, flipAt_flipAt a, flipAt_flipAt a⟩

omit [Fintype κ] in
lemma flipEquiv_apply (a : κ) (z : κ → Bool) : flipEquiv a z = flipAt a z := rfl

omit [Fintype κ] in
lemma rad_flipAt_self (a : κ) (z : κ → Bool) : rad (flipAt a z) a = -rad z a := by
  unfold rad flipAt
  cases z a <;> simp

omit [Fintype κ] in
lemma rad_flipAt_ne {a k : κ} (h : k ≠ a) (z : κ → Bool) : rad (flipAt a z) k = rad z k := by
  unfold rad flipAt
  rw [Function.update_of_ne h]

omit [Fintype κ] [DecidableEq κ] in
lemma rad_sq (z : κ → Bool) (k : κ) : rad z k ^ 2 = 1 := by
  unfold rad; split_ifs <;> norm_num

/-- If [a statistic does not depend on coordinate `a`](hyp:hf), [its product with `Rₐ` has mean
zero](goal). -/
lemma E_mul_rad_eq_zero (f : (κ → Bool) → ℝ) (a : κ) (hf : ∀ z, f (flipAt a z) = f z) :
    (radDesign κ).E (fun z => f z * rad z a) = 0 := by
  have h := E_uniformDesign_comp (flipEquiv a) (fun z => f z * rad z a)
  have h2 : (uniformDesign (κ → Bool)).E (fun z => f (flipEquiv a z) * rad (flipEquiv a z) a)
      = -(uniformDesign (κ → Bool)).E (fun z => f z * rad z a) := by
    rw [← FiniteDesign.E_neg]
    refine FiniteDesign.E_congr _ fun z => ?_
    simp only [flipEquiv_apply, hf, rad_flipAt_self]
    ring
  unfold radDesign
  linarith

omit [Fintype κ] in
lemma radSum_insert {a : κ} {T : Finset κ} (ha : a ∉ T) (w : κ → ℝ) (z : κ → Bool) :
    radSum w (insert a T) z = w a * rad z a + radSum w T z :=
  Finset.sum_insert ha

omit [Fintype κ] in
lemma radSum_flipAt {a : κ} {T : Finset κ} (ha : a ∉ T) (w : κ → ℝ) (z : κ → Bool) :
    radSum w T (flipAt a z) = radSum w T z :=
  Finset.sum_congr rfl fun k hk => by rw [rad_flipAt_ne (fun h => ha (by rw [← h]; exact hk))]

/-- **Second moment.** For [weights](hyp:w) and [an index set](hyp:T),
[`E(∑_{k∈T} wₖRₖ)² = ∑_{k∈T} wₖ²`](goal). -/
theorem E_radSum_sq (w : κ → ℝ) (T : Finset κ) :
    (radDesign κ).E (fun z => radSum w T z ^ 2) = ∑ k ∈ T, w k ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [radSum, FiniteDesign.E_const]
  | insert a T ha ih =>
    have hpt : ∀ z, radSum w (insert a T) z ^ 2
        = radSum w T z ^ 2 + w a ^ 2 + (2 * w a * radSum w T z) * rad z a := by
      intro z
      rw [radSum_insert ha]
      linear_combination (w a ^ 2) * rad_sq z a
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const,
      ih, E_mul_rad_eq_zero (fun z => 2 * w a * radSum w T z) a
        (fun z => by rw [radSum_flipAt ha]), Finset.sum_insert ha]
    ring

/-- **Fourth moment.** For [weights](hyp:w) and [an index set](hyp:T),
[`E(∑_{k∈T} wₖRₖ)⁴ ≤ 3(∑_{k∈T} wₖ²)²`](goal). -/
theorem E_radSum_four_le (w : κ → ℝ) (T : Finset κ) :
    (radDesign κ).E (fun z => radSum w T z ^ 4) ≤ 3 * (∑ k ∈ T, w k ^ 2) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp [radSum, FiniteDesign.E_const]
  | insert a T ha ih =>
    have hpt : ∀ z, radSum w (insert a T) z ^ 4
        = radSum w T z ^ 4 + 6 * w a ^ 2 * radSum w T z ^ 2 + w a ^ 4
          + (4 * w a * radSum w T z ^ 3 + 4 * w a ^ 3 * radSum w T z) * rad z a := by
      intro z
      rw [radSum_insert ha]
      linear_combination (6 * radSum w T z ^ 2 * w a ^ 2 + 4 * radSum w T z * w a ^ 3 * rad z a
        + w a ^ 4 * (rad z a ^ 2 + 1)) * rad_sq z a
    rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add,
      FiniteDesign.E_const, FiniteDesign.E_const_mul, E_radSum_sq,
      E_mul_rad_eq_zero (fun z => 4 * w a * radSum w T z ^ 3 + 4 * w a ^ 3 * radSum w T z) a
        (fun z => by rw [radSum_flipAt ha]), Finset.sum_insert ha]
    have hQ : 0 ≤ ∑ k ∈ T, w k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    nlinarith [sq_nonneg (w a ^ 2)]

/-- **Eq. `pz_bound`.** For [any weights](hyp:w),
[`P((∑ₖ wₖRₖ)² ≥ ½∑ₖ wₖ²) ≥ 1/12`](goal). -/
theorem Pr_radSum_sq_ge (w : κ → ℝ) :
    1 / 12 ≤ (radDesign κ).Pr (fun z => (1 / 2) * ∑ k, w k ^ 2 ≤ radSum w univ z ^ 2) := by
  set Q := ∑ k, w k ^ 2 with hQ_def
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hpz := paley_zygmund (radDesign κ) (fun z => radSum w univ z ^ 2)
    (fun z => sq_nonneg _) (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [E_radSum_sq, ← hQ_def] at hpz
  have h4 : (radDesign κ).E (fun z => (radSum w univ z ^ 2) ^ 2) ≤ 3 * Q ^ 2 := by
    rw [FiniteDesign.E_congr _ (fun z => (pow_mul (radSum w univ z) 2 2).symm)]
    exact E_radSum_four_le w univ
  set P := (radDesign κ).Pr (fun z => (1 / 2) * Q ≤ radSum w univ z ^ 2)
  have hP0 : 0 ≤ P := FiniteDesign.Pr_nonneg _ _
  rcases hQ.eq_or_lt with hQ0 | hQ0
  · -- the event is sure
    have : P = 1 := by
      simp only [P, ← hQ0, mul_zero]
      unfold FiniteDesign.Pr FiniteDesign.ind
      simp [sq_nonneg, FiniteDesign.E_const]
    rw [this]; norm_num
  · have h5 := mul_le_mul_of_nonneg_left h4 hP0
    have h6 : (1 / 4) * Q ^ 2 ≤ 3 * P * Q ^ 2 := by nlinarith
    by_contra hlt
    push_neg at hlt
    have := mul_lt_mul_of_pos_right hlt (pow_pos hQ0 2)
    nlinarith

/-- [Negate every sign](goal) of [a draw](hyp:z). -/
def negAll (z : κ → Bool) : κ → Bool := fun k => !z k

/-- [Negating every sign](goal) as a permutation of the draws. -/
def negEquiv : Equiv.Perm (κ → Bool) :=
  ⟨negAll, negAll, fun z => by funext k; simp [negAll], fun z => by funext k; simp [negAll]⟩

omit [Fintype κ] [DecidableEq κ] in
lemma negEquiv_apply (z : κ → Bool) : (negEquiv : Equiv.Perm (κ → Bool)) z = negAll z := rfl

omit [Fintype κ] [DecidableEq κ] in
lemma radSum_negAll (w : κ → ℝ) (T : Finset κ) (z : κ → Bool) :
    radSum w T (negAll z) = -radSum w T z := by
  unfold radSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold rad negAll
  cases z k <;> simp

/-- **Step 2, signed form.** For [any weights](hyp:w) and [`t ≥ 0`](hyp:ht) with
[`2t² ≤ ∑ₖ wₖ²`](hyp:h), [`P(∑ₖ wₖRₖ ≥ t) ≥ 1/24`](goal). -/
theorem Pr_radSum_ge (w : κ → ℝ) {t : ℝ} (ht : 0 ≤ t) (h : 2 * t ^ 2 ≤ ∑ k, w k ^ 2) :
    1 / 24 ≤ (radDesign κ).Pr (fun z => t ≤ radSum w univ z) := by
  have hsym : (radDesign κ).Pr (fun z => t ≤ -radSum w univ z)
      = (radDesign κ).Pr (fun z => t ≤ radSum w univ z) := by
    unfold FiniteDesign.Pr radDesign
    rw [← E_uniformDesign_comp negEquiv]
    refine FiniteDesign.E_congr _ fun z => ?_
    simp only [negEquiv_apply, FiniteDesign.ind, radSum_negAll, neg_neg]
  have hpt : ∀ z, FiniteDesign.ind (fun z => (1 / 2) * ∑ k, w k ^ 2 ≤ radSum w univ z ^ 2) z
      ≤ FiniteDesign.ind (fun z => t ≤ radSum w univ z) z
        + FiniteDesign.ind (fun z => t ≤ -radSum w univ z) z := by
    intro z
    by_cases hz : (1 / 2) * ∑ k, w k ^ 2 ≤ radSum w univ z ^ 2
    · have hsq : t ^ 2 ≤ |radSum w univ z| ^ 2 := by rw [sq_abs]; linarith
      have habs : t ≤ |radSum w univ z| := (sq_le_sq₀ ht (abs_nonneg _)).mp hsq
      rcases le_abs.mp habs with h1 | h1
      · have := FiniteDesign.ind_nonneg (fun z => t ≤ -radSum w univ z) z
        simp only [FiniteDesign.ind, hz, h1, if_true] at this ⊢
        linarith
      · have := FiniteDesign.ind_nonneg (fun z => t ≤ radSum w univ z) z
        simp only [FiniteDesign.ind, hz, h1, if_true] at this ⊢
        linarith
    · simp only [FiniteDesign.ind, hz, if_false]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hle := FiniteDesign.E_mono (radDesign κ) hpt
  rw [FiniteDesign.E_add] at hle
  have hpz := Pr_radSum_sq_ge w
  unfold FiniteDesign.Pr at hpz hsym ⊢
  linarith

/-- **Step 2 of Theorem 2.** For [nonempty](hyp:κ) `κ` with `J = |κ|`, [any weights](hyp:w) and
[`t ≥ 0`](hyp:ht) with [`2t²J ≤ (∑ₖ |wₖ|)²`](hyp:h), [`P(∑ₖ wₖRₖ ≥ t) ≥ 1/24`](goal). With
`∑|wₖ| ≥ c_θ/4` and `t = δ/√J`, this is the paper's eq. `rademacher`. -/
theorem Pr_radSum_ge_of_abs [Nonempty κ] (w : κ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : 2 * t ^ 2 * Fintype.card κ ≤ (∑ k, |w k|) ^ 2) :
    1 / 24 ≤ (radDesign κ).Pr (fun z => t ≤ radSum w univ z) := by
  refine Pr_radSum_ge w ht ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun k => |w k|)
  simp only [sq_abs, Finset.card_univ] at hcs
  have hJ : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have : 2 * t ^ 2 * Fintype.card κ ≤ Fintype.card κ * ∑ k, w k ^ 2 := h.trans hcs
  nlinarith

/-- **Step 3 of Theorem 2.** For [any finite design of the treatments](hyp:D), [linear weights
`wₖ(𝐒)`](hyp:w) on [a nonempty cover](hyp:κ), [`t ≥ 0`](hyp:ht) and [`C`](hyp:C) with
[`2t²J ≤ C²`](hyp:hCt) and [`C ≥ 0`](hyp:hC), [there is a fixed sign vector `r` with
`P(∑ₖ wₖ(𝐒)rₖ ≥ t) ≥ P(∑ₖ |wₖ(𝐒)| ≥ C)/24`](goal). With `Yₓ(S) = r_{k(x)}`, `θ₀ = 0` and
`θ̂_ω = ∑ₖ wₖ(𝐒)rₖ`. -/
theorem exists_signs {Ω : Type*} [Fintype Ω] [Nonempty κ] (D : FiniteDesign Ω)
    (w : Ω → κ → ℝ) {C t : ℝ} (ht : 0 ≤ t) (hCt : 2 * t ^ 2 * Fintype.card κ ≤ C ^ 2)
    (hC : 0 ≤ C) :
    ∃ s : κ → Bool, D.Pr (fun ω => C ≤ ∑ k, |w ω k|) / 24
      ≤ D.Pr (fun ω => t ≤ radSum (w ω) univ s) := by
  have hswap : (radDesign κ).E (fun s => D.Pr (fun ω => t ≤ radSum (w ω) univ s))
      = D.E (fun ω => (radDesign κ).Pr (fun s => t ≤ radSum (w ω) univ s)) := by
    unfold FiniteDesign.Pr FiniteDesign.E
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun s _ => by
      simp only [FiniteDesign.ind]; ring
  have hlow : D.Pr (fun ω => C ≤ ∑ k, |w ω k|) / 24
      ≤ D.E (fun ω => (radDesign κ).Pr (fun s => t ≤ radSum (w ω) univ s)) := by
    unfold FiniteDesign.Pr
    rw [div_eq_mul_inv, ← FiniteDesign.E_mul_const]
    refine FiniteDesign.E_mono D fun ω => ?_
    by_cases hω : C ≤ ∑ k, |w ω k|
    · rw [show FiniteDesign.ind (fun ω => C ≤ ∑ k, |w ω k|) ω = 1 from if_pos hω, one_mul]
      have hsq : C ^ 2 ≤ (∑ k, |w ω k|) ^ 2 := pow_le_pow_left₀ hC hω 2
      exact le_trans (le_of_eq (by norm_num)) (Pr_radSum_ge_of_abs (w ω) ht (hCt.trans hsq))
    · rw [show FiniteDesign.ind (fun ω => C ≤ ∑ k, |w ω k|) ω = 0 from if_neg hω, zero_mul]
      exact FiniteDesign.Pr_nonneg _ _
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s : κ → Bool => D.Pr (fun ω => t ≤ radSum (w ω) univ s))
  refine ⟨s, hlow.trans ?_⟩
  rw [← hswap]
  calc (radDesign κ).E (fun s => D.Pr (fun ω => t ≤ radSum (w ω) univ s))
      ≤ (radDesign κ).E (fun _ => D.Pr (fun ω => t ≤ radSum (w ω) univ s)) :=
        FiniteDesign.E_mono _ hs
    _ = D.Pr (fun ω => t ≤ radSum (w ω) univ s) := FiniteDesign.E_const _ _

end Rademacher

/-! ### Step 1: the outcome `a⁻¹D_{k(x)}` and Assumption 1 -/

section Step1

variable {E : Type*} [PseudoMetricSpace E]

/-- [The Step 1 outcome `Yₓ(S) = h^{−γ}·1{S ∩ B(k(x), h) ≠ ∅}`](goal), for [a cover map](hyp:k),
[the cover radius `h = a^{1/γ}`](hyp:h), [the exponent](hyp:γ), [a unit position](hyp:x) and [a
treatment set](hyp:S). With `h^{−γ} = a⁻¹` this is the paper's `a⁻¹D_{k(x)}`. -/
noncomputable def stepY (k : E → E) (h γ : ℝ) (x : E) (S : Finset E) : ℝ :=
  h ^ (-γ) * (if ∃ y ∈ S, dist (k x) y ≤ h then 1 else 0)

open Classical in
/-- [The Step 1 outcome with a local cover condition](goal): `stepY` for units within `h` of their
cover point and `0` for the others, for [a cover map](hyp:k), [the cover radius](hyp:h), [the
exponent](hyp:γ), [a unit position](hyp:x) and [a treatment set](hyp:S). -/
noncomputable def stepYLocal (k : E → E) (h γ : ℝ) (x : E) (S : Finset E) : ℝ :=
  if dist x (k x) ≤ h then stepY k h γ x S else 0

/-- **The repaired Step 1 outcome satisfies Assumption 1 with `c = 2^γ`.** For [`h > 0`](hyp:hh),
[`γ ≥ 0`](hyp:hγ), [`c ≥ 2^γ`](hyp:hc), and any map `k`, [`stepYLocal` satisfies Assumption 1 with
constants `c, γ`](goal). No unit has to be within `h` of its cover point. -/
theorem stepYLocal_spillover (k : E → E) {h γ c : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ)
    (hc : 2 ^ γ ≤ c) : PtSpillover (stepYLocal k h γ) c γ := by
  intro x s hs S S' hagree
  have hcs : 0 ≤ c * s ^ (-γ) :=
    mul_nonneg ((Real.rpow_pos_of_pos (by norm_num) γ).le.trans hc) (Real.rpow_pos_of_pos hs _).le
  by_cases hk : dist x (k x) ≤ h
  swap
  · simpa [stepYLocal, hk] using hcs
  simp only [stepYLocal, hk, if_true]
  by_cases hs2 : 2 * h ≤ s
  · have near : ∀ y, dist (k x) y ≤ h → dist x y ≤ s := fun y hy => by
      linarith [dist_triangle x (k x) y, hk]
    have hiff : (∃ y ∈ S, dist (k x) y ≤ h) ↔ (∃ y ∈ S', dist (k x) y ≤ h) :=
      ⟨fun ⟨y, hy, hd⟩ => ⟨y, (hagree y (near y hd)).mp hy, hd⟩,
        fun ⟨y, hy, hd⟩ => ⟨y, (hagree y (near y hd)).mpr hy, hd⟩⟩
    simp only [stepY, hiff, sub_self, abs_zero]
    exact hcs
  · have h2h : s ≤ 2 * h := (lt_of_not_ge hs2).le
    have hhγ : 0 < h ^ (-γ) := Real.rpow_pos_of_pos hh _
    have hdiff : |stepY k h γ x S - stepY k h γ x S'| ≤ h ^ (-γ) := by
      unfold stepY
      rw [← mul_sub, abs_mul, abs_of_pos hhγ]
      refine mul_le_of_le_one_right hhγ.le ?_
      split_ifs <;> norm_num
    have hrate : h ^ (-γ) = 2 ^ γ * (2 * h) ^ (-γ) := by
      rw [Real.mul_rpow (by norm_num) hh.le, ← mul_assoc, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) γ).ne', one_mul]
    have hmono : (2 * h) ^ (-γ) ≤ s ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hs h2h (by linarith)
    calc |stepY k h γ x S - stepY k h γ x S'| ≤ h ^ (-γ) := hdiff
      _ = 2 ^ γ * (2 * h) ^ (-γ) := hrate
      _ ≤ c * s ^ (-γ) :=
          mul_le_mul hc hmono (Real.rpow_pos_of_pos (by positivity) _).le
            ((Real.rpow_pos_of_pos (by norm_num) γ).le.trans hc)

/-- **The printed Step 1 outcome satisfies Assumption 1 when every point is covered.** For
[`h > 0`](hyp:hh), [`γ ≥ 0`](hyp:hγ), [a map with `‖x − k(x)‖ ≤ h` for every `x`](hyp:hk) and
[`c ≥ 2^γ`](hyp:hc), [`stepY` satisfies Assumption 1 with constants `c, γ`](goal). -/
theorem stepY_spillover {k : E → E} {h γ c : ℝ} (hh : 0 < h) (hγ : 0 ≤ γ)
    (hk : ∀ x, dist x (k x) ≤ h) (hc : 2 ^ γ ≤ c) : PtSpillover (stepY k h γ) c γ := by
  have := stepYLocal_spillover k hh hγ hc
  simpa only [PtSpillover, stepYLocal, hk, if_true] using this

/-- **The printed Step 1 outcome violates Assumption 1 for every constant.** On the line, with
[cover radius `h > 0`](hyp:hh) and the one-point cover `{0}` of `[−h, h]`, so that `0` is the
nearest cover point of every unit, [`stepY` satisfies Assumption 1 with `γ = 1` for no
constant `c`](goal). A unit at `x > h` depends, through `D₀`, on a treatment at `−h`, at distance
`x + h`, and the effect `1/h` does not decrease as `x` grows. -/
theorem stepY_not_spillover {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ¬ PtSpillover (stepY (fun _ : ℝ => (0 : ℝ)) h 1) c 1 := by
  intro hY
  set c' := max c 0
  have hc0 : 0 ≤ c' := le_max_right _ _
  have hs : 0 < (c' + 1) * h := by positivity
  have hagree : ∀ y, dist ((c' + 1) * h) y ≤ (c' + 1) * h →
      (y ∈ ({-h} : Finset ℝ) ↔ y ∈ (∅ : Finset ℝ)) := by
    intro y hy
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hy
    linarith
  have h1 := hY _ _ hs {-h} ∅ hagree
  have hin : ∃ y ∈ ({-h} : Finset ℝ), dist (0 : ℝ) y ≤ h :=
    ⟨-h, Finset.mem_singleton_self _, by rw [Real.dist_eq]; simp [abs_of_pos hh]⟩
  have hout : ¬ ∃ y ∈ (∅ : Finset ℝ), dist (0 : ℝ) y ≤ h := by simp
  simp only [stepY, hin, hout, if_true, if_false, mul_one, mul_zero, sub_zero,
    Real.rpow_neg_one] at h1
  rw [abs_of_pos (inv_pos.mpr hh)] at h1
  have hcs : c * ((c' + 1) * h)⁻¹ ≤ c' * ((c' + 1) * h)⁻¹ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr hs).le
  have hlt : c' * ((c' + 1) * h)⁻¹ < h⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hs]
    field_simp
    linarith
  linarith

/-- **The constant `2^γ` cannot be lowered (`γ = 1`).** On the line, with [cover radius
`h > 0`](hyp:hh), the cover map `k ≡ 0`, and [`c < 2`](hyp:hc), [even the repaired outcome
`stepYLocal` does not satisfy Assumption 1 with constants `c` and `γ = 1`](goal): the unit at
`x = h` sees the treatment at `−h`, at distance `2h`, through `D_{k(x)}`. -/
theorem stepYLocal_not_spillover {h c : ℝ} (hh : 0 < h) (hc : c < 2) :
    ¬ PtSpillover (stepYLocal (fun _ : ℝ => (0 : ℝ)) h 1) c 1 := by
  intro hY
  set c' := max c 0
  have hc' : c' < 2 := max_lt hc (by norm_num)
  have hc0 : 0 ≤ c' := le_max_right _ _
  set s := (2 + c') / 2 * h with hs_def
  have hs : 0 < s := by positivity
  have hs2 : s < 2 * h := by rw [hs_def]; nlinarith
  have hagree : ∀ y, dist h y ≤ s → (y ∈ ({-h} : Finset ℝ) ↔ y ∈ (∅ : Finset ℝ)) := by
    intro y hy
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro rfl
    rw [Real.dist_eq, show h - -h = 2 * h by ring, abs_of_pos (by linarith)] at hy
    linarith
  have h1 := hY h s hs {-h} ∅ hagree
  have hloc : dist h (0 : ℝ) ≤ h := by rw [Real.dist_eq, sub_zero, abs_of_pos hh]
  have hin : ∃ y ∈ ({-h} : Finset ℝ), dist (0 : ℝ) y ≤ h :=
    ⟨-h, Finset.mem_singleton_self _, by rw [Real.dist_eq]; simp [abs_of_pos hh]⟩
  have hout : ¬ ∃ y ∈ (∅ : Finset ℝ), dist (0 : ℝ) y ≤ h := by simp
  simp only [stepYLocal, hloc, stepY, hin, hout, if_true, if_false, mul_one, mul_zero, sub_zero,
    Real.rpow_neg_one] at h1
  rw [abs_of_pos (inv_pos.mpr hh)] at h1
  -- `1/h ≤ c/s ≤ c'/s < 1/h`
  have hcs : c * s⁻¹ ≤ c' * s⁻¹ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_pos.mpr hs).le
  have hlt : c' * s⁻¹ < h⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hs, hs_def]
    field_simp
    nlinarith
  linarith

end Step1

/-! ### Rates -/

section Rates

/-- [The rate-optimal `β = λ^{−1/(1 + d/(2γ))}`](goal) of eq. `optr`, for [`λ`](hyp:lam),
[the dimension](hyp:d) and [the spillover exponent](hyp:γ). -/
noncomputable def optBeta (lam d γ : ℝ) : ℝ := lam ^ (-(1 / (1 + d / (2 * γ))))

/-- **Eq. `optr`.** For [`λ > 0`](hyp:hl), [`d > 0`](hyp:hd) and [`γ > 0`](hyp:hγ), with
`β = λ^{−1/(1 + d/(2γ))}`, [the bias rate `(βλ)^{−γ}` equals the standard-deviation rate
`β^{d/2}`, and both equal `λ^{−d/(2 + d/γ)}`](goal). -/
theorem optBeta_balance {lam d γ : ℝ} (hl : 0 < lam) (hd : 0 < d) (hγ : 0 < γ) :
    (optBeta lam d γ * lam) ^ (-γ) = optBeta lam d γ ^ (d / 2) ∧
      optBeta lam d γ ^ (d / 2) = lam ^ (-(d / (2 + d / γ))) := by
  have h1 : (2 * γ + d) ≠ 0 := by positivity
  have h2 : γ ≠ 0 := hγ.ne'
  have hβ : optBeta lam d γ * lam = lam ^ (d / (2 * γ + d)) := by
    unfold optBeta
    rw [← Real.rpow_add_one hl.ne']
    congr 1
    field_simp
    ring
  have hβd : optBeta lam d γ ^ (d / 2) = lam ^ (-(d / (2 + d / γ))) := by
    unfold optBeta
    rw [← Real.rpow_mul hl.le]
    congr 1
    field_simp
  refine ⟨?_, hβd⟩
  rw [hβd, hβ, ← Real.rpow_mul hl.le]
  congr 1
  field_simp

/-- **Remark 1.** For [`d > 0`](hyp:hd) and [`γ > 0`](hyp:hγ), with `λ = n^{1/d}` the rate-optimal
`β = n^{−1/(d(1 + d/(2γ)))}` is `o(n^{−4/(5d)})` [iff `4/5 < 1/(1 + d/(2γ))`, iff `γ > 2d`](goal).
-/ theorem four_fifths_lt_rate_exp_iff {d γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) :
    4 / 5 < 1 / (1 + d / (2 * γ)) ↔ 2 * d < γ := by
  have h1 : 0 < 1 + d / (2 * γ) := by positivity
  rw [lt_div_iff₀ h1]
  have h2 : (0 : ℝ) < 2 * γ := by positivity
  constructor
  · intro h
    have : d / (2 * γ) < 1 / 4 := by linarith
    rw [div_lt_iff₀ h2] at this
    linarith
  · intro h
    have : d / (2 * γ) < 1 / 4 := by rw [div_lt_iff₀ h2]; linarith
    linarith

end Rates

end ExperimentLib.FaridaniLeung

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.FaridaniLeung

@[deprecated (since := "2026-12-13")] alias remark1_iff := four_fifths_lt_rate_exp_iff

end ExperimentLib.FaridaniLeung
