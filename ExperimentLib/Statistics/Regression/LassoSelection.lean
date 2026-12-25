module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# The lasso selection event is a polyhedron

For a design `X`, response `y` and penalty `λ > 0`, the lasso minimizes
`½‖y - Xβ‖² + λ‖β‖₁`. A pair `(β, γ)` satisfies the Karush–Kuhn–Tucker (KKT) conditions when
`Xᵀ(Xβ - y) + λγ = 0`, `|γᵢ| ≤ 1` and `γᵢβᵢ = |βᵢ|`. The *equicorrelation set* is
`{i : |γᵢ| = 1}` and the selected signs are `γ` on that set [tibshirani2013lasso].

This file proves that KKT is equivalent to minimality, that the subgradient `γ` is the same for
every solution, and that the event "the equicorrelation set is `E` with signs `s`" is the set
`{diag(s) w ≥ 0, ‖u‖_∞ < 1}`, a polyhedron with non-strict active and strict inactive
constraints [leesunsuntaylor2016, Lemma 4.1, Proposition 4.2, Theorem 4.3 and Corollary 4.4].
The paper prints the active constraints as strict (`sign(w) = s`, Lemma 4.1) and then all
constraints as non-strict (`Ay ≤ b`, Theorem 4.3); both differ from the event on a boundary
(`ExperimentLib.Papers.LeeSunSunTaylor` has the counterexamples).

## Main definitions

* `lassoObj X λ y β`: the lasso objective.
* `IsLassoKKT X λ y β γ`: the KKT conditions.
* `LassoSelects X λ y E s`: some KKT pair has equicorrelation set `E` and signs `s` on `E`.
* `lassoW`, `lassoU`: the paper's `w(E, s)` and `u(E, s)`.
* `lassoA1`, `lassoB1`, `lassoA0`, `lassoB0`: the paper's `A₁, b₁, A₀, b₀`.

## Main results

* `isMinOn_lassoObj_of_kkt`, `IsLassoKKT.of_isMinOn`: KKT is necessary and sufficient.
* `IsLassoKKT.subgrad_eq`: all KKT pairs have the same `γ`.
* `lassoSelects_iff`: the event is `{s ⊙ w ≥ 0, |u| < 1}` (corrected Lemma 4.1).
* `lassoSelects_iff_polyhedron`: the event is `{A₁y ≤ b₁, A₀y < b₀}` (corrected Theorem 4.3).
* `lassoModel_iff`: the model event is the union over signs.
* `lassoModel_iff_exists_polyhedron`: that union in polyhedral form (corrected Corollary 4.4).

## References

* [leesunsuntaylor2016], Section 4.
* [tibshirani2013lasso].
-/

@[expose] public section

open Matrix Finset

namespace ExperimentLib
namespace Statistics
namespace Regression

variable {o ι : Type*} [Fintype o] [Fintype ι] [DecidableEq ι] [DecidableEq o]

/-! ### The objective and the KKT conditions -/

omit [Fintype ι] [DecidableEq ι] [DecidableEq o] in
private theorem self_dot_nonneg (v : o → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- The lasso objective `½‖y - Xβ‖² + λ‖β‖₁`. -/
noncomputable def lassoObj (X : Matrix o ι ℝ) (lam : ℝ) (y : o → ℝ) (β : ι → ℝ) : ℝ :=
  (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) / 2 + lam * ∑ i, |β i|

/-- The KKT conditions for the lasso: stationarity `Xᵀ(Xβ - y) + λγ = 0` and `γ ∈ ∂‖β‖₁`,
written `|γᵢ| ≤ 1`, `γᵢβᵢ = |βᵢ|` (so `γᵢ = sign βᵢ` when `βᵢ ≠ 0`). -/
structure IsLassoKKT (X : Matrix o ι ℝ) (lam : ℝ) (y : o → ℝ) (β γ : ι → ℝ) : Prop where
  stationary : Xᵀ *ᵥ (X *ᵥ β - y) + lam • γ = 0
  bound : ∀ i, |γ i| ≤ 1
  subgrad : ∀ i, γ i * β i = |β i|

omit [DecidableEq ι] [DecidableEq o] in
theorem IsLassoKKT.transpose_mulVec_residual {X : Matrix o ι ℝ} {lam : ℝ} {y : o → ℝ}
    {β γ : ι → ℝ} (h : IsLassoKKT X lam y β γ) : Xᵀ *ᵥ (y - X *ᵥ β) = lam • γ := by
  have := h.stationary
  rw [← neg_sub, mulVec_neg, neg_add_eq_zero] at this
  exact this

omit [DecidableEq ι] [DecidableEq o] in
/-- **KKT is sufficient**: a KKT pair minimizes the lasso objective (`λ ≥ 0`). -/
theorem isMinOn_lassoObj_of_kkt {X : Matrix o ι ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {y : o → ℝ}
    {β γ : ι → ℝ} (h : IsLassoKKT X lam y β γ) (β' : ι → ℝ) :
    lassoObj X lam y β ≤ lassoObj X lam y β' := by
  set r := y - X *ᵥ β
  set d := β' - β
  have h1 : y - X *ᵥ β' = r - X *ᵥ d := by
    simp only [r, d, mulVec_sub]; abel
  have hXr : Xᵀ *ᵥ r = lam • γ := h.transpose_mulVec_residual
  have hcross : r ⬝ᵥ X *ᵥ d = lam * ∑ i, γ i * (β' i - β i) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hXr, dotProduct_comm]
    simp only [dotProduct, d, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq : 0 ≤ (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := self_dot_nonneg _
  have hl1 : ∑ i, γ i * (β' i - β i) ≤ ∑ i, |β' i| - ∑ i, |β i| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb := h.subgrad i
    have hle : γ i * β' i ≤ |β' i| := by
      calc γ i * β' i ≤ |γ i * β' i| := le_abs_self _
        _ = |γ i| * |β' i| := abs_mul _ _
        _ ≤ 1 * |β' i| := by gcongr; exact h.bound i
        _ = |β' i| := one_mul _
    linarith [mul_sub (γ i) (β' i) (β i)]
  have key : (r - X *ᵥ d) ⬝ᵥ (r - X *ᵥ d) =
      r ⬝ᵥ r - 2 * (r ⬝ᵥ X *ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (X *ᵥ d) r]; ring
  rw [lassoObj, lassoObj, h1, key, hcross]
  nlinarith [mul_le_mul_of_nonneg_left hl1 hlam]

/-- For a nonnegative quadratic perturbation `φ(t) = -tg + t²q + λ(|b + t| - |b|) ≥ 0`, the
one-sided derivatives give `|g| ≤ λ` and `gb = λ|b|`. -/
private theorem subgrad_of_forall_nonneg {g q lam b : ℝ} (hq : 0 ≤ q) (hlam : 0 < lam)
    (h : ∀ t : ℝ, 0 ≤ -t * g + t ^ 2 * q + lam * (|b + t| - |b|)) :
    |g| ≤ lam ∧ g * b = lam * |b| := by
  have hupper : g ≤ lam := by
    by_contra hg
    rw [not_le] at hg
    set t := (g - lam) / (2 * (q + 1)) with ht
    have htpos : 0 < t := div_pos (by linarith) (by positivity)
    have htq : t * q ≤ (g - lam) / 2 := by
      rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have habs : |b + t| - |b| ≤ t := by
      have := abs_add_le b t; rw [abs_of_pos htpos] at this; linarith
    have := h t
    nlinarith
  have hlower : -lam ≤ g := by
    by_contra hg
    rw [not_le] at hg
    set t := (g + lam) / (2 * (q + 1)) with ht
    have htneg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have htq : (g + lam) / 2 ≤ t * q := by
      rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have habs : |b + t| - |b| ≤ -t := by
      have := abs_add_le b t; rw [abs_of_neg htneg] at this; linarith
    have := h t
    nlinarith
  refine ⟨abs_le.2 ⟨hlower, hupper⟩, ?_⟩
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · -- `b < 0`: push `t` up from `0`; the derivative from the right forces `g = -λ`.
    have hg : g ≤ -lam := by
      by_contra hg
      rw [not_le] at hg
      set t := min (-b) ((g + lam) / (2 * (q + 1))) with ht
      have htpos : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by positivity))
      have htb : t ≤ -b := min_le_left _ _
      have htq : t * q ≤ (g + lam) / 2 := by
        have : t ≤ (g + lam) / (2 * (q + 1)) := min_le_right _ _
        calc t * q ≤ (g + lam) / (2 * (q + 1)) * q := by gcongr
          _ ≤ (g + lam) / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have habs : |b + t| - |b| = -t := by
        rw [abs_of_nonpos (by linarith), abs_of_neg hb]; ring
      have := h t
      rw [habs] at this
      nlinarith
    have : g = -lam := le_antisymm hg hlower
    rw [this, abs_of_neg hb]; ring
  · simp
  · -- `b > 0`: push `t` down from `0`; the derivative from the left forces `g = λ`.
    have hg : lam ≤ g := by
      by_contra hg
      rw [not_le] at hg
      set s := min b ((lam - g) / (2 * (q + 1))) with hs
      have hspos : 0 < s := lt_min hb (div_pos (by linarith) (by positivity))
      have hsb : s ≤ b := min_le_left _ _
      have hsq : s * q ≤ (lam - g) / 2 := by
        have : s ≤ (lam - g) / (2 * (q + 1)) := min_le_right _ _
        calc s * q ≤ (lam - g) / (2 * (q + 1)) * q := by gcongr
          _ ≤ (lam - g) / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
      have habs : |b + -s| - |b| = -s := by
        rw [abs_of_nonneg (by linarith), abs_of_pos hb]; ring
      have := h (-s)
      rw [habs] at this
      nlinarith
    have : g = lam := le_antisymm hupper hg
    rw [this, abs_of_pos hb]

omit [DecidableEq o] in
/-- **KKT is necessary**: at a minimizer `β` of the lasso objective (`λ > 0`), the pair
`(β, Xᵀ(y - Xβ)/λ)` satisfies the KKT conditions. -/
theorem IsLassoKKT.of_isMinOn {X : Matrix o ι ℝ} {lam : ℝ} (hlam : 0 < lam) {y : o → ℝ}
    {β : ι → ℝ} (hmin : ∀ β', lassoObj X lam y β ≤ lassoObj X lam y β') :
    IsLassoKKT X lam y β (lam⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) := by
  set r := y - X *ᵥ β
  set g := Xᵀ *ᵥ r
  have hcoord : ∀ i, |g i| ≤ lam ∧ g i * β i = lam * |β i| := by
    intro i
    refine subgrad_of_forall_nonneg (q := (X.col i ⬝ᵥ X.col i) / 2)
      (div_nonneg (self_dot_nonneg _) (by norm_num)) hlam
      fun t ↦ ?_
    have hm := hmin (β + t • (Pi.single i (1 : ℝ) : ι → ℝ))
    have hres : y - X *ᵥ (β + t • (Pi.single i (1 : ℝ) : ι → ℝ)) = r - t • X.col i := by
      simp only [r, mulVec_add, mulVec_smul, mulVec_single_one]; abel
    have hgi : r ⬝ᵥ X.col i = g i := by
      simp [g, mulVec, dotProduct, mul_comm]
    have hl1 : ∑ j, |(β + t • (Pi.single i (1 : ℝ) : ι → ℝ)) j| =
        ∑ j, |β j| - |β i| + |β i + t| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
        (Finset.mem_univ i)]
      have : ∑ j ∈ univ.erase i, |(β + t • (Pi.single i (1 : ℝ) : ι → ℝ)) j| =
          ∑ j ∈ univ.erase i, |β j| :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [Finset.ne_of_mem_erase hj]
      rw [this]; simp; ring
    have key : (r - t • X.col i) ⬝ᵥ (r - t • X.col i) =
        r ⬝ᵥ r - 2 * t * (r ⬝ᵥ X.col i) + t ^ 2 * (X.col i ⬝ᵥ X.col i) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (X.col i) r]
      ring
    rw [lassoObj, lassoObj, hres, hl1, key, hgi] at hm
    nlinarith
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, ← mulVec_add]
    simp [r]
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hlam]
    rw [inv_mul_le_iff₀ hlam, mul_one]; exact (hcoord i).1
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, (hcoord i).2, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

omit [DecidableEq ι] [DecidableEq o] in
/-- **The subgradient is unique**: all KKT pairs at `y` share the same fit `Xβ`, hence the same
`γ` (`λ > 0`). So the equicorrelation set and signs depend on `y` only. -/
theorem IsLassoKKT.subgrad_eq {X : Matrix o ι ℝ} {lam : ℝ} (hlam : 0 < lam) {y : o → ℝ}
    {β₁ γ₁ β₂ γ₂ : ι → ℝ} (h₁ : IsLassoKKT X lam y β₁ γ₁) (h₂ : IsLassoKKT X lam y β₂ γ₂) :
    γ₁ = γ₂ := by
  set d := β₂ - β₁
  have e₁ := h₁.transpose_mulVec_residual
  have e₂ := h₂.transpose_mulVec_residual
  -- `‖Xd‖² = d ⬝ (Xᵀ r₁ - Xᵀ r₂) = λ (d ⬝ γ₁ - d ⬝ γ₂) ≤ 0`.
  have hXd : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = lam * ∑ i, (γ₁ i - γ₂ i) * (β₂ i - β₁ i) := by
    have : Xᵀ *ᵥ (X *ᵥ d) = lam • (γ₁ - γ₂) := by
      rw [smul_sub, ← e₁, ← e₂, ← mulVec_sub]; congr 1; simp only [d, mulVec_sub]; abel
    rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]
    simp only [dotProduct, d, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hle : ∑ i, (γ₁ i - γ₂ i) * (β₂ i - β₁ i) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have a₁ := h₁.subgrad i
    have a₂ := h₂.subgrad i
    have b₁ : γ₁ i * β₂ i ≤ |β₂ i| := (le_abs_self _).trans
      (by rw [abs_mul]; nlinarith [h₁.bound i, abs_nonneg (β₂ i)])
    have b₂ : γ₂ i * β₁ i ≤ |β₁ i| := (le_abs_self _).trans
      (by rw [abs_mul]; nlinarith [h₂.bound i, abs_nonneg (β₁ i)])
    nlinarith
  have hzero : X *ᵥ d = 0 := by
    have h0 : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) ≤ 0 := by
      rw [hXd]; exact mul_nonpos_of_nonneg_of_nonpos hlam.le hle
    have := self_dot_nonneg (X *ᵥ d)
    exact dotProduct_self_eq_zero.1 (le_antisymm h0 this)
  have hfit : X *ᵥ β₁ = X *ᵥ β₂ := by
    have : X *ᵥ β₂ - X *ᵥ β₁ = 0 := by rw [← mulVec_sub]; exact hzero
    exact (sub_eq_zero.1 this).symm
  have : lam • γ₁ = lam • γ₂ := by rw [← e₁, ← e₂, hfit]
  exact smul_right_injective _ hlam.ne' this

/-! ### The selection event -/

/-- The lasso selects the equicorrelation set `E` with signs `s` at `y`: some KKT pair `(β, γ)`
has `{i : |γᵢ| = 1} = E` and `γ = s` on `E`. By `IsLassoKKT.subgrad_eq` this does not depend on
the KKT pair, and by `IsLassoKKT.of_isMinOn` every lasso solution gives one. -/
def LassoSelects (X : Matrix o ι ℝ) (lam : ℝ) (y : o → ℝ) (E : Finset ι) (s : E → ℝ) : Prop :=
  ∃ β γ : ι → ℝ, IsLassoKKT X lam y β γ ∧ (∀ i, |γ i| = 1 ↔ i ∈ E) ∧ ∀ i : E, γ i = s i

/-- The lasso selects the equicorrelation set `E` (any signs). -/
def LassoModel (X : Matrix o ι ℝ) (lam : ℝ) (y : o → ℝ) (E : Finset ι) : Prop :=
  ∃ β γ : ι → ℝ, IsLassoKKT X lam y β γ ∧ ∀ i, |γ i| = 1 ↔ i ∈ E

variable (X : Matrix o ι ℝ) (E : Finset ι)

/-- The active columns `X_E`. -/
def activeCols : Matrix o E ℝ := fun a i ↦ X a i

/-- The inactive columns `X_{-E}`. -/
def inactiveCols : Matrix o {i // i ∉ E} ℝ := fun a i ↦ X a i

/-- The Gram matrix `X_Eᵀ X_E`. -/
def activeGram : Matrix E E ℝ := (activeCols X E)ᵀ * activeCols X E

/-- The paper's `w(E, s) = (X_EᵀX_E)⁻¹(X_Eᵀy - λs)`, Eq. (4.5). -/
noncomputable def lassoW (lam : ℝ) (s : E → ℝ) (y : o → ℝ) : E → ℝ :=
  (activeGram X E)⁻¹ *ᵥ ((activeCols X E)ᵀ *ᵥ y - lam • s)

/-- The paper's `u(E, s) = X_{-E}ᵀ(y - X_E w)/λ`; `lassoU_eq` gives the form of Eq. (4.6). -/
noncomputable def lassoU (lam : ℝ) (s : E → ℝ) (y : o → ℝ) : {i // i ∉ E} → ℝ :=
  lam⁻¹ • ((inactiveCols X E)ᵀ *ᵥ (y - activeCols X E *ᵥ lassoW X E lam s y))

/-- `(X_Eᵀ)^† = X_E (X_EᵀX_E)⁻¹`. -/
noncomputable def activePinvT : Matrix o E ℝ := activeCols X E * (activeGram X E)⁻¹

/-- `P_E = X_E (X_EᵀX_E)⁻¹ X_Eᵀ`, the projection onto the span of `X_E`. -/
noncomputable def activeProj : Matrix o o ℝ := activePinvT X E * (activeCols X E)ᵀ

omit [Fintype ι] in
/-- **Eq. (4.6)**: `u = X_{-E}ᵀ (X_Eᵀ)^† s + λ⁻¹ X_{-E}ᵀ (I - P_E) y`. -/
theorem lassoU_eq (lam : ℝ) (hlam : lam ≠ 0) (s : E → ℝ) (y : o → ℝ) :
    lassoU X E lam s y = (inactiveCols X E)ᵀ *ᵥ (activePinvT X E *ᵥ s) +
      lam⁻¹ • ((inactiveCols X E)ᵀ *ᵥ ((1 - activeProj X E) *ᵥ y)) := by
  have h : y - activeCols X E *ᵥ lassoW X E lam s y =
      lam • (activePinvT X E *ᵥ s) + (1 - activeProj X E) *ᵥ y := by
    simp only [lassoW, activeProj, activePinvT, mulVec_sub, mulVec_smul, mulVec_mulVec, sub_mulVec,
      one_mulVec, Matrix.mul_assoc]
    abel
  unfold lassoU
  rw [h, mulVec_add, mulVec_smul, smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]

omit [Fintype o] [DecidableEq o] in
private theorem mulVec_eq_activeCols {β : ι → ℝ} (hβ : ∀ i, i ∉ E → β i = 0) :
    X *ᵥ β = activeCols X E *ᵥ fun i : E ↦ β i := by
  ext a
  simp only [mulVec, dotProduct, activeCols]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ E)]
  have : ∑ i : {i // i ∉ E}, X a i * β i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hβ i i.2, mul_zero]
  rw [this, add_zero]
  convert rfl

omit [DecidableEq o] in
/-- **The lasso selection event** [leesunsuntaylor2016, Lemma 4.1, corrected]. If `X_EᵀX_E` is
invertible, `λ > 0` and `s ∈ {±1}^E`, the lasso selects `(E, s)` exactly when
`sᵢ wᵢ ≥ 0` on `E` and `|u_k| < 1` off `E`. The paper prints `sign(w) = s`, i.e. `sᵢwᵢ > 0`,
which misses the boundary `wᵢ = 0` (`ExperimentLib.Papers.LeeSunSunTaylor`). -/
theorem lassoSelects_iff {lam : ℝ} (hlam : 0 < lam) (hG : IsUnit (activeGram X E).det)
    {s : E → ℝ} (hs : ∀ i, |s i| = 1) (y : o → ℝ) :
    LassoSelects X lam y E s ↔
      (∀ i, 0 ≤ s i * lassoW X E lam s y i) ∧ ∀ k, |lassoU X E lam s y k| < 1 := by
  set w := lassoW X E lam s y
  set u := lassoU X E lam s y
  constructor
  · rintro ⟨β, γ, h, hE, hs'⟩
    -- Off `E`, `|γ_k| < 1`, so `β_k = 0`.
    have hγlt : ∀ i, i ∉ E → |γ i| < 1 := fun i hi ↦
      lt_of_le_of_ne (h.bound i) fun h1 ↦ hi ((hE i).1 h1)
    have hβ0 : ∀ i, i ∉ E → β i = 0 := by
      intro i hi
      by_contra hne
      have h1 := h.subgrad i
      have : |β i| < |β i| := by
        calc |β i| = |γ i * β i| := by rw [h1, abs_abs]
          _ = |γ i| * |β i| := abs_mul _ _
          _ < 1 * |β i| := by gcongr; exact hγlt i hi
          _ = |β i| := one_mul _
      exact lt_irrefl _ this
    have hfit := mulVec_eq_activeCols X E hβ0
    set βE : E → ℝ := fun i ↦ β i
    -- The `E` rows of stationarity give `βE = w`.
    have hrowE : (activeCols X E)ᵀ *ᵥ (activeCols X E *ᵥ βE - y) + lam • s = 0 := by
      ext i
      have := congrFun h.stationary i
      simpa [hfit, mulVec, dotProduct, activeCols, transpose_apply, hs' i] using this
    have hβw : βE = w := by
      have hGβ : activeGram X E *ᵥ βE = (activeCols X E)ᵀ *ᵥ y - lam • s := by
        rw [activeGram, ← mulVec_mulVec]
        rw [mulVec_sub] at hrowE
        linear_combination (exp := 1) hrowE
      simp only [w, lassoW, ← hGβ, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
    -- The off-`E` rows give `γ = u` there.
    have hγu : ∀ k : {i // i ∉ E}, γ k = u k := by
      intro k
      have := congrFun h.stationary k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [u, lassoU, Pi.smul_apply, smul_eq_mul]
      have hk : (Xᵀ *ᵥ (X *ᵥ β - y)) k = -((inactiveCols X E)ᵀ *ᵥ (y - X *ᵥ β)) k := by
        simp [mulVec, dotProduct, inactiveCols, transpose_apply, mul_sub]
      rw [hk, hfit, hβw] at this
      field_simp
      linarith
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [← hβw, ← hs' i]
      simp only [βE]
      rw [h.subgrad i]; exact abs_nonneg _
    · rw [← hγu k]; exact hγlt k k.2
  · rintro ⟨hw, hu⟩
    set β : ι → ℝ := fun i ↦ if h : i ∈ E then w ⟨i, h⟩ else 0
    set γ : ι → ℝ := fun i ↦ if h : i ∈ E then s ⟨i, h⟩ else u ⟨i, h⟩
    have hβ0 : ∀ i, i ∉ E → β i = 0 := fun i hi ↦ by simp [β, hi]
    have hfit : X *ᵥ β = activeCols X E *ᵥ w := by
      rw [mulVec_eq_activeCols X E hβ0]; congr 1; ext i; simp [β, i.2]
    have hGw : activeGram X E *ᵥ w = (activeCols X E)ᵀ *ᵥ y - lam • s := by
      simp only [w, lassoW, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]
    refine ⟨β, γ, ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext i
      rw [hfit]
      by_cases hi : i ∈ E
      · have := congrFun hGw ⟨i, hi⟩
        simp only [activeGram, ← mulVec_mulVec] at this
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, hi, dite_eq_left]
        have e : (Xᵀ *ᵥ (activeCols X E *ᵥ w - y)) i =
            ((activeCols X E)ᵀ *ᵥ (activeCols X E *ᵥ w)) ⟨i, hi⟩ -
              ((activeCols X E)ᵀ *ᵥ y) ⟨i, hi⟩ := by
          simp [mulVec, dotProduct, activeCols, transpose_apply, mul_sub]
        rw [e, this]
        simp
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, γ, hi, dite_eq_right,
          not_false_eq_true, u, lassoU]
        have e : (Xᵀ *ᵥ (activeCols X E *ᵥ w - y)) i =
            -((inactiveCols X E)ᵀ *ᵥ (y - activeCols X E *ᵥ w)) ⟨i, hi⟩ := by
          simp [mulVec, dotProduct, inactiveCols, transpose_apply, mul_sub]
        rw [e]
        field_simp
        ring
    · by_cases hi : i ∈ E
      · simp [γ, hi, hs]
      · simpa [γ, hi] using (hu ⟨i, hi⟩).le
    · by_cases hi : i ∈ E
      · simp only [γ, β, hi, dite_eq_left]
        have hsw := hw ⟨i, hi⟩
        rw [abs_of_nonneg hsw |>.symm.trans (by rw [abs_mul, hs, one_mul])] -- |w| = s w
      · simp [γ, β, hi]
    · by_cases hi : i ∈ E
      · simp [γ, hi, hs]
      · simp only [γ, hi, dite_eq_right, not_false_eq_true, iff_false]
        exact (hu ⟨i, hi⟩).ne
    · simp [γ, i.2]

/-! ### The polyhedron -/

/-- The active constraint matrix `A₁(E, s) = -diag(s)(X_EᵀX_E)⁻¹X_Eᵀ` (Proposition 4.2). -/
noncomputable def lassoA1 (s : E → ℝ) : Matrix E o ℝ :=
  -(diagonal s * (activeGram X E)⁻¹ * (activeCols X E)ᵀ)

/-- The active offsets `b₁(E, s) = -λ diag(s)(X_EᵀX_E)⁻¹ s` (Proposition 4.2). -/
noncomputable def lassoB1 (lam : ℝ) (s : E → ℝ) : E → ℝ :=
  -(lam • (diagonal s *ᵥ ((activeGram X E)⁻¹ *ᵥ s)))

/-- The inactive constraint matrix `A₀(E) = λ⁻¹ [X_{-E}ᵀ(I - P_E); -X_{-E}ᵀ(I - P_E)]`. -/
noncomputable def lassoA0 (lam : ℝ) : Matrix ({i // i ∉ E} ⊕ {i // i ∉ E}) o ℝ :=
  fromRows (lam⁻¹ • ((inactiveCols X E)ᵀ * (1 - activeProj X E)))
    (-(lam⁻¹ • ((inactiveCols X E)ᵀ * (1 - activeProj X E))))

/-- The inactive offsets `b₀(E, s) = [1 - X_{-E}ᵀ(X_Eᵀ)^†s; 1 + X_{-E}ᵀ(X_Eᵀ)^†s]`. -/
noncomputable def lassoB0 (s : E → ℝ) : {i // i ∉ E} ⊕ {i // i ∉ E} → ℝ :=
  Sum.elim (fun k ↦ 1 - ((inactiveCols X E)ᵀ *ᵥ (activePinvT X E *ᵥ s)) k)
    (fun k ↦ 1 + ((inactiveCols X E)ᵀ *ᵥ (activePinvT X E *ᵥ s)) k)

omit [Fintype ι] [DecidableEq o] in
theorem mul_lassoW_eq (lam : ℝ) (s : E → ℝ) (y : o → ℝ) (i : E) :
    s i * lassoW X E lam s y i = lassoB1 X E lam s i - (lassoA1 X E s *ᵥ y) i := by
  simp only [lassoW, lassoB1, lassoA1, neg_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_smul,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
  ring

omit [Fintype ι] in
theorem lassoA0_inl (lam : ℝ) (hlam : lam ≠ 0) (s : E → ℝ) (y : o → ℝ) (k : {i // i ∉ E}) :
    (lassoA0 X E lam *ᵥ y) (Sum.inl k) - lassoB0 X E s (Sum.inl k) =
      lassoU X E lam s y k - 1 := by
  rw [lassoU_eq X E lam hlam]
  simp only [lassoA0, lassoB0, fromRows_mulVec, Sum.elim_inl, smul_mulVec, ← mulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
theorem lassoA0_inr (lam : ℝ) (hlam : lam ≠ 0) (s : E → ℝ) (y : o → ℝ) (k : {i // i ∉ E}) :
    (lassoA0 X E lam *ᵥ y) (Sum.inr k) - lassoB0 X E s (Sum.inr k) =
      -lassoU X E lam s y k - 1 := by
  rw [lassoU_eq X E lam hlam]
  simp only [lassoA0, lassoB0, fromRows_mulVec, Sum.elim_inr, neg_mulVec, smul_mulVec,
    ← mulVec_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype ι] in
private theorem abs_lt_one_iff_rows (lam : ℝ) (hlam : lam ≠ 0) (s : E → ℝ) (y : o → ℝ) :
    (∀ k, |lassoU X E lam s y k| < 1) ↔
      ∀ k, (lassoA0 X E lam *ᵥ y) k < lassoB0 X E s k := by
  constructor
  · intro h k
    rcases k with k | k
    · have := lassoA0_inl X E lam hlam s y k
      have := (abs_lt.1 (h k)).2
      linarith
    · have := lassoA0_inr X E lam hlam s y k
      have := (abs_lt.1 (h k)).1
      linarith
  · intro h k
    have h1 := lassoA0_inl X E lam hlam s y k
    have h2 := lassoA0_inr X E lam hlam s y k
    have := h (Sum.inl k)
    have := h (Sum.inr k)
    exact abs_lt.2 ⟨by linarith, by linarith⟩

omit [Fintype ι] in
/-- **Proposition 4.2 of [leesunsuntaylor2016]** (as printed, with strict inequalities):
`{sign(w) = s, ‖u‖_∞ < 1} = {A₁y < b₁, A₀y < b₀}`. -/
theorem sign_and_abs_iff_polyhedron {lam : ℝ} (hlam : lam ≠ 0) (s : E → ℝ) (y : o → ℝ) :
    ((∀ i, 0 < s i * lassoW X E lam s y i) ∧ ∀ k, |lassoU X E lam s y k| < 1) ↔
      (∀ i, (lassoA1 X E s *ᵥ y) i < lassoB1 X E lam s i) ∧
        ∀ k, (lassoA0 X E lam *ᵥ y) k < lassoB0 X E s k := by
  rw [abs_lt_one_iff_rows X E lam hlam]
  simp only [mul_lassoW_eq, sub_pos]

/-- **The lasso selection event is a polyhedron** [leesunsuntaylor2016, Theorem 4.3, corrected]:
`{(Ê, ŝ) = (E, s)} = {A₁y ≤ b₁, A₀y < b₀}`. The paper prints `Ay ≤ b` for all rows; on the
boundary `A₀y = b₀` the equicorrelation set is larger than `E`. -/
theorem lassoSelects_iff_polyhedron {lam : ℝ} (hlam : 0 < lam)
    (hG : IsUnit (activeGram X E).det) {s : E → ℝ} (hs : ∀ i, |s i| = 1) (y : o → ℝ) :
    LassoSelects X lam y E s ↔
      (∀ i, (lassoA1 X E s *ᵥ y) i ≤ lassoB1 X E lam s i) ∧
        ∀ k, (lassoA0 X E lam *ᵥ y) k < lassoB0 X E s k := by
  rw [lassoSelects_iff X E hlam hG hs, abs_lt_one_iff_rows X E lam hlam.ne']
  simp only [mul_lassoW_eq, sub_nonneg]

omit [DecidableEq ι] [DecidableEq o] in
/-- **Corollary 4.4 of [leesunsuntaylor2016]**: the model event is the union over sign vectors
of the sign events. -/
theorem lassoModel_iff {lam : ℝ} (y : o → ℝ) :
    LassoModel X lam y E ↔ ∃ s : E → ℝ, (∀ i, |s i| = 1) ∧ LassoSelects X lam y E s := by
  constructor
  · rintro ⟨β, γ, h, hE⟩
    exact ⟨fun i ↦ γ i, fun i ↦ (hE i).2 i.2, β, γ, h, hE, fun _ ↦ rfl⟩
  · rintro ⟨s, -, β, γ, h, hE, -⟩
    exact ⟨β, γ, h, hE⟩

/-- **Corollary 4.4 of [leesunsuntaylor2016], corrected**: the model event is the union over sign
vectors of the polyhedra `{A₁y ≤ b₁, A₀y < b₀}`, with the inactive constraints strict. -/
theorem lassoModel_iff_exists_polyhedron {lam : ℝ} (hlam : 0 < lam)
    (hG : IsUnit (activeGram X E).det) (y : o → ℝ) :
    LassoModel X lam y E ↔ ∃ s : E → ℝ, (∀ i, |s i| = 1) ∧
      (∀ i, (lassoA1 X E s *ᵥ y) i ≤ lassoB1 X E lam s i) ∧
        ∀ k, (lassoA0 X E lam *ᵥ y) k < lassoB0 X E s k := by
  rw [lassoModel_iff]
  exact exists_congr fun s ↦ and_congr_right fun hs ↦
    lassoSelects_iff_polyhedron X E hlam hG hs y

end Regression
end Statistics
end ExperimentLib
