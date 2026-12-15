/-
Li & Wager (arXiv:2007.13302v6), variance algebra of Theorem 4, §5 and Proposition 32.

The two forms of the Hájek variance (`lw_hajek_var_eq`), the Hájek-versus-HT criterion
(`lw_hajek_le_ht_iff`), eq. `CS_bound` (`lw_cs_bound`) and the identity in the proof of
Proposition 32 (`lw_var_identity`).
-/
module

public import ExperimentLib.Papers.LiWager.Setting
public import Causalean.Stat.FiniteDesign.MeasureBridge

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### §3: the asymptotic-variance algebra

`R`, `Q` are any random variables on a finite probability space (in the paper, functions of the
graphon position `Uᵢ`). -/

section VarAlgebra

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω)

omit [Fintype U] [DecidableEq U] in
lemma E_lin2_sq (X Y : Ω → ℝ) (a b : ℝ) :
    D.E (fun u => (a * X u + b * Y u) ^ 2)
      = a ^ 2 * D.E (fun u => X u ^ 2) + 2 * a * b * D.E (fun u => X u * Y u)
        + b ^ 2 * D.E (fun u => Y u ^ 2) := by
  rw [D.E_congr (fun u => show (a * X u + b * Y u) ^ 2
      = a ^ 2 * X u ^ 2 + ((2 * a * b) * (X u * Y u) + b ^ 2 * Y u ^ 2) by ring),
    D.E_add, D.E_add, D.E_const_mul, D.E_const_mul, D.E_const_mul]
  ring

omit [Fintype U] [DecidableEq U] in
lemma E_lin2 (X Y : Ω → ℝ) (a b : ℝ) :
    D.E (fun u => a * X u + b * Y u) = a * D.E X + b * D.E Y := by
  rw [D.E_add, D.E_const_mul, D.E_const_mul]

omit [Fintype U] [DecidableEq U] in
/-- **The Hájek variance in two forms.** Theorem `theo:directCLT` gives the Hájek variance as
`Var(R + Q) + (E Q)²`; §3 (eq. `dir_recap`) writes it `V = Var R + 2 Cov(R, Q) + E Q²`. -/
theorem lw_hajek_var_eq (R Q : Ω → ℝ) :
    D.Var (fun u => R u + Q u) + (D.E Q) ^ 2
      = D.Var R + 2 * D.Cov R Q + D.E (fun u => Q u ^ 2) := by
  have h := E_lin2_sq D R Q 1 1
  have h' := E_lin2 D R Q 1 1
  simp only [one_mul, one_pow, mul_one] at h h'
  rw [FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Cov_eq, h, h']
  ring

omit [Fintype U] [DecidableEq U] in
/-- **Hájek versus HT (Theorem `theo:directCLT`).** The Hájek variance `Var(R + Q) + (E Q)²` is at
most the HT variance `E[(R + Q)²]` iff `(E Q)² ≤ (E[R + Q])²`. -/
theorem lw_hajek_le_ht_iff (R Q : Ω → ℝ) :
    D.Var (fun u => R u + Q u) + (D.E Q) ^ 2 ≤ D.E (fun u => (R u + Q u) ^ 2)
      ↔ (D.E Q) ^ 2 ≤ (D.E (fun u => R u + Q u)) ^ 2 := by
  rw [FiniteDesign.Var_eq]
  constructor <;> intro h <;> linarith

omit [Fintype U] [DecidableEq U] in
/-- **Eq. `CS_bound`.** `V = Var R + 2 Cov(R, Q) + E Q² ≤ V₀ + 2√(V₀ E Q²) + E Q²`, `V₀ = Var R`. -/
theorem lw_cs_bound (R Q : Ω → ℝ) :
    D.Var R + 2 * D.Cov R Q + D.E (fun u => Q u ^ 2)
      ≤ D.Var R + 2 * Real.sqrt (D.Var R * D.E (fun u => Q u ^ 2)) + D.E (fun u => Q u ^ 2) := by
  have hR : 0 ≤ D.Var R := D.E_nonneg fun _ => sq_nonneg _
  have hQ : D.Var Q ≤ D.E (fun u => Q u ^ 2) := by
    rw [FiniteDesign.Var_eq]; nlinarith [sq_nonneg (D.E Q)]
  let : MeasurableSpace Ω := ⊤
  have : MeasurableSingletonClass Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hc : D.Cov R Q ≤ Real.sqrt (D.Var R) * Real.sqrt (D.E (fun u => Q u ^ 2)) :=
    (le_abs_self _).trans ((D.abs_Cov_le R Q).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)))
  rw [Real.sqrt_mul hR]
  linarith

omit [Fintype U] [DecidableEq U] in
/-- **The identity in the proof of Proposition `prop:var_estimator` (§9).** For `0 < π < 1`,
`π(1 − π) Var(f₁/π + f₀/(1 − π)) + Var(f₁ − f₀) = Var f₁/π + Var f₀/(1 − π)`: the plug-in variance
of the no-interference analysis targets `π(1 − π)V₀ + σ₀²`. -/
theorem lw_var_identity (f₁ f₀ : Ω → ℝ) (π : ℝ) (hπ0 : 0 < π) (hπ1 : π < 1) :
    π * (1 - π) * D.Var (fun u => f₁ u / π + f₀ u / (1 - π)) + D.Var (fun u => f₁ u - f₀ u)
      = D.Var f₁ / π + D.Var f₀ / (1 - π) := by
  have hq : (1 - π) ≠ 0 := sub_ne_zero.mpr hπ1.ne'
  have hp : π ≠ 0 := hπ0.ne'
  have e1 := E_lin2_sq D f₁ f₀ (1 / π) (1 / (1 - π))
  have e2 := E_lin2 D f₁ f₀ (1 / π) (1 / (1 - π))
  have e3 := E_lin2_sq D f₁ f₀ 1 (-1)
  have e4 := E_lin2 D f₁ f₀ 1 (-1)
  rw [D.Var_congr (fun u => show f₁ u / π + f₀ u / (1 - π) = 1 / π * f₁ u + 1 / (1 - π) * f₀ u
      by ring), D.Var_congr (fun u => show f₁ u - f₀ u = 1 * f₁ u + (-1) * f₀ u by ring),
    FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Var_eq, FiniteDesign.Var_eq, e1, e2, e3,
    e4]
  field_simp
  ring

end VarAlgebra

end ExperimentLib
