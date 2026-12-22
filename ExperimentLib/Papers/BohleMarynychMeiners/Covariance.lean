/-
Bohle, Marynych & Meiners (arXiv:2006.05786v1): the covariance matrices.

* `V1_eq_stepCov` (**Eq. (3.4)**): `V₁` is the covariance of one post-sell-out step
  `(p − I, (1 − I)Z − (1 − p)p_θ, I·Z − p p_θ)`, `I ~ Ber(p)` and `Z = 1{θ > 0} ~ Ber(p_θ)`
  independent (`step_mean`: the step is centred). By hand, the partial sums of these coordinates
  are the centred `N⁽⁰⁾`, `L⁽⁰⁾` and `L⁽¹⁾` after the rare good is sold out.
* `mixVar_eq` (**§2, covariance of `μ_p`**, corrected, finite support): for a mixture,
  `Var_{μ_p} f = p Var_{μ₁} f + (1 − p) Var_{μ₀} f + p(1 − p)(m₁ − m₀)²`. The paper's
  `C = pC₁ + (1 − p)C₀` drops the last term; `mixVar_counterexample`: with `μ₀ = δ₀`, `μ₁ = δ₁` and
  `p = 1/2`, `C₀ = C₁ = 0` but `Var_{μ_p} = 1/4`; `mixVar_counterexample_pos`: the formula also
  fails for two laws with positive mass on every point of `{0,1}²`, as (A2) requires.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import ExperimentLib.Papers.BohleMarynychMeiners.ChiSquare

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace BohleMarynychMeiners

/-- `1{b}` as a real. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Law of `(I, Z)`: independent `Ber(p)` and `Ber(p_θ)`. -/
def wJoint (p pθ : ℝ) (ab : Bool × Bool) : ℝ :=
  (if ab.1 then p else 1 - p) * (if ab.2 then pθ else 1 - pθ)

/-- The [post-sell-out step](goal) `(1{I = 0} − (1 − p), (1 − I)Z − (1 − p)p_θ, I·Z − p p_θ)`. -/
def step (p pθ : ℝ) (ab : Bool × Bool) : Fin 3 → ℝ :=
  ![p - ind ab.1, (1 - ind ab.1) * ind ab.2 - (1 - p) * pθ, ind ab.1 * ind ab.2 - p * pθ]

/-- The step is centred. -/
theorem step_mean (p pθ : ℝ) (i : Fin 3) :
    ∑ ab : Bool × Bool, wJoint p pθ ab * step p pθ ab i = 0 := by
  fin_cases i <;>
    simp [Fintype.sum_prod_type, wJoint, step, ind] <;> ring

/-- **Eq. (3.4).** `V₁` is the second-moment matrix of one post-sell-out step, which is its
covariance since the step is centred (`step_mean`). -/
theorem V1_eq_stepCov (p pθ : ℝ) (i j : Fin 3) :
    ∑ ab : Bool × Bool, wJoint p pθ ab * step p pθ ab i * step p pθ ab j = V1 p pθ i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, wJoint, step, ind, V1] <;> ring

/-! ### The covariance of a mixture -/

variable {α : Type*} [Fintype α]

/-- `E_μ f`. -/
def ex (μ f : α → ℝ) : ℝ := ∑ a, μ a * f a

/-- `Var_μ f = E_μ f² − (E_μ f)²`. -/
def var (μ f : α → ℝ) : ℝ := ex μ (fun a => f a ^ 2) - ex μ f ^ 2

lemma ex_mix (p : ℝ) (μ₀ μ₁ f : α → ℝ) :
    ex (fun a => p * μ₁ a + (1 - p) * μ₀ a) f = p * ex μ₁ f + (1 - p) * ex μ₀ f := by
  unfold ex
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **§2, covariance of `μ_p`, corrected**, for weights on a finite type and a real function `f`:
`Var_{μ_p} f = p Var_{μ₁} f + (1 − p) Var_{μ₀} f + p(1 − p)(E_{μ₁} f − E_{μ₀} f)²`. -/
theorem mixVar_eq (p : ℝ) (μ₀ μ₁ f : α → ℝ) :
    var (fun a => p * μ₁ a + (1 - p) * μ₀ a) f
      = p * var μ₁ f + (1 - p) * var μ₀ f + p * (1 - p) * (ex μ₁ f - ex μ₀ f) ^ 2 := by
  unfold var
  rw [ex_mix, ex_mix]
  ring

/-- **§2, covariance of `μ_p`**: `C = pC₁ + (1 − p)C₀` fails for `μ₀ = δ₀`, `μ₁ = δ₁`, `p = 1/2`:
both component variances are `0`, the mixture variance is `1/4`. -/
theorem mixVar_counterexample :
    var (fun b : Bool => if b then (1 : ℝ) else 0) ind = 0 ∧
    var (fun b : Bool => if b then (0 : ℝ) else 1) ind = 0 ∧
    var (fun b : Bool => 1 / 2 * (if b then (1 : ℝ) else 0) + (1 - 1 / 2) *
      (if b then (0 : ℝ) else 1)) ind = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [var, ex, ind]
  norm_num

/-- **§2, covariance of `μ_p`**, inside (A2): two probability laws on `{0,1}²`, positive at every
point, with `P(η = 1) = 1/4` and `3/4`. For `p = 1/2` the variance of `η` under the mixture is
`1/4`, while `p Var_{μ₁} η + (1 − p) Var_{μ₀} η = 3/16`. -/
theorem mixVar_counterexample_pos :
    let μ₀ : Bool × Bool → ℝ := fun ab => if ab.2 then 1 / 8 else 3 / 8
    let μ₁ : Bool × Bool → ℝ := fun ab => if ab.2 then 3 / 8 else 1 / 8
    let η : Bool × Bool → ℝ := fun ab => ind ab.2
    (∀ ab, 0 < μ₀ ab) ∧ (∀ ab, 0 < μ₁ ab) ∧ ∑ ab, μ₀ ab = 1 ∧ ∑ ab, μ₁ ab = 1 ∧
      var (fun ab => 1 / 2 * μ₁ ab + (1 - 1 / 2) * μ₀ ab) η = 1 / 4 ∧
      1 / 2 * var μ₁ η + (1 - 1 / 2) * var μ₀ η = 3 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩; cases b <;> norm_num
  · rintro ⟨a, b⟩; cases b <;> norm_num
  all_goals
    simp only [var, ex, ind, Fintype.sum_prod_type, Fintype.sum_bool, ite_true, ite_false,
      Bool.false_eq_true]
    norm_num

end BohleMarynychMeiners
end ExperimentLib
