/-
Ogburn et al., counterexamples to the identification statements.

* `pooled_counterexample`: with (A1) and positivity but a treatment and outcome equation that
  depend on the unit (the paper allows this through the degree `Kᵢ` when `W` does not record it),
  treat-everyone has `E[Ȳ*] = 2` while the common-`m` formula of eqs. (2), (3) and §4.1 gives
  `5/3`. The per-unit formula is right (`pooled_counterexample_unit`).
* `gFormula_ne_of_shared_latent`: a latent trait shared by treatment and outcome (no (A1)) makes the
  g-formula give `1` where `E[Y*] = 1/2`. (A1) is needed; this is not a paper error.
-/
module

public import ExperimentLib.Papers.Ogburn.Identification

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Ogburn

/-! ### Counterexamples to the identification statement -/

section IdCounterexamples

/-- The [product of a fair coin and a point mass](goal). -/
noncomputable def coinUnit : FiniteDesign (Bool × Unit) where
  p _ := 1 / 2
  p_nonneg _ := by norm_num
  p_sum := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

lemma coinUnit_blockIndep : BlockIndep coinUnit coin pointMass := fun _ _ => by
  simp [coinUnit, coin, pointMass]

/-- Two units: unit `false` is always treated, unit `true` is treated by a fair coin
(`f_X` depends on the unit); `Vᵢ = Xᵢ`; no covariates. -/
def ceV : Bool → Bool → Bool := fun i a => if i then a else true

/-- Treat everyone: `V*ᵢ = 1`. -/
def ceVs : Bool → Bool → Bool := fun _ _ => true

/-- No covariates. -/
def ceW : Bool → Bool → Unit := fun _ _ => ()

/-- The treatment effect depends on the unit (on its degree): `1` for unit `false`, `3` for
unit `true`. -/
noncomputable def ceF : Bool → Bool → Unit → Unit → ℝ :=
  fun i v _ _ => if v then (if i then 3 else 1) else 0

/-- **The common `m` needs homogeneity.** With [(A1)](hyp:coinUnit_blockIndep) and positivity,
but [`f_X` and `f_Y` depending on the unit (as the paper allows through the degree) while `W`
does not record it](hyp:ceF), [`E[Ȳ*] = 2` for treat-everyone, while the formula with the
pooled regression gives `ψ_pool = 5/3`](goal). -/
theorem pooled_counterexample :
    coinUnit.E (fun ω => (1 / (Fintype.card Bool : ℝ)) * ∑ i, Ycf ceF ceVs ceW i ω) = 2 ∧
      psiPool coinUnit (Yobs ceF ceV ceW) (liftA ceV) (liftA ceVs) (liftA ceW) = 5 / 3 := by
  constructor
  · simp [FiniteDesign.E, coinUnit, Ycf, ceF, ceVs, Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  · simp [psiPool, hBar, mPool, qBar, hJoint, qJoint, FiniteDesign.Pr, FiniteDesign.E,
      FiniteDesign.ind, coinUnit, Yobs, ceF, ceV, ceVs, ceW, liftA, Fintype.sum_prod_type,
      Fintype.sum_bool]
    norm_num

/-- The same example: [each unit's own regression recovers `E[Ȳ*] = 2`](goal) (`gFormula`). -/
theorem pooled_counterexample_unit :
    (1 / (Fintype.card Bool : ℝ)) * ∑ i, ∑ v, ∑ w, hJoint coinUnit (liftA ceVs) (liftA ceW) i v w
      * mReg coinUnit (Yobs ceF ceV ceW) (liftA ceV) (liftA ceW) i v w = 2 := by
  simp [hJoint, mReg, qJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind, coinUnit,
    Yobs, ceF, ceV, ceVs, ceW, liftA, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

/-- A [law in which the outcome error equals the treatment error](goal): `P(a, b) = 1/2` if
`a = b`. It violates (A1). -/
noncomputable def sharedLatent : FiniteDesign (Bool × Bool) where
  p ω := if ω.1 = ω.2 then 1 / 2 else 0
  p_nonneg ω := by split_ifs <;> norm_num
  p_sum := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

/-- **(A1) is needed.** One unit with `Xᵢ = ε_X` (fair), `Yᵢ = ε_Y` (no treatment effect) and
[`ε_Y = ε_X` (a latent trait driving both)](hyp:sharedLatent). Positivity holds, yet [the
g-formula gives `m(1) = 1` while `E[Y*] = 1/2` under treat-everyone](goal). -/
theorem gFormula_ne_of_shared_latent :
    sharedLatent.E
      (Ycf (fun (_ : Unit) (_ : Bool) (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0)
        (fun _ _ => true) (fun _ _ => ()) ()) = 1 / 2 ∧
      ∑ v, ∑ w, hJoint sharedLatent (liftA (fun (_ : Unit) (_ : Bool) => true))
          (liftA (fun (_ : Unit) (_ : Bool) => ())) () v w
        * mReg sharedLatent
            (Yobs (fun (_ : Unit) (_ : Bool) (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0)
              (fun _ a => a) (fun _ _ => ()))
            (liftA (fun (_ : Unit) (a : Bool) => a)) (liftA (fun (_ : Unit) (_ : Bool) => ()))
            () v w = 1 := by
  constructor
  · simp [FiniteDesign.E, sharedLatent, Ycf, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [hJoint, mReg, qJoint, FiniteDesign.Pr, FiniteDesign.E, FiniteDesign.ind,
      sharedLatent, Yobs, liftA, Fintype.sum_prod_type, Fintype.sum_bool]

end IdCounterexamples

end Ogburn
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Ogburn

@[deprecated (since := "2026-12-13")] alias a1_counterexample := gFormula_ne_of_shared_latent

end ExperimentLib.Ogburn
