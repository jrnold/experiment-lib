/-
Ogburn et al., counterexamples to the identification statements.

* `degree_pooled_counterexample`: a network model (A6) on three units, two of them tied, with
  i.i.d. errors, (A1) and positivity, in which `f_X` and `f_Y` depend on the degree `Kᵢ`, as the
  text after eq. (1) allows, and `W` does not record it. Treat-everyone has `E[Ȳ*] = 7/3` while the
  common-`m` formula of eqs. (2), (3) and §4.1 gives `2`.
* `pooled_counterexample`: the same failure in two units with unit-specific equations and no
  network (`2` against `5/3`); the per-unit formula is right (`pooled_counterexample_unit`).
* `gFormula_ne_of_shared_latent`: a latent trait shared by treatment and outcome (no (A1)) makes the
  g-formula give `1` where `E[Y*] = 1/2`. (A1) is needed; this is not a paper error.
-/
module

public import ExperimentLib.Papers.Ogburn.NetSEM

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

/-! #### The failure inside the network model -/

/-- [Units `0` and `1` share a tie; unit `2` has none](goal). -/
def tiePlusOne : Graph (Fin 3) where
  N i := Finset.univ.filter fun j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm i j := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  irrefl i := by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- The [model](goal): no covariates, `Vᵢ = Xᵢ`. Units with an alter (`Kᵢ = 2`) are treated by a
fair coin and have effect `3`; the unit without one (`Kᵢ = 1`) is always treated and has effect
`1`. -/
noncomputable def degreeSEM : NetSEM tiePlusOne Unit Bool Unit Unit Bool Bool Unit where
  fC _ _ := ()
  sC _ _ := ()
  sC_local _ _ _ _ := rfl
  fX k _ e := if k = 2 then e else true
  sX i x := x i
  sX_local i _ _ h := h i (tiePlusOne.mem_cnbhd_self i)
  fY k v _ _ := if v then (if k = 2 then 3 else 1) else 0

/-- [All errors independent](goal): fair coins for the treatments, nothing random elsewhere. -/
noncomputable def degreePre : FiniteDesign ((Fin 3 → Unit) × (Fin 3 → Bool) × Unit) :=
  prodLaw (prodDesign fun _ => pointMass) (prodLaw (prodDesign fun _ => coin) pointMass)

/-- The [joint law of all errors](goal); (A1) holds because it is a product. -/
noncomputable def degreeLaw :
    FiniteDesign (((Fin 3 → Unit) × (Fin 3 → Bool) × Unit) × (Fin 3 → Unit)) :=
  prodLaw degreePre (prodDesign fun _ => pointMass)

lemma closedDeg_tiePlusOne : ∀ i, closedDeg tiePlusOne i = if i = 2 then 1 else 2 := by
  decide

lemma closedDeg_two : closedDeg tiePlusOne 2 = 1 := by decide

/-- [The observed cells](goal): `P(Vᵢ = v) = 1/2` for the tied units, and `V₂ = 1`. -/
lemma hJoint_degree (i : Fin 3) (v : Bool) (w : Unit) :
    hJoint degreeLaw (liftA fun i a => degreeSEM.V a i) (liftA fun i a => degreeSEM.W a i) i v w
      = if i = 2 then (if v then 1 else 0) else 1 / 2 := by
  have h : hJoint degreeLaw (liftA fun i a => degreeSEM.V a i)
      (liftA fun i a => degreeSEM.W a i) i v w
      = coin.E fun b => if (if i = 2 then true else b) = v then 1 else 0 := by
    unfold hJoint FiniteDesign.Pr
    rw [degreeLaw, degreePre, E_prodLaw, E_prodLaw]
    rw [← FiniteDesign.E_prod_apply (fun _ : Fin 3 => coin) i
      fun b => if (if i = 2 then true else b) = v then 1 else 0]
    simp only [E_prodLaw]
    rw [FiniteDesign.E_congr _ (Y := fun _ => (prodDesign fun _ : Fin 3 => coin).E
      fun x => if (if i = 2 then true else x i) = v then 1 else 0), FiniteDesign.E_const]
    intro c
    refine FiniteDesign.E_congr _ fun x => ?_
    rw [FiniteDesign.E_congr _ (Y := fun _ => if (if i = 2 then true else x i) = v then 1 else 0),
      FiniteDesign.E_const]
    intro z
    rw [FiniteDesign.E_congr _ (Y := fun _ => if (if i = 2 then true else x i) = v then 1 else 0),
      FiniteDesign.E_const]
    intro y
    have hk := closedDeg_tiePlusOne i
    by_cases hi : i = 2 <;>
      simp [FiniteDesign.ind, liftA, NetSEM.V, NetSEM.X, degreeSEM, hk, hi, closedDeg_two]
  rw [h]
  by_cases hi : i = 2 <;> cases v <;> simp [FiniteDesign.E, coin, hi]

/-- [The cells under treat-everyone](goal): `V*ᵢ = 1` surely. -/
lemma hJoint_degree_star (i : Fin 3) (v : Bool) (w : Unit) :
    hJoint degreeLaw (liftA (degreeSEM.staticIntervention fun _ => true))
      (liftA fun i a => degreeSEM.W a i) i v w = if v then 1 else 0 := by
  unfold hJoint FiniteDesign.Pr
  rw [degreeLaw.E_congr (Y := fun _ => if v then 1 else 0), FiniteDesign.E_const]
  intro ω
  cases v <;> simp [FiniteDesign.ind, liftA, NetSEM.staticIntervention, degreeSEM]

/-- [The outcome means](goal): `μᵢ(v) = Kᵢ`-specific effect times `v`. -/
lemma muY_degree (i : Fin 3) (v : Bool) (w : Unit) :
    muY (prodDesign fun _ : Fin 3 => pointMass) degreeSEM.F i v w
      = if v then (if i = 2 then 1 else 3) else 0 := by
  unfold muY
  rw [FiniteDesign.E_congr _ (Y := fun _ => if v then (if i = 2 then 1 else 3) else 0),
    FiniteDesign.E_const]
  intro e
  have hk := closedDeg_tiePlusOne i
  by_cases hi : i = 2 <;> simp [NetSEM.F, degreeSEM, hk, hi, closedDeg_two]

/-- **Eqs. (2), (3) and the §4.1 display fail with a common `m` when `f_Y` depends on `Kᵢ`.** In
[a network model on three units with i.i.d. errors](hyp:degreeSEM,degreeLaw) whose equations depend
on the degree, which `W` does not record, [(A1) holds in block form, every unit satisfies positivity
for treat-everyone, `E[Ȳ*] = 7/3`, and the formula with one regression `m` gives `2`](goal). -/
theorem degree_pooled_counterexample :
    BlockIndep degreeLaw degreePre (prodDesign fun _ => pointMass) ∧
      Positivity degreeLaw (liftA fun i a => degreeSEM.V a i)
        (liftA (degreeSEM.staticIntervention fun _ => true))
        (liftA fun i a => degreeSEM.W a i) ∧
      degreeLaw.E (fun ω => (1 / (Fintype.card (Fin 3) : ℝ)) * ∑ i, Ycf degreeSEM.F
        (degreeSEM.staticIntervention fun _ => true)
        (fun i a => degreeSEM.W a i) i ω) = 7 / 3 ∧
      psiPool degreeLaw (Yobs degreeSEM.F (fun i a => degreeSEM.V a i) fun i a => degreeSEM.W a i)
        (liftA fun i a => degreeSEM.V a i)
        (liftA (degreeSEM.staticIntervention fun _ => true))
        (liftA fun i a => degreeSEM.W a i) = 2 := by
  have hb : BlockIndep degreeLaw degreePre (prodDesign fun _ => pointMass) :=
    prodLaw_blockIndep _ _
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro i v w _ hv
    rw [hJoint_degree]
    cases v
    · refine absurd ?_ hv
      unfold FiniteDesign.Pr
      rw [degreeLaw.E_congr (Y := fun _ => (0 : ℝ)), FiniteDesign.E_const]
      intro ω
      simp [FiniteDesign.ind, liftA, NetSEM.staticIntervention, degreeSEM]
    · by_cases hi : i = 2 <;> simp [hi]
  · rw [degreeLaw.E_congr (Y := fun _ => (7 / 3 : ℝ)), FiniteDesign.E_const]
    intro ω
    have hk := closedDeg_tiePlusOne
    simp [Fin.sum_univ_three, Ycf, NetSEM.F, NetSEM.staticIntervention, degreeSEM,
      hk]
    norm_num
  · unfold psiPool mPool qBar hBar
    simp only [qJoint_Yobs degreeLaw degreePre _ hb, hJoint_degree, hJoint_degree_star, muY_degree]
    simp [Fin.sum_univ_three]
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
