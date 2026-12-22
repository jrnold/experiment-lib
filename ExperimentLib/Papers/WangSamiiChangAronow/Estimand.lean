/-
Wang, Samii, Chang & Aronow, "Design-Based Inference for Spatial Experiments under Unknown
Interference" (arXiv:2010.13599v5): the AME, Proposition 1, Lemma A.1, and the
observational-study HT estimator of Section 6.4. See
`docs/notes/wang-samii-chang-aronow-proof-check.md`.

The paper's circle average `μ_i(Y(z); d)` integrates point outcomes `Y_x(z)` over the circle of
radius `d` around node `i`. Here a circle average is any linear functional `∑_x w_i(x) Y_x(z)` of
finitely many outcome points (`circleAvg`); the results below hold for every outcome schedule
`y i z`, so they cover any circle average at any `d`. The interference indicator `I_{ij}(d)` and
the dependency indicator `s_{ij}(d)` are Causalean's `Interferes` and `InterfDep` applied to the
circle averages, and the AME of eq. (8) is Causalean's `EATE` (Sävje, Aronow & Hudgens).

* `ame_circleAvg`: the AME of circle averages is the circle average of the point-level effects
  `E[Y_x(1, Z_{-i})] − E[Y_x(0, Z_{-i})]`, the sentence after eq. (7) carried to the AME of
  eq. (8), for a finite outcome space.
* **Proposition 1**: HT (eq. (12)) is unbiased for the AME under Bernoulli(`p`)
  (`E_htEst_eq_EATE`, from Causalean's `htEst_unbiased`).
* **Lemma A.1**: `E[Z_i f(Z)] = p E[f(1, Z_{-i})]` (`E_ite_mul_eq_update_true`) and, for `i ≠ j`,
  `E[Z_i Z_j f(Z)] = p² E[f(1, 1, Z_{-ij})]` (`E_ite_mul_ite_mul_eq_update`). The paper's
  `Z_{-(i,j)}` presupposes `i ≠ j`; with `i = j` the left side is `p E[f(1, Z_{-i})]`
  (`E_ite_mul_ite_self_mul_eq`).
* **Section 6.4, HT with known propensities.** The printed estimator divides the control term by
  `p(C_i)`, not `1 − p(C_i)`, and is biased (`obsHT_counterexample`: one node, `p = 1/4`, constant
  outcome `1`, expectation `−2` against AME `0`). With `1 − p(C_i)` it is Causalean's `htEst`
  with unit-specific propensities, which is unbiased (`obsHT_corrected`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Statistics.DesignBased.ProductCoordinate
public import Causalean.Experimentation.UnknownInterference.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference

namespace ExperimentLib
namespace WangSamiiChangAronow

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [Bernoulli(`p`) design](goal) on [the intervention nodes](hyp:U) for
[`p ∈ (0, 1)`](hyp:hp0,hp1) (condition C1). -/
noncomputable abbrev bd (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : FiniteDesign (U → Bool) :=
  Statistics.DesignBased.bernUniform U p hp0.le hp1.le

/-- The [circle average](goal) `μ_i(Y(z); d) = ∑_x w_i(x) Y_x(z)` of [point outcomes](hyp:Y) with
[weights](hyp:w). The paper integrates over the circle of radius `d` around `i` against a measure
`ζ`; here the outcome space `X` is finite and `w i` stands for the normalized weights. -/
def circleAvg {X : Type*} [Fintype X] (w : U → X → ℝ) (Y : X → (U → Bool) → ℝ) :
    U → (U → Bool) → ℝ :=
  fun i z => ∑ x, w i x * Y x z

/-- **Eq. (8), finite outcome space.** For [any design](hyp:D), [the AME of circle averages is the
average over nodes of the circle averages of the point-level effects `E[Y_x(1, Z_{-i})] −
E[Y_x(0, Z_{-i})]`](goal), for [weights](hyp:w) and [point outcomes](hyp:Y) on finitely many
outcome points. -/
theorem ame_circleAvg {X : Type*} [Fintype X] (D : FiniteDesign (U → Bool)) (w : U → X → ℝ)
    (Y : X → (U → Bool) → ℝ) :
    EATE D (circleAvg w Y) = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ x, w i x
      * (D.E (fun z => Y x (Function.update z i true))
          - D.E (fun z => Y x (Function.update z i false))) := by
  unfold EATE ACATE tau circleAvg
  have hpt : ∀ z : U → Bool, (∑ i, (∑ x, w i x * Y x (Function.update z i true)
        - ∑ x, w i x * Y x (Function.update z i false))) / (Fintype.card U : ℝ)
      = ∑ i, ∑ x, (1 / (Fintype.card U : ℝ)) * w i x
        * (Y x (Function.update z i true) - Y x (Function.update z i false)) := by
    intro z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [D.E_congr hpt, FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub]
  ring

/-- **Proposition 1.** Under [Bernoulli(`p`) assignment with `p ∈ (0, 1)`](hyp:hp0,hp1),
[the HT estimator of eq. (12) is unbiased for the AME](goal) of [any circle averages](hyp:y). -/
theorem E_htEst_eq_EATE (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y : U → (U → Bool) → ℝ) :
    (bd p hp0 hp1).E (htEst (fun _ => p) y) = EATE (bd p hp0 hp1) y :=
  htEst_unbiased (fun _ => p) _ _ (fun _ => hp0.ne') (fun _ => (sub_pos.mpr hp1).ne') y

section LemmaA1

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

/-- **Lemma A.1, C1.1.** Under [Bernoulli(`p`)](hyp:hp0,hp1),
[`E[Z_i f(Z)] = p E[f(1, Z_{-i})]`](goal) for [every node](hyp:i) and [every function of the
assignment](hyp:f). -/ theorem E_ite_mul_eq_update_true (i : U) (f : (U → Bool) → ℝ) :
    (bd p hp0 hp1).E (fun z => (if z i then (1 : ℝ) else 0) * f z)
      = p * (bd p hp0 hp1).E (fun z => f (Function.update z i true)) := by
  have h := E_ind_mul_prod (fun _ : U => coinDesign p hp0.le hp1.le) i true f
  exact h

/-- The control analogue of Lemma A.1: [`E[(1 − Z_i) f(Z)] = (1 − p) E[f(0, Z_{-i})]`](goal). -/
theorem E_ite_mul_eq_update_false (i : U) (f : (U → Bool) → ℝ) :
    (bd p hp0 hp1).E (fun z => (if z i then (0 : ℝ) else 1) * f z)
      = (1 - p) * (bd p hp0 hp1).E (fun z => f (Function.update z i false)) := by
  have h := E_ind_mul_prod (fun _ : U => coinDesign p hp0.le hp1.le) i false f
  have hpt : ∀ z : U → Bool, (if z i then (0 : ℝ) else 1) * f z
      = (if z i = false then (1 : ℝ) else 0) * f z := fun z => by cases z i <;> simp
  rw [FiniteDesign.E_congr _ hpt]
  exact h

/-- **Lemma A.1, C1.2.** For [two distinct nodes](hyp:hij), [`E[Z_i Z_j f(Z)] = p² E[f(1, 1,
Z_{-ij})]`](goal) under [Bernoulli(`p`)](hyp:hp0,hp1). -/
theorem E_ite_mul_ite_mul_eq_update {i j : U} (hij : i ≠ j) (f : (U → Bool) → ℝ) :
    (bd p hp0 hp1).E (fun z => (if z i then (1 : ℝ) else 0) * ((if z j then (1 : ℝ) else 0) * f z))
      = p ^ 2 * (bd p hp0 hp1).E
          (fun z => f (Function.update (Function.update z j true) i true)) := by
  rw [E_ite_mul_eq_update_true hp0 hp1 i]
  simp only [Function.update_of_ne hij.symm]
  rw [E_ite_mul_eq_update_true hp0 hp1 j (fun z => f (Function.update z i true)), ← mul_assoc, sq]

/-- **Lemma A.1, C1.2 at `i = j`**, which the paper's `Z_{-(i,j)}` excludes:
[`E[Z_i Z_i f(Z)] = p E[f(1, Z_{-i})]`](goal), which differs from `p² E[f(1, Z_{-i})]` unless the
expectation vanishes. -/
theorem E_ite_mul_ite_self_mul_eq (i : U) (f : (U → Bool) → ℝ) :
    (bd p hp0 hp1).E (fun z => (if z i then (1 : ℝ) else 0) * ((if z i then (1 : ℝ) else 0) * f z))
      = p * (bd p hp0 hp1).E (fun z => f (Function.update z i true)) := by
  have hpt : ∀ z : U → Bool, (if z i then (1 : ℝ) else 0) * ((if z i then (1 : ℝ) else 0) * f z)
      = (if z i then (1 : ℝ) else 0) * f z := fun z => by cases z i <;> simp
  rw [FiniteDesign.E_congr _ hpt, E_ite_mul_eq_update_true hp0 hp1]

end LemmaA1

/-! ### Section 6.4: HT with known propensity scores -/

/-- The [HT estimator printed in Section 6.4](goal), `(1/N) ∑ Z_i μ_i/p(C_i) − (1/N) ∑ (1 − Z_i)
μ_i/p(C_i)`, for [propensities](hyp:q), [circle averages](hyp:y) and [an assignment](hyp:z). -/
noncomputable def obsHTPrinted (q : U → ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) : ℝ :=
  (∑ i, ((if z i then (1 : ℝ) else 0) * y i z / q i
    - (if z i then (0 : ℝ) else 1) * y i z / q i)) / (Fintype.card U : ℝ)

/-- **The printed observational HT estimator is biased.** One node treated with probability
`1/4` and a constant circle average `1`: [the estimator's expectation is `−2`, the AME is
`0`](goal). -/
theorem obsHT_counterexample :
    (bd (U := Fin 1) (1 / 4) (by norm_num) (by norm_num)).E (obsHTPrinted (fun _ => 1 / 4)
        (fun _ _ => 1)) = -2
      ∧ EATE (bd (U := Fin 1) (1 / 4) (by norm_num) (by norm_num)) (fun _ _ => 1) = 0 := by
  constructor
  · have hpt : ∀ z : Fin 1 → Bool, obsHTPrinted (fun _ => (1 / 4 : ℝ)) (fun _ _ => 1) z
        = (fun b : Bool => (if b then (4 : ℝ) else -4)) (z 0) := by
      intro z
      simp only [obsHTPrinted, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one]
      cases z 0 <;> norm_num
    rw [FiniteDesign.E_congr _ hpt]
    erw [Causalean.Experimentation.DesignBased.bernoulliDesign_E_eval (fun _ : Fin 1 => (1 / 4 : ℝ))
      (fun _ => by norm_num) (fun _ => by norm_num) 0 (fun b => if b then (4 : ℝ) else -4),
      coinDesign_E]
    norm_num
  · unfold EATE ACATE tau; simp

/-- **Section 6.4, corrected.** With the control term divided by `1 − p(C_i)`, the estimator is
Causalean's HT with [unit-specific propensities](hyp:q) [strictly between zero and
one](hyp:hq0,hq1), and [it is unbiased for the AME](goal) of [any circle averages](hyp:y) under
independent assignment (C6). -/
theorem obsHT_corrected (q : U → ℝ) (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1)
    (y : U → (U → Bool) → ℝ) :
    (Causalean.Experimentation.DesignBased.bernoulliDesign q (fun i => (hq0 i).le)
    (fun i => (hq1 i).le)).E (htEst q y)
      = EATE (Causalean.Experimentation.DesignBased.bernoulliDesign q (fun i => (hq0 i).le)
      (fun i => (hq1 i).le)) y :=
  htEst_unbiased q _ _ (fun i => (hq0 i).ne') (fun i => (sub_pos.mpr (hq1 i)).ne') y

end WangSamiiChangAronow
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangSamiiChangAronow

@[deprecated (since := "2026-12-13")] alias wsca_prop1 := E_htEst_eq_EATE
@[deprecated (since := "2026-12-13")] alias lemmaA1_one := E_ite_mul_eq_update_true
@[deprecated (since := "2026-12-13")] alias lemmaA1_one_ctrl := E_ite_mul_eq_update_false
@[deprecated (since := "2026-12-13")] alias lemmaA1_two := E_ite_mul_ite_mul_eq_update
@[deprecated (since := "2026-12-13")] alias lemmaA1_two_self := E_ite_mul_ite_self_mul_eq

end ExperimentLib.WangSamiiChangAronow
