/-
Wang, Bakhitov & Coey, "Experimentation on Endogenous Graphs" (arXiv:2410.09267v2), §2–§4.1: the
setting.

* `IsExogInterference` (**Definition 1**) and `IsEndogInterference` (**Definition 2**): exogenous
  and endogenous bipartite interference graphs. Edge potential outcomes are `E a r : (R → Bool) →
  Bool`; `realized E a z` is `𝓡_a(T)`.
* `endog_iff_exog_of_const` (**Remark 1**): Definition 2 with treatment-invariant edges is
  Definition 1.
* `everEdge_exog_counterexample` (**Remark 3 is false in general**): the "less trivial" graph
  `E' = {(a, r) : ∃ T, E_ar(T) = 1}` need not be an exogenous interference graph for outcomes that
  satisfy Definition 2. `isExogInterference_everEdge_of_rDriven`: it is one when edges are
  `r`-driven.
* `RDriven` (§3, `S_ar = {r}`), `IsAnchor` (Definition 3), `AnchorAtOne` (the footnote's weaker
  `E_ar(1) = 1`).
* The generalized linear exposure-response model (§4.1): `xExp`, `yLin`;
  `yLin_isEndog` (the model satisfies Definition 2) and `tte_linear` (**eq. (1)**:
  `μ = n_a⁻¹ ∑_a 𝒲_a(1) β_a`, for any edge potential outcomes).
-/
module

public import ExperimentLib.Core.Model.Bipartite

@[expose] public section

set_option linter.unusedSectionVars false

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace WangBakhitovCoey

open Bipartite (ind ind_true ind_false)

variable {A R : Type*} [Fintype A] [Fintype R]

/-- The all-treated assignment `𝟏`. -/
def one : R → Bool := fun _ => true

/-- The all-control assignment `𝟎`. -/
def zero : R → Bool := fun _ => false

/-- **Definition 1.** [Potential outcomes `Y`](hyp:Y) respect [a fixed bipartite graph
`e`](hyp:e): [`Y_a(T) = Y_a(T')` whenever `T` and `T'` agree on `a`'s neighbours](goal). -/
def IsExogInterference (e : A → R → Bool) (Y : A → (R → Bool) → ℝ) : Prop :=
  ∀ a (z z' : R → Bool), (∀ r, e a r = true → z r = z' r) → Y a z = Y a z'

/-- **Definition 2.** [Potential outcomes `Y`](hyp:Y) respect [an endogenous bipartite graph with
edge potential outcomes `E`](hyp:E): [`Y_a(T) = Y_a(T')` whenever `𝓡_a(T) = 𝓡_a(T')` and `T`,
`T'` agree on `𝓡_a(T)`](goal). -/
def IsEndogInterference (E : A → R → (R → Bool) → Bool) (Y : A → (R → Bool) → ℝ) : Prop :=
  ∀ a (z z' : R → Bool), (∀ r, E a r z = E a r z') → (∀ r, E a r z = true → z r = z' r) →
    Y a z = Y a z'

/-- The [realized neighbourhood `𝓡_a(T)`](goal) of [analysis unit `a`](hyp:a) under
[assignment `z`](hyp:z). -/
def realized (E : A → R → (R → Bool) → Bool) (a : A) (z : R → Bool) : Finset R :=
  univ.filter fun r => E a r z = true

omit [Fintype A] [Fintype R] in
/-- **Remark 1.** If [the edges do not depend on the treatment](hyp:hE), [Definition 2 is
Definition 1](goal). -/
theorem endog_iff_exog_of_const (E : A → R → (R → Bool) → Bool) (e : A → R → Bool)
    (hE : ∀ a r z, E a r z = e a r) (Y : A → (R → Bool) → ℝ) :
    IsEndogInterference E Y ↔ IsExogInterference e Y := by
  constructor
  · intro h a z z' hzz
    exact h a z z' (fun r => by rw [hE, hE]) (fun r hr => hzz r (by rwa [hE] at hr))
  · intro h a z z' _ hzz
    exact h a z z' (fun r hr => hzz r (by rwa [hE]))

/-- The "less trivial" graph of Remark 3: [`(a, r)` is an edge iff some assignment forms
it](goal). -/
noncomputable def everEdge (E : A → R → (R → Bool) → Bool) (a : A) (r : R) : Bool := by
  classical exact decide (∃ z, E a r z = true)

/-- **Edges are `r`-driven** (§3, `S_ar = {r}`): [whether `(a, r)` exists depends only on
`T_r`](goal). -/
def RDriven (E : A → R → (R → Bool) → Bool) : Prop :=
  ∀ a r (z z' : R → Bool), z r = z' r → E a r z = E a r z'

/-- **Definition 3 (anchor subgraph).** [Every edge of `G`](hyp:G) [exists under every
assignment](goal). -/
def IsAnchor (E : A → R → (R → Bool) → Bool) (G : A → R → Bool) : Prop :=
  ∀ a r, G a r = true → ∀ z, E a r z = true

/-- The footnote's weaker anchor condition: [every edge of `G` exists under `𝟏`](goal). -/
def AnchorAtOne (E : A → R → (R → Bool) → Bool) (G : A → R → Bool) : Prop :=
  ∀ a r, G a r = true → E a r one = true

omit [Fintype A] [Fintype R] in
lemma IsAnchor.atOne {E : A → R → (R → Bool) → Bool} {G : A → R → Bool} (h : IsAnchor E G) :
    AnchorAtOne E G :=
  fun a r hr => h a r hr one

omit [Fintype A] in
/-- **Remark 3 under `r`-driven edges.** If [edges are `r`-driven](hyp:hRD) and [`Y` satisfies
Definition 2](hyp:hY), then [`Y` satisfies Definition 1 on
`E' = {(a, r) : ∃ T, E_ar(T) = 1}`](goal). -/
theorem isExogInterference_everEdge_of_rDriven (E : A → R → (R → Bool) → Bool) (hRD : RDriven E)
    (Y : A → (R → Bool) → ℝ) (hY : IsEndogInterference E Y) :
    IsExogInterference (everEdge E) Y := by
  classical
  intro a z z' hzz
  have hE : ∀ r, E a r z = E a r z' := by
    intro r
    by_cases hr : everEdge E a r = true
    · exact hRD a r z z' (hzz r hr)
    · have hno : ¬ ∃ w, E a r w = true := by simpa [everEdge] using hr
      push Not at hno
      simp [hno z, hno z']
  refine hY a z z' hE fun r hr => hzz r ?_
  simpa [everEdge] using ⟨z, hr⟩

/-- The counterexample to Remark 3 (the paper's own footnote graph): one analysis unit, two
randomization units, `e₁₁ = 𝟙(T₂ = 1)` and no edge to unit 2; the outcome is the number of
edges. -/
def footnoteEdges : Unit → Fin 2 → (Fin 2 → Bool) → Bool :=
  fun _ r z => if r = 0 then z 1 else false

/-- The outcome of the Remark 3 counterexample, `Y = |𝓡_a(T)| = 𝟙(T₂ = 1)`. -/
def footnoteOutcome : Unit → (Fin 2 → Bool) → ℝ := fun _ z => ind (z 1)

/-- **Remark 3 is false in general.** [The outcomes `footnoteOutcome` satisfy Definition 2 for the
edges `footnoteEdges`, but not Definition 1 for `E' = {(a, r) : ∃ T, E_ar(T) = 1}`](goal): `E'`
contains only `(a, 1)`, yet `Y` moves with `T₂`. The edge `e₁₁` depends on `T₂`, so it is not
`r`-driven. -/
theorem everEdge_exog_counterexample :
    IsEndogInterference footnoteEdges footnoteOutcome ∧
      ¬ IsExogInterference (everEdge footnoteEdges) footnoteOutcome := by
  classical
  constructor
  · intro a z z' hE _
    have := hE 0
    simp only [footnoteEdges, if_true] at this
    simp [footnoteOutcome, this]
  · intro h
    have hev : ∀ r, everEdge footnoteEdges () r = true → r = 0 := by
      intro r hr
      by_contra h0
      simp [everEdge, footnoteEdges, h0] at hr
    have := h () (fun r => if r = 0 then true else true) (fun r => if r = 0 then true else false)
      (fun r hr => by simp [hev r hr])
    simp [footnoteOutcome] at this

/-! ### The generalized linear exposure-response model (§4.1) -/

/-- The [weighted number of treated realized edges](goal)
`x_a(T) = ∑_r T_r e_ar(T) w_ar`. -/
def xExp (E : A → R → (R → Bool) → Bool) (w : A → R → ℝ) (a : A) (z : R → Bool) : ℝ :=
  ∑ r, ind (z r) * ind (E a r z) * w a r

/-- The [linear exposure-response outcome](goal) `y_a = α_a + β_a x_a`. -/
def yLin (E : A → R → (R → Bool) → Bool) (w : A → R → ℝ) (α β : A → ℝ) (a : A) (z : R → Bool) :
    ℝ :=
  α a + β a * xExp E w a z

/-- The [weighted degree under full roll-out](goal) `𝒲_a(𝟏) = ∑_r w_ar E_ar(𝟏)`. -/
def W1 (E : A → R → (R → Bool) → Bool) (w : A → R → ℝ) (a : A) : ℝ :=
  ∑ r, w a r * ind (E a r one)

/-- The [total treatment effect](goal) `μ = n_a⁻¹ ∑_a [Y_a(𝟏) − Y_a(𝟎)]`. -/
noncomputable def tte (Y : A → (R → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card A : ℝ)) * ∑ a, (Y a one - Y a zero)

omit [Fintype A] in
/-- The linear model [satisfies Definition 2](goal). -/
theorem yLin_isEndog (E : A → R → (R → Bool) → Bool) (w : A → R → ℝ) (α β : A → ℝ) :
    IsEndogInterference E (yLin E w α β) := by
  intro a z z' hE hz
  unfold yLin xExp
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hE r]
  cases h : E a r z
  · simp
  · rw [hz r h]

/-- **Eq. (1).** Under the linear model, [`μ = n_a⁻¹ ∑_a 𝒲_a(𝟏) β_a`](goal), for any edge
potential outcomes. -/
theorem tte_linear (E : A → R → (R → Bool) → Bool) (w : A → R → ℝ) (α β : A → ℝ) :
    tte (yLin E w α β) = (1 / (Fintype.card A : ℝ)) * ∑ a, W1 E w a * β a := by
  unfold tte yLin xExp W1
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [one, zero, Bipartite.ind_true, Bipartite.ind_false, one_mul, zero_mul,
    Finset.sum_const_zero, mul_zero, add_zero, add_sub_cancel_left, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end WangBakhitovCoey
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.WangBakhitovCoey

@[deprecated (since := "2026-12-13")]
alias remark3_rDriven := isExogInterference_everEdge_of_rDriven
@[deprecated (since := "2026-12-13")] alias r3E := footnoteEdges
@[deprecated (since := "2026-12-13")] alias r3Y := footnoteOutcome
@[deprecated (since := "2026-12-13")] alias remark3_counterexample := everEdge_exog_counterexample

end ExperimentLib.WangBakhitovCoey
