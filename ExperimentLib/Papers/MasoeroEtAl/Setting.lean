module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# Multiple randomization designs: the setting

Buyers `B` and sellers `S` interact in pairs `(i, j)`; an assignment matrix `w : B → S → Bool`
treats some pairs (Masoero et al. 2025, §2). This file states the interference assumptions of §2,
the simple multiple randomization design (SMRD) of §3.3, its four assignment types, and Lemma 3.5:
under local interference the outcome of a pair depends on the assignment only through the pair's
type.

## Main definitions

* `Assignment B S`, `rowCount`, `colCount`: assignment matrices and their row and column counts.
* `StrongNoInterference`, `NoBuyerInterference`, `NoSellerInterference`, `LocalInterference`:
  Assumptions 2.1 to 2.4. The paper's row and column *fractions* are counts divided by the fixed
  `J` and `I`, so we state the assumptions with counts.
* `conj wb ws`: the conjunctive SMRD assignment `w_ij = min(w^B_i, w^S_j)` of eq. (5).
* `Ty`: the four assignment types `cc` (homogeneous control), `ib` (inhomogeneous buyer control),
  `is` (inhomogeneous seller control) and `tt` (treated); `tyOf wb ws i j` is the type of a pair.
* `typeOutcomes`: the type-indexed potential outcomes `y_ij(γ)` that Lemma 3.5 licenses.

## Main results

* `localInterference_of_strong`: strong no-interference implies local interference.
* `outcome_eq_of_tyOf_eq`: **Lemma 3.5**, for two assignments of the same SMRD (the same numbers
  `I_T`, `J_T` of treated buyers and sellers).
* `outcome_eq_typeOutcomes`: every SMRD outcome is `y_ij(γ_ij)` for one type-indexed table.
* `example_2_5_localInterference`, `example_2_5_profit_localInterference`: the equilibrium revenue
  and profit of Example 2.5 satisfy local interference.

## References

* L. Masoero, S. Vijaykumar, T. Richardson, J. McQueen, I. Rosen, B. Burdick, P. Bajari and
  G. Imbens, "Multiple randomization designs: estimation and inference with interference",
  arXiv:2112.13495v4 (2025).
-/

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

namespace ExperimentLib.MasoeroEtAl

variable {B S : Type*} [Fintype B] [Fintype S]

/-- An [assignment matrix](goal) on [buyers `B` and sellers `S`](hyp:B,S): `w i j` says whether
the pair `(i, j)` is treated. -/
abbrev Assignment (B S : Type*) := B → S → Bool

/-- The [number of treated sellers of buyer `i`](goal) under [`w`](hyp:w). -/
def rowCount (w : Assignment B S) (i : B) : ℕ := (univ.filter fun j => w i j = true).card

/-- The [number of treated buyers of seller `j`](goal) under [`w`](hyp:w). -/
def colCount (w : Assignment B S) (j : S) : ℕ := (univ.filter fun i => w i j = true).card

/-- **Assumption 2.1** (strong no-interference): [the outcome of a pair depends only on the
pair's own assignment](goal), for [potential outcomes `y`](hyp:y). -/
def StrongNoInterference (y : Assignment B S → B → S → ℝ) : Prop :=
  ∀ (w w' : Assignment B S) i j, w i j = w' i j → y w i j = y w' i j

/-- **Assumption 2.2** (no interference for buyers): [the outcome of `(i, j)` depends only on
buyer `i`'s row](goal), for [potential outcomes `y`](hyp:y). -/
def NoBuyerInterference (y : Assignment B S → B → S → ℝ) : Prop :=
  ∀ (w w' : Assignment B S) i j, (∀ j', w i j' = w' i j') → y w i j = y w' i j

/-- **Assumption 2.3** (no interference for sellers): [the outcome of `(i, j)` depends only on
seller `j`'s column](goal), for [potential outcomes `y`](hyp:y). -/
def NoSellerInterference (y : Assignment B S → B → S → ℝ) : Prop :=
  ∀ (w w' : Assignment B S) i j, (∀ i', w i' j = w' i' j) → y w i j = y w' i j

/-- **Assumption 2.4** (local interference): [the outcome of `(i, j)` depends only on `w_ij`, the
number of treated sellers of buyer `i` and the number of treated buyers of seller `j`](goal), for
[potential outcomes `y`](hyp:y). -/
def LocalInterference (y : Assignment B S → B → S → ℝ) : Prop :=
  ∀ (w w' : Assignment B S) i j, w i j = w' i j → rowCount w i = rowCount w' i →
    colCount w j = colCount w' j → y w i j = y w' i j

/-- [Strong no-interference implies local interference](goal) for [any `y`](hyp:h). -/
theorem localInterference_of_strong {y : Assignment B S → B → S → ℝ}
    (h : StrongNoInterference y) : LocalInterference y :=
  fun w w' i j hij _ _ => h w w' i j hij

/-! ### The simple multiple randomization design -/

/-- The [conjunctive SMRD assignment](goal) eq. (5): pair `(i, j)` is treated when [buyer `i`
and seller `j` are both selected](hyp:wb,ws). -/
def conj (wb : B → Bool) (ws : S → Bool) : Assignment B S := fun i j => wb i && ws j

/-- The four [assignment types](goal) of eq. (7). -/
inductive Ty
  /-- Homogeneous control: buyer and seller both unselected. -/
  | cc
  /-- Inhomogeneous buyer control: buyer selected, seller not. -/
  | ib
  /-- Inhomogeneous seller control: seller selected, buyer not. -/
  | is
  /-- Treated: buyer and seller both selected. -/
  | tt
  deriving DecidableEq

namespace Ty

/-- The [four types form a finite type](goal). -/
instance : Fintype Ty where
  elems := {cc, ib, is, tt}
  complete := fun x => by cases x <;> simp

/-- [Whether type `γ` has a selected buyer](goal) (`ib` and `tt`). -/
def b : Ty → Bool
  | cc => false
  | ib => true
  | is => false
  | tt => true

/-- [Whether type `γ` has a selected seller](goal) (`is` and `tt`). -/
def s : Ty → Bool
  | cc => false
  | ib => false
  | is => true
  | tt => true

/-- The [type with buyer side `x` and seller side `y`](goal). -/
def ofSides : Bool → Bool → Ty
  | false, false => cc
  | true, false => ib
  | false, true => is
  | true, true => tt

@[simp] lemma b_ofSides (x y : Bool) : (ofSides x y).b = x := by cases x <;> cases y <;> rfl
@[simp] lemma s_ofSides (x y : Bool) : (ofSides x y).s = y := by cases x <;> cases y <;> rfl
@[simp] lemma ofSides_b_s (γ : Ty) : ofSides γ.b γ.s = γ := by cases γ <;> rfl

/-- [A type is determined by its two sides](goal). -/
lemma ext_sides {γ γ' : Ty} (hb : γ.b = γ'.b) (hs : γ.s = γ'.s) : γ = γ' := by
  rw [← ofSides_b_s γ, ← ofSides_b_s γ', hb, hs]

/-- [A sum over the four types is `f cc + f ib + f is + f tt`](goal), for [any
`f`](hyp:f). -/
lemma sum_eq {M : Type*} [AddCommMonoid M] (f : Ty → M) :
    ∑ γ, f γ = f cc + f ib + f is + f tt := by
  rw [show (Finset.univ : Finset Ty) = {cc, ib, is, tt} from rfl]
  simp [Finset.sum_insert, add_assoc]

end Ty

/-- The [type of pair `(i, j)`](goal) under [buyer and seller selections `wb`, `ws`](hyp:wb,ws). -/
def tyOf (wb : B → Bool) (ws : S → Bool) (i : B) (j : S) : Ty := Ty.ofSides (wb i) (ws j)

/-- [A pair is treated exactly when its type is `tt`](goal), for [any selections](hyp:wb,ws). -/
lemma conj_eq_true_iff (wb : B → Bool) (ws : S → Bool) (i : B) (j : S) :
    conj wb ws i j = true ↔ tyOf wb ws i j = Ty.tt := by
  unfold conj tyOf
  cases wb i <;> cases ws j <;> decide

/-- [The number of selected sellers](goal) of [a selection `ws`](hyp:ws). -/
def selCount {U : Type*} [Fintype U] (z : U → Bool) : ℕ := (univ.filter fun u => z u = true).card

variable [DecidableEq B] [DecidableEq S]

/-- [Buyer `i` has `J_T` treated sellers if selected and none otherwise](goal), under [the
conjunctive assignment](hyp:wb,ws). -/
lemma rowCount_conj (wb : B → Bool) (ws : S → Bool) (i : B) :
    rowCount (conj wb ws) i = if wb i then selCount ws else 0 := by
  unfold rowCount conj selCount
  cases wb i <;> simp

/-- [Seller `j` has `I_T` treated buyers if selected and none otherwise](goal), under [the
conjunctive assignment](hyp:wb,ws). -/
lemma colCount_conj (wb : B → Bool) (ws : S → Bool) (j : S) :
    colCount (conj wb ws) j = if ws j then selCount wb else 0 := by
  unfold colCount conj selCount
  cases ws j <;> simp

/-- **Lemma 3.5.** Under [local interference](hyp:hLI), two assignments of [the same SMRD (the same
numbers of selected buyers and sellers)](hyp:hb,hs) that [give pair `(i, j)` the same
type](hyp:hty) [give it the same outcome](goal). -/
theorem outcome_eq_of_tyOf_eq {y : Assignment B S → B → S → ℝ} (hLI : LocalInterference y)
    {wb wb' : B → Bool} {ws ws' : S → Bool} (hb : selCount wb = selCount wb')
    (hs : selCount ws = selCount ws') {i : B} {j : S}
    (hty : tyOf wb ws i j = tyOf wb' ws' i j) :
    y (conj wb ws) i j = y (conj wb' ws') i j := by
  have hbi : wb i = wb' i := by
    have := congrArg Ty.b hty; simpa [tyOf] using this
  have hsj : ws j = ws' j := by
    have := congrArg Ty.s hty; simpa [tyOf] using this
  refine hLI _ _ i j ?_ ?_ ?_
  · simp [conj, hbi, hsj]
  · rw [rowCount_conj, rowCount_conj, hbi, hs]
  · rw [colCount_conj, colCount_conj, hsj, hb]

/-- The [type-indexed potential outcomes](goal) `y_ij(γ)` of §4, read off [`y`](hyp:y) at any
assignment of [the SMRD with `I_T` selected buyers and `J_T` selected sellers](hyp:IT,JT) that gives
`(i, j)` type `γ` (and `0` if there is none). -/
noncomputable def typeOutcomes (y : Assignment B S → B → S → ℝ) (IT JT : ℕ) (γ : Ty) (i : B)
    (j : S) : ℝ := by
  classical
  exact if h : ∃ p : (B → Bool) × (S → Bool),
      selCount p.1 = IT ∧ selCount p.2 = JT ∧ tyOf p.1 p.2 i j = γ
    then y (conj h.choose.1 h.choose.2) i j else 0

/-- Under [local interference](hyp:hLI), [every outcome of the SMRD is `y_ij(γ_ij)`](goal) for the
type-indexed table `typeOutcomes`, at [any SMRD assignment](hyp:hb,hs). -/
theorem outcome_eq_typeOutcomes {y : Assignment B S → B → S → ℝ} (hLI : LocalInterference y)
    {IT JT : ℕ} {wb : B → Bool} {ws : S → Bool} (hb : selCount wb = IT) (hs : selCount ws = JT)
    (i : B) (j : S) :
    y (conj wb ws) i j = typeOutcomes y IT JT (tyOf wb ws i j) i j := by
  classical
  have hex : ∃ p : (B → Bool) × (S → Bool),
      selCount p.1 = IT ∧ selCount p.2 = JT ∧ tyOf p.1 p.2 i j = tyOf wb ws i j :=
    ⟨(wb, ws), hb, hs, rfl⟩
  unfold typeOutcomes
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact outcome_eq_of_tyOf_eq hLI (hb.trans h1.symm) (hs.trans h2.symm) h3.symm

/-! ### Example 2.5 -/

/-- The [equilibrium revenue of Example 2.5](goal), eq. (2): `y_ij(w) = (m_ij + η w_ij)
(J r^c_i (m̄^c_i + η w̄^c_i) + I r^a_j (m̄^a_j + η w̄^a_j))`, for [compatibilities `m`, incentive
`η` and contract shares `rc`, `ra`](hyp:m,η,rc,ra), with `w̄` the row and column treated
fractions. -/
noncomputable def example25Revenue (m : B → S → ℝ) (η : ℝ) (rc : B → ℝ) (ra : S → ℝ)
    (w : Assignment B S) (i : B) (j : S) : ℝ :=
  (m i j + η * (if w i j then 1 else 0)) *
    ((Fintype.card S : ℝ) * rc i *
        ((∑ j', m i j') / Fintype.card S + η * (rowCount w i : ℝ) / Fintype.card S) +
      (Fintype.card B : ℝ) * ra j *
        ((∑ i', m i' j) / Fintype.card B + η * (colCount w j : ℝ) / Fintype.card B))

/-- **Example 2.5.** [The equilibrium revenue `y_ij` satisfies local interference](goal), for
[any primitives](hyp:m,η,rc,ra). `example_2_5_profit_localInterference` is the profit. -/
theorem example_2_5_localInterference (m : B → S → ℝ) (η : ℝ) (rc : B → ℝ) (ra : S → ℝ) :
    LocalInterference (example25Revenue m η rc ra) := by
  intro w w' i j h1 h2 h3
  simp only [example25Revenue, h1, h2, h3]

/-- The [equilibrium profit of Example 2.5](goal), eq. (2): `π_ij(w) = {(1 − r^c_i − r^a_j) m_ij −
(r^c_i + r^a_j) η w_ij} (J r^c_i (m̄^c_i + η w̄^c_i) + I r^a_j (m̄^a_j + η w̄^a_j))`, for
[compatibilities `m`, incentive `η` and contract shares `rc`, `ra`](hyp:m,η,rc,ra). -/
noncomputable def example25Profit (m : B → S → ℝ) (η : ℝ) (rc : B → ℝ) (ra : S → ℝ)
    (w : Assignment B S) (i : B) (j : S) : ℝ :=
  ((1 - rc i - ra j) * m i j - (rc i + ra j) * η * (if w i j then 1 else 0)) *
    ((Fintype.card S : ℝ) * rc i *
        ((∑ j', m i j') / Fintype.card S + η * (rowCount w i : ℝ) / Fintype.card S) +
      (Fintype.card B : ℝ) * ra j *
        ((∑ i', m i' j) / Fintype.card B + η * (colCount w j : ℝ) / Fintype.card B))

/-- **Example 2.5.** [The equilibrium profit `π_ij` satisfies local interference](goal), for
[any primitives](hyp:m,η,rc,ra). -/
theorem example_2_5_profit_localInterference (m : B → S → ℝ) (η : ℝ) (rc : B → ℝ) (ra : S → ℝ) :
    LocalInterference (example25Profit m η rc ra) := by
  intro w w' i j h1 h2 h3
  simp only [example25Profit, h1, h2, h3]

end ExperimentLib.MasoeroEtAl
