/-
Spatial treatments (paper-independent; used by M37).

Individuals `i : I` live at fixed locations; treatments are placed at candidate locations
`s : C`. An assignment `z : C → Bool` is the realized treatment set `S = {s : z s = true}`, and
potential outcomes `Y i z` are indexed by the whole set (Pollmann's `Yᵢ(S)`), so interference
between locations is unrestricted. Estimands and estimators take weights `w i s` (for one target
distance `d`, left implicit) and a distance `dist s i` from location `s` to individual `i`; any real
function is allowed, so asymmetric distances such as travel times are covered.

* Set operations: `singleLoc s` (`{s}`) and `noLoc` (`∅`); `Function.update z s false` is
  `S ∖ {s}`. Effects: `locEffect Y i s z` (`τᵢ(s ∣ S) = Yᵢ(S ∪ {s}) − Yᵢ(S ∖ {s})`) and
  `singleEffect Y i s` (`τᵢ(s) = Yᵢ({s}) − Yᵢ(∅)`).
* Design quantities for any design: `candProb D s = Pr(s ∈ S)`, `candOdds D s = π_s/(1 − π_s)`.
* Locality: `NoEffectBeyond dist d0 Y` (a location farther than `d0` from `i` never moves `Yᵢ`),
  the restriction `restrictNear` of an assignment to the locations within `d0`, and
  `eq_restrictNear_of_noEffectBeyond` (`Yᵢ(S) = Yᵢ(S ∩ Bᵢ)`). Both rest on the finite-set
  induction `eq_clearSet_of_forall_remove`.
* Independent assignment (Causalean's `bernoulliDesign`): `candProb_bernoulli`, the slice
  identity `bernoulli_E_ite` (`E[1(z_s = b) f(z)] = Pr(z_s = b) · E[f(z with s set to b)]`) and
  its consequence `bernoulli_remove_swap`, the step
  `E[Yᵢ(S ∖ {s}) ∣ s ∈ S] = E[Yᵢ(S) ∣ s ∉ S]` written without division; `bernoulli_p_pos` and
  `bernoulli_Pr_pos_of_mem` (an event containing one assignment has positive probability when
  every `π_s ∈ (0, 1)`).
-/
module

public import Causalean.Experimentation.DesignBased.Designs.BernoulliMoments
public import ExperimentLib.Core.Design.BernoulliPoly
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Spatial

variable {C I : Type*} [Fintype C] [DecidableEq C]

/-! ### Sets of locations and effects -/


/-- The [assignment that realizes only location `s`](goal): `S = {s}`, for [a location](hyp:s). -/
def singleLoc (s : C) : C → Bool := fun t => decide (t = s)

/-- The [empty assignment](goal) `S = ∅`. -/
def noLoc : C → Bool := fun _ => false

omit [Fintype C] in
@[simp] lemma singleLoc_self (s : C) : singleLoc s s = true := by simp [singleLoc]

omit [Fintype C] in
@[simp] lemma singleLoc_of_ne {s t : C} (h : t ≠ s) : singleLoc s t = false := by
  simp [singleLoc, h]

/-- The [marginal effect of location `s` on individual `i`](goal) `τᵢ(s ∣ S) = Yᵢ(S ∪ {s}) −
Yᵢ(S ∖ {s})` with [background assignment `z`](hyp:z), for [potential outcomes](hyp:Y). -/
def locEffect (Y : I → (C → Bool) → ℝ) (i : I) (s : C) (z : C → Bool) : ℝ :=
  Y i (Function.update z s true) - Y i (Function.update z s false)

/-- The [effect of location `s` alone on individual `i`](goal) `τᵢ(s) = Yᵢ({s}) − Yᵢ(∅)`, for
[potential outcomes](hyp:Y). -/
def singleEffect (Y : I → (C → Bool) → ℝ) (i : I) (s : C) : ℝ :=
  Y i (singleLoc s) - Y i noLoc

/-! ### Design quantities -/

/-- The [probability that location `s` is realized](goal), `π_s = Pr(s ∈ S)`, under [a
design](hyp:D). -/
noncomputable def candProb (D : FiniteDesign (C → Bool)) (s : C) : ℝ :=
  D.Pr (fun z => z s = true)

/-- The [odds of location `s` being realized](goal), `π_s/(1 − π_s)`, under [a design](hyp:D). -/
noncomputable def candOdds (D : FiniteDesign (C → Bool)) (s : C) : ℝ :=
  candProb D s / (1 - candProb D s)

lemma candProb_nonneg (D : FiniteDesign (C → Bool)) (s : C) : 0 ≤ candProb D s :=
  D.Pr_nonneg _

lemma candProb_le_one (D : FiniteDesign (C → Bool)) (s : C) : candProb D s ≤ 1 :=
  D.Pr_le_one _

lemma candOdds_nonneg (D : FiniteDesign (C → Bool)) (s : C) : 0 ≤ candOdds D s :=
  div_nonneg (candProb_nonneg D s) (sub_nonneg.mpr (candProb_le_one D s))

/-- Under any design, `E[1(s ∈ S) · c] = π_s c`. -/
lemma E_ite_const (D : FiniteDesign (C → Bool)) (s : C) (c : ℝ) :
    D.E (fun z => if z s = true then c else 0) = candProb D s * c := by
  rw [show (fun z : C → Bool => if z s = true then c else 0)
      = fun z => c * FiniteDesign.ind (fun z : C → Bool => z s = true) z from
    funext fun z => by unfold FiniteDesign.ind; split_ifs <;> simp]
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_ind, candProb, mul_comm]

/-! ### Locality -/

/-- **No effect beyond `d0`** (Pollmann's Assumption 3(a)): for [a distance](hyp:dist), [a
cutoff](hyp:d0) and [potential outcomes](hyp:Y), [removing a realized location farther than `d0`
from `i` never changes `Yᵢ`](goal). -/
def NoEffectBeyond (dist : C → I → ℝ) (d0 : ℝ) (Y : I → (C → Bool) → ℝ) : Prop :=
  ∀ i z s, z s = true → d0 < dist s i → Y i z = Y i (Function.update z s false)

/-- The [restriction of the assignment `z` to the locations within `d0` of `i`](goal) (Pollmann's
approximate exposure `Mᵢ`), for [a distance](hyp:dist) and [a cutoff](hyp:d0); farther locations
are set to "not realized". -/
noncomputable def restrictNear (dist : C → I → ℝ) (d0 : ℝ) (i : I) (z : C → Bool) : C → Bool :=
  fun s => if dist s i ≤ d0 then z s else false

/-- The [assignment `z` with every location of `F` removed](goal), for [a set of
locations](hyp:F). -/
def clearSet (F : Finset C) (z : C → Bool) : C → Bool := fun s => if s ∈ F then false else z s

omit [Fintype C] in
lemma clearSet_insert (F : Finset C) (t : C) (z : C → Bool) :
    clearSet (insert t F) z = Function.update (clearSet F z) t false := by
  funext s
  by_cases h : s = t
  · subst h; simp [clearSet]
  · simp [clearSet, h]

omit [Fintype C] in
/-- **Removal induction.** If [removing any realized location of `F` leaves `g`
unchanged](hyp:h), then [`g` is unchanged by removing all of `F` at once](goal). -/
theorem eq_clearSet_of_forall_remove (F : Finset C) (g : (C → Bool) → ℝ)
    (h : ∀ z s, s ∈ F → z s = true → g z = g (Function.update z s false)) (z : C → Bool) :
    g z = g (clearSet F z) := by
  have hall : ∀ z s, s ∈ F → g z = g (Function.update z s false) := by
    intro z s hs
    by_cases hz : z s = true
    · exact h z s hs hz
    · have hf : z s = false := by simpa using hz
      have : Function.update z s false = z := by
        rw [Function.update_eq_self_iff, hf]
      rw [this]
  have key : ∀ T : Finset C, T ⊆ F → g z = g (clearSet T z) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : clearSet (∅ : Finset C) z = z := funext fun s => by simp [clearSet]
      rw [this]
    | insert t T _ ih =>
      intro hT
      rw [clearSet_insert, ← hall _ t (hT (Finset.mem_insert_self t T))]
      exact ih (fun x hx => hT (Finset.mem_insert_of_mem hx))
  exact key F subset_rfl

/-- Under [no effect beyond `d0`](hyp:h), [`Yᵢ(S) = Yᵢ(S ∩ Bᵢ)`](goal) with `Bᵢ` the locations
within `d0` of `i`: the restriction `restrictNear` is a properly specified exposure mapping. -/
theorem eq_restrictNear_of_noEffectBeyond {dist : C → I → ℝ} {d0 : ℝ} {Y : I → (C → Bool) → ℝ}
    (h : NoEffectBeyond dist d0 Y) (i : I) (z : C → Bool) :
    Y i z = Y i (restrictNear dist d0 i z) := by
  have hc := eq_clearSet_of_forall_remove (univ.filter fun s => d0 < dist s i) (Y i)
    (fun z s hs hz => h i z s hz (Finset.mem_filter.mp hs).2) z
  rw [hc]
  congr 1
  funext s
  simp only [clearSet, restrictNear, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hs : d0 < dist s i
  · simp [hs, not_le.mpr hs]
  · simp [hs, le_of_not_gt hs]

/-! ### Independent assignment -/

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s ≤ 1)

/-- **Slice identity.** Under independent assignment, [`E[1(z_s = b) f(z)] = Pr(z_s = b) ·
E[f(z with s set to b)]`](goal), for [a location](hyp:s), [a status](hyp:b) and [a statistic of
the assignment](hyp:f). -/
theorem bernoulli_E_ite (s : C) (b : Bool) (f : (C → Bool) → ℝ) :
    (bernoulliDesign π hp0 hp1).E (fun z => if z s = b then f z else 0)
      = coinW (π s) b * (bernoulliDesign π hp0 hp1).E (fun z => f (Function.update z s b)) := by
  rw [← bernPoly_eq_E π hp0 hp1, ← bernPoly_eq_E π hp0 hp1, ← sum_prod_erase_ite π s b f]
  unfold bernPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_prod_erase univ (fun i => coinW (π i) (z i)) (Finset.mem_univ s)]
  by_cases hz : z s = b
  · simp only [hz, if_true]; ring
  · simp [hz]

/-- Under independent assignment, [the expectation of a product of one-location factors is the
product of their expectations](goal), `E[∏_s g_s(z_s)] = ∏_s (π_s g_s(1) + (1 − π_s) g_s(0))`, for
[factors](hyp:g). -/
theorem bernoulli_E_prod (g : C → Bool → ℝ) :
    (bernoulliDesign π hp0 hp1).E (fun z => ∏ t, g t (z t))
      = ∏ t, (π t * g t true + (1 - π t) * g t false) :=
  bernoulliDesign_E_prod π hp0 hp1 g

/-- Under independent assignment, [`Pr(s ∈ S) = π_s`](goal). -/
theorem candProb_bernoulli (s : C) : candProb (bernoulliDesign π hp0 hp1) s = π s := by
  unfold candProb FiniteDesign.Pr FiniteDesign.ind
  rw [bernoulli_E_ite π hp0 hp1 s true (fun _ => 1)]
  simp [coinW]

/-- **The independence step of Theorem 1.** Under independent assignment, [`(1 − π_s) ·
E[1(s ∈ S) f(S ∖ {s})] = π_s · E[1(s ∉ S) f(S)]`](goal) for [any statistic `f`](hyp:f): with
`π_s ∈ (0, 1)` this is `E[f(S ∖ {s}) ∣ s ∈ S] = E[f(S) ∣ s ∉ S]`. -/
theorem bernoulli_remove_swap (s : C) (f : (C → Bool) → ℝ) :
    (1 - π s) * (bernoulliDesign π hp0 hp1).E
        (fun z => if z s = true then f (Function.update z s false) else 0)
      = π s * (bernoulliDesign π hp0 hp1).E (fun z => if z s = false then f z else 0) := by
  rw [bernoulli_E_ite π hp0 hp1 s true, bernoulli_E_ite π hp0 hp1 s false]
  simp only [Function.update_idem, coinW, if_true, Bool.false_eq_true, if_false]
  ring

/-- Under independent assignment with [every `π_s ∈ (0, 1)`](hyp:hpos,hlt), [every assignment has
positive probability](goal): the design has full support. -/
theorem bernoulli_p_pos (hpos : ∀ s, 0 < π s) (hlt : ∀ s, π s < 1) (z : C → Bool) :
    0 < (bernoulliDesign π hp0 hp1).p z := by
  change 0 < ∏ s, (coinDesign (π s) (hp0 s) (hp1 s)).p (z s)
  refine Finset.prod_pos fun s _ => ?_
  cases z s
  · exact sub_pos.mpr (hlt s)
  · exact hpos s

/-- Under [any design](hyp:D), [an event has at least the probability of each assignment in
it](goal). -/
lemma p_le_Pr (D : FiniteDesign (C → Bool)) (A : (C → Bool) → Prop) [DecidablePred A]
    (z0 : C → Bool) (h : A z0) : D.p z0 ≤ D.Pr A := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  have hle := Finset.single_le_sum (f := fun z => D.p z * (if A z then (1 : ℝ) else 0))
    (fun z _ => mul_nonneg (D.p_nonneg z) (by split_ifs <;> norm_num)) (Finset.mem_univ z0)
  simpa [h] using hle

/-- Under independent assignment with [every `π_s ∈ (0, 1)`](hyp:hpos,hlt), [an event containing
some assignment has positive probability](goal). -/
theorem bernoulli_Pr_pos_of_mem (hpos : ∀ s, 0 < π s) (hlt : ∀ s, π s < 1)
    (A : (C → Bool) → Prop) [DecidablePred A] (z0 : C → Bool) (h : A z0) :
    0 < (bernoulliDesign π hp0 hp1).Pr A :=
  lt_of_lt_of_le (bernoulli_p_pos π hp0 hp1 hpos hlt z0) (p_le_Pr _ A z0 h)

end Spatial
end ExperimentLib
