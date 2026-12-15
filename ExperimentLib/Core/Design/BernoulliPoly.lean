/-
Bernoulli expectations as polynomials in the treatment probabilities (paper-independent; used by
M22).

`bernPoly π f = ∑_z (∏ᵢ wᵢ(zᵢ)) f(z)`, with `wᵢ(true) = πᵢ` and `wᵢ(false) = 1 − πᵢ`, is the
Bernoulli(`π`) expectation of `f`, defined for every real `π` so that it can be differentiated.
On `[0, 1]ⁿ` it is Causalean's `bernoulliDesign` expectation (`bernPoly_eq_E`). It is affine in
each coordinate (`bernPoly_update`), with slope `margEffect π f k`, the expected change in `f`
from switching unit `k` from control to treatment. Derivatives: in one coordinate
(`hasDerivAt_bernPoly_update`) and along the diagonal `π = t·1` (`hasDerivAt_bernPoly_const`,
by the product rule).
-/
module

public import Causalean.Experimentation.DesignBased.Designs.Bernoulli
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [weight of one coin outcome](goal): [the treatment probability](hyp:t) if [the outcome
is treatment](hyp:b), one minus it otherwise. -/
def coinW (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

/-- The [Bernoulli expectation](goal) of [a function of the assignment](hyp:f) under
[unit treatment probabilities](hyp:π), as a polynomial in `π` (any real `π`). -/
noncomputable def bernPoly (π : U → ℝ) (f : (U → Bool) → ℝ) : ℝ :=
  ∑ z, (∏ i, coinW (π i) (z i)) * f z

/-- The [expected change in `f`](goal) under Bernoulli(`π`) from switching [unit `k`](hyp:k)
from control to treatment, every other unit keeping its random assignment. -/
noncomputable def margEffect (π : U → ℝ) (f : (U → Bool) → ℝ) (k : U) : ℝ :=
  bernPoly π (fun z => f (Function.update z k true))
    - bernPoly π (fun z => f (Function.update z k false))

/-- On `[0, 1]ⁿ`, `bernPoly` is the expectation under Causalean's Bernoulli design. -/
theorem bernPoly_eq_E (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (f : (U → Bool) → ℝ) : bernPoly π f = (bernoulliDesign π hp0 hp1).E f := by
  unfold bernPoly FiniteDesign.E
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold coinW
  cases z i <;> rfl

/-- On `[0, 1]ⁿ`, `margEffect` is the design expectation of the switch effect. -/
theorem margEffect_eq_E (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (f : (U → Bool) → ℝ) (k : U) :
    margEffect π f k = (bernoulliDesign π hp0 hp1).E
      (fun z => f (Function.update z k true) - f (Function.update z k false)) := by
  rw [margEffect, bernPoly_eq_E π hp0 hp1, bernPoly_eq_E π hp0 hp1, FiniteDesign.E_sub]

section Core

/-- Flipping one coordinate. -/
def flipAt (k : U) (z : U → Bool) : U → Bool := Function.update z k (!z k)

omit [Fintype U] in
lemma flipAt_involutive (k : U) : Function.Involutive (flipAt k) := by
  intro z
  funext i
  by_cases h : i = k
  · subst h; simp [flipAt]
  · simp [flipAt, Function.update_of_ne h]

omit [Fintype U] in
lemma flipAt_self (k : U) (z : U → Bool) : flipAt k z k = !z k := by simp [flipAt]

omit [Fintype U] in
lemma flipAt_of_ne {k i : U} (h : i ≠ k) (z : U → Bool) : flipAt k z i = z i := by
  simp [flipAt, Function.update_of_ne h]

omit [Fintype U] in
lemma update_flipAt (k : U) (b : Bool) (z : U → Bool) :
    Function.update (flipAt k z) k b = Function.update z k b := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [Function.update_of_ne h, flipAt_of_ne h]

lemma prod_erase_flipAt (π : U → ℝ) (k : U) (z : U → Bool) :
    ∏ i ∈ univ.erase k, coinW (π i) (flipAt k z i) = ∏ i ∈ univ.erase k, coinW (π i) (z i) :=
  Finset.prod_congr rfl fun i hi => by rw [flipAt_of_ne (Finset.ne_of_mem_erase hi)]

/-- **Core identity.** Summing the weight of the other coordinates against `f` on the slice
`z k = b` gives the Bernoulli expectation of `f` with unit `k` set to `b` (any real `π`). -/
theorem sum_prod_erase_ite (π : U → ℝ) (k : U) (b : Bool) (f : (U → Bool) → ℝ) :
    ∑ z, (∏ i ∈ univ.erase k, coinW (π i) (z i)) * (if z k = b then f z else 0)
      = bernPoly π (fun z => f (Function.update z k b)) := by
  set P : (U → Bool) → ℝ := fun z => ∏ i ∈ univ.erase k, coinW (π i) (z i) with hP
  set h : (U → Bool) → ℝ := fun z => f (Function.update z k b) with hh
  have hPf : ∀ z, P (flipAt k z) = P z := prod_erase_flipAt π k
  have hhf : ∀ z, h (flipAt k z) = h z := fun z => by simp only [hh, update_flipAt]
  -- the off-slice sum equals the on-slice sum, by flipping coordinate `k`
  have hflip : ∑ z, (if z k = b then 0 else P z * h z)
      = ∑ z, (if z k = b then P z * h z else 0) := by
    rw [← Equiv.sum_comp (flipAt_involutive k).toPerm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Function.Involutive.coe_toPerm, flipAt_self, hPf, hhf]
    cases hz : z k <;> cases b <;> simp
  have hL : ∑ z, P z * (if z k = b then f z else 0) = ∑ z, (if z k = b then P z * h z else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z k = b
    · have : Function.update z k b = z := by rw [← hz]; exact Function.update_eq_self k z
      simp [hz, hh, this]
    · simp [hz]
  rw [hL, bernPoly]
  have hsplit : ∀ z, (∏ i, coinW (π i) (z i)) * h z
      = coinW (π k) b * (if z k = b then P z * h z else 0)
        + coinW (π k) (!b) * (if z k = b then 0 else P z * h z) := by
    intro z
    rw [← Finset.mul_prod_erase univ (fun i => coinW (π i) (z i)) (Finset.mem_univ k)]
    by_cases hz : z k = b
    · simp [hz, hP]; ring
    · have : z k = !b := by cases b <;> cases hzk : z k <;> simp_all
      simp [this, hP]; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hflip]
  rw [← add_mul]
  have : coinW (π k) b + coinW (π k) (!b) = 1 := by cases b <;> simp [coinW]
  rw [this, one_mul]

/-- `bernPoly` is affine in each coordinate. -/
theorem bernPoly_update (π : U → ℝ) (k : U) (t : ℝ) (f : (U → Bool) → ℝ) :
    bernPoly (Function.update π k t) f
      = t * bernPoly π (fun z => f (Function.update z k true))
        + (1 - t) * bernPoly π (fun z => f (Function.update z k false)) := by
  rw [← sum_prod_erase_ite π k true, ← sum_prod_erase_ite π k false, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, bernPoly]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_prod_erase univ (fun i => coinW (Function.update π k t i) (z i))
    (Finset.mem_univ k)]
  have hrest : ∏ i ∈ univ.erase k, coinW (Function.update π k t i) (z i)
      = ∏ i ∈ univ.erase k, coinW (π i) (z i) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self, hrest]
  cases z k <;> simp [coinW] <;> ring

/-- The partial derivative of `bernPoly` in coordinate `k` is `margEffect`, at every point. -/
theorem hasDerivAt_bernPoly_update (π : U → ℝ) (k : U) (f : (U → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun t => bernPoly (Function.update π k t) f) (margEffect π f k) s := by
  have hfun : (fun t => bernPoly (Function.update π k t) f)
      = fun t => t * bernPoly π (fun z => f (Function.update z k true))
        + (1 - t) * bernPoly π (fun z => f (Function.update z k false)) :=
    funext fun t => bernPoly_update π k t f
  rw [hfun]
  have h := ((hasDerivAt_id' s).mul_const
      (bernPoly π (fun z => f (Function.update z k true)))).add
    (((hasDerivAt_id' s).const_sub (1 : ℝ)).mul_const
      (bernPoly π (fun z => f (Function.update z k false))))
  have hv : margEffect π f k = 1 * bernPoly π (fun z => f (Function.update z k true))
      + -1 * bernPoly π (fun z => f (Function.update z k false)) := by
    unfold margEffect; ring
  rw [hv]
  exact h

/-- **Diagonal derivative.** Along `π = t·1`, the derivative of `bernPoly` is the sum of the
`margEffect`s (the sum of the partial derivatives), by the product rule. -/
theorem hasDerivAt_bernPoly_const (f : (U → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => bernPoly (fun _ : U => s) f)
      (∑ k, margEffect (fun _ : U => t) f k) t := by
  have hcoin : ∀ b : Bool, HasDerivAt (fun s => coinW s b) (if b then 1 else -1) t := by
    intro b
    cases b
    · simpa [coinW] using (hasDerivAt_id' t).const_sub (1 : ℝ)
    · simpa [coinW] using hasDerivAt_id' t
  have hz : ∀ z : U → Bool, HasDerivAt (fun s => (∏ i, coinW s (z i)) * f z)
      ((∑ k, (∏ j ∈ univ.erase k, coinW t (z j)) • (if z k then (1 : ℝ) else -1)) * f z) t :=
    fun z => (HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => coinW s (z i))
      (fun i _ => hcoin (z i))).mul_const (f z)
  have hsum := HasDerivAt.fun_sum (u := univ) (fun z _ => hz z)
  have hval : (∑ z, (∑ k, (∏ j ∈ univ.erase k, coinW t (z j)) •
      (if z k then (1 : ℝ) else -1)) * f z) = ∑ k, margEffect (fun _ : U => t) f k := by
    simp only [margEffect, ← sum_prod_erase_ite (fun _ : U => t), ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
    cases z k <;> simp
  rw [← hval]
  exact hsum

end Core

end ExperimentLib
