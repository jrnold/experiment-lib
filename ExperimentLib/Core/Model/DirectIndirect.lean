/-
Average direct, indirect and overall effects under interference, for any design
(paper-independent; used by M22).

Potential outcomes `y j z` are indexed by the full assignment `z : U → Bool`, as in Causalean's
`UnknownInterference` layer (Sävje, Aronow & Hudgens 2021).

* `pairEffect y i j z`: the effect of unit `i`'s treatment on unit `j`'s outcome, every other unit
  held at `z` (`Y_j(w_i = 1; z_{-i}) − Y_j(w_i = 0; z_{-i})`).
* `ade D y`, `aie D y`, `aoe D y`: the design averages `(1/n) ∑ᵢ E[pairEffect i i]`,
  `(1/n) ∑ᵢ ∑_{j ≠ i} E[pairEffect i j]` and `(1/n) ∑ᵢ ∑ⱼ E[pairEffect i j]`;
  `aoe_eq_ade_add_aie`. The ADE is Causalean's `EATE` (`ade_eq_EATE`).
* `aieCross D y clus`: the part of the AIE between units in different clusters.
* No interference: `aie_eq_zero_of_noInterference`, `ade_sutva`.
* The linear model `linB` (M12): `pairEffect_linB` (`= B j i`), `ade_linB`, `aie_linB`,
  `aoe_linB` (`= gate`), `aieCross_linB` (`= cutMass / n`).
* Horvitz–Thompson building blocks under Bernoulli designs: `htPair` and `E_htPair` (from
  Causalean's `E_htSummand`), `E_ind_mul_bernoulli`.
-/
module

public import ExperimentLib.Results.LinearInterference
public import ExperimentLib.Core.Design.BernoulliPoly
public import Causalean.Experimentation.UnknownInterference.Unbiased

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [effect of unit `i`'s treatment on unit `j`'s outcome](goal), for [potential
outcomes](hyp:y), with every other unit held at [the assignment `z`](hyp:z). -/
def pairEffect (y : U → (U → Bool) → ℝ) (i j : U) (z : U → Bool) : ℝ :=
  y j (Function.update z i true) - y j (Function.update z i false)

/-- The [average direct effect](goal) `(1/n) ∑ᵢ E[Yᵢ(wᵢ = 1; W₋ᵢ) − Yᵢ(wᵢ = 0; W₋ᵢ)]` under
[a design](hyp:D). -/
noncomputable def ade (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, D.E (pairEffect y i i)

/-- The [average indirect effect](goal) `(1/n) ∑ᵢ ∑_{j ≠ i} E[Yⱼ(wᵢ = 1; W₋ᵢ) − Yⱼ(wᵢ = 0; W₋ᵢ)]`
under [a design](hyp:D): the average over units `i` of the total effect of `i`'s treatment on
everyone else. -/
noncomputable def aie (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ univ.erase i, D.E (pairEffect y i j)

/-- The [average overall effect](goal) `(1/n) ∑ᵢ ∑ⱼ E[Yⱼ(wᵢ = 1; W₋ᵢ) − Yⱼ(wᵢ = 0; W₋ᵢ)]`. -/
noncomputable def aoe (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, D.E (pairEffect y i j)

/-- The [cross-cluster part of the average indirect effect](goal): only pairs `i → j` with `i`
and `j` in different clusters of [a clustering](hyp:clus). -/
noncomputable def aieCross {C : Type*} [DecidableEq C] (D : FiniteDesign (U → Bool))
    (y : U → (U → Bool) → ℝ) (clus : U → C) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, if clus i = clus j then 0 else D.E (pairEffect y i j)

/-- [No interference](goal): no unit's treatment affects another unit's outcome. -/
def NoInterference (y : U → (U → Bool) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ z, pairEffect y i j z = 0

variable (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)

/-- `AOE = ADE + AIE` (the paper's Definition 3, as an identity). -/
theorem aoe_eq_ade_add_aie : aoe D y = ade D y + aie D y := by
  unfold aoe ade aie
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.add_sum_erase _ (fun j => D.E (pairEffect y i j)) (Finset.mem_univ i)).symm

/-- The ADE is Causalean's `EATE` (Sävje, Aronow & Hudgens's expected average treatment
effect), for every design. -/
theorem ade_eq_EATE :
    ade D y = Causalean.Experimentation.UnknownInterference.EATE D y := by
  unfold ade Causalean.Experimentation.UnknownInterference.EATE
    Causalean.Experimentation.UnknownInterference.ACATE
  have h : ∀ z, (∑ i, Causalean.Experimentation.UnknownInterference.tau y i z)
      / (Fintype.card U : ℝ) = (1 / (Fintype.card U : ℝ)) * ∑ i, pairEffect y i i z :=
    fun z => by rw [div_eq_inv_mul, one_div]; rfl
  rw [D.E_congr h, D.E_const_mul, D.E_sum]

/-- Under no interference the AIE is zero, for every design. -/
theorem aie_eq_zero_of_noInterference (h : NoInterference y) : aie D y = 0 := by
  unfold aie
  have : ∀ i, ∑ j ∈ univ.erase i, D.E (pairEffect y i j) = 0 := fun i =>
    Finset.sum_eq_zero fun j hj => by
      rw [D.E_congr (h i j (Finset.ne_of_mem_erase hj).symm), FiniteDesign.E_const]
  simp [this]

/-- [Outcomes without interference](goal): unit `i` has [control and treated
outcomes](hyp:y0,y1). -/
def sutvaOutcome (y0 y1 : U → ℝ) : U → (U → Bool) → ℝ := fun i z => if z i then y1 i else y0 i

omit [Fintype U] in
theorem noInterference_sutva (y0 y1 : U → ℝ) : NoInterference (sutvaOutcome y0 y1) := by
  intro i j hij z
  simp [pairEffect, sutvaOutcome, Function.update_of_ne (Ne.symm hij)]

/-- Without interference the ADE is the usual average treatment effect, for every design. -/
theorem ade_sutva (y0 y1 : U → ℝ) :
    ade D (sutvaOutcome y0 y1) = (1 / (Fintype.card U : ℝ)) * ∑ i, (y1 i - y0 i) := by
  unfold ade
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.E_congr (Y := fun _ => y1 i - y0 i) (fun z => by simp [pairEffect, sutvaOutcome]),
    FiniteDesign.E_const]

/-! ### The linear model `linB` -/

omit [DecidableEq U] in
/-- Swapping the roles in an off-diagonal double sum. -/
lemma sum_sum_erase_swap (g : U → U → ℝ) [DecidableEq U] :
    ∑ i, ∑ j ∈ univ.erase i, g j i = ∑ i, ∑ j ∈ univ.erase i, g i j := by
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- Under `Yⱼ(z) = aⱼ + ∑ₖ Bⱼₖ zₖ`, unit `i`'s effect on unit `j` is `Bⱼᵢ`. -/
theorem pairEffect_linB (a : U → ℝ) (B : U → U → ℝ) (i j : U) (z : U → Bool) :
    pairEffect (linB a B) i j z = B j i := by
  unfold pairEffect linB
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

theorem E_pairEffect_linB (a : U → ℝ) (B : U → U → ℝ) (i j : U) :
    D.E (pairEffect (linB a B) i j) = B j i := by
  rw [D.E_congr (fun z => pairEffect_linB a B i j z), FiniteDesign.E_const]

theorem ade_linB (a : U → ℝ) (B : U → U → ℝ) :
    ade D (linB a B) = (1 / (Fintype.card U : ℝ)) * ∑ i, B i i := by
  unfold ade
  simp only [E_pairEffect_linB]

/-- The AIE under `linB`: the average total effect sent, `(1/n) ∑ᵢ ∑_{j ≠ i} Bⱼᵢ`. -/
theorem aie_linB (a : U → ℝ) (B : U → U → ℝ) :
    aie D (linB a B) = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ univ.erase i, B j i := by
  unfold aie
  simp only [E_pairEffect_linB]

/-- The AIE under `linB`, as the average total effect received, `(1/n) ∑ᵢ ∑_{j ≠ i} Bᵢⱼ`. -/
theorem aie_linB' (a : U → ℝ) (B : U → U → ℝ) :
    aie D (linB a B) = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ univ.erase i, B i j := by
  rw [aie_linB, sum_sum_erase_swap]

/-- Under `linB` the AOE is the global average treatment effect, for every design. -/
theorem aoe_linB (a : U → ℝ) (B : U → U → ℝ) : aoe D (linB a B) = gate (linB a B) := by
  rw [gate_linB]
  unfold aoe
  simp only [E_pairEffect_linB]
  rw [Finset.sum_comm]

/-- Under `linB` the cross-cluster AIE is the cut interference mass over `n`, for every design. -/
theorem aieCross_linB {C : Type*} [DecidableEq C] (a : U → ℝ) (B : U → U → ℝ) (clus : U → C) :
    aieCross D (linB a B) clus = (1 / (Fintype.card U : ℝ)) * cutMass B clus := by
  unfold aieCross cutMass
  simp only [E_pairEffect_linB]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : clus i = clus j
  · simp [h]
  · simp [h, Ne.symm h]

/-! ### Horvitz–Thompson building blocks under Bernoulli designs -/

/-- The [Horvitz–Thompson term](goal) relating [unit `i`'s treatment](hyp:i) to [unit `j`'s
outcome](hyp:j): `Wᵢ Yⱼ/πᵢ − (1 − Wᵢ) Yⱼ/(1 − πᵢ)`. With `j = i` it is Causalean's
`htSummand`. -/
noncomputable def htPair (π : U → ℝ) (y : U → (U → Bool) → ℝ) (i j : U) (z : U → Bool) : ℝ :=
  (if z i then (1 : ℝ) else 0) * y j z / π i - (if z i then (0 : ℝ) else 1) * y j z / (1 - π i)

/-- Under a Bernoulli design with [probabilities strictly inside `(0, 1)`](hyp:hp0',hp1'), the
pair term is unbiased for the pair effect, for every pair (including `i = j`). This is
Causalean's `E_htSummand` applied to the outcome `y j`. -/
theorem E_htPair (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) (i j : U) :
    (bernoulliDesign π hp0 hp1).E (htPair π y i j)
      = (bernoulliDesign π hp0 hp1).E (pairEffect y i j) :=
  Causalean.Experimentation.UnknownInterference.E_htSummand π hp0 hp1 hp0' hp1'
    (fun _ => y j) i

/-- Under a Bernoulli design, `E[1(Wᵢ = b) g(W)] = P(Wᵢ = b) · E[g(W with wᵢ = b)]`: unit `i`'s
coin is independent of the others. -/
theorem E_ind_mul_bernoulli (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) (i : U)
    (b : Bool) (g : (U → Bool) → ℝ) :
    (bernoulliDesign π hp0 hp1).E (fun z => (if z i = b then (1 : ℝ) else 0) * g z)
      = coinW (π i) b * (bernoulliDesign π hp0 hp1).E (fun z => g (Function.update z i b)) := by
  have hpt : ∀ z, (if z i = b then (1 : ℝ) else 0) * g z
      = (if z i = b then (1 : ℝ) else 0) * g (Function.update z i b) := by
    intro z
    by_cases h : z i = b
    · rw [← h, Function.update_eq_self]
    · simp [h]
  rw [FiniteDesign.E_congr _ hpt]
  have hind : (bernoulliDesign π hp0 hp1).E (fun z => if z i = b then (1 : ℝ) else 0)
      = coinW (π i) b := by
    rw [bernoulliDesign_E_eval π hp0 hp1 i (fun c => if c = b then (1 : ℝ) else 0),
      coinDesign_E]
    cases b <;> simp [coinW]
  rw [← hind]
  unfold bernoulliDesign
  refine FiniteDesign.E_prod_block_mul _ {i} _ _ ?_ ?_
  · intro w w' hww
    rw [hww i (Finset.mem_singleton_self i)]
  · intro w w' hww
    congr 1
    funext x
    by_cases hx : x = i
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
      exact hww x (by simpa using hx)

end ExperimentLib
