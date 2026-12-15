/-
Wang & Jetsupphasuk, "Causal Inference in Longitudinal Data under Unknown Interference"
(arXiv:2106.15074v5): the estimands, Proposition 1 for one draw per unit, and Lemma B.1 under
product designs. See `docs/notes/wang-jetsupphasuk-proof-check.md`.

A unit's treatment is one draw from a finite set `α`: `Bool` for `T = 1`, `Fin T → Bool` for a
whole history when units draw their histories independently. Sequential designs with confounder
feedback are in `WangJetsupphasukSeq.lean`; the estimator (stabilized weights, WLS, welfare) in
`Estimation.lean`; the variance results in `WangJetsupphasukHAC.lean`.

* Estimands: `proxAvg` (the map `μ(·; Ω_j(d))`, eq. (3)), `margPO` (`μ_{i;j}(a)`), `amrUnit`
  (`μ_j(a; d)`), `amr` (the AMR, eq. (4)). Bridge to Sävje, Aronow & Hudgens: with `Ω_j = {j}`
  the AMR contrast is Causalean's `EATE` (`amr_self_sub_eq_EATE`); with `Ω_j = U` it is `aoe/N`
  (`amr_univ_sub_eq_aoe`); the IPW contrast at `d = 0` is Causalean's `htEst`
  (`ipwAMR_self_sub_eq_htEst`).
* **Proposition 1** (eq. (7)). For every design, `E[1{A_j = a} Y/π_j(a)] = E[Y | A_j = a]`
  (`E_ipwTerm_eq_condE`). It equals `μ_{i;j}(a) = E[Y_i(a, A_{-j})]` for every outcome schedule
  iff the law of `A_{-j}` given `A_j = a` is its marginal (`ipw_identity_iff`, `OwnIndep`);
  product designs satisfy this (`E_ipwTerm_prod`), so the identity holds (`E_ipwAMR_prod_eq_amr`,
  Bernoulli `E_ipwAMR_bernoulli_eq_amr`). Under complete randomization it fails
  (`ipwAMR_unbiased_fails_complete`: IPW target `0`, AMR `1/2`).
* **Lemma B.1.** Under a product design `E[f(A_i) g(A_j)/(e_i e_j)] = (∑ f)(∑ g)`
  (`E_mul_div_ownProb_prod`, `E_div_prop_prod`). Assumption 1 does not imply it: with constant
  outcomes Assumption 1 holds for every design, and complete randomization breaks the lemma
  (`ipw_pair_factor_fails_complete`).
-/
module

public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.Design.OneOfTwo
public import ExperimentLib.Results.DiffInMeans
public import ExperimentLib.Statistics.DesignBased.ProductCoordinate

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib

/-! ### Estimands and the IPW estimator -/

section Identification

variable {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α] [DecidableEq α]

/-- The [proximity average](goal) `μ(v; Ω_j(d)) = (∑_{i ∈ Ω_j(d)} vᵢ)/|Ω_j(d)|` (eq. (3)) of
[a vector](hyp:v) over [the proximity sets](hyp:Ω) of [unit `j`](hyp:j) (`0` for an empty
set). -/
noncomputable def proxAvg (Ω : U → Finset U) (v : U → ℝ) (j : U) : ℝ :=
  (∑ i ∈ Ω j, v i) / ((Ω j).card : ℝ)

/-- The [marginalized potential outcome](goal) `μ_{i;j}(a) = E[Y_i(a, A_{-j})]` of [unit
`i`](hyp:i) when [unit `j`'s treatment](hyp:j) is set to [`a`](hyp:a) and the other units keep
their random assignment under [the design](hyp:D), for [potential outcomes](hyp:y). -/
noncomputable def margPO (D : FiniteDesign (U → α)) (y : U → (U → α) → ℝ) (i j : U) (a : α) :
    ℝ :=
  D.E (fun z => y i (Function.update z j a))

/-- The [unit-level marginalized response](goal) `μ_j(a; d)`: the proximity average of
`μ_{i;j}(a)` over `Ω_j(d)`, for [a design](hyp:D), [potential outcomes](hyp:y), [proximity
sets](hyp:Ω), [a unit](hyp:j) and [a treatment](hyp:a). -/
noncomputable def amrUnit (D : FiniteDesign (U → α)) (y : U → (U → α) → ℝ)
    (Ω : U → Finset U) (j : U) (a : α) : ℝ :=
  proxAvg Ω (fun i => margPO D y i j a) j

/-- The [average marginalized response](goal) `μ(a; d) = (1/N) ∑_j μ_j(a; d)` (eq. (4)), for
[a design](hyp:D), [potential outcomes](hyp:y), [proximity sets](hyp:Ω) and [a
treatment](hyp:a). -/
noncomputable def amr (D : FiniteDesign (U → α)) (y : U → (U → α) → ℝ) (Ω : U → Finset U)
    (a : α) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ j, amrUnit D y Ω j a

/-- The [transformed outcome](goal) `μ_j(d) = μ({Y_i}; Ω_j(d))` (eq. (6)): the proximity
average of the observed outcomes, for [proximity sets](hyp:Ω), [potential outcomes](hyp:y),
[a unit](hyp:j) and [an assignment](hyp:z). -/
noncomputable def transOutcome (Ω : U → Finset U) (y : U → (U → α) → ℝ) (j : U)
    (z : U → α) : ℝ :=
  proxAvg Ω (fun i => y i z) j

/-- The [probability that unit `j` receives `a`](goal), `π_j(a) = P(A_j = a)`, under [a
design](hyp:D). -/
noncomputable def ownProb (D : FiniteDesign (U → α)) (j : U) (a : α) : ℝ :=
  D.Pr (fun z => z j = a)

/-- The [inverse-probability-weighted term](goal) `1{A_j = a} Y/π_j(a)` for [a design](hyp:D),
[a statistic](hyp:Y), [a unit](hyp:j) and [a treatment](hyp:a). -/
noncomputable def ipwTerm (D : FiniteDesign (U → α)) (Y : (U → α) → ℝ) (j : U) (a : α)
    (z : U → α) : ℝ :=
  (if z j = a then (1 : ℝ) else 0) * Y z / ownProb D j a

/-- The [IPW estimator of the AMR](goal), the right side of eq. (7) before the expectation:
`(1/N) ∑_j 1{A_j = a} μ_j(d)/π_j(a)`, for [a design](hyp:D), [proximity sets](hyp:Ω),
[potential outcomes](hyp:y) and [a treatment](hyp:a). -/
noncomputable def ipwAMR (D : FiniteDesign (U → α)) (Ω : U → Finset U) (y : U → (U → α) → ℝ)
    (a : α) (z : U → α) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ j, ipwTerm D (transOutcome Ω y j) j a z

omit [DecidableEq α] in
/-- The expectation passes through a proximity average. -/
theorem E_proxAvg (D : FiniteDesign (U → α)) (Ω : U → Finset U) (X : U → (U → α) → ℝ)
    (j : U) :
    D.E (fun z => proxAvg Ω (fun i => X i z) j) = proxAvg Ω (fun i => D.E (X i)) j := by
  unfold proxAvg
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, FiniteDesign.E_sum]

/-- **The IPW term identifies a conditional mean, in every design.**
[`E[1{A_j = a} Y/π_j(a)]` is `E[Y | A_j = a]`](goal) (`condE`). -/
theorem E_ipwTerm_eq_condE (D : FiniteDesign (U → α)) (Y : (U → α) → ℝ) (j : U) (a : α) :
    D.E (ipwTerm D Y j a) = condE D (fun z => z j = a) Y := by
  unfold ipwTerm condE ownProb
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const]
  rfl

/-- The IPW estimator's expectation is the average over units of the expected IPW terms. -/
theorem E_ipwAMR (D : FiniteDesign (U → α)) (Ω : U → Finset U) (y : U → (U → α) → ℝ) (a : α) :
    D.E (ipwAMR D Ω y a)
      = (1 / (Fintype.card U : ℝ)) * ∑ j, D.E (ipwTerm D (transOutcome Ω y j) j a) := by
  unfold ipwAMR
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]

/-! ### Product designs: Proposition 1 -/

/-- Under [a product design](hyp:Dk), [`π_j(a)` is the coordinate probability of `a`](goal). -/
theorem ownProb_prod (Dk : U → FiniteDesign α) (j : U) (a : α) :
    ownProb (prodDesign Dk) j a = (Dk j).p a := by
  unfold ownProb FiniteDesign.Pr
  have h := FiniteDesign.E_prod_apply Dk j (fun c => if c = a then (1 : ℝ) else 0)
  rw [show FiniteDesign.ind (fun z : U → α => z j = a)
      = fun z => if z j = a then (1 : ℝ) else 0 from rfl, h]
  simp [FiniteDesign.E]

/-- Under [a product design](hyp:Dk) with [`P(A_j = a) > 0`](hyp:hp), [the IPW term is unbiased
for the marginalized value `E[Y(a, A_{-j})]`](goal), for every statistic `Y`. -/
theorem E_ipwTerm_prod (Dk : U → FiniteDesign α) (j : U) (a : α) (hp : (Dk j).p a ≠ 0)
    (Y : (U → α) → ℝ) :
    (prodDesign Dk).E (ipwTerm (prodDesign Dk) Y j a)
      = (prodDesign Dk).E (fun z => Y (Function.update z j a)) := by
  unfold ipwTerm
  simp only [div_eq_mul_inv]
  rw [FiniteDesign.E_mul_const, E_ind_mul_prod, ownProb_prod]
  field_simp

/-- **Proposition 1 (eq. (7)) under product designs.** If [every unit's coordinate law gives `a`
positive probability](hyp:hp), [the IPW estimator is unbiased for the AMR](goal):
`(1/N) ∑_j E[1{A_j = a} μ_j(d)/π_j(a)] = μ(a; d)`, for every proximity structure and every
outcome schedule (unknown interference). -/
theorem E_ipwAMR_prod_eq_amr (Dk : U → FiniteDesign α) (a : α) (hp : ∀ j, (Dk j).p a ≠ 0)
    (Ω : U → Finset U) (y : U → (U → α) → ℝ) :
    (prodDesign Dk).E (ipwAMR (prodDesign Dk) Ω y a) = amr (prodDesign Dk) y Ω a := by
  rw [E_ipwAMR, amr]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [E_ipwTerm_prod Dk j a (hp j)]
  unfold transOutcome amrUnit margPO
  exact E_proxAvg _ Ω (fun i z => y i (Function.update z j a)) j

/-! ### The independence that Proposition 1 needs -/

/-- Reindexing the slice `A_j = c` by the slice `A_j = a`. -/
lemma sum_filter_update (F : (U → α) → ℝ) (j : U) (a c : α) :
    ∑ z ∈ univ.filter (fun z : U → α => z j = c), F z
      = ∑ z ∈ univ.filter (fun z : U → α => z j = a), F (Function.update z j c) := by
  refine Finset.sum_nbij' (fun z => Function.update z j a) (fun z => Function.update z j c)
    ?_ ?_ ?_ ?_ ?_
  · intro z _; simp
  · intro z _; simp
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [Function.update_idem, ← hz, Function.update_eq_self]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [Function.update_idem, ← hz, Function.update_eq_self]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [Function.update_idem, ← hz, Function.update_eq_self]

/-- Summing `p` against a function of `A` with `A_j` set to `a`: each `z` with `z_j = a` collects
the mass `∑_c p(z with z_j = c)` of its fiber, the marginal probability of `z_{-j}`. -/
theorem sum_mul_update (p : (U → α) → ℝ) (Y : (U → α) → ℝ) (j : U) (a : α) :
    ∑ z, p z * Y (Function.update z j a)
      = ∑ z, if z j = a then (∑ c, p (Function.update z j c)) * Y z else 0 := by
  rw [← Finset.sum_fiberwise univ (fun z : U → α => z j)
    (fun z => p z * Y (Function.update z j a))]
  have h : ∀ c, ∑ z ∈ univ.filter (fun z : U → α => z j = c), p z * Y (Function.update z j a)
      = ∑ z ∈ univ.filter (fun z : U → α => z j = a), p (Function.update z j c) * Y z := by
    intro c
    rw [sum_filter_update _ j a c]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [Function.update_idem, ← hz, Function.update_eq_self]
  simp only [h]
  rw [Finset.sum_comm, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]

/-- [The law of `A_{-j}` given `A_j = a` is its marginal law](goal) under [a design](hyp:D), for
[a unit](hyp:j) and [a treatment](hyp:a): `P(A = z with z_j = a) = π_j(a) · P(A_{-j} = z_{-j})`
for every `z`. -/
def OwnIndep (D : FiniteDesign (U → α)) (j : U) (a : α) : Prop :=
  ∀ z, D.p (Function.update z j a) = ownProb D j a * ∑ c, D.p (Function.update z j c)

lemma E_ipwTerm_eq_sum (D : FiniteDesign (U → α)) (Y : (U → α) → ℝ) (j : U) (a : α) :
    D.E (ipwTerm D Y j a)
      = (∑ z, if z j = a then D.p (Function.update z j a) * Y z else 0) / ownProb D j a := by
  simp only [ipwTerm, FiniteDesign.E]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z j = a
  · rw [if_pos h, if_pos h, ← h, Function.update_eq_self]; ring
  · rw [if_neg h, if_neg h]; ring

lemma E_update_eq_sum (D : FiniteDesign (U → α)) (Y : (U → α) → ℝ) (j : U) (a : α) :
    D.E (fun z => Y (Function.update z j a))
      = ∑ z, if z j = a then (∑ c, D.p (Function.update z j c)) * Y z else 0 := by
  simp only [FiniteDesign.E]
  exact sum_mul_update D.p Y j a

/-- **Exactly when Proposition 1's key step holds.** For [a design](hyp:D) with [`π_j(a) ≠
0`](hyp:hπ), [the IPW term is unbiased for `E[Y(a, A_{-j})]` for every statistic `Y` iff the law
of `A_{-j}` given `A_j = a` is its marginal law](goal). With unknown interference the outcome
schedule is arbitrary, so the paper's `μ_{i;j}(a)` is identified this way only under this
independence; Assumption 1 then amounts to it. -/
theorem ipw_identity_iff (D : FiniteDesign (U → α)) (j : U) (a : α) (hπ : ownProb D j a ≠ 0) :
    (∀ Y : (U → α) → ℝ, D.E (ipwTerm D Y j a) = D.E (fun z => Y (Function.update z j a)))
      ↔ OwnIndep D j a := by
  constructor
  · intro h z0
    have hY := h (fun z => if z = Function.update z0 j a then 1 else 0)
    rw [E_ipwTerm_eq_sum, E_update_eq_sum D (fun z => if z = Function.update z0 j a then 1 else 0)
      j a] at hY
    have hL : (∑ z, if z j = a then D.p (Function.update z j a) *
        (if z = Function.update z0 j a then (1 : ℝ) else 0) else 0)
        = D.p (Function.update z0 j a) := by
      rw [Finset.sum_eq_single (Function.update z0 j a)]
      · simp
      · intro z _ hz; simp [hz]
      · simp
    have hR : (∑ z, if z j = a then (∑ c, D.p (Function.update z j c)) *
        (if z = Function.update z0 j a then (1 : ℝ) else 0) else 0)
        = ∑ c, D.p (Function.update z0 j c) := by
      rw [Finset.sum_eq_single (Function.update z0 j a)]
      · simp [Function.update_idem]
      · intro z _ hz; simp [hz]
      · simp
    rw [hL, hR, div_eq_iff hπ] at hY
    rw [hY]; ring
  · intro hind Y
    rw [E_ipwTerm_eq_sum, div_eq_iff hπ, E_update_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : z j = a
    · rw [if_pos h, if_pos h, hind z]; ring
    · rw [if_neg h, if_neg h, zero_mul]

/-- Product designs satisfy `OwnIndep` (by `ipw_identity_iff` and `E_ipwTerm_prod`). -/
theorem ownIndep_prod (Dk : U → FiniteDesign α) (j : U) (a : α) (hp : (Dk j).p a ≠ 0) :
    OwnIndep (prodDesign Dk) j a :=
  (ipw_identity_iff _ j a (by rwa [ownProb_prod])).mp (E_ipwTerm_prod Dk j a hp)

end Identification

/-! ### One period: Bernoulli designs, complete randomization, and Sävje et al. -/

section OnePeriod

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Proposition 1, `T = 1`, Bernoulli designs.** With [probabilities strictly inside `(0,
1)`](hyp:hp0',hp1'), [the IPW estimator is unbiased for the AMR at both treatments](goal). -/
theorem E_ipwAMR_bernoulli_eq_amr (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) (Ω : U → Finset U)
    (y : U → (U → Bool) → ℝ) (b : Bool) :
    (bernoulliDesign π hp0 hp1).E (ipwAMR (bernoulliDesign π hp0 hp1) Ω y b)
      = amr (bernoulliDesign π hp0 hp1) y Ω b := by
  unfold bernoulliDesign
  refine E_ipwAMR_prod_eq_amr _ b (fun j => ?_) Ω y
  cases b
  · exact hp1' j
  · exact hp0' j

/-- `π_j(false) = 1 − π_j(true)`. -/
theorem ownProb_false (D : FiniteDesign (U → Bool)) (j : U) :
    ownProb D j false = 1 - ownProb D j true := by
  have h : ownProb D j false + ownProb D j true = 1 := by
    unfold ownProb FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans D.p_sum
    rcases Bool.eq_false_or_eq_true (z j) with hz | hz <;> simp [hz]
  linarith

/-- The AMR contrast is the proximity average of the pair effects `E[Y_i(1, A_{-j}) −
Y_i(0, A_{-j})]`, for every design. -/
theorem amr_sub_eq (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (Ω : U → Finset U) :
    amr D y Ω true - amr D y Ω false
      = (1 / (Fintype.card U : ℝ)) * ∑ j, proxAvg Ω (fun i => D.E (pairEffect y j i)) j := by
  unfold amr amrUnit
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold proxAvg margPO pairEffect
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (FiniteDesign.E_sub _ _ _).symm

/-- **At `d = 0` the AMR contrast is the ADE**, for every design: [with `Ω_j = {j}`,
`μ(1; 0) − μ(0; 0)` is Hu, Li & Wager's average direct effect](goal). -/
theorem amr_self_sub_eq_ade (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) :
    amr D y (fun j => {j}) true - amr D y (fun j => {j}) false = ade D y := by
  rw [amr_sub_eq, ade]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [proxAvg]

/-- **At `d = 0` the AMR contrast is Sävje, Aronow & Hudgens's `EATE`**, for every design. -/
theorem amr_self_sub_eq_EATE (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) :
    amr D y (fun j => {j}) true - amr D y (fun j => {j}) false
      = Causalean.Experimentation.UnknownInterference.EATE D y := by
  rw [amr_self_sub_eq_ade, ade_eq_EATE]

/-- With `Ω_j = U` for every unit, the AMR contrast is the average overall effect divided by
`N`, for every design. -/
theorem amr_univ_sub_eq_aoe (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) :
    amr D y (fun _ => univ) true - amr D y (fun _ => univ) false
      = aoe D y / (Fintype.card U : ℝ) := by
  rw [amr_sub_eq, aoe]
  simp only [proxAvg, card_univ, ← Finset.sum_div]
  ring

/-- **At `d = 0` the IPW contrast is Sävje, Aronow & Hudgens's HT estimator** `htEst` with
`p_j = π_j(1)`, [on every assignment](goal), for every design. -/
theorem ipwAMR_self_sub_eq_htEst (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ)
    (z : U → Bool) :
    ipwAMR D (fun j => {j}) y true z - ipwAMR D (fun j => {j}) y false z
      = Causalean.Experimentation.UnknownInterference.htEst (fun j => ownProb D j true) y z := by
  unfold ipwAMR Causalean.Experimentation.UnknownInterference.htEst
    Causalean.Experimentation.UnknownInterference.htSummand
  rw [← mul_sub, ← Finset.sum_sub_distrib, one_div, inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ipwTerm transOutcome proxAvg
  rw [ownProb_false]
  cases z j <;> simp

/-- Unit 0's outcome is unit 1's treatment and vice versa: [each outcome is the other unit's
treatment](goal). -/
def crossOutcome : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun j z => if j = 0 then (if z 1 then 1 else 0) else (if z 0 then 1 else 0)

lemma oneOfTwo_E (g : (Fin 2 → Bool) → ℝ) :
    oneOfTwo.E g = (1 / 2) * g ![true, false] + (1 / 2) * g ![false, true] := by
  rw [oneOfTwo, FiniteDesign.E_map, coinDesign_E]
  norm_num

lemma ownProb_oneOfTwo (j : Fin 2) (b : Bool) : ownProb oneOfTwo j b = 1 / 2 := by
  unfold ownProb FiniteDesign.Pr
  rw [oneOfTwo_E]
  fin_cases j <;> cases b <;> simp [FiniteDesign.ind]

/-- **Proposition 1 fails under complete randomization.** Two units, exactly one treated
(`oneOfTwo`), `d = 0` (`Ω_j = {j}`), and each unit's outcome is the other's treatment: [the IPW
estimator's expectation is `0`, the AMR `μ(1; 0)` is `1/2`](goal). Here Assumption 1 fails
(`Y_j(1, A_{-j}) = A_{1−j}` is not independent of `A_j`); the identity needs `OwnIndep`. -/
theorem ipwAMR_unbiased_fails_complete :
    oneOfTwo.E (ipwAMR oneOfTwo (fun j => {j}) crossOutcome true) = 0
      ∧ amr oneOfTwo crossOutcome (fun j => {j}) true = 1 / 2 := by
  constructor
  · rw [oneOfTwo_E]
    simp [ipwAMR, ipwTerm, transOutcome, proxAvg, ownProb_oneOfTwo, crossOutcome,
      Fin.sum_univ_two]
  · simp only [amr, amrUnit, proxAvg, margPO, Finset.sum_singleton, card_singleton,
      Nat.cast_one, div_one, oneOfTwo_E, Fin.sum_univ_two]
    simp [crossOutcome, Function.update]
    norm_num

/-- Complete randomization violates `OwnIndep` (by `ipw_identity_iff`). -/
theorem not_ownIndep_oneOfTwo : ¬ OwnIndep oneOfTwo 0 true := by
  intro h
  have := (ipw_identity_iff oneOfTwo 0 true (by rw [ownProb_oneOfTwo]; norm_num)).mpr h
    (crossOutcome 0)
  rw [oneOfTwo_E, oneOfTwo_E] at this
  simp [ipwTerm, ownProb_oneOfTwo, crossOutcome] at this

end OnePeriod

/-! ### Lemma 1: weighted terms of different units are uncorrelated -/

section LemmaOne

variable {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α] [DecidableEq α]

/-- Under [a product design](hyp:Dk) whose [coordinate laws charge every value](hyp:hp),
[`E[f(A_i)/e_i(A_i)] = ∑_a f(a)`](goal) with `e_i(a) = P(A_i = a)`. -/
theorem E_div_prop_prod (Dk : U → FiniteDesign α) (hp : ∀ k c, (Dk k).p c ≠ 0) (i : U)
    (f : α → ℝ) :
    (prodDesign Dk).E (fun z => f (z i) / ownProb (prodDesign Dk) i (z i)) = ∑ c, f c := by
  simp only [ownProb_prod]
  rw [FiniteDesign.E_prod_apply Dk i (fun c => f c / (Dk i).p c)]
  unfold FiniteDesign.E
  exact Finset.sum_congr rfl fun c _ => by field_simp [hp i c]

/-- **Lemma 1 (`lemma:ind-A`) under product designs.** For [two different units](hyp:hij) and
[coordinate laws charging every value](hyp:hp), [the weighted terms factor:
`E[f(A_i) g(A_j)/(e_i e_j)] = (∑_a f(a))(∑_a g(a)) = E[f(A_i)/e_i] E[g(A_j)/e_j]`](goal). -/
theorem E_mul_div_ownProb_prod (Dk : U → FiniteDesign α) (hp : ∀ k c, (Dk k).p c ≠ 0) {i j : U}
    (hij : i ≠ j) (f g : α → ℝ) :
    (prodDesign Dk).E (fun z => f (z i) * g (z j)
        / (ownProb (prodDesign Dk) i (z i) * ownProb (prodDesign Dk) j (z j)))
      = (∑ c, f c) * ∑ c, g c := by
  rw [← E_div_prop_prod Dk hp i f, ← E_div_prop_prod Dk hp j g]
  have hpt : ∀ z : U → α, f (z i) * g (z j)
        / (ownProb (prodDesign Dk) i (z i) * ownProb (prodDesign Dk) j (z j))
      = f (z i) / ownProb (prodDesign Dk) i (z i) * (g (z j) / ownProb (prodDesign Dk) j (z j)) :=
    fun z => by rw [mul_div_mul_comm]
  rw [FiniteDesign.E_congr _ hpt]
  refine FiniteDesign.E_prod_block_mul Dk {i} _ _ ?_ ?_
  · intro w w' hww
    rw [hww i (Finset.mem_singleton_self i)]
  · intro w w' hww
    rw [hww j (by simpa using Ne.symm hij)]

/-- **Lemma 1 does not follow from Assumption 1.** With constant outcomes Assumption 1 holds in
every design, yet under complete randomization of two units (`oneOfTwo`), with `f = g =
1{a = 1}`: [`E[f(A₀) g(A₁)/(e₀ e₁)] = 0` while `E[f(A₀)/e₀] E[g(A₁)/e₁] = 1`](goal). The lemma
needs independent assignment across units (the paper's `ε_{Ai} ⟂ ε_{Aj}`, Appendix A.1). -/
theorem ipw_pair_factor_fails_complete :
    oneOfTwo.E (fun z => (if z 0 then (1 : ℝ) else 0) * (if z 1 then 1 else 0)
        / (ownProb oneOfTwo 0 (z 0) * ownProb oneOfTwo 1 (z 1))) = 0
      ∧ oneOfTwo.E (fun z => (if z 0 then (1 : ℝ) else 0) / ownProb oneOfTwo 0 (z 0))
        * oneOfTwo.E (fun z => (if z 1 then (1 : ℝ) else 0) / ownProb oneOfTwo 1 (z 1)) = 1 := by
  refine ⟨?_, ?_⟩ <;> simp [oneOfTwo_E, ownProb_oneOfTwo]

end LemmaOne

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias wj_prop1_prod := E_ipwAMR_prod_eq_amr
@[deprecated (since := "2026-12-13")] alias wj_prop1_bernoulli := E_ipwAMR_bernoulli_eq_amr
@[deprecated (since := "2026-12-13")]
alias wj_prop1_complete_counterexample := ipwAMR_unbiased_fails_complete
@[deprecated (since := "2026-12-13")] alias wj_lemma1_prod := E_mul_div_ownProb_prod
@[deprecated (since := "2026-12-13")]
alias wj_lemma1_counterexample := ipw_pair_factor_fails_complete

end ExperimentLib
