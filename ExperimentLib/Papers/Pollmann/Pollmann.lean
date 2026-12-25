/-
M37: Pollmann, "Causal Inference for Spatial Treatments" (arXiv:2011.00373 v3), the finite
results. See `docs/notes/pollmann-proof-check.md`. The spatial setup (candidate locations,
assignments `z : C → Bool`, potential outcomes `Yᵢ(S)`, weights, distance, locality) is
paper-independent and lives in `SpatialTreatment.lean`; the variance of Theorem 1(iv) is in
`PollmannVariance.lean`.

* Estimands and estimators for any design: `tauATT` (eq. (1)), `tauMarg` (eq. (2)), the feasible
  ratio estimator `tauHat` (eq. (3)), the means `muT`, `muC`, `nBar` and the infeasible linearized
  estimator `tauTilde` (`τ̃`, displayed before Theorem 1). `tauTilde_eq`: `τ̃ = τ_marg + (treated
  part − control part)/(|S| n̄)`. `tauMarg_eq_muT_sub_muC`: `τ_marg = μ_t − μ_c`.
* Theorem 1(iii) `E_tauTilde_eq_tauMarg`: under independent assignment with `π_s < 1`,
  `E τ̃ = τ_marg`; its one probabilistic step is `bernoulli_remove_swap` (`SpatialTreatment.lean`),
  used through `E_controlSum`. Theorem 1(ii) `E_tauTilde_eq_tauATT_of_additiveSep`: with additive
  separability (Assumption 2) `E τ̃ = τ(d)` (`tauMarg_eq_tauATT`, any design).
* The identities are for `τ̃` only: `tauHat_biased_example` (two locations, additive effects,
  `π = 1/2`) has `E τ̂ = 5/4` and `E[τ̂ ∣ both arms nonempty] = 3/2` while `τ(d) = 2`.
* Theorem 2: `tauATT_eq_of_onlyNearest` writes `τ(d)` through the observable conditional means
  `E[Yᵢ ∣ Nᵢ(s) = 1]` and `E[Yᵢ ∣ Nᵢ(0) = 1]`, under Assumptions 1, 3(a) and Assumption 4 read with
  `s' ≠ s` (`OnlyNearest`). As printed (`s' = s` allowed), Assumption 4 forces every outcome to be
  `Yᵢ(∅)` (`onlyNearestPrinted_const`), so `τ(d) = 0` (`tauATT_eq_zero_of_printed`). In a finite
  population, independent assignment with `π_s ∈ (0, 1)` already identifies `τ(d)` from the
  events `S = {s}` and `S = ∅` (`tauATT_identified_full_support`); the content of Theorem 2 is
  that the events `Nᵢ(s)`, `Nᵢ(0)` have probabilities depending only on nearby locations
  (`Pr_noneNear_eq`, `Pr_isNearest_eq`). Online Appendix 6 writes `Nᵢ(0)` with a strict
  `d(s, rᵢ) < d₀`; a location at exactly `d₀` then breaks the identification
  (`noneNearStrict_counterexample`).
* The type-mean propensity estimator of Theorem 4 and Assumption 6(iii): `typeMean` equals 1
  whenever every location of a type is realized (`typeMean_eq_one`, in particular singleton types,
  `typeMean_singleton`), so it does not satisfy `π̂_s ∈ [0, 1 − c]` with probability one for any
  `c > 0` (`not_propBound_typeMean`); the paper does not claim that it does. As printed
  (`1{S ∋ s}` inside the sum) the estimator is the
  treatment indicator itself (`typeMeanPrinted_eq`).
-/
module

public import ExperimentLib.Papers.Pollmann.SpatialTreatment
public import ExperimentLib.Statistics.DesignBased.Conditional
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace Pollmann

open Spatial
open ExperimentLib.Statistics.DesignBased (condE condE_eq_of_on)

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I]

/-! ### Estimands and estimators -/

section Defs

variable (D : FiniteDesign (C → Bool)) (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ)

/-- The [total weight on realized locations](goal) `∑_s 1(s ∈ S) ∑ᵢ wᵢ(s, d)` under [an
assignment](hyp:z), for [weights](hyp:w). -/
def treatedWeight (z : C → Bool) : ℝ := ∑ s, if z s = true then ∑ i, w i s else 0

/-- The [weighted outcome total on realized locations](goal) `∑_s 1(s ∈ S) ∑ᵢ wᵢ(s, d) Yᵢ`, for
[weights](hyp:w), [potential outcomes](hyp:Y) and [an assignment](hyp:z). -/
def treatedSum (z : C → Bool) : ℝ := ∑ s, if z s = true then ∑ i, w i s * Y i z else 0

/-- The [odds-weighted total weight on unrealized locations](goal)
`∑_s 1(s ∉ S) π_s/(1 − π_s) ∑ᵢ wᵢ(s, d)`, for [a design](hyp:D), [weights](hyp:w) and [an
assignment](hyp:z). -/
noncomputable def controlWeight (z : C → Bool) : ℝ :=
  ∑ s, if z s = true then 0 else candOdds D s * ∑ i, w i s

/-- The [odds-weighted outcome total on unrealized locations](goal)
`∑_s 1(s ∉ S) π_s/(1 − π_s) ∑ᵢ wᵢ(s, d) Yᵢ`, for [a design](hyp:D), [weights](hyp:w),
[potential outcomes](hyp:Y) and [an assignment](hyp:z). -/
noncomputable def controlSum (z : C → Bool) : ℝ :=
  ∑ s, if z s = true then 0 else candOdds D s * ∑ i, w i s * Y i z

/-- The [weighted total with each realized location removed](goal)
`∑_s 1(s ∈ S) ∑ᵢ wᵢ(s, d) Yᵢ(S ∖ {s})`, the numerator of `μ_c`, for [weights](hyp:w),
[potential outcomes](hyp:Y) and [an assignment](hyp:z). -/
def removedSum (z : C → Bool) : ℝ :=
  ∑ s, if z s = true then ∑ i, w i s * Y i (Function.update z s false) else 0

/-- The [expected treated weight](goal) `∑_s π_s ∑ᵢ wᵢ(s, d)`, the common denominator of eqs. (1)
and (2), for [a design](hyp:D) and [weights](hyp:w). -/
noncomputable def attDen : ℝ := ∑ s, candProb D s * ∑ i, w i s

/-- The [average expected number of treated individuals per location](goal)
`n̄(d) = (1/|𝕊|) ∑_s π_s ∑ᵢ wᵢ(s, d)`, for [a design](hyp:D) and [weights](hyp:w). -/
noncomputable def nBar : ℝ := attDen D w / Fintype.card C

/-- **Eq. (1).** The [ATT at distance `d`](goal)
`τ(d) = ∑_s π_s ∑ᵢ wᵢ(s, d) τᵢ(s) / ∑_s π_s ∑ᵢ wᵢ(s, d)`, for [a design](hyp:D),
[weights](hyp:w) and [potential outcomes](hyp:Y). -/
noncomputable def tauATT : ℝ :=
  (∑ s, candProb D s * ∑ i, w i s * singleEffect Y i s) / attDen D w

/-- **Eq. (2).** The [marginal ATT at distance `d`](goal)
`τ_marg(d) = E[∑_{s ∈ S} ∑ᵢ wᵢ(s, d) τᵢ(s ∣ S)] / E[∑_{s ∈ S} ∑ᵢ wᵢ(s, d)]`, for [a
design](hyp:D), [weights](hyp:w) and [potential outcomes](hyp:Y). -/
noncomputable def tauMarg : ℝ :=
  D.E (fun z => ∑ s, if z s = true then ∑ i, w i s * locEffect Y i s z else 0)
    / D.E (treatedWeight w)

/-- The [treated mean](goal) `μ_t(d)`: eq. (2)'s weights with `Yᵢ(S)` in place of `τᵢ(s ∣ S)`,
for [a design](hyp:D), [weights](hyp:w) and [potential outcomes](hyp:Y). -/
noncomputable def muT : ℝ := D.E (treatedSum w Y) / D.E (treatedWeight w)

/-- The [control mean](goal) `μ_c(d)`: eq. (2)'s weights with `Yᵢ(S ∖ {s})` in place of
`τᵢ(s ∣ S)`, for [a design](hyp:D), [weights](hyp:w) and [potential outcomes](hyp:Y). -/
noncomputable def muC : ℝ := D.E (removedSum w Y) / D.E (treatedWeight w)

/-- **Eq. (3).** The [feasible estimator](goal) `τ̂(d)`: the weighted mean outcome near realized
locations minus the odds-weighted mean outcome near unrealized locations, for [a design](hyp:D),
[weights](hyp:w), [potential outcomes](hyp:Y) and [an assignment](hyp:z). An empty arm gives
`0/0 = 0`. -/
noncomputable def tauHat (z : C → Bool) : ℝ :=
  treatedSum w Y z / treatedWeight w z - controlSum D w Y z / controlWeight D w z

/-- The [infeasible estimator](goal) `τ̃(d)` displayed before Theorem 1:
`τ_marg(d) + (1/|𝕊|) ∑_s ∑ᵢ (wᵢ(s, d)/n̄(d)) (1(s ∈ S)(Yᵢ − μ_t) − 1(s ∉ S) π_s/(1 − π_s)
(Yᵢ − μ_c))`,
for [a design](hyp:D), [weights](hyp:w), [potential outcomes](hyp:Y) and [an
assignment](hyp:z). -/
noncomputable def tauTilde (z : C → Bool) : ℝ :=
  tauMarg D w Y + (1 / (Fintype.card C : ℝ)) * ∑ s, ∑ i, w i s / nBar D w *
    ((if z s = true then Y i z - muT D w Y else 0)
      - (if z s = true then 0 else candOdds D s * (Y i z - muC D w Y)))

/-- **Assumption 2 (additively separable effects).** For [potential outcomes](hyp:Y), [removing a
realized location `s` changes `Yᵢ` by `τᵢ(s)` whatever else is realized](goal). -/
def AdditiveSep : Prop :=
  ∀ i z s, z s = true → Y i z - Y i (Function.update z s false) = singleEffect Y i s

end Defs

/-- Online Appendix 5 writes [`τ_marg(d) = μ_t(d) − μ_c(d)`](goal), for [any design](hyp:D):
for a realized `s`, `τᵢ(s ∣ S) = Yᵢ(S) − Yᵢ(S ∖ {s})`. -/
theorem tauMarg_eq_muT_sub_muC (D : FiniteDesign (C → Bool)) (w : I → C → ℝ)
    (Y : I → (C → Bool) → ℝ) : tauMarg D w Y = muT D w Y - muC D w Y := by
  unfold tauMarg muT muC
  rw [← sub_div, ← FiniteDesign.E_sub]
  congr 1
  refine D.E_congr fun z => ?_
  unfold treatedSum removedSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hz : z s = true
  · have hu : Function.update z s true = z := by rw [← hz, Function.update_eq_self]
    simp only [hz, if_true, locEffect, hu, mul_sub, Finset.sum_sub_distrib]
  · simp [hz]

/-! ### Theorem 1(ii)–(iii) -/

section Theorem1

variable (D : FiniteDesign (C → Bool)) (w : I → C → ℝ) (Y : I → (C → Bool) → ℝ)

/-- Under [any design](hyp:D), [the expected treated weight is `∑_s π_s ∑ᵢ wᵢ(s, d)`](goal). -/
theorem E_treatedWeight : D.E (treatedWeight w) = attDen D w := by
  unfold treatedWeight attDen
  rw [FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun s _ => E_ite_const D s _

/-- `τ̃` is `τ_marg` plus the centered treated and control totals over `|𝕊| n̄(d)`: [`τ̃ =
τ_marg + (1/|𝕊|) n̄⁻¹ ((T − μ_t W_t) − (C − μ_c W_c))`](goal), for [any design](hyp:D). -/
theorem tauTilde_eq (z : C → Bool) :
    tauTilde D w Y z = tauMarg D w Y + (1 / (Fintype.card C : ℝ)) * (nBar D w)⁻¹ *
      (treatedSum w Y z - muT D w Y * treatedWeight w z
        - (controlSum D w Y z - muC D w Y * controlWeight D w z)) := by
  unfold tauTilde
  rw [mul_assoc]
  congr 2
  unfold treatedSum treatedWeight controlSum controlWeight
  have key : ∀ s, ∑ i, w i s / nBar D w *
      ((if z s = true then Y i z - muT D w Y else 0)
        - (if z s = true then 0 else candOdds D s * (Y i z - muC D w Y)))
      = (nBar D w)⁻¹ * (((if z s = true then ∑ i, w i s * Y i z else 0)
          - muT D w Y * (if z s = true then ∑ i, w i s else 0))
        - ((if z s = true then 0 else candOdds D s * ∑ i, w i s * Y i z)
          - muC D w Y * (if z s = true then 0 else candOdds D s * ∑ i, w i s))) := by
    intro s
    by_cases hz : z s = true
    · simp only [if_pos hz, sub_zero, mul_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [if_neg hz, zero_sub, mul_zero, sub_zero, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl (fun s _ => key s), ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1)

/-- The independent-assignment design with [probabilities](hyp:π) in `[0, 1)`. -/
noncomputable abbrev bern : FiniteDesign (C → Bool) :=
  bernoulliDesign π hp0 (fun s => (hp1 s).le)

/-- Under independent assignment with [`π_s < 1`](hyp:hp1), [the expected odds-weighted control
weight is `∑_s π_s ∑ᵢ wᵢ(s, d)`](goal). -/
theorem E_controlWeight :
    (bern π hp0 hp1).E (controlWeight (bern π hp0 hp1) w) = attDen (bern π hp0 hp1) w := by
  unfold controlWeight attDen
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (fun z : C → Bool => if z s = true then 0 else candOdds (bern π hp0 hp1) s * ∑ i, w i s)
      = fun z => if z s = false then candOdds (bern π hp0 hp1) s * ∑ i, w i s else 0 :=
    funext fun z => by cases z s <;> simp
  rw [h, bernoulli_E_ite π hp0 _ s false (fun _ => candOdds (bern π hp0 hp1) s * ∑ i, w i s)]
  simp only [FiniteDesign.E_const, coinW, Bool.false_eq_true, if_false, candOdds,
    candProb_bernoulli]
  have : (1 : ℝ) - π s ≠ 0 := sub_ne_zero.mpr (hp1 s).ne'
  field_simp

/-- **The key step of Theorem 1(iii).** Under independent assignment with [`π_s < 1`](hyp:hp1),
[the expected odds-weighted control total equals the expected total with each realized location
removed](goal): `E[∑_s 1(s ∉ S) π_s/(1 − π_s) ∑ᵢ wᵢ Yᵢ(S)] = E[∑_s 1(s ∈ S) ∑ᵢ wᵢ Yᵢ(S ∖ {s})]`,
location by location `E[Yᵢ(S ∖ {s}) ∣ s ∈ S] = E[Yᵢ(S) ∣ s ∉ S]` (`bernoulli_remove_swap`). -/
theorem E_controlSum :
    (bern π hp0 hp1).E (controlSum (bern π hp0 hp1) w Y)
      = (bern π hp0 hp1).E (removedSum w Y) := by
  unfold controlSum removedSum
  rw [FiniteDesign.E_sum, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hL : (fun z : C → Bool =>
        if z s = true then 0 else candOdds (bern π hp0 hp1) s * ∑ i, w i s * Y i z)
      = fun z => ∑ i, candOdds (bern π hp0 hp1) s * w i s *
          (if z s = false then Y i z else 0) := by
    funext z
    cases z s <;> simp [Finset.mul_sum, mul_assoc]
  have hR : (fun z : C → Bool =>
        if z s = true then ∑ i, w i s * Y i (Function.update z s false) else 0)
      = fun z => ∑ i, w i s *
          (if z s = true then Y i (Function.update z s false) else 0) := by
    funext z
    cases z s <;> simp
  rw [hL, hR, FiniteDesign.E_sum, FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have hswap := bernoulli_remove_swap π hp0 (fun s => (hp1 s).le) s (Y i)
  have hne : (1 : ℝ) - π s ≠ 0 := sub_ne_zero.mpr (hp1 s).ne'
  simp only [candOdds, candProb_bernoulli]
  rw [show (bern π hp0 hp1).E (fun z => if z s = true then Y i (Function.update z s false) else 0)
      = π s / (1 - π s) * (bern π hp0 hp1).E (fun z => if z s = false then Y i z else 0) by
    rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]; exact hswap]
  ring

/-- **Theorem 1(iii).** Under independent assignment (Assumption 1, with [`π_s < 1`](hyp:hp1)),
[the infeasible estimator is unbiased for the marginal ATT](goal): `E τ̃(d) = τ_marg(d)`, for
[any weights](hyp:w) and [any potential outcomes](hyp:Y). -/
theorem E_tauTilde_eq_tauMarg :
    (bern π hp0 hp1).E (tauTilde (bern π hp0 hp1) w Y) = tauMarg (bern π hp0 hp1) w Y := by
  set D := bern π hp0 hp1 with hD
  rw [D.E_congr (tauTilde_eq D w Y)]
  rw [FiniteDesign.E_add, FiniteDesign.E_const, FiniteDesign.E_const_mul]
  suffices h : (nBar D w)⁻¹ * D.E (fun z => treatedSum w Y z - muT D w Y * treatedWeight w z
      - (controlSum D w Y z - muC D w Y * controlWeight D w z)) = 0 by
    rw [mul_assoc, h]; ring
  by_cases hn : nBar D w = 0
  · rw [hn, inv_zero, zero_mul]
  · have hW : attDen D w ≠ 0 := by
      intro h; apply hn; rw [nBar, h, zero_div]
    rw [FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul, E_treatedWeight, hD, E_controlWeight, E_controlSum, ← hD]
    unfold muT muC
    rw [E_treatedWeight, div_mul_cancel₀ _ hW, div_mul_cancel₀ _ hW]
    ring

/-- Under [additive separability](hyp:h) and [any design](hyp:D), [the marginal ATT is the
ATT](goal): `τ_marg(d) = τ(d)`. -/
theorem tauMarg_eq_tauATT (h : AdditiveSep Y) : tauMarg D w Y = tauATT D w Y := by
  unfold tauMarg tauATT
  rw [E_treatedWeight]
  congr 1
  rw [D.E_congr (Y := fun z => ∑ s,
      if z s = true then ∑ i, w i s * singleEffect Y i s else 0)]
  · rw [FiniteDesign.E_sum]
    exact Finset.sum_congr rfl fun s _ => E_ite_const D s _
  · intro z
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hz : z s = true
    · simp only [hz, if_true]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [locEffect, ← h i z s hz]
      congr 2
      rw [← hz, Function.update_eq_self]
    · simp [hz]

/-- **Theorem 1(ii).** Under independent assignment (Assumption 1, [`π_s < 1`](hyp:hp1)) and
[additive separability](hyp:h) (Assumption 2), [the infeasible estimator is unbiased for the
ATT](goal): `E τ̃(d) = τ(d)`. -/
theorem E_tauTilde_eq_tauATT_of_additiveSep (h : AdditiveSep Y) :
    (bern π hp0 hp1).E (tauTilde (bern π hp0 hp1) w Y) = tauATT (bern π hp0 hp1) w Y := by
  rw [E_tauTilde_eq_tauMarg, tauMarg_eq_tauATT _ _ _ h]

end Theorem1

/-! ### Two-coordinate Bernoulli expectations -/

section Split

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s ≤ 1)

/-- Conditioning on one coordinate: under independent assignment, [`E f = π_k E[f(z, z_k = 1)] +
(1 − π_k) E[f(z, z_k = 0)]`](goal), for [a location](hyp:k) and [a statistic](hyp:f). -/
theorem bernoulli_E_split (k : C) (f : (C → Bool) → ℝ) :
    (bernoulliDesign π hp0 hp1).E f
      = π k * (bernoulliDesign π hp0 hp1).E (fun z => f (Function.update z k true))
        + (1 - π k) * (bernoulliDesign π hp0 hp1).E (fun z => f (Function.update z k false)) := by
  rw [(bernoulliDesign π hp0 hp1).E_congr (Y := fun z => (if z k = true then f z else 0)
      + (if z k = false then f z else 0)) (fun z => by cases z k <;> simp)]
  rw [FiniteDesign.E_add, bernoulli_E_ite, bernoulli_E_ite]
  rfl

end Split

/-- The [assignment of two locations](goal) `true ↦ a`, `false ↦ b`. -/
def boolAsg (a b : Bool) : Bool → Bool := fun t => if t then a else b

/-- With two candidate locations, [`E f` is the four-term sum over the assignments](goal), for
[probabilities](hyp:π) in `[0, 1]` and [a statistic](hyp:f). -/
theorem bernoulli_E_bool (π : Bool → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s ≤ 1)
    (f : (Bool → Bool) → ℝ) :
    (bernoulliDesign π hp0 hp1).E f
      = π true * π false * f (boolAsg true true) + π true * (1 - π false) * f (boolAsg true false)
        + (1 - π true) * π false * f (boolAsg false true)
        + (1 - π true) * (1 - π false) * f (boolAsg false false) := by
  have hc : ∀ (a b : Bool) (z : Bool → Bool),
      Function.update (Function.update z false b) true a = boolAsg a b := by
    intro a b z; funext t; cases t <;> simp [boolAsg]
  rw [bernoulli_E_split π hp0 hp1 true f,
    bernoulli_E_split π hp0 hp1 false (fun z => f (Function.update z true true)),
    bernoulli_E_split π hp0 hp1 false (fun z => f (Function.update z true false))]
  simp only [hc, FiniteDesign.E_const]
  ring

/-! ### The identities are for `τ̃`, not `τ̂` -/

section BiasExample

/-- Weights of the example: individual `i` sits at location `i`, with weight 2 at location
`true` and 1 at location `false`. -/
def exW : Bool → Bool → ℝ := fun i s => if i = s then (if s then 2 else 1) else 0

/-- Outcomes of the example: no interference, effect 3 at location `true`, 0 at `false`. -/
def exY : Bool → (Bool → Bool) → ℝ := fun i z => if z i = true then (if i then 3 else 0) else 0

lemma half_nonneg' : ∀ _ : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
lemma half_lt_one' : ∀ _ : Bool, (1 / 2 : ℝ) < 1 := fun _ => by norm_num

/-- Both arms of `τ̂` are nonempty: some location realized and some not. -/
def BothArms {C : Type*} (z : C → Bool) : Prop := (∃ s, z s = true) ∧ ∃ s, z s = false

instance {C : Type*} [Fintype C] (z : C → Bool) : Decidable (BothArms z) := by
  unfold BothArms; infer_instance

/-- **The feasible ratio estimator is biased.** Two locations with `π = 1/2`, additive effects
(Assumption 2), [`τ(d) = 2 = E τ̃(d)`, but `E τ̂(d) = 5/4` and `E[τ̂(d) ∣ both arms nonempty] =
3/2`](goal). So Theorem 1(ii)–(iii) cannot be read for `τ̂`. -/
theorem tauHat_biased_example :
    AdditiveSep exY
      ∧ tauATT (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') exW exY = 2
      ∧ (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one').E
          (tauTilde (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') exW exY) = 2
      ∧ (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one').E
          (tauHat (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') exW exY) = 5 / 4
      ∧ (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one').E
          (fun z => FiniteDesign.ind BothArms z
            * tauHat (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') exW exY z)
        / (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one').Pr BothArms = 3 / 2 := by
  have hadd : AdditiveSep exY := by
    intro i z s hz
    cases i <;> cases s <;> simp [exY, singleEffect, singleLoc, noLoc, Function.update, hz]
  have hatt : tauATT (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') exW exY
    = 2 := by
    simp only [tauATT, attDen, candProb_bernoulli, Fintype.sum_bool, exW, exY, singleEffect,
      singleLoc, noLoc]
    norm_num
  have hodds : ∀ s, candOdds (bern (fun _ : Bool => (1 / 2 : ℝ)) half_nonneg' half_lt_one') s
    = 1 := by
    intro s; simp only [candOdds, candProb_bernoulli]; norm_num
  refine ⟨hadd, hatt, ?_, ?_, ?_⟩
  · rw [E_tauTilde_eq_tauATT_of_additiveSep _ _ _ _ _ hadd, hatt]
  · rw [bern, bernoulli_E_bool]
    simp only [tauHat, treatedSum, treatedWeight, controlSum, controlWeight, hodds,
      Fintype.sum_bool, exW, exY, boolAsg]
    norm_num
  · unfold FiniteDesign.Pr
    rw [bern, bernoulli_E_bool, bernoulli_E_bool]
    simp only [tauHat, treatedSum, treatedWeight, controlSum, controlWeight, hodds,
      Fintype.sum_bool, exW, exY, boolAsg, FiniteDesign.ind, BothArms, Bool.exists_bool]
    norm_num

end BiasExample

/-! ### Theorem 2: only the nearest realized location matters -/

section Theorem2

variable (dist : C → I → ℝ) (d0 : ℝ)

/-- The [event `Nᵢ(s) = 1`](goal): [location `s`](hyp:s) is realized and no realized location is
strictly nearer to [individual `i`](hyp:i), for [a distance](hyp:dist). -/
def IsNearest (i : I) (s : C) (z : C → Bool) : Prop :=
  z s = true ∧ ∀ t, z t = true → dist s i ≤ dist t i

/-- The [event `Nᵢ(0) = 1`](goal): no location within [`d0`](hyp:d0) of [individual `i`](hyp:i) is
realized, for [a distance](hyp:dist). -/
def NoneNear (i : I) (z : C → Bool) : Prop := ∀ t, dist t i ≤ d0 → z t = false

/-- Online Appendix 6's version of `Nᵢ(0)`, with a strict inequality: [no location strictly
within `d0` of `i` is realized](goal). -/
def NoneNearStrict (i : I) (z : C → Bool) : Prop := ∀ t, dist t i < d0 → z t = false

noncomputable instance (i : I) (s : C) : DecidablePred (IsNearest dist i s) := fun z => by
  unfold IsNearest; infer_instance

noncomputable instance (i : I) : DecidablePred (NoneNear dist d0 i) := fun z => by
  unfold NoneNear; infer_instance

noncomputable instance (i : I) : DecidablePred (NoneNearStrict dist d0 i) := fun z => by
  unfold NoneNearStrict; infer_instance

/-- **Assumption 4, with `s' ≠ s`.** For [a distance](hyp:dist) and [potential
outcomes](hyp:Y): [if `s` is realized, adding or removing any other location `s'` at least as far
from `i` leaves `Yᵢ` unchanged](goal). -/
def OnlyNearest (Y : I → (C → Bool) → ℝ) : Prop :=
  ∀ i z s t, z s = true → t ≠ s → dist s i ≤ dist t i →
    Y i (Function.update z t true) = Y i z ∧ Y i (Function.update z t false) = Y i z

/-- **Assumption 4 as printed**: [the same with `s' = s` allowed](goal), for [a
distance](hyp:dist) and [potential outcomes](hyp:Y). -/
def OnlyNearestPrinted (Y : I → (C → Bool) → ℝ) : Prop :=
  ∀ i z s t, z s = true → dist s i ≤ dist t i →
    Y i z = Y i (Function.update z t true) ∧ Y i z = Y i (Function.update z t false)

omit [Fintype I] in
/-- **Assumption 4 as printed is degenerate.** Taking `s' = s` removes every realized location, so
under [the printed assumption](hyp:h) [every outcome is `Yᵢ(∅)`](goal). -/
theorem onlyNearestPrinted_const {Y : I → (C → Bool) → ℝ} (h : OnlyNearestPrinted dist Y)
    (i : I) (z : C → Bool) : Y i z = Y i noLoc := by
  rw [eq_clearSet_of_forall_remove univ (Y i)
    (fun z s _ hz => (h i z s s hz le_rfl).2) z]
  congr 1
  funext t
  simp [clearSet, noLoc]

/-- Under [the printed Assumption 4](hyp:h), [the ATT is zero for every design and
weights](goal). -/
theorem tauATT_eq_zero_of_printed (D : FiniteDesign (C → Bool)) (w : I → C → ℝ)
    {Y : I → (C → Bool) → ℝ} (h : OnlyNearestPrinted dist Y) : tauATT D w Y = 0 := by
  unfold tauATT
  have : ∀ i s, singleEffect Y i s = 0 := fun i s => by
    rw [singleEffect, onlyNearestPrinted_const dist h i (singleLoc s), sub_self]
  simp [this]

omit [Fintype I] in
/-- Under [Assumption 4](hyp:h), [when `s` is the nearest realized location the observed outcome
is `Yᵢ({s})`](goal), for [such an assignment](hyp:hn). -/
theorem eq_single_of_isNearest {Y : I → (C → Bool) → ℝ} (h : OnlyNearest dist Y) {i : I} {s : C}
    {z : C → Bool} (hn : IsNearest dist i s z) : Y i z = Y i (singleLoc s) := by
  set F := univ.filter (fun t => t ≠ s ∧ dist s i ≤ dist t i) with hF
  have hc : Y i (Function.update z s true) = Y i (Function.update (clearSet F z) s true) :=
    eq_clearSet_of_forall_remove F (fun z' => Y i (Function.update z' s true))
      (fun z' t ht _ => by
        obtain ⟨hts, hd⟩ := (Finset.mem_filter.mp ht).2
        show Y i (Function.update z' s true)
          = Y i (Function.update (Function.update z' t false) s true)
        rw [Function.update_comm hts]
        exact ((h i (Function.update z' s true) s t (by simp) hts hd).2).symm) z
  rw [Function.update_eq_self_iff.mpr hn.1.symm] at hc
  rw [hc]
  congr 1
  funext t
  by_cases hts : t = s
  · subst hts; simp
  · rw [Function.update_of_ne hts, singleLoc_of_ne hts]
    simp only [clearSet, hF, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hd : dist s i ≤ dist t i
    · simp [hts, hd]
    · simp only [hd, and_false, if_false]
      by_contra hzt
      exact hd (hn.2 t (by simpa using hzt))

omit [Fintype I] in
/-- Under [no effect beyond `d0`](hyp:h) (Assumption 3(a)), [when no location within `d0` is
realized the observed outcome is `Yᵢ(∅)`](goal), for [such an assignment](hyp:hn). -/
theorem eq_noLoc_of_noneNear {Y : I → (C → Bool) → ℝ} (h : NoEffectBeyond dist d0 Y) {i : I}
    {z : C → Bool} (hn : NoneNear dist d0 i z) : Y i z = Y i noLoc := by
  rw [eq_restrictNear_of_noEffectBeyond h i z]
  congr 1
  funext t
  simp only [restrictNear, noLoc]
  split_ifs with ht
  · exact hn t ht
  · rfl

@[deprecated (since := "2026-12-13")]
alias condMean := Statistics.DesignBased.condE

@[deprecated (since := "2026-12-13")]
alias condMean_eq_of_on := Statistics.DesignBased.condE_eq_of_on

variable (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1)

omit [Fintype I] in
/-- Under independent assignment with [`π ∈ (0, 1)`](hyp:hpos,hp1), [`Pr(Nᵢ(s) = 1) > 0`](goal):
the assignment `S = {s}` is in the event. -/
theorem Pr_isNearest_pos (hpos : ∀ s, 0 < π s) (i : I) (s : C) :
    0 < (bern π hp0 hp1).Pr (IsNearest dist i s) :=
  bernoulli_Pr_pos_of_mem π hp0 _ hpos hp1 _ (singleLoc s)
    ⟨singleLoc_self s, fun t ht => by
      have : t = s := by simpa [singleLoc] using ht
      rw [this]⟩

omit [Fintype I] in
/-- Under independent assignment with [`π ∈ (0, 1)`](hyp:hpos,hp1), [`Pr(Nᵢ(0) = 1) > 0`](goal):
the assignment `S = ∅` is in the event. -/
theorem Pr_noneNear_pos (hpos : ∀ s, 0 < π s) (i : I) : 0
    < (bern π hp0 hp1).Pr (NoneNear dist d0 i) :=
  bernoulli_Pr_pos_of_mem π hp0 _ hpos hp1 _ noLoc (fun _ _ => rfl)

/-- **Theorem 2.** Under independent assignment (Assumption 1, [`π ∈ (0, 1)`](hyp:hpos,hp1)), [no
effect beyond `d0`](hyp:h3) (Assumption 3(a)) and [only the nearest realized location
matters](hyp:h4) (Assumption 4, `s' ≠ s`), [the ATT is a functional of the distribution of the
observed data](goal): `τ(d) = ∑_s π_s ∑ᵢ wᵢ(s, d) (E[Yᵢ ∣ Nᵢ(s) = 1] − E[Yᵢ ∣ Nᵢ(0) = 1]) /
∑_s π_s ∑ᵢ wᵢ(s, d)`, for [any weights](hyp:w). -/
theorem tauATT_eq_of_onlyNearest (hpos : ∀ s, 0 < π s) (w : I → C → ℝ) {Y : I → (C → Bool) → ℝ}
    (h3 : NoEffectBeyond dist d0 Y)
    (h4 : OnlyNearest dist Y) :
    tauATT (bern π hp0 hp1) w Y
      = (∑ s, π s * ∑ i, w i s * (condE (bern π hp0 hp1) (IsNearest dist i s) (Y i)
          - condE (bern π hp0 hp1) (NoneNear dist d0 i) (Y i)))
        / ∑ s, π s * ∑ i, w i s := by
  unfold tauATT attDen
  simp only [candProb_bernoulli]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [condE_eq_of_on _ (IsNearest dist i s) _ (Y i (singleLoc s))
      (fun z hz => eq_single_of_isNearest dist h4 hz)
      (Pr_isNearest_pos dist π hp0 hp1 hpos i s).ne',
    condE_eq_of_on _ (NoneNear dist d0 i) _ (Y i noLoc)
      (fun z hz => eq_noLoc_of_noneNear dist d0 h3 hz)
      (Pr_noneNear_pos dist d0 π hp0 hp1 hpos i).ne', singleEffect]

/-- **Identification from full support.** Under independent assignment alone with [`π ∈ (0,
1)`](hyp:hpos,hp1), [the ATT is already a functional of the observed-data distribution](goal),
through the events `S = {s}` and `S = ∅`, for [any weights](hyp:w) and [any potential
outcomes](hyp:Y): in a finite population Theorem 2's identification claim needs neither
Assumption 3(a) nor Assumption 4. -/
theorem tauATT_identified_full_support (hpos : ∀ s, 0 < π s) (w : I → C → ℝ)
    (Y : I → (C → Bool) → ℝ) :
    tauATT (bern π hp0 hp1) w Y
      = (∑ s, π s * ∑ i, w i s * (condE (bern π hp0 hp1) (fun z => z = singleLoc s) (Y i)
          - condE (bern π hp0 hp1) (fun z => z = noLoc) (Y i)))
        / ∑ s, π s * ∑ i, w i s := by
  unfold tauATT attDen
  simp only [candProb_bernoulli]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (bernoulli_Pr_pos_of_mem π hp0 (fun s => (hp1 s).le) hpos hp1
    (fun z => z = singleLoc s) (singleLoc s) rfl).ne'
  have h0 := (bernoulli_Pr_pos_of_mem π hp0 (fun s => (hp1 s).le) hpos hp1
    (fun z => z = noLoc) noLoc rfl).ne'
  rw [condE_eq_of_on _ (fun z => z = singleLoc s) (Y i) (Y i (singleLoc s))
      (fun z hz => by rw [hz]) h1,
    condE_eq_of_on _ (fun z => z = noLoc) (Y i) (Y i noLoc) (fun z hz => by rw [hz]) h0,
    singleEffect]

omit [Fintype I] in
/-- **Locality of `Nᵢ(0)`.** Under independent assignment, [`Pr(Nᵢ(0) = 1) = ∏_{s : d(s, rᵢ) ≤ d₀}
(1 − π_s)`](goal): it depends only on the locations within `d0` of `i`, so it does not shrink as
far-away candidates are added (unlike `Pr(S = ∅)`). -/
theorem Pr_noneNear_eq (i : I) :
    (bern π hp0 hp1).Pr (NoneNear dist d0 i)
      = ∏ t, (if dist t i ≤ d0 then 1 - π t else 1) := by
  unfold FiniteDesign.Pr
  rw [(bern π hp0 hp1).E_congr (Y := fun z => ∏ t,
      (fun t (b : Bool) => if dist t i ≤ d0 then (if b then (0 : ℝ) else 1) else 1) t (z t))]
  · refine (bernoulli_E_prod π hp0 (fun s => (hp1 s).le)
      (fun t (b : Bool) => if dist t i ≤ d0 then (if b then (0 : ℝ) else 1) else 1)).trans
      (Finset.prod_congr rfl fun t _ => ?_)
    by_cases ht : dist t i ≤ d0 <;> simp [ht]
  · intro z
    unfold FiniteDesign.ind
    by_cases hz : NoneNear dist d0 i z
    · rw [if_pos hz]
      refine (Finset.prod_eq_one fun t _ => ?_).symm
      by_cases ht : dist t i ≤ d0
      · simp [ht, hz t ht]
      · simp [ht]
    · rw [if_neg hz]
      unfold NoneNear at hz
      push Not at hz
      obtain ⟨t, ht, hzt⟩ := hz
      refine (Finset.prod_eq_zero (Finset.mem_univ t) ?_).symm
      simp [ht, hzt]

omit [Fintype I] in
/-- **Locality of `Nᵢ(s)`.** Under independent assignment, [`Pr(Nᵢ(s) = 1) = π_s ∏_{s' :
d(s', rᵢ) < d(s, rᵢ)} (1 − π_{s'})`](goal) (Online Appendix 6 prints `π_s` for `π_{s'}`
inside the product). -/
theorem Pr_isNearest_eq (i : I) (s : C) :
    (bern π hp0 hp1).Pr (IsNearest dist i s)
      = π s * ∏ t, (if dist t i < dist s i then 1 - π t else 1) := by
  unfold FiniteDesign.Pr
  rw [(bern π hp0 hp1).E_congr (Y := fun z => ∏ t,
      (fun t (b : Bool) => if t = s then (if b then (1 : ℝ) else 0)
        else if dist t i < dist s i then (if b then 0 else 1) else 1) t (z t))]
  · refine (bernoulli_E_prod π hp0 (fun s => (hp1 s).le)
      (fun t (b : Bool) => if t = s then (if b then (1 : ℝ) else 0)
        else if dist t i < dist s i then (if b then 0 else 1) else 1)).trans ?_
    rw [Finset.prod_congr rfl (g := fun t => if t = s then π s
        else if dist t i < dist s i then 1 - π t else 1) (fun t _ => by
          by_cases hts : t = s
          · subst hts; simp
          · by_cases hd : dist t i < dist s i <;> simp [hts, hd])]
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s), if_pos rfl]
    congr 1
    rw [← Finset.prod_erase univ (f := fun t => if dist t i < dist s i then 1 - π t else 1)
      (a := s) (by simp)]
    exact Finset.prod_congr rfl fun t ht => by rw [if_neg (Finset.ne_of_mem_erase ht)]
  · intro z
    unfold FiniteDesign.ind
    by_cases hz : IsNearest dist i s z
    · rw [if_pos hz]
      refine (Finset.prod_eq_one fun t _ => ?_).symm
      by_cases hts : t = s
      · subst hts; simp [hz.1]
      · by_cases hd : dist t i < dist s i
        · have hzt : z t = false := by
            by_contra hzt
            exact absurd (hz.2 t (by simpa using hzt)) (not_le.mpr hd)
          simp [hts, hd, hzt]
        · simp [hts, hd]
    · rw [if_neg hz]
      unfold IsNearest at hz
      by_cases hzs : z s = true
      · have : ∃ t, z t = true ∧ dist t i < dist s i := by
          by_contra hne
          push Not at hne
          exact hz ⟨hzs, hne⟩
        obtain ⟨t, hzt, hd⟩ := this
        have hts : t ≠ s := fun h => by rw [h] at hd; exact lt_irrefl _ hd
        refine (Finset.prod_eq_zero (Finset.mem_univ t) ?_).symm
        simp [hts, hd, hzt]
      · refine (Finset.prod_eq_zero (Finset.mem_univ s) ?_).symm
        simp [hzs]

omit [Fintype I] in
/-- **`Pr(Nᵢ(s) = 1 ∣ S ∋ s)`, corrected.** Under independent assignment with [`π_s >
0`](hyp:hs), [`Pr(Nᵢ(s) = 1 ∣ S ∋ s) = ∏_{s' : d(s', rᵢ) < d(s, rᵢ)} (1 − π_{s'})`](goal); Online
Appendix 6 prints `π_s` for `π_{s'}` inside the product. -/
theorem condE_isNearest_eq (i : I) (s : C) (hs : 0 < π s) :
    condE (bern π hp0 hp1) (fun z => z s = true) (FiniteDesign.ind (IsNearest dist i s))
      = ∏ t, (if dist t i < dist s i then 1 - π t else 1) := by
  have h : (bern π hp0 hp1).Pr (fun z => z s = true) = π s := candProb_bernoulli π hp0 _ s
  unfold Statistics.DesignBased.condE
  rw [h, div_eq_iff hs.ne', mul_comm, ← Pr_isNearest_eq dist π hp0 hp1 i s]
  refine (bern π hp0 hp1).E_congr fun z => ?_
  unfold FiniteDesign.ind
  by_cases hz : IsNearest dist i s z
  · simp [hz, hz.1]
  · simp [hz]

omit [Fintype I] in
/-- **`Pr(Nᵢ(0) = 1 ∣ S ∌ s)`, corrected.** Under independent assignment, [`Pr(Nᵢ(0) = 1 ∣ S ∌ s)
= ∏_{s' ≠ s : d(s', rᵢ) ≤ d₀} (1 − π_{s'})`](goal), whether or not `s` is within `d₀` of `i`. The
printed formula has the exponent on `d(s, rᵢ)` and a factor `1/(1 − π_s)` for every `s`. -/
theorem condE_noneNear_eq (i : I) (s : C) :
    condE (bern π hp0 hp1) (fun z => z s = false) (FiniteDesign.ind (NoneNear dist d0 i))
      = ∏ t, (if t ≠ s ∧ dist t i ≤ d0 then 1 - π t else 1) := by
  have hne : (1 : ℝ) - π s ≠ 0 := sub_ne_zero.mpr (hp1 s).ne'
  have hPr : (bern π hp0 hp1).Pr (fun z => z s = false) = 1 - π s := by
    unfold FiniteDesign.Pr FiniteDesign.ind
    rw [bern, bernoulli_E_ite π hp0 _ s false (fun _ => 1)]
    simp [coinW]
  -- moving `s` out of range turns the event for `S ∖ {s}` into an unconditional one
  let dist' : C → I → ℝ := fun t j => if t = s then d0 + 1 else dist t j
  have hev : ∀ z, NoneNear dist d0 i (Function.update z s false) ↔ NoneNear dist' d0 i z := by
    intro z
    refine forall_congr' fun t => ?_
    by_cases ht : t = s
    · subst ht; simp [dist']
    · simp [dist', ht]
  have hnum : (bern π hp0 hp1).E (fun z => FiniteDesign.ind (fun z => z s = false) z
      * FiniteDesign.ind (NoneNear dist d0 i) z)
        = (1 - π s) * (bern π hp0 hp1).Pr (NoneNear dist' d0 i) := by
    rw [(bern π hp0 hp1).E_congr (Y := fun z =>
      if z s = false then FiniteDesign.ind (NoneNear dist d0 i) z else 0) (fun z => by
        unfold FiniteDesign.ind; split_ifs <;> simp_all)]
    rw [bern, bernoulli_E_ite π hp0 _ s false]
    simp only [coinW, Bool.false_eq_true, if_false]
    congr 1
    exact FiniteDesign.E_congr _ fun z => by
      unfold FiniteDesign.ind
      simp only [hev z]
  unfold Statistics.DesignBased.condE
  rw [hPr, hnum, mul_div_cancel_left₀ _ hne, Pr_noneNear_eq dist' d0 π hp0 hp1 i]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases ht : t = s
  · simp [dist', ht]
  · simp [dist', ht]

end Theorem2

/-- **Online Appendix 6's strict `Nᵢ(0)` does not identify `Yᵢ(∅)`.** One location at distance
exactly `d₀ = 1` from one individual, with effect 1: no effect beyond `d₀` holds, yet [the strict
event `Nᵢ(0)` has probability one and `E[Yᵢ ∣ Nᵢ(0) = 1] = 1/2 ≠ 0 = Yᵢ(∅)`](goal). Theorem 2
itself, with the event `d(s, rᵢ) ≤ d₀` that the paper's prose describes, is
`tauATT_eq_of_onlyNearest`. -/
theorem noneNearStrict_counterexample :
    NoEffectBeyond (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) 1
        (fun _ (z : Unit → Bool) => if z () = true then (1 : ℝ) else 0)
      ∧ (bern (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)).Pr
          (NoneNearStrict (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) 1 ()) = 1
      ∧ condE (bern (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num))
          (NoneNearStrict (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) 1 ())
          (fun z => if z () = true then (1 : ℝ) else 0) = 1 / 2 := by
  have hU : ∀ (b : Bool) (z : Unit → Bool), Function.update z () b = fun _ => b := by
    intro b z; funext u; cases u; simp
  have hstrict : ∀ z : Unit → Bool, NoneNearStrict (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) 1 () z :=
    fun z t ht => absurd ht (lt_irrefl _)
  refine ⟨fun _ _ _ _ h => absurd h (lt_irrefl _), ?_, ?_⟩
  · unfold FiniteDesign.Pr FiniteDesign.ind
    simp [hstrict]
  · unfold Statistics.DesignBased.condE FiniteDesign.Pr FiniteDesign.ind
    simp only [hstrict, if_true, one_mul, FiniteDesign.E_const, div_one]
    rw [bern, bernoulli_E_split _ _ _ ()]
    simp

/-! ### The type-mean propensity estimator -/

section TypeMean

variable {T : Type*} [DecidableEq T] (Zt : C → T)

/-- The [number of locations of the same type as `s`](goal) `n_{Z_s}`, for [location
types](hyp:Zt). -/
noncomputable def typeCount (s : C) : ℝ := ((univ.filter fun t => Zt t = Zt s).card : ℝ)

/-- The [type-mean propensity estimator](goal) `π̂_s = ∑_{s'} 1(Z_{s'} = Z_s) 1(s' ∈ S)/n_{Z_s}`
(before Theorem 4, with the intended `1(S ∋ s')`), for [location types](hyp:Zt), [an
assignment](hyp:z) and [a location](hyp:s). -/
noncomputable def typeMean (z : C → Bool) (s : C) : ℝ :=
  (∑ t, if Zt t = Zt s then (if z t = true then 1 else 0) else 0) / typeCount Zt s

/-- The [type-mean estimator as printed](goal), with `1(S ∋ s)` inside the sum. -/
noncomputable def typeMeanPrinted (z : C → Bool) (s : C) : ℝ :=
  (∑ t, if Zt t = Zt s then (if z s = true then 1 else 0) else 0) / typeCount Zt s

omit [DecidableEq C] in
lemma typeCount_pos (s : C) : 0 < typeCount Zt s := by
  unfold typeCount
  exact_mod_cast Finset.card_pos.mpr ⟨s, by simp⟩

omit [DecidableEq C] in
/-- [The printed estimator is the treatment indicator itself](goal): `π̂_s = 1(s ∈ S)`. -/
theorem typeMeanPrinted_eq (z : C → Bool) (s : C) :
    typeMeanPrinted Zt z s = if z s = true then 1 else 0 := by
  unfold typeMeanPrinted
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc := (typeCount_pos Zt s).ne'
  unfold typeCount at hc ⊢
  exact mul_div_cancel_left₀ _ hc

omit [DecidableEq C] in
/-- If [every location of the type of `s` is realized](hyp:h), [`π̂_s = 1`](goal). -/
theorem typeMean_eq_one (z : C → Bool) (s : C) (h : ∀ t, Zt t = Zt s → z t = true) :
    typeMean Zt z s = 1 := by
  unfold typeMean
  rw [Finset.sum_congr rfl (g := fun t => if Zt t = Zt s then (1 : ℝ) else 0)
    (fun t _ => by by_cases ht : Zt t = Zt s <;> simp [ht, h t])]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (typeCount_pos Zt s).ne'

omit [DecidableEq C] in
/-- A [location alone in its type](hyp:hs) that is [realized](hyp:hz) has [`π̂_s = 1`](goal). -/
theorem typeMean_singleton (z : C → Bool) (s : C) (hs : ∀ t, Zt t = Zt s → t = s)
    (hz : z s = true) : typeMean Zt z s = 1 :=
  typeMean_eq_one Zt z s fun t ht => by rw [hs t ht]; exact hz

/-- **Assumption 6(iii)** for [a propensity estimator](hyp:πhat): [with probability one, `π̂_s ∈
[0, 1 − c]` for every location](goal), under [a design](hyp:D), for [a constant](hyp:c). -/
def PropBound (D : FiniteDesign (C → Bool)) (πhat : (C → Bool) → C → ℝ) (c : ℝ) : Prop :=
  ∀ s, D.Pr (fun z => 0 ≤ πhat z s ∧ πhat z s ≤ 1 - c) = 1

/-- **The type-mean estimator does not satisfy Assumption 6(iii) without clipping.** The paper
does not claim that it does. Under independent assignment with
[`π ∈ (0, 1)`](hyp:hpos,hp1) and [at least one location](hyp:hC), for [any location
types](hyp:Zt) and [any `c > 0`](hyp:hc), [`π̂_s ≤ 1 − c` with probability one fails](goal): all
locations of a type are realized with positive probability, and then `π̂_s = 1`. -/
theorem not_propBound_typeMean (π : C → ℝ) (hp0 : ∀ s, 0 ≤ π s) (hp1 : ∀ s, π s < 1)
    (hpos : ∀ s, 0 < π s) [hC : Nonempty C] {c : ℝ} (hc : 0 < c) :
    ¬ PropBound (bern π hp0 hp1) (typeMean Zt) c := by
  intro hb
  obtain ⟨s⟩ := hC
  set D := bern π hp0 hp1
  have hB : 0 < D.Pr (fun z => typeMean Zt z s = 1) :=
    bernoulli_Pr_pos_of_mem π hp0 _ hpos hp1 _ (fun _ => true)
      (typeMean_eq_one Zt _ s fun _ _ => rfl)
  have hsplit := D.Pr_split (fun z => 0 ≤ typeMean Zt z s ∧ typeMean Zt z s ≤ 1 - c)
    (fun z => typeMean Zt z s = 1)
  have hzero : D.Pr (fun z => (0 ≤ typeMean Zt z s ∧ typeMean Zt z s ≤ 1 - c)
      ∧ typeMean Zt z s = 1) = 0 := by
    rw [D.Pr_congr _ (fun _ => False) (fun z => ⟨fun ⟨⟨_, h1⟩, h2⟩ => by linarith, False.elim⟩)]
    unfold FiniteDesign.Pr FiniteDesign.ind
    simp
  have hle : D.Pr (fun z => (0 ≤ typeMean Zt z s ∧ typeMean Zt z s ≤ 1 - c)
      ∧ ¬ typeMean Zt z s = 1) ≤ D.Pr (fun z => ¬ typeMean Zt z s = 1) :=
    D.Pr_mono _ _ fun z h => h.2
  have htot := D.Pr_split (fun _ => True) (fun z => typeMean Zt z s = 1)
  have hone : D.Pr (fun _ : C → Bool => True) = 1 := by
    unfold FiniteDesign.Pr FiniteDesign.ind
    simp
  simp only [true_and] at htot
  rw [hb s, hzero] at hsplit
  linarith

end TypeMean

end Pollmann
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Pollmann

@[deprecated (since := "2026-12-13")] alias pollmann_thm1_iii := E_tauTilde_eq_tauMarg
@[deprecated (since := "2026-12-13")] alias pollmann_thm1_ii := E_tauTilde_eq_tauATT_of_additiveSep
@[deprecated (since := "2026-12-13")] alias pollmann_thm2 := tauATT_eq_of_onlyNearest

end ExperimentLib.Pollmann
