module

public import ExperimentLib.Papers.SaintJacquesSorensonChenXu.Setting
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Saint-Jacques, Sorenson, Chen, and Xu (2019): the lift model

The model of [saintjacques2019messaging], §4.3 and the appendix. Treated members multiply their
messages to treated recipients by `1 + q₁` and to control recipients by `1 + q₂`, and every new
message draws a response with rate `α`. With `C` the all-control total, the expected class totals
are

* `M_TT = p² C (1 + q₁/(1 - α))`,
* `M_TC = p(1-p) C (1 + q₂/(1 - α²))`, `M_CT = p(1-p) C (1 + q₂ α/(1 - α²))`,
* `M_CC = (1-p)² C`,

and they are the Bernoulli expectations of a dyadic outcome with these class lifts
(`liftModel_E`). The printed appendix omits the baseline `1 +` in its contrast displays; its own
`MS_C` and `MR_C` displays and its final formulas need it. Propositions 1 and 2 are stated with
`q₁ = (1 + u) q₂`, the parametrization their proof uses.

## Main definitions

* `mTT`, `mTC`, `mCT`, `mCC`: the model's class totals; `classLift` the class lifts.
* `pctLift`: equations (22) and (23), `(A/n_A)/(B/n_B) - 1`; `liftSend`, `liftRecv` in the model.
* `affinityContrast`, `affinityContrast4`: the §3 contrast and its repair.

## Main results

* `eq20_geometric`, `fullRolloutLift`: the total lift `q₁/(1-α)`.
* `eq21_printed_counterexample`, `eq21_corrected`; `alpha_model`: equation (18) recovers `α`.
* `liftSend_closed`, `liftRecv_closed`: exact send and receive lifts.
* `prop1_isBigO` and `prop1_printed_u_counterexample`: Proposition 1 holds to `O(q₂²)` with
  `u = q₁/q₂ - 1` and fails with the printed `u = q₂/q₁ - 1`.
* `prop1_total_lift`: at `p = 1/2` or `u = 0` the sum of lifts is `q₁/(1-α) + O(q₂²)`.
* `remark_prop1_half`, `remark_prop1_under`, `remark_prop1_over`.
* `prop2_tendsto`, `prop2_printed_counterexample`, `prop2_tendsto_alpha`.
* `affinityContrast_no_affinity`, `affinityContrast4_eq`, `affinityContrast4_eq_zero_iff`.

## References

* [saintjacques2019messaging]
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Causalean.Experimentation.DesignBased
open ExperimentLib ExperimentLib.Dyadic

namespace SaintJacquesSorensonChenXu

/-! ### The model -/

/-- The [expected TT total](goal) at [ramp `p`](hyp:p), [response rate `α`](hyp:α),
[instant lift `q₁`](hyp:q₁) and [baseline `C`](hyp:C). -/
noncomputable def mTT (p α q₁ C : ℝ) : ℝ := p ^ 2 * C * (1 + q₁ / (1 - α))

/-- The [expected TC total](goal) with [instant lift `q₂` to control](hyp:q₂). -/
noncomputable def mTC (p α q₂ C : ℝ) : ℝ := p * (1 - p) * C * (1 + q₂ / (1 - α ^ 2))

/-- The [expected CT total](goal): responses of control members to the extra TC messages. -/
noncomputable def mCT (p α q₂ C : ℝ) : ℝ := p * (1 - p) * C * (1 + q₂ * α / (1 - α ^ 2))

/-- The [expected CC total](goal), undisturbed. -/
def mCC (p C : ℝ) : ℝ := (1 - p) ^ 2 * C

/-- The [lift of each class](goal) in the model. -/
noncomputable def classLift (α q₁ q₂ : ℝ) : Bool → Bool → ℝ
  | true, true => q₁ / (1 - α)
  | true, false => q₂ / (1 - α ^ 2)
  | false, true => q₂ * α / (1 - α ^ 2)
  | false, false => 0

variable {U : Type*} [Fintype U] [DecidableEq U] in
/-- **The model is an expectation.** For [baseline messages `m`](hyp:m) multiplied by `1 +` the
class lift, [the Bernoulli(`p`) class expectations are the model's totals with
`C = ∑_{i ≠ j} m_ij`](goal). -/
theorem liftModel_E (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (α q₁ q₂ : ℝ) (m : U → U → ℝ) :
    let Y : PairOut U := fun i j a b => m i j * (1 + classLift α q₁ q₂ a b)
    let E := fun a b => (bern p hp0 hp1).E (classTotal (fun i j z => Y i j (z i) (z j)) a b)
    E true true = mTT p α q₁ (pairTotal m) ∧ E true false = mTC p α q₂ (pairTotal m) ∧
      E false true = mCT p α q₂ (pairTotal m) ∧ E false false = mCC p (pairTotal m) := by
  intro Y E
  have hmul : ∀ c : ℝ, pairTotal (fun i j => m i j * c) = pairTotal m * c := fun c => by
    simp only [pairTotal, sum_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [E] <;> rw [E_classTotal_pairOut p hp0 hp1 Y] <;>
    simp only [Y, hmul, coinW, classLift, mTT, mTC, mCT, mCC, ite_true, Bool.false_eq_true,
      ite_false] <;> ring

/-! ### Equations (20) and (21) -/

/-- **Equation (20).** For [a response rate `|α| < 1`](hyp:hα), [`q₁ (1 + α + α² + ⋯) =
q₁/(1-α)`](goal). -/
theorem eq20_geometric (α q₁ : ℝ) (hα : |α| < 1) : q₁ * ∑' k : ℕ, α ^ k = q₁ / (1 - α) := by
  rw [tsum_geometric_of_abs_lt_one hα, div_eq_mul_inv]

/-- **Equation (20)** in the model: [the lift of a full rollout over no rollout is
`q₁/(1-α)`](goal). -/
theorem fullRolloutLift (α q₁ C : ℝ) (hC : C ≠ 0) : mTT 1 α q₁ C / mCC 0 C - 1 = q₁ / (1 - α) := by
  unfold mTT mCC
  field_simp
  ring

/-- **Equation (21), as printed, is false**: at `p = 1/2`, `α = 0`, `q₁ = 1`, `C = 1`,
[`M_TT ≠ (q₁/(1-α)) (p²/(1-p²)) M_CC`](goal). -/
theorem eq21_printed_counterexample :
    mTT (1 / 2) 0 1 1 ≠ 1 / (1 - 0) * ((1 / 2) ^ 2 / (1 - (1 / 2) ^ 2)) * mCC (1 / 2) 1 := by
  unfold mTT mCC
  norm_num

/-- **Equation (21), corrected.** For [`p ≠ 1`](hyp:hp1), [`M_TT = (1 + q₁/(1-α))
(p²/(1-p)²) M_CC`](goal). -/
theorem eq21_corrected (p α q₁ C : ℝ) (hp1 : p ≠ 1) :
    mTT p α q₁ C = (1 + q₁ / (1 - α)) * (p ^ 2 / (1 - p) ^ 2) * mCC p C := by
  have : (1 - p) ≠ 0 := sub_ne_zero.mpr hp1.symm
  unfold mTT mCC
  field_simp

/-- **Equation (18)** in the model: for [an effective treatment `q₂ ≠ 0`](hyp:hq), [extra CT
messages over extra TC messages, each net of the placebo total `p(1-p) C`, is `α`](goal). -/
theorem alpha_model (p α q₂ C : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hα : α ^ 2 < 1) (hC : C ≠ 0)
    (hq : q₂ ≠ 0) :
    (mCT p α q₂ C - p * (1 - p) * C) / (mTC p α q₂ C - p * (1 - p) * C) = α := by
  have hD : 1 - α ^ 2 ≠ 0 := by linarith
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hp' : 1 - p ≠ 0 := h1
  have e1 : p * (1 - p) * C * (1 + q₂ * α / (1 - α ^ 2)) - p * (1 - p) * C
      = p * (1 - p) * C * q₂ / (1 - α ^ 2) * α := by ring
  have e2 : p * (1 - p) * C * (1 + q₂ / (1 - α ^ 2)) - p * (1 - p) * C
      = p * (1 - p) * C * q₂ / (1 - α ^ 2) := by ring
  have hne : p * (1 - p) * C * q₂ / (1 - α ^ 2) ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hp') hC) hq
    exact div_ne_zero this hD
  unfold mCT mTC
  rw [e1, e2, mul_div_cancel_left₀ _ hne]

/-! ### Equations (22) and (23): percentage lifts -/

/-- **Equations (22) and (23).** The [percentage lift](goal) `(A/n_A)/(B/n_B) - 1` of [a total
`A` over `n_A` units](hyp:a,na) against [a total `B` over `n_B` units](hyp:b,nb). -/
noncomputable def pctLift (a na b nb : ℝ) : ℝ := (a / na) / (b / nb) - 1

/-- With group sizes `n_T = p n` and `n_C = (1-p) n`, [the population size `n`
cancels](goal). -/
theorem pctLift_scale (a b p n : ℝ) (hn : n ≠ 0) :
    pctLift a (p * n) b ((1 - p) * n) = pctLift a p b (1 - p) := by
  unfold pctLift
  rw [div_mul_eq_div_div, div_mul_eq_div_div, div_div_div_cancel_right₀ hn]

/-- **Equation (22)** in the model: the [send lift](goal) `(MS_T/p)/(MS_C/(1-p)) - 1`, with
`MS_T = M_TT + M_TC` and `MS_C = M_CT + M_CC`. -/
noncomputable def liftSend (p α q₁ q₂ C : ℝ) : ℝ :=
  pctLift (mTT p α q₁ C + mTC p α q₂ C) p (mCT p α q₂ C + mCC p C) (1 - p)

/-- **Equation (23)** in the model: the [receive lift](goal) `(MR_T/p)/(MR_C/(1-p)) - 1`, with
`MR_T = M_TT + M_CT` and `MR_C = M_TC + M_CC`. -/
noncomputable def liftRecv (p α q₁ q₂ C : ℝ) : ℝ :=
  pctLift (mTT p α q₁ C + mCT p α q₂ C) p (mTC p α q₂ C + mCC p C) (1 - p)

lemma one_sub_ne_of_sq_lt {α : ℝ} (hα : α ^ 2 < 1) : 1 - α ≠ 0 := by
  have : α < 1 := by nlinarith
  linarith

lemma one_sub_sq_ne_of_sq_lt {α : ℝ} (hα : α ^ 2 < 1) : 1 - α ^ 2 ≠ 0 := by
  linarith

/-- **Exact send lift.** With `q₁ = (1+u) q₂`, [`Δ_send = q₂ (1 + pu(1+α)) / (1 - α² + p q₂ α)`
](goal), for [`p ∈ (0,1)`](hyp:hp0,hp1), [`α² < 1`](hyp:hα), [`C ≠ 0`](hyp:hC) and
[a nonzero denominator](hyp:hden). -/
theorem liftSend_closed (p α u q C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1)
    (hC : C ≠ 0) (hden : 1 - α ^ 2 + p * q * α ≠ 0) :
    liftSend p α ((1 + u) * q) q C = q * (1 + p * u * (1 + α)) / (1 - α ^ 2 + p * q * α) := by
  have h1 := one_sub_ne_of_sq_lt hα
  have hD := one_sub_sq_ne_of_sq_lt hα
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hS : (mTT p α ((1 + u) * q) C + mTC p α q C) / p
      = C * (1 - α ^ 2 + q * (1 + p * α + p * u * (1 + α))) / (1 - α ^ 2) := by
    unfold mTT mTC
    field_simp
    ring
  have hT : (mCT p α q C + mCC p C) / (1 - p) = C * (1 - α ^ 2 + p * q * α) / (1 - α ^ 2) := by
    unfold mCT mCC
    field_simp
    ring
  rw [liftSend, pctLift, hS, hT, div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ hC,
    div_sub_one hden]
  congr 1
  ring

/-- **Exact receive lift.** With `q₁ = (1+u) q₂`, [`Δ_recv = q₂ (α + pu(1+α)) / (1 - α² + p q₂)`
](goal); the appendix prints the denominator `1 - α² + p q₂ α`. -/
theorem liftRecv_closed (p α u q C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1)
    (hC : C ≠ 0) (hden : 1 - α ^ 2 + p * q ≠ 0) :
    liftRecv p α ((1 + u) * q) q C = q * (α + p * u * (1 + α)) / (1 - α ^ 2 + p * q) := by
  have h1 := one_sub_ne_of_sq_lt hα
  have hD := one_sub_sq_ne_of_sq_lt hα
  have hp : p ≠ 0 := hp0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  have hS : (mTT p α ((1 + u) * q) C + mCT p α q C) / p
      = C * (1 - α ^ 2 + q * (p + α + p * u * (1 + α))) / (1 - α ^ 2) := by
    unfold mTT mCT
    field_simp
    ring
  have hT : (mTC p α q C + mCC p C) / (1 - p) = C * (1 - α ^ 2 + p * q) / (1 - α ^ 2) := by
    unfold mTC mCC
    field_simp
    ring
  rw [liftRecv, pctLift, hS, hT, div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ hC,
    div_sub_one hden]
  congr 1
  ring

/-! ### Proposition 1 -/

/-- **Proposition 1** (with `u = q₁/q₂ - 1`, as its proof uses). For [`p ∈ (0,1)`](hyp:hp0,hp1),
[`α² < 1`](hyp:hα), [`C ≠ 0`](hyp:hC) and [`u ≠ -1`](hyp:hu), as `q₂ → 0` with `q₁ = (1+u) q₂`,
[`Δ_send + Δ_recv = (q₁/(1-α)) (1+2pu)/(1+u) + O(q₂²)`](goal). -/
theorem prop1_isBigO (p α u C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1) (hC : C ≠ 0)
    (hu : 1 + u ≠ 0) :
    (fun q : ℝ => liftSend p α ((1 + u) * q) q C + liftRecv p α ((1 + u) * q) q C
        - (1 + u) * q / (1 - α) * ((1 + 2 * p * u) / (1 + u))) =O[𝓝 0] fun q => q ^ 2 := by
  have h1 := one_sub_ne_of_sq_lt hα
  have hD := one_sub_sq_ne_of_sq_lt hα
  have hc1 : ContinuousAt (fun q : ℝ => 1 - α ^ 2 + p * q * α) 0 := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ => 1 - α ^ 2 + p * q) 0 := by fun_prop
  have ev1 : ∀ᶠ q in 𝓝 (0 : ℝ), 1 - α ^ 2 + p * q * α ≠ 0 :=
    hc1.eventually_ne (by simpa using hD)
  have ev2 : ∀ᶠ q in 𝓝 (0 : ℝ), 1 - α ^ 2 + p * q ≠ 0 := hc2.eventually_ne (by simpa using hD)
  let r : ℝ → ℝ := fun q =>
    -(p * α * (1 + p * u * (1 + α))) / ((1 - α ^ 2) * (1 - α ^ 2 + p * q * α))
      - p * (α + p * u * (1 + α)) / ((1 - α ^ 2) * (1 - α ^ 2 + p * q))
  have hr : ContinuousAt r 0 :=
    (continuousAt_const.div (continuousAt_const.mul hc1) (by simpa using hD)).sub
      (continuousAt_const.div (continuousAt_const.mul hc2) (by simpa using hD))
  have heq : (fun q : ℝ => liftSend p α ((1 + u) * q) q C + liftRecv p α ((1 + u) * q) q C
      - (1 + u) * q / (1 - α) * ((1 + 2 * p * u) / (1 + u))) =ᶠ[𝓝 0] fun q => q ^ 2 * r q := by
    filter_upwards [ev1, ev2] with q e1 e2
    rw [liftSend_closed p α u q C hp0 hp1 hα hC e1, liftRecv_closed p α u q C hp0 hp1 hα hC e2]
    simp only [r]
    have h2 : 1 + α ≠ 0 := fun h => hD (by
      have : α = -1 := by linarith
      subst this; norm_num)
    generalize hd1 : 1 - α ^ 2 + p * q * α = d1 at *
    generalize hd2 : 1 - α ^ 2 + p * q = d2 at *
    field_simp
    subst hd1 hd2
    ring
  have hbig : (fun q : ℝ => q ^ 2 * r q) =O[𝓝 0] fun q => q ^ 2 := by
    simpa using (isBigO_refl (fun q : ℝ => q ^ 2) (𝓝 0)).mul (hr.tendsto.isBigO_one ℝ)
  exact hbig.congr' heq.symm EventuallyEq.rfl

/-- **Proposition 1, the two recommended cases.** With [equal traffic `p = 1/2` or no affinity
`u = 0`](hyp:h), [the sum of the send and receive lifts is the total lift `q₁/(1-α)` up to
`O(q₂²)`](goal). -/
theorem prop1_total_lift (p α u C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1) (hC : C ≠ 0)
    (hu : 1 + u ≠ 0) (h : p = 1 / 2 ∨ u = 0) :
    (fun q : ℝ => liftSend p α ((1 + u) * q) q C + liftRecv p α ((1 + u) * q) q C
        - (1 + u) * q / (1 - α)) =O[𝓝 0] fun q => q ^ 2 := by
  have hf : (1 + 2 * p * u) / (1 + u) = 1 := by
    rw [div_eq_one_iff_eq hu]
    rcases h with rfl | rfl <;> ring
  simpa only [hf, mul_one] using prop1_isBigO p α u C hp0 hp1 hα hC hu

/-- `c q = O(q²)` at `0` forces `c = 0`. -/
lemma eq_zero_of_mul_isBigO_sq {c : ℝ} (h : (fun q : ℝ => c * q) =O[𝓝 0] fun q => q ^ 2) :
    c = 0 := by
  by_contra hc
  have ho : (fun q : ℝ => c * q) =o[𝓝 0] fun q => q :=
    h.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2))
  have ho' : (fun q : ℝ => q) =o[𝓝 0] fun q => q := by
    simpa [← mul_assoc, inv_mul_cancel₀ hc] using ho.const_mul_left c⁻¹
  refine isLittleO_irrefl ?_ ho'
  exact (Filter.Eventually.frequently (self_mem_nhdsWithin : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] 0)).filter_mono
    nhdsWithin_le_nhds

/-- **Proposition 1 with the printed `u = q₂/q₁ - 1` is false.** At `p = 1/4`, `α = 0`, `C = 1`
and `q₁ = 2 q₂`, [the sum of lifts minus the printed approximation is not `O(q₂²)`](goal): the
printed approximation is `3 q₂`, the sum is `(3/2) q₂ + O(q₂²)`. -/
theorem prop1_printed_u_counterexample :
    ¬ (fun q : ℝ => liftSend (1 / 4) 0 (2 * q) q 1 + liftRecv (1 / 4) 0 (2 * q) q 1
        - 2 * q / (1 - 0) * ((1 + 2 * (1 / 4) * (q / (2 * q) - 1)) / (1 + (q / (2 * q) - 1))))
        =O[𝓝 0] fun q => q ^ 2 := by
  intro h
  have h1 := prop1_isBigO (1 / 4) 0 1 1 (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    (by norm_num)
  have h2 := h1.sub h
  have hlin : (fun q : ℝ => (3 / 2 : ℝ) * q) =O[𝓝 0] fun q => q ^ 2 := by
    refine h2.congr' (Eventually.of_forall fun q => ?_) EventuallyEq.rfl
    have h11 : ((1 : ℝ) + 1) * q = 2 * q := by ring
    simp only [h11]
    by_cases hq : q = 0
    · simp [hq]
    · have : q / (2 * q) = 1 / 2 := by field_simp
      rw [this]
      norm_num
      ring
  exact absurd (eq_zero_of_mul_isBigO_sq hlin) (by norm_num)

/-- **Remark after Proposition 1.** At [`p = 1/2`](goal), the factor `(1+2pu)/(1+u)` is `1`, so
the approximation is the corrected lift whatever [the affinity `u ≠ -1`](hyp:hu). -/
theorem remark_prop1_half (u : ℝ) (hu : 1 + u ≠ 0) : (1 + 2 * (1 / 2) * u) / (1 + u) = 1 := by
  rw [div_eq_one_iff_eq hu]
  ring

/-- **Remark after Proposition 1: under-estimation.** For [`u > -1`](hyp:hu), with [`p` below
one half and positive affinity, or `p` above one half and negative affinity](hyp:h), [the factor
`(1+2pu)/(1+u)` is below `1`](goal), so the approximation under-estimates a positive total lift.
-/
theorem remark_prop1_under (p u : ℝ) (hu : -1 < u)
    (h : (p < 1 / 2 ∧ 0 < u) ∨ (1 / 2 < p ∧ u < 0)) : (1 + 2 * p * u) / (1 + u) < 1 := by
  rw [div_lt_one (by linarith)]
  rcases h with ⟨hp, hu'⟩ | ⟨hp, hu'⟩ <;> nlinarith

/-- **Remark after Proposition 1: over-estimation**, in the other two cases. -/
theorem remark_prop1_over (p u : ℝ) (hu : -1 < u)
    (h : (p < 1 / 2 ∧ u < 0) ∨ (1 / 2 < p ∧ 0 < u)) : 1 < (1 + 2 * p * u) / (1 + u) := by
  rw [one_lt_div (by linarith)]
  rcases h with ⟨hp, hu'⟩ | ⟨hp, hu'⟩ <;> nlinarith

/-! ### Proposition 2 -/

/-- **Proposition 2, corrected.** For [`p ∈ (0,1)`](hyp:hp0,hp1), [`α² < 1`](hyp:hα),
[`C ≠ 0`](hyp:hC) and [`1 + pu(1+α) ≠ 0`](hyp:hA), as `q₂ → 0` with `q₁ = (1+u) q₂`, [the ratio
`Δ_recv/Δ_send` tends to `(α + pu(1+α))/(1 + pu(1+α))`](goal). -/
theorem prop2_tendsto (p α u C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1) (hC : C ≠ 0)
    (hA : 1 + p * u * (1 + α) ≠ 0) :
    Tendsto (fun q : ℝ => liftRecv p α ((1 + u) * q) q C / liftSend p α ((1 + u) * q) q C)
      (𝓝[≠] 0) (𝓝 ((α + p * u * (1 + α)) / (1 + p * u * (1 + α)))) := by
  have hD := one_sub_sq_ne_of_sq_lt hα
  have hc1 : ContinuousAt (fun q : ℝ => 1 - α ^ 2 + p * q * α) 0 := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ => 1 - α ^ 2 + p * q) 0 := by fun_prop
  have ev1 : ∀ᶠ q in 𝓝 (0 : ℝ), 1 - α ^ 2 + p * q * α ≠ 0 :=
    hc1.eventually_ne (by simpa using hD)
  have ev2 : ∀ᶠ q in 𝓝 (0 : ℝ), 1 - α ^ 2 + p * q ≠ 0 := hc2.eventually_ne (by simpa using hD)
  let g : ℝ → ℝ := fun q => (α + p * u * (1 + α)) * (1 - α ^ 2 + p * q * α) /
    ((1 + p * u * (1 + α)) * (1 - α ^ 2 + p * q))
  have hg : ContinuousAt g 0 :=
    (continuousAt_const.mul hc1).div (continuousAt_const.mul hc2) (by simpa using ⟨hA, hD⟩)
  have hg0 : g 0 = (α + p * u * (1 + α)) / (1 + p * u * (1 + α)) := by
    simp only [g, mul_zero, zero_mul, add_zero]
    rw [mul_div_mul_right _ _ hD]
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 ((α + p * u * (1 + α)) / (1 + p * u * (1 + α)))) :=
    hg0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ev1, nhdsWithin_le_nhds ev2]
    with q hq e1 e2
  rw [liftSend_closed p α u q C hp0 hp1 hα hC e1, liftRecv_closed p α u q C hp0 hp1 hα hC e2]
  have hq' : q ≠ 0 := hq
  simp only [g]
  generalize 1 - α ^ 2 + p * q * α = d1 at *
  generalize 1 - α ^ 2 + p * q = d2 at *
  field_simp

/-- **Proposition 2 as printed is false**: at `p = 1/2`, `α = 0`, `u = 1`, `C = 1`, [the ratio
does not tend to the printed `(α + puα)/(1 + puα) = 0`](goal); its limit is `1/3`. -/
theorem prop2_printed_counterexample :
    ¬ Tendsto (fun q : ℝ => liftRecv (1 / 2) 0 ((1 + 1) * q) q 1
        / liftSend (1 / 2) 0 ((1 + 1) * q) q 1)
      (𝓝[≠] 0) (𝓝 ((0 + 1 / 2 * 1 * 0) / (1 + 1 / 2 * 1 * 0))) := by
  intro h
  have h2 := prop2_tendsto (1 / 2) 0 1 1 (by norm_num) (by norm_num) (by norm_num) one_ne_zero
    (by norm_num)
  have := tendsto_nhds_unique h2 h
  norm_num at this

/-- **Proposition 2 with no affinity.** At [`u = 0`](goal), the ratio of lifts tends to `α`. -/
theorem prop2_tendsto_alpha (p α C : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hα : α ^ 2 < 1)
    (hC : C ≠ 0) :
    Tendsto (fun q : ℝ => liftRecv p α ((1 + 0) * q) q C / liftSend p α ((1 + 0) * q) q C)
      (𝓝[≠] 0) (𝓝 α) := by
  simpa using prop2_tendsto p α 0 C hp0 hp1 hα hC (by simp)

/-! ### The §3 affinity contrast -/

/-- The [§3 affinity contrast](goal)
`((1-p)²/p²) E M_TT - ((1-p)/(2p)) E (M_TC + M_CT)` of [class expectations](hyp:tt,tc,ct). -/
noncomputable def affinityContrast (p tt tc ct : ℝ) : ℝ :=
  (1 - p) ^ 2 / p ^ 2 * tt - (1 - p) / (2 * p) * (tc + ct)

/-- The [four-class affinity contrast](goal)
`((1-p)²/p²) E M_TT - ((1-p)/p) E (M_TC + M_CT) + E M_CC`. -/
noncomputable def affinityContrast4 (p tt tc ct cc : ℝ) : ℝ :=
  (1 - p) ^ 2 / p ^ 2 * tt - (1 - p) / p * (tc + ct) + cc

/-- **The §3 affinity contrast under no affinity.** With [`q₁ = q₂ = q`](hyp:q), [the contrast
is `(1-p)² C q / (2(1-α))`](goal), not zero. -/
theorem affinityContrast_no_affinity (p α q C : ℝ) (hp0 : p ≠ 0) (hα : α ^ 2 < 1) :
    affinityContrast p (mTT p α q C) (mTC p α q C) (mCT p α q C)
      = (1 - p) ^ 2 * C * q / (2 * (1 - α)) := by
  have h1 := one_sub_ne_of_sq_lt hα
  have hD := one_sub_sq_ne_of_sq_lt hα
  have h2 : 1 + α ≠ 0 := fun h => hD (by
    have : α = -1 := by linarith
    subst this; norm_num)
  unfold affinityContrast mTT mTC mCT
  field_simp
  ring

/-- Under no affinity and [an effective treatment](hyp:hq), [the §3 contrast is nonzero](goal). -/
theorem affinityContrast_no_affinity_ne (p α q C : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hα : α ^ 2 < 1) (hC : C ≠ 0) (hq : q ≠ 0) :
    affinityContrast p (mTT p α q C) (mTC p α q C) (mCT p α q C) ≠ 0 := by
  rw [affinityContrast_no_affinity p α q C hp0 hα]
  have h1 := one_sub_ne_of_sq_lt hα
  have : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  positivity

/-- **The §3 contrast, repaired.** [The four-class contrast is `(1-p)² C (q₁ - q₂)/(1-α)`](goal).
-/
theorem affinityContrast4_eq (p α q₁ q₂ C : ℝ) (hp0 : p ≠ 0) (hα : α ^ 2 < 1) :
    affinityContrast4 p (mTT p α q₁ C) (mTC p α q₂ C) (mCT p α q₂ C) (mCC p C)
      = (1 - p) ^ 2 * C * (q₁ - q₂) / (1 - α) := by
  have h1 := one_sub_ne_of_sq_lt hα
  have hD := one_sub_sq_ne_of_sq_lt hα
  have h2 : 1 + α ≠ 0 := fun h => hD (by
    have : α = -1 := by linarith
    subst this; norm_num)
  unfold affinityContrast4 mTT mTC mCT mCC
  field_simp
  ring

/-- **The repaired contrast detects affinity.** For [`p ∉ {0, 1}`](hyp:hp0,hp1) and
[`C ≠ 0`](hyp:hC), [the four-class contrast is zero if and only if `q₁ = q₂`](goal). -/
theorem affinityContrast4_eq_zero_iff (p α q₁ q₂ C : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hα : α ^ 2 < 1) (hC : C ≠ 0) :
    affinityContrast4 p (mTT p α q₁ C) (mTC p α q₂ C) (mCT p α q₂ C) (mCC p C) = 0 ↔ q₁ = q₂ := by
  rw [affinityContrast4_eq p α q₁ q₂ C hp0 hα]
  have h1 := one_sub_ne_of_sq_lt hα
  have : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  simp [div_eq_zero_iff, h1, hC, this, sub_eq_zero]

end SaintJacquesSorensonChenXu
