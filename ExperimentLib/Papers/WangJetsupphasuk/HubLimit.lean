/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): Theorems 1 and 2 are false under the displayed
assumptions. See `docs/notes/wang-jetsupphasuk-proof-check.md`.

In the hub design of `HubExample.lean` the first-period treatment of one unit is a confounder of
every pair member's second treatment. Assumptions 1 to 5 hold, the propensity is known
(Assumption 6), and proximity neighborhoods within any bandwidth below `N` have at most two units.

* `thm1_false`: the conditions of Theorem 1 hold, and the standardized estimator is not
  asymptotically normal: `m(1, 1)'β̂` stays at least `1/8` away from its target `1/2` with
  probability tending to one.
* `thm2_false`: the conditions of Theorem 2 hold for every bandwidth between `2` and `N − 1`, and
  the HAC estimator with the positive-part kernel falls short of the variance by any fixed amount
  with probability tending to one.
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.HubEstimator
public import ExperimentLib.ForMathlib.LinearAlgebra.Matrix.PosPart
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Probability.Distributions.StdNormal.Basic

@[expose] public section

open scoped BigOperators Classical Matrix Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib
namespace WangJetsupphasuk

variable {n : ℕ}

lemma hub_card (n : ℕ) : (Fintype.card (HubUnit n) : ℝ) = 2 * n + 1 := by
  simp [Fintype.card_option, Fintype.card_prod]; ring

/-- The [target `β(0)`](goal) of the hub design. -/
noncomputable def hubBetaTrue : Fin 4 → ℝ := ![1 / 2, 0, 0, 0]

/-- [`m(a)'β(0) = μ(a; 0)`](goal) for every history: every AMR is `1/2`. -/
theorem hub_amr (n : ℕ) (a : Fin 2 → Bool) :
    msm a ⬝ᵥ hubBetaTrue = amr (hubDesign n) hubY (ownSet n) a := by
  have hL : msm a ⬝ᵥ hubBetaTrue = 1 / 2 := by
    simp [msm, hubBetaTrue, dotProduct, Fin.sum_univ_four]
  have hU : ∀ j : HubUnit n, amrUnit (hubDesign n) hubY (ownSet n) j a = 1 / 2 := by
    intro j
    have h1 : amrUnit (hubDesign n) hubY (ownSet n) j a
        = (hubDesign n).E (fun ω => hubY j (Function.update ω j a)) := by
      simp [amrUnit, proxAvg, ownSet, margPO]
    rw [h1]
    obtain _ | ⟨r, s⟩ := j
    · simp [hubY]
    · have hne : (some (r, !s) : HubUnit n) ≠ some (r, s) := by cases s <;> simp
      have h2 : ∀ ω : HubHist n, hubY (some (r, s)) (Function.update ω (some (r, s)) a)
          = (fun c => if a 1 = c then (0 : ℝ) else 1) (ω (some (r, !s)) 1) := by
        intro ω
        simp only [hubY, Function.update_self, Function.update_of_ne hne]
      rw [FiniteDesign.E_congr _ h2, hubDesign_E,
        condHub_E_apply true (some (r, !s)) 1 (fun c => if a 1 = c then (0 : ℝ) else 1),
        condHub_E_apply false (some (r, !s)) 1 (fun c => if a 1 = c then (0 : ℝ) else 1)]
      simp only [hubCoin, coinDesign_E, hubProb]
      cases a 1 <;> norm_num
  unfold amr
  simp only [hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (HubUnit n) : ℝ) ≠ 0 := by rw [hub_card]; positivity
  rw [hL]; field_simp

/-- The [normalized variance matrix](goal) `Σ_N(0) = N Var(β̂(0))` of the hub design. -/
noncomputable def hubSigma (n : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k l => (Fintype.card (HubUnit n) : ℝ)
    * (hubDesign n).Cov (fun ω => hubBeta ω k) (fun ω => hubBeta ω l)

/-- `m(1, 1)'Σ_N m(1, 1) = N Var(m(1, 1)'β̂)`. -/
lemma quad_hubSigma (n : ℕ) : cOne ⬝ᵥ (hubSigma n).mulVec cOne
    = (Fintype.card (HubUnit n) : ℝ) * (hubDesign n).Var hubR := by
  have h : (hubDesign n).Var hubR = ∑ k, ∑ l, cOne k * cOne l
      * (hubDesign n).Cov (fun ω => hubBeta ω k) (fun ω => hubBeta ω l) :=
    (hubDesign n).Var_linear_comb univ cOne (fun k ω => hubBeta ω k)
  rw [h]
  simp only [dotProduct, Matrix.mulVec, hubSigma, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Inconsistency**: [the fitted AMR is within `1/8` of its target with probability at most
`10000/n`](goal). -/
theorem hub_near_prob (hn : 4 ≤ n) :
    (hubDesign n).Pr (fun ω => |hubR ω - 1 / 2| < 1 / 8) ≤ 10000 / n := by
  refine ((hubDesign n).Pr_mono _ (fun ω => ¬ HubGood ω) fun ω hω hg => ?_).trans
    (hub_good_prob (by omega))
  have h := good_hubR hn hg.1 hg.2
  rw [abs_lt] at hω
  cases hb : ω none 0
  · linarith [h.2 hb]
  · linarith [h.1 hb]

lemma tendsto_const_div (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **The standardized estimate is not asymptotically normal**: [the distribution functions of
`√N (m'β̂ − m'β)/√(m'Σ_N m)`, for `m = m(1, 1)`, do not converge to the standard normal's](goal). -/
theorem hub_not_normal : ¬ ∀ t : ℝ, Tendsto (fun n : ℕ => (hubDesign n).Pr (fun ω =>
      Real.sqrt (Fintype.card (HubUnit n)) * (cOne ⬝ᵥ (hubBeta ω - hubBetaTrue))
        / Real.sqrt (cOne ⬝ᵥ (hubSigma n).mulVec cOne) ≤ t)) atTop
      (𝓝 (ProbabilityTheory.stdNormalCDF t)) := by
  intro h
  have hdiff := (h (1 / 16)).sub (h (-(1 / 16)))
  have hlim : Tendsto (fun n : ℕ => (10000 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div _
  have hle := le_of_tendsto_of_tendsto hdiff hlim (by
    filter_upwards [eventually_ge_atTop 20000] with n hn
    set N : ℝ := (Fintype.card (HubUnit n) : ℝ) with hN
    have hN0 : 0 < N := by rw [hN, hub_card]; positivity
    set X : HubHist n → ℝ := fun ω => Real.sqrt N * (cOne ⬝ᵥ (hubBeta ω - hubBetaTrue))
        / Real.sqrt (cOne ⬝ᵥ (hubSigma n).mulVec cOne) with hX
    have hsub : (hubDesign n).Pr (fun ω => X ω ≤ 1 / 16)
        - (hubDesign n).Pr (fun ω => X ω ≤ -(1 / 16))
        ≤ (hubDesign n).Pr (fun ω => |hubR ω - 1 / 2| < 1 / 8) := by
      unfold FiniteDesign.Pr
      rw [← FiniteDesign.E_sub]
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ ((hubDesign n).p_nonneg ω)
      by_cases h1 : X ω ≤ 1 / 16
      · by_cases h2 : X ω ≤ -(1 / 16)
        · simp only [FiniteDesign.ind, h1, h2, if_true, sub_self]; split_ifs <;> norm_num
        · push Not at h2
          have hV := hub_var_ge hn
          have hV1 := hub_var_le (n := n)
          have hXe : X ω = (hubR ω - 1 / 2) / Real.sqrt ((hubDesign n).Var hubR) := by
            have hc : cOne ⬝ᵥ (hubBeta ω - hubBetaTrue) = hubR ω - 1 / 2 := by
              rw [dotProduct_sub, ← hubR]
              congr 1
              simp [cOne, msm, hubBetaTrue, dotProduct, Fin.sum_univ_four]
            simp only [hX]
            rw [hc, quad_hubSigma, Real.sqrt_mul hN0.le]
            have : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
            field_simp
          have hs0 : 0 < Real.sqrt ((hubDesign n).Var hubR) := Real.sqrt_pos.2 (by linarith)
          have hs1 : Real.sqrt ((hubDesign n).Var hubR) ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hV1
          rw [hXe] at h1 h2
          rw [div_le_iff₀ hs0] at h1
          rw [lt_div_iff₀ hs0] at h2
          have h3 : |hubR ω - 1 / 2| < 1 / 8 := by rw [abs_lt]; constructor <;> linarith
          simp only [FiniteDesign.ind, h3, if_true]; split_ifs <;> norm_num
      · have h2 : ¬ X ω ≤ -(1 / 16) := fun h => h1 (by linarith)
        simp only [FiniteDesign.ind, h1, h2, if_false, sub_self]; split_ifs <;> norm_num
    exact hsub.trans (hub_near_prob (by omega)))
  have := ProbabilityTheory.strictMono_stdNormalCDF (show (-(1 / 16) : ℝ) < 1 / 16 by norm_num)
  linarith

/-- **The vector form.** For [any matrices `S_N` with `S_N Σ_N S_N' = I` for large `N`](hyp:hS),
such as `Σ_N^{-1/2}`, [`‖S_N √N (β̂ − β)‖² < 1/64` has probability tending to zero](goal). A
standard normal limit would give every ball around the origin positive probability. -/
theorem hub_not_normal_vector (S : ℕ → Matrix (Fin 4) (Fin 4) ℝ)
    (hS : ∀ᶠ n in atTop, S n * hubSigma n * (S n).transpose = 1) :
    Tendsto (fun n : ℕ => (hubDesign n).Pr (fun ω =>
      (S n).mulVec (Real.sqrt (Fintype.card (HubUnit n)) • (hubBeta ω - hubBetaTrue))
        ⬝ᵥ (S n).mulVec (Real.sqrt (Fintype.card (HubUnit n)) • (hubBeta ω - hubBetaTrue))
          < 1 / 64)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => FiniteDesign.Pr_nonneg _ _) ?_
    (tendsto_const_div 10000)
  filter_upwards [eventually_ge_atTop 4, hS] with n hn hSn
  refine ((hubDesign n).Pr_mono _ _ fun ω hω => ?_).trans (hub_near_prob hn)
  set N : ℝ := (Fintype.card (HubUnit n) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN, hub_card]; positivity
  set x := Real.sqrt N • (hubBeta ω - hubBetaTrue) with hx
  set z := (S n).mulVec x with hz
  -- `S` is invertible and `Σ = S⁻¹ S⁻ᵀ`
  have hdet : IsUnit (S n).det := by
    have h1 := congrArg Matrix.det hSn
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one, mul_assoc] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hdetT : IsUnit (S n).transpose.det := by rwa [Matrix.det_transpose]
  have hSig : hubSigma n = (S n)⁻¹ * (S n)⁻¹.transpose := by
    have h2 : (S n)⁻¹ * (S n * hubSigma n * (S n).transpose) * (S n).transpose⁻¹
        = (S n)⁻¹ * (S n).transpose⁻¹ := by rw [hSn, Matrix.mul_one]
    rw [Matrix.mul_assoc (S n), Matrix.nonsing_inv_mul_cancel_left _ _ hdet,
      Matrix.mul_nonsing_inv_cancel_right _ _ hdetT] at h2
    rw [h2, Matrix.transpose_nonsing_inv]
  set u := (S n)⁻¹.transpose.mulVec cOne with hu
  have hux : u ⬝ᵥ z = cOne ⬝ᵥ x := by
    rw [hu, hz, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have huu : u ⬝ᵥ u = N * (hubDesign n).Var hubR := by
    rw [← quad_hubSigma, hSig, ← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcs : (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ u z
    simpa [dotProduct, sq] using this
  have hc : cOne ⬝ᵥ x = Real.sqrt N * (hubR ω - 1 / 2) := by
    rw [hx, dotProduct_smul, smul_eq_mul, dotProduct_sub, ← hubR]
    congr 2
    simp [cOne, msm, hubBetaTrue, dotProduct, Fin.sum_univ_four]
  rw [hux, hc, huu, mul_pow, Real.sq_sqrt hN0.le, mul_assoc] at hcs
  have h3 : (hubR ω - 1 / 2) ^ 2 ≤ (hubDesign n).Var hubR * (z ⬝ᵥ z) :=
    le_of_mul_le_mul_left hcs hN0
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h4 : (hubR ω - 1 / 2) ^ 2 < (1 / 8) ^ 2 := by
    nlinarith [hub_var_le (n := n), FiniteDesign.Var_nonneg (hubDesign n) hubR]
  exact abs_lt_of_sq_lt_sq h4 (by norm_num)

/-! ### The conditions of Theorem 1 -/

/-- The [paper's `θ_p`](goal) for the hub design. -/
def hubTheta (p : ℕ) : ℝ := if p = 0 then 1 else 0

lemma hub_thetaTilde (p : ℕ) : thetaTilde hubTheta 0 p = if p < 2 then 1 else 0 := by
  unfold thetaTilde hubTheta
  rcases p with _ | _ | p
  · simp
  · simp
  · have : (p + 1 + 1) / 2 ≠ 0 := by omega
    simp [this]

lemma hub_thetaTilde_rpow_mem (p : ℕ) :
    0 ≤ thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)
      ∧ thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ) ≤ 1 := by
  rw [hub_thetaTilde]
  split_ifs
  · simp
  · rw [Real.zero_rpow (by norm_num)]; norm_num

lemma hubDist_comm (i j : HubUnit n) : hubDist n i j = hubDist n j i := by
  unfold hubDist
  simp only [eq_comm (a := i) (b := j), eq_comm (a := i.map Prod.fst)]

/-- Counting quadruples by the value of a statistic costs at most the number of quadruples. -/
lemma sum_pInd_le {ι : Type*} (s : Finset ℕ) (S : Finset ι) (P : ι → Prop) (f : ι → ℕ)
    (c : ℕ → ℝ) (hc : ∀ p, 0 ≤ c p ∧ c p ≤ 1) :
    ∑ p ∈ s, (∑ x ∈ S, pInd (P x ∧ f x = p)) * c p ≤ ∑ x ∈ S, pInd (P x) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hP : P x
  · have h1 : ∀ p, pInd (P x ∧ f x = p) * c p = if f x = p then c p else 0 := fun p => by
      by_cases h : f x = p <;> simp [pInd, hP, h]
    simp only [h1, Finset.sum_ite_eq, pInd_of hP]
    split_ifs
    · exact (hc _).2
    · norm_num
  · simp [pInd, hP]

lemma sum_pInd_eq_card {ι : Type*} (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ x ∈ S, pInd (P x) = ((S.filter P).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [pInd, h]

lemma sum_ball_le (i : HubUnit n) {q : ℕ} (hq : q ≤ 2 * n) :
    ∑ j, pInd (hubDist n i j ≤ q) ≤ 2 := by
  have : ∑ j, pInd (hubDist n i j ≤ q) = ((univ.filter fun j => hubDist n i j ≤ q).card : ℝ) :=
    sum_pInd_eq_card _ _
  rw [this]
  exact_mod_cast hub_ball_card i hq

lemma pInd_nonneg (P : Prop) : 0 ≤ pInd P := by unfold pInd; split_ifs <;> norm_num

/-- [Condition 3's sum is at most `4N²`](goal) with `H_N` as printed. -/
lemma hub_hPrinted_le {q : ℕ} (hq : q ≤ 2 * n) (s : Finset ℕ) :
    ∑ p ∈ s, hPrinted (hubDist n) p q * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)
      ≤ 4 * (Fintype.card (HubUnit n) : ℝ) ^ 2 := by
  have h := sum_pInd_le s (univ : Finset (HubUnit n × HubUnit n × HubUnit n × HubUnit n))
    (fun x => hubDist n x.1 x.2.2.2 ≤ q ∧ hubDist n x.2.1 x.2.2.2 ≤ q)
    (fun x => pairDist (hubDist n) x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun p => thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)) hub_thetaTilde_rpow_mem
  simp only [Fintype.sum_prod_type] at h
  refine (le_of_eq rfl).trans (h.trans ?_)
  have hb : ∀ i i' : HubUnit n, ∑ j', ∑ j, pInd (hubDist n i j' ≤ q ∧ hubDist n j j' ≤ q) ≤ 4 := by
    intro i i'
    calc ∑ j', ∑ j, pInd (hubDist n i j' ≤ q ∧ hubDist n j j' ≤ q)
        = ∑ j', pInd (hubDist n i j' ≤ q) * ∑ j, pInd (hubDist n j' j ≤ q) := by
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pInd_and, hubDist_comm j j', mul_comm]
      _ ≤ ∑ j', pInd (hubDist n i j' ≤ q) * 2 :=
          Finset.sum_le_sum fun j' _ =>
            mul_le_mul_of_nonneg_left (sum_ball_le j' hq) (pInd_nonneg _)
      _ = (∑ j', pInd (hubDist n i j' ≤ q)) * 2 := by rw [Finset.sum_mul]
      _ ≤ 4 := by linarith [sum_ball_le i hq]
  calc ∑ i, ∑ j, ∑ _i' : HubUnit n, ∑ j', pInd (hubDist n i j' ≤ q ∧ hubDist n j j' ≤ q)
      = ∑ i, ∑ _i' : HubUnit n, ∑ j', ∑ j, pInd (hubDist n i j' ≤ q ∧ hubDist n j j' ≤ q) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_comm
    _ ≤ ∑ _i : HubUnit n, ∑ _i' : HubUnit n, (4 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hb i i'
    _ = 4 * (Fintype.card (HubUnit n) : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- [Condition 3's sum is at most `4N²`](goal) with `i' ∈ N(i, q)`. -/
lemma hub_hIntended_le {q : ℕ} (hq : q ≤ 2 * n) (s : Finset ℕ) :
    ∑ p ∈ s, hIntended (hubDist n) p q * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)
      ≤ 4 * (Fintype.card (HubUnit n) : ℝ) ^ 2 := by
  have h := sum_pInd_le s (univ : Finset (HubUnit n × HubUnit n × HubUnit n × HubUnit n))
    (fun x => hubDist n x.1 x.2.2.1 ≤ q ∧ hubDist n x.2.1 x.2.2.2 ≤ q)
    (fun x => pairDist (hubDist n) x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun p => thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)) hub_thetaTilde_rpow_mem
  simp only [Fintype.sum_prod_type] at h
  refine (le_of_eq rfl).trans (h.trans ?_)
  calc ∑ i, ∑ j, ∑ i', ∑ j', pInd (hubDist n i i' ≤ q ∧ hubDist n j j' ≤ q)
      = ∑ i, ∑ j, (∑ i', pInd (hubDist n i i' ≤ q)) * ∑ j', pInd (hubDist n j j' ≤ q) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by
          rw [pInd_and, mul_comm]
    _ ≤ ∑ _i : HubUnit n, ∑ _j : HubUnit n, (4 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 := sum_ball_le i hq
        have h2 := sum_ball_le j hq
        have h3 : 0 ≤ ∑ j', pInd (hubDist n j j' ≤ q) := Finset.sum_nonneg fun _ _ => pInd_nonneg _
        nlinarith
    _ = 4 * (Fintype.card (HubUnit n) : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma hub_nbhdMoment_le {q : ℕ} (hq : q ≤ 2 * n) (k : ℕ) : nbhdMoment (hubDist n) q k ≤ 2 ^ k := by
  have hN : (0 : ℝ) < (Fintype.card (HubUnit n) : ℝ) := by rw [hub_card]; positivity
  unfold nbhdMoment
  rw [one_div, inv_mul_le_iff₀ hN]
  calc ∑ i, ((univ.filter fun j => hubDist n i j ≤ q).card : ℝ) ^ k
      ≤ ∑ _i : HubUnit n, (2 : ℝ) ^ k := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hub_ball_card i hq) k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The [scalar variance](goal) that enters the conditions: `m(1, 1)'Σ_N m(1, 1)`. -/
noncomputable def hubV (n : ℕ) : ℝ := cOne ⬝ᵥ (hubSigma n).mulVec cOne

lemma hubV_ge (hn : 20000 ≤ n) : (Fintype.card (HubUnit n) : ℝ) / 256 ≤ hubV n := by
  unfold hubV
  rw [quad_hubSigma]
  have hN : (0 : ℝ) < (Fintype.card (HubUnit n) : ℝ) := by rw [hub_card]; positivity
  nlinarith [hub_var_ge hn]

lemma tendsto_hub_card : Tendsto (fun n : ℕ => (Fintype.card (HubUnit n) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  rw [hub_card]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

/-- [**The conditions of Theorem 1 hold**](goal) for the hub design, with `ε = 1/2`, `q_N = n`, and
`Σ_N` the normalized variance of the contrast `m(1, 1)'β̂(0)`; condition 3 holds with `H_N` as
printed and with `i' ∈ N(i, q)`. -/
theorem hub_thm1_conditions :
    Tendsto (fun n : ℕ => (Fintype.card (HubUnit n) : ℝ) ^ (3 / 2 : ℝ) / hubV n ^ (1 / 2 : ℝ)
        * thetaTilde hubTheta 0 n ^ (1 - 1 / 2 : ℝ)) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => 1 / (Real.sqrt (Fintype.card (HubUnit n)) * hubV n ^ (3 / 2 : ℝ))
        * nbhdMoment (hubDist n) n 2) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => 1 / ((Fintype.card (HubUnit n) : ℝ) ^ 2 * hubV n ^ 2)
        * ∑ p ∈ range (Fintype.card (HubUnit n) + 1), hPrinted (hubDist n) p n
          * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)) atTop (𝓝 0)
    ∧ Tendsto (fun n : ℕ => 1 / ((Fintype.card (HubUnit n) : ℝ) ^ 2 * hubV n ^ 2)
        * ∑ p ∈ range (Fintype.card (HubUnit n) + 1), hIntended (hubDist n) p n
          * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (4 * 256 ^ 2 : ℝ) / (Fintype.card (HubUnit n) : ℝ)) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_hub_card
  have hbig : ∀ n : ℕ, 20000 ≤ n → 256 ≤ (Fintype.card (HubUnit n) : ℝ) := fun n hn => by
    rw [hub_card]
    have : (20000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : ∀ F : ℕ → ℝ, (∀ n, 0 ≤ F n) → (∀ n, F n ≤ 4 * (Fintype.card (HubUnit n) : ℝ) ^ 2) →
      Tendsto (fun n : ℕ => 1 / ((Fintype.card (HubUnit n) : ℝ) ^ 2 * hubV n ^ 2) * F n) atTop
        (𝓝 0) := by
    intro F hF0 hF
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hF0 n)) ?_ hinv
    filter_upwards [eventually_ge_atTop 20000] with n hn
    have hN := hbig n hn
    have hV := hubV_ge hn
    set N := (Fintype.card (HubUnit n) : ℝ)
    calc 1 / (N ^ 2 * hubV n ^ 2) * F n ≤ 1 / (N ^ 2 * (N / 256) ^ 2) * (4 * N ^ 2) :=
          mul_le_mul (by gcongr) (hF n) (hF0 n) (by positivity)
      _ = 4 * 256 ^ 2 / N * (1 / N) := by field_simp
      _ ≤ 4 * 256 ^ 2 / N * 1 := by
          gcongr
          rw [div_le_one (by linarith)]; linarith
      _ = 4 * 256 ^ 2 / N := mul_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hub_thetaTilde, if_neg (by omega), Real.zero_rpow (by norm_num), mul_zero]
  · refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hinv
    · have h1 : 0 ≤ hubV n := by
        unfold hubV; rw [quad_hubSigma]
        exact mul_nonneg (by positivity) (FiniteDesign.Var_nonneg _ _)
      have h2 : 0 ≤ nbhdMoment (hubDist n) n 2 := by unfold nbhdMoment; positivity
      positivity
    · filter_upwards [eventually_ge_atTop 20000] with n hn
      have hN := hbig n hn
      have hV := hubV_ge hn
      have hM := hub_nbhdMoment_le (n := n) (q := n) (by omega) 2
      set N := (Fintype.card (HubUnit n) : ℝ)
      have hN256 : 1 ≤ N / 256 := by linarith
      have h1 : N / 256 ≤ hubV n ^ (3 / 2 : ℝ) := by
        calc N / 256 = (N / 256) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (N / 256) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN256 (by norm_num)
          _ ≤ hubV n ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hV (by norm_num)
      have h2 : 1 ≤ Real.sqrt N := by
        rw [Real.one_le_sqrt]; linarith
      have h4 : N / 256 ≤ Real.sqrt N * hubV n ^ (3 / 2 : ℝ) := by nlinarith
      calc 1 / (Real.sqrt N * hubV n ^ (3 / 2 : ℝ)) * nbhdMoment (hubDist n) n 2
          ≤ 1 / (N / 256) * 2 ^ 2 := by
            refine mul_le_mul (one_div_le_one_div_of_le (by linarith) h4) hM ?_ (by positivity)
            unfold nbhdMoment; positivity
        _ = 4 * 256 / N := by field_simp; norm_num
        _ ≤ 4 * 256 ^ 2 / N := by gcongr; norm_num
  · exact h3 _ (fun n => Finset.sum_nonneg fun p _ => mul_nonneg
      (by unfold hPrinted; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pInd_nonneg _)
      (hub_thetaTilde_rpow_mem p).1) (fun n => hub_hPrinted_le (by omega) _)
  · exact h3 _ (fun n => Finset.sum_nonneg fun p _ => mul_nonneg
      (by unfold hIntended; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pInd_nonneg _)
      (hub_thetaTilde_rpow_mem p).1) (fun n => hub_hIntended_le (by omega) _)

/-- [**The hub design satisfies Assumptions 1 to 5 for every `n`**](goal), Assumption 1 with the
realized `A_{-j}`, and `θ_{N,p} = 1{p = 0}`. The propensity is known (Assumption 6). -/
theorem hub_assumptions (n : ℕ) :
    SeqExchangeable (hubDesign n) hubL hubY ∧ PositivityWith (hubDesign n) hubL (1 / 4)
      ∧ NoAnticipation (hubL (n := n)) ∧ ANI (hubDesign n) hubY (hubDist n) hubTheta
      ∧ BoundedPO (hubY (n := n)) 1 :=
  ⟨hub_seqExchangeable n, hub_positivity n, hub_noAnticipation n, hub_ani n, hub_bounded n⟩

/-- **Theorem 1 is false under the displayed assumptions.** In the hub design (i) [Assumptions 1 to
5 hold](goal), (ii) `β(0)` represents the AMRs, (iii) the theorem's three conditions hold, and
(iv) `√N m(1, 1)'(β̂(0) − β(0))/√(m(1, 1)'Σ_N m(1, 1))` is not asymptotically standard normal, which
`Σ_N^{-1/2} √N (β̂ − β) → N(0, I)` would imply. -/
theorem thm1_false :
    (∀ n, SeqExchangeable (hubDesign n) hubL hubY ∧ PositivityWith (hubDesign n) hubL (1 / 4)
      ∧ NoAnticipation (hubL (n := n)) ∧ ANI (hubDesign n) hubY (hubDist n) hubTheta
      ∧ BoundedPO (hubY (n := n)) 1)
    ∧ (∀ n a, msm a ⬝ᵥ hubBetaTrue = amr (hubDesign n) hubY (ownSet n) a)
    ∧ (Tendsto (fun n : ℕ => (Fintype.card (HubUnit n) : ℝ) ^ (3 / 2 : ℝ) / hubV n ^ (1 / 2 : ℝ)
        * thetaTilde hubTheta 0 n ^ (1 - 1 / 2 : ℝ)) atTop (𝓝 0)
      ∧ Tendsto (fun n : ℕ => 1 / (Real.sqrt (Fintype.card (HubUnit n)) * hubV n ^ (3 / 2 : ℝ))
        * nbhdMoment (hubDist n) n 2) atTop (𝓝 0)
      ∧ Tendsto (fun n : ℕ => 1 / ((Fintype.card (HubUnit n) : ℝ) ^ 2 * hubV n ^ 2)
        * ∑ p ∈ range (Fintype.card (HubUnit n) + 1), hPrinted (hubDist n) p n
          * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ)) atTop (𝓝 0))
    ∧ ¬ ∀ t : ℝ, Tendsto (fun n : ℕ => (hubDesign n).Pr (fun ω =>
      Real.sqrt (Fintype.card (HubUnit n)) * (cOne ⬝ᵥ (hubBeta ω - hubBetaTrue))
        / Real.sqrt (cOne ⬝ᵥ (hubSigma n).mulVec cOne) ≤ t)) atTop
      (𝓝 (ProbabilityTheory.stdNormalCDF t)) :=
  ⟨hub_assumptions, hub_amr, ⟨hub_thm1_conditions.1, hub_thm1_conditions.2.1,
    hub_thm1_conditions.2.2.1⟩, hub_not_normal⟩

/-- The estimator is well defined: [the Gram matrix `M'WM` is invertible with probability tending
to one](goal). -/
theorem hub_gram_invertible : Tendsto (fun n : ℕ => (hubDesign n).Pr
    (fun ω => ¬ IsUnit (gram (hubW ω) (hubM ω)).det)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => FiniteDesign.Pr_nonneg _ _) ?_
    (tendsto_const_div 10000)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ((hubDesign n).Pr_mono _ (fun ω => ¬ HubGood ω)
    fun ω hω hg => hω (good_det hg.1 hg.2)).trans (hub_good_prob (by omega))

/-- Proposition 1 applied to the hub design: [the IPW mean is `1/2` for every history](goal), the
AMR. -/
theorem hub_prop_1 (n : ℕ) (a : Fin 2 → Bool) :
    (1 / (Fintype.card (HubUnit n) : ℝ)) * ∑ j, (hubDesign n).E (fun ω =>
        (if ω j = a then (1 : ℝ) else 0) * transOutcome (ownSet n) hubY j ω
          / pscore (hubDesign n) hubL j a ω) = 1 / 2 := by
  rw [ipwAMR_pscore_eq_amr (hubDesign n) hubL hubY (hub_seqExchangeable n) a
    (fun j t ω hp => condP_ne_zero_of_positivity (by norm_num) (hub_positivity n) j t (a t) ω hp),
    ← hub_amr]
  simp [msm, hubBetaTrue, dotProduct, Fin.sum_univ_four]

/-! ### Theorem 2 -/

/-- Within a bandwidth `1 ≤ d̄ < N`, the uniform kernel is the block matrix of the pairs. -/
lemma hub_kernel_apply {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 2 * n) (i j : HubUnit n) :
    unifKernel (hubDist n) d i j = if i.map Prod.fst = j.map Prod.fst then 1 else 0 := by
  unfold unifKernel hubDist
  simp only [Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hg : i.map Prod.fst = j.map Prod.fst
    · simp [hij, hg, h1]
    · have : ¬ (2 * n + 1 ≤ d) := by omega
      simp [hij, hg, this]

/-- [The kernel matrix of the hub design is positive semidefinite](goal). -/
lemma hub_kernel_posSemidef {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 2 * n) :
    (unifKernel (hubDist n) d).PosSemidef := by
  set B : Matrix (Option (Fin n)) (HubUnit n) ℝ :=
    Matrix.of fun r i => if i.map Prod.fst = r then 1 else 0 with hB
  have : unifKernel (hubDist n) d = B.conjTranspose * B := by
    ext i j
    rw [hub_kernel_apply h1 h2, Matrix.mul_apply]
    simp only [hB, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [eq_comm]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- A positive semidefinite kernel equals its positive part. -/
lemma posPart_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (h : K.PosSemidef) (hK : K.IsHermitian) : posPart hK = K := by
  unfold posPart
  conv_rhs => rw [spectral_real hK]
  congr 3
  funext i
  exact max_eq_left (Matrix.PosSemidef.eigenvalues_nonneg h i)

/-- **Theorem 2 is false under the displayed assumptions.** For [bandwidths `2 ≤ d̄_N < N`](hyp:hd),
the hub design satisfies Assumptions 1 to 5 (`hub_assumptions`) and [every condition of the theorem:
the neighborhood sums with `θ̃_{N,p}`, `M_N(d̄, 1) ≤ 2`, `M_N(d̄, 2) ≤ 4`, and
`∑_p J_N(p, d̄) θ̃_{N,p} ≤ 8N`, with `K⁻ = 0`](goal). Yet for every `M` the HAC estimate for
`m(1, 1)'β̂`, with the positive-part kernel of eq. (10), is below the true normalized variance by
more than `M` with probability tending to one. -/
theorem thm2_false (d : ℕ → ℕ) (hd : ∀ n, 2 ≤ n → 2 ≤ d n ∧ d n ≤ 2 * n)
    (hK : ∀ n, (unifKernel (hubDist n) (d n)).IsHermitian) :
    (∀ n, 2 ≤ n →
      thetaTilde hubTheta 0 (d n) = 0
      ∧ (∀ i, ∑ p ∈ range (Fintype.card (HubUnit n) + 1),
          ((univ.filter fun j => hubDist n i j = p).card : ℝ)
            * thetaTilde hubTheta 0 p ^ (1 - 1 / 2 : ℝ) ≤ 2)
      ∧ kernelMoment (unifKernel (hubDist n) (d n)) 1 ≤ 2
      ∧ kernelMoment (unifKernel (hubDist n) (d n)) 2 ≤ 4
      ∧ ∑ p ∈ range (Fintype.card (HubUnit n) + 1),
          jSum (hubDist n) (unifKernel (hubDist n) (d n)) p * thetaTilde hubTheta 0 p
            ≤ 8 * (Fintype.card (HubUnit n) : ℝ)
      ∧ posPart (hK n) - unifKernel (hubDist n) (d n) = 0)
    ∧ ∀ M : ℝ, Tendsto (fun n : ℕ => (hubDesign n).Pr (fun ω =>
        cOne ⬝ᵥ (hubHac (posPart (hK n)) ω).mulVec cOne + M
          < cOne ⬝ᵥ (hubSigma n).mulVec cOne)) atTop (𝓝 1) := by
  constructor
  · intro n hn
    obtain ⟨h1, h2⟩ := hd n hn
    have hN : (0 : ℝ) < (Fintype.card (HubUnit n) : ℝ) := by rw [hub_card]; positivity
    have hrow : ∀ i, ∑ j, |unifKernel (hubDist n) (d n) i j| ≤ 2 := by
      intro i
      refine le_trans (le_of_eq ?_) (sum_ball_le i h2)
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold unifKernel pInd
      simp only [Matrix.of_apply]
      split_ifs <;> simp
    have hrow0 : ∀ i, 0 ≤ ∑ j, |unifKernel (hubDist n) (d n) i j| := fun i =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmom : ∀ k, kernelMoment (unifKernel (hubDist n) (d n)) k ≤ 2 ^ k := by
      intro k
      unfold kernelMoment
      rw [one_div, inv_mul_le_iff₀ hN]
      calc ∑ i, |∑ j, unifKernel (hubDist n) (d n) i j| ^ k ≤ ∑ _i : HubUnit n, (2 : ℝ) ^ k :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _)
              ((Finset.abs_sum_le_sum_abs _ _).trans (hrow i)) k
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcount : ∀ i, ∑ p ∈ range (Fintype.card (HubUnit n) + 1),
        (∑ j, pInd (hubDist n i j = p)) * thetaTilde hubTheta 0 p ≤ 2 := by
      intro i
      have hle1 : ∀ p, (∑ j, pInd (hubDist n i j = p)) * thetaTilde hubTheta 0 p
          = (∑ j, pInd (hubDist n i j ≤ 1 ∧ hubDist n i j = p)) * thetaTilde hubTheta 0 p := by
        intro p
        rw [hub_thetaTilde]
        by_cases hp : p < 2
        · rw [if_pos hp]
          congr 1
          refine Finset.sum_congr rfl fun j _ => congrArg pInd (propext ⟨fun h => ⟨by omega, h⟩,
            fun h => h.2⟩)
        · rw [if_neg hp, mul_zero, mul_zero]
      simp only [hle1]
      refine (sum_pInd_le _ univ (fun j => hubDist n i j ≤ 1) (fun j => hubDist n i j)
        (thetaTilde hubTheta 0) fun p => ?_).trans (sum_ball_le i (by omega))
      rw [hub_thetaTilde]; split_ifs <;> norm_num
    refine ⟨?_, ?_, by simpa using hmom 1, by simpa using (hmom 2).trans (by norm_num), ?_, ?_⟩
    · rw [hub_thetaTilde, if_neg (by omega)]
    · intro i
      refine le_trans (le_of_eq ?_) (hcount i)
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      · exact (sum_pInd_eq_card _ _).symm
      · rw [hub_thetaTilde]
        split_ifs
        · simp
        · rw [Real.zero_rpow (by norm_num)]
    · have hJ : ∀ p, jSum (hubDist n) (unifKernel (hubDist n) (d n)) p * thetaTilde hubTheta 0 p
          ≤ ∑ i, 4 * ((∑ j, pInd (hubDist n i j = p)) * thetaTilde hubTheta 0 p) := by
        intro p
        have ht : 0 ≤ thetaTilde hubTheta 0 p := by
          rw [hub_thetaTilde]; split_ifs <;> norm_num
        unfold jSum
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) ht
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (pInd_nonneg _)
        nlinarith [hrow i, hrow j, hrow0 i, hrow0 j]
      refine (Finset.sum_le_sum fun p _ => hJ p).trans ?_
      rw [Finset.sum_comm]
      calc ∑ i, ∑ p ∈ range (Fintype.card (HubUnit n) + 1),
            4 * ((∑ j, pInd (hubDist n i j = p)) * thetaTilde hubTheta 0 p)
          ≤ ∑ _i : HubUnit n, (8 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]; linarith [hcount i]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    · rw [posPart_eq_self (hub_kernel_posSemidef (by omega) h2), sub_self]
  · intro M
    have hlow : Tendsto (fun n : ℕ => 1 - (10000 : ℝ) / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div 10000)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
      (Eventually.of_forall fun n => FiniteDesign.Pr_le_one _ _)
    filter_upwards [eventually_ge_atTop 20000,
      tendsto_hub_card.eventually_gt_atTop (256 * (10368 + M))] with n hn hnM
    have h1 := hub_good_prob (n := n) (by omega)
    rw [Pr_not]
    refine sub_le_sub_left (le_trans ((hubDesign n).Pr_mono _ (fun ω => ¬ HubGood ω)
      fun ω hω hg => hω ?_) h1) 1
    obtain ⟨hd1, hd2⟩ := hd n (by omega)
    rw [posPart_eq_self (hub_kernel_posSemidef (by omega) hd2)]
    have h2 := hub_quad_hac_le (by omega) hg hd2
    have h3 := hubV_ge hn
    unfold hubV at h3
    linarith

end WangJetsupphasuk
end ExperimentLib
