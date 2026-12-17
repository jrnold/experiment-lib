/-
Zigler & Papadogeorgou (arXiv:1807.08660v1, §5.2, l. 321) with a covariate-dependent propensity:
eq. (16) with a saturated logistic propensity model, estimated, is consistent and
`√K`-asymptotically normal for the super-population estimand.

The intercept-only instance of `EstimatedPropensity.lean` is correctly specified only when the
true propensity is constant. Here the model has one parameter per cell, a cell being a size class
`s` and a covariate value `x`: `e_β(1 | s, x) = σ(β_{(s,x)})`. On finite types, when every cell has
both treatments possible, this model is correctly specified (`sat_spec`), so the theorem needs no
separate specification hypothesis.

**Stacking.** `θ = ((β_c)_c, τ) ∈ ℝ^{cells + 1}` (`ES`), with score
`ψ_θ(o) = (s_{β_{c(o)}}(o) e_{c(o)}, g_{β_{c(o)}}(o) − τ)`, where `s_β = A/σ(β) − 1` and `g_β` is
eq. (15) with `e_β` plugged in.

* `regS`: the smooth Z-estimator regularity, with the explicit inverse Jacobian
  `v ↦ ((v_c/A_c)_c, ∑_c Ḡ_c v_c/A_c − v_τ)`, `A_c = −q_c(1 − p_c)`.
* `estS`, `estS_root`: the empirical root, `β̂_c = logit Ā_c` cell by cell, exact once every cell of
  the sample has both treatments.
* `sat_consistent_ae`, `sat_consistent`, `sat_residual`: consistency and the residual, both proved.
* `sat_tau_influence`: through `component_influence`, `IF_τ = g − τ₀ + Ḡ_{c(o)} s/(q_{c(o)}(1 −
  p_{c(o)}))`.
* `sat_asymp_normal`, `sat_tau_consistent`: the limit theorems, with no assumed hypothesis.
* `sat_variance_reduction`, `sat_variance_le`: `E[IF_τ²] = Var g − ∑_c Ḡ_c²/(q_c p_c(1 − p_c)) ≤
  Var g`.
* `sat_spec`, `sat_identification`, `sat_estimated_asymp_normal`, `sat_estimated_consistent`,
  `sat_estimated_variance_le`: the bridge to eq. (16) under ignorability, with every size class
  possible and both treatments possible at every covariate value. Positivity follows
  (`positivity_of`), but these hypotheses are stronger than Assumption 1: every cell, i.e. every
  covariate value, must have positive mass, and every size class must be possible. Covariate values
  with zero mass are excluded.
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.EstimatedPropensity

@[expose] public section

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased Causalean.Stat

namespace ExperimentLib
namespace ZP
namespace Estimated
namespace Sat

/-! ### Coordinates of `θ = ((β_c)_c, τ)` -/

section Coord

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (κ) in
/-- The stacked parameter space: one `β_c` per cell `c` and the estimand `τ`. -/
abbrev ES := EuclideanSpace ℝ (Option κ)

/-- The `β_c` direction. -/
noncomputable abbrev ec (c : κ) : ES κ := EuclideanSpace.single (some c) 1

/-- The `τ` direction. -/
noncomputable abbrev et : ES κ := EuclideanSpace.single none 1

/-- The `β_c` coordinate. -/
noncomputable abbrev bc (c : κ) : ES κ →L[ℝ] ℝ := EuclideanSpace.proj (some c)

/-- The `τ` coordinate. -/
noncomputable abbrev bt : ES κ →L[ℝ] ℝ := EuclideanSpace.proj none

omit [Fintype κ] in
@[simp] lemma bc_ec (c c' : κ) : bc c (ec c') = if c' = c then 1 else 0 := by
  simp [eq_comm]

omit [Fintype κ] in
@[simp] lemma bc_et (c : κ) : bc c (et (κ := κ)) = 0 := by simp

omit [Fintype κ] in
@[simp] lemma bt_ec (c : κ) : bt (ec c) = 0 := by simp

omit [Fintype κ] in
@[simp] lemma bt_et : bt (et (κ := κ)) = 1 := by simp

/-- The point with coordinates `β` and `τ`. -/
noncomputable def mk (β : κ → ℝ) (τ : ℝ) : ES κ := ∑ c, β c • ec c + τ • et

@[simp] lemma bc_mk (β : κ → ℝ) (τ : ℝ) (c : κ) : bc c (mk β τ) = β c := by
  simp only [mk, map_add, map_sum, map_smul, bc_ec, bc_et, smul_eq_mul, mul_ite, mul_one, mul_zero,
    add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp] lemma bt_mk (β : κ → ℝ) (τ : ℝ) : bt (mk β τ) = τ := by
  simp only [mk, map_add, map_sum, map_smul, bt_ec, bt_et, smul_eq_mul, mul_one, mul_zero,
    Finset.sum_const_zero, zero_add]

omit [Fintype κ] [DecidableEq κ] in
lemma extS {x y : ES κ} (h : ∀ c, bc c x = bc c y) (h' : bt x = bt y) : x = y := by
  ext i
  cases i with
  | none => exact h'
  | some c => exact h c

omit [Fintype κ] in
lemma bc_pair (c c' : κ) (a b : ℝ) : bc c (a • ec c' + b • et) = if c' = c then a else 0 := by
  simp only [map_add, map_smul, bc_ec, bc_et, smul_eq_mul, mul_ite, mul_one, mul_zero, add_zero]

omit [Fintype κ] in
lemma bt_pair (c' : κ) (a b : ℝ) : bt (a • ec c' + b • et) = b := by simp

lemma norm_pair_le (c : κ) (a b : ℝ) : ‖a • ec c + b • et‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

omit [DecidableEq κ] in
lemma abs_bc_le (c : κ) (x : ES κ) : |bc c x| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x (some c)

end Coord

/-! ### The saturated stacked score -/

section Score

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {O : Type*} [Fintype O] (tr : O → Bool)
  (num : O → ℝ) (cell : O → κ)

/-- The [saturated stacked score](goal) `ψ_θ(o) = (s_{β_{c(o)}}(o) e_{c(o)}, g_{β_{c(o)}}(o) − τ)`:
the cell `c(o)` of the observation picks its propensity parameter. -/
noncomputable def ψS (θ : ES κ) (o : O) : ES κ :=
  sc tr (bc (cell o) θ) o • ec (cell o) + (gβ tr num (bc (cell o) θ) o - bt θ) • et

/-- The [derivative of the saturated score in `θ`](goal). -/
noncomputable def DS (θ : ES κ) (o : O) : ES κ →L[ℝ] ES κ :=
  (sc' tr (bc (cell o) θ) o • bc (cell o)).smulRight (ec (cell o))
    + (g' tr num (bc (cell o) θ) o • bc (cell o) - bt).smulRight et

omit [Fintype O] in
lemma hasFDerivAt_ψS (θ : ES κ) (o : O) :
    HasFDerivAt (fun η => ψS tr num cell η o) (DS tr num cell θ o) θ := by
  have hb : HasFDerivAt (fun η : ES κ => bc (cell o) η) (bc (cell o)) θ := (bc (cell o)).hasFDerivAt
  have h1 := ((hasDerivAt_sc tr (bc (cell o) θ) o).comp_hasFDerivAt θ hb).smul_const (ec (cell o))
  have h2 := (((hasDerivAt_gβ tr num (bc (cell o) θ) o).comp_hasFDerivAt θ hb).sub
    (bt (κ := κ)).hasFDerivAt).smul_const (et (κ := κ))
  exact h1.add h2

omit [Fintype O] in
lemma DS_apply (θ : ES κ) (o : O) (v : ES κ) :
    DS tr num cell θ o v = (sc' tr (bc (cell o) θ) o * bc (cell o) v) • ec (cell o)
      + (g' tr num (bc (cell o) θ) o * bc (cell o) v - bt v) • et := by
  simp [DS]

/-- The Lipschitz constant `e^{1−β} + e^{β+1}` of the score derivatives near `β`. -/
noncomputable def Kc (β : ℝ) : ℝ := Real.exp (1 - β) + Real.exp (β + 1)

omit [Fintype O] in
lemma sc'_lip (o : O) {b b' β : ℝ} (hb : |b - β| ≤ 1) (hb' : |b' - β| ≤ 1) :
    |sc' tr b o - sc' tr b' o| ≤ Kc β * |b - b'| := by
  have hK1 : |Real.exp (-b) - Real.exp (-b')| ≤ Real.exp (1 - β) * |b - b'| := by
    have := abs_exp_sub_exp_le (a := -b) (b := -b') (M := 1 - β)
      (by linarith [(abs_le.1 hb).1]) (by linarith [(abs_le.1 hb').1])
    rwa [show -b - -b' = -(b - b') by ring, abs_neg] at this
  have hK2' : 0 ≤ Real.exp (β + 1) := (Real.exp_pos _).le
  unfold sc' Kc
  rcases treated_cases tr o with h | h <;> rw [h]
  · simp; positivity
  · simp only [one_mul]
    rw [show -Real.exp (-b) - -Real.exp (-b') = -(Real.exp (-b) - Real.exp (-b')) by ring, abs_neg]
    nlinarith [abs_nonneg (b - b')]

omit [Fintype O] in
lemma g'_lip (o : O) {b b' β : ℝ} (hb : |b - β| ≤ 1) (hb' : |b' - β| ≤ 1) :
    |g' tr num b o - g' tr num b' o| ≤ |num o| * (Kc β * |b - b'|) := by
  have hK1 : |Real.exp (-b) - Real.exp (-b')| ≤ Real.exp (1 - β) * |b - b'| := by
    have := abs_exp_sub_exp_le (a := -b) (b := -b') (M := 1 - β)
      (by linarith [(abs_le.1 hb).1]) (by linarith [(abs_le.1 hb').1])
    rwa [show -b - -b' = -(b - b') by ring, abs_neg] at this
  have hK2 : |Real.exp b - Real.exp b'| ≤ Real.exp (β + 1) * |b - b'| :=
    abs_exp_sub_exp_le (by linarith [(abs_le.1 hb).2]) (by linarith [(abs_le.1 hb').2])
  have hK1' : 0 ≤ Real.exp (1 - β) := (Real.exp_pos _).le
  have hK2' : 0 ≤ Real.exp (β + 1) := (Real.exp_pos _).le
  unfold g' Kc
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases treated_cases tr o with h | h <;> rw [h]
  · simp only [neg_zero, zero_mul, sub_zero, one_mul, zero_add]
    nlinarith [abs_nonneg (b - b')]
  · simp only [neg_mul, one_mul, sub_self, zero_mul, add_zero]
    rw [show -Real.exp (-b) - -Real.exp (-b') = -(Real.exp (-b) - Real.exp (-b')) by ring, abs_neg]
    nlinarith [abs_nonneg (b - b')]

omit [Fintype O] in
/-- [The derivative is Lipschitz on the unit ball around any `θ₀`](goal), with envelope
`(1 + |N|) K(β₀_{c(o)})`. -/
lemma DS_lipschitz (θ₀ : ES κ) (o : O) {θ θ' : ES κ} (hθ : θ ∈ Metric.closedBall θ₀ 1)
    (hθ' : θ' ∈ Metric.closedBall θ₀ 1) :
    ‖DS tr num cell θ o - DS tr num cell θ' o‖
      ≤ (1 + |num o|) * Kc (bc (cell o) θ₀) * ‖θ - θ'‖ := by
  set c := cell o
  set b := bc c θ
  set b' := bc c θ'
  have hb : |b - bc c θ₀| ≤ 1 := by
    have := abs_bc_le c (θ - θ₀); rw [map_sub] at this
    exact this.trans (by simpa [dist_eq_norm] using hθ)
  have hb' : |b' - bc c θ₀| ≤ 1 := by
    have := abs_bc_le c (θ' - θ₀); rw [map_sub] at this
    exact this.trans (by simpa [dist_eq_norm] using hθ')
  have hbb : |b - b'| ≤ ‖θ - θ'‖ := by
    have := abs_bc_le c (θ - θ'); rwa [map_sub] at this
  have hds := sc'_lip tr o hb hb'
  have hdg := g'_lip tr num o hb hb'
  have hK : 0 ≤ Kc (bc c θ₀) := by unfold Kc; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : (DS tr num cell θ o - DS tr num cell θ' o) v
      = ((sc' tr b o - sc' tr b' o) * bc c v) • ec c
        + ((g' tr num b o - g' tr num b' o) * bc c v) • et := by
    rw [show (DS tr num cell θ o - DS tr num cell θ' o) v
      = DS tr num cell θ o v - DS tr num cell θ' o v from rfl, DS_apply, DS_apply]
    refine extS (fun c' => ?_) ?_
    · simp only [map_sub, bc_pair]; split_ifs <;> simp [b, b', c]; ring
    · simp only [map_sub, bt_pair]; ring
  rw [hv]
  refine (norm_pair_le _ _ _).trans ?_
  have hv0 := abs_bc_le c v
  rw [abs_mul, abs_mul]
  have e1' : |sc' tr b o - sc' tr b' o| * |bc c v| ≤ Kc (bc c θ₀) * ‖θ - θ'‖ * ‖v‖ :=
    mul_le_mul (hds.trans (mul_le_mul_of_nonneg_left hbb hK)) hv0 (abs_nonneg _) (by positivity)
  have e2' : |g' tr num b o - g' tr num b' o| * |bc c v|
      ≤ |num o| * (Kc (bc c θ₀) * ‖θ - θ'‖) * ‖v‖ :=
    mul_le_mul (hdg.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbb hK) (abs_nonneg _))) hv0 (abs_nonneg _) (by positivity)
  nlinarith [e1', e2']

end Score

/-! ### Population quantities and the regularity package -/

section Law

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {O : Type*} [Fintype O] (tr : O → Bool)
  (num : O → ℝ) (cell : O → κ) (law : FiniteDesign O)

/-- The [cell indicator](goal) `1{c(o) = c}`. -/
def ind (c : κ) (o : O) : ℝ := if cell o = c then 1 else 0

/-- The [cell probability](goal) `q_c = Pr(c(O) = c)`. -/
noncomputable def qS (c : κ) : ℝ := law.E (ind cell c)

/-- `m_c = Pr(c(O) = c, A = 1)`. -/
noncomputable def mS (c : κ) : ℝ := law.E (fun o => ind cell c o * treated tr o)

/-- The [true propensity in cell `c`](goal), `p_c = m_c/q_c`. -/
noncomputable def pS (c : κ) : ℝ := mS tr cell law c / qS cell law c

/-- The [population parameter of cell `c`](goal), `β₀_c = logit p_c`. -/
noncomputable def β₀S (c : κ) : ℝ := logit (pS tr cell law c)

/-- [Eq. (15) with the population propensity](goal), `g_{β₀_{c(o)}}(o)`. -/
noncomputable def g0 (o : O) : ℝ := gβ tr num (β₀S tr cell law (cell o)) o

/-- The [centre](goal) `τ₀ = E g0`. -/
noncomputable def τ₀S : ℝ := law.E (g0 tr num cell law)

/-- The [stacked target](goal) `θ₀ = ((β₀_c)_c, τ₀)`. -/
noncomputable def θ₀S : ES κ := mk (β₀S tr cell law) (τ₀S tr num cell law)

/-- `A_c = E[1{c(O) = c} ∂_β s_{β₀_c}]`. -/
noncomputable def AS (c : κ) : ℝ := law.E (fun o => ind cell c o * sc' tr (β₀S tr cell law c) o)

/-- `Ḡ_c = E[1{c(O) = c} ∂_β g_{β₀_c}]`, the sensitivity of eq. (15) to cell `c`'s parameter. -/
noncomputable def GS (c : κ) : ℝ :=
  law.E (fun o => ind cell c o * g' tr num (β₀S tr cell law c) o)

/-- The [inverse Jacobian](goal): `v ↦ ((v_c/A_c)_c, ∑_c Ḡ_c v_c/A_c − v_τ)`. -/
noncomputable def JinvS : ES κ →L[ℝ] ES κ :=
  ∑ c, ((AS tr cell law c)⁻¹ • bc c).smulRight (ec c + GS tr num cell law c • et)
    - (bt (κ := κ)).smulRight et

omit [Fintype κ] in
/-- [A statistic that depends on the cell splits over cells](goal). -/
lemma E_cell (F : κ → O → ℝ) [Fintype κ] :
    law.E (fun o => F (cell o) o) = ∑ c, law.E (fun o => ind cell c o * F c o) := by
  unfold FiniteDesign.E
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

omit [DecidableEq κ] in
lemma E_sum (F : κ → O → ℝ) : law.E (fun o => ∑ c, F c o) = ∑ c, law.E (F c) := by
  unfold FiniteDesign.E
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype κ] [Fintype O] in
lemma bc_ψS (θ : ES κ) (c : κ) (o : O) [Fintype κ] :
    bc c (ψS tr num cell θ o) = ind cell c o * sc tr (bc c θ) o := by
  rw [ψS, bc_pair]
  unfold ind
  split_ifs with h
  · subst h; simp
  · simp

omit [Fintype κ] [Fintype O] in
lemma bt_ψS (θ : ES κ) (o : O) :
    bt (ψS tr num cell θ o) = gβ tr num (bc (cell o) θ) o - bt θ := by
  rw [ψS, bt_pair]

lemma bc_θ₀S (c : κ) : bc c (θ₀S tr num cell law) = β₀S tr cell law c := by
  rw [θ₀S, bc_mk]

lemma bt_θ₀S : bt (θ₀S tr num cell law) = τ₀S tr num cell law := by
  rw [θ₀S, bt_mk]

variable {tr cell law}

section Pos

variable (hcell : ∀ c, 0 < mS tr cell law c ∧ mS tr cell law c < qS cell law c)
include hcell

omit [Fintype κ] in
lemma qS_pos (c : κ) : 0 < qS cell law c := (hcell c).1.trans (hcell c).2

omit [Fintype κ] in
lemma pS_pos (c : κ) : 0 < pS tr cell law c := div_pos (hcell c).1 (qS_pos hcell c)

omit [Fintype κ] in
lemma pS_lt_one (c : κ) : pS tr cell law c < 1 := (div_lt_one (qS_pos hcell c)).2 (hcell c).2

omit [Fintype κ] in
lemma mS_eq (c : κ) : mS tr cell law c = pS tr cell law c * qS cell law c := by
  have := (qS_pos hcell c).ne'
  unfold pS; field_simp

omit [Fintype κ] in
lemma AS_eq (c : κ) : AS tr cell law c = -(qS cell law c * (1 - pS tr cell law c)) := by
  have hp := pS_pos hcell c
  unfold AS
  rw [law.E_congr fun o => (by unfold sc'; ring : ind cell c o * sc' tr (β₀S tr cell law c) o
      = -Real.exp (-β₀S tr cell law c) * (ind cell c o * treated tr o)),
    FiniteDesign.E_const_mul, show law.E (fun o => ind cell c o * treated tr o) = mS tr cell law c
      from rfl, mS_eq hcell, β₀S, exp_neg_logit hp (pS_lt_one hcell c)]
  field_simp

omit [Fintype κ] in
lemma E_ind_sc (c : κ) : law.E (fun o => ind cell c o * sc tr (β₀S tr cell law c) o) = 0 := by
  have hp := pS_pos hcell c
  rw [law.E_congr fun o => (by unfold sc; ring : ind cell c o * sc tr (β₀S tr cell law c) o
      = (1 + Real.exp (-β₀S tr cell law c)) * (ind cell c o * treated tr o) - ind cell c o),
    FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    show law.E (fun o => ind cell c o * treated tr o) = mS tr cell law c from rfl,
    show law.E (ind cell c) = qS cell law c from rfl, mS_eq hcell, β₀S,
    exp_neg_logit hp (pS_lt_one hcell c)]
  field_simp
  ring

variable [MeasurableSpace O] [MeasurableSingletonClass O]

omit hcell in
lemma JS_apply (v : ES κ) : (∫ o, DS tr num cell (θ₀S tr num cell law) o ∂law.toMeasure) v
    = ∑ o, law.p o • DS tr num cell (θ₀S tr num cell law) o v := by
  rw [integral_toMeasure_vec, sum_apply]
  simp only [smul_apply]

omit hcell in
lemma bc_JS (c : κ) (v : ES κ) :
    bc c ((∫ o, DS tr num cell (θ₀S tr num cell law) o ∂law.toMeasure) v)
      = AS tr cell law c * bc c v := by
  rw [JS_apply, map_sum]
  simp only [map_smul, DS_apply, bc_pair, bc_θ₀S, smul_eq_mul]
  unfold AS FiniteDesign.E
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : cell o = c
  · subst h; simp [ind]; ring
  · simp [ind, h]

omit hcell in
lemma bt_JS (v : ES κ) :
    bt ((∫ o, DS tr num cell (θ₀S tr num cell law) o ∂law.toMeasure) v)
      = ∑ c, GS tr num cell law c * bc c v - bt v := by
  rw [JS_apply, map_sum]
  simp only [map_smul, DS_apply, bt_pair, bc_θ₀S, smul_eq_mul]
  have h := E_cell cell law (fun c o => g' tr num (β₀S tr cell law c) o * bc c v - bt v)
  unfold FiniteDesign.E at h
  rw [h]
  have : ∀ c, ∑ o, law.p o * (ind cell c o * (g' tr num (β₀S tr cell law c) o * bc c v - bt v))
      = GS tr num cell law c * bc c v - qS cell law c * bt v := fun c => by
    unfold GS qS FiniteDesign.E
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  have hq : ∑ c, qS cell law c = 1 := by
    show ∑ c, law.E (ind cell c) = 1
    rw [← E_sum]
    unfold FiniteDesign.E ind
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    exact law.p_sum
  rw [hq, one_mul]

omit [MeasurableSpace O] [MeasurableSingletonClass O] hcell in
lemma bc_JinvS (c : κ) (v : ES κ) : bc c (JinvS tr num cell law v) = (AS tr cell law c)⁻¹
    * bc c v := by
  simp [JinvS, Pi.single_apply]

omit [MeasurableSpace O] [MeasurableSingletonClass O] hcell in
lemma bt_JinvS (v : ES κ) :
    bt (JinvS tr num cell law v) = ∑ c, (AS tr cell law c)⁻¹ * bc c v * GS tr num cell law c
      - bt v := by
  simp [JinvS]

/-- **The saturated stacked score satisfies the smooth Z-estimator regularity** when [every cell
has both treatments with positive probability](hyp:hcell). -/
noncomputable def regS :
    SmoothZEstimatorRegularity (ψS tr num cell) (θ₀S tr num cell law) law.toMeasure where
  identification := by
    rw [integral_toMeasure_vec]
    refine extS (fun c => ?_) ?_
    · simp only [map_sum, map_smul, smul_eq_mul, map_zero, bc_ψS, bc_θ₀S]
      exact E_ind_sc hcell c
    · simp only [map_sum, map_smul, smul_eq_mul, map_zero, bt_ψS, bc_θ₀S, bt_θ₀S]
      have := FiniteDesign.E_sub law (g0 tr num cell law) (fun _ => τ₀S tr num cell law)
      rw [FiniteDesign.E_const] at this
      unfold FiniteDesign.E at this
      rw [show τ₀S tr num cell law = ∑ o, law.p o * g0 tr num cell law o from rfl] at this ⊢
      simpa [g0] using this
  score_meas := measurable_of_finite _
  score_finite_var := Integrable.of_finite
  deriv := DS tr num cell
  hasFDeriv := hasFDerivAt_ψS tr num cell
  deriv_at_target_meas := measurable_of_finite _
  deriv_at_target_integrable := Integrable.of_finite
  deriv_lipschitz := ⟨1, one_pos,
    fun o => (1 + |num o|) * Kc (bc (cell o) (θ₀S tr num cell law)),
    measurable_of_finite _, Integrable.of_finite, fun o => by unfold Kc; positivity,
    fun θ hθ θ' hθ' o => DS_lipschitz tr num cell _ o hθ hθ'⟩
  jacobianInv := JinvS tr num cell law
  jacobian_inverse := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    refine extS (fun c => ?_) ?_
    · have hA : AS tr cell law c ≠ 0 := by
        rw [AS_eq hcell]
        have := qS_pos hcell c; have := pS_lt_one hcell c
        nlinarith
      rw [bc_JS, bc_JinvS]
      field_simp
    · rw [bt_JS, bt_JinvS]
      simp only [bc_JinvS]
      rw [Finset.sum_congr rfl fun c _ => (by ring : GS tr num cell law c
        * ((AS tr cell law c)⁻¹ * bc c v) = (AS tr cell law c)⁻¹ * bc c v * GS tr num cell law c)]
      ring

end Pos

end Law

/-! ### The estimator and its asymptotics -/

section Estimator

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {O : Type*} [Fintype O] (tr : O → Bool)
  (num : O → ℝ) (cell : O → κ)

/-- The [empirical treated fraction in cell `c`](goal) of [`n` clusters](hyp:x),
`Ā_c = ∑ 1{c(O_i) = c} A_i / ∑ 1{c(O_i) = c}`. -/
noncomputable def zbarS (n : ℕ) (x : Fin n → O) (c : κ) : ℝ :=
  (∑ i, ind cell c (x i) * treated tr (x i)) / ∑ i, ind cell c (x i)

/-- [Every cell of the sample has both treatments](goal), so the empirical equation has a root. -/
def Inner (n : ℕ) (x : Fin n → O) : Prop :=
  ∀ c, 0 < zbarS tr cell n x c ∧ zbarS tr cell n x c < 1

open Classical in
/-- **Eq. (16) with the estimated saturated propensity, stacked.** [The root `θ̂`](goal) of the
empirical stacked equation when every cell has both treatments: `β̂_c = logit Ā_c` (the logistic
MLE, cell by cell) and `τ̂ = n⁻¹ ∑ g_{β̂_{c(O_i)}}(O_i)`. Otherwise `0`. -/
noncomputable def estS (n : ℕ) (x : Fin n → O) : ES κ :=
  if Inner tr cell n x then
    mk (fun c => logit (zbarS tr cell n x c))
      ((∑ i, gβ tr num (logit (zbarS tr cell n x (cell (x i)))) (x i)) / n)
  else 0

omit [Fintype O] in
lemma estS_of_inner {n : ℕ} {x : Fin n → O} (h : Inner tr cell n x) :
    estS tr num cell n x = mk (fun c => logit (zbarS tr cell n x c))
      ((∑ i, gβ tr num (logit (zbarS tr cell n x (cell (x i)))) (x i)) / n) := by
  unfold estS
  simp only [h, ite_true]

omit [Fintype O] in
/-- [`θ̂` solves the empirical stacked equation exactly](goal) when [every cell has both
treatments](hyp:h). -/
lemma estS_root {n : ℕ} {x : Fin n → O} (h : Inner tr cell n x) :
    ∑ i, ψS tr num cell (estS tr num cell n x) (x i) = 0 := by
  rw [estS_of_inner tr num cell h]
  refine extS (fun c => ?_) ?_
  · rw [map_sum, map_zero]
    simp only [bc_ψS, bc_mk]
    have hz := h c
    set z := zbarS tr cell n x c with hzdef
    have hden : ∑ i, ind cell c (x i) ≠ 0 := by
      intro h0
      have : z = 0 := by rw [hzdef, zbarS, h0, div_zero]
      linarith [hz.1]
    have hz' : ∑ i, ind cell c (x i) * treated tr (x i) = z * ∑ i, ind cell c (x i) := by
      rw [hzdef, zbarS]; field_simp
    have hz0 := hz.1.ne'
    unfold sc
    rw [exp_neg_logit hz.1 hz.2, Finset.sum_congr rfl fun i _ => (by ring :
      ind cell c (x i) * (treated tr (x i) * (1 + (1 - z) / z) - 1)
        = ind cell c (x i) * treated tr (x i) * (1 + (1 - z) / z) - ind cell c (x i)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hz']
    field_simp
    ring
  · rw [map_sum, map_zero]
    simp only [bt_ψS, bc_mk, bt_mk]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring

omit [Fintype κ] [Fintype O] in
/-- [`g_{b(c(o))}(o)` split by cell](goal). -/
lemma gβ_cell (b : κ → ℝ) (o : O) [Fintype κ] :
    gβ tr num (b (cell o)) o = ∑ c, ((1 + Real.exp (-b c)) * (num o * treated tr o * ind cell c o)
      + (1 + Real.exp (b c)) * (num o * (1 - treated tr o) * ind cell c o)) := by
  rw [Finset.sum_congr rfl fun c _ => (by unfold gβ; ring :
    (1 + Real.exp (-b c)) * (num o * treated tr o * ind cell c o)
      + (1 + Real.exp (b c)) * (num o * (1 - treated tr o) * ind cell c o)
      = ind cell c o * gβ tr num (b c) o)]
  simp only [ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [MeasurableSpace O] [MeasurableSingletonClass O] {law : FiniteDesign O}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S : IIDSample Ω O μ law.toMeasure)

/-- The [estimator on the first `n` clusters of the sample](goal). -/
noncomputable def θhatS (n : ℕ) (ω : Ω) : ES κ := estS tr num cell n (S.sampleVector n ω)

omit [Fintype κ] [MeasurableSingletonClass O] [IsProbabilityMeasure μ] in
lemma zbarS_sample {n : ℕ} (hn : n ≠ 0) (ω : Ω) (c : κ) :
    zbarS tr cell n (S.sampleVector n ω) c
      = sampleMean (fun o => ind cell c o * treated tr o) S.Z n ω
        / sampleMean (ind cell c) S.Z n ω := by
  unfold zbarS sampleMean IIDSample.sampleVector
  rw [Fin.sum_univ_eq_sum_range (fun i => ind cell c (S.Z i ω) * treated tr (S.Z i ω)) n,
    Fin.sum_univ_eq_sum_range (fun i => ind cell c (S.Z i ω)) n,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 hn)]

omit [MeasurableSingletonClass O] [IsProbabilityMeasure μ] in
lemma gsumS_sample (b : κ → ℝ) (n : ℕ) (ω : Ω) :
    (∑ i, gβ tr num (b (cell (S.sampleVector n ω i))) (S.sampleVector n ω i)) / n
      = ∑ c, ((1 + Real.exp (-b c))
          * sampleMean (fun o => num o * treated tr o * ind cell c o) S.Z n ω
        + (1 + Real.exp (b c))
          * sampleMean (fun o => num o * (1 - treated tr o) * ind cell c o) S.Z n ω) := by
  unfold sampleMean IIDSample.sampleVector
  rw [Fin.sum_univ_eq_sum_range (fun i => gβ tr num (b (cell (S.Z i ω))) (S.Z i ω)) n]
  simp only [gβ_cell tr num cell b]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

omit [IsProbabilityMeasure μ] in
lemma measurable_θhatS (n : ℕ) : Measurable (θhatS tr num cell S n) :=
  (measurable_of_finite (estS tr num cell n)).comp (Measurable.of_eval fun i => S.meas i)

section Asymptotics

variable (hcell : ∀ c, 0 < mS tr cell law c ∧ mS tr cell law c < qS cell law c)
include hcell

/-- [Almost surely, eventually every cell of the sample has both treatments](goal). -/
lemma eventually_inner :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, n ≠ 0 ∧ Inner tr cell n (S.sampleVector n ω) := by
  filter_upwards [ae_all_iff.2 fun c => slln S (ind cell c),
    ae_all_iff.2 fun c => slln S (fun o => ind cell c o * treated tr o)] with ω hq hm
  have hz : ∀ c, Tendsto (fun n => sampleMean (fun o => ind cell c o * treated tr o) S.Z n ω
      / sampleMean (ind cell c) S.Z n ω) atTop (𝓝 (pS tr cell law c)) :=
    fun c => (hm c).div (hq c) (qS_pos hcell c).ne'
  filter_upwards [eventually_ne_atTop 0, eventually_all.2 fun c =>
    (hz c).eventually (Ioo_mem_nhds (pS_pos hcell c) (pS_lt_one hcell c))] with n hn hin
  exact ⟨hn, fun c => by rw [zbarS_sample tr cell S hn]; exact hin c⟩

omit [MeasurableSpace O] [MeasurableSingletonClass O] hcell in
lemma τ₀S_eq : ∑ c, ((1 + Real.exp (-β₀S tr cell law c))
      * law.E (fun o => num o * treated tr o * ind cell c o)
      + (1 + Real.exp (β₀S tr cell law c))
      * law.E (fun o => num o * (1 - treated tr o) * ind cell c o)) = τ₀S tr num cell law := by
  unfold τ₀S g0
  rw [law.E_congr fun o => gβ_cell tr num cell (β₀S tr cell law) o, E_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [FiniteDesign.E_add, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]

/-- **Consistency, almost surely.** [`θ̂_n → θ₀` almost surely](goal) when [every cell has both
treatments with positive probability](hyp:hcell). -/
theorem sat_consistent_ae :
    ∀ᵐ ω ∂μ, Tendsto (fun n => θhatS tr num cell S n ω) atTop (𝓝 (θ₀S tr num cell law)) := by
  filter_upwards [ae_all_iff.2 fun c => slln S (ind cell c),
    ae_all_iff.2 fun c => slln S (fun o => ind cell c o * treated tr o),
    ae_all_iff.2 fun c => slln S (fun o => num o * treated tr o * ind cell c o),
    ae_all_iff.2 fun c => slln S (fun o => num o * (1 - treated tr o) * ind cell c o),
    eventually_inner tr cell S hcell] with ω hq hm h1 h0 hev
  set r := fun n c => sampleMean (fun o => ind cell c o * treated tr o) S.Z n ω
      / sampleMean (ind cell c) S.Z n ω with hr
  have hz : ∀ c, Tendsto (fun n => r n c) atTop (𝓝 (pS tr cell law c)) :=
    fun c => (hm c).div (hq c) (qS_pos hcell c).ne'
  have hβ : ∀ c, Tendsto (fun n => logit (r n c)) atTop (𝓝 (β₀S tr cell law c)) := fun c =>
    ((hz c).div (tendsto_const_nhds.sub (hz c)) (sub_pos.2 (pS_lt_one hcell c)).ne').log
      (div_pos (pS_pos hcell c) (sub_pos.2 (pS_lt_one hcell c))).ne'
  have hlim : Tendsto (fun n => mk (fun c => logit (r n c)) (∑ c, ((1 + Real.exp (-logit (r n c)))
        * sampleMean (fun o => num o * treated tr o * ind cell c o) S.Z n ω
      + (1 + Real.exp (logit (r n c)))
        * sampleMean (fun o => num o * (1 - treated tr o) * ind cell c o) S.Z n ω))) atTop
      (𝓝 (mk (β₀S tr cell law) (∑ c, ((1 + Real.exp (-β₀S tr cell law c))
        * law.E (fun o => num o * treated tr o * ind cell c o)
        + (1 + Real.exp (β₀S tr cell law c))
        * law.E (fun o => num o * (1 - treated tr o) * ind cell c o))))) := by
    unfold mk
    refine (tendsto_finsetSum _ fun c _ => (hβ c).smul_const _).add
      (Tendsto.smul_const (tendsto_finsetSum _ fun c _ => ?_) _)
    exact (((tendsto_const_nhds (x := (1 : ℝ))).add
      ((Real.continuous_exp.tendsto _).comp (hβ c).neg)).mul (h1 c)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((Real.continuous_exp.tendsto _).comp (hβ c))).mul (h0 c))
  rw [τ₀S_eq tr num cell] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with n hn
  rw [θhatS, estS_of_inner tr num cell hn.2]
  have hg := gsumS_sample tr num cell S (fun c => logit (zbarS tr cell n (S.sampleVector n ω) c))
    n ω
  simp only [zbarS_sample tr cell S hn.1] at hg ⊢
  rw [hg]

/-- **Consistency in probability** of [`θ̂`](goal). -/
theorem sat_consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < ‖θhatS tr num cell S n ω - θ₀S tr num cell law‖})
      atTop (𝓝 0) := by
  have hm := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (measurable_θhatS tr num cell S n).aestronglyMeasurable)
    (sat_consistent_ae tr num cell S hcell))
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hm ε hε) (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-- **The estimating-equation residual is negligible**: [`n^{-1/2} ∑_{i<n} ψ_θ̂(O_i) = o_p(1)`
](goal). It vanishes once every cell has both treatments, which happens eventually almost
surely. -/
theorem sat_residual :
    IsLittleOp (fun n ω => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ψS tr num cell (θhatS tr num cell S n ω) (S.Z i ω)‖)
      (fun _ => (1 : ℝ)) μ := by
  have hF : ∀ n : ℕ, (fun ω => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ψS tr num cell (θhatS tr num cell S n ω) (S.Z i ω)‖)
      = (fun x : Fin n → O => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i, ψS tr num cell (estS tr num cell n x) (x i)‖) ∘ S.sampleVector n := fun n => by
    funext ω
    simp only [Function.comp_apply, θhatS]
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => ψS tr num cell (estS tr num cell n (S.sampleVector n ω)) (S.Z i ω)) n]
    rfl
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ψS tr num cell (θhatS tr num cell S n ω) (S.Z i ω)‖) μ := fun n => by
    rw [hF n]
    exact ((measurable_of_finite (fun x : Fin n → O => ‖(Real.sqrt (n : ℝ))⁻¹ •
      ∑ i, ψS tr num cell (estS tr num cell n x) (x i)‖)).comp
        (Measurable.of_eval fun i => S.meas i)).aestronglyMeasurable
  have hAE : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ‖(Real.sqrt (n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, ψS tr num cell (θhatS tr num cell S n ω) (S.Z i ω)‖) atTop
      (𝓝 0) := by
    filter_upwards [eventually_inner tr cell S hcell] with ω hev
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have h := congrFun (hF n) ω
    simp only [Function.comp_apply] at h
    rw [h, estS_root tr num cell hn.2, smul_zero, norm_zero]
  have hm := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae hmeas hAE)
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hm ε hε) (fun _ => zero_le)
    (fun n => measure_mono fun ω hω => ?_)
  simp only [Set.mem_ofPred_eq, mul_one, sub_zero] at hω ⊢
  exact hω

omit [IsProbabilityMeasure μ] in
/-- **The influence function of `τ̂`**, through the stacked-score formula `component_influence`:
[`IF_τ = g_{β₀_{c(o)}}(o) − τ₀ + Ḡ_{c(o)} s_{β₀_{c(o)}}(o)/(q_{c(o)}(1 − p_{c(o)}))`](goal), the
known-propensity influence function plus the correction for estimating the cell's parameter. -/
theorem sat_tau_influence (o : O) :
    bt ((regS num hcell).influence o)
      = g0 tr num cell law o - τ₀S tr num cell law
        + GS tr num cell law (cell o) / (qS cell law (cell o) * (1 - pS tr cell law (cell o)))
          * sc tr (β₀S tr cell law (cell o)) o := by
  have hrow : (bt (κ := κ)).comp (regS num hcell).jacobian
      = (∑ c, GS tr num cell law c • bc c) - bt := by
    ext1 v
    show bt ((∫ o, DS tr num cell (θ₀S tr num cell law) o ∂law.toMeasure) v) = _
    rw [bt_JS]
    simp
  rw [component_influence (regS num hcell) bt _ hrow o]
  show _ + (∑ c, GS tr num cell law c • bc c)
    (-(JinvS tr num cell law (ψS tr num cell (θ₀S tr num cell law) o))) = _
  simp only [sum_apply, smul_apply, map_neg, bc_JinvS, bc_ψS, bt_ψS, bc_θ₀S, bt_θ₀S, smul_eq_mul]
  have hA := AS_eq hcell (cell o)
  have hq := (qS_pos hcell (cell o)).ne'
  have hp := (sub_pos.2 (pS_lt_one hcell (cell o))).ne'
  rw [Finset.sum_eq_single (cell o) (fun c _ hc => by simp [ind, Ne.symm hc])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ind, ite_true, one_mul, g0, hA]
  field_simp

omit [IsProbabilityMeasure μ] in
/-- **§5.2 (l. 321), saturated model: asymptotic normality.** [`√n(τ̂_n − τ₀)` converges in
distribution to `N(0, E[IF_τ²])`](goal). Regularity, consistency and the residual are all
proved. -/
theorem sat_asymp_normal [IsProbabilityMeasure μ] :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (bt (θhatS tr num cell S n ω) - τ₀S tr num cell law)) atTop
      id (fun _ => μ) (gaussianReal 0 (law.E (fun o => (g0 tr num cell law o - τ₀S tr num cell law
        + GS tr num cell law (cell o) / (qS cell law (cell o) * (1 - pS tr cell law (cell o)))
          * sc tr (β₀S tr cell law (cell o)) o) ^ 2)).toNNReal) := by
  have h := component_tendsto_normal (ψS tr num cell) (θ₀S tr num cell law) law.toMeasure
    (regS num hcell) S (θhatS tr num cell S) (sat_consistent tr num cell S hcell)
    (sat_residual tr num cell S hcell) (fun n => (measurable_θhatS tr num cell S n).aemeasurable) bt
  rw [bt_θ₀S, FiniteDesign.integral_toMeasure] at h
  rwa [law.E_congr fun o => by rw [sat_tau_influence tr num cell hcell o]] at h

/-- **§5.2 (l. 321), saturated model: consistency.** [`τ̂_n → τ₀` in probability](goal). -/
theorem sat_tau_consistent :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |bt (θhatS tr num cell S n ω) - τ₀S tr num cell law|})
      atTop (𝓝 0) := by
  have h := component_consistent (θ₀S tr num cell law) (θhatS tr num cell S)
    (sat_consistent tr num cell S hcell) bt
  rwa [bt_θ₀S] at h

end Asymptotics

end Estimator

/-! ### Variance reduction in the saturated model -/

section Variance

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {O : Type*} [Fintype O] (tr : O → Bool)
  (num : O → ℝ) (cell : O → κ) (law : FiniteDesign O)

/-- The correction coefficient `k_c = Ḡ_c/(q_c(1 − p_c))` of cell `c`. -/
noncomputable def kS (c : κ) : ℝ :=
  GS tr num cell law c / (qS cell law c * (1 - pS tr cell law c))

omit [Fintype O] in
/-- The pointwise identity behind the variance reduction, at a parameter `β` with `σ(β) = p`. -/
lemma sq_identity {β p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu : Real.exp (-β) = (1 - p) / p)
    (hv : Real.exp β = p / (1 - p)) (k τ : ℝ) (o : O) :
    (gβ tr num β o - τ + k * sc tr β o) ^ 2
      = (gβ tr num β o - τ) ^ 2 + (-2 * k / p) * g' tr num β o + (-2 * k * τ) * sc tr β o
        + (k ^ 2 * ((1 - p) / p) ^ 2 - k ^ 2) * treated tr o + k ^ 2 := by
  have hq : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
  have hp : p ≠ 0 := hp0.ne'
  unfold gβ sc g'
  rw [hu, hv]
  rcases treated_cases tr o with h | h <;> rw [h] <;> field_simp <;> ring

variable {tr cell law}

/-- **Estimating the saturated propensity reduces the asymptotic variance.** When [every cell has
both treatments with positive probability](hyp:hcell), [`E[IF_τ²] = Var g_{β₀} −
∑_c Ḡ_c²/(q_c p_c (1 − p_c))`](goal), where `Var g_{β₀}` is the asymptotic variance of eq. (16)
with the propensity known. -/
theorem sat_variance_reduction
    (hcell : ∀ c, 0 < mS tr cell law c ∧ mS tr cell law c < qS cell law c) :
    law.E (fun o => (g0 tr num cell law o - τ₀S tr num cell law
        + GS tr num cell law (cell o) / (qS cell law (cell o) * (1 - pS tr cell law (cell o)))
          * sc tr (β₀S tr cell law (cell o)) o) ^ 2)
      = law.Var (g0 tr num cell law) - ∑ c, GS tr num cell law c ^ 2
          / (qS cell law c * pS tr cell law c * (1 - pS tr cell law c)) := by
  set τ := τ₀S tr num cell law
  change law.E (fun o => (g0 tr num cell law o - τ + kS tr num cell law (cell o)
    * sc tr (β₀S tr cell law (cell o)) o) ^ 2) = _
  have hpt : ∀ o, (g0 tr num cell law o - τ + kS tr num cell law (cell o)
      * sc tr (β₀S tr cell law (cell o)) o) ^ 2
      = (g0 tr num cell law o - τ) ^ 2
        + ((-2 * kS tr num cell law (cell o) / pS tr cell law (cell o))
            * g' tr num (β₀S tr cell law (cell o)) o
          + (-2 * kS tr num cell law (cell o) * τ) * sc tr (β₀S tr cell law (cell o)) o
          + (kS tr num cell law (cell o) ^ 2 * ((1 - pS tr cell law (cell o))
              / pS tr cell law (cell o)) ^ 2 - kS tr num cell law (cell o) ^ 2) * treated tr o
          + kS tr num cell law (cell o) ^ 2) := fun o => by
    have hp0 := pS_pos hcell (cell o)
    have hp1 := pS_lt_one hcell (cell o)
    unfold g0
    rw [sq_identity tr num (β := β₀S tr cell law (cell o)) hp0 hp1
      (by rw [β₀S]; exact exp_neg_logit hp0 hp1) (by rw [β₀S]; exact exp_logit hp0 hp1)]
    ring
  rw [law.E_congr hpt, FiniteDesign.E_add, E_cell cell law (fun c o =>
    (-2 * kS tr num cell law c / pS tr cell law c) * g' tr num (β₀S tr cell law c) o
      + (-2 * kS tr num cell law c * τ) * sc tr (β₀S tr cell law c) o
      + (kS tr num cell law c ^ 2 * ((1 - pS tr cell law c) / pS tr cell law c) ^ 2
        - kS tr num cell law c ^ 2) * treated tr o + kS tr num cell law c ^ 2)]
  have hc : ∀ c, law.E (fun o => ind cell c o *
      ((-2 * kS tr num cell law c / pS tr cell law c) * g' tr num (β₀S tr cell law c) o
        + (-2 * kS tr num cell law c * τ) * sc tr (β₀S tr cell law c) o
        + (kS tr num cell law c ^ 2 * ((1 - pS tr cell law c) / pS tr cell law c) ^ 2
          - kS tr num cell law c ^ 2) * treated tr o + kS tr num cell law c ^ 2))
      = -(GS tr num cell law c ^ 2
          / (qS cell law c * pS tr cell law c * (1 - pS tr cell law c))) := fun c => by
    rw [law.E_congr fun o => (by ring : ind cell c o *
      ((-2 * kS tr num cell law c / pS tr cell law c) * g' tr num (β₀S tr cell law c) o
        + (-2 * kS tr num cell law c * τ) * sc tr (β₀S tr cell law c) o
        + (kS tr num cell law c ^ 2 * ((1 - pS tr cell law c) / pS tr cell law c) ^ 2
          - kS tr num cell law c ^ 2) * treated tr o + kS tr num cell law c ^ 2)
      = (-2 * kS tr num cell law c / pS tr cell law c)
      * (ind cell c o * g' tr num (β₀S tr cell law c) o)
        + (-2 * kS tr num cell law c * τ) * (ind cell c o * sc tr (β₀S tr cell law c) o)
        + (kS tr num cell law c ^ 2 * ((1 - pS tr cell law c) / pS tr cell law c) ^ 2
          - kS tr num cell law c ^ 2) * (ind cell c o * treated tr o)
        + kS tr num cell law c ^ 2 * ind cell c o),
      FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
      FiniteDesign.E_const_mul, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
      E_ind_sc hcell c,
      show law.E (fun o => ind cell c o * g' tr num (β₀S tr cell law c) o) = GS tr num cell law c
        from rfl,
      show law.E (fun o => ind cell c o * treated tr o) = mS tr cell law c from rfl,
      show law.E (ind cell c) = qS cell law c from rfl, mS_eq hcell c]
    have hq := (qS_pos hcell c).ne'
    have hp := (pS_pos hcell c).ne'
    have hp1 := (sub_pos.2 (pS_lt_one hcell c)).ne'
    unfold kS
    field_simp
    ring
  rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_neg_distrib]
  rfl

/-- [`E[IF_τ²] ≤ Var g_{β₀}`](goal) in the saturated model: plugging in the estimated propensity
is never worse asymptotically than plugging in the true one. -/
theorem sat_variance_le
    (hcell : ∀ c, 0 < mS tr cell law c ∧ mS tr cell law c < qS cell law c) :
    law.E (fun o => (g0 tr num cell law o - τ₀S tr num cell law
        + GS tr num cell law (cell o) / (qS cell law (cell o) * (1 - pS tr cell law (cell o)))
          * sc tr (β₀S tr cell law (cell o)) o) ^ 2)
      ≤ law.Var (g0 tr num cell law) := by
  rw [sat_variance_reduction num hcell]
  have : 0 ≤ ∑ c, GS tr num cell law c ^ 2
      / (qS cell law c * pS tr cell law c * (1 - pS tr cell law c)) :=
    Finset.sum_nonneg fun c _ => div_nonneg (sq_nonneg _)
      (mul_pos (mul_pos (qS_pos hcell c) (pS_pos hcell c)) (sub_pos.2 (pS_lt_one hcell c))).le
  linarith

end Variance

/-! ### The bridge to eq. (15): one parameter per (size class, covariate) cell -/

section Bridge

lemma sum_fin1 (f : (Fin 1 → Bool) → ℝ) :
    ∑ z, f z = f (fun _ => true) + f (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

lemma fin1_eq (z : Fin 1 → Bool) : z = fun _ => z 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]

variable {Sz : Type*} {Ωc : Sz → Type*} {M C : Sz → Type*} [∀ s, Fintype (M s)]
  (c : ∀ s, Ωc s → C s)
  (π : ∀ s, Alloc (Sfull (N := fun _ => Fin 1) (M := M) s))
  (key : ∀ s, (j : M s) → ↥(Sfull (N := fun _ => Fin 1) (M := M) s j))
  (Y : ∀ s, Ωc s → (j : M s) → PSIM.Loc (Sfull (N := fun _ => Fin 1) (M := M) s) j → ℝ)
  (a : Bool)

/-- The [cell of a cluster](goal): its size class and covariates. -/
def zcell (o : ZObs Ωc (fun _ : Sz => Fin 1)) : (s : Sz) × C s := ⟨o.1, c o.1 o.2.1⟩

/-- The [saturated logistic propensity model](goal): `e_β(1 | s, x) = σ(β_{(s,x)})`, one
parameter per (size class, covariate) cell. -/
noncomputable def eModelS (β : ((s : Sz) × C s) → ℝ) : ∀ s, C s → (Fin 1 → Bool) → ℝ :=
  fun s x z => if z 0 then sig (β ⟨s, x⟩) else 1 - sig (β ⟨s, x⟩)

/-- **`g` is eq. (15) with the saturated model's propensity.** -/
lemma gβ_eq_clusterIPW_S (β : ((s : Sz) × C s) → ℝ) (o : ZObs Ωc (fun _ : Sz => Fin 1)) :
    gβ ztr (znum c π key Y a) (β (zcell c o)) o = clusterIPW c π key Y (eModelS β) a o := by
  rw [gβ_eq_clusterIPW, clusterIPW_div c π key Y (eModel _), clusterIPW_div c π key Y (eModelS β)]
  rfl

variable [Fintype Sz] [DecidableEq Sz] [∀ s, Fintype (Ωc s)] [∀ s, Fintype (C s)]
  [∀ s, DecidableEq (C s)] (w : FiniteDesign Sz) (P : ∀ s, FiniteDesign (Ωc s × (Fin 1 → Bool)))

omit [∀ s, Fintype (M s)] [Fintype Sz] [DecidableEq Sz] [∀ s, Fintype (C s)] in
lemma pC_split (s : Sz) (x : C s) :
    pC (P s) (c s) x = pCZ (P s) (c s) x (fun _ => true) + pCZ (P s) (c s) x (fun _ => false) := by
  unfold pC pΩ pCZ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sum_fin1]
  split_ifs <;> simp

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] in
lemma qS_mix (s : Sz) (x : C s) :
    qS (zcell c) (mixLaw w P) ⟨s, x⟩ = w.p s * pC (P s) (c s) x := by
  unfold qS
  rw [E_mixLaw, Fintype.sum_eq_single s fun s' hs' => by
    have : ∀ q, ind (zcell c) (⟨s, x⟩ : (s : Sz) × C s) (⟨s', q⟩ : ZObs Ωc (fun _ : Sz => Fin 1))
        = 0 := fun q => by simp [ind, zcell, hs']
    simp [FiniteDesign.E, this]]
  congr 1
  unfold FiniteDesign.E pC pΩ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [ind, zcell, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  split_ifs <;> simp

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] in
lemma mS_mix (s : Sz) (x : C s) :
    mS ztr (zcell c) (mixLaw w P) ⟨s, x⟩ = w.p s * pCZ (P s) (c s) x (fun _ => true) := by
  unfold mS
  rw [E_mixLaw, Fintype.sum_eq_single s fun s' hs' => by
    have : ∀ q, ind (zcell c) (⟨s, x⟩ : (s : Sz) × C s) (⟨s', q⟩ : ZObs Ωc (fun _ : Sz => Fin 1))
        = 0 := fun q => by simp [ind, zcell, hs']
    simp [FiniteDesign.E, this]]
  congr 1
  unfold FiniteDesign.E pCZ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sum_fin1]
  simp only [ind, zcell, Sigma.mk.inj_iff, heq_eq_eq, true_and, treated, ztr]
  split_ifs <;> simp_all

variable {c w P}

section Pos

variable (hw : ∀ s, 0 < w.p s)
  (hprop : ∀ s x, 0 < pCZ (P s) (c s) x (fun _ => true)
    ∧ pCZ (P s) (c s) x (fun _ => true) < pC (P s) (c s) x)
include hw hprop

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] in
/-- [Every cell has both treatments with positive probability](goal) when [every size class has
positive probability](hyp:hw) and [every covariate value both treatments](hyp:hprop). -/
lemma hcell_of : ∀ k, 0 < mS ztr (zcell c) (mixLaw w P) k
    ∧ mS ztr (zcell c) (mixLaw w P) k < qS (zcell c) (mixLaw w P) k := by
  rintro ⟨s, x⟩
  rw [qS_mix, mS_mix]
  exact ⟨mul_pos (hw s) (hprop s x).1, mul_lt_mul_of_pos_left (hprop s x).2 (hw s)⟩

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] in
lemma pS_mix (s : Sz) (x : C s) :
    pS ztr (zcell c) (mixLaw w P) ⟨s, x⟩ = prop (P s) (c s) x (fun _ => true) := by
  have h1 := (hw s).ne'
  have h2 : pC (P s) (c s) x ≠ 0 := ((hprop s x).1.trans (hprop s x).2).ne'
  unfold pS prop
  rw [mS_mix, qS_mix]
  field_simp

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] [Fintype Sz] [DecidableEq Sz] hw in
lemma prop_true_mem (s : Sz) (x : C s) :
    0 < prop (P s) (c s) x (fun _ => true) ∧ prop (P s) (c s) x (fun _ => true) < 1 := by
  have h2 : 0 < pC (P s) (c s) x := (hprop s x).1.trans (hprop s x).2
  unfold prop
  exact ⟨div_pos (hprop s x).1 h2, (div_lt_one h2).2 (hprop s x).2⟩

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] [Fintype Sz] [DecidableEq Sz] hw in
lemma prop_false (s : Sz) (x : C s) :
    prop (P s) (c s) x (fun _ => false) = 1 - prop (P s) (c s) x (fun _ => true) := by
  have h2 : pC (P s) (c s) x ≠ 0 := ((hprop s x).1.trans (hprop s x).2).ne'
  unfold prop
  rw [pC_split c P s x] at h2 ⊢
  field_simp
  ring

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] in
/-- **The saturated model is correctly specified** when [every size class is possible](hyp:hw) and
[every cell has both treatments possible](hyp:hprop). [The true propensity is `e_{β₀}` at every
observation](goal): with one parameter per cell, `β₀_{(s,x)} = logit Pr(A = 1 | s, x)`. -/
theorem sat_spec (o : ZObs Ωc (fun _ : Sz => Fin 1)) :
    knownProp c P o.1 (c o.1 o.2.1) o.2.2
      = eModelS (β₀S ztr (zcell c) (mixLaw w P)) o.1 (c o.1 o.2.1) o.2.2 := by
  obtain ⟨s, ω, z⟩ := o
  have hm := prop_true_mem hprop s (c s ω)
  unfold eModelS knownProp
  dsimp only
  rw [β₀S, pS_mix hw hprop, sig_logit hm.1 hm.2, fin1_eq z]
  cases z 0
  · simp only [Bool.false_eq_true, ite_false]
    exact prop_false hprop s _
  · simp

omit [∀ s, Fintype (M s)] [∀ s, Fintype (C s)] [Fintype Sz] [DecidableEq Sz] hw in
/-- [Assumption 1 (positivity) holds](goal) when [every covariate value has both
treatments](hyp:hprop). The converse fails: Assumption 1 constrains only types of positive mass,
while `hprop` also asks every covariate value to have positive mass. -/
lemma positivity_of (s : Sz) : Positivity (P s) (c s) := by
  intro ω z _
  have hm := prop_true_mem hprop s (c s ω)
  rw [fin1_eq z]
  cases z 0
  · rw [prop_false hprop]; linarith [hm.2]
  · exact hm.1.ne'

omit [∀ s, Fintype (C s)] in
/-- **Identification, saturated model.** Under [ignorability](hyp:hI), with [every size class
possible](hyp:hw) and [both treatments possible at every covariate value](hyp:hprop), [the centre
`τ₀` of the estimated-propensity eq. (16) is the super-population estimand
`E[Ȳ^k(A_{i*} = a, α)]`](goal). Correct specification is not assumed: the saturated model is
always correctly specified (`sat_spec`). -/
theorem sat_identification (hI : ∀ s, Ignorable (P s) (c s)) :
    τ₀S ztr (znum c π key Y a) (zcell c) (mixLaw w P)
      = (mixLaw w P).E (clusterTarget π key Y a) := by
  rw [← E_clusterIPW c π key Y w P a (fun s _ => hI s) (fun s _ => positivity_of hprop s)]
  unfold τ₀S FiniteDesign.E
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [g0, gβ_eq_clusterIPW_S, clusterIPW_div c π key Y (eModelS _),
    clusterIPW_div c π key Y (knownProp c P), sat_spec hw hprop o]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (S : IIDSample Ω (ZObs Ωc (fun _ : Sz => Fin 1)) μ (mixLaw w P).toMeasure)

/-- **§5.2 (l. 321), estimated propensity, covariate-adjusted.** For iid clusters with one
interventional unit each, estimate the propensity by the saturated logistic model (one parameter
per size class and covariate value) and plug it into eq. (16). Under [ignorability](hyp:hI), with
[every size class possible](hyp:hw) and [both treatments possible at every covariate
value](hyp:hprop), [`√K(τ̂_K − E[Ȳ^k(A_{i*} = a, α)])` converges in distribution to
`N(0, σ²_est)`](goal), with `σ²_est` the sandwich variance, at most the known-propensity variance
(`sat_estimated_variance_le`). These hypotheses are stronger than Assumption 1: every covariate
value must have positive mass (`positivity_of` gives Assumption 1 from them, not conversely). -/
theorem sat_estimated_asymp_normal (hI : ∀ s, Ignorable (P s) (c s)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n * (bt (θhatS ztr (znum c π key Y a) (zcell c) S n ω)
        - (mixLaw w P).E (clusterTarget π key Y a))) atTop id (fun _ => μ)
      (gaussianReal 0 ((mixLaw w P).E (fun o =>
        (g0 ztr (znum c π key Y a) (zcell c) (mixLaw w P) o
          - τ₀S ztr (znum c π key Y a) (zcell c) (mixLaw w P)
          + GS ztr (znum c π key Y a) (zcell c) (mixLaw w P) (zcell c o)
            / (qS (zcell c) (mixLaw w P) (zcell c o)
              * (1 - pS ztr (zcell c) (mixLaw w P) (zcell c o)))
            * sc ztr (β₀S ztr (zcell c) (mixLaw w P) (zcell c o)) o) ^ 2)).toNNReal) := by
  rw [← sat_identification π key Y a hw hprop hI]
  exact sat_asymp_normal ztr (znum c π key Y a) (zcell c) S (hcell_of hw hprop)

/-- **§5.2 (l. 321), estimated propensity, covariate-adjusted: consistency.** Under the
hypotheses of `sat_estimated_asymp_normal`, [`τ̂_K → E[Ȳ^k(A_{i*} = a, α)]` in
probability](goal). -/
theorem sat_estimated_consistent (hI : ∀ s, Ignorable (P s) (c s)) :
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε < |bt (θhatS ztr (znum c π key Y a) (zcell c) S n ω)
      - (mixLaw w P).E (clusterTarget π key Y a)|}) atTop (𝓝 0) := by
  rw [← sat_identification π key Y a hw hprop hI]
  exact sat_tau_consistent ztr (znum c π key Y a) (zcell c) S (hcell_of hw hprop)

omit [∀ s, Fintype (M s)] in
/-- [The covariate-adjusted sandwich variance is at most the known-propensity variance](goal), by
`∑_c Ḡ_c²/(q_c p_c(1 − p_c))`. -/
theorem sat_estimated_variance_le [∀ s, Fintype (M s)] :
    (mixLaw w P).E (fun o =>
        (g0 ztr (znum c π key Y a) (zcell c) (mixLaw w P) o
          - τ₀S ztr (znum c π key Y a) (zcell c) (mixLaw w P)
          + GS ztr (znum c π key Y a) (zcell c) (mixLaw w P) (zcell c o)
            / (qS (zcell c) (mixLaw w P) (zcell c o)
              * (1 - pS ztr (zcell c) (mixLaw w P) (zcell c o)))
            * sc ztr (β₀S ztr (zcell c) (mixLaw w P) (zcell c o)) o) ^ 2)
      ≤ (mixLaw w P).Var (g0 ztr (znum c π key Y a) (zcell c) (mixLaw w P)) :=
  sat_variance_le (znum c π key Y a) (hcell_of hw hprop)

end Pos

end Bridge

end Sat
end Estimated
end ZP
end ExperimentLib
