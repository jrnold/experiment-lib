/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4), Appendix B, Theorem `thm:extra_points_dont_help`:
under a linear model and BRD with `T + 1` probabilities, the minimum-variance unbiased weighting
uses only the first and last stage.

By `var_estW_linear`, `Var[estW α] = K · stageVar α` with the network constant
`K = (1/n²) Σ_j (Σ_i c_{ij})²`. The paper minimises `stageVar α` subject to the unbiasedness
constraints `Σ α_t = 0`, `Σ α_t p_t = 1` by finding the critical point of a Lagrangian. Here
the minimum is proved directly. With `X = Σ_t α_t [v ≤ t]` and `J = [p_0 < u ≤ p_T]`
(`J = [1 ≤ v ≤ T]`), the constraints give `XJ = X` and `E X = 1`, so
`0 ≤ E[(X − cJ)²] = E X² − c` for `c = 1/(p_T − p_0)`.

* `stageVar_ge`: `stageVar α ≥ 1/(p_T − p_0) − 1` for every unbiased weighting (needs only
  `p_0 < p_T`; intermediate probabilities may coincide).
* `endpoint`, `endpoint_unbiased`, `stageVar_endpoint`: the endpoint weights satisfy the
  constraints and attain the bound.
* `stageVar_eq_min_iff`: with strictly increasing probabilities, the bound is attained only by
  the endpoint weights.
* `extra_points_dont_help`: the theorem for the estimator's variance, with uniqueness when the
  network constant is positive. When it is zero every unbiased weighting has variance zero, so
  "the" minimiser is not unique (a hypothesis the paper leaves implicit).
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Linear

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

namespace Schedule

variable {T : ℕ} (P : Schedule T)

/-- The [stage-path value](goal) `X(v) = Σ_{t ≤ T} α_t [v ≤ t]` of [weights](hyp:α) at [an
entry stage](hyp:v). -/
noncomputable def pathX (α : ℕ → ℝ) (v : Fin (T + 2)) : ℝ := ∑ t ∈ range (T + 1), α t * ind t v

/-- The [indicator of entering during the rollout](goal) `[1 ≤ v ≤ T]`. -/
noncomputable def pathJ (v : Fin (T + 2)) : ℝ := ind T v - ind 0 v

/-- The [endpoint weights](goal) `α_0 = −1/(p_T − p_0)`, `α_T = 1/(p_T − p_0)`, others zero. -/
noncomputable def endpoint (t : ℕ) : ℝ :=
  if t = 0 then -(1 / (P.p T - P.p 0)) else if t = T then 1 / (P.p T - P.p 0) else 0

lemma E_pathX (α : ℕ → ℝ) :
    P.stageDesign.E (pathX α) = ∑ t ∈ range (T + 1), α t * P.p t := by
  unfold pathX
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [FiniteDesign.E_const_mul, P.E_ind (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]

lemma E_pathJ : P.stageDesign.E pathJ = P.p T - P.p 0 := by
  unfold pathJ
  rw [FiniteDesign.E_sub, P.E_ind le_rfl, P.E_ind (Nat.zero_le T)]

lemma pathJ_sq (v : Fin (T + 2)) : pathJ v ^ 2 = pathJ v := by
  unfold pathJ ind
  by_cases h0 : (v : ℕ) ≤ 0 <;> by_cases hT : (v : ℕ) ≤ T
  · simp [h0, hT]
  · omega
  · simp [h0, hT]
  · simp [h0, hT]

lemma pathX_mul_pathJ {α : ℕ → ℝ} (hsum : ∑ t ∈ range (T + 1), α t = 0) (v : Fin (T + 2)) :
    pathX α v * pathJ v = pathX α v := by
  unfold pathX pathJ ind
  by_cases h0 : (v : ℕ) ≤ 0
  · have hx : ∑ t ∈ range (T + 1), α t * (if (v : ℕ) ≤ t then (1 : ℝ) else 0) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [if_pos (by omega), mul_one]
    rw [hx, zero_mul]
  · by_cases hT : (v : ℕ) ≤ T
    · simp [h0, hT]
    · have hx : ∑ t ∈ range (T + 1), α t * (if (v : ℕ) ≤ t then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have := Finset.mem_range.mp ht
          rw [if_neg (by omega), mul_zero]
      rw [hx, zero_mul]

/-- The key identity: for unbiased weights, `E[(X − cJ)²] = stageVar α + 1 − c` with
`c = 1/(p_T − p_0)`. -/
lemma E_sq_dev {α : ℕ → ℝ} (hsum : ∑ t ∈ range (T + 1), α t = 0)
    (hlin : ∑ t ∈ range (T + 1), α t * P.p t = 1) (hpos : P.p 0 < P.p T) :
    P.stageDesign.E (fun v => (pathX α v - 1 / (P.p T - P.p 0) * pathJ v) ^ 2)
      = P.stageVar α + 1 - 1 / (P.p T - P.p 0) := by
  set c := 1 / (P.p T - P.p 0)
  have hd : P.p T - P.p 0 ≠ 0 := (sub_pos.mpr hpos).ne'
  have hpt : ∀ v : Fin (T + 2), (pathX α v - c * pathJ v) ^ 2
      = pathX α v ^ 2 - 2 * c * pathX α v + c ^ 2 * pathJ v := by
    intro v
    have h1 := pathX_mul_pathJ hsum v
    have h2 := pathJ_sq v
    calc (pathX α v - c * pathJ v) ^ 2
        = pathX α v ^ 2 - 2 * c * (pathX α v * pathJ v) + c ^ 2 * pathJ v ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  rw [P.stageDesign.E_congr hpt, FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, E_pathX, E_pathJ, hlin]
  have hvar : P.stageVar α = P.stageDesign.E (fun v => pathX α v ^ 2) - 1 := by
    unfold stageVar
    rw [FiniteDesign.Var_eq]
    change P.stageDesign.E (fun v => pathX α v ^ 2) - (P.stageDesign.E (pathX α)) ^ 2 = _
    rw [E_pathX, hlin, one_pow]
  rw [hvar]
  have : c ^ 2 * (P.p T - P.p 0) = c := by
    simp only [c]; field_simp
  rw [this]
  ring

/-- **Lower bound.** For [unbiased weights](hyp:hsum,hlin) and [`p_0 < p_T`](hyp:hpos),
[`stageVar α ≥ 1/(p_T − p_0) − 1`](goal). -/
theorem stageVar_ge {α : ℕ → ℝ} (hsum : ∑ t ∈ range (T + 1), α t = 0)
    (hlin : ∑ t ∈ range (T + 1), α t * P.p t = 1) (hpos : P.p 0 < P.p T) :
    1 / (P.p T - P.p 0) - 1 ≤ P.stageVar α := by
  have h := P.E_sq_dev hsum hlin hpos
  have h0 : 0 ≤ P.stageDesign.E (fun v => (pathX α v - 1 / (P.p T - P.p 0) * pathJ v) ^ 2) :=
    P.stageDesign.E_nonneg fun v => sq_nonneg _
  linarith

lemma pathX_endpoint (hT : 1 ≤ T) (v : Fin (T + 2)) :
    pathX P.endpoint v = 1 / (P.p T - P.p 0) * pathJ v := by
  unfold pathX pathJ
  rw [Finset.sum_eq_add_of_mem 0 T (by simp) (by simp) (by omega)
    (fun t _ ht => by simp [endpoint, ht.1, ht.2])]
  simp only [endpoint, if_true, show T ≠ 0 by omega, if_false]
  ring

/-- [The endpoint weights are unbiased](goal) when [`T ≥ 1`](hyp:hT) and [`p_0 < p_T`](hyp:hpos). -/
theorem endpoint_unbiased (hT : 1 ≤ T) (hpos : P.p 0 < P.p T) :
    ∑ t ∈ range (T + 1), P.endpoint t = 0 ∧ ∑ t ∈ range (T + 1), P.endpoint t * P.p t = 1 := by
  have hd : P.p T - P.p 0 ≠ 0 := (sub_pos.mpr hpos).ne'
  have hT0 : T ≠ 0 := by omega
  constructor
  · rw [Finset.sum_eq_add_of_mem 0 T (by simp) (by simp) (by omega)
      (fun t _ ht => by simp [endpoint, ht.1, ht.2])]
    simp [endpoint, hT0]
  · rw [Finset.sum_eq_add_of_mem 0 T (by simp) (by simp) (by omega)
      (fun t _ ht => by simp [endpoint, ht.1, ht.2])]
    simp only [endpoint, if_true, hT0, if_false]
    field_simp
    ring

/-- [The endpoint weights attain the bound](goal): `stageVar = 1/(p_T − p_0) − 1`. -/
theorem stageVar_endpoint (hT : 1 ≤ T) (hpos : P.p 0 < P.p T) :
    P.stageVar P.endpoint = 1 / (P.p T - P.p 0) - 1 := by
  obtain ⟨h1, h2⟩ := P.endpoint_unbiased hT hpos
  have h := P.E_sq_dev h1 h2 hpos
  have h0 : P.stageDesign.E
      (fun v => (pathX P.endpoint v - 1 / (P.p T - P.p 0) * pathJ v) ^ 2) = 0 := by
    rw [P.stageDesign.E_congr fun v => by rw [P.pathX_endpoint hT v, sub_self]]
    simp
  linarith

lemma stageVar_congr {α β : ℕ → ℝ} (h : ∀ t ≤ T, α t = β t) : P.stageVar α = P.stageVar β := by
  unfold stageVar
  refine P.stageDesign.Var_congr fun v => Finset.sum_congr rfl fun t ht => ?_
  rw [h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]

/-- The stage-path value at an entry stage, as a function of `v : ℕ`. -/
noncomputable def pathXn (α : ℕ → ℝ) (T v : ℕ) : ℝ :=
  ∑ t ∈ range (T + 1), α t * (if v ≤ t then 1 else 0)

lemma pathXn_sub (α : ℕ → ℝ) {v : ℕ} (hv : v ≤ T) : pathXn α T v - pathXn α T (v + 1) = α v := by
  unfold pathXn
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
  · simp
  · intro t _ htv
    rcases lt_or_gt_of_ne htv with h | h
    · rw [if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_pos (by omega), if_pos (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Uniqueness.** With [strictly increasing probabilities](hyp:hstrict), [`T ≥ 1`](hyp:hT) and
[unbiased weights](hyp:hsum,hlin), [`stageVar α` equals the minimum iff `α` is the endpoint
weighting on `0, …, T`](goal). -/
theorem stageVar_eq_min_iff (hT : 1 ≤ T) (hstrict : ∀ t < T, P.p t < P.p (t + 1)) {α : ℕ → ℝ}
    (hsum : ∑ t ∈ range (T + 1), α t = 0) (hlin : ∑ t ∈ range (T + 1), α t * P.p t = 1) :
    P.stageVar α = 1 / (P.p T - P.p 0) - 1 ↔ ∀ t ≤ T, α t = P.endpoint t := by
  have hpos : P.p 0 < P.p T := by
    have h := hstrict 0 (by omega)
    exact lt_of_lt_of_le h (P.p_mono (by omega))
  constructor
  · intro hmin
    have h := P.E_sq_dev hsum hlin hpos
    rw [hmin] at h
    have hzero : P.stageDesign.E
        (fun v => (pathX α v - 1 / (P.p T - P.p 0) * pathJ v) ^ 2) = 0 := by linarith
    unfold FiniteDesign.E at hzero
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun v _ => mul_nonneg (P.stageDesign.p_nonneg v) (sq_nonneg _))] at hzero
    -- on the rollout stages the path equals `c`
    set c := 1 / (P.p T - P.p 0)
    have hmid : ∀ v : ℕ, 1 ≤ v → v ≤ T → pathXn α T v = c := by
      intro v hv1 hvT
      set w : Fin (T + 2) := ⟨v, by omega⟩ with hw
      have hv := hzero w (Finset.mem_univ _)
      have hm : 0 < P.stageDesign.p w := by
        change 0 < P.mass v
        unfold mass cdf
        simp only [show v + 1 ≠ 0 by omega, show v ≠ 0 by omega, show v + 1 ≤ T + 1 by omega,
          show v ≤ T + 1 by omega, if_false, if_true, Nat.add_sub_cancel]
        have := hstrict (v - 1) (by omega)
        rw [show v - 1 + 1 = v by omega] at this
        linarith
      have hsq := (mul_eq_zero.mp hv).resolve_left hm.ne'
      have hx : pathX α w = c * pathJ w := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
        linarith
      have hJ : pathJ w = 1 := by
        simp [hw, pathJ, ind, hvT, show ¬ v ≤ 0 by omega]
      rw [hJ, mul_one] at hx
      rw [← hx]
      rfl
    have h0 : pathXn α T 0 = 0 := by
      rw [← hsum]; unfold pathXn; simp
    have hlast : pathXn α T (T + 1) = 0 := by
      unfold pathXn
      exact Finset.sum_eq_zero fun t ht => by
        have := Finset.mem_range.mp ht
        rw [if_neg (by omega), mul_zero]
    intro t ht
    have hd := pathXn_sub α ht
    unfold endpoint
    by_cases ht0 : t = 0
    · subst ht0
      rw [if_pos rfl, ← hd, h0, hmid 1 le_rfl hT]
      ring
    · rw [if_neg ht0]
      by_cases htT : t = T
      · subst htT
        rw [if_pos rfl, ← hd, hlast, hmid t (by omega) le_rfl]
        ring
      · rw [if_neg htT, ← hd, hmid t (by omega) ht, hmid (t + 1) (by omega) (by omega)]
        ring
  · intro h
    rw [P.stageVar_congr h, P.stageVar_endpoint hT hpos]

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Theorem `thm:extra_points_dont_help`.** For [a linear model](hyp:hM) under [the staggered
Bernoulli design with `T ≥ 1` and `p_0 < p_T`](hyp:hT,hpos), [every weighting unbiased for all
linear models](hyp:hsum,hlin) has [variance at least that of the endpoint weighting](goal). -/
theorem extra_points_dont_help (M : Model U) (hM : M.HasDegree 1) (hT : 1 ≤ T)
    (hpos : P.p 0 < P.p T) {α : ℕ → ℝ} (hsum : ∑ t ∈ range (T + 1), α t = 0)
    (hlin : ∑ t ∈ range (T + 1), α t * P.p t = 1) :
    (P.design U).Var (fun s => estW M P.endpoint T (fun t => treat t s))
      ≤ (P.design U).Var (fun s => estW M α T (fun t => treat t s)) := by
  rw [var_estW_linear P M hM, var_estW_linear P M hM, P.stageVar_endpoint hT hpos]
  have hK : 0 ≤ (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ j, M.direct j ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (P.stageVar_ge hsum hlin hpos) hK

/-- **Theorem `thm:extra_points_dont_help`, uniqueness.** If moreover [the probabilities
strictly increase](hyp:hstrict), [there is at least one unit](hyp:hU) and [the network constant
`Σ_j (Σ_i c_{ij})²` is positive](hyp:hK), [the unbiased weighting attains the minimum variance
only if it is the endpoint weighting](goal). -/
theorem extra_points_unique (M : Model U) (hM : M.HasDegree 1) (hT : 1 ≤ T)
    (hstrict : ∀ t < T, P.p t < P.p (t + 1)) [Nonempty U] (hK : 0 < ∑ j, M.direct j ^ 2)
    {α : ℕ → ℝ} (hsum : ∑ t ∈ range (T + 1), α t = 0)
    (hlin : ∑ t ∈ range (T + 1), α t * P.p t = 1) :
    (P.design U).Var (fun s => estW M α T (fun t => treat t s))
        = (P.design U).Var (fun s => estW M P.endpoint T (fun t => treat t s))
      ↔ ∀ t ≤ T, α t = P.endpoint t := by
  have hpos : P.p 0 < P.p T :=
    lt_of_lt_of_le (hstrict 0 (by omega)) (P.p_mono (by omega))
  rw [var_estW_linear P M hM, var_estW_linear P M hM, P.stageVar_endpoint hT hpos,
    ← P.stageVar_eq_min_iff hT hstrict hsum hlin]
  have hn : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hK' : (1 / (Fintype.card U : ℝ)) ^ 2 * ∑ j, M.direct j ^ 2 ≠ 0 := by positivity
  exact ⟨fun h => mul_left_cancel₀ hK' h, fun h => by rw [h]⟩

end Schedule

end CortezEichhornYu
