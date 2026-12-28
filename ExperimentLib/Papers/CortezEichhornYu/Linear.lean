/-
Cortez, Eichhorn & Yu (arXiv:2205.14552v4): the linear model (β = 1) under BRD.
Corollary `cor:lin_bounds` (Bernoulli part) and Theorem `thm:extra_points_dont_help`
(Appendix B).

* `estW α`: a weighted stage estimator `Σ_t α_t (1/n) Σ_i Y_i(z^t)`; `est = estW (wt x T)`.
* `Y_linear`: under degree one, `Y_i(z) = c_{i,∅} + Σ_j c_{ij} z_j`; `Model.direct j = Σ_i c_{ij}`.
* `stageVar α = Var_v(Σ_t α_t [v ≤ t])`, the per-unit variance of the stage path, and
  `stageVar_eq`: `Σ_{t,t'} α_t α_{t'} (p_{min(t,t')} − p_t p_{t'})`.
* `var_estW_linear` (the factorisation `eq:factored_var`): for a linear model,
  `Var[estW α] = (1/n²) Σ_j (Σ_i c_{ij})² · stageVar α`.
* `E_estW_linear`, `unbiased_linear_iff`: `estW α` is unbiased for every linear model iff
  `Σ_t α_t = 0` and `Σ_t α_t p_t = 1` (eq. `eq:unbiased_constraints`).
* **Corollary `cor:lin_bounds`, Bernoulli** (`var_linear_bernoulli_eq`, `_le`, `_obs_le`): under
  BRD(0, p), `Var = (1 − p)/(n² p) Σ_j (Σ_i c_{ij})² ≤ (1 − p) L_max²/(n p)`, plus `2σ²/(n p²)`
  with noise.
* **Theorem `thm:extra_points_dont_help`** (`stageVar_ge`, `stageVar_endpoint`,
  `stageVar_eq_min_iff`, `extra_points_dont_help`): among unbiased weightings, the endpoint
  weights `α_0 = −1/(p_T − p_0)`, `α_T = 1/(p_T − p_0)`, all others zero, minimise the variance
  of every linear model, and with strictly increasing probabilities they are the unique
  minimiser whenever the network constant `Σ_j (Σ_i c_{ij})²` is positive.
-/
module

public import ExperimentLib.Papers.CortezEichhornYu.Noise
public import Causalean.Experimentation.DesignBased.ProductVariance

@[expose] public section

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

set_option linter.unusedSectionVars false

namespace CortezEichhornYu

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The [weighted stage estimate](goal) `Σ_{t ≤ T} α_t (1/n) Σ_i Y_i(z^t)` with [weights
`α`](hyp:α). -/
noncomputable def estW (M : Model U) (α : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) : ℝ :=
  ∑ t ∈ range (T + 1), α t * ((1 / (Fintype.card U : ℝ)) * ∑ i, M.Y i (z t))

omit [DecidableEq U] in
lemma est_eq_estW (M : Model U) (x : ℕ → ℝ) (T : ℕ) (z : ℕ → U → Bool) :
    est M x T z = estW M (wt x T) T z := rfl

namespace Model

variable (M : Model U)

/-- The [total direct-plus-spillover effect of unit `j`](goal) `Σ_i c_{ij}` in [a linear
model](hyp:M). -/
noncomputable def direct (j : U) : ℝ := ∑ i, M.c i {j}

/-- The [total baseline](goal) `Σ_i c_{i,∅}`. -/
noncomputable def base : ℝ := ∑ i, M.c i ∅

/-- **The linear model.** Under [degree at most one](hyp:hM), [`Y_i(z) = c_{i,∅} + Σ_j c_{ij}
z_j`](goal). -/
theorem Y_linear (hM : M.HasDegree 1) (i : U) (z : U → Bool) :
    M.Y i z = M.c i ∅ + ∑ j, M.c i {j} * (if z j then 1 else 0) := by
  unfold Y
  have hA : ∀ S : Finset U, S ∉ insert ∅ (univ.image fun j : U => ({j} : Finset U)) →
      M.c i S * mono S z = 0 := by
    intro S hS
    have hcard : 1 < S.card := by
      by_contra h
      push Not at h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
      · exact hS (by rw [Finset.card_eq_zero.mp h0]; simp)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact hS (by simp)
    rw [hM i S hcard, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) fun S _ hS => hA S hS,
    Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => Finset.singleton_inj.mp h)]
  simp [mono]

/-- [The TTE of a linear model](goal) is `(1/n) Σ_j Σ_i c_{ij}` when [the degree is at most
one](hyp:hM). -/
theorem tte_linear (hM : M.HasDegree 1) :
    M.tte = (1 / (Fintype.card U : ℝ)) * ∑ j, M.direct j := by
  unfold tte direct
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.Y_linear hM, M.Y_linear hM]
  simp

/-- [`|Σ_i c_{ij}| ≤ L_j`](goal): the total effect of [a unit](hyp:j) is at most its influence. -/
theorem abs_direct_le_influence (j : U) : |M.direct j| ≤ M.influence j := by
  unfold direct influence
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := Finset.single_le_sum (f := fun S : Finset U => if j ∈ S then |M.c i S| else 0)
    (fun S _ => by split_ifs <;> simp) (Finset.mem_univ ({j} : Finset U))
  simpa using h

end Model

namespace Schedule

variable {T : ℕ} (P : Schedule T)

/-- The [stage-path variance](goal) `Var_v(Σ_{t ≤ T} α_t [v ≤ t])` of [weights `α`](hyp:α) for
one unit's entry stage. -/
noncomputable def stageVar (α : ℕ → ℝ) : ℝ :=
  P.stageDesign.Var (fun v => ∑ t ∈ range (T + 1), α t * ind t v)

/-- [`stageVar α = Σ_{t,t'} α_t α_{t'} (p_{min(t,t')} − p_t p_{t'})`](goal). -/
theorem stageVar_eq (α : ℕ → ℝ) :
    P.stageVar α = ∑ t ∈ range (T + 1), ∑ t' ∈ range (T + 1),
      α t * α t' * (P.p (min t t') - P.p t * P.p t') := by
  unfold stageVar
  rw [P.stageDesign.Var_linear_comb (range (T + 1)) α (fun t v => ind t v)]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun t' ht' => ?_
  have ht1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have ht1' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht')
  rw [FiniteDesign.Cov_eq, P.E_ind_mul t' ht1, P.E_ind ht1, P.E_ind ht1']

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma estW_linear (M : Model U) (hM : M.HasDegree 1) (α : ℕ → ℝ) (s : U → Fin (T + 2)) :
    estW M α T (fun t => treat t s)
      = (∑ t ∈ range (T + 1), α t) * ((1 / (Fintype.card U : ℝ)) * M.base)
        + ∑ j, M.direct j / (Fintype.card U : ℝ) *
            ∑ t ∈ range (T + 1), α t * ind t (s j) := by
  have hz : ∀ t j, (if treat t s j = true then (1 : ℝ) else 0) = ind t (s j) := by
    intro t j; simp [treat, ind]
  have key : ∀ t, ∑ i, M.Y i (treat t s) = M.base + ∑ j, M.direct j * ind t (s j) := by
    intro t
    simp only [M.Y_linear hM, hz]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Model.base, Model.direct, Finset.sum_mul]
  unfold estW
  simp only [key]
  calc ∑ t ∈ range (T + 1), α t * (1 / (Fintype.card U : ℝ) *
          (M.base + ∑ j, M.direct j * ind t (s j)))
      = ∑ t ∈ range (T + 1), (α t * (1 / (Fintype.card U : ℝ) * M.base)
          + ∑ j, M.direct j / (Fintype.card U : ℝ) * (α t * ind t (s j))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        simp only [← Finset.mul_sum]

/-- **The factorisation `eq:factored_var`.** For [a linear model](hyp:hM) under [the staggered
Bernoulli design](hyp:P) and [any weights](hyp:α), [`Var[estW α] = (1/n²) Σ_j (Σ_i c_{ij})² ·
stageVar α`](goal): a network constant times a schedule constant. -/
theorem var_estW_linear (M : Model U) (hM : M.HasDegree 1) (α : ℕ → ℝ) :
    (P.design U).Var (fun s => estW M α T (fun t => treat t s))
      = (1 / (Fintype.card U : ℝ)) ^ 2 * (∑ j, M.direct j ^ 2) * P.stageVar α := by
  rw [(P.design U).Var_congr (fun s => estW_linear (T := T) M hM α s)]
  have h : (P.design U).Var (fun s => (∑ t ∈ range (T + 1), α t) *
        ((1 / (Fintype.card U : ℝ)) * M.base)
        + ∑ j, M.direct j / (Fintype.card U : ℝ) * ∑ t ∈ range (T + 1), α t * ind t (s j))
      = (P.design U).Var (fun s => ∑ j, M.direct j / (Fintype.card U : ℝ) *
          (fun j v => ∑ t ∈ range (T + 1), α t * ind t v) j (s j)) := by
    unfold FiniteDesign.Var
    rw [FiniteDesign.E_add, FiniteDesign.E_const]
    refine (P.design U).E_congr fun s => ?_
    ring
  rw [h]
  have hv := FiniteDesign.Var_prod_linear_comb (fun _ : U => P.stageDesign)
    (fun j => M.direct j / (Fintype.card U : ℝ))
    (fun _ v => ∑ t ∈ range (T + 1), α t * ind t v)
  refine Eq.trans hv ?_
  unfold stageVar
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Mean of a weighted estimator, linear model.** [`E[estW α] = (Σ_t α_t)(1/n) Σ_i c_{i,∅} +
(Σ_t α_t p_t)(1/n) Σ_j Σ_i c_{ij}`](goal) for [a linear model](hyp:hM). -/
theorem E_estW_linear (M : Model U) (hM : M.HasDegree 1) (α : ℕ → ℝ) :
    (P.design U).E (fun s => estW M α T (fun t => treat t s))
      = (∑ t ∈ range (T + 1), α t) * ((1 / (Fintype.card U : ℝ)) * M.base)
        + (∑ t ∈ range (T + 1), α t * P.p t) * ((1 / (Fintype.card U : ℝ)) * ∑ j, M.direct j) := by
  rw [(P.design U).E_congr (fun s => estW_linear (T := T) M hM α s), FiniteDesign.E_add,
    FiniteDesign.E_const, FiniteDesign.E_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FiniteDesign.E_const_mul]
  unfold design
  rw [FiniteDesign.E_prod_apply (fun _ => P.stageDesign) j
    (fun v => ∑ t ∈ range (T + 1), α t * ind t v), FiniteDesign.E_sum]
  have : ∑ t ∈ range (T + 1), P.stageDesign.E (fun v => α t * ind t v)
      = ∑ t ∈ range (T + 1), α t * P.p t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [FiniteDesign.E_const_mul, P.E_ind (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  rw [this]
  ring

/-- **Unbiasedness constraints (eq. `eq:unbiased_constraints`).** With [at least one
unit](hyp:hU), [`estW α` is unbiased for every linear model](goal) iff `Σ_t α_t = 0` and
`Σ_t α_t p_t = 1`. -/
theorem unbiased_linear_iff [Nonempty U] (α : ℕ → ℝ) :
    (∀ M : Model U, M.HasDegree 1 →
      (P.design U).E (fun s => estW M α T (fun t => treat t s)) = M.tte)
      ↔ (∑ t ∈ range (T + 1), α t = 0 ∧ ∑ t ∈ range (T + 1), α t * P.p t = 1) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    -- baseline-only model
    let M1 : Model U := ⟨fun _ S => if S = ∅ then 1 else 0⟩
    have hM1 : M1.HasDegree 1 := by
      intro i S hS
      have : S ≠ ∅ := by rintro rfl; simp at hS
      simp [M1, this]
    -- direct-effect-only model
    let M2 : Model U := ⟨fun i S => if S = {i} then 1 else 0⟩
    have hM2 : M2.HasDegree 1 := by
      intro i S hS
      have : S ≠ {i} := by rintro rfl; simp at hS
      simp [M2, this]
    have h1 := h M1 hM1
    have h2 := h M2 hM2
    rw [E_estW_linear P M1 hM1, Model.tte_linear M1 hM1] at h1
    rw [E_estW_linear P M2 hM2, Model.tte_linear M2 hM2] at h2
    have hb1 : M1.base = Fintype.card U := by simp [Model.base, M1]
    have hd1 : ∀ j, M1.direct j = 0 := by intro j; simp [Model.direct, M1]
    have hb2 : M2.base = 0 := by simp [Model.base, M2]
    have hd2 : ∀ j, M2.direct j = 1 := by
      intro j
      unfold Model.direct
      simp only [M2]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Finset.singleton_inj, Ne.symm hb])
        (by simp)]
      simp
    simp only [hb1, hd1, Finset.sum_const_zero, mul_zero, add_zero] at h1
    simp only [hb2, hd2, mul_zero, zero_add, mul_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h2
    constructor
    · field_simp at h1
      simpa using h1
    · field_simp at h2
      linarith
  · rintro ⟨h0, h1⟩ M hM
    rw [E_estW_linear P M hM, Model.tte_linear M hM, h0, h1]
    ring

/-- **Corollary `cor:lin_bounds` (Bernoulli), exact.** For [a linear model](hyp:hM) under
[BRD(0, p)](hyp:P,hp0,hp) with `p > 0`, [`Var[TTÊ_PI] = (1 − p)/(n² p) Σ_j (Σ_i c_{ij})²`](goal). -/
theorem var_linear_bernoulli_eq (P : Schedule 1) (hp0 : P.p 0 = 0) (hp : 0 < P.p 1)
    (M : Model U) (hM : M.HasDegree 1) :
    (P.design U).Var (fun s => est M P.p 1 (fun t => treat t s))
      = (1 - P.p 1) / ((Fintype.card U : ℝ) ^ 2 * P.p 1) * ∑ j, M.direct j ^ 2 := by
  simp only [est_eq_estW]
  rw [var_estW_linear P M hM, stageVar_eq]
  obtain ⟨w0, w1⟩ := wt_two_nodes (x := P.p) (by rw [hp0]; exact hp.ne)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w0, w1, hp0]
  simp only [min_self, Nat.min_def]
  norm_num
  simp only [hp0]
  field_simp
  ring

/-- **Corollary `cor:lin_bounds` (Bernoulli), bound.** If moreover [every influence is at most
`L_max`](hyp:hL), [`Var[TTÊ_PI] ≤ (1 − p) L_max²/(n p)`](goal) for [`p ≤ 1`](hyp:P). -/
theorem var_linear_bernoulli_le (P : Schedule 1) (hp0 : P.p 0 = 0) (hp : 0 < P.p 1)
    (M : Model U) (hM : M.HasDegree 1) {L : ℝ} (hL : ∀ j, M.influence j ≤ L) :
    (P.design U).Var (fun s => est M P.p 1 (fun t => treat t s))
      ≤ (1 - P.p 1) / ((Fintype.card U : ℝ) * P.p 1) * L ^ 2 := by
  rw [var_linear_bernoulli_eq P hp0 hp M hM]
  have h1p : 0 ≤ 1 - P.p 1 := by linarith [P.p_le_one (le_refl 1)]
  have hsum : ∑ j, M.direct j ^ 2 ≤ (Fintype.card U : ℝ) * L ^ 2 := by
    calc ∑ j, M.direct j ^ 2 ≤ ∑ _j : U, L ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((M.abs_direct_le_influence j).trans (hL j)) 2
      _ = (Fintype.card U : ℝ) * L ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < Fintype.card U := by exact_mod_cast hn
    calc (1 - P.p 1) / ((Fintype.card U : ℝ) ^ 2 * P.p 1) * ∑ j, M.direct j ^ 2
        ≤ (1 - P.p 1) / ((Fintype.card U : ℝ) ^ 2 * P.p 1) * ((Fintype.card U : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 - P.p 1) / ((Fintype.card U : ℝ) * P.p 1) * L ^ 2 := by
          field_simp

/-- **Corollary `cor:lin_bounds` (Bernoulli), with noise.** [`Var ≤ (1 − p) L_max²/(n p) +
2σ²/(n p²)`](goal) with [independent noise of variance `σ²`](hyp:ν). -/
theorem var_linear_bernoulli_obs_le {E : Type*} [MeasurableSpace E]
    (ν : Noise (U × Fin (1 + 1)) E) (P : Schedule 1)
    (hp0 : P.p 0 = 0) (hp : 0 < P.p 1) (M : Model U) (hM : M.HasDegree 1) {L : ℝ}
    (hL : ∀ j, M.influence j ≤ L) :
    Var[fun p => estObs M P.p 1 (fun t => treat t p.1) (fun k => ν.ε k p.2);
        joint (P.design U) ν]
      ≤ (1 - P.p 1) / ((Fintype.card U : ℝ) * P.p 1) * L ^ 2
        + 2 * ν.σ2 / ((Fintype.card U : ℝ) * P.p 1 ^ 2) := by
  rw [var_estObs (P.design U) (fun t s => treat t s) M P.p 1 ν]
  refine add_le_add (var_linear_bernoulli_le P hp0 hp M hM hL) (le_of_eq ?_)
  obtain ⟨w0, w1⟩ := wt_two_nodes (x := P.p) (by rw [hp0]; exact hp.ne)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, w0, w1, hp0, sub_zero]
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn | hn
  · simp [hn]
  · have hn' : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring

end Schedule

end CortezEichhornYu
