module

/-
The exact (mean-field, steady-state) results of Johari, Li, Liskovich and Weintraub,
"Experimental Design in Two-Sided Platforms: An Analysis of Bias" (Management Science 68(10),
2022; arXiv:2002.05670v5).

Generic mean-field model (`Prim`, customer types `C`, listing types `L`): masses `ρ_l`, shares
`φ_c`, outside options `ε_c`, weights `w_cl = α_c(l) v_c(l)`, holding rates `τ ν_l`. With
`κ = λ/τ`, the choice probability is `p_c(l | s) = w_cl s_l / (ε_c + ∑ w_cl' s_l')` (eq. (7)) and a
steady state solves `(ρ_l − s_l) ν_l = κ ∑_c φ_c p_c(l | s)` in `S` (eq. (9); `isSteady_div_iff`).

* `exists_isSteady`, `isSteady_unique`, `steady_mem_Ioo`: Theorem 1's existence, uniqueness and
  interiority of the steady state (existence by Knaster–Tarski on the box `S`, uniqueness by a
  max-ratio argument, instead of the paper's convex program).
* `tendsto_steady_demand`, `tendsto_flow_demand`: Prop. 2 steps 1–3 (`κ → 0`);
  `tendsto_steady_supply`, `tendsto_kappa_mul_steady`, `tendsto_flow_supply`: Prop. 3 steps 1–3
  (`κ → ∞`), along any filter and with `φ`, `ρ` allowed to move (`FamilyLimit`).
* `Market.tsr`: the TSR system of eqs. (13)–(16); `Market.Q`: eq. (18); `gte`, `crEst`,
  `lrEst`, `tsrnEst`: GTE and the steady-state naive estimators (19)–(21).
* `tsrnEst_one_right`, `tsrnEst_one_left`: TSRN is CR at `aL = 1` and LR at `aC = 1`.
* `tendsto_Q_div_lam`, `tendsto_Q_div_tau`: Props. 2 and 3 for the TSR system.
* `cr_unbiased_demand`, `lr_biased_demand`: Theorem 3. `lr_unbiased_supply`,
  `gte_div_tau_tendsto_zero`, `lr_div_tau_tendsto_zero`, `cr_biased_supply`: Theorem 4.
* `lr_biased_demand`, `cr_biased_supply` are also Prop. 4 (a positive limit for positive
  interventions); `lrBiasDemand_pos`, `crBiasSupply_pos` are the signs of the limiting values.
* `tsrn_unbiased_demand`, `tsrn_unbiased_supply`: Corollary 1 with the design (26).

Departures from the paper: the "generically nonzero" bias of Theorems 3 and 4 is formalized as a
strictly positive limit under a positive intervention (Prop. 4), not as a Lebesgue-a.e. statement;
Corollary 1 is stated for the difference scaled by `λ` (demand side) or `τ` (supply side), as in
Theorems 3 and 4. The paper's unscaled claim is false in general when `λ` and `τ` both diverge
(by hand and in `tests/test_exact_johari_li_liskovich_weintraub.py`, not in Lean: on the market of
`Witness.lean` with `āC = āL = 1/2`, the unscaled difference tends to `101/432` along `λ = n`,
`τ = n²`, and to `3/8` along `λ = n⁴`, `τ = n³`).

Not formalized: Prop. 1 (ODE well-posedness), the global asymptotic stability and the
optimization characterization (10)–(11) in Theorem 1, Theorem 2 (Kurtz mean-field limit), the
transient (`T < ∞`) estimators, the TSRI-k heuristics (28), and the simulations.
-/
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions

open Finset Filter Topology

@[expose] public section

namespace ExperimentLib.JohariLiLiskovichWeintraub

/-! ### The mean-field model, Section 4 -/

/-- [Mean-field primitives](goal) on customer types `C` and listing types `L`. -/
structure Prim (C L : Type*) where
  /-- Arrival share `φ_c` of customer type `c`. -/
  φ : C → ℝ
  /-- Outside-option value `ε_c`. -/
  ε : C → ℝ
  /-- Weight `w_cl = α_c(l) v_c(l)`. -/
  w : C → L → ℝ
  /-- Listing mass `ρ_l`. -/
  ρ : L → ℝ
  /-- Relative replenishment rate `ν_l` (`τ(l) = τ ν_l`). -/
  ν : L → ℝ

namespace Prim

variable {C L : Type*} [Fintype C] [Fintype L]

/-- [Valid primitives](goal). -/
structure Valid (P : Prim C L) : Prop where
  φ_nonneg : ∀ c, 0 ≤ P.φ c
  ε_pos : ∀ c, 0 < P.ε c
  w_nonneg : ∀ c l, 0 ≤ P.w c l
  ρ_nonneg : ∀ l, 0 ≤ P.ρ l
  ν_pos : ∀ l, 0 < P.ν l

/-- The [logit denominator](goal) `ε_c + ∑_l w_cl s_l`. -/
noncomputable def denom (P : Prim C L) (s : L → ℝ) (c : C) : ℝ := P.ε c + ∑ l, P.w c l * s l

/-- The [mean-field choice probability](goal) `p_c(l | s)`, eq. (7). -/
noncomputable def choice (P : Prim C L) (s : L → ℝ) (c : C) (l : L) : ℝ :=
  P.w c l * s l / P.denom s c

/-- [`s` is a steady state at relative demand `κ = λ/τ`](goal), eq. (9) divided by `τ`. -/
def IsSteady (P : Prim C L) (κ : ℝ) (s : L → ℝ) : Prop :=
  (∀ l, 0 ≤ s l ∧ s l ≤ P.ρ l) ∧
    ∀ l, (P.ρ l - s l) * P.ν l = κ * ∑ c, P.φ c * P.choice s c l

variable {P : Prim C L}

omit [Fintype C] in
theorem denom_pos (hP : P.Valid) {s : L → ℝ} (hs : ∀ l, 0 ≤ s l) (c : C) : 0 < P.denom s c :=
  add_pos_of_pos_of_nonneg (hP.ε_pos c) (sum_nonneg fun l _ => mul_nonneg (hP.w_nonneg c l) (hs l))

omit [Fintype C] in
theorem choice_nonneg (hP : P.Valid) {s : L → ℝ} (hs : ∀ l, 0 ≤ s l) (c : C) (l : L) :
    0 ≤ P.choice s c l :=
  div_nonneg (mul_nonneg (hP.w_nonneg c l) (hs l)) (denom_pos hP hs c).le

omit [Fintype C] in
theorem choice_le_one (hP : P.Valid) {s : L → ℝ} (hs : ∀ l, 0 ≤ s l) (c : C) (l : L) :
    P.choice s c l ≤ 1 := by
  rw [choice, div_le_one (denom_pos hP hs c), denom]
  have := single_le_sum (f := fun l => P.w c l * s l)
    (fun l _ => mul_nonneg (hP.w_nonneg c l) (hs l)) (mem_univ l)
  linarith [hP.ε_pos c]

/-- The sum `A_l(s) = ∑_c φ_c w_cl / D_c(s)`. -/
noncomputable def attract (P : Prim C L) (s : L → ℝ) (l : L) : ℝ :=
  ∑ c, P.φ c * P.w c l / P.denom s c

theorem sum_choice (P : Prim C L) (s : L → ℝ) (l : L) :
    ∑ c, P.φ c * P.choice s c l = s l * P.attract s l := by
  rw [attract, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [choice]; ring

theorem attract_nonneg (hP : P.Valid) {s : L → ℝ} (hs : ∀ l, 0 ≤ s l) (l : L) :
    0 ≤ P.attract s l :=
  sum_nonneg fun c _ =>
    div_nonneg (mul_nonneg (hP.φ_nonneg c) (hP.w_nonneg c l)) (denom_pos hP hs c).le

theorem attract_anti (hP : P.Valid) {s t : L → ℝ} (hs : ∀ l, 0 ≤ s l) (hst : s ≤ t) (l : L) :
    P.attract t l ≤ P.attract s l := by
  refine sum_le_sum fun c _ => ?_
  have ht : ∀ l, 0 ≤ t l := fun l => (hs l).trans (hst l)
  refine div_le_div_of_nonneg_left (mul_nonneg (hP.φ_nonneg c) (hP.w_nonneg c l))
    (denom_pos hP hs c) ?_
  rw [denom, denom]
  gcongr with l _
  · exact hP.w_nonneg c l
  · exact hst l

/-- The update map `T(s)_l = ρ_l ν_l / (ν_l + κ A_l(s))` whose fixed points are steady states. -/
noncomputable def update (P : Prim C L) (κ : ℝ) (s : L → ℝ) (l : L) : ℝ :=
  P.ρ l * P.ν l / (P.ν l + κ * P.attract s l)

theorem isSteady_iff_update (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) {s : L → ℝ}
    (hs : ∀ l, 0 ≤ s l ∧ s l ≤ P.ρ l) : P.IsSteady κ s ↔ P.update κ s = s := by
  have hpos : ∀ l, 0 < P.ν l + κ * P.attract s l := fun l =>
    add_pos_of_pos_of_nonneg (hP.ν_pos l) (mul_nonneg hκ (attract_nonneg hP (fun l => (hs l).1) l))
  refine ⟨fun h => funext fun l => ?_, fun h => ⟨hs, fun l => ?_⟩⟩
  · rw [update, div_eq_iff (hpos l).ne']
    have := h.2 l
    rw [sum_choice] at this
    linarith
  · have := congrFun h l
    rw [update, div_eq_iff (hpos l).ne'] at this
    rw [sum_choice]
    linarith

/-- **Theorem 1, existence.** For [valid primitives](hyp:hP) and [`κ ≥ 0`](hyp:hκ),
[a steady state exists](goal). -/
theorem exists_isSteady (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) : ∃ s, P.IsSteady κ s := by
  have : Fact ((0 : L → ℝ) ≤ P.ρ) := ⟨fun l => hP.ρ_nonneg l⟩
  have hmem : ∀ s : Set.Icc (0 : L → ℝ) P.ρ, P.update κ s.1 ∈ Set.Icc (0 : L → ℝ) P.ρ := by
    intro s
    have hs : ∀ l, 0 ≤ s.1 l := fun l => s.2.1 l
    refine ⟨fun l => ?_, fun l => ?_⟩
    · exact div_nonneg (mul_nonneg (hP.ρ_nonneg l) (hP.ν_pos l).le)
        (add_nonneg (hP.ν_pos l).le (mul_nonneg hκ (attract_nonneg hP hs l)))
    · show P.update κ s.1 l ≤ P.ρ l
      rw [update, div_le_iff₀ (add_pos_of_pos_of_nonneg (hP.ν_pos l)
        (mul_nonneg hκ (attract_nonneg hP hs l)))]
      nlinarith [hP.ρ_nonneg l, mul_nonneg hκ (attract_nonneg hP hs l)]
  let T : Set.Icc (0 : L → ℝ) P.ρ →o Set.Icc (0 : L → ℝ) P.ρ :=
    { toFun := fun s => ⟨P.update κ s.1, hmem s⟩
      monotone' := by
        intro s t hst l
        have hs : ∀ l, 0 ≤ s.1 l := fun l => s.2.1 l
        have ht : ∀ l, 0 ≤ t.1 l := fun l => t.2.1 l
        show P.update κ s.1 l ≤ P.update κ t.1 l
        refine div_le_div_of_nonneg_left (mul_nonneg (hP.ρ_nonneg l) (hP.ν_pos l).le)
          (add_pos_of_pos_of_nonneg (hP.ν_pos l) (mul_nonneg hκ (attract_nonneg hP ht l))) ?_
        have := mul_le_mul_of_nonneg_left (attract_anti hP hs hst l) hκ
        linarith }
  let x : Set.Icc (0 : L → ℝ) P.ρ := OrderHom.lfp (α := Set.Icc (0 : L → ℝ) P.ρ) T
  have hx : T x = x := OrderHom.map_lfp (α := Set.Icc (0 : L → ℝ) P.ρ) T
  refine ⟨x.1, (isSteady_iff_update hP hκ fun l => ⟨x.2.1 l, x.2.2 l⟩).2 ?_⟩
  exact congrArg Subtype.val hx

theorem pos_of_isSteady (hP : P.Valid) {κ : ℝ} {s : L → ℝ} (h : P.IsSteady κ s) {l : L}
    (hl : 0 < P.ρ l) : 0 < s l := by
  rcases (h.1 l).1.eq_or_lt with h0 | h0
  · have := h.2 l
    rw [sum_choice, ← h0] at this
    nlinarith [hP.ν_pos l]
  · exact h0

theorem lt_rho_of_isSteady (hP : P.Valid) {κ : ℝ} (hκ : 0 < κ) {s : L → ℝ} (h : P.IsSteady κ s)
    {l : L} (hl : 0 < P.ρ l) (hA : 0 < ∑ c, P.φ c * P.w c l) : s l < P.ρ l := by
  have hs : ∀ l, 0 ≤ s l := fun l => (h.1 l).1
  have hsl := pos_of_isSteady hP h hl
  have hApos : 0 < P.attract s l := by
    obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun c => P.φ c * P.w c l) (by simpa using hA)
    exact lt_of_lt_of_le (div_pos hc (denom_pos hP hs c))
      (single_le_sum (f := fun c => P.φ c * P.w c l / P.denom s c)
        (fun c _ => div_nonneg (mul_nonneg (hP.φ_nonneg c) (hP.w_nonneg c l))
          (denom_pos hP hs c).le) (mem_univ c))
  have := h.2 l
  rw [sum_choice] at this
  have h1 : 0 < (P.ρ l - s l) * P.ν l := by rw [this]; positivity
  nlinarith [hP.ν_pos l]

/-- Comparison step of uniqueness: one steady state lies below another. -/
theorem le_of_isSteady (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) {s t : L → ℝ} (hs : P.IsSteady κ s)
    (ht : P.IsSteady κ t) : t ≤ s := by
  by_contra hne
  simp only [Pi.le_def, not_forall, not_le] at hne
  obtain ⟨l1, hl1⟩ := hne
  have hρ1 : 0 < P.ρ l1 := by
    rcases (hP.ρ_nonneg l1).eq_or_lt with h | h
    · linarith [(ht.1 l1).2, (hs.1 l1).1]
    · exact h
  set S := univ.filter fun l => 0 < P.ρ l
  have hS : S.Nonempty := ⟨l1, by simp [S, hρ1]⟩
  obtain ⟨l0, hl0S, hmax⟩ := exists_max_image S (fun l => t l / s l) hS
  have hl0 : 0 < P.ρ l0 := by simpa [S] using hl0S
  have hs0 := pos_of_isSteady hP hs hl0
  set r := t l0 / s l0 with hr
  have hspos1 := pos_of_isSteady hP hs hρ1
  have hr1 : 1 < r := by
    have := hmax l1 (by simp [S, hρ1])
    have : 1 < t l1 / s l1 := by rw [one_lt_div hspos1]; exact hl1
    linarith
  have hsnn : ∀ l, 0 ≤ s l := fun l => (hs.1 l).1
  have htnn : ∀ l, 0 ≤ t l := fun l => (ht.1 l).1
  have hle : ∀ l, t l ≤ r * s l := by
    intro l
    by_cases hl : 0 < P.ρ l
    · have := hmax l (by simp [S, hl])
      have hsl := pos_of_isSteady hP hs hl
      rwa [div_le_iff₀ hsl] at this
    · have : t l = 0 := le_antisymm ((ht.1 l).2.trans (not_lt.mp hl)) (htnn l)
      rw [this]; exact mul_nonneg (by linarith) (hsnn l)
  have hD : ∀ c, P.denom t c ≤ r * P.denom s c := by
    intro c
    rw [denom, denom, mul_add, mul_sum]
    have h1 : ∑ l, P.w c l * t l ≤ ∑ l, r * (P.w c l * s l) :=
      sum_le_sum fun l _ => by
        have := mul_le_mul_of_nonneg_left (hle l) (hP.w_nonneg c l)
        linarith
    nlinarith [hP.ε_pos c]
  have hA : P.attract s l0 ≤ r * P.attract t l0 := by
    rw [attract, attract, mul_sum]
    refine sum_le_sum fun c _ => ?_
    have hDs := denom_pos hP hsnn c
    have hDt := denom_pos hP htnn c
    rw [mul_div_assoc', div_le_div_iff₀ hDs hDt]
    have := mul_nonneg (hP.φ_nonneg c) (hP.w_nonneg c l0)
    nlinarith [hD c]
  have e1 := hs.2 l0
  have e2 := ht.2 l0
  rw [sum_choice] at e1 e2
  have ht0 : t l0 = r * s l0 := by rw [hr]; field_simp
  rw [ht0] at e2
  have : κ * (s l0 * P.attract s l0) ≤ κ * (r * s l0 * P.attract t l0) := by
    apply mul_le_mul_of_nonneg_left _ hκ
    nlinarith
  have hν := hP.ν_pos l0
  have h1 : (r * s l0 - s l0) * P.ν l0 ≤ 0 := by linarith
  have h2 : 0 < (r * s l0 - s l0) * P.ν l0 := mul_pos (by nlinarith) hν
  linarith

/-- **Theorem 1, uniqueness.** For [valid primitives](hyp:hP) and [`κ ≥ 0`](hyp:hκ),
[two steady states coincide](goal). -/
theorem isSteady_unique (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) {s t : L → ℝ}
    (hs : P.IsSteady κ s) (ht : P.IsSteady κ t) : s = t :=
  le_antisymm (le_of_isSteady hP hκ ht hs) (le_of_isSteady hP hκ hs ht)

/-- The [steady state](goal) `s*(κ)` (eq. (9)), chosen when it exists and `ρ` otherwise. -/
noncomputable def steady (P : Prim C L) (κ : ℝ) : L → ℝ :=
  open Classical in if h : ∃ s, P.IsSteady κ s then h.choose else P.ρ

theorem steady_spec (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) : P.IsSteady κ (P.steady κ) := by
  have h := exists_isSteady hP hκ
  unfold steady
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

theorem steady_eq (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) {s : L → ℝ} (hs : P.IsSteady κ s) :
    P.steady κ = s :=
  isSteady_unique hP hκ (steady_spec hP hκ) hs

/-! ### Limits along a family of systems, Props. 2 and 3 -/

section Limits

variable {ι : Type*} {F : Filter ι}

/-- A [family of systems `P n` converging to `Q`](goal): `ε`, `w`, `ν` fixed, `φ` and `ρ`
converging, every member valid. -/
structure FamilyLimit (F : Filter ι) (P : ι → Prim C L) (Q : Prim C L) : Prop where
  ε_eq : ∀ n, (P n).ε = Q.ε
  w_eq : ∀ n, (P n).w = Q.w
  ν_eq : ∀ n, (P n).ν = Q.ν
  φ_tendsto : Tendsto (fun n => (P n).φ) F (𝓝 Q.φ)
  ρ_tendsto : Tendsto (fun n => (P n).ρ) F (𝓝 Q.ρ)
  valid : ∀ n, (P n).Valid

omit [Fintype C] [Fintype L] in
/-- The constant family is a family limit. -/
theorem FamilyLimit.const {Q : Prim C L} (hQ : Q.Valid) : FamilyLimit F (fun _ : ι => Q) Q :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, tendsto_const_nhds, tendsto_const_nhds,
    fun _ => hQ⟩

omit [Fintype C] in
theorem denom_congr {P Q : Prim C L} (h1 : P.ε = Q.ε) (h2 : P.w = Q.w) : P.denom = Q.denom := by
  funext s c; simp [denom, h1, h2]

omit [Fintype C] in
theorem choice_congr {P Q : Prim C L} (h1 : P.ε = Q.ε) (h2 : P.w = Q.w) :
    P.choice = Q.choice := by
  funext s c l; simp [choice, denom_congr h1 h2, h2]

theorem attract_congr {P Q : Prim C L} (h1 : P.ε = Q.ε) (h2 : P.w = Q.w) (s : L → ℝ) (l : L) :
    P.attract s l = ∑ c, P.φ c * Q.w c l / Q.denom s c := by
  simp [attract, denom_congr h1 h2, h2]

omit [Fintype C] in
theorem tendsto_denom (Q : Prim C L) {s : ι → L → ℝ} {s₀ : L → ℝ} (hs : Tendsto s F (𝓝 s₀))
    (c : C) : Tendsto (fun n => Q.denom (s n) c) F (𝓝 (Q.denom s₀ c)) := by
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun l _ => ?_)
  exact (tendsto_pi_nhds.1 hs l).const_mul _

omit [Fintype C] in
theorem tendsto_choice (Q : Prim C L) {s : ι → L → ℝ} {s₀ : L → ℝ} (hs : Tendsto s F (𝓝 s₀))
    (c : C) (l : L) (hD : Q.denom s₀ c ≠ 0) :
    Tendsto (fun n => Q.choice (s n) c l) F (𝓝 (Q.choice s₀ c l)) :=
  ((tendsto_pi_nhds.1 hs l).const_mul _).div (tendsto_denom Q hs c) hD

theorem tendsto_attract (Q : Prim C L) {φ : ι → C → ℝ} (hφ : Tendsto φ F (𝓝 Q.φ))
    {s : ι → L → ℝ} {s₀ : L → ℝ} (hs : Tendsto s F (𝓝 s₀)) (l : L)
    (hD : ∀ c, Q.denom s₀ c ≠ 0) :
    Tendsto (fun n => ∑ c, φ n c * Q.w c l / Q.denom (s n) c) F (𝓝 (Q.attract s₀ l)) :=
  tendsto_finsetSum _ fun c _ =>
    (((tendsto_pi_nhds.1 hφ c).mul_const _).div (tendsto_denom Q hs c) (hD c))

theorem steady_le_rho {P : Prim C L} (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) (l : L) :
    0 ≤ P.steady κ l ∧ P.steady κ l ≤ P.ρ l :=
  (steady_spec hP hκ).1 l

/-- The demand-constrained gap bound `0 ≤ ρ_l − s*_l ≤ κ ∑_c φ_c / ν_l`. -/
theorem rho_sub_steady_le {P : Prim C L} (hP : P.Valid) {κ : ℝ} (hκ : 0 ≤ κ) (l : L) :
    P.ρ l - P.steady κ l ≤ κ * (∑ c, P.φ c) / P.ν l := by
  have h := (steady_spec hP hκ).2 l
  have hs : ∀ l, 0 ≤ P.steady κ l := fun l => (steady_le_rho hP hκ l).1
  have hle : ∑ c, P.φ c * P.choice (P.steady κ) c l ≤ ∑ c, P.φ c :=
    sum_le_sum fun c _ => mul_le_of_le_one_right (hP.φ_nonneg c) (choice_le_one hP hs c l)
  rw [le_div_iff₀ (hP.ν_pos l), h]
  exact mul_le_mul_of_nonneg_left hle hκ

/-- **Prop. 2, step 1.** Along [a family limit](hyp:hF) with [`κₙ ≥ 0`](hyp:hκ0) and
[`κₙ → 0`](hyp:hκ), [`s*ₙ → ρ`](goal). -/
theorem tendsto_steady_demand {P : ι → Prim C L} {Q : Prim C L} (hF : FamilyLimit F P Q)
    {κ : ι → ℝ} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ F (𝓝 0)) :
    Tendsto (fun n => (P n).steady (κ n)) F (𝓝 Q.ρ) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  have hρ := tendsto_pi_nhds.1 hF.ρ_tendsto l
  have hlow : Tendsto (fun n => (P n).ρ l - κ n * (∑ c, (P n).φ c) / Q.ν l) F (𝓝 (Q.ρ l)) := by
    have : Tendsto (fun n => κ n * (∑ c, (P n).φ c) / Q.ν l) F (𝓝 (0 * (∑ c, Q.φ c) / Q.ν l)) :=
      (hκ.mul (tendsto_finsetSum _ fun c _ => tendsto_pi_nhds.1 hF.φ_tendsto c)).div_const _
    simpa using hρ.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hρ (fun n => ?_)
    (fun n => (steady_le_rho (hF.valid n) (hκ0 n) l).2)
  have := rho_sub_steady_le (hF.valid n) (hκ0 n) l
  rw [hF.ν_eq n] at this
  show _ ≤ _
  linarith

/-- **Prop. 2, steps 2–3.** Along [a family limit](hyp:hF) with [`κₙ ≥ 0`](hyp:hκ0) and
[`κₙ → 0`](hyp:hκ), [the scaled booking flow `φ_c p_c(l | s*ₙ)` tends to `φ_c p_c(l | ρ)`](goal)
for [valid `Q`](hyp:hQ). -/
theorem tendsto_flow_demand {P : ι → Prim C L} {Q : Prim C L} (hQ : Q.Valid)
    (hF : FamilyLimit F P Q) {κ : ι → ℝ} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ F (𝓝 0))
    (c : C) (l : L) :
    Tendsto (fun n => (P n).φ c * (P n).choice ((P n).steady (κ n)) c l) F
      (𝓝 (Q.φ c * Q.choice Q.ρ c l)) := by
  simp only [fun n => choice_congr (hF.ε_eq n) (hF.w_eq n)]
  exact (tendsto_pi_nhds.1 hF.φ_tendsto c).mul (tendsto_choice Q
    (tendsto_steady_demand hF hκ0 hκ) c l (denom_pos hQ hQ.ρ_nonneg c).ne')

/-- The [supply-side weight](goal) `G_l = ∑_c φ_c w_cl / ε_c` (the paper's `∑ φ g`). -/
noncomputable def supplyWeight (Q : Prim C L) (l : L) : ℝ := ∑ c, Q.φ c * Q.w c l / Q.ε c

theorem attract_zero (Q : Prim C L) (l : L) : Q.attract 0 l = Q.supplyWeight l := by
  simp [attract, supplyWeight, denom]

theorem attract_pos_of_supplyWeight_pos {Q : Prim C L} (hQ : Q.Valid) {s : L → ℝ}
    (hs : ∀ l, 0 ≤ s l) {l : L} (hG : 0 < Q.supplyWeight l) : 0 < Q.attract s l := by
  obtain ⟨c, -, hc⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun c => Q.φ c * Q.w c l / Q.ε c) (by simpa [supplyWeight] using hG)
  have hc' : 0 < Q.φ c * Q.w c l := by
    have := hQ.ε_pos c
    simpa [div_pos_iff, this, not_lt.mpr this.le] using hc
  exact lt_of_lt_of_le (div_pos hc' (denom_pos hQ hs c))
    (single_le_sum (f := fun c => Q.φ c * Q.w c l / Q.denom s c)
      (fun c _ => div_nonneg (mul_nonneg (hQ.φ_nonneg c) (hQ.w_nonneg c l))
        (denom_pos hQ hs c).le) (mem_univ c))

/-- **Prop. 3, step 1.** Along [a family limit](hyp:hF) with [`κₙ → ∞`](hyp:hκ) and
[`G_l > 0`](hyp:hG), [`s*ₙ(l) → 0`](goal). -/
theorem tendsto_steady_supply {P : ι → Prim C L} {Q : Prim C L} (hQ : Q.Valid)
    (hF : FamilyLimit F P Q) {κ : ι → ℝ} (hκ : Tendsto κ F atTop) {l : L}
    (hG : 0 < Q.supplyWeight l) : Tendsto (fun n => (P n).steady (κ n) l) F (𝓝 0) := by
  have hH : 0 < Q.attract Q.ρ l := attract_pos_of_supplyWeight_pos hQ hQ.ρ_nonneg hG
  have hHn : Tendsto (fun n => (P n).attract (P n).ρ l) F (𝓝 (Q.attract Q.ρ l)) := by
    simp only [fun n => attract_congr (hF.ε_eq n) (hF.w_eq n)]
    exact tendsto_attract Q hF.φ_tendsto hF.ρ_tendsto l fun c => (denom_pos hQ hQ.ρ_nonneg c).ne'
  have hup : Tendsto (fun n => (P n).ρ l * Q.ν l / (P n).attract (P n).ρ l / κ n) F (𝓝 0) :=
    ((((tendsto_pi_nhds.1 hF.ρ_tendsto l).mul_const _).div hHn hH.ne')).div_atTop hκ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hκ.eventually_ge_atTop 0] with n hn
    exact (steady_le_rho (hF.valid n) hn l).1
  · filter_upwards [hκ.eventually_gt_atTop 0, hHn.eventually (lt_mem_nhds hH)] with n hn hA
    have hv := hF.valid n
    have hsp := steady_spec hv hn.le
    have hs : ∀ l, 0 ≤ (P n).steady (κ n) l := fun l => (hsp.1 l).1
    have e := hsp.2 l
    rw [sum_choice] at e
    have hanti := attract_anti hv hs (fun l => (hsp.1 l).2) l
    rw [hF.ν_eq n] at e
    rw [div_div, le_div_iff₀ (mul_pos hA hn)]
    have hν := hQ.ν_pos l
    have h1 : (P n).steady (κ n) l * Q.ν l ≥ 0 := mul_nonneg (hs l) hν.le
    have h2 : κ n * ((P n).steady (κ n) l * (P n).attract (P n).ρ l) ≤
        κ n * ((P n).steady (κ n) l * (P n).attract ((P n).steady (κ n)) l) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hanti (hs l)) hn.le
    nlinarith

/-- **Prop. 3, step 2.** Along [a family limit](hyp:hF) with [`κₙ → ∞`](hyp:hκ), [`G_l > 0`](hyp:hG)
and [`G > 0` everywhere](hyp:hGall), [`κₙ s*ₙ(l) → ρ_l ν_l / G_l`](goal). -/
theorem tendsto_kappa_mul_steady {P : ι → Prim C L} {Q : Prim C L} (hQ : Q.Valid)
    (hF : FamilyLimit F P Q) {κ : ι → ℝ} (hκ : Tendsto κ F atTop)
    (hGall : ∀ l, 0 < Q.supplyWeight l) (l : L) :
    Tendsto (fun n => κ n * (P n).steady (κ n) l) F
      (𝓝 (Q.ρ l * Q.ν l / Q.supplyWeight l)) := by
  have hs0 : Tendsto (fun n => (P n).steady (κ n)) F (𝓝 0) :=
    tendsto_pi_nhds.2 fun l => tendsto_steady_supply hQ hF hκ (hGall l)
  have hAn : Tendsto (fun n => (P n).attract ((P n).steady (κ n)) l) F
      (𝓝 (Q.supplyWeight l)) := by
    simp only [fun n => attract_congr (hF.ε_eq n) (hF.w_eq n)]
    rw [← attract_zero]
    exact tendsto_attract Q hF.φ_tendsto hs0 l fun c => (denom_pos hQ (fun _ => le_rfl) c).ne'
  have hlim : Tendsto (fun n => ((P n).ρ l - (P n).steady (κ n) l) * Q.ν l /
      (P n).attract ((P n).steady (κ n)) l) F (𝓝 (Q.ρ l * Q.ν l / Q.supplyWeight l)) := by
    have := (((tendsto_pi_nhds.1 hF.ρ_tendsto l).sub (tendsto_pi_nhds.1 hs0 l)).mul_const
      (Q.ν l)).div hAn (hGall l).ne'
    rw [Pi.zero_apply, sub_zero] at this
    exact this
  refine hlim.congr' ?_
  filter_upwards [hκ.eventually_ge_atTop 0, hAn.eventually (lt_mem_nhds (hGall l))] with n hn hA
  have e := (steady_spec (hF.valid n) hn).2 l
  rw [sum_choice, hF.ν_eq n] at e
  rw [e, div_eq_iff hA.ne']
  ring

/-- **Prop. 3, step 3.** Along [a family limit](hyp:hF) with [`κₙ → ∞`](hyp:hκ) and
[`G > 0`](hyp:hGall), [`κₙ φ_c p_c(l | s*ₙ) → φ_c w_cl (ρ_l ν_l / G_l) / ε_c`](goal). -/
theorem tendsto_flow_supply {P : ι → Prim C L} {Q : Prim C L} (hQ : Q.Valid)
    (hF : FamilyLimit F P Q) {κ : ι → ℝ} (hκ : Tendsto κ F atTop)
    (hGall : ∀ l, 0 < Q.supplyWeight l) (c : C) (l : L) :
    Tendsto (fun n => κ n * ((P n).φ c * (P n).choice ((P n).steady (κ n)) c l)) F
      (𝓝 (Q.φ c * (Q.w c l * (Q.ρ l * Q.ν l / Q.supplyWeight l) / Q.ε c))) := by
  have hs0 : Tendsto (fun n => (P n).steady (κ n)) F (𝓝 0) :=
    tendsto_pi_nhds.2 fun l => tendsto_steady_supply hQ hF hκ (hGall l)
  have hD := tendsto_denom Q hs0 c
  have hD0 : Q.denom 0 c = Q.ε c := by simp [denom]
  rw [hD0] at hD
  have := (tendsto_pi_nhds.1 hF.φ_tendsto c).mul
    (((tendsto_kappa_mul_steady hQ hF hκ hGall l).const_mul (Q.w c l)).div hD (hQ.ε_pos c).ne')
  refine this.congr fun n => ?_
  rw [choice_congr (hF.ε_eq n) (hF.w_eq n), choice, Pi.div_apply]
  ring

end Limits

/-- **Eq. (9).** For [`τ > 0`](hyp:hτ), [`s` is a steady state at `κ = λ/τ`](goal) iff it lies in
`S` and solves the flow balance `(ρ_l − s_l) τ ν_l = λ ∑_c φ_c p_c(l | s)`. -/
theorem isSteady_div_iff {P : Prim C L} {lam tau : ℝ} (hτ : 0 < tau) (s : L → ℝ) :
    P.IsSteady (lam / tau) s ↔ (∀ l, 0 ≤ s l ∧ s l ≤ P.ρ l) ∧
      ∀ l, (P.ρ l - s l) * (tau * P.ν l) = lam * ∑ c, P.φ c * P.choice s c l := by
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  have e : (P.ρ l - s l) * (tau * P.ν l) = tau * ((P.ρ l - s l) * P.ν l) := by ring
  rw [e]
  constructor
  · intro h
    rw [h]; field_simp
  · intro h
    have : (P.ρ l - s l) * P.ν l = tau * ((P.ρ l - s l) * P.ν l) / tau := by field_simp
    rw [this, h]; ring

/-- **Theorem 1, interior.** At [`κ > 0`](hyp:hκ), the steady state of [valid primitives](hyp:hP)
satisfies [`0 < s*_l < ρ_l`](goal) for [`ρ_l > 0`](hyp:hl) and [`∑_c φ_c w_cl > 0`](hyp:hA). -/
theorem steady_mem_Ioo {P : Prim C L} (hP : P.Valid) {κ : ℝ} (hκ : 0 < κ) {l : L}
    (hl : 0 < P.ρ l) (hA : 0 < ∑ c, P.φ c * P.w c l) :
    0 < P.steady κ l ∧ P.steady κ l < P.ρ l :=
  ⟨pos_of_isSteady hP (steady_spec hP hκ.le) hl,
    lt_rho_of_isSteady hP hκ (steady_spec hP hκ.le) hl hA⟩

end Prim

/-! ### Two-sided randomization, Section 5 -/

/-- [The fraction `a` for treatment (`true`) and `1 − a` for control (`false`)](goal). -/
def share (a : ℝ) (b : Bool) : ℝ := if b then a else 1 - a

@[simp] theorem share_true (a : ℝ) : share a true = a := rfl
@[simp] theorem share_false (a : ℝ) : share a false = 1 - a := rfl

/-- The [primitives of the two-sided market](goal) of Section 3: customer types `Γ`, listing types
`Θ`, consideration probabilities and utilities `α, v` under control and `αt, vt` under the
intervention. The normalizations `∑ φ = ∑ ρ = 1` are not needed. -/
structure Market (Γ Θ : Type*) where
  /-- Customer-type shares `φ_γ`. -/
  φ : Γ → ℝ
  /-- Outside options `ε_γ`. -/
  ε : Γ → ℝ
  /-- Control consideration probabilities `α_γ(θ)`. -/
  α : Γ → Θ → ℝ
  /-- Control utilities `v_γ(θ)`. -/
  v : Γ → Θ → ℝ
  /-- Treated consideration probabilities `α̃_γ(θ)`. -/
  αt : Γ → Θ → ℝ
  /-- Treated utilities `ṽ_γ(θ)`. -/
  vt : Γ → Θ → ℝ
  /-- Listing masses `ρ(θ)`. -/
  ρ : Θ → ℝ
  /-- Relative holding rates `ν(θ)`. -/
  ν : Θ → ℝ

namespace Market

variable {Γ Θ : Type*} [Fintype Γ] [Fintype Θ]

/-- [Valid market](goal): every primitive is positive, as in Section 3. -/
structure Valid (M : Market Γ Θ) : Prop where
  φ_pos : ∀ γ, 0 < M.φ γ
  ε_pos : ∀ γ, 0 < M.ε γ
  α_pos : ∀ γ θ, 0 < M.α γ θ
  v_pos : ∀ γ θ, 0 < M.v γ θ
  αt_pos : ∀ γ θ, 0 < M.αt γ θ
  vt_pos : ∀ γ θ, 0 < M.vt γ θ
  ρ_pos : ∀ θ, 0 < M.ρ θ
  ν_pos : ∀ θ, 0 < M.ν θ

/-- Control weight `w_γ(θ) = α_γ(θ) v_γ(θ)`. -/
def w (M : Market Γ Θ) (γ : Γ) (θ : Θ) : ℝ := M.α γ θ * M.v γ θ

/-- Treated weight `w̃_γ(θ) = α̃_γ(θ) ṽ_γ(θ)`. -/
def wt (M : Market Γ Θ) (γ : Γ) (θ : Θ) : ℝ := M.αt γ θ * M.vt γ θ

/-- [The intervention is positive](goal): `α̃_γ(θ) ṽ_γ(θ) > α_γ(θ) v_γ(θ)` for all `γ, θ`
(Section 6.1.4). -/
def Positive (M : Market Γ Θ) : Prop := ∀ γ θ, M.w γ θ < M.wt γ θ

/-- The [TSR experiment](goal) with treated-customer fraction `aC` and treated-listing fraction
`aL` as a mean-field system on `(Γ × Bool) × (Θ × Bool)`, eqs. (13)–(16): the intervention
applies only when a treated customer meets a treated listing. -/
def tsr (M : Market Γ Θ) (aC aL : ℝ) : Prim (Γ × Bool) (Θ × Bool) where
  φ c := share aC c.2 * M.φ c.1
  ε c := M.ε c.1
  w c l := if c.2 && l.2 then M.wt c.1 l.1 else M.w c.1 l.1
  ρ l := share aL l.2 * M.ρ l.1
  ν l := M.ν l.1

variable {M : Market Γ Θ}

omit [Fintype Γ] [Fintype Θ] in
theorem w_pos (hM : M.Valid) (γ : Γ) (θ : Θ) : 0 < M.w γ θ := mul_pos (hM.α_pos γ θ) (hM.v_pos γ θ)
omit [Fintype Γ] [Fintype Θ] in
theorem wt_pos (hM : M.Valid) (γ : Γ) (θ : Θ) : 0 < M.wt γ θ :=
  mul_pos (hM.αt_pos γ θ) (hM.vt_pos γ θ)

theorem share_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ share a b := by
  cases b <;> simp [ha.1, ha.2]

omit [Fintype Γ] [Fintype Θ] in
theorem tsr_valid (hM : M.Valid) {aC aL : ℝ} (hC : aC ∈ Set.Icc (0 : ℝ) 1)
    (hL : aL ∈ Set.Icc (0 : ℝ) 1) : (M.tsr aC aL).Valid where
  φ_nonneg c := mul_nonneg (share_nonneg hC c.2) (hM.φ_pos c.1).le
  ε_pos c := hM.ε_pos c.1
  w_nonneg c l := by
    simp only [tsr]; split_ifs
    exacts [(wt_pos hM _ _).le, (w_pos hM _ _).le]
  ρ_nonneg l := mul_nonneg (share_nonneg hL l.2) (hM.ρ_pos l.1).le
  ν_pos l := hM.ν_pos l.1

/-- The [scaled steady-state booking rate](goal) `Q_ij(∞ | aC, aL)/λ` at relative demand `κ`. -/
noncomputable def qbar (M : Market Γ Θ) (κ aC aL : ℝ) (i j : Bool) : ℝ :=
  ∑ θ, ∑ γ, (M.tsr aC aL).φ (γ, i) *
    (M.tsr aC aL).choice ((M.tsr aC aL).steady κ) (γ, i) (θ, j)

/-- The [steady-state booking rate](goal) `Q_ij(∞ | aC, aL)` of customers of condition `i` on
listings of condition `j` at arrival rate `λ` and replenishment scale `τ`, eq. (18). -/
noncomputable def Q (M : Market Γ Θ) (lam tau aC aL : ℝ) (i j : Bool) : ℝ :=
  lam * M.qbar (lam / tau) aC aL i j

/-- The [global treatment effect](goal) `GTE = Q₁₁(∞ | 1, 1) − Q₀₀(∞ | 0, 0)`. -/
noncomputable def gte (M : Market Γ Θ) (lam tau : ℝ) : ℝ :=
  M.Q lam tau 1 1 true true - M.Q lam tau 0 0 false false

/-- The [steady-state naive CR estimator](goal), eq. (19) at `T = ∞`. -/
noncomputable def crEst (M : Market Γ Θ) (lam tau aC : ℝ) : ℝ :=
  M.Q lam tau aC 1 true true / aC - M.Q lam tau aC 1 false true / (1 - aC)

/-- The [steady-state naive LR estimator](goal), eq. (20) at `T = ∞`. -/
noncomputable def lrEst (M : Market Γ Θ) (lam tau aL : ℝ) : ℝ :=
  M.Q lam tau 1 aL true true / aL - M.Q lam tau 1 aL true false / (1 - aL)

/-- The [steady-state naive TSR estimator](goal) `TSRN`, eq. (21) at `T = ∞`. -/
noncomputable def tsrnEst (M : Market Γ Θ) (lam tau aC aL : ℝ) : ℝ :=
  M.Q lam tau aC aL true true / (aC * aL) -
    (M.Q lam tau aC aL false true + M.Q lam tau aC aL true false +
      M.Q lam tau aC aL false false) / (1 - aC * aL)

/-! #### Interpolation identities -/

theorem qbar_false_one (κ aL : ℝ) (j : Bool) : M.qbar κ 1 aL false j = 0 := by
  simp [qbar, tsr]

theorem qbar_listing_false_one (hM : M.Valid) {κ aC : ℝ} (hκ : 0 ≤ κ)
    (hC : aC ∈ Set.Icc (0 : ℝ) 1) (i : Bool) : M.qbar κ aC 1 i false = 0 := by
  have hv := tsr_valid hM hC ⟨zero_le_one, le_rfl⟩
  refine sum_eq_zero fun θ _ => sum_eq_zero fun γ _ => ?_
  have h := Prim.steady_le_rho hv hκ (θ, false)
  have h0 : (M.tsr aC 1).steady κ (θ, false) = 0 :=
    le_antisymm (by simpa [tsr] using h.2) h.1
  simp [Prim.choice, h0]

/-- **TSR reduces to CR at `aL = 1`** (Section 5.2). For [a valid market](hyp:hM),
[`λ/τ ≥ 0`](hyp:hκ) and [`aC ∈ [0, 1]`](hyp:hC), [`TSRN(aC, 1) = CR(aC)`](goal). -/
theorem tsrnEst_one_right (hM : M.Valid) {lam tau aC : ℝ} (hκ : 0 ≤ lam / tau)
    (hC : aC ∈ Set.Icc (0 : ℝ) 1) : M.tsrnEst lam tau aC 1 = M.crEst lam tau aC := by
  simp [tsrnEst, crEst, Q, qbar_listing_false_one hM hκ hC]

/-- **TSR reduces to LR at `aC = 1`** (Section 5.2): [`TSRN(1, aL) = LR(aL)`](goal). -/
theorem tsrnEst_one_left (lam tau aL : ℝ) : M.tsrnEst lam tau 1 aL = M.lrEst lam tau aL := by
  simp [tsrnEst, lrEst, Q, qbar_false_one]

/-! #### Closed forms at the limiting states -/

/-- `W_γ = ∑_θ w_γ(θ) ρ(θ)`. -/
noncomputable def W (M : Market Γ Θ) (γ : Γ) : ℝ := ∑ θ, M.w γ θ * M.ρ θ
/-- `W̃_γ = ∑_θ w̃_γ(θ) ρ(θ)`. -/
noncomputable def Wt (M : Market Γ Θ) (γ : Γ) : ℝ := ∑ θ, M.wt γ θ * M.ρ θ
/-- `G(θ) = ∑_γ φ_γ w_γ(θ)/ε_γ`. -/
noncomputable def Gc (M : Market Γ Θ) (θ : Θ) : ℝ := ∑ γ, M.φ γ * M.w γ θ / M.ε γ
/-- `G̃(θ) = ∑_γ φ_γ w̃_γ(θ)/ε_γ`. -/
noncomputable def Gt (M : Market Γ Θ) (θ : Θ) : ℝ := ∑ γ, M.φ γ * M.wt γ θ / M.ε γ

/-- The [demand-limit booking value](goal) `∑_θ ∑_γ φ_{γ,i} p_{γ,i}(θ, j | ρ(aL))` of Prop. 2. -/
noncomputable def qD (M : Market Γ Θ) (aC aL : ℝ) (i j : Bool) : ℝ :=
  ∑ θ, ∑ γ, (M.tsr aC aL).φ (γ, i) * (M.tsr aC aL).choice (M.tsr aC aL).ρ (γ, i) (θ, j)

/-- The [supply-limit booking value](goal) of Prop. 3, `∑_θ (∑_γ φ_{γ,i} g_{γ,i}(θ,j) /
∑_{γ,i'} φ_{γ,i'} g_{γ,i'}(θ,j)) ρ(θ,j) ν(θ)`. -/
noncomputable def qS (M : Market Γ Θ) (aC aL : ℝ) (i j : Bool) : ℝ :=
  ∑ θ, ∑ γ, (M.tsr aC aL).φ (γ, i) * ((M.tsr aC aL).w (γ, i) (θ, j) *
    ((M.tsr aC aL).ρ (θ, j) * (M.tsr aC aL).ν (θ, j) / (M.tsr aC aL).supplyWeight (θ, j)) /
      (M.tsr aC aL).ε (γ, i))

omit [Fintype Γ] in
theorem denom_tsr_false (aC aL : ℝ) (γ : Γ) :
    (M.tsr aC aL).denom (M.tsr aC aL).ρ (γ, false) = M.ε γ + M.W γ := by
  simp only [Prim.denom, Fintype.sum_prod_type, Fintype.sum_bool, W]
  congr 1
  refine sum_congr rfl fun θ _ => ?_
  simp [tsr]; ring

omit [Fintype Γ] in
theorem denom_tsr_true (aC aL : ℝ) (γ : Γ) :
    (M.tsr aC aL).denom (M.tsr aC aL).ρ (γ, true) = M.ε γ + ((1 - aL) * M.W γ + aL * M.Wt γ) := by
  simp only [Prim.denom, Fintype.sum_prod_type, Fintype.sum_bool, W, Wt, mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun θ _ => ?_
  simp [tsr]; ring

/-- Closed form of `qD` for control customers. -/
theorem qD_false (aC aL : ℝ) (j : Bool) :
    M.qD aC aL false j = (1 - aC) * ∑ γ, M.φ γ * (share aL j * M.W γ) / (M.ε γ + M.W γ) := by
  rw [qD, sum_comm, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  simp only [Prim.choice, denom_tsr_false, W, mul_sum, sum_div]
  refine sum_congr rfl fun θ _ => ?_
  simp [tsr]; ring

/-- `D_b(γ) = ε_γ + (1 − b) W_γ + b W̃_γ`. -/
noncomputable def Dm (M : Market Γ Θ) (b : ℝ) (γ : Γ) : ℝ :=
  M.ε γ + ((1 - b) * M.W γ + b * M.Wt γ)

/-- Closed form of `qD` for treated customers. -/
theorem qD_true (aC aL : ℝ) (j : Bool) :
    M.qD aC aL true j =
      aC * ∑ γ, M.φ γ * (share aL j * (if j then M.Wt γ else M.W γ)) / M.Dm aL γ := by
  rw [qD, sum_comm, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  simp only [Prim.choice, denom_tsr_true, Dm]
  cases j <;> simp only [W, Wt, mul_sum, sum_div, Bool.false_eq_true, ↓reduceIte] <;>
    refine sum_congr rfl fun θ _ => ?_ <;> simp [tsr] <;> ring

omit [Fintype Γ] in
theorem W_pos [Nonempty Θ] (hM : M.Valid) (γ : Γ) : 0 < M.W γ :=
  sum_pos (fun θ _ => mul_pos (w_pos hM γ θ) (hM.ρ_pos θ)) univ_nonempty

omit [Fintype Γ] in
theorem Wt_pos [Nonempty Θ] (hM : M.Valid) (γ : Γ) : 0 < M.Wt γ :=
  sum_pos (fun θ _ => mul_pos (wt_pos hM γ θ) (hM.ρ_pos θ)) univ_nonempty

omit [Fintype Θ] in
theorem supplyWeight_tsr_false (aC aL : ℝ) (θ : Θ) :
    (M.tsr aC aL).supplyWeight (θ, false) = M.Gc θ := by
  simp only [Prim.supplyWeight, Fintype.sum_prod_type, Fintype.sum_bool, Gc]
  refine sum_congr rfl fun γ _ => ?_
  simp [tsr]; ring

/-- `G_a(θ) = (1 − a) G(θ) + a G̃(θ)`. -/
noncomputable def Gm (M : Market Γ Θ) (a : ℝ) (θ : Θ) : ℝ := (1 - a) * M.Gc θ + a * M.Gt θ

omit [Fintype Θ] in
theorem supplyWeight_tsr_true (aC aL : ℝ) (θ : Θ) :
    (M.tsr aC aL).supplyWeight (θ, true) = M.Gm aC θ := by
  simp only [Prim.supplyWeight, Fintype.sum_prod_type, Fintype.sum_bool, Gm, Gc, Gt, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun γ _ => ?_
  simp [tsr]; ring

omit [Fintype Θ] in
theorem Gc_pos [Nonempty Γ] (hM : M.Valid) (θ : Θ) : 0 < M.Gc θ :=
  sum_pos (fun γ _ => div_pos (mul_pos (hM.φ_pos γ) (w_pos hM γ θ)) (hM.ε_pos γ)) univ_nonempty

omit [Fintype Θ] in
theorem Gt_pos [Nonempty Γ] (hM : M.Valid) (θ : Θ) : 0 < M.Gt θ :=
  sum_pos (fun γ _ => div_pos (mul_pos (hM.φ_pos γ) (wt_pos hM γ θ)) (hM.ε_pos γ)) univ_nonempty

omit [Fintype Θ] in
theorem Gm_pos [Nonempty Γ] (hM : M.Valid) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (θ : Θ) :
    0 < M.Gm a θ := by
  have h1 := Gc_pos hM θ
  have h2 := Gt_pos hM θ
  rw [Gm]
  rcases ha.1.eq_or_lt with h | h
  · subst h; simpa using h1
  · nlinarith [ha.2]

omit [Fintype Θ] in
theorem supplyWeight_tsr_pos [Nonempty Γ] (hM : M.Valid) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) (l : Θ × Bool) : 0 < (M.tsr a b).supplyWeight l := by
  obtain ⟨θ, j⟩ := l
  cases j
  · rw [supplyWeight_tsr_false]; exact Gc_pos hM θ
  · rw [supplyWeight_tsr_true]; exact Gm_pos hM ha θ

/-- Closed form of `qS` on control listings. -/
theorem qS_false [Nonempty Γ] (hM : M.Valid) (aC aL : ℝ) (i : Bool) :
    M.qS aC aL i false = share aC i * (1 - aL) * ∑ θ, M.ρ θ * M.ν θ := by
  rw [qS, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  rw [supplyWeight_tsr_false]
  have hG := (Gc_pos hM θ).ne'
  have : ∑ γ, (M.tsr aC aL).φ (γ, i) * ((M.tsr aC aL).w (γ, i) (θ, false) *
      ((M.tsr aC aL).ρ (θ, false) * (M.tsr aC aL).ν (θ, false) / M.Gc θ) /
        (M.tsr aC aL).ε (γ, i)) =
      share aC i * ((1 - aL) * M.ρ θ * M.ν θ / M.Gc θ) * M.Gc θ := by
    nth_rw 3 [Gc]
    rw [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    simp [tsr]; ring
  rw [this]; field_simp

/-- Closed form of `qS` on treated listings. -/
theorem qS_true (aC aL : ℝ) (i : Bool) :
    M.qS aC aL i true = share aC i *
      ∑ θ, aL * M.ρ θ * M.ν θ * (if i then M.Gt θ else M.Gc θ) / M.Gm aC θ := by
  rw [qS, mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  rw [supplyWeight_tsr_true]
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte, Gt, Gc, mul_sum, sum_div] <;>
    refine sum_congr rfl fun γ _ => ?_ <;> simp [tsr] <;> ring

/-! #### Families of TSR systems -/

section Families

variable {ι : Type*} {F : Filter ι}

omit [Fintype Γ] [Fintype Θ] in
theorem tendsto_share {aC : ι → ℝ} {a : ℝ} (ha : Tendsto aC F (𝓝 a)) (b : Bool) :
    Tendsto (fun n => share (aC n) b) F (𝓝 (share a b)) := by
  cases b
  · exact tendsto_const_nhds.sub ha
  · exact ha

omit [Fintype Γ] [Fintype Θ] in
theorem familyLimit_tsr (hM : M.Valid) {aC aL : ι → ℝ} {a b : ℝ}
    (hC : ∀ n, aC n ∈ Set.Icc (0 : ℝ) 1) (hL : ∀ n, aL n ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto aC F (𝓝 a)) (hb : Tendsto aL F (𝓝 b)) :
    Prim.FamilyLimit F (fun n => M.tsr (aC n) (aL n)) (M.tsr a b) where
  ε_eq _ := rfl
  w_eq _ := rfl
  ν_eq _ := rfl
  φ_tendsto := tendsto_pi_nhds.2 fun c => (tendsto_share ha c.2).mul_const _
  ρ_tendsto := tendsto_pi_nhds.2 fun l => (tendsto_share hb l.2).mul_const _
  valid n := tsr_valid hM (hC n) (hL n)

/-- Demand-side limit of `qbar` along a TSR family. -/
theorem tendsto_qbar_demand (hM : M.Valid) {aC aL : ι → ℝ} {a b : ℝ}
    (hC : ∀ n, aC n ∈ Set.Icc (0 : ℝ) 1) (hL : ∀ n, aL n ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto aC F (𝓝 a)) (hb : Tendsto aL F (𝓝 b)) (ha01 : a ∈ Set.Icc (0 : ℝ) 1)
    (hb01 : b ∈ Set.Icc (0 : ℝ) 1) {κ : ι → ℝ} (hκ0 : ∀ n, 0 ≤ κ n)
    (hκ : Tendsto κ F (𝓝 0)) (i j : Bool) :
    Tendsto (fun n => M.qbar (κ n) (aC n) (aL n) i j) F (𝓝 (M.qD a b i j)) :=
  tendsto_finsetSum _ fun θ _ => tendsto_finsetSum _ fun γ _ =>
    Prim.tendsto_flow_demand (tsr_valid hM ha01 hb01) (familyLimit_tsr hM hC hL ha hb) hκ0 hκ
      (γ, i) (θ, j)

/-- Supply-side limit of `κ qbar` along a TSR family. -/
theorem tendsto_qbar_supply [Nonempty Γ] (hM : M.Valid) {aC aL : ι → ℝ} {a b : ℝ}
    (hC : ∀ n, aC n ∈ Set.Icc (0 : ℝ) 1) (hL : ∀ n, aL n ∈ Set.Icc (0 : ℝ) 1)
    (ha : Tendsto aC F (𝓝 a)) (hb : Tendsto aL F (𝓝 b)) (ha01 : a ∈ Set.Icc (0 : ℝ) 1)
    (hb01 : b ∈ Set.Icc (0 : ℝ) 1) {κ : ι → ℝ} (hκ : Tendsto κ F atTop) (i j : Bool) :
    Tendsto (fun n => κ n * M.qbar (κ n) (aC n) (aL n) i j) F (𝓝 (M.qS a b i j)) := by
  simp only [qbar, mul_sum]
  exact tendsto_finsetSum _ fun θ _ => tendsto_finsetSum _ fun γ _ =>
    Prim.tendsto_flow_supply (tsr_valid hM ha01 hb01) (familyLimit_tsr hM hC hL ha hb) hκ
      (supplyWeight_tsr_pos hM ha01 b) (γ, i) (θ, j)

end Families

/-! ### Bias of the naive estimators, Section 6 -/

section Bias

variable {ι : Type*} {F : Filter ι} {lam tau : ι → ℝ}

/-- **Prop. 2.** For [a valid market](hyp:hM), fixed [`aC`](hyp:hC), [`aL`](hyp:hL) in `[0, 1]`
and [a sequence of systems](hyp:hlam) with [`λ/τ → 0`](hyp:hκ),
[`Q_ij(∞ | aC, aL)/λ → ∑_θ ∑_γ φ_{γ,i} p_{γ,i}(θ, j | ρ(aL))`](goal), eq. (22). -/
theorem tendsto_Q_div_lam (hM : M.Valid) {aC aL : ℝ} (hC : aC ∈ Set.Icc (0 : ℝ) 1)
    (hL : aL ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) (i j : Bool) :
    Tendsto (fun n => M.Q (lam n) (tau n) aC aL i j / lam n) F (𝓝 (M.qD aC aL i j)) := by
  refine (tendsto_qbar_demand hM (fun _ => hC) (fun _ => hL) tendsto_const_nhds
    tendsto_const_nhds hC hL (fun n => (div_pos (hlam n) (htau n)).le) hκ i j).congr fun n => ?_
  rw [Q, mul_div_cancel_left₀ _ (hlam n).ne']

/-- **Prop. 3.** For [a valid market](hyp:hM) with customer types, fixed
[`aC`](hyp:hC), [`aL`](hyp:hL) in `[0, 1]` and [`λ/τ → ∞`](hyp:hκ),
[`Q_ij(∞ | aC, aL)/τ → ∑_θ (∑_γ φ_{γ,i} g_{γ,i}(θ,j) / ∑_{γ,i'} φ_{γ,i'} g_{γ,i'}(θ,j))
ρ(θ,j) ν(θ)`](goal), eq. (23). -/
theorem tendsto_Q_div_tau [Nonempty Γ] (hM : M.Valid) {aC aL : ℝ}
    (hC : aC ∈ Set.Icc (0 : ℝ) 1) (hL : aL ∈ Set.Icc (0 : ℝ) 1)
    (hκ : Tendsto (fun n => lam n / tau n) F atTop) (i j : Bool) :
    Tendsto (fun n => M.Q (lam n) (tau n) aC aL i j / tau n) F (𝓝 (M.qS aC aL i j)) := by
  refine (tendsto_qbar_supply hM (fun _ => hC) (fun _ => hL) tendsto_const_nhds
    tendsto_const_nhds hC hL hκ i j).congr fun n => ?_
  rw [Q]; ring

omit [Fintype Γ] [Fintype Θ] in
theorem mem_Icc_one : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
omit [Fintype Γ] [Fintype Θ] in
theorem mem_Icc_zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- The demand-limit value of `GTE/λ`. -/
theorem tendsto_gte_div_lam (hM : M.Valid) (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) :
    Tendsto (fun n => M.gte (lam n) (tau n) / lam n) F
      (𝓝 (M.qD 1 1 true true - M.qD 0 0 false false)) := by
  refine ((tendsto_Q_div_lam hM mem_Icc_one mem_Icc_one hlam htau hκ true true).sub
    (tendsto_Q_div_lam hM mem_Icc_zero mem_Icc_zero hlam htau hκ false false)).congr fun n => ?_
  rw [gte, sub_div]

/-- The supply-limit value of `GTE/τ`. -/
theorem tendsto_gte_div_tau [Nonempty Γ] (hM : M.Valid)
    (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.gte (lam n) (tau n) / tau n) F
      (𝓝 (M.qS 1 1 true true - M.qS 0 0 false false)) := by
  refine ((tendsto_Q_div_tau hM mem_Icc_one mem_Icc_one hκ true true).sub
    (tendsto_Q_div_tau hM mem_Icc_zero mem_Icc_zero hκ false false)).congr fun n => ?_
  rw [gte, sub_div]

/-- **Theorem 3, CR.** For [a valid market](hyp:hM), [`0 < aC < 1`](hyp:hC) and
[a sequence of systems](hyp:hlam) with [`λ/τ → 0`](hyp:hκ),
[`ĜTE_CR(∞ | aC)/λ − GTE/λ → 0`](goal): the naive CR estimator is asymptotically unbiased in the
highly demand-constrained limit. -/
theorem cr_unbiased_demand (hM : M.Valid) {aC : ℝ} (hC : aC ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) :
    Tendsto (fun n => M.crEst (lam n) (tau n) aC / lam n - M.gte (lam n) (tau n) / lam n) F
      (𝓝 0) := by
  have hC' : aC ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hC
  have h1 := tendsto_Q_div_lam hM hC' mem_Icc_one hlam htau hκ true true
  have h2 := tendsto_Q_div_lam hM hC' mem_Icc_one hlam htau hκ false true
  have h := ((h1.div_const aC).sub (h2.div_const (1 - aC))).sub
    (tendsto_gte_div_lam hM hlam htau hκ)
  have ha : aC ≠ 0 := hC.1.ne'
  have hb : 1 - aC ≠ 0 := (sub_pos.2 hC.2).ne'
  have hv : M.qD aC 1 true true / aC - M.qD aC 1 false true / (1 - aC) -
      (M.qD 1 1 true true - M.qD 0 0 false false) = 0 := by
    simp only [qD_true, qD_false, share_true, share_false, sub_zero]
    field_simp
    ring
  rw [hv] at h
  refine h.congr fun n => ?_
  rw [crEst]; ring

/-- The demand-limit value of the LR bias, `lim (ĜTE_LR/λ − GTE/λ)`. -/
noncomputable def lrBiasDemand (M : Market Γ Θ) (aL : ℝ) : ℝ :=
  M.qD 1 aL true true / aL - M.qD 1 aL true false / (1 - aL) -
    (M.qD 1 1 true true - M.qD 0 0 false false)

/-- **Theorem 3, LR (limit).** For [a valid market](hyp:hM), [`aL ∈ [0, 1]`](hyp:hL) and
[`λ/τ → 0`](hyp:hκ), [`ĜTE_LR(∞ | aL)/λ − GTE/λ → lrBiasDemand aL`](goal). -/
theorem tendsto_lr_bias_demand (hM : M.Valid) {aL : ℝ} (hL : aL ∈ Set.Icc (0 : ℝ) 1)
    (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) :
    Tendsto (fun n => M.lrEst (lam n) (tau n) aL / lam n - M.gte (lam n) (tau n) / lam n) F
      (𝓝 (M.lrBiasDemand aL)) := by
  have h1 := tendsto_Q_div_lam hM mem_Icc_one hL hlam htau hκ true true
  have h2 := tendsto_Q_div_lam hM mem_Icc_one hL hlam htau hκ true false
  refine (((h1.div_const aL).sub (h2.div_const (1 - aL))).sub
    (tendsto_gte_div_lam hM hlam htau hκ)).congr fun n => ?_
  rw [lrEst]; ring

omit [Fintype Γ] [Fintype Θ] in
/-- The scalar inequality behind Prop. 4.1. -/
theorem lr_gap_pos {ε W Wt b : ℝ} (hε : 0 < ε) (hW : 0 < W) (hWt : W < Wt) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    0 < (Wt - W) / (ε + ((1 - b) * W + b * Wt)) - (Wt / (ε + Wt) - W / (ε + W)) := by
  have hD : 0 < ε + ((1 - b) * W + b * Wt) := by nlinarith
  have hWt0 : 0 < Wt := hW.trans hWt
  have h1 : ε + Wt ≠ 0 := by positivity
  have h2 : ε + W ≠ 0 := by positivity
  have e : Wt / (ε + Wt) - W / (ε + W) = ε * (Wt - W) / ((ε + Wt) * (ε + W)) := by
    field_simp; ring
  rw [e, sub_pos, div_lt_div_iff₀ (by positivity) hD]
  have hk : 0 < ε * b * W + ε * (1 - b) * Wt + W * Wt := by
    have : 0 ≤ ε * b * W := by positivity
    have : 0 ≤ ε * (1 - b) * Wt := mul_nonneg (mul_nonneg hε.le (by linarith)) (by linarith)
    nlinarith
  have := mul_pos (sub_pos.2 hWt) hk
  nlinarith

/-- **Prop. 4.1.** For [a valid market](hyp:hM) with listing and customer types,
[a positive intervention](hyp:hpos), and [`0 < aL < 1`](hyp:hL), [the closed-form value
`lrBiasDemand aL` is positive](goal). This is a statement about the closed form only;
`tendsto_lr_bias_demand` shows that it is the limit of the LR bias, and `lr_biased_demand` combines
the two. -/
theorem lrBiasDemand_pos [Nonempty Γ] [Nonempty Θ] (hM : M.Valid) (hpos : M.Positive) {aL : ℝ}
    (hL : aL ∈ Set.Ioo (0 : ℝ) 1) : 0 < M.lrBiasDemand aL := by
  have hb : 1 - aL ≠ 0 := (sub_pos.2 hL.2).ne'
  have ha : aL ≠ 0 := hL.1.ne'
  have hWWt : ∀ γ, M.W γ < M.Wt γ := fun γ =>
    sum_lt_sum_of_nonempty univ_nonempty fun θ _ =>
      mul_lt_mul_of_pos_right (hpos γ θ) (hM.ρ_pos θ)
  have e : M.lrBiasDemand aL = ∑ γ, M.φ γ * ((M.Wt γ - M.W γ) /
      (M.ε γ + ((1 - aL) * M.W γ + aL * M.Wt γ)) -
        (M.Wt γ / (M.ε γ + M.Wt γ) - M.W γ / (M.ε γ + M.W γ))) := by
    simp only [lrBiasDemand, qD_true, qD_false, share_true, share_false, sub_zero, Dm,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun γ _ => ?_
    have h1 : M.ε γ + ((1 - aL) * M.W γ + aL * M.Wt γ) ≠ 0 := by
      have := mul_pos (sub_pos.2 hL.2) (W_pos hM γ)
      have := mul_pos hL.1 (Wt_pos hM γ)
      have := hM.ε_pos γ
      exact (show (0 : ℝ) < M.ε γ + ((1 - aL) * M.W γ + aL * M.Wt γ) by linarith).ne'
    have h2 : M.ε γ + M.Wt γ ≠ 0 := (add_pos (hM.ε_pos γ) (Wt_pos hM γ)).ne'
    have h3 : M.ε γ + M.W γ ≠ 0 := (add_pos (hM.ε_pos γ) (W_pos hM γ)).ne'
    have h4 : M.ε γ + ((1 - 1) * M.W γ + M.Wt γ) = M.ε γ + M.Wt γ := by ring
    rw [h4]
    field_simp
  rw [e]
  exact sum_pos (fun γ _ => mul_pos (hM.φ_pos γ) (lr_gap_pos (hM.ε_pos γ) (W_pos hM γ) (hWWt γ)
    hL.1.le hL.2.le)) univ_nonempty

/-- **Theorem 3, LR (biased).** Under [a positive intervention](hyp:hpos) and
[`0 < aL < 1`](hyp:hL), [the LR bias `ĜTE_LR/λ − GTE/λ` converges to a strictly positive
limit](goal) as [`λ/τ → 0`](hyp:hκ); in particular the naive LR estimator stays biased. -/
theorem lr_biased_demand [Nonempty Γ] [Nonempty Θ] (hM : M.Valid) (hpos : M.Positive) {aL : ℝ}
    (hL : aL ∈ Set.Ioo (0 : ℝ) 1) (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) :
    ∃ β > 0, Tendsto (fun n => M.lrEst (lam n) (tau n) aL / lam n -
      M.gte (lam n) (tau n) / lam n) F (𝓝 β) :=
  ⟨_, lrBiasDemand_pos hM hpos hL,
    tendsto_lr_bias_demand hM (Set.Ioo_subset_Icc_self hL) hlam htau hκ⟩

/-- The supply-limit value of `GTE/τ` is zero. -/
theorem qS_gte_eq_zero [Nonempty Γ] (hM : M.Valid) :
    M.qS 1 1 true true - M.qS 0 0 false false = 0 := by
  rw [qS_true, qS_false hM]
  simp only [Gm]
  simp only [share_true, share_false, sub_zero, ↓reduceIte, sub_self, zero_mul, one_mul,
    zero_add, mul_one]
  rw [sub_eq_zero]
  refine sum_congr rfl fun θ _ => ?_
  field_simp [(Gt_pos hM θ).ne']

/-- The supply-limit value of `ĜTE_LR/τ` is zero. -/
theorem qS_lr_eq_zero [Nonempty Γ] (hM : M.Valid) {aL : ℝ} (hL : aL ∈ Set.Ioo (0 : ℝ) 1) :
    M.qS 1 aL true true / aL - M.qS 1 aL true false / (1 - aL) = 0 := by
  rw [qS_true, qS_false hM]
  simp only [Gm]
  have ha : aL ≠ 0 := hL.1.ne'
  have hb : 1 - aL ≠ 0 := (sub_pos.2 hL.2).ne'
  simp only [share_true, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
  rw [sub_eq_zero, mul_sum, sum_div, sum_div]
  refine sum_congr rfl fun θ _ => ?_
  field_simp [(Gt_pos hM θ).ne']

/-- **Theorem 4, GTE.** For [a valid market](hyp:hM) and [`λ/τ → ∞`](hyp:hκ),
[`GTE/τ → 0`](goal). -/
theorem gte_div_tau_tendsto_zero [Nonempty Γ] (hM : M.Valid)
    (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.gte (lam n) (tau n) / tau n) F (𝓝 0) := by
  have h := tendsto_gte_div_tau hM hκ
  have hv := qS_gte_eq_zero hM
  rwa [hv] at h

/-- **Theorem 4, LR.** For [a valid market](hyp:hM), [`0 < aL < 1`](hyp:hL) and
[`λ/τ → ∞`](hyp:hκ), [`ĜTE_LR(∞ | aL)/τ → 0`](goal). With `gte_div_tau_tendsto_zero` this gives
`lr_unbiased_supply`. -/
theorem lr_div_tau_tendsto_zero [Nonempty Γ] (hM : M.Valid) {aL : ℝ}
    (hL : aL ∈ Set.Ioo (0 : ℝ) 1) (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.lrEst (lam n) (tau n) aL / tau n) F (𝓝 0) := by
  have hL' := Set.Ioo_subset_Icc_self hL
  have h1 := tendsto_Q_div_tau hM mem_Icc_one hL' hκ true true
  have h2 := tendsto_Q_div_tau hM mem_Icc_one hL' hκ true false
  have h := (h1.div_const aL).sub (h2.div_const (1 - aL))
  have hv := qS_lr_eq_zero hM hL
  rw [hv] at h
  refine h.congr fun n => ?_
  rw [lrEst]; ring

/-- **Theorem 4, LR unbiased.** Combining the two: [`ĜTE_LR/τ − GTE/τ → 0`](goal). -/
theorem lr_unbiased_supply [Nonempty Γ] (hM : M.Valid) {aL : ℝ}
    (hL : aL ∈ Set.Ioo (0 : ℝ) 1) (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.lrEst (lam n) (tau n) aL / tau n - M.gte (lam n) (tau n) / tau n) F
      (𝓝 0) := by
  simpa using (lr_div_tau_tendsto_zero hM hL hκ).sub (gte_div_tau_tendsto_zero hM hκ)

/-- The supply-limit value of the CR bias, `lim (ĜTE_CR/τ − GTE/τ)`. -/
noncomputable def crBiasSupply (M : Market Γ Θ) (aC : ℝ) : ℝ :=
  M.qS aC 1 true true / aC - M.qS aC 1 false true / (1 - aC) -
    (M.qS 1 1 true true - M.qS 0 0 false false)

/-- **Theorem 4, CR (limit).** For [a valid market](hyp:hM), [`aC ∈ [0, 1]`](hyp:hC) and
[`λ/τ → ∞`](hyp:hκ), [`ĜTE_CR(∞ | aC)/τ − GTE/τ → crBiasSupply aC`](goal). -/
theorem tendsto_cr_bias_supply [Nonempty Γ] (hM : M.Valid) {aC : ℝ}
    (hC : aC ∈ Set.Icc (0 : ℝ) 1) (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.crEst (lam n) (tau n) aC / tau n - M.gte (lam n) (tau n) / tau n) F
      (𝓝 (M.crBiasSupply aC)) := by
  have h1 := tendsto_Q_div_tau hM hC mem_Icc_one hκ true true
  have h2 := tendsto_Q_div_tau hM hC mem_Icc_one hκ false true
  refine (((h1.div_const aC).sub (h2.div_const (1 - aC))).sub
    (tendsto_gte_div_tau hM hκ)).congr fun n => ?_
  rw [crEst]; ring

/-- **Prop. 4.2.** For [a valid market](hyp:hM) with [a positive intervention](hyp:hpos) and
[`0 < aC < 1`](hyp:hC), [the closed-form value `crBiasSupply aC` is positive](goal). This is a
statement about the closed form only; `tendsto_cr_bias_supply` shows that it is the limit of the CR
bias, and `cr_biased_supply` combines the two. The proof rewrites it as
`∑_θ ρ(θ) ν(θ) (G̃(θ) − G(θ)) / ((1 − aC) G(θ) + aC G̃(θ))`. -/
theorem crBiasSupply_pos [Nonempty Γ] [Nonempty Θ] (hM : M.Valid) (hpos : M.Positive) {aC : ℝ}
    (hC : aC ∈ Set.Ioo (0 : ℝ) 1) : 0 < M.crBiasSupply aC := by
  have hC' := Set.Ioo_subset_Icc_self hC
  have ha : aC ≠ 0 := hC.1.ne'
  have hb : 1 - aC ≠ 0 := (sub_pos.2 hC.2).ne'
  have hG : ∀ θ, M.Gc θ < M.Gt θ := fun θ =>
    sum_lt_sum_of_nonempty univ_nonempty fun γ _ => div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (hpos γ θ) (hM.φ_pos γ)) (hM.ε_pos γ)
  have e : M.crBiasSupply aC =
      ∑ θ, M.ρ θ * M.ν θ * (M.Gt θ - M.Gc θ) / M.Gm aC θ := by
    simp only [crBiasSupply, qS_true, qS_false hM, share_true, share_false, sub_zero,
      Bool.false_eq_true, ↓reduceIte, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun θ _ => ?_
    have h1 := (Gm_pos hM hC' θ).ne'
    have h2 : M.Gm 1 θ = M.Gt θ := by simp [Gm]
    rw [h2]
    field_simp [(Gt_pos hM θ).ne']
    ring
  rw [e]
  exact sum_pos (fun θ _ => div_pos (mul_pos (mul_pos (hM.ρ_pos θ) (hM.ν_pos θ))
    (sub_pos.2 (hG θ))) (Gm_pos hM hC' θ)) univ_nonempty

/-- **Theorem 4, CR (biased).** Under [a positive intervention](hyp:hpos) and
[`0 < aC < 1`](hyp:hC), [the CR bias `ĜTE_CR/τ − GTE/τ` converges to a strictly positive
limit](goal) as [`λ/τ → ∞`](hyp:hκ). -/
theorem cr_biased_supply [Nonempty Γ] [Nonempty Θ] (hM : M.Valid) (hpos : M.Positive) {aC : ℝ}
    (hC : aC ∈ Set.Ioo (0 : ℝ) 1) (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    ∃ β > 0, Tendsto (fun n => M.crEst (lam n) (tau n) aC / tau n -
      M.gte (lam n) (tau n) / tau n) F (𝓝 β) :=
  ⟨_, crBiasSupply_pos hM hpos hC, tendsto_cr_bias_supply hM (Set.Ioo_subset_Icc_self hC) hκ⟩

end Bias

/-! ### The interpolating TSR design, Section 6.3 -/

/-- The [treated-customer fraction](goal) `aC(λ/τ) = 1 − e^{−λ/τ} + āC e^{−λ/τ}`, eq. (26). -/
noncomputable def designC (a κ : ℝ) : ℝ := 1 - Real.exp (-κ) + a * Real.exp (-κ)

/-- The [treated-listing fraction](goal) `aL(λ/τ) = āL (1 − e^{−λ/τ}) + e^{−λ/τ}`, eq. (26). -/
noncomputable def designL (b κ : ℝ) : ℝ := b * (1 - Real.exp (-κ)) + Real.exp (-κ)

omit [Fintype Γ] [Fintype Θ] in
theorem designC_mem {a κ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ) :
    designC a κ ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := Real.exp_pos (-κ)
  have h1 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor <;> simp only [designC] <;> nlinarith [ha.1, ha.2]

omit [Fintype Γ] [Fintype Θ] in
theorem designL_mem {b κ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ) :
    designL b κ ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := Real.exp_pos (-κ)
  have h1 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  constructor <;> simp only [designL] <;> nlinarith [hb.1, hb.2]

section Interp

variable {ι : Type*} {F : Filter ι}

omit [Fintype Γ] [Fintype Θ] in
theorem tendsto_exp_neg_zero {κ : ι → ℝ} (hκ : Tendsto κ F (𝓝 0)) :
    Tendsto (fun n => Real.exp (-κ n)) F (𝓝 1) := by
  have h2 : Tendsto (fun n => -κ n) F (𝓝 0) := by simpa using hκ.neg
  have h3 := (Real.continuous_exp.tendsto 0).comp h2
  rw [Real.exp_zero] at h3
  exact h3

omit [Fintype Γ] [Fintype Θ] in
/-- [`aC(κ) → āC` and `aL(κ) → 1` as `κ → 0`](goal). -/
theorem tendsto_design_zero {κ : ι → ℝ} (hκ : Tendsto κ F (𝓝 0)) (a b : ℝ) :
    Tendsto (fun n => designC a (κ n)) F (𝓝 a) ∧ Tendsto (fun n => designL b (κ n)) F (𝓝 1) := by
  have he := tendsto_exp_neg_zero hκ
  constructor
  · simpa [designC] using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).add (he.const_mul a)
  · simpa [designL] using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul b |>.add he

omit [Fintype Γ] [Fintype Θ] in
/-- [`aC(κ) → 1` and `aL(κ) → āL` as `κ → ∞`](goal). -/
theorem tendsto_design_atTop {κ : ι → ℝ} (hκ : Tendsto κ F atTop) (a b : ℝ) :
    Tendsto (fun n => designC a (κ n)) F (𝓝 1) ∧ Tendsto (fun n => designL b (κ n)) F (𝓝 b) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hκ
  constructor
  · simpa [designC] using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).add (he.const_mul a)
  · simpa [designL] using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).const_mul b |>.add he

theorem tsrnEst_div_lam {lam : ℝ} (h : lam ≠ 0) (tau aC aL : ℝ) :
    M.tsrnEst lam tau aC aL / lam = M.qbar (lam / tau) aC aL true true / (aC * aL) -
      (M.qbar (lam / tau) aC aL false true + M.qbar (lam / tau) aC aL true false +
        M.qbar (lam / tau) aC aL false false) / (1 - aC * aL) := by
  rw [div_eq_iff h, tsrnEst]; simp only [Q]; ring

theorem tsrnEst_div_tau {tau : ℝ} (h : tau ≠ 0) (lam aC aL : ℝ) :
    M.tsrnEst lam tau aC aL / tau =
      lam / tau * M.qbar (lam / tau) aC aL true true / (aC * aL) -
      (lam / tau * M.qbar (lam / tau) aC aL false true +
        lam / tau * M.qbar (lam / tau) aC aL true false +
        lam / tau * M.qbar (lam / tau) aC aL false false) / (1 - aC * aL) := by
  rw [tsrnEst]; simp only [Q]; field_simp

variable {lam tau : ι → ℝ}

/-- **Corollary 1, demand-constrained limit.** For [a valid market](hyp:hM), [`0 < āC < 1`](hyp:ha),
[`āL ∈ [0, 1]`](hyp:hb) and [`λ/τ → 0`](hyp:hκ), [the naive TSR estimator with the
market-balance-dependent design (26) satisfies
`ĜTE_TSRN(∞ | aC(λ/τ), aL(λ/τ))/λ − GTE/λ → 0`](goal).
The paper states the unscaled difference, which is false in general when `λ` diverges (by hand, see
the module docstring); the scaling by `λ` matches Theorem 3. -/
theorem tsrn_unbiased_demand (hM : M.Valid) {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hlam : ∀ n, 0 < lam n) (htau : ∀ n, 0 < tau n)
    (hκ : Tendsto (fun n => lam n / tau n) F (𝓝 0)) :
    Tendsto (fun n => M.tsrnEst (lam n) (tau n) (designC a (lam n / tau n))
      (designL b (lam n / tau n)) / lam n - M.gte (lam n) (tau n) / lam n) F (𝓝 0) := by
  have ha' := Set.Ioo_subset_Icc_self ha
  have hκ0 : ∀ n, 0 ≤ lam n / tau n := fun n => (div_pos (hlam n) (htau n)).le
  obtain ⟨hdC, hdL⟩ := tendsto_design_zero hκ a b
  have hq := fun i j => tendsto_qbar_demand hM (fun n => designC_mem ha' (hκ0 n))
    (fun n => designL_mem hb (hκ0 n)) hdC hdL ha' mem_Icc_one hκ0 hκ i j
  have hprod := hdC.mul hdL
  have h := (((hq true true).div hprod (by simpa using ha.1.ne')).sub
    ((((hq false true).add (hq true false)).add (hq false false)).div
      (tendsto_const_nhds.sub hprod) (by simpa using (sub_pos.2 ha.2).ne'))).sub
    (tendsto_gte_div_lam hM hlam htau hκ)
  have hv : M.qD a 1 true true / (a * 1) - (M.qD a 1 false true + M.qD a 1 true false +
      M.qD a 1 false false) / (1 - a * 1) - (M.qD 1 1 true true - M.qD 0 0 false false) = 0 := by
    have h1 : a ≠ 0 := ha.1.ne'
    have h2 : 1 - a ≠ 0 := (sub_pos.2 ha.2).ne'
    simp only [qD_true, qD_false, share_true, share_false, sub_zero, sub_self, zero_mul,
      zero_div, sum_const_zero, mul_zero, add_zero, mul_one]
    field_simp
    ring
  rw [hv] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [tsrnEst_div_lam (hlam n).ne']

/-- **Corollary 1, supply-constrained limit.** For [a valid market](hyp:hM),
[`āC ∈ [0, 1]`](hyp:ha), [`0 < āL < 1`](hyp:hb) and [`λ/τ → ∞`](hyp:hκ),
[`ĜTE_TSRN(∞ | aC(λ/τ), aL(λ/τ))/τ − GTE/τ → 0`](goal).
The paper states the unscaled difference, which is false in general when `τ` diverges (by hand, see
the module docstring); the scaling by `τ` matches Theorem 4. -/
theorem tsrn_unbiased_supply [Nonempty Γ] (hM : M.Valid) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hlam : ∀ n, 0 < lam n)
    (htau : ∀ n, 0 < tau n) (hκ : Tendsto (fun n => lam n / tau n) F atTop) :
    Tendsto (fun n => M.tsrnEst (lam n) (tau n) (designC a (lam n / tau n))
      (designL b (lam n / tau n)) / tau n - M.gte (lam n) (tau n) / tau n) F (𝓝 0) := by
  have hb' := Set.Ioo_subset_Icc_self hb
  have hκ0 : ∀ n, 0 ≤ lam n / tau n := fun n => (div_pos (hlam n) (htau n)).le
  obtain ⟨hdC, hdL⟩ := tendsto_design_atTop hκ a b
  have hq := fun i j => tendsto_qbar_supply hM (fun n => designC_mem ha (hκ0 n))
    (fun n => designL_mem hb' (hκ0 n)) hdC hdL mem_Icc_one hb' hκ i j
  have hprod := hdC.mul hdL
  have h := (((hq true true).div hprod (by simpa using hb.1.ne')).sub
    ((((hq false true).add (hq true false)).add (hq false false)).div
      (tendsto_const_nhds.sub hprod) (by simpa using (sub_pos.2 hb.2).ne'))).sub
    (tendsto_gte_div_tau hM hκ)
  have hv : M.qS 1 b true true / (1 * b) - (M.qS 1 b false true + M.qS 1 b true false +
      M.qS 1 b false false) / (1 - 1 * b) - (M.qS 1 1 true true - M.qS 0 0 false false) = 0 := by
    have h0 : M.qS 1 b false true = 0 := by simp [qS_true]
    have h0' : M.qS 1 b false false = 0 := by simp [qS_false hM]
    rw [qS_gte_eq_zero hM, h0, h0', one_mul, zero_add, add_zero, sub_zero]
    exact qS_lr_eq_zero hM hb
  rw [hv] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [tsrnEst_div_tau (htau n).ne']

end Interp

end Market

end ExperimentLib.JohariLiLiskovichWeintraub
