module

/-
Bright, Delarue and Lobel, "Reducing Marketplace Interference Bias Via Shadow Prices"
(arXiv 2205.02274): the fluid-limit results.

**Model.** Demand types `I`, paths `P` and other resources `R` (supply nodes and edge capacities)
are finite. Path `p` serves type `ty p`, uses `A r p ≥ 0` of resource `r` per unit and earns `ν p`.
Resource `r` has capacity `c r ≥ 0`. A flow `y` is feasible at demand `d` (`Feasible`) if `y ≥ 0`,
`∑_{ty p = i} y p ≤ d i` for each type and `∑_p A r p y p ≤ c r` for each resource, and
`Φ(d) = sSup {∑_p ν p y p | Feasible d y}` (`Market.phi`). This is the path form of LP (2); its
equivalence with the edge form (2) is flow decomposition, which is not proved here. The path-form
dual (5) has prices `a : I → ℝ`, `b : R → ℝ`, both `≥ 0`, with
`a (ty p) + ∑_r A r p b r ≥ ν p` (`DualFeasible`). Attainment and strong duality are not proved:
an optimal primal (`IsOptimal`) and an optimal dual (`IsOptimalDual`: dual feasible with
`a ⬝ d + b ⬝ c = Φ d`) are hypotheses, as the platform reports both.

`Ψ(η) = Φ(λ + ηβ)` (`psi`, Definition 3), `Δ = Ψ(1) − Ψ(0)` (`delta`, Corollary 1),
`Δ̂_RCT = v̄ ⬝ β` with `v̄ᵢ = (∑_{ty p = i} ν p y*_p)/λexpᵢ` (`rct`, Proposition 2),
`Δ̂_SP = a^ρ ⬝ β` (`sp`, Proposition 5) and `Δ̂_SP+ = (1 − 2ρ)Δ̂_RCT + 2ρΔ̂_SP` (`spPlus`,
Definition 7). The fluid limits that identify the estimators with these expressions
(Theorem 1, Corollary 1, Propositions 2 and 5) are not proved; the formulas are the definitions.

* Proposition 1 (concavity part): `phi_concaveOn`, `psi_concaveOn`, `phi_mono`.
* Weak duality and the supergradient: `value_le_dualValue`, `phi_le_add_dual`, `psi_le_add_sp`.
* Proposition 6 and Theorem 8: `delta_eq_integral_sp`, with no differentiability, finiteness of
  breakpoints or sign consistency. `sp_antitoneOn`: `a^η ⬝ β` falls in `η`.
* Proposition 2 and Theorem 2: `psi_rho_eq`, `vbar_dot_le_phi` (Step 1),
  `delta_mem_of_nonneg`, `delta_mem_of_nonpos`, `abs_delta_le_abs_rct`.
* Theorem 4: `abs_sub_le_of_le_half`, `abs_sub_le_of_half_le` (real lemmas);
  `bias_sp_le_bias_rct_of_nonneg` (`β ≥ 0`, any `ρ ∈ (0, 1/2]`, §6.4),
  `bias_sp_le_bias_rct_of_nonpos` (`β ≤ 0`, `ρ ∈ [1/2, 1)`), `bias_sp_le_bias_rct` (Theorem 4).
* Theorem 9: `abs_spPlus_sub_le_of_lines`, `bias_spPlus_le_bias_rct` (`β ≤ 0`, any `ρ ∈ (0, 1)`),
  and the mirrored estimator `bias_spPlus'_le_bias_rct` (`β ≥ 0`, any `ρ ∈ (0, 1)`).
* Theorem 10: `abs_sub_le_of_supergradients`, `bias_sp_le_sp_zero_sub_sp_one`,
  `bias_sp_le_bias_rct_of_cond` (19), `bias_sp_eq_zero_of_cond` (20), and the mirrored
  condition `bias_sp_le_bias_rct_of_cond'`.

Discrepancies with the paper.

* Theorem 9 does not need `ρ < 1/2`: the paper's proof (terms `T₁`, `T₂`) and this one use only
  `0 ≤ ρ < 1`, so SP+ never has more bias than RCT for `β ≤ 0` at any `ρ ∈ (0, 1)`. The same holds
  for the mirrored SP+ `(2ρ − 1)Δ̂_RCT + 2(1 − ρ)Δ̂_SP` with `β ≥ 0` at any `ρ ∈ (0, 1)`, not only
  `ρ > 1/2`. The paper's step `aᵢ ≤ v̄ᵢ` (complementary slackness, per type) is replaced by the
  aggregate inequality `Δ̂_RCT ≤ Δ̂_SP`, which follows from Step 1 and the supergradient.
* Theorem 10 holds as printed for any sign of `β` (no sign consistency) and any `ρ ∈ (0, 1)`: only
  the supergradient inequalities at `0`, `ρ` and `1` are used, and part (i) holds for any value of
  the RCT estimate. For `β ≤ 0`, though, condition (19) forces `Δ̂_RCT = Δ` (Theorem 2 gives
  `Δ̂_RCT ≤ Δ ≤ a⁰ ⬝ β`; `rct_eq_delta_of_cond_of_nonpos`), so there is no RCT bias to reduce; the
  mirrored condition `(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β` is the useful one
  (`bias_sp_le_bias_rct_of_cond'`).
* The text after Theorem 8 says the expectation integrates "`Δ̂_RCT = a^ρ ⬝ β`"; that is
  `Δ̂_SP` (Proposition 5), as the proof in Appendix C.4.5 has it.
* Uniqueness of primal and dual solutions (Assumption 2) is not needed for the statements proved
  in this file: they hold for any optimal primal and any optimal dual. The limit results, which are
  not proved here (Theorems 1 and 5, Propositions 2 and 5), do rely on it.
* Theorem 5 (the asymptotic variance of the SP estimator is at most the RCT estimator's) is false.
  `Variance.lean` compares the two delta-method variances on an instance; the limit is not proved.

Not formalized: Theorem 1, Corollary 1 and Theorem 3 (fluid limits); the limits in Propositions 2
and 5; Propositions 3 and 4 (the Two-LP estimator); Theorem 5's limits; Theorem 6 (Corollary 2, in
`FiniteSample.lean`, takes it as a hypothesis); Theorem 7 (local linearity via integrality);
Proposition 8 and Theorem 11; the piecewise-linearity part of Proposition 1; Assumption 1; the
equivalence of the path and edge forms of (2) and (5), which also needs no directed cycle of
positive value; LP attainment and strong duality. See
`docs/notes/bright-delarue-lobel-proof-check.md`.
-/
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import ExperimentLib.ForMathlib.Analysis.Convex.Supergradient

open Set Finset

@[expose] public section

namespace ExperimentLib.BrightDelarueLobel

/-! ### Real-variable lemmas -/

/-- A sup bound for a positive combination: if [`a x + b y ≤ B` for all `x ∈ S`,
`y ∈ T`](hyp:h) with [`S`, `T` nonempty](hyp:hS,hT) and [`a, b ≥ 0`](hyp:ha,hb), then
[`a sSup S + b sSup T ≤ B`](goal). -/
theorem mul_csSup_add_le {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty) {a b B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ x ∈ S, ∀ y ∈ T, a * x + b * y ≤ B) :
    a * sSup S + b * sSup T ≤ B := by
  have key : ∀ (U : Set ℝ), U.Nonempty → ∀ c C : ℝ, 0 ≤ c → (∀ x ∈ U, c * x ≤ C) →
      c * sSup U ≤ C := by
    intro U hU c C hc hC
    rcases hc.eq_or_lt with rfl | hc
    · obtain ⟨x, hx⟩ := hU
      simpa using hC x hx
    · have : sSup U ≤ C / c :=
        csSup_le hU fun x hx => (le_div_iff₀ hc).2 (by linarith [hC x hx])
      calc c * sSup U ≤ c * (C / c) := mul_le_mul_of_nonneg_left this hc.le
        _ = C := mul_div_cancel₀ C hc.ne'
  have h1 : ∀ y ∈ T, b * y ≤ B - a * sSup S := fun y hy => by
    have := key S hS a (B - b * y) ha fun x hx => by linarith [h x hx y hy]
    linarith
  linarith [key T hT b (B - a * sSup S) hb h1]

/-- **Theorem 4, core (`ρ ≤ 1/2`).** Let [`g` satisfy the supergradient inequalities of `Ψ` at
`ρ` toward `0` and `1`](hyp:hg0,hg1), and let the line of slope `r` through `(ρ, Ψ ρ)` lie
[below `Ψ` at `0`](hyp:hr0) and [above `Ψ` at `1`](hyp:hr1). If [`0 < ρ ≤ 1/2`](hyp:hρ0,hρ), then
[`|g − Δ| ≤ |r − Δ|`](goal) for `Δ = Ψ 1 − Ψ 0`. -/
theorem abs_sub_le_of_le_half {Ψ0 Ψρ Ψ1 g r ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hg0 : Ψ0 ≤ Ψρ - ρ * g) (hg1 : Ψ1 ≤ Ψρ + (1 - ρ) * g)
    (hr0 : Ψρ - ρ * r ≤ Ψ0) (hr1 : Ψ1 ≤ Ψρ + (1 - ρ) * r) :
    |g - (Ψ1 - Ψ0)| ≤ |r - (Ψ1 - Ψ0)| := by
  have hgr : g ≤ r := le_of_mul_le_mul_left (by linarith) hρ0
  -- `δ₋ = Ψρ − ρ g − Ψ0 ≤ ρ (r − g) ≤ (r − g)/2`, `δ₊ = Ψρ + (1 − ρ) g − Ψ1 ≥ 0`
  have hδ : Ψρ - ρ * g - Ψ0 ≤ (r - g) / 2 := by nlinarith
  have hΔ : 0 ≤ r - (Ψ1 - Ψ0) := by nlinarith
  rw [abs_of_nonneg hΔ, abs_le]
  constructor <;> nlinarith

/-- **Theorem 4, core (`ρ ≥ 1/2`).** The mirror of `abs_sub_le_of_le_half`: with
[the supergradient inequalities at `ρ`](hyp:hg0,hg1), the line of slope `r` [above `Ψ` at
`0`](hyp:hr0) and [below `Ψ` at `1`](hyp:hr1), and [`1/2 ≤ ρ < 1`](hyp:hρ,hρ1),
[`|g − Δ| ≤ |r − Δ|`](goal). -/
theorem abs_sub_le_of_half_le {Ψ0 Ψρ Ψ1 g r ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1)
    (hg0 : Ψ0 ≤ Ψρ - ρ * g) (hg1 : Ψ1 ≤ Ψρ + (1 - ρ) * g)
    (hr0 : Ψ0 ≤ Ψρ - ρ * r) (hr1 : Ψρ + (1 - ρ) * r ≤ Ψ1) :
    |g - (Ψ1 - Ψ0)| ≤ |r - (Ψ1 - Ψ0)| := by
  have hρ' : 0 < 1 - ρ := by linarith
  have hgr : r ≤ g := le_of_mul_le_mul_left (by linarith) hρ'
  have hδ : Ψρ + (1 - ρ) * g - Ψ1 ≤ (g - r) / 2 := by nlinarith
  have hΔ : r - (Ψ1 - Ψ0) ≤ 0 := by nlinarith
  rw [abs_of_nonpos hΔ, abs_le]
  constructor <;> nlinarith

/-- **Theorem 9, core.** With [the supergradient inequalities at `ρ`](hyp:hg0,hg1), the line of
slope `r` [above `Ψ` at `0`](hyp:hr0) and [below `Ψ` at `1`](hyp:hr1) (the `β ≤ 0` case), and
[`0 ≤ ρ < 1`](hyp:hρ0,hρ1), [`|(1 − 2ρ) r + 2ρ g − Δ| ≤ |r − Δ|`](goal). No `ρ < 1/2` is
needed. -/
theorem abs_spPlus_sub_le_of_lines {Ψ0 Ψρ Ψ1 g r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hg0 : Ψ0 ≤ Ψρ - ρ * g) (hg1 : Ψ1 ≤ Ψρ + (1 - ρ) * g)
    (hr0 : Ψ0 ≤ Ψρ - ρ * r) (hr1 : Ψρ + (1 - ρ) * r ≤ Ψ1) :
    |(1 - 2 * ρ) * r + 2 * ρ * g - (Ψ1 - Ψ0)| ≤ |r - (Ψ1 - Ψ0)| := by
  have hρ' : 0 < 1 - ρ := by linarith
  have hgr : r ≤ g := le_of_mul_le_mul_left (by linarith) hρ'
  have hΔ : r - (Ψ1 - Ψ0) ≤ 0 := by nlinarith
  rw [abs_of_nonpos hΔ, abs_le]
  constructor <;> nlinarith

/-- **Mirrored Theorem 9, core.** With [the supergradient inequalities at `ρ`](hyp:hg0,hg1), the
line of slope `r` [below `Ψ` at `0`](hyp:hr0) and [above `Ψ` at `1`](hyp:hr1) (the `β ≥ 0` case),
and [`0 < ρ ≤ 1`](hyp:hρ0,hρ1), [`|(2ρ − 1) r + 2(1 − ρ) g − Δ| ≤ |r − Δ|`](goal). -/
theorem abs_spPlus'_sub_le_of_lines {Ψ0 Ψρ Ψ1 g r ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hg0 : Ψ0 ≤ Ψρ - ρ * g) (hg1 : Ψ1 ≤ Ψρ + (1 - ρ) * g)
    (hr0 : Ψρ - ρ * r ≤ Ψ0) (hr1 : Ψ1 ≤ Ψρ + (1 - ρ) * r) :
    |(2 * ρ - 1) * r + 2 * (1 - ρ) * g - (Ψ1 - Ψ0)| ≤ |r - (Ψ1 - Ψ0)| := by
  have hgr : g ≤ r := le_of_mul_le_mul_left (by linarith) hρ0
  have hΔ : 0 ≤ r - (Ψ1 - Ψ0) := by nlinarith
  rw [abs_of_nonneg hΔ, abs_le]
  constructor <;> nlinarith

/-- **Theorem 10, core.** Let `g₀`, `g` and `g₁` satisfy the supergradient inequalities of `Ψ`
[at `0`](hyp:h0ρ,h01), [at `1`](hyp:h10,h1ρ) and [at `ρ`](hyp:hρ0,hρ1), with
[`0 < ρ < 1`](hyp:hρ). Then [`g₁ ≤ g ≤ g₀`, `g₁ ≤ Δ ≤ g₀` and `|g − Δ| ≤ g₀ − g₁`](goal). -/
theorem abs_sub_le_of_supergradients {Ψ0 Ψρ Ψ1 g₀ g g₁ ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h0ρ : Ψρ ≤ Ψ0 + ρ * g₀) (h01 : Ψ1 ≤ Ψ0 + g₀)
    (h10 : Ψ0 ≤ Ψ1 - g₁) (h1ρ : Ψρ ≤ Ψ1 - (1 - ρ) * g₁)
    (hρ0 : Ψ0 ≤ Ψρ - ρ * g) (hρ1 : Ψ1 ≤ Ψρ + (1 - ρ) * g) :
    (g₁ ≤ g ∧ g ≤ g₀) ∧ (g₁ ≤ Ψ1 - Ψ0 ∧ Ψ1 - Ψ0 ≤ g₀) ∧ |g - (Ψ1 - Ψ0)| ≤ g₀ - g₁ := by
  obtain ⟨h0, h1⟩ := hρ
  have hgg0 : g ≤ g₀ := le_of_mul_le_mul_left (by linarith) h0
  have hgg1 : g₁ ≤ g := le_of_mul_le_mul_left (by linarith) (sub_pos.2 h1)
  refine ⟨⟨hgg1, hgg0⟩, ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### The market and its value function -/

/-- A matching market in path form: [types `I`, paths `P` and resources `R`](goal), with
`ty p` the type path `p` serves, resource use `A r p ≥ 0`, capacities `c r ≥ 0` and path values
`ν p`. -/
structure Market (I P R : Type*) where
  /-- The demand type served by each path. -/
  ty : P → I
  /-- Use of resource `r` per unit of flow on path `p`. -/
  A : R → P → ℝ
  /-- Resource capacities. -/
  c : R → ℝ
  /-- Value per unit of flow on each path. -/
  ν : P → ℝ
  A_nonneg : ∀ r p, 0 ≤ A r p
  c_nonneg : ∀ r, 0 ≤ c r

namespace Market

variable {I P R : Type*} [Fintype I] [Fintype P] [Fintype R] [DecidableEq I]
variable (M : Market I P R)

/-- [The flow of type `i`](goal), `∑_{ty p = i} y p`. -/
def typeSum (y : P → ℝ) (i : I) : ℝ := ∑ p ∈ univ.filter (fun p => M.ty p = i), y p

/-- [The value earned on type `i`](goal), `∑_{ty p = i} ν p y p`. -/
def typeValue (y : P → ℝ) (i : I) : ℝ :=
  ∑ p ∈ univ.filter (fun p => M.ty p = i), M.ν p * y p

/-- [The load on resource `r`](goal), `∑_p A r p y p`. -/
def load (y : P → ℝ) (r : R) : ℝ := ∑ p, M.A r p * y p

/-- [The value of a flow](goal), `∑_p ν p y p`. -/
def value (y : P → ℝ) : ℝ := ∑ p, M.ν p * y p

/-- [`y` is feasible at demand `d`](goal): nonnegative, within demand, within capacity. -/
structure Feasible (d : I → ℝ) (y : P → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ y p
  demand : ∀ i, M.typeSum y i ≤ d i
  capacity : ∀ r, M.load y r ≤ M.c r

/-- [The values of feasible flows at demand `d`](goal). -/
def values (d : I → ℝ) : Set ℝ := {v | ∃ y, M.Feasible d y ∧ M.value y = v}

/-- [The value function](goal) `Φ(d)`, the supremum of LP (2) in path form. -/
noncomputable def phi (d : I → ℝ) : ℝ := sSup (M.values d)

/-- [`y` is an optimal primal solution at `d`](goal). -/
def IsOptimal (d : I → ℝ) (y : P → ℝ) : Prop := M.Feasible d y ∧ M.value y = M.phi d

/-- [`(a, b)` is feasible for the dual (5) in path form](goal). -/
structure DualFeasible (a : I → ℝ) (b : R → ℝ) : Prop where
  a_nonneg : ∀ i, 0 ≤ a i
  b_nonneg : ∀ r, 0 ≤ b r
  cover : ∀ p, M.ν p ≤ a (M.ty p) + ∑ r, M.A r p * b r

/-- [`(a, b)` is an optimal dual solution at `d`](goal): dual feasible with dual value `Φ(d)`. -/
def IsOptimalDual (d : I → ℝ) (a : I → ℝ) (b : R → ℝ) : Prop :=
  M.DualFeasible a b ∧ a ⬝ᵥ d + b ⬝ᵥ M.c = M.phi d

variable {M}

omit [Fintype I] [Fintype R] in
/-- A feasible flow [puts at most `d (ty p)` on path `p`](goal). -/
theorem Feasible.le_demand {d : I → ℝ} {y : P → ℝ} (h : M.Feasible d y) (p : P) :
    y p ≤ d (M.ty p) :=
  le_trans (Finset.single_le_sum (f := y) (fun q _ => h.nonneg q) (by simp)) (h.demand (M.ty p))

omit [Fintype I] [Fintype R] in
/-- [Feasibility is monotone in demand](goal). -/
theorem Feasible.mono {d d' : I → ℝ} {y : P → ℝ} (h : M.Feasible d y) (hd : d ≤ d') :
    M.Feasible d' y :=
  ⟨h.nonneg, fun i => (h.demand i).trans (hd i), h.capacity⟩

omit [Fintype I] [Fintype R] in
/-- [A convex combination of feasible flows is feasible at the combined demand](goal). -/
theorem Feasible.mix {d₁ d₂ : I → ℝ} {y₁ y₂ : P → ℝ} (h₁ : M.Feasible d₁ y₁)
    (h₂ : M.Feasible d₂ y₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    M.Feasible (a • d₁ + b • d₂) (a • y₁ + b • y₂) where
  nonneg p := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.nonneg p)) (mul_nonneg hb (h₂.nonneg p))
  demand i := by
    have e : M.typeSum (a • y₁ + b • y₂) i = a * M.typeSum y₁ i + b * M.typeSum y₂ i := by
      simp [typeSum, Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.demand i) ha)
      (mul_le_mul_of_nonneg_left (h₂.demand i) hb)
  capacity r := by
    have e : M.load (a • y₁ + b • y₂) r = a * M.load y₁ r + b * M.load y₂ r := by
      simp [load, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (h₁.capacity r) ha
    have h2 := mul_le_mul_of_nonneg_left (h₂.capacity r) hb
    calc _ ≤ a * M.c r + b * M.c r := add_le_add h1 h2
      _ = M.c r := by rw [← add_mul, hab, one_mul]

omit [Fintype I] [Fintype R] [DecidableEq I] in
/-- [The value is linear](goal). -/
theorem value_mix (y₁ y₂ : P → ℝ) (a b : ℝ) :
    M.value (a • y₁ + b • y₂) = a * M.value y₁ + b * M.value y₂ := by
  simp [value, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_left_comm]

omit [Fintype I] [Fintype R] in
/-- [The zero flow is feasible](goal) at [any nonnegative demand](hyp:hd). -/
theorem feasible_zero {d : I → ℝ} (hd : 0 ≤ d) : M.Feasible d 0 :=
  ⟨fun _ => le_rfl, fun i => by simpa [typeSum] using hd i,
    fun r => by simpa [load] using M.c_nonneg r⟩

omit [Fintype I] [Fintype R] in
/-- [The feasible values are bounded above](goal) by `∑_p |ν p| |d (ty p)|`, at any demand. -/
theorem bddAbove_values (d : I → ℝ) : BddAbove (M.values d) := by
  refine ⟨∑ p, |M.ν p| * |d (M.ty p)|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine Finset.sum_le_sum fun p _ => ?_
  calc M.ν p * y p ≤ |M.ν p| * y p := mul_le_mul_of_nonneg_right (le_abs_self _) (hy.nonneg p)
    _ ≤ |M.ν p| * |d (M.ty p)| :=
      mul_le_mul_of_nonneg_left ((hy.le_demand p).trans (le_abs_self _)) (abs_nonneg _)

omit [Fintype I] [Fintype R] in
/-- [The feasible values are nonempty](goal) at [nonnegative demand](hyp:hd). -/
theorem values_nonempty {d : I → ℝ} (hd : 0 ≤ d) : (M.values d).Nonempty :=
  ⟨_, 0, feasible_zero hd, rfl⟩

omit [Fintype I] [Fintype R] in
/-- [A feasible flow's value is at most `Φ(d)`](goal). -/
theorem value_le_phi {d : I → ℝ} {y : P → ℝ} (hy : M.Feasible d y) : M.value y ≤ M.phi d :=
  le_csSup (M.bddAbove_values d) ⟨y, hy, rfl⟩

omit [Fintype I] [Fintype R] in
/-- [`Φ(d) ≤ B`](goal) if [every feasible flow at `d` is worth at most `B`](hyp:h), for
[nonnegative `d`](hyp:hd). -/
theorem phi_le_of {d : I → ℝ} (hd : 0 ≤ d) {B : ℝ} (h : ∀ y, M.Feasible d y → M.value y ≤ B) :
    M.phi d ≤ B :=
  csSup_le (values_nonempty hd) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

omit [Fintype I] [Fintype R] in
/-- [`0 ≤ Φ(d)`](goal) for [`d ≥ 0`](hyp:hd). -/
theorem phi_nonneg {d : I → ℝ} (hd : 0 ≤ d) : 0 ≤ M.phi d := by
  simpa [value] using M.value_le_phi (feasible_zero hd)

omit [Fintype I] [Fintype R] in
/-- **`Φ` is monotone** (a fact beside Proposition 1, which does not state it).
For [`0 ≤ d`](hyp:hd) and [`d ≤ d'`](hyp:hdd'), [`Φ(d) ≤ Φ(d')`](goal). -/
theorem phi_mono {d d' : I → ℝ} (hd : 0 ≤ d) (hdd' : d ≤ d') : M.phi d ≤ M.phi d' :=
  phi_le_of hd fun _ hy => value_le_phi (hy.mono hdd')

omit [Fintype I] [Fintype R] in
/-- **`Φ` is concave along segments.** For [`d₁, d₂ ≥ 0`](hyp:hd₁,hd₂) and
[weights `a, b ≥ 0` with `a + b = 1`](hyp:ha,hb,hab),
[`a Φ(d₁) + b Φ(d₂) ≤ Φ(a d₁ + b d₂)`](goal). -/
theorem phi_mix {d₁ d₂ : I → ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * M.phi d₁ + b * M.phi d₂ ≤ M.phi (a • d₁ + b • d₂) :=
  mul_csSup_add_le (values_nonempty hd₁) (values_nonempty hd₂) ha hb (by
    rintro _ ⟨y₁, h₁, rfl⟩ _ ⟨y₂, h₂, rfl⟩
    rw [← value_mix]
    exact value_le_phi (h₁.mix h₂ ha hb hab))

omit [Fintype I] [Fintype R] in
/-- **Proposition 1 (concavity).** [`Φ` is concave on the nonnegative orthant](goal). -/
theorem phi_concaveOn : ConcaveOn ℝ (Ici (0 : I → ℝ)) M.phi :=
  ⟨convex_Ici 0, fun _ hx _ hy _ _ ha hb hab => by
    simpa only [smul_eq_mul] using phi_mix hx hy ha hb hab⟩

/-! ### Weak duality and the supergradient -/

omit [Fintype R] in
/-- [Summing over types regroups a sum over paths](goal): `∑_i ∑_{ty p = i} f p = ∑_p f p`. -/
theorem sum_fiber (f : P → ℝ) :
    ∑ i, ∑ p ∈ univ.filter (fun p => M.ty p = i), f p = ∑ p, f p :=
  Finset.sum_fiberwise univ M.ty f

/-- **Weak duality.** For [a feasible flow](hyp:hy) and [a dual-feasible pair](hyp:hab),
[`∑ ν y ≤ a ⬝ d + b ⬝ c`](goal). -/
theorem value_le_dualValue {d : I → ℝ} {y : P → ℝ} {a : I → ℝ} {b : R → ℝ}
    (hy : M.Feasible d y) (hab : M.DualFeasible a b) : M.value y ≤ a ⬝ᵥ d + b ⬝ᵥ M.c := by
  have h1 : M.value y ≤ ∑ p, (a (M.ty p) + ∑ r, M.A r p * b r) * y p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hab.cover p) (hy.nonneg p)
  have h2 : ∑ p, a (M.ty p) * y p = ∑ i, a i * M.typeSum y i := by
    rw [← M.sum_fiber (fun p => a (M.ty p) * y p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [typeSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  have h3 : ∑ p, (∑ r, M.A r p * b r) * y p = ∑ r, b r * M.load y r := by
    simp only [load, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring
  have h4 : ∑ i, a i * M.typeSum y i ≤ a ⬝ᵥ d :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy.demand i) (hab.a_nonneg i)
  have h5 : ∑ r, b r * M.load y r ≤ b ⬝ᵥ M.c :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hy.capacity r) (hab.b_nonneg r)
  have e : ∑ p, (a (M.ty p) + ∑ r, M.A r p * b r) * y p =
      ∑ p, a (M.ty p) * y p + ∑ p, (∑ r, M.A r p * b r) * y p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => add_mul _ _ _
  linarith

/-- **Weak duality for `Φ`.** At [nonnegative demand](hyp:hd), for [a dual-feasible
pair](hyp:hab), [`Φ(d) ≤ a ⬝ d + b ⬝ c`](goal). -/
theorem phi_le_dualValue {d : I → ℝ} (hd : 0 ≤ d) {a : I → ℝ} {b : R → ℝ}
    (hab : M.DualFeasible a b) : M.phi d ≤ a ⬝ᵥ d + b ⬝ᵥ M.c :=
  phi_le_of hd fun _ hy => value_le_dualValue hy hab

/-- **An optimal dual gives a supergradient.** If [`(a, b)` is an optimal dual at `d`](hyp:h),
then [`Φ(d') ≤ Φ(d) + a ⬝ (d' − d)`](goal) for [every `d' ≥ 0`](hyp:hd'). -/
theorem phi_le_add_dual {d d' : I → ℝ} {a : I → ℝ} {b : R → ℝ} (h : M.IsOptimalDual d a b)
    (hd' : 0 ≤ d') : M.phi d' ≤ M.phi d + a ⬝ᵥ (d' - d) := by
  have := phi_le_dualValue hd' h.1
  rw [dotProduct_sub, ← h.2]
  linarith

/-! ### The partial-treatment value function -/

variable (M)

/-- [The partial-treatment value function](goal) `Ψ(η) = Φ(λ + ηβ)` (Definition 3). -/
noncomputable def psi (lam β : I → ℝ) (η : ℝ) : ℝ := M.phi (lam + η • β)

/-- [The global treatment effect](goal) `Δ = Ψ(1) − Ψ(0)` (Corollary 1). -/
noncomputable def delta (lam β : I → ℝ) : ℝ := M.psi lam β 1 - M.psi lam β 0

/-- [The average value per unit of type `i`](goal) `v̄ᵢ = (∑_{ty p = i} ν p y p)/dᵢ` (10). -/
noncomputable def vbar (d : I → ℝ) (y : P → ℝ) (i : I) : ℝ := M.typeValue y i / d i

/-- [The fluid RCT estimator](goal) `Δ̂_RCT = v̄ ⬝ β` at the experiment state `λ + ρβ`
with primal `y` (Proposition 2). -/
noncomputable def rct (lam β : I → ℝ) (ρ : ℝ) (y : P → ℝ) : ℝ := M.vbar (lam + ρ • β) y ⬝ᵥ β

variable {M}

/-- [The fluid shadow-price estimator](goal) `Δ̂_SP = a ⬝ β` for demand prices `a`
(Proposition 5). -/
def sp (a β : I → ℝ) : ℝ := a ⬝ᵥ β

/-- [The SP+ estimator](goal) `(1 − 2ρ) Δ̂_RCT + 2ρ Δ̂_SP` (Definition 7). -/
def spPlus (ρ r g : ℝ) : ℝ := (1 - 2 * ρ) * r + 2 * ρ * g

/-- [The mirrored SP+ estimator](goal) `(2ρ − 1) Δ̂_RCT + 2(1 − ρ) Δ̂_SP` (§6.4). -/
def spPlus' (ρ r g : ℝ) : ℝ := (2 * ρ - 1) * r + 2 * (1 - ρ) * g

variable {lam β : I → ℝ}

omit [Fintype I] [DecidableEq I] in
/-- For [`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ) and [`η ∈ [0, 1]`](hyp:hη),
[`λ + ηβ ≥ 0`](goal). -/
theorem nonneg_of_mem_Icc (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) {η : ℝ}
    (hη : η ∈ Icc (0 : ℝ) 1) : 0 ≤ lam + η • β := by
  intro i
  have h1 := hlam i
  have h2 := hlamβ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hη.2) h1, mul_nonneg hη.1 h2]

omit [Fintype I] [Fintype R] in
/-- **Proposition 1 for `Ψ`.** For [`λ ≥ 0`](hyp:hlam) and [`λ + β ≥ 0`](hyp:hlamβ),
[`Ψ` is concave on `[0, 1]`](goal). -/
theorem psi_concaveOn (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) :
    ConcaveOn ℝ (Icc 0 1) (M.psi lam β) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have e : lam + (a • x + b • y) • β = a • (lam + x • β) + b • (lam + y • β) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-lam i) * hab
  simp only [psi, smul_eq_mul] at e ⊢
  rw [e]
  exact phi_mix (nonneg_of_mem_Icc hlam hlamβ hx) (nonneg_of_mem_Icc hlam hlamβ hy) ha hb hab

/-- **The shadow price is a supergradient of `Ψ`.** If [`(a, b)` is an optimal dual at
`λ + ηβ`](hyp:h), then [`Ψ(η') ≤ Ψ(η) + (η' − η) a ⬝ β`](goal) for every [`η'` with
`λ + η'β ≥ 0`](hyp:hη'). -/
theorem psi_le_add_sp {η η' : ℝ} {a : I → ℝ} {b : R → ℝ}
    (h : M.IsOptimalDual (lam + η • β) a b) (hη' : 0 ≤ lam + η' • β) :
    M.psi lam β η' ≤ M.psi lam β η + (η' - η) * sp a β := by
  have := phi_le_add_dual h hη'
  have e : lam + η' • β - (lam + η • β) = (η' - η) • β := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, dotProduct_smul, smul_eq_mul] at this
  simpa [psi, sp] using this

/-- **Proposition 6 / Theorem 8.** If [`a^η` is an optimal dual at `λ + ηβ` for every
`η ∈ [0, 1]`](hyp:h), with [`λ ≥ 0`](hyp:hlam) and [`λ + β ≥ 0`](hyp:hlamβ), then
[`Δ = ∫₀¹ a^η ⬝ β dη`](goal): the fluid SP estimate `a^ρ ⬝ β`, averaged over `ρ` uniform on
`[0, 1]`, is `Δ`. No differentiability, sign
consistency or uniqueness is assumed. -/
theorem delta_eq_integral_sp (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) {a : ℝ → I → ℝ}
    {b : ℝ → R → ℝ} (h : ∀ η ∈ Icc (0 : ℝ) 1, M.IsOptimalDual (lam + η • β) (a η) (b η)) :
    M.delta lam β = ∫ η in (0 : ℝ)..1, sp (a η) β :=
  sub_eq_integral_of_supergradient (M.psi lam β) (fun η => sp (a η) β)
    fun _ hx _ hy => psi_le_add_sp (h _ hx) (nonneg_of_mem_Icc hlam hlamβ hy)

/-- **The SP estimate falls with the treated share.** Under the hypotheses of
`delta_eq_integral_sp` ([`h`](hyp:h), [`hlam`](hyp:hlam), [`hlamβ`](hyp:hlamβ)),
[`η ↦ a^η ⬝ β` is antitone on `[0, 1]`](goal). -/
theorem sp_antitoneOn (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) {a : ℝ → I → ℝ}
    {b : ℝ → R → ℝ} (h : ∀ η ∈ Icc (0 : ℝ) 1, M.IsOptimalDual (lam + η • β) (a η) (b η)) :
    AntitoneOn (fun η => sp (a η) β) (Icc 0 1) :=
  antitoneOn_of_supergradient (M.psi lam β) _
    fun _ hx _ hy => psi_le_add_sp (h _ hx) (nonneg_of_mem_Icc hlam hlamβ hy)

/-! ### Proposition 2 and Theorem 2: the RCT estimator -/

omit [Fintype R] in
/-- [The type values add up to the value](goal). -/
theorem sum_typeValue (y : P → ℝ) : ∑ i, M.typeValue y i = M.value y :=
  M.sum_fiber (fun p => M.ν p * y p)

omit [Fintype R] in
/-- [`v̄ ⬝ d = ∑ ν y`](goal) for [nonzero `d`](hyp:hd). -/
theorem vbar_dot_self {d : I → ℝ} (hd : ∀ i, d i ≠ 0) (y : P → ℝ) :
    M.vbar d y ⬝ᵥ d = M.value y := by
  rw [← sum_typeValue]
  exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (hd i)

omit [Fintype R] in
/-- **Step 1 of Theorem 2 (scale-down).** Let [`y` be feasible at `d`](hyp:hy) with
[`d > 0`](hyp:hd). For [`0 ≤ d' ≤ d`](hyp:hd'0,hd'), scaling each type's flow by `d'ᵢ/dᵢ` is
feasible at `d'`, so [`v̄ ⬝ d' ≤ Φ(d')`](goal). -/
theorem vbar_dot_le_phi {d d' : I → ℝ} {y : P → ℝ} (hy : M.Feasible d y) (hd : ∀ i, 0 < d i)
    (hd'0 : 0 ≤ d') (hd' : d' ≤ d) : M.vbar d y ⬝ᵥ d' ≤ M.phi d' := by
  have hs0 : ∀ i, 0 ≤ d' i / d i := fun i => div_nonneg (hd'0 i) (hd i).le
  have hs1 : ∀ i, d' i / d i ≤ 1 := fun i => (div_le_one (hd i)).2 (hd' i)
  have hfib : ∀ (f : P → ℝ) (i : I),
      ∑ p ∈ univ.filter (fun p => M.ty p = i), d' (M.ty p) / d (M.ty p) * f p =
        d' i / d i * ∑ p ∈ univ.filter (fun p => M.ty p = i), f p := by
    intro f i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  have hz : M.Feasible d' (fun p => d' (M.ty p) / d (M.ty p) * y p) := by
    refine ⟨fun p => mul_nonneg (hs0 _) (hy.nonneg p), fun i => ?_, fun r => ?_⟩
    · rw [typeSum, hfib y i]
      calc d' i / d i * M.typeSum y i ≤ d' i / d i * d i :=
            mul_le_mul_of_nonneg_left (hy.demand i) (hs0 i)
        _ = d' i := div_mul_cancel₀ _ (hd i).ne'
    · refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hy.capacity r)
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hy.nonneg p) (hs1 _))
        (M.A_nonneg r p)
  have hv : M.value (fun p => d' (M.ty p) / d (M.ty p) * y p) = M.vbar d y ⬝ᵥ d' := by
    rw [← sum_typeValue]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hfib (fun p => M.ν p * y p) i
    simp only [typeValue, vbar] at this ⊢
    rw [show ∑ p ∈ univ.filter (fun p => M.ty p = i), M.ν p * (d' (M.ty p) / d (M.ty p) * y p) =
        ∑ p ∈ univ.filter (fun p => M.ty p = i), d' (M.ty p) / d (M.ty p) * (M.ν p * y p) from
      Finset.sum_congr rfl fun p _ => by ring, this]
    ring
  rw [← hv]
  exact value_le_phi hz

variable {ρ : ℝ} {y : P → ℝ}

omit [Fintype R] in
/-- **Proposition 2 (value at the experiment state).** For [an optimal `y` at
`λ + ρβ`](hyp:hy) with [positive demand there](hyp:hpos),
[`Ψ(ρ) = v̄ ⬝ λ + ρ Δ̂_RCT`](goal), i.e. `Ψ(ρ) = v̄ ⬝ (λ + ρβ)`. -/
theorem psi_rho_eq (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.psi lam β ρ = M.vbar (lam + ρ • β) y ⬝ᵥ lam + ρ * M.rct lam β ρ y := by
  have := vbar_dot_self (M := M) (fun i => (hpos i).ne') y
  rw [hy.2, dotProduct_add, dotProduct_smul, smul_eq_mul] at this
  rw [psi, ← this, rct]

omit [Fintype R] in
/-- **Step 1 of Theorem 2, `β ≥ 0`.** The RCT line [underestimates global control](goal):
`Ψ(ρ) − ρ Δ̂_RCT = v̄ ⬝ λ ≤ Ψ(0)`, for [`λ ≥ 0`](hyp:hlam), [`β ≥ 0`](hyp:hβ),
[`ρ ≥ 0`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand there](hyp:hpos). -/
theorem psi_rho_sub_le_psi_zero (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.psi lam β ρ - ρ * M.rct lam β ρ y ≤ M.psi lam β 0 := by
  rw [psi_rho_eq hy hpos]
  have hle : lam ≤ lam + ρ • β := fun i => by
    simpa using mul_nonneg hρ (hβ i)
  have := vbar_dot_le_phi hy.1 hpos hlam hle
  simpa [psi] using this

omit [Fintype R] in
/-- **Step 1 of Theorem 2, `β ≤ 0`.** The RCT line [underestimates global treatment](goal):
`Ψ(ρ) + (1 − ρ) Δ̂_RCT = v̄ ⬝ (λ + β) ≤ Ψ(1)`, for [`λ + β ≥ 0`](hyp:hlamβ),
[`β ≤ 0`](hyp:hβ), [`ρ ≤ 1`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand
there](hyp:hpos). -/
theorem psi_rho_add_le_psi_one (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0) (hρ : ρ ≤ 1)
    (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.psi lam β ρ + (1 - ρ) * M.rct lam β ρ y ≤ M.psi lam β 1 := by
  rw [psi_rho_eq hy hpos]
  have hle : lam + β ≤ lam + ρ • β := fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hβ i, mul_nonneg (sub_nonneg.2 hρ) (neg_nonneg.2 (hβ i))]
  have := vbar_dot_le_phi hy.1 hpos hlamβ hle
  rw [dotProduct_add] at this
  simp only [psi, one_smul, rct]
  linarith

/-- The concavity step on reals: if [`ρ Ψ₁ + (1 − ρ) Ψ₀ ≤ Ψ_ρ`](hyp:hc),
[`Ψ_ρ − ρ r ≤ Ψ₀`](hyp:h0) and [`0 < ρ ≤ 1`](hyp:hρ0,hρ1), then
[`Ψ₁ ≤ Ψ_ρ + (1 − ρ) r`](goal). -/
theorem le_line_one {Ψ0 Ψρ Ψ1 r ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc : ρ * Ψ1 + (1 - ρ) * Ψ0 ≤ Ψρ) (h0 : Ψρ - ρ * r ≤ Ψ0) : Ψ1 ≤ Ψρ + (1 - ρ) * r := by
  refine le_of_mul_le_mul_left ?_ hρ0
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hρ1)]

/-- The mirrored concavity step: if [`ρ Ψ₁ + (1 − ρ) Ψ₀ ≤ Ψ_ρ`](hyp:hc),
[`Ψ_ρ + (1 − ρ) r ≤ Ψ₁`](hyp:h1) and [`0 ≤ ρ < 1`](hyp:hρ0,hρ1), then
[`Ψ₀ ≤ Ψ_ρ − ρ r`](goal). -/
theorem le_line_zero {Ψ0 Ψρ Ψ1 r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : ρ * Ψ1 + (1 - ρ) * Ψ0 ≤ Ψρ) (h1 : Ψρ + (1 - ρ) * r ≤ Ψ1) : Ψ0 ≤ Ψρ - ρ * r := by
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hρ1)
  nlinarith [mul_le_mul_of_nonneg_left h1 hρ0]

omit [Fintype I] [Fintype R] in
/-- The concavity inequality `ρ Ψ(1) + (1 − ρ) Ψ(0) ≤ Ψ(ρ)`, for [`λ ≥ 0`](hyp:hlam),
[`λ + β ≥ 0`](hyp:hlamβ) and [`ρ ∈ [0, 1]`](hyp:hρ) ([goal](goal)). -/
theorem psi_concave_at (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ρ * M.psi lam β 1 + (1 - ρ) * M.psi lam β 0 ≤ M.psi lam β ρ := by
  have := (psi_concaveOn (M := M) hlam hlamβ).2 (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hρ.1 (sub_nonneg.2 hρ.2) (by ring)
  simpa using this

omit [Fintype R] in
/-- **Step 2 of Theorem 2, `β ≥ 0`.** The RCT line [overestimates global treatment](goal):
`Ψ(1) ≤ Ψ(ρ) + (1 − ρ) Δ̂_RCT = v̄ ⬝ (λ + β)`, for [`λ ≥ 0`](hyp:hlam), [`β ≥ 0`](hyp:hβ),
[`ρ ∈ (0, 1)`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand there](hyp:hpos). -/
theorem psi_one_le_of_nonneg (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.psi lam β 1 ≤ M.psi lam β ρ + (1 - ρ) * M.rct lam β ρ y :=
  le_line_one hρ.1 hρ.2.le
    (psi_concave_at hlam (add_nonneg hlam hβ) ⟨hρ.1.le, hρ.2.le⟩)
    (psi_rho_sub_le_psi_zero hlam hβ hρ.1.le hy hpos)

omit [Fintype R] in
/-- **Step 2 of Theorem 2, `β ≤ 0`.** The RCT line [overestimates global control](goal):
`Ψ(0) ≤ Ψ(ρ) − ρ Δ̂_RCT = v̄ ⬝ λ`, for [`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ),
[`β ≤ 0`](hyp:hβ), [`ρ ∈ (0, 1)`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand
there](hyp:hpos). -/
theorem psi_zero_le_of_nonpos (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.psi lam β 0 ≤ M.psi lam β ρ - ρ * M.rct lam β ρ y :=
  le_line_zero hρ.1.le hρ.2 (psi_concave_at hlam hlamβ ⟨hρ.1.le, hρ.2.le⟩)
    (psi_rho_add_le_psi_one hlamβ hβ hρ.2.le hy hpos)

omit [Fintype R] in
/-- **Theorem 2, `β ≥ 0`.** For [`λ ≥ 0`](hyp:hlam), [`β ≥ 0`](hyp:hβ), [`ρ ∈ (0, 1)`](hyp:hρ),
[`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand there](hyp:hpos),
[`0 ≤ Δ ≤ Δ̂_RCT`](goal). -/
theorem delta_mem_of_nonneg (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    0 ≤ M.delta lam β ∧ M.delta lam β ≤ M.rct lam β ρ y := by
  have h0 := psi_rho_sub_le_psi_zero hlam hβ hρ.1.le hy hpos
  have h1 := psi_one_le_of_nonneg hlam hβ hρ hy hpos
  refine ⟨sub_nonneg.2 ?_, by unfold delta; linarith⟩
  simp only [psi, one_smul, zero_smul, add_zero]
  exact phi_mono hlam fun i => by simpa using hβ i

omit [Fintype R] in
/-- **Theorem 2, `β ≤ 0`.** For [`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ), [`β ≤ 0`](hyp:hβ),
[`ρ ∈ (0, 1)`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and [positive demand there](hyp:hpos),
[`Δ̂_RCT ≤ Δ ≤ 0`](goal). -/
theorem delta_mem_of_nonpos (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) :
    M.rct lam β ρ y ≤ M.delta lam β ∧ M.delta lam β ≤ 0 := by
  have h1 := psi_rho_add_le_psi_one hlamβ hβ hρ.2.le hy hpos
  have h0 := psi_zero_le_of_nonpos hlam hlamβ hβ hρ hy hpos
  refine ⟨by unfold delta; linarith, sub_nonpos.2 ?_⟩
  simp only [psi, one_smul, zero_smul, add_zero]
  exact phi_mono hlamβ fun i => by simpa using hβ i

omit [Fintype R] in
/-- **Theorem 2.** Under [sign consistency](hyp:hsign) (Assumption 3), with [`λ ≥ 0`](hyp:hlam),
[`λ + β ≥ 0`](hyp:hlamβ), [`ρ ∈ (0, 1)`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy) and
[positive demand there](hyp:hpos), [`|Δ| ≤ |Δ̂_RCT|`](goal). -/
theorem abs_delta_le_abs_rct (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hsign : 0 ≤ β ∨ β ≤ 0)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) : |M.delta lam β| ≤ |M.rct lam β ρ y| := by
  rcases hsign with hβ | hβ
  · obtain ⟨h0, h1⟩ := delta_mem_of_nonneg hlam hβ hρ hy hpos
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact h1
  · obtain ⟨h0, h1⟩ := delta_mem_of_nonpos hlam hlamβ hβ hρ hy hpos
    rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]
    linarith

/-! ### Theorem 4: the SP estimator in a symmetric experiment -/

variable {a : I → ℝ} {b : R → ℝ}

/-- The supergradient inequalities of the experiment-state dual toward `0` and `1`
([goal](goal)), for [`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ) and [`(a, b)` optimal dual at
`λ + ρβ`](hyp:hab). -/
theorem sp_supergradient (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β)
    (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    M.psi lam β 0 ≤ M.psi lam β ρ - ρ * sp a β ∧
      M.psi lam β 1 ≤ M.psi lam β ρ + (1 - ρ) * sp a β := by
  have h0 := psi_le_add_sp hab (nonneg_of_mem_Icc (η := 0) hlam hlamβ (by simp))
  have h1 := psi_le_add_sp hab (nonneg_of_mem_Icc (η := 1) hlam hlamβ (by simp))
  constructor <;> linarith

/-- **Theorem 4 for `β ≥ 0` and `ρ ≤ 1/2`** (§6.4). With [`λ ≥ 0`](hyp:hlam), [`β ≥ 0`](hyp:hβ),
[`ρ ∈ (0, 1/2]`](hyp:hρ), [`y` optimal at `λ + ρβ`](hyp:hy), [positive demand there](hyp:hpos)
and [`(a, b)` optimal dual there](hyp:hab), [`|Δ̂_SP − Δ| ≤ |Δ̂_RCT − Δ|`](goal). -/
theorem bias_sp_le_bias_rct_of_nonneg (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    (hρ : ρ ∈ Ioc (0 : ℝ) (1 / 2)) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    |sp a β - M.delta lam β| ≤ |M.rct lam β ρ y - M.delta lam β| := by
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  obtain ⟨hg0, hg1⟩ := sp_supergradient hlam (add_nonneg hlam hβ) hab
  exact abs_sub_le_of_le_half hρ.1 hρ.2 hg0 hg1
    (psi_rho_sub_le_psi_zero hlam hβ hρ.1.le hy hpos)
    (psi_one_le_of_nonneg hlam hβ hρ' hy hpos)

/-- **Theorem 4 for `β ≤ 0` and `ρ ≥ 1/2`.** With [`λ ≥ 0`](hyp:hlam),
[`λ + β ≥ 0`](hyp:hlamβ), [`β ≤ 0`](hyp:hβ), [`ρ ∈ [1/2, 1)`](hyp:hρ), [`y` optimal at
`λ + ρβ`](hyp:hy), [positive demand there](hyp:hpos) and [`(a, b)` optimal dual
there](hyp:hab), [`|Δ̂_SP − Δ| ≤ |Δ̂_RCT − Δ|`](goal). -/
theorem bias_sp_le_bias_rct_of_nonpos (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0)
    (hρ : ρ ∈ Ico (1 / 2 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    |sp a β - M.delta lam β| ≤ |M.rct lam β ρ y - M.delta lam β| := by
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨hg0, hg1⟩ := sp_supergradient hlam hlamβ hab
  exact abs_sub_le_of_half_le hρ.1 hρ.2 hg0 hg1
    (psi_zero_le_of_nonpos hlam hlamβ hβ hρ' hy hpos)
    (psi_rho_add_le_psi_one hlamβ hβ hρ.2.le hy hpos)

/-- **Theorem 4.** In a symmetric experiment (`ρ = 1/2`) with [sign-consistent `β`](hyp:hsign),
[`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ), [`y` optimal at `λ + β/2`](hyp:hy),
[positive demand there](hyp:hpos) and [`(a, b)` optimal dual there](hyp:hab),
[`Bias_SP ≤ Bias_RCT`](goal). -/
theorem bias_sp_le_bias_rct (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hsign : 0 ≤ β ∨ β ≤ 0)
    (hy : M.IsOptimal (lam + (1 / 2 : ℝ) • β) y)
    (hpos : ∀ i, 0 < (lam + (1 / 2 : ℝ) • β) i)
    (hab : M.IsOptimalDual (lam + (1 / 2 : ℝ) • β) a b) :
    |sp a β - M.delta lam β| ≤ |M.rct lam β (1 / 2) y - M.delta lam β| := by
  rcases hsign with hβ | hβ
  · exact bias_sp_le_bias_rct_of_nonneg hlam hβ ⟨by norm_num, le_rfl⟩ hy hpos hab
  · exact bias_sp_le_bias_rct_of_nonpos hlam hlamβ hβ ⟨le_rfl, by norm_num⟩ hy hpos hab

/-! ### Theorem 9: the SP+ estimator -/

/-- **Theorem 9.** For [`β ≤ 0`](hyp:hβ), [`λ ≥ 0`](hyp:hlam), [`λ + β ≥ 0`](hyp:hlamβ),
[**any** `ρ ∈ (0, 1)`](hyp:hρ) (the paper assumes `ρ < 1/2`), [`y` optimal at
`λ + ρβ`](hyp:hy), [positive demand there](hyp:hpos) and [`(a, b)` optimal dual
there](hyp:hab), [`|Δ̂_SP+ − Δ| ≤ |Δ̂_RCT − Δ|`](goal). -/
theorem bias_spPlus_le_bias_rct (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    |spPlus ρ (M.rct lam β ρ y) (sp a β) - M.delta lam β| ≤
      |M.rct lam β ρ y - M.delta lam β| := by
  obtain ⟨hg0, hg1⟩ := sp_supergradient hlam hlamβ hab
  exact abs_spPlus_sub_le_of_lines hρ.1.le hρ.2 hg0 hg1
    (psi_zero_le_of_nonpos hlam hlamβ hβ hρ hy hpos)
    (psi_rho_add_le_psi_one hlamβ hβ hρ.2.le hy hpos)

/-- **Mirrored Theorem 9** (§6.4). For [`β ≥ 0`](hyp:hβ), [`λ ≥ 0`](hyp:hlam),
[**any** `ρ ∈ (0, 1)`](hyp:hρ) (the paper states `ρ > 1/2`), [`y` optimal at `λ + ρβ`](hyp:hy),
[positive demand there](hyp:hpos) and [`(a, b)` optimal dual there](hyp:hab),
[`|(2ρ − 1) Δ̂_RCT + 2(1 − ρ) Δ̂_SP − Δ| ≤ |Δ̂_RCT − Δ|`](goal). -/
theorem bias_spPlus'_le_bias_rct (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hy : M.IsOptimal (lam + ρ • β) y) (hpos : ∀ i, 0 < (lam + ρ • β) i)
    (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    |spPlus' ρ (M.rct lam β ρ y) (sp a β) - M.delta lam β| ≤
      |M.rct lam β ρ y - M.delta lam β| := by
  obtain ⟨hg0, hg1⟩ := sp_supergradient hlam (add_nonneg hlam hβ) hab
  exact abs_spPlus'_sub_le_of_lines hρ.1 hρ.2.le hg0 hg1
    (psi_rho_sub_le_psi_zero hlam hβ hρ.1.le hy hpos)
    (psi_one_le_of_nonneg hlam hβ hρ hy hpos)

/-! ### Theorem 10: interference that changes little -/

variable {a₀ a₁ : I → ℝ} {b₀ b₁ : R → ℝ}

/-- **Theorem 10, the bias bound.** With [`(a⁰, b⁰)` optimal dual at `λ`](hyp:h0),
[`(a¹, b¹)` at `λ + β`](hyp:h1), [`(a, b)` at `λ + ρβ`](hyp:hab), [`λ ≥ 0`](hyp:hlam),
[`λ + β ≥ 0`](hyp:hlamβ) and [`ρ ∈ (0, 1)`](hyp:hρ), [`a¹ ⬝ β ≤ a ⬝ β ≤ a⁰ ⬝ β`,
`a¹ ⬝ β ≤ Δ ≤ a⁰ ⬝ β` and `Bias_SP ≤ (a⁰ − a¹) ⬝ β`](goal). No sign condition on `β`. -/
theorem bias_sp_le_sp_zero_sub_sp_one (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : M.IsOptimalDual lam a₀ b₀)
    (h1 : M.IsOptimalDual (lam + β) a₁ b₁) (hab : M.IsOptimalDual (lam + ρ • β) a b) :
    (sp a₁ β ≤ sp a β ∧ sp a β ≤ sp a₀ β) ∧
      (sp a₁ β ≤ M.delta lam β ∧ M.delta lam β ≤ sp a₀ β) ∧
      |sp a β - M.delta lam β| ≤ sp a₀ β - sp a₁ β := by
  have h0' : M.IsOptimalDual (lam + (0 : ℝ) • β) a₀ b₀ := by simpa using h0
  have h1' : M.IsOptimalDual (lam + (1 : ℝ) • β) a₁ b₁ := by simpa using h1
  have hn : ∀ η ∈ Icc (0 : ℝ) 1, 0 ≤ lam + η • β := fun η hη => nonneg_of_mem_Icc hlam hlamβ hη
  have hIcc : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.le⟩
  have a1 := psi_le_add_sp h0' (hn ρ hIcc)
  have a2 := psi_le_add_sp h0' (hn 1 (by simp))
  have a3 := psi_le_add_sp h1' (hn 0 (by simp))
  have a4 := psi_le_add_sp h1' (hn ρ hIcc)
  obtain ⟨a5, a6⟩ := sp_supergradient hlam hlamβ hab
  exact abs_sub_le_of_supergradients hρ (by linarith) (by linarith) (by linarith)
    (by linarith) a5 a6

/-- **Theorem 10 (ii), condition (20).** Under the hypotheses of
`bias_sp_le_sp_zero_sub_sp_one` ([`hlam`](hyp:hlam), [`hlamβ`](hyp:hlamβ), [`hρ`](hyp:hρ),
[`h0`](hyp:h0), [`h1`](hyp:h1), [`hab`](hyp:hab)), if [`(a⁰ − a¹) ⬝ β = 0`](hyp:h20), then
[`Bias_SP = 0`](goal). -/
theorem bias_sp_eq_zero_of_cond (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : M.IsOptimalDual lam a₀ b₀)
    (h1 : M.IsOptimalDual (lam + β) a₁ b₁) (hab : M.IsOptimalDual (lam + ρ • β) a b)
    (h20 : sp a₀ β - sp a₁ β = 0) : |sp a β - M.delta lam β| = 0 :=
  le_antisymm ((bias_sp_le_sp_zero_sub_sp_one hlam hlamβ hρ h0 h1 hab).2.2.trans h20.le)
    (abs_nonneg _)

/-- **Theorem 10 (i), condition (19).** Under the hypotheses of
`bias_sp_le_sp_zero_sub_sp_one` ([`hlam`](hyp:hlam), [`hlamβ`](hyp:hlamβ), [`hρ`](hyp:hρ),
[`h0`](hyp:h0), [`h1`](hyp:h1), [`hab`](hyp:hab)), if
[`(v̄ − a⁰) ⬝ β ≥ (a⁰ − a¹) ⬝ β`](hyp:h19), then [`Bias_SP ≤ Bias_RCT`](goal). Any flow `y`
defines `v̄`; optimality of `y` is not used. -/
theorem bias_sp_le_bias_rct_of_cond (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : M.IsOptimalDual lam a₀ b₀)
    (h1 : M.IsOptimalDual (lam + β) a₁ b₁) (hab : M.IsOptimalDual (lam + ρ • β) a b)
    (h19 : sp a₀ β - sp a₁ β ≤ M.rct lam β ρ y - sp a₀ β) :
    |sp a β - M.delta lam β| ≤ |M.rct lam β ρ y - M.delta lam β| := by
  obtain ⟨-, ⟨-, hΔ⟩, hb⟩ := bias_sp_le_sp_zero_sub_sp_one hlam hlamβ hρ h0 h1 hab
  exact hb.trans (le_trans (by linarith) (le_abs_self _))

/-- **Theorem 10 (i), mirrored condition.** Under the hypotheses of
`bias_sp_le_sp_zero_sub_sp_one` ([`hlam`](hyp:hlam), [`hlamβ`](hyp:hlamβ), [`hρ`](hyp:hρ),
[`h0`](hyp:h0), [`h1`](hyp:h1), [`hab`](hyp:hab)), if
[`(a¹ − v̄) ⬝ β ≥ (a⁰ − a¹) ⬝ β`](hyp:h19'), then [`Bias_SP ≤ Bias_RCT`](goal). This is the
useful form for `β ≤ 0`. -/
theorem bias_sp_le_bias_rct_of_cond' (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h0 : M.IsOptimalDual lam a₀ b₀)
    (h1 : M.IsOptimalDual (lam + β) a₁ b₁) (hab : M.IsOptimalDual (lam + ρ • β) a b)
    (h19' : sp a₀ β - sp a₁ β ≤ sp a₁ β - M.rct lam β ρ y) :
    |sp a β - M.delta lam β| ≤ |M.rct lam β ρ y - M.delta lam β| := by
  obtain ⟨-, ⟨hΔ, -⟩, hb⟩ := bias_sp_le_sp_zero_sub_sp_one hlam hlamβ hρ h0 h1 hab
  refine hb.trans (le_trans (b := M.delta lam β - M.rct lam β ρ y) (by linarith) ?_)
  rw [abs_sub_comm]
  exact le_abs_self _

/-- **Condition (19) with `β ≤ 0`.** Under the hypotheses of `bias_sp_le_bias_rct_of_cond`
([`hlam`](hyp:hlam), [`hlamβ`](hyp:hlamβ), [`hρ`](hyp:hρ), [`h0`](hyp:h0), [`h1`](hyp:h1),
[`h19`](hyp:h19)), if also [`β ≤ 0`](hyp:hβ), [`y` is optimal at `λ + ρβ`](hyp:hy) and [demand is
positive there](hyp:hpos), then [`Δ̂_RCT = Δ` and `(a⁰ − a¹) ⬝ β = 0`](goal): the RCT estimator has
no bias to reduce. -/
theorem rct_eq_delta_of_cond_of_nonpos (hlam : 0 ≤ lam) (hlamβ : 0 ≤ lam + β) (hβ : β ≤ 0)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hy : M.IsOptimal (lam + ρ • β) y)
    (hpos : ∀ i, 0 < (lam + ρ • β) i) (h0 : M.IsOptimalDual lam a₀ b₀)
    (h1 : M.IsOptimalDual (lam + β) a₁ b₁)
    (h19 : sp a₀ β - sp a₁ β ≤ M.rct lam β ρ y - sp a₀ β) :
    M.rct lam β ρ y = M.delta lam β ∧ sp a₀ β - sp a₁ β = 0 := by
  have hr := (delta_mem_of_nonpos hlam hlamβ hβ hρ hy hpos).1
  have h0' : M.IsOptimalDual (lam + (0 : ℝ) • β) a₀ b₀ := by simpa using h0
  have h1' : M.IsOptimalDual (lam + (1 : ℝ) • β) a₁ b₁ := by simpa using h1
  have k0 := psi_le_add_sp h0' (nonneg_of_mem_Icc (η := 1) hlam hlamβ (by simp))
  have k1 := psi_le_add_sp h1' (nonneg_of_mem_Icc (η := 0) hlam hlamβ (by simp))
  unfold delta at hr ⊢
  constructor <;> linarith

end Market

end ExperimentLib.BrightDelarueLobel
