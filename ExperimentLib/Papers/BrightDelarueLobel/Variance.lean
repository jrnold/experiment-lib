module

public import ExperimentLib.Papers.BrightDelarueLobel.ShadowPrices
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

/-!
# Bright, Delarue & Lobel, Theorem 5: the two delta-method variances on an instance

Theorem 5 of [bright2024] says that, under Assumptions 1 and 2, the asymptotic variance of the SP
estimator is no larger than the RCT estimator's. It is false. This file proves the finite part of
the counterexample; **it does not prove the limits**, so it is not a Lean proof that Theorem 5
fails (see `docs/notes/bright-delarue-lobel-proof-check.md`, finding 1).

At density `τ` the treated, control and supply counts are independent Poisson variables with means
`τ t`, `τ c` and `τ s`. Both estimators are functions `f` of the counts divided by `τ`: the SP
estimator (`spCount`) and the RCT estimator averaged over the choice among optimal matchings
(`rctMean`, the version the paper's appendix analyzes). Where `f` is differentiable at `(t, c, s)`,
the delta method gives `√τ (f − f(t, c, s))` the asymptotic variance
`∑ₖ mₖ (∂ₖ f)²`, `m = (t, c, s)` (`deltaVar`). That step, and the convergence of the variances, are
argued by hand in the note.

The instance is bipartite with three demand and three supply types, `ρ = 1/2`, `β ≥ 0`, and unique
optimal primal and dual solutions in a neighbourhood of the experiment state. There the SP value
is `120051/125000 = 0.960…` and the RCT value is `14508853/16160000 = 0.897…`.

## Main definitions

* `rctMean`, `spCount`: the two estimators as functions of the scaled counts.
* `deltaVar`: the delta-method variance for independent Poisson counts.
* `VarianceInstance.bip`: the market of the instance, with supply `s`.

## Main results

* `VarianceInstance.isOptimal_iff`, `VarianceInstance.isOptimalDual_iff`: near the experiment state
  the optimal flow and the optimal dual are unique, and the dual is constant.
* `VarianceInstance.deltaVar_rct_lt_deltaVar_sp`: the two variances, and RCT `<` SP.

## References

* [bright2024] I. Bright, A. Delarue and I. Lobel, *Reducing Marketplace Interference Bias Via
  Shadow Prices*, arXiv:2205.02274v4, Management Science (2025), Theorem 5.
-/

open Set Finset Filter Topology

@[expose] public section

namespace ExperimentLib.BrightDelarueLobel

open Market

section Estimators

variable {I P R : Type*} [Fintype I] [Fintype P] [DecidableEq I]

/-- [The RCT estimator averaged over the choice among optimal matchings](goal), at scaled treated
counts `t` and control counts `c` with matching `y`: `∑ᵢ v̄ᵢ (tᵢ/ρ − cᵢ/(1 − ρ))`, where `v̄ᵢ` is
the average value per unit of realized demand `tᵢ + cᵢ`. Assumption 1 gives this mean. -/
noncomputable def rctMean (M : Market I P R) (ρ : ℝ) (t c : I → ℝ) (y : P → ℝ) : ℝ :=
  M.vbar (t + c) y ⬝ᵥ fun i => t i / ρ - c i / (1 - ρ)

/-- [The SP estimator at scaled counts](goal) `∑ᵢ aᵢ (tᵢ/ρ − cᵢ/(1 − ρ))` (Definition 5). -/
noncomputable def spCount (ρ : ℝ) (a t c : I → ℝ) : ℝ :=
  a ⬝ᵥ fun i => t i / ρ - c i / (1 - ρ)

/-- At the mean counts `t = ρ(λ + β)`, `c = (1 − ρ)λ`, for [`ρ ≠ 0, 1`](hyp:h0,h1),
[the two estimators are the fluid formulas `Δ̂_RCT` and `Δ̂_SP`](goal). -/
theorem rctMean_spCount_fluid (M : Market I P R) {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : 1 - ρ ≠ 0)
    (lam β a : I → ℝ) (y : P → ℝ) :
    rctMean M ρ (ρ • (lam + β)) ((1 - ρ) • lam) y = M.rct lam β ρ y ∧
      spCount ρ a (ρ • (lam + β)) ((1 - ρ) • lam) = sp a β := by
  have hw : (fun i => (ρ • (lam + β)) i / ρ - ((1 - ρ) • lam) i / (1 - ρ)) = β := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h1]
    ring
  have hd : ρ • (lam + β) + (1 - ρ) • lam = lam + ρ • β := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rw [rctMean, hw, hd, rct]
  · rw [spCount, hw, sp]

/-- [The delta-method variance](goal) of `f` at `(t, c, s)` when the coordinates are independent
Poisson counts with means `τ t`, `τ c`, `τ s`, divided by `τ`: the sum over coordinates of the
rate times the squared partial derivative. -/
noncomputable def deltaVar {J : Type*} [Fintype J] [DecidableEq J]
    (f : (I → ℝ) → (I → ℝ) → (J → ℝ) → ℝ) (t c : I → ℝ) (s : J → ℝ) : ℝ :=
  ∑ i, t i * deriv (fun h => f (Function.update t i h) c s) (t i) ^ 2 +
    ∑ i, c i * deriv (fun h => f t (Function.update c i h) s) (c i) ^ 2 +
    ∑ j, s j * deriv (fun h => f t c (Function.update s j h)) (s j) ^ 2

end Estimators

namespace VarianceInstance

/-- [The match values of the instance](goal), demand types in rows, supply types in columns. -/
noncomputable def V : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 0, 0], ![1 / 50, 51 / 50, 0], ![0, 51 / 50, 1 / 100]]

/-- [The bipartite market of the instance with supply `s`](goal) (negative supply counts as `0`):
path `(i, j)` matches demand type `i` with supply type `j`. -/
noncomputable def bip (s : Fin 3 → ℝ) : Market (Fin 3) (Fin 3 × Fin 3) (Fin 3) where
  ty := Prod.fst
  A := fun j p => if p.2 = j then 1 else 0
  c := fun j => max (s j) 0
  ν := fun p => V p.1 p.2
  A_nonneg := fun j p => by split <;> norm_num
  c_nonneg := fun _ => le_max_right _ _

/-- [The matching](goal) `x₁A = d₁`, `x₂A = s_A − d₁`, `x₂B = d₂ − x₂A`, `x₃B = s_B − x₂B`,
`x₃C = d₃ − x₃B`. -/
def flow (d s : Fin 3 → ℝ) : Fin 3 × Fin 3 → ℝ := fun p =>
  (![![d 0, 0, 0], ![s 0 - d 0, d 1 - (s 0 - d 0), 0],
    ![0, s 1 - (d 1 - (s 0 - d 0)), d 2 - (s 1 - (d 1 - (s 0 - d 0)))]] :
      Fin 3 → Fin 3 → ℝ) p.1 p.2

/-- [The region](goal) where the five flows are positive and supply type `C` is slack. -/
def Region (d s : Fin 3 → ℝ) : Prop :=
  0 < d 0 ∧ 0 < s 0 - d 0 ∧ 0 < d 1 - (s 0 - d 0) ∧ 0 < s 1 - (d 1 - (s 0 - d 0)) ∧
    0 < d 2 - (s 1 - (d 1 - (s 0 - d 0))) ∧ d 2 - (s 1 - (d 1 - (s 0 - d 0))) < s 2

/-- [The demand prices](goal) `(49/100, 1/100, 1/100)`. -/
noncomputable def aStar : Fin 3 → ℝ := ![49 / 100, 1 / 100, 1 / 100]

/-- [The supply prices](goal) `(1/100, 101/100, 0)`. -/
noncomputable def bStar : Fin 3 → ℝ := ![1 / 100, 101 / 100, 0]

/-- [The control rates `λ`](goal). -/
noncomputable def lam : Fin 3 → ℝ := ![1 / 2, 1 / 100, 177 / 20200]

/-- [The treatment effect `β`](goal). -/
noncomputable def β : Fin 3 → ℝ := ![1, 0, 1 / 404]

/-- [The supply rates `π`](goal). -/
noncomputable def supply : Fin 3 → ℝ := ![201 / 200, 1 / 100, 1]

variable {d s : Fin 3 → ℝ} {y : Fin 3 × Fin 3 → ℝ}

/-- [Type `i`'s flow is its row sum](goal). -/
theorem typeSum_eq (i : Fin 3) :
    (bip s).typeSum y i = y (i, 0) + y (i, 1) + y (i, 2) := by
  rw [typeSum, Finset.sum_filter, Fintype.sum_prod_type]
  fin_cases i <;> simp [bip, Fin.sum_univ_three]

/-- [The value earned on type `i`](goal), as a sum over supply types. -/
theorem typeValue_eq (i : Fin 3) :
    (bip s).typeValue y i = V i 0 * y (i, 0) + V i 1 * y (i, 1) + V i 2 * y (i, 2) := by
  rw [typeValue, Finset.sum_filter, Fintype.sum_prod_type]
  fin_cases i <;> simp [bip, Fin.sum_univ_three]

/-- [The load on supply type `j` is its column sum](goal). -/
theorem load_eq (j : Fin 3) :
    (bip s).load y j = y (0, j) + y (1, j) + y (2, j) := by
  rw [load, Fintype.sum_prod_type]
  fin_cases j <;> simp [bip, Fin.sum_univ_three]

/-- [The value of a flow](goal), over the five matches of nonzero value. -/
theorem value_eq : (bip s).value y = 1 / 2 * y (0, 0) + 1 / 50 * y (1, 0) + 51 / 50 * y (1, 1) +
    51 / 50 * y (2, 1) + 1 / 100 * y (2, 2) := by
  rw [value, Fintype.sum_prod_type]
  simp only [bip, V, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- [A path uses only its own supply type](goal). -/
theorem cover_eq (b : Fin 3 → ℝ) (p : Fin 3 × Fin 3) :
    ∑ r, (bip s).A r p * b r = b p.2 := by
  simp [bip]

/-- [The dual value `a ⬝ d + b ⬝ s`](goal) for [nonnegative supply](hyp:hs). -/
theorem dualValue_eq (hs : ∀ j, 0 ≤ s j) (a b : Fin 3 → ℝ) :
    a ⬝ᵥ d + b ⬝ᵥ (bip s).c =
      a 0 * d 0 + a 1 * d 1 + a 2 * d 2 + (b 0 * s 0 + b 1 * s 1 + b 2 * s 2) := by
  simp only [dotProduct, bip, Fin.sum_univ_three, max_eq_left (hs _)]

/-- In the region [demand and supply are nonnegative](goal). -/
theorem Region.nonneg (h : Region d s) : 0 ≤ d ∧ ∀ j, 0 ≤ s j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor
  · intro i
    fin_cases i
    · exact h1.le
    · show (0 : ℝ) ≤ d 1; linarith
    · show (0 : ℝ) ≤ d 2; linarith
  · intro j
    fin_cases j
    · show (0 : ℝ) ≤ s 0; linarith
    · show (0 : ℝ) ≤ s 1; linarith
    · show (0 : ℝ) ≤ s 2; linarith

/-- [`(aStar, bStar)` is dual feasible](goal). -/
theorem dualFeasible_star : (bip s).DualFeasible aStar bStar where
  a_nonneg i := by fin_cases i <;> norm_num [aStar]
  b_nonneg j := by fin_cases j <;> norm_num [bStar]
  cover p := by
    rw [cover_eq]
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> norm_num [bip, V, aStar, bStar]

/-- In the region [the flow is feasible](goal). -/
theorem feasible_flow (h : Region d s) : (bip s).Feasible d (flow d s) := by
  have hn := h.nonneg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun p => ?_, fun i => ?_, fun j => ?_⟩
  · obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp only [flow] <;>
      first | exact le_rfl | exact h1.le | exact h2.le | exact h3.le | exact h4.le | exact h5.le
  · rw [typeSum_eq]
    fin_cases i
    · show d 0 + 0 + 0 ≤ d 0; linarith
    · show s 0 - d 0 + (d 1 - (s 0 - d 0)) + 0 ≤ d 1; linarith
    · show 0 + (s 1 - (d 1 - (s 0 - d 0))) + (d 2 - (s 1 - (d 1 - (s 0 - d 0)))) ≤ d 2
      linarith
  · rw [load_eq]
    refine le_trans ?_ (le_max_left _ _)
    fin_cases j
    · show d 0 + (s 0 - d 0) + 0 ≤ s 0; linarith
    · show 0 + (d 1 - (s 0 - d 0)) + (s 1 - (d 1 - (s 0 - d 0))) ≤ s 1; linarith
    · show 0 + 0 + (d 2 - (s 1 - (d 1 - (s 0 - d 0)))) ≤ s 2; linarith

/-- [The flow's value is the dual value of `(aStar, bStar)`](goal). -/
theorem value_flow : (bip s).value (flow d s) =
    49 / 100 * d 0 + 1 / 100 * d 1 + 1 / 100 * d 2 + (1 / 100 * s 0 + 101 / 100 * s 1) := by
  rw [value_eq]
  show 1 / 2 * d 0 + 1 / 50 * (s 0 - d 0) + 51 / 50 * (d 1 - (s 0 - d 0)) +
    51 / 50 * (s 1 - (d 1 - (s 0 - d 0))) + 1 / 100 * (d 2 - (s 1 - (d 1 - (s 0 - d 0)))) = _
  ring

/-- **The value function in the region** ([goal](goal)). -/
theorem phi_eq (h : Region d s) : (bip s).phi d =
    49 / 100 * d 0 + 1 / 100 * d 1 + 1 / 100 * d 2 + (1 / 100 * s 0 + 101 / 100 * s 1) := by
  apply le_antisymm
  · refine (phi_le_dualValue h.nonneg.1 dualFeasible_star).trans (le_of_eq ?_)
    rw [dualValue_eq h.nonneg.2]
    simp [aStar, bStar]
  · rw [← value_flow]
    exact value_le_phi (feasible_flow h)

/-- **The optimal matching is unique in the region.** For [`(d, s)` in the region](hyp:h),
[`y` is optimal exactly when it is `flow d s`](goal). -/
theorem isOptimal_iff (h : Region d s) : (bip s).IsOptimal d y ↔ y = flow d s := by
  constructor
  · rintro ⟨hf, hv⟩
    rw [phi_eq h, value_eq] at hv
    have hs := h.nonneg.2
    have r0 := hf.demand 0
    have r1 := hf.demand 1
    have r2 := hf.demand 2
    have c0 := hf.capacity 0
    have c1 := hf.capacity 1
    have c2 := hf.capacity 2
    rw [typeSum_eq] at r0 r1 r2
    rw [load_eq] at c0 c1 c2
    replace c0 := c0.trans_eq (max_eq_left (hs 0))
    replace c1 := c1.trans_eq (max_eq_left (hs 1))
    replace c2 := c2.trans_eq (max_eq_left (hs 2))
    have n := hf.nonneg
    have n00 := n (0, 0)
    have n01 := n (0, 1)
    have n02 := n (0, 2)
    have n10 := n (1, 0)
    have n11 := n (1, 1)
    have n12 := n (1, 2)
    have n20 := n (2, 0)
    have n21 := n (2, 1)
    have n22 := n (2, 2)
    have e01 : y (0, 1) = 0 := by linarith
    have e02 : y (0, 2) = 0 := by linarith
    have e12 : y (1, 2) = 0 := by linarith
    have e20 : y (2, 0) = 0 := by linarith
    have e00 : y (0, 0) = d 0 := by linarith
    have e10 : y (1, 0) = s 0 - d 0 := by linarith
    have e11 : y (1, 1) = d 1 - (s 0 - d 0) := by linarith
    have e21 : y (2, 1) = s 1 - (d 1 - (s 0 - d 0)) := by linarith
    have e22 : y (2, 2) = d 2 - (s 1 - (d 1 - (s 0 - d 0))) := by linarith
    funext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j
    exacts [e00, e01, e02, e10, e11, e12, e20, e21, e22]
  · rintro rfl
    exact ⟨feasible_flow h, by rw [value_flow, phi_eq h]⟩

/-- **The optimal dual is unique and constant in the region.** For [`(d, s)` in the
region](hyp:h), [`(a, b)` is an optimal dual exactly when it is `(aStar, bStar)`](goal). -/
theorem isOptimalDual_iff (h : Region d s) {a b : Fin 3 → ℝ} :
    (bip s).IsOptimalDual d a b ↔ a = aStar ∧ b = bStar := by
  constructor
  · rintro ⟨⟨-, hb, hcov⟩, hv⟩
    rw [phi_eq h, dualValue_eq h.nonneg.2] at hv
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have q00 : (1 / 2 : ℝ) ≤ a 0 + b 0 := by
      have := hcov (0, 0); rw [cover_eq] at this; exact this
    have q10 : (1 / 50 : ℝ) ≤ a 1 + b 0 := by
      have := hcov (1, 0); rw [cover_eq] at this; exact this
    have q11 : (51 / 50 : ℝ) ≤ a 1 + b 1 := by
      have := hcov (1, 1); rw [cover_eq] at this; exact this
    have q21 : (51 / 50 : ℝ) ≤ a 2 + b 1 := by
      have := hcov (2, 1); rw [cover_eq] at this; exact this
    have q22 : (1 / 100 : ℝ) ≤ a 2 + b 2 := by
      have := hcov (2, 2); rw [cover_eq] at this; exact this
    have m1 := mul_nonneg h1.le (sub_nonneg.2 q00)
    have m2 := mul_nonneg h2.le (sub_nonneg.2 q10)
    have m3 := mul_nonneg h3.le (sub_nonneg.2 q11)
    have m4 := mul_nonneg h4.le (sub_nonneg.2 q21)
    have m5 := mul_nonneg h5.le (sub_nonneg.2 q22)
    have m6 := mul_nonneg (sub_pos.2 h6).le (hb 2)
    have z1 := (mul_eq_zero.1 (le_antisymm (by linarith) m1)).resolve_left h1.ne'
    have z2 := (mul_eq_zero.1 (le_antisymm (by linarith) m2)).resolve_left h2.ne'
    have z3 := (mul_eq_zero.1 (le_antisymm (by linarith) m3)).resolve_left h3.ne'
    have z4 := (mul_eq_zero.1 (le_antisymm (by linarith) m4)).resolve_left h4.ne'
    have z5 := (mul_eq_zero.1 (le_antisymm (by linarith) m5)).resolve_left h5.ne'
    have z6 := (mul_eq_zero.1 (le_antisymm (by linarith) m6)).resolve_left (sub_pos.2 h6).ne'
    constructor
    · funext i
      fin_cases i
      · show a 0 = 49 / 100; linarith
      · show a 1 = 1 / 100; linarith
      · show a 2 = 1 / 100; linarith
    · funext j
      fin_cases j
      · show b 0 = 1 / 100; linarith
      · show b 1 = 101 / 100; linarith
      · exact z6
  · rintro ⟨rfl, rfl⟩
    refine ⟨dualFeasible_star, ?_⟩
    rw [dualValue_eq h.nonneg.2, phi_eq h]
    simp [aStar, bStar]

/-- **The experiment state.** With `ρ = 1/2`, [`λ > 0`, `β ≥ 0`, and the experiment demand `λ + β/2`
with supply `π` lies in the region](goal), so Assumptions 2 and 3 hold. -/
theorem experiment_state :
    (∀ i, 0 < lam i) ∧ 0 ≤ β ∧ Region (lam + (1 / 2 : ℝ) • β) supply := by
  refine ⟨fun i => by fin_cases i <;> norm_num [lam], fun i => by fin_cases i <;> norm_num [β], ?_⟩
  norm_num [Region, lam, β, supply]

/-! ### The estimators near the experiment state -/

/-- The RCT estimator in the region, for [an optimal `y`](hyp:hy) ([goal](goal)). -/
theorem rctMean_eq {t₀ t₁ t₂ c₀ c₁ c₂ s₀ s₁ s₂ : ℝ}
    (h : Region (![t₀, t₁, t₂] + ![c₀, c₁, c₂]) ![s₀, s₁, s₂])
    (hy : (bip ![s₀, s₁, s₂]).IsOptimal (![t₀, t₁, t₂] + ![c₀, c₁, c₂]) y) :
    rctMean (bip ![s₀, s₁, s₂]) (1 / 2) ![t₀, t₁, t₂] ![c₀, c₁, c₂] y =
      1 / 2 * (t₀ + c₀) / (t₀ + c₀) * (2 * t₀ - 2 * c₀) +
      (1 / 50 * (s₀ - (t₀ + c₀)) + 51 / 50 * (t₁ + c₁ - (s₀ - (t₀ + c₀)))) / (t₁ + c₁) *
        (2 * t₁ - 2 * c₁) +
      (51 / 50 * (s₁ - (t₁ + c₁ - (s₀ - (t₀ + c₀)))) +
        1 / 100 * (t₂ + c₂ - (s₁ - (t₁ + c₁ - (s₀ - (t₀ + c₀)))))) / (t₂ + c₂) *
        (2 * t₂ - 2 * c₂) := by
  rw [(isOptimal_iff h).1 hy, rctMean, dotProduct, Fin.sum_univ_three]
  simp only [vbar, typeValue_eq]
  simp only [flow, V, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The SP estimator at the constant dual ([goal](goal)). -/
theorem spCount_eq {t₀ t₁ t₂ c₀ c₁ c₂ : ℝ} :
    spCount (1 / 2) aStar ![t₀, t₁, t₂] ![c₀, c₁, c₂] =
      49 / 100 * (2 * t₀ - 2 * c₀) + 1 / 100 * (2 * t₁ - 2 * c₁) +
        1 / 100 * (2 * t₂ - 2 * c₂) := by
  rw [spCount, dotProduct, Fin.sum_univ_three]
  simp only [aStar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The derivative of a sum of three terms `(p + q h)/(u + v h) · (r + z h)` ([goal](goal)), where
[the denominators do not vanish](hyp:h1,h2,h3) and [`D` is the value](hyp:hD). -/
theorem hasDerivAt_three {p q u v r z p' q' u' v' r' z' p'' q'' u'' v'' r'' z'' x D : ℝ}
    (h1 : u + v * x ≠ 0) (h2 : u' + v' * x ≠ 0) (h3 : u'' + v'' * x ≠ 0)
    (hD : D = (q * (u + v * x) - (p + q * x) * v) / (u + v * x) ^ 2 * (r + z * x) +
        (p + q * x) / (u + v * x) * z +
      ((q' * (u' + v' * x) - (p' + q' * x) * v') / (u' + v' * x) ^ 2 * (r' + z' * x) +
        (p' + q' * x) / (u' + v' * x) * z') +
      ((q'' * (u'' + v'' * x) - (p'' + q'' * x) * v'') / (u'' + v'' * x) ^ 2 * (r'' + z'' * x) +
        (p'' + q'' * x) / (u'' + v'' * x) * z'')) :
    HasDerivAt (fun h => (p + q * h) / (u + v * h) * (r + z * h) +
      (p' + q' * h) / (u' + v' * h) * (r' + z' * h) +
      (p'' + q'' * h) / (u'' + v'' * h) * (r'' + z'' * h)) D x := by
  have aff : ∀ k l : ℝ, HasDerivAt (fun h : ℝ => k + l * h) l x := fun k l => by
    simpa using HasDerivAt.const_add k ((hasDerivAt_id x).const_mul l)
  rw [hD]
  exact HasDerivAt.fun_add (HasDerivAt.fun_add
    (((aff p q).fun_div (aff u v) h1).fun_mul (aff r z))
    (((aff p' q').fun_div (aff u' v') h2).fun_mul (aff r' z')))
    (((aff p'' q'').fun_div (aff u'' v'') h3).fun_mul (aff r'' z''))

/-- [The scaled mean treated counts `ρ(λ + β)`](goal). -/
noncomputable def tBar : Fin 3 → ℝ := ![3 / 4, 1 / 200, 227 / 40400]

/-- [The scaled mean control counts `(1 − ρ)λ`](goal). -/
noncomputable def cBar : Fin 3 → ℝ := ![1 / 4, 1 / 200, 177 / 40400]

/-- [`tBar = ρ(λ + β)` and `cBar = (1 − ρ)λ` at `ρ = 1/2`](goal). -/
theorem tBar_cBar : tBar = (1 / 2 : ℝ) • (lam + β) ∧ cBar = (1 - 1 / 2 : ℝ) • lam := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [tBar, cBar, lam, β]

/-- An optimal matching for each demand and supply in the region ([goal](goal)). -/
def IsPrimalSelection (Y : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 × Fin 3 → ℝ) : Prop :=
  ∀ d s, Region d s → (bip s).IsOptimal d (Y d s)

/-- Demand prices of an optimal dual for each demand and supply in the region ([goal](goal)). -/
def IsDualSelection (A : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ d s, Region d s → ∃ b, (bip s).IsOptimalDual d (A d s) b

variable {Y : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 × Fin 3 → ℝ}
  {A : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- Derivatives of both estimators in the treated count of type 0 ([goal](goal)). -/
theorem deriv_t0 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) (Function.update tBar 0 h) cBar
        (Y (Function.update tBar 0 h + cBar) supply)) (3 / 4) = 3 / 4 ∧
      deriv (fun h => spCount (1 / 2) (A (Function.update tBar 0 h + cBar) supply)
        (Function.update tBar 0 h) cBar) (3 / 4) = 49 / 50 := by
  have hu : ∀ h : ℝ, Function.update tBar 0 h = ![h, 1 / 200, 227 / 40400] := fun h => by
    funext i; fin_cases i <;> simp [tBar]
  have hR : ∀ᶠ h in 𝓝 (3 / 4 : ℝ),
      Region (![h, 1 / 200, 227 / 40400] + ![1 / 4, 1 / 200, 177 / 40400])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (749 / 1000 : ℝ) < 3 / 4 by norm_num)
      (show (3 / 4 : ℝ) < 751 / 1000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 8) (q := 1 / 2) (u := 1 / 4) (v := 1) (r := -1 / 2) (z := 2) (p' := -931 / 1250)
      (q' := 1) (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := 15253 / 20000)
      (q'' := -101 / 100) (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, cBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := -9897 / 40400) (q := 49 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, cBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the treated count of type 1 ([goal](goal)). -/
theorem deriv_t1 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) (Function.update tBar 1 h) cBar
        (Y (Function.update tBar 1 h + cBar) supply)) (1 / 200) = 79 / 100 ∧
      deriv (fun h => spCount (1 / 2) (A (Function.update tBar 1 h + cBar) supply)
        (Function.update tBar 1 h) cBar) (1 / 200) = 1 / 50 := by
  have hu : ∀ h : ℝ, Function.update tBar 1 h = ![3 / 4, h, 227 / 40400] := fun h => by
    funext i; fin_cases i <;> simp [tBar]
  have hR : ∀ᶠ h in 𝓝 (1 / 200 : ℝ),
      Region (![3 / 4, h, 227 / 40400] + ![1 / 4, 1 / 200, 177 / 40400])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (1 / 250 : ℝ) < 1 / 200 by norm_num)
      (show (1 / 200 : ℝ) < 3 / 500 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 1 / 10000) (q' := 51 / 50)
      (u' := 1 / 200) (v' := 1) (r' := -1 / 100) (z' := 2) (p'' := 51 / 5000) (q'' := -101 / 100)
      (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, cBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 61853 / 126250) (q := 1 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, cBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the treated count of type 2 ([goal](goal)). -/
theorem deriv_t2 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) (Function.update tBar 2 h) cBar
        (Y (Function.update tBar 2 h + cBar) supply)) (227 / 40400) = 181 / 200 ∧
      deriv (fun h => spCount (1 / 2) (A (Function.update tBar 2 h + cBar) supply)
        (Function.update tBar 2 h) cBar) (227 / 40400) = 1 / 50 := by
  have hu : ∀ h : ℝ, Function.update tBar 2 h = ![3 / 4, 1 / 200, h] := fun h => by
    funext i; fin_cases i <;> simp [tBar]
  have hR : ∀ᶠ h in 𝓝 (227 / 40400 : ℝ),
      Region (![3 / 4, 1 / 200, h] + ![1 / 4, 1 / 200, 177 / 40400])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (933 / 202000 : ℝ) < 227 / 40400 by norm_num)
      (show (227 / 40400 : ℝ) < 1337 / 202000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 13 / 2500) (q' := 0)
      (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := 20579 / 4040000) (q'' := 1 / 100)
      (u'' := 177 / 40400) (v'' := 1) (r'' := -177 / 20200) (z'' := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, cBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 989623 / 2020000) (q := 1 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, cBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the control count of type 0 ([goal](goal)). -/
theorem deriv_c0 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) tBar (Function.update cBar 0 h)
        (Y (tBar + Function.update cBar 0 h) supply)) (1 / 4) = (-5 / 4) ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + Function.update cBar 0 h) supply)
        tBar (Function.update cBar 0 h)) (1 / 4) = (-49 / 50) := by
  have hu : ∀ h : ℝ, Function.update cBar 0 h = ![h, 1 / 200, 177 / 40400] := fun h => by
    funext i; fin_cases i <;> simp [cBar]
  have hR : ∀ᶠ h in 𝓝 (1 / 4 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![h, 1 / 200, 177 / 40400])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (249 / 1000 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 4 : ℝ) < 251 / 1000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 3 / 8) (q := 1 / 2) (u := 3 / 4) (v := 1) (r := 3 / 2) (z := -2) (p' := -153 / 625)
      (q' := 1) (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := 5153 / 20000)
      (q'' := -101 / 100) (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 5939 / 8080) (q := -49 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the control count of type 1 ([goal](goal)). -/
theorem deriv_c1 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) tBar (Function.update cBar 1 h)
        (Y (tBar + Function.update cBar 1 h) supply)) (1 / 200) = (-129 / 100) ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + Function.update cBar 1 h) supply)
        tBar (Function.update cBar 1 h)) (1 / 200) = (-1 / 50) := by
  have hu : ∀ h : ℝ, Function.update cBar 1 h = ![1 / 4, h, 177 / 40400] := fun h => by
    funext i; fin_cases i <;> simp [cBar]
  have hR : ∀ᶠ h in 𝓝 (1 / 200 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![1 / 4, h, 177 / 40400])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (1 / 250 : ℝ) < 1 / 200 by norm_num)
      (show (1 / 200 : ℝ) < 3 / 500 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 1 / 10000) (q' := 51 / 50)
      (u' := 1 / 200) (v' := 1) (r' := 1 / 100) (z' := -2) (p'' := 51 / 5000) (q'' := -101 / 100)
      (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 247513 / 505000) (q := -1 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the control count of type 2 ([goal](goal)). -/
theorem deriv_c2 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip supply) (1 / 2) tBar (Function.update cBar 2 h)
        (Y (tBar + Function.update cBar 2 h) supply)) (177 / 40400) = (-231 / 200) ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + Function.update cBar 2 h) supply)
        tBar (Function.update cBar 2 h)) (177 / 40400) = (-1 / 50) := by
  have hu : ∀ h : ℝ, Function.update cBar 2 h = ![1 / 4, 1 / 200, h] := fun h => by
    funext i; fin_cases i <;> simp [cBar]
  have hR : ∀ᶠ h in 𝓝 (177 / 40400 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![1 / 4, 1 / 200, h])
        ![201 / 200, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (683 / 202000 : ℝ) < 177 / 40400 by norm_num)
      (show (177 / 40400 : ℝ) < 1087 / 202000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 13 / 2500) (q' := 0)
      (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := 20629 / 4040000) (q'' := 1 / 100)
      (u'' := 227 / 40400) (v'' := 1) (r'' := 227 / 20200) (z'' := -2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, supply]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 990027 / 2020000) (q := -1 / 50) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, supply]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the supply count of type 0 ([goal](goal)). -/
theorem deriv_s0 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip (Function.update supply 0 h)) (1 / 2) tBar cBar
        (Y (tBar + cBar) (Function.update supply 0 h))) (201 / 200) = 1 / 4 ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + cBar) (Function.update supply 0 h))
        tBar cBar) (201 / 200) = 0 := by
  have hu : ∀ h : ℝ, Function.update supply 0 h = ![h, 1 / 100, 1] := fun h => by
    funext i; fin_cases i <;> simp [supply]
  have hR : ∀ᶠ h in 𝓝 (201 / 200 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![1 / 4, 1 / 200, 177 / 40400])
        ![h, 1 / 100, 1] := by
    filter_upwards [Ioo_mem_nhds (show (251 / 250 : ℝ) < 201 / 200 by norm_num)
      (show (201 / 200 : ℝ) < 503 / 500 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 5051 / 5000) (q' := -1)
      (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := -10099 / 10000) (q'' := 101 / 100)
      (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, cBar]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 19797 / 40400) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, cBar]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the supply count of type 1 ([goal](goal)). -/
theorem deriv_s1 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip (Function.update supply 1 h)) (1 / 2) tBar cBar
        (Y (tBar + cBar) (Function.update supply 1 h))) (1 / 100) = 1 / 4 ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + cBar) (Function.update supply 1 h))
        tBar cBar) (1 / 100) = 0 := by
  have hu : ∀ h : ℝ, Function.update supply 1 h = ![201 / 200, h, 1] := fun h => by
    funext i; fin_cases i <;> simp [supply]
  have hR : ∀ᶠ h in 𝓝 (1 / 100 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![1 / 4, 1 / 200, 177 / 40400])
        ![201 / 200, h, 1] := by
    filter_upwards [Ioo_mem_nhds (show (9 / 1000 : ℝ) < 1 / 100 by norm_num)
      (show (1 / 100 : ℝ) < 11 / 1000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 13 / 2500) (q' := 0)
      (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := -99 / 20000) (q'' := 101 / 100)
      (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, cBar]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 19797 / 40400) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, cBar]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- Derivatives of both estimators in the supply count of type 2 ([goal](goal)). -/
theorem deriv_s2 (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    deriv (fun h => rctMean (bip (Function.update supply 2 h)) (1 / 2) tBar cBar
        (Y (tBar + cBar) (Function.update supply 2 h))) (1) = 0 ∧
      deriv (fun h => spCount (1 / 2) (A (tBar + cBar) (Function.update supply 2 h))
        tBar cBar) (1) = 0 := by
  have hu : ∀ h : ℝ, Function.update supply 2 h = ![201 / 200, 1 / 100, h] := fun h => by
    funext i; fin_cases i <;> simp [supply]
  have hR : ∀ᶠ h in 𝓝 (1 : ℝ),
      Region (![3 / 4, 1 / 200, 227 / 40400] + ![1 / 4, 1 / 200, 177 / 40400])
        ![201 / 200, 1 / 100, h] := by
    filter_upwards [Ioo_mem_nhds (show (999 / 1000 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 1001 / 1000 by norm_num)] with h hh
    obtain ⟨hl, hr⟩ := hh
    simp only [Region, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  constructor
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 1 / 2) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0) (p' := 13 / 2500) (q' := 0)
      (u' := 1 / 100) (v' := 0) (r' := 0) (z' := 0) (p'' := 103 / 20000) (q'' := 0)
      (u'' := 1 / 100) (v'' := 0) (r'' := 1 / 404) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    simp only [hu, tBar, cBar]
    rw [rctMean_eq hh (hY _ _ hh)]
    ring
  · refine HasDerivAt.deriv (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_three
      (p := 19797 / 40400) (q := 0) (u := 1) (v := 0) (r := 1) (z := 0)
      (p' := 0) (q' := 0) (u' := 1) (v' := 0) (r' := 0) (z' := 0)
      (p'' := 0) (q'' := 0) (u'' := 1) (v'' := 0) (r'' := 0) (z'' := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)) ?_)
    filter_upwards [hR] with h hh
    obtain ⟨b, hb⟩ := hA _ _ hh
    simp only [hu, tBar, cBar]
    rw [((isOptimalDual_iff hh).1 hb).1, spCount_eq]
    ring

/-- **The two delta-method variances.** On the instance (`ρ = 1/2`, `β ≥ 0`, unique optimal primal
and dual solutions near the experiment state), for [any selection `Y` of optimal matchings](hyp:hY)
and [any selection `A` of optimal demand prices](hyp:hA) in the region, [the RCT estimator's
conditional mean has delta-method variance `14508853/16160000`, the SP estimator's is
`120051/125000`, and the first is smaller](goal). Theorem 5 claims the reverse order for the limits
of the variances; that those limits equal these values is not proved in Lean. -/
theorem deltaVar_rct_lt_deltaVar_sp (hY : IsPrimalSelection Y) (hA : IsDualSelection A) :
    let rctF := fun t c s => rctMean (bip s) (1 / 2) t c (Y (t + c) s)
    let spF := fun t c s => spCount (1 / 2) (A (t + c) s) t c
    deltaVar rctF tBar cBar supply = 14508853 / 16160000 ∧
      deltaVar spF tBar cBar supply = 120051 / 125000 ∧
      deltaVar rctF tBar cBar supply < deltaVar spF tBar cBar supply := by
  intro rctF spF
  obtain ⟨rt0, pt0⟩ := deriv_t0 hY hA
  obtain ⟨rt1, pt1⟩ := deriv_t1 hY hA
  obtain ⟨rt2, pt2⟩ := deriv_t2 hY hA
  obtain ⟨rc0, pc0⟩ := deriv_c0 hY hA
  obtain ⟨rc1, pc1⟩ := deriv_c1 hY hA
  obtain ⟨rc2, pc2⟩ := deriv_c2 hY hA
  obtain ⟨rs0, ps0⟩ := deriv_s0 hY hA
  obtain ⟨rs1, ps1⟩ := deriv_s1 hY hA
  obtain ⟨rs2, ps2⟩ := deriv_s2 hY hA
  have et : ∀ i, tBar i = ![3 / 4, 1 / 200, 227 / 40400] i := fun _ => rfl
  have ec : ∀ i, cBar i = ![1 / 4, 1 / 200, 177 / 40400] i := fun _ => rfl
  have es : ∀ i, supply i = ![201 / 200, 1 / 100, 1] i := fun _ => rfl
  have hr : deltaVar rctF tBar cBar supply = 14508853 / 16160000 := by
    simp only [deltaVar, Fin.sum_univ_three, et, ec, es, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, rctF]
    rw [rt0, rt1, rt2, rc0, rc1, rc2, rs0, rs1, rs2]
    norm_num
  have hs : deltaVar spF tBar cBar supply = 120051 / 125000 := by
    simp only [deltaVar, Fin.sum_univ_three, et, ec, es, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, spF]
    rw [pt0, pt1, pt2, pc0, pc1, pc2, ps0, ps1, ps2]
    norm_num
  exact ⟨hr, hs, by rw [hr, hs]; norm_num⟩

/-- **The hypotheses can be met**: [`flow` and the constant `aStar` are such selections, so the
comparison holds for them](goal). -/
theorem witness_deltaVar :
    deltaVar (fun t c s => rctMean (bip s) (1 / 2) t c (flow (t + c) s)) tBar cBar supply <
      deltaVar (fun t c _ => spCount (1 / 2) aStar t c) tBar cBar supply :=
  (deltaVar_rct_lt_deltaVar_sp (Y := flow) (A := fun _ _ => aStar)
    (fun _ _ h => (isOptimal_iff h).2 rfl)
    (fun _ _ h => ⟨bStar, (isOptimalDual_iff h).2 ⟨rfl, rfl⟩⟩)).2.2

end VarianceInstance

end ExperimentLib.BrightDelarueLobel
