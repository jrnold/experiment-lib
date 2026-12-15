/-
M31 (paper-independent): conditional expectation given a statistic on a finite design, the
"redraw within the fibre" pair, and Poincaré inequalities for finite kernels. Used by
`Papers/NeymanJackknife/` (Park & Wager, arXiv:2604.24017; see
`docs/notes/park-wager-neyman-jackknife-proof-check.md`).

Everything is a finite sum over a `FiniteDesign`; null fibres need no special care because every
statement is weighted by the design probabilities.

* `fibreMass`, `fibreE`: `E[X | κ](ω)` is the `p`-weighted average of `X` over the fibre
  `{ω' : κ ω' = κ ω}` (`0` on a null fibre). `FibreConst κ h`: `h` is a function of `κ`.
  `E_mul_fibreE` (`E[h · E[X | κ]] = E[h · X]` for `κ`-measurable `h`), `E_fibreE` (tower),
  `E_sq_sub_eq_add` (Pythagoras: `E(X − Y)² = E(X − E[X|κ])² + E(E[X|κ] − Y)²` for `κ`-measurable
  `Y`), `E_sq_sub_fibreE_le` (the conditional expectation minimizes the mean squared error).
* `pairE`: expectation over `(ω, ω')`, `ω ∼ D` and `ω'` a fresh draw from the law of `ω` given
  `κ(ω)`. `pairE_comm` (the pair is exchangeable), `pairE_sq_sub` (`E(X(ω) − X(ω'))² =
  2 E(X − E[X|κ])²`).
* Kernels: `dirichlet` (`½ ∑ π(w) P(w, w') (f w − f w')²`), `IsReversible`, `IsStochasticOn`,
  `IsPoincareConst` (`λ Var f ≤ dirichlet f` for all `f`), `poincareGap` (the best Poincaré
  constant) with `isPoincareConst_poincareGap`; `dirichlet_eq` (`dirichlet f = ⟨f, f⟩ − ⟨f, Pf⟩`
  for a reversible stochastic kernel) and `poincare_of_eigen` (an eigen-expansion with every
  non-constant eigenvalue at most `1 − λ` gives the Poincaré inequality: Lemma 2 of Park & Wager,
  Levin–Peres Lemma 13.7).
-/
module

public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {Ω : Type*} [Fintype Ω] {β : Type*} [DecidableEq β]

/-! ### Conditional expectation given a statistic -/

section Fibre

variable (D : FiniteDesign Ω) (κ : Ω → β)

/-- [The probability of the fibre](goal) `{ω' : κ ω' = κ ω}` of [a statistic](hyp:κ) under [a
design](hyp:D). -/
noncomputable def fibreMass (ω : Ω) : ℝ := ∑ ω', if κ ω' = κ ω then D.p ω' else 0

/-- [The conditional expectation of `X` given `κ`](goal), `E[X | κ](ω)`: the average of [a
statistic](hyp:X) over the fibre of [`κ`](hyp:κ) through `ω`, weighted by [the design](hyp:D). On a
null fibre it is `0/0 = 0`. -/
noncomputable def fibreE (X : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω', if κ ω' = κ ω then D.p ω' * X ω' else 0) / fibreMass D κ ω

/-- [`h` is a function of `κ`](goal) (`σ(κ)`-measurable): it is constant on every fibre of [the
statistic](hyp:κ). -/
def FibreConst (h : Ω → ℝ) : Prop := ∀ x y, κ x = κ y → h x = h y

lemma fibreMass_nonneg (ω : Ω) : 0 ≤ fibreMass D κ ω :=
  Finset.sum_nonneg fun ω' _ => by split_ifs <;> simp [D.p_nonneg]

lemma p_le_fibreMass (ω : Ω) : D.p ω ≤ fibreMass D κ ω := by
  unfold fibreMass
  have := Finset.single_le_sum (f := fun ω' => if κ ω' = κ ω then D.p ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [D.p_nonneg]) (Finset.mem_univ ω)
  simpa using this

lemma fibreMass_congr {x y : Ω} (h : κ x = κ y) : fibreMass D κ x = fibreMass D κ y := by
  unfold fibreMass; rw [h]

lemma fibreConst_fibreMass : FibreConst κ (fibreMass D κ) :=
  fun _ _ h => fibreMass_congr D κ h

lemma fibreConst_fibreE (X : Ω → ℝ) : FibreConst κ (fibreE D κ X) := by
  intro x y h; unfold fibreE; rw [h, fibreMass_congr D κ h]

/-- Summing a `κ`-measurable `c` over the fibre of `ω` gives `c ω` times the fibre mass. -/
lemma sum_fibre_const (c : Ω → ℝ) (hc : FibreConst κ c) (ω : Ω) :
    (∑ ω', if κ ω' = κ ω then D.p ω' * c ω' else 0) = c ω * fibreMass D κ ω := by
  unfold fibreMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs with h
  · rw [hc ω' ω h]; ring
  · ring

/-- `p ω · (fibreMass ω)⁻¹ · fibreMass ω = p ω` (a null fibre has null points). -/
lemma p_mul_inv_fibreMass_mul (ω : Ω) :
    D.p ω * (fibreMass D κ ω)⁻¹ * fibreMass D κ ω = D.p ω := by
  by_cases h : fibreMass D κ ω = 0
  · have h0 : D.p ω = 0 := le_antisymm (h ▸ p_le_fibreMass D κ ω) (D.p_nonneg ω)
    simp [h0]
  · rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- **Defining property of the conditional expectation.** For [a `κ`-measurable `h`](hyp:hh),
[`E[h · E[X | κ]] = E[h · X]`](goal). -/
theorem E_mul_fibreE (h : Ω → ℝ) (hh : FibreConst κ h) (X : Ω → ℝ) :
    D.E (fun ω => h ω * fibreE D κ X ω) = D.E (fun ω => h ω * X ω) := by
  unfold FiniteDesign.E fibreE
  have step : ∀ ω, D.p ω * (h ω * ((∑ ω', if κ ω' = κ ω then D.p ω' * X ω' else 0)
      / fibreMass D κ ω))
      = ∑ ω', if κ ω' = κ ω then D.p ω' * X ω' * (D.p ω * h ω * (fibreMass D κ ω)⁻¹) else 0 := by
    intro ω
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> ring
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  -- the inner sum runs over the fibre of `ω'`
  have hin : (∑ ω, if κ ω' = κ ω then D.p ω' * X ω' * (D.p ω * h ω * (fibreMass D κ ω)⁻¹)
      else 0) = D.p ω' * X ω' * (h ω' * (fibreMass D κ ω')⁻¹ * fibreMass D κ ω') := by
    have := sum_fibre_const D κ (fun ω => h ω * (fibreMass D κ ω)⁻¹)
      (fun x y hxy => by dsimp only; rw [hh x y hxy, fibreMass_congr D κ hxy]) ω'
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : κ ω = κ ω'
    · rw [if_pos hω.symm, if_pos hω]; ring
    · rw [if_neg (Ne.symm hω), if_neg hω, mul_zero]
  rw [hin]
  have := p_mul_inv_fibreMass_mul D κ ω'
  calc D.p ω' * X ω' * (h ω' * (fibreMass D κ ω')⁻¹ * fibreMass D κ ω')
      = (D.p ω' * (fibreMass D κ ω')⁻¹ * fibreMass D κ ω') * (h ω' * X ω') := by ring
    _ = D.p ω' * (h ω' * X ω') := by rw [this]

/-- **Tower property.** [`E[E[X | κ]] = E[X]`](goal). -/
theorem E_fibreE (X : Ω → ℝ) : D.E (fibreE D κ X) = D.E X := by
  have := E_mul_fibreE D κ (fun _ => 1) (fun _ _ _ => rfl) X
  simpa using this

/-- The residual `X − E[X | κ]` is orthogonal to [every `κ`-measurable `h`](hyp:hh): [`E[(X −
E[X|κ]) · h] = 0`](goal). -/
theorem E_sub_fibreE_mul (X h : Ω → ℝ) (hh : FibreConst κ h) :
    D.E (fun ω => (X ω - fibreE D κ X ω) * h ω) = 0 := by
  have h1 := E_mul_fibreE D κ h hh X
  have : D.E (fun ω => (X ω - fibreE D κ X ω) * h ω)
      = D.E (fun ω => h ω * X ω) - D.E (fun ω => h ω * fibreE D κ X ω) := by
    rw [← FiniteDesign.E_sub]; exact D.E_congr fun ω => by ring
  rw [this, h1, sub_self]

/-- **Pythagoras.** For [a `κ`-measurable `Y`](hyp:hY), [`E(X − Y)² = E(X − E[X|κ])² +
E(E[X|κ] − Y)²`](goal). -/
theorem E_sq_sub_eq_add (X Y : Ω → ℝ) (hY : FibreConst κ Y) :
    D.E (fun ω => (X ω - Y ω) ^ 2)
      = D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2) + D.E (fun ω => (fibreE D κ X ω - Y ω) ^ 2) := by
  have hc : FibreConst κ (fun ω => fibreE D κ X ω - Y ω) := fun x y h => by
    dsimp only
    rw [fibreConst_fibreE D κ X x y h, hY x y h]
  have h0 := E_sub_fibreE_mul D κ X _ hc
  have : D.E (fun ω => (X ω - Y ω) ^ 2)
      = D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2)
        + (D.E (fun ω => (fibreE D κ X ω - Y ω) ^ 2)
          + 2 * D.E (fun ω => (X ω - fibreE D κ X ω) * (fibreE D κ X ω - Y ω))) := by
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_add, ← FiniteDesign.E_add]
    exact D.E_congr fun ω => by ring
  rw [this, h0]; ring

/-- [The conditional expectation minimizes the mean squared error](goal) among [`κ`-measurable
predictors](hyp:hY). -/
theorem E_sq_sub_fibreE_le (X Y : Ω → ℝ) (hY : FibreConst κ Y) :
    D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2) ≤ D.E (fun ω => (X ω - Y ω) ^ 2) := by
  rw [E_sq_sub_eq_add D κ X Y hY]
  linarith [D.E_nonneg (X := fun ω => (fibreE D κ X ω - Y ω) ^ 2) fun ω => sq_nonneg _]

/-- `E(X − E[X|κ])² = E X² − E (E[X|κ])²`. -/
lemma E_sq_sub_fibreE (X : Ω → ℝ) :
    D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2)
      = D.E (fun ω => X ω ^ 2) - D.E (fun ω => fibreE D κ X ω ^ 2) := by
  have h1 := E_mul_fibreE D κ (fibreE D κ X) (fibreConst_fibreE D κ X) X
  have : D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2)
      = D.E (fun ω => X ω ^ 2) + D.E (fun ω => fibreE D κ X ω * fibreE D κ X ω)
        - 2 * D.E (fun ω => fibreE D κ X ω * X ω) := by
    rw [← FiniteDesign.E_const_mul, ← FiniteDesign.E_add, ← FiniteDesign.E_sub]
    exact D.E_congr fun ω => by ring
  rw [this, ← h1]
  have : D.E (fun ω => fibreE D κ X ω ^ 2) = D.E (fun ω => fibreE D κ X ω * fibreE D κ X ω) :=
    D.E_congr fun ω => by ring
  rw [this]; ring

end Fibre

/-! ### The fibre pair: `ω` and a redraw of `ω` within its fibre -/

section Pair

variable (D : FiniteDesign Ω) (κ : Ω → β)

/-- [The expectation of `F(ω, ω')`](goal) where `ω ∼` [the design](hyp:D) and, given `ω`, `ω'`
is an independent draw from the law of `ω` given [`κ(ω)`](hyp:κ). Its density is
`p(ω) p(ω') 1{κ ω = κ ω'} / P(κ = κ ω)`. -/
noncomputable def pairE (F : Ω → Ω → ℝ) : ℝ :=
  ∑ ω, ∑ ω', if κ ω' = κ ω then D.p ω * D.p ω' * (fibreMass D κ ω)⁻¹ * F ω ω' else 0

lemma pairE_add (F G : Ω → Ω → ℝ) :
    pairE D κ (fun x y => F x y + G x y) = pairE D κ F + pairE D κ G := by
  unfold pairE; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs <;> ring

lemma pairE_const_mul (c : ℝ) (F : Ω → Ω → ℝ) :
    pairE D κ (fun x y => c * F x y) = c * pairE D κ F := by
  unfold pairE; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  split_ifs <;> ring

/-- **Exchangeability** (Park & Wager, Lemma 3): [`(ω, ω')` has the law of `(ω', ω)`](goal). -/
theorem pairE_comm (F : Ω → Ω → ℝ) : pairE D κ F = pairE D κ (fun x y => F y x) := by
  unfold pairE
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases h : κ ω = κ ω'
  · rw [if_pos h, if_pos h.symm, fibreMass_congr D κ h]; ring
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- A function of the first coordinate: [`E F(ω) = E F`](goal). -/
theorem pairE_fst (F : Ω → ℝ) : pairE D κ (fun x _ => F x) = D.E F := by
  unfold pairE FiniteDesign.E
  refine Finset.sum_congr rfl fun ω _ => ?_
  have := sum_fibre_const D κ (fun _ => D.p ω * (fibreMass D κ ω)⁻¹ * F ω) (fun _ _ _ => rfl) ω
  calc (∑ ω', if κ ω' = κ ω then D.p ω * D.p ω' * (fibreMass D κ ω)⁻¹ * F ω else 0)
      = ∑ ω', if κ ω' = κ ω then D.p ω' * (D.p ω * (fibreMass D κ ω)⁻¹ * F ω) else 0 :=
        Finset.sum_congr rfl fun ω' _ => by split_ifs <;> ring
    _ = (D.p ω * (fibreMass D κ ω)⁻¹ * fibreMass D κ ω) * F ω := by rw [this]; ring
    _ = D.p ω * F ω := by rw [p_mul_inv_fibreMass_mul]

/-- The cross moment: [`E[X(ω) X(ω')] = E[(E[X|κ])²]`](goal). -/
theorem pairE_mul (X : Ω → ℝ) :
    pairE D κ (fun x y => X x * X y) = D.E (fun ω => fibreE D κ X ω ^ 2) := by
  have h1 := E_mul_fibreE D κ (fibreE D κ X) (fibreConst_fibreE D κ X) X
  have h2 : pairE D κ (fun x y => X x * X y) = D.E (fun ω => X ω * fibreE D κ X ω) := by
    unfold pairE FiniteDesign.E fibreE
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> ring
  rw [h2, D.E_congr (fun ω => mul_comm (X ω) (fibreE D κ X ω)), ← h1]
  exact D.E_congr fun ω => by ring

/-- **The fibre-redraw identity** (Park & Wager, Lemma S6 and the core of Lemma 4): [`E(X(ω) −
X(ω'))² = 2 E(X − E[X|κ])²`](goal). -/
theorem pairE_sq_sub (X : Ω → ℝ) :
    pairE D κ (fun x y => (X x - X y) ^ 2) = 2 * D.E (fun ω => (X ω - fibreE D κ X ω) ^ 2) := by
  have hsplit : (fun x y => (X x - X y) ^ 2)
      = fun x y => X x ^ 2 + (X y ^ 2 + (-2) * (X x * X y)) := by
    funext x y; ring
  rw [hsplit, pairE_add, pairE_add, pairE_const_mul, pairE_fst, pairE_comm D κ (fun _ y => X y ^ 2),
    pairE_fst, pairE_mul, E_sq_sub_fibreE]
  ring

end Pair

/-! ### Kernels, Dirichlet forms and the Poincaré inequality -/

section Kernel

variable (D : FiniteDesign Ω) (P : Ω → Ω → ℝ)

/-- [The Dirichlet form](goal) `½ E(f(W) − f(W'))² = ½ ∑ π(w) P(w, w') (f w − f w')²` of [a
kernel](hyp:P) started from [the design](hyp:D), for [a statistic](hyp:f). -/
noncomputable def dirichlet (f : Ω → ℝ) : ℝ :=
  (1 / 2) * ∑ w, ∑ w', D.p w * P w w' * (f w - f w') ^ 2

/-- [Detailed balance](goal) `π(w) P(w, w') = π(w') P(w', w)` for [a kernel](hyp:P) and [a
design](hyp:D). -/
def IsReversible : Prop := ∀ w w', D.p w * P w w' = D.p w' * P w' w

/-- [The rows of the kernel sum to one on the support](goal) of [the design](hyp:D). -/
def IsStochasticOn : Prop := ∀ w, D.p w ≠ 0 → ∑ w', P w w' = 1

/-- [`λ` is a Poincaré constant](goal) of [a kernel](hyp:P) under [a design](hyp:D): `λ Var f ≤
½ E(f(W) − f(W'))²` for every statistic `f`. -/
def IsPoincareConst (lam : ℝ) : Prop := ∀ f : Ω → ℝ, lam * D.Var f ≤ dirichlet D P f

/-- [The best Poincaré constant](goal) of [a kernel](hyp:P) under [a design](hyp:D) (the
variational spectral gap): the supremum of all Poincaré constants. -/
noncomputable def poincareGap : ℝ := sSup {lam | IsPoincareConst D P lam}

lemma dirichlet_nonneg (hP : ∀ w w', 0 ≤ D.p w * P w w') (f : Ω → ℝ) : 0 ≤ dirichlet D P f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun w' _ =>
    mul_nonneg (hP w w') (sq_nonneg _))

/-- For [a kernel with nonnegative weighted entries](hyp:hP), [the best Poincaré constant is a
Poincaré constant](goal). (If every statistic has zero variance, every `λ` is one and the gap is
`sSup ℝ = 0`.) -/
theorem isPoincareConst_poincareGap (hP : ∀ w w', 0 ≤ D.p w * P w w') :
    IsPoincareConst D P (poincareGap D P) := by
  set s := {lam | IsPoincareConst D P lam}
  have h0 : (0 : ℝ) ∈ s := fun f => by rw [zero_mul]; exact dirichlet_nonneg D P hP f
  by_cases hb : BddAbove s
  · intro f
    rcases (D.E_nonneg (X := fun z => (f z - D.E f) ^ 2) fun z => sq_nonneg _).lt_or_eq with hv | hv
    · have hv' : 0 < D.Var f := hv
      have : poincareGap D P ≤ dirichlet D P f / D.Var f :=
        csSup_le ⟨0, h0⟩ fun lam hlam => (le_div_iff₀ hv').mpr (hlam f)
      exact (le_div_iff₀ hv').mp this
    · have hv' : D.Var f = 0 := hv.symm
      rw [hv', mul_zero]; exact dirichlet_nonneg D P hP f
  · have : poincareGap D P = 0 := Real.sSup_of_not_bddAbove hb
    rw [this]; exact h0

/-- [Every Poincaré constant is at most the best one](goal), when [some statistic has positive
variance](hyp:hf). -/
theorem le_poincareGap {lam : ℝ} (h : IsPoincareConst D P lam) {f : Ω → ℝ}
    (hf : 0 < D.Var f) : lam ≤ poincareGap D P :=
  le_csSup ⟨dirichlet D P f / D.Var f, fun _ hl => (le_div_iff₀ hf).mpr (hl f)⟩ h

/-- **The Dirichlet form of a reversible kernel.** For [a reversible](hyp:hrev) kernel [whose
rows sum to one on the support](hyp:hsto), [`½ E(f(W) − f(W'))² = E[f²] − E[f · Pf]`](goal),
i.e. `⟨f, (I − P) f⟩_π`. -/
theorem dirichlet_eq (hrev : IsReversible D P) (hsto : IsStochasticOn D P) (f : Ω → ℝ) :
    dirichlet D P f = D.E (fun w => f w ^ 2) - D.E (fun w => f w * ∑ w', P w w' * f w') := by
  have hrow : ∀ w, D.p w * ∑ w', P w w' = D.p w := by
    intro w
    by_cases h : D.p w = 0
    · rw [h, zero_mul]
    · rw [hsto w h, mul_one]
  -- the two squared terms each give `E f²`
  have hA : ∑ w, ∑ w', D.p w * P w w' * f w ^ 2 = D.E (fun w => f w ^ 2) := by
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hrow]
  have hB : ∑ w, ∑ w', D.p w * P w w' * f w' ^ 2 = D.E (fun w => f w ^ 2) := by
    rw [Finset.sum_comm]
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w' _ => ?_
    have : ∑ w, D.p w * P w w' * f w' ^ 2 = (D.p w' * ∑ w, P w' w) * f w' ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [hrev w w']
    rw [this, hrow]
  have hC : ∑ w, ∑ w', D.p w * P w w' * (f w * f w')
      = D.E (fun w => f w * ∑ w', P w w' * f w') := by
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ => by ring
  unfold dirichlet
  have : ∑ w, ∑ w', D.p w * P w w' * (f w - f w') ^ 2
      = ∑ w, ∑ w', D.p w * P w w' * f w ^ 2 + ∑ w, ∑ w', D.p w * P w w' * f w' ^ 2
        - 2 * ∑ w, ∑ w', D.p w * P w w' * (f w * f w') := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w' _ => by ring
  rw [this, hA, hB, hC]; ring

/-- **Poincaré inequality from a spectral gap** (Park & Wager, Lemma 2; Levin–Peres Lemma 13.7).
Let [the kernel be reversible](hyp:hrev) with [rows summing to one on the support](hyp:hsto), and
let `φ_k` be [eigenfunctions](hyp:heig) (`Pφ_k = θ_k φ_k` on the support) that [expand every
statistic on the support](hyp:hexp) (`f = ∑ₖ ⟨f, φ_k⟩_π φ_k`), with [`φ_{k₀} = 1`](hyp:hφ0) and
[every other eigenvalue at most `1 − λ`](hyp:hgap). Then [`λ` is a Poincaré constant: `λ Var f ≤
½ E(f(W) − f(W'))²`](goal). With `θ` sorted, `λ = 1 − θ₂` is the spectral gap. -/
theorem poincare_of_eigen {K : Type*} [Fintype K] [DecidableEq K] (hrev : IsReversible D P)
    (hsto : IsStochasticOn D P) (φ : K → Ω → ℝ) (θ : K → ℝ) (k₀ : K) (hφ0 : ∀ w, φ k₀ w = 1)
    (heig : ∀ k w, D.p w ≠ 0 → ∑ w', P w w' * φ k w' = θ k * φ k w)
    (hexp : ∀ (f : Ω → ℝ) w, D.p w ≠ 0 → f w = ∑ k, D.E (fun v => f v * φ k v) * φ k w)
    (lam : ℝ) (hgap : ∀ k, k ≠ k₀ → θ k ≤ 1 - lam) :
    IsPoincareConst D P lam := by
  intro f
  set c : K → ℝ := fun k => D.E (fun v => f v * φ k v) with hc
  -- `P(w, w') = 0` off the support when `π(w) ≠ 0`
  have hoff : ∀ w w', D.p w ≠ 0 → D.p w' = 0 → P w w' = 0 := by
    intro w w' hw hw'
    have := hrev w w'
    rw [hw', zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hw
  -- `Pf = ∑ₖ cₖ θₖ φₖ` on the support
  have hPf : ∀ w, D.p w ≠ 0 → ∑ w', P w w' * f w' = ∑ k, c k * θ k * φ k w := by
    intro w hw
    have : ∀ w', P w w' * f w' = ∑ k, c k * (P w w' * φ k w') := by
      intro w'
      by_cases hw' : D.p w' = 0
      · rw [hoff w w' hw hw']; simp
      · rw [hexp f w' hw', Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun w' _ => this w', Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, heig k w hw]; ring
  -- `E[g · ∑ₖ aₖ φₖ] = ∑ₖ aₖ ⟨g, φₖ⟩` when the sum represents `g`-weighted functions on the support
  have hE : ∀ a : K → ℝ, D.E (fun w => f w * ∑ k, a k * φ k w) = ∑ k, a k * c k := by
    intro a
    unfold FiniteDesign.E
    simp only [hc, FiniteDesign.E, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun w _ => by ring
  -- `E[f²] = ∑ cₖ²`, `E[f Pf] = ∑ θₖ cₖ²`
  have hff : D.E (fun w => f w ^ 2) = ∑ k, c k * c k := by
    rw [← hE c]
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : D.p w = 0
    · rw [hw, zero_mul, zero_mul]
    · dsimp only
      conv_lhs => rw [sq]; arg 2; arg 2; rw [hexp f w hw]
  have hfPf : D.E (fun w => f w * ∑ w', P w w' * f w') = ∑ k, c k * θ k * c k := by
    rw [← hE (fun k => c k * θ k)]
    unfold FiniteDesign.E
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : D.p w = 0
    · rw [hw, zero_mul, zero_mul]
    · dsimp only
      rw [hPf w hw]
  have hc0 : c k₀ = D.E f := by
    simp only [hc, hφ0, mul_one]
  have hθ0 : θ k₀ = 1 := by
    obtain ⟨w, -, hw⟩ : ∃ w ∈ (Finset.univ : Finset Ω), D.p w ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [D.p_sum]; exact one_ne_zero)
    have := heig k₀ w hw
    simp only [hφ0, mul_one] at this
    rw [← this]
    exact hsto w hw
  rw [dirichlet_eq D P hrev hsto, hff, hfPf, FiniteDesign.Var_eq, hff, ← hc0]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ (fun k => c k * θ k * c k) (Finset.mem_univ k₀), hθ0]
  have : ∀ k ∈ (Finset.univ : Finset K).erase k₀, lam * (c k * c k) ≤ c k * c k - c k * θ k * c k :=
    fun k hk => by
      have := hgap k (Finset.ne_of_mem_erase hk)
      nlinarith [mul_self_nonneg (c k)]
  have hsum := Finset.sum_le_sum this
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  nlinarith [hsum]

end Kernel

end ExperimentLib
