module

public import Causalean.Stat.FiniteDesign.DesignCore
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Equations (1) and (2) and the conservativeness claim of §3.3

[saintjacques2019egoclusters], §3.3, writes an ego's outcome as `Y_i(Z_i, p_i)`, a function of
the proportion `p_i` of its peers that are treated. With `f x = Y_i(1, x)`, a loss rate `α`
and a platform treatment probability `p`, the paper wants the ideal effect (1),
`f 1 - f 0`, says it in fact estimates (2), `f (1 - α (1 - p)) - f (α p)`, and says that when
`f` is increasing (1) is always larger in absolute value than (2), so the test is conservative.

In the design, a treated-arm ego has `p_i = (1 - α) + α q` and a control-arm ego `p_i = α q`,
where `q` is the random treated share of the ego's lost alters, with the same law in both arms
(`EgoClustering.peerShare_assign` in `Exposure.lean`). So what the arm comparison estimates is
`armContrast D f α q = E f((1 - α) + α q) - E f(α q)`.

## Main definitions

* `idealEffect f`: equation (1).
* `feasibleEffect f α p`: equation (2) as printed.
* `armContrast D f α q`: the expected arm contrast the design actually targets.

## Main results

* `armContrast_eq_feasibleEffect_of_affine`: (2) is the target when `f` is affine and
  `E q = p`.
* `feasibleEffect_counterexample`: for `f x = x³`, `α = p = 1/2` and `q` a fair coin, the target
  is `1/2` but (2) is `13/32`.
* `abs_feasibleEffect_le_abs_idealEffect`, `abs_feasibleEffect_lt_abs_idealEffect`: the
  printed comparison of (1) and (2), weakly for monotone `f`, strictly for strictly increasing
  `f` and `α > 0`; `feasibleEffect_eq_idealEffect_of_zero` is the equality at `α = 0`.
* `armContrast_mem_Icc`: for monotone `f`, `0 ≤ armContrast ≤ f 1 - f 0` for every law of `q`,
  so the conservativeness conclusion holds for the actual target without linearity.

## References

* [saintjacques2019egoclusters]
-/

@[expose] public section

open scoped BigOperators
open Causalean.Experimentation.DesignBased

namespace SaintJacquesVarshneySimpsonXu

/-- [Equation (1)](goal), the ideal effect `Y_i(1, p_i = 1) - Y_i(1, p_i = 0)` for
[`f x = Y_i(1, x)`](hyp:f). -/
def idealEffect (f : ℝ → ℝ) : ℝ := f 1 - f 0

/-- [Equation (2) as printed](goal): `Y_i(1, 1 - α (1 - p)) - Y_i(1, α p)` for
[`f x = Y_i(1, x)`](hyp:f), [loss rate `α`](hyp:α) and [treatment probability `p`](hyp:p). -/
def feasibleEffect (f : ℝ → ℝ) (α p : ℝ) : ℝ := f (1 - α * (1 - p)) - f (α * p)

/-- The [expected arm contrast](goal) `E f((1 - α) + α q) - E f(α q)` under
[a finite design `D`](hyp:D), for [`f x = Y_i(1, x)`](hyp:f), [loss rate `α`](hyp:α), and
[the treated share `q` of the lost alters](hyp:q). -/
noncomputable def armContrast {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (f : ℝ → ℝ) (α : ℝ)
    (q : Ω → ℝ) : ℝ :=
  D.E (fun ω => f ((1 - α) + α * q ω)) - D.E (fun ω => f (α * q ω))

variable {Ω : Type*} [Fintype Ω]

lemma E_affine (D : FiniteDesign Ω) (a b : ℝ) (q : Ω → ℝ) :
    D.E (fun ω => a + b * q ω) = a + b * D.E q := by
  rw [D.E_add (fun _ => a) (fun ω => b * q ω), D.E_const, D.E_const_mul]

/-- When `f` is affine and the lost alters' treated share has mean `p`, the arm contrast is
equation (2). -/
theorem armContrast_eq_feasibleEffect_of_affine (D : FiniteDesign Ω) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, f x = a + b * x) (α p : ℝ) (q : Ω → ℝ) (hq : D.E q = p) :
    armContrast D f α q = feasibleEffect f α p := by
  unfold armContrast feasibleEffect
  simp only [hf]
  have h1 : D.E (fun ω => a + b * ((1 - α) + α * q ω))
      = D.E (fun ω => (a + b * (1 - α)) + (b * α) * q ω) := D.E_congr fun ω => by ring
  have h2 : D.E (fun ω => a + b * (α * q ω)) = D.E (fun ω => a + (b * α) * q ω) :=
    D.E_congr fun ω => by ring
  rw [h1, h2, E_affine, E_affine, hq]
  ring

/-- The uniform design on `Bool` (a fair coin). -/
noncomputable def fairCoin : FiniteDesign Bool where
  p := fun _ => 1 / 2
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- The `0/1` value of a Boolean. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma bit_true : bit true = 1 := rfl
@[simp] lemma bit_false : bit false = 0 := rfl

lemma fairCoin_E (X : Bool → ℝ) : fairCoin.E X = (X true + X false) / 2 := by
  simp [FiniteDesign.E, fairCoin]; ring

/-- **Equation (2) is not the target.** With `f x = x³` (strictly increasing), `α = p = 1/2`,
and the lost alters' treated share a fair coin (mean `p`), the expected arm contrast is `1/2`
but equation (2) gives `13/32`. -/
theorem feasibleEffect_counterexample :
    StrictMono (fun x : ℝ => x ^ 3) ∧ fairCoin.E bit = 1 / 2 ∧
      armContrast fairCoin (fun x => x ^ 3) (1 / 2) bit = 1 / 2 ∧
      feasibleEffect (fun x => x ^ 3) (1 / 2) (1 / 2) = 13 / 32 := by
  refine ⟨Odd.strictMono_pow (by decide), ?_, ?_, ?_⟩
  · rw [fairCoin_E]; norm_num
  · unfold armContrast; rw [fairCoin_E, fairCoin_E]; norm_num
  · unfold feasibleEffect; norm_num

lemma feasible_args_le {α p : ℝ} (hα1 : α ≤ 1) :
    α * p ≤ 1 - α * (1 - p) := by nlinarith

/-- For monotone `f` and `α, p ∈ [0, 1]`, `0 ≤ (2) ≤ (1)`. -/
lemma feasibleEffect_mem_Icc {f : ℝ → ℝ} (hf : Monotone f) {α p : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ feasibleEffect f α p ∧ feasibleEffect f α p ≤ idealEffect f := by
  unfold feasibleEffect idealEffect
  have h1 := hf (feasible_args_le (p := p) hα1)
  have h2 : f (1 - α * (1 - p)) ≤ f 1 := hf (by nlinarith)
  have h3 : f 0 ≤ f (α * p) := hf (by positivity)
  constructor <;> linarith

/-- **§3.3, as printed (weak form).** For monotone `f` and `α, p ∈ [0, 1]`, equation (1) is at
least as large in absolute value as equation (2). -/
theorem abs_feasibleEffect_le_abs_idealEffect {f : ℝ → ℝ} (hf : Monotone f) {α p : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |feasibleEffect f α p| ≤ |idealEffect f| := by
  obtain ⟨h0, h1⟩ := feasibleEffect_mem_Icc hf hα0 hα1 hp0 hp1
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
  exact h1

/-- The same comparison for antitone `f` (outcomes decreasing in the treated share). -/
theorem abs_feasibleEffect_le_abs_idealEffect_of_antitone {f : ℝ → ℝ} (hf : Antitone f)
    {α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |feasibleEffect f α p| ≤ |idealEffect f| := by
  have h := abs_feasibleEffect_le_abs_idealEffect (f := fun x => -f x)
    (fun x y hxy => neg_le_neg (hf hxy)) hα0 hα1 hp0 hp1
  unfold feasibleEffect idealEffect at h ⊢
  rwa [show -f (1 - α * (1 - p)) - -f (α * p) = -(f (1 - α * (1 - p)) - f (α * p)) by ring,
    show -f 1 - -f 0 = -(f 1 - f 0) by ring, abs_neg, abs_neg] at h

/-- **§3.3, as printed (strict form).** For strictly increasing `f`, `0 < α ≤ 1` and
`p ∈ [0, 1]`, equation (1) is strictly larger in absolute value than equation (2). -/
theorem abs_feasibleEffect_lt_abs_idealEffect {f : ℝ → ℝ} (hf : StrictMono f) {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |feasibleEffect f α p| < |idealEffect f| := by
  obtain ⟨h0, -⟩ := feasibleEffect_mem_Icc hf.monotone hα0.le hα1 hp0 hp1
  have hI : 0 ≤ idealEffect f := by unfold idealEffect; linarith [hf.monotone zero_le_one]
  rw [abs_of_nonneg h0, abs_of_nonneg hI]
  unfold feasibleEffect idealEffect
  have h2 : f (1 - α * (1 - p)) ≤ f 1 := hf.monotone (by nlinarith)
  have h3 : f 0 ≤ f (α * p) := hf.monotone (by positivity)
  rcases lt_or_eq_of_le hp1 with hp | hp
  · have : f (1 - α * (1 - p)) < f 1 := hf (by nlinarith)
    linarith
  · subst hp
    have : f 0 < f (α * 1) := hf (by linarith)
    linarith

/-- At `α = 0` equations (1) and (2) coincide, so "always larger" holds only weakly there. -/
theorem feasibleEffect_eq_idealEffect_of_zero (f : ℝ → ℝ) (p : ℝ) :
    feasibleEffect f 0 p = idealEffect f := by
  simp [feasibleEffect, idealEffect]

/-- **Conservativeness for the actual target.** For monotone `f`, `α ∈ [0, 1]` and any law of
the lost alters' treated share `q ∈ [0, 1]`, the expected arm contrast lies between `0` and the
ideal effect (1). No linearity of `f` and no assumption on the law of `q` is needed. -/
theorem armContrast_mem_Icc (D : FiniteDesign Ω) {f : ℝ → ℝ} (hf : Monotone f) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (q : Ω → ℝ) (hq0 : ∀ ω, 0 ≤ q ω) (hq1 : ∀ ω, q ω ≤ 1) :
    0 ≤ armContrast D f α q ∧ armContrast D f α q ≤ idealEffect f := by
  unfold armContrast
  rw [← D.E_sub]
  have hpt : ∀ ω, 0 ≤ f ((1 - α) + α * q ω) - f (α * q ω) ∧
      f ((1 - α) + α * q ω) - f (α * q ω) ≤ idealEffect f := by
    intro ω
    have hq0' := hq0 ω
    have hq1' := hq1 ω
    have h1 : f (α * q ω) ≤ f ((1 - α) + α * q ω) := hf (by linarith)
    have h2 : f ((1 - α) + α * q ω) ≤ f 1 := hf (by nlinarith)
    have h3 : f 0 ≤ f (α * q ω) := hf (by positivity)
    unfold idealEffect
    constructor <;> linarith
  refine ⟨D.E_nonneg fun ω => (hpt ω).1, ?_⟩
  have h := D.E_nonneg (X := fun ω => idealEffect f - (f ((1 - α) + α * q ω) - f (α * q ω)))
    fun ω => by linarith [(hpt ω).2]
  rw [D.E_sub (fun _ => idealEffect f), D.E_const] at h
  linarith

/-- For monotone `f`, the actual target is at most the ideal effect (1) in absolute value. -/
theorem abs_armContrast_le_abs_idealEffect (D : FiniteDesign Ω) {f : ℝ → ℝ} (hf : Monotone f)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (q : Ω → ℝ) (hq0 : ∀ ω, 0 ≤ q ω)
    (hq1 : ∀ ω, q ω ≤ 1) : |armContrast D f α q| ≤ |idealEffect f| := by
  obtain ⟨h0, h1⟩ := armContrast_mem_Icc D hf hα0 hα1 q hq0 hq1
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
  exact h1

end SaintJacquesVarshneySimpsonXu
