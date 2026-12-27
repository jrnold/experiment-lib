module

public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.Optimization.OnlineConvex.FTRL

/-!
# Dual averaging with a strongly convex regularizer

Dual averaging moves to the minimizer of `⟪ḡ, b⟫ + Ψ b`, where `ḡ` is the average of the
subgradients so far. Iterates are numbered from zero, so `β t` answers to the gradients
`g 0, …, g (t - 1)`, and `β 0` is arbitrary.

## Main definitions

* `IsDualAveraging`: the iterates of dual averaging.

## Main results

* `IsDualAveraging.norm_sq_add_sum_le`: a pathwise bound on the distance of an iterate to a
  comparison point, plus the regret. It holds for every starting point.
* `integral_norm_sq_sub_le`: the bound in mean square.

## References

* Xiao, "Dual averaging methods for regularized stochastic learning and online optimization" (2010),
  treats the same method started at the minimizer of `Ψ`.
* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace ExperimentLib.Optimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Set E} {Ψ : E → ℝ} {σ : ℝ} {g β : ℕ → E}

/-- [The iterates of dual averaging](goal) on `M` with regularizer `Ψ` and gradients `g`: after the
first, each minimizes `⟪ḡ, b⟫ + Ψ b` over `M`, for the average `ḡ` of the gradients so far. -/
structure IsDualAveraging (M : Set E) (Ψ : E → ℝ) (g β : ℕ → E) : Prop where
  mem : ∀ t, β t ∈ M
  min : ∀ t : ℕ, IsMinOn (fun b => ⟪((t : ℝ) + 1)⁻¹ • ∑ r ∈ range (t + 1), g r, b⟫ + Ψ b) M
    (β (t + 1))

/-- The objective multiplied by the number of steps. -/
noncomputable def cumObj (Ψ : E → ℝ) (g : ℕ → E) (s : ℕ) (b : E) : ℝ :=
  ⟪∑ r ∈ range s, g r, b⟫ + s * Ψ b

theorem cumObj_succ (s : ℕ) (b : E) :
    cumObj Ψ g (s + 1) b = cumObj Ψ g s b + ⟪g s, b⟫ + Ψ b := by
  simp only [cumObj, sum_range_succ, inner_add_left]
  push_cast
  ring

theorem strongConvexOn_cumObj (hΨ : StrongConvexOn M σ Ψ) (s : ℕ) :
    StrongConvexOn M (s * σ) (cumObj Ψ g s) := by
  refine ⟨hΨ.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := mul_le_mul_of_nonneg_left (hΨ.2 hx hy ha hb hab) (Nat.cast_nonneg (α := ℝ) s)
  simp only [cumObj, inner_add_right, inner_smul_right, smul_eq_mul] at this ⊢
  linarith

theorem IsDualAveraging.isMinOn_cumObj (h : IsDualAveraging M Ψ g β) (t : ℕ) :
    IsMinOn (cumObj Ψ g (t + 1)) M (β (t + 1)) := by
  intro b hb
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left (h.min t hb) ht.le
  simp only [inner_smul_left, conj_trivial, mul_add, mul_inv_cancel_left₀ ht.ne'] at this
  simpa [cumObj] using this

/-- Strong convexity at an iterate. -/
theorem IsDualAveraging.cumObj_add_le (h : IsDualAveraging M Ψ g β) (hΨ : StrongConvexOn M σ Ψ)
    (t : ℕ) {b : E} (hb : b ∈ M) :
    cumObj Ψ g (t + 1) (β (t + 1)) + ((t : ℝ) + 1) * σ / 2 * ‖b - β (t + 1)‖ ^ 2 ≤
      cumObj Ψ g (t + 1) b := by
  have := _root_.Optimization.le_of_isMinOn_strongConvexOn (strongConvexOn_cumObj hΨ (t + 1))
    (h.mem (t + 1)) (h.isMinOn_cumObj t) hb
  push_cast at this
  exact this

theorem IsDualAveraging.le_cumObj (h : IsDualAveraging M Ψ g β) (hΨ : StrongConvexOn M σ Ψ)
    (hσ : 0 < σ) (k : ℕ) :
    ⟪g 0, β 1⟫ + Ψ (β (k + 1)) + ∑ i ∈ range k, (⟪g (i + 1), β (i + 1)⟫ + Ψ (β (i + 1)) -
      ‖g (i + 1)‖ ^ 2 / (2 * ((i : ℝ) + 1) * σ)) ≤ cumObj Ψ g (k + 1) (β (k + 1)) := by
  induction k with
  | zero => simp [cumObj]
  | succ k ih =>
    rw [sum_range_succ, cumObj_succ]
    have h1 := h.cumObj_add_le hΨ k (h.mem (k + 2))
    set d := β (k + 2) - β (k + 1) with hd
    have h2 : ⟪g (k + 1), β (k + 2)⟫ = ⟪g (k + 1), β (k + 1)⟫ + ⟪g (k + 1), d⟫ := by
      rw [← inner_add_right, hd, add_sub_cancel]
    have hc : 0 < ((k : ℝ) + 1) * σ := by positivity
    have h3 : -(‖g (k + 1)‖ ^ 2 / (2 * ((k : ℝ) + 1) * σ)) ≤
        ⟪g (k + 1), d⟫ + ((k : ℝ) + 1) * σ / 2 * ‖d‖ ^ 2 := by
      have h4 := (abs_le.1 (abs_real_inner_le_norm (g (k + 1)) d)).1
      have h5 : ‖g (k + 1)‖ ^ 2 / (2 * ((k : ℝ) + 1) * σ) - ‖g (k + 1)‖ * ‖d‖ +
          ((k : ℝ) + 1) * σ / 2 * ‖d‖ ^ 2 =
          (‖g (k + 1)‖ - ((k : ℝ) + 1) * σ * ‖d‖) ^ 2 / (2 * (((k : ℝ) + 1) * σ)) := by
        field_simp
        ring
      have h6 : 0 ≤ (‖g (k + 1)‖ - ((k : ℝ) + 1) * σ * ‖d‖) ^ 2 / (2 * (((k : ℝ) + 1) * σ)) := by
        positivity
      linarith
    change _ ≤ cumObj Ψ g (k + 1) (β (k + 2)) + ⟪g (k + 1), β (k + 2)⟫ + Ψ (β (k + 2))
    change _ + Ψ (β (k + 2)) + _ ≤ _
    rw [h2]
    linarith

/-- **A pathwise bound for dual averaging.** For [a `σ`-strongly convex regularizer](hyp:hΨ) and
[any point `b`](hyp:hb), [the distance of the iterate `β (k + 1)` to `b`, plus the regret of the
earlier iterates against `b`, is at most the terms of the first gradient and the squared gradient
norms](goal). The start `β 0` enters only through the gradient `g 0`. -/
theorem IsDualAveraging.norm_sq_add_sum_le (h : IsDualAveraging M Ψ g β)
    (hΨ : StrongConvexOn M σ Ψ) (hσ : 0 < σ) {b : E} (hb : b ∈ M) (k : ℕ) :
    ((k : ℝ) + 1) * σ / 2 * ‖β (k + 1) - b‖ ^ 2 +
        ∑ i ∈ range k, (⟪g (i + 1), β (i + 1) - b⟫ + Ψ (β (i + 1)) - Ψ b) ≤
      ⟪g 0, b - β 1⟫ + Ψ b - Ψ (β (k + 1)) +
        ∑ i ∈ range k, ‖g (i + 1)‖ ^ 2 / (2 * ((i : ℝ) + 1) * σ) := by
  have h1 := h.le_cumObj hΨ hσ k
  have h2 := h.cumObj_add_le hΨ k hb
  have h3 : cumObj Ψ g (k + 1) b =
      ⟪g 0, b⟫ + ∑ i ∈ range k, ⟪g (i + 1), b⟫ + (k + 1) * Ψ b := by
    simp only [cumObj, sum_range_succ', inner_add_left, sum_inner]
    push_cast
    ring
  rw [norm_sub_rev]
  simp only [inner_sub_right, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul] at h1 ⊢
  linarith

/-- **The bound in mean square.** Suppose that [the regret terms have nonnegative mean](hyp:hT0),
[the squared gradient norms have mean at most `G`](hyp:hg), and [the first gradient's terms are at
most `R`](hyp:hR). Then [the mean squared distance to `b` is bounded as displayed](goal), with the
harmonic number `H_k`. -/
theorem integral_norm_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g β : ℕ → Ω → E} (h : ∀ ω, IsDualAveraging M Ψ (g · ω) (β · ω))
    (hΨ : StrongConvexOn M σ Ψ) (hσ : 0 < σ) {b : E} (hb : b ∈ M) {k : ℕ} {R : Ω → ℝ} {G : ℝ}
    (hβi : Integrable (fun ω => ‖β (k + 1) ω - b‖ ^ 2) P)
    (hT : ∀ i, Integrable (fun ω => ⟪g (i + 1) ω, β (i + 1) ω - b⟫ + Ψ (β (i + 1) ω) - Ψ b) P)
    (hT0 : ∀ i, 0 ≤ ∫ ω, (⟪g (i + 1) ω, β (i + 1) ω - b⟫ + Ψ (β (i + 1) ω) - Ψ b) ∂P)
    (hgi : ∀ i, Integrable (fun ω => ‖g (i + 1) ω‖ ^ 2) P)
    (hg : ∀ i, ∫ ω, ‖g (i + 1) ω‖ ^ 2 ∂P ≤ G) (hRi : Integrable R P)
    (hR : ∀ ω, ⟪g 0 ω, b - β 1 ω⟫ + Ψ b - Ψ (β (k + 1) ω) ≤ R ω) :
    ((k : ℝ) + 1) * σ / 2 * ∫ ω, ‖β (k + 1) ω - b‖ ^ 2 ∂P ≤
      ∫ ω, R ω ∂P + G / (2 * σ) * (harmonic k : ℝ) := by
  have hs1 := integrable_finsetSum (range k) fun i _ => hT i
  have hs2 := integrable_finsetSum (range k) fun i _ =>
    (hgi i).div_const (2 * ((i : ℝ) + 1) * σ)
  have key := integral_mono ((hβi.const_mul (((k : ℝ) + 1) * σ / 2)).add hs1) (hRi.add hs2)
    fun ω => ((h ω).norm_sq_add_sum_le hΨ hσ hb k).trans (add_le_add_left (hR ω) _)
  simp only [Pi.add_apply] at key
  rw [integral_add (hβi.const_mul _) hs1, integral_add hRi hs2, integral_const_mul,
    integral_finsetSum _ fun i _ => hT i,
    integral_finsetSum _ fun i _ => (hgi i).div_const _] at key
  have h1 := sum_nonneg fun i (_ : i ∈ range k) => hT0 i
  have h2 : ∑ i ∈ range k, ∫ ω, ‖g (i + 1) ω‖ ^ 2 / (2 * ((i : ℝ) + 1) * σ) ∂P ≤
      G / (2 * σ) * (harmonic k : ℝ) := by
    rw [harmonic]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (hg i) (by positivity)).trans (le_of_eq ?_)
    field_simp
  linarith

end ExperimentLib.Optimization
