/-
# Integrals against a finite-valued random variable, fibre by fibre

For a random variable `X` with finitely many values and an integrable `f`, the integral of
`g(X) f` splits over the fibres `{X = x}`:
`∫ g(X) f dμ = ∑ₓ μ(X = x) · g(x) · ⨍_{X = x} f dμ`.
The set average `⨍_{X = x} f` is the elementary conditional mean `E[f | X = x]`, so this is the
tower property for a discrete conditioning variable, stated without conditional expectations.

## Main results

* `MeasureTheory.integral_comp_mul_eq_sum_setAverage`: the fibre decomposition above.
* `MeasureTheory.integral_eq_sum_setAverage`: the case `g = 1`.
* `MeasureTheory.setAverage_comp_mul_fiber`: on a fibre, `g(X)` is the constant `g(x)`.
-/
module

public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

open MeasureTheory Set

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Tower property over the fibres of a finite-valued map.** For [a finite measure](hyp:μ),
[a measurable `X` with finitely many values](hyp:hX) and [an integrable `f`](hyp:hf),
[`∫ g(X) f dμ = ∑ₓ μ(X = x) · (g(x) · ⨍_{X = x} f dμ)`](goal). -/
theorem integral_comp_mul_eq_sum_setAverage [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {f : Ω → ℝ} (hf : Integrable f μ) (g : α → ℝ) :
    ∫ ω, g (X ω) * f ω ∂μ =
      ∑ x, μ.real (X ⁻¹' {x}) * (g x * ⨍ ω in X ⁻¹' {x}, f ω ∂μ) := by
  have hpt : (fun ω => g (X ω) * f ω) =
      fun ω => ∑ x, (X ⁻¹' {x}).indicator (fun ω => g x * f ω) ω := by
    funext ω
    rw [Finset.sum_eq_single (X ω)]
    · simp [Set.indicator_of_mem]
    · intro x _ hx
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hx) _
    · simp
  rw [hpt, integral_finsetSum _ fun x _ =>
    (hf.const_mul (g x)).indicator (hX (measurableSet_singleton x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator (hX (measurableSet_singleton x)), integral_const_mul,
    ← measure_smul_setAverage _ (measure_ne_top μ _), smul_eq_mul]
  ring

/-- [The integral of `f`](goal) is `∑ₓ μ(X = x) · ⨍_{X = x} f dμ` for [a measurable
finite-valued `X`](hyp:hX) and [an integrable `f`](hyp:hf). -/
theorem integral_eq_sum_setAverage [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    ∫ ω, f ω ∂μ = ∑ x, μ.real (X ⁻¹' {x}) * ⨍ ω in X ⁻¹' {x}, f ω ∂μ := by
  have := integral_comp_mul_eq_sum_setAverage hX hf (fun _ => 1)
  simpa using this

omit [Fintype α] in
/-- On the fibre `{X = x}`, [the average of `g(X) f` is `g(x)` times the average of
`f`](goal). -/
theorem setAverage_comp_mul_fiber {X : Ω → α} (hX : Measurable X) (g : α → ℝ) (f : Ω → ℝ)
    (x : α) :
    ⨍ ω in X ⁻¹' {x}, g (X ω) * f ω ∂μ = g x * ⨍ ω in X ⁻¹' {x}, f ω ∂μ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  rw [setIntegral_congr_fun (g := fun ω => g x * f ω) (hX (measurableSet_singleton x))
    (fun ω hω => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; rw [hω])]
  rw [integral_const_mul]; ring

end MeasureTheory
