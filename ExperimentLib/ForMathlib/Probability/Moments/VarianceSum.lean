/-
# The variance of a weighted sum of pairwise independent variables

`Var(∑ᵢ cᵢ Xᵢ) = ∑ᵢ cᵢ² Var(Xᵢ)` for pairwise independent square-integrable `Xᵢ`. Mathlib's
`ProbabilityTheory.IndepFun.variance_sum` is the unweighted case; this is the form in which
the variance of a difference of sample means is computed.

## Main results

* `ProbabilityTheory.IndepFun.variance_sum_mul`: `Var(∑ᵢ cᵢ Xᵢ) = ∑ᵢ cᵢ² Var(Xᵢ)`.

## References

* Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of Measuring Online Ad
  Effectiveness" (SSRN 2620078, 2017), Web Appendix B, proof of Lemma 2.
-/
module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Variance of a weighted sum.** For pairwise independent `Xᵢ ∈ L²` and weights `cᵢ`,
`Var(∑_{i ∈ s} cᵢ Xᵢ) = ∑_{i ∈ s} cᵢ² Var(Xᵢ)`. -/
theorem IndepFun.variance_sum_mul {X : ι → Ω → ℝ} {s : Finset ι} (c : ι → ℝ)
    (hs : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h : Set.Pairwise ↑s fun i j => IndepFun (X i) (X j) μ) :
    variance (fun ω ↦ ∑ i ∈ s, c i * X i ω) μ = ∑ i ∈ s, c i ^ 2 * variance (X i) μ := by
  have hs' : ∀ i ∈ s, MemLp (fun ω ↦ c i * X i ω) 2 μ := fun i hi ↦ (hs i hi).const_mul (c i)
  have h' : Set.Pairwise ↑s fun i j => IndepFun (fun ω ↦ c i * X i ω) (fun ω ↦ c j * X j ω) μ :=
    fun i hi j hj hij ↦
      (h hi hj hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j))
  have hsum := IndepFun.variance_sum hs' h'
  have hfun : (∑ i ∈ s, fun ω ↦ c i * X i ω) = fun ω ↦ ∑ i ∈ s, c i * X i ω := by
    ext ω; simp
  rw [hfun] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ variance_const_mul (c i) (X i) μ

end ProbabilityTheory
