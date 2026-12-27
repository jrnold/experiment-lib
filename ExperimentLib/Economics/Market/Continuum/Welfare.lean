module

public import ExperimentLib.Economics.Market.Continuum.Fairness
public import TauCeti.Analysis.Convex.Separation

/-!
# The second welfare theorem on a measure space of items

When every buyer has positive value for almost every item, each Pareto optimal allocation is an
equilibrium allocation for suitable budgets. Buyers with zero utility get a zero budget. Without
positive values the statement fails, even for two buyers on `[0, 1]`
(`ExperimentLib.GaoKroer.pareto_not_equilibrium`).

## Main results

* `IsParetoOptimal.exists_weights`: Pareto optima maximize a weighted sum of utilities.
* `IsParetoOptimal.exists_isEquilibrium`: the second welfare theorem.

## References

* Gao and Kroer, "Infinite-Dimensional Fisher Markets and Tractable Fair Division" (2021)
  [gao2021infinite].
-/

open MeasureTheory Finset Filter Topology

@[expose] public section

namespace ExperimentLib.Economics.Continuum

variable {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι] {μ : Measure Θ} {v x : ι → Θ → ℝ}

/-- [A Pareto optimal allocation](hyp:h) [maximizes a weighted sum of utilities, for some
nonnegative weights that are not all zero](goal). -/
theorem IsParetoOptimal.exists_weights [Nonempty ι] (h : IsParetoOptimal μ v x)
    (hv : ∀ i, Integrable (v i) μ) :
    ∃ β : ι → ℝ, (∀ i, 0 ≤ β i) ∧ (∃ i, 0 < β i) ∧ ∀ y, IsFeasible μ y →
      ∑ i, β i * pair μ (v i) (y i) ≤ ∑ i, β i * pair μ (v i) (x i) := by
  classical
  set u : ι → ℝ := fun i => pair μ (v i) (x i) with hu
  -- all vectors below a feasible utility vector
  set D : Set (ι → ℝ) := {w | ∃ u' ∈ utilitySet μ v, ∀ i, w i ≤ u' i} with hD
  have hDc : Convex ℝ D := by
    rintro w ⟨a, ha, hwa⟩ w' ⟨b, hb, hwb⟩ s t hs ht hst
    exact ⟨_, convex_utilitySet hv ha hb hs ht hst, fun i => add_le_add
      (mul_le_mul_of_nonneg_left (hwa i) hs) (mul_le_mul_of_nonneg_left (hwb i) ht)⟩
  have huU : u ∈ utilitySet μ v := ⟨x, h.1, fun i => rfl⟩
  have hint : u ∉ interior D := by
    intro hmem
    have hc : Tendsto (fun t : ℝ => fun i => u i + t) (𝓝[>] 0) (𝓝 u) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun t : ℝ => fun i : ι => u i + t := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨t, ⟨u', ⟨y, hy, hy'⟩, hle⟩, ht⟩ :=
      ((hc.eventually (mem_interior_iff_mem_nhds.1 hmem)).and self_mem_nhdsWithin).exists
    have ht' : 0 < t := ht
    have hlt (i) : u i < pair μ (v i) (y i) := by
      rw [← hy']; linarith [hle i]
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact h.2 ⟨y, hy, fun j => (hlt j).le, i, hlt i⟩
  obtain ⟨l, hl0, hl⟩ :=
    hDc.exists_strongDual_ne_zero_forall_le_of_notMem_interior ⟨u, u, huU, fun _ => le_rfl⟩ hint
  have hsum (w : ι → ℝ) : l w = ∑ i, l (Pi.single i 1) * w i := by
    conv_lhs => rw [show w = ∑ i, w i • (Pi.single i (1 : ℝ) : ι → ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hβ (i) : 0 ≤ l (Pi.single i 1) := by
    have := hl (u - Pi.single i 1) ⟨u, huU, fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]⟩
    rw [map_sub] at this
    linarith
  refine ⟨fun i => l (Pi.single i 1), hβ, ?_, fun y hy => ?_⟩
  · by_contra hne
    push Not at hne
    refine hl0 (ContinuousLinearMap.ext fun w => ?_)
    rw [hsum, ContinuousLinearMap.zero_apply]
    exact sum_eq_zero fun i _ => by rw [le_antisymm (hne i) (hβ i), zero_mul]
  · have := hl (fun i => pair μ (v i) (y i)) ⟨_, ⟨y, hy, fun i => rfl⟩, fun _ => le_rfl⟩
    rwa [hsum, hsum u] at this

/-- **Second welfare theorem.** When [every buyer has positive value for almost every
item](hyp:hpos), [a Pareto optimal allocation](hyp:h) [is an equilibrium allocation for some
nonnegative budgets](goal). -/
theorem IsParetoOptimal.exists_isEquilibrium [Nonempty ι] (h : IsParetoOptimal μ v x)
    (hv : ∀ i, Integrable (v i) μ) (hpos : ∀ i, ∀ᵐ θ ∂μ, 0 < v i θ) :
    ∃ (B : ι → ℝ) (p : Θ → ℝ), (∀ i, 0 ≤ B i) ∧ IsEquilibrium μ v B x p := by
  obtain ⟨β, hβ, ⟨j, hj⟩, hmax⟩ := h.exists_weights hv
  have hv0 (i) : ∀ᵐ θ ∂μ, 0 ≤ v i θ := by filter_upwards [hpos i] with θ h using h.le
  have hd := isDualFeasible_maxPrice hv hv0 hβ
  obtain ⟨h1, h2⟩ := slack_of_forall_le hv hv0 hβ h.1 hmax
  have hp : ∀ᵐ θ ∂μ, 0 < maxPrice v β θ := by
    filter_upwards [hpos j] with θ hθ
    exact (mul_pos hj hθ).trans_le (le_maxPrice v β j θ)
  have hcost (i) : pair μ (maxPrice v β) (x i) = β i * pair μ (v i) (x i) := by
    have := h2 i
    rw [pair_sub_mul hv hd.price_int h.1] at this
    linarith
  have hu0 (i) : 0 ≤ pair μ (v i) (x i) := pair_nonneg (hv0 i) (h.1.nonneg i)
  -- a bundle that costs nothing is null
  have hnull {z : Θ → ℝ} (hz : IsBundle μ z) (hc : pair μ (maxPrice v β) z ≤ 0) (i) :
      pair μ (v i) z = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hd.price_nonneg, hz.nonneg] with θ h h' using mul_nonneg h h')
      (hz.integrable_mul hd.price_int)).1
      (le_antisymm hc (pair_nonneg hd.price_nonneg hz.nonneg))
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0, hp] with θ h3 h4
    rw [Pi.zero_apply, (mul_eq_zero.1 h3).resolve_left h4.ne', mul_zero]
  refine ⟨fun i => β i * pair μ (v i) (x i), maxPrice v β, fun i => mul_nonneg (hβ i) (hu0 i),
    hd.price_int, hd.price_nonneg, h.1, fun i => ⟨h.1.isBundle i, (hcost i).le,
      fun z hz hc => ?_⟩, h1⟩
  rcases (hβ i).eq_or_lt with h0 | h0
  · simp only [← h0, zero_mul] at hc
    rw [hnull hz hc]
    exact hu0 i
  · have := pair_mono_left hz ((hv i).const_mul (β i)) hd.price_int (hd.le i)
    rw [pair_const_mul_left] at this
    exact le_of_mul_le_mul_left (this.trans hc) h0

end ExperimentLib.Economics.Continuum
