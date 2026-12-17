module

public import ExperimentLib.Probability.CentralLimitTheorem.DependencyGraphW1
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Normal approximation for standardized sums over a dependency graph

Two general tools behind central limit theorems for locally dependent sums.

* `tendsto_of_tendsto_wassersteinEDist_one`: convergence of laws on `ℝ` in the `1`-Wasserstein
  distance implies weak convergence. TauCeti proves this on the finite-moment Wasserstein space;
  we state it for any sequence of probability measures whose distance to the limit tends to `0`.
* `wassersteinEDist_one_div_le`: the Chen–Shao / Baldi–Rinott dependency-graph bound
  (`DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment`, from PaperLib), restated for
  a centered sum `∑ X_i` standardized by any `s > 0` with `E[(∑ X_i)²] = s²`:
  `W₁(Law(∑ X_i / s), N(0,1)) ≤ 2 √(2/π) D^{3/2} √(∑ E X_i⁴) / s² + D² ∑ E|X_i|³ / s³`.

## References

* [ross2011], Theorem 3.5.
* [chenShao2004]; [baldiRinott1989].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ENNReal

namespace ExperimentLib.Probability

/-- **Wasserstein convergence implies weak convergence** (on `ℝ`). If
`W₁(μₙ, ν) → 0`, then `μₙ → ν` in the topology of convergence in distribution. -/
theorem tendsto_of_tendsto_wassersteinEDist_one {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto (fun i => TauCeti.wassersteinEDist 1 (μs i : Measure ℝ) (ν : Measure ℝ)) l
      (𝓝 0)) :
    Tendsto μs l (𝓝 ν) := by
  let F := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  rw [F.isEmbedding.tendsto_nhds_iff, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
    have : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    exact ENNReal.mul_pos this.ne' this.ne'
  filter_upwards [(tendsto_order.1 h).2 _ hε2] with i hi
  have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
    measurable_edist le_rfl hi
  show dist (LevyProkhorov.ofMeasure (μs i)) (LevyProkhorov.ofMeasure ν) < ε
  rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
  exact (ENNReal.toReal_mono (by finiteness) hLP).trans_lt
    (by simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε)

/-- **Wasserstein convergence implies convergence in distribution** (on `ℝ`). -/
theorem tendstoInDistribution_of_tendsto_wassersteinEDist_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : Tendsto (fun n => TauCeti.wassersteinEDist 1 (P.map (X n)) ν) atTop (𝓝 0)) :
    TendstoInDistribution X atTop id (fun _ => P) ν where
  forall_aemeasurable := hX
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine tendsto_of_tendsto_wassersteinEDist_one ?_
    simpa using h

/-- **The dependency-graph normal approximation, standardized.** Let `(X_i)` be centered with
finite fourth moments, with a dependency graph `G` whose closed neighbourhoods have at most `D`
elements, and let `E[(∑ X_i)²] = s² > 0`. Then
`W₁(Law(∑ X_i / s), N(0,1)) ≤ 2 √(2/π) D^{3/2} √(∑ E X_i⁴) / s² + D² ∑ E|X_i|³ / s³`.
This is `DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment` applied to `X_i / s`. -/
theorem wassersteinEDist_one_div_le {Ω V : Type*} [MeasurableSpace Ω] [DecidableEq V]
    [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X : V → Ω → ℝ} {D : ℝ}
    (hdep : DependencyGraph.IsDependencyGraph G P X)
    (hD : ∀ i : V, ((DependencyGraph.dependencyNeighborhood G i).card : ℝ) ≤ D)
    (h4 : ∀ i : V, MemLp (X i) 4 P) (hm : ∀ i : V, ∫ u, X i u ∂P = 0) {s : ℝ} (hs : 0 < s)
    (hvar : ∫ u, (∑ i, X i u) ^ 2 ∂P = s ^ 2) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ (∑ i, X i u) / s)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * √(2 / π) * D ^ ((3 : ℝ) / 2) * √(∑ i : V, ∫ u, X i u ^ 4 ∂P) / s ^ 2 +
        D ^ 2 * (∑ i : V, ∫ u, |X i u| ^ 3 ∂P) / s ^ 3) := by
  set Y : V → Ω → ℝ := fun i u => X i u / s
  have hY : DependencyGraph.IsDependencyGraph G P Y :=
    hdep.comp (φ := fun _ x => x / s) fun _ => measurable_id.div_const s
  have h4' : ∀ i, MemLp (Y i) 4 P := fun i => by
    simpa [Y, div_eq_mul_inv, mul_comm] using (h4 i).const_mul s⁻¹
  have hm' : ∀ i, ∫ u, Y i u ∂P = 0 := fun i => by simp [Y, integral_div, hm i]
  have hsum : ∀ u, ∑ i, Y i u = (∑ i, X i u) / s := fun u => by simp [Y, Finset.sum_div]
  have hvar' : ∫ u, (∑ i, Y i u) ^ 2 ∂P = 1 := by
    simp_rw [hsum, div_pow]
    rw [integral_div, hvar, div_self (pow_pos hs 2).ne']
  have hmain := DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment hY hD h4' hm' hvar'
  simp_rw [hsum] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h4s : ∑ i, ∫ u, Y i u ^ 4 ∂P = (∑ i, ∫ u, X i u ^ 4 ∂P) / (s ^ 2) ^ 2 := by
    simp only [Y, div_pow, integral_div, ← Finset.sum_div]; ring_nf
  have h3s : ∑ i, ∫ u, |Y i u| ^ 3 ∂P = (∑ i, ∫ u, |X i u| ^ 3 ∂P) / s ^ 3 := by
    simp only [Y, abs_div, abs_of_pos hs, div_pow, integral_div, ← Finset.sum_div]
  rw [h4s, h3s, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg s)]
  ring

end ExperimentLib.Probability
