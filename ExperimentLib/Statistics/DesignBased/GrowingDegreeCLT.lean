module

public import ExperimentLib.Core.Probability.GrowingDegreeCLT
public import Causalean.Stat.FiniteDesign.MeasureBridge
public import PaperLib.Probability.Distributions.StdNormal.Basic

/-!
# The growing-degree dependency-graph CLT on a sequence of finite designs

The design-level form of `ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing`: if the
standardized statistic `(Sₙ − E Sₙ)/sd(Sₙ)` is the sum of mean-zero summands that form a
dependency graph under the design measure, with degrees `mₙ`, bounds `Bₙ` and the two rate
conditions of the measure-level theorem, then its CDF under the design converges to `Φ`.

## Main results

* `design_cdf_clt_of_depGraph_growing`: the CLT in `FiniteDesign.Pr` form.

## Implementation notes

Every growing-degree CLT in the library (`Saturation.localSum_clt` and the paper scaffolds in
WangSamiiChangAronow, Pollmann, LiMiao, JiangWang and DifferencesInNeighbors) ended with the
same three steps: the unit-variance identity of the standardized sum, the call to the
measure-level theorem, and the transfer from `Measure.map` to `FiniteDesign.Pr`. This file does
those steps once. What stays in each scaffold is what differs between them: the summands, their
dependency graph, and how the paper's rate assumptions give `hrate1` and `hrate2`.

Causalean's `dependency_studentized_cdf` is the bounded-degree analogue; it needs a fixed degree
bound, which the saturation, spatial and matching designs here do not have.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
open Causalean.Experimentation.DesignBased
open Causalean.Mathlib.Probability.SteinMethod

namespace ExperimentLib.Statistics.DesignBased

/-- **Growing-degree dependency-graph CLT under finite designs.** Along [a sequence of
designs](hyp:D), let [the standardized statistic `(Sₙ − E Sₙ)/sd(Sₙ)`](hyp:S) with [positive
variance](hyp:hvar0) be [the sum of the summands `Xₙᵢ`](hyp:hsum), which are [mean
zero](hyp:hmean), [form a dependency graph](hyp:DG) with [degrees at most `mₙ`](hyp:hdeg) and
are [bounded by `Bₙ ≥ 0`](hyp:hB,hbound), with [`mₙ³ Nₙ Bₙ⁴ → 0`](hyp:hrate1) and
[`mₙ² Nₙ Bₙ³ → 0`](hyp:hrate2). Then [the CDF of the standardized statistic converges to
`Φ`](goal) at every point. -/
theorem design_cdf_clt_of_depGraph_growing {Ω ι : ℕ → Type*} [∀ n, Fintype (Ω n)]
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)] [∀ n, Fintype (ι n)]
    (D : ∀ n, FiniteDesign (Ω n)) (S : ∀ n, Ω n → ℝ) (hvar0 : ∀ n, 0 < (D n).Var (S n))
    (X : ∀ n, ι n → Ω n → ℝ) (DG : ∀ n, DepGraph (X n) (D n).toMeasure)
    (m : ℕ → ℕ) (hdeg : ∀ n i, ((DG n).nbhd i).card ≤ m n)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (ι n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0))
    (hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (ι n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0))
    (hmean : ∀ n i, (D n).E (X n i) = 0)
    (hsum : ∀ n ω, ∑ i, X n i ω
      = (S n ω - (D n).E (S n)) / Real.sqrt ((D n).Var (S n))) :
    ∀ x : ℝ, Tendsto (fun n => (D n).Pr (fun ω =>
      (S n ω - (D n).E (S n)) / Real.sqrt ((D n).Var (S n)) ≤ x))
      atTop (𝓝 (stdNormalCDF x)) := by
  set sd : ℕ → ℝ := fun n => Real.sqrt ((D n).Var (S n))
  have hsd : ∀ n, 0 < sd n := fun n => Real.sqrt_pos.mpr (hvar0 n)
  have hsum' : ∀ n ω, depSum (X n) ω = (S n ω - (D n).E (S n)) / sd n := hsum
  have hmean' : ∀ n i, ∫ ω, X n i ω ∂(D n).toMeasure = 0 := fun n i => by
    rw [← FiniteDesign.E_eq_integral, hmean]
  have hvar : ∀ n, ∫ ω, (depSum (X n) ω) ^ 2 ∂(D n).toMeasure = 1 := fun n => by
    rw [← FiniteDesign.E_eq_integral]
    simp only [hsum']
    rw [show (fun ω => ((S n ω - (D n).E (S n)) / sd n) ^ 2)
        = fun ω => (S n ω - (D n).E (S n)) ^ 2 * (1 / sd n ^ 2) by
          funext ω; field_simp,
      FiniteDesign.E_mul_const]
    change (D n).Var (S n) * (1 / sd n ^ 2) = 1
    have h2 : sd n ^ 2 = (D n).Var (S n) :=
      Real.sq_sqrt ((D n).E_nonneg fun _ => sq_nonneg _)
    rw [← h2]
    field_simp [(hsd n).ne']
  have hclt := Deps.stein_cdf_clt_of_depGraph_growing (fun n => (D n).toMeasure) X DG m hdeg
    B hB hbound hrate1 hrate2 hmean' hvar
  intro x
  have h := hclt x
  rw [ProbabilityTheory.stdNormalCDF_eq_measureReal_Iic]
  refine h.congr fun n => ?_
  rw [Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
    FiniteDesign.Pr_eq_measureReal, Measure.real]
  have hset : depSum (X n) ⁻¹' Set.Iic x
      = {ω | (S n ω - (D n).E (S n)) / sd n ≤ x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hsum']
  rw [hset]

end ExperimentLib.Statistics.DesignBased
