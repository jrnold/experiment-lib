/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

# The dependency-graph CLT from primitive conditions

A standard dependency graph is a reflexive symmetric relation `G` on the index set whose
non-adjacent index sets carry independent variable tuples. Aronow–Samii impose a bounded-degree
dependency graph on exposure variables in their Condition 5; that applied setting is an instance
of the abstract graph condition used here.

Modified for NetworkInterference: upstream derived the CLT from its own Stein bounds
(a pair-counting variance bound `Var(∑XᵢTᵢ) ≤ 2m⁵·N·B⁴` fed into `stein_cdf_clt`). Here a
`DepGraph` is turned into PaperLib's `ProbabilityTheory.IsStrongDependencyGraph` (adjacency
`a ≠ b ∧ G a b`) and the CLT is a corollary of Rinott's (1994, Thm 2.2) Kolmogorov bound
`ProbabilityTheory.IsStrongDependencyGraph.abs_measureReal_sum_sub_cdf_gaussianReal_le`.
The statement of `stein_cdf_clt_of_depGraph` is unchanged.
-/

module
public import Causalean.Mathlib.Probability.SteinMethod.CLT
public import PaperLib.Probability.SteinMethod.DependencyGraph.Rinott
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Dependency-graph central limit theorem via Rinott's bound

This file defines `DepGraph` and `DepGraph.nbhd`, the adapter
`DepGraph.isStrongDependencyGraph` to PaperLib's strong dependency graphs, the one-sample
Kolmogorov bound `DepGraph.abs_map_depSum_Iic_sub_le` (Rinott's theorem with neighborhood size
`k`), the sequence form `stein_cdf_clt_of_depGraph_rinott`, and the bounded-degree CDF central
limit theorem `stein_cdf_clt_of_depGraph`. It also keeps the elementary bound
`DepGraph.sum_E_nbhd_sq_le` (`∑ᵢ E[|Xᵢ|·Tᵢ²] ≤ m²·N·B³`) used with `stein_cdf_clt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology BigOperators

namespace Causalean.Mathlib.Probability.SteinMethod

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A **dependency graph** for a family of real-valued random variables `X` on a probability
space with law `μ`: bundles [an adjacency relation on the index set](hyp:G) that is
[reflexive](hyp:refl) and [symmetric](hyp:symm), together with [measurability of each variable in
the family](hyp:meas) and the defining property that [any two index sets joined by no edge carry
independent variable tuples](hyp:indep). The closed neighborhood of an index is the set of indices
adjacent to it. -/
structure DepGraph (X : ι → Ω → ℝ) (μ : Measure Ω) where
  /-- The dependency relation. -/
  G : ι → ι → Prop
  /-- Decidability of adjacency (for the neighborhood `Finset`). -/
  decG : DecidableRel G
  /-- Each index depends on itself. -/
  refl : ∀ i, G i i
  /-- Symmetry of the dependency relation. -/
  symm : ∀ i j, G i j → G j i
  /-- Each variable in the family is measurable. -/
  meas : ∀ i, Measurable (X i)
  /-- Non-adjacent index sets carry independent variable tuples. -/
  indep : ∀ A B : Finset ι, (∀ a ∈ A, ∀ b ∈ B, ¬ G a b) →
    IndepFun (fun ω => fun k : A => X k ω) (fun ω => fun k : B => X k ω) μ

namespace DepGraph

variable {X : ι → Ω → ℝ} (D : DepGraph X μ)

/-- For any finite index set and [a dependency graph for a real-valued random-variable
family](hyp:D), and for [an index $i$](hyp:i), the [closed dependency neighborhood of $i$](goal)
is the finite set of all indices adjacent to $i$ in that graph, including $i$ itself.

The closed dependency neighborhood is `N i = {j | G i j}`. -/
noncomputable def nbhd (i : ι) : Finset ι := by
  letI := D.decG; exact Finset.univ.filter (fun j => D.G i j)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- Membership in the neighborhood is exactly adjacency. -/
theorem mem_nbhd_iff {i j : ι} : j ∈ D.nbhd i ↔ D.G i j := by
  letI := D.decG
  simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and]

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- Each index is in its own neighborhood. -/
theorem self_mem_nbhd (i : ι) : i ∈ D.nbhd i := D.mem_nbhd_iff.mpr (D.refl i)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- The neighborhood sum is measurable. -/
@[fun_prop]
theorem measurable_nbhdSum (i : ι) :
    Measurable (fun ω => ∑ k ∈ D.nbhd i, X k ω) :=
  Finset.measurable_sum _ (fun k _ => D.meas k)

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- If each summand is bounded in absolute value by B and every closed neighborhood has at most m
indices, then the absolute value of each neighborhood sum is at most m times B. -/
theorem abs_nbhdSum_le {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i ω, |X i ω| ≤ B)
    {m : ℕ} (i : ι) (hdeg : (D.nbhd i).card ≤ m) (ω : Ω) :
    |∑ k ∈ D.nbhd i, X k ω| ≤ (m : ℝ) * B := by
  calc |∑ k ∈ D.nbhd i, X k ω| ≤ ∑ k ∈ D.nbhd i, |X k ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ D.nbhd i, B := Finset.sum_le_sum (fun k _ => hbound k ω)
    _ = (D.nbhd i).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast hdeg


/-- The simple graph of [a dependency graph](hyp:D): [distinct indices are adjacent exactly when
they are related by the dependency relation](goal). -/
def toSimpleGraph : SimpleGraph ι := SimpleGraph.fromRel D.G

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
/-- Adjacency in `DepGraph.toSimpleGraph` is `a ≠ b ∧ G a b` (the relation is symmetric). -/
theorem toSimpleGraph_adj {a b : ι} : D.toSimpleGraph.Adj a b ↔ a ≠ b ∧ D.G a b := by
  simp only [toSimpleGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.elim id (D.symm b a)⟩, fun ⟨h, h'⟩ => ⟨h, Or.inl h'⟩⟩

omit [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] in
/-- **Adapter to PaperLib.** [A dependency graph](hyp:D) is [a strong dependency graph, in
PaperLib's sense, for its simple graph](goal): disjoint index sets with no edge between them
carry independent tuples. -/
theorem isStrongDependencyGraph : IsStrongDependencyGraph D.toSimpleGraph X μ := by
  refine isStrongDependencyGraph_iff.mpr
    ⟨D.meas, fun A B hAB hsep => D.indep A B fun a ha b hb hab => hsep a ha b hb ?_⟩
  refine D.toSimpleGraph_adj.mpr ⟨fun h => Finset.disjoint_left.mp hAB ha ?_, hab⟩
  rw [h]; exact hb

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- If [every closed neighborhood has at most `k` members](hyp:hdeg), then [every open
neighborhood of the simple graph has fewer than `k` members](goal), the degree condition of
Rinott's theorem. -/
theorem ncard_neighborSet_lt {k : ℕ} (hdeg : ∀ i, (D.nbhd i).card ≤ k) (i : ι) :
    (D.toSimpleGraph.neighborSet i).ncard < k := by
  classical
  have hsub : D.toSimpleGraph.neighborSet i ⊆ ↑((D.nbhd i).erase i) := by
    intro j hj
    rw [SimpleGraph.mem_neighborSet, D.toSimpleGraph_adj] at hj
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    exact ⟨D.mem_nbhd_iff.mpr hj.2, hj.1.symm⟩
  calc (D.toSimpleGraph.neighborSet i).ncard
      ≤ (↑((D.nbhd i).erase i) : Set ι).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((D.nbhd i).erase i).card := Set.ncard_coe_finset _
    _ < (D.nbhd i).card := Finset.card_erase_lt_of_mem (D.self_mem_nbhd i)
    _ ≤ k := hdeg i

omit [DecidableEq ι] in
/-- **Rinott's bound for a dependency graph.** For [a dependency graph](hyp:D) whose [closed
neighborhoods have at most `k` members](hyp:hdeg), with [summands bounded by `B`](hyp:hbound),
[mean zero](hyp:hmean), and [a sum with unit second moment](hyp:hvar), [the CDF of the sum at any
`s` is within `(2π)^{-1/2}·k·B + 16·√N·k^{3/2}·B² + 10·N·k²·B³` of the standard-normal CDF at
`s`](goal), where `N` is the number of indices. -/
theorem abs_map_depSum_Iic_sub_le {k : ℕ} (hdeg : ∀ i, (D.nbhd i).card ≤ k) {B : ℝ}
    (hbound : ∀ i ω, |X i ω| ≤ B) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hvar : ∫ ω, (depSum X ω) ^ 2 ∂μ = 1) (s : ℝ) :
    |(μ.map (depSum X)).real (Set.Iic s) - (gaussianReal 0 1).real (Set.Iic s)| ≤
      (√(2 * π))⁻¹ * (k : ℝ) * B +
        16 * √(Fintype.card ι : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * B ^ 2 +
        10 * (Fintype.card ι : ℝ) * (k : ℝ) ^ 2 * B ^ 3 := by
  have hL2 : ∀ i, MemLp (X i) 2 μ := fun i =>
    MemLp.of_bound (D.meas i).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbound i ω)
  have hsum_meas : Measurable (depSum X) := Finset.measurable_sum _ fun i _ => D.meas i
  have hmean' : ∫ ω, (∑ i, X i ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => (hL2 i).integrable one_le_two]
    simp [hmean]
  have hvar' : variance (fun ω ↦ ∑ i, X i ω) μ = 1 := by
    rw [variance_of_integral_eq_zero (X := fun ω ↦ ∑ i, X i ω) hsum_meas.aemeasurable hmean']
    exact hvar
  have hB : ∀ i, ∀ᵐ ω ∂μ, |X i ω - ∫ ω', X i ω' ∂μ| ≤ B := fun i =>
    ae_of_all _ fun ω => by rw [hmean i, sub_zero]; exact hbound i ω
  have h := D.isStrongDependencyGraph.abs_measureReal_sum_sub_cdf_gaussianReal_le
    (D.ncard_neighborSet_lt hdeg) hB hmean' hvar' s
  rw [cdf_eq_real] at h
  rw [map_measureReal_apply hsum_meas measurableSet_Iic]
  exact h

omit [DecidableEq ι] in
/-- **Negligibility bound (`herr2`).** For any finite neighborhoods of size at most `m`, measurable
summands bounded by `B` satisfy `∑ᵢ E[|Xᵢ|·Tᵢ²] ≤ m²·N·B³`. -/
theorem sum_E_nbhd_sq_le (N : ι → Finset ι) (hmeas : ∀ i, Measurable (X i))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i ω, |X i ω| ≤ B)
    {m : ℕ} (hdeg : ∀ i, (N i).card ≤ m) :
    ∑ i, ∫ ω, |X i ω| * (∑ k ∈ N i, X k ω) ^ 2 ∂μ
      ≤ (m : ℝ) ^ 2 * (Fintype.card ι : ℝ) * B ^ 3 := by
  classical
  have hnbhd : ∀ i ω, |∑ k ∈ N i, X k ω| ≤ (m : ℝ) * B := by
    intro i ω
    calc |∑ k ∈ N i, X k ω| ≤ ∑ k ∈ N i, |X k ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ N i, B := Finset.sum_le_sum (fun k _ => hbound k ω)
      _ = (N i).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact_mod_cast hdeg i
  -- Per `i`, the integrand is bounded by the constant `m²·B³`.
  have hpt : ∀ i ω, |X i ω| * (∑ k ∈ N i, X k ω) ^ 2 ≤ (m : ℝ) ^ 2 * B ^ 3 := by
    intro i ω
    have h1 : |X i ω| ≤ B := hbound i ω
    have h2 : (∑ k ∈ N i, X k ω) ^ 2 ≤ ((m : ℝ) * B) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hnbhd i ω) 2
    calc |X i ω| * (∑ k ∈ N i, X k ω) ^ 2
        ≤ B * ((m : ℝ) * B) ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) hB
      _ = (m : ℝ) ^ 2 * B ^ 3 := by ring
  -- Hence each integral is `≤ m²·B³`.
  have hint : ∀ i, ∫ ω, |X i ω| * (∑ k ∈ N i, X k ω) ^ 2 ∂μ ≤ (m : ℝ) ^ 2 * B ^ 3 := by
    intro i
    have hmeas_i : Measurable (fun ω => |X i ω| * (∑ k ∈ N i, X k ω) ^ 2) := by fun_prop
    have hbdd : ∀ ω, |(|X i ω| * (∑ k ∈ N i, X k ω) ^ 2)| ≤ (m : ℝ) ^ 2 * B ^ 3 := by
      intro ω
      rw [abs_of_nonneg (by positivity)]
      exact hpt i ω
    have hintegrable : Integrable (fun ω => |X i ω| * (∑ k ∈ N i, X k ω) ^ 2) μ :=
      (MemLp.of_bound hmeas_i.aestronglyMeasurable ((m : ℝ) ^ 2 * B ^ 3)
        (Filter.Eventually.of_forall (fun ω => by
          rw [Real.norm_eq_abs]; exact hbdd ω))).integrable le_rfl
    calc ∫ ω, |X i ω| * (∑ k ∈ N i, X k ω) ^ 2 ∂μ
        ≤ ∫ _ω, (m : ℝ) ^ 2 * B ^ 3 ∂μ :=
          integral_mono hintegrable (integrable_const _) (fun ω => hpt i ω)
      _ = (m : ℝ) ^ 2 * B ^ 3 := by
          rw [integral_const, probReal_univ, one_smul]
  -- Sum over `i` (there are `N = card ι` of them).
  calc ∑ i, ∫ ω, |X i ω| * (∑ k ∈ N i, X k ω) ^ 2 ∂μ
      ≤ ∑ _i : ι, (m : ℝ) ^ 2 * B ^ 3 := Finset.sum_le_sum (fun i _ => hint i)
    _ = (Fintype.card ι : ℝ) * ((m : ℝ) ^ 2 * B ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (m : ℝ) ^ 2 * (Fintype.card ι : ℝ) * B ^ 3 := by ring


end DepGraph

/-- For [nonnegative reals `f n`](hyp:hf) whose [`p`-th powers tend to zero](hyp:h), with
[`p ≠ 0`](hyp:hp), [`f n` itself tends to zero](goal). -/
theorem tendsto_zero_of_pow_tendsto_zero {f : ℕ → ℝ} {p : ℕ} (hp : p ≠ 0) (hf : ∀ n, 0 ≤ f n)
    (h : Tendsto (fun n => f n ^ p) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  (h.rpow_const_nhds_zero (p := (p : ℝ)⁻¹) (by positivity)).congr fun n =>
    Real.pow_rpow_inv_natCast (hf n) hp

/-- **The dependency-graph CLT from Rinott's rates.** Fix, for each `n`, [a probability measure
`μ n`](hyp:μ), [triangular-array summands `X n i`](hyp:X), and [a dependency graph `D n`](hyp:D)
whose [closed neighborhoods have at most `k n` members](hyp:hdeg). Suppose the summands are
[bounded in absolute value by `B n`](hyp:hbound), that [`k n · B n`](hyp:h1),
[`(k n)³ · N_n · (B n)⁴`](hyp:h2), and [`(k n)² · N_n · (B n)³`](hyp:h3) tend to zero, where
`N_n` is the number of indices, and that the summands are [mean zero](hyp:hmean) with [a sum of
unit second moment](hyp:hvar). Then [for every threshold `s`, the CDF of the sum at `s`
converges to the standard-normal CDF at `s`](goal). The three rates make the three terms of
Rinott's bound vanish (`√N·k^{3/2}·B² = √(k³·N·B⁴)`). -/
theorem stein_cdf_clt_of_depGraph_rinott
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (X : ∀ n, ι n → Ω n → ℝ) (D : ∀ n, DepGraph (X n) (μ n))
    (k : ℕ → ℕ) (hdeg : ∀ n i, ((D n).nbhd i).card ≤ k n)
    (B : ℕ → ℝ) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (h1 : Tendsto (fun n => (k n : ℝ) * B n) atTop (𝓝 0))
    (h2 : Tendsto (fun n => (k n : ℝ) ^ 3 * (Fintype.card (ι n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0))
    (h3 : Tendsto (fun n => (k n : ℝ) ^ 2 * (Fintype.card (ι n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hvar : ∀ n, ∫ ω, (depSum (X n) ω) ^ 2 ∂(μ n) = 1)
    (s : ℝ) :
    Tendsto (fun n => ((μ n).map (depSum (X n))).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  classical
  -- The middle term of Rinott's bound, `√N·k^{3/2}·B²`, is the square root of `k³·N·B⁴`.
  have hk32 : ∀ n, ((k n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (k n : ℝ) ^ 3 := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have t2 : Tendsto (fun n => √(Fintype.card (ι n) : ℝ) * (k n : ℝ) ^ ((3 : ℝ) / 2) * B n ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_zero_of_pow_tendsto_zero two_ne_zero (fun n => by positivity) ?_
    refine h2.congr fun n => ?_
    rw [mul_pow, mul_pow, hk32, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hlim := ((h1.const_mul (√(2 * π))⁻¹).add (t2.const_mul 16)).add (h3.const_mul 10)
  simp only [mul_zero, add_zero] at hlim
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  refine ((D n).abs_map_depSum_Iic_sub_le (hdeg n) (hbound n) (hmean n) (hvar n) s).trans_eq ?_
  ring

/-- **The bounded dependency-graph CLT.** Fix, for each `n`, [a probability measure
`μ n`](hyp:μ), [triangular-array summands `X n i`](hyp:X), and [a dependency graph `D n` on the
index set recording which pairs of summands may be dependent](hyp:D), with [every dependency
neighborhood of size at most `m`](hyp:hdeg). Suppose the summands are [uniformly bounded in
absolute value by a constant sequence `B n`](hyp:hB,hbound) that [tends to zero](hyp:hB0), with
[the product of the index-set cardinality and the cube of the bound also tending to
zero](hyp:hNB3), and suppose each summand is [mean zero](hyp:hmean) with [the standardized sum
having unit total variance](hyp:hvar). Then [for every threshold `s`, the CDF of the dependency
sum under `μ n` at `s` converges, as `n → ∞`, to the standard-normal CDF at `s`](goal). A
corollary of Rinott's bound (`stein_cdf_clt_of_depGraph_rinott` with `k n = m`). -/
theorem stein_cdf_clt_of_depGraph
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (X : ∀ n, ι n → Ω n → ℝ) (D : ∀ n, DepGraph (X n) (μ n))
    (m : ℕ) (hdeg : ∀ n i, ((D n).nbhd i).card ≤ m)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (hB0 : Tendsto B atTop (𝓝 0))
    (hNB3 : Tendsto (fun n => (Fintype.card (ι n) : ℝ) * (B n) ^ 3) atTop (𝓝 0))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hvar : ∀ n, ∫ ω, (depSum (X n) ω) ^ 2 ∂(μ n) = 1)
    (s : ℝ) :
    Tendsto (fun n => ((μ n).map (depSum (X n))).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  refine stein_cdf_clt_of_depGraph_rinott μ X D (fun _ => m) hdeg B hbound ?_ ?_ ?_
    hmean hvar s
  · simpa using hB0.const_mul (m : ℝ)
  · have h := (hNB3.mul hB0).const_mul ((m : ℝ) ^ 3)
    simp only [mul_zero] at h
    exact h.congr fun n => by ring
  · have h := hNB3.const_mul ((m : ℝ) ^ 2)
    simp only [mul_zero] at h
    exact h.congr fun n => by ring

end Causalean.Mathlib.Probability.SteinMethod
