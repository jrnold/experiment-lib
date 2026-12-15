/-
Dependency-graph CLT with growing maximum degree (Ross 2011, Thm 3.6 regime), as used by
Leung (2022, AoS), "Rate-optimal cluster-randomized designs for spatial interference",
arXiv:2111.04219, Theorem 3, where the dependency-graph degree `Ψₙ ≍ n/mₙ` diverges.

Causalean's `stein_cdf_clt_of_depGraph` fixes the degree bound `m`. Here the degree bound `mₙ`
may grow. Both are corollaries of Rinott's (1994) Kolmogorov bound for strong dependency graphs,
as formalized in PaperLib, through `stein_cdf_clt_of_depGraph_rinott`.
-/
module

public import Causalean.Mathlib.Probability.SteinMethod.DepGraphCLT

@[expose] public section

/-!
# Dependency-graph CLT with growing degree

* `ExperimentLib.Deps.stein_cdf_clt_of_depGraph_growing`: the CDF CLT when the degree bound
  `mₙ` may grow, under `mₙ³·Nₙ·Bₙ⁴ → 0` and `mₙ²·Nₙ·Bₙ³ → 0`.
* `ExperimentLib.Deps.leung_rates_tendsto_zero`: in Leung's scaling (`Nₙ = n`,
  `mₙ ≤ c·n/Mₙ`, `Bₙ ≤ c'·√Mₙ/n`, `Mₙ → ∞`) both rate conditions hold.
* `ExperimentLib.Deps.stein_cdf_clt_of_depGraph_leung`: the CLT in that scaling.

Proof of the growing-degree CLT: Rinott's bound with neighborhood size `kₙ = min(mₙ, Nₙ)` is
`(2π)^{-1/2}·kB + 16·√(k³NB⁴) + 10·k²NB³`. The last two terms are at most the two rates. For the
first, `(kB)³ = k²·k·B³ ≤ m²·N·B³`, because a closed neighborhood has at most `N` members.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology BigOperators
open Causalean.Mathlib.Probability.SteinMethod

namespace ExperimentLib.Deps

/-- **The growing-degree dependency-graph CLT** (Ross 2011, Theorem 3.6 regime). Fix, for each
`n`, [a probability measure `μ n`](hyp:μ), [triangular-array summands `X n i`](hyp:X), and [a
dependency graph `D n` on the index set](hyp:D), with [every dependency neighborhood of size at
most `m n`](hyp:hdeg), where the degree bound `m n` may grow with `n`. Suppose the summands are
[uniformly bounded in absolute value by `B n ≥ 0`](hyp:hB,hbound), that [`(m n)³ · N_n · (B n)⁴`
tends to zero](hyp:hrate1) and [`(m n)² · N_n · (B n)³` tends to zero](hyp:hrate2), where `N_n`
is the number of indices, and that each summand is [mean zero](hyp:hmean) with [the sum having
unit second moment](hyp:hvar). Then [for every threshold `s`, the CDF of the sum at `s` converges
to the standard-normal CDF at `s`](goal). No separate `B n → 0` condition is needed. A corollary
of Rinott's bound (`stein_cdf_clt_of_depGraph_rinott`) with `k n = min (m n) N_n`. -/
theorem stein_cdf_clt_of_depGraph_growing
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (X : ∀ n, ι n → Ω n → ℝ) (D : ∀ n, DepGraph (X n) (μ n))
    (m : ℕ → ℕ) (hdeg : ∀ n i, ((D n).nbhd i).card ≤ m n)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (hrate1 : Tendsto (fun n => (m n : ℝ) ^ 3 * (Fintype.card (ι n) : ℝ) * (B n) ^ 4)
      atTop (𝓝 0))
    (hrate2 : Tendsto (fun n => (m n : ℝ) ^ 2 * (Fintype.card (ι n) : ℝ) * (B n) ^ 3)
      atTop (𝓝 0))
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hvar : ∀ n, ∫ ω, (depSum (X n) ω) ^ 2 ∂(μ n) = 1)
    (s : ℝ) :
    Tendsto (fun n => ((μ n).map (depSum (X n))).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  set k : ℕ → ℕ := fun n => min (m n) (Fintype.card (ι n)) with hk
  have hdegk : ∀ n i, ((D n).nbhd i).card ≤ k n := fun n i =>
    le_min (hdeg n i) (Finset.card_le_univ _)
  have hkm : ∀ n, (k n : ℝ) ≤ m n := fun n => by exact_mod_cast min_le_left _ _
  have hkN : ∀ n, (k n : ℝ) ≤ Fintype.card (ι n) := fun n => by exact_mod_cast min_le_right _ _
  refine stein_cdf_clt_of_depGraph_rinott μ X D k hdegk B hbound ?_ ?_ ?_ hmean hvar s
  · refine tendsto_zero_of_pow_tendsto_zero (p := 3) (by norm_num)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (hB n)) ?_
    refine squeeze_zero (fun n => by have := hB n; positivity) (fun n => ?_) hrate2
    have := hB n; have := hkm n; have := hkN n
    calc ((k n : ℝ) * B n) ^ 3 = (k n : ℝ) ^ 2 * (k n : ℝ) * B n ^ 3 := by ring
      _ ≤ (m n : ℝ) ^ 2 * (Fintype.card (ι n) : ℝ) * B n ^ 3 := by gcongr
  · refine squeeze_zero (fun n => by have := hB n; positivity) (fun n => ?_) hrate1
    have := hB n; have := hkm n
    gcongr
  · refine squeeze_zero (fun n => by have := hB n; positivity) (fun n => ?_) hrate2
    have := hB n; have := hkm n
    gcongr

/-- **Leung's scaling satisfies the growing-degree rate conditions.** Take real sequences with
[nonnegative degree bounds `m n` and summand bounds `B n`](hyp:hm0,hB0), where [`m n ≤ c·n/M n`](hyp:hm)
and [`B n ≤ c'·√(M n)/n`](hyp:hBle) for [a nonnegative constant `c`](hyp:hc) and a constant `c'` and [a
sequence `M n` tending to infinity](hyp:hM). Then, with `N_n = n`, [both `(m n)³·n·(B n)⁴` and
`(m n)²·n·(B n)³` tend to zero](goal): they are bounded by `c³c'⁴/M n` and `c²c'³/√(M n)`
respectively. (In Leung's setting `M n` is the number of clusters, `m n ≍ n/M n` the
dependency-graph degree, and `B n ≍ √(M n)/n` the standardized summand bound.) -/
theorem leung_rates_tendsto_zero (m B M : ℕ → ℝ) {c c' : ℝ} (hc : 0 ≤ c)
    (hm0 : ∀ n, 0 ≤ m n) (hB0 : ∀ n, 0 ≤ B n)
    (hm : ∀ n, m n ≤ c * n / M n) (hBle : ∀ n, B n ≤ c' * Real.sqrt (M n) / n)
    (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => (m n) ^ 3 * (n : ℝ) * (B n) ^ 4) atTop (𝓝 0) ∧
      Tendsto (fun n => (m n) ^ 2 * (n : ℝ) * (B n) ^ 3) atTop (𝓝 0) := by
  have hMpos : ∀ᶠ n in atTop, 0 < M n := hM.eventually_gt_atTop 0
  have hn : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  constructor
  · have hlim : Tendsto (fun n => c ^ 3 * c' ^ 4 * (M n)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hM).const_mul (c ^ 3 * c' ^ 4)
    refine squeeze_zero' (Eventually.of_forall (fun n => by
      have := hm0 n; have := hB0 n; positivity)) ?_ hlim
    filter_upwards [hMpos, hn] with n hMn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsq : Real.sqrt (M n) ^ 2 = M n := Real.sq_sqrt hMn.le
    calc (m n) ^ 3 * (n : ℝ) * (B n) ^ 4
        ≤ (c * n / M n) ^ 3 * (n : ℝ) * (c' * Real.sqrt (M n) / n) ^ 4 := by
          have := hm0 n; have := hm n; have := hB0 n; have := hBle n
          gcongr
      _ = c ^ 3 * c' ^ 4 * (M n)⁻¹ := by
          set t := Real.sqrt (M n)
          have hMt : M n = t ^ 2 := hsq.symm
          have ht : t ≠ 0 := by rintro h0; rw [h0] at hMt; exact hMn.ne' (by simp [hMt])
          rw [hMt]
          field_simp
  · have hsqrtM : Tendsto (fun n => Real.sqrt (M n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hM
    have hlim : Tendsto (fun n => c ^ 2 * c' ^ 3 * (Real.sqrt (M n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hsqrtM).const_mul (c ^ 2 * c' ^ 3)
    refine squeeze_zero' (Eventually.of_forall (fun n => by
      have := hm0 n; have := hB0 n; positivity)) ?_ hlim
    filter_upwards [hMpos, hn] with n hMn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs : 0 < Real.sqrt (M n) := Real.sqrt_pos.mpr hMn
    have hsq : Real.sqrt (M n) ^ 2 = M n := Real.sq_sqrt hMn.le
    calc (m n) ^ 2 * (n : ℝ) * (B n) ^ 3
        ≤ (c * n / M n) ^ 2 * (n : ℝ) * (c' * Real.sqrt (M n) / n) ^ 3 := by
          have := hm0 n; have := hm n; have := hB0 n; have := hBle n
          gcongr
      _ = c ^ 2 * c' ^ 3 * (Real.sqrt (M n))⁻¹ := by
          set t := Real.sqrt (M n)
          have hMt : M n = t ^ 2 := hsq.symm
          rw [hMt]
          field_simp

/-- **The dependency-graph CLT in Leung's scaling.** For [a triangular array of `n` summands per
stage](hyp:hcard) with [a dependency graph `D n`](hyp:D) whose [closed neighborhoods have at most
`m n` members](hyp:hdeg), [`m n ≤ c·n/M n`](hyp:hm), [summands bounded by
`B n ≤ c'·√(M n)/n`](hyp:hB,hbound,hBle) with [`M n → ∞`](hyp:hM), [mean-zero
summands](hyp:hmean), and [unit second moment of the sum for all large `n`](hyp:hvar), [the
CDF of the sum converges pointwise to the standard-normal CDF](goal). (`hvar` must be eventual:
with `n` summands at stage `n`, the stage-0 sum is empty and cannot have unit variance.) -/
theorem stein_cdf_clt_of_depGraph_leung
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (hcard : ∀ n, Fintype.card (ι n) = n)
    (X : ∀ n, ι n → Ω n → ℝ) (D : ∀ n, DepGraph (X n) (μ n))
    (m : ℕ → ℕ) (hdeg : ∀ n i, ((D n).nbhd i).card ≤ m n)
    (B M : ℕ → ℝ) {c c' : ℝ} (hc : 0 ≤ c)
    (hB : ∀ n, 0 ≤ B n) (hbound : ∀ n i ω, |X n i ω| ≤ B n)
    (hm : ∀ n, (m n : ℝ) ≤ c * n / M n) (hBle : ∀ n, B n ≤ c' * Real.sqrt (M n) / n)
    (hM : Tendsto M atTop atTop)
    (hmean : ∀ n i, ∫ ω, X n i ω ∂(μ n) = 0)
    (hvar : ∀ᶠ n in atTop, ∫ ω, (depSum (X n) ω) ^ 2 ∂(μ n) = 1)
    (s : ℝ) :
    Tendsto (fun n => ((μ n).map (depSum (X n))).real (Set.Iic s)) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Iic s))) := by
  obtain ⟨h1, h2⟩ := leung_rates_tendsto_zero (fun n => (m n : ℝ)) B M hc
    (fun n => Nat.cast_nonneg _) hB hm hBle hM
  obtain ⟨N, hN⟩ := eventually_atTop.mp hvar
  -- apply the growing-degree CLT to the stages `n + N`, where `hvar` holds
  refine (tendsto_add_atTop_iff_nat N).mp (stein_cdf_clt_of_depGraph_growing
    (fun n => μ (n + N)) (fun n => X (n + N)) (fun n => D (n + N)) (fun n => m (n + N))
    (fun n => hdeg (n + N)) (fun n => B (n + N)) (fun n => hB (n + N))
    (fun n => hbound (n + N)) ?_ ?_ (fun n => hmean (n + N))
    (fun n => hN (n + N) (Nat.le_add_left N n)) s)
  · simp only [hcard]; exact h1.comp (tendsto_add_atTop_nat N)
  · simp only [hcard]; exact h2.comp (tendsto_add_atTop_nat N)

end ExperimentLib.Deps
