module

public import ExperimentLib.Statistics.DesignBased.SubsetAverage
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# Unit-level variance under simple random sampling of clusters

A population of `M` clusters of `k` units each, the units indexed by `C × Fin k`. Sampling `m`
clusters without replacement and keeping all their units gives a sample of `n = mk` units. The
unit-level sample variance of `y` over the sampled units is then biased for the population
variance `S`, by an amount set by the variance `S⁺` of the cluster totals:

    E(sample variance) = n(N-1)/((n-1)N) · S - (M-m)/(N(n-1)) · S⁺,   N = Mk.

With singleton clusters (`k = 1`, so `S⁺ = S`) this is the unbiasedness of the sample variance.
The two-level designs of Pouget-Abadie et al. (2019) assign whole clusters to an arm and then
randomize units within it, so this is the expected within-arm variance there.

## Main definitions

* `clusterTotal y c`: the total of `y` over the units of cluster `c`.

## Main results

* `subsetAvg_popVar_clusterUnits`: the expected unit-level sample variance under cluster
  sampling.
* `subsetAvg_sum_clusterUnits`, `subsetAvg_sq_sum_clusterUnits`: the moments of the sampled
  total.

## References

* [cochran1977]
* [pougetabadie2019]
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib.Statistics.DesignBased

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℕ}

/-- The [total of `y` over the `k` units of cluster `c`](goal). -/
noncomputable def clusterTotal (y : C × Fin k → ℝ) (c : C) : ℝ := ∑ a : Fin k, y (c, a)

omit [Fintype C] [DecidableEq C] in
theorem sum_clusterUnits (ω : Finset C) (y : C × Fin k → ℝ) :
    ∑ i ∈ ω ×ˢ (univ : Finset (Fin k)), y i = ∑ c ∈ ω, clusterTotal y c := by
  rw [sum_product]; rfl

omit [DecidableEq C] in
theorem sum_univ_units (y : C × Fin k → ℝ) :
    ∑ i : C × Fin k, y i = ∑ c, clusterTotal y c := by
  rw [Fintype.sum_prod_type]; rfl

omit [Fintype C] [DecidableEq C] in
theorem card_clusterUnits (ω : Finset C) :
    (ω ×ˢ (univ : Finset (Fin k))).card = ω.card * k := by
  rw [card_product, card_univ, Fintype.card_fin]

omit [DecidableEq C] in
theorem card_univ_units : (univ : Finset (C × Fin k)).card = Fintype.card C * k := by
  rw [card_univ, Fintype.card_prod, Fintype.card_fin]

/-- The [expected total of `y` over the units of `m` sampled clusters](goal). -/
theorem subsetAvg_sum_clusterUnits {m : ℕ} (hm : m ≤ Fintype.card C) (y : C × Fin k → ℝ) :
    subsetAvg univ m (fun ω => ∑ i ∈ ω ×ˢ (univ : Finset (Fin k)), y i) =
      m / Fintype.card C * ∑ i : C × Fin k, y i := by
  simp_rw [sum_clusterUnits]
  rw [subsetAvg_sum_mem (by rwa [card_univ]), card_univ, sum_univ_units]

/-- The algebra behind `subsetAvg_popVar_clusterUnits`. -/
theorem clusterSample_alg (m k M Q P T : ℝ) (hM : 2 ≤ M) (hn : 2 ≤ m * k) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hNk : 2 ≤ M * k) :
    (m * k * (m / M * Q) - (m / M * P + m * (m - 1) / (M * (M - 1)) * (T ^ 2 - P))) /
        (m * k * (m * k - 1)) =
      m * k * (M * k - 1) / ((m * k - 1) * (M * k)) *
        ((M * k * Q - T ^ 2) / (M * k * (M * k - 1))) -
        (M - m) / (M * k * (m * k - 1)) * ((M * P - T ^ 2) / (M * (M - 1))) := by
  have h0 : M ≠ 0 := by positivity
  have h1 : M - 1 ≠ 0 := by linarith
  have h2 : m * k - 1 ≠ 0 := by linarith
  have h3 : M * k - 1 ≠ 0 := by linarith
  have h4 : k ≠ 0 := by positivity
  have h5 : m ≠ 0 := by positivity
  have e : m * k * (M * k - 1) / ((m * k - 1) * (M * k)) *
      ((M * k * Q - T ^ 2) / (M * k * (M * k - 1))) =
      m * k * (M * k * Q - T ^ 2) / ((m * k - 1) * (M * k) * (M * k)) := by
    rw [div_mul_div_comm]
    rw [show m * k * (M * k - 1) * (M * k * Q - T ^ 2) =
        (m * k * (M * k * Q - T ^ 2)) * (M * k - 1) by ring,
      show (m * k - 1) * (M * k) * (M * k * (M * k - 1)) =
        ((m * k - 1) * (M * k) * (M * k)) * (M * k - 1) by ring]
    exact mul_div_mul_right _ _ h3
  rw [e]
  field_simp
  ring

/-- **The unit-level sample variance under cluster sampling.** Sampling `m` of the `M` clusters
(`M ≥ 2`, `mk ≥ 2`) and keeping their units, [the expected sample variance of `y` is
`n(N-1)/((n-1)N) · popVar y - (M-m)/(N(n-1)) · popVar (cluster totals)`](goal), with `n = mk`
and `N = Mk`. -/
theorem subsetAvg_popVar_clusterUnits {m : ℕ} (hmM : m ≤ Fintype.card C)
    (hM : 2 ≤ Fintype.card C) (hn : 2 ≤ m * k) (y : C × Fin k → ℝ) :
    subsetAvg univ m (fun ω => popVar (ω ×ˢ (univ : Finset (Fin k))) y) =
      ((m * k : ℝ) * ((Fintype.card C * k : ℝ) - 1) /
          (((m * k : ℝ) - 1) * (Fintype.card C * k : ℝ))) * popVar univ y -
        (((Fintype.card C : ℝ) - m) / ((Fintype.card C * k : ℝ) * ((m * k : ℝ) - 1))) *
          popVar univ (clusterTotal y) := by
  have hmM' : m ≤ (univ : Finset C).card := by rwa [card_univ]
  rw [subsetAvg_congr univ m (G := fun ω =>
      ((m * k : ℝ) * ∑ c ∈ ω, (∑ a : Fin k, y (c, a) ^ 2) - (∑ c ∈ ω, clusterTotal y c) ^ 2) /
        ((m * k : ℝ) * ((m * k : ℝ) - 1))) (fun ω hω => by
      have hω := mem_powersetCard.mp hω
      have hcard : (ω ×ˢ (univ : Finset (Fin k))).card = m * k := by
        rw [card_clusterUnits, hω.2]
      rw [popVar_eq_raw (hcard ▸ hn), hcard, sum_clusterUnits, sum_product]
      push_cast; rfl)]
  rw [subsetAvg_div_const, subsetAvg_sub, subsetAvg_const_mul, subsetAvg_sum_mem hmM',
    subsetAvg_sq_sum_mem hmM', card_univ]
  have hN : 2 ≤ (univ : Finset (C × Fin k)).card := by
    rw [card_univ_units]; nlinarith
  rw [popVar_eq_raw hN, popVar_eq_raw (by rwa [card_univ]), card_univ_units, card_univ,
    sum_univ_units y, sum_univ_units (fun i => y i ^ 2)]
  simp only [clusterTotal]
  have hM' : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast hM
  have hn' : (2 : ℝ) ≤ (m : ℝ) * k := by exact_mod_cast hn
  have hk : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hn
    · exact_mod_cast h
  have hm1 : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hn
    · exact_mod_cast h
  have hNk : (2 : ℝ) ≤ (Fintype.card C : ℝ) * k := by nlinarith
  push_cast
  exact clusterSample_alg _ _ _ _ _ _ hM' hn' hk hm1 hNk

end ExperimentLib.Statistics.DesignBased
