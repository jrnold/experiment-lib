module

public import ExperimentLib.Papers.PougetAbadieEtAl.Linear

/-!
# Neyman's formulas for the two single designs (Lemmas 1 and 2)

Pouget-Abadie et al. (2019), Lemmas 1 and 2, under SUTVA: the difference in means under
complete randomization and the Horvitz–Thompson estimator under cluster randomization are
unbiased for the average effect, with Neyman's variances. Lemma 2 holds for clusters of any
sizes, as the paper's text says.

## Main results

* `expect_dim_cr`, `var_dim_cr`: Lemma 1.
* `expect_ht_cbr`, `var_ht_cbr`: Lemma 2.

## References

* [pougetabadie2019]
* [neyman1923]
-/

@[expose] public section

open scoped BigOperators
open Finset ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.PougetAbadieEtAl

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- **Lemma 1, mean.** Under complete randomization of [`n_t` of the `N` units,
`0 < n_t < N`](hyp:hr), [the difference in means is unbiased for the average effect](goal). -/
theorem expect_dim_cr {nt : ℕ} (hr : 0 < nt) (hrn : nt < Fintype.card U) (y1 y0 : U → ℝ) :
    subsetAvg univ nt (dimOn univ nt y1 y0) = (∑ i, y1 i - ∑ i, y0 i) / Fintype.card U := by
  rw [subsetAvg_dimOn hr (by rwa [card_univ]), card_univ]

/-- **Lemma 1, variance.** Under the same design, [`var(τ̂_cr) = S_t/n_t + S_c/n_c -
S_tc/N`](goal). -/
theorem var_dim_cr {nt : ℕ} (hr : 0 < nt) (hrn : nt < Fintype.card U) (y1 y0 : U → ℝ) :
    subsetVar univ nt (dimOn univ nt y1 y0) =
      popVar univ y1 / nt + popVar univ y0 / ((Fintype.card U : ℝ) - nt) -
        popVar univ (fun i => y1 i - y0 i) / Fintype.card U := by
  rw [subsetVar_dimOn hr (by rwa [card_univ]), card_univ]

/-- The [Horvitz–Thompson estimator under cluster randomization](goal),
`τ̂_cbr = (M/N)(Ȳ⁺_t - Ȳ⁺_c)`, with treated clusters `B`. -/
noncomputable def htCbr (cl : U → C) (mt : ℕ) (y1 y0 : U → ℝ) (B : Finset C) : ℝ :=
  ((Fintype.card C : ℝ) / Fintype.card U) * dimOn univ mt (clTotal cl y1) (clTotal cl y0) B

omit [DecidableEq U] in
theorem sum_clTotal (cl : U → C) (y : U → ℝ) : ∑ c, clTotal cl y c = ∑ i, y i :=
  Finset.sum_fiberwise univ cl y

omit [DecidableEq U] in
/-- **Lemma 2, mean.** Under cluster randomization of [`m_t` of the `M` clusters,
`0 < m_t < M`](hyp:hr), clusters of any sizes, [the Horvitz–Thompson estimator is unbiased for
the average effect](goal). -/
theorem expect_ht_cbr (cl : U → C) {mt : ℕ} (hr : 0 < mt) (hrn : mt < Fintype.card C)
    (y1 y0 : U → ℝ) :
    subsetAvg univ mt (htCbr cl mt y1 y0) = (∑ i, y1 i - ∑ i, y0 i) / Fintype.card U := by
  unfold htCbr
  rw [subsetAvg_const_mul, subsetAvg_dimOn hr (by rwa [card_univ]), card_univ, sum_clTotal,
    sum_clTotal]
  have hM : (0 : ℝ) < Fintype.card C := by
    have : 0 < Fintype.card C := by omega
    exact_mod_cast this
  field_simp

omit [DecidableEq U] in
/-- **Lemma 2, variance.** Under the same design, [`var(τ̂_cbr) = (M/N)² (S⁺_t/m_t + S⁺_c/m_c -
S⁺_tc/M)`](goal), with `S⁺` the variances of the cluster totals. -/
theorem var_ht_cbr (cl : U → C) {mt : ℕ} (hr : 0 < mt) (hrn : mt < Fintype.card C)
    (y1 y0 : U → ℝ) :
    subsetVar univ mt (htCbr cl mt y1 y0) =
      ((Fintype.card C : ℝ) / Fintype.card U) ^ 2 *
        (popVar univ (clTotal cl y1) / mt +
          popVar univ (clTotal cl y0) / ((Fintype.card C : ℝ) - mt) -
          popVar univ (fun c => clTotal cl y1 c - clTotal cl y0 c) / Fintype.card C) := by
  unfold htCbr
  rw [subsetVar_const_mul, subsetVar_dimOn hr (by rwa [card_univ]), card_univ]

end ExperimentLib.PougetAbadieEtAl
