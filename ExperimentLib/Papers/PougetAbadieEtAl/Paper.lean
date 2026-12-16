/-
Index of Pouget-Abadie, Saveski, Saint-Jacques, Duan, Xu, Ghosh, and Airoldi, "Testing for
arbitrary interference on experimentation platforms" (arXiv:1704.01190v4), by the paper's
numbering. Each numbered result has aliases pointing to the Lean that formalizes it; where the
printed statement is wrong, the aliases name the counterexample and the corrected statement.
`docs/notes/pouget-abadie-interference-test-proof-check.md` gives the verdicts.
-/
module

public import ExperimentLib.Papers.PougetAbadieEtAl.SingleDesign
public import ExperimentLib.Papers.PougetAbadieEtAl.Test
public import ExperimentLib.Papers.PougetAbadieEtAl.Examples
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib.PougetAbadieEtAl.Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Testing for arbitrary interference on experimentation platforms"
  authors := ["Jean Pouget-Abadie", "Martin Saveski", "Guillaume Saint-Jacques", "Weitao Duan",
    "Ya Xu", "Souvik Ghosh", "Edoardo Maria Airoldi"]
  arxiv := "1704.01190"
  arxivVersion := 4
  venue := none
  license := "arXiv-1.0"
  source := .latex
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/pouget-abadie-interference-test-proof-check.md"
  folders := ["ExperimentLib/Papers/PougetAbadieEtAl"]

/-! ### The single designs -/

/-- Lemma 1, mean: under complete randomization the difference in means is unbiased. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_mean := expect_dim_cr
/-- Lemma 1, variance: Neyman's `S_t/n_t + S_c/n_c - S_tc/N`. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_var := var_dim_cr

/-- Lemma 2, mean: under cluster randomization the Horvitz–Thompson estimator is unbiased, for
clusters of any sizes. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2_mean := expect_ht_cbr
/-- Lemma 2, variance: `(M/N)² (S⁺_t/m_t + S⁺_c/m_c - S⁺_tc/M)`, for clusters of any sizes. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2_var := var_ht_cbr

/-- Lemma 3, complete randomization: `E(τ̂_cr) = β - γ/(N-1)` under the linear model, stated
for general interference weights. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3_cr := expect_tauCr_linear
/-- Lemma 3, cluster randomization: `E(τ̂_cbr) = β + γ(Mρ_C - 1)/(M-1)`, for clusters of any
sizes. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3_cbr := expect_tauCbr_linear
/-- Lemma 3's model: the paper's neighbourhood weights `1{j ∈ N_i}/|N_i|` are interference
weights when neighbourhoods are nonempty and exclude the unit. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3_nbWeight := nbWeight_spec
/-- Lemma 3's `ρ_C`: for neighbourhood weights it is the paper's average of
`|N_i ∩ C(i)|/|N_i|`. -/
@[paper_result "Lemma 3" (verdict := asStated)]
alias lemma_3_rhoC := rhoC_nbWeight

/-! ### The hierarchical design -/

/-- Theorem 1, first display: under SUTVA `E(Δ) = 0`; true. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias theorem_1_mean := hierE_delta
/-- Theorem 1, corrected: the exact variance of `Δ`, whose expected cr-arm variance has
`(N-1)/N` where the paper's proof has `(M-1)/M`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias theorem_1_var := var_delta_eq
/-- Theorem 1's remainder is not `O(M²σ²_cr/(n_cr N²))`: in a family with `k`-unit clusters it
is `-4(k-1)/(3(2k-1)(4k-1))` against a claimed order of `1/(k³(4k-1))`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias theorem_1_family := thm1_family
/-- Theorem 1's `O` claim fails: no constant bounds the remainder by `M²σ²_cr/(n_cr N²)`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := moderate)]
alias theorem_1_counterexample := thm1_remainder_unbounded

/-- Corollary 1: the Chebyshev test has size at most `α` when `σ̂²` bounds the variance surely
and is positive (the paper leaves `σ̂² = 0` implicit). -/
@[paper_result "Corollary 1" (verdict := asStated) (severity := remark)]
alias corollary_1 := chebyshev_test_size

/-- Theorem 2 is false: with 6 clusters of 2, `var(Δ) = 7/20` but `E(σ̂²) = 1/4`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias theorem_2_counterexample := thm2_counterexample
/-- Theorem 2, the exact gap: `E(σ̂²) - var(Δ) = E_W S_{cr,tc}/n_cr - M S⁺_tc/(N n_cr)`,
negative when effects vary across clusters but not within them. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias theorem_2_gap := expect_sigmaHat_sub_var
/-- Theorem 2, the expectation of `σ̂²`. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias theorem_2_expect := expect_sigmaHat
/-- Theorem 2, second claim: for a constant effect `E(σ̂²) = var(Δ)`; true. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias theorem_2_constant := expect_sigmaHat_eq_var_of_constant
/-- Theorem 2, repaired: `σ̂² + 2M/(N n_cr)(Ŝ⁺_{cbr,t} + Ŝ⁺_{cbr,c})` is conservative in
expectation. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := major)]
alias theorem_2_repaired := expect_sigmaHatRepaired_ge_var

/-- Theorem 3, corrected: under Fisher's null, `var(Δ) = n_cr/(n_cr,t n_cr,c) E_W S_cr +
k⁻² m_cbr/(m_cbr,t m_cbr,c) S⁺`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := major)]
alias theorem_3 := var_delta_fisher
/-- Theorem 3's printed formula is wrong: `62/21` where the variance is `8/9`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := major)]
alias theorem_3_counterexample := thm3_counterexample

/-- Theorem 4, corrected: the exact `E(Δ)` under the linear model and the hierarchical design. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := moderate)]
alias theorem_4 := expect_deltaLin
/-- Theorem 4, the approximation: `|E(Δ) + γρ_C| ≤ |γ|(1/(n_cr-1) + 1/(M-1))`, so
`E(Δ) ≈ -γρ_C`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := moderate)]
alias theorem_4_approx := abs_expect_deltaLin_add_le
/-- Theorem 4's printed sign is wrong: `E(Δ)` stays about `2|γ|ρ_C` away from `γρ_C`. -/
@[paper_result "Theorem 4" (verdict := corrected) (severity := moderate)]
alias theorem_4_sign := abs_expect_deltaLin_sub_ge

/-! ### Not formalized -/

/-- Bernoulli against complete randomization. It follows from Lemma 1 and Lemma 4 by
conditioning on the number treated; without Lemma 4 in Lean it would be conditional on it.
Checked by exact enumeration for `N = 8` in the mirror test. -/
paper_not_formalized "Theorem 5"

/-- A truncated binomial inverse-moment bound. True with constant `14/3`, but the printed proof
bounds its second term wrongly (finding 5). The sum manipulations around the Chao–Strawderman
identity are a separate project; checked by hand and on a grid in the mirror test. -/
paper_not_formalized "Lemma 4" (severity := minor)

end ExperimentLib.PougetAbadieEtAl.Paper
