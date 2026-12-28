/-
Index of Liu, Mao and Kang, "Trustworthy Online Marketplace Experimentation with Budget-split
Design" (arXiv:2012.08724v1), by the paper's numbering. Definitions, assumptions, examples and
theorems have separate counters. `docs/notes/liu-mao-kang-proof-check.md` gives the verdicts.

Not formalized: Assumption 1 (no interference under unlimited budgets), which no formal result
needs; Definition 2 and Assumption 2, which enter as the restricted-campaign outcome `Yr w S i`
rather than as separate declarations; the power analysis and the case studies.
-/
module

public import ExperimentLib.Papers.LiuMaoKang.Witness
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LiuMaoKang
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Trustworthy Online Marketplace Experimentation with Budget-split Design"
  authors := ["Min Liu", "Jialiang Mao", "Kang Kang"]
  arxiv := "2012.08724"
  arxivVersion := 1
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := []
  note := "docs/notes/liu-mao-kang-proof-check.md"
  folders := ["ExperimentLib/Papers/LiuMaoKang"]
  source := .latex
  review := .rederivation

/-- Definition 1: the member-level completely randomized design, as the mean over a uniformly
random `K`-subset of the members. The printed weights `η(W) = 1` are unnormalized (nit). -/
@[paper_result "Definition 1" (verdict := asStated) (severity := nit) (scope := definition)]
alias def_1 := avgSub

/-- Example 1: if the campaign already spends its whole budget under control and revenue is capped
by the budget, the revenue effect is at most zero. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := tauStar_nonpos

/-- Example 2: the naive estimator's bias under a completely randomized design. Display (2.5)
gives control members `N₁ − 1` treated others; they have `N₁`, which is what is proved. -/
@[paper_result "Example 2" (verdict := asStated) (severity := minor)]
alias example_2_bias := expNaive_sub_tauC
/-- Example 2: under diminishing returns the bias is positive. Only two links of chain (2.4)
matter, weakly, with one strict for some member; the middle link plays no role. -/
@[paper_result "Example 2" (verdict := asStated) (severity := minor)]
alias example_2_pos := tauC_lt_expNaive
/-- Example 2: the paper's chain (2.4) gives a positive bias. -/
@[paper_result "Example 2" (verdict := asStated) (severity := minor)]
alias example_2_chain := tauC_lt_expNaive_of_chain

/-- Assumption 3 (stable system) at bucket size `K`. -/
@[paper_result "Assumption 3" (verdict := asStated) (scope := definition)]
alias assumption_3 := StableSystem

/-- Theorem 1 as stated: with equal buckets and `p = 1/2` the budget-split estimator is unbiased. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1 := expBS_eq_tau_half
/-- Theorem 1 holds for any bucket size `0 < N₁ < N` and any `p`; the equal split only lets
Assumption 3 be used at one size. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := remark)]
alias thm_1_general := expBS_eq_tau

/-- Two members split one and one, with restricted outcomes that depend on the bucket: every
hypothesis of Theorem 1 holds and the mean is `τ`. -/
@[paper_witness "Theorem 1" "Assumption 3"]
alias witness_thm_1 := Witness.witness_expBS

/-- Two members with one treated satisfy chain (2.4), and the naive estimator overestimates. -/
@[paper_witness "Example 2"]
alias witness_example_2 := Witness.witness_naive

/-! ### Not formalized -/

/-- No interference when budgets are unlimited. No formal result needs it. -/
paper_not_formalized "Assumption 1" (scope := definition)

/-- The proportionally restricted campaign. It enters as the outcome `Yr w S i` of member `i`
when the campaign is restricted to the members `S` with budget `|S|B/N`. -/
paper_not_formalized "Definition 2" (scope := definition)

/-- Limited interference: a restricted campaign's outcomes depend only on its own bucket. It is
built into the type of `Yr w S i`. -/
paper_not_formalized "Assumption 2" (scope := definition)

end Paper
end LiuMaoKang
end ExperimentLib
