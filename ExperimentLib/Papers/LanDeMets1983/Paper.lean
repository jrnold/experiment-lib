/-
Index of Lan and DeMets, "Discrete sequential boundaries for clinical trials" (Biometrika 70(3),
659–663, 1983; no arXiv version), by section, equation and table: equation (1) and the
construction of Section 2, the three spending functions of Section 3 and Table 1.
`docs/notes/lan-demets-1983-proof-check.md` gives the verdicts.

Setting: the canonical group-sequential model of
`ExperimentLib/Statistics/Sequential/GroupSequential/`: Brownian motion observed at information
times `0 < t₁ < t₂ < ⋯`, `Z_i = B(t_i) / √t_i`. The construction itself is proved for any
sequence of statistics with atomless laws (`Spending.lean`) and specialized to `Z_i`
(`AlphaSpending.lean`).

Not formalized:
* Equation (1) as a first-passage probability (the reflection principle); its properties as a
  spending function are proved.
* The numerical claims of Section 3 and Table 1: recomputed in
  `tests/test_exact_lan_demets_1983.py`.
* The law of the iterated logarithm remark (Section 3) and the Slud–Wei construction (Section 2).
-/
module

public import ExperimentLib.Papers.LanDeMets1983.Basic
public import ExperimentLib.Papers.LanDeMets1983.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace LanDeMets1983
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Statistics.Sequential.GroupSequential

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Discrete sequential boundaries for clinical trials"
  authors := ["K. K. Gordon Lan", "David L. DeMets"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Biometrika 70(3), 659–663 (1983)"
  doi := some "10.2307/2336502"
  license := "Biometrika Trust copyright (no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-704"]
  note := "docs/notes/lan-demets-1983-proof-check.md"
  folders := ["ExperimentLib/Papers/LanDeMets1983"]
  source := .pdfText
  review := .rederivation

/-! ### Equation (1) -/

/-- Equation (1): `α₁*(t) = 2 - 2Φ(z_{α/2} / √t)` is nondecreasing, `0` at `0` and `α` at `1`.
That it equals the first-passage probability `pr(T ≤ t)` is not proved here. -/
@[paper_result "Equation (1)" (verdict := partialProof) (scope := cited)]
alias eq_1 := isSpendingFunction_obfSpending
/-- Equation (1): "`α*(t)` is strictly increasing in `t`". -/
@[paper_result "Equation (1)" (verdict := partialProof) (scope := cited)]
alias eq_1_strictMono := strictMonoOn_obfSpending
/-- Equation (1): `z_{α/2}` exists for every `α ∈ (0, 1)`. -/
@[paper_result "Equation (1)" (verdict := partialProof) (scope := cited)]
alias eq_1_quantile := exists_obfSpending_one

/-! ### §2: the construction -/

/-- Section 2: for any nondecreasing `α*` with `α*(0) = 0`, `α*(1) = α < 1` and any times, the
boundaries `b_i` exist and the probability of crossing by `t_i` is exactly `α*(t_i)`. The paper
asks `α*` to be increasing; nondecreasing suffices (a look with no new error to spend gets no
boundary, `⊤`). -/
@[paper_result "Section 2, construction" (verdict := asStated)]
alias sec_2_exact := measureReal_crossBy_ldBoundary
/-- Section 2: with `t_K = 1` the total size is `α`. -/
@[paper_result "Section 2, construction" (verdict := asStated)]
alias sec_2_size := measureReal_crossBy_ldBoundary_of_eq_one
/-- Section 2: the boundaries are the only ones with first-crossing probabilities
`α*(t_i) - α*(t_{i-1})`. -/
@[paper_result "Section 2, construction" (verdict := asStated)]
alias sec_2_unique := ldBoundary_unique
/-- Section 2: "we can find constants `b_2, …, b_K`": the boundary at a look with error left to
spend, `α*(t_i) > α*(t_{i-1})`, is a real number. -/
@[paper_result "Section 2, construction" (verdict := asStated)]
alias sec_2_real := ldBoundary_ne_top

/-- Section 2: `b₁ = √t₁ Φ⁻¹{2Φ(z_{α/2} / √t₁) - 1}`, on the `Z` scale
`Φ(c₁) = 2Φ(z_{α/2} / √t₁) - 1`. -/
@[paper_result "Section 2, first boundary" (verdict := asStated)]
alias sec_2_b1 := obf_first_boundary

/-- Section 2: "the evaluation of `b_i` depends only on `α*(t)` and `t₁, …, t_i`", not on `K`
or the later times. -/
@[paper_result "Section 2, dependence on past times" (verdict := asStated)]
alias sec_2_prefix := ldBoundary_congr

/-- Section 2: for a general process `S(t)`, "one can again compute the boundary points
consecutively". Proved for any sequence of statistics whose laws have no atoms, which the
paper's continuous-process setting does not state. -/
@[paper_result "Section 2, general processes" (verdict := conditional) (severity := remark)]
alias sec_2_general := measureReal_crossBy_spendingBoundary

/-- Section 2: the Slud–Wei construction (spending fixed amounts `α_i` regardless of the times):
a cited procedure, the special case of the construction with targets `α₁ + ⋯ + α_i`. -/
paper_not_formalized "Section 2, Slud and Wei" (scope := definition)

/-! ### §3: choice of `α*` -/

/-- Equation (2): the single-stage test as the spending function `0` before `1` and `α` at `1`:
a definition; not formalized separately. -/
paper_not_formalized "Equation (2)" (scope := definition)

/-- Section 3, case (ii): `α₂*(t) = α log{1 + (e - 1)t}` is a spending function for `α`. -/
@[paper_result "Section 3, case (ii)" (verdict := asStated)]
alias sec_3_ii := isSpendingFunction_pocockSpending

/-- Section 3, case (iii): `α₃*(t) = αt` is a spending function. -/
@[paper_result "Section 3, case (iii)" (verdict := partialProof) (severity := remark)]
alias sec_3_iii := isSpendingFunction_linearSpending
/-- Section 3, case (iii): "intermediate between" `α₁*` and `α₂*`, the upper half:
`αt ≤ α log{1 + (e - 1)t}` on `[0, 1]`. The lower half, `α₁*(t) ≤ αt`, holds for conventional
`α` but fails for large `α` (`α = 0.5`, `t = 0.5`: `0.340 > 0.25`; Python). -/
@[paper_result "Section 3, case (iii)" (verdict := partialProof) (severity := remark)]
alias sec_3_iii_le := linearSpending_le_pocockSpending

/-- Section 3: `α₁*(1/2) < 0.006` for `α = 0.05` (exact `0.00557`) and `α₂*(0.5) ≈ 0.62α`
(`log{(1 + e)/2} = 0.620`): reproduced. -/
paper_not_formalized "Section 3, numerical claims" (scope := numerical)

/-- Section 3: by the law of the iterated logarithm, `pr{B(t) ≥ c√t for some t ∈ (0, 1]} = 1`
for every `c`: a cited fact about Brownian motion; not formalized here. -/
paper_not_formalized "Section 3, iterated logarithm" (scope := cited)

/-- Table 1, one-sided boundaries for `K = 5` equally spaced looks, `α = 0.025` and `0.05`:
recomputed. All 50 entries agree to the printed two decimals except two for `α₁*` at
`α = 0.025`. The finding is `c₁`: exact `4.877`, printed `4.90`. The other, `c₂` exact `3.357`
printed `3.35`, is a last-digit rounding nit. The O'Brien–Fleming and Pocock
rows are the two-sided `2α` constants, whose one-sided size is `α` to within `4·10⁻⁶`. -/
paper_not_formalized "Table 1" (severity := minor) (scope := numerical)

/-- Section 3: capping `c_i` at `3.5` turns `(4.23, 2.89, 2.30, 1.96, 1.74)` into
`(3.50, 2.91, 2.30, 1.96, 1.74)`: reproduced, spending later looks from the cumulative targets. -/
paper_not_formalized "Section 3, capped boundary" (scope := numerical)

/-- Section 1: the two-sided symmetric test (spend `α/2` on each side). Its size is at most `α`
and, for the functions of Table 1, below `α` by less than `10⁻⁵`; checked numerically. An exact
two-sided version (spending on `|Z_i|`) is `measureReal_crossBy_ldBoundaryTwoSided`. -/
paper_not_formalized "Section 1, two-sided tests" (severity := remark)

/-! ### Witnesses -/

/-- The hypotheses of `measureReal_crossBy_ldBoundary` are satisfiable. -/
@[paper_witness "Section 2, construction"]
alias witness_measureReal_crossBy_ldBoundary_applied :=
  WitnessApplied.measureReal_crossBy_ldBoundary_model
/-- The hypotheses of `obf_first_boundary` are satisfiable. -/
@[paper_witness "Section 2, first boundary"]
alias witness_obf_first_boundary_applied := WitnessApplied.obf_first_boundary_model
/-- The hypotheses of `ldBoundary_congr` are satisfiable. -/
@[paper_witness "Section 2, dependence on past times"]
alias witness_ldBoundary_congr_applied := WitnessApplied.ldBoundary_congr_model
/-- The hypotheses of `measureReal_crossBy_spendingBoundary` are satisfiable. -/
@[paper_witness "Section 2, general processes"]
alias witness_measureReal_crossBy_spendingBoundary_applied :=
  WitnessApplied.measureReal_crossBy_spendingBoundary_model

end Paper
end LanDeMets1983
end ExperimentLib
