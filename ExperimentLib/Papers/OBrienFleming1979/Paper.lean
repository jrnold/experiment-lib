/-
Index of O'Brien and Fleming, "A multiple testing procedure for clinical trials" (Biometrics
35(3), 549–556, 1979; no arXiv version), by section and table: the procedure of Section 2, the
normal approximation and Tables 1–2 of Section 3, the comparisons of Section 4 (Tables 3–6) and
the example of Section 5 (Table 7). `docs/notes/obrien-fleming-1979-proof-check.md` gives the
verdicts.

Setting: the canonical group-sequential model of
`ExperimentLib/Statistics/Sequential/GroupSequential/` at `N` equally spaced looks, with the
boundary `|Z_n| ≥ c √(N / n)` (`Boundary.lean`); `c² = P(N, α)`.

Not formalized:
* The Pearson identity `χ²(n) = Z_n²` (checked in exact rational arithmetic in Python).
* Tables 1, 2 and 4 (Monte Carlo): recomputed exactly by recursive numerical integration in
  `tests/test_exact_obrien_fleming_1979.py`.
* Tables 3, 5 and 6: Monte Carlo for binomial data; not reproduced.
-/
module

public import ExperimentLib.Papers.OBrienFleming1979.Basic
public import ExperimentLib.Papers.OBrienFleming1979.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace OBrienFleming1979
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "A Multiple Testing Procedure for Clinical Trials"
  authors := ["Peter C. O'Brien", "Thomas R. Fleming"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Biometrics 35(3), 549–556 (1979)"
  doi := some "10.2307/2530245"
  license := "International Biometric Society copyright (no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-706"]
  note := "docs/notes/obrien-fleming-1979-proof-check.md"
  folders := ["ExperimentLib/Papers/OBrienFleming1979"]
  source := .pdfText
  review := .rederivation

/-! ### §2: the procedure -/

/-- Section 2: reject at test `n` if `(n / N) χ²(n) ≥ P(N, α)`. With `χ²(n) = Z_n²` this is the
boundary `√P · √(N / n)` on `|Z_n|`. Only this normal-theory reformulation is proved; the binomial
procedure and the Pearson identity are not formalized (the identity is checked in Python). -/
@[paper_result "Section 2" (verdict := partialProof) (scope := definition)]
alias sec_2 := obf_rule_iff

/-! ### §3: the stopping bound -/

/-- Section 3: the normal approximation `Z_n* = (U_1 + ⋯ + U_n)/√n` with `U_i` independent
standard normals is the canonical statistic at equally spaced times. The reduction from the data
(Pearson `χ²` with one degree of freedom per group, `T_n = Z_n²`) is recorded in the note's
readings and ledger. -/
@[paper_result "Section 3, normal approximation" (verdict := asStated) (scope := definition)]
alias sec_3_normal := Statistics.Sequential.GroupSequential.zStat_equalTimes
/-- The hypotheses of `zStat_equalTimes` are satisfiable. -/
@[paper_witness "Section 3, normal approximation"]
alias witness_sec_3_normal := ExperimentLib.OBrienFleming1979.witness_sec_3_normal

/-- Section 3: `max T_n` has the law of `max W(n / N)²`, for any process `W` with the
finite-dimensional laws of Brownian motion. -/
@[paper_result "Section 3, Brownian motion" (verdict := asStated)]
alias sec_3_max := max_T_eq_max_brownian
/-- Section 3: pointwise in the model, `T_n` is the square of the partial sum `B(n / N)`. -/
@[paper_result "Section 3, Brownian motion" (verdict := asStated)]
alias sec_3_T := T_eq
/-- Section 3: the rule on `Z_n` is the flat rule on `|B(n / N)|`. -/
@[paper_result "Section 3, Brownian motion" (verdict := asStated)]
alias sec_3_partialSum := obf_rule_iff_partialSum
/-- `max_T_eq_max_brownian` applied to a Brownian motion. -/
@[paper_witness "Section 3, Brownian motion"]
alias witness_sec_3_max := ExperimentLib.OBrienFleming1979.max_T_eq_max_brownian_model
/-- The hypotheses of `T_eq` and `obf_rule_iff_partialSum` are satisfiable. -/
@[paper_witness "Section 3, Brownian motion"]
alias witness_sec_3_brownian := ExperimentLib.OBrienFleming1979.witness_sec_3_brownian

/-- Section 3: `P(N, α)`, the `1 - α` percentile of `max T_n`, exists and is unique. -/
@[paper_result "Section 3, P(N, α)" (verdict := asStated) (scope := definition)]
alias sec_3_size := obf_size
/-- Section 3: uniqueness of `P(N, α)`. -/
@[paper_result "Section 3, P(N, α)" (verdict := asStated) (scope := definition)]
alias sec_3_unique := obf_unique
/-- Section 3: `P(N, α) > 0`. -/
@[paper_result "Section 3, P(N, α)" (verdict := asStated) (scope := definition)]
alias sec_3_pos := obf_pos
/-- Supporting lemma, not stated by the paper: the size strictly decreases in `√P`, which gives
uniqueness of `P(N, α)`. -/
alias sec_3_strictAnti := obf_strictAntiOn

/-- Section 3: `χ²(n) = Z_n²` with the pooled variance estimate (the usual Pearson statistic of
a `2 × 2` table). Checked in exact rational arithmetic on random tables and on Table 7. -/
paper_not_formalized "Section 3, Pearson statistic"

/-- Table 1 (`P(N, α)`, 10,000 Monte Carlo samples). The bound `P(N, α) ≥ χ²_{1,1-α}` (from the
proved fact that the final test alone has size at most `α`) is violated by 12 printed entries,
among them the whole `α = 0.001` row except `N = 4`. The exact values, computed by numerical
integration, differ from the printed ones by at most 2.04 Monte Carlo standard errors (largest `α =
0.005`, `N = 3`, then `1.65` at `α = 0.03`, `N = 3`; `1.31` at `α = 0.001`, `N = 1`), so the
violations are sampling noise, as the paper's Monte Carlo method allows. -/
@[paper_result "Table 1" (verdict := notFormalized) (severity := remark) (scope := numerical)]
alias table_1_lower_bound := obf_nominal_le

/-- Section 3: approximating `P(N, α)` by `χ²_{1,1-α}` gives size "nearly equal to `α`" for
`N ≤ 5` (Table 2). Exact sizes rise with `N` to `0.1267`, `0.0610` and `0.0115` at `N = 5` for
`α = 0.10`, `0.05`, `0.01`. Table 2 prints six entries below `α`, which the bound rules out for
the exact sizes; all are within 1.6 Monte Carlo standard errors (for example `0.0976` at `N = 1`,
`α = 0.10`, is 0.8 standard errors low), so they are noise. -/
paper_not_formalized "Table 2" (severity := remark) (scope := numerical)

/-- Section 3: for large `N` the size of the `χ²` approximation is "nearly `2α`, for
`α ≤ 0.5`": the limit is `P(sup_{t ≤ 1} |W(t)| ≥ z_{α/2})`, which is `2α` to within `2·10⁻⁶` for
`α ≤ 0.1` and `0.915` at `α = 0.5`. -/
paper_not_formalized "Section 3, large N" (severity := remark)

/-- Table 4, the share of rejections at each test: recomputed. Printed shares are within three
Monte Carlo standard errors of the exact ones. The least likely is `N = 3`, `α = 0.05`, test 1:
printed `0.0`, exact `1.04` percent, so about 5 of roughly 500 rejections (Poisson chance of none
about `0.006`). -/
paper_not_formalized "Table 4" (severity := remark) (scope := numerical)

/-- Tables 3, 5 and 6: Monte Carlo comparisons of size, power and average sample size with
binomial data (1,000 samples); not reproduced. -/
paper_not_formalized "Tables 3, 5 and 6" (scope := numerical)

/-- Section 5 and Table 7: the cumulative `χ²(n)` values `0.618`, `3.783`, `5.507` and the
single-sample one-sided `P = 0.010` are reproduced. The claim that the procedure with `α = 0.01`
(one-sided) rejects at test 3 is false: it needs `5.507 ≥ P(3, 0.02)`, true for the printed
`5.462` but false for the exact `5.539`. The printed value is 0.65 Monte Carlo standard errors
below the exact one, so the error comes from Monte Carlo noise in Table 1. Reading the example as
two-sided `α = 0.01` would not reject either (`P(3, 0.01) = 6.503` printed, `6.734` exact). With
`N = 4` and `α = 0.05` it does stop at test 3 (`4.13 ≥ 3.00`). Pocock's procedure reaches
one-sided level `0.022`, printed "approximately `0.025`". -/
paper_not_formalized "Section 5" (severity := moderate) (scope := numerical)

end Paper
end OBrienFleming1979
end ExperimentLib
