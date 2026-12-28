/-
Index of Pocock, "Group sequential methods in the design and analysis of clinical trials"
(Biometrika 64(2), 191–199, 1977; no arXiv version), by section and table: the normal design of
Section 2, Tables 1–4, the examples of Sections 2–4 and the simulation Tables 5–7.
`docs/notes/pocock-1977-proof-check.md` gives the verdicts.

Setting: the canonical group-sequential model of
`ExperimentLib/Statistics/Sequential/GroupSequential/` at `N` equally spaced looks:
`Z_i = (ξ₁ + ⋯ + ξ_i) / √i` with independent standard normal `ξ_j` (`Canonical.lean`), and the
two-sided test that stops at the first `|Z_i| ≥ c` (`Boundary.lean`).

Not formalized:
* Tables 1–4 and the numerical examples (numerical quadrature): recomputed in
  `tests/test_exact_pocock_1977.py` by recursive numerical integration.
* Section 3 and Tables 5–7: normal approximations for other responses, justified by Monte Carlo.
-/
module

public import ExperimentLib.Papers.Pocock1977.Basic
public import ExperimentLib.Papers.Pocock1977.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace Pocock1977
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Group sequential methods in the design and analysis of clinical trials"
  authors := ["Stuart J. Pocock"]
  arxiv := ""
  arxivVersion := 0
  venue := some "Biometrika 64(2), 191–199 (1977)"
  doi := some "10.1093/biomet/64.2.191"
  license := "Biometrika Trust copyright (no open licence)"
  formalPapers := .ineligible
  linear := ["JRN-705"]
  note := "docs/notes/pocock-1977-proof-check.md"
  folders := ["ExperimentLib/Papers/Pocock1977"]
  source := .pdfText
  review := .rederivation

/-! ### §2: the normal design with known variance -/

/-- Section 2: `d̄_i` is normal with mean `δ` and variance `2σ²/(in)`, for independent normal group
differences with mean `δ` and variance `2σ²/n`. -/
@[paper_result "Section 2, test statistic" (verdict := asStated) (severity := nit)]
alias sec_2_dbar := hasLaw_dbar
/-- Section 2: under the null hypothesis `|√(in) d̄_i / (√2 σ)| ≥ c` has probability
`P(|N(0, 1)| ≥ c)`, the level of the two-sided test after `i` groups. The printed `P_i` omits the
absolute value that a two-sided test needs (page 192). -/
@[paper_result "Section 2, test statistic" (verdict := asStated) (severity := nit)]
alias sec_2_level := single_look_level
/-- Section 2: the canonical statistic at equally spaced looks is `Z_i = (ξ_1 + ⋯ + ξ_i)/√i`. -/
@[paper_result "Section 2, test statistic" (verdict := asStated) (severity := nit)]
alias sec_2_stat := Statistics.Sequential.GroupSequential.zStat_equalTimes

/-- Section 2: for `N` groups and overall size `α ∈ (0, 1)` there is a nominal critical value `c`
(the deviate `z` of Table 1, with `α' = P(|N(0, 1)| ≥ c)`) giving size exactly `α`. The paper
takes existence for granted; it is proved here. -/
@[paper_result "Section 2, nominal level" (verdict := asStated)]
alias sec_2_size := pocock_size
/-- Section 2: the critical value is unique. -/
@[paper_result "Section 2, nominal level" (verdict := asStated)]
alias sec_2_unique := pocock_unique
/-- Supporting lemma, not stated by the paper: the critical value is positive. -/
alias sec_2_pos := pocock_pos
/-- Supporting lemma, not stated by the paper: the size strictly decreases in the critical value,
which gives uniqueness and makes the numerical search for `c` well posed. -/
alias sec_2_strictAnti := pocock_strictAntiOn
/-- Section 2: the nominal level `α'` is at most `α` (Table 1 shows it is much smaller). A
supporting fact the paper does not state; it backs the Table 1 discussion. -/
@[paper_result "Section 2, nominal level" (verdict := asStated)]
alias sec_2_nominal_le := pocock_nominal_le

/-- Section 2: "given `N` and `α` the value of `α'` does not depend on `n`": for every `n` and `σ`,
the repeated test on the data has size `α` if and only if its critical value is the constant
`pocockConstant N α`, so `α'` is that constant's nominal level. -/
@[paper_result "Section 2, independence of n" (verdict := asStated)]
alias sec_2_size_data := stop_prob_null_iff
/-- Section 2: the pointwise identity behind it. The null statistic is `Z_i` at equally spaced times
for every `n` and `σ`. -/
@[paper_result "Section 2, independence of n" (verdict := asStated)]
alias sec_2_null := standardized_null

/-- Section 2: the power is a function of `Δ = √n δ / (√2 σ)`. The probability that the test on the
data stops within `N` groups is `power N c Δ`. -/
@[paper_result "Section 2, power depends on Δ" (verdict := asStated)]
alias sec_2_power := stop_prob_eq_power
/-- Section 2: the pointwise identity behind it, with `s = σ √(2 / n)`. -/
@[paper_result "Section 2, power depends on Δ" (verdict := asStated)]
alias sec_2_alt := standardized_alt
/-- Section 2: `δ / (σ √(2 / n)) = √n δ / (√2 σ) = Δ`. -/
@[paper_result "Section 2, power depends on Δ" (verdict := asStated)]
alias sec_2_delta := delta_eq

/-- Table 1, the constant `z` and nominal level `α'` for `N = 2, …, 20` and `α = 0.05, 0.01`:
recomputed by recursive numerical integration. 25 of 26 deviates and 25 of 26 levels agree within
half a unit in the last digit plus `0.0002` (`N = 20`, `α = 0.01` is `3.2247`, printed `3.224`).
`N = 12`, `α = 0.05`: `z = 2.588`, not `2.585` (the printed `α' = 0.0097` fits either value).
`N = 7`, `α = 0.05`: `α' = 0.01294`, printed `0.0130`. Both are last-digit slips. -/
paper_not_formalized "Table 1" (severity := nit) (scope := numerical)

/-- Section 2: "for `α = 0.05` and `N = 11` the nominal significance level `α' = 0.01`": the
exact value is `0.0101`, as Table 1 prints. -/
paper_not_formalized "Section 2, N = 11" (scope := numerical)

/-- Table 2, `Δ` for power `0.5`–`0.99`: recomputed; the printed entries are mostly within
`0.001`. Two are wrong: `N = 1`, `α = 0.01`, power `0.99` is `z_{0.005} + z_{0.01} = 4.902`, not
`4.920` (so `n` is 0.73% too large); `N = 12`, `α = 0.01`, power `0.99` is `1.545`, not `1.502` (at
`1.502` the power is below `0.99`). The rest agree to within `0.0012`. -/
paper_not_formalized "Table 2" (severity := minor) (scope := numerical)

/-- Table 3, the expected number of groups under the alternative: recomputed at the printed and
the exact `Δ`. The entry for `N = 12`, `α = 0.01`, power `0.99` (`5.03`) is right for the wrong
`Δ = 1.502` of Table 2; at the correct `Δ` it is `4.80`. `N = 20`, `α = 0.01`, power `0.99` is
`7.70`, not `7.67`. The rest agree. -/
paper_not_formalized "Table 3" (severity := minor) (scope := numerical)

/-- Section 2 example and Table 4 (`α = 0.05`, `δ = 0.5σ`, power `0.9`): `n = 2(Δ/0.5)²`, `nN`
and the average sample size are reproduced, except that `nN` is off in the last digit for
`N = 2, 3, 5, 10` (exact `Δ` gives `92.47`, `96.72`, `101.42`, `106.82`; printed `92.4`, `96.6`,
`101.5`, `106.9`), a rounding matter. `N = 20` (`111.41`, printed `111.4`) is right. -/
paper_not_formalized "Table 4" (severity := nit) (scope := numerical)

/-- Section 2 example: `n = 2 (1.592 / 0.5)² = 20.27` (`20.276`, truncated) and
`2.838 × 20.27 = 57.5`: reproduced. -/
paper_not_formalized "Section 2, example" (scope := numerical)

/-- Section 2: the McPherson–Armitage design (`n = 1`, `N = 121`) has maximum `121` and average
`58.3` per treatment at `δ = 0.5σ`. A Pocock boundary with `N = 121` and `α = 0.05` has power
`0.900` and average `58.2`; consistent, the small difference reflecting a different program. -/
paper_not_formalized "Section 2, McPherson design" (severity := remark) (scope := numerical)

/-- Section 3: the worked examples `λ_A / λ_B = 1.37` (exponential), `π_B = 0.6552` or `0.3448`
(binary) and `0.467σ` (Wilcoxon) follow from Table 2 and the stated approximations: reproduced.
The size and power estimates of Section 3 and Tables 5–7 are Monte Carlo and not reproduced. -/
paper_not_formalized "Section 3" (scope := numerical)

/-- Tables 5–7: Monte Carlo estimates of size and power for the `t`, binary, Wilcoxon and
stratified tests; not reproduced. -/
paper_not_formalized "Tables 5–7" (scope := numerical)

/-- Section 4.1: `α' = 0.0158` and `Δ = 0.994`, `1.592` for `N = 5` are read from Tables 1–2;
reproduced. The simulation estimates are not. -/
paper_not_formalized "Section 4.1" (scope := numerical)

/-! ### Witnesses -/

/-- The law of `d̄_i` and the single-look level on a concrete design. -/
@[paper_witness "Section 2, test statistic"]
alias witness_sec_2_dbar := WitnessApplied.hasLaw_dbar_model
/-- The size statement on a concrete design. -/
@[paper_witness "Section 2, independence of n"]
alias witness_sec_2_size_data := WitnessApplied.stop_prob_null_iff_model
/-- The power statement on a concrete design. -/
@[paper_witness "Section 2, power depends on Δ"]
alias witness_sec_2_power := WitnessApplied.stop_prob_eq_power_model

/-- The statistic formula applied to `ω j = j` at `N = 4` looks: `Z_3 = 3`. -/
@[paper_witness "Section 2, test statistic"]
alias witness_sec_2_stat := WitnessApplied.zStat_equalTimes_model
/-- The null reduction applied with scale `s = 2` to `ω j = j` at `N = 4` looks. -/
@[paper_witness "Section 2, independence of n"]
alias witness_sec_2_null := WitnessApplied.standardized_null_model
/-- The alternative reduction applied with `δ = 1`, `s = 2` to `ω j = j`. -/
@[paper_witness "Section 2, power depends on Δ"]
alias witness_sec_2_alt := WitnessApplied.standardized_alt_model

end Paper
end Pocock1977
end ExperimentLib
