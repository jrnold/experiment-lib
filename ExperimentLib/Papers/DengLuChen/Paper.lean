/-
Index of Deng, Lu & Chen, "Continuous Monitoring of A/B Tests without Pain: Optional Stopping in
Bayesian Testing" (arXiv:1602.05549v1), by the paper's numbering. The paper has one theorem,
four examples and fourteen numbered equations (1)–(14) in order of appearance; the appendix
equations are (11)–(14). `docs/notes/deng-lu-chen-proof-check.md` gives the verdicts.

Not formalized:
* Theorem 1 for general (continuous) data and unbounded stopping times. The formalization is on a
  finite sample space, which covers every finite-horizon test with discrete data; the general
  form `E₁[f] = E₀[f BF_τ]` it proves is the statement that also repairs the continuous case.
* Equations (12)–(14) and the EM algorithm of Appendix B (checked by hand).
* Table 1 and the figures (simulation output), Example 4, and the law-of-the-iterated-logarithm
  argument of Section 6.
-/
module

public import ExperimentLib.Papers.DengLuChen.Examples
public import ExperimentLib.Papers.DengLuChen.Normal
public import ExperimentLib.Papers.DengLuChen.WitnessApplied
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace DengLuChen
namespace Paper

open ExperimentLib.ResultsIndex

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Continuous Monitoring of A/B Tests without Pain: Optional Stopping in Bayesian Testing"
  authors := ["Alex Deng", "Jiannan Lu", "Shouyuan Chen"]
  arxiv := "1602.05549"
  arxivVersion := 1
  venue := some "2016 IEEE International Conference on Data Science and Advanced Analytics (DSAA)"
  doi := some "10.1109/DSAA.2016.33"
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-684"]
  note := "docs/notes/deng-lu-chen-proof-check.md"
  folders := ["ExperimentLib/Papers/DengLuChen"]

/-! ### §1: Bayes rule and the main theorem -/

/-- Eq. (1): posterior odds are prior odds times the Bayes factor; `postOdds` at a stopping time. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1 := postOdds

/-- Example 1: a capped hitting time of an adapted event is a stopping time, when observation
sets grow. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := hitTime_isStoppingTime

/-- Theorem 1, general form on a finite sample space: if `μ₁ ≪ μ₀` and `τ` is a stopping time,
`E₁[f] = E₀[f BF_τ]` for every `ℱ_τ`-measurable `f`. The paper's proof covers only atoms
`{BF_τ = K}` of positive probability, which do not exist for its continuous examples; this form
covers them. Continuous data and unbounded `τ` are not formalized. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := minor)]
alias thm_1 := calib
/-- Theorem 1, eq. (2), conditional form: `P(H₁ | PostOdds_τ = K) = K/(1 + K)` whenever the
event has positive probability. -/
@[paper_result "Theorem 1" (verdict := partialProof) (severity := minor)]
alias thm_1_cond := post_cond
/-- Eq. (2): `P(H₁, PostOdds_τ = K) = K P(H₀, PostOdds_τ = K)`. -/
@[paper_result "Equation (2)" (verdict := partialProof) (severity := minor)]
alias eq_2 := post_atom
/-- Eq. (2), general form: `E[f; H₁] = E[f PostOdds_τ; H₀]` for `ℱ_τ`-measurable `f`. -/
@[paper_result "Equation (2)" (verdict := partialProof) (severity := minor)]
alias eq_2_general := post_calib

/-! ### §3: normal-mean Bayes factors and the FDR reading -/

/-- Eq. (3): `BF = exp(N δ(2x̄ − δ)/2)` for `H₀ : μ = 0` against `H₁ : μ = δ`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := eq_bf1
/-- Eq. (4): with a `N(0, s²)` prior under `H₁`, the Bayes factor is
`exp(z² a/(2(1 + a)))/√(1 + a)`, `a = N s²`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := bfComp_eq
/-- §3.2: stopping when `PostOdds_τ ≥ K` keeps the false discovery rate at most `1/(1 + K)`, for
any stopping rule. -/
@[paper_result "Section 3.2, FDR bound" (verdict := asStated)]
alias sec_3_2_fdr := fdr_bound

/-! ### §4: the proof -/

/-- Eq. (5): `P(BF_τ = K | H₁) = K P(BF_τ = K | H₀)`. -/
@[paper_result "Equation (5)" (verdict := partialProof) (severity := minor)]
alias eq_5 := calib_atom
/-- Eq. (6): the fixed-horizon likelihood-ratio identity. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := calib_fixed
/-- Eq. (7): `P(BF_t = K, τ = t | H₁) = K P(BF_t = K, τ = t | H₀)` for each `t`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := calib_time
/-- Eq. (8): the per-time ratio is `K`; the same identity as eq. (7). -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := calib_time
/-- Important Remark (§4): nothing needs i.i.d. data; `calib` assumes only two laws on a finite
path space and any observation maps. -/
@[paper_result "Section 4, Important Remark" (verdict := asStated) (severity := remark)]
alias sec_4_remark := calib

/-! ### §5: bad practices -/

/-- Example 2: re-running a proper rule only on paths whose fixed-horizon test failed breaks
calibration (`3/16 ≠ 3/8`), for every threshold `3/4 < K < 9/4` and under both readings of
"reject" (`BF ≥ K` and `BF > K`). -/
@[paper_result "Example 2" (verdict := asStated)]
alias example_2 := Coin.reanalysis_counterexample
/-- Example 3: on two flips, reporting the checkpoint with the largest Bayes factor after seeing
both flips is not a stopping time, and calibration fails (`3/16 ≠ 3/8`). One two-flip instance of
the paper's rule; general `N` is not formalized. -/
@[paper_result "Example 3" (verdict := asStated)]
alias example_3 := Coin.peek_counterexample

/-! ### §6: comparison with NHST -/

/-- Eq. (10), corrected: for `δ > 0`, `BF > K` iff `√N x̄ > (δ/2)√N + log K/(δ√N)`, a one-sided
rule. -/
@[paper_result "Equation (10)" (verdict := corrected) (severity := minor)]
alias eq_10 := bf1_boundary
/-- Eq. (10): the printed two-sided `|√N x̄|` holds at `x̄ = −1` while `BF = e^{−3/2} < 1`. -/
@[paper_result "Equation (10)" (verdict := corrected) (severity := minor)]
alias eq_10_counterexample := bf1_boundary_abs_false
/-- §6: with a normal prior, `BF > K` iff `z² > (1 + a)/a (2 log K + log(1 + a))`, `a = N s²`.
This is the exact boundary; its order is `sec_6_composite_order`. -/
@[paper_result "Section 6, composite boundary" (verdict := asStated)]
alias sec_6_composite := bfComp_boundary
/-- §6: for `K ≥ 1` and `a = N s² ≥ 1` the `z²` threshold lies between `log a` and
`2(2 log K + log 2 + log a)`, so the boundary on `|z|` is of order `√log n`. Explicit two-sided
bounds; no limit statement. -/
@[paper_result "Section 6, composite boundary" (verdict := asStated)]
alias sec_6_composite_order := bfComp_threshold_bounds

/-! ### Appendix A -/

/-- Eq. (11), corrected: with `Δ = δσ`, `Z = Δ/√(σ²/N_E) = δ√N_E`. -/
@[paper_result "Equation (11)" (verdict := corrected) (severity := minor)]
alias eq_11 := z_formula
/-- Eq. (11): the printed `δ/√(σ²/N_E)` is `Z/σ`. -/
@[paper_result "Equation (11)" (verdict := corrected) (severity := minor)]
alias eq_11_printed := z_formula_printed
/-- Eq. (11): the printed form is wrong at `σ = 2`. -/
@[paper_result "Equation (11)" (verdict := corrected) (severity := minor)]
alias eq_11_counterexample := z_formula_counterexample

/-! ### Non-vacuity -/

/-- On two flips with a `3/4`-coin under `H₁`, stopping at the first heads is a stopping time and
`P(BF_τ = 3/2 | H₁) = 3/4 = (3/2) · 1/2`. -/
@[paper_witness "Theorem 1"]
alias witness_calib := Coin.witness_calib
/-- Eq. (1) on the coin model: prior `ρ = 1/2` and heads first give posterior odds `3/2`. -/
@[paper_witness "Equation (1)"]
alias witness_postOdds_applied := WitnessApplied.postOdds_model
/-- The hypotheses of `calib` are satisfiable. -/
@[paper_witness "Theorem 1" "Section 4, Important Remark"]
alias witness_calib_applied := WitnessApplied.calib_model
/-- The hypotheses of `post_atom` are satisfiable. -/
@[paper_witness "Equation (2)"]
alias witness_post_atom_applied := WitnessApplied.post_atom_model
/-- The hypotheses of `fdr_bound` are satisfiable. -/
@[paper_witness "Section 3.2, FDR bound"]
alias witness_fdr_bound_applied := WitnessApplied.fdr_bound_model
/-- The hypotheses of `calib_atom` are satisfiable. -/
@[paper_witness "Equation (5)"]
alias witness_calib_atom_applied := WitnessApplied.calib_atom_model
/-- The hypotheses of `calib_fixed` are satisfiable. -/
@[paper_witness "Equation (6)"]
alias witness_calib_fixed_applied := WitnessApplied.calib_fixed_model
/-- The hypotheses of `calib_time` are satisfiable. -/
@[paper_witness "Equation (7)" "Equation (8)"]
alias witness_calib_time_applied := WitnessApplied.calib_time_model
/-- The hypotheses of `hitTime_isStoppingTime` are satisfiable. -/
@[paper_witness "Example 1"]
alias witness_hitTime_isStoppingTime_applied := WitnessApplied.hitTime_isStoppingTime_model

/-! ### Not formalized -/

/-- The definition of `N_E`, the pooled `σ` and `μ = E δ`; `z_formula` uses them. -/
paper_not_formalized "Equation (12)"

/-- E-step posterior odds `φ(δ; 0, 1/N_E + V²)/φ(δ; 0, 1/N_E) · p/(1 − p)`; correct (checked by
hand). -/
paper_not_formalized "Equation (13)"

/-- M-step moment update `V² = WAvg(δ²) − WAvg(1/N_E)`, from `E δ² = V² + 1/N_E` under `H₁`;
correct (checked by hand). -/
paper_not_formalized "Equation (14)"

/-- NHST rejection region `|√n x̄| > C₁`; a definition. -/
paper_not_formalized "Equation (9)"

/-- Continuous testing until a win: a multiple-testing caveat, no mathematical claim. -/
paper_not_formalized "Example 4"

/-- Simulation output. -/
paper_not_formalized "Table 1"

end Paper
end DengLuChen
end ExperimentLib
