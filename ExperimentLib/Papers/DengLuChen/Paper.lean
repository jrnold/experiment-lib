/-
Index of Deng, Lu & Chen, "Continuous Monitoring of A/B Tests without Pain: Optional Stopping in
Bayesian Testing" (arXiv:1602.05549v1), by the paper's numbering. The paper has one theorem,
four examples and fourteen numbered equations (1)–(14) in order of appearance; the appendix
equations are (11)–(14). `docs/notes/deng-lu-chen-proof-check.md` gives the verdicts.

Theorem 1 and its equations are proved for arbitrary data and stopping times. Examples 2 and 3 are
two-flip instances, computed exactly.

Not formalized:
* Equations (12)–(14) and the EM algorithm of Appendix B (checked by hand).
* Table 1 and the figures (simulation output), equation (9) (a definition), and Example 4 (a
  caveat; the advice that follows it is `sec_5_replications`).
-/
module

public import ExperimentLib.Papers.DengLuChen.Examples
public import ExperimentLib.Papers.DengLuChen.IteratedLog
public import ExperimentLib.Papers.DengLuChen.Normal
public import ExperimentLib.Papers.DengLuChen.Sequential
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
  source := .latex
  review := .rederivation
  formalPapers := .ineligible
  linear := ["JRN-684"]
  note := "docs/notes/deng-lu-chen-proof-check.md"
  folders := ["ExperimentLib/Papers/DengLuChen"]

/-! ### §1: Bayes rule and the main theorem -/

/-- Eq. (1): given the data seen by a fixed time, the posterior odds are the prior odds times the
Bayes factor. -/
@[paper_result "Equation (1)" (verdict := asStated)]
alias eq_1 := IsBayesFactor.bayes_rule

/-- Example 1: the first time an observed event happens is a stopping time, with a horizon `N` or
without one. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := isStoppingTime_firstTime

/-- Theorem 1, likelihood-ratio form: `E₁[f] = E₀[f BF_τ]` for every `ℱ_τ`-measurable `f`, for any
data and any stopping time finite almost surely. The paper's proof covers only values `K` that
`PostOdds_τ` takes with positive probability; there may be none when the data are continuous. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := minor)]
alias thm_1 := IsBayesFactor.integral_stopped
/-- Theorem 1: `P(H₁ | PostOdds_τ) = PostOdds_τ/(1 + PostOdds_τ)` almost surely, as a conditional
probability given the random variable `PostOdds_τ`. -/
@[paper_result "Theorem 1" (verdict := asStated) (severity := minor)]
alias thm_1_cond := IsBayesFactor.posterior_eq
/-- Eq. (2): `P(H₁ | PostOdds_τ)/P(H₀ | PostOdds_τ) = PostOdds_τ` almost surely. The paper proves it
only for values taken with positive probability. -/
@[paper_result "Equation (2)" (verdict := asStated) (severity := minor)]
alias eq_2 := IsBayesFactor.posterior_odds_eq

/-! ### §3: normal-mean Bayes factors and the FDR reading -/

/-- Eq. (3): the ratio of the two normal densities of `x̄` is `exp(N δ(2x̄ − δ)/2)`. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3 := eq_bf1
/-- Eq. (3) as a process: `exp(n δ(2x̄_n − δ)/2)` is the Bayes factor of all of the first `n`
observations, for every `n`, so Theorem 1 applies to it. -/
@[paper_result "Equation (3)" (verdict := asStated)]
alias eq_3_path := isBayesFactor_normal
/-- Eq. (4): with a `N(0, s²)` prior under `H₁` the sample mean is `N(0, s² + 1/N)`, its Bayes
factor is the printed ratio, and that ratio is `exp(z² a/(2(1 + a)))/√(1 + a)`, `a = N s²`. -/
@[paper_result "Equation (4)" (verdict := asStated)]
alias eq_4 := composite_bayes_factor
/-- §3.2: rejecting when the test stops with `PostOdds_τ ≥ K` keeps the false discovery rate at
most `1/(1 + K)`, for any stopping time. -/
@[paper_result "Section 3.2, FDR bound" (verdict := asStated)]
alias sec_3_2_fdr := IsBayesFactor.fdr_le

/-! ### §4: the proof -/

/-- Eq. (5): `P(BF_τ = K | H₁) = K P(BF_τ = K | H₀)`. True, but empty for the values `K` that
`BF_τ` takes with probability zero, so it does not prove Theorem 1 for continuous data. -/
@[paper_result "Equation (5)" (verdict := asStated) (severity := minor)]
alias eq_5 := IsBayesFactor.atom_eq
/-- Eq. (6): the fixed-horizon likelihood-ratio identity, `P₁(BF_t = K) = K P₀(BF_t = K)`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6 := IsBayesFactor.atom_fixed_eq
/-- Eq. (6), its first step: when the data have densities, their ratio is the likelihood ratio of
the two laws on the data seen by time `t`. -/
@[paper_result "Equation (6)" (verdict := asStated)]
alias eq_6_density := isBayesFactor_density
/-- Eq. (7): `P(BF_t = K, τ = t | H₁) = K P(BF_t = K, τ = t | H₀)` for each `t`. -/
@[paper_result "Equation (7)" (verdict := asStated)]
alias eq_7 := IsBayesFactor.atom_time_eq
/-- Eq. (8): the ratio at each time `t` is `K`, where the denominator is not zero. -/
@[paper_result "Equation (8)" (verdict := asStated)]
alias eq_8 := IsBayesFactor.atom_time_ratio
/-- Important Remark (§4): nothing needs i.i.d. data. The change of measure at `τ` holds for any
filtration and any two laws with a likelihood ratio at each time, even if `τ` can be infinite. -/
@[paper_result "Section 4, Important Remark" (verdict := asStated) (severity := remark)]
alias sec_4_remark := IsBayesFactor.change_of_measure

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

/-- §5, line 346, corrected: for a point alternative the Bayes factor of independent replications is
the product of their Bayes factors. The paper omits "point alternative". -/
@[paper_result "Section 5, independent replications" (verdict := corrected) (severity := minor)]
alias sec_5_replications := replications_mul
/-- §5, line 346: for the composite alternative `μ ~ N(0, 1)` the product rule fails. At
`x₁ = x₂ = 0` the product is `1/2` and the joint Bayes factor is `1/√3`. -/
@[paper_result "Section 5, independent replications" (verdict := corrected) (severity := minor)]
alias sec_5_replications_counterexample := replications_composite_counterexample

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
/-- §6: for a fixed prior variance and threshold, the boundary on `|√n x̄|` divided by `√log n`
tends to 1, so it is of order `√log n`. -/
@[paper_result "Section 6, composite boundary" (verdict := asStated)]
alias sec_6_composite_order := bfComp_boundary_order
/-- §6, line 361: "infinitely often for any `C`" is false. For `C > √2`, `√n |x̄|` almost surely
exceeds `C √(log log n)` only finitely often. -/
@[paper_result "Section 6, LIL boundary" (verdict := corrected) (severity := minor)]
alias sec_6_lil_counterexample := lil_finitely_often
/-- §6, line 361, corrected: `√n |x̄|` almost surely exceeds `C √(log log n)` infinitely often for
every `C < √2`. -/
@[paper_result "Section 6, LIL boundary" (verdict := corrected) (severity := minor)]
alias sec_6_lil := lil_infinitely_often
/-- §6, line 361, corrected: the boundary of a valid Bayes test exceeds `c √(log log n)` for
infinitely many `n`, for every `c < √2`. The paper says "larger than `O(√(log log n))`", which its
argument does not give. -/
@[paper_result "Section 6, LIL boundary" (verdict := corrected) (severity := minor)]
alias sec_6_lil_boundary := bayes_boundary_ge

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

/-! ### Non-vacuity

The normal model is the paper's Section 3.2 design, one-sided: `N(0, 1)` against `N(1/5, 1)`
observations, stopping the first time `BF_t ≥ 9` or at `N = 100`. The two-flip model is a fair coin
against a `3/4`-coin, stopping after a first heads. -/

/-- Theorem 1's likelihood-ratio form on the normal model. -/
@[paper_witness "Theorem 1"]
alias witness_thm_1 := WitnessApplied.Simulation.integral_stopped
/-- Theorem 1 on the normal model, with prior odds 1:1. -/
@[paper_witness "Theorem 1"]
alias witness_posterior := WitnessApplied.Simulation.posterior
/-- On two flips, `P(BF_τ = 3/2 | H₁) = 3/4 = (3/2) · 1/2`, by direct enumeration. -/
@[paper_witness "Theorem 1"]
alias witness_calib := Coin.witness_calib
/-- Eq. (1) on the normal model after 100 observations. -/
@[paper_witness "Equation (1)"]
alias witness_bayes_rule := WitnessApplied.Simulation.bayes_rule
/-- Eq. (2) on the normal model, with prior odds 1:1. -/
@[paper_witness "Equation (2)"]
alias witness_posterior_odds := WitnessApplied.Simulation.posterior_odds
/-- Eq. (3): the two normal models exist, and `BF_t` is their Bayes factor. -/
@[paper_witness "Equation (3)"]
alias witness_normal := WitnessApplied.Simulation.isBayesFactor
/-- Eq. (4) with prior `N(0, 1)` and 100 observations. -/
@[paper_witness "Equation (4)"]
alias witness_composite := WitnessApplied.composite_model
/-- The FDR bound on the normal model at `K = 9`: at most `1/10`. -/
@[paper_witness "Section 3.2, FDR bound"]
alias witness_fdr := WitnessApplied.Simulation.fdr
/-- Eq. (5) on two flips at `K = 3/2`, where the `H₀` probability is `1/2`. -/
@[paper_witness "Equation (5)"]
alias witness_atom := WitnessApplied.Flips.atom
/-- Eq. (6) on two flips at `t = 1`, `K = 3/2`, where the `H₀` probability is `1/2`. -/
@[paper_witness "Equation (6)"]
alias witness_atom_fixed := WitnessApplied.Flips.atom_fixed
/-- The density form of the Bayes factor for one normal observation. -/
@[paper_witness "Equation (6)"]
alias witness_density := WitnessApplied.Simulation.density
/-- Eq. (7) on two flips at `t = 1`, `K = 3/2`, where the `H₀` probability is `1/2`. -/
@[paper_witness "Equation (7)"]
alias witness_atom_time := WitnessApplied.Flips.atom_time
/-- Eq. (8) on two flips at `t = 1`, `K = 3/2`. -/
@[paper_witness "Equation (8)"]
alias witness_atom_ratio := WitnessApplied.Flips.atom_ratio
/-- The change of measure on the normal model, for the event `BF_τ ≥ 9`. -/
@[paper_witness "Section 4, Important Remark"]
alias witness_change_of_measure := WitnessApplied.Simulation.change_of_measure
/-- Example 1 on two flips: the capped first time is `1` after heads and `2` after tails. -/
@[paper_witness "Example 1"]
alias witness_firstTime := WitnessApplied.Flips.firstTime_model
/-- The product rule for two replications of `N(0, 1)` against `N(1, 1)`. -/
@[paper_witness "Section 5, independent replications"]
alias witness_replications := WitnessApplied.replications_model
/-- The order of the composite boundary at prior variance 1 and `K = 9`. -/
@[paper_witness "Section 6, composite boundary"]
alias witness_boundary_order := WitnessApplied.boundary_order_model
/-- Independent `N(0, 1)` observations exist, and `C = 2` fails for them. -/
@[paper_witness "Section 6, LIL boundary"]
alias witness_lil := WitnessApplied.lil_model
/-- The lower bound applies to the alternative `μ = ±1`, whose boundary at `K = 9` is
`√n/2 + log 18/√n`. -/
@[paper_witness "Section 6, LIL boundary"]
alias witness_bayes_boundary := WitnessApplied.bayes_boundary_model

/-! ### Not formalized -/

/-- The definition `μ := E δ = (τ_T − τ_C)/σ`; no claim beyond it. With `Δ` control minus treatment,
as printed, the sign is reversed (a nit in the note). -/
paper_not_formalized "Equation (12)" (severity := nit) (scope := definition)

/-- E-step posterior odds `φ(δ; 0, 1/N_E + V²)/φ(δ; 0, 1/N_E) · p/(1 − p)`; correct (checked by
hand). -/
paper_not_formalized "Equation (13)"

/-- Update `V² = WAvg(δ²) − WAvg(1/N_E)`, from `E δ² = V² + 1/N_E` under `H₁`. A correct moment
equation (checked by hand); it is the exact M-step only when all the `N_E` are equal. -/
paper_not_formalized "Equation (14)" (severity := remark)

/-- NHST rejection region `|√n x̄| > C₁`; a definition. -/
paper_not_formalized "Equation (9)" (scope := definition)

/-- Continuous testing until a win: a multiple-testing caveat. The advice that follows it, to
multiply the likelihood ratios of replications, is `sec_5_replications`. -/
paper_not_formalized "Example 4" (scope := noClaim)

/-- Simulation output. -/
paper_not_formalized "Table 1" (scope := numerical)

end Paper
end DengLuChen
end ExperimentLib
