/-
Index of Wang, Bakhitov & Coey, "Experimentation on Endogenous Graphs" (arXiv:2410.09267v2), by
the paper's numbering. Definitions 1–3, Remarks 1–3, Examples 1–3, Lemmas 1–4, Theorems 1–3 and
Corollaries 1–2 each have their own counter; the numbered displays are (1) the TTE under the linear
model, (2) and (3) the estimators `β̂` and `Ŵ` (tagged by their expectations), (4)–(6) the
estimators `μ̂`, `μ̃` and `μ̂_uni`, and (7)–(16) the steps of the appendix proofs.

The setting is design-based: randomization units get independent Bernoulli(`p`) treatments, the
edge potential outcomes `E_ar(T)` are fixed, and the outcome is linear in the weighted exposure.
Theorem 1 (unbiasedness) is proved exactly for any design whose treatments have mean `p` and are
pairwise uncorrelated (`cov_sum_mul_ind_eq`) and Bernoulli for the product step; Theorem 2
(consistency) as a finite variance bound, a Chebyshev bound, a finite Kolmogorov bound (Rinott) and
a CLT along sequences; Theorem 3 (randomization test) as exact validity of the p-value test and of
the strict quantile rule. The §3 exogeneity test is valid as printed but has no power in the paper's
own example; a two-sided version does.
`docs/notes/wang-bakhitov-coey-proof-check.md` gives the verdicts.

Each alias carries a `paper_result` or `paper_witness` tag for the results index
(`lake exe results_index`, `docs/notes/results-index.md`); the results without Lean content are
recorded with `paper_not_formalized`.
-/
module

public import ExperimentLib.Papers.WangBakhitovCoey.Witness
public import ExperimentLib.Papers.WangBakhitovCoey.Examples
public import ExperimentLib.Papers.WangBakhitovCoey.ExogeneityTest
public import ExperimentLib.Papers.WangBakhitovCoey.Lemma3Counterexample
public import ExperimentLib.Probability.CentralLimitTheorem.PairDependencyW1
public import ExperimentLib.Meta.ResultsIndex

@[expose] public section

namespace ExperimentLib
namespace WangBakhitovCoey
namespace Paper

open ExperimentLib.ResultsIndex
open ExperimentLib.Probability.PairDependency

/-- Metadata for the results index. -/
@[paper_metadata] def metadata : PaperMeta where
  title := "Experimentation on Endogenous Graphs"
  authors := ["Wenshuo Wang", "Edvard Bakhitov", "Dominic Coey"]
  arxiv := "2410.09267"
  arxivVersion := 2
  license := "arXiv non-exclusive distribution license 1.0"
  formalPapers := .ineligible
  linear := ["JRN-671"]
  note := "docs/notes/wang-bakhitov-coey-proof-check.md"
  folders := ["ExperimentLib/Papers/WangBakhitovCoey"]
  source := .latex
  review := .rederivation

/-! ### §2: setting -/

/-- Definition 1 (exogenous interference graph): edges do not depend on the assignment. -/
@[paper_result "Definition 1" (verdict := asStated) (scope := definition)]
alias def_1 := IsExogInterference
/-- Definition 2 (endogenous interference graph): outcomes depend on the assignment only through
the realized graph and the treatments of the realized neighbors. -/
@[paper_result "Definition 2" (verdict := asStated) (scope := definition)]
alias def_2 := IsEndogInterference
/-- Remark 1: with constant edges, endogenous interference is exogenous interference. -/
@[paper_result "Remark 1" (verdict := asStated)]
alias remark_1 := endog_iff_exog_of_const
/-- Remark 3, corrected: with `r`-driven edges, `E′ = {(a, r) : ∃ T, E_ar(T) = 1}` is a
consistent exogenous graph. -/
@[paper_result "Remark 3" (verdict := corrected) (severity := minor)]
alias remark_3_rdriven := isExogInterference_everEdge_of_rDriven
/-- Remark 3 as printed fails without `r`-driven edges: an edge to one randomization unit that
forms iff another is treated makes `E′` inconsistent with Definition 2's outcomes. -/
@[paper_result "Remark 3" (verdict := corrected) (severity := minor)]
alias remark_3_counterexample := everEdge_exog_counterexample
/-- The setting's claim before Example 1: with one randomization unit, `ERL_post` is HT on the
realized graph (the term set to `0` when no edge forms). -/
@[paper_result "§2 ERL = HT" (verdict := asStated)]
alias erl_eq_ht := erlPost_eq_htEndog
/-- Example 1: `E[μ̂_HT] = y` while the TTE is `0`. -/
@[paper_result "Example 1" (verdict := asStated)]
alias example_1 := Ex1.E_htEndog_and_tte
/-- Example 2, corrected: `E[μ̂_HT] = (y₁ − y₂)/2`, not the printed `y₁ − y₂` (the `1/n_a` is
dropped). The TTE is `0`, so HT is biased iff `y₁ ≠ y₂`. -/
@[paper_result "Example 2" (verdict := corrected) (severity := nit)]
alias example_2 := Ex2.E_htEndog_and_tte
/-- Example 3, corrected: `E[μ̂_HT] = y₂/2`, not the printed `y₂/16`. The TTE is `0`, so HT is
biased iff `y₂ ≠ 0`. -/
@[paper_result "Example 3" (verdict := corrected) (severity := minor)]
alias example_3 := Ex3.E_htEndog_and_tte
/-- Example 3: all four printed case values are wrong (they multiply by `p^{|𝓡_a|}` where they
should divide, and drop `1/n_a`). The correct ones at `T = (0, 0), (0, 1), (1, 0), (1, 1)` are
`−y₁ − y₂`, `−y₁ + y₂`, `y₁` and `y₁ + 2y₂`. -/
@[paper_result "Example 3" (verdict := corrected) (severity := minor)]
alias example_3_cases := Ex3.htEndog_cases
/-- Example 3 at `T = (1, 1)`: the value is `y₁ + 2y₂`, not the printed `y₁/2 + y₂/4`. -/
@[paper_result "Example 3" (verdict := corrected) (severity := minor)]
alias example_3_case11 := Ex3.htEndog_all_true

/-! ### §4: the anchor estimator, unbiasedness (Lemmas 1–2 are in Appendix B) -/

/-- Definition 3 (anchor subgraph). -/
@[paper_result "Definition 3" (verdict := asStated) (scope := definition)]
alias def3 := IsAnchor
/-- Eq. (1): under the linear model the TTE is `n⁻¹ ∑_a β_a W_a(1)`. -/
@[paper_result "Eq. (1)" (verdict := asStated)]
alias eq_1 := tte_linear
/-- The linear exposure model is endogenous interference in the sense of Definition 2. -/
@[paper_result "Eq. (1)" (verdict := asStated)]
alias eq_1_endog := yLin_isEndog
/-- Lemma 1: `Cov(∑_r s_r(T_r) T_r, ∑_r v_r(T_r) T_r) = p(1 − p) ∑_r s_r(1) v_r(1)`, for any design
with mean-`p`, pairwise uncorrelated treatments. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1 := cov_sum_mul_ind_eq
/-- Lemma 1 applied to `x_a` and `z_a` under Bernoulli(`p`), `r`-driven edges and an anchor
instrument: `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar`. -/
@[paper_result "Lemma 1" (verdict := asStated)]
alias lemma_1_anchor := cov_x_zU_anchor
/-- Eq. (2): `E β̂_a = β_a` when `Cov(x_a, z_a) ≠ 0`, as the paper requires. -/
@[paper_result "Eq. (2)" (verdict := asStated)]
alias eq_2 := E_betaHat
/-- Eq. (3): `E Ŵ_a = W_a(1)`. -/
@[paper_result "Eq. (3)" (verdict := asStated)]
alias eq_3 := E_WHat
/-- Lemma 2: `Cov(Ŵ_a, β̂_a) = 0`, since `z_a` reads the instrument's units and `Ŵ_a` the others.
Conditions (e) and (f) are not used. `β̂_a` is defined only if `Cov(x_a, z_a) ≠ 0`; otherwise it is
`0` in Lean and the claim is trivial. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2 := cov_WHat_betaHat_eq_zero
/-- The product identity behind Lemma 2: `E[y_a (z_a − E z_a) Ŵ_a] = β_a Cov(x_a, z_a) W_a(1)`. -/
@[paper_result "Lemma 2" (verdict := asStated)]
alias lemma_2_product := E_y_zeta_WHat
/-- Theorem 1, corrected: `E μ̂ = μ` given `∑_r w_ar u_ar ≠ 0` for every `a`; the printed
conditions (a)–(f) do not ensure `Cov(x_a, z_a) ≠ 0`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := minor)]
alias thm_1 := E_muHat_eq
/-- Theorem 1, corrected, with the anchor exposure `c = G`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := minor)]
alias thm_1_anchor := E_muHat_eq_tte_of_isAnchor
/-- Theorem 1: with mixed-sign weights every printed condition, and those of Theorem 2 (a)–(c),
holds while `Cov(x, z) = 0`, so `β̂` is undefined; `E μ̂ = 0 ≠ 1 = μ` uses Lean's `x/0 = 0`.
Nonnegative `w` and `u` are unaffected. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := minor)]
alias thm_1_counterexample := Thm1CE.muHat_undefined_counterexample
/-- Theorem 1 also fails with the paper's default `w = (1/2, 1/2)`, since `u` may have mixed signs:
with `u = (1, −1)` every printed condition holds and `Cov(x, z) = 0`. -/
@[paper_result "Theorem 1" (verdict := corrected) (severity := minor)]
alias thm_1_counterexample_signed_u := Thm1SignedUCE.cov_eq_zero_counterexample
/-- Non-vacuity: Theorem 1 on an endogenous experiment with `μ = 1`. -/
@[paper_witness "Theorem 1"]
alias thm_1_witness := E_muHat_eq_tte_seq
/-- Corollary 1 (unipartite), with the same correction `∑_r w_ar u_ar ≠ 0`. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1 := E_muHatUni_eq_tte
/-- Corollary 1 as printed: on four units every printed condition holds, and `Cov(x_a, z_a) = 0` for
every `a`, so the estimator is undefined while the TTE is `1`. -/
@[paper_result "Corollary 1" (verdict := corrected) (severity := minor)]
alias cor_1_counterexample := Cor1CE.cov_eq_zero_counterexample
/-- Non-vacuity: Corollary 1 on two units. -/
@[paper_witness "Corollary 1"]
alias cor_1_witness := E_muHatUni_eq_tte_uni

/-! ### §4.3: consistency (Lemmas 3 and 4 are in Appendix B) -/

/-- Lemma 3 (bound `|μ̂_a| ≤ K d_𝒜`), with Theorem 2 (c) in the signed form
`W_l ≤ |𝓡_a| w_ar` on the instrument's support; the printed `|w_ar|` allows mixed signs, and the
proof's step `w ≥ W_l/|𝓡_a|` needs `w > 0`. -/
@[paper_result "Lemma 3" (verdict := corrected) (severity := minor)]
alias lemma_3 := abs_muA_le
/-- Lemma 3 in the form used for Theorem 2. -/
@[paper_result "Lemma 3" (verdict := corrected) (severity := minor)]
alias lemma_3_dA := abs_muA_le_dA
/-- Lemma 3 as printed fails where the estimator is defined: with `w = (1, −1.01, 1)/3` and
`u = (1, 1, 0)`, every printed condition holds, `Cov(x, z) ≠ 0`, and `|μ̂_a|` exceeds the bound. -/
@[paper_result "Lemma 3" (verdict := corrected) (severity := minor)]
alias lemma_3_counterexample := Lemma3CE.bound_counterexample
/-- Lemma 4 (Ross 2011, cited): the local-dependence Wasserstein bound, for the sum rather than the
mean (`σ` here is `n` times the paper's) and with `√26 ≤ √28`. The dependency neighbourhoods are
PaperLib's: symmetric, and with each pair `(aᵢ, aⱼ)` independent of the variables outside both. The
paper's "dependency degree" asks for neither. Theorem 2 below does not use this lemma. -/
@[paper_result "Lemma 4" (verdict := conditional) (severity := remark) (scope := cited)]
alias lemma_4 :=
  IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross
/-- Theorem 2 (i): `Var μ̂ ≤ K² d_𝒜³ d_𝓡/n_a`, with (c) signed. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_var := var_muHat_le
/-- Theorem 2 (i) as consistency: Chebyshev. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_chebyshev := pr_abs_muHat_sub_ge_le
/-- Theorem 2 (ii), finite form: Rinott's Kolmogorov bound for the standardized estimator. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_kolmogorov := kolmogorov_dist_muHat_le
/-- Theorem 2 (ii): the Kolmogorov distance tends to `0` along sequences with
`d_𝒜¹⁰ d_𝓡⁴/n_a → 0` and `n_a Var μ̂` bounded below. -/
@[paper_result "Theorem 2" (verdict := corrected) (severity := minor)]
alias thm_2_clt := eventually_kolmogorov_dist_muHat_le
/-- Non-vacuity: Theorem 2 (i) on the endogenous experiment `Seq`. -/
@[paper_witness "Theorem 2"]
alias thm_2_witness_var := var_muHat_le_seq
/-- Non-vacuity: every hypothesis of Theorem 2 (ii) along `Seq` (`n_a Var μ̂ = 21/2`). -/
@[paper_witness "Theorem 2"]
alias thm_2_witness_clt := eventually_kolmogorov_dist_muHat_le_seq

/-! ### §4.4: testing; §3: the exogeneity test -/

/-- Theorem 3, corrected: the randomization p-value test has size at most `α`; the printed rule
"reject if `|μ̃| ≥ c_α`" with `c_α` the `1 − α` quantile need not (ties). -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3 := pval_test_valid
/-- Theorem 3, corrected in one character: "reject if `|μ̃| > c_α`" has size at most `α`. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_strict := strict_quantile_test_valid
/-- Theorem 3: the printed rule rejects with probability 1 under the null when `μ̃` is
constant. -/
@[paper_result "Theorem 3" (verdict := corrected) (severity := minor)]
alias thm_3_counterexample := Thm3CE.upperQuantile_rule_not_level
/-- Under the sharp null `E μ̃ = 0`. -/
@[paper_result "Theorem 3 (null law)" (verdict := asStated)]
alias thm_3_mean := E_muTilde_null
/-- Theorem 3: under the sharp null `μ̃ = ∑_r (T_r − p) b_r`, a function of the assignment only. -/
@[paper_result "Theorem 3 (null law)" (verdict := asStated)]
alias thm_3_null := muTilde_null
/-- The variance display after Theorem 3. -/
@[paper_result "Theorem 3 (null law)" (verdict := asStated)]
alias thm_3_var := var_muTilde_null
/-- The §3 test as printed is valid: under `H₀`, rejecting when `W` is larger than the upper `α`
quantile of its null law given the graph has probability at most `α`, for any statistic. This is
about size only; for power see "§3 exogeneity test (power)". -/
@[paper_result "§3 exogeneity test" (verdict := asStated)]
alias exog_test_printed := exog_upper_rule_valid
/-- The same test in p-value form. -/
@[paper_result "§3 exogeneity test" (verdict := asStated)]
alias exog_test := exog_test_valid
/-- The printed test has no power in the paper's own example. If edges form iff the randomization
unit is treated and `p ≤ 1/2`, the observed log likelihood `W` is the minimum of its null support,
so the test (reject if `W` is large) never rejects, for every `α < 1` and every graph size. -/
@[paper_result "§3 exogeneity test (power)" (verdict := corrected) (severity := major)]
alias exog_power_counterexample := exog_upper_rule_power_zero
/-- The repair, size: reject when `W` is in either tail (twice the smaller one-sided p-value is at
most `α`). -/
@[paper_result "§3 exogeneity test (power)" (verdict := corrected) (severity := major)]
alias exog_two_sided := exog_two_sided_valid
/-- The repair, power: in the same example the two-sided test rejects at every assignment with `d`
treated units and `2(p^d + (1 − p)^d) ≤ α`. -/
@[paper_result "§3 exogeneity test (power)" (verdict := corrected) (severity := major)]
alias exog_two_sided_rejects := exog_two_sided_power

/-- Remark 2: a self-loop convention (`E_aa ≡ 1`), definitional. -/
paper_not_formalized "Remark 2" (scope := definition)
/-- Theorem 3's power statement (power `→ 1`). It inherits Theorem 2 (c), so it needs the signed
(c): under the printed one `μ̃` can be undefined. With the signed (c) it is true by a hand
derivation (Chebyshev). The proof's last step writes "→ 1" for "→ 0". -/
paper_not_formalized "Theorem 3 (power)" (severity := minor)
/-- Corollary 2 (unipartite consistency): Theorem 2 (c) with `w_aa = 0` contradicts the self-loop
`a ∈ 𝓡_a`, so the hypotheses are unsatisfiable under Remark 2's self-loop convention `E_aa = 1`
(which the paper says is typical, not required); (c) should range over
`𝓡_a \ {a}` and be signed, as in Theorem 2, after which the proof is Theorem 2's.
Checked by hand. -/
paper_not_formalized "Corollary 2" (severity := minor)
/-- Appendix A: the numerator of `x_a^post` uses `e^pre`, and `μ̂^post` uses `x_a^pre` (typos); the
simulations are not checked. -/
paper_not_formalized "Appendix A" (severity := nit) (scope := definition)

end Paper
end WangBakhitovCoey
end ExperimentLib
