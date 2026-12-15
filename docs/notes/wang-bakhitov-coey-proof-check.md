# Proof check: Wang, Bakhitov & Coey, "Experimentation on Endogenous Graphs" (arXiv:2410.09267)

Lean: `ExperimentLib/Papers/WangBakhitovCoey/` (namespace
`ExperimentLib.WangBakhitovCoey`; the index is `ExperimentLib.WangBakhitovCoey.Paper`).
It has no `sorry`. `#print axioms` on the 38 `Paper.lean` aliases shows only `propext`,
`Classical.choice` and `Quot.sound` (one alias, Definition 3, uses none). The existing
`ExperimentLib.Papers.WangBakhitovCoey.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_wang_bakhitov_coey.py` (exact `Fraction` enumeration of Bernoulli designs on
random small endogenous graphs: Theorems 1 and 2 (i), Lemma 3, Remarks 1 and 3, the examples, the
test, the counterexamples and the witness). Linear: JRN-671.

Source: arXiv v2 (updated 2026-01-17; v1 2024-10-11), LaTeX source, arXiv non-exclusive
distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are
in `~/data/experiment-lib/papers/2410.09267/`. Definitions 1–3, Remarks 1–3, Examples
1–3, Theorems 1–3 and Corollaries 1–2 have separate counters; Lemmas 1–4 are in Appendix B. The
numbered displays are (1) the TTE under the linear model, (2) `β̂`, (3) `Ŵ`, (4) `μ̂` (inside
Theorem 1), (5) the test statistic `μ̃`, (6) the unipartite estimator, and (7)–(14) steps of the
appendix proofs.

## Summary

The paper's main idea holds up. Under `r`-driven edges and an anchor instrument, the product
estimator `μ̂ = n⁻¹ ∑_a β̂_a Ŵ_a` is unbiased for the TTE, and the product step needs no sample
splitting: `z_a` reads only the instrument's randomization units `V_a`, and `Ŵ_a` is constant in
them (the anchor edges always exist and `c = 𝟙_G`), so the two factors separate exactly. Lean
proves this identity (`E_y_zeta_WHat`) and Theorem 1 for every finite instance.

Theorem 1 as printed is false, but only for mixed-sign weights (minor). Its conditions (e)
`w ≠ 0` on `G` and (f) `|V_a| > 0` are meant to make `Cov(x_a, z_a)` nonzero, but
`Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar` (Lemma 1) can vanish when the weights have mixed signs.
Lean has an instance satisfying every printed condition of Theorems 1 and 2 where the covariance
is `0` and `β̂` is undefined. The paper never uses signed weights, and nonnegative weights are
unaffected. The fix is the hypothesis `∑_r w_ar u_ar ≠ 0` for every `a`, under which Lean proves
Theorem 1 and Corollary 1. Theorem 2's printed condition (c) bounds `|w_ar|`, which allows the same failure; with (c) in
the signed form `W_l ≤ |R_a| w_ar` on `V_a`, Lean proves Theorem 2 (i) as an explicit variance
bound and (ii) as a finite Kolmogorov bound (Rinott) and a CLT along sequences, at the paper's
rates `d_𝒜³ d_𝓡/n_a` and `d_𝒜¹⁰ d_𝓡⁴/n_a`.

The other findings are no larger. Theorem 3's printed rule "reject if `|μ̃| ≥ c_α`" is not level
`α` when the null law has atoms (Lean: size 1); the randomization p-value test is, and Lean proves
it. Example 3's printed case values are wrong, so its expectation is too (`y₂/2`, not `y₂/16`), Example 2 drops a factor
`1/2`, Remark 3 needs `r`-driven edges, and Corollary 2's hypotheses are inconsistent with Remark
2's self-loop convention. The rest are typos.

Not formalized: Theorem 3's power claim, Ross's Lemma 4 (Lean uses Rinott's bound instead),
Corollary 2, Appendix A's variance estimator and the simulations.

## Setting as formalized

- **Graph.** Analysis units `A` and randomization units `R`, both `Fintype`. Edge potential
  outcomes `E a r : (R → Bool) → Bool`. `r`-driven edges: `E a r` reads only `T_r` (`RDriven`).
  Anchor subgraph `G`: every edge of `G` exists under every assignment (`IsAnchor`, Definition 3);
  the footnote's weaker form, existence under `𝟏`, is `AnchorAtOne`, and Theorem 1 uses only it.
- **Outcomes.** The linear model `y_a = α_a + β_a x_a`, `x_a = ∑_r T_r e_ar(T) w_ar` (`yLin`,
  `xExp`). It satisfies Definition 2 (`yLin_isEndog`).
- **Design.** `FiniteDesign` from Causalean. Lemma 1 and eq. (2) hold for any design whose
  treatments have mean `p` and are pairwise uncorrelated; the rest uses independent
  Bernoulli(`p`), `0 < p < 1` (`bern`).
- **Estimators.** `β̂_a = y_a (z_a − E z_a)/Cov(x_a, z_a)` with the exact design covariance, as in
  eq. (2) (`betaHat`); `Ŵ_a` as in eq. (3) (`WHat`); `μ̂` (`muHat`), `μ̃` (`muTilde`), `μ̂_uni`
  (`muHatUni`). Lean's `x/0 = 0` makes `β̂ ≡ 0` when the covariance vanishes, which is how the
  counterexample evaluates `E μ̂`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def 1, Def 2 | exogenous and endogenous interference graphs | As stated | `IsExogInterference`, `IsEndogInterference` |
| Remark 1 | constant edges: Definition 2 is Definition 1 | As stated | `endog_iff_exog_of_const` |
| Remark 2 | unipartite case, self-loops `E_aa = 1` | Convention; not formalized | — |
| Remark 3 | `E′ = {(a, r) : ∃T, E_ar(T) = 1}` is a consistent exogenous graph | **Corrected**: false in general, true for `r`-driven edges (finding 4) | `everEdge_exog_counterexample`, `isExogInterference_everEdge_of_rDriven` |
| §2 | ERL on the realized graph is HT with one randomization unit | As stated | `erlPost_eq_htEndog` |
| Example 1 | `E μ̂_HT = y ≠ 0 = μ` | As stated | `Ex1.E_htEndog_and_tte` |
| Example 2 | `E μ̂_HT = y₁ − y₂` | **Corrected** to `(y₁ − y₂)/2` (finding 5) | `Ex2.E_htEndog_eq_half_sub` |
| Example 3 | `E μ̂_HT = y₂/16` | **Corrected** to `y₂/2` (finding 5) | `Ex3.E_htEndog_eq_half`, `Ex3.htEndog_all_true` |
| §3 exogeneity test | randomization test of edge exogeneity | As stated (validity of any p-value test) | `exog_test_valid` |
| Def 3 | anchor subgraph | As stated | `IsAnchor` |
| Eq. (1) | `μ = n⁻¹ ∑_a W_a(𝟏) β_a` | As stated | `tte_linear` |
| Lemma 1 | `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar e_ar(𝟏)` | As stated, for any mean-`p` pairwise uncorrelated design | `cov_sum_mul_ind_eq`, `cov_x_zU_anchor` |
| Eq. (2), (3) | `E β̂_a = β_a`, `E Ŵ_a = W_a(𝟏)` | As stated (given `Cov ≠ 0`) | `E_betaHat`, `E_WHat` |
| Lemma 2 | `E[β̂_a Ŵ_a] = β_a W_a(𝟏)` | As stated; (e) and (f) not needed | `cov_WHat_betaHat_eq_zero`, `E_y_zeta_WHat` |
| Thm 1 | `μ̂` is unbiased under (a)–(f) | **Corrected**: add `∑_r w_ar u_ar ≠ 0` (finding 1) | `E_muHat_eq`, `E_muHat_eq_tte_of_isAnchor`, `Thm1CE.muHat_undefined_counterexample`; witness `E_muHat_eq_tte_seq` |
| Cor 1 | unipartite unbiasedness | **Corrected** as Theorem 1 | `E_muHatUni_eq_tte`; witness `E_muHatUni_eq_tte_uni` |
| Lemma 3 | `|μ̂_a| ≤ M W_h |R_a|/(p²(1 − p) W_l)` | **Corrected**: signed (c) (finding 2) | `abs_muA_le`, `abs_muA_le_dA` |
| Lemma 4 | Ross's Wasserstein bound | Cited; not formalized (Rinott used instead) | — |
| Thm 2 (i) | `Var μ̂ = O(d_𝒜³ d_𝓡/n_a)` | **Corrected**: signed (c); explicit constant `K² d_𝒜³ d_𝓡/n_a` | `var_muHat_le`, `pr_abs_muHat_sub_ge_le`; witness `var_muHat_le_seq` |
| Thm 2 (ii) | CLT if `n_a Var μ̂ ≥ c` and `d_𝒜¹⁰ d_𝓡⁴/n_a → 0` | **Corrected**: signed (c); finite Kolmogorov bound and the CLT along sequences | `kolmogorov_dist_muHat_le`, `rinottErr_rate`, `eventually_kolmogorov_dist_muHat_le`; witness `eventually_kolmogorov_dist_muHat_le_seq` |
| Thm 3 | "reject if `|μ̃| ≥ c_α`" is size `α` | **Corrected** to the p-value rule (finding 3) | `pval_test_valid`, `pval_valid`, `Thm3CE.upperQuantile_rule_not_level` |
| Thm 3 (null law) | `μ̃` under the sharp null has mean `0`; the variance display | As stated | `muTilde_null`, `var_muTilde_null` |
| Thm 3 (power) | power `→ 1` | Not formalized; proof typo (finding 7) | — |
| Cor 2 | unipartite consistency | Hypotheses unsatisfiable under the Remark 2 self-loop convention (finding 6); not formalized | — |
| Appendix A | ERL variance and confidence interval | Not formalized; typo (finding 7) | — |

## Findings

1. **Theorem 1's conditions do not make `β̂` well defined when `w` has mixed signs (minor).** The
   text says (e) and (f)
   "guarantee that the instrument `z_a^u` has some non-zero correlation with the treatment
   intensity `x_a`". By Lemma 1 the covariance is `p(1 − p) ∑_r w_ar u_ar` on the anchor graph, and
   (e), (f) and `u ≥ 0` do not stop the sum from cancelling once some `w_ar < 0`. Take one analysis unit, three
   randomization units, every edge always present, `G` everything, `w = (1, −1, 1)`,
   `u = (1, 1, 0)`, `α = 0`, `β = 1`, `p = 1/2`. Every condition of Theorem 1, and (a)–(c) of
   Theorem 2 (`|w_ar| = 1 = 3/|R_a|`), holds; `Cov(x, z) = 0`, so `β̂` divides by zero and is
   undefined, while the TTE is 1 (`Thm1CE.muHat_undefined_counterexample`). The Lean statement
   `E μ̂ = 0` relies on Lean's convention `x/0 = 0`; in the paper the estimator does not exist.
   The failure needs mixed-sign `w`. The paper never uses signed weights: it calls `x_a` the
   "weighted number of treated edges", recommends `w_ar = 1/(# pre-treatment edges)`, and its
   simulations use that default. The only hint that signed weights are allowed is the wording of
   (e) (`w_ar ≠ 0` rather than `> 0`) and of Theorem 2 (c) (`|w_ar|`). So I rate this minor: the
   claim is false as stated, but not for any weights the paper uses. The fix is the
   hypothesis `∑_r w_ar u_ar ≠ 0` for every `a`, which is what the proof uses. With it, Lean proves
   Theorem 1 (`E_muHat_eq`) under only the footnote's anchor condition `E_ar(𝟏) = 1`, and Lemma 2
   holds without (e) and (f). Positive weights, the usual case, satisfy it; so does Theorem 2's (c)
   in the signed form of finding 2. Corollary 1 inherits the gap, both caveats, the minor rating
   and the fix (`E_muHatUni_eq_tte`).

2. **Theorem 2's condition (c) should bound `w_ar`, not `|w_ar|` (minor).** With the absolute
   value, finding 1's instance satisfies every hypothesis of Theorem 2 and the estimator is
   undefined at every `n` (replicate the unit). The proof of Lemma 3 also needs the sign: it bounds
   `|∑_r w_ar u_ar| ≥ (W_l/|R_a|) ∑_r u_ar`, which holds when `w_ar ≥ W_l/|R_a|` on `V_a` but not
   for mixed signs. Lean assumes `W_l ≤ |R_a| w_ar` wherever `u_ar ≠ 0` and `|R_a| |w_ar| ≤ W_h`
   on `R_a` (`ConsistencyHyp`), and proves Lemma 3 (`abs_muA_le`), Theorem 2 (i) with the constant
   `K = M W_h/(p²(1 − p) W_l)` (`var_muHat_le`: `Var μ̂ ≤ K² d_𝒜³ d_𝓡/n_a`), and Theorem 2 (ii)
   through Rinott's Kolmogorov bound for dependency graphs with degree `d_𝒜 d_𝓡`
   (`kolmogorov_dist_muHat_le`). The bound is at most `C a⁵ b²/√n` for `a = d_𝒜`, `b = d_𝓡`
   (`rinottErr_rate`), so it vanishes exactly when the paper's `d_𝒜¹⁰ d_𝓡⁴/n_a → 0`
   (`eventually_kolmogorov_dist_muHat_le`). The paper's rates are right. Two typos in the proof: the dependency set
   `I(i)` is written with `j ∈ 𝓡` for `j ∈ 𝒜`, and Lemma 3's proof sets `c = 𝟙(r ∈ V_a)` where
   Theorem 1 (d) has `c = 𝟙_G` (the bound holds for either).

3. **Theorem 3's rejection rule is not level `α` (minor).** "Reject if `|μ̃| ≥ c_α`" with `c_α` the
   upper `α` quantile of the null law rejects with probability `Pr(|μ̃| ≥ c_α)`, which exceeds `α`
   when the law has an atom at `c_α`. With one analysis unit, one randomization unit, `y = 1` and
   `w = u = c = 1`, `|μ̃| ≡ 2` under the null, so `c_α = 2` and the test rejects with probability 1
   for every `α ∈ (0, 1)` (`Thm3CE.upperQuantile_rule_not_level`). Atoms are the rule here, not a
   corner case: `μ̃` takes at most `2^{n_r}` values. The proof admits as much ("possibly with
   randomization"). Rejecting when the randomization p-value `Pr_0(|μ̃′| ≥ |μ̃|)` is at most `α` is
   exactly valid for any design and statistic (`pval_valid`, `pval_test_valid`), as is the §3
   exogeneity test (`exog_test_valid`). Under the sharp null `μ̃ = ∑_r (T_r − p) b_r` and the
   variance display after the theorem is right (`muTilde_null`, `var_muTilde_null`).

4. **Remark 3 needs `r`-driven edges (minor).** The remark says `E′`, the edges that form under
   some assignment, is an exogenous graph consistent with `E`. Definition 2 lets `y_a` depend on
   which edges form, and an edge `(a, r) ∈ E′` can form or not depending on a treatment outside
   `E′_a`. Then two assignments that agree on `E′_a` give different outcomes, and Definition 1
   fails for `E′` (`everEdge_exog_counterexample`: two randomization units, the edge to the first forms
   iff the second is treated). For `r`-driven edges the remark holds (`isExogInterference_everEdge_of_rDriven`). The
   remark's trivial choice, the complete graph, is always consistent.

5. **Examples 2 and 3 print the wrong expectations (nit, minor).** Read with self-loops `E_aa = 1`
   (Remark 2) and HT's bracket set to `0` when `𝓡_a(T) = ∅`. Example 2 drops the `1/n_a = 1/2`:
   `E μ̂_HT = (y₁ − y₂)/2` (`Ex2.E_htEndog_eq_half_sub`); the conclusion (biased iff `y₁ ≠ y₂`) is unchanged
   (nit). In Example 3 the printed case values multiply by `p^{|𝓡_a|}` where HT divides, and drop
   the `1/2`. The printed `y₂/16` is the average of the printed cases, so the error is in the
   cases, not in the averaging. The correct values at `T = (0, 0), (0, 1), (1, 0), (1, 1)` are
   `−y₁ − y₂`, `−y₁ + y₂`, `y₁` and `y₁ + 2y₂` (`Ex3.htEndog_all_true` for the last), so
   `E μ̂_HT = y₂/2`, not `y₂/16` (`Ex3.E_htEndog_eq_half`). The bias is 8 times what the paper reports, and the qualitative point
   (biased iff `y₂ ≠ 0`) stands (minor). Example 1 is right (`Ex1.E_htEndog_and_tte`), and so is the claim
   that ERL on the realized graph is HT with one randomization unit (`erlPost_eq_htEndog`).

6. **Corollary 2's hypotheses are unsatisfiable under the Remark 2 self-loop convention
   `E_aa = 1` (nit).** Corollary 2 keeps Theorem 2's (c), `W_l/|R_a| ≤ |w_ar|` for `r ∈ R_a`, and
   imposes `w_aa = 0`. Under the convention `E_aa = 1`, `a ∈ R_a`, so (c) forces `w_aa ≠ 0`: no
   instance satisfies the corollary. Remark 2 calls the convention typical, not required, and the
   unipartite model carries the direct effect in `γ_a T_a`; without self-loops the hypotheses are
   satisfiable, hence nit. The fix is to range (c) over `R_a \ {a}`; then Theorem 2's proof applies to the
   summands `β̂_a Ŵ_a + γ̂_a` with `|γ̂_a| ≤ M/(p(1 − p))` added to Lemma 3's bound. Part (ii) also
   standardizes `μ̂^{u,c}` where it means `μ̂_uni` (nit). Checked by hand; not formalized.

7. **Typos (nit).** Theorem 3's power proof ends with a probability "`→ 1`" that should be
   "`→ 0`" (the probability of not rejecting); the power claim itself is plausible but not
   formalized. Appendix A's `x_a^post` has `e^pre` in its numerator. Eq. (12) bounds
   `|∑_r w_ar c_ar|` by `(W_h/|R_a|)|V_a|`, which needs `c` supported on `V_a`, the same slip as
   finding 2's second typo.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 1, Cor 1 | corrected | minor | The estimator can be undefined under the printed conditions, but only for mixed-sign weights, which the paper never uses (finding 1). |
| Thm 2, Lemma 3 | corrected | minor | `|w|` for `w` in (c); the proof's step needs the sign (finding 2). |
| Thm 3 | corrected | minor | The printed rule's size can be 1; the proof admits randomization (finding 3). |
| Remark 3 | corrected | minor | Needs `r`-driven edges (finding 4). |
| Example 3 | corrected | minor | Expectation off by a factor 8 (finding 5). |
| Example 2 | corrected | nit | A dropped `1/n_a` (finding 5). |
| Cor 2 | notFormalized | nit | Hypotheses unsatisfiable under the self-loop convention (finding 6). |
| Thm 3 (power), Appendix A | notFormalized | nit | Typos (finding 7). |

## Hypotheses added

- **Theorem 1.** `∑_r w_ar u_ar ≠ 0` for every `a` (finding 1). Conditions (e) and (f) are dropped
  as unused; the anchor condition is the footnote's `E_ar(𝟏) = 1` on `G`.
- **Theorem 2.** Condition (c) in the signed form on `V_a` and the upper half with `|w|` on `R_a`
  (finding 2). The signed lower bound is required only on `V_a`, where the paper has `R_a`; that
  part is weaker, so `ConsistencyHyp` is not a strict strengthening of the printed hypotheses. `d_𝒜` and `d_𝓡` are any bounds on `|R_a|` and `|A_r|`. The CLT is stated along a
  sequence of finite experiments (`Exp`), with `n_a Var μ̂ ≥ c > 0` and `d_𝒜¹⁰ d_𝓡⁴/n_a → 0`
  as in the paper, and concludes uniform convergence of the CDF to `Φ`.
- **Theorem 3.** The p-value rule replaces the quantile rule. No assumption beyond the design is
  needed for validity.

## Not formalized

- **Theorem 3's power.** Needs a lower bound on `|E μ̃|` under the alternative plus Theorem 2's
  variance bound for `μ̃` (eq. (12)–(13)); the argument is Chebyshev and is plausible.
- **Lemma 4.** Ross (2011), Lemma 3.6, cited. The Lean route uses Rinott's Kolmogorov bound
  (`DepGraph.abs_map_depSum_Iic_sub_le`, via `Harshaw.rinottErr`), which gives the same rate
  condition.
- **Corollary 2.** Unsatisfiable under the self-loop convention (finding 6).
- **Appendix A and §5.** The ERL variance estimator, confidence intervals and the simulations.

## Modules

| File | Contents |
|---|---|
| `Setting.lean` | Definitions 1–3, Remarks 1 and 3, the linear model, eq. (1) |
| `Unbiased.lean` | Lemma 1, eqs. (2)–(3), Lemma 2, Theorem 1 and its counterexample, Corollary 1 |
| `Examples.lean` | HT and ERL on the realized graph, Examples 1–3 |
| `Test.lean` | p-value validity, Theorem 3, its counterexample, the null variance, the §3 test |
| `Consistency.lean` | Lemma 3, Theorem 2 (variance, Chebyshev, Kolmogorov, CLT) |
| `Witness.lean` | witnesses for Theorems 1 and 2 and Corollary 1 |
| `Paper.lean` | the index, by the paper's numbering |

The witness for Theorems 1 and 2 (`Seq`) is genuinely endogenous: each analysis unit has two
private randomization units, the edge to the first always exists (the anchor) and the edge to the
second forms iff that unit is treated. With `w = 1/2`, `u = 𝟙` on the anchor, `α = 0`, `β = 1`
and `p = 1/2`, every hypothesis of Theorem 2 holds with `W_l = W_h = M = 1`, `d_𝒜 = 2`,
`d_𝓡 = 1`, `μ = 1` and `n_a Var μ̂ = 21/2` exactly (`Seq.nvar`).

## Re-check of the prior notes

The bipartite-experiments survey (`bipartite-experiments/docs/notes/phase4-estimator-survey.md`
§2.6) checked `Cov(x_a, z_a) = p(1 − p) ∑_r w_ar u_ar` under `r`-driven edges and anchor support.
That is right (Lemma 1); the survey did not note that the sum can vanish under the printed
conditions (finding 1), which matters only for mixed-sign weights.

## Verification

- `lake build ExperimentLib.Papers.WangBakhitovCoey.Paper` (7,413 jobs) succeeds. The
  remaining warnings in the folder are deprecations (`if_pos`, `if_neg`, `if_true`) and one
  style lint.
- `#print axioms` on the 38 `Paper.lean` aliases (witnesses included): 37 show
  `[propext, Classical.choice, Quot.sound]` and `def_3` none.
- `uv run --with pytest pytest -q tests/test_exact_wang_bakhitov_coey.py`: 152 passed.
