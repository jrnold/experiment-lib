# Proof check: Viviano et al., "Causal clustering"

**Date:** 2026-09-27; Lean pass 2026-12-09 (JRN-625)
**Source:** arXiv:2310.14983 v4 (revised 2026-06-10), LaTeX `main.tex` from the
arXiv e-print. Line numbers below refer to that file.

**Method.**

- **Read by hand, line by line:** Lemma 3.1 and Theorem 3.4.

- **Read line by line by three parallel review agents,** each given the LaTeX
  and asked to check every step:
  - variance and MSE results,
  - optimization results,
  - inference, regret and random-outcome results.

  I reviewed their reports for consistency.

- **Numerical checks:**
  - exact enumeration on an 18-unit graph (all 2⁶ cluster assignments),
  - random graphs for the SDP identities,
  - Monte Carlo for Theorem B.1,
  - my recomputation of Table 1.

- **Lean formalization (2026-12-09, JRN-625):** every main-text result except Algorithm 1, plus
  Theorem B.1 and Theorem `thm:worst_case_heterogeneous`, with an exact-enumeration mirror in
  `tests/test_exact_viviano.py`. See the last sections.

## Summary

**No substantive errors.** Every main-text result holds under its stated
assumptions. The problems found are:

- typos, two of which affect correctness if read literally;
- gaps that are easy to fill, mostly missing `o(1)` terms and unstated
  regularity conditions;
- three points of interpretation that matter for how we use the paper.

## Results

| Result | Verdict | Checked by | Lean (JRN-625 unless noted) |
| --- | --- | --- | --- |
| Lemma 3.1, worst-case bias `φ̄ b_n` | Correct | me; agent (enumeration: equal to 5 d.p.) | `abs_bias_le`, `exists_abs_bias_eq` (M2): proved |
| Lemma B.1, B.2, covariance structure | Correct | agent | `indepFun_summand`, `cov_summand_eq_zero` (B.1), `abs_cov_summand_sub_le` (B.2): proved |
| Lemma 3.2, worst-case variance | Correct, small gaps | agent (enumeration) | `worstVar_bounds` (finite, explicit error), `worstVar_asymptotic` (paper form): proved; line 1792 refuted, `line1792_eq_false` |
| Theorem 3.3, worst-case MSE | Correct, small gaps | agent | `worstMSE_bounds`, `worstMSE_asymptotic`, one outcome attains both bounds (`exists_attainer`): proved |
| Theorem 3.4, rule of thumb; Table 1 | Correct (sufficient, not necessary) | me (all 9 Table 1 rows reproduced) | `rule_of_thumb_iff`, `rule_of_thumb_paper` (M5): proved |
| Theorem 4.1, trace reformulation | Correct, notation gaps | agent (numeric identities) | `trace_ones_member`, `trace_normAdj_cut`, `sdp_program_value` (M7): proved |
| SDP relaxation (eq. SDP) | Correct | agent | `memberGram_feasible`: proved |
| Approximation certificate | Correct; exposition overstates it | agent | `sdp_certificate`, `sdp_certificate_worstMSE` (relative to `B*`), `memberGram_trace_bounds`: proved for any single constraint set `P`, including no constraints, `0 ≤ X_ij ≤ 1` and the trace bounds `n²/K ≤ Tr ≤ γ̄n²/K`; the minimum over `K` is not stated |
| Theorem 5.1, bias-aware CI coverage | Correct, minor gaps | agent | `kolmogorov_tauHat`, `miss_le_max`, `coverage_liminf`: proved for `α < 1/2` (finding 6) |
| Theorem 5.2, worst-case CI length | Correct, one real (fixable) gap | agent | `chi_smul`, `ciLength_bounds`, `ciLength_tauHat`, `ciLength_tauHat_asymptotic`; `additive_error_vacuous`: proved |
| Theorem 5.3, regret endpoints | Correct | agent | `regretRatio_le_max`, `worstRegret_eq`, `regret_argmin_iff`, `sdpR_regret_argmin_iff` (finite `ξ̄`), `worstRegret_Ici_eq` (`ξ̄ = ∞`, no argmin-iff): proved |
| Theorem B.1, random outcomes | Correct, gaps | agent (Monte Carlo 0.4085 vs 0.4089) | `bias_tauRand`, `randVar_bounds`, `randMSE_bounds` (finite, relative error `κ = ((18Ψ + L_g)·locRate + δ g(ψ_R))/Ψ²`), `randMSE_asymptotic` (`ε = 0`): proved for outcome laws with finite support (findings 10, 11) |
| Theorem `thm:worst_case_heterogeneous` (line 2394) | Correct; the sign hypothesis is needed | Lean | `abs_biasHalf_het_le`, `biasHalf_hetOutcome`, `hetVar_bounds`, `hetMSE_bounds` (finite), `hetMSE_rel` (`κ = 68Ψγ̄·locRate/ψ̲²`), `hetMSE_asymptotic`: proved with a uniform bound `Ψ` (finding 9); `mixed_sign_counterexample` (finding 8) |

## Issues

**Typos that affect correctness if taken literally**

  | Line | Issue                                                                                                                                       | Fix                                                           |
  | ---- | ------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------- |
  | 791  | `V = diag(\|N_i(1)\|)`: notation defined nowhere else. With raw degrees, `V` is singular when a unit has no neighbors.                      | `V = diag(\|N_i\|)` with `\|N_i\| = max{1, deg_i}` (line 336) |
  | 1082 | `ξ = λφ̄²/ψ̄`, contradicting eq. 9 and line 1086. Theorem 5.3 survives because the ratio is scale-invariant, but the interval endpoints swap. | `ξ = (λφ̄²/ψ̄)⁻¹`                                               |

**Fixable gaps**

  | Line          | Issue                                                                                                                                                                 |
  | ------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | 1781, 1797    | Assumption 3 is a limsup, so the remainders are `O(ε + o(1))`, not `O(ε)`. This carries through to Theorem 3.3.                                                       |
  | 1792          | `=` should be `≥`: units with no neighbors have `μ(1)+μ(0) = ψ̄^{1/2}`, not `ψ̄^{1/2} − φ̄`.                                                                             |
  | 1851          | Sharpness of Theorem 3.3 should cite the variance construction (1785–1802) and state that the *same* `μ` attains both bounds.                                         |
  | 1940          | Needs `A_ii = 0`, which is never stated.                                                                                                                              |
  | 731           | "Multiplying by ψ̄" should be "dividing by `λφ̄² > 0`"; the case `φ̄ = 0` (`ξ = ∞`) needs separate treatment.                                                            |
  | 2162          | A dependency graph needs independence from the whole set of non-neighbors, not just pairwise independence. It holds (disjoint cluster draws) but should be said.      |
  | 5.1 statement | `K_n → ∞` is used but not listed. It is implied by the stated rate `N_max = o(K_n^{1/8})`, since `N_max ≥ 1` (finding 5 below), so this is a presentation gap only.   |
  | 2269, 2274    | An additive `O(ε)` error is written where a multiplicative one is needed, and `σ* → 0`. Fix by positive homogeneity, `χ(cb, cν) = c·χ(b, ν)` (checked numerically).   |
  | 2340 vs 2331  | Gaussian outcomes are listed as satisfying "`g` non-decreasing", but `μ² + σ²` isn't non-decreasing for negative `μ`. The proof only needs `max_{[ψL,ψR]} g = g(ψR)`. |
  | Alg. 1        | K-means can return fewer than `K` nonempty clusters; the output is then not in the feasible class.                                                                    |

**Minor typos:**

- line 1596: "inequality" should be "equality";
- line 1591: a stray `\Big|`;
- line 1636: a stray parenthesis;
- line 614: "as `K_n → ∞`" is never used;
- line 2204: `z_β` vs `q`;
- line 1046: an ill-posed limit;
- lines 1037/2269: signed `β` inside `χ`;
- lines 2733, 2769, 2778, 2802: term labels and brackets.

## Three interpretation points that matter for us

1. **ψ̄ bounds the size of outcome levels, not their noise.** Lemma 3.2's worst
   case is attained by a *constant* outcome, `Y ≡ ψ_R`, with no treatment effect
   and no dispersion. In the enumeration it still gives the full variance
   `ψ̄ Σ n_k²/n²` (0.66667 = 0.66667). That is a property of Horvitz–Thompson
   with known `p` applied to raw outcomes. The paper's practical advice,
   `ψ̄ = c·σ̄²` with `c ∈ [1, 4]` (line 1288), holds only for centered or
   regression-adjusted outcomes. This confirms the spec's warning about raw
   second moments, and it argues for Hájek or adjusted estimators in
   `clustersel`.

2. **Our ICC variance formula is an analogy, not a special case of Theorem
   B.1.** Theorem B.1 assumes weakly correlated noise, `‖C − I‖_op = o(1)`.
   Cluster random effects with ICC `ρ` and size `m` give `‖C − I‖_op ≈ ρ(m−1)`,
   which violates that. In the paper, all within-cluster correlation comes from
   the fixed means `μ_i(1) + μ_i(0)`. So the mapping `ψ̄ ↔ 4ρσ²` I claimed
   earlier is only structural. Proving the random-effects version is new work:
   Lean plan M4 and brainstorm item 6. Our Monte Carlo test already supports it
   numerically.

3. **The SDP certificate is relative to the surrogate `B*`,** not the true
   worst-case MSE. Without the optional constraints, it bounds every
   clustering, not just those with `K` clusters. It is valid but can be loose.

## Consequences for this project

- **Fix #1 still stands:** switch `cut_share` to the paper's convention
  (average over all `n`, units with no neighbors contribute 0).
- **Theorem 3.4 is sufficient only.** `clustersel` should implement the exact
  comparison, which keeps the `−ψ̄/n` term (Lean M5).
- **Random-effects variance becomes a real contribution.** The Lean plan's and
  brainstorm's claims have been reworded to say it's analogous to Theorem B.1,
  not implied by it.
- **Positive homogeneity of `χ`** is a useful lemma for the bias-aware-CI
  criterion and for Lean M6.

## Lean formalization (JRN-625, 2026-12-09)

All files are in `ExperimentLib/Papers/Viviano/`, in namespace `ExperimentLib.Viviano`.
Witnesses are in `Witness.lean`, `WitnessAsymptotic.lean`, `WitnessCI.lean`, `WitnessRegret.lean`,
`WitnessEdges.lean`, `WitnessHet.lean` and `WitnessRandom.lean`. The edgeless witnesses have `b_n = 0` and `κ = 0`; `WitnessEdges.lean` uses `n + 1`
disjoint edges with singleton clusters, so `b_n = 1`, each unit is dependent on its partner, `κ = 17φ̄ > 0`,
and the bias argument of `χ` is positive. It instantiates `kolmogorov_tauHat`, `ciLength_tauHat` (through
`ciLength_bounds`), `ciLength_tauHat_asymptotic` and `coverage_liminf`. `WitnessHet.lean` puts ranges
`[0, 1]` (`α = 1/2`) and `[−1, 2]` (`α = 1`) on the two ends of each edge: at `φ̄ = 1/100`, `L = 5`,
`b_{n,α} = 3/4` and the construction's variance is pinned to `[5 − 17/25, 5 + 17/25]` (exact value
4.975); it also instantiates `hetMSE_asymptotic`. `WitnessRandom.lean` builds Bernoulli outcomes with
means exactly `μ*` on `[0, 1/2]` (`g = id`, `L_g = 1`, `δ = 0` from disjoint coins): at `φ̄ = 1/100`,
`T = 1`, `κ = 2/5`, `|bias| = 1/100` and the MSE is in `[0.6, 1.4]` (exact value 0.99015); it also
instantiates `randMSE_asymptotic`. None of the files uses `sorry` or
extra axioms.

`tests/test_exact_viviano.py` checks, by exact enumeration with `Fraction`: Lemmas B.1, B.2, 3.1, 3.2 and
Theorem 3.3 (finite forms), both attaining outcomes, line 1792, the `ξ` typo example, Theorem 5.3's
endpoints over every clustering of three 4-unit graphs, the two-node SDP bound `15/16`, the
heterogeneous theorem in both sign cases (finite and relative forms) and its mixed-sign counterexample,
and Theorem B.1's finite bounds with independent Bernoulli outcomes (the noise term is computed from
the law of total variance) plus the Bernoulli witness by full enumeration of the joint law. It checks
`miss_le_chebyshev` with exact probabilities but floating-point `χ`. It does not check the Rinott branch
(`kolmogorov_tauHat`, `miss_le_max`), whose error term exceeds 1 on graphs small enough to enumerate, or
any asymptotic statement.

| File | Paper result | How the gap is handled |
| --- | --- | --- |
| `Covariance.lean` | Lemmas B.1, B.2 | B.1 is stated as independence of whole summands (`indepFun_summand`), which is the line-2162 dependency-graph condition, and as `Cov = 0` (`cov_summand_eq_zero`). B.2 gives `\|Cov(T_i,T_j) − Cov(base_i,base_j)\| ≤ 2Ψφ̄ + φ̄²` with `Ψ = max(\|ψ_L\|, \|ψ_R\|)`. |
| `WorstCaseVariance.lean` | Lemma 3.2, Theorem 3.3 | A finite-sample version with an explicit error: `\|sup Var − ψ̄S\| ≤ κψ̄S`, `κ = 17 φ̄ min(n, N_max²)/Ψ`, with `S = Σn_k²/n²` (`worstVar_bounds`), and the same for the MSE (`worstMSE_bounds`). The paper's form follows (`worstVar_asymptotic`, `worstMSE_asymptotic`), with Assumption 3 read as a limsup, so the remainder is `O(ε + η)` for every `η > 0`, i.e. `O(ε + o(1))`. |
| `Chi.lean`, `Coverage.lean` | Theorem 5.1 | Via Rinott's explicit Kolmogorov bound on the cluster dependency graph (`kolmogorov_tauHat`); the independence of non-neighbor sets is proved, not assumed. `coverage_liminf` keeps `K_n → ∞` as a hypothesis (`hK`), but it is redundant except in the degenerate case `K_n = 0`, which Lean's `x/0 = 0` lets through the rate hypothesis. `chi α b 0 = 0` by convention (the paper's `χ(b, 0) = \|b\|`); every use assumes a positive standard deviation. |
| `CILength.lean` | Theorem 5.2 | Positive homogeneity `χ(cb, cν) = c·χ(b, ν)` (`chi_smul`) turns the relative error of Theorem 3.3 into a multiplicative error on the length (`ciLength_bounds`, `ciLength_tauHat`). The paper's `σ*√(1 + O(ε)) = σ* + O(ε)` is true, but the multiplicative claim does not follow from it, because `σ* → 0`; `additive_error_vacuous` records the scaling fact. The asymptotic form needs `17(ε + η)/Ψ < 1`, which the paper does not impose ("no restrictions on `ε`", line 410); it is needed only for the lower bound `√(1 − κ)`. |
| `Regret.lean` | Theorem 5.3 | Abstract endpoint theorem for any finite family of affine objectives positive at both endpoints. The calibration `B* = λφ̄² R_n(C; ψ̄/(λφ̄²))` (`worstMSE_eq_mul_sdpR`) gives `ξ = (λφ̄²/ψ̄)⁻¹`. At `φ̄ = 0`, `B* = ψ̄S` (`worstMSE_zero`) and the interval is `[ξ_lo, ∞)` (`worstRegret_Ici_eq`). Under the inverted `ξ` of line 1082 the endpoints swap (`regretRatio_le_max_literal`). `sdpR_regret_argmin_iff` covers finite `ξ̄` only; for `ξ̄ = ∞` there is `worstRegret_Ici_eq` but no argmin-iff statement. |
| `Heterogeneous.lean` | Theorem `thm:worst_case_heterogeneous` | The class embeds in the homogeneous class on `[−Ψ, Ψ]` (`InClassHet.toInClass`), so Lemma 3.2's decomposition applies with `Ψ = maxᵢ max(\|ψ_{Li}\|, \|ψ_{Ri}\|)`. Bias per unit from Lemma 3.1 with spillover bound `φ̄αᵢ`. Finite form: `\|Var − L\| ≤ 68Ψ·locRate·S`, then the paper's relative form through `L ≥ ψ̲²/K` (Cauchy–Schwarz, line 2861) and `S ≤ γ̄/K`. The case `\|ψ_{Li}\| ≥ \|ψ_{Ri}\|` for all `i` uses the mirror `negOutcome`. `max αᵢ = 1` and `α̲ > 0` are not used. |
| `RandomOutcomes.lean` | Theorem B.1 | Outcomes `Yᵢ(d)(ω)` with `ω` drawn from a finite law independent of the assignment (`mixDesign`, as in `CortezEichhornYu/Noise.lean`). The law of total variance splits `Var τ̂` into the variance on the means (Lemma 3.2) and the noise term; the noise term is bounded by the diagonal identity of lines 2801–2814 plus `δ` times itself. Assumption `second_moment` is used as `max_{[ψ_L, ψ_R]} g = g(ψ_R)` (upper bound) and a Lipschitz bound on `[ψ_L, ψ_R]` (lower bound); `weak_correlation` as the quadratic-form bound on the covariance matrix. The lower bound holds for every model in the class whose means are `μ*`. |
| `SDPCertificate.lean` | Approximation certificate | Stated relative to the surrogate `B*` (`sdp_certificate_worstMSE`), for a constraint predicate `P`. With `P = True` it covers every clustering, with any number of clusters. Every member Gram meets the entrywise bounds (`memberGram_entries`) and, under Assumption 4, the trace bounds `n²/K ≤ Tr(11ᵀX) ≤ γ̄n²/K` (`memberGram_trace_bounds`). The paper's version that takes the minimum over `K` is not stated. |

**New findings from the formalization.**

1. **Line 1792 is false as an equality.** `line1792_eq_false`: one unit with no neighbors, outcome range
   `[0, 1]` and `φ̄ = 1`. The paper's attaining outcome has leading term 4 (`μ(1) + μ(0) = 2ψ_R`), not
   `S(ψ̄^{1/2} − φ̄)² = 1`. The proof needs only `≥` (`mainVar_worstOutcome_ge`), so Lemma 3.2 survives.
2. **Lemma 3.2 and Theorem 3.3 need neither `K_n → ∞` nor the degree bound `γ̄`** once the error is stated
   relative to `ψ̄S`. Two counts carry the proof: dependent pairs `D ≤ n²` and `D ≤ 4N_max² Σn_k²`, and
   `S ≥ 1/n`. The explicit constant is `κ = 17 φ̄ min(n, N_max²)/Ψ`.
3. **The same outcome attains both bounds** in Theorem 3.3 (`exists_attainer`), as the paper's
   eq. `worst_case` (lines 1599–1607) and lines 1786–1790 say for both sign cases. For `|ψ_L| > |ψ_R|`
   the paper's second branch is `ψ_L + φ̄·(treated share)`; `worstOutcomeL_attains` proves it directly.
   `exists_attainer` uses the mirror image `−μ*` of the first branch, `ψ_L + φ̄·(untreated share)`, for
   convenience; it is a valid alternative to the paper's second branch. (Theorem B.1, by contrast,
   assumes `|ψ_R| ≥ |ψ_L|` explicitly.)
4. **Line 1082 inverts `ξ`, a typo** (lines 735 and 1086 are right). Read literally it would change the
   design: `literal_xi_misranks` gives a single edge with `ψ̄ = 1`, `λφ̄² = 4` where `B*` prefers one cluster
   (`1 < 9/2`) but `R_n` at `ξ = 4` prefers singletons (`3 < 4`). Theorem 5.3 itself holds for any interval.
5. **`K_n → ∞` in Theorem 5.1 is implied by the stated rate.** Under the clamp `N_max ≥ 1`,
   `N_max = o(K^{1/8})` forces `K → ∞` once `K > 0`, so the "used but not listed" gap above is
   presentation only. Lean keeps `hK` because `x/0 = 0` makes the rate hypothesis hold trivially at
   `K = 0`; it is redundant otherwise.
6. **This proof route for Theorem 5.1 needs `α < 1/2`.** The statement gives no range for `α`; the
   `α ≤ 0.5` comes from Lemma `upper_lower_bound` (line 2204), which the proof invokes. The Chebyshev
   branch (`miss_le_chebyshev`, eq. `small_nu`) divides by `q_{1−α}`, which is 0 at `α = 1/2`. Whether
   the theorem holds at `α = 1/2` is not settled here, so `coverage_liminf` is weaker at that endpoint.
   Theorem 5.2 and the normal branch (`miss_le_normal`) allow `α ≤ 1/2`.
7. **Theorem 5.1's proof splits on `sd(τ̂) < aσ̄` versus `sd(τ̂) ≥ aσ̄`** with `a = q_{1−α}√δ`
   (`miss_le_max`). It needs `σ̄² ≥ η/K`, not the same bound on the true variance. With
   `k ≤ 4γ̄N_max²n/K` and `B = 4Ψ/(n a σ̄)`, the quantities `k³nB⁴` and `(k²nB³)²` are both
   `O(N_max⁸/K)`. The Rinott error terms are, up to constants, their square roots and the first-order
   term `kB ≤ (k³nB⁴)^{1/4}` (since `k ≤ n`), so all go to 0 under the stated rate.

8. **Theorem `thm:worst_case_heterogeneous` needs its sign hypothesis.** `mixed_sign_counterexample`:
   two units without edges in one cluster, ranges `[0, 1]` (`|ψ_R| ≥ |ψ_L|`) and `[−1, 0]`
   (`|ψ_L| ≥ |ψ_R|`), `φ̄ = 0`, so the `O(ε)` remainder is 0. Every outcome has `Var τ̂ ≤ 1`, but the
   theorem's leading term is `L = 4`. The upper bound `Var ≤ L` still holds; the attainment fails
   because the two units cannot both reach `ψ̄ᵢ/2` with the same sign. The paper assumes the
   hypothesis, so this shows it is necessary, not that the theorem is wrong.
9. **The heterogeneous proof is sketched for unbounded `ψ̄ᵢ`.** The paper bounds only the average
   `(1/n)Σψ̄ᵢ ≤ ψ̄` and says the covariance error is `O(ε/K_n)` "following the proof of Lemma 3.2"
   (line 2842). Lemma 3.2's error per dependent pair scales with `Ψ`, so Lean assumes a uniform
   `Ψ ≥ maxᵢ ψ̄ᵢ/2`, constant along the sequence. I expect the average to suffice, since the dependent
   set of each unit has size at most about `N_max γ̄ n/K`, but that is not proved here. Also,
   line 2848's `μᵢ(0) = ψ̄ᵢ/2 − φ̄αᵢ` fails for units without neighbors (as in finding 1); the proof
   needs only `≥` (`mainVar_hetOutcome_ge`).
10. **Theorem B.1 uses weaker conditions on `g` than it states.** Assumption `second_moment` asks for
    `g : ℝ → ℝ⁺` non-decreasing and Lipschitz. The proof (lines 2756, 2774–2780 and 2806–2810) uses only
    `g(x) ≤ g(ψ_R)` on `[ψ_L, ψ_R]` and a Lipschitz bound there. Most of the listed examples fail the
    global condition: the Gaussian `g(μ) = μ² + σ²` decreases for `μ < 0`, and the Poisson, exponential,
    `χ²` and Gaussian `g` are not Lipschitz on `ℝ`. All satisfy the local conditions on a bounded range,
    the Gaussian exactly when `|ψ_L| ≤ ψ_R`, which the theorem assumes. Lean states the local
    conditions (`hgmax`, `hLip`) plus `g(ψ_R) ≥ ψ_R²`, which makes the inflation `(4g(ψ_R) − ψ̄)/n`
    non-negative. The paper assumes this too, implicitly, at line 2817. It follows from Jensen only
    when some outcome has mean `ψ_R`, as in the lower bound. In the upper bound, which covers every
    model in the class, it is a genuine extra hypothesis.
11. **Theorem B.1's correlation matrix can be undefined at the worst case.** For Bernoulli outcomes
    with `ψ_R = 1`, `μ*` has `μᵢ(1) = 1`, so `Var Yᵢ(1) = 0` and `C(1)` is undefined. Lean states
    `weak_correlation` as `|Σ_{i≠j} xᵢxⱼ Cov(Yᵢ(d), Yⱼ(d))| ≤ δ Σᵢ xᵢ² Var Yᵢ(d)` for all `x`; with
    `vᵢ = xᵢσᵢ` this is `|vᵀ(C − I)v| ≤ δ‖v‖²`, which equals `‖C − I‖_op ≤ δ` for the symmetric `C − I`
    when every `σᵢ > 0`, and it is the step the proof uses (lines 2748–2752). The lower bound needs an outcome
    law with means `μ*` that satisfies the assumptions; whether one exists depends on `g`, so Lean
    states the lower bound for every such law, and `WitnessRandom.lean` builds one. Explicit
    constants: `κ = ((18Ψ + L_g)·locRate + δ g(ψ_R))/Ψ²` with `Ψ = ψ_R`.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). The paper has no substantive errors, so nothing is above `moderate`.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 5.2 | asStated | moderate | The proof's additive step `σ*√(1 + O(ε)) = σ* + O(ε)` is true, but the multiplicative claim does not follow from it because `σ* → 0`: a wrong proof step. Repaired by positive homogeneity of `χ`; the asymptotic form also needs `17(ε + η)/Ψ < 1`, which the paper does not impose. |
| Lemma 3.2 | asStated | minor | Line 1792's equality is false for units with no neighbors (`line1792_eq_false`; the proof needs only `≥`), and Assumption 3 is a limsup, so the remainder is `O(ε + o(1))`. |
| Thm 3.3 | asStated | minor | The same `o(1)` remainder carries through. |
| Thm 4.1 | asStated | minor | Line 791 defines `V = diag(\|N_i(1)\|)`, which is singular for a unit with no neighbors if read literally, and line 1940 needs `A_ii = 0`, never stated. |
| Thm 5.1 | asStated | minor | `K_n → ∞` is used but not listed (implied by the rate), the dependency graph needs independence from the whole set of non-neighbors (line 2162), and the proof route covers only `α < 1/2`. |
| Thm 5.3 | asStated | minor | Line 1082 inverts `ξ`, which swaps the interval endpoints and can change the ranking (`literal_xi_misranks`); line 731 divides wrongly and the case `φ̄ = 0` is missing. |
| Thm B.1 | conditional | minor | Lean needs finite-support outcome laws, and the theorem as printed needs `g(ψ_R) ≥ ψ_R²` implicitly (line 2817). The listed `g` examples do not satisfy the global conditions, and the correlation matrix can be undefined at the worst case. |
| Thm `worst_case_heterogeneous` | conditional | minor | The proof is sketched for unbounded `ψ̄ᵢ` and Lean assumes a uniform `Ψ`; line 2848 fails for units without neighbors. The sign hypothesis is needed (`mixed_sign_counterexample`) but the paper assumes it. |
| Lemma B.1 | asStated | nit | The dependency graph needs independence from the whole set of non-neighbors, not pairwise independence; it holds but is not said. |
| Thm 3.4 | asStated | remark | Sufficient, not necessary; the exact comparison keeps the `−ψ̄/n` term. |
| Approximation certificate | asStated | remark | The certificate is relative to the surrogate `B*`, not the true worst-case MSE, and the paper's exposition overstates it. |
| Algorithm 1 | not formalized | minor | K-means can return fewer than `K` nonempty clusters, so the output may leave the feasible class. |
| Thm B.1 examples of `g` | not formalized | minor | Gaussian `g` is listed as non-decreasing but is not for negative `μ`; the proof needs only `max g = g(ψ_R)` on `[ψ_L, ψ_R]`. |

## Not formalized

- **Theorem B.1 for general outcome laws.** Lean's noise law has finite support, which covers
  Bernoulli and any discrete outcome with finitely many values, but not the Gaussian, Poisson or
  exponential examples literally. The proof uses only the first two moments of each `Yᵢ(d)` and the
  pairwise covariances, so a measure-theoretic version (square-integrable outcomes on a probability
  space independent of the assignment, with the conditional-variance decomposition) would give the
  same bound with the same constants; it would add generality of the outcome law, not a different
  result. It is not done here.
- **Algorithm 1 (spectral clustering + K-means).** It is a heuristic without a guarantee. It can return
  fewer than `K` nonempty clusters, so its output may not be in the feasible class `𝔉`; nothing in the
  paper depends on its output being optimal.
- **The `g` examples (line 2340).** They are illustrations; finding 10 covers what the proof uses.
