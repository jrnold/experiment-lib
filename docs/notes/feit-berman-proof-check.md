# Proof check: Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests" (arXiv:1811.00457)

Lean: `ExperimentLib/Papers/FeitBerman/` (namespace `ExperimentLib.FeitBerman`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.FeitBerman.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_feit_berman.py` (exact `Fraction` checks of
the first-order condition, the Eq. (9) counterexample, the Beta-Binomial Proposition B.1 and the
incumbent relations; quadrature and seeded simulation for the Gaussian formulas and the website
example; 37 tests pass).

Source: arXiv v2 (latest on 2026-12-12; the Marketing Science 2019 version), LaTeX source in
`~/data/experiment-lib/papers/1811.00457/src/` (`main.tex`, `appendix.tex`), licence
arXiv non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). Zotero `L6AJWQ9R`.
Numbering is from a compile of that source (`build/main.aux`, `build/appendix.aux`): main-text
equations (1)–(18), appendix Propositions A.1, A.2, A.4, B.1, C.1 and Corollaries A.3, A.5.

## Summary

The paper's central formulas are correct: the asymmetric roll-stage profit (Eq. (18)), the
profit-maximizing sample size `n*` (Eq. (10)), the bound `n* ≤ √N s/(2σ)`, the regret formula
(14) with its `3 s √N/√π` bound, the `Ω(N)` regret of hypothesis-test sample sizes, and the
incumbent/challenger formulas. I proved all of these in Lean, Eq. (18) from the probability model
(four independent Gaussians and the posterior-mean rule) through Mathlib's jointly Gaussian
independence theorem and PaperLib's Gaussian-smoothed ReLU. Two proofs are incomplete in ways I
closed: Proposition A.2 asserts without proof that equal arms are optimal and stops at the
first-order condition, and the regret bound's proof assumes `N > 4s²/σ²`.

Findings, most severe first:

1. **Eq. (9) is wrong when `n₁ ≠ n₂` (moderate).** It is the profit of "pick the winner", not of
   the posterior-mean rule (8) that the text says produces it.
2. **Corollary A.3 and Eq. (12) report a joint probability as an error rate (moderate).** The
   printed `1/4 − arctan(·)/(2π)` is `P(deploy 1 and m₁ < m₂)`; the conditional error rate the
   notation names is twice that. The website example's 10.0% uses the doubled value.
3. **Pricing tests do not "translate directly" into the asymmetric model (moderate).** Both arms'
   means are functions of the one price sensitivity `m`, so their priors are perfectly correlated,
   not independent.
4. **Proposition B.1's outer sum omits `y₂ = 0` (minor).** The printed Beta-Binomial roll profit is
   too small; exact enumeration confirms.
5. **The appendix statement of Proposition A.1 drops the baseline `μ₂` (minor)** and defines `e`
   with the opposite sign to the main text.
6. **Corollary A.5 fails at `μ = 0` (minor).** The relative regret then has no maximizer.
7. **Proposition A.2's proof has two gaps (remark):** equal arms and global optimality. Both hold;
   I prove them.
8. **Proposition A.4's proof covers only `N > 4s²/σ²` (remark).** The bound holds for all `N`.
9. Nits: `z_{(1−α)/2}` for `z_{1−α/2}` (Eq. (16) and the appendix), an unbalanced parenthesis in
   Eq. (16), `δ` for `d` in display (51), `s = μ(1 − μ)` for `s = √(μ(1 − μ))` (Section 3, end;
   Appendix E.1), the sign of `z_β` (`β` is the type II error in the introduction and the power in
   Section 5.1), and Section 5.1's "sample size grows linearly with `s`" against the
   introduction's "sub-linearly".

A sharpening: the first-order condition gives `N = 4n*²σ²/s² + 6n*`, so `6n* < N`; a
profit-maximizing test never uses a third of the population (`six_nStar_lt`).

## Setting as formalized

- `SampleSize.lean` is real algebra on the closed forms, with real-valued (relaxed) sample sizes,
  as in the paper. `info σ s n = σ⁴ n/(nσ² + s²)` is the prior variance of an arm's posterior mean
  (`σ⁴/(σ² + s²/n)` for `n > 0`, `0` at `n = 0`). `profitSym μ σ s N n₁ n₂ = Nμ + (N − n₁ − n₂)
  √(info n₁ + info n₂)/√(2π)` is the symmetric total profit. `nStar` is Eq. (10), `regret` is
  `N(μ + σ/√π) − profitSym(n, n)`, `nHT` and `nFPC` are Eq. (2) and footnote 2, `relRegret` is the
  display before Corollary A.5, and `incN₁`, `incN₂` are Proposition C.1's formulas.
- `Gaussian.lean` is the probability model of Proposition A.1: `m₁, m₂, ε₁, ε₂` independent,
  `m_j ~ N(μ_j, σ_j²)`, `ε_j ~ N(0, τ_j²)` with `τ_j² = s_j²/n_j`, test means `ȳ_j = m_j + ε_j`,
  posterior means `X_j = μ_j + b_j(ȳ_j − μ_j)`, `b_j = σ_j²/(σ_j² + τ_j²)`. The roll stage
  deploys arm 1 when `X₂ < X₁` (ties to arm 2; a null event). `prop_A1` computes the expectation
  of the deployed arm's mean. `prop_A1_symmetric` links it to `profitSym`.
- The proof of `prop_A1` follows the paper's idea in a different order. It writes
  `m_j = X_j + R_j`; the vector `(R₁, R₂, ȳ₁, ȳ₂)` is a linear image of the Gaussian vector
  `(m₁, m₂, ε₁, ε₂)` with zero cross-covariances, so it has independent components
  (`HasGaussianLaw.iIndepFun_of_covariance_eq_zero`). Then `E[δ R₁] = E[(1 − δ) R₂] = 0`, the
  payoff's mean is `E[X₁] + E[(X₂ − X₁)⁺]`, `X₂ − X₁ ~ N(μ₂ − μ₁, v²)`, and
  `E[Z⁺] = v φ(e/v) + e Φ(e/v)` is PaperLib's `smoothedRelu_eq_gaussianPDFReal_add_mul_cdf`.
  The paper instead integrates `Φ` against Gaussian densities with identities (21)–(22); both are
  correct.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (2) | `n_HT = (z_{1−α/2} + z_β)² 2s²/d²` | definition | `nHT` |
| Eq. (7) + (9) | symmetric profit; (9) for any `n₁, n₂` | false for `n₁ ≠ n₂` (finding 1); exact for `n₁ = n₂` | `rollGainPrinted_lt`, `rollGainPrinted_counterexample`, `rollGainPrinted_diag`, `profitSym_diag` |
| Eq. (10), Prop. A.2 | `n* = √((N/4)(s/σ)² + ((3/4)(s/σ)²)²) − (3/4)(s/σ)²` maximizes profit | correct; proof gaps closed (finding 7) | `profitSym_le_nStar`, `profitSym_le_avg`, `sq_mul_info_le`, `nStar_foc`, `nStar_pos` |
| After Eq. (10) | `n* ≤ √N s/(2σ)` | correct; sharpened to `6n* < N` | `nStar_le`, `six_nStar_lt` |
| Eq. (12), Cor. A.3 | expected error rate `1/4 − arctan(·)/(2π)` | joint, not conditional (finding 2) | not formalized; Python quadrature |
| Eq. (13), Prop. A.4.1 | `E[Π \| PI] = N(μ + σ/√π)` | correct | `prop_A4_pi` |
| Eq. (14), Prop. A.4.2 | regret formula, `≤ 3s√N/√π` | correct for every `N` (finding 8) | `regret_eq`, `regret_nStar_le` |
| Eq. (16), Prop. A.4.3 | HT regret `≥ Nσ/√π · d²/(4z²σ² + 2d²)`; with FPC | correct; nits | `regret_HT_gt`, `regret_FPC_gt`, `regret_gt` |
| Cor. A.5 | relative regret has an interior maximum | false at `μ = 0` (finding 6) | `corA5_no_max`, `relRegret_zero_bounds` |
| Eq. (18), Prop. A.1 | asymmetric roll profit | main text correct; appendix drops `μ₂` (finding 5) | `prop_A1`, `prop_A1_symmetric`, `integral_max_zero_gaussianReal`, `appendix_A1_eq` |
| Prop. B.1 | Beta-Binomial profit | outer sum from `y₂ = 1` (finding 4) | not formalized; exact Python check |
| Prop. C.1 | incumbent/challenger `n₁*`, `n₂*`; `n₂* > n₁*`; `n₁* > 0` threshold | correct (stationary point; global optimality by hand) | `incumbent_foc`, `incumbent_core`, `incumbent_sub`, `incumbent_lt`, `incumbent_N₂_pos`, `incumbent_N₁_pos_iff` |
| Section 4.2 | pricing test maps to the asymmetric model | priors are perfectly correlated (finding 3) | not formalized; by hand |

## Findings

### 1. Eq. (9) is the profit of "pick the winner", not of rule (8) (moderate)

Section 3 says Proposition A.1 shows that rule (8) yields Eq. (9) for any `n₁, n₂`. Setting
`μ₁ = μ₂`, `σ₁ = σ₂`, `s₁ = s₂` in Proposition A.1 gives the gain
`√(info n₁ + info n₂)/√(2π)`, with `info n = σ⁴/(σ² + s²/n)`. Eq. (9) prints
`√2 σ²/(√π √(2σ² + s²(1/n₁ + 1/n₂)))`. With `a = σ² + s²/n₁` and `b = σ² + s²/n₂` the squares are
`(1/a + 1/b)σ⁴/(2π)` and `4σ⁴/(2π(a + b))`, which agree only when `a = b` (AM–HM). For
`σ = s = 1`, `n₁ = 1`, `n₂ = 3`: `2π × gain² = 5/4` against `6/5` printed
(`rollGainPrinted_counterexample`, and the exact Python check). Eq. (9) is the gain of deploying
the arm with the higher test mean (`Cov(m₁ − m₂, ȳ₁ − ȳ₂)/sd(ȳ₁ − ȳ₂) · φ(0)`), which the paper's
rule matches only when `n₁ = n₂` (the paragraph after Eq. (8) says so). A seeded simulation
confirms both values (`test_eq9_is_pick_the_winner`).

Consequence: the optimization of Section 3 is unaffected, because the optimum has `n₁ = n₂`
(finding 7) and Eq. (9) is exact there (`rollGainPrinted_diag`). A reader who uses Eq. (9) to
value an unbalanced symmetric test underestimates its profit and the advantage of rule (8) over
"pick the winner".

### 2. Corollary A.3 and Eq. (12) give a joint probability, not an error rate (moderate)

Eq. (12) and Corollary A.3 label `1/4 − arctan((√2σ/s)√(n₁n₂/(n₁ + n₂)))/(2π)` as
`E[Pr(δ = 1 | m₁ < m₂)]`. The proof integrates `Pr(ȳ₁ − ȳ₂ > 0 | m)` against the full
`N(0, 2σ²)` density over `m < 0` without dividing by `Pr(m < 0) = 1/2`, which is
`Pr(δ = 1, m₁ < m₂)`. At `n = 0` the formula gives `1/4`, not the coin-flip `1/2`. The
conditional error rate, and the overall probability of deploying the worse arm, is
`1/2 − arctan(·)/π`. The website example's "10.0%" and the error column of Table 1 (3.6%, 4.2%,
10.0%) use the doubled value (Python check reproduces all three), so the text's numbers are right
and the formula's label is wrong; a reader who evaluates Eq. (12) gets half the error rate. The
proof also swaps `m₁ > m₂` and `m₁ < m₂` between its displays, and its first step uses
"pick the winner", which is rule (8) only for `n₁ = n₂` (see finding 1). Verified by quadrature
(`test_cor_A3_is_joint_not_conditional`); not formalized, because it needs the bivariate normal
orthant probability.

### 3. The pricing model has perfectly correlated priors (moderate)

Section 4.2 sets `y_ij = p_j(a − m p_j + ε_ij)` with one uncertain slope `m ~ N(μ, σ²)` and says
this "translates directly" to the asymmetric Normal-Normal model with `μ_j = p_j(a − μ p_j)`,
`σ_j = p_j² σ`, `s_j = p_j s`. The marginals match, but the arm means `m_j = p_j a − p_j² m` are
both affine in the same `m`, so `Corr(m₁, m₂) = 1`; the asymmetric model of Section 4 assumes
independent priors. With one parameter, the test on either price informs the other, the
posterior-mean rule differs, and Proposition A.1's `v` is wrong. Verified by hand; not
formalized (Section 4.2 has no numbered result).

### 4. Proposition B.1's outer sum starts at `y₂ = 1` (minor)

The printed roll-stage profit sums over `y₂ = 1, …, n₂`, omitting `y₂ = 0` (the proof's first
display also starts both sums at 1). Exact enumeration with integer `α, β` (`Fraction`
arithmetic, `test_prop_B1_outer_sum_must_start_at_zero`) matches the true roll profit, computed
directly from Beta moments, when the sum starts at 0, and falls short when it starts at 1.
The lower limit `ỹ₁` of the inner sum should also be `⌈ỹ₁⌉`. The test-stage profit is correct.

### 5. The appendix statement of Proposition A.1 drops `μ₂` (minor)

The appendix states `E[Π_D] = (N − n₁ − n₂)[v φ((μ₁ − μ₂)/v) + (μ₁ − μ₂) Φ((μ₁ − μ₂)/v)]`. Its
proof's "using symmetry" step adds `μ₁ Φ(z)` and `μ₂ (1 − Φ(z))` but keeps only `(μ₁ − μ₂) Φ(z)`.
The correct value is `μ₂` plus the printed bracket, which is the main text's Eq. (18):
`appendix_A1_eq` proves `appendixA1 = rollValue − μ₂`, and `prop_A1` proves Eq. (18). The appendix
then says "in the text we set `e = μ₁ − μ₂`", while Eq. (18) defines `e = μ₂ − μ₁`; Eq. (18) is
right with its own definition.

### 6. Corollary A.5 fails at `μ = 0` (minor)

The corollary claims that the relative regret `regret/E[Π | PI]` tends to 0 as `σ → 0` and as
`σ → ∞`, so it has an interior maximum. As `σ → 0`, `E[Π | PI] = N(μ + σ/√π) → Nμ`, which is 0
when `μ = 0`. Then the relative regret is `1 − (N − 2n*)σ/(N√(σ² + s²/n*))`, which lies in
`[1 − σ√N/s, 1)` (`relRegret_zero_bounds`), tends to 1, and is never attained, so no `σ`
maximizes it (`corA5_no_max`). For `μ < 0` the ratio is undefined at `σ = −μ√π`. The corollary
needs `μ > 0`, which holds in the paper's applications. The `μ > 0` case is not formalized.

### 7. Proposition A.2: equal arms and global optimality (remark)

The proof begins "Because the priors are symmetric, the optimal sample sizes will be equal" and
then solves the first-order condition on the diagonal. Symmetry alone does not give either
step. Both hold:

- `info` is midpoint concave (`info_add_le`: `2 info((n₁ + n₂)/2) − info n₁ − info n₂ =
  s²σ⁶(n₁ − n₂)²/(2AB M)` with positive denominators), so replacing `(n₁, n₂)` by their average
  never lowers profit (`profitSym_le_avg`).
- On the diagonal, at the root `k = n*` of `4k²σ² + 6ks² = Ns²`,
  `s²[(N − 2k)² k (nσ² + s²) − (N − 2n)² n (kσ² + s²)] = 4(k − n)²(kσ² + s²)(4k²σ² + 4ks² − ns²)`,
  and the last factor is positive for `2n ≤ N` (`sq_mul_info_le`).

So `profitSym(n₁, n₂) ≤ profitSym(n*, n*)` for all `n₁, n₂ ≥ 0` with `n₁ + n₂ ≤ N`
(`profitSym_le_nStar`). The paper's FOC display (proof of A.2) is correct.

### 8. Proposition A.4's bound needs no condition on `N` (remark)

The proof bounds the first addend of the regret by `2s√N/√π` using `2n*σ²/s² > (σ/s)√N/2`, which
holds iff `N > 4s²/σ²`; the proposition and Eq. (14) state `≤ 3s√N/√π` without that condition.
For `N ≤ 4s²/σ²`, the regret is at most the no-test regret `Nσ/√π` (Proposition A.2), and
`Nσ ≤ 2s√N ≤ 3s√N`. `regret_nStar_le` proves the bound for every `N > 0`.

### 9. Nits

- Eq. (16) and display (51) write `z_{(1−α)/2}` for `z_{1−α/2}`; Eq. (16) has an unbalanced
  parenthesis; display (51) writes `δ` for `d`.
- The FPC chain's last step is `≥`, not `>`, at `N = 2` (`N/2 ≤ N − 1`).
- Eq. (2) uses `z_β` with `β` the type II error ("probability `1 − β`"); Section 5.1 sets
  "`β = 0.8`", the power. The numbers use `z_{0.8} = 0.84`.
- Section 3 (end) and Appendix E.1 write `s = μ(1 − μ)` for the Bernoulli approximation; the
  computations use `s = √(μ(1 − μ))`.
- Section 5.1 says the sample size "grows linearly with the response noise `s`" (Figure 4b), while
  the introduction says sub-linearly; `n*` is increasing in `s` and bounded by `N/6`.

## Checked and correct (not formalized)

- The website example (Section 5.1, Table 1): `n* = 2,284`, 3,106 test and 66,430 roll
  conversions, `n_HT = 18,468`, `n_FPC = 13,487`, error rates 3.6%, 4.2%, 10.0% (with the doubled
  formula of finding 2), and `d` at the 25.1% quantile of `|m₁ − m₂|` (Python).
- Identities (21) and (22) (Gaussian integrals of `Φ`); the arctan identity in the proof of
  Corollary A.3 (checked by quadrature).
- The relative-regret closed form in the proof of Corollary A.5 agrees with `regret/E[Π | PI]`
  numerically.
- Proposition C.1 is a stationary point; it is the global maximum because the objective
  `(N − n₁ − n₂)√(h₁(n₁) + h₂(n₂))` is log-concave (each `h_j` is concave), so an interior
  stationary point is the unique maximizer (by hand; grid check in Python). The formulas are
  the constrained optimum only when `N` exceeds item 3's threshold; below it the optimum has
  `n₁ = 0` and a different `n₂`, which the text says but the proposition's item 1 does not.

## Not formalized

- Corollary A.3 (needs the bivariate normal orthant probability; Python quadrature).
- Proposition B.1 (Beta-Binomial; exact Python enumeration).
- Corollary A.5 for `μ > 0` (limits of the closed form).
- Integer sample sizes: the paper and the formalization optimize over real `n`.
- The Thompson-sampling comparison (Appendix D; cited `O(√N)` regret of Agrawal and Goyal 2013),
  the empirical applications (Section 5, Appendix E), and the `K > 2` simulations.

## Independent review (2026-12-12)

A separate reviewer re-derived the findings with its own code and confirmed all of them. It adds:

- Corollary A.3: the paper's table (10.0%, 3.6%, 4.2%) already uses the conditional error rate,
  twice the printed formula. Only the formula's label is wrong; the reported numbers are right.
- The website example's `n* = 2,284` needs `s = √(μ(1 − μ)) = 0.46648`. The figure caption's
  rounded `s = 0.466` gives `n* = 2,282`.
- "`d` at the 25.1% quantile" means `P(|m₁ − m₂| < d) = 0.251`, a quantile of the half-normal
  `|m₁ − m₂|`. As a quantile of the signed difference, `d` sits at the 62.6th percentile.
