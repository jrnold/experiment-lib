# Proof check: Schultzberg & Ankargren, "Resampling-free bootstrap inference for quantiles" (arXiv:2202.10992)

Lean: `ExperimentLib/Papers/SchultzbergAnkargren/` (namespace
`ExperimentLib.SchultzbergAnkargren`): `Index.lean`, `Multinomial.lean`, `Intervals.lean`,
`Paper.lean`. Sorry-free; `#print axioms` on all 20 aliases in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.SchultzbergAnkargren.+`
glob in `lakefile.toml`. Python mirror: `tests/test_exact_schultzberg_ankargren.py` (exact
`Fraction` enumeration of small bootstrap draws, plus float sums over the Poisson bootstrap size
for Theorem 1's mixture, Conjecture 1 and Corollary 1; 44 tests pass). Linear: JRN-677.

Source: arXiv v2 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2202.10992/src/paper_draft20220301.tex`, licence CC BY 4.0
(so `formalPapers := .eligible`). Zotero `FC7T25QQ`. The paper numbers one equation (1), one
definition, one theorem, one corollary, one conjecture and three algorithms.

## Summary

**The binomial law is an approximation, not an exact result.** The paper states it as
Conjecture 1: the Kolmogorov–Smirnov distance between the index distribution and `Bin(N + 1, q)`
tends to zero. It gives Monte Carlo support only and says so ("we leave for future research").
The triage entry for this paper ("exactly binomial") overstates it. The exact law is Theorem 1,
which the paper calls intractable. I prove a closed form for its conditional terms that the paper
does not give: given the bootstrap size `S = n` and the 0-indexed target position `k`,

`P(ψ < i | S = n) = P(Bin(n, i/N) > k)`  (`multinomial_index_cdf`),

which makes the exact index CDF a Poisson mixture of binomial tails in the success probability
`i/N`. This conditional law is also the exact result for the multinomial (fixed-size) bootstrap,
the case `n = N`; the paper states no separate multinomial result. The paper has no
clustered-data result.

The exact layer is right once its typos are fixed. Rank `i` is the bootstrap quantile iff
`X_{<i} ≤ k`, `Pᵢ > 0` and `X_{>i} ≤ n - k - 1` (`bootIdx_eq_iff_three`), with no assumption on
the data, and Algorithm 3 with the exact index law is exact for the difference in quantiles
because the two groups' indices are independent (`two_sample_index_indep`).

I found one moderate error, four minor errors and several nits:

1. **Corollary 1 is misstated (moderate).** The printed `i_U` is 1 for any proper index law (weights summing to 1; the paper's Theorem 1 pmf is defective when Definition 1 picks an invalid order statistic, and then `i_U` can exceed 1), and the conclusion
   "coverage ≤ 1 − α" does not follow from the proof, which shows only that the analytic interval
   contains the bootstrap percentile interval. The coverage of the corrected interval falls on
   both sides of `1 − α`.
2. **Theorem 1's second line has `q(n − 1) − r` for `q(n + 1) − r` (minor).** The proof is right.
3. **Eq. (1) prints `(1 − q)ⁱ` for `(1 − q)^{N−i}` (minor).**
4. **The binomial-index interval does not "coincide exactly" with the AOS-CI (minor),** and its
   coverage is not bounded by `1 − α` in either direction.
5. **Definition 1 can select order statistic 0 (minor).** At `N = 100`, `q = 0.01`, a point in
   the paper's own simulation grid, this happens in about 3.5% of Poisson bootstrap samples.

Conjecture 1 itself is plausible: numerically the distance shrinks like `N^{-1/2}`. I did not
prove it.

## Setting as formalized

- Ranks are 0-indexed (`0, …, N − 1`); the paper's are `1, …, N`. A bootstrap draw is a
  multiplicity vector `p : ℕ → ℕ`. With the original sample sorted once, the sorted bootstrap
  sample of ranks is `bootList p N` (rank `j` repeated `p j` times, in order), and the bootstrap
  sample of values is `(bootList p N).map y`. `bootIdx p N k` is the rank of its `k`-th entry
  (0-indexed), or `N` past the end. `bootList_sorted` and `bootList_map_sorted` show the list is
  sorted, so its `k`-th entry is the `k`-th order statistic; `boot_quantile_eq` shows that entry
  is `y (bootIdx p N k)`. Ties in `y` do no harm.
- `cum p i = X_{<i}` and `xgt p N i = X_{>i}`. Definition 1's target is the 1-indexed position
  `k' = k + 1`; the three cases of Theorem 1 (`q(n+1)` an integer, rounded up, rounded down) are
  `bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up` and `bootIdx_eq_iff_round_down`, with the bounds written over `ℚ` as in
  the paper and `r = Int.fract (q(n+1))`.
- Conditional on `S = n` the Poisson multiplicities are multinomial with equal cell
  probabilities. I model this as `n` uniform draws `f : Fin n → Fin N` (all `Nⁿ` equally likely),
  with `counts f` the multiplicities, and state probabilities as counts out of `Nⁿ`.
  `poisson_factor` proves `∏ⱼ Poi(1)(pⱼ) = Poi(N)(n) · multinomial(n; p) / Nⁿ` (Mathlib's
  `poissonMeasure`), the identity behind the mixture over `n`. I did not formalize the
  unconditional sum over `n`.
- Eq. (1) is proved in a discrete model: `N` draws uniform on `M` values, and the population
  quantile strictly between values `a − 1` and `a`, so `q = a/M` and no observation ties the
  quantile. This stands in for the paper's continuous `F`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | AOS-CI coverage `∑ C(N,i) qⁱ (1−q)ⁱ` | exponent typo (finding 3) | `aos_count`; `aos_printed_wrong` |
| Definition 1 | stochastic-rounding quantile `Y_(g[q,N])` | undefined for small `n` (finding 5) | `small_sample_floor_rank_eq_zero` |
| Algorithm 1, §4 | bootstrap quantile is an original order statistic | correct | `boot_quantile_eq`, `bootList_map_sorted` |
| Theorem 1 | pmf of the index `ψ` | typo in the statement, proof correct (finding 2); conditional closed form added | `bootIdx_eq_iff_three`, `bootIdx_lt_iff`, `thm1_case_*`, `multinomial_index_cdf`, `poisson_factor`; `printed_round_up_bound_counterexample` |
| Corollary 1 | `(Y_(i_L), Y_(i_U))` has coverage `≤ 1 − α` | misstated (finding 1) | `isLeast_printed_iU`, `iL_le_Q_and_Q_le_iL_succ`; coverage numerical |
| Conjecture 1 | KS distance to `Bin(N+1, q)` → 0 | not formalized; approximation, not exact | `poisson_N1_ne` |
| §4.2 text | binomial-index CI "coincides exactly" with AOS-CI | false (finding 4) | `binom_index_ne_aos`, `binom_index_cover_above`, `binom_index_cover_below` |
| Algorithm 2 | resampling two-sample bootstrap | definition; typo | none |
| Algorithm 3 | resampling-free two-sample bootstrap | exact with the exact law (independence) | `two_sample_index_indep` |
| §5.1, §5.2 | Monte Carlo coverage, timing | empirical | none |

## Findings

### 1. Corollary 1 is misstated (moderate)

The corollary defines `i_L = max{i : P(ψ ≤ i) ≤ α/2}` and `i_U = min{i : P(ψ ≥ i) ≥ 1 − α/2}`
and concludes that `(Y_(i_L), Y_(i_U))` "has coverage ≤ 1 − α". Three things are wrong.

- `P(ψ ≥ i)` decreases in `i` and `P(ψ ≥ 1) = 1`, so for a proper index law the printed `i_U` is 1
  (`isLeast_printed_iU`), and the proof's `C^U ≤ Y_(i_U)` would put the bootstrap upper limit at the
  sample minimum. The intended definition is `i_U = min{i : P(ψ ≤ i) ≥ 1 − α/2}`.
- The proof shows only containment, `C^L ≥ Y_(i_L)` and `C^U ≤ Y_(i_U)`. With the corrected
  `i_U` and the bootstrap's percentiles taken as lower quantiles of the index law (B → ∞),
  `C^U = Y_(i_U)` and `C^L = Y_(Q)` with `i_L ≤ Q ≤ i_L + 1` when every index has positive
  probability (`iL_le_Q_and_Q_le_iL_succ`). Containment says nothing about coverage of the population quantile.
- The coverage is not bounded by `1 − α` in either direction. For continuous `F` it is
  distribution-free, `P(i_L ≤ Bin(N, q) ≤ i_U − 1)` (Eq. (1) corrected). Under the exact Poisson
  index law with `α = 0.05`: `N = 20`, `q = 1/2` gives `(i_L, i_U) = (5, 15)` and coverage 0.973;
  `N = 41`, `q = 0.9` gives `(32, 40)` and coverage 0.920. Verified numerically only
  (`test_corollary1_exact_index_coverage_both_sides`, float sums over the Poisson size, with the
  CDF at least `10⁻⁴` from each threshold). The binomial-index analogue is proved exactly in Lean
  (finding 4).

The paper's later use of the corollary, that the one-sample bootstrap interval is close to an
order-statistic interval, survives.

### 2. Theorem 1's second line has `q(n − 1) − r` (minor)

In the rounding-up term the statement prints `X_{<i} ≤ q(n − 1) − r`; the proof has
`q(n + 1) − r`, which is right. Counterexample (`printed_round_up_bound_counterexample`): `q = 1/2`,
`N = 2`, multiplicities `p = (1, 1)`, so `n = 2`, `q(n + 1) = 3/2`, `r = 1/2` and rounding up
targets position 2. Rank 2 is the bootstrap quantile, but `X_{<2} = 1 > q(n − 1) − r = 0`. Given
`S = 2`, the printed rounding-up term for rank 2 is 1/4 where the true value is 3/4
(`test_theorem1_printed_typo_changes_probability`).

With `q(n + 1) − r`, all three printed cases are exact (`bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up`,
`bootIdx_eq_iff_round_down`), with no assumption on the data. Two smaller points: `r` depends on `n` but
is pulled outside the sums (nit), and `Pᵢ > 0` is implied by the other two conditions (remark).
The printed pmf sums to `1 − P(no valid order statistic)`, not 1 (finding 5).

The closed form `P(ψ < i | S = n) = P(Bin(n, i/N) > k)` (`multinomial_index_cdf`) follows from
`ψₖ < i ⟺ k < X_{<i}` (`bootIdx_lt_iff`) and the count `#{f | #{t | f t < a} = m} = C(n,m) aᵐ
(N − a)^{n−m}` (`card_count_lt`). It is not in the paper. With `poisson_factor` it gives the exact
CDF `H_N(i) = ∑ₙ Poi(N)(n) ∑_{k'} P(K' = k' | n) P(Bin(n, i/N) ≥ k')`, which the Python mirror
checks against brute-force enumeration of Poisson draws (`test_theorem1_poisson_brute_force`).

### 3. Eq. (1) prints `(1 − q)ⁱ` (minor)

The display is `∑_{i=r}^{s−1} C(N,i) qⁱ (1 − q)ⁱ`; the exponent should be `N − i`. In the discrete
model `aos_count` proves `#{Y_(r) < ξ < Y_(s)} = ∑_{r ≤ i < s} C(N,i) aⁱ (M − a)^{N−i}`.
`aos_printed_wrong`: with `N = 3`, `q = 1/3`, `r = 1`, `s = 2`, 12 of the 27 samples cover, so the
probability is `4/9`; the printed sum is `2/3`.

### 4. The binomial-index interval does not coincide with the AOS-CI (minor)

After Conjecture 1 the paper says that with the binomial approximation the interval of
Corollary 1 "coincides exactly with the AOS-CI using α/2 in each tail", so that "the coverage for
the one-sample CI is exactly bounded by construction". Both claims are false. `Bin(N + 1, q)`
describes the index and `Bin(N, q)` the count below the quantile; they differ by a
`Bernoulli(q)`, so the cutoffs differ by up to one.

- `binom_index_ne_aos`: `N = 10`, `q = 1/2`, `α = 1/10`. The index interval is `(Y_(2), Y_(8))`;
  the equal-tailed AOS-CI is `(Y_(2), Y_(9))`.
- `binom_index_cover_above`: `N = 20`, `q = 1/2`, `α = 1/20` gives `(5, 15)` and coverage
  `127585/131072 ≈ 0.973`.
- `binom_index_cover_below`: `N = 58`, `q = 1/4`, `α = 1/20` gives `(8, 21)` and coverage about
  0.9495 < 0.95.

All three are exact rational computations in Lean.

### 5. Definition 1 can select a nonexistent order statistic (minor)

`g[q, n]` rounds `q(n + 1)` down to 0 when `q(n + 1) < 1`, and up to `n + 1` when
`q(n + 1) > n`. In a bootstrap sample of size `n` this happens with positive probability. With
`q = 1/100` and `n = 50`, rounding down (probability 49/100) gives index 0 (`small_sample_floor_rank_eq_zero`).
Under the Poisson bootstrap with `N = 100`, `q = 0.01`, the mass with no valid order statistic is
about 0.035 (`test_def1_undefined_mass_q001_N100`), so Theorem 1's pmf sums to about 0.965 there.
`N = 100`, `q = 0.01` is in the grid of the paper's Figure 4. Algorithm 3's `Bin(Nₓ + 1, q)` can
likewise draw index 0 or `Nₓ + 1`, with probability `(1 − q)^{Nₓ+1} + q^{Nₓ+1}`, negligible at
the paper's `Nₓ = 10⁵`. The Lean results assume `1 ≤ k' ≤ n`.

### 6. Conjecture 1 is an approximation (remark)

The binomial law is not exact for any `N`. With `N = 1` and `q = 1/2` a valid order statistic
exists iff `S ≥ 1`, so `H₁(1) = 1 − e⁻¹ ≈ 0.632`, while `G₁(1) = P(Bin(2, 1/2) ≤ 1) = 3/4` (normalizing `H₁` to a proper CDF gives 1, which differs from `3/4` as well)
(`poisson_N1_ne`; the reduction to `P(S ≥ 1)` is by hand and in the Python mirror). Numerically,
using the exact mixture form, the KS distance is

| `q` | `N = 100` | `N = 1000` | `N = 5000` |
|---|---|---|---|
| 0.01 | 0.137 | 0.048 | 0.019 |
| 0.1 | 0.040 | 0.0115 | 0.0051 |
| 0.5 | 0.0012 | 0.00012 | 0.00002 |

so `KS · √N` is roughly constant for `q ≠ 1/2`, and the distance falls faster at the median. I
suspect the conjecture is true with rate `O((N q (1 − q))^{−1/2})`: `ψ ≤ i` iff
`X_{≤i} ≥ K'`, and `X_{≤i} − qS` has mean `i − qN` and variance `N q (1 − q)` at `i ≈ qN`, the
same to first order as `Bin(N + 1, q)`. I have not proved it.

### 7. Notational slips (nit)

Algorithm 2 step 2 has `y_{c,j}` for `y_{t,j}`; Algorithm 3 step 2 has `y_{c,(N_t)}` for
`y_{t,(N_t)}`; Corollary 1's proof writes `C^U_{ψ,α/2}` for `C^U_{ψ,1−α/2}`; Table 1's caption
lists "0.25, and, 0.25" for 0.5; §5.2 cites an undefined `sec:MC-coverage`.

### 8. Algorithm 3 is exact with the exact index law (none)

The paper says exact two-sample results follow by replacing the binomial with `p(ψ = i)`. This
is right: the control and treatment multiplicities are independent, so the joint law of
`(ψ_c, ψ_t)` is the product of the marginals (`two_sample_index_indep`), and the bootstrap
difference in quantiles is `y_t(ψ_t) − y_c(ψ_c)` (`boot_quantile_eq`). The approximation enters
only through Conjecture 1. The complexity count `O(max(B, N log N))` is right but not formalized.

## Not formalized

- Conjecture 1 (an asymptotic statement with no proof in the paper). `poisson_N1_ne` shows the
  binomial law is not exact.
- The unconditional sum over `n` in Theorem 1. Its conditional terms (`multinomial_index_cdf`)
  and the Poisson factorization (`poisson_factor`) are proved; the law of total probability over
  `S` is not.
- The coverage claim of Corollary 1 under the exact Poisson index law: checked numerically. The
  binomial-index analogue is proved.
- Algorithm 2, the Monte Carlo study (§5.1), the timing study (§5.2) and the complexity counts.
