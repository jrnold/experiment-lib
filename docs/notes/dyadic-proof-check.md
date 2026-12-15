# Proof check: outcomes on pairs of users (arXiv:2402.12653 and arXiv:2505.20780)

**Date:** 2026-12-03 (JRN-594, Lean milestone M29)

**Sources.**

- arXiv:2402.12653, "Unbiased estimation for total treatment effect under interference using
  aggregated dyadic data" (v1, the only version). Below: **paper A**.
- arXiv:2505.20780, "Causal inference with dyadic data in randomized experiments" (v1 and v2).
  Below: **paper B**. Numbering follows v2 unless v1 is named.

**What was read.**

- Paper A in full: Sections 1 to 5 and Appendix A (proofs of Propositions 3.1 to 3.6).
- Paper B, v2, in full: Sections 1 to 7. The v2 source bundle on arXiv has no supplement.
- Paper B, v1, Sections 2 to 7 and its appendix, which is v1's supplement: cluster randomization
  (S.1), all proofs (S.2), extra simulations (S.3).
- **Not read:** v2's revised supplement. v2 cites its Section C, and it is not in the arXiv source.
  Where this note says "the papers do not state X", it means these texts.

**Method.**

- Every claim in the table was derived by hand, checked by exact enumeration, and then proved in
  Lean.
- **Lean (M29).** Paper-independent: `lean/ClusterSel/Dyadic.lean` (pair outcomes, estimators,
  expectations, the identity, partial enrollment), `DyadicWeights.lean` (which unit-level weights
  are unbiased, for any design), `DyadicVariance.lean` (exact variance and plug-in estimators).
  Paper-specific: `DengLiDyadic.lean` (paper A) and `LiMiaoDyadic.lean` (paper B). Vacuity
  witnesses: `Core/Dyadic/Witness.lean`. The namespace is `ClusterSel.Dyadic` (witnesses:
  `ClusterSel.Witness.Dyadic`). No `sorry`; `#print axioms` on every theorem and lemma of the six
  files gives only `propext`, `Classical.choice` and `Quot.sound`.
- **Numerical checks.** `tests/test_exact_dyadic.py` (132 tests, all in `fractions.Fraction`).
  Designs are probability tables over all assignments of 2 to 6 units.

**Setup.** `Y_ij(z_i, z_j)` is the interaction from `i` to `j`, for `i ≠ j`. Per unit,
`τ = (1/n) ∑_{i≠j} (Y_ij(1,1) − Y_ij(0,0))`. One pair has a sender effect
`β_ij = Y_ij(1,0) − Y_ij(0,0)`, a receiver effect `γ_ij = Y_ij(0,1) − Y_ij(0,0)` and an interaction
`ζ_ij`, and `B, G, I` are their sums over ordered pairs divided by `n`, so `τ = B + G + I`. Paper
A's linear model is this setup and nothing more (`exists_linPair`). Its `p` and `π` (enrollment and
treatment given enrollment) are `e` and `π` here.

## Summary

Status **True** means true as printed. "Theirs" means the papers state it, "ours" that I did not
find it in the texts listed above.

| Claim | Origin | Status | Lean |
|---|---|---|---|
| A, Props. 3.1 and 3.2: means of the received and sent contrasts | theirs | **True** | `E_recvHT_bdc`, `E_sentHT_bdc`; any `p_i`: `E_recvHT`, `E_sentHT` |
| A, Theorem 3.1: `E[sum] = B + G + 2πI`, unbiased at `π = 1/2` | theirs | **True** | `E_sumHT_bdc`, `E_sumHT_bdc_half`; any `p_i`: `E_sumHT` |
| The received and sent contrasts are the ADE and AIE of the received metric, and the sum is `f′(p)` with `f` quadratic | ours | **True** | `E_recvHT_eq_ade`, `E_sentHT_eq_aie`, `bernPoly_mean_recv`, `E_sumHT_eq_deriv` |
| A, §3.3: with self-pairs the sum's bias at `1/2` is the mean self effect | theirs | **True** | `dl_selfPair_bias_half`; any `π`: `dl_selfPair_bias` |
| A, §3.3: even with self-pairs the sum improves on the received contrast | theirs | **False** | `selfPair_counterexample` |
| A, Props. 3.3 and 3.4, Theorem 3.2: bias `−(1 − 2eπ) I` | theirs | **True** for independent enrollment | `E_enrollRecv_userEnroll`, `E_enrollSent_userEnroll`, `E_enrollSum_sub_tauP_userEnroll`, `E_enrollSum_userEnroll`; any enrollment design: `E_enrollSum` |
| A, display after Theorem 3.2: difference of the two biases | theirs | **Wrong sign** | `remark_difference_sign` |
| A, after Theorem 3.2: the sum's absolute bias is smaller than the received contrast's | theirs | **False** | `remarkPair_enrollSum_biased`; exact condition `abs_bias_sum_le_iff`; sufficient `abs_bias_sum_le_of_same_sign` |
| A, Theorem 3.3: the printed bias against the printed expectation | theirs | **Contradict each other** unless `π = 1/2`, `σ̄ = 0` or `I = 0` | `statedExpCluster_sub_eq_statedBias_iff` |
| A, Theorem 3.3 and Props. 3.5, 3.6: expectation with `σ̄` | theirs | **False** in general; right with the interaction's within-cluster share | `E_enrollSum_sub_tauP_unitDesign`, `E_enrollSum_eq_statedExpCluster_share`, `E_enrollSum_eq_statedExpCluster_iff`, `statedBiasCluster_counterexample`, `path_counterexample` |
| A, after Theorem 3.3: enrolling clusters lowers the absolute bias | theirs | **False** in general; true for `π ≤ 1/2` and interactions of one sign | `cluster_enrollment_counterexample`, `cluster_enrollment_abs_bias_le`, `cluster_enrollment_gain` |
| B, Theorem 1(i): received-only and sent-only contrasts are never unbiased for all outcomes | theirs | **True** for independent assignment, `n ≥ 2`. One exception among all designs: everyone or no one is treated | `not_exists_recvHT_sentHT_unbiased`, `recvHT_exists_weights_iff`, `recvHT_sentHT_unbiased_oneArm` |
| B, Theorem 1(ii): the contrast on received + sent is unbiased for all outcomes iff `p_i = a_i = b_i = 1/2` | theirs | **True** for independent assignment and `n ≥ 3`. **False** at `n = 2` and for dependent designs | `sumHT_unbiased_iff_half`; `sumHT_unbiased_iff_two`, `exists_sumHT_unbiased_two_ne_half`; `sumHT_unbiased_iff_fails_crUnits`, `sumHT_unbiased_iff_of_mixed` |
| B, Theorem 2(i): the pair HT estimator is unbiased | theirs | **True** for Bernoulli (any `p_i`) and complete randomization (at least two units per arm), and for any design with positive pair probabilities | `E_pairHTb_eq_tauP`, `E_pairHT_crUnits_eq_tauP`, `E_pairHT` |
| B, Section 7: the estimator with unit outcomes `Y_ii(z_i)` is unbiased | theirs (stated without proof) | **True** | `lm_mixHT` |
| Partial enrollment does not bias the pair estimator: enrolled pairs alone, weighted by their pair enrollment probability, are unbiased for the population's `τ` | ours | **True** for any enrollment design that enrolls every pair with positive probability | `E_pairEnroll` |
| Received + sent − `(2p − 1) Î` is the pair HT estimator on every assignment | ours | **True**, for any `p_i` with the coefficient `p_i + p_j − 1` | `sumHT_sub_interHT_common`, `sumHT_sub_interHT_eq_pairHT` |
| B, eq. (6): variance of the pair HT estimator | theirs | **True** for any `p_i` (last product inside the sum over `k`) | `lm_variance`; decomposition `var_pairHTb_hoeffding` (ours) |
| B, Theorem 2(ii): `τ̂_HT − τ = O_p(r_n)` | theirs | **True** for `τ̂_HT` under Bernoulli assignment, with `Var ≤ 32K² r_n²`; Hájek and complete randomization not checked in Lean (the Hájek proof has a slip, finding 8.2) | `lm_var_le`, `lm_var_le_rateSq`, `Pr_pairHTb_dev_ge_le_rateSq` |
| B, Theorem 3: rate `(max_b d₂(b)/n)^{1/2}` when `p_i` is bounded away from 0 and 1 | theirs | **True** for `τ̂_HT` under Bernoulli assignment, `Var ≤ (32K²/c²) max_b d₂(b)/n` | `var_pairHTb_le_sqDeg`, `Pr_pairHTb_dev_ge_le_sqDeg` |
| B, Theorem 4: CLT for `τ̂_HT` under Assumption 4 | theirs | **True** for Bernoulli assignment | `pairHTb_clt`, `pairHTb_clt_of_cube_rate` |
| B, Theorem 5: bias of `σ̂²` | theirs: asymptotic in the text, asserted exactly in v1's proof | **True**, and exact at every `n` | `E_varHat_sub_var_eq`, `bias_varHat` |
| B, Theorem 5: `max_b (n/d₂(b)) (σ̂² − σ² − bias) = o_p(1)` | theirs | **False** at the printed scale; true at `n/max_b d₂(b)` given the paper's variance bound | `Pr_varHat_dev_ge_le`, `tendsto_Pr_varHat_dev_ge`; counterexample in Python |
| B, Theorem 6: `σ̂²(Δ)` is conservative | theirs: asymptotic in the text, in expectation in v1's proof | **True in expectation at every `n`**, with a weaker condition on `Δ` (ours) | `var_pairHTb_le_E_varHatAdj`, `varHatAdj_conservative`, `varHatAdj_zero_conservative` |
| B, Theorem 6: `Pr(σ̂²(Δ) ≥ σ²) → 1` | theirs | **False** (limit `0.386` on the complete graph); what the proof gives is `Pr(s_n(σ̂²(Δ) − σ²) ≤ −ε) → 0` | `Pr_varHatAdj_le_var_sub_le`, `tendsto_Pr_varHatAdj_le_var_sub`; counterexample in Python |
| B, v1 supplement, proof of Theorem 6: lower bound `n⁻² ∑ T_ij²` | theirs | **False**, half of it is right; conservativeness in expectation stands | `supplement_lower_bound_counterexample`, `varHatAdj_excess_ge` |
| B, Section 4: `σ̂²` is not guaranteed to be conservative | theirs | **True**, with a case where `E σ̂² = 0` | `varHat_anticonservative_witness`, `varHat_negative_witness` |
| B, Section 4: `E d̂_∞ ≥ max_z d_∞(z)` | theirs | **True**, and at least the sum of a unit's two degrees | `lm_dHat_ge` |

## 1. Means of the contrasts

With weights `1/p_i` and `−1/(1 − p_i)` each pair `(i, j)` contributes to the received contrast
through the receiver's coin only, so its mean is the receiver's direct effect with the sender
treated with probability `p_i`: `γ_ij + p_i ζ_ij`. The sent contrast gives `β_ij + p_j ζ_ij`. The
sum is

```
E[received + sent] = τ + (1/n) ∑_{i≠j} (p_i + p_j − 1) ζ_ij,
```

which is `τ + (2p − 1) I` at a common `p`. Paper A has the common-`p` case.

**Through M22 (arXiv:2104.03802).** Let `f(t)` be the mean of what users receive when everyone is
treated independently with probability `t`. It is `f(0) + t(B + G) + t² I` (`bernPoly_mean_recv`),
and M22 says `ADE + AIE = f′(t)`. The received contrast is the HT estimator of the ADE. The sent
contrast is an HT estimator of the AIE in which each contact's outcome is cut down to the part that
comes from the sender: the rest of a contact's receipts does not depend on the sender's coin. So the
sum targets `f′(p) = τ + (2p − 1) I`, and at `p = 1/2` the slope of a quadratic at the midpoint is
its secant slope `f(1) − f(0) = τ`.

**Self-pairs.** If users also have an outcome of their own, `s_i(z_i)`, it enters both contrasts. At
`π = 1/2` the sum's bias is the mean self effect, as paper A says. It adds that the sum still
improves on the received contrast and leaves the proof to the reader. With no pair outcomes and
`s_i(z) = z`, the received contrast has bias 0 and the sum has bias 1.

## 2. Partial enrollment

Let `V` be any enrollment design with `P(V_i = 1) = e`, and let enrolled users be treated by
independent `π` coins. Given that the receiver is enrolled, the sender is treated with probability
`π P(V_i = V_j = 1)/e`, whichever arm the receiver is in. So

```
E[sum] − τ = −(1/n) ∑_{i≠j} (1 − 2π P(V_i = V_j = 1)/e) ζ_ij          (E_enrollSum, ours).
```

The design matters only through the pair enrollment probabilities. Independent users give `e²` and
paper A's `−(1 − 2eπ) I`. The paper enrolls "a proportion" of users; if that means a fixed number
`n₁`, replace `e` by `(n₁ − 1)/(n − 1)` in the formula.

**The remark after Theorem 3.2.** Write `r = eπ`. The received contrast has bias `−(B + (1 − r) I)`
and the sum has bias `−(1 − 2r) I`. The received bias minus the sum's bias is `−(B + r I)`, and the
paper prints `+(B + r I)`. It concludes that the sum's absolute bias is always smaller.

- *Counterexample.* `β = −0.95`, `γ = 1`, `ζ = 1` on both ordered pairs of two users, `e = 0.1`,
  `π = 0.5`. The received contrast is unbiased and the sum has bias `−0.9`, for `τ = 1.05`.
- *Exact condition.* `|bias sum| ≤ |bias received|` iff `(B + r I)(B + (2 − 3r) I) ≥ 0`.
- *Sufficient condition.* The sender effects and the interaction have the same sign in total
  (`B I ≥ 0`) and `eπ ≤ 2/3`. The threshold is sharp: with `B = 0`, `I ≠ 0` and `eπ > 2/3` the sum
  is strictly worse.

The paper's simulations draw all effects from distributions on the nonnegative numbers, and the ones
with partial enrollment have `eπ ≤ 1/2`, so they satisfy the sufficient condition.

**The pair estimator does not have this bias** (`E_pairEnroll`, ours). A pair with both endpoints
enrolled is treated together with probability `π²` and in control together with probability
`(1 − π)²`, whatever the enrollment design. Weight enrolled pairs by `1/(P(V_i = V_j = 1) π²)` and
`−1/(P(V_i = V_j = 1)(1 − π)²)` and the mean is the whole population's `τ`.

## 3. Enrolling whole clusters (paper A, Theorem 3.3)

Clusters are enrolled independently with probability `e`, and users inside them are treated with
probability `π`. Two users of one cluster are both enrolled with probability `e`, two users of
different clusters with probability `e²`. With `I_in` the part of `I` from pairs inside clusters,
the formula of Section 2 gives

```
E[sum] − τ = −(1 − 2π) I_in − (1 − 2eπ)(I − I_in)                     (E_enrollSum_sub_tauP_unitDesign).
```

Pairs inside a cluster behave as in a full-population experiment, pairs across clusters as in
Theorem 3.2. The paper prints two formulas:

```
expectation:  E[sum] = B + G + 2π(σ̄ + (1 − σ̄) e) I
bias:         −(1 − 2eπ)(1 − σ̄) I
```

1. **They contradict each other.** The expectation implies the bias `−(1 − 2π(σ̄ + (1 − σ̄) e)) I`.
   The difference between the two is `(2π − 1) σ̄ I`, so they agree iff `π = 1/2`, `σ̄ = 0` or
   `I = 0`. (The left side of the bias display also names the sent contrast instead of the sum.)
2. **`σ̄` is the wrong share.** The expectation is right with `I_in/I`, the share of the
   *interaction* inside clusters. `σ̄` is the average over users of the share of their *contacts*
   inside clusters. For `e < 1` the printed expectation holds iff `σ̄ I = I_in`.

**Counterexample.** Four users in two clusters of two,
`Y_ij = 1 + z_i + z_j + z_i z_j·1(same cluster)`, `π = 1/2`, `e = 1/5`. The true bias is 0: all of
the interaction is inside clusters. Both of the paper's formulas give `−8/15 ≈ −0.533`, with
`σ̄ = 1/3`.

*The definition of `σ̄`.* The paper says "the proportion of each user's friends within the same
cluster relative to their total number of friends", and the graph's edges are the pairs with an
outcome (`z_ij = 0` if `(i, j) ∉ E`). In an example with interactions only inside clusters and
nothing else, one could say that only pairs inside clusters are friends; then `σ̄ = 1` and the
formula is right. The main effects above rule that out: every ordered pair has a nonzero outcome in
all four cells, so all three other users are friends and `σ̄ = 1/3`. The displayed formula for `σ̄`
counts all cluster-mates of `i` in the numerator, friends or not and possibly `i` itself. Counting
`i` gives `σ̄ = 2/3` and a printed bias of `−4/15`. No value but 1 gives the right answer.

**Equal effects are not enough.** If every contact has the same interaction, `I_in/I` is the share
of contacts inside clusters pooled over users, and `σ̄` averages the users' shares. They agree when
all users have the same number of contacts (`sigmaBar_mul_inter_of_regular`). On the path
`0 − 1 − 2 − 3` cut in the middle `σ̄ = 3/4`, the pooled share is `2/3`, the bias at `π = 1/2`,
`e = 1/5` is `−2/5` and the printed one is `−3/10`.

**The printed proof is of something else.** The last lines of the proofs of Propositions 3.5 and 3.6
have a main-effect term `β_ij σ̄` (or `γ_ij σ̄`) and `σ̄ + (1 − σ̄) eπ` as the factor on `ζ_ij`.
Those are the means when whole clusters are *treated* together, and they differ from the
propositions.

**Does enrolling clusters help?** It moves the mean by `2π(1 − e) I_in` (`cluster_enrollment_gain`),
not by the paper's `σ̄(1 − 2eπ) I`. If `π ≤ 1/2` and the interactions inside and across clusters
have the same sign, the absolute bias goes down. With interaction `1` inside clusters and `−1/2`
across, `I = 0`: enrolling users is unbiased, and enrolling clusters has bias `4/5` (`π = 1/2`,
`e = 1/5`).

## 4. The identity between the two estimators (ours)

Each ordered pair enters `received + sent` with the sum of its endpoints' weights, and enters the HT
interaction estimate with `±1/P(cell)`. Subtract the interaction estimate with the coefficient
`p_i + p_j − 1` and collect the four cells:

| Cell | Weight left on `Y_ij` |
|---|---|
| both treated | `1/(p_i p_j)` |
| sender treated only | `0` |
| receiver treated only | `0` |
| both in control | `−1/((1 − p_i)(1 − p_j))` |

That is the pair HT estimator, on every assignment. At a common `p` it reads
`received + sent − (2p − 1) Î = (T→T/p² − C→C/(1 − p)²)/n`. Neither paper states it. Paper B
presents the pair estimator as an alternative to the unit-level one, and the identity says that the
difference between them is the estimated interaction bias.

## 5. Unit-level weights (paper B, Theorem 1)

The contrast on received + sent with weights `1/a_i` and `−1/b_i` has an expectation that is linear
in the pair outcomes. Matching the coefficient of each `Y_ij(s, t)`, for any design
(`sumHT_unbiased_iff`), it is unbiased for all outcomes iff for all `i ≠ j`

```
P(z_i = z_j = 1)(1/a_i + 1/a_j) = 1        P(z_i = 1, z_j = 0)(1/a_i − 1/b_j) = 0
P(z_i = z_j = 0)(1/b_i + 1/b_j) = 1        P(z_i = 0, z_j = 1)(1/a_j − 1/b_i) = 0.
```

- **Independent assignment, `n ≥ 3`.** The mixed cells force `a_i = b_j` for all `i ≠ j`. With a
  third unit this gives one constant `c`. Then `p_i p_j = (1 − p_i)(1 − p_j)`, so `p_i + p_j = 1`
  for all pairs, so `p_i = 1/2` and `c = 1/2`. This is the paper's iff.
- **Two units.** The solutions are `p₁ + p₂ = 1`, `a₁ = b₂`, `a₂ = b₁`, `1/a₁ + 1/a₂ = 1/(p₁p₂)`.
  For example `p = (0.3, 0.7)` with all weights `0.42`.
- **Dependent designs, `n ≥ 3`, every pair split with positive probability.** Unbiased iff
  `a_i = b_i = c`, `P(z_i = 1) = 1/2` and `P(z_i = z_j = 1) = c/2` for all pairs
  (`sumHT_unbiased_iff_of_mixed`). Under complete randomization of half the units,
  `P(z_i = z_j = 1) = (n − 2)/(4(n − 1))`. So:
  - with `a = b = 1/2` the mean is `τ (n − 2)/(n − 1)`, and the estimator is then the difference in
    means (`contrast_half_eq_dm`), so the paper's version and the one in
    `user-randomization-spillover.md` shrink by the same factor;
  - with `a = b = (n − 2)/(2(n − 1))` it is unbiased for all outcomes.

  The theorem is stated for any design with positive treatment probabilities, so both directions
  fail, and so does the sentence after it ("only under the balanced independent Bernoulli design
  with matching weights").
- **The gap in the printed proof.** v1's supplement lists restrictions that "suffice" and then says
  that their solution is unique. That does not show they are necessary. The same potential outcomes
  enter the received and the sent totals, so the coefficients of one pair have to be merged before
  they are compared, and after merging the two-unit solutions appear.
- **Part (i).** The received-only contrast is unbiased for all outcomes iff no pair is ever split,
  `a_i = p` and `b_i = 1 − p`: the design that treats everyone with probability `p` and no one
  otherwise. That design has positive treatment probabilities. v1's supplement considers it and
  discards it with `a_i = 1`, which should be `a_i = p_i`.

## 6. Variance (paper B, Section 4)

**Exact variance.** With `x_i = z_i − p_i`, `q_i = 1 − p_i`, `S_ij(b) = Y_ij(b,b) + Y_ji(b,b)` and
`T_ij = S_ij(1) − S_ij(0)`, the pair estimator's error is a sum of terms in `x_i` and in `x_i x_j`
(`pairHTb_sub_tauP`). These are orthogonal, so

```
n² Var(τ̂_HT) = ∑_i (∑_{j≠i} (q_i S_ij(1) + p_i S_ij(0)))² / (p_i q_i)
               + ½ ∑_{i≠j} (q_i q_j S_ij(1) − p_i p_j S_ij(0))² / (p_i q_i p_j q_j).
```

This form is ours. It equals the paper's equation (6) (`var_pairHTb`). In (6) the product
`(τ_ij + τ_ji)(τ_ki + τ_ik)` is printed outside the parentheses of the sum over `k`, and it has to
be inside.

**Plug-in estimator.** Taking expectations term by term,

```
E σ̂² − Var(τ̂_HT) = n⁻² ∑_i { ½ ∑_j T_ij² + ∑_{j≠k} T_ij T_ik } = n⁻² ∑_i { (∑_j T_ij)² − ½ ∑_j T_ij² }
```

at every `n` and for any `p_i`. The main text states this as a limit (Theorem 5). v1's supplement
does say, inside the proof, that `E(V̂) = var + bias` holds exactly ("it can be directly derived"),
so the exact statement is the paper's and the proof is ours. The supplement's displays of the
variance and of the bias in that proof drop the factor ½ on `T_ij²`, which the main text has.

**It can be far too small.** Four units on a ring, `p = 1/2`, `S(0) = 0` and
`S_{i,i+1}(1) = (−1)^i`. Every unit's effects cancel, the variance is `1/4`, and `E σ̂² = 0`. When
everyone is treated `σ̂² = −4`, so the interval `τ̂ ± z σ̂` is undefined. The paper says the
estimator is not guaranteed to be conservative, so this is a witness and not a correction.

**Adjusted estimator.** For every `Δ`

```
E σ̂²(Δ) − Var(τ̂_HT) = n⁻² ∑_i { ½ ∑_j T_ij² + Δ ∑_j (S_ij(1)² + S_ij(0)²)
                                  − ∑_{j≠k} (S_ij(1) S_ik(0) + S_ij(0) S_ik(1)) }.
```

Let `d_i(b)` be the number of partners with `S_ij(b) ≠ 0`. Cauchy–Schwarz on the two supports bounds
the last sum by `√(d_i(1) d_i(0)) ∑_j (S_ij(1)² + S_ij(0)²)`. So `Δ² ≥ d_i(1) d_i(0)` for every `i`
is enough (`varHatAdj_conservative`), and the excess is then at least `n⁻² ∑_{i≠j} T_ij²/2`.

- The paper's condition, `Δ` at least every counterfactual degree, implies this one
  (`var_pairHTb_le_E_varHatAdj`). v1's supplement derives the inequality for the expectation under that
  condition at every `n`, so the finite-sample statement is also in the paper's proof. The geometric
  mean of the two counts is ours.
- When control outcomes are zero, as for a new feature, `d_i(0) = 0` and `Δ = 0` is enough
  (`varHatAdj_zero_conservative`). `σ̂²(0)` is not `σ̂²`: in equation (8) the cross terms carry
  `q_i` and `p_i`. The paper's simulation section calls `σ̂²` the estimator "corresponding to
  `Δ = 0`". On the ring above `E σ̂² = 0` and `E σ̂²(0) = 1/2`.
- v1's supplement claims an excess of at least `n⁻² ∑_{i≠j} T_ij²`. On the ring with `S(1) = 1` on
  one pair of opposite edges and `S(0) = 1` on the other, `Δ = 1` is the maximum degree, the claimed
  bound is `1/2` and the excess is `1/4`. The ½ was lost in the bias display above. Theorem 6 is
  unaffected.
- The expectation is all that holds at fixed `n`. A single `σ̂²(Δ)` can be negative when `p` is
  small (checked in Python: the ring with alternating signs, `p = 0.1`, `Δ = 2`, everyone treated).

**The plug-in degree.** Each unit's inverse-probability-weighted degree is unbiased for
`|N_i(1)| + |N_i(0)|` (`E_degHat`), and the mean of a maximum is at least the maximum of the means.
So `E d̂_∞` is at least the largest *sum* of a unit's two degrees (`lm_dHat_ge`), up to twice what
Theorem 6 asks for. That fits the wide intervals the paper reports for `σ̂²(d̂_∞)`.

## 7. What this means for the project

- `user-randomization-spillover.md` says the identity between the corrected sum and the pair
  estimator was not in the parts of the papers it read. After reading all the available text, that
  still holds (v2's supplement excepted).
- That note says enrolling whole clusters shrinks the bias by "roughly the within-cluster share of
  contacts". At `π = 1/2` the bias is `−(1 − e)(I − I_in)`, so the shrinkage is exactly the
  within-cluster share of the *interaction*. Away from `π = 1/2` the pairs inside clusters keep a
  bias of `−(1 − 2π) I_in`. The share of the interaction is not observed. The share of contacts
  pooled over users, not averaged over users, is the proxy that is exact when all contacts have the
  same interaction.
- For an experiment on a fraction of users, the pair estimator on enrolled pairs is the simple fix:
  it is unbiased for every `e` and `π`, at the price of dividing by `e²` for pairs enrolled
  independently. Enrolling clusters divides by `e` instead for the pairs inside them.
- `clustersel.user_spillover` has no standard errors yet. `σ̂²(Δ)` with `Δ` the largest
  `√(d_i(1) d_i(0))` is the estimator with a finite-sample guarantee in expectation. The counts are
  not observed. A known contact graph gives an upper bound, and `d̂_∞` is at least the bound in
  expectation.

## 8. Asymptotics (paper B, Theorems 2(ii) to 6; JRN-670)

**Summary.** I checked the rates, the central limit theorem and the limits in the variance results
against v1's supplement and proved the parts that concern `τ̂_HT` under Bernoulli assignment.
Theorems 2(ii), 3 and 4 hold there, with explicit constants. Theorems 5 and 6 are wrong as printed
in their limits: Theorem 5 normalizes by the wrong degree, and Theorem 6's `Pr(σ̂²(Δ) ≥ σ²) → 1`
fails on the complete graph. The proofs support weaker statements, which I proved in "limit as a
hypothesis" form: Chebyshev at every `n`, then convergence whenever the scaled variance of the
variance estimator tends to zero.

**Lean.** `LiMiaoRate.lean` (Theorems 2(ii) and 3), `LiMiaoCLT.lean` (Theorem 4),
`LiMiaoVarianceLimits.lean` (Theorems 5 and 6), witnesses in `WitnessAsymptotic.lean` and
`WitnessMatching.lean`, all in
`ExperimentLib/Papers/LiMiao/`. **Python:** `tests/test_exact_li_miao_asymptotic.py`
(106 tests, `fractions.Fraction`).

| Result | Status | Lean |
|---|---|---|
| Theorem 2(ii), `τ̂_HT`, Bernoulli | True, `Var ≤ 32K² r_n²` | `lm_var_le_rateSq`, `Pr_pairHTb_dev_ge_le_rateSq` |
| Theorem 2(ii), Hájek; complete randomization | Not formalized; proof slip (8.2) | none |
| Theorem 3, `τ̂_HT`, Bernoulli | True, `Var ≤ (32K²/c²) max_b d₂(b)/n` | `var_pairHTb_le_sqDeg`, `Pr_pairHTb_dev_ge_le_sqDeg` |
| Theorem 4, `τ̂_HT`, Bernoulli | True | `pairHTb_clt`, `pairHTb_clt_of_cube_rate` |
| Theorem 5, limit | False at the printed scale (8.4) | `Pr_varHat_dev_ge_le`, `tendsto_Pr_varHat_dev_ge` |
| Theorem 6, limit | False as printed (8.5) | `Pr_varHatAdj_le_var_sub_le`, `tendsto_Pr_varHatAdj_le_var_sub` |
| Witnesses, Theorems 2(ii) to 4 | complete graph, outcome `1`, `p = 1/2` | `witness_allOnes_sqDeg`, `witness_pairHTb_clt` |
| Witnesses, limits of Theorems 5 and 6 at `n/max_b d₂(b)` | perfect matching, outcome `1`, `p = 1/2` | `witness_tendsto_Pr_varHat_dev_ge`, `witness_tendsto_Pr_varHatAdj` |

**8.1. Theorems 2(ii) and 3 (severity: none for `τ̂_HT`).** From the exact variance of Section 6 and
Cauchy–Schwarz on the support of `S_ij(b)`, `n Var(τ̂_HT) ≤ 8K² (d₂(1)/P₁ + d₂(0)/P₀ + d₁(1)/P₁²
+ d₁(0)/P₀²)`, where `d₁(b)` and `d₂(b)` are the means of `|N_i(b)|` and `|N_i(b)|²` and
`P₁ ≤ p_i`, `P₀ ≤ 1 − p_i`. This is the bound v1's proof derives for `μ̂₁`, applied to both arms.
Chebyshev then gives `O_p(r_n)`. When `p_i ∈ [c, 1 − c]`, `d₁ ≤ d₂` gives Theorem 3.

**8.2. The Hájek part of Theorem 2(ii) (severity: minor).** v1's proof writes `Var(n̂₁) = ∑ q_i`
for the estimated number of treated units. With weights `1/p_i` it is `∑ q_i/p_i`. The two agree in
order only when `P₁` is bounded below, and Theorem 2(ii) is stated for `P₁ → 0`. The Hájek
estimator is also undefined when `n̂₁ = 0`, so the result needs `n P₁ → ∞`. The library has no
Hájek estimator and no variance under complete randomization, so I did not formalize this part.

**8.3. Theorem 3's proof (severity: nit).** The proof writes the rate as
`max{d₁(b), d₂(b)^{1/2}}`; the first entry should be `d₁(b)^{1/2}`. The statement is right.

**8.4. Theorem 5 (severity: moderate).** The theorem says `max_b (n/d₂(b)) (σ̂² − σ² − bias)`
tends to zero in probability, which scales by the *smaller* degree. At that scale the claim fails.
Take a perfect matching, `p = 1/2`, `Y_ij(1,1) = 1` on every matched pair and `Y_ij(0,0) = 1` on
only `m` of them, with `m → ∞` and `m = o(√n)` (say `m = n^{1/4}`). Assumption 5 holds and
`d₂(0) = 2m/n`. There are no triads, so `σ̂² = 64 W/n²`, where `W` counts the pairs with both
units treated plus the control pairs with both in control:
`W = Bin(n/2 − m, 1/4) + Bin(m, 1/2)`, independent. By `bias_varHat` the error is
`σ̂² − E σ̂²`, so the scaled error is `32 (W − E W)/m`.

- **Checked.** The test verifies `σ̂² = 64 W/n²` by enumerating the design at small `n`, and
  computes `Pr(|scaled error| ≤ 8)` exactly from the two binomial laws at `n = 2⁸, 2¹², 2¹⁶`
  (`m = 4, 8, 16`): `0.239`, `0.101`, `0.046`. Each 16-fold increase in `n` cuts it by more than
  40%, and the probability at threshold `1` is smaller still. So the scaled error does not
  concentrate at `0` along these `n`.
- **Argued, not checked.** That the probability tends to `0` for all large `n`: `W − E W` has
  standard deviation of order `√n` and a local limit (Lindeberg) bound gives
  `Pr(|W − E W| ≤ c m) = O(m/√n) → 0`. The test covers three values of `n`, not the limit.
- **The corrected scale.** v1's proof bounds `Var(σ̂²)` by a multiple of
  `max_b d₂(b) d_∞(b)²/n³`, which gives `(n/max_b d₂(b))² Var(σ̂²) → 0` under Assumption 5.
  I did not formalize that bound. Python spot-checks the scaled variance at the corrected scale on
  the complete graph (`Var(σ̂²)` and `Var(σ̂²(Δ))` stay bounded, the scale is about `1/n`) and on
  the matching (exactly `C²/(8N)`).
- **Lean.** The Chebyshev form at every `n`, and the limit for any scale `s_n` with
  `s_n² Var(σ̂²) → 0` (`tendsto_Pr_varHat_dev_ge`). `witness_tendsto_Pr_varHat_dev_ge` shows that hypothesis
  is satisfiable at the corrected scale: on a perfect matching with every pair at outcome `1`,
  `σ̂²` is a multiple of a sum of independent indicators, and `N² Var(σ̂²) ≤ 64²/(2N)`. On the
  complete graph the hypothesis is checked only in Python.

**8.5. Theorem 6 (severity: moderate).** The theorem says `Pr(σ̂²(Δ) ≥ σ²) → 1` when
`Δ ≥ d_∞`. Take the complete graph on `n` units, `p = 1/2`, `Y_ij(1,1) = Y_ij(0,0) = 1` and
`Δ = n − 1`. Every assumption holds. `σ̂²(Δ)` depends only on the number treated `t`, and
`σ̂²(Δ) ≥ σ²` iff `|t − n/2| ≥ ½ √(n(3n − 4)/(4n − 5))`. With `t ~ Bin(n, 1/2)` the probability
tends to `2(1 − Φ(√3/2)) ≈ 0.386`, not 1. The expected excess is `8(n − 1)/n`, bounded, while `σ²`
grows like `16n`. v1's proof shows only that `n(σ̂²(Δ) − σ²)/max_b d₂(b)` is not below `−ε` in the
limit: conservative up to `o_p(d₂/n)`. Here `σ̂²(Δ)/σ² → 1`, so the intervals are still
asymptotically valid; the statement as printed is wrong. Lean has
`Pr(σ̂²(Δ) ≤ σ² − ε) ≤ Var(σ̂²(Δ))/ε²` at every `n` and the limit for any scale with
`s_n² Var(σ̂²(Δ)) → 0`. A Lean proof of the counterexample needs a lower bound on a binomial tail
that Chebyshev cannot give, so it is in Python only. The test checks the threshold identity
`σ̂²(Δ) − σ² = 8((16n − 20)u² − 3n² + 4n)/n²` with `u = t − n/2` for `n < 60`, and that the
exact probability is within `0.3/√n` of `0.38648` for `n` from 100 to 6000 (within `0.005` at
6000). `witness_tendsto_Pr_varHatAdj` shows the hypothesis of `tendsto_Pr_varHatAdj_le_var_sub` is satisfiable at
the corrected scale `n/max_b d₂(b)`, on the same matching with `Δ = 1 = d_∞`.

**8.6. Theorem 4 (severity: none).** v2 states the CLT for Bernoulli assignment; v1 also claimed
complete randomization through the Hájek estimator, and v2 dropped it. Assumption 4,
`d_∞ n^{−2/3}/σ → 0`, is exactly the cube condition `d_∞³/(n² σ³) → 0` that the dependency-graph
bound needs (`pairHTb_clt_of_cube_rate`). The dependency neighbourhood of a pair uses both in- and
out-partners, so `d_∞` must count both, which the paper's `N_i` does. I used PaperLib's
dependency-graph Stein bound (Rinott) where the paper uses Ross; both give the same rate. The
witness is the complete graph with outcome `1` and `p = 1/2`, where
`Var(τ̂_HT) = 16(n − 1)²/n` and the rate is `1/(64√n)`.

## Severities

The results index (`ExperimentLib/Papers/DengLi/Paper.lean` for paper A,
`ExperimentLib/Papers/LiMiao/Paper.lean` for paper B, `docs/notes/results-index.md`) records
a verdict and a severity per result. This list is the source for the severities; the tags must
agree with it. Results not listed have severity `none`. Definitions of the levels are in the README
("Results index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| A, Theorem 3.3 | corrected | major | The cluster-enrollment headline: the printed bias and expectation contradict each other and both are wrong for the paper's own setting (`σ̄` is the wrong share; bias `−8/15` printed against `0`). A reader computing the bias gets the wrong value. |
| A, Propositions 3.5 and 3.6 | corrected | moderate | Intermediate formulas with the same `σ̄` error; the printed proof is of the case where whole clusters are treated. The headline error is carried by Theorem 3.3. |
| A, remark after Theorem 3.2 | corrected | moderate | The sum's absolute bias is not always smaller (counterexample), and the displayed difference has the wrong sign. A secondary claim that guides the choice of estimator; the exact and sufficient conditions are proved. |
| A, remark after Theorem 3.3 | corrected | moderate | "Enrolling clusters lowers the absolute bias" is false in general (bias `4/5` against `0`); true for `π ≤ 1/2` and one-signed interactions. |
| A, §3.3 "sum improves on received" | falseCounterexample | minor | A side claim left to the reader; counterexample (bias `0` against `1`). No repair stated. |
| B, Theorem 1(i) | conditional | minor | Stated for every design with positive treatment probabilities; true for independent assignment, with one degenerate exception (everyone or no one is treated). |
| B, Theorem 1(ii) | conditional | moderate | The "iff" fails with two units and for dependent designs (both directions), as does the sentence after it. The result for independent assignment with `n ≥ 3`, the paper's setting, stands. |
| B, Equation (6) | asStated | nit | The last product is printed outside the sum over `k`; it belongs inside. |
| B, Theorem 2(ii) | partialProof | minor | Proved for `τ̂_HT` under Bernoulli assignment. The Hájek part's proof uses `Var(n̂₁) = ∑ q_i` for `∑ q_i/p_i`, which matters when `P₁ → 0`, and needs `n P₁ → ∞` (finding 8.2). |
| B, Theorem 3 | partialProof | nit | Proved for `τ̂_HT` under Bernoulli assignment. The proof's `max{d₁, d₂^{1/2}}` should read `max{d₁^{1/2}, d₂^{1/2}}`. |
| B, Theorem 4 | partialProof | none | Proved for `τ̂_HT` under Bernoulli assignment, the setting of v2. |
| B, Theorem 5 | corrected | moderate | The limit is scaled by `max_b n/d₂(b)`; it fails at that scale (matching counterexample, finding 8.4) and holds at `n/max_b d₂(b)`. The exact bias holds at every `n`; the v1 supplement also drops the factor `1/2` on `T_ij²`. |
| B, Theorem 6 | corrected | moderate | `Pr(σ̂²(Δ) ≥ σ²) → 1` is false (limit `0.386` on the complete graph, finding 8.5); the proof gives conservativeness up to `o_p(d₂/n)`, and it holds in expectation at every `n` with a weaker condition on `Δ`. The v1 supplement's lower bound on the excess is off by a factor `2`. |

## Not formalized or not checked

- Asymptotics of paper B: the Hájek estimator's rates and CLT, Theorem 2(ii) under complete
  randomization, the degree bounds on `Var(σ̂²)` and `Var(σ̂²(Δ))` behind Theorems 5 and 6, the
  two counterexamples to Theorems 5 and 6 (Python only, they need anti-concentration), and the
  cluster-randomization results of the supplement.
- The Hájek estimator, the variance under complete randomization, and the relative-difference
  estimators of paper B's application.
- The claim in paper B's Section 2 that the unit-level contrasts are inconsistent (v1) or have
  non-vanishing bias (v2) along sequences of outcomes.
- Paper A's statement that two-stage enrollment costs no statistical power, and its use of the
  sample variance for inference. It gives no variance result.
- Simulations and applications of both papers. v2's revised supplement.

## Files

- `lean/ClusterSel/Dyadic.lean`, `DyadicWeights.lean`, `DyadicVariance.lean`
- `lean/ClusterSel/DengLiDyadic.lean` (paper A), `lean/ClusterSel/LiMiaoDyadic.lean` (paper B)
- `lean/ClusterSel/Witness/Dyadic.lean`
- `tests/test_exact_dyadic.py`
- Asymptotics (JRN-670): `ExperimentLib/Papers/LiMiao/LiMiaoRate.lean`, `LiMiaoCLT.lean`,
  `LiMiaoVarianceLimits.lean`, `WitnessAsymptotic.lean`, `WitnessMatching.lean`;
  `tests/test_exact_li_miao_asymptotic.py`
