# Proof check: Wang, Samii, Chang & Aronow, "Design-Based Inference for Spatial Experiments under Unknown Interference" (arXiv:2010.13599)

Lean: `ExperimentLib/Papers/WangSamiiChangAronow/` (namespace `ExperimentLib`; the
index is `ExperimentLib.WangSamiiChangAronow.Paper`). It has no `sorry`. `#print axioms` on
all 20 `Paper.lean` aliases and witnesses shows only `propext`, `Classical.choice` and
`Quot.sound`. The folder needs a `ExperimentLib.Papers.WangSamiiChangAronow.+` glob in
`lakefile.toml`. Python mirror: `tests/test_exact_wang_samii_chang_aronow.py` (exact `Fraction`
enumeration of Bernoulli designs on two to four nodes with random interference patterns).

Source: arXiv v5 (the AOAS revision), LaTeX source, arXiv non-exclusive distribution licence 1.0,
so the paper is ineligible for formal-papers. A copy and `SOURCE.md` are in
`~/data/experiment-lib/papers/2010.13599/`. Propositions share one counter across the
main text and appendices (1–4 in Section 5, 5 and 6 in Appendix A.4, 7 in Appendix A.5, 8 in
Appendix A.6, 9 and 10 in Appendix C); conditions C1–C12 (with C4a) have their own counter. The
appendix lemmas are A.1–A.6 and C.1–C.10. Equation numbers follow the compiled paper: the AME is
eq. (8), HT eq. (12) and Hájek eq. (15). This paper is the cross-sectional predecessor of Wang &
Jetsupphasuk (arXiv:2106.15074), and it builds on Causalean's unknown-interference API.

## Summary

The design-based core is right. HT is unbiased for the AME under any interference (Proposition 1),
and its variance bound (Lemma A.2) is right up to an index slip. Proposition 2, the HT CLT, is
formalized under C1–C3 and C4a through the growing-degree dependency-graph CLT, with a witness that
discharges every hypothesis.

Every error I found is a typo or a copy slip. Two of them make a displayed formula false, and Lean
has counterexamples for both. Proposition 6's population variance bound `V̄_HA` uses `μᵢ(1)`
where `μᵢ(0)` belongs in the control term and squares an expectation that should not be squared
(on two nodes the true variance is `9/2` and the printed bound `2`). Section 6.4's observational
HT estimator divides the control term by `p(C_i)` instead of `1 − p(C_i)`, which biases it. Both
are nits: the appendix proof of Proposition 6 ends with the right bound, and the sample estimator
`V̂_SAH` and the HT appendix use the right terms. The others: Lemma A.1 needs `i ≠ j`, Lemma A.3
prints `1/(Np)` for `1/(N(1 − p))`, and Proposition 7 has a duplicated argument.

Lean also proves Proposition 7's variance as an exact quadratic in `m₁/p + m₀/(1 − p)` and the
two claims about the positive-definite HAC estimator. The Hájek CLT (Proposition 3), the
consistency of the HAC estimators (Propositions 5 and 10), the observational IPW results
(Proposition 8) and the weak-dependence appendix (Proposition 9, Lemmas C.1–C.10) are not
formalized.

## Setting as formalized

- **Design.** C1 is `bd p`, Causalean's Bernoulli design with a common `p ∈ (0, 1)` over a finite
  set of intervention nodes. C6 (observational) is the Bernoulli design with node-specific
  propensities.
- **Circle averages.** The analysis never uses the geometry: every result reads only
  `μᵢ(z) = μᵢ(Y(z); d)`, the circle average at distance `d` around node `i`. So the outcome is an
  arbitrary schedule `y : U → (U → Bool) → ℝ`, and `I_ij(d)` and `s_ij(d)` are Causalean's
  `Interferes` and `InterfDep`. The AME is `EATE (bd p) y` and HT is `htEst`. Eq. (8), the
  identity between the AME of circle averages and the circle average of point-level effects, is
  `ame_circleAvg` for a finite set of points.
- **Neighborhoods.** C3 and the sets `B(i; d)` enter as a symmetric neighborhood relation that
  contains every `j` with `s_ij(d) = 1`.
- **Asymptotics.** Proposition 2 takes a sequence of node sets with `N = n + 1`, outcomes bounded
  by `Y` (C2), at most `c` partners `j` with `s_ij = 1` per node (C4a), and
  `sd(√N τ̂_HT) ≥ σ_min > 0`. C4a (bounded degree) stands in for the paper's geometric C3 and C4,
  which imply it. The paper asks `N·Var(τ̂_HT)` to be bounded below for all large `N`; Lean asks it
  at every `n`. That is a nit, since finitely many early terms can be dropped from the sequence.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (8) | AME of circle averages = circle average of AMEs | As stated | `ame_circleAvg` |
| Prop 1 | HT is unbiased for the AME | As stated | `E_htEst_eq_EATE` |
| Prop 2 | `(τ̂_HT − AME)/sd ⇒ N(0, 1)` | As stated, under C4a in place of C3 and C4, with the variance lower bound at every `n` | `tendsto_cdf_std_htEst`, `abs_htSummand_le`; witness `witness_tendsto_cdf_std_htEst` |
| Prop 3 | Hájek CLT | Not formalized | — |
| Prop 4 | coverage | Not formalized; `α < 1` against `α < 1/2` (nit) | — |
| Section 5, HAC-PD | `K⁺` gives a nonnegative estimate that dominates plain HAC | As stated | `hacPD_nonneg`, `hacPD_ge` |
| Section 6.4 | observational HT estimator | Corrected: copy slip (finding 2) | `obsHT_counterexample`, `obsHT_corrected` |
| Lemma A.1 | `E[Z_i f] = pE[f(1, Z_{-i})]`, `E[Z_iZ_j f] = p²E[…]` | Corrected: C1.2 needs `i ≠ j` (finding 3) | `E_ite_mul_eq_update_true`, `E_ite_mul_eq_update_false`, `E_ite_mul_ite_mul_eq_update`, `E_ite_mul_ite_self_mul_eq` |
| Lemma A.2 | HT variance bound | As stated, with the double sum over `j ≠ i` (finding 4) | `var_htEst_le`, `Cov_shift_zero`, `E_sq_htSummand` |
| Lemma A.3 | Hájek linearization | Not formalized; control-term typo (finding 5) | — |
| Lemma A.4 | variance of the linearized Hájek estimator; `Ṽ_HA` under C5 | Exact identity checked in Python; not in Lean (finding 6) | — |
| Prop 5 | HAC consistency | Not formalized | — |
| Prop 6 | SAH bound `V̄_HA` | Corrected: copy slip (finding 1) | `var_htEst_shiftY_le`, `printedVbar_counterexample`, `var_sum_le_nbhd`; witness `witness_var_htEst_two_node` |
| Prop 7 | variance of `τ̂(m₁, m₀)` is minimized at `K` | Partial: the quadratic form; the `Δ` form in Python (finding 7) | `tauHat_eq`, `var_tauHat_eq`, `var_sum_coord` |
| Prop 8 | observational IPW with estimated propensities | Not formalized; typos (finding 8) | — |
| Props 9–10, Lemmas C.1–C.10, Remark C.1, Definition 1, Theorem A.1, Lemmas A.5–A.6 | weak dependence; cited results | Not formalized | — |
| C1–C12, C4a | conditions | Encoded (C1–C3, C4a, C6) or asymptotic | — |

## Findings

1. **Proposition 6's population bound is wrong as printed (nit).** The paper's bound is
   `V̄_HA = (1/N²)∑ᵢ |B(i; d)| (E[(μᵢ(1) − μ̄¹)²]/p + E²[(μᵢ(1) − μ̄⁰)²]/(1 − p))`. The control
   term should use `μᵢ(0)`, and its expectation should not be squared. Counterexample: two
   non-interfering nodes with `B(i) = {i}`, `p = 1/2`, `μ₁(1) = 1`, `μ₂(1) = −1`, `μ₁(0) = 2`,
   `μ₂(0) = −2`, so `μ̄¹ = μ̄⁰ = 0`. The Hájek linearization has variance `9/2`; the printed `V̄_HA`
   is `2`; the corrected bound is `5` (`printedVbar_counterexample`; Python agrees). Lean proves the
   corrected bound for any shifts `m₁, m₀`, any symmetric neighborhoods containing the dependent
   pairs, and every `N` (`var_htEst_shiftY_le`), through the neighborhood inequality
   `Var[∑Xᵢ] ≤ ∑ᵢ |B(i)| Var[Xᵢ]` (`var_sum_le_nbhd`). The witness is the counterexample's own
   schedule with `B(i) = {i}`, where the corrected bound gives `9/2 ≤ 5` (`witness_var_htEst_two_node`). The
   proof in Appendix A.4.2 has the right terms in its final bound (its intermediate display has
   squared second moments where squared first moments belong, a separate slip), and the sample
   estimator `V̂_SAH` has the right form. So the statement's display is a copy slip.

2. **The observational HT estimator is biased as printed (nit).** Section 6.4 writes the
   estimator with `(1 − Zᵢ)μᵢ/p(Cᵢ)` in the control term. With one node, `p(C) = 1/4` and
   `μ = 1`, its expectation is `1 − 3 = −2` while the AME is `0` (`obsHT_counterexample`). With
   `1 − p(Cᵢ)` it is unbiased for any interference (`obsHT_corrected`, Causalean's
   `htEst_unbiased` with node-specific propensities; Python checks it on three nodes with
   interference). The HT appendix uses the right denominator, so this is a copy slip.

3. **Lemma A.1's second identity needs `i ≠ j` (nit).** For `i = j`, `E[ZᵢZᵢf] = pE[f(1, Z_{-i})]`,
   not `p²E[…]` (`E_ite_mul_ite_self_mul_eq`). The proofs only use it with `i ≠ j`.

4. **Lemma A.2's covariance sum should exclude `j = i` (nit).** The statement sums over all `j`
   with `s_ij = 1`, which includes `j = i` and double counts the variance terms. With `j ≠ i` the
   bound holds (`var_htEst_le`; the slack is `(1/N²)∑τᵢ²`, which Python checks exactly). One display in
   the proof prints `1/(Np)` where the control term needs `1/(N(1 − p))`.

5. **Lemma A.3's expansion has the wrong control denominator (nit).** The linearized estimator
   divides the control sum by `Np`; the gradient computation in the proof gives `N(1 − p)`, which
   Lemma A.4 and Proposition 7 use. The lemma also writes `Var(d)(·)` for `Var(·)`.

6. **Lemma A.4's bound is exact at every `N` (remark).** The variance of the linearized Hájek
   estimator equals `Ṽ_HA − (1/N²)∑ᵢ (τᵢ − AME)∑_{j: s_ij = 1}(τ_j − AME)`, where `τᵢ` is node
   `i`'s expected effect (Python, three random designs). C5 makes the subtracted term nonnegative,
   so `Var ≤ Ṽ_HA` holds exactly, not just asymptotically. Lean does not state this identity
   separately: it is Lemma A.2's computation applied to `shiftY y μ̄¹ μ̄⁰`.

7. **Proposition 7 is right; one display duplicates an argument (nit).** Lean proves
   `τ̂(m₁, m₀) = τ̂_HT − (m₁/p + m₀/(1 − p))(N₁ − Np)/N` (`tauHat_eq`) and
   `Var[τ̂(m₁, m₀)] = (p(1 − p)/N)(u − K)² + C` with `u = m₁/p + m₀/(1 − p)` and
   `K = Cov(τ̂_HT, N₁)/(p(1 − p))` (`var_tauHat_eq`), under C1 alone. The minimum is at `u = K`. Python
   checks that `K` equals the paper's `μ̄¹/p + μ̄⁰/(1 − p) + Δ(1)/(1 − p)` and that
   `pΔ(1) = (1 − p)Δ(0)`. The proposition writes `V(τ̂(μ̄¹, μ̄¹))` where `V(τ̂(μ̄¹, μ̄⁰))` is
   meant.

8. **Proposition 8 has notation slips (nit).** The coverage statement puts the absolute value
   with the lower quantile, writes `τ̂_HA` where `τ̂_IPW` is meant, and the variance display drops
   the `(−1)^{a+b}` sign. Proposition 4's statement says `α < 1` while its proof needs
   `α < 1/2`, which the usual levels satisfy.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Proposition 6 | Corrected | Nit | finding 1: the display fails; the proof and the estimator are right |
| Section 6.4 HT estimator | Corrected | Nit | finding 2: biased as printed; the appendix is right |
| Lemma A.1 | Corrected | Nit | finding 3 |
| Lemma A.2 | As stated | Nit | finding 4 |
| Lemma A.3 | Not formalized | Nit | finding 5 |
| Lemma A.4 | Not formalized | Remark | finding 6 |
| Proposition 7 | Partial | Nit | finding 7 |
| Propositions 4, 8 | Not formalized | Nit | finding 8 |

## Hypotheses added

- Proposition 2: C4a in place of C3 and C4; `sd(√N τ̂_HT) ≥ σ_min > 0` at every `n` rather than
  for all large `N`; `N = n + 1` along the sequence.
- Proposition 6: neighborhoods given as a symmetric relation that contains every dependent pair;
  the paper's `B(i; d)` (nodes within `2d̄`) is one such relation under C3.

## Not formalized

Proposition 3 and Lemma A.3 need a delta-method step around Proposition 2's CLT; the library has
the CLT but not the stochastic-order calculus. Propositions 5 and 10 are consistency results for
HAC estimators under growing bandwidths. Proposition 8 and Lemma A.6 need the asymptotics of the
logistic MLE. Proposition 9 and Appendix C need a CLT for near-epoch-dependent arrays, which the
library lacks. Theorem A.1 (Chen, Goldstein & Shao) and Lemma A.5 (Ogburn et al.) are cited;
Proposition 2 is proved through the library's Stein bound instead.

## Modules

- `Estimand.lean`: eq. (8), Proposition 1, Lemma A.1, and the observational HT estimator.
- `Variance.lean`: Lemma A.2, Proposition 6 (corrected bound and counterexample), Proposition 7,
  and the HAC-PD claims.
- `CLT.lean`: Proposition 2.
- `Witness.lean`, `Paper.lean`.

## Verification

- `lake build ExperimentLib.Papers.WangSamiiChangAronow.Paper` succeeds.
- `#print axioms` on every `Paper.lean` alias: `propext`, `Classical.choice`, `Quot.sound` only.
- `uv run --with pytest pytest tests/test_exact_wang_samii_chang_aronow.py`: 21 passed.
