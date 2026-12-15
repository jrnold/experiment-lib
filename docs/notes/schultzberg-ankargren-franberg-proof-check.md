# Proof check: Schultzberg, Ankargren & Frånberg, "Risk-aware product decisions in A/B tests with multiple metrics" (arXiv:2402.11609)

Lean: `ExperimentLib/Papers/SchultzbergAnkargrenFranberg/` (namespace
`ExperimentLib.SchultzbergAnkargrenFranberg`; the index is
`ExperimentLib.SchultzbergAnkargrenFranberg.Paper`). It has no `sorry`. `#print axioms` on
the `Paper.lean` aliases shows only `propext`, `Classical.choice` and `Quot.sound`. The glob
`ExperimentLib.Papers.SchultzbergAnkargrenFranberg.+` is in `lakefile.toml`. Python mirror:
`tests/test_exact_schultzberg_ankargren_franberg.py` (exact `Fraction` checks of the event
inequalities on random finite spaces, the five counterexamples, Tables 7 and 8; floating-point
checks of Table 6, Figure 2, three simulation entries and normal realizations of two
counterexamples). Linear: JRN-676.

Source: arXiv v1 (2024-02-18), LaTeX source, CC BY 4.0, so the paper is eligible for
formal-papers. The source and a compiled PDF are in
`~/data/experiment-lib/papers/2402.11609/`. Lemmas, propositions, definitions and
remarks are numbered within sections (Lemmas 3.1, 3.2, A.1, A.2; Propositions 3.1, 4.1, A.1;
Definitions 3.1, 3.2; Remark A.1); Decision Rules 1–2, Figures 1–2 and Tables 1–9 have their own
counters. The appendix proposition has no label in the source; the compiled PDF numbers it A.1.

## Summary

The paper's main message holds, and Lean proves it with no assumption on the joint law of the
tests. For Decision Rule 1 (ship if some success metric is superior and every guardrail is
non-inferior), testing success metrics at `α/S` and guardrails at `α` bounds the type I error by
`α`, and designing one success test and every guardrail test for power `1 − β/(G + 1)` bounds the
type II error by `β` (Proposition 3.1). Guardrails need a `β` correction, not an `α` correction.
Lean proves a slightly stronger form: the type I bound holds when either the success null or any
single guardrail null holds, and the power bound needs only one powered success metric.

Proposition 4.1, the rule Spotify uses, is false as printed (moderate). Its type I part is right:
extra deterioration and quality tests can only lower the probability of shipping. Its power part
is wrong in general. The proof writes `P(ship₂) = P(no deterioration or quality rejection | ship₁)
× P(ship₁)` and bounds each conditional rejection probability by the test's marginal level
`α₋/(S + G + D + Q)`. A level bounds an unconditional probability, not a conditional one. Lean has
a counterexample with four quality tests whose rejections fall inside the success region: the
printed design ships with probability `59/100` where it promises `3/5`. The printed
`β* = (β − α₋)/((1 − α₋)(G + 1))` is correct when the deterioration and quality block is
independent of the success and guardrail block (Lean proves this), and
`β* = (β − α₋)/(G + 1)` works under any dependence (Lean proves this too). At the paper's values
(`α₋ = 0.05`, `β = 0.2`) the union bound limits the shortfall to `α₋(β − α₋)/(1 − α₋) ≈ 0.008`, so the
practical damage is small.

Proposition A.1, the appendix refinement, is false in both parts (moderate). Its inflated
`α* = α/((1 − α₋/N)S)` exceeds the type I bound when a further deterioration metric has improved,
and its `φ = (D + S + Q − 1)α₋/N` is negative when `S = D = Q = 0`, which gives a guardrail power
below the target even with no other tests at all. Lean has four counterexamples and proves a
repaired version.

The rest are slips: the lemmas' hypotheses are stated as equalities on whole null and alternative
sets that cannot hold for union hypotheses (the proofs use only the part that can), Lemma A.2's
critical-value derivation is garbled (its conclusion is right, and Lean proves it for any
distribution), and several typos.

## Setting as formalized

- **Tests.** Every test is its rejection event, a set in a probability space `(Ω, μ)`. A level is
  `μ(R) ≤ α` under the null; a power is `μ(R) ≥ 1 − β` under the alternative. Nothing is assumed
  about how the events depend on each other. The power results also assume the relevant events
  are measurable (to use `μ(Rᶜ) = 1 − μ(R)`); the type I results need nothing.
- **Composite tests.** `anyRej s R = ⋃_{i∈s} Rᵢ` (Definition 3.1) and `allRej s R = ⋂_{i∈s} Rᵢ`
  (Definition 3.2).
- **Decision rules.** `ship1 S Rs G Rg = anyRej S Rs ∩ allRej G Rg` (Decision Rule 1).
  `ship2 … K Rd = ship1 … ∩ (anyRej K Rd)ᶜ` (Decision Rule 2), where `K` indexes all
  `N = S + G + D + Q` deterioration and quality tests: one per success metric, one per guardrail,
  `D` further deterioration metrics and `Q` quality tests. `ship2G` is Decision Rule 2 with no
  success metrics, the `S = 0` case the propositions also cover.
- **Normal tests.** Only Remark A.1 and the simulations assume normal statistics. Lemmas A.1 and
  A.2 use one real statistic `T : Ω → ℝ` with threshold rejection regions and no distributional
  assumption.

## Findings

### Proposition 4.1: the power claim needs independence (moderate)

Printed: with deterioration and quality tests at `α₋/N` each, success tests at `α/S`, guardrail
tests at `α`, and all superiority and non-inferiority tests designed for type II error
`β* = (β − α)/((1 − α)(G + 1))` (`G` in place of `G + 1` when `S = 0`), Decision Rule 2 has type I
error at most `α` and type II error at most `β`.

1. **The conditional bound is not implied by the levels.** The proof bounds
   `P(R_k | R_S ∩ R_G)` by `α₋/N` for each deterioration or quality test `k`, calling it "a worst
   case scenario". A test's level bounds `P(R_k)` under its null, and the conditional probability
   given another event can be anything up to `min(1, P(R_k)/P(R_S ∩ R_G))`. Lean,
   `printed_power_counterexample`: on 100 equally likely points with `α = α₋ = 1/5` (the statement leaves `α` free, so the printed `β*`, written with `α`, coincides with the derived one), `β = 2/5`, `S = 1`,
   `G = D = 0`, `Q = 4`, the success test has the printed power `3/4`, every deterioration and
   quality test has level `1/25`, the success metric's own deterioration test is disjoint from its
   superiority region (as Lemma A.1 says it is), and the four quality tests reject inside the
   success region. Decision Rule 2 ships with probability `59/100 < 3/5`. Python replays it
   exactly.
2. **Repair.** `P(A ∩ (⋃ₖ Dₖ)ᶜ) ≥ P(A) − ∑ₖ P(Dₖ)` always holds, so `β* = (β − α₋)/(G + 1)`
   gives power `1 − β` under any dependence (`le_measure_ship2`). The printed
   `β* = (β − α₋)/((1 − α₋)(G + 1))` gives power `1 − β` when "no deterioration or quality test
   rejects" is independent of Decision Rule 1's event (`le_measure_ship2_of_indep`, with
   `ship2_indep_of_indepSet` deriving the product hypothesis from Mathlib's `IndepSet`). That
   independence is plausible for quality tests such as sample ratio mismatch and for deterioration
   metrics unrelated to the success and guardrail metrics, but nothing in the proposition assumes
   it. By the union bound the printed design falls short of `1 − β` by at most `α₋(β − α₋)/(1 − α₋)` (an algebraic bound; the note does not show it is attained, and the counterexample falls short by `1/100` where the bound is `1/20`), checked exactly in
   Python; at `α₋ = 0.05`, `β = 0.2` it is `0.0079`.
3. **Typo (minor).** The statement's `β*` has `α` where the proof derives `α₋`. The simulation
   uses `α = α₋ = 0.05`, so it cannot tell them apart.
4. **Typo (nit).** The proof defines `ψ = R_S ∩ R_G; ξ` with the null `ξ` where the power part
   needs the alternative `κ`.

The type I part is correct as printed (`measure_ship2_le`).

### Proposition A.1: both parts false (moderate)

Printed: with `φ = (D + S + Q − 1)α₋/N`, `α₋ ≤ 1 − α`, `α₋ ≤ β`, deterioration tests at `α₋/N`,
success tests at `α* = α/((1 − α₋/N)S)` when `S + D ≥ 2`, guardrails at `α`, and type II error
`β* = (β − φ)/((1 − φ)(G + 1))` (`G` when `S = 0`), Decision Rule 2 has error rates at most `α`
and `β`.

1. **Type I.** The proof bounds `P(no deterioration or quality rejection | ψ)` by
   `min_k P(no rejection of k | ψ) = 1 − α₋/N`. Each `P(no rejection of k)` is at least
   `1 − α₋/N` under that test's null, not at most, so the inequality runs the wrong way. The
   further deterioration metrics are not even under their nulls' boundary: a metric that has
   improved rejects with probability near `0`. Lean, `printed_level_counterexample`: `α = 9/100`,
   `α₋ = 1/5`, `S = D = 1`, `G = Q = 0`, so `α* = 1/10`; the success metric sits at its null
   boundary, its own deterioration test rejects on a disjoint event of probability `1/10`, and the
   further deterioration metric never rejects. The type I error is `1/10 > α`. In normal terms
   (Python), an independent further metric with a standardized improvement of 4 rejects with
   probability below `10⁻⁴`, and the type I error is above `0.0999`. The statement also writes
   `S + G + D + Q` where the proof's `α*` uses `S + G + D` (nit). Repair: Proposition 4.1's
   `α* = α/S` (`measure_ship2_le`).
2. **Type II, `S = 0` with no other tests.** `φ = (D + S + Q − 1)α₋/N` counts the success
   metrics' deterioration tests as `S − 1`, which is `−1` when `S = 0`. With `G = 1`, `S = D = Q =
   0`, `α₋ = β = 1/5`: `φ = −1/5` and `β* = 1/3 > β`. Lean,
   `noSuccess_power_counterexample`: the one guardrail has power `2/3`, its deterioration test
   has level `1/5` and is disjoint from the non-inferiority region, and the decision has power
   `2/3 < 4/5`. Python realizes it with one z-test at `δ = 0`: non-inferiority rejects for
   `Z > z_{1/3} ≈ −0.43`, deterioration for `Z < z_{1/5} ≈ −0.84`.
3. **Type II, `S = 0`, independent.** With `G = D = 1`, `S = Q = 0`, `α₋ = β = 1/5`: `φ = 0` and
   `β* = 1/5`. Lean, `noSuccess_indep_power_counterexample`: the guardrail has power `4/5`, the
   further deterioration metric (level `1/10`) is independent of it, and the decision has power
   `18/25 < 4/5`. The `−1` in `φ` is wrong for `S = 0` even under the independence that rescues
   Proposition 4.1.
4. **Type II, `S ≥ 1`, dependent.** The proof's conditional bounds have the flaw of Proposition
   4.1. Lean, `dependent_power_counterexample`: `α₋ = 3/10`, `β = 2/5`, `S = 1`, `G = D = 0`,
   `Q = 2`, so `φ = 1/5` and `β* = 1/4`; two quality tests reject inside the success region and the
   decision has power `11/20 < 3/5`.
5. **Repair** (`le_measure_ship2_of_disjoint`). Tests whose rejection event is disjoint from Decision
   Rule 1's event drop out of the union bound (`inter_compl_ge_of_disjoint`). By Lemma A.2 each
   guardrail's own deterioration test is such a test. With `φ'` the total level of the rest (at
   most `(S + D + Q)α₋/N`), `β* = (β − φ')/(G + 1)` gives power `1 − β` under any dependence.
   The paper's further saving, dropping one success metric's deterioration test, is not justified
   without conditioning, because which success metric is superior is random: with `S = 2`, each
   metric's deterioration test may reject inside the other's superiority region. I suspect this
   gives a further counterexample but did not build one in Lean.

### Lemmas 3.1 and 3.2: hypotheses stated on sets where they cannot hold (minor)

Lemma 3.1 (union–intersection) assumes `P(H₀,ᵢ rejected | θ ∈ Θ_A) = 1 − β` for every `i`. On a
union alternative some coordinates are under their nulls, where test `i` rejects with probability
at most `α/M`, so the hypothesis cannot hold for all `i` on all of `Θ_A`. The proof uses only
`min_i P(not Rᵢ) ≤ β`, that is, one powered test. Lemma 3.2 (intersection–union) assumes
`P(H₀,ᵢ rejected | θ ∈ Θ₀) = α` for every `i` on the union null `Θ₀`, with the same problem; its
proof uses only the test whose null holds. Both lemmas also state levels and powers as equalities
where inequalities are meant. Lean states each part with the hypothesis the proof uses
(`measure_anyRej_le`, `le_measure_anyRej`, `measure_allRej_le`, `le_measure_allRej`) and proves it with
no assumption on the joint law. The conclusions are as printed.

### Proposition 3.1: correct; Lean proves a stronger form (remark)

The proof conditions on both nulls holding (`θ^S ∈ Θ₀^S` and `θ^G ∈ Θ₀^G`), but Decision Rule 1's
null is their union. Lean proves the type I bound under each piece separately: under the success
null (`measure_ship1_le_of_success`) and under any single guardrail null (`measure_ship1_le_of_guardrail`).
The power bound needs one success test with power `1 − β/(G + 1)`, not all of them
(`le_measure_ship1`). The remark after the proposition (no success metrics, power `1 − β/G` per
guardrail) is `le_measure_allRej_of_guardrails`.

### Lemma A.1 (nit) and Lemma A.2 (minor)

Lemma A.1: superiority (`T > q(1 − α)`) and deterioration (`T < q(α₋)`) tests on one statistic
cannot both reject when `α₋ ≤ 1 − α`. Correct; Lean proves it for any nondecreasing quantile map
(`superiority_inter_compl_deterioration`), so the weak inequality the paper's Proposition A.1 assumes suffices. The proof's
last display writes `= β` for the power `1 − β`.

Lemma A.2: if the deterioration test's size at `δ = 0` is below the non-inferiority test's type II
error there, the two rejection regions are disjoint. Correct, and it needs no distributional
assumption: if the deterioration threshold `b` exceeded the non-inferiority threshold `a`, then
`{T ≤ a} ⊆ {T < b}` and `β ≤ α₋` (`noninferiority_inter_compl_deterioration`). The printed derivation is garbled. It sets
`Pr(T_{−ν} > c) = 1 − α₊` where the rejection probability under the null is `α₊`, and its
`c_{1−α₊} = F⁻¹(1 − α₊)` must be a quantile of `T` at `δ = −ν` while `c_{α₋}` is a quantile at
`δ = 0`, but both are written with one `F`. The lemma also states the type II error as
`Pr(R | θ = 0) = 1 − β` (that is the power) and ends with `= β` for the power. Figure 2's margin
`3.9712σ = (z_{0.95} + z_{0.99})σ` checks (Python).

### Remark A.1: approximation, reproduced (minor)

Remark A.1 claims type II error `≲ β` with `φ* = (D + Q)α₋/N` when the statistics are normal,
arguing that the other success metrics' deterioration tests almost never reject under the
alternative. It is an approximation and inherits the conditioning flaw of Proposition A.1; it is
not formalized. Table 6 reproduces to all six printed decimals (Python) with `α₊ = 0.1`,
`α* = α₊/S`, `α₋* = α₋/S`, `β* = β`, i.e. `G = D = Q = 0`, which the caption does not say. The text
says the largest entry is "only 0.02"; the table's largest entry is `0.010188`.

### Tables 7 and 8 (nit)

The closed forms are right for independent tests. Lean proves the inequalities:
`1 − (1 − α/S)^S ≤ α` and `α^G(1 − (1 − α/S)^S) ≤ α^{G+1}` (Table 7); `(1 − β/G)^G ≥ 1 − β`,
with the probability version for independent guardrails; `(1 − x)^G(1 − x^S) > 1 − β` for
`x = β/(G + 1)`; and `(1 − β)^G(1 − β^S) < 1 − β` (Table 8). The last holds for `G ≥ 1`, not only
the printed `G > 1`. Table 8's caption says "under the hypotheses null" for a table of powers, and
both captions define `a ≲ b` as `a < b + ε` for some `ε > 0`, which every pair satisfies; the
entries are plain inequalities. §3.3's `0.8^10 < 0.11` (Figure 1) is `measure_allRej_eq_pow`.

### Appendix D: Nyholt's method (minor)

The paper computes the effective number of tests from the eigenvalues of the covariance matrix.
Nyholt (2004) uses the correlation matrix; with covariances the count changes with the metrics'
units. Its `β*` reuses Proposition A.1's `φ`, so it inherits that proposition's errors. Not
formalized (a heuristic); I did not rerun its simulation.

## Simulations

Not formalized. Three entries match closed forms (Python): `R_S` with no correction under
independence, `1 − 0.95⁵ = 0.226`; `R_G` without a `β` correction under independence,
`0.8⁵ = 0.328`; and `R_G` under Proposition 4.1 with `G = 5`,
`(1 − 0.15/(0.95 · 6))⁵ = 0.875`, against the reported `0.874`–`0.878` (Monte Carlo error with
100,000 replications is about `0.001`). I did not rerun the simulations, so I cannot say whether
the Status quo and `H₁` Decision Rule 2 entries are right, only that none of them falls below the
nominal level in a way that contradicts the counterexamples: the simulation uses independent
deterioration and quality metrics, the case where Proposition 4.1 holds.

## What is formalized

| Result | Lean | Verdict |
|---|---|---|
| Definitions 3.1, 3.2 | `anyRej`, `allRej` | as stated |
| Decision Rules 1, 2 | `ship1`, `ship2` | as stated |
| Lemma 3.1 | `measure_anyRej_le`, `le_measure_anyRej` | as stated (minor) |
| Lemma 3.2 | `measure_allRej_le`, `le_measure_allRej` | as stated (minor) |
| Proposition 3.1 | `measure_ship1_le_of_success`, `measure_ship1_le_of_guardrail`, `le_measure_ship1`, `le_measure_allRej_of_guardrails` | as stated (remark) |
| §3.3, Figure 1 | `measure_allRej_eq_pow` | as stated |
| Proposition 4.1 | `measure_ship2_le`, `printed_power_counterexample`, `le_measure_ship2`, `le_measure_ship2_of_indep` | corrected (moderate) |
| Lemma A.1 | `superiority_inter_compl_deterioration` | as stated (nit) |
| Lemma A.2 | `noninferiority_inter_compl_deterioration` | as stated (minor) |
| Proposition A.1 | four counterexamples, `measure_ship2_le`, `le_measure_ship2_of_disjoint` | corrected (moderate) |
| Tables 7, 8 | `table_7_*`, `table_8_*` | as stated (nit) |

Not formalized: Remark A.1 (an approximation; Table 6 reproduced in Python), Table 2 (the
hypotheses enter only through levels and powers), the simulations (Tables 3–5, Appendix C and
Table 9), and Appendix D.

## Verified versus suspected

Verified in Lean and in Python: every counterexample and every repair above, the event-level
proofs of Lemmas 3.1, 3.2, A.1 and A.2 and Proposition 3.1, and the Table 7 and 8 inequalities.
Verified in Python only: Table 6, Figure 2's margin, three simulation entries and the normal
realizations. Checked by reading only: the typos, the captions, the "only 0.02" sentence and the
Nyholt remark (from Nyholt's published formula).
