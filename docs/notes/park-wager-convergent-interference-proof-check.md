# Proof check: Park & Wager, "Treatment effect estimation under convergent network interference" (arXiv:2603.25032)

Lean: `ExperimentLib/Papers/ParkWager/` (namespace `ExperimentLib.ParkWager`), with the general
anonymous-interference setting, the linearization and the HT central limit theorem in
`ExperimentLib/Statistics/DesignBased/AnonymousInterference/` (namespace
`ExperimentLib.Statistics.DesignBased.AnonymousInterference`), which Li & Wager's formalization
also uses (moved out of the paper folder in JRN-755; the old names remain as deprecated aliases in
`Papers/ParkWager/Deprecated.lean`). It has no `sorry`. `#print axioms` on every `Paper.lean` alias and the witness shows only `propext`,
`Classical.choice` and `Quot.sound`. The `ExperimentLib.Papers.ParkWager.+` glob in
`lakefile.toml` builds it. `Paper.lean` indexes the results by the paper's numbering
(`Paper.thm_1_ht`, `Paper.lemma_4`, `Paper.lemma_16_ht`, ...). Python mirror:
`tests/test_exact_park_wager.py` (exact `Fraction` enumeration of Bernoulli designs on small
graphs, and the closed-form moments of the simulation).

Source: arXiv v2 (revised 2026-06-15; v1 2026-03-26), LaTeX source, arXiv non-exclusive
distribution licence 1.0. A copy is in `~/data/experiment-lib/papers/2603.25032/`.
Lemmas, the proposition and the corollary share one counter, and the appendix does not reset it:
Lemmas 1–4, Proposition 5 (`wager_main`), Lemma 6 (`coupling_lemma`), Lemma 7 (`move`),
Corollary 8 (`clarify`), then appendix Lemmas 9 (unnamed), 10 (`interpret`), 11 (`rare`),
12 (`exp`), 13 (`concentration_deg`), 14 (`move_Haj`), 15 (`coupling_lemma_Haj`) and
16 (`permutation`). The earlier Lean (M33) called `interpret` "Lemma 5" and `permutation`
"Lemma 10"; both labels are corrected.

## Summary

The paper is sound as far as it was checked. No numbered result is false. The main finding is
about Theorem 1's proof architecture, not its truth. The paper proves the CLT by a transfer
argument: it couples the deterministic population `(Gₙ, vₙ)` with Li & Wager's random graph
`(Lₙ, ℓₙ)` and borrows their superpopulation CLT. A direct, design-based route also works. It
linearizes `τ̂_HT − τ̄` (Lemma 7), bounds the remainder by Efron–Stein, and applies Lyapunov's
CLT to the independent summands `ψᵢ(Wᵢ − π)`. That route uses only Conditions 1(a) and 3 and the
class `ℱ` up to second derivatives. It needs one more input, that `π(1 − π)(1/n) ∑ᵢ ψᵢ²`
converges. The graphon part of the paper, Lemma 1, Proposition 5, Lemma 6 and Corollary 8,
serves only to identify that limit as `V^HT_{L,ℓ,π}`. Lean proves Theorem 1 for HT in this
form (`tendstoInDistribution_htPW_of_var`), with explicit rates. The identification and the Hájek half are not
formalized.

The other findings are nits and remarks:

- Lemma 2's construction makes self-loops when `L(u, u) = 1`, and self-loops bias HT by `1/n`.
- Lemma 4 keeps cut-norm convergence but can break Condition 3(b).
- The half graph, and all three simulation settings, violate Condition 3(b). The paper says so.
- The Hájek estimator is undefined when every unit lands in one arm.
- `ℱ` asks for third derivatives that are never used.
- The simulation's HT variance is printed as 0.199, but `2395/12000 = 0.19958` rounds to 0.200.

## Setting as formalized

`Statistics/DesignBased/AnonymousInterference/Setting.lean` and `Regularity.lean`; the paper's
self-loop construction is in `Papers/ParkWager/Setting.lean`.

- **Graph and exposure.** `Graph U` is a simple graph given by neighbour sets (symmetric,
  irreflexive). `share G z i = (∑_{j ∼ i} Wⱼ)/degC i` with `degC i = max 1 deg i`, the paper's
  `Rᵢ(Gₙ)`. Outcomes are `fᵢ(Wᵢ, Rᵢ)` (`anonOutcome`).
- **Design.** `bern U π` is i.i.d. Bernoulli(`π`). It is definitionally Causalean's product
  design, so `FiniteDesign.toMeasure` turns it into a product measure for the CLT.
- **Estimators and estimand.** `htPW` is Causalean's `htEst` at constant `π`, and `htPW_eq` is
  the paper's display. `hajekPW` gives an empty arm the value `0`. `adePW` is `τ̄`.
- **Class `ℱ`.** `ClassF C h h' h''`: `h` and `h'` have derivatives `h'` and `h''` within
  `[0, 1]`, and `|h|, |h'|, |h''| ≤ C` there. The paper's order-3 bound is dropped (finding 5).
- **Asymptotics.** Units are `Fin n`. Convergence in distribution is Mathlib's
  `TendstoInDistribution`, under `(bern (Fin n) π).toMeasure` for each `n`, to `Z` with
  `HasLaw Z (gaussianReal 0 V)`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.1 | HT display; HT unbiased for the ADE | As stated (on a simple graph) | `htPW_eq`, `htPW_unbiased`, `adePW_eq_ade` |
| Def 1 | convergence of `(aₙ, bₙ)` under SUTVA | Not formalized | — |
| Def 2 | cut norm | As stated, for step functions on the `n × n` grid | `cutNorm`, `le_cutNorm`, `abs_bilinear_le_cutNorm` |
| Def 3 | graph convergence at scale `ρₙ` | Used as a hypothesis | `perturb_tendsto` (hypothesis `hA`) |
| Remark after Def 3 | `‖Aₙ‖₁/ρₙ → ‖L‖₁` | Partial: for step kernels `Lₙ` | `edgeDensity_tendsto` |
| Def 4 | convergence of `(Gₙ, vₙ)` | Not formalized | — |
| Lemma 1 (`random_order`) | `(Lₙ, ℓₙ)` converges a.s. | Not formalized | — |
| Remark after Lemma 1 | Erdős–Rényi special case | Not formalized | — |
| Lemma 2 (`det_point`) | `Gₙ(i, j) = L(i/n, j/n)` converges in `L¹` | Partial: the construction only; it can make self-loops (finding 2) | `graphonMatrix`, `graphonMatrix_diag`, `loop_ht_bias` |
| §3.1.2 | half graph is Lemma 2's construction and converges in `L¹` | Construction as stated; the `L¹` limit not formalized; it fails Condition 3(b) | `graphonMatrix_half`, `halfGraph_first`, `halfGraph_last` |
| Lemma 3 (`thinning`) | random thinning converges a.s. | Not formalized | — |
| Lemma 4 (`perturb`) | `o(n²ρₙ)` edits keep convergence | As stated, with a finite form | `perturb_finite`, `perturb_tendsto`; can break 3(b): `gap_witness`, `gap_sequence` |
| Remark after Cond 3 | dense case: Condition 3(a) automatic | As stated | `sum_deg_pow_four_le` |
| Remark after Cond 3 | dense case: Condition 2(a) automatic | Not formalized (graphon side) | — |
| Thm 1 (`Main`), HT | `√n(τ̂_HT − τ̄) ⇒ N(0, V^HT)` | Conditional: proved with `π(1−π)(1/n)∑ψᵢ² → V` as a hypothesis, under Conditions 1(a) and 3 only; `V = V^HT` not formalized | `tendstoInDistribution_htPW_of_var`; steps `tendstoInDistribution_of_linear`, `n_E_remHT_sq_le`, `sum_psi_four_le`; witness `Witness.tendstoInDistribution_htPW_complete` |
| Thm 1, Hájek | `√n(τ̂_Haj − τ̄) ⇒ N(0, V^Haj)` | Not formalized (finding 4 on the empty arm) | `permutation_law_hajek`, `d3_eq`, `d3_bound` (pieces only) |
| Thm 1, first moment | `τ̂_HT − τ̄ → 0` | As stated (consequence), under growing minimum degree | `ht_consistent`, `var_htPW_le_minDeg` |
| Prop 5 (`wager_main`) | Li & Wager's Theorem 4 | Cited, not formalized | — |
| Lemma 6 (`coupling_lemma`) | the two populations agree to `o_p(n^{-1/2})` | Not formalized | — |
| Lemma 7 (`move`), HT | `τ̂ − τ̄ = (1/n)∑ψᵢ(Wᵢ − π) + o_p(n^{-1/2})` | As stated, and stronger: for a deterministic population, under Conditions 1(a) and 3 only (not 1(b) or 2), with the quantitative bound `n E[rem²] = O(1/(nρₙ))`, which implies the paper's `o_p(n^{-1/2})` by Markov's inequality | `htPW_decomp`, `E_remHT_sq_le`, `n_E_remHT_sq_le` |
| Cor 8 (`clarify`) | conditional CLT for a.e. `(Lₙ, ℓₙ)` | Not formalized | — |
| §4.2 | `V^HT ≥ V^Haj` iff `(E[R+Q])² ≥ (E Q)²`; `Q = 0` favours Hájek; HT can win | As stated | `vHT_sub_vHaj`, `vHaj_le_vHT_iff`, `vHaj_le_vHT_of_Q_zero`, `vHT_lt_vHaj_witness` |
| §5 | limiting variances `/n` are 0.199 (HT), 0.021 (Hájek) | HT is `2395/12000 ≈ 0.19958`, which rounds to 0.200 (nit); Hájek `64/3000 ≈ 0.0213` as stated | Python: `test_simulation_variances` |
| Lemma 9 | SUTVA convergence gives `Fₙ ⇒ F` | Not formalized | — |
| Lemma 10 (`interpret`) (a) | `ρₙ ≥ n^α` eventually | As stated, from `log ρₙ/log n > α` eventually | `interpret_a` |
| Lemma 10 (b), (c) | restate Condition 3 | Definitions | hypotheses `h3b`, `h3a` of `tendstoInDistribution_htPW_of_var` |
| Lemma 10 (d), (e) | Cauchy–Schwarz chain | As stated | `sum_sq_le_of_sum_pow_four_le`, `sum_le_of_sum_pow_four_le`, `sum_degC_le_of_sum_pow_four_le` (formerly `interpret_d`, `interpret_e`, `interpret_de`) |
| Lemma 11 (`rare`), 12 (`exp`), 13 (`concentration_deg`) | degree facts for `Lₙ` | Not formalized (random-graph side); Lemma 12's `E[deg]^k` should read `E[deg^k]` (nit) | — |
| Eq. (`useful`) | `∑ᵢⱼ γᵢⱼ = ∑ₖ degₖ²` | As stated | `sum_gamma_eq`, `sum_gamma_le` |
| Lemma 14 (`move_Haj`) | Hájek linearization | Not formalized | — |
| Lemma 15 (`coupling_lemma_Haj`) | Hájek coupling | Partial: the `D₃` factorization and bound | `d3_eq`, `d3_bound` |
| Lemma 16 (`permutation`) | relabeling leaves the laws unchanged | As stated | `htPW_relabel`, `hajekPW_relabel`, `adePW_relabel`, `permutation_law_ht`, `permutation_law_hajek` |

Witness: `Witness.lean` instantiates `tendstoInDistribution_htPW_of_var` on the complete graph `Kₙ`, `π = 1/2`,
`fᵢ(1, x) = x`, `fᵢ(0, x) = 0` (in `ℱ` with `C = 1`), `ρₙ = 1`, `C′ = 1`, `c′ = 1/2`. For
`n ≥ 2`, `ψᵢ = 1 + (n − 1)/(n − 1) = 2`, so the variance hypothesis holds with `V = 1`, and
`√n(τ̂_HT − τ̄) ⇒ N(0, 1)` (`tendstoInDistribution_htPW_complete`). This matches the paper's `V^HT` for `L ≡ 1`:
`R = 1`, `Q = 1`, `π(1 − π)(R + Q)² = 1`.

## Findings

1. **Theorem 1 has a direct design-based proof; the graphon part only identifies the variance
   (remark, with a corrected statement).** Set `ψᵢ = fᵢ(1, π)/π + fᵢ(0, π)/(1 − π) +
   ∑_{j ∼ i} (fⱼ′(1, π) − fⱼ′(0, π))/dⱼ`, the paper's Lemma 7 coefficient. Lean proves the
   following for every deterministic population.
   - **Remainder.** By Efron–Stein over single flips, with the Taylor bounds from `ℱ`:
     `n E[(τ̂_HT − τ̄ − (1/n)∑ψᵢ(Wᵢ − π))²] ≤ 4[(A² + 4W²C²)/δ + A² ∑ₖ dₖ/(nδ²) +
     10 W²C² ∑ₖ dₖ²/(nδ³)]`, where `W = 1/π + 1/(1 − π)`, `A = CW` and `δ` is the minimum
     degree (`E_remHT_sq_le`). Under Condition 3, with Lemma 10(d), (e), this is
     `≤ 4M₁/(nρₙ)` (`n_E_remHT_sq_le`). It vanishes under Condition 1(a).
   - **Lyapunov.** `|ψᵢ| ≤ CW + 2C dᵢ/δ`, so `(1/n²)∑ψᵢ⁴ ≤ M₂/n` under Condition 3
     (`sum_psi_four_le`).
   - **CLT.** PaperLib's Lyapunov CLT for the triangular array `ψᵢ(Wᵢ − π)/√n` and its Slutsky
     lemma for varying measures give `√n(τ̂ − τ̄) ⇒ N(0, V)` whenever
     `π(1 − π)(1/n)∑ψᵢ² → V` (`tendstoInDistribution_of_linear`, `tendstoInDistribution_htPW_of_var`).

   Neither Condition 1(b) nor Condition 2 is used by the direct route. The paper uses them for
   the coupling (Lemmas 6 and 11–13) and for identifying `V`: Condition 2(b) bounds the
   denominator `∫ L(u, Uⱼ) du` in `𝒬ᵢ` below, and Condition 2(a) is the moment condition that
   makes `E[(ℛᵢ + 𝒬ᵢ)²]` finite. This is a stronger statement than the
   HT half of Theorem 1 in one direction: under Conditions 1(a) and 3, every subsequence along
   which `(1/n)∑ψᵢ²` converges has a Gaussian limit, with no convergence assumption on
   `(Gₙ, vₙ)`. It is weaker in the other, since it does not say what the limit is. The paper's
   contribution beyond this is the identification `V = V^HT_{L,ℓ,π}`.
2. **Lemma 2's construction can create self-loops (nit).** `Gₙ(i, j) = L(i/n, j/n)` puts
   `L(i/n, i/n)` on the diagonal (`graphonMatrix_diag`). Anonymous interference with a self-loop
   lets `Rᵢ` depend on `Wᵢ`, and then `τ̄` is no longer the estimand of HT. With `L ≡ 1` and
   `fᵢ(w, x) = x`, `τ̄ = 0` but `E[τ̂_HT] = 1/n` (`loop_ht_bias`). After scaling by `√n` this
   bias is `1/√n → 0`, so in this example the CLT survives. Theorem 1 assumes a simple graph, so
   it does not cover this case. The estimand is still not the one HT targets,
   and the construction should zero the diagonal, as the half-graph example does with
   `1{u ≠ v}`.
3. **Condition 3(b) is fragile, and the examples violate it (remark).** The paper lists 3(b)
   separately and never claims that cut-norm convergence implies it; this records how far apart
   the two are.
   - Lemma 4 allows `o(n²ρₙ)` arbitrary edits. Deleting the `n − 1` edges at one vertex of `Kₙ`
     keeps `‖Bₙ − 1‖_□ → 0` but leaves an isolated vertex, so `min deg = 0` (`gap_witness`,
     `gap_sequence`). Convergence in the paper's sense therefore does not carry Condition 3(b),
     which Theorem 1 needs separately.
   - The half graph has a vertex of degree 1 (`halfGraph_first`). The paper's §5 says all three
     settings violate Conditions 2(b) and 3(b).
4. **The Hájek estimator is undefined when one arm is empty (nit).** `∑Wᵢ ∈ {0, n}` has
   probability `πⁿ + (1 − π)ⁿ`, which is exponentially small, so the CLT is unaffected under any
   convention. The Lean `hajekPW` uses `0` for an empty arm.
5. **`ℱ` asks for more smoothness than is used (remark).** The class bounds `|f^{(k)}|` for
   `k ≤ 3`. The Lean proof uses `k ≤ 2` (`ClassF`, `taylorFlip_of_classF`), and so does the
   paper's own linearization (second-order Taylor). The third derivative is never used.
6. **Simulation variance rounding (nit).** With `R = 16U + 15`, `Q = −4 log(1 − U)` and
   `π = 1/2`, `E[(R + Q)²] = 2395/3` and `V^HT = 2395/12 ≈ 199.58`. Divided by `n = 1000` this
   is `0.19958`, printed as 0.199; it rounds to 0.200. `V^Haj = 64/3 ≈ 21.33` gives the printed
   0.021 (`test_simulation_variances`).
7. **Lemma 12's display (nit).** The proof writes `E[deg_{Lₙ}(i)]^k ≤ V_k(nρₙ)^k` and then uses
   it as a bound on `E[deg^k]`. The intended statement is `E[deg^k]`.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Thm 1 (HT) | conditional | remark | A direct design-based route proves the CLT under Conditions 1(a) and 3 with the variance limit as a hypothesis; the identification of `V` is not formalized (finding 1). |
| Lemma 7 (HT) | asStated | remark | Proved with fewer conditions and an explicit rate (finding 1). |
| Lemma 2 | partialProof | nit | The construction makes self-loops when `L(u, u) = 1`; the CLT is unaffected in the example (finding 2). |
| Lemma 4 | asStated | remark | Cut-norm convergence survives the perturbation, Condition 3(b) need not (finding 3). |
| §3.1.2 half graph | partialProof | remark | Fails Condition 3(b), as the paper says (finding 3). |
| Thm 1 (Hájek) | notFormalized | nit | Undefined when one arm is empty (finding 4). |
| §2.1 class `ℱ` | asStated | remark | Third derivatives are never used (finding 5). |
| §5 simulations | notFormalized | nit | HT's `0.19958` is printed as 0.199 (finding 6; Python). |
| Lemma 12 | notFormalized | nit | `E[deg]^k` for `E[deg^k]` (finding 7). |

## Hypotheses added

- **Variance convergence** (Theorem 1): `π(1 − π)(1/n)∑ᵢ ψᵢ(Gₙ, vₙ)² → V`. This replaces the
  convergence `(Gₙ, vₙ) →^{ρₙ} (L, ℓ)` and Condition 2. The paper derives it from them through
  Lemma 6 and Proposition 5 (finding 1).
- **`ρₙ > 0`** for every `n`. The paper takes `ρₙ ∈ (0, 1]`. The upper bound is not needed.
- **Conditions 3(a), 3(b) with explicit constants, eventually.** The paper's `O(·)` and `Ω(·)`
  are written as `∑dᵢ⁴ ≤ C′n⁵ρₙ⁴` and `minᵢ dᵢ ≥ c′nρₙ` for large `n`.
- **Lemma 10(a).** It is stated from `log ρₙ/log n > α` eventually. Condition 1(b) gives such an
  `α > −1` by the definition of `liminf`; that step is not formalized.

## Not formalized

- **The identification `V = V^HT_{L,ℓ,π}` in Theorem 1.** It needs graphons on `[0, 1]²`, cut
  distance with measure-preserving relabelings, Li & Wager's Theorem 4 (Proposition 5), the
  coupling of Lemma 6 and the a.s. results for `G(n, L, ρₙ)` (Lemmas 1, 3, 11–13). None of this
  exists in Mathlib or PaperLib. The witness and the §4.2 comparison check the variance formula
  in finite cases.
- **Theorem 1 for Hájek.** It is a ratio estimator, so it needs a delta-method linearization
  (Lemma 14) with the empty-arm event. Only the relabeling law and the `D₃` bound are formalized.
- **Definitions 1 and 4 and Lemma 9** (SUTVA convergence). These are measure-theoretic
  statements about `L¹` convergence of step functions and weak convergence of `Fₙ`.
- **Lemmas 1, 3 and Corollary 8** (random graphs, a.s. convergence), the Erdős–Rényi remark, and
  the `L¹` convergence in Lemma 2 and the half-graph example (Riemann integrability).
- **Condition 2 and its dense-case remark**, which are statements about the kernel `L`.
- **The simulations.** Only the limiting variances are checked, in Python.

## Modules

In `Statistics/DesignBased/AnonymousInterference/`, shared with Li & Wager:

- `Setting.lean`: Bernoulli design, `share`, HT, Hájek, ADE, unbiasedness.
- `Degrees.lean`: eq. (`useful`), Lemma 10 (d), (e).
- `LinearStat.lean`: moments of `(1/n)∑cᵢ(Wᵢ − π)`, `E[(Rᵢ − π)²]`, the HT weight.
- `Regularity.lean`: the class `ℱ` and its Taylor bounds.
- `Linearization.lean`: Lemma 7 for HT, exact decomposition and Efron–Stein bound.
- `CLT.lean`: the CLT for statistics close to a linear form (Lyapunov, then Slutsky).
- `HTCLT.lean`: the rates under Conditions 1(a) and 3, and `tendstoInDistribution_htPW_of_var`.
- `Examples.lean`: the `Kₙ` population with `fᵢ(1, x) = x`, `fᵢ(0, x) = 0` (`shareOutcome`).

`Graph.complete` is in `Core/GraphExamples.lean` and `Pr_le_E_sq` in
`Statistics/DesignBased/Variance.lean`. In `Papers/ParkWager/`:

- `Setting.lean`: Lemma 2's matrix and the self-loop bias.
- `Relabel.lean`: Lemma 16.
- `Degrees.lean`: the minimum degree, `lwRemainder`, relabeling invariance.
- `LinearStat.lean`: the `D₃` factorization.
- `CutNorm.lean`: Definition 2, Lemma 4.
- `Gaps.lean`: the 3(b) gap and the half graph.
- `LimitVariance.lean`: §4.2.
- `Consistency.lean`: the first-moment form of Theorem 1 (HT consistency).
- `Remarks.lean`: edge densities, dense Condition 3(a), Lemma 10(a).
- `Witness.lean`: `Kₙ` witness for Theorem 1.
- `Paper.lean`: aliases by paper numbering.
- `Deprecated.lean`: the old `ExperimentLib.ParkWager` names of the moved declarations.

## Re-check of the triage

`formalization-triage-2026-12.md` judged Theorem 1 out of reach ("only small pieces"). That held
for the paper's transfer proof, which needs the graphon machinery. It does not hold for a
design-based core. PaperLib's Lyapunov CLT (`tendstoInDistribution_sum_of_lyapunov`) and Slutsky
for varying measures (`tendstoInDistribution_of_tendsto_measure_dist_ge`), Causalean's
`FiniteDesign.toMeasure` bridge and product-measure independence, and the Efron–Stein bound
`lw_var_le_sum_flip` from `LiWager/Tools.lean` together prove Theorem 1 up to the identification of the
variance. The Rinott dependency-graph bound and `GrowingDegreeCLT` were not needed: after
linearization the summands are independent.

## Verification

- `lake build` (full) succeeds; logs `~/data/experiment-lib/pw-*.log`.
- `#print axioms`: script and log in `~/data/experiment-lib/` (`pw-axioms.lean`,
  `pw-axioms.log`); every alias and the witness show only `propext`, `Classical.choice` and
  `Quot.sound`.
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_park_wager.py`: 35
  passed.
