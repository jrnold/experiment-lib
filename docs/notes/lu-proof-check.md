# Proof check: Lu, Shi, Fang, Zhang & Ding, "Design-based causal inference in bipartite experiments" (arXiv:2501.09844)

Lean: `ExperimentLib/Papers/LuShiFangZhangDing/` (namespace
`ExperimentLib.LuShiFangZhangDing`). Sorry-free; `#print axioms` on all 198 theorems,
lemmas, definitions and aliases shows only `propext`, `Classical.choice` and `Quot.sound` (six
definitions use only `propext` and `Quot.sound`). Built by the
`ExperimentLib.Papers.LuShiFangZhangDing.+` glob in `lakefile.toml`; `ExperimentLib.lean`
does not import it. `Paper.lean` indexes the numbered results by the paper's numbering
(`Paper.thm_3_3_a`, `Paper.lemma_4_1`, `Paper.example_4_counterexample`, ...). Python mirror:
`tests/test_exact_lu.py` (exact `Fraction` enumeration of Bernoulli designs on random overlapping
graphs).

Source: arXiv v2 (the latest version on 2026-12-10), LaTeX source
(`~/data/experiment-lib/papers/2501.09844/tex/main_and_supp_no_format.tex`), licence
CC BY-NC-SA 4.0. Numbering was read from a compiled `.aux`
(`~/data/experiment-lib/lu-scratch/texbuild/`). Theorems, lemmas, propositions,
remarks and definitions are numbered within sections (A, B, C in the supplement). Assumptions,
examples and equations have global counters, so the unit and cluster examples are **Examples 4
and 5**, the `Λ` matrices are eq. (1), `v_n` is eq. (2), the equality condition of Theorem 3.3 is
eq. (4), and the positive-semidefiniteness result is **Proposition C.1**. Supplement equations
restart at A.1 and run on across sections (B.6, B.9, C.25, ...).

## Summary

The finite-population algebra behind the paper is correct: the variance `v_n` of eq. (2) is the
exact variance of the HT linearization, `v_{n,UB} ≥ v_n` with the stated equality condition
(Theorem 3.3(a)), `Λ₁`, `Λ₀` and the block matrix `Λ` are positive semidefinite (Proposition C.1),
Lemma 4.1 holds, Lemma B.1 holds, and Theorem 3.1 holds with an explicit Chebyshev bound.

Findings (an independent review confirmed findings 1–6 by its own exact enumeration):

1. **Examples 4 and 5 print the wrong sign (moderate).** Both reductions of `v_n` print
   `{Ỹᵢ(1)/p − Ỹᵢ(0)/(1 − p)}²`; the paper's own eq. (2) (with `+2Ỹ(1)ᵀΛ_τỸ(0)`, also used in the
   supplement proof) gives `+`.
2. **`v̂₁` can be negative (minor).** So `v̂_{n,UB} = (v̂₁^{1/2} + v̂₀^{1/2})²` is undefined on an
   event of positive probability in finite samples.
3. **Example 4 (continued) misses a degenerate case (minor).**
4. **Remark 4.2 needs every outcome unit to have an intervention unit (minor).**
5. **Theorem 3.3(b) is underspecified (minor, not formalized).** The proof uses a non-degeneracy
   condition (the probability limits of `v̂₁`, `v̂₀` of order `D/n`) that the statement does not
   list.
6. **"PSD ensures solutions exist" (§4.1) is imprecise, not wrong.** Positive semidefiniteness of
   `Ω_{n,xx}` makes every solution of the first-order condition a maximum. Solvability comes from
   `c ⊥ ker Ω_{n,xx}` (`cvec_orth_ker`), which holds here because `n⁻² cᵀw` is a covariance with a
   zero-variance variable.
7. **Two supplement typos in proofs (nits)**: a stray `−` in the proof of Lemma 4.1 and `v_n`
   for `v_{n,UB}` at the end of the proof of Theorem 3.3(a).

Confirmed as stated: `Λ_τ` is not positive semidefinite in general (`lamT_not_psd`).

## Setting as formalized

Intervention units `N` and outcome units `M` are finite types; `S : M → Finset N` is `𝒢_{+i}`.
The design is PSIM's Bernoulli design `bern p` (a product of coins). Only `Y(𝟏)` and `Y(𝟎)` enter
`τ`, `τ̂` and every result, so the potential outcomes are two vectors `y1`, `y0` (Assumption 1 is
not needed as a definition). `allA S a i` is `T_i` (`a = true`) or `C_i`; `ipw = allA/π^{|S i|}`;
`ht` is the HT mean, `muHat` the Hájek mean, `tauHat = μ̂₁ − μ̂₀`. `lam S p a` is `Λ₁`/`Λ₀`,
`lamT S` is `Λ_τ`, `vQ x y = n⁻²(xᵀΛ₁x + yᵀΛ₀y + 2xᵀΛ_τy)`, `vN = vQ` at the centred outcomes.
Asymptotic results take a sequence `Exp` of finite experiments. Covariates are `X : Matrix M ι ℝ`
with centred columns.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Examples 1–3 | motivating applications | prose | not formalized |
| Assumptions 1–5 | interference, Bernoulli, bounded outcomes, `S = O(1)`, `D = o(n)`, sparsity | definitions / hypotheses | `bern`; hypotheses `hB`, `hS`, `hD`; Assumption 5 unused |
| §3.1 | `E T_i = p^{G_{+i}}`, HT unbiased | correct | `E_allA`, `E_allA_mul`, `E_ht`, `E_ht_sub` |
| Theorem 3.1 | consistency of `τ̂` | correct | `pr_abs_tauHat_sub_tau_ge_le` (explicit `(64B²/ε² + 4)(κ₁ + κ₀) S D / n`), `tendstoInProb_tauHat` |
| Eq. (2) | `v_n` | correct: exact variance of the linearization | `Var_ht_sub` |
| Theorem 3.2 | CLT for `τ̂` | not formalized (martingale CLT); a substitute Kolmogorov bound for the linearization, aliased `Paper.thm_3_2_substitute_linearization`, `_rate`, `_limit` | `ht_kolmogorov_of_bound`, `ht_kolmogorov`, `ht_kolmogorov_rate`, `ht_clt`, `ht_lin_kolmogorov` |
| Example 4 | `v_n` for unit randomization | sign error (finding 1) | `vQ_unit_eq` (corrected), `printed_sign_counterexample` |
| Example 5 | `v_n` for cluster randomization | sign error (finding 1) | `vQ_clusterS_eq` (corrected), `printedVQ_sub_vQ` |
| Remark 3.1 | super-population interpretation | not formalized | — |
| Theorem 3.3(a) | `v_{n,UB} ≥ v_n`, equality iff (4) | correct | `vN_le_vUB_and_eq_iff`, exact gap `vUBQ_sub_vQ`, `abs_qf_lamT_le` |
| Theorem 3.3(b) | `v̂_{n,UB}/v_{n,UB} → 1` | underspecified (finding 5); finite core only | `E_vhatO`, `E_vhatCons_ge`; `vhat_neg`, `pr_vhat_neg` (finding 2) |
| §3.4 prose | `Λ_τ` need not be PSD | correct | `lamT_not_psd` |
| Example 4 (continued) | condition (4) iff `Ỹ(1) = ζ₁Ỹ(0)`, `ζ₁ > 0` | misses degenerate case (finding 3) | `proportional_degenerate_counterexample` |
| Example 5 (continued) | cluster analogue | same degenerate case (cluster totals) | not separately formalized |
| Proposition 4.1 | consistency of `τ̂(β₁, β₀)`; variance `v_n(β₁, β₀)` | correct (consistency and exact variance) | `pr_abs_tauHatAdj_sub_tau_ge_le`, `tendstoInProb_tauHatAdj`, `var_adj_lin`; the CLT part is not formalized (`ht_kolmogorov` applies to the pseudo-outcomes) |
| Lemma 4.1 | `L = −n⁻²βᵀΩβ + 2n⁻²cᵀβ` | correct | `gain_eq_quadratic` |
| §4.1 prose | `Ω` PSD; solutions exist; `L(β̃) ≥ L(0, 0) ≥ 0`, `v_n(β̃) ≤ v_n` | correct; "PSD ensures existence" imprecise (finding 6) | `omega_posSemidef`, `normal_eq_max`, `L_le_vN`, `cvec_orth_ker` |
| Theorem 4.1 | feasible `β̂` | asymptotic, not formalized; finite core | `E_ipwQuad`, `E_chat` |
| Remark 4.1 | choice of objective | prose | — |
| Remark 4.2 | `τ̂` is a WLS coefficient | needs no isolated outcome units (finding 4) | `wlsCoef_eq_tauHat`, `wlsCoef_isolated_counterexample` |
| Def. A.1, Lemma A.1, Theorem A.1, Prop. A.1 | random polynomials, martingale CLT | not formalized | — |
| Lemma B.1 | double-sum bound | correct | `abs_qf_lam_le` |
| Lemma B.2 | mean (B.6) and variance (B.7) bounds | mean correct; variance not formalized | `abs_E_ipwQuad_le` |
| Eq. (B.9) | `μ̂_a − μ_a = ĤT_a(Y − μ_a)/ĤT_a(1)` | correct | `muHat_sub_mean` |
| Proposition C.1 | `p^{−[Θ]}`, `(1 − p)^{−[Θ]}`, block `Λ` PSD | correct | `posSemidef_powTheta`, `posSemidef_lamBlock` (block matrix `Λ = n²·Cov` of the HT means) |

## Findings

1. **Examples 4 and 5, sign error (moderate).** Reading: `v_n` as defined in eq. (2), which has
   `+2Ỹ(1)ᵀΛ_τỸ(0)`; the supplement's proof of Theorem 3.2 uses the same sign, and it is the
   variance of `ĤT₁ − ĤT₀` (`Var_ht_sub`), in line with Neyman's formula. For unit (or cluster)
   randomization the reduction is `n⁻² p(1 − p) ∑_k {∑_{i∈k} (Ỹᵢ(1)/p + Ỹᵢ(0)/(1 − p))}²`
   (`vQ_clusterS_eq`, `vQ_unit_eq`). The printed minus form differs by
   `−4n⁻² ∑_k (∑_{i∈k} Ỹᵢ(1))(∑_{i∈k} Ỹᵢ(0))` (`printedVQ_sub_vQ`). Counterexample
   (`printed_sign_counterexample`): two units, `p = 1/2`, `Y(1) = Y(0) = (1, −1)` (no effect): `v_n = 2`,
   which is the exact variance, while the printed formula gives `0`. Severity moderate: the
   theorems use eq. (2) and are unaffected, but a reader computing the variance from the examples
   (or checking against Miratrix et al.) gets a wrong value, too small when the arms are positively
   correlated. The claimed agreement with Miratrix et al. and Su & Ding holds for the corrected form.
2. **`v̂₁ < 0` (minor).** `v̂₁` reweights `Λ₁` by `1/p^{|𝒢_{+i} ∪ 𝒢_{+j}|}` and centres at the
   random `μ̂₁`, so it need not be non-negative though `Λ₁` is PSD. Witness (`vhat_neg`,
   `pr_vhat_neg`): `𝒢_{+0} = {0}`, `𝒢_{+1} = {1, 2}`, `𝒢_{+2} = {0, 1, 2}`, `p = 1/2`,
   `Y(𝟏) = (0, 0, 1)`, all units treated (probability `1/8`): `μ̂₁ = 4/7`, `v̂₁ = −40/441`. Python
   finds no negative value with two intervention units and two outcome units. Severity minor: under
   the paper's asymptotics the event's probability should vanish, but an implementation must
   truncate (`max(v̂₁, 0)`) or use the conservative `2(v̂₁ + v̂₀)` with known means
   (`E_vhatCons_ge`: its mean exceeds `v_n` by `(√v₁ − √v₀)² + (v_{n,UB} − v_n)`).
3. **Example 4 (continued), degenerate case (minor).** Reading: "equivalent to
   `Ỹ(1) = ζ₁Ỹ(0)` for some `ζ₁ > 0`". With `Ỹ(0) = 0 ≠ Ỹ(1)` condition (4) holds (`0 = √q₁·0`)
   and `v_{n,UB} = v_n`, but no `ζ₁` exists (`proportional_degenerate_counterexample`). Correct
   statement: one of `Ỹ(1)`, `Ỹ(0)` is a non-negative multiple of the other. The same applies to
   the cluster totals in Example 5 (continued).
4. **Remark 4.2 (minor).** Reading: the coefficient of `T_i` in a WLS regression of `Y_i` on
   `(1, T_i)` with weights `T_i/p^{G_{+i}} + C_i/(1 − p)^{G_{+i}}` is the difference of the
   weighted means of `Y` over `T_i = 1` and `T_i = 0` (`wlsCoef`). It equals `τ̂` when every
   `𝒢_{+i}` is nonempty (`wlsCoef_eq_tauHat`). An isolated outcome unit has `T_i = C_i = 1`: it enters
   both Hájek means but only the treated group of the regression, with weight 2. Counterexample
   (`wlsCoef_isolated_counterexample`): `𝒢 = (∅, {0}, {1})`, `p = 1/2`, `Z = (1, 0)`, `Y = (1, 0, 0)`:
   coefficient `1/2`, `τ̂ = 0`. The paper never rules out isolated outcome units (`G_{+i} = 0`).
   The counterexample relies on two conventions: the empty product, so `T_i = C_i = 1` when
   `𝒢_{+i} = ∅` (the paper defines `T_i = ∏_{k∈𝒢_{+i}} Z_k` in §3.1 and does not treat the empty
   case), and an implicit intercept in the regression (the remark names only `T_i` as a
   regressor; without an intercept the coefficient is a different quantity).
5. **Theorem 3.3(b) (minor, underspecified).** Not formalized; noted from the proof.
6. **§4.1 existence (imprecise).** See summary.
7. **Two supplement typos (nits).** In the proof of Lemma 4.1 (supplement, "Proof of Lemma 4.1"),
   the display for `n²v_n(β₁, β₀)` has `−{Ỹ(𝟎) − Xβ₀}ᵀΛ₀{Ỹ(𝟎) − Xβ₀}`; eq. (5) and the rest of
   the proof use `+`, and `gain_eq_quadratic` holds with `+`. In the proof of Theorem 3.3(a) the chain
   ends `≤ plim(v̂₁) + plim(v̂₀) + 2plim(v̂₁)^{1/2}plim(v̂₀)^{1/2} = plim(v̂) = v_n`; the last
   quantity should be `v_{n,UB}` (the left side is `avar(τ̂) = v_n`). Neither affects a result.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Examples 4, 5 | corrected | moderate | Finding 1: the printed sign gives a wrong variance for the examples; the theorems use eq. (2) and survive. |
| Theorem 3.3(b) | partialProof | minor | Finding 5: the statement omits a non-degeneracy condition its proof uses; only the finite-sample core is proved. |
| Section 3.4, nonnegativity of `v̂₁` | asStated | minor | Finding 2: `v̂₁` can be negative with positive probability, so `v̂_{n,UB}` needs truncation in finite samples. The paper does not claim nonnegativity outright, so the verdict is `asStated`. |
| Example 4 (continued) | falseCounterexample | minor | Finding 3: the stated equivalence misses `Ỹ(0) = 0 ≠ Ỹ(1)`; a counterexample is proved, the repair is stated in the note only. |
| Remark 4.2 | corrected | minor | Finding 4: needs no isolated outcome units; counterexample and repair proved. |
| Section 4.1, existence of solutions | asStated | remark | Finding 6: not an error, "PSD ensures solutions exist" is imprecise; `c ⊥ ker Ω` is what makes it solvable. |
| Lemma 4.1, Theorem 3.3(a) | asStated | nit | Finding 7: a stray sign in the proof of Lemma 4.1, `v_n` for `v_{n,UB}` in the proof of Theorem 3.3(a); the statements hold. Theorem 3.3(a) is tagged `nit` for its proof typo. |
| Theorem 3.2 | notFormalized | none | Not proved as printed; the aliases name the Kolmogorov-bound substitute. |
| Proposition 4.1, Theorem 4.1, Lemma B.2 | partialProof | none | Only the consistency, exact variance, finite-sample cores and mean part are formalized. |

## The CLT bound (a substitute, not Theorem 3.2)

`CLT.lean` writes `L = ĤT₁(x) − ĤT₀(y)` as a sum over outcome units whose `i`-th term reads only
`𝒢_{+i}`, so overlapping neighbourhoods form a dependency graph (Harshaw's
`Saturation.blockDepGraph`) with degree at most `1 + S D` (`depCount_le`; Assumption 5 is not
needed). Rinott's theorem gives, for every `s`,
`|Pr[(L − E L)/√Var L ≤ s] − Φ(s)| ≤ rinottErr(1 + SD, n, B(p^{−S} + (1 − p)^{−S} + 2)/(n√Var L))`
(`ht_kolmogorov`), and if `n Var L ≥ c(1 + SD)` the bound is `C(K, c)√((1 + SD)/n)`
(`ht_kolmogorov_rate`, `ht_clt`). At `x = Ỹ(1)`, `y = Ỹ(0)`, `Var L = v_n` (`ht_lin_kolmogorov`).
The hypotheses are satisfiable with interference: on the witness graph with `Y(𝟏) = (0, 0, 1)`,
`Y(𝟎) = 0`, `v_n = 16/81 > 0` and `n v_n ≥ (16/189)(1 + SD)` (`witness_clt_hyps`, `witness_clt`).
This is complementary to Theorem 3.2, not the same result: it covers the HT linearization, not the
Hájek ratio (the Slutsky step is not formalized), and its condition `n v_n ≳ 1 + SD`,
`D = o(n)` neither implies nor follows from the paper's `m^{−1/2}(D/n)^{−2} v_n → ∞`.

## Witnesses

`Witness.lean`: three intervention units and three outcome units, `𝒢_{+0} = {0}`,
`𝒢_{+1} = {1, 2}`, `𝒢_{+2} = {0, 1, 2}`, `p = 1/2`. Units 1 and 2 have at least two intervention
units each and overlapping neighbourhoods, `S = 3`, `D = 2` (`witness_interference`). Theorem 3.1's
bound is instantiated on it (`witness_pr_tauHat_le_bound`); it carries finding 2. Python checks every
identity and inequality on 12 random graphs with interference, `p ∈ {1/2, 1/3}`.

## Not formalized

- **Theorem 3.2 as printed**, Definition A.1, Lemma A.1, Theorem A.1, Proposition A.1: the
  martingale CLT for random polynomials (Hall & Heyde) is not in Mathlib; replaced by the
  Kolmogorov bound above.
- **Theorem 3.3(b)** and **Theorem 4.1**: ratio consistency and the feasible `β̂` are asymptotic
  statements under conditions not all in the statements (finding 5) and Assumption 6; the
  finite-sample unbiasedness cores are formalized.
- **Lemma B.2, variance part** (eq. (B.7)): a fourth-moment count not needed elsewhere.
- **Existence of `β̃` via the Moore–Penrose pseudoinverse**; `c ⊥ ker Ω` is proved instead.
- **Remark 3.1** (super-population, almost-sure limits), **Remark 4.1**, Examples 1–3, §5–6.

## Modules

- `Setting.lean`: `allA`, `ipw`, `ht`, `muHat`, `tauHat`, `lam`, `lamT`, `qf`, `vQ`, `vN`, `vUB`.
- `Moments.lean`: moments of `T_i`, `C_i`; unbiasedness; covariances; eq. (2).
- `Conservative.lean`: Theorem 3.3(a), Proposition C.1, `v̂` and its mean.
- `Consistency.lean`: Lemma B.1, eq. (B.9), Theorem 3.1.
- `CovAdj.lean`: Proposition 4.1, Lemma 4.1, the oracle optimum, `c ⊥ ker Ω`, Lemma B.2 mean,
  `E_chat`.
- `CLT.lean`: the Kolmogorov bound.
- `Examples.lean`: Examples 4–5 and continuations, `Λ_τ` not PSD, Remark 4.2.
- `Witness.lean`: the interference witness and `v̂₁ < 0`.
- `Paper.lean`: aliases by paper numbering.

## Verification

- `lake build` (full) succeeds; logs `~/data/experiment-lib/lu-*.log`.
- `#print axioms`: `~/data/experiment-lib/lu-axioms.log` (script `LuAxioms.lean`
  beside it); all 198 declarations use only `propext`, `Classical.choice`, `Quot.sound`.
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_lu.py`: 195 passed.

## Licence

CC BY-NC-SA 4.0. Not eligible for formal-papers, which needs CC BY or CC0.
