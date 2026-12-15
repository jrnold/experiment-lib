# Proof check: Wang & Jetsupphasuk, "Causal Inference in Longitudinal Data under Unknown Interference" (arXiv:2106.15074)

Lean: `ExperimentLib/Papers/WangJetsupphasuk/` (namespace `ExperimentLib`; the index
is `ExperimentLib.WangJetsupphasuk.Paper`). It has no `sorry`. `#print axioms` on all 45
`Paper.lean` aliases and witnesses shows only `propext`, `Classical.choice` and `Quot.sound`. The
`ExperimentLib.Papers.WangJetsupphasuk.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_wang_jetsupphasuk.py` (exact `Fraction` enumeration of sequential designs with two
or three units over two periods).

Source: arXiv v5 (submitted 2025-08-25), LaTeX source (`interference.tex` and the supplement
`SM_combined.tex`), arXiv non-exclusive distribution licence 1.0, so the paper is ineligible for
formal-papers. A copy and `SOURCE.md` are in `~/data/experiment-lib/papers/2106.15074/`.
The main text numbers Assumptions 1–6, Proposition 1, Theorems 1–2, Table 1 and equations
(1)–(10); the supplement numbers Assumptions A.1–A.3 and B.4, Lemmas B.1–B.2 (`lemma:ind-A`,
`lemma:cov`), Table C.1 and equations (A.1) and (11). The WIP Lean and the triage note called
Lemma B.1 "Lemma 1".

## Summary

Proposition 1's proof has a gap. Its fifth equality drops the conditioning on `A_j = a` inside
`E[Yᵢ(a, A_{-j}) | V_j, A_j = a]`, citing sequential exchangeability. That step needs the other
units' treatments to be independent of unit `j`'s given `V_j`, and Assumption 1, which is about
potential outcomes, does not give it. What the IPW term identifies in every sequential design is
the g-formula: `E[Yᵢ]` under the intervention `A_j = a`, with every other unit's treatments
responding to it through their confounders. The literal reading of `μ_{i;j}(a)`,
`E[Yᵢ(a, A_{-j})]` with the other units drawn from the policy as is, agrees with it when no other
unit's propensity reads unit `j`'s history. The structural equations (A.1) allow such spillovers,
and then the two disagree (`3/4` against `1/2` in a two-unit example). The paper's phrase
"generated independently from the policy" also admits the nested reading, so the fix may be a
definition rather than an assumption. This is the most important finding (moderate).

Theorem 1's ψ-dependence step is unsupported by the assumptions listed (moderate, by reasoning
only). Its proof also computes the limits with `E[w m m'] = ∑_h m(h)m(h)'`, which holds only for
unstabilized weights `w = 1/e`, so it covers the unstabilized estimator. Eq. (8)'s numerator
carries a subscript `j`; read literally as unit-specific, the WLS fit would target an `s`-weighted
mean (`9/10` against `1/2`), but the usual Cole–Hernán numerator is pooled, and a pooled numerator
gives the AMR (a notational ambiguity, minor). Lemma B.1 is false as stated (Assumption 1 does not
make treatments independent across units); it holds under the structural equations (A.1). The
covariance step in Lemma B.2's one-line aside needs `d_ij > 2d`, not `≥` (nit).

Lean proves Proposition 1 for `T`-period sequential designs with confounder feedback, Lemma B.1,
the saturated MSM and its WLS fit, the centering of Theorem 1 (the population normal equations
under unstabilized weights), the covariance step of Lemma B.2 (corrected), the finite core of
Theorem 2 (`K⁺` makes the HAC estimator conservative), and the welfare identity of Appendix A.2 for
`T = 1`, with a counterexample for each error. The CLT behind Theorem 1 and the limit in Theorem 2
are not formalized: they need a ψ-dependence CLT that the library lacks.

## Setting as formalized

- **Conditioning.** As in the paper, everything is conditional on the non-treatment factors
  `F` (Appendix A.1), so confounders are functions of past treatments and the only randomness is
  the assignment.
- **Sequential designs.** `SeqDesign U T`: in period `t`, each unit draws its treatment from a
  kernel `κ k t ω` that reads the first `t` periods of the whole history `ω`, independently across
  units given the past. Assumption 3 is the adaptedness field; Assumption 2 is `SeqDesign.Positive`
  (every kernel nonzero). The propensity `e_k(a; V_k)` is the product of `k`'s own kernels
  (`SeqDesign.prop`). Kernels may read other units' histories, which covers confounder spillovers
  and the treatment diffusion of Assumption A.1.
- **One draw per unit.** For product designs and Bernoulli designs (`WangJetsupphasuk.lean`), a
  unit's treatment is a draw from a finite set, which may be a whole history.
- **Estimands.** `proxAvg`, `margPO`, `amrUnit` and `amr` are eqs. (3)–(4) with `μ_{i;j}(a) =
  E[Yᵢ(a, A_{-j})]`, the literal reading. With `Ω_j = {j}` the AMR contrast is Causalean's `EATE`
  and the IPW contrast is Causalean's `htEst`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (4) | the AMR | As stated; bridges to EATE and AOE | `amr_self_sub_eq_EATE`, `amr_univ_sub_eq_aoe` |
| Eq. (5), Table 1 | saturated MSM; `β(d)` in terms of the AMRs | As stated | `msmEval_bijective`, `msm2_values`, `msm2_eq_iff`; witness `witness_msm2_interaction` |
| Prop 1 (eq. (7)) | `μ(a; d) = (1/N)∑ E[1{A_j = a}μ_j(d)/e_j]` | Conditional: the proof's fifth equality needs `A_{-j} ⊥ A_j \| V_j` (finding 1) | `E_ipw_seq_eq_E_doSet`, `E_ipw_seq_eq_E_update_of_noFeedback`, `E_ipwAMRseq_eq_amr`, `E_ipwAMR_prod_eq_amr`, `ipw_identity_iff`, `ipw_seq_update_fails_diffusion`, `ipwAMR_unbiased_fails_complete`; witness `witness_ownPastSeq_ipwAMR` |
| Assumption A.1 | identification with treatment diffusion | Conditional (finding 1) | `E_ipw_eq_E_do` |
| Eq. (8), Algorithm 1 | WLS with stabilized weights | Corrected: notational ambiguity (finding 2) | `stab_ratio_sub_mean`, `stab_ratio_eq_amr_of_const`, `wj_stabilized_counterexample`, `wls_saturated`; witness `witness_wls` |
| Lemma B.1 | `E[f(Aᵢ)f(A_j)/(eᵢe_j)]` factors | **Corrected** (finding 3) | `E_div_prop_mul_prop_seq`, `E_div_prop_seq`, `E_mul_div_ownProb_prod`, `ipw_pair_factor_fails_complete`; witness `witness_diffDesign_E_div_prop` |
| Thm 1 | `√N(β̂ − β) ⇒ N(0, Σ)` | Partial: the centering (`E_gram_seq`, `E_num_seq`), for unstabilized weights; the CLT is not formalized (findings 2, 5, 7) | `E_gram_seq`, `E_num_seq`, `msm_normal_eq_of_saturated` (algebra), `wj_gram_inv`, `msm2_limit_mulVec_eq`, `appendix_beta_swapped`; witness `witness_ownPastSeq_ipwAMR` |
| Lemma B.2 | LLN for `Qᵢ` and `ZᵢYᵢ` | Partial: the covariance step, corrected (finding 4); the LLN is not formalized | `wj_cov_Q_zero`, `wj_covQ_counterexample`, `ipwAMR_eq_sum_qWeight`; witness `witness_cov_qWeight_far_zero` |
| Eq. (9) | plain HAC can be anticonservative | As stated | `hac_plain_anticonservative` |
| Thm 2 | `lim Σ̂⁺ ⪰ Σ` | Partial: the finite core (finding 6) | `hacEst_posPart_conservative`, `hac_conservative`, `posPart_posSemidef`, `posPart_sub_posSemidef`, `E_hacEst`; witness `witness_hacEst_conservative` |
| Appendix A.2 | welfare gradient = sum of AMR contrasts | Partial: `T = 1` (finding 8) | `wj_welfare_partial`, `wj_welfare_T1`, `wj_welfare_T1_const` |
| Eq. (A.1) | structural equations | Not formalized; independence condition (finding 9) | — |
| Assumptions 1–6, A.2, A.3, B.4 | | Encoded (1–3) or asymptotic | — |
| Eq. (10), Eq. (11), Appendix A.3, Table C.1 | | Not formalized | — |

## Findings

1. **Proposition 1's proof drops a conditioning event (moderate).** The fifth equality of the
   proof (supplement, `app:id`) replaces `E[Yᵢ(a, A_j^{(1:T−1)}, A_{-j}^{(1:T)}) | V_j, A_j = a]`
   by the same expectation given `V_j` alone, citing sequential exchangeability. The potential
   outcome inside contains the realized `A_{-j}`, so the step needs `A_{-j} ⊥ A_j | V_j`.
   Assumption 1 is about potential outcomes and confounders and does not give it. What the IPW
   term does equal, in every sequential design, is `E_{do(A_j = a)}[Yᵢ]` (`E_ipw_seq_eq_E_doSet`): unit
   `j` is set to `a` and every other unit draws from its own kernel, which may read `j`'s history
   through its confounders. The paper defines `μ_{i;j}(a)` with the other units' histories
   "generated independently from the policy". Read as `E[Yᵢ(a, A_{-j})]` with `A_{-j}` from the
   observed law, that is the literal estimand; read as the other units following the policy after
   the intervention, it is the nested one. The phrase admits both, so the estimand is ambiguous. The two agree when no other unit's kernel reads unit `j`'s history
   (`NoFeedback`, `E_ipw_seq_eq_E_update_of_noFeedback`), in particular when every kernel reads only its own
   unit's past (`noFeedback_of_ownPast`). They differ when confounders spill over: in
   `diffDesign`, unit 1's period-2 confounder is unit 0's period-1 treatment, which eq. (A.1)
   allows (`L_i^{(t)}` depends on `A_{N(i)}^{(1:t−1)}`), and every propensity is in `[1/4, 3/4]`;
   with `Y = A_1^{(2)}` and `a = (1, 1)` the IPW term is `3/4` and the literal `μ_{1;0}(a)` is
   `1/2` (`ipw_seq_update_fails_diffusion`; Python agrees). In the same design the literal
   reading is identified for `j = 1`, whose history no other kernel reads (Python checks the
   boundary). For one-draw designs, unbiasedness for every outcome is equivalent to unit `j`'s
   draw being independent of the others' (`ipw_identity_iff`). The fix is either to define
   `μ_{i;j}(a)` as the nested quantity (which is what the estimator recovers, and what the
   footnotes on the illustration describe) or to assume no confounder spillover onto other units'
   propensities. Assumption A.1 (diffusion) inherits the same reading.

2. **Eq. (8)'s numerator is ambiguous; Theorem 1 covers unstabilized weights (minor).**
   Algorithm 1 writes `w_j = ∏_s P(A_j^{(s)} | A_j^{(1:s−1)})/e_j`. The usual Cole–Hernán
   numerator is a pooled function of the history, common to all units, and then the WLS cell ratio
   targets the AMR (`stab_ratio_eq_amr_of_const`). With a saturated MSM the WLS fit is the
   cell-wise weighted mean (`wls_saturated`), whose probability limit is
   `∑_j s_j(a)μ_j(a; d)/∑_j s_j(a)` (`stab_ratio_sub_mean`), so a numerator that varies by unit, as
   the subscript `j` allows, would target an `s`-weighted mean. Example: two units with
   `P(A = 1) = 9/10` and `1/10`, no confounders, so the numerator equals the propensity and every
   weight is `1`; with `Y₀ = 1`, `Y₁ = 0` the target is `9/10` while `μ(1; 0) = 1/2`
   (`wj_stabilized_counterexample`; Python recomputes both ratios from the design). The sound part
   of the concern is in Theorem 1: its proof computes the limits with
   `E[w m m'] = ∑_h m(h)m(h)'`, which holds only for `w = 1/e`. So the theorem as proved covers the
   unstabilized estimator; Lean proves that version (`E_gram_seq`, `E_num_seq`), and
   `msm_normal_eq_of_saturated` is the algebra that turns the centering into `β`.

3. **Lemma B.1 does not follow from Assumption 1 (minor).** The proof says Assumption 1 implies
   `A_i^{(T)} ⊥ A_j^{(T)} | (V_i, V_j)` "by weak union". Assumption 1 is about potential outcomes
   and confounders; with constant outcomes it holds for every design. Under complete randomization
   of two units with `f = 1{a = 1}`, the left side is `0` and the right side `1`
   (`ipw_pair_factor_fails_complete`). The lemma holds when units draw independently within a period
   given the past (`E_div_prop_mul_prop_seq`, kernels may read other units' histories), which is what the
   structural equations (A.1) give through `ε_{Ai} ⊥ ε_{Aj}`; so the lemma holds under (A.1), and
   the proof should cite that rather than Assumption 1. The displayed denominators also
   condition both propensities on `V_j` (typo).

4. **The covariance step in Lemma B.2 needs `d_ij > 2d` (nit).** A one-line aside in the proof,
   citing Leung, says
   `Cov[Qᵢ(d), Q_j(d)] = 0` if `d_ij ≥ 2d`. With proximity sets of radius `d`, units exactly `2d`
   apart share a source: on the path with edges `0–1` and `1–2` with `d = 1`, `Ω_k = N(k)` and Bernoulli(1/2),
   `Cov[Q₀, Q₂] = 1/36` (`wj_covQ_counterexample`). With `>` it holds under any product design
   (`wj_cov_Q_zero`; on the path `0–1–2–3`, units `0` and `3` give a witness, and Python checks
   it under unequal propensities). The main text's `θ̃_{N,p}(d)` already uses `1{p > 2d}`. Here `Qᵢ` is the
   outcome weight of the IPW AMR estimator, `1/N` times the `(2, 2)` entry of the paper's `Qᵢ(d)`
   for `T = 1` and `m = (1, a)`. The paper writes `Zᵢ` with `1{j ∈ Ωᵢ}` and `Q'ᵢ` with
   `1{i ∈ Ω_k}`; they agree for symmetric proximity sets.

5. **Theorem 1's ψ-dependence step lacks an assumption (moderate; by reasoning).** The text says
   Assumption 4 (approximate neighborhood interference) makes `L(Zᵢ(d)Yᵢ)` ψ-dependent. Assumption
   4 controls how far `Yᵢ` reaches. `Zᵢ(d)` collects the weights `w_k` of the units whose proximity
   sets contain `i`, and each `w_k` depends on `k`'s confounders, which eq. (A.1) lets depend on
   neighbors' histories, so `Zᵢ` can depend on treatments far from `i`. A bound on that reach (for
   example, confounders and propensities that depend on a bounded neighborhood) is needed as well.
   Separately, the coupling behind `θ̃_{N,p}(d) = θ_{N,⌊p/2⌋}` for `p > 2d` uses balls of radius
   `⌊p/2⌋` around two units `p` apart; for even `p` they share the midpoint, so the radius should
   be `⌈p/2⌉ − 1` (nit).

6. **Theorem 2: the truncation is an approximation, and the omitted term is harmless (minor).** The
   proof writes `Σ_Y(d)` as a double sum over `d_ij ≤ d̄_N`. That is the limit only when
   covariances beyond the bandwidth vanish; at finite `N` it is an approximation, and the theorem's
   conditions are what make the remainder negligible. The triage worried that the proof omits the
   propensity-estimation term. For an MLE propensity model that term enters the asymptotic
   variance with a negative semidefinite sign (estimating the propensity reduces the variance of
   IPW), so using the known-propensity variance stays conservative (remark). The finite core is
   exact: any `K'` with `K'` and `K' − K` positive semidefinite, and `K` equal to `1` on every
   correlated pair, gives `Var[∑Xᵢ] ≤ E[X'K'X]` (`hac_conservative`); `K⁺` qualifies
   (`hacEst_posPart_conservative`; the witness uses the indefinite kernel with eigenvalues `1` and
   `1 ± √2` and correlated terms, and Python checks it in exact arithmetic over `ℚ(√2)`). The
   eigendecomposition is written `QΛQ` and `K⁻ = Q min|Λ, 0| Q`
   without transposes (nit).

7. **Typos in the proof of Theorem 1 (nit).** The inverse Gram matrix for `T = 2` is right
   (`wj_gram_inv`), and with the printed limit vector it gives Table 1's
   `β = (μ₀₀, μ₁₀ − μ₀₀, μ₀₁ − μ₀₀, μ₁₁ − μ₁₀ − μ₀₁ + μ₀₀)` (`msm2_limit_mulVec_eq`), but the displayed
   `β(d)` swaps `β₁` and `β₂` (`appendix_beta_swapped`). `Σ_γ` is written as the Fisher
   information where its inverse is meant, and one sandwich is written `V'…V` in the wrong order.
   Assumption 2 prints `1 − η < P < η`, the ends swapped relative to `η < P < 1 − η`, and lets
   `η` depend on `j` and `t`.

8. **The welfare identity of Appendix A.2 needs the spheres to partition the units (minor).** The
   step `∑ᵢ E[Yᵢ(…)] = ∑_d ∑ᵢ 1{i ∈ Ω_j(d)} E[…]` holds only when the proximity spheres over
   `d ∈ 𝒟` partition the units, that is when `𝒟` covers every distance. Lean proves the `T = 1`
   identity under that hypothesis (`wj_welfare_T1`) and the constant-size form
   (`wj_welfare_T1_const`). The multi-period derivative is written `∂^T` for `t − t' + 1`
   derivatives (nit).

9. **The independence condition in eq. (A.1) is self-contradictory at `i = j` (minor).** It asks
   `(ε_{Yi}, ε_{Li}^{(t+1)}, A_i^{(1:T)}, L_i^{(1:T)}) ⊥ ε_{Aj}^{(t)}` for all `i, j`. With
   `i = j`, `A_j^{(t)} = f_A(…, ε_{Aj}^{(t)})` must be independent of `ε_{Aj}^{(t)}`, which fails
   unless `f_A` ignores the noise. The intended condition excludes `A_i` for `i = j`.

10. **Assumption A.2 supports Theorem 1 only in the limit (remark).** The paper says complete
    randomization satisfies Assumption A.2. At finite `N` the IPW term then targets something other
    than the AMR (`ipwAMR_unbiased_fails_complete`: `0` against `1/2`); the bias vanishes only
    asymptotically, as in Sävje, Aronow & Hudgens.

11. **Appendix A.3 leaves `Y_{i;j}(𝒯)` underdetermined (remark).** Setting a summary
    `𝒯(A_j) = 𝒯` does not say which history in the class unit `j` receives; the definition needs a
    law over histories within the class (for example the policy's conditional law).

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Proposition 1 | Conditional | Moderate | finding 1: the fifth equality needs `A_{-j} ⊥ A_j \| V_j`, which fails under spillovers (A.1) allows |
| Theorem 1 | Partial | Moderate | finding 5: the ψ-dependence step needs an assumption on confounders and weights; the limits assume `w = 1/e` (finding 2) |
| Eq. (8) | Corrected | Minor | finding 2: notational ambiguity; a pooled numerator is fine |
| Lemma B.1 | Corrected | Minor | finding 3: holds under (A.1), not Assumption 1 |
| Lemma B.2 | Partial | Nit | finding 4: a one-line aside |
| Theorem 2 | Partial | Minor | finding 6 |
| Appendix A.2 | Partial | Minor | finding 8 |
| Eq. (A.1) | Not formalized | Minor | finding 9 |
| Assumption 4 | Not formalized | Moderate | the same gap as finding 5 |
| Assumption 2 | Not formalized | Nit | finding 7 |
| Assumption A.2, Appendix A.3 | Not formalized | Remark | findings 10, 11 |

## Hypotheses added

- `NoFeedback j` (no other unit's kernel reads unit `j`'s history) for the literal reading of
  Proposition 1. Without it Lean proves the g-formula form.
- `SeqDesign.Positive` (every kernel nonzero) where the paper bounds propensities.
- Within-period conditional independence across units, built into `SeqDesign`, for Lemma B.1.
- Unstabilized weights in the Theorem 1 centering; numerators common to all units in
  `stab_ratio_eq_amr_of_const`.
- `Ω_k ⊆ B_d(k)` and `d_ij > 2d` in `wj_cov_Q_zero`.
- Proximity spheres that partition the units in `wj_welfare_T1`.

## Not formalized

The CLT of Theorem 1, the LLN of Lemma B.2 and the limit in Theorem 2 need a central limit theorem
for ψ-dependent triangular arrays (Kojevnikov, Marmer & Song), which the library does not have
(JRN-602). I did not substitute a dependency-graph special case: with confounder spillovers the
weights `Zᵢ(d)` depend on histories outside any fixed neighborhood (finding 5), so a bounded-degree
special case would need an extra assumption the paper does not state. Assumptions 4–6, A.2, A.3 and
B.4 are asymptotic. Eq. (10)'s plug-in residuals depend on `β̂(d)`. Appendix A.3 needs the missing
law of finding 11. Table C.1 is descriptive.

## Modules

- `WangJetsupphasuk.lean`: estimands, Proposition 1 for one draw per unit, the bridges to EATE,
  AOE and HT, Lemma B.1 under product designs, and the complete-randomization counterexamples.
- `Estimation.lean`: stabilized weights, WLS with a saturated MSM, Table 1, the `T = 2` Gram
  matrix and limit, and the welfare identity.
- `WangJetsupphasukSeq.lean`: sequential designs, Proposition 1 and Lemma B.1 for `T` periods,
  the Theorem 1 centering, and the confounder-spillover counterexample.
- `WangJetsupphasukHAC.lean`: the covariance step of Lemma B.2 and the finite core of Theorem 2.
- `Witness.lean`, `Paper.lean`.

## Re-check of the triage

- "Prop 1 exact": yes, as the g-formula; the literal reading needs `NoFeedback` (finding 1).
- "Saturated MSM": yes (`msmEval_bijective`, `wls_saturated`).
- "Lemma 1": this is Lemma B.1; it needs within-period independence (finding 3).
- "Thm 2 finite core": yes (`hacEst_posPart_conservative`).
- "Thm 1 needs a ψ-dependence CLT": yes; not formalized (see above).
- Gap 1 (stabilized weights): a notational ambiguity in eq. (8); the real restriction is that
  Theorem 1's proof assumes unstabilized weights (finding 2). Gap 2 (nested potential outcomes):
  confirmed, with the reading made precise (finding 1). Gap 3 (strict `2d`): confirmed (finding
  4). Gap 4 (ψ-dependence lacks an assumption on confounders and weights): confirmed by reasoning
  (finding 5). Gap 5 (Theorem 2 truncation and omitted propensity term): the truncation is an
  approximation; the omitted term is conservative, so it is not an error (finding 6).

## Verification

- `lake build ExperimentLib.Papers.WangJetsupphasuk.Paper` succeeds.
- `#print axioms` on every `Paper.lean` alias: `propext`, `Classical.choice`, `Quot.sound` only.
- `uv run --with pytest pytest tests/test_exact_wang_jetsupphasuk.py`: 31 passed.
