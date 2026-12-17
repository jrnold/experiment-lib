# Proof check: Li & Wager, "Random graph asymptotics for treatment effect estimation under network interference" (arXiv:2007.13302)

Lean: `ExperimentLib/Papers/LiWager/` (namespace `ExperimentLib`; the index is
`ExperimentLib.LiWager.Paper`). It has no `sorry`. `#print axioms` on every `Paper.lean`
alias and witness shows only `propext`, `Classical.choice` and `Quot.sound`. The
`ExperimentLib.Papers.LiWager.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_li_wager.py` (exact `Fraction` enumeration of Bernoulli designs on small graphs,
the step-graphon examples and the sensitivity numbers).

Source: arXiv v6 (updated 2022-03-16; Ann. Statist. 50(4), 2022), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/2007.13302/`. Propositions, lemmas,
theorems, corollaries and conjectures share one counter, and the appendix continues it:
Proposition 1 (`prop:estimands`), Lemma 2 (`lemm:direct`), Proposition 3 (`prop:function_mi_ni`),
Theorem 4 (`theo:directCLT`), Proposition 5 (`prop:unbiased_rate`), Theorem 6 (`theo:IND_CLT`),
Corollary 7, Lemma 8 (`lemm:a_psi_close`), Propositions 9–14 (`term_2` to `CLT_leading`),
appendix Lemmas 15–30, Theorem 31 (Ross's Stein CLT, cited) and Proposition 32 (the variance
estimator). Assumptions 1–5, Examples 1–3 and Procedure 1 have separate counters. The earlier WIP
Lean (M32) and the triage note called `prop:unbiased_rate` "Prop 3"; it is Proposition 5.

## Summary

The direct-effect half of the paper holds up. The indirect-effect half has one wrong result:
Proposition 5's limiting variance constant is wrong (moderate). Its rate `nρₙ²` is right, but the
proof relabels a double sum incorrectly and drops a factor `1/(π(1 − π))`. Lean proves the
corrected relabeling, the exact variance of the leading term, and two counterexamples: a finite
one on a three-unit path and an asymptotic one on `Kₙ`, where `Var(τ̂ᵁ_IND)/n → c²/(π(1 − π))`
while the paper's `ν` is `c²`. Example 2's bound needs an unstated sign condition (`φ` sign-definite); Lean
proves a counterexample without it and the bound with it. The rest are typos.

Theorem 4 (the direct-effect CLT) is formalized for HT, design-based and conditional on the
graph, with the limiting variance as a hypothesis. The triage note had called it infeasible. Park
& Wager's route makes it short: Li & Wager's treated fraction `Mᵢ/Nᵢ` is Park & Wager's share
(`fracTreated_eq_share`), their `Rᵢ + Qᵢ` is Park & Wager's `ψᵢ` (`lw_psi_eq`), and Park & Wager's
`tendstoInDistribution_htPW_of_var` then gives the CLT. The same bridge gives Lemma 2 for HT as an `L²` bound of
exactly the paper's order `δ²` (`E_htEst_remainder_sq_le`). A witness on `Kₙ` discharges every hypothesis
at once.

Not formalized: the graphon identification of the variance and the population-level CLT, the
Hájek half of Theorem 4, and the whole PC-balancing CLT for the indirect effect (Theorem 6,
Corollary 7, Lemma 8, Propositions 9–14 and the random-matrix lemmas). Those need random graphs,
eigenvector perturbation and a Stein CLT for local dependence, none of which the library has.

## Setting as formalized

- **Graph and outcomes.** A finite simple undirected graph (`Graph U`, Assumption 1). Outcomes
  satisfy Assumption 3 (anonymous interference): `Yᵢ = fᵢ(Wᵢ, Mᵢ/Nᵢ)` with `0/0 = 0`
  (`anonOutcome`). The paper's `fᵢ` are random draws; here they are fixed.
- **Design.** Bernoulli(`π`), `0 < π < 1` (`bernC`). This is the only randomness in the
  design-based results. The paper's graph is `G(n, G, ρₙ)` from a graphon (Assumptions 2 and 4);
  here it is a fixed sequence, and the degree conditions the graphon model supplies with high
  probability are hypotheses.
- **Smoothness.** Assumption 5 asks for bounded derivatives up to order 3. The CLT and Lemma 2 use
  Park & Wager's class `ℱ`: values and two derivatives bounded by `C` on `[0, 1]`
  (`ClassF`, `Statistics/DesignBased/AnonymousInterference/Regularity.lean`). The third
  derivative is never needed.
- **Targets.** `τ̄_DIR` is the average direct effect `(1/n)∑ᵢ E[fᵢ(1, Mᵢ/Nᵢ) − fᵢ(0, Mᵢ/Nᵢ)]`
  (eq. `HH`; `ade` from M22 with `lw_ade_eq_adePW`). `τ̄_IND` and `τ̄_TOT` are M22's AIE and the
  derivative `d/dπ E_π[Ȳ]`.
- **Step graphons.** Example 2 is formalized on a step graphon: finitely many cells with masses
  `p_c` and a community label per cell (`exGraphon`, `exQ`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 3 | anonymous interference respects the graph | As stated | `lw_respectsGraph`, `lw_ade_anon` |
| Eq. `HT_unb` | HT is unbiased for `τ̄_DIR` | As stated | `lw_ht_dir_unbiased` |
| Prop 1 (`estimands`) | `τ̄_DIR`, `τ̄_IND` close to their `π`-expansions; graphon limits | Partial: finite-`n` bounds `O(B/minᵢNᵢ)` and `O(B/√minᵢNᵢ)`; limits not formalized | `abs_ade_sub_le`, `abs_ade_sub_le_of_minDeg`, `abs_aie_sub_le` |
| Lemma 2 (`direct`), HT | `τ̂ᴴᵀ − τ̄ = (1/n)∑(Rᵢ + Qᵢ)(Wᵢ − π) + O_p(δ)` | As stated for HT, sharper (an `L²` bound); the exact seven-term decomposition | `E_htEst_remainder_sq_le`, `Pr_htEst_remainder_ge_le`, `htEst_sub_ade_decomp`, `lw_index_swap_of_nonempty` |
| Lemma 2, Hájek line | Hájek linearization | Not formalized; presentational centering slip (nit, finding 4) | — |
| Prop 3 (`function_mi_ni`) | `(1/n)∑(Wᵢ − π)αᵢ(Mᵢ/Nᵢ) = O_p(B/√(n minᵢNᵢ))` | As stated | `E_sq_sum_dev_mul_frac_le`, `avg_dev_mul_frac_bounds` |
| Thm 4 (`directCLT`), HT | `√n(τ̂ᴴᵀ − τ̄_DIR) ⇒ N(0, π(1 − π)E[(R + Q)²])` | Conditional: given the graph, with the variance limit as a hypothesis | `htEst_clt_of_tendsto_var`, `fracTreated_eq_share`, `lw_psi_eq`; witness `witness_htEst_clt` |
| Thm 4, Hájek | `√n(τ̂ᴴᴬᴶ − τ̄_DIR) ⇒ N(0, Var(R + Q) + (EQ)²)` | Not formalized; the appendix's last display has `E[Q²]` for `(EQ)²` (finding 6) | — |
| Thm 4, variance comparison | the two Hájek variance forms; Hájek ≤ HT iff `(EQ)² ≤ (E[R + Q])²` | As stated | `lw_hajek_var_eq`, `lw_hajek_le_ht_iff` |
| Eq. `CLT_DIR_POP` | CLT around the population target | Not formalized (random graphons) | — |
| §4.1 | `τ̂ᵁ_TOT = τ̂ᴴᵀ + τ̂ᵁ_IND`; both unbiased; `τ̂ᵁ_TOT = V̂′(π)` | As stated | `lw_uTot_eq_ht_add_uInd`, `lw_uInd_unbiased`, `lw_uTot_unbiased`, `lw_unbiased_anon`, `lw_hasDerivAt_vHat` |
| Prop 5 (`unbiased_rate`) | `Var(τ̂ᵁ_IND)/(nρₙ²) → ν` | **Wrong constant** (finding 1); corrected leading term and two counterexamples | `lw_sum_mul_nbrDev`, `lw_var_linear_term`, `lw_uInd_decomp`, `lw_unbiased_rate_counterexample`, `lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne` |
| Thm 6 (`IND_CLT`), Cor 7 | PC-balancing CLT | Not formalized | — |
| Lemma 8, Props 9–14 | steps of Theorem 6 | Not formalized; Prop 13 typo (finding 7); Prop 14's `σ²_IND` checked exactly in Python | — |
| Eq. `CS_bound` | `V ≤ V₀ + 2√(V₀EQ²) + EQ²` | As stated | `lw_cs_bound` |
| Example 1 | additive interference: `Q = 0` | As stated | `lwQ_eq_zero_of_additive` |
| Example 2 | eq. `disjoint_bound` | **Needs sign-definite `φ`** (finding 2); counterexample and repaired bound (`φ ≥ 0`) | `exQ_sq_bound_fails_of_neg_phi`, `half_E_exQ_sq_le`; witness `witness_half_E_exQ_sq_le` |
| Example 3 | star graphon: `ηE[Q²] → (Eφ)²` | Correct (by hand and Python); not formalized | — |
| §5 sensitivity analysis | the constants and the interval `(0.015, 0.464)` | Correct up to a typo (finding 5); Python | — |
| Procedure 1 | PC balancing | Not formalized; eq. `PC_oracle` typo (finding 7) | — |
| Lemmas 15–23, 25–30 | random-graph and random-matrix lemmas | Not formalized; Lemma 17 typo (finding 7) | — |
| Lemma 24 (`M_pi_N_ai`) | `∑(Mᵢ − πNᵢ)aᵢ = O_p(‖Ea‖)` | As stated, exactly: `E[(·)²] = π(1 − π)‖Ea‖²` | `E_sq_sum_nbrDev_mul_eq` |
| Thm 31 | Ross's local-dependence CLT | Cited; not formalized | — |
| Prop 32 | the plug-in variance estimator targets `π(1 − π)V₀ + σ₀²` | Partial: the identity in the proof | `lw_var_identity` |

## Findings

1. **Proposition 5's constant is wrong (moderate).** The proof writes
   `τ̂ᵁ_IND ≈ (1/(nπ(1 − π)))∑ᵢ bᵢ(Mᵢ − πNᵢ)` with `bᵢ = πfᵢ(1, π) + (1 − π)fᵢ(0, π)` and then
   treats the weight on `Wᵢ − π` as `bᵢNᵢ`. Swapping the double sum gives
   `∑ᵢ bᵢ(Mᵢ − πNᵢ) = ∑ᵢ Aᵢ(Wᵢ − π)` with `Aᵢ = ∑_{j ∈ Nᵢ} bⱼ`, a sum of the neighbors' `b`
   (`lw_sum_mul_nbrDev`). The displayed `ν` also drops a factor `1/(π(1 − π))`. The exact
   variance of the leading term is `∑ᵢ Aᵢ²/(n²π(1 − π))` (`lw_var_linear_term`). On the path
   `0 – 1 – 2` with `Yᵢ ≡ bᵢ`, `b = (0, 1, 0)`, `π = 1/2`, the true variance is `8/9`, the
   proof's weight gives `16/9` and the display `4/9` (`lw_unbiased_rate_counterexample`). On
   `Kₙ` (graphon `G ≡ 1`, `ρₙ = 1`) with `Yᵢ ≡ c`, `Var(τ̂ᵁ_IND) = c²(n − 1)²/(nπ(1 − π))`, so
   `Var/(nρₙ²) → c²/(π(1 − π))`, while the paper's `ν` is `c²` under either reading of its
   display (`lw_unbiased_rate_complete_tendsto`, `lw_unbiased_rate_ne`). The 3-unit path is a finite-`n` illustration that the proof's weight and
   the display differ from the exact variance; the `Kₙ` limit is the actual counterexample to the
   asymptotic proposition. The paper also claims `Var(τ̂ᵁ_TOT) ~ ν nρₙ²`; the `Kₙ` counterexample
   carries over, since `τ̂ᵁ_TOT = τ̂ᵁ_IND +` the HT term and the HT variance is `O(1/n)`. The corrected constant,
   derived by hand, is `ν* = E[(E[b(U′)G(U, U′) | U])²]/(π(1 − π))`. The rate `nρₙ²` and the
   paper's qualitative point (`τ̂ᵁ_IND` is far noisier than the PC-balancing estimator) survive.
   The paper's weight is right when `b` is constant on each neighborhood
   (`lw_nbrSum_of_const`), as in its stochastic-block-model discussion. The proof of the
   bilinear and remainder terms is not formalized.
2. **Example 2 needs sign-definite `φ` (minor).** The display bounds
   `Q(u) = ∫ G(u, v)φ(v)/g(v) dv` term by term using `g(v) ≥ a₀(v)ā₀` and `g(v) ≥ aₖ(v)āₖ`, which
   is valid only when `φ(v) = E[f′(1, π) − f′(0, π) | U = v]` is nonnegative (or after replacing
   `φ` by `|φ|`). Counterexample: two cells of mass `1/2` in one community, `a₀ = (1, 0)`,
   `a = (0, 1)` and `φ = (1, −1)`. Then `g ≡ 1/2`, `Q = (1, −1)`, `½E[Q²] = 1/2`, but both terms
   of eq. `disjoint_bound` are `0` because `∫φ = 0` (`exQ_sq_bound_fails_of_neg_phi`). With
   `φ ≥ 0` the bound holds on every step graphon (`half_E_exQ_sq_le`); by symmetry it also holds
   for `φ ≤ 0`, so the condition is that `φ` be sign-definite, and Lean proves the `φ ≥ 0` case; Python also finds
   failures with strictly positive loadings when `φ` changes sign. The last factor's `U_i ∈ I_j`
   should read `I_k` (nit).
3. **Theorem 4's dense case needs `G ≤ 1` (minor).** The limit `Q` is written with the graphon
   `G` but the finite-`n` coefficient `Qₙ` uses the edge probability `min(1, ρₙG)`. In the dense
   case `ρₙ = 1` the two agree only if `G ≤ 1`. The formalization is conditional on the graph, so
   it does not see this. The paper's own commented-out remark near `main.tex` line 558 says the
   scaling `Gₙ = ρₙG` holds if `G` is bounded by 1: "This is not true in general for `G` not
   bounded by 1."
4. **Lemma 2's Hájek line centers at `E[R]` (nit).** The lemma is stated conditionally on the
   graph and the outcome functions, and there `E[Rᵢ]` is undefined; the natural centering is the
   sample mean `R̄ = (1/n)∑Rᵢ`, which gives the coefficient `Rᵢ − R̄ + Qᵢ`. This is presentational,
   not a defect in the rate. Centering at `E[R]` instead of `R̄` changes the estimator by
   `(R̄ − E R)·(1/n)∑(Wᵢ − π) = O_p(1/n)`, and since `1/n ≲ δ` the paper's `O_p(δ)` statement
   still holds as written. (The coefficient gap `R̄ − E R` is `O_p(n^{-1/2})`, but the estimator
   gap is the smaller `O_p(1/n)`.) The proof also writes `CB` for `CB²` (nit).
5. **Sensitivity analysis typo (nit).** "Standard error estimate of 0.99" and
   `V₀ = 4 × 473 × 0.99²` should be `0.099`. With `0.099` the constants `0.0098`, `0.0129` and
   `0.0042` of eq. `hyp_quant` are right (`0.009801`, `0.012875`, `0.004228`), and inverting the
   test gives `(0.01505, 0.46424)`, the printed `(0.015, 0.464)`; the Gaussian interval
   `0.211 ± 1.96 × 0.099` is `(0.017, 0.405)` (`test_sensitivity_*`).
6. **Theorem 4's appendix display (nit).** The main text gives the Hájek variance as
   `Var(R + Q) + (EQ)²`, which is right and equals `Var R + 2Cov(R, Q) + EQ²`
   (`lw_hajek_var_eq`). The last line of the appendix proof writes `E[Q²]` for `(EQ)²`, and the
   display before it is garbled.
7. **Other typos (nit).** Eq. `PC_oracle` writes `β̃_l` for `β̃_k`. Proposition 13's `ξⱼ` uses `fᵢ`
   for `fⱼ`. Lemma 17 writes `γᵢⱼ = ∑ₖ EᵢₖEᵢⱼ` for `EᵢₖEⱼₖ`. Eq. `taylor2` is missing a `½`.
   Proposition 32's proof drops a factor `π(1 − π)` in one line; the conclusion is unaffected
   (`lw_var_identity`).
8. **Checked and correct.** Example 1, Example 3 (`Q(u ≤ η) = ∫₀^η φ + η⁻¹∫_η^1 φ`,
   `Q(u > η) = ∫₀^η φ`, so `ηE[Q²] → (Eφ)²`), eq. `CS_bound`, the Hájek-versus-HT criterion,
   Proposition 14's `σ²_IND` (the variance of a bilinear-plus-linear form in `Wᵢ − π` is
   `π̄²∑_{i<j}Eᵢⱼ(αᵢ + αⱼ)² + π̄∑ᵢ(∑ⱼEᵢⱼηⱼ)²`, cross terms vanish, and `E[G(u, U)η] = 0` by
   orthogonality; `test_prop14_bilinear_variance`) and Lemma 24 (exact, `E_sq_sum_nbrDev_mul_eq`).

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop 5 | corrected | moderate | The limiting constant is wrong; the rate is right (finding 1). |
| Example 2 | corrected | minor | Needs sign-definite `φ` (finding 2). |
| Thm 4 | conditional | minor | Variance limit as a hypothesis, given the graph; the dense case needs `G ≤ 1` (finding 3). |
| Lemma 2 | partialProof | minor | The minor is for the HT-only coverage; the Hájek line's centering at `E[R]` is a nit (finding 4). |
| Thm 4 (Hájek) | notFormalized | nit | `E[Q²]` for `(EQ)²` in the appendix (finding 6). |
| §5 sensitivity analysis | notFormalized | nit | `0.99` for `0.099` (finding 5; Python). |
| Prop 13, Lemma 17, Procedure 1 | notFormalized | nit | Typos (finding 7). |
| Prop 32 | partialProof | nit | A dropped factor in the proof (finding 7). |

## Hypotheses added

- **Theorem 4 (HT).** The graph and the outcome functions are fixed; the randomness is the
  Bernoulli assignment only. Added, as Park & Wager's Theorem 1 needs them: `nρₙ → ∞`,
  `∑ᵢNᵢ⁴ ≤ C′n⁵ρₙ⁴` and `minᵢNᵢ ≥ c′nρₙ` eventually (what the graphon model with the paper's
  `G_lower_bound` and a fourth graphon moment gives with high probability), and convergence of
  `π(1 − π)(1/n)∑ᵢ(Rᵢ + Qᵢ)²` to `V`. Outcome functions are in `ℱ` (two derivatives, not three).
- **Lemma 2 (HT).** A minimum degree `δ > 0` and outcome functions in `ℱ`. The bound is explicit:
  `4((A² + 4W²C²)/(nδ) + (A² + 10W²C²)∑ᵢⱼγᵢⱼ/(n²δ³))` with `W = 1/π + 1/(1 − π)`, `A = CW`.
- **Example 2.** `φ ≥ 0`, nonnegative loadings, positive `ā₀` and `āₖ`, on a step graphon whose
  communities partition `[0, 1]`.
- **Proposition 1.** Every unit has a neighbor (the paper's limits need `minᵢNᵢ → ∞` anyway).

## Not formalized

- **The graphon layer.** Random graphs `G(n, G, ρₙ)`, the population CLT (eq. `CLT_DIR_POP`),
  the identification of Theorem 4's variance limit with `π(1 − π)E[(R + Q)²]`, and Proposition
  1's limits. Lemmas 15, 16, 19 and 23 live here.
- **Theorem 4 for Hájek.** Feasible by the same route but not done. The linearization
  `τ̂ᴴᴬᴶ − τ̄ = (1/n)∑(Rᵢ − R̄ + Qᵢ)(Wᵢ − π) + o_p(n^{-1/2})` reuses the HT remainder; the extra
  ratio term is `(π̂ − π)` times an `O_p(n^{-1/2})` factor on the event `|π̂ − π| ≤ min(π, 1 − π)/2`.
- **The indirect-effect CLT.** Theorem 6, Corollary 7, Lemma 8, Propositions 9–14, Procedure 1
  and Lemmas 17, 18, 20–22 and 25–30 need eigenvector perturbation (Davis–Kahan), operator-norm
  concentration for sparse random matrices and Ross's local-dependence Stein CLT (Theorem 31).
  None of these is in Mathlib or the library. Lemma 24 is the exception: it is design-based and
  exact.
- **Proposition 5's remainder terms.** The bilinear term (bounded by Efron–Stein,
  `Var ≤ 16C²∑ₖNₖ/(n²π̄²)`) and the interference remainder are sketched by hand but not
  formalized. The counterexamples do not need them: with constant outcomes the linear term is the
  whole estimator.
- **Example 3 and the sensitivity analysis.** Limits and arithmetic, checked by hand and in Python.

## Modules

| File | Contents |
|---|---|
| `Setting.lean` | Assumptions 1 and 3, `fracTreated`, moments of `Mᵢ/Nᵢ` |
| `Tools.lean` | Efron–Stein flip bound `lw_var_le_sum_flip` (now in `Statistics/DesignBased/FlipBounds.lean`), expectation bounds |
| `Unbiased.lean` | §4.1 |
| `UnbiasedRate.lean` | Proposition 5 (relabeling, leading-term variance, counterexamples), Lemma 24 |
| `Estimands.lean` | Proposition 1 |
| `LemmaDirect.lean` | Lemma 2 (exact decomposition), Proposition 3, `lwR`, `lwQ`, `lwLin` |
| `DirectCLT.lean` | the bridge to Park & Wager's setting in `Statistics/DesignBased/AnonymousInterference/`, Lemma 2 (HT, `L²`), Theorem 4 (HT) |
| `VarianceAlgebra.lean` | Theorem 4's variance forms, eq. `CS_bound`, Proposition 32's identity |
| `Examples.lean` | Examples 1 and 2 |
| `Witness.lean` | witnesses for Theorem 4, Lemma 2 and Example 2 |
| `Paper.lean` | the index, by the paper's numbering |

The WIP files `LiWager.lean` and `LiWagerCLT.lean` (M32) are split into these. The review found
nothing unfaithful in their statements; they cited results by LaTeX label, which are now mapped
to the paper's numbers, and the triage note's "Prop 3" for Proposition 5 is corrected.

## Re-check of the triage

The triage note ranked this paper 5th and called the CLTs and graphon results infeasible. The
direct-effect CLT is feasible design-based, conditional on the graph, and is done here through
Park & Wager's route (exact linearization, Efron–Stein remainder, PaperLib's Lyapunov CLT,
Slutsky). The graphon identification and the indirect-effect CLT remain out of reach.

## Verification

- `lake build` (all 8,195 jobs) succeeds; `ParkWager` was rebuilt against the new
  `LiWager/Tools.lean` import. The only warnings in `LiWager/` are deprecations (`if_pos`, `if_neg`,
  `if_true`, `if_false`) in proofs carried over from M32.
- `lake exe results_index` exits 0 and regenerates `docs/papers.json`.
- `#print axioms` on the 36 `Paper.lean` aliases and the 3 witnesses: all
  `[propext, Classical.choice, Quot.sound]` (script and log:
  `~/data/experiment-lib/lw-axioms.lean`, `lw-axioms.log`).
- `uv run --no-project --with pytest --with numpy python -m pytest -q tests/test_exact_li_wager.py`:
  64 passed.
