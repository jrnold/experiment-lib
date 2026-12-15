# Proof check: Park & Wager, "Neyman Jackknife: Design-Based Variance Estimation for Causal Inference under Interference" (arXiv:2604.24017)

Lean: `ExperimentLib/Papers/NeymanJackknife/` (namespace
`ExperimentLib.NeymanJackknife`), with the shared probability layer in
`ExperimentLib/Core/Probability/FibreExpectation.lean` (conditional expectation on a finite
design, Dirichlet forms, the variational spectral gap) and `Hoeffding.lean` (Hoeffding/ANOVA
decomposition and subset Efron–Stein on finite product designs). Sorry-free (2026-12-10);
`#print axioms` on all 62 `Paper.lean` aliases (witnesses included) and the 6 witness
declarations shows only `propext`, `Classical.choice` and `Quot.sound` (script `~/data/experiment-lib/NJAxioms.lean`,
log `nj-axioms.log`). `Paper.lean` carries results-index tags (`paper_result`, `paper_witness`,
`paper_not_formalized`); `lake exe results_index` lists the paper in `docs/papers.json`.
Witnesses (`Witness.lean`): one model (two fair coins, two IPW units with `Nᵢ = {i}`,
`pᵢ = qᵢ = 1/2`, singleton parts, the drop-and-recompute proxy with `|D_k| = 1 < n = 2`) runs
through Theorems 1, 5 and 11 (`s_eff = 1`, a computable proxy), Lemma 12 (bias as printed and
variance) and Prop 15 (`witness_joint`), and Prop 16 with zero imputations (`proxyErr_sub_hetero_bounds_ipw2`);
Prop 10 on the 6-cycle with `s = M = 1` (`njVar_eq_nwFactor_mul_vNW_cycle`); Prop S4 on the edgeless two-vertex
graph (`njVar_eq_halo_edgeless`); Lemma 6 alone (`witness_seff_pos`). Props 7–9, S3, the remarks and the
robustness results have no witness. Built by the
`ExperimentLib.Papers.NeymanJackknife.+` glob in `lakefile.toml`. `Paper.lean` indexes the
results by the paper's numbering (`Paper.thm_5`, `Paper.prop_S3`, ...). Python mirror:
`tests/test_exact_neyman_jackknife.py` (exact `Fraction` identities, and spectral gaps of Gibbs
rerandomization as eigenvalues of the symmetrized kernel).

Source: arXiv v2 (v1 submitted 2026-04-27; the v2 source is dated 2026-11-30), LaTeX source saved
under `~/data/experiment-lib/papers/2604.24017/`. Licence: arXiv non-exclusive
distribution licence (`arxiv.org/licenses/nonexclusive-distrib/1.0/`), not CC BY or CC0, so the
paper is not eligible for formal-papers. Numbering is v2's: theorems, lemmas, corollaries and
propositions share one counter in the main text (Thm 1, Lemmas 2–4, Thm 5, Lemma 6, Props 7–10,
Thm 11, Lemma 12, Cor 13, Props 14–16); definitions and assumptions have their own counters; the
appendix restarts at S1. This replaces the earlier setup-only file `NeymanJackknife.lean`, which
used v1 numbering (its Theorem 2 is v2's Theorem 11, its Lemma 4 is v2's Lemma 6).

## Summary

The paper is sound. Every result checked holds as printed or with a hypothesis that the paper
uses implicitly, and every identity in §4 (the CRD formula, the Neyman and Newey–West
connections, the network HAC form) checks exactly. The findings are small:

- Theorems 1, 5 and 11 need `s_eff > 0` for the estimator `(m/s_eff) ∑ …` to be defined.
  Definition 6 allows `s_eff = 0`; the proof of Theorem 11 dismisses that case as trivial, which
  is right only if `m/0 = ∞` and `∞ · 0` stays undefined. Under Lean's `m/0 = 0` the bound fails
  (`nj_seff_zero_counterexample`: one fair coin, `S = ∅`, `V̂ = 0 < 1/4`).
- The bias bounds of Lemma 12 and Proposition 15 sit in the IPW setting, where they hold as
  printed: `Nᵢ ≠ ∅` follows from positive propensities and `TᵢCᵢ = 0` (`IPW.N_nonempty`). Their
  proofs use nothing about IPW except boundedness and locality, and read for general bounded local
  unit statistics they need `Nᵢ ≠ ∅`: an empty `Nᵢ` has `νᵢ = 0` and makes `∑ᵢ (νᵢ − 1)` too small
  (`bias_bound_counterexample`: true gap `1/18`, bound `0`; `oracle_bias_literal_false`: bound
  `−1/4`). Lean proves the general version with `Nᵢ ≠ ∅` or with `(νᵢ − 1)⁺`.
- Lemma 12's variance bound and the proxies of §5 divide by `n − |D_k|`; `|D_k| < n` is implicit.
- Prop 10's hypothesis `s + 2M ≤ n/2` is needed: the identity holds under the slightly weaker
  `2L ≤ n + 1`, `L = s + 2M`, and fails beyond it (`nw_relation_counterexample`, `n = 4`,
  `s = M = 1`). This documents necessity; it does not refute Prop 10.
- Prop 9, the remark after Prop S3 and its admissibility corollary use Prop 7's closed-form
  `s_eff`. Lean proves only that the true `s_eff` is at most that value, so these three results
  are conditional on Prop 7's equality, which the Python mirror confirms numerically.

The checks confirm the paper's claims beyond what it proves in detail: Lemma 6 holds for any
product design over finite alphabets (not only Bernoulli), and the paper's spectral gap
(Definition 4, `1 − θ₂`) coincides with the variational gap used in the proofs
(`poincareGap_eq_of_eigen`).

Not formalized: the lower bounds on the spectral gap in Prop 7, Prop 8, Lemma S1 and Lemma S2
(they need the spectrum of the Johnson scheme; the Python mirror checks the values numerically),
Theorem 11 for general measurable alphabets, Prop 14 (coverage), and the concrete time-series
model of Prop S7 (its finite core and the asymptotic step are formalized).

## Setting as formalized

- **Designs.** Causalean's `FiniteDesign Ω`: a probability vector on a finite type. Assignments
  are `∀ i : ι, α i` over finite alphabets; `prodDesign D` is the product (independent-entries)
  design. The completely randomized design is Causalean's `crd K hK` on `Fin n → Bool`.
- **Subset-sampling rules.** `SubsetRule D`: `μ(w, A) ≥ 0` with `∑_A μ(w, A) = 1` on the support.
  `jointDesign R` is the law of `(S, W)`; `maskOut (A, w) = (A, w_{−A})`.
- **Proxies.** `Computable g`: `g A` depends only on `w_{−A}`.
- **Estimator.** `njSum R f g w = ∑_A μ(w, A)(f(w) − g(A, w))²`;
  `njVar R s f g w = (m/s) njSum` (Definition 1).
- **Spectral gap.** `gibbsKernel R` (Definition 5): draw `S ~ μ(W, ·)`, redraw `W` from its law
  given `(S, W_{−S})` under the joint. `poincareGap D P` is the variational gap, the supremum of
  `λ` with `λ Var f ≤ ½ E(f(W) − f(W'))²` for all `f`. `sEff R = m · poincareGap` (Definition 6).
- **Networks (§5).** `Local.lean`: exposure sets `N : U → Finset ι`, `DependsOn (N i) (ψ i)`,
  parts `part pt k = V_k`, halos `halo N A = {i : Nᵢ ∩ A ≠ ∅}`, and `νᵢ`, `h_⋆`, `N_⋆`, `ν_⋆`,
  `d_⋆` as in the paper. The IPW structure (`Covariates.lean`, `IPW`) has `Tᵢ, Cᵢ ∈ {0, 1}`,
  `TᵢCᵢ = 0`, local dependence and positive propensities.
- **Asymptotics.** Stated for sequences of the finite quantities (`robust_asymptotic`,
  `nwFactor_tendsto_one`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Def 4 | spectral gap `1 − θ₂` | Agrees with the variational gap given an orthonormal eigenbasis | `poincareGap_eq_of_eigen`, `dirichlet_eigen` |
| Thm 1 | `E V̂ ≥ Var f` (binary `W`) | As stated if `m/0 = ∞`; corrected (`s_eff > 0`) under `m/0 = 0` | `var_le_E_njVar_bool`; counterexample `nj_seff_zero_counterexample` |
| Lemma 2 | Poincaré inequality from the spectrum | As stated (finite reversible kernels) | `poincare_of_eigen` |
| Lemma 3 | `(S, W, W') =d (S, W', W)` | As stated | `gibbs_exchangeable`, `gibbsKernel_reversible` |
| Lemma 4 | `λ Var f ≤ E(f − E[f | S, W_{−S}])²` | As stated | `var_le_fibre_residual`, `dirichlet_gibbsKernel` |
| eq. (decomp) | `E V̂ = (m/s_eff)(oracle + proxy error)` | As stated | `nj_decomp` |
| Thm 5 | `E V̂ ≥ Var f`, finite `𝒳` | As stated if `m/0 = ∞`; corrected (`s_eff > 0`) under `m/0 = 0` | `nj_conservative`, `nj_conservative_of_poincare` |
| Lemma 6 | `s_eff = m min_j Pr(j ∈ S)` under independent Bernoulli `W` | As stated, and for any product design with nondegenerate coordinates | `sEff_indepRule`, `poincareGap_gibbs_prod`, `isPoincareConst_gibbs_prod` |
| Prop 7 | CRD: `s_eff = m(1/n₁+1/n₀)/(1/s₁+1/s₀)`; eqs. (crd_est), (CRD_est_MC) | Partial: formulas as stated given `s_eff`; gap upper bound only | `njVar_crdRule`, `mc_factor_crd`, `sEffCRD_of_prop`, `poincareGap_crdRule_le`; equality checked numerically |
| Prop 8 | stratified CRD: `s_eff = m/c`; eqs. (stratified_est), (stratified_est_MC) | Partial: coefficient algebra as stated; gap not formalized | `strat_coef`; gap checked numerically |
| Prop 9 | `V̂ = α Ŝ²_T/n₁ + β Ŝ²_C/n₀`; proportional case `n/(n−s₁−s₀) V̂_Neyman` | Conditional: as stated, with `s_eff` at Prop 7's value | `neyman_connection`, `neyman_connection_prop`, `proxySUTVA_computable` |
| Prop 10 | `V̂ = (L/s)(n/(n−L))² V̂_NW`, `L = s + 2M ≤ n/2` | As stated, with `V̂_NW = n⁻² x'Bx`, `B_jk = max(0, 1 − d(j,k)/L)` (the weights the proof uses); holds under `2L ≤ n + 1`, `L < n`; fails without a bandwidth condition | `nw_relation`, `nw_relation_of_two_mul_le`, `nw_relation_counterexample`, `nw_start`, `halo_blk`, `sEff_blk`, `nwFactor_tendsto_one` |
| Thm 11 | `E V̂ ≥ Var f`, independent entries on a general measurable space | Partial: finite alphabets only (a specialization); `s_eff > 0` as for Thm 1 | `nj_conservative_indep_min`, `nj_conservative_indep` |
| eq. (two_stage_NJ) | NJ with a uniformly random part, `s_eff = m/K` | As stated | `njSum_qParts`, `nj_conservative_parts`, `sEffIndep_qParts` |
| Lemma 12 (bias) | `0 ≤ E V̂ − Var − H_P ≤ (C²h_⋆/n²)(∑(νᵢ−1) + ∑|D_k|²/(n−|D_k|))` | As stated in the IPW setting (`IPW.E_psi` gives `τᵢ = E ψᵢ`, `IPW.N_nonempty` gives `Nᵢ ≠ ∅`; no IPW wrapper in Lean); for general `ψᵢ` needs `Nᵢ ≠ ∅` or `(νᵢ−1)⁺` | `bias_var_delete_bias_paper`, `bias_var_delete_bias`, `bias_bound_counterexample`, `heteroP_eq` |
| Lemma 12 (variance) | `Var V̂ ≤ 8C²h_⋆ N_⋆ν_⋆d_⋆/(n−d_⋆)² E V̂` | As stated, with the implicit `|D_k| < n` | `bias_var_delete_var` |
| Cor 13 | bounded degree: bias `O(|∂_P|/n² + 1/(nK))`, `Var V̂ = O(E V̂/(nK))` | As stated, explicit constants | `bounded_deg_bv`, `NStar_hStar_le_ball2` |
| Prop 14 | coverage of the Wald interval | Not formalized | |
| eq. (CE_form) | `E[f | W_{−A}]` for IPW | As stated | `IPW.CE_form`, `IPW.E_psi` |
| Prop 15 | `0 ≤ UB − Var ≤ (C²h_⋆/n²)∑(νᵢ−1)` | As stated for IPW; for general bounded local `ψᵢ` needs `Nᵢ ≠ ∅` | `IPW.oracle_bias_prop`, `oracle_bias`, `oracle_bias_trunc`, `oracle_bias_literal_false` |
| Prop 16 | `0 ≤ PE − H_{P,μ̂} ≤ ((C')²h_⋆/n²)∑(νᵢ−1)` | As stated (deterministic imputations) | `IPW.proxy_error_prop`, `IPW.dropProxy_eq_proxyForm_one` |
| Lemma S1 | gap of permutation-invariant rules on the CRD | Not formalized | |
| Lemma S2 | gap of stratified rules | Not formalized | |
| Prop S3 | conservative iff `p₀/a + p₁/b ≤ 1`; admissible iff `= 1` | As stated | `linear_conservative_iff`, `linear_admissible_iff` |
| Remark after S3 | `p₀/α + p₁/β = 1 − s_eff/n`; `(1 − s_eff/n)V̂` admissible | Conditional on Prop 7's `s_eff` (as for Prop 9) | `remark_factor`, `sEffCRD_lt`, `corrected_nj_admissible`, `neyman_prop_corrected` |
| Prop S4 | M-hop: halo `B_{r+M}(ℓ)`, `s_eff = min |B_r|`, `V̂ = x'Kx / min |B_r|` | As stated, with the implicit `|B_{r+M}(ℓ)| < n` | `mhop_njVar`, `halo_ball`, `sEff_ball`, `mhop_kernel_const` |
| Lemma S5 | robustness to approximately computable proxies | As stated: finite form for any Poincaré constant; the asymptotic form takes the finite bound as a hypothesis, for sequences | `robust_finite`, `robust_finite_sq`, `robust_asymptotic` |
| Lemma S6 | `E(G − E[G | S, W_{−S}])² = ½ E(G(S,W) − G(S,W'))²` | As stated | `robust_identity` |
| Prop S7 | time series with decaying dependence | Partial: finite core for any product design and partition, with per-unit sensitivities | `robust_parts`, `gibbsE_le_of_local` |

## Findings

1. **Minor: Theorems 1, 5 and 11 need `s_eff > 0`.** Definition 6 allows `s_eff = 0` (for
   example, a rule that never samples some coordinate), where the estimator `(m/s_eff) ∑ …` is not
   defined. With one fair coin and `S = ∅`, the proxy `g(∅, W) = f(W)` is computable, so every
   summand is `0`; under the convention `m/0 = 0` (Lean's), `V̂ = 0` while `Var f = 1/4`
   (`nj_seff_zero_counterexample`; Python `test_seff_zero_counterexample`). Under `m/0 = ∞` with
   `∞ · 0` left undefined, no convention-free counterexample exists, and the paper's "otherwise
   trivial" in the proof of Theorem 11 is that reading. Lean states all three theorems with
   `0 < s_eff`.
2. **Nit: the bias bounds of Lemma 12 and Prop 15 need `Nᵢ ≠ ∅` for general `ψᵢ`.** Both are
   stated in the IPW setting, where they hold; the finding concerns their proofs, which use only
   boundedness and locality and so suggest a general statement. A unit
   with `Nᵢ = ∅` has `νᵢ = 0` and contributes `−1` to `∑ᵢ (νᵢ − 1)`. Lemma 12: three units, two
   fair coins, `ψ₂ = 0` with `N₂ = ∅`; the true gap is `1/18`, the printed bound `0`
   (`bias_bound_counterexample`). Prop 15: the printed bound is `−1/4 < 0 ≤ UB − Var`
   (`oracle_bias_literal_false`; Python `test_prop15_empty_exposure_counterexample`). The paper's
   own setting is safe: under IPW with `pᵢ, qᵢ > 0` and `TᵢCᵢ = 0`, an empty `N_{i,1}` makes
   `Tᵢ ≡ 1`, hence `Cᵢ ≡ 0`, contradicting `qᵢ > 0` (`IPW.N_nonempty`). Lean proves the printed
   bounds under `Nᵢ ≠ ∅` and versions with `(νᵢ − 1)⁺` that need nothing.
3. **Nit: `|D_k| < n` is implicit.** The drop-and-recompute proxies of §4.3, §5 and Prop S4 divide
   by `n − |D_k|`; Lemma 12's variance bound and Prop S4 carry `|D_k| < n` as a hypothesis.
   Lemma 12's bias bound does not: at `|D_k| = n` it holds with Lean's `1/0 = 0` in both the
   proxy and the bound.
4. **Remark: the CRD results rest on Prop 7's `s_eff`.** `njVar_crdRule`, `neyman_connection`,
   `remark_factor`, `neyman_prop_corrected` and `corrected_nj_admissible` are stated for the
   Neyman Jackknife with `s_eff` at Prop 7's closed form (`sEffCRD`). Lean proves only
   `sEff ≤ sEffCRD` (`poincareGap_crdRule_le`). So the conservativeness of the CRD Neyman
   Jackknife itself (Theorem 5 applied with `s_eff = sEffCRD`), and not only Prop 9, rests on the
   unproved lower bound: if the true gap were smaller, `sEffCRD` would overstate it and the
   estimator could be anti-conservative. The equality is checked numerically
   (`test_prop7_crd_gap`).
5. **Remark: Prop 10's bandwidth condition is necessary.** The paper assumes `s + 2M ≤ n/2`. The
   counting identity `#{i : j, k ∈ Dᵢ} = L − d(j, k)` holds whenever `2L ≤ n + 1` (and `L < n`)
   (`count_pad`, `nw_relation_of_two_mul_le`), and fails beyond it: `n = 4`, `s = M = 1` gives
   `V̂ = 2` against `4` (`nw_relation_counterexample`; Python
   `test_prop10_needs_bandwidth_condition` uses `n = 5`, `s = 2`, `M = 1`). The paper does not
   define "circular Bartlett weights"; Lean uses `max(0, 1 − d/L)`, the weights its proof
   produces. With the other common convention `1 − d/(L + 1)` the identity would not hold.
6. **Remark: Lemma 6 holds for any product design.** The proof (subset Efron–Stein,
   `efronStein_subset`) never uses the binary alphabet, and the bound is attained by a function of
   one coordinate, so `s_eff = m min_j Pr(j ∈ S)` whenever every coordinate is nondegenerate.
7. **Remark: the triage note's Lemma S1 concern does not hold.** The triage note
   (`formalization-triage-2026-12.md`) flagged a step in Lemma S1's proof that passes from `χ_d` to
   `χ_1`. On the event `E'` used there, `χ_1 ∈ {0, 1}` and the product is bounded by `1`, so
   `χ_d ≤ χ_1` pointwise and the step holds. The other flagged concerns are finding 1 and, for
   the robustness section, a remark on scope: Lemma S5 is general, while Prop S7 is worked out
   for the IPW estimator only.

## Severities

| Result | Severity | Reason |
|---|---|---|
| Thms 1, 5, 11 | minor | `s_eff > 0` missing; matters only under `m/0 = 0` (finding 1) |
| Lemma 12, Prop 15 | nit | `Nᵢ ≠ ∅` needed only when read for general `ψᵢ`; automatic under IPW (finding 2) |
| Lemma 12, Prop S4 | nit | `\|D_k\| < n` implicit (finding 3) |
| Prop 7, Prop 9, remark after S3 | remark | rest on the unproved gap lower bound (finding 4) |
| Prop 10 | remark | bandwidth condition necessary; Bartlett convention undefined in the paper (finding 5) |
| Lemma 6 | remark | holds for any product design (finding 6) |
| Lemma S1 | remark | triage concern refuted (finding 7) |
| all others | none | |

## Hypotheses added

| Result | Hypothesis | Why |
|---|---|---|
| Thms 1, 5, 11 | `0 < s_eff` | Finding 1 |
| Lemma 12 (bias), Prop 15 (general `ψᵢ`) | `Nᵢ ≠ ∅` (or use `(νᵢ − 1)⁺`) | Finding 2; automatic under IPW |
| Lemma 12 (variance), Prop S4, Prop S7 | `|D_k| < n` | Finding 3 |
| Thm 11, Lemma 6, Lemma 12, Cor 13, Props 15–16 | finite alphabets (product of `FiniteDesign`s) | `FiniteDesign` is finite; see below |
| Prop 16 | imputations `μ̂` deterministic | as in the paper; the drop-and-recompute imputations are random, so Prop 16 does not cover them (the paper says so too) |
| Props 9, S3 remark and corollary | `s_eff` at Prop 7's closed form | finding 4 |

## Not formalized

- **Lower bounds on the gap in Prop 7, Prop 8, Lemma S1 and Lemma S2.** The paper takes the
  spectrum of Gibbs rerandomization under the CRD from the Johnson scheme (Filmus 2016, Lemma 18).
  Formalizing the eigenvalues of the Johnson scheme is a project of its own. Lean has the
  formulas given the value of `s_eff` and the upper bound on the gap (witness `f(W) = W_j`). A
  test function can only bound the gap from above; the lower bound is a Poincaré inequality for
  every `f`, so it needs the whole spectrum (every Johnson-scheme level, not just level 1); the
  Python mirror checks the equality by computing eigenvalues (`test_prop7_crd_gap`,
  `test_prop8_stratified_gap`).
- **Theorem 11 for general measurable `𝒳`** (needed for the `U[0, 1]` draws of RGCR, Example 1).
  The library's designs are finite; the finite-alphabet version covers every discrete design.
- **Proposition 14 (coverage).** It combines Lemma 12's variance bound with a CLT for `τ̂`. A
  dependency-graph Kolmogorov bound exists in PaperLib (used for Harshaw and Viviano), but wiring
  it to the §5 setting, with `V̂/Var τ̂ → 1` in probability, was out of scope for this pass.
- **Proposition S7's time-series model.** `robust_parts` is its finite core: under any product
  design and partition, `√E V̂ ≥ √Var τ̂ − √(½ ∑_k b_k)` with `b_k` built from per-unit
  sensitivities, and `robust_asymptotic` turns a vanishing error ratio into `(1 − o(1))`. The
  concrete decay assumptions of S7 and their summation are not formalized.
- **Examples 1–3 (RGCR, CGD, requester designs).** Illustrations, no claims to check.

## Python mirror

`uv run --no-project --with pytest --with numpy python -m pytest -q tests/test_exact_neyman_jackknife.py`
(42 tests). Exact identities: Props 8 (coefficients), 9, 10, S3 (bias formula, boundary,
the remark), S4 and its remark, Lemma 12 (bias and the two forms of `H_P`), Prop 15, IPW
unbiasedness, the two counterexamples. Numerical eigenvalues: Lemma 6, Prop 7, Prop 8, Theorem 5
on random rules, and Lemma S5 on a non-computable `G`.
