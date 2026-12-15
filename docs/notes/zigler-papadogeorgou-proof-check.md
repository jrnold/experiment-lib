# Proof check: Zigler & Papadogeorgou, "Bipartite causal inference with interference" (arXiv:1807.08660)

Lean: `ExperimentLib/Papers/ZiglerPapadogeorgou/` (namespace `ExperimentLib.ZP`).
Sorry-free. `#print axioms` on all 201 definitions, theorems, lemmas and aliases of JRN-642, and on
the 118 added for the asymptotics (JRN-647), shows only `propext`, `Classical.choice` and
`Quot.sound`, or a subset of them. The modules are built by the
`ExperimentLib.Papers.ZiglerPapadogeorgou.+` glob in `lakefile.toml`;
`ExperimentLib.lean` does not import them. `Paper.lean` indexes the results by the paper's
numbering (`Paper.eq_6`, `Paper.sec_5_2_unbiased`, `Paper.eq_13_counterexample`, ...). Python
mirror: `tests/test_exact_zigler_papadogeorgou.py` (exact `Fraction` enumeration).

Source: arXiv v1, LaTeX source
(`~/data/experiment-lib/papers/1807.08660/tex/Bipartite_Interference_Draft.tex`; macros in
`commands-book.tex`). Licence: arXiv non-exclusive distribution licence (verified on the arXiv abs page:
arxiv.org/licenses/nonexclusive-distrib/1.0). The paper is largely
conceptual. It numbers its displayed equations (1)–(16) and two assumptions (Assumption 1,
positivity; Assumption 2, ignorability), and states no numbered theorems. Structured SUTVA (§3.2)
and the unbiasedness claim of §5.2 are unnumbered. The text after `\end{document}` (draft
`𝒫`-indexed definitions, grant text, interference functions `g`) is dead and was ignored.

## Summary

The mathematics is linear and mostly right as stated. The §5.2 claim that the cluster IPTW
estimator is unbiased when the propensity score is known holds, and more broadly than stated: for
any interference sets (with the propensity of `A_{T_j}`), with positivity needed only where the
weights are nonzero, and with any dependence between clusters. Under ignorability and positivity it
also identifies the super-population mean on a finite joint law. The paper asserts this with
citations and gives no proof.

The §5.2 asymptotic claims (l. 294 and l. 321: eq. (16) is consistent and asymptotically normal as
`K → ∞`, with a known propensity) also hold, in two forms (JRN-647):

- **Super-population.** Clusters are iid draws of a size class, a cluster type (covariates and
  potential outcomes) and a treatment vector, with finitely many types per class and clusters of
  several sizes. Under ignorability and positivity in every size class, eq. (16) is strongly
  consistent for `E[Ȳ^k(A_{i*} = a, α)]` and `√K(Ŷ − E[Ȳ^k]) → N(0, Var Ŷ^k)`; the same holds
  for the contrasts (13)–(14). These statements (`sec_5_2_*`) take finitely many size classes,
  covariate values and potential-outcome tables (`Fintype`), a restriction relative to l. 321,
  which allows general covariates. On general types the same CLT holds under the overlap floor
  `ρ > 0` of the commented-out super-population positivity (`clusterIPW_consistent_of_overlap`,
  `clusterIPW_clt_of_overlap`), centred at `E Ŷ^k`; identification of that mean with the estimand
  is proved only on finite types.
- **Design-based.** For a fixed population of `K` clusters with independent assignment across
  clusters, a known cluster propensity at least `ρ > 0` and bounded outcomes, the standardized
  eq. (16) is within `rinottErr(1, K, (2B/ρ)/(K√Var Ŷ))` of `N(0, 1)` in Kolmogorov distance, for
  every `K`. Under `Var Ŷ ≥ c/K` this is `O(1/√K)`, which gives the CLT uniformly over
  populations.

With an estimated parametric propensity score (l. 321) the claim holds as a smooth stacked
Z-estimator (JRN-647 part 3). In general (`EstimatedPropensity.lean`), stacking `θ = (β, τ)` with
the score `ψ = (s_β, g_β − τ)` gives `√K(τ̂ − τ₀) → N(0, v M vᵀ)`, `v` the `τ`-row of `V⁻¹`,
`V = E ∂ψ`, `M = E ψψᵀ` (the sandwich), given Causalean's regularity and two assumed inputs,
consistency of `θ̂` and an `o_p(K^{-1/2})` estimating-equation residual. Two instances, both with
one interventional unit per cluster, discharge every hypothesis:

- **Saturated logistic model** (`EstimatedSaturated.lean`): one parameter per size class and
  covariate value, so the propensity may depend on the covariates. On finite types, when every cell
  has both treatments possible, this model is correctly specified (`sat_spec`). Under ignorability,
  with every size class possible and both treatments possible at every covariate value, eq. (16) with the
  estimated propensity score is consistent and `√K`-asymptotically normal for the
  super-population estimand, with limiting variance
  `Var g − ∑_c Ḡ_c²/(q_c p_c(1 − p_c)) ≤ Var g`.
  These hypotheses imply Assumption 1 (`positivity_of`) but are stronger than it: every covariate
  value must have positive mass and every size class must be possible, so covariate values of zero
  mass are excluded. (Review, 2026-12-10.)
- **Intercept-only logistic model** (`EstimatedPropensity.lean`): the same propensity for every
  cluster, so correct specification means a constant true propensity and ignorability is
  trivial. Limiting variance `Var g − Ḡ²/(p̄(1 − p̄)) ≤ Var g`.

In both instances the estimated root is exact (`σ(β̂_c) = Ā_c`) and the estimator is strongly
consistent. The variance reduction (estimating the propensity score does not increase the
asymptotic variance, the effect discussed by Hirano, Imbens and Ridder 2003, Econometrica
71(4):1161–1189, doi:10.1111/1468-0262.00442, and Lunceford and Davidian 2004, Statistics in
Medicine 23(19):2937–2960, doi:10.1002/sim.1903; both verified on Crossref) is proved for these two
instances only, not for the general layer.

Two findings and one remark:

1. **Eq. (13) is a different, cluster-averaged estimand (minor to moderate, interpretive).** The
   paper defines its population average potential outcome as `Ȳ(A_{i*} = a, α) = K⁻¹ ∑_k Ȳ^k`
   (§5.1), and eq. (16) is unbiased for it by design. The per-zip-code effects (8)–(9) differ from
   (13)–(14) in general: `D̄E^*(α) = ∑_k (|M^k|/M) DE^{k*}(α)`. The defects are the text's claim
   that (8)–(9) "can be constructed from (11) and (12) as" (13)–(14), and §6's reading of the
   cluster-averaged estimate as "fewer hospitalizations on average per zip code". Both hold only
   for equal cluster sizes, or when the cluster effects are uncorrelated with cluster size. An
   unbiased estimator of the per-zip-code (8) exists.
2. **Positivity as printed is not enough for a finite variance (minor).** On finitely many
   cluster types Assumption 1 (propensity `> 0`) is enough: every statistic has finite variance.
   With an unbounded covariate space it is not. With a covariate `n ∈ ℕ`,
   `Pr(X = n) = Pr(A = 1 | X = n) = 2^{-(n+1)}` and `Y ≡ 1`, the IPW statistic has mean `1` but
   infinite variance, so there is no finite-variance `√K` CLT. The paper defers to the super-population
   assumptions of Papadogeorgou et al. 2017, and its commented-out super-population positivity
   has the needed floor `ρ > 0`. The defect is presentational: the printed assumption is not the
   one the claim needs.
3. **Remark on a prose gloss (nit).** §5.1 glosses `Ȳ^k(A_{i*} = a, α)` as the cluster average
   "when `p*` receives treatment `a` and all other `p_i` in the cluster receive allocation program
   `α`". Eq. (10) is formally a per-unit average with `p*_{i(j)}` depending on `j`, and the paper
   never claims a single allocation program. As a caution on the gloss only: when a plant is key
   for one zip code and an ordinary member of another's interference set, no single allocation of
   the plants produces all the key-associated laws (Definition 6 of the 2025 follow-up).

The remaining notation slips are listed under Findings.

**Index tags (JRN-648).** `Paper.lean` tags eqs. (13) and (14) `corrected` with severity
`moderate`: the finding is interpretive, but §6 reads the cluster-averaged estimate as a per-zip-code
effect, which changes what a reader would conclude when cluster sizes vary. The known-propensity
asymptotics are `conditional` with severity `minor` (finding 2: the proofs take finitely many types or
an overlap floor `ρ > 0` that the printed Assumption 1 lacks). The estimated-propensity asymptotics
are `conditional` with severity `remark` (proved for the saturated and intercept-only logistic
models, and in general given consistency and a residual condition). Eq. (12)'s dropped `α'` and the
§5.1 gloss (finding 3) are `asStated` with severity `nit`.

## Setting as formalized

Interventional units `N` (`𝒫`) and outcome units `M` (`ℳ`) are finite types. The interference
mapping is a Boolean matrix `T : M → N → Bool` with `iset T j = T_j` and `dset T i = T^⊤_i`. The
general results take any `S : M → Finset N`, as in JRN-639. Structured SUTVA is
`PSIM.BSUTVA`, and outcomes are functions on local assignments `PSIM.Loc S j = ↥(S j) → Bool`
(`structuredSUTVA_iff` proves the "or equivalently" form).

For `p_i ∈ T_j`:

- `Oth S j i` is the type of the other units of `T_j`.
- `ins i a s` is the local assignment `(A_i = a, A_{(-i)} = s)`.
- An allocation strategy `π : Alloc S` gives weights `π j i a s = π(s | A_i = a; α)`, which may
  depend on `j`, `i` and `a`.
- `IsProb π` says each conditional law sums to one.

The phrase "allocations adhering to `α`" in eq. (2) can mean a restricted support (fixed
proportions, as in Hudgens and Halloran) or Bernoulli allocation. The general `π` covers both;
§6's Bernoulli numerator is `bernAlloc α`.

The design-based results take an assignment law `D : FiniteDesign (N → Bool)`, which is the law
given the covariates. Under ignorability it does not depend on the potential outcomes, and
`PSIM.pi1 D S j` is the propensity of `A_{T_j}`. Under partial interference `T_j = P^k`, so this is
the cluster propensity `f(A^k | W^k, X^k)` of eq. (15).

The observational results take a joint law `P` on `Ω × Z` of cluster types (covariates and
potential-outcome tables) and treatment vectors, with covariate map `c`. Ignorability is
conditional independence of the treatment vector and the type given the covariates,
`P(ω, z) P_C(c ω) = P_Ω(ω) P_{CZ}(c ω, z)`. The propensity is `P_{CZ}/P_C`.

## Coverage map

| Paper | Statement | Class | Lean |
|---|---|---|---|
| §3.2 Structured SUTVA (i)–(ii) | outcomes depend on `A_{T_j=1}` only; "or equivalently" | already covered (JRN-639 B-SUTVA) + iff | `StructuredSUTVA` (= `PSIM.BSUTVA`), `structuredSUTVA_iff` |
| §4 prose | individual effects "for every `(p_i, m_j)` pair" | new (zero off `T_j`) | `indCE_update_not_mem` |
| §3.2 / Fig. 1(a) | clusters with SUTVA: one unit per row, block structure | new | `Ta_eq_blockMap` |
| §3.2 / Fig. 1(b), §5 | partial interference: `T_j = T_{j'}` in a cluster, `T_j^⊤ T_{j'} = 0` otherwise | new | `blockMap_eqOrDisjoint`, `partial_iff`, `Tb_eq_blockMap` |
| §3.2 / Fig. 1(c) | general mapping, not partial; `T₁ = (1,1,0)`, `T^⊤₂ = (1,1,1,1)` | new | `not_eqOrDisjoint_Tc`, `Tc_ne_blockMap` |
| §3.2, `T = diag` | reduces to no interference (two potential outcomes) | new | `Yi_single`, `DEij_single`, `IEij_single` |
| Eq. (1) | primitive individual effect | definition | `indCE` |
| Eq. (2) | individual average potential outcome | definition | `Yi` (`sum_ins` reindexes) |
| Eqs. (3)–(4) | `DE_{(i,j)}`, `IE^a_{(i,j)}` | definition | `DEij`, `IEij` |
| Eq. (5) | `ℳ`-indexed APO | definition | `YM` |
| Eqs. (6)–(7) | `DE_j = ∣T_j∣⁻¹ ∑ DE_{(i,j)}`, same for `IE` | new (linearity) | `DEj_eq`, `IEj_eq` |
| §4.2 | `D̄E_ℳ`, `ĪE_ℳ` | definition | `DEbarM`, `IEbarM` |
| §4.3 | `𝒫`-indexed effects (prose only in the live text) | new relation | `DEi`, `sum_card_DEj_eq`, `DEbarM_eq_DEbarP` |
| Eqs. (8)–(9) | key-associated population effects | definition | `DEstar`, `IEstar` |
| Eq. (10) | cluster APO | definition | `Ybark`, `Ybarpop` |
| Eqs. (11)–(12) | cluster effects as averages of `DE_{(i*,j)}` | new (linearity); (12) drops `α'` | `DEk_eq`, `IEk_eq` |
| Eqs. (13)–(14) | cluster-averaged estimands; text says they construct (8)–(9) | different estimand; "can be constructed" holds only for equal cluster sizes | `DEstarK`, `IEstarK`, `DEstar_eq_weighted`, `IEstar_eq_weighted`, `DEstar_eq_DEstarK`, `IEstar_eq_IEstarK`, `Clustered.DEstar_ne_DEstarK` |
| Eqs. (15)–(16) | cluster and population IPTW estimators | specialization of JRN-639 `wt` | `hatYk`, `hatYpop`, `gKey`, `sum_gAt_Y` |
| §5.2 claim | (15) unbiased for (10), (16) for its population analogue, known propensity | direct specialization of `PSIM.E_wt` | `E_hatYk`, `E_hatYpop`, `E_hatDEstarK`, `E_hatIEstarK` |
| Assumption 1 | positivity of the cluster propensity | definition (design and observational) | `FullPos`, `pos_of_fullPos`, `Positivity`, `PosG` |
| Assumption 2 | ignorability `A^k ⊥ Y^k(·) ∣ W^k, X^k` | definition (conditional independence) | `Ignorable`, `jointOf_ignorable` |
| §5.2 claim, observational | IPW identifies the super-population mean | new | `obs_ipw`, `obs_hatYk`, `jointOf`, `prop_jointOf`, `jointOf_positivity` |
| §5.2 claim (l. 294, l. 321), known propensity, super-population | `Ŷ` consistent and asymptotically normal as `K → ∞` | new (strong law, Mathlib CLT) | `ae_tendsto_clusterIPW`, `clusterIPW_asymp_normal`, `E_clusterIPW`, `fin_consistent`, `fin_clt`, `sampleMean_ae_tendsto`, `sampleMean_clt` |
| §5.2 claim, contrasts (13)–(14) | the effect estimators are consistent and asymptotically normal | new | `ae_tendsto_clusterIPW_DE`, `clusterIPW_DE_asymp_normal`, `ae_tendsto_clusterIPW_IE`, `clusterIPW_IE_asymp_normal` |
| §5.2 claim, known propensity, fixed population | asymptotic normality as `K → ∞` | new, with a finite-`K` Kolmogorov bound (Rinott, diagonal dependency graph) | `indep_kolmogorov`, `indep_kolmogorov_floor`, `design_kolmogorov`, `ipwAvg_kolmogorov_le`, `ipwAvgDE_kolmogorov_le`, `design_clt`, `Var_clusterAvg`, `E_ipwAvg` |
| Assumption 1, super-population form | finite variance | holds for finitely many types; fails without a floor `ρ` in general (finding 2) | `memLp_of_fintype`, `memLp_ipw_of_overlap`, `ipw_clt_of_overlap`, `Counterexample.not_memLp_ipw` |
| §5.2 claim (l. 321), estimated propensity score | `Ŷ` with `e_θ̂` plugged in is consistent and asymptotically normal, sandwich variance | new: general stacked Z-estimator (consistency and residual assumed); saturated logistic model (covariate-dependent propensity, always correctly specified) and intercept-only logistic model (constant propensity), one unit per cluster, fully discharged; variance no larger than with the known propensity score, proved for these instances | `sec_5_2_estimated_consistent`, `sec_5_2_estimated_asymp_normal`, `sec_5_2_estimated_spec`, `sec_5_2_estimated_variance`, `sec_5_2_estimated_variance_le`, `sec_5_2_estimated_regularity`, `sec_5_2_sandwich`, `sec_5_2_estimated_influence`, `sec_5_2_estimated_intercept_*` |
| Assumption 1 with a floor `ρ`, general types | eq. (15) in `L²`, consistent and asymptotically normal around `E Ŷ^k` | new | `sec_5_2_cluster_overlap_consistent`, `sec_5_2_cluster_overlap_clt`, `abs_clusterIPW_le` |
| §4.3 "estimators can be derived" only for key-associated effects | `ℳ`-indexed and (8) also estimable | new (via JRN-639 `E_hatTau`) | `E_hatY_DEstar`, `E_hatY_IEstar`, `E_hatY_DEbarM` |
| §6 numerator | `∏ α^{A_k}(1 − α)^{1 − A_k}` | definition, is a probability | `bernAlloc`, `bernAlloc_isProb` |
| §5.1 prose gloss | `Ȳ^k` read as one allocation program | remark: eq. (10) is per-unit; the gloss would need an implementable program, which need not exist | `implementable_marg`, `not_implementable_key`, `not_implementable_bern` |
| §3.1 | projections to one level, exposure mappings | not formalizable (prose, modelling choices) | — |
| §2, §6 | power-plant application, cluster construction, results | not formalizable (empirical) | — |

Existing material checked and not reused beyond JRN-639: `AronowSamii` and `Core/Exposure`
(exposure mappings on one level of unit), `Core/Model/DirectIndirect.lean` (`pairEffect`,
design-averaged direct and indirect effects on one level of unit), `Bipartite/` (the Harshaw et
al. linear exposure-response model), Causalean's `TwoStageInterference` (unipartite two-stage
designs). None states the allocation-strategy estimands of eq. (2) or the cluster IPTW estimator.

## Witnesses

`Witness.lean`:

- **`Clustered`.** Three plants and three zip codes in two clusters, `P¹ = {p₀, p₁}`,
  `M¹ = {m₀, m₁}`, `P² = {p₂}`, `M² = {m₂}` (Figure 1(b) with one zip code fewer). Each zip code of
  the first cluster is affected by two plants, and the key plant of `m_j` is `p_j`, so the keys
  differ within a cluster. The assignment is Bernoulli(1/2) and the allocation is §6's
  Bernoulli(1/2). The setup holds (`structure_`), eqs. (15)–(16) are unbiased (`unbiased`,
  `unbiased_DE`), the counterexample to (13) holds (`DEstar_ne_DEstarK`), and the key-associated
  laws are not implementable (`not_implementable`).
- **`General`.** Figure 1(c): overlapping sets that are not partial interference, under
  Bernoulli(1/2). The 2025 estimator is unbiased for (8) and for `D̄E_ℳ` (`unbiased_DEstar`,
  `unbiased_DEbarM`).
- **`Obs`.** One cluster of two plants and two zip codes, each zip code affected by both plants.
  There are two equally likely cluster types, the covariate is the type, and the propensity
  depends on the covariate (Bernoulli 1/3 or 2/3). Ignorability, positivity and
  `prop = kernel` hold (`assumptions`), and eq. (15) identifies `E[Ȳ^k]` (`identified`).

`WitnessAsym.lean`, for the asymptotics. Clusters have one or two plants and as many zip codes,
`T_j = P^k`, the key plant of zip code `j` is plant `j`, and the allocation is §6's
Bernoulli(1/2):

- **`Asym.Super`.** The size class is a fair coin, the cluster type is a fair coin and is the
  covariate, and the treatment vector is Bernoulli(1/3) or Bernoulli(2/3) by covariate.
  Ignorability, positivity and `prop = kernel` hold in both classes (`assumptions`); an iid
  sequence with this law exists (the infinite product measure, `iid`); eq. (16) is consistent and
  asymptotically normal for any potential outcomes (`consistent`, `asymp_normal`); and with
  `Y ≡ 1` the limiting variance is positive (`var_pos`).
- **`Asym.Design`.** Two fixed clusters, of sizes 1 and 2, with Bernoulli(1/2) and Bernoulli(1/3)
  designs. A propensity floor `ρ > 0` exists (`prop_floor`), `Var Ŷ > 0` with `Y ≡ 1`
  (`var_pos`), and the Kolmogorov bound holds (`kolmogorov`).

`WitnessEstimated.lean`, for the estimated propensity. One plant per cluster and one or two zip
codes (the `Asym` sizes), both keyed to the plant; the size class and the cluster type are fair
coins, and the type is the covariate and sets the outcomes.

- **`Estimated.SatWit`.** The propensity depends on the covariate, Bernoulli(1/3) or
  Bernoulli(2/3) as in `Asym.Super`. Ignorability holds (`hI`), both treatments are possible at
  every covariate value (`hprop`), the coordinates of the infinite product are an iid sample
  (`S`), and eq. (16) with the estimated saturated propensity is consistent and asymptotically
  normal for the estimand with variance at most the known-propensity one (`consistent`,
  `asymp_normal`).
- **`Estimated.Wit`.** The plant is treated with probability `1/3` whatever the covariate, so the
  intercept-only model is correctly specified at `logit(1/3)` (`pbar_eq`, `spec`). Assumptions 1–2
  hold (`assumptions`), and eq. (16) with the estimated propensity is consistent and
  asymptotically normal (`consistent`, `asymp_normal`) with a variance strictly below the
  known-propensity one: `Ḡ = −1` (`Gj_eq`) and the gap is `9/2` (`var_lt`).

The Python mirror adds:

- unbiasedness under random non-product designs, dependent within and across clusters;
- the necessity side of positivity: zero propensity where `g ≠ 0` biases the estimator;
- a confounded kernel that breaks observational identification;
- the eq. (2) Bernoulli bridge: `Ȳ_j(A_i = a, α)` equals the Bernoulli(`α`) expectation over all
  plants with `A_i := a`;
- random checks of the block-map characterization and the cluster-weighting identity;
- `D̄E_ℳ ≠ D̄E_𝒫` on Figure 1(c), with equality on a biregular mapping;
- for the asymptotics: the closed form `Var Ŷ^k = ∑_z (∑_j g_j Y_j)²/(|M^k|² f(z)) − (Ȳ^k)²`, and
  `Var Ŷ = K⁻² ∑_k Var Ŷ^k` under independent cluster designs (exact);
- the Kolmogorov bound against the exact distribution of the standardized eq. (16) at
  `K = 2, 4, 6`. The bound holds but exceeds 1 there (about 110 to 380, against exact distances
  0.05 to 0.21): it is `O(1/√K)` with large constants, so it is informative only for large `K`;
- super-population identification with two cluster sizes (exact) and a seeded Monte Carlo check
  of the CLT (`K = 400`, 400 replications, coverage of the 95% interval within 0.92–0.98);
- the counterexample's partial sums: mass and IPW mean `1 − 2^{-N}`, second moment `N`;
- the Kolmogorov bound at large `K`, on `K` identical one-unit clusters with Bernoulli(1/3)
  assignment. The Rinott bound exceeds 1, and so says nothing, until `K` is about `10⁷`; at
  `K = 10⁷` and `10⁸` it is 0.33 and 0.11, against exact distances of `1.5 · 10⁻⁴` and
  `4.7 · 10⁻⁵` (binomial CDF on a ±12 sd window by the pmf ratio recursion; Hoeffding bounds the
  mass outside). At every tested `K` the exact distance is at least half the largest atom and
  below `1/√K`, which holds whatever the lattice phase. The bound's `1/√K` scaling is a property
  of its formula. The `K = 2, 4, 6` check above is a sanity check only;
- the DE weights of `ipwAvgDE_kolmogorov_le` have disjoint supports, `|g₁ − g₀| ≤ 1`, which
  gives the constant `2B/ρ`;
- the estimated-propensity sandwich (exact, random finite laws): for the intercept-only model
  the Jacobian entry `−(1 − p̄)`, `v M vᵀ = E[(g − τ + Ḡ s/(1 − p̄))²] = Var g − Ḡ²/(p̄(1 − p̄))`,
  and on the witness law `τ₀ = 3/2` with a strict variance reduction; for the saturated model,
  with three cells, `A_c = −q_c(1 − p_c)` and `v M vᵀ = E[IF_τ²] = Var g − ∑_c Ḡ_c²/(q_c p_c(1 −
  p_c))`; a seeded Monte Carlo (`K = 400`, 1500 replications) puts `K Var τ̂` within 12% of the
  sandwich and below the known-propensity variance;
- the estimating function: the Lean `s = A/σ(β) − 1` and the likelihood score `A − σ(β)` have the
  same root and give the same influence function of `τ̂`, although their Jacobians differ
  (`−(1 − p̄)` and `−p̄(1 − p̄)`).

## Findings

1. **Eq. (13) is a different, cluster-averaged estimand (minor to moderate, interpretive).**
   - *Text.* Eq. (8) is `\bar{DE}^*(\alpha) = \frac{1}{M}\sum_{j=1}^M DE_{(i^*,j)}(\alpha)`. §5.1
     defines the population average potential outcome as `\bar{Y}(A_{i^*}=a, \alpha) = \sum_k
     \bar{Y}^k(A_{i^*}=a, \alpha) / K`, and §5.2 states (16)'s unbiasedness for that cluster
     average, so (16) targeting (13) is by design. The text also says "Population-level effects
     defined in (8) and (9) can be constructed from (11) and (12) as"
     `DE^*(\alpha) = \frac{1}{K}\sum_k DE^{k*}(\alpha)` (13), and likewise for (14). §6 reads the
     estimate as "fewer hospitalizations on average per zip code".
   - *Lean.*
     - In general `D̄E^* = ∑_k (|M^k|/M) DE^{k*}` (`DEstar_eq_weighted`, `IEstar_eq_weighted`).
     - The two agree when every cluster has the same number of outcome units
       (`DEstar_eq_DEstarK`, `IEstar_eq_IEstarK`).
     - Counterexample (`Clustered.DEstar_ne_DEstarK`): cluster sizes 2 and 1 with
       `DE_{(i*,j)} = (1, 1, 0)` give `D̄E^* = 2/3` but `K⁻¹ ∑_k DE^{k*} = 1/2`. The Python
       mirror checks that the estimator (16) has mean 1/2.
   - *Consequence.* The "can be constructed" sentence and §6's per-zip-code reading hold only for
     equal cluster sizes, or when the cluster effects are uncorrelated with cluster size. §6 has
     23,458 zip codes in 50 clusters; whether the two estimands differ there is not checked.
   - *Repair.* An unbiased estimator of the per-zip-code (8) exists: the unit-average estimator
     of the 2025 follow-up, `PSIM.hatY` with the key-associated weights (`E_hatY_DEstar`,
     `E_hatY_IEstar`). Alternatively weight cluster `k` by `|M^k|/M`.
2. **Positivity as printed does not give a finite variance (minor, presentational).**
   - *Text.* Assumption 1: the cluster propensity "is positive for all `a^k`". l. 321: under
     "superpopulation (of clusters) versions of Assumption 1 and Assumption 2 as stated in
     [Papadogeorgou et al. 2017]", eq. (16) "is consistent and asymptotically normal". The
     commented-out super-population positivity (l. 328) is "there exists `ρ > 0` such that
     `f > ρ` with probability 1".
   - *Lean.*
     - With finitely many cluster types every statistic is in `L²` (`memLp_of_fintype`), so
       positivity is needed only for identification (`E_clusterIPW`), not for the variance.
     - With a floor `ρ > 0` and bounded outcomes the IPW statistic is bounded and the CLT holds on
       any observation space (`memLp_ipw_of_overlap`, `ipw_clt_of_overlap`).
     - Counterexample (`Counterexample`): one unit per cluster, a covariate `n ∈ ℕ` with
       `Pr(X = n) = 2^{-(n+1)}`, propensity `Pr(A = 1 | X = n) = 2^{-(n+1)} > 0` (`ν_singleton`)
       and `Y ≡ 1`. The IPW statistic is integrable with mean `1 = E Y(1)` (`integral_ipw`), so
       consistency still holds, but its second moment is `∑_n 1 = ∞` (`lintegral_ipw_sq`,
       `not_memLp_ipw`).
   - *Consequence.* Read literally, the printed Assumption 1 does not support the asymptotic
     normality claim when covariates are continuous or unbounded. The claim defers to the 2017
     paper's super-population assumptions, and the draft's own commented-out version has the
     floor `ρ`, so this is a presentational gap, not an error in the claim.
   - *Not formalized.* What the `√K` sums do when the variance is infinite. They need not lack a
     normal limit altogether: here the tail is `Pr(|IPW| > t) ≍ t⁻²` and the truncated second
     moment grows like `log t`, so the statistic is in the normal domain of attraction with
     `√(K log K)` normalization. What fails is the `√K` rate with a finite variance. The Lean
     statement is the infinite second moment.
3. **Remark on the §5.1 prose gloss (nit).**
   - *Text.* §5.1 describes `Ȳ^k(A_{i*} = a, α)` as "the cluster-level average potential outcome
     when `p*` receives treatment `a` and all other `p_i` in the cluster receive allocation
     program `α`".
   - *Reading.* Eq. (10) is formally a per-unit average with key unit `p*_{i(j)}` depending on `j`,
     and the paper never claims a single allocation program; only the gloss suggests one.
   - *Lean.* `not_implementable_key` covers a unit `k` that is key for `m_j`, lies in `T_{j'}`, is
     not key for `m_{j'}`, and has `m_{j'}`'s allocation giving `A_k = a` probability other than
     one. Then no law on the plants' assignments has all these local laws as marginals
     (`PSIM.Implementable`). Under §6's Bernoulli allocation with `0 < α < 1` this is
     `not_implementable_bern`, witnessed by `Clustered.not_implementable`.
   - *Consequence.* A caution for readers of the gloss: `Ȳ^k` is an average of unit-level
     counterfactuals, not the outcome of a single cluster policy.
4. **Notation (minor).**
   - (a) Eq. (12)'s right side is `IE^a_{(i^*,j)}(\alpha)` and eq. (14)'s is `IE^{ka*}(\alpha)`;
     both drop `α'`. `IEk_eq` states (12) with `α'`.
   - (b) The superscript order varies: `IE^{k*a}`, `IE^{ka*}`, `IE^{a*}` and `\bar{IE}^{*a}`.
   - (c) `\bar{IE}_\mathcal{M} = \frac1M\sum IE_j(\alpha)` drops `a` and `α'` (`IEbarM` keeps
     them).
   - (d) §4.4 says `p*` is "defined for every `m_j ∈ 𝒫`"; this should be `ℳ`.
   - (e) §6's numerator `∏_{p_{k≠i} ∈ T_j} α^{A_k}(1 − α)^{1 − A_k}` reuses `k`, the cluster
     index, for a plant, and writes `i` for `i*`.
   - (f) §4 says individual effects are defined "for every `(p_i, m_j)` pair". Eq. (2) needs
     `p_i ∈ T_j`, and off `T_j` structured SUTVA makes the effect zero
     (`indCE_update_not_mem`).
5. **Understated scope (positive).**
   - The §5.2 unbiasedness needs positivity only where `1(A_{i*} = a) π(·) ≠ 0`, not for every
     cluster vector (Assumption 1) (`E_hatYk` takes `PSIM.Pos`).
   - It needs no independence between clusters.
   - It holds for any interference sets, with the propensity of `A_{T_j}` in place of the cluster
     propensity.
   - The paper estimates only key-associated effects, "a subset of `ℳ`-indexed effects for which
     estimators can be derived from existing work". The `ℳ`-indexed `D̄E_ℳ` of §4.2 is estimated
     without bias by the same construction with weights `|T_j|⁻¹ ∑_{i ∈ T_j} g_{(i,j)}`
     (`E_hatY_DEbarM`).

Checked and correct: the "or equivalently" form of structured SUTVA; eqs. (6), (7) and (11); the
Figure 1 matrices and the downwind and upwind sets quoted in the text; the partial-interference
description (rows equal within a cluster and orthogonal across clusters). The converse also holds
(`partial_iff`): nonempty, pairwise equal-or-disjoint interference sets always come from a
clustering. Also checked: the reduction to no interference when each outcome unit has one
interventional unit, and §6's numerator being a probability.

## Relation to JRN-639 (Papadogeorgou, Song, Imbens & Mealli 2025)

The 2025 paper is the design-based follow-up in the same bipartite setting, and this
formalization builds on it rather than redefining it:

- Structured SUTVA is `PSIM.BSUTVA`; `T_j` is the 2025 intervention set `𝒩_m`; local assignments,
  restrictions and implied designs are `PSIM.Loc`, `PSIM.res` and `PSIM.pi1`.
- The key-associated allocation of outcome unit `j` is a 2025 stochastic intervention
  `h_j(v) = 1(v_{i*} = a) π(v_{(-i*)} | a; α)` (`gKey`). Eq. (15)'s term is `PSIM.wt`, and its
  unbiasedness is `PSIM.E_wt` plus the reindexing `sum_gAt_Y`.
- Eq. (8) is the 2025 target `PSIM.barY` with these weights, and the 2025 estimator `PSIM.hatY`
  (unit average) is unbiased for it by `PSIM.E_hatTau` (`E_hatY_DEstar`). Eq. (16) is a
  cluster-reweighted version of the same estimator.
- The 2025 Definition 6 (`PSIM.Implementable`) is what makes remark 3 precise.
- New here:
  - the observational layer (Assumptions 1–2 on a finite joint law);
  - the cluster averages and their weighting finding;
  - the interference-mapping characterization;
  - allocation strategies that condition on one unit's treatment (eq. (2));
  - the `ℳ`/`𝒫` double counting.
- The 2025 variance and consistency results (Theorems 1–4) apply to the unit-average estimator.
  The 2018 paper makes no variance claims.

## Not formalized

- **Estimated propensity beyond the two instances.** The general layer (`component_asymLinear`,
  `component_tendsto_normal`) takes consistency of `θ̂` and the `o_p(K^{-1/2})` residual as
  hypotheses: Causalean has no general consistency theorem for Z-estimators (uniform law of large
  numbers, identifiability) and no existence result for roots. Only the saturated and the
  intercept-only logistic models, with one interventional unit per cluster, discharge them.
  Parametric models that are not saturated (for example logistic in continuous covariates),
  several plants per cluster (a product of per-plant propensities), and §6's cluster random
  effect are not formalized; neither is variance reduction for the general layer.
- **The limit law when the variance is infinite** (finding 2): the `√(K log K)` normal limit is
  not formalized.
- **§3.1** (projections to one level of unit, exposure-mapping redefinitions): prose about
  modelling choices.
- **§2 and §6**: the power-plant application, the 30 km cluster construction, the propensity
  model and the results.
- **Text after `\end{document}`**: dead draft material (formal `𝒫`-indexed equations, grant text,
  interference functions `g_j(A, T)`).

## Modules

- `Setting.lean`: interference sets, structured SUTVA, `ins`/`drop`/`sum_ins`, allocation
  strategies, eqs. (1)–(9), the one-unit reduction.
- `Mapping.lean`: block mappings and `partial_iff`, Figure 1, `𝒫`-indexed effects and double
  counting.
- `Estimator.lean`: key-associated weights, eqs. (10)–(16), §5.2 unbiasedness, finding 1, the
  2025 estimator for (8), (9) and `D̄E_ℳ`.
- `Bernoulli.lean`: §6's allocation, product sums, remark 2.
- `Observational.lean`: Assumptions 1–2 on a finite joint law, `obs_ipw`, `obs_hatYk`, `jointOf`.
- `Superpopulation.lean`: sample means of iid cluster observations (strong law, CLT), finite
  observation types, overlap in general spaces, the mixture over cluster sizes, the §5.2
  consistency and asymptotic normality of eq. (16) and the contrasts, and the counterexample of
  finding 2.
- `EstimatedPropensity.lean`: linear functionals of smooth stacked Z-estimators (asymptotic
  linearity, normality, the sandwich form, the stacked influence function), the intercept-only
  logistic instance with every hypothesis discharged, variance reduction, and the bridge to eq.
  (16) and the super-population estimand.
- `EstimatedSaturated.lean`: the saturated logistic instance (one parameter per size class and
  covariate value), with every hypothesis discharged, its correct specification, variance
  reduction, and the bridge to eq. (16).
- `DesignCLT.lean`: independent cluster designs, the finite-`K` Kolmogorov bound, the variance
  floor, the IPTW forms and the uniform CLT.
- `Witness.lean`: the `Clustered`, `General` and `Obs` witnesses and the counterexample.
- `WitnessAsym.lean`: the `Asym.Super` and `Asym.Design` witnesses.
- `WitnessEstimated.lean`: the `Estimated.SatWit` and `Estimated.Wit` witnesses.
- `Paper.lean`: aliases by paper numbering.

## Verification

- `lake build` (full) succeeds; logs `~/data/experiment-lib/zp-*.log`.
- `#print axioms`: `~/data/experiment-lib/zp-axioms.log` (script `ZpAxioms.lean` beside
  it). All 201 declarations depend on `[propext, Classical.choice, Quot.sound]` or a subset.
  JRN-647: `zpa-axioms.log` (script `ZpAsymAxioms.lean`), 118 declarations, same result.
  JRN-647 part 3 and the review fixes: `zpe-axioms.log` (script `ZpEstAxioms.lean`), 224
  declarations (`EstimatedPropensity`, `EstimatedSaturated`, `WitnessEstimated`, the new overlap
  lemmas, the changed `ν_singleton` and DE bound, and the new `Paper` aliases), same result.
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_zigler_papadogeorgou.py`:
  56 passed.

## Licence

arXiv non-exclusive distribution licence (arXiv-1.0), verified on the arXiv abs page. The paper is not eligible for
formal-papers; it is listed under "Not eligible: third-party arXiv-1.0" in
`docs/notes/paperlib-contributions.md`.
