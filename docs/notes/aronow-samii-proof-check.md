# Proof check: Aronow & Samii (2017), "Estimating average causal effects under general interference"

**Date:** 2026-09-30; asymptotic parts (Proposition 3.1, §7) added 2026-12-05 (M41a)
**Source:** Aronow & Samii, "Estimating average causal effects under general interference, with
application to a social network experiment", Ann. Appl. Stat. 11(4), 1912–1947
(doi:10.1214/16-aoas1005), arXiv:1305.6156. I read the arXiv LaTeX source
(`interference-aoas-r2-corrected-2018-06-20.tex`), §§3–8 and the appendix proofs in full.

Read from: LaTeX source (arXiv 1305.6156v4, `interference-aoas-r2-corrected-2018-06-20.tex`)

Provenance of the reading. The 2026-09-30 formalization (monorepo commit `3341d836`,
cluster-randomization M16) read the LaTeX through the arXiv MCP server: its handoff
(`cluster-randomization/docs/notes/aronow-samii-handoff.md`) directs fetching it with
`mcp__arxiv__get_paper_latex` into the scratchpad and lists the main file by the name above, and
the note written then names the same file. That copy and the session transcript are gone. The
v4 e-print (dated 2018-06-21) has the same main file, so `arxivVersion := 4` matches what was
read. The copy now in `~/data/experiment-lib/papers/1305.6156/src/` was downloaded on 2026-12-14;
on that date every finding below that depends on printed symbols (findings 1, 2, 4 and 7, the
equation and condition numbering) and every outline statement was checked against it. All hold.

- Numbering: lemmas, propositions and corollaries are numbered within sections, with separate
  counters (`\newtheorem{prop}{Proposition}[section]`). So §4 has Lemma 4.1, Proposition 4.1
  (bias with simulated probabilities) and Proposition 4.2 (the contrast estimator); §5 has
  Lemma 5.1 and Propositions 5.1–5.6. Conditions are numbered globally: 1 (proper
  specification), 2 (consistency), 3 (boundedness), 4 (pairwise dependence), 5 (local
  dependence), 6 (nonzero limiting variance), 7 (misspecification).
- Equation numbers below are those of the arXiv source: (1) HT total, (2) its variance, (3) the
  contrast, (4)–(6) Proposition 4.2, (7) the variance estimator, (8) the covariance estimator,
  (9)–(10) their zero-pair versions, (11) the effect-variance estimator, (12)–(13) the
  difference estimator, (14) regression, (15) Hájek, (16) misspecification.

**Method.**

- **Read by hand:** every statement and proof in §§3–8 and the appendix.
- **Existing Lean (Causalean).** The pinned Causalean already formalizes most of §§3–6:
  `Experimentation/DesignBased/{Exposure,PotentialOutcome,HT/*}.lean` and
  `Experimentation/ExposureMappingInterference/**`. I read its definitions of the estimators
  (`htTotal`, `htVarEst`, `htA2`, `htCovEst`, `htCovEstA`, `htEffectVarEst(A)`) and theorem
  statements against the paper and did not redo them.
- **New Lean (M16):** `lean/ClusterSel/ExposureMapping.lean`, `ExposureHajek.lean`
  (paper-independent), `AronowSamii.lean`, `AronowSamiiSim.lean`. All sorry-free, standard
  axioms only (checked with `#print axioms` for all 49 new theorems).
- **New Lean (M41a):** `lean/ClusterSel/AronowSamiiAsymptotic.lean`: Proposition 3.1 and the
  asymptotic claims of §7, with a satisfiability witness (M16's independent fair coins). Sorry-free,
  standard axioms only (checked with `#print axioms` for all 52 public theorems).
- **Numerical checks:** `tests/test_exact_aronow_samii.py` (42 tests). It enumerates Bernoulli,
  complete-randomization and cluster designs on a 6-unit graph with the paper's four-level
  exposure mapping, in exact rationals. The designs have zero joint probabilities, both same
  exposure and cross exposure, so the Young corrections are exercised.
- **Numerical checks (M41a):** `tests/test_exact_aronow_samii_asymptotic.py` (30 tests), on the
  same designs. It checks the exact identities and bounds behind the M41a limits, Proposition
  3.1's replicate expectations, two sequence checks along the witness, and the counterexample in
  finding 7.

## Summary

  | Result                                                                     | Verdict                                                                                                                     | Lean                                                                                                                                                 |
  | -------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- |
  | §3 framework (design, exposure mapping, `πᵢ(d)`, `πᵢⱼ(d)`, `πᵢⱼ(d_k,d_l)`) | Correct                                                                                                                     | Causalean `expo`, `prop`, `propPairSame`, `propPairCross`, `propPairCross_self_of_ne`                                                                |
  | Proposition 3.1 (simulated probabilities converge a.s.)                    | Correct; the proof says "without replacement" where it means with replacement (pairwise independent draws suffice)          | `ae_tendsto_simSame_and_simCross`, `_diag`, `_infinitePi` (M41a; Mathlib SLLN)                                                                                 |
  | Conditions 1–2                                                             | Correct                                                                                                                     | Causalean `ProperlySpecified`, `Yobs`, `Yobs_eq_sum`                                                                                                 |
  | Lemma 4.1 (HT total: unbiased, eq. (2))                                    | Correct                                                                                                                     | Causalean `E_htTotal`, `Var_htTotal`; `E_htTotal_and_Var_htTotal`                                                                                       |
  | **Proposition 4.1** (relative bias with simulated `π̂`)                     | **False for outcomes of mixed sign.** The expectation in the proof is right; the last inequality needs outcomes of one sign | `E_htTotalSim`, `E_htTotalSim_sub_eq`; `htTotalSim_relBias_counterexample`; corrected `abs_relBias_htTotalSim_le_of_sameSign`                                           |
  | Proposition 4.2 (contrast: eqs. (4)–(6))                                   | Correct                                                                                                                     | Causalean `E_htEffect`, `Cov_htTotal` (labelled "4.4" there); eq. (5) `Var_htEffect`; `E_Var_htEffect_and_Cov_htTotal`                                        |
  | Lemma 5.1, Propositions 5.1–5.3, 5.5, 5.6                                  | Correct                                                                                                                     | Causalean `E_htVarEst`, `E_htVarEst_eq_addBias`, `E_htVarEst_add_htA2_ge`, `E_htCovEst_le`, `E_htCovEstA_le`, `E_htEffectVarEstA_ge`                 |
  | Exact biases of the §5 estimators (not in the paper)                       | New                                                                                                                         | `E_htA2`, `E_htVarEst_add_htA2`, `E_htCovEstA`, `E_htEffectVarEstA`, `_eq_iff` versions                                                              |
  | Props. 5.2 and 5.6 as Causalean's `IsConservativeVarEst`                   | Correct                                                                                                                     | `isConservative_htVarEst_add_htA2`, `isConservative_htEffectVarEstA`; finite-sample `chebyshev_htEffect` (`Pr(\|τ̂ − τ\| ≥ ε) ≤ E V̂/ε²`)              |
  | Proposition 5.4 (no effect ⇒ `Ĉov` unbiased)                               | Correct; it is also necessary                                                                                               | Causalean `E_htCovEst_eq_of_noEffect`; iff: `E_htCovEst_eq_iff`; does not extend to `Ĉov_A`: `htCovEstA_noEffect_biased`                             |
  | Proposition 6.1 (consistency)                                              | Correct                                                                                                                     | `htEffect_consistent_of_bounded_dep` (paper's Conditions 3–4, contrast); Causalean `htMean_consistent_of_bounded_dependency`                                      |
  | **Condition 5** (local dependence)                                         | **Vacuous as printed** (a typo in the definition of `h`); Proposition 6.2 fails under the printed reading                   | `literalDep_of_refl`; counterexample in Python                                                                                                       |
  | **Proposition 6.2** (Wald intervals)                                       | **False as printed** (major; findings 2 and 9, verified in Python, not in Lean). Repaired: Conditions 3 and 6, Condition 5 read as a dependency graph, and `1/πᵢⱼ` bounded give liminf coverage `≥ 1 − α` | `htEffect_wald_coverage` (`WaldInterval.lean`), `Var_sum_vhatPair_le`, `varPairTerm_unbounded`; Causalean `conservative_wald_liminf_of_feasible_studentized_cdf`, `dependency_studentized_cdf`, `var_edge_sum_le` |
  | §7.1 difference estimator                                                  | Correct (finite-sample parts)                                                                                               | `diffTotal_eq_resid`, `E_diffTotal`, `Var_diffTotal`, `E_resid_varEst_ge`, `E_resid_effectVarEst_ge`, `diffTotal_shift`                              |
  | §7.1 regression estimator (linear `g = ξx`, estimated `ξ̂`)                 | Correct given `ξ̂ → ξ*`; the paper gives no conditions. The gap to `ŷ_G(ξ*)` is exactly `(ξ̂ − ξ*)(xᵀ − x̂ᵀ)`                  | `regTotal_sub_diffTotal`, `regTotal_asymp_equiv` (`√N`), `regTotal_consistent` (M41a)                                                                |
  | §7.2 Hájek: `E Ŵ = N`, Hartley–Ross bound, WLS                             | Correct                                                                                                                     | `E_htWeight`, `hajekMean_bias` (exact), `abs_hajekMean_bias_le`, `hajekEffect_bias`, `hajekMean_wls_le`, `hajekMean_add_const` vs `htMean_add_const` |
  | §7.2 Hájek: consistency, both variances → 0, bias ratio → 0                | Correct (asserted without proof)                                                                                            | `hajekMean_consistent`, `hajekEffect_consistent`, `Var_hajekMean_tendsto_zero`, `Var_htWeight_tendsto_zero`, `hajek_bias_ratio_tendsto_zero` (M41a)  |
  | §7.2 Hájek linearization                                                   | Correct under a bounded dependency degree `∑ᵢ∑ⱼ gᵢⱼ ≤ KN`                                                                   | `card_mul_hajekMean_eq_regTotal`, `hajek_linearization` (M41a)                                                                                       |
  | §7 linearized variance estimators "consistent"                             | **Too strong.** Asymptotically equal to the fixed-residual estimator, which is conservative, not consistent; needs `1/πᵢⱼ` bounded on positive pairs | `htVarEstA_shift`, `abs_htVarEstA_le`, `linearized_varEst_equiv`, `hajek_linearized_varEst` (M41a)                                                   |
  | Proposition 8.1 and Corollary 8.1 (misspecification)                       | Correct                                                                                                                     | `E_htTotalObs`, `E_htEffectObs`, `sum_misspecWeight`                                                                                                 |
  | Ugander et al. and Leung as instances                                      | New                                                                                                                         | `htExp_eq_htEffectObs`, `htExp_eq_htEffect`, `E_htExp_of_AS`, `hatY_eq_htMean_*`; `expHat_eq_htEffectObs`                                            |

## Paper outline

Reconstructed from the LaTeX on 2026-12-14, after the Lean was written (this template postdates
the formalization), so it is not the frozen pre-Lean outline the guide asks for. Statements are
transcribed from `interference-aoas-r2-corrected-2018-06-20.tex`; `[...]` marks omitted prose.
The labels for §7 are this note's, since §7 states its claims in running text.

```yaml
estimand: |
  \mu(d_k) = \frac{1}{N}\sum_{i=1}^N y_i(d_k)=\frac{1}{N}y^T(d_k) for each exposure d_k, and
  \tau(d_k, d_l) = \frac{1}{N}\sum_{i=1}^N y_i(d_k) - \frac{1}{N}\sum_{i=1}^N y_i(d_l)
settings:
  finite-design:
    random: "the assignment vector Z only, hence the exposures D_i = f(Z, theta_i)"
    fixed: "the N units, the exposure mapping f and traits theta_i, the potential outcomes y_i(d_k) (or the randomization potential outcomes y_i^r(z) in Section 8), and covariates x_i"
    law: "a known design Pr(Z = z) = p_z on Omega = {z : p_z > 0}; in Sections 4 and 5, 0 < pi_i(d_k) < 1 for all i and k"
    results: ["§3 framework", "Condition 1", "Condition 2", "Eq. (1)", "Lemma 4.1", "Proposition 4.2", "Eq. (7)", "Lemma 5.1", "Proposition 5.1", "§5 A_2 correction", "Proposition 5.2", "Eq. (8)", "Proposition 5.3", "Proposition 5.4", "Eq. (10)", "Proposition 5.5", "Eq. (11)", "Proposition 5.6", "§7.1 difference estimator", "§7.2 Hájek: finite sample", "Condition 7", "Proposition 8.1", "Corollary 8.1"]
  simulated-replicates:
    random: "the assignment Z and R replicate assignments z_1, ..., z_R"
    fixed: "the design, the exposure mapping, and the potential outcomes"
    law: "each replicate drawn from the randomization plan p_z; replicates independent of each other and of Z (the proof's 'without replacement' is a slip, finding 4)"
    results: ["Proposition 3.1", "Proposition 4.1"]
  growing-populations:
    random: "for each N, the assignment of the design applied to U_N"
    fixed: "a sequence of nested finite populations (U_N), with their potential outcomes, exposure mappings, and designs"
    law: "the experimental design reapplied anew to each U_N; limits as N tends to infinity, in probability unless said otherwise"
    results: ["Condition 3", "Condition 4", "Condition 5", "Condition 6", "Proposition 6.1", "Proposition 6.2", "§7.1 regression estimator", "§7.2 Hájek: consistency", "§7.2 Hájek: linearization", "§7 linearized variance estimators", "§7 remaining asymptotics"]
  empirical:
    random: "simulated assignments on the Add Health networks; the field experiment's assignment"
    fixed: "the observed networks and outcomes"
    law: "treatment assigned without replacement with uniform probability to 1/10 of individuals in each school (simulation)"
    results: ["§9–10 simulation and field experiment"]
results:
  - label: "§3 framework"
    kind: result
    source: own
    statement: |
      Define the exposure that unit $i$ receives as $D_i = f(\Z, \theta_i)$, a random variable
      with support $\Delta_i \subseteq \Delta$ and for which $\Pr(D_i = d) = \pi_i(d)$. [...]
      $$\pi_i(d_k) = \sum_{\z \in \Omega} \I(f(\z,\theta_i)=d_k)\Pr(\Z=\z)
      = {\sum_{\z \in \Omega} p_\z \I(f(\z,\theta_i)=d_k)}.$$
      [...] we define $\pi_{ij}(d_k)$ as the probability of the joint event that both units $i$
      and $j$ are subject to exposure $d_k$, and we define $\pi_{ij}(d_k, d_l)$ as the
      probability of the joint event that units $i$ and $j$ are subject to exposures $d_k$ and
      $d_l$, respectively. [...] The non-symmetric $N \times N$ matrix
      $$\I_k \bP \I_l' = \left[\begin{array}{cccc} 0 & \pi_{12}(d_k,d_l) & \hdots & \pi_{1N}(d_k,d_l) \\
      \pi_{21}(d_k,d_l) & 0 & \hdots & \pi_{2N}(d_k,d_l) \\ \vdots & \vdots & \ddots & \\
      \pi_{N1}(d_k,d_l) & \pi_{N2}(d_k,d_l) &  & 0 \\ \end{array} \right],$$
      yields all joint probabilities across exposure conditions $k$ and $l$. The zeroes on the
      diagonal are due to the fact that a unit cannot be subject to multiple exposure conditions
      at once.
    inherits: []
    depends_on: []
    readings:
      - choice: "which claim in the framework is a result"
        reading: "pi_ii(d_k, d_l) = 0 for k != l; the rest of the section defines terms"
        evidence: "it is the only assertion in Section 3 besides Proposition 3.1, and the proof of Proposition 4.2 uses it ('first note that pi_ii(d_k,d_l) = 0')"
  - label: "Proposition 3.1"
    kind: result
    source: own
    statement: |
      [...] produce $R$ random replicate $\z$s based on the randomization plan. From these $R$
      replicates, we can construct an $N \times R$ indicator matrix, $\widehat{\I}_k$, for each
      of the $k=1,...,K$ exposure conditions. [...] an estimator for
      $\mathbf{I}_k\mathbf{P}\mathbf{I}_k'$ [...] is
      $(\hat{\mathbf{I}}_k\hat{\mathbf{I}}_k' + \iota_N)/(R+1)$, where $\iota_N$ is an
      $N \times N$ identity matrix. Similarly, an estimator for
      $\mathbf{I}_k\mathbf{P}\mathbf{I}_l'$ [...] is $(\hat{\mathbf{I}}_k\hat{\mathbf{I}}_l')/R$.

      As $R \rightarrow \infty$,
      $$(\hat{\mathbf{I}}_k\hat{\mathbf{I}}_k' + \iota_N)/(R+1) \overset{a.s.}{\rightarrow}
      \mathbf{I}_k\mathbf{P}\mathbf{I}_k', \text{ and } (\hat{\mathbf{I}}_k\hat{\mathbf{I}}_l')/R
      \overset{a.s.}{\rightarrow} \mathbf{I}_k\mathbf{P}\mathbf{I}_l'.$$
    inherits: []
    depends_on: ["§3 framework"]
    readings:
      - choice: "the joint law of the replicates"
        reading: "z_1, z_2, ... are i.i.d. draws from p_z (pairwise independence suffices)"
        evidence: "'random replicate z's based on the randomization plan' and the proof's appeal to the strong law; 'without replacement' in the proof would make the draws dependent and exhaust Omega (finding 4)"
      - choice: "what is fixed as R grows"
        reading: "N, the design, and the exposure mapping are fixed; convergence is entrywise"
        evidence: "the limits are the fixed matrices I_k P I_k' and I_k P I_l'"
  - label: "Condition 1"
    kind: assumption
    source: own
    statement: |
      [Properly specified exposure mapping] For all $i \in \{1,...,N\}$ and
      $\z, \z' \in \Omega$ such that $f(\z,\theta_i) = f(\z',\theta_i)$,
      $y_i^r(\z) = y_i^r(\z')$.
    inherits: []
    depends_on: ["§3 framework"]
    readings: []
  - label: "Condition 2"
    kind: assumption
    source: own
    statement: |
      [Consistent potential outcomes]
      $$Y_i = \sum_{k=1}^K \mathbf{I}(D_i = d_k) y_i(d_k), \forall i \in \{ 1,...,N \}. $$
    inherits: ["Condition 1"]
    depends_on: []
    readings: []
  - label: "Eq. (1)"
    kind: definition
    source: own
    statement: |
      Suppose all units have non-zero probabilities of being subject to each of the $K$
      exposures: $0 < \pi_i(d_k) < 1$ for all $i$ and $k$. [...]
      \begin{equation}
      \widehat{y^T_{HT}}(d_k) = \sum_{i=1}^N \I(D_i=d_k)\frac{Y_i}{\pi_i(d_k)}
      \end{equation}
    inherits: []
    depends_on: ["§3 framework"]
    readings: []
  - label: "Lemma 4.1"
    kind: result
    source: own
    statement: |
      $$\E[\widehat{y^T_{HT}}(d_k)] = \sum_{i=1}^N y_i(d_k)$$
      \begin{align}
      \Var[\widehat{y^T_{HT}}(d_k)] & = \sum_{i=1}^N \pi_i(d_k)[1-\pi_i(d_k)] \left[
      \frac{y_i(d_k)}{\pi_i(d_k)} \right]^2 \nonumber \\ & \hspace{1em} + \sum_{i=1}^N
      \sum_{j \ne i} [\pi_{ij}(d_k)- \pi_i(d_k)\pi_j(d_k)]\frac{y_i(d_k)}{\pi_i(d_k)}
      \frac{y_j(d_k)}{\pi_j(d_k)}. \label{eq:total_variance}
      \end{align}
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Proposition 4.1"
    kind: result
    source: own
    statement: |
      [...] $(\hat{\mathbf{I}}_k\hat{\mathbf{I}}_k' + \iota_N)/(R+1)$, which has diagonal
      elements, $$\widehat{\pi_i}(d_k) = \frac{X_i + 1}{R + 1},$$ where
      $X_i = \sum_{r=1}^R \mathbf{I}_r(f(\mathbf{z}_r, \theta_i) = d_k)$ [...] Define the
      Horvitz-Thompson estimator that uses the $\widehat{\pi_i}(d_k)$ estimates:
      $$\widehat{y^T_{HT,R}} (d_k) = \sum_{i=1}^N \mathbf{I}(D_i = d_k)\frac{Y_i}{\widehat{\pi_i}(d_k)}.$$
      [...] The relative bias for $\widehat{y^T_{HT,R}} (d_k)$ is bounded as
      $$\left| \frac{\E[\widehat{y^T_{HT,R}} (d_k)] - y^T(d_k)}{y^T(d_k)} \right| \le
      (1-\pi_0(d_k))^{R+1},$$
      where $\pi_0(d_k) = \min_i\{ \pi_i(d_k) \}$.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Proposition 3.1", "Lemma 4.1"]
    readings:
      - choice: "what the expectation averages over"
        reading: "the experiment's assignment Z and the R replicates jointly, the replicates i.i.d. from p_z and independent of Z"
        evidence: "the proof's first line factors E[(R+1)/(X_i+1)] out of E[I(D_i = d_k)]"
      - choice: "the sign of the outcomes"
        reading: "none assumed; y_i(d_k) real, y^T(d_k) != 0"
        evidence: "nothing in Sections 3 and 4 restricts signs; the bound's last step needs one-signed outcomes (finding 1)"
  - label: "Proposition 4.2"
    kind: result
    source: own
    statement: |
      \begin{equation}
      \E[\widehat {\tau_{HT}}(d_k,d_l)] = \frac{1}{N}\sum_{i=1}^N y_i(d_k) -
      \frac{1}{N}\sum_{i=1}^N y_i(d_l)
      \end{equation}
      \begin{align}
      \Var(\widehat {\tau_{HT}}(d_k,d_l)) = & \frac{1}{N^2}\left\{\Var[\widehat{y^T_{HT}}(d_k)]
      + \Var[\widehat{y^T_{HT}}(d_l)] \right. \nonumber \\ & \left. \hspace{3em}
      - 2\Cov[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)]\right\},
      \end{align}
      where
      \begin{align}
      \Cov[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)]
      & = \sum_{i=1}^N \sum_{j \ne i} \frac{y_i(d_k)}{\pi_i(d_k)} \frac{y_j(d_l)}{\pi_j(d_l)}
      \left[\pi_{ij}(d_k,d_l)- \pi_i(d_k)\pi_j(d_l) \right] \nonumber \\ & \hspace{1em}
      - \sum_{i=1}^N y_i(d_k)y_i(d_l).
      \end{align}
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Lemma 4.1", "§3 framework"]
    readings:
      - choice: "whether d_k and d_l are distinct"
        reading: "k != l"
        evidence: "the covariance's diagonal term -y_i(d_k) y_i(d_l) comes from pi_ii(d_k, d_l) = 0, which holds only for distinct exposures"
  - label: "Eq. (7)"
    kind: definition
    source: own
    statement: |
      Given $\pi_{ij}(d_k) > 0$ for all $i,j$, the Horvitz-Thompson estimator for
      $\Var[\widehat{y^T_{HT}}(d_k)]$ is
      \begin{align}
      \widehat{\Var}[\widehat{y^T_{HT}}(d_k)] & = \sum_{i \in U}\I(D_i=d_k)[1-\pi_{i}(d_k)]
      \left[ \frac{Y_i}{\pi_i(d_k)} \right]^2 \nonumber \\ & \hspace{1em} + \sum_{i \in U}
      \sum_{j \in U \backslash i} \I(D_i=d_k)\I(D_j=d_k) \nonumber \\ & \hspace{4em} \times
      \frac{\pi_{ij}(d_k)-\pi_{i}(d_k)\pi_{j}(d_k)}{\pi_{ij}(d_k)}\frac{Y_i}{\pi_i(d_k)}
      \frac{Y_j}{\pi_j(d_k)}.
      \end{align}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "terms with pi_ij(d_k) = 0, used by Proposition 5.1"
        reading: "they are 0, by the convention 0/0 = 0"
        evidence: "'(This notation requires that we define 0/0 = 0.)' after Proposition 5.1"
  - label: "Lemma 5.1"
    kind: result
    source: own
    statement: |
      If $\pi_{ij}(d_k) > 0$ for all $i,j$, then
      $\E[\widehat{\Var}[\widehat{y^T_{HT}}(d_k)] ] = \Var[\widehat{y^T_{HT}}(d_k)].$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (7)", "Lemma 4.1"]
    readings: []
  - label: "Proposition 5.1"
    kind: result
    source: "cited: aronow_samii_zeropairwise, Proposition 1 (reproduced in the paper's appendix)"
    statement: |
      If $\pi_{ij}(d_k) = 0$ for some $i,j$, then
      $\E[\widehat{\Var}[\widehat{y^T_{HT}}(d_k)] ] = \Var[\widehat{y^T_{HT}}(d_k)] + A,$
      where $$A= \sum_{i \in U} \sum_{j \in \{U \backslash i:\pi_{ij}(d_k)=0\}} y_i(d_k)y_j(d_k).$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (7)", "Lemma 4.1"]
    readings:
      - choice: "whether 'for some i,j' includes i = j"
        reading: "i != j; the identity also holds, with A = 0, when no pair has pi_ij(d_k) = 0"
        evidence: "pi_ii(d_k) = pi_i(d_k) > 0, and A sums over j in U minus i"
  - label: "§5 A_2 correction"
    kind: definition
    source: own
    statement: |
      Another option is to use the following correction term (derived via Young's inequality),
      $$\widehat{A_2}(d_k) = \sum_{i \in U}\sum_{j \in \{ U \backslash i : \pi_{ij}(d_k) = 0\}}
      \left[\frac{\I(D_i=d_k)Y_i^2}{2\pi_{i}(d_k)} + \frac{\I(D_j=d_k)Y_j^2}{2\pi_{j}(d_k)}\right],$$
    inherits: []
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Proposition 5.2"
    kind: result
    source: "cited: aronow_samii_zeropairwise, Corollary 2 (reproduced in the paper's appendix)"
    statement: |
      $$\E \left[ \widehat{\Var}[\widehat{y^T_{HT}}(d_k)] + \widehat{A_2}(d_k) \right] \ge
      \Var[\widehat{y^T_{HT}}(d_k)],$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Proposition 5.1", "§5 A_2 correction"]
    readings: []
  - label: "Eq. (8)"
    kind: definition
    source: own
    statement: |
      For the case where $\pi_{ij}(d_k,d_l) > 0$ for all $i,j$ such that $i \neq j$, we propose
      the Horvitz-Thompson-type estimator for the covariance
      \begin{align}
      \widehat{\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)] & = \sum_{i \in U}
      \sum_{j \in U \backslash i}\Bigg[ \frac{\I(D_i = d_k)\I(D_j = d_l)}{\pi_{ij}(d_k,d_l)}
      \frac{Y_i}{\pi_i(d_k)} \frac{Y_j}{\pi_j(d_l)} \nonumber \\ & \hspace{5.5em} \times
      [\pi_{ij}(d_k,d_l) - \pi_i(d_k)\pi_j(d_l)]\Bigg] \nonumber \\ & \hspace{1em}
      - \sum_{i \in U}\left[ \frac{\I(D_i = d_k) Y_i^2}{2\pi_i(d_k)}
      + \frac{\I(D_i = d_l) Y_i^2}{2\pi_i(d_l)}\right].
      \end{align}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Proposition 5.3"
    kind: result
    source: "cited: aronow_samii_zeropairwise, Proposition 2 (reproduced in the paper's appendix)"
    statement: |
      If $\pi_{ij}(d_k,d_l) > 0$ for all $i,j$ such that $i \neq j$,
      $$\E \left[ \widehat{\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)] \right] \le
      {\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)],$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (8)", "Proposition 4.2"]
    readings: []
  - label: "Proposition 5.4"
    kind: result
    source: "cited: aronow_samii_zeropairwise, Corollary 1 (reproduced in the paper's appendix)"
    statement: |
      If $\pi_{ij}(d_k,d_l) > 0$ for all $i,j$ such that $i \neq j$ and for all $i \in U$,
      $y_i(d_l) = y_i(d_k)$
      $$\E \left[ \widehat{\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)] \right] =
      {\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)],$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (8)", "Proposition 4.2"]
    readings: []
  - label: "Eq. (10)"
    kind: definition
    source: own
    statement: |
      \begin{align}
      \widehat{\Cov_A}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)] & = \sum_{i \in U}
      \sum_{j \in \{ U \backslash i : \pi_{ij}(d_k,d_l) > 0 \}}\Bigg[ \frac{\I(D_i = d_k)
      \I(D_j = d_l)}{\pi_{ij}(d_k,d_l)} \nonumber \\ & \hspace{10em} \times
      \frac{Y_i}{\pi_i(d_k)} \frac{Y_j}{\pi_j(d_l)} \nonumber \\ & \hspace{10em} \times
      [\pi_{ij}(d_k,d_l) - \pi_i(d_k)\pi_j(d_l)] \Bigg] \nonumber \\ & \hspace{1em}
      - \sum_{i \in U} \sum_{j \in \{ U : \pi_{ij}(d_k,d_l) = 0\} }\left[
      \frac{\I(D_i = d_k) Y_i^2}{2\pi_i(d_k)} \right. \nonumber \\ & \hspace{10em} \left.
      + \frac{\I(D_j = d_l) Y_j^2}{2\pi_j(d_l)}\right].
      \end{align}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "whether the second sum includes j = i"
        reading: "yes: j ranges over U, and pi_ii(d_k, d_l) = 0, so every diagonal pair is a zero pair"
        evidence: "the index set is {U : pi_ij(d_k,d_l) = 0}, not U minus i, matching (9), whose last term 'subsumes' the diagonal term of (6)"
  - label: "Proposition 5.5"
    kind: result
    source: own
    statement: |
      $$\E \left[ \widehat{\Cov_A}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)] \right] \leq
      {\Cov}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)],$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (10)", "Proposition 4.2"]
    readings: []
  - label: "Eq. (11)"
    kind: definition
    source: own
    statement: |
      \begin{align}
      \widehat{\Var}[\widehat {\tau_{HT}}(d_k,d_l)] & = \frac{1}{N^2} \left\{
      \widehat{\Var}[\widehat{y^T_{HT}}(d_k)] + \widehat{A_2}(d_k) +
      \widehat{\Var}[\widehat{y^T_{HT}}(d_l)] + \widehat{A_2}(d_l) \right.\nonumber \\ &
      \left.\hspace{3.75em} - 2\widehat{\Cov_A}[\widehat{y^T_{HT}}(d_k),\widehat{y^T_{HT}}(d_l)]
      \right\} .
      \end{align}
    inherits: []
    depends_on: ["Eq. (7)", "§5 A_2 correction", "Eq. (10)"]
    readings: []
  - label: "Proposition 5.6"
    kind: result
    source: own
    statement: |
      $$\E \left[ \widehat{\Var}[\widehat {\tau_{HT}}(d_k,d_l)] \right] \ge
      {\Var}[\widehat {\tau_{HT}}(d_k,d_l)] ,$$
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (11)", "Proposition 5.2", "Proposition 5.5", "Proposition 4.2"]
    readings: []
  - label: "Condition 3"
    kind: assumption
    source: own
    statement: |
      [Boundedness of potential outcomes and exposure probabilities] Potential outcomes and
      exposure probabilities are bounded, so that, for all values $i$ and $d_k$,
      $|y_i(d_k)| \leq c_1 < \infty$ and $|1/\pi_i(d_k)| \leq c_2 < \infty$.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether c_1 and c_2 may depend on N"
        reading: "no: one pair of constants for every U_N"
        evidence: "the consistency proof bounds N^2 Var by c_3^2 N + c_3^2 sum g_ij with c_3 free of N"
  - label: "Condition 4"
    kind: assumption
    source: own
    statement: |
      Define a pairwise dependency indicator $g_{ij} $ such that if $g_{ij} = 0$, then
      $D_i \independent D_j$, else let $g_{ij} = 1$.

      [Restrictions on pairwise dependence] $\sum_{i=1}^{N} \sum_{j=1}^{N} g_{ij} = o(N^{2})$.
    inherits: []
    depends_on: []
    readings:
      - choice: "how g is chosen when D_i and D_j are independent"
        reading: "any 0/1 array with g_ij = 0 only for independent pairs; the condition asks that some such array have o(N^2) ones"
        evidence: "the definition only constrains g_ij = 0; the proof uses only that implication"
  - label: "Condition 5"
    kind: assumption
    source: own
    statement: |
      Define a binary dependency indicator $h_{ij}$ over all pairs $(i,j) \in \{1,2,...,N\}
      \times \{1,2,...,N\}$, where $h_{ij}$ satisfies the following: for any pair of disjoint
      sets $\Gamma_1$ and $\Gamma_2 \subseteq \{1,...,N\}$ such that there exists no pair
      $(i,j)$ with $h_{ij} = 1$ and either (i) $i \in \Gamma_1$ and $j \not\in \Gamma_2$, (ii)
      $j \in \Gamma_1$ and $i \not\in \Gamma_2$, (iii) $i \not\in \Gamma_1$ and
      $j \in \Gamma_2$, or (iv) $j \not\in \Gamma_1$ and $i \in \Gamma_2$,
      $\{D_i, i \in \Gamma_1\}$ and $\{D_i, i \in \Gamma_2\}$ are independent.

      [Local dependence] There exists a finite constant $m$ such that, for all $U_N$,
      $i \in 1,...,N$, $\sum_{j=1}^{N} h_{ij} \leq m$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the printed definition of h against the intended one"
        reading: "the printed text is formalized as printed (literalDep); the intended reading, a dependency graph (blocks with no h-edge between them are independent, h_ii = 1), is the one the proof of Proposition 6.2 uses"
        evidence: "as printed a reflexive h makes every nonempty Gamma_1 inadmissible, so the condition is vacuous (finding 2); the gloss 'equivalent to assuming that dependencies across exposures can be represented by a dependency graph' states the intent"
  - label: "Condition 6"
    kind: assumption
    source: own
    statement: |
      [Nonzero limiting variance.] $N \Var [ \widehat {\tau_{HT}}(d_k,d_l)] \rightarrow c$,
      where $c > 0$.
    inherits: []
    depends_on: ["Proposition 4.2"]
    readings: []
  - label: "Proposition 6.1"
    kind: result
    source: own
    statement: |
      Given Conditions 3 and 4,
      $\widehat{\tau_{HT}}(d_k,d_l) - \tau(d_k,d_l) \overset{p}{\longrightarrow} 0$ as
      $N \rightarrow \infty$.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Condition 3", "Condition 4", "Proposition 4.2", "Lemma 4.1"]
    readings: []
  - label: "Proposition 6.2"
    kind: result
    source: own
    statement: |
      Given Conditions 3, 5, and 6, Wald-type intervals constructed as
      $$\widehat {\tau_{HT}}(d_k,d_l) \pm z_{1-\alpha/2}\sqrt{\widehat{\Var}[\widehat
      {\tau_{HT}}(d_k,d_l)]}$$
      will tend to cover $\tau_{HT}(d_k,d_l)$ at least $100(1-\alpha)\%$ of the time for large
      $N$.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Condition 3", "Condition 5", "Condition 6", "Eq. (11)", "Proposition 5.6"]
    readings:
      - choice: "the covered quantity tau_HT(d_k, d_l), which the paper never defines"
        reading: "tau(d_k, d_l), the estimand"
        evidence: "tau(d_k,d_l) is the only effect defined, and the proof's t-statistic centres the estimator at its expectation"
      - choice: "'at least 100(1 - alpha)% of the time for large N'"
        reading: "liminf as N tends to infinity of the coverage probability is at least 1 - alpha"
        evidence: "the proof concludes by Slutsky's theorem with a variance ratio in (0, 1]"
      - choice: "the citation [Theorem 2.7] of chenshao2004 in the proof"
        reading: "a normal approximation for sums of locally dependent variables under Condition 5 as a dependency graph"
        evidence: "the text says Condition 5 lets them 'invoke a central limit theorem for random fields as derived via Stein's Method [Example 2.4.1]'; the cited theorem was not checked against Chen and Shao"
      - choice: "Condition 5, whose printed definition of a dependency indicator is vacuous (finding 2)"
        reading: "a symmetric dependency graph: blocks of exposures with no h-edge between them are independent, and every unit has at most m neighbours"
        evidence: "the proof writes V-hat as a sum over h_ij = 1 and counts quadruples with no edge between {i, j} and {k, l}, which is the dependency-graph reading; finding 11 notes the symmetry"
      - choice: "'by Condition 3' each a_ij(D_i, D_j) is bounded, which needs 1/pi_ij bounded"
        reading: "the repair adds |1/pi_ij(d)| <= c3 for the pairs entering V-hat; the printed statement without it fails (finding 9)"
        evidence: "the weights (pi_ij - pi_i pi_j)/pi_ij in eq. (11) are unbounded as pi_ij -> 0 (varPairTerm_unbounded), and finding 9's design drives the coverage to about 0.91"
  - label: "Eq. (12)"
    kind: definition
    source: own
    statement: |
      We have some predefined function $g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right)
      \rightarrow \mathbb{R}$, where $\mathbf{\xi_i}$ is a parameter vector. [...] We assume
      $\Cov[g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right),Z_i] = 0$ as a sufficient condition
      for unbiasedness. Define
      \begin{equation}
      \widehat{y^{T}_{G}}(d_k) = \sum_{i=1}^N \I(D_i=d_k)\frac{Y_i}{\pi_i(d_k)} - \sum_{i=1}^N
      \I(D_i=d_k)\frac{g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right)}{\pi_i(d_k)} +
      \sum\limits_{i=1}^Ng\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right),
      \end{equation}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "whether g(x_i, xi_i(d_k)) may be random"
        reading: "it is fixed (non-random)"
        evidence: "'Variance estimation proceeds as in Section 5 [...] so long as g is fixed', and g is 'calibrated on auxiliary data'. With a random g, the stated sufficient condition Cov[g, Z_i] = 0 does not give unbiasedness (suspected slip: a g_i that depends on a neighbour's treatment can be uncorrelated with Z_i and correlated with I(D_i = d_k))"
  - label: "§7.1 difference estimator"
    kind: result
    source: own
    statement: |
      [(12)] which is unbiased for $y^T(d_k)$ by
      $$\E\left[- \sum_{i=1}^N \I(D_i=d_k)\frac{g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k)
      \right)}{\pi_i(d_k)} + \sum\limits_{i=1}^Ng\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k)
      \right)\right] = 0.$$
      Define $\epsilon_i(d_k) = Y_i - g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right)$ for cases
      with $D_i = d_k$. Then, by substitution,
      \begin{equation}
      \widehat{y^{T}_{G}}(d_k) = \sum_{i=1}^N \I(D_i=d_k)\frac{\epsilon_i(d_k)}{\pi_i(d_k)} +
      \sum\limits_{i=1}^Ng\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right).
      \end{equation}
      [...] \citet{middleton_aronow11} and \citet{aronow_middleton_unbiased} demonstrate that
      $\widehat{y^{T}_{G}}(d_k)$ is location invariant. Variance estimation proceeds as in
      Section 5, using $\epsilon_i(d_k)$ in place of $y_i(d_k)$ so long as
      $g\left(\mathbf{x_i}, \mathbf{\xi_i}(d_k) \right)$ is fixed.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (12)", "Lemma 4.1", "Proposition 5.2", "Proposition 5.6"]
    readings:
      - choice: "'location invariant'"
        reading: "shifting every y_i(d_k) and every g(x_i, xi_i(d_k)) by c shifts the estimated total by N c"
        evidence: "the contrast drawn with Horvitz-Thompson estimators' 'location non-invariance', under which only the outcomes shift"
      - choice: "what 'variance estimation proceeds as in Section 5' claims"
        reading: "the conservative estimators (7) + A_2 and (11), computed from the residuals epsilon_i(d_k), are conservative for the variance of the difference estimator and its contrast"
        evidence: "the difference estimator is the HT total of the residuals plus a constant (13)"
  - label: "Eq. (14)"
    kind: definition
    source: own
    statement: |
      $$\mathbf{\widehat \xi}(d_k) = \arg\min\limits_{ \mathbf{\xi}(d_k)} \sum\limits_{i: D_i =
      d_k} \frac{1}{\pi_i(d_k)} \left[ Y_i - g\left(\mathbf{x_i}, \mathbf{\xi}(d_k) \right)
      \right]^2,$$
      [...] Then the regression estimator for the total is
      \begin{equation}
      \widehat{y^{T}_{R}}(d_k) = \sum_{i=1}^N \I(D_i=d_k)\frac{Y_i - g\left(\mathbf{x_i},
      \mathbf{\widehat \xi}(d_k) \right)}{\pi_i(d_k)} + \sum\limits_{i=1}^Ng\left(\mathbf{x_i},
      \mathbf{\widehat \xi}(d_k) \right).
      \end{equation}
    inherits: []
    depends_on: ["Eq. (12)"]
    readings: []
  - label: "§7.1 regression estimator"
    kind: result
    source: "cited: sarndal_etal92, pp. 225-239"
    statement: |
      An approximation to the difference estimator is given by regression adjustment using the
      data at hand. [...] In doing so, unbiasedness is compromised although the regression
      estimator is typically consistent \citep[pp. 225-239]{sarndal_etal92}.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (14)", "§7.1 difference estimator"]
    readings:
      - choice: "the conditions under which 'typically consistent' holds; the paper gives none"
        reading: "for the linear working model g = xi x_i: xi-hat converges in probability to some xi*, bounded covariates, Conditions 3 and 4, and for the root-N statement a bounded dependency degree"
        evidence: "the claim is cited, not proved; these are the conditions under which the Lean proves it (finding 7)"
  - label: "§7 linearized variance estimators"
    kind: result
    source: "cited: sarndal_etal92, pp. 236-237 and pp. 172-176"
    statement: |
      Under weak regularity conditions on $g(.)$, a variance estimator based on a Taylor
      linearization of $\widehat{y^{T}_{R}}(d_k)$ is consistent \citep[pp.
      236-237]{sarndal_etal92}. The linearized variance estimator can be computed by
      substituting the residuals, $e_i = y_i(d_k) - g(\mathbf{x_i}, \mathbf{\widehat
      \xi}(d_k))$, for the $y_i(d_k)$ terms in constructing the variance estimator given in
      expression (11). [Section 7.2:] Variance estimation proceeds via Taylor linearization
      \citep[pp. 172-176]{sarndal_etal92}. A linearized variance estimator can be computed by
      substituting the residuals, $u_i = y_i(d_k) - \widehat{\mu_{H}}(d_k)$, for the
      $y_i(d_k)$ terms in constructing the variance estimator given in expression (11).
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (11)", "Eq. (14)", "Eq. (15)"]
    readings:
      - choice: "'consistent' for a variance estimator"
        reading: "N times the estimator minus N times the true variance tends to 0 in probability"
        evidence: "the scaling used for Condition 6 and the proof of Proposition 6.2; the claim fails under it (finding 7), since the estimator is asymptotically conservative"
      - choice: "whether the consistency claim extends to the Hajek linearization in Section 7.2"
        reading: "yes; Section 7.2 gives the same construction and cites the same source"
        evidence: "both paragraphs substitute residuals into (11)"
  - label: "§7 remaining asymptotics"
    kind: result
    source: "cited: sarndal_etal92, pp. 219-244"
    statement: |
      Estimation proceeds as above using $\widehat{y^{T}_{R}}(d_k)$ in place of
      $\widehat{y^{T}_{HT}}(d_k)$ to estimate $y^T(d_k)$. [...] We may use weighted least
      squares to estimate a sensible parameter vector. [...] With additional details on $\I_k$
      and $g(.)$, it is possible to estimate optimal parameter vectors \citep[pp.
      219-244]{sarndal_etal92}, though such values will typically be close to those produced by
      the weighted least squares estimator (barring unusual and extreme forms of clustering).
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (14)", "§7.1 regression estimator", "§7 linearized variance estimators"]
    readings:
      - choice: "what this entry covers"
        reading: "the Section 7 claims beyond the one-exposure, linear or intercept cases: the regression contrast and its linearized variance (11) with residuals from two exposures, a general or nonlinear g, and convergence of the WLS xi-hat"
        evidence: "the paper states them together in running text; they are not formalized"
  - label: "Eq. (15)"
    kind: definition
    source: own
    statement: |
      \begin{equation}
      \widehat{\mu_{H}}(d_k) = \frac{\sum_{i=1}^N \I(D_i=d_k)\frac{Y_i}{\pi_i(d_k)}}{\sum_{i=1}^N
      \I(D_i=d_k)\frac{1}{\pi_i(d_k)}}.
      \end{equation}
    inherits: []
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "the value when no unit has D_i = d_k (0/0)"
        reading: "any fixed convention; the finite-sample results do not depend on it"
        evidence: "the paper is silent; then the HT total and the weight sum are both 0"
  - label: "§7.2 Hájek: finite sample"
    kind: result
    source: "cited: hartley54; sarndal_etal92, p. 176"
    statement: |
      Note that $\E[\sum_{i=1}^N \I(D_i=d_k)\frac{1}{\pi_i(d_k)}] = N$, so that the Hajek
      estimator is the ratio of two unbiased estimators. [...] By \citet{hartley54} and
      \citet[p. 176]{sarndal_etal92},
      $$\left|\E[\widehat{\mu_{H}}(d_k)]-\mu(d_k)\right| \leq \sqrt{\Var\left(\frac{1}{N}
      \sum_{i=1}^N \I(D_i=d_k)\frac{1}{\pi_i(d_k)}\right){\Var\left(\widehat{\mu_{H}}(d_k)
      \right)}}$$
      [...] Practically speaking, the Hajek estimator can be computed using weighted least
      squares, with covariance adjustment through weighted least squares residualization.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (15)", "Lemma 4.1"]
    readings:
      - choice: "'computed using weighted least squares'"
        reading: "mu-hat_H minimizes sum over D_i = d_k of (Y_i - m)^2 / pi_i(d_k) over m, the WLS fit on an intercept"
        evidence: "the WLS criterion of Section 7.1 with g = xi"
  - label: "§7.2 Hájek: consistency"
    kind: result
    source: own
    statement: |
      Under Conditions 3 and 4, both variances will converge to zero, and the bias ratio will
      converge to zero.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Condition 3", "Condition 4", "§7.2 Hájek: finite sample"]
    readings:
      - choice: "'both variances' and 'the bias ratio'"
        reading: "Var(W-hat/N) and Var(mu-hat_H) tend to 0, and |E mu-hat_H - mu| / sd(mu-hat_H) tends to 0; consistency of mu-hat_H in probability follows"
        evidence: "the two variances are those in the Hartley-Ross bound just displayed, which bounds the bias ratio by sd(W-hat/N)"
  - label: "§7.2 Hájek: linearization"
    kind: result
    source: "cited: sarndal_etal92, pp. 172-176"
    statement: |
      Variance estimation proceeds via Taylor linearization \citep[pp. 172-176]{sarndal_etal92}.
    inherits: ["Condition 1", "Condition 2"]
    depends_on: ["Eq. (15)", "§7.2 Hájek: consistency"]
    readings:
      - choice: "what the Taylor linearization asserts"
        reading: "root-N (mu-hat_H - mu - u-bar) tends to 0 in probability, where u-bar is the HT mean of the residuals y_i(d_k) - mu(d_k)"
        evidence: "the standard first-order expansion of a ratio estimator in the cited pages; the paper states no conditions (finding 7)"
  - label: "Condition 7"
    kind: assumption
    source: own
    statement: |
      [Misspecification] There exists some $i \in \{1,...,N\}$ and $\z, \z' \in \Omega$ such that
      $f(\z,\theta_i) = f(\z',\theta_i)$ and $y_i^r(\z) \neq y_i^r(\z')$. Then
      $Y_i = \sum_{\z \in \Omega} \mathbf{I}(\Z = \z) y_i^r(\z), \forall i \in \{ 1,...,N \}.$
    inherits: []
    depends_on: []
    readings:
      - choice: "the role of the existence clause"
        reading: "it only names the situation; Proposition 8.1 uses the observation rule Y_i = sum_z I(Z = z) y_i^r(z), which also covers proper specification"
        evidence: "the proof of Proposition 8.1 never uses the existence of such i, z, z'"
  - label: "Proposition 8.1"
    kind: result
    source: own
    statement: |
      Define $\widehat{y^T_{HT}}(d_k)$ as above but suppose Condition 7 instead of Conditions 1
      and 2. Then,
      \begin{equation}
      \E[\widehat{y^T_{HT}}(d_k)] = \sum_{i=1}^N \sum_{\mathbf{z}:f(\mathbf{z},\theta_i)=d_k}
      w_{i,\z} y_i^r(\mathbf{z}),
      \end{equation}
      where $ w_{i,\z} = {p_{\mathbf{z}}}/ {\pi_i(d_k)}$.
    inherits: []
    depends_on: ["Condition 7", "Eq. (1)"]
    readings:
      - choice: "positivity"
        reading: "pi_i(d_k) > 0, the Section 4 standing assumption"
        evidence: "the weights divide by pi_i(d_k)"
  - label: "Corollary 8.1"
    kind: result
    source: own
    statement: |
      Under Condition 7,
      $$\E[\widehat{\tau_{HT}}(d_k, d_l)] = \frac{1}{N} \sum_{i=1}^N
      \left[\sum_{\mathbf{z}:f(\mathbf{z},\theta_i)=d_k} w_{i,\z} y_i^r(\mathbf{z}) -
      \sum_{\mathbf{z'}:f(\mathbf{z'},\theta_i)=d_l} w_{i,\z'} y_i^r(\mathbf{z}') \right].$$
    inherits: []
    depends_on: ["Proposition 8.1"]
    readings: []
  - label: "§9–10 simulation and field experiment"
    kind: result
    source: own
    statement: |
      We use a naturalistic simulation to illustrate how our framework may be applied and also
      to study operating characteristics of the proposed estimators in a realistic sample.
      [...] We simulate experiments in which a treatment, $\Z$, is randomly assigned without
      replacement and with uniform probability to $1/10$ of individuals in a school network.
      [...] [Section 10: Analysis of a social network field experiment.]
    inherits: []
    depends_on: ["Eq. (11)", "Eq. (15)"]
    readings: []
symbols:
  - name: "Condition numbers"
    meaning: "Conditions are numbered globally (\\newtheorem{cond}{Condition}): 1 proper specification, 2 consistency, 3 boundedness, 4 pairwise dependence, 5 local dependence, 6 nonzero limiting variance, 7 misspecification"
  - name: "Lemma 5.1, Propositions 5.1 to 5.6"
    meaning: "lemmas and propositions have separate counters within sections: Lemma 5.1 is lem:varun (unbiasedness when all pi_ij > 0), Proposition 5.1 is lem:varbias"
  - name: "\\pi_{ij}(d_k, d_l)"
    meaning: "Pr(D_i = d_k, D_j = d_l); zero on the diagonal i = j for k != l (Section 3)"
  - name: "c_3"
    meaning: "in the proof of Proposition 6.1, a bound on |y_i(d_k)| / pi_i(d_k) implied by Condition 3; unrelated to the bound on 1/pi_ij that this note calls c_3 (finding 7)"
  - name: "\\tau_{HT}(d_k,d_l)"
    meaning: "used in Proposition 6.2 and its proof without definition; read as tau(d_k, d_l)"
  - name: "0/0"
    meaning: "defined as 0 in the variance estimators (Section 5)"
```

## Findings

### 1. Proposition 4.1 is false for outcomes of mixed sign

**The statement.** With `π̂ᵢ(d_k) = (Xᵢ + 1)/(R + 1)`, where `Xᵢ` counts the `R` replicates
giving unit `i` exposure `d_k`, the plug-in HT total has relative bias at most
`(1 − π₀(d_k))^{R+1}`, `π₀ = minᵢ πᵢ(d_k)`.

**The proof's first two lines are right.** `E ŷᵀ_{HT,R}(d_k) = ∑ᵢ yᵢ(d_k)[1 − (1 − πᵢ)^{R+1}]`.
The paper takes `E[(R+1)/(Xᵢ+1)] = [1 − (1 − πᵢ)^{R+1}]/πᵢ` without proof. `E_htTotalSim`
proves the whole expectation over the experiment and `R` independent replicates
(`repDesign`). The argument is exchangeability rather than the binomial moment: among the `R + 1`
iid draws, each is equally likely to be the one counted, so `(R+1) E[1(W₀ ∈ A)/#{r : W_r ∈ A}] =
Pr(some draw in A)` (`E_first_div_count`). No positivity is needed.

**The last step fails.** `|∑ᵢ yᵢ(1 − πᵢ)^{R+1}| ≤ |yᵀ|(1 − π₀)^{R+1}` holds when all `yᵢ` have the
same sign. With mixed signs `|yᵀ|` can be far smaller than `∑|yᵢ|`.

**Counterexample** (`htTotalSim_relBias_counterexample`, `test_prop_4_1_expectation_and_counterexample`).
Four equally likely assignments. Unit 0 has exposure `d` on two of them, so `π₀ = 1/2`. Unit 1 has
it on three, so `π₁ = 3/4`. Both are in `(0, 1)`, as §4 assumes. Take `y = (1, −1/2)`, so
`yᵀ = 1/2`. Then:

- the relative bias is `2(1/2)^{R+1} − (1/4)^{R+1}`;
- the claimed bound is `(1/2)^{R+1}`;
- the bound fails for every `R ≥ 0`. At `R = 0` the values are `3/4` against `1/2`.

When `yᵀ = 0` and `y ≠ 0` the relative bias is undefined, and the absolute bias is still
nonzero.

**The fix.** If all `yᵢ(d_k) ≥ 0`, or all `≤ 0`, the bound holds as stated
(`abs_relBias_htTotalSim_le_of_sameSign`, `test_prop_4_1_corrected_nonnegative`). For general outcomes the
proof gives `|bias| ≤ (1 − π₀)^{R+1} ∑ᵢ |yᵢ(d_k)|`. The paper's replicate example (`b = 0.005`,
`π₀ = 0.0005` gives `R ≥ 10,593`) is correct arithmetic for nonnegative outcomes.

### 2. Condition 5 is vacuous as printed

**The definition (§6.2).** `h` is a dependency indicator if, "for any pair of disjoint sets `Γ₁`
and `Γ₂` such that there exists no pair `(i, j)` with `hᵢⱼ = 1` and either (i) `i ∈ Γ₁` and
`j ∉ Γ₂`, (ii) `j ∈ Γ₁` and `i ∉ Γ₂`, (iii) `i ∉ Γ₁` and `j ∈ Γ₂`, or (iv) `j ∉ Γ₁` and
`i ∈ Γ₂`", the blocks `{Dᵢ, i ∈ Γ₁}` and `{Dᵢ, i ∈ Γ₂}` are independent. Condition 5 is then
`∑ⱼ hᵢⱼ ≤ m`.

**Why it is vacuous.** The proof of Proposition 6.2 needs `hᵢᵢ = 1`: it writes the variance
estimator as `N⁻²∑ᵢ∑ⱼ hᵢⱼ aᵢⱼ`, which must keep the diagonal terms. But a reflexive `h` has the
pair `(i, i)` for each `i ∈ Γ₁`, and `i ∉ Γ₂` because the sets are disjoint. So clause (i)
rules out every nonempty `Γ₁`, and clause (iii) every nonempty `Γ₂`. The only admissible pair
is `(∅, ∅)`, which is trivially independent. Hence `hᵢⱼ = 1[i = j]` qualifies for every design,
and Condition 5 holds with `m = 1` for every design (`literalDep_of_refl`).

(With `hᵢᵢ = 0` the printed hypothesis is not vacuous but reversed: it holds exactly when every
edge touching `Γ₁ ∪ Γ₂` runs between `Γ₁` and `Γ₂`, and then asks for independence.) The intended
condition is the usual dependency graph: blocks with no `h`-edge between them are
independent. With that reading, Condition 5 also implies Condition 4, as the paper says. Under
the printed reading it does not.

**Proposition 6.2 fails under the printed reading.** Take `N` units:

- the first `m = √N` share one fair coin, and the rest have independent fair coins;
- each unit's exposure is its own treatment;
- `yᵢ(1) = yᵢ(0) = 1`, so `τ = 0`.

Conditions 3 and 6 hold: `N Var τ̂ = 4(N + m(m−1))/N → 8`. The printed Condition 5 holds with
`m = 1`. The estimator (11) equals `Var τ̂` at every assignment. The Young corrections are exact
because there is no effect. So `(τ̂ − τ)/√V̂ → (G + R)/√2`, with `G` standard normal and `R = ±1`
a fair sign. That limit is not normal, and the nominal 50% interval (`z = 0.6745`) covers `τ`
with limiting probability `Φ(0.954 − 1) − Φ(−0.954 − 1) = 0.456`.

Checks: `test_block_design_variance_estimator_is_exact` enumerates `N = 7`, `m = 3` and confirms
`V̂ = Var` at every draw. `test_literal_condition_5_counterexample_coverage` computes the exact
coverage at `N = 400`, `m = 20`: 0.457 (0.451 at `N = 2500`). The design has a block with
dependency degree `√N`, so it violates the intended Condition 5.

Coverage at `α = 0.05` and `α = 0.10` still holds in this example (0.962, 0.907). The limiting
coverage falls below `1 − α` for every `α` above about 0.143 (for example 0.789 at `α = 0.2`).

The repaired Proposition 6.2 (`htEffect_wald_coverage`, see finding 9) takes Condition 5 in the
dependency-graph reading (`DepGraphIndicator`, symmetric, degree at most `m`), which excludes this
design.

### 3. Exact biases of the §5 estimators

The paper proves `≥` and `≤` by Young's inequality. The biases have closed forms. All sums run
over ordered pairs, and all `πᵢ > 0`.

- `E[V̂ + Â₂](d) − Var ŷᵀ(d) = ∑_{i≠j, πᵢⱼ(d)=0} (yᵢ(d) + yⱼ(d))²/2` (`E_htVarEst_add_htA2`).
  This is the paper's `A + E Â₂`. It is zero iff `yᵢ + yⱼ = 0` on every zero pair
  (`E_htVarEst_add_htA2_eq_iff`).
- `Cov − E Ĉov_A = ∑_{i,j: πᵢⱼ(d_k,d_l)=0} (yᵢ(d_k) − yⱼ(d_l))²/2`, including the diagonal
  `i = j` (`E_htCovEstA`). It is zero iff `yᵢ(d_k) = yⱼ(d_l)` on every zero pair
  (`E_htCovEstA_eq_iff`).
- `E V̂(τ̂) − Var τ̂ = N⁻²[B_k + B_l + 2C]`, where `B_k`, `B_l` are the first bias at `d_k`, `d_l`
  and `C` is the second (`E_htEffectVarEstA`).

**Consequences.**

- Proposition 5.4 is an iff. If off-diagonal cross probabilities are positive, then
  `Ĉov_A = Ĉov` (`htCovEstA_eq_htCovEst`), and `Ĉov` is unbiased iff `yᵢ(d_k) = yᵢ(d_l)` for all
  `i` (`E_htCovEst_eq_iff`).
- No effect does not make `Ĉov_A` unbiased when there are off-diagonal zero pairs
  (`htCovEstA_noEffect_biased`: two units on one coin with `y₁ ≡ 1`, `y₂ ≡ 2` give bias `−1`).
  The paper does not claim it does.
- The corrections are conservative by a lot when outcomes are large and positive: each zero pair
  costs `(yᵢ + yⱼ)²/2`, not `|yᵢyⱼ|`.

`test_var_est_exact_bias`, `test_cov_est_exact_bias`, `test_effect_var_est_exact_bias` and
`test_no_effect_not_enough_for_cov_A` check these.

### 4. Smaller points

- **Proposition 3.1's proof.** "Drawing a random sample without replacement from `Ω`" should
  be with replacement. The replicates are iid draws from the design, which is what the SLLN
  needs.
- **Proposition 6.2's proof.**
  - "`Cov[hᵢⱼaᵢⱼ, h_kl a_kl] ≠ 0` if and only if …" should be "only if".
  - "`(Var/V̂)^{1/2}` converges in probability to a quantity in `(0, 1]`" needs `N E V̂` to
    converge. The proof shows only that it is bounded and at least `N Var`. The argument goes
    through along subsequences. Causalean's `conservative_wald_liminf_of_feasible_studentized_cdf`
    takes exactly this input (the undershoot probability of `V̂`) as a hypothesis; nothing
    upstream proves it. (An earlier version of this note cited Causalean lemmas
    `wald_coverage_*`, `htEffectVarEst_undershoot_tendsto_zero` and
    `var_NsqVhat_tendsto_zero_of_conditions`; none exists in the vendored Causalean, checked
    2026-12-14.)
- **Proposition 6.2's proof, boundedness of `aᵢⱼ`.** "All `aᵢⱼ` are bounded above by some finite
  constant by Condition 3" also needs `πᵢⱼ(d_k, d_l)` bounded away from 0 on the pairs where it
  is positive, because `aᵢⱼ` contains `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ`. Condition 3 bounds only `1/πᵢ`.
  (Reviewer addition.)
- **Condition 6's gloss.** "Convergence of `N Var` … is generally ensured by Conditions 3 and 5"
  overstates it. Those conditions give boundedness, not convergence. This is harmless, because
  Condition 6 assumes convergence.
- **§7.2.** The Hartley–Ross bound is an exact finite-sample identity plus Cauchy–Schwarz. The
  bias is exactly `−Cov(μ̂_H, Ŵ/N)` (`hajekMean_bias`), for any convention for `μ̂_H` when no unit
  has exposure `d` (then `ŷᵀ = Ŵ = 0`). "Both variances converge to zero under Conditions 3
  and 4" is true but not proved in the paper. M41a proves it: `Var(Ŵ/N) → 0` from Causalean's
  variance bound (`Var_htWeight_tendsto_zero`), and `Var μ̂_H → 0` because `|μ̂_H| ≤ c₁`
  (`abs_hajekMean_le`) and `μ̂_H → μ` in probability (`Var_hajekMean_tendsto_zero`). So the bias
  ratio vanishes (`hajek_bias_ratio_tendsto_zero`).
- **§7.1.** "Location invariant" is true in the sense that shifting outcomes and predictions by
  `c` shifts `ŷᵀ_G` by `Nc` (`diffTotal_shift`). The Hájek mean is location invariant in the
  usual sense (`hajekMean_add_const`). HT is not: it shifts by `cŴ/N` (`htMean_add_const`).
- **Proposition 8.1.** The weights `p_z/πᵢ(d_k)` presume `πᵢ(d_k) > 0`. The Lean identity
  `E_htTotalObs` holds without it, using `x/0 = 0`.

### 5. Causalean, checked against the paper

- **Where the §5 estimators live.** Causalean has two files named `Conservative.lean`.
  `DesignBased/Variance/Conservative.lean` holds only the predicate `IsConservativeVarEst`.
  `ExposureMappingInterference/Variance/Conservative.lean` holds A&S's estimators with the
  Young correction and Propositions 5.1–5.6. The handoff note missed the second file.
- **Definitions.** `htVarEst`, `htA2`, `htCovEst`, `htCovEstA`, `htEffectVarEst` and
  `htEffectVarEstA` match eqs. (7), the `Â₂` display, (8), (10), and (11) term by term, with the
  paper's `0/0 = 0` convention.
- **Statements.** Causalean's are faithful to the paper, apart from the label "Proposition 4.4"
  on `E_htEffect` and `Cov_htTotal`, which is Proposition 4.2.
- **Proposition 6.1.** Causalean proves the one-exposure mean version with a covariance-based
  dependency indicator (`gdep`), which is weaker than the paper's independence-based `gᵢⱼ`
  (`gdep_le_gAS`).
- **Proposition 6.2.** Causalean replaces the paper's Conditions 3, 5 and 6 with explicit
  alternative sufficient conditions, and says so. That sidesteps finding 2.

### 6. The bridge to this project's estimators

- Two disjoint exposure conditions `σ¹`, `σ⁰` define the mapping `condExpo` into `Option Bool`.
  Under it:
  - Ugander et al.'s exposure probabilities are Causalean's (`prop_condExpo_*`,
    `propPairSame_condExpo_*`, `propPairCross_condExpo`);
  - their `Ŷˣ` is `htMean` (`hatY_eq_htMean_*`);
  - `htExp` is the A&S contrast computed from observed outcomes, with no specification
    assumption (`htExp_eq_htEffectObs`), or `htEffect` under proper specification
    (`htExp_eq_htEffect`).
- `E_htExp_of_AS` re-derives `E_htExp` from Causalean's Proposition 4.2.
- `fullExp_disjoint` and `threshExp_disjoint` discharge disjointness for Ugander's conditions.
- Leung's `expHat` is the A&S contrast for `leungExpo` (all watched clusters treated or all
  control) under the cluster design, provided every unit watches at least one cluster
  (`expHat_eq_htEffectObs`). With `Γᵢ = ∅` the unit is in both conditions at once, which no
  exposure mapping allows, and `expHat` gives it weight 0.

### 7. The asymptotic claims of Proposition 3.1 and §7 (M41a)

- **Proposition 3.1** holds as stated once the draws are independent. Pairwise independence
  is enough (Etemadi's strong law, Mathlib's `strong_law_ae_real`). `ae_tendsto_simSame_and_simCross`
  proves the limits almost surely, simultaneously for all units and exposures, for both the
  smoothed `(Î_kÎ_k' + I)/(R + 1)` and the cross `Î_kÎ_l'/R`. `ae_tendsto_simSame_and_simCross_infinitePi`
  shows that the hypotheses hold for iid draws (`Measure.infinitePi`). The smoothing biases each
  diagonal estimate by `(1 − πᵢ)/(R + 1)` for finite `R`
  (`test_prop_3_1_exact_expectation`).
- **Hájek consistency (§7.2)** holds under Conditions 3 and 4 as stated
  (`hajekMean_consistent`, `hajekEffect_consistent`). The proof writes
  `μ̂_H = (ŷᵀ/N)/(Ŵ/N)` (`hajekMean_eq_div`) and applies Causalean's Slutsky ratio step.
- **The regression estimator (§7.1).** The paper says that it "is typically consistent", and
  that the linearized variance estimator is consistent "under weak regularity conditions on
  `g(.)`". It states no conditions. For the linear working model `g(xᵢ, ξ) = ξxᵢ`, the
  estimator is affine in `ξ̂`. Its gap to the difference estimator with a fixed `ξ*` is exactly
  `(ξ̂ − ξ*)(xᵀ − x̂ᵀ)` (`regTotal_sub_diffTotal`). The conditions M41a uses:
  - `ξ̂ → ξ*` in probability. The paper presupposes this. For the intercept model, `ξ̂` is
    `μ̂_H` (`card_mul_hajekMean_eq_regTotal`) and the condition is Hájek consistency.
  - Bounded covariates.
  - For the `√N` statement, a bounded dependency degree `∑ᵢ ∑ⱼ gᵢⱼ ≤ KN`. This is stronger
    than Condition 4 (`o(N²)`), which gives `x̂̄ − x̄ = o_p(1)` but not `O_p(N^{-1/2})`.

  Under these conditions, `regTotal_asymp_equiv` gives
  `√N(ŷ_R − ŷ_G)/N → 0`, and `regTotal_consistent` gives `ŷ_R/N → μ`.
  `hajek_linearization` is the §7.2 Taylor linearization: `√N(μ̂_H − μ − ū) → 0`, where `ū`
  is the HT mean of the residuals `yᵢ − μ`.
- **Gap: the linearized variance estimators are not consistent.** Plugging the estimated
  residuals `yᵢ − ξ̂xᵢ` (or `yᵢ − μ̂_H`) into the Young-corrected estimator (11) changes it by
  `o_p(N)` on the total scale, that is, `o_p(1/N)` for a mean (`linearized_varEst_equiv`,
  `hajek_linearized_varEst`). So the linearized estimator behaves like the fixed-residual one,
  and that one is conservative, not consistent: `E[V̂ + Â₂] = Var + ∑_{πᵢⱼ=0}(uᵢ + uⱼ)²/2`
  (`E_htVarEst_add_htA2`). In the paper's own network setting this bias is of the same order
  as the variance. A cycle with Bernoulli(1/2) treatment and exposure `d10` (treated, no treated
  neighbour) has `πᵢⱼ = 0` for neighbours. The bias is 14%, 15% and 22% of the variance at
  `N = 6, 8, 10` (`test_young_corrected_estimator_not_consistent_on_cycles`). The correct claim
  is "asymptotically conservative". It is consistent only when no joint probability is zero and
  `V̂`'s own variance vanishes (not proved upstream; see "Upstream search").
- **Gap: Condition 3 does not bound the variance estimator.** Its off-diagonal weights contain
  `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ`. The `O(N)` bound `abs_htVarEstA_le` needs `1/πᵢⱼ ≤ c₃` on the pairs where
  `πᵢⱼ > 0`. This is the same missing condition as finding 4's for Proposition 6.2. With
  `x/0 = 0` the Lean hypothesis `|1/πᵢⱼ| ≤ c₃` says exactly that, and zero pairs are allowed.
- **Witness.** M16's coin experiments (`n` units, independent fair coins, `yᵢ(d) = 1[d]`)
  satisfy every hypothesis with `c₁ = 1`, `c₂ = 2`, `c₃ = 4`, `K = 1`:
  - `hajekEffect_consistent_witness`;
  - `hajek_linearization_witness`, which uses `regTotal_asymp_equiv` with the random
    coefficient `ξ̂ = μ̂_H`;
  - `regTotal_consistent_witness`;
  - `hajek_linearized_varEst_witness`.

  `test_coin_sequence_remainders_shrink` runs the same sequence with heterogeneous outcomes. The
  scaled remainders fall from `N = 3` to `9`.

### Found in the 2026-12-14 re-derivation review

9. **Proposition 6.2 fails even with Condition 5 repaired (major; verified in Python, exact
   block law plus simulation, not in Lean).** Condition 3 bounds `1/πᵢ`, but the estimator's weights contain
   `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ`. Take independent blocks of two units with `P(D₁ = D₂ = d_k) =
   P(D₁ = D₂ = d_l) = ε`, `ε = N⁻²`, the other two cells `1/2 − ε`, and outcomes `(+1, −1)` in
   both exposures, so `τ = 0`. Conditions 3, 5 (dependency-graph reading) and 6 hold and every
   `πᵢⱼ > 0`. `V̂` is exactly unbiased (`N E V̂ = N Var = 8`), but its mass sits on events of
   probability about `N⁻²`, so `N V̂ → 6` in probability and the nominal 95% interval covers
   0.902, 0.913 and 0.910 at `N = 10³, 10⁴, 10⁵` (0.950 for fixed `ε = 0.05`). Script:
   `~/data/experiment-lib/logs/jrn-714/as_tiny_pij_check.py` (rerun by the lead). The repair is
   `1/πᵢⱼ ≤ c` on positive pairs, the condition finding 4's proof remark already names.
   The failing step of the proof is "each `aᵢⱼ` is bounded by Condition 3":
   `varPairTerm_unbounded` exhibits, for every `K`, a two-unit design with `πᵢ = 1/2` and
   `|yᵢ| = 1` whose pair term equals `1/ε − 4 > K` at an assignment of positive probability.
   Lean proves the repair (2026-12-17, JRN-749): `htEffect_wald_coverage` assumes Conditions 3
   and 6, Condition 5 as a symmetric dependency graph of degree at most `m`, and
   `|1/πᵢⱼ(d_k)|, |1/πᵢⱼ(d_l)|, |1/πᵢⱼ(d_k, d_l)| ≤ c₃` for all pairs, and concludes
   `liminf Pr(|τ − τ̂| ≤ z √V̂) ≥ 1 − α` for `Φ(z) = 1 − α/2`.
10. **§7.1's sufficient condition for unbiasedness is wrong (minor; by hand).** The paper writes
    "We assume `Cov[g(xᵢ, ξᵢ(d_k)), Zᵢ] = 0` as a sufficient condition for unbiasedness", with
    `ξᵢ` allowed to be random (its commented-out footnote says so). `Zᵢ` is one coordinate of the
    assignment, while `Dᵢ` depends on all of `Z`; what is needed is `Cov(gᵢ, 1[Dᵢ = d_k]) = 0`,
    or `ξᵢ ⫫ Dᵢ`. Two independent fair coins with `D₁ = Z₂` and `g₁ = Z₂` give
    `Cov(g₁, Z₁) = 0` but a unit-1 bias of 1/2. "So long as g is fixed" qualifies only the
    variance sentence. The Lean (`E_diffTotal`) proves unbiasedness for fixed `g`, the repair.
11. **Nits.** Proposition 6.2 says the interval covers `τ_HT(d_k, d_l)`, never defined; read as
    `τ(d_k, d_l)`. Its proof puts a stray `→_p` on `Var[N V̂]`. Condition 5 bounds row sums
    only, while the quadruple count and "subsumes Condition 4" need column sums or a symmetric
    `h`. The library docstring in `Core/Exposure/ExposureHajek.lean` called the difference
    estimator "Eq. (15)"; it is (12)–(13), and (15) is the Hájek ratio (fixed).

The reviewer would lower Condition 5 from moderate to minor, since its intended reading is
clear and Proposition 6.2 fails for finding 9's reason anyway. It stays moderate: as printed the
definition is vacuous and Proposition 6.2's printed hypotheses then say nothing, which changes
what a reader would conclude from the theorem.

## Assumption ledger

Hypotheses of `htEffect_wald_coverage` (Proposition 6.2) that the paper does not state.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Prop. 6.2 | `|1/πᵢⱼ(d_k)|`, `|1/πᵢⱼ(d_l)|`, `|1/πᵢⱼ(d_k, d_l)| ≤ c₃` for all `i, j` (`hkk`, `hll`, `hkl`) | Bounds every `aᵢⱼ`, so that `Var(N V̂) = O(1/N)` | Omitted by the paper (finding 9). Stated for all pairs; a zero `πᵢⱼ` passes because `1/0 = 0` in Lean, so it binds only on positive pairs, as finding 9's repair asks. It binds only on `h`-edge pairs: non-adjacent pairs are independent, so `πᵢⱼ = πᵢπⱼ ≥ 1/c₂²` already holds there. On the diagonal `πᵢᵢ(d) = πᵢ(d)` and `πᵢᵢ(d_k, d_l) = 0`, so it needs only `c₃ ≥ c₂` |
| Prop. 6.2 | `DepGraphIndicator` with symmetric `h` (`hsymm`) of row sums at most `m` (`hdeg`) | The dependency-graph CLT and the quadruple count | Condition 5 in its intended reading (finding 2); the symmetry is finding 11's nit |
| Prop. 6.2 | `πᵢ(d_k), πᵢ(d_l) ≠ 0` (`hk`, `hl`) and `d_k ≠ d_l` (`hne`) | Unbiasedness of `τ̂`; the cross term of `V̂` | Regularity: Condition 3 bounds `1/πᵢ`, and the contrast compares two exposures |
| Prop. 6.2 | `Φ(z) = 1 − α/2`, `z ≥ 0` | Defines `z_{1−α/2}` | Implied by the notation |
| Prop. 6.2 | `N → ∞` along the sequence (`hN`) | "for large `N`" | Implied by the setting |

## Not formalized
- **The finding 2 counterexample's limit law.** Python only: exact finite-`N` coverage plus the
  closed-form limit.
- **The rest of §7's asymptotics.**
  - The linearized estimator of the contrast's variance, whose covariance term `Ĉov_A` pairs
    residuals from two exposures with different estimated shifts. The same quadratic-form
    argument applies, but it is not formalized.
  - The regression estimator with several covariates or a nonlinear `g`.
  - Convergence of the WLS `ξ̂` beyond the intercept model, where it is the Hájek mean.
  - Consistency of the linearized variance estimators, which is false in general (finding 7).
- **§§9–10.** The simulation and the field experiment.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Prop. 4.1 | corrected | moderate | The relative-bias bound fails for outcomes of mixed sign (`htTotalSim_relBias_counterexample`). It is guidance for choosing the number of replicates `R`, not a main claim, and the repair (one-signed outcomes, or `∑ᵢ |yᵢ|` in place of `|yᵀ|`) is a one-line change. |
| Condition 5 | falseCounterexample | moderate | As printed the definition is vacuous (`literalDep_of_refl`), so Prop. 6.2 fails under the printed reading. Not `major`: the intended dependency-graph reading is standard, the proof uses it, and the main conclusion survives under it. |
| Prop. 6.2 | corrected | major | False as printed, not only unproved (verified in Python, not in Lean): even under the intended dependency-graph reading of Condition 5, Conditions 3, 5 and 6 allow `πᵢⱼ ~ N⁻²`, and then the nominal 95% interval covers about 91% (finding 9). The repair bounds `1/πᵢⱼ` on positive pairs and is proved (`htEffect_wald_coverage`). Changed from minor on 2026-12-14 (re-derivation review); from notFormalized to corrected on 2026-12-17 (JRN-749), and from moderate to major the same day on the independent grader's advice: a main claim, whose conclusion itself fails under finding 9, which is "major" by the README table. |
| §7.1 difference estimator | corrected | minor | The printed sufficient condition `Cov[g(xᵢ, ξᵢ(d_k)), Zᵢ] = 0` fails when `g` is random (finding 10); the Lean proves unbiasedness for fixed `g`, the repair. Changed from asStated on 2026-12-14 (re-derivation review). |
| §7 linearized variance estimators | corrected | moderate | Changed from conditional on 2026-12-14 (JRN-714 back-translation graded the aliases `repair`): the claim is shown false (the bias identity `E_htVarEst_add_htA2` and the cycle test) and the asymptotic equivalence is the repair. The paper calls them consistent; they are asymptotically equivalent to the fixed-residual estimator, which is conservative (finding 7). The bias is of the order of the variance on cycles. A secondary claim; the main estimators are unaffected. |
| Prop. 3.1 | asStated | nit | The proof says "without replacement" where it means with replacement. |
| Props. 5.2, 5.4, 5.5, 5.6, §7.1 regression estimator, §7.2 Hájek: linearization | asStated or conditional | remark | Not errors: the exact biases of the §5 estimators (finding 3), the iff form of Prop. 5.4, and the conditions the paper leaves out for the regression estimator and the Taylor linearization (finding 7). |

## Upstream search

Rerun by the re-derivation reviewer with `scripts/find-upstream.py -s
aronow-samii-rederive-{ht,young,clt,hajek}` (logs
`~/data/experiment-lib/logs/upstream-search/2026-12-14-aronow-samii-rederive-*.txt`).

| Ingredient | Verdict | Evidence |
|---|---|---|
| HT unbiasedness and exact variance (Lemma 4.1) | present | Causalean `HT/Unbiased.lean` (`E_htTotal`), `HT/Variance.lean` (`Var_htTotal`); PaperLib `SurveySampling/DesignCovariance.lean` |
| Young-corrected conservative variance estimators (Props. 5.1–5.6) | present | Causalean `ExposureMappingInterference/Variance/Conservative.lean` (`htVarEst`, `htA2`, `htCovEstA`) |
| Young's inequality | present | Mathlib `Real.young_inequality_of_nonneg`; here only `2ab ≤ a² + b²` |
| Dependency-graph CLT | present | Causalean `SteinMethod/DepGraphCLT.lean` (`stein_cdf_clt_of_depGraph`), `DesignBased/DependencyCLT.lean` (`dependency_studentized_cdf`); PaperLib's `DependencyGraphCLT.lean` is in `W₁` only |
| Conservative Wald-interval transfer | present | Causalean `DesignBased/WaldCoverage.lean` (`conservative_wald_liminf_of_feasible_studentized_cdf`), with the undershoot of `V̂` as a hypothesis |
| Concentration of `V̂` (`Var(N V̂) → 0`) | present | Causalean `DesignBased/EdgeVarianceBound.lean` (`FiniteDesign.var_edge_sum_le`: `Var(∑ᵢ∑ⱼ bᵢⱼ) ≤ 8M²m³N` for bounded edge terms of a local graph), the paper's quadruple count. The 2026-12-14 "absent" verdict searched `undershoot` and `var_NsqVhat` only; the 2026-12-17 search found it under "local dependence" (log `2026-12-17-aronow-samii-prop62-vhat.txt`) |
| Independence of disjoint blocks of exposures from a factorized joint pmf (`IndepFun` of the block vectors) | partial | cslib-frontier `Probability/PMF/Independence.lean` (`indepFun_iff_map_pair_eq_bind`) is for `PMF`, not Causalean's `FiniteDesign`, and has no block form; proved here in `Statistics/DesignBased/BlockIndependence.lean` (`indepFun_blocks_of_pmf_factor`). Log `2026-12-17-aronow-samii-prop62-blockindep.txt` |
| Hájek ratio estimator and bias bound | present | `Core/Exposure/ExposureHajek.lean`; PaperLib `hajekMeanEst` |
| Hájek linearization | partial | this repo's `hajek_linearization`; PaperLib `Asymptotic/DeltaMethod.lean` is not tied to HT designs |
| Difference estimator | partial | this repo's `diffTotal`; PaperLib's "difference estimator" hits are finite differences |

## Review

Independent re-derivation (Sonnet, 2026-12-14; report
`~/data/experiment-lib/logs/jrn-714/aronow-samii-rederivation.md`): findings 1 to 4 and 7
reproduced from the LaTeX, including finding 3's exact biases and finding 7's cycle numbers;
Lemma 4.1, Propositions 4.2, 5.1–5.6, 6.1, 8.1, Corollary 8.1 and the Hájek claims re-derived
as correct; findings 9 to 11 are new. The asymptotic part, committed as unreviewed on
2026-12-05, is now reviewed.

Back-translation (Sonnet, fresh context, 2026-12-14; blind phase in
`~/data/experiment-lib/logs/jrn-714/aronow-samii-backtranslation.md`): 68 aliases, no drift or
assumed crux; its `repair` grades on §7's variance estimators led to that verdict change.

Mirror tests `tests/test_exact_aronow_samii.py` and `tests/test_exact_aronow_samii_asymptotic.py`
were missing from this repo; they were restored on 2026-12-14 from monorepo commit `02ac0ec7`
(79 tests pass).

Status, 2026-12-17 (JRN-749): Proposition 6.2 is formalized in its repaired form
(`WaldInterval.lean`, verdict `corrected`, severity major), with a witness along the
fair-coin experiments (`WitnessWald.lean`, `htEffect_wald_coverage_coinExp`). Because no coin
unit's exposure depends on another's treatment, a second witness (JRN-838,
`WitnessWaldPairs.lean`, `htEffect_wald_coverage_pairExp`) applies the theorem to `n` disjoint
pairs with fair coins and exposure (own treatment, partner's treatment): partners have
`πᵢⱼ(1, 1) = 1/4 ≠ 1/16 = πᵢπⱼ`, the same-pair indicator has edges, every hypothesis holds with
`c₃ = 16` and `N Var τ̂ = 6`, and `test_pair_witness_*` mirrors these numbers.
Proposition 6.2's three Statement grades were written by an independent grader; its severity
was raised to major on that review. Its proof sketch is the prover's, revised after the
grader's review.

## Statement grades

The three entries for Proposition 6.2 (`prop_6_2_repaired`, `prop_6_2_var_bound`,
`prop_6_2_step_counterexample`) were written on 2026-12-17 by an independent fresh-context
grader, who read the Lean before the paper (review
`~/data/experiment-lib/reviews/aronow-samii/prop-6-2-grades.md`).

```yaml
- alias: "sec_3_propPairCross_self_of_ne"
  label: "§3 framework"
  grade: "matched"
  back_translation: |
    For any design, exposure map, traits, unit i, and exposures d ≠ d': pi_ii(d, d') = E[1(D_i = d) 1(D_i = d')] = 0.
    This is the zero diagonal of the matrix I_k P I_l' for k ≠ l.
- alias: "prop_3_1"
  label: "Proposition 3.1"
  grade: "matched"
  back_translation: |
    Let W_0, W_1, ... be measurable draws of the assignment on a probability space, pairwise independent, each with
    law equal to the design; units and exposures countable. Almost surely, simultaneously for all exposures d_k, d_l
    and units i, j: [#{r < R : D_i(W_r) = d_k and D_j(W_r) = d_k} + 1(i = j)]/(R + 1) tends to pi_ij(d_k), and
    #{r < R : D_i(W_r) = d_k and D_j(W_r) = d_l}/R tends to pi_ij(d_k, d_l), as R tends to infinity. These are the
    entries of (I_k I_k' + iota_N)/(R + 1) and I_k I_l'/R. Pairwise independence is weaker than iid.
- alias: "prop_3_1_diag"
  label: "Proposition 3.1"
  grade: "side result"
  back_translation: |
    Same hypotheses. Almost surely, for all d and i: (#{r < R : D_i(W_r) = d} + 1)/(R + 1) tends to pi_i(d).
    The diagonal entries of the first limit.
- alias: "prop_3_1_infinitePi"
  label: "Proposition 3.1"
  grade: "side result"
  back_translation: |
    For countable units and exposures and any design, on the product space of countably many copies of the design
    law with W_r the r-th coordinate (iid draws with replacement), both almost sure limits of Proposition 3.1
    hold. Satisfiability witness for the hypotheses.
- alias: "condition_1"
  label: "Condition 1"
  grade: "matched"
  back_translation: |
    Predicate on (y, yr, f, theta): for every unit i and assignment z, yr_i(z) = y_i(f(z, theta_i)). Here yr is the
    randomization potential outcome and y the exposure-indexed one. Equivalent to the paper's Condition 1
    (yr_i constant on assignments with equal exposure) together with y_i(d) being that common value at attained d;
    y at unattained exposures is unconstrained.
- alias: "condition_2"
  label: "Condition 2"
  grade: "matched"
  back_translation: |
    For finite exposure set Delta, every unit i and assignment z: Y_i(z) = sum over d in Delta of 1(D_i(z) = d) y_i(d),
    where Y_i(z) is defined as y_i(D_i(z)). The condition is built into the definition of the observed outcome,
    so the statement is the identity the condition asserts; no separate observed-outcome variable is constrained.
- alias: "lemma_4_1"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[ŷ_T(d)] = sum_i y_i(d), and Var[ŷ_T(d)] = sum_i pi_i(1 - pi_i)(y_i/pi_i)^2 +
    sum_i sum_{j ≠ i} (pi_ij(d) - pi_i pi_j)(y_i/pi_i)(y_j/pi_j), with ŷ_T(d) = sum_i 1(D_i = d) Y_i/pi_i(d).
    The variance identity needs no positivity.
- alias: "lemma_4_1_E"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[ŷ_T(d)] = sum_i y_i(d).
- alias: "lemma_4_1_var"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    For any design and exposure d (no positivity): Var[ŷ_T(d)] equals the displayed double sum of eq. (2).
- alias: "prop_4_1_bias"
  label: "Proposition 4.1"
  grade: "side result"
  back_translation: |
    Experiment assignment w_0 and R replicates w_1..w_R, all iid draws from the design; pihat_i(d) = (1 + #{r in 1..R :
    D_i(w_r) = d})/(R + 1); ŷ_{T,R}(d) = sum_i 1(D_i(w_0) = d) Y_i(w_0)/pihat_i(d). For any design, outcomes, d and R,
    with no positivity: E[ŷ_{T,R}(d)] - sum_i y_i(d) = - sum_i y_i(d)(1 - pi_i(d))^(R+1). The first display of the proof.
- alias: "prop_4_1_counterexample'"
  label: "Proposition 4.1"
  grade: "counterexample"
  back_translation: |
    There are a uniform design on four assignments, two units (traits = identity), a Boolean exposure map and outcomes
    y = (1, -1/2) constant in exposure, with 0 < pi_i(true) < 1, pi_i(true) ≥ 1/2 for both units, pi_0(true) = 1/2 (so
    min_i pi_i = 1/2), such that for every R: (1 - 1/2)^(R+1) is strictly less than
    |(E[ŷ_{T,R}(true)] - sum_i y_i)/sum_i y_i|. So the printed bound fails.
- alias: "prop_4_1_corrected"
  label: "Proposition 4.1"
  grade: "repair"
  back_translation: |
    For any design, outcomes, d, R: if all y_i(d) ≥ 0 or all y_i(d) ≤ 0, and pi0 is a lower bound of the pi_i(d) attained by
    some unit (pi0 = min_i pi_i(d)), then |(E[ŷ_{T,R}(d)] - sum_i y_i(d))/sum_i y_i(d)| ≤ (1 - pi0)^(R+1), with x/0 = 0
    when the total is 0. The printed bound plus a same-sign hypothesis.
- alias: "prop_4_2"
  label: "Proposition 4.2"
  grade: "matched"
  back_translation: |
    If d_k ≠ d_l and pi_i(d_k), pi_i(d_l) ≠ 0 for all i: E[tauhat] = tau; Var[tauhat] = (1/N^2){Var ŷ_T(d_k) + Var ŷ_T(d_l) -
    2 Cov(ŷ_T(d_k), ŷ_T(d_l))}; Cov(ŷ_T(d_k), ŷ_T(d_l)) = sum_i sum_{j ≠ i} (y_i(d_k)/pi_i(d_k))(y_j(d_l)/pi_j(d_l))
    [pi_ij(d_k, d_l) - pi_i(d_k) pi_j(d_l)] - sum_i y_i(d_k) y_i(d_l). Here tauhat = (ŷ_T(d_k) - ŷ_T(d_l))/N.
- alias: "prop_4_2_E"
  label: "Proposition 4.2"
  grade: "matched"
  back_translation: |
    If pi_i(d_k), pi_i(d_l) ≠ 0 for all i: E[tauhat(d_k, d_l)] = mu(d_k) - mu(d_l) (eq. (4)). No distinctness needed.
- alias: "prop_4_2_cov"
  label: "Proposition 4.2"
  grade: "matched"
  back_translation: |
    If d_k ≠ d_l and the marginals are nonzero: Cov(ŷ_T(d_k), ŷ_T(d_l)) equals the eq. (6) expression.
- alias: "prop_4_2_var"
  label: "Proposition 4.2"
  grade: "matched"
  back_translation: |
    For any design, with no hypotheses: Var[tauhat(d_k, d_l)] = (Var ŷ_T(d_k) + Var ŷ_T(d_l) - 2 Cov)/N^2 (eq. (5)).
- alias: "lemma_5_1"
  label: "Lemma 5.1"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i and pi_ij(d) ≠ 0 for all i ≠ j: E[Vhat(d)] = Var[ŷ_T(d)], where Vhat is eq. (7):
    sum_i 1(D_i = d)(1 - pi_i)(Y_i/pi_i)^2 + sum_{i ≠ j} 1(D_i = d)1(D_j = d)[(pi_ij - pi_i pi_j)/pi_ij](Y_i/pi_i)(Y_j/pi_j).
    Positivity of all pi_ij including i = j is the paper's hypothesis, since pi_ii = pi_i.
- alias: "prop_5_1"
  label: "Proposition 5.1"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[Vhat(d)] = Var[ŷ_T(d)] + sum_i sum_{j ≠ i, pi_ij(d) = 0} y_i(d) y_j(d). Zero pairs
    drop out of Vhat by x/0 = 0. The paper's hypothesis that some pi_ij = 0 is not needed (the sum is then empty).
- alias: "prop_5_2"
  label: "Proposition 5.2"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: Var[ŷ_T(d)] ≤ E[Vhat(d) + A2hat(d)], with A2hat(d) = sum_i sum_{j ≠ i, pi_ij(d) = 0}
    [1(D_i = d)Y_i^2/(2 pi_i) + 1(D_j = d)Y_j^2/(2 pi_j)].
- alias: "prop_5_2_E_htA2"
  label: "Proposition 5.2"
  grade: "side result"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[A2hat(d)] = sum_i sum_{j ≠ i, pi_ij(d) = 0} (y_i(d)^2/2 + y_j(d)^2/2). A proof step.
- alias: "prop_5_2_exact"
  label: "Proposition 5.2"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[Vhat + A2hat] = Var[ŷ_T(d)] + sum_i sum_{j ≠ i, pi_ij(d) = 0} (y_i(d) + y_j(d))^2/2.
    An equality whose right side is at least Var, so it implies the paper's inequality.
- alias: "prop_5_2_eq_iff"
  label: "Proposition 5.2"
  grade: "side result"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[Vhat + A2hat] = Var[ŷ_T(d)] if and only if y_i(d) + y_j(d) = 0 for every i ≠ j with
    pi_ij(d) = 0. A characterization of equality, not in the paper.
- alias: "prop_5_2_conservative"
  label: "Proposition 5.2"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: the estimator Vhat + A2hat is conservative for ŷ_T(d), meaning
    Var[ŷ_T(d)] ≤ E[Vhat(d) + A2hat(d)]. The same inequality as Proposition 5.2.
- alias: "prop_5_3"
  label: "Proposition 5.3"
  grade: "regularity"
  back_translation: |
    If d_k ≠ d_l, pi_i(d_k) and pi_i(d_l) are nonzero, and pi_ij(d_k, d_l) ≠ 0 for all i ≠ j: E[Covhat(d_k, d_l)] ≤ Cov(ŷ_T(d_k),
    ŷ_T(d_l)), with Covhat eq. (8). The added d_k ≠ d_l and nonzero marginals are presupposed by the paper's
    zero-diagonal covariance and standing assumption 0 < pi_i < 1.
- alias: "prop_5_4"
  label: "Proposition 5.4"
  grade: "regularity"
  back_translation: |
    Under the hypotheses of Proposition 5.3 and y_i(d_k) = y_i(d_l) for every i: E[Covhat] = Cov (equality). Same
    presupposed side conditions as Proposition 5.3.
- alias: "prop_5_4_iff"
  label: "Proposition 5.4"
  grade: "matched"
  back_translation: |
    Under the hypotheses of Proposition 5.3: E[Covhat] = Cov if and only if y_i(d_k) = y_i(d_l) for every i. The converse
    direction is extra; the forward direction is the paper's claim.
- alias: "prop_5_4_CovA_eq"
  label: "Proposition 5.4"
  grade: "side result"
  back_translation: |
    If d_k ≠ d_l and pi_ij(d_k, d_l) ≠ 0 for all i ≠ j: the estimators CovhatA (eq. (10)) and Covhat (eq. (8)) are equal
    as functions of the assignment.
- alias: "prop_5_4_CovA_biased"
  label: "Proposition 5.4"
  grade: "side result"
  back_translation: |
    There exist a design on Bool and outcomes y : Fin 2 to Bool to real with y_i(true) = y_i(false) for both units, under the
    exposure map where both units get exposure z (one shared coin), such that E[CovhatA(true, false)] is strictly less than
    Cov(ŷ_T(true), ŷ_T(false)). No effect does not make CovhatA unbiased when there are off-diagonal zero pairs.
- alias: "prop_5_5"
  label: "Proposition 5.5"
  grade: "regularity"
  back_translation: |
    If d_k ≠ d_l and pi_i(d_k), pi_i(d_l) ≠ 0 (no joint positivity): E[CovhatA(d_k, d_l)] ≤ Cov(ŷ_T(d_k), ŷ_T(d_l)). CovhatA is
    eq. (10), with the second sum over all j (including i) with pi_ij(d_k, d_l) = 0. Added conditions presupposed.
- alias: "prop_5_5_exact"
  label: "Proposition 5.5"
  grade: "matched"
  back_translation: |
    Same hypotheses: E[CovhatA] = Cov - sum_i sum_j 1(pi_ij(d_k, d_l) = 0)(y_i(d_k) - y_j(d_l))^2/2, sum over all i, j. The right
    side is at most Cov, so it implies the paper's inequality.
- alias: "prop_5_5_eq_iff"
  label: "Proposition 5.5"
  grade: "side result"
  back_translation: |
    Same hypotheses: E[CovhatA] = Cov if and only if y_i(d_k) = y_j(d_l) for every pair with pi_ij(d_k, d_l) = 0.
- alias: "prop_5_6"
  label: "Proposition 5.6"
  grade: "regularity"
  back_translation: |
    If d_k ≠ d_l and pi_i(d_k), pi_i(d_l) ≠ 0: Var[tauhat(d_k, d_l)] ≤ E[Vhat_tau], where Vhat_tau = (1/N^2){Vhat(d_k) + A2hat(d_k) +
    Vhat(d_l) + A2hat(d_l) - 2 CovhatA(d_k, d_l)} (eq. (11)). Added conditions presupposed.
- alias: "prop_5_6_exact"
  label: "Proposition 5.6"
  grade: "matched"
  back_translation: |
    Same hypotheses: E[Vhat_tau] = Var[tauhat] + (A_k + A_l + 2C)/N^2, with A_d = sum_{i ≠ j, pi_ij(d) = 0} (y_i(d) + y_j(d))^2/2
    and C = sum_{i,j: pi_ij(d_k, d_l) = 0} (y_i(d_k) - y_j(d_l))^2/2, all nonnegative; implies the paper's inequality.
- alias: "prop_5_6_conservative"
  label: "Proposition 5.6"
  grade: "regularity"
  back_translation: |
    Same hypotheses as prop_5_6: the estimator Vhat_tau is conservative for tauhat, meaning Var[tauhat] ≤ E[Vhat_tau].
- alias: "prop_5_6_chebyshev"
  label: "Proposition 5.6"
  grade: "side result"
  back_translation: |
    Same hypotheses and eps > 0: Pr(|tauhat - tau| ≥ eps) ≤ E[Vhat_tau]/eps^2. A consequence by Chebyshev, not stated as a result.
- alias: "prop_6_1"
  label: "Proposition 6.1"
  grade: "regularity"
  back_translation: |
    For a sequence of experiments with exposures d_k(n), d_l(n): if pi_i(d_k(n)), pi_i(d_l(n)) ≠ 0, |y_i(d)| ≤ c1 for all n, i and
    all exposures d, |1/pi_i(d_k(n))| ≤ c2 and |1/pi_i(d_l(n))| ≤ c2, N_n tends to infinity, and
    (sum_i sum_j g_ij)/N_n^2 tends to 0, where g_ij = 0 if D_i and D_j are independent (all values) and 1 otherwise,
    then for every eps > 0, Pr(|tauhat - tau| ≥ eps) tends to 0. The nonzero-probability hypotheses are presupposed by
    1/pi in Condition 3. Condition 4 here uses the smallest admissible g, which is implied by the paper's.
- alias: "prop_6_1_mean"
  label: "Proposition 6.1"
  grade: "side result"
  back_translation: |
    For a sequence of experiments and exposures d_n with pi_i(d_n) ≠ 0 and |y_i(d_n)/pi_i(d_n)| ≤ c, N_n tends to infinity, and
    (sum_i sum_{j ≠ i} gdep)/N_n^2 tends to 0, where gdep = 0 if Cov(1(D_i = d_n), 1(D_j = d_n)) = 0 and 1 otherwise: for every
    eps > 0, Pr(|HT mean - mu(d_n)| ≥ eps) tends to 0. The one-exposure ingredient of the proof, with a weaker
    dependency hypothesis.
- alias: "condition_5_vacuous"
  label: "Condition 5"
  grade: "counterexample"
  back_translation: |
    For any design, any family of exposures X_i and any reflexive relation h on units (h_ii for all i): the printed
    Condition 5 property holds. That property says: for all disjoint sets G1, G2 of units such that no pair (i, j) with h_ij
    has i in G1 and j not in G2, or j in G1 and i not in G2, or i not in G1 and j in G2, or j not in G1 and i in G2, the blocks
    (X_i, i in G1) and (X_j, j in G2) are independent (the joint pmf factorizes for all value assignments). So the printed
    definition is satisfied by every reflexive h, for every design, and is vacuous. It does not state the local-dependence
    bound on row sums.
- alias: "sec_7_1_diff_eq_resid"
  label: "§7.1 difference estimator"
  grade: "matched"
  back_translation: |
    For fixed predictions g_i(e): the difference estimator ŷ_G(d) = ŷ_T(d; y) - ŷ_T(d; g) + sum_i g_i(d) equals the HT
    total of the residuals y_i(e) - g_i(e) (so residual Y_i - g_i(D_i)) plus sum_i g_i(d), as functions of the assignment.
- alias: "sec_7_1_diff_E"
  label: "§7.1 difference estimator"
  grade: "repair"
  back_translation: |
    For fixed predictions g and pi_i(d) ≠ 0 for all i: E[ŷ_G(d)] = sum_i y_i(d). Regraded repair by the lead on 2026-12-14: the printed condition allows random g, where it is insufficient (finding 10).
- alias: "sec_7_1_diff_var"
  label: "§7.1 difference estimator"
  grade: "matched"
  back_translation: |
    For any design and fixed g, no hypotheses: Var[ŷ_G(d)] = Var of the HT total of the residuals y - g at d.
- alias: "sec_7_1_resid_varEst"
  label: "§7.1 difference estimator"
  grade: "matched"
  back_translation: |
    For fixed g and pi_i(d) ≠ 0: Var[ŷ_G(d)] ≤ E[Vhat(d) + A2hat(d)], both estimators computed from the residual outcomes y - g
    (observed residuals Y_i - g_i(D_i)).
- alias: "sec_7_1_resid_effectVarEst"
  label: "§7.1 difference estimator"
  grade: "regularity"
  back_translation: |
    For fixed g, d_k ≠ d_l and nonzero marginals: Var of the difference-estimator contrast (ŷ_G(d_k) - ŷ_G(d_l))/N is at most
    E[Vhat_tau] computed from the residuals y - g. Distinctness presupposed.
- alias: "sec_7_1_diff_shift"
  label: "§7.1 difference estimator"
  grade: "matched"
  back_translation: |
    For any c, g, y, d and assignment: the difference estimator for outcomes y + c and predictions g + c equals the one for (y, g)
    plus N c. This is the stated location invariance.
- alias: "sec_7_1_reg_gap"
  label: "§7.1 regression estimator"
  grade: "side result"
  back_translation: |
    For covariates x, a coefficient xi(z) depending on the assignment, and a fixed real xi*: with regTotal the difference
    estimator whose predictions are xi(z) x_i(e), at every assignment, regTotal(d) - ŷ_G(d; xi* x) = (xi(z) - xi*)
    (sum_i x_i(d) - xhat_T(d)(z)). An algebraic identity used in the proof.
- alias: "sec_7_1_reg_asymp_equiv"
  label: "§7.1 regression estimator"
  grade: "extra hypothesis"
  back_translation: |
    For a sequence of experiments with covariates |x_i(d_n)| ≤ cx, pi_i(d_n) ≠ 0, |1/pi_i(d_n)| ≤ c2, bounded dependency degree
    sum_i sum_j g_ij ≤ K N_n (stronger than Condition 4), and a coefficient xi_n converging in probability to a real sequence xi*_n:
    sqrt(N_n)(regTotal_n(d_n) - ŷ_G,n(d_n; xi*_n x_n))/N_n tends to 0 in probability. The working model is linear
    g = xi x_i and xi_n is an arbitrary estimator assumed consistent, not the WLS fit.
- alias: "sec_7_1_reg_consistent"
  label: "§7.1 regression estimator"
  grade: "extra hypothesis"
  back_translation: |
    Same hypotheses as the previous one plus |y_i(d_n)| ≤ c1, |xi*_n| ≤ c_xi and N_n tends to infinity: regTotal_n(d_n)/N_n - mu_n(d_n)
    tends to 0 in probability. Extra hypotheses relative to the paper's unconditioned 'typically consistent': linear working
    model, assumed consistent xi_n, bounded covariates, bounded dependency degree.
- alias: "sec_7_2_E_weight"
  label: "§7.2 Hájek: finite sample"
  grade: "matched"
  back_translation: |
    If pi_i(d) ≠ 0 for all i: E[What(d)] = N, with What(d) = sum_i 1(D_i = d)/pi_i(d).
- alias: "sec_7_2_bias"
  label: "§7.2 Hájek: finite sample"
  grade: "side result"
  back_translation: |
    For nonempty units and pi_i(d) greater than 0: E[muhat_H(d)] - mu(d) = - Cov(muhat_H(d), What(d)/N), where muhat_H = ŷ_T/What
    (0 when What = 0). The identity inside the Hartley-Ross bound.
- alias: "sec_7_2_bias_le"
  label: "§7.2 Hájek: finite sample"
  grade: "regularity"
  back_translation: |
    For nonempty units and pi_i(d) greater than 0: |E[muhat_H(d)] - mu(d)| ≤ sqrt(Var(What(d)/N) Var(muhat_H(d))). Nonempty
    population and positive probabilities are presupposed by 1/N and 1/pi.
- alias: "sec_7_2_effect_bias"
  label: "§7.2 Hájek: finite sample"
  grade: "side result"
  back_translation: |
    For nonempty units, pi_i(d_k), pi_i(d_l) greater than 0: E[muhat_H(d_k) - muhat_H(d_l)] - tau = - Cov(muhat_H(d_k), What(d_k)/N) +
    Cov(muhat_H(d_l), What(d_l)/N). A consequence for the contrast, not stated.
- alias: "sec_7_2_wls"
  label: "§7.2 Hájek: finite sample"
  grade: "regularity"
  back_translation: |
    At any assignment with What(d) ≠ 0 and every real m: sum_i [1(D_i = d)/pi_i(d)](Y_i - muhat_H(d))^2 ≤ sum_i [1(D_i = d)/pi_i(d)]
    (Y_i - m)^2. So muhat_H is the weighted least squares fit on an intercept. The condition What ≠ 0 is the nonzero
    denominator of muhat_H.
- alias: "sec_7_2_hajek_shift"
  label: "§7.2 Hájek: finite sample"
  grade: "side result"
  back_translation: |
    At any assignment with What(d) ≠ 0 and any real c: muhat_H(d; y + c) = muhat_H(d; y) + c. Location invariance of the Hájek
    mean, not stated in the paper.
- alias: "sec_7_2_ht_shift"
  label: "§7.2 Hájek: finite sample"
  grade: "side result"
  back_translation: |
    For every assignment and real c: HT mean(d; y + c) = HT mean(d; y) + c What(d)/N. Not location invariant; a contrast
    not stated in the paper.
- alias: "sec_7_2_consistent"
  label: "§7.2 Hájek: consistency"
  grade: "side result"
  back_translation: |
    For a sequence of experiments with pi_i(d_n) ≠ 0, |y_i(d_n)| ≤ c1, |1/pi_i(d_n)| ≤ c2, N_n tends to infinity and
    (sum_i sum_j g_ij)/N_n^2 tends to 0: muhat_H,n(d_n) tends to mu_n(d_n) in probability. Used in the variance result;
    consistency itself is not one of the three printed limits.
- alias: "sec_7_2_effect_consistent"
  label: "§7.2 Hájek: consistency"
  grade: "side result"
  back_translation: |
    The same hypotheses at two exposure sequences (outcome bound over all exposures): muhat_H(d_k,n) - muhat_H(d_l,n) tends to
    tau_n(d_k,n, d_l,n) in probability. A consequence, not one of the printed limits.
- alias: "sec_7_2_var_weight"
  label: "§7.2 Hájek: consistency"
  grade: "regularity"
  back_translation: |
    For a sequence of experiments with pi_i(d_n) ≠ 0, |1/pi_i(d_n)| ≤ c2, N_n tends to infinity and Condition 4: Var_n(What(d_n)/N_n)
    tends to 0. No bound on y needed. Nonzero pi presupposed by 1/pi.
- alias: "sec_7_2_var_hajek"
  label: "§7.2 Hájek: consistency"
  grade: "regularity"
  back_translation: |
    Under the hypotheses of sec_7_2_consistent (Conditions 3 and 4 at d_n, N_n tends to infinity): Var_n(muhat_H,n(d_n)) tends to 0.
- alias: "sec_7_2_bias_ratio"
  label: "§7.2 Hájek: consistency"
  grade: "regularity"
  back_translation: |
    For pi_i(d_n) greater than 0, |1/pi_i(d_n)| ≤ c2, N_n tends to infinity and Condition 4: |E[muhat_H(d_n)] - mu_n(d_n)|/sqrt(Var
    muhat_H(d_n)) tends to 0, with x/0 = 0 when the variance is zero (where the bias is also zero by Hartley-Ross).
    The ratio presupposes a nonzero standard deviation.
- alias: "sec_7_2_card_mul_regTotal"
  label: "§7.2 Hájek: linearization"
  grade: "side result"
  back_translation: |
    For pi_i(d) greater than 0 and every assignment: N muhat_H(d) = regTotal(d) for covariates x = 1 and coefficient
    xi = muhat_H(d). The Hájek estimator is the regression estimator on an intercept.
- alias: "sec_7_2_linearization"
  label: "§7.2 Hájek: linearization"
  grade: "extra hypothesis"
  back_translation: |
    For a sequence of experiments with pi_i(d_n) greater than 0, |y_i(d_n)| ≤ c1, |1/pi_i(d_n)| ≤ c2, N_n tends to infinity and
    bounded dependency degree sum_i sum_j g_ij ≤ K N_n (stronger than Condition 4): sqrt(N_n)(muhat_H,n(d_n) - mu_n(d_n) -
    ubar_n) tends to 0 in probability, where ubar_n is the HT mean of the residuals y_i(e) - mu_n(d_n). The paper states no
    conditions; the bounded degree is added.
- alias: "sec_7_varEst_shift"
  label: "§7 linearized variance estimators"
  grade: "side result"
  back_translation: |
    For any design, outcome arrays u, x, scalar delta, exposure d, assignment z, with Vhat_A = Vhat + A2hat computed from observed
    outcomes: Vhat_A(u - delta x) = (1 + delta) Vhat_A(u) - delta Vhat_A(u + x) + (delta + delta^2) Vhat_A(x). An algebraic
    identity (Vhat_A is quadratic in the observed outcomes).
- alias: "sec_7_varEst_bound"
  label: "§7 linearized variance estimators"
  grade: "side result"
  back_translation: |
    For one experiment with pi_i(d) greater than 0, |1/pi_i(d)| ≤ c2, |1/pi_ij(d)| ≤ c3 for all i, j, sum_i sum_j g_ij ≤ K N and
    outcomes |w_i(e)| ≤ A: for every assignment, |Vhat_A(w)| ≤ A^2 (c2^2 + ((1 + c3) c2^2 + c2) K) N. A bound used in the proof;
    the c3 hypothesis is not in the paper's Condition 3.
- alias: "sec_7_varEst_equiv"
  label: "§7 linearized variance estimators"
  grade: "repair"
  back_translation: |
    For a sequence of experiments with bounded u, x (all exposures), |xi*_n| ≤ c_xi, pi_i(d_n) greater than 0, |1/pi_i(d_n)| ≤ c2,
    |1/pi_ij(d_n)| ≤ c3 for all i, j, bounded degree sum_i sum_j g_ij ≤ K N_n, and xi_n converging in probability to xi*_n:
    [Vhat_A(u - xi_n(z) x; z) - Vhat_A(u - xi*_n x; z)]/N_n tends to 0 in probability. This is asymptotic equivalence of the
    linearized estimator to the fixed-residual one, not the paper's consistency; graded against finding 7.
- alias: "sec_7_hajek_varEst"
  label: "§7 linearized variance estimators"
  grade: "repair"
  back_translation: |
    For a sequence of experiments with pi_i(d_n) greater than 0, |y_i(e)| ≤ c1 for all e, |1/pi_i(d_n)| ≤ c2, |1/pi_ij(d_n)| ≤ c3,
    bounded degree sum_i sum_j g_ij ≤ K N_n and N_n tends to infinity: [Vhat_A(y - muhat_H(d_n)(z); z) - Vhat_A(y - mu_n(d_n); z)]/N_n
    tends to 0 in probability. The Hájek case of asymptotic equivalence to the fixed-residual estimator; graded against
    finding 7, not the paper's consistency.
- alias: "prop_8_1"
  label: "Proposition 8.1"
  grade: "matched"
  back_translation: |
    For any design, exposure map and any real randomization potential outcomes yr_i(z) (observed Y_i = yr_i(Z), no
    properly-specified assumption, no positivity): E[sum_i 1(D_i = d) yr_i(Z)/pi_i(d)] = sum_i sum over z' with f(z', theta_i) = d
    of (p_z'/pi_i(d)) yr_i(z'). Holds without positivity (zero-probability units contribute 0 on both sides).
- alias: "prop_8_1_weights"
  label: "Proposition 8.1"
  grade: "side result"
  back_translation: |
    For a unit with pi_i(d) ≠ 0: sum over z' with f(z', theta_i) = d of p_z'/pi_i(d) equals 1. The weights are a probability
    distribution; not stated as a result.
- alias: "cor_8_1"
  label: "Corollary 8.1"
  grade: "matched"
  back_translation: |
    For any yr and exposures d_k, d_l: E[tauhat_obs(d_k, d_l)] = (1/N) sum_i [sum over z with f = d_k of (p_z/pi_i(d_k)) yr_i(z) - sum over z with
    f = d_l of (p_z/pi_i(d_l)) yr_i(z)], where tauhat_obs = (1/N)(sum_i 1(D_i = d_k) yr_i/pi_i(d_k) - sum_i 1(D_i = d_l) yr_i/pi_i(d_l)).
- alias: "prop_6_2_repaired"
  label: "Proposition 6.2"
  grade: "repair"
  back_translation: |
    Take a sequence of finite experiments n = 0, 1, 2, ... (assignment space, units, design D_n,
    outcomes y_n(i, d), exposure mapping f_n, traits theta_n), exposures d_k(n) != d_l(n), and
    constants c1, c2, c3 ≥ 0 and m in N, not depending on n. Let pi_i(d) = Pr(exposure of i is d),
    pi_ij(d) = E[1(D_i = d) 1(D_j = d)] and pi_ij(d, d') = E[1(D_i = d) 1(D_j = d')]. Assume:
    pi_i(d_k) and pi_i(d_l) are nonzero; |y_i(d)| ≤ c1 and |1/pi_i(d)| ≤ c2 for all i, d
    (Condition 3, with 1/0 = 0 so the second bound only constrains positive pi_i(d)); and, added
    beyond the paper, |1/pi_ij(d_k)|, |1/pi_ij(d_l)| and |1/pi_ij(d_k, d_l)| ≤ c3 for every
    ordered pair (i, j), i = j included (with 1/0 = 0, so a pair with pi_ij = 0 is allowed and a
    positive pair needs pi_ij ≥ 1/c3). Let h_n be a symmetric relation on the units with
    #{j : h_n(i, j)} ≤ m for every i, such that for all disjoint unit sets G1, G2 with no h_n-edge
    between them (neither h(i, j) nor h(j, i) for i in G1, j in G2), the exposure vectors
    (D_i)_{i in G1} and (D_j)_{j in G2} are independent under D_n (Condition 5 read as a
    dependency graph). Assume N_n = #units tends to infinity (hN) and N_n Var(tauhat_n) tends to
    c positive (Condition 6), where tauhat_n is the Horvitz-Thompson contrast of the exposure d_k(n) and
    d_l(n) and tau_n = mean y(d_k) - mean y(d_l). For z ≥ 0 with Phi(z) = 1 - alpha/2:
    liminf_n Pr(|tau_n - tauhat_n| ≤ z sqrt(Vhat_n)) ≥ 1 - alpha, where Vhat_n is Causalean's
    htEffectVarEstA, the conservative estimator of eq. (11): [the two HT variance estimators with
    their Young corrections minus twice the cross-exposure covariance estimator with its Young
    correction] / N^2. Compared with the printed Proposition 6.2: Condition 5 is replaced by the
    standard dependency graph (printed version vacuous, finding 2), h is symmetric, and the three
    bounds on 1/pi_ij are added (finding 9). All three are the repair the note describes.
- alias: "prop_6_2_var_bound"
  label: "Proposition 6.2"
  grade: "side result"
  back_translation: |
    For one finite experiment with exposures d_k, d_l, pi_i(d_k) and pi_i(d_l) nonzero,
    |y_i(d)| ≤ c1, |1/pi_i(d)| ≤ c2, the three bounds |1/pi_ij| ≤ c3 above for all pairs (i, j),
    and a symmetric relation h with at most m neighbours per unit under which disjoint unblocked
    unit sets have independent exposures: write a_ij for the sum of the terms of N^2 Vhat that
    involve the ordered pair (i, j) (diagonal terms when j = i; for j != i the two pair terms, the
    two Young pair terms and minus twice the cross-exposure pair term, plus twice the cross Young
    term for every (i, j)); these satisfy sum_i sum_j a_ij = N^2 Vhat. Then
    Var(sum_i sum_j a_ij) ≤ 8 (8 T0)^2 (m + 1)^3 N with T0 = c3 (c1 c2)^2 + (c1 c2)^2 + c1^2 c2.
    Hence Var(N Vhat) ≤ 64 · 8 T0^2 (m+1)^3 / N, which is the O(1/N) rate of the paper's proof,
    with the paper's 4 N m^3 count replaced by a cruder constant. Proof step, not the claim.
- alias: "prop_6_2_step_counterexample"
  label: "Proposition 6.2"
  grade: "side result"
  back_translation: |
    For every real K there is a probability distribution on two units' assignments (z1, z2) in
    {0,1}^2 with Pr(z1 = z2) = 2 eps and the two off-diagonal cells each 1/2 - eps, where
    eps = 1/(4(|K| + 5)), unit t's exposure is its own coordinate z_t, and outcomes are
    y_i(d) = +1 for unit i = false and -1 for unit i = true, for both d. Then pi_i(d) = 1/2 for
    all i, d (so |1/pi_i(d)| = 2 and |y| = 1: Condition 3 with c1 = 1, c2 = 2), and the pair term
    of the variance estimator for exposure d = true at (i, j) = (false, true), evaluated at the
    assignment (true, true) of probability eps positive, equals 1/eps - 4, whose absolute value
    exceeds K. This shows the proof's sentence "each a_ij is bounded by Condition 3" is false. It
    is the single pair term varPairTerm, not the full a_ij, but at this assignment every other
    summand of a_ij vanishes (exposure d_l indicators are 0, pi_ij != 0 kills the Young terms,
    the cross indicators are 0), so a_ij equals it. It does not by itself refute the proposition.
```

## Proof sketches

```yaml
- label: "§3 framework"
  sketch: |
    The tagged result is `propPairCross_self_of_ne` from Causalean: for one unit `i` and
    distinct exposures `d_k ≠ d_l`, the cross probability `πᵢᵢ(d_k, d_l)` is `0`, because a
    unit cannot occupy two exposures at once. The proof is the pointwise identity
    `1(Dᵢ = d_k) 1(Dᵢ = d_l) = 0` pushed through the expectation. The design, exposure mapping
    and the probabilities `πᵢ`, `πᵢⱼ` are Causalean definitions (`prop`, `propPairSame`,
    `propPairCross`), so there is nothing else to prove here.
- label: "Proposition 3.1"
  sketch: |
    The Lean route is the strong law applied to each coordinate statistic. `slln_draws` applies
    Mathlib's `strong_law_ae_real` (Etemadi's version) to `h(W_r)` for pairwise independent
    draws `W_r` with law `D`, giving `(1/R) ∑_{r<R} h(W_r) → E_D h` almost surely. With
    `h = 1(Dᵢ = d_k) 1(Dⱼ = d_k)` or `1(Dᵢ = d_k) 1(Dⱼ = d_l)`, `tendsto_smoothed` shows that
    adding the constant `1` to the count and to the denominator does not change the limit.
    `ae_tendsto_simSame_and_simCross` then takes a countable intersection over all units and
    exposures (`ae_all_iff`), and `ae_tendsto_simSame_diag` reads off the diagonal through
    `propPairSame_self`. `ae_tendsto_simSame_and_simCross_infinitePi` checks that iid
    coordinates of `Measure.infinitePi` satisfy the hypotheses. The paper's "without
    replacement" is replaced by independent draws, which is what the law needs.
- label: "Condition 1"
  sketch: |
    This tags Causalean's `ProperlySpecified`, the assumption that the observed outcome of
    unit `i` depends on the assignment only through its exposure, `Yᵢ(z) = yᵢ(f(z, θᵢ))`.
    It is a definition, so there is nothing to prove.
- label: "Condition 2"
  sketch: |
    This tags Causalean's `Yobs_eq_sum`, the identity `Yᵢ = ∑_d 1[Dᵢ = d] yᵢ(d)` for the
    observed outcome. It holds because exactly one exposure indicator is `1` at each
    assignment, so the sum collapses to the realized exposure's outcome.
- label: "Lemma 4.1"
  sketch: |
    Unbiasedness is Causalean's `E_htTotal`: write `ŷᵀ(d) = ∑ᵢ (yᵢ(d)/πᵢ(d)) 1(Dᵢ = d)`, take
    the expectation termwise with `E_expoInd` (`E 1(Dᵢ = d) = πᵢ(d)`), and cancel `πᵢ(d)`,
    which needs `πᵢ(d) ≠ 0`. The variance (`Var_htTotal`) expands the variance of a linear
    combination of indicators into covariances, with `Var 1(Dᵢ = d) = πᵢ(1 − πᵢ)` on the
    diagonal and `Cov = πᵢⱼ − πᵢπⱼ` off it (`Cov_expoInd_same`), and needs no positivity.
    `E_htTotal_and_Var_htTotal` packages the two. The route is the paper's.
- label: "Proposition 4.1"
  sketch: |
    The printed bound is false for outcomes of mixed sign. The Lean proves the exact bias
    first. `E_first_div_count` shows `(R+1) E[1(W₀ ∈ A)/#{r : W_r ∈ A}] = 1 − (1 − π)^{R+1}` by
    exchangeability of the `R + 1` iid draws (`repDesign_E_comp_perm`): each draw contributes
    equally to `E ∑_r 1(W_r ∈ A)/#{…} = Pr(some draw in A)`, so no positivity is needed.
    `E_htTotalSim` applies it unit by unit, giving `E ŷᵀ_{HT,R} = ∑ᵢ yᵢ(1 − (1 − πᵢ)^{R+1})`,
    and `E_htTotalSim_sub_eq` (the alias `prop_4_1_bias`) rewrites the bias as
    `−∑ᵢ yᵢ(1 − πᵢ)^{R+1}`. The paper's last step bounds `|∑ᵢ yᵢ(1 − πᵢ)^{R+1}|` by
    `|yᵀ|(1 − π₀)^{R+1}`, which holds only when all `yᵢ` share a sign.
    `htTotalSim_relBias_counterexample` takes four equally likely assignments with `π = (1/2,
    3/4)` and `y = (1, −1/2)`, so `yᵀ = 1/2` and the relative bias `2(1/2)^{R+1} −
    (1/4)^{R+1}` exceeds `(1/2)^{R+1}` for every `R`. The repair
    `abs_relBias_htTotalSim_le_of_sameSign` reduces to nonnegative outcomes by negation and
    bounds each weight `(1 − πᵢ)^{R+1}` by `(1 − π₀)^{R+1}` termwise, which needs the common
    sign.
- label: "Proposition 4.2"
  sketch: |
    Unbiasedness of the contrast (`E_htEffect`) follows from Lemma 4.1 for the two totals and
    linearity. The covariance of the totals (`Cov_htTotal`) expands into a double sum of
    indicator covariances; off the diagonal the covariance is `πᵢⱼ(d_k, d_l) − πᵢ(d_k)πⱼ(d_l)`,
    and on the diagonal `propPairCross_self_of_ne` makes the cross probability vanish for
    `d_k ≠ d_l`, leaving the unidentified term `−∑ᵢ yᵢ(d_k) yᵢ(d_l)`. The variance of the
    contrast, `Var_htEffect`, is `Var_const_mul` and `Var_sub` applied to `τ̂ = (ŷᵀ(d_k) −
    ŷᵀ(d_l))/N`. `E_Var_htEffect_and_Cov_htTotal` bundles the three. The route is the paper's.
- label: "Lemma 5.1"
  sketch: |
    This is Causalean's `E_htVarEst`. Compute `E V̂` term by term from `Var_htTotal`: the
    diagonal part uses `expoInd_mul_Yobs_sq` and `E_expoInd` to get `(1 − πᵢ) yᵢ²/πᵢ`. For an
    off-diagonal pair, the factor `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ` is a constant, and `E[1(Dᵢ=d) 1(Dⱼ=d)
    YᵢYⱼ] = yᵢyⱼ πᵢⱼ` cancels the `πᵢⱼ` in the denominator, using the hypothesis `πᵢⱼ ≠ 0`.
    The result is exactly the variance in `Var_htTotal`, so `V̂` is unbiased in the
    positive-joint regime.
- label: "Proposition 5.1"
  sketch: |
    This is Causalean's `E_htVarEst_eq_addBias`, the same computation as Lemma 5.1 without the
    positive-joint hypothesis. The diagonal parts agree. For a pair with `πᵢⱼ = 0` the
    estimator's factor `(πᵢⱼ − πᵢπⱼ)/πᵢⱼ` is `0` in Lean (`x/0 = 0`), so the pair is dropped,
    while the true variance carries `−πᵢπⱼ (yᵢ/πᵢ)(yⱼ/πⱼ) = −yᵢyⱼ`. Hence
    `E V̂ = Var + ∑_{i≠j, πᵢⱼ=0} yᵢyⱼ`, the paper's bias term `A`.
- label: "Proposition 5.2"
  sketch: |
    Causalean's `E_htVarEst_add_htA2_ge` adds `E Â₂ = ∑_{πᵢⱼ=0} (yᵢ² + yⱼ²)/2` (each Young
    term has expectation `yᵢ(d)²/2` by `E_youngTerm`) to the bias `∑ yᵢyⱼ` of Proposition 5.1,
    and `yᵢyⱼ + (yᵢ² + yⱼ²)/2 = (yᵢ + yⱼ)²/2 ≥ 0` gives conservativeness. The repo's version is
    sharper: `E_htVarEst_add_htA2` proves the exact identity `E[V̂ + Â₂] = Var +
    ∑_{i≠j, πᵢⱼ=0} (yᵢ + yⱼ)²/2`, and `E_htVarEst_add_htA2_eq_iff` shows equality iff
    `yᵢ + yⱼ = 0` on every zero pair, by a sum of nonnegative terms vanishing termwise.
    `isConservative_htVarEst_add_htA2` feeds the identity to
    `isConservativeVarEst_of_E_eq_add`.
- label: "Proposition 5.3"
  sketch: |
    This is Causalean's `E_htCovEst_le`. With every off-diagonal cross probability positive,
    the off-diagonal part of `Ĉov` has expectation equal to the off-diagonal part of
    `Cov_htTotal` (the factor `πᵢⱼ` cancels as in Lemma 5.1). The diagonal correction has
    expectation `∑ᵢ (yᵢ(d_k)² + yᵢ(d_l)²)/2`. Since `Cov_htTotal` carries `−∑ᵢ yᵢ(d_k) yᵢ(d_l)`
    and `yᵢ(d_k) yᵢ(d_l) ≤ (yᵢ(d_k)² + yᵢ(d_l)²)/2`, `E Ĉov ≤ Cov`.
- label: "Proposition 5.4"
  sketch: |
    Causalean's `E_htCovEst_eq_of_noEffect` uses the same expectation as Proposition 5.3: when
    `yᵢ(d_k) = yᵢ(d_l)` the diagonal correction `(yᵢ² + yᵢ²)/2 = yᵢ(d_k) yᵢ(d_l)` is exact, so
    the bias vanishes. The repo sharpens it to an iff in `E_htCovEst_eq_iff`: with positive
    off-diagonal cross probabilities `htCovEstA_eq_htCovEst` identifies `Ĉov` with `Ĉov_A`, and
    `E_htCovEstA_eq_iff` reads the diagonal zero pairs, which gives `yᵢ(d_k) = yᵢ(d_l)` for
    every `i`. `htCovEstA_noEffect_biased` shows the claim does not extend to `Ĉov_A`: two
    units on one fair coin with `y₁ ≡ 1`, `y₂ ≡ 2` have no effect, yet every pair is a zero
    pair and `E Ĉov_A < Cov`, via the exact formula `E_htCovEstA`.
- label: "Proposition 5.5"
  sketch: |
    Causalean's `E_htCovEstA_le` bounds `E Ĉov_A` termwise. The repo proves the exact
    identity `E_htCovEstA`: `E_htCovEstA_first` shows that pairs with `πᵢⱼ(d_k, d_l) = 0` drop
    out of the Horvitz-Thompson part, and `E_youngTerm` gives the Young correction's
    expectation `yᵢ(d_k)²/2 + yⱼ(d_l)²/2` on every zero pair, diagonal included
    (`propPairCross_self_of_ne`). Combining with `Cov_htTotal`, `Cov − E Ĉov_A =
    ∑_{πᵢⱼ(d_k,d_l)=0} (yᵢ(d_k) − yⱼ(d_l))²/2`. `E_htCovEstA_eq_iff` follows because a sum of
    nonnegative squares vanishes iff each term does.
- label: "Proposition 5.6"
  sketch: |
    Write `V̂(τ̂)` as `N⁻²[V̂_k + Â₂_k + V̂_l + Â₂_l − 2 Ĉov_A]` and take expectations by
    linearity. Causalean's `E_htEffectVarEstA_ge` combines Proposition 5.2 (twice) with
    Proposition 5.5. The repo's `E_htEffectVarEstA` is the exact bias: `E_htVarEst_add_htA2` at
    each exposure and `E_htCovEstA` give `E V̂ = Var + N⁻²[B_k + B_l + 2C]` with `B_k`, `B_l`,
    `C` sums of squares. `isConservative_htEffectVarEstA` records conservativeness in the
    `IsConservativeVarEst` form, and `chebyshev_htEffect` applies `chebyshev_conservative` to
    get `Pr(|τ̂ − τ| ≥ ε) ≤ E V̂/ε²`.
- label: "Proposition 6.1"
  sketch: |
    The paper proves the mean version and appeals to Slutsky. Lean applies Causalean's
    `htMean_consistent_of_bounded_dependency` to each exposure: it bounds `Var(μ̂_HT)` by
    `c²(N + ∑ gdep)/N²` (`Var_htMean_le`) and applies Chebyshev. The paper's dependency
    indicator `gAS` is not the same as Causalean's covariance indicator `gdep`, so
    `gdep_le_gAS` shows `gdep ≤ gAS` (independence of exposures makes their indicators
    uncorrelated) and Condition 4 in the paper's form implies Causalean's. For the
    contrast, `htEffect_consistent_of_bounded_dep` splits `τ̂ − τ` into the two mean errors,
    bounds each by `ε/2` with `abs_sub` and `Pr_or_le`, and uses `squeeze_zero`.
- label: "Condition 5"
  sketch: |
    The printed definition of a dependency indicator is vacuous. `literalDep_of_refl` shows
    that any reflexive `h` satisfies it for every design: for a nonempty `Γ₁` the self-pair
    `(i, i)` with `i ∈ Γ₁` and `i ∉ Γ₂` (disjointness) triggers clause (i), and for a nonempty
    `Γ₂` clause (iii) is triggered likewise. So the only admissible pair of sets is
    `(∅, ∅)`, whose blocks are trivially independent (both probabilities are `1`). Hence
    `hᵢⱼ = 1[i = j]` qualifies with row sums `m = 1` for every design. The intended condition,
    that no `h`-edge joins `Γ₁` and `Γ₂`, is not what is printed, and Proposition 6.2 fails
    under the printed reading (note, finding 2, checked in Python, not Lean).
- label: "§7.1 difference estimator"
  sketch: |
    `diffTotal` is the HT total minus the HT total of the predictions plus the prediction
    total. `diffTotal_eq_resid` rearranges it into the HT total of the residuals `yᵢ − gᵢ`
    plus `∑ᵢ gᵢ(d)` by pushing the sum through the subtraction. Unbiasedness (`E_diffTotal`)
    is `E_htTotal` for the residuals plus the constant, for fixed `g`; the printed sufficient
    condition `Cov[g, Zᵢ] = 0` is wrong for random `g` (finding 10), which is why the Lean
    assumes `g` fixed. `Var_diffTotal` follows because adding a constant leaves the variance
    unchanged. `E_resid_varEst_ge` and `E_resid_effectVarEst_ge` transfer Propositions 5.2 and
    5.6 to the residual outcomes, and `diffTotal_shift` is the same rearrangement with
    `+c` on both outcomes and predictions, giving a shift of `N c`.
- label: "§7.1 regression estimator"
  sketch: |
    For the linear model `g(xᵢ, ξ) = ξ xᵢ(d)`, `regTotal` is the difference estimator with
    predictions `ξ̂(ω) xᵢ(d)`. `regTotal_sub_diffTotal` is an algebraic identity from
    `htTotal_const_mul`: the gap to the difference estimator with fixed `ξ*` is
    `(ξ̂ − ξ*)(xᵀ − x̂ᵀ)`. `regTotal_asymp_equiv` multiplies the gap by `√N/N`, which is the
    product of `ξ̂ − ξ* → 0` in probability and `√N(μ_x − μ̂_x)`, bounded in probability by
    `boundedInProb_sqrt_htMean` through `Var_htMean_le`, the bounded dependency degree
    `∑ gAS ≤ K N` and Chebyshev. `regTotal_consistent` adds the consistency of the
    difference estimator, the HT mean of the residuals `y − ξ* x` (`tendstoInProb_htMean`). The
    paper states no conditions; the Lean conditions (ξ̂ → ξ*, bounded covariates, bounded
    dependency degree) are the repo's.
- label: "§7.2 Hájek: finite sample"
  sketch: |
    `E_htWeight` treats `Ŵ` as the HT total of the constant outcome `1` (`htWeight_eq_htTotal_one`)
    and applies `E_htTotal`. The exact bias `hajekMean_bias` uses the ratio identity
    `ŷᵀ = μ̂_H Ŵ` (`htTotal_eq_hajekMean_mul`), so `μ(d) = E[μ̂_H Ŵ/N]`, and with `E[Ŵ/N] = 1`
    this gives `E μ̂_H − μ = −Cov(μ̂_H, Ŵ/N)`. The Hartley-Ross bound
    `abs_hajekMean_bias_le` is that identity plus Cauchy-Schwarz (`abs_Cov_le`), and
    `hajekEffect_bias` subtracts the two exposures. `hajekMean_wls` expands the weighted sum
    of squares around `μ̂_H` to show `μ̂_H` minimizes it, with the excess `(μ̂_H − m)² Ŵ`.
    `hajekMean_add_const` and `htMean_add_const` are direct algebra, showing that Hájek is
    location invariant and HT shifts by `c Ŵ/N`.
- label: "§7.2 Hájek: consistency"
  sketch: |
    `hajekMean_consistent` writes `μ̂_H = (ŷᵀ/N)/(Ŵ/N)` (`hajekMean_eq_div`) and applies
    `tendstoInProb_htMean`, a wrapper on Causalean's `htMean_consistent_of_bounded_dependency`,
    to both the outcomes and the constant `1`, then the Slutsky ratio step
    `tendstoInProb_div_one`. `hajekEffect_consistent` is the difference of two such results.
    `Var_htWeight_tendsto_zero` bounds `Var(Ŵ/N)` by `c₂²(1/N + ∑ gdep/N²)` with `Var_htMean_le`
    and squeezes to zero. `Var_hajekMean_tendsto_zero` uses `|μ̂_H| ≤ c₁` (`abs_hajekMean_le`)
    and consistency: a bounded sequence converging in probability converges in mean square
    (`tendsto_mse_of_tendstoInProb`), and the variance is at most the mean squared error.
    `hajek_bias_ratio_tendsto_zero` is the Hartley-Ross bound divided by `sd(μ̂_H)`, at most
    `sd(Ŵ/N) → 0`. The paper asserts the variance claims without proof.
- label: "§7.2 Hájek: linearization"
  sketch: |
    `card_mul_hajekMean_eq_regTotal` shows `N μ̂_H` is the regression estimator with `x ≡ 1`
    and `ξ̂ = μ̂_H`, by `htTotal_eq_hajekMean_mul`. `hajek_linearization` then applies
    `regTotal_asymp_equiv` with `ξ̂ = μ̂_H` and `ξ* = μ(d)`, using `hajekMean_consistent` for
    the required convergence, and a field computation identifies the scaled gap with
    `√N(μ̂_H − μ − ū)`, where `ū` is the HT mean of the residuals `yᵢ − μ`. It needs the
    bounded dependency degree `∑ gAS ≤ K N` (`hdep_of_hdeg`), stronger than Condition 4.
- label: "§7 linearized variance estimators"
  sketch: |
    The printed claim that the linearized estimator is consistent fails: it is only
    asymptotically conservative. `htVarEst_eq_qform` and `htA2_eq_qform` write the Young-corrected
    estimator `V̂_A` as a quadratic form in the observed outcomes, and `qform_shift` gives the
    identity `Q(u − δx) = (1+δ)Q(u) − δQ(u+x) + (δ+δ²)Q(x)`, hence `htVarEstA_shift`. The
    bound `abs_qform_le` plus coefficient bounds from `c₂`, `c₃` (bounding `1/πᵢⱼ` on positive
    pairs) and `∑ gAS ≤ K N` give `|V̂_A| = O(N)` (`abs_htVarEstA_le`). With
    `δ = ξ̂ − ξ*`, `linearized_varEst_equiv` bounds the difference of plug-in and fixed-residual
    estimators by `3A²C₀(|δ| + δ²) N` and applies `tendstoInProb_of_abs_le`, so it is
    `o_p(N)`; `hajek_linearized_varEst` is the case `x ≡ 1`, `ξ̂ = μ̂_H`. The fixed-residual
    estimator is conservative, not consistent (`E_htVarEst_add_htA2` has a positive bias
    `∑ (uᵢ + uⱼ)²/2` on zero pairs, about 14 to 22 percent of the variance on small cycles), so
    the linearized one inherits that. The `1/πᵢⱼ` bound needed for `O(N)` is not in the
    paper's Condition 3.
- label: "Proposition 8.1"
  sketch: |
    `E_htTotalObs` takes the expectation of `∑ᵢ 1(Dᵢ = d) yʳᵢ/πᵢ(d)` unit by unit as a sum over
    assignments. Only the assignments `z` with `f(z, θᵢ) = d` survive (`Finset.sum_filter`), each
    weighted by `p_z/πᵢ(d)`, with no positivity needed since `x/0 = 0` makes a unit with
    `πᵢ(d) = 0` contribute `0` on both sides. `sum_misspecWeight` shows the weights sum to one
    by `∑_{z : f = d} p_z = πᵢ(d)`, so the target is a weighted average of the unit's potential
    outcomes over the assignments giving it exposure `d`.
- label: "Corollary 8.1"
  sketch: |
    `E_htEffectObs` is Proposition 8.1 (`E_htTotalObs`) applied at `d_k` and at `d_l`, combined
    by linearity of expectation (`E_mul_const`, `E_sub`) and the factor `1/N`. It is the same
    expectation formula for the contrast, with no specification assumption.
- label: "Proposition 6.2"
  sketch: |
    False as printed (verified in Python): under the printed Condition 5 (vacuous, finding 2)
    the coverage falls below `1 − α`, and so it does in finding 9's design, independent pairs
    with `Pr(D₁ = D₂ = d_k) = Pr(D₁ = D₂ = d_l) = ε = N⁻²` and outcomes `(+1, −1)`, where the
    nominal 95% interval covers 0.91. `varPairTerm_unbounded` shows the proof's step "each
    `aᵢⱼ` is bounded by Condition 3" fails. The repair `htEffect_wald_coverage` avoids that step
    by adding `|1/πᵢⱼ| ≤ c₃`, which binds only on `h`-edge pairs (elsewhere
    `πᵢⱼ = πᵢπⱼ ≥ 1/c₂²`), and otherwise follows the paper. `sum_vhatPair` writes `N² V̂` as `∑ᵢ∑ⱼ aᵢⱼ`; `abs_vhatPair_le` bounds each
    term by `8T₀` using `1/πᵢⱼ ≤ c₃`; `vhatPair_eq_zero` kills off-graph terms. Causalean's
    `var_edge_sum_le` (the quadruple count) gives `Var(N V̂) = O(1/N)`, and Chebyshev with
    `E V̂ ≥ Var τ̂` (Proposition 5.6) gives `Pr(N V̂ < (1 − η) N Var τ̂) → 0` (`Pr_undershoot_le`).
    Unlike the paper, which concludes that `(Var/V̂)^½` converges in probability to a limit in
    `(0, 1]` (needing `N E V̂` to converge), the Lean uses only this undershoot bound.
    `N(τ̂ − τ) = ∑ᵢ Xᵢ` with bounded mean-zero `Xᵢ` on the dependency graph
    (`summandDepGraph`), so `dependency_studentized_cdf` gives the CLT, and
    `conservative_wald_liminf_of_feasible_studentized_cdf` combines the two.
```
