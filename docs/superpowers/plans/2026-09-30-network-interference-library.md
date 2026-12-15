# A network-interference Lean library

**Date:** 2026-09-30
**Status:** step 0 done (uncommitted); steps 1–3 awaiting owner approval
**Citations:** bibliographic details (authors, year, venue, DOI, arXiv ID) were checked
against Crossref and arXiv on 2026-09-30. Content was checked from abstracts only, not
full texts. Descriptions marked *(unchecked)* rest on the title or on memory and must be
checked against the paper before formalizing.

## Why

About half of `lean/ClusterSel` (~7,000 lines) is not specific to cluster selection:

- the interaction graph, exposure mappings, and the Horvitz–Thompson (HT) estimator
  under exposure (`Leung.lean`, `expHat`);
- bias under linear outcomes (`LinearExposure.lean`, `BiasReduction.lean`: Eckles,
  Karrer & Ugander; Holtz et al.);
- the SNIPE estimator (`Snipe.lean`, `SnipeVariance.lean`, `Uncovered.lean`);
- general probability results in `Deps/` (a growing-degree Stein CLT, the Harris
  inequality, packing bounds).

The project-specific parts are the cut share `b_n`, the CPM objective, the rule of
thumb, and bias-aware power. bipex (bipartite experiments) is a likely second user.
A library with one user is just a folder, so bipex is the real reason to split.

**Against:** papers use different conventions (open vs. closed neighborhoods, degree
clamped at 1, `Bool` assignments vs. indicators). A shared library means settling on
one set of definitions and re-proving files that build today.

## Estimators today

The estimators are spread across files and tied to cluster designs. There is no
estimator library in either language.

- **Lean.** `tauHat` (HT under cluster randomization, `Estimator.lean`), `expHat`
  (exposure HT, `Leung.lean`; `expHat_singleton` recovers HT), SNIPE (`Snipe.lean`;
  on the empty analysis graph it equals HT, `snipeHat_empty_eq_tauHat`). Several are
  already proved equal to each other, so they consolidate cleanly.
- **Python (`src/clustersel`).** `estimators.py` (HT, difference in means, SNIPE on
  graph cluster randomization, cluster-linear, exposure HT, and exact, random-effects
  and plug-in variances), `hajek.py`, `extrapolation.py`, `cross_cluster.py`. Every
  function takes `labels, p`. A general library would need a design object (Bernoulli,
  cluster, two-stage, mixed) and an exposure-mapping object.
- **Outside the repo.** The R package `inferference` (Saul & Hudgens 2017, J. Stat.
  Softw. 82(2), doi:10.18637/jss.v082.i02) does IPW under partial interference with
  two-stage designs. No general Python package has been searched for yet.

## Staged plan

0. **Done 2026-09-30 (uncommitted): M15 Ugander et al. and M16 Aronow & Samii.**
   Both sorry-free on standard axioms; build, axioms and exact tests re-checked by a
   separate reviewer for each. See `lean/README.md` rows M15–M16,
   `docs/notes/ugander-proof-check.md` and `docs/notes/aronow-samii-proof-check.md`.
   - M15 (arXiv:1305.6979): generic `Exposure.lean`, `ExposureCluster.lean`,
     `GraphBall.lean`; paper-specific `Ugander.lean`, `UganderGrowth.lean`. Errata:
     Prop 3.1 base case wrong; §4.1 cycle variances off by a factor of 2; Prop 3.3
     proof step false; Prop 4.3 constants and O/Ω slip.
   - M16 (arXiv:1305.6156): generic `ExposureMapping.lean` (bridge from `htExp` and
     Leung's `expHat` to Causalean's `htEffect`), `ExposureHajek.lean`;
     paper-specific `AronowSamii.lean`, `AronowSamiiSim.lean`. Errata: Prop 4.1 false
     for mixed-sign outcomes; Condition 5 vacuous as printed (Prop 6.2 coverage
     counterexample, Python only).
   - (A first brief mistook 1305.6156 for Ugander et al.; that work was kept as M15.)
1. **In-package library.** Add a second `[[lean_lib]] ExperimentLib` to
   `lean/lakefile.toml`. Move `Graph`, the generic exposure files (`Exposure`,
   `ExposureCluster`, `GraphBall`, `ExposureMapping`, `ExposureHajek`), the estimators
   (`tauHat`, `expHat`, SNIPE), the linear-exposure results, and `Deps/` into it;
   `ClusterSel` imports it. Move `pairGraph` out of `CrossCluster.lean` (M14):
   `Ugander.lean` imports M14 only for it. Settle conventions once (closed
   neighborhoods for exposure, the unclamped degree with `degC` as a derived
   quantity). There's no new repo and no new pins.
2. **Own repo.** Only once bipex (or another project) imports it.
3. **Upstream.** The general probability results (Harris, the Stein CLT, packing)
   could go to Causalean or Mathlib instead of this library. M16 also lists
   upstream candidates in its file headers: `htTotalObs`/`E_htTotalObs` (Prop 8.1),
   the exact variance-estimator bias formulas, the Hájek and difference estimators,
   `repDesign_E_comp_perm`, and `Pr_or_le`.

**Causalean overlap (found in M16).** The pinned Causalean already implements the
Aronow & Samii core: exposure mappings, `prop`/`propPairSame`/`propPairCross`,
`htTotal`/`htEffect` with unbiasedness and variance/covariance
(`ExposureMappingInterference/HT/`), and the §5 Young-corrected variance estimators
with Props 5.1–5.6 (`ExposureMappingInterference/Variance/Conservative.lean`; not the
same-named `DesignBased/Variance/Conservative.lean`, which only defines
`IsConservativeVarEst`). Causalean labels A&S Prop 4.2 as "4.4". So the library
should build on Causalean's exposure-mapping layer rather than define its own; the
new layer is graphs, cluster designs, specific exposure conditions, and the bridges.

**More Causalean overlap (checked 2026-09-30).** Causalean also has Hudgens &
Halloran two-stage randomization and stratified interference, with Liu & Hudgens
asymptotics (`Experimentation/TwoStageInterference`); Sävje, Aronow & Hudgens
unknown interference (`Experimentation/UnknownInterference`); and a
dependency-graph Stein CLT (`Mathlib/Probability/SteinMethod/DepGraphCLT`), which
overlaps `Deps/GrowingDegreeCLT`. These are dropped from the to-formalize list.

**Next milestones (started 2026-09-30, in parallel; `lake` serialized by a lock):**

  | Milestone | Paper                               | Why                                                                                                                                                                                                                                                                                                                                                                                    |
  | --------- | ----------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | M17       | Jiang & Wang, arXiv:2309.00141      | Base of the extrapolation estimator; machine-checks the project's claimed-new results (φ₁ ≠ φ₀, exact variance, optimal split) and the paper's Theorem 1 bounds                                                                                                                                                                                                                        |
  | M18       | Ugander & Yin, arXiv:2009.02297     | Follow-on to M15 (randomized clusterings); reconciles M12's zero bias reduction from random clusterings with their variance gains                                                                                                                                                                                                                                                      |
  | (bipex)   | Harshaw et al., arXiv:2103.06392    | Bipartite linear exposure-response. **Bipartite Lean stays in bipex** (owner decision 2026-09-30): bipex's `lean/` (package `Bipex`, B0–B6) already formalizes most of the paper; new results go there as B7+. The links to ClusterSel (ERL with W = I is `tauHat`, with uniform cluster masses is SNIPE) are merge items for the library, checked numerically for now. M19 is unused. |
  | M20       | Sussman & Airoldi, arXiv:1702.03578 | Unbiased and MVU estimators under linear exposure; which estimator to prefer given B                                                                                                                                                                                                                                                                                                   |
  | M21       | Basse & Airoldi, arXiv:1705.05752   | Impossibility results for design-based inference                                                                                                                                                                                                                                                                                                                                       |

## Papers

**Already covered:** Viviano et al. (arXiv:2310.14983); Eckles, Karrer & Ugander
(arXiv:1404.7530); Holtz et al. (Management Science 71(1), 2025); Eichhorn, Khan,
Ugander & Yu (arXiv:2405.07979, SNIPE); Leung (2022, Ann. Stat., rate-optimal spatial
designs) and its dependency-graph CLT.

### Tier 1: core framework, exact finite-sample results

  | Paper                                               | Citation                                                                                                               | What it adds                                                                                                                                                                                                                                                                                                              |
  | --------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Aronow & Samii (M16, done)                          | Ann. Appl. Stat. 11(4), 2017; doi:10.1214/16-aoas1005; arXiv:1305.6156                                                 | General exposure mappings, IPW (HT) and ratio (Hájek) estimators, randomization-based variance estimators, consistency and asymptotic normality under local dependence. Its exposure-mapping interface is already in Causalean. The Young's-inequality variance estimators are conservative exactly as stated (M16).      |
  | Ugander, Karrer, Backstrom & Kleinberg (M15, done)  | KDD 2013, 329–337; doi:10.1145/2487575.2487695; arXiv:1305.6979                                                        | Exposure conditions, exact exposure probabilities under graph cluster randomization, unbiased HT, a variance lower bound exponential in degree for general randomization, and a linear-in-degree upper bound for restricted-growth graphs with a neighborhood-based clustering. Largely a special case of Aronow & Samii. |
  | Hudgens & Halloran                                  | JASA 103(482), 832–842, 2008; doi:10.1198/016214508000000292                                                           | Partial interference and two-stage randomization; direct, indirect, total and overall effects *(unchecked)*. The base case of clusters that don't interact.                                                                                                                                                               |
  | Sussman & Airoldi                                   | arXiv:1702.03578 (2017; no journal version found)                                                                      | Unbiased and minimum-variance unbiased estimators under linear exposure models *(unchecked)*. Mostly linear algebra; fits next to `BiasReduction.lean`.                                                                                                                                                                   |
  | Basse & Airoldi                                     | Sociological Methodology 48(1), 136–151, 2018; doi:10.1177/0081175018782569; arXiv:1705.05752                          | Limits of design-based inference under arbitrary and network interference *(unchecked beyond title)*. Short impossibility theorems.                                                                                                                                                                                       |
  | Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie | Electron. J. Stat. 17(1), 2023; doi:10.1214/23-ejs2111; arXiv:2103.06392 (EC '22 version: doi:10.1145/3490486.3538269) | Designs and estimators for bipartite experiments under a linear exposure-response model. The bridge to bipex.                                                                                                                                                                                                             |

### Tier 2: estimands and asymptotics (need consistency and CLT machinery)

  | Paper                      | Citation                                                                               | What it adds                                                                                                                                                                                                                                                   |
  | -------------------------- | -------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Sävje, Aronow & Hudgens    | Ann. Stat. 49(2), 2021; doi:10.1214/20-aos1973; arXiv:1711.06399                       | The expected ATE under unknown interference; large-sample properties.                                                                                                                                                                                          |
  | Hu, Li & Wager (M22, done) | Biometrika 109(4), 1165–1172, 2022; doi:10.1093/biomet/asac008; arXiv:2104.03802       | Average indirect effect defined analogously to the average direct effect. All finite-sample (no asymptotics in the paper): Theorems 1–2 and Examples 1–3 hold; Remark 2's `√n` and two printed lines are wrong (M22, `docs/notes/hu-li-wager-proof-check.md`). |
  | Leung                      | Econometrica 90(1), 267–293, 2022; doi:10.3982/ecta17841; arXiv:1911.07085             | Approximate neighborhood interference. Reuses `LeungCLT`, needs a weak-dependence CLT.                                                                                                                                                                         |
  | Chin                       | arXiv:1804.03105 (2018; no journal version found)                                      | HT asymptotic normality under restricted dependency-graph degree via Stein's method. Would generalize `Deps/GrowingDegreeCLT`.                                                                                                                                 |
  | Ugander & Yin              | J. Causal Inference 11(1), 2023; doi:10.1515/jci-2022-0014; arXiv:2009.02297           | Randomizes the clustering itself; unbiased, consistent HT and Hájek for the GATE.                                                                                                                                                                              |
  | Gao & Ding                 | J. Econometrics 252, 106119, 2025; doi:10.1016/j.jeconom.2025.106119; arXiv:2309.07476 | Regression-based analysis with design-based properties.                                                                                                                                                                                                        |

### Tier 3: bipartite and marketplace designs (mainly for bipex)

  | Paper                                                                                                                            | Citation                                                                                 |
  | -------------------------------------------------------------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------- |
  | Zigler & Papadogeorgou, "Bipartite causal inference with interference"                                                           | Statistical Science 36(1), 2021; doi:10.1214/19-sts749; arXiv:1807.08660                 |
  | Brennan, Mirrokni & Pouget-Abadie, "Cluster randomized designs for one-sided bipartite experiments"                              | NeurIPS 35, 37962–37974, 2022; arXiv:2210.16415                                          |
  | Pouget-Abadie, Aydin, Schudy, Brodersen & Mirrokni, "Variance reduction in bipartite experiments through correlation clustering" | NeurIPS 32, 2019 (no DOI or arXiv found)                                                 |
  | Johari, Li, Liskovich & Weintraub, "Experimental design in two-sided platforms: an analysis of bias"                             | Management Science 68(10), 7069–7089, 2022; doi:10.1287/mnsc.2021.4247; arXiv:2002.05670 |
  | Jiang & Wang, "Causal inference under network interference using a mixture of randomized experiments"                            | arXiv:2309.00141 (2023; no journal version found)                                        |

Jiang & Wang is worth formalizing early: the project's two-point extrapolation
estimator builds on it (`docs/notes/extrapolation-prior-art.md`), and its `O(d²)`
upper bound and `Ω(d^1.5)` lower bound are unchecked.

### Optional module: randomization tests

A different interface (conditioning events and p-values), so a separate module:

- Athey, Eckles & Imbens, "Exact p-values for network interference", JASA 113(521),
  230–240, 2018; doi:10.1080/01621459.2016.1241178; arXiv:1506.02084.
- Basse, Feller & Toulis, "Randomization tests of causal effects under interference",
  Biometrika 106(2), 487–494, 2019; doi:10.1093/biomet/asy072; arXiv:1709.08036.

### Left out

Observational and semiparametric work (Ogburn et al.; Forastiere et al.) and graphon
asymptotics (Li & Wager 2022). They need a lot of new infrastructure for little payoff
here. These were not citation-checked.

## Open items

- Confirm that Yu, Airoldi, Borgs & Chayes (PNAS 119(44), 2022;
  doi:10.1073/pnas.2208975119; arXiv:2205.12803) is where the SNIPE estimator
  originates, and cite it next to Eichhorn et al.
- Search for an existing general Python package for network-interference estimators
  before extracting `clustersel`'s estimators into one.
- Before step 1: commit M15–M16 (they depend on the uncommitted M14 `CrossCluster.lean`).
