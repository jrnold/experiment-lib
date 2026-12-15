# Formalization triage: the Holtz et al. 2026 reference list (2026-12-13)

Source: Holtz, Bojinov, Johari, Kallus et al., "The future of large-scale experiments and their
challenges in the digital era", Nature Human Behaviour 2026, doi:10.1038/s41562-026-02582-6
(Zotero `DHHP6482`). It is a Perspective with 141 references. The PDF and the full parsed
reference list (`references.json`, one record per entry with class, DOI or arXiv id, and Zotero
key) are kept outside the repo in `~/data/experiment-lib/papers/holtz-2026-nhb/`.

Counts by class, over all 141 entries:

On 2026-12-13 every cited work with a free PDF (arXiv or open access) was added to the Zotero collection "experiment-lib review sources", so a blank Zotero key below may now have an item. Paywalled works and PDFs the publisher refused to serve were not added.

| Class | Meaning | Count |
|---|---|---|
| a | already formalized in experiment-lib | 12 |
| b | already in an existing triage note | 6 |
| c | new candidate with an exact, formalizable result | 33 |
| d | not formalizable (surveys, practice, books, empirical studies, policy, AI-agent work) | 90 |

The paper itself has no theorems, so the list is a map of what the authors consider the load-bearing
literature. Its own methods sections lean on sequential testing, long-term and surrogate effects,
post-selection and winner's-curse corrections, adaptive experiments, and partial identification.
Sizes below are rough estimates before reading the sources. Identifiers were checked against
Crossref (DOIs) and Zotero (keys, arXiv ids); the arXiv API was unreachable during the run, so a
candidate without an arXiv id listed here was not matched on arXiv. "Exact" means finite-sample.

## Tier 1

Ranked by how much industry practice relies on the result and how much of it is an exact theorem.

| # | Paper (company; Zotero key; id) | What to formalize | Size | Builds on | Folder |
|---|---|---|---|---|---|
| 1 | Wald 1945, sequential tests of statistical hypotheses (none in Zotero; doi 10.1214/aoms/1177731118) | The sequential probability ratio test: Wald's identity, the bounds A ≤ (1−β)/α and B ≥ β/(1−α) on the stopping thresholds, and termination with probability one. The ancestor of every always-valid test in the library | 400–600 | Mathlib martingales; `Probability/Martingale/Ville.lean` | `Wald` |
| 2 | Howard & Ramdas 2022, sequential quantile estimation (`GSPPIQS3`; doi 10.3150/21-bej1388) | Confidence sequences for quantiles from a nonnegative supermartingale built on the empirical CDF, with the coverage bound. Overlaps the Larsen note, row 5 | 500–700 | Johari et al. layer, Howard et al. boundaries (industry note, tier 2 #1) | `HowardRamdas` |
| 3 | Masoero et al. 2026, multiple randomization designs (industry; `2K3JB7IK`; 2112.13495; doi 10.1093/jrsssb/qkaf073) | Unbiasedness and exact variance for estimators under several concurrent randomizations with interference. Fits the library's interference core and shares an author with Missault et al. | 500–800 | `HT`, `ExposureMapping`, `MissaultEtAl` | `Masoero` |
| 4 | Lee, Sun, Sun & Taylor 2016, exact post-selection inference (none in Zotero; doi 10.1214/15-aos1371) | The polyhedral lemma: conditional on the selection event, a linear contrast is truncated normal, giving exact conditional p-values and intervals. The theory behind the winner's-curse corrections in `DengLiLu` | 400–600 | Gaussian conditioning, `DengLiLu` | `LeeSunSunTaylor` |
| 5 | Kallus 2022, sharp bounds on the fraction harmed (none in Zotero; doi 10.52202/068431-1164) and 2023, treatment effect risk (doi 10.1287/mnsc.2023.4819) | Makarov-type sharp bounds on P(τ < 0) and on CVaR of the effect from the two marginals alone | 300–500 | Fréchet–Hoeffding bounds | `KallusRisk` |
| 6 | Bibaut, Kallus & Lindon 2022, near-optimal sequential tests and confidence sequences with dependent observations (Netflix; `WNP3EPR4`; 2212.14411) | The finite-sample mixture confidence sequence and its width; the optimality rate is asymptotic and can stay a hypothesis | 500–800 | Johari et al. layer, `LindonHamTingley` | `BibautKallusLindon` |
| 7 | Gibbs & Candès 2024, adaptive conformal inference (none in Zotero; JMLR 25; no DOI or arXiv id verified) | The deterministic bound on long-run miscoverage of the online α update, valid for any data sequence | 200–300 | elementary | `GibbsCandes` |
| 8 | Lee 2009, sharp bounds under sample selection (`UIJUJE44`; doi 10.1111/j.1467-937x.2009.00536.x); Semenova, generalized Lee bounds (2008.12720) | The trimming bounds as the sharp identified set under monotonicity. The SRM-fixes work already uses Lee bounds as a tool | 300–500 | Manski-style bounds | `LeeBounds` |
| 9 | Dorn, Guo & Kallus 2025, doubly-valid sharp sensitivity analysis (none in Zotero; doi 10.1080/01621459.2024.2335588) | Sharp bounds under the marginal sensitivity model; the exact form of the result is to be fixed after reading the paper | 400–600 | `HT` weighting algebra | `DornGuoKallus` |
| 10 | Bates, Jordan, Sklar & Soloff 2026, principal-agent hypothesis testing (none in Zotero; doi 10.1080/01621459.2026.2724031) | A testing rule that accounts for an agent who chooses whether to run the test; the statement to formalize is to be fixed after reading the paper, so this row is a lower-confidence candidate | 300–500 | e-value facts in `Probability` | `BatesJordanSklarSoloff` |

## Tier 2

| # | Work | Formalize | Kind, size | Zotero |
|---|---|---|---|---|
| 11 | Lee & Shen 2018, winner's curse (KDD; doi 10.1145/3219819.3219905) | Bias of the selected maximum and its bias-corrected estimator | exact, 250–400 | `J6M8BCWJ` |
| 12 | Andrews, Kitagawa & McCloskey 2024, inference on winners (doi 10.1093/qje/qjad043) | Conditional and hybrid confidence sets for the selected effect | exact (conditional), 400–600 | `R3AJIQ7F` |
| 13 | Silva, Kulldorff & Yih 2020, optimal alpha spending for binomial data (doi 10.1111/rssb.12379) | Exact binomial sequential boundaries and the optimal spending function | exact, 300–500 | none |
| 14 | Romano & Wolf 2005, stepdown multiple testing (doi 10.1198/016214504000000539) | Strong FWER control of the stepdown procedure | exact, 300–400 | none |
| 15 | Kasy & Sautmann 2021, exploration sampling (doi 10.3982/ecta17527); Russo 2020, top-two Thompson sampling (doi 10.1287/opre.2019.1911); Jamieson & Nowak 2014, best-arm identification (doi 10.1109/ciss.2014.6814096) | Regret and sampling-probability results for policy-choice designs; the optimality results are asymptotic | partly exact, 400–700 each | none |
| 16 | Hadad, Hirshberg, Zhan, Wager & Athey 2021, adaptive weighting (`IT94AEN9`; 1911.02768); Bibaut et al. 2021, post-contextual-bandit inference (no id verified) | The martingale CLT under stabilizing weights; mostly asymptotic | asymptotic, 800+ | `IT94AEN9` |
| 17 | Cho, Gan & Kallus 2024, PEAK (ICML; no id verified); Liang & Bojinov 2023, anytime-valid inference on bandits (2311.05794) | Sequential composite tests for means of several streams; a design with an always-valid design-based test | exact, 400–600 each | none |
| 18 | Bibaut, Kallus, Ejdemyr & Zhao 2023, imperfect surrogates and many weak experiments (`JFAJWD3C`; 2311.04657); Bibaut, Kallus & Lal 2024 (2406.14140); Tran, Bibaut & Kallus 2024 (`AQFYZQJU`; 2311.08527) | Identification of long-term effects under imperfect surrogacy; the estimators are asymptotic. Sits next to `BibautChouEjdemyrKallus` and the Athey surrogate work | identification exact, ~300 each | as listed |
| 19 | Kallus & Uehara 2022 (doi 10.1287/opre.2021.2249) and 2020 (JMLR 21): double reinforcement learning | The efficiency bound for off-policy value in Markov decision processes | asymptotic, 700+ | none |
| 20 | Li, Mao & Bojinov 2024, batched-bandit phased release (doi 10.52202/075280-3329); Min 2023, screening for experiments (doi 10.1016/j.geb.2023.07.009); Tripuraneni et al. 2024, choosing a proxy metric (doi 10.1145/3637528.3671543); Chernozhukov et al. 2018, generic ML for heterogeneous effects (doi 10.3386/w24678); Kallus, Mao & Zhou 2022, fairness with unobserved class (doi 10.1145/3351095.3373154) | Each has one exact statement (a risk or release-rule bound, a screening-optimality result, a proxy-selection bound, split-sample p-value aggregation, partial-identification bounds) but each is a weaker fit for this library | exact, 200–500 each | none |

## Already covered

- Class a: Neyman 1990 (the design-based variance in `Statistics/DesignBased`); Deng, Li, Lu & Ramamurthy (`DengLiLu`); Johari, Koomen, Pekelis & Walsh in both versions (`JohariKoomenPekelisWalsh`); Johari, Li, Liskovich & Weintraub (`JohariLiLiskovichWeintraub`); Ham, Lindon, Tingley & Bojinov (`HamBojinovLindon`); Lindon et al. linear models (`LindonHamTingley`); Lindon & Malek (`LindonMalek`); Lindon, Sanden & Shirikian (`LindonSandenShirikian`); Bibaut, Chou, Ejdemyr & Kallus (`BibautChouEjdemyrKallus`); Bojinov, Simchi-Levi & Zhao (`BojinovSimchiLeviZhao`); Hu & Wager (`HuWager`).
- Class b (in the industry or formalization notes): Azevedo et al. 2020 fat tails and 2019 empirical Bayes (industry tier 2 #10); Athey, Chetty, Imbens & Kang, surrogate index (tier 2 #8); Peysakhovich & Eckles (tier 2 #20); Bojinov & Shephard (tier 2 #15); Benjamini & Hochberg (tier 2 #13).

## Overlap with the Larsen note

`larsen-review-triage-2026-12.md` covers the review (ref. 10 here) that this paper cites. Two of the
candidates above also appear there: Wald 1945 (its row 4, grouped with the group-sequential
boundaries) and Howard & Ramdas 2022 (its row 5). Do them once; the Larsen note's grouping is the
better home for Wald, so folder `Wald` here is only needed if SPRT is wanted on its own.

## Not formalizable

90 entries: books and the classical agricultural-experiment reports, surveys and practice
guides, empirical field studies (including the Airbnb cluster-randomization pricing experiment),
privacy, fairness, ethics and policy work, the Netflix surrogate-index evaluation, the metrics
and bandit applications papers, and the LLM-as-subject and AI-for-science references.
The full per-entry classification is in `references.json`.
