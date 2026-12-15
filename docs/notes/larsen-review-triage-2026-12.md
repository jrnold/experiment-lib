# Formalization triage: works cited by the Larsen et al. A/B testing review (2026-12-13)

Which works cited by Larsen, Stallrich, Sengupta, Deng, Kohavi & Stevens, "Statistical Challenges in
Online Controlled Experiments: A Review of A/B Testing Methodology" (The American Statistician 2023;
arXiv 2212.11366; Zotero `HAC6AZ94`) to formalize next. The format follows
`industry-ab-triage-2026-12.md`, and the ranking weighs how much industry relies on the method
against how much of it is an exact theorem.

The list comes from the arXiv LaTeX source, version v5 (the latest; v6 does not exist), whose
biblatex `.bbl` has 210 entries. The source and the parsed bibliography live outside the repo in
`~/data/experiment-lib/papers/2212.11366/` (`src/`, and `references.json` with every entry, its
class, and any DOI, arXiv id, or Zotero key found). Nothing paper-derived is in the repo. Two
entries are duplicates under different keys (Parker et al.; Pokhilko et al.).

I classified from titles, abstracts, and the existing notes, not by reading proofs. Sizes are rough
estimates made before reading, and each paper gets a proof-check note when it is formalized.
Every DOI or arXiv id below was matched against Crossref or the bibliography itself by exact title,
first author, and year. The arXiv API did not respond during the session, so arXiv ids come only from
the review's own bibliography.

On 2026-12-13 every cited work with a free PDF (arXiv or open access) was added to the Zotero collection "experiment-lib review sources", so a blank Zotero key below may now have an item. Paywalled works and PDFs the publisher refused to serve were not added.

| Class | Meaning | Count |
|---|---|---|
| a | Already formalized in experiment-lib | 16 |
| b | Already listed in the two triage notes | 6 |
| c | New candidate with an exact, formalizable result | 43 |
| d | Not formalizable (surveys, practice, books, case studies, blogs, asymptotic-only, algorithms) | 145 |

## Tier 1

| # | Paper (company; Zotero key; arXiv) | What to formalize | Size | Builds on | Folder |
|---|---|---|---|---|---|
| 1 | Athey, Eckles & Imbens 2018, exact p-values for network interference (`CT2WH4H2`; doi 10.1080/01621459.2016.1241178) | Conditional randomization tests are exact (finite-sample size) for sharp nulls that are only "effectively sharp" under an exposure mapping; the conditioning-set construction | 300–500 | `FiniteDesign`, `ExposureMapping`, Eckles et al. | `AtheyEcklesImbens` |
| 2 | Bojinov, Rambachan & Shephard 2021, panel experiments (`E875Z22Q`; doi 10.3982/qe1744) | Lag-p dynamic causal effects, HT unbiasedness for the lag-p estimands, and the non-anticipating assumptions | 400–600 | `HT`, `ExposureMapping`, the Bojinov–Simchi-Levi–Zhao folder | `BojinovRambachanShephard` |
| 3 | Abadie, Athey, Imbens et al. 2020, sampling- vs design-based uncertainty (`843GA5K4`; doi 10.3982/ecta12675) | Finite-population variance of OLS coefficients, with the Eicker–Huber–White variance conservative for it; equality under no effect heterogeneity | 300–500 | `Statistics/DesignBased` | `AbadieAtheyImbens` |
| 4 | Lan & DeMets 1983 (doi 10.2307/2336502), with Pocock 1977 (10.1093/biomet/64.2.191), O'Brien & Fleming 1979 (10.2307/2530245), Wald 1945 (10.1214/aoms/1177731118) (none in Zotero) | Group-sequential boundaries from a spending function: the recursion for the boundaries gives type I error exactly equal to the cumulative spend; Wald's SPRT error bounds | 400–700 | Mathlib martingales, `Probability/Martingale/Ville.lean` | `LanDeMets` |
| 5 | Howard & Ramdas 2022, sequential quantiles (`GSPPIQS3`; 1906.09712; doi 10.3150/21-bej1388) | Confidence sequences for quantiles from a nonnegative supermartingale of the empirical CDF, with the coverage bound | 400–600 | Johari et al., Howard et al. (tier 2 #1 in the industry note) | `HowardRamdas` |
| 6 | Bajari, Burdick, Imbens et al. 2021, multiple randomization designs (Amazon; `2K3JB7IK`; 2112.13495) | Exact bias of standard estimators under marketplace interference and the unbiased estimator from the two-design (buyer, seller) structure | 400–700 | `Bipartite`, Johari–Li–Liskovich | `BajariBurdickImbens` |
| 7 | Li, Zhao & Johari 2022, two-sided marketplace bias and variance (`5KKPXC3W`; doi 10.1145/3485447.3512063) | Closed-form bias and variance of the customer-side and listing-side estimators as a function of the randomization fraction | 500–800 | `Bipartite`, Johari–Li–Liskovich | `LiZhaoJohari` |
| 8 | Holtz, Lobel, Liskovich et al. 2020, marketplace pricing experiments (Airbnb; no Zotero; 2004.12489) | Interference bias of the naive difference in means in a stylized marketplace, and the bias-reduction design | 300–500 | `Bipartite`, Bright et al. | `HoltzLobelLiskovich` |
| 9 | Saveski, Pouget-Abadie, Saint-Jacques et al. 2017, randomizing over randomized experiments (LinkedIn; `H6PW7EGA`; doi 10.1145/3097983.3098192) | The hierarchical-randomization test for network effects: its exact size under the null of no interference, using the two-stage design | 300–500 | #1, `FiniteDesign` | `SaveskiEtAl` |

## Tier 2

| # | Paper (company; Zotero key; arXiv) | What to formalize | Size | Builds on | Folder |
|---|---|---|---|---|---|
| 10 | Pokhilko, Zhang, Kang et al. 2019 (doi 10.1007/s42519-019-0058-3; 1902.00482); Parker, Gilmour & Schormans 2017 (10.1111/rssc.12170); Zhang & Kang 2020 (2008.06476) and 2022 (10.1080/00401706.2022.2046169); Koutra et al. 2021 (10.1111/rssc.12473); Basse & Airoldi 2018 Biometrika (10.1093/biomet/asy036); Koutra et al. 2017 (no id found); none in Zotero | Optimal designs for linear network-effect models: the information matrix, D-optimality, and the equivalence theorem. One note covers the family | 600–1,000 | Mathlib linear algebra | `NetworkOptimalDesign` |
| 11 | Ni, Bojinov & Zhao 2023, panel experiments with spatial and temporal interference (no Zotero; doi 10.2139/ssrn.4466598; the SSRN title differs slightly from the review's) | Minimax-optimal design under spatial and temporal carryover | 500–800 | Bojinov–Simchi-Levi–Zhao, #2 | `NiBojinovZhao` |
| 12 | Bhat, Farias & Moallemi 2020, near-optimal A-B testing (no Zotero; doi 10.1287/mnsc.2019.3424) | Optimal designs for sequential assignment with covariates, to be checked against the paper; the exact part is unclear without reading it | 400–800 | none | `BhatFariasMoallemi` |
| 13 | Radlinski & Craswell 2013, optimized interleaving (Microsoft; no Zotero; doi 10.1145/2433396.2433429) | The fidelity conditions for an interleaving distribution, and that the optimal one solves a linear program | 300–500 | elementary | `RadlinskiCraswell` |
| 14 | Barber & Candès 2015, knockoffs (no Zotero; doi 10.1214/15-aos1337) | Finite-sample FDR control by the knockoff filter, through a supermartingale argument | 800–1,200 | Mathlib martingales | `BarberCandes` |
| 15 | Haizler & Steinberg 2020, factorial designs for online experiments (no Zotero; doi 10.1080/00401706.2019.1701556) | Estimator variance and orthogonality for factorial effects under unbalanced online allocation | 250–400 | `experiment-design/lean/Aliasing.lean`, Tang et al. | `HaizlerSteinberg` |
| 16 | Liou & Taylor 2020, variance-weighted estimators (`TIBU6XKH`; doi 10.1145/3391403.3399542) | The variance-weighted combination across strata or metrics is optimal in its class | 200–300 | elementary | `LiouTaylor` |
| 17 | Deng & Hu 2015, diluted effect under triggering (Microsoft; `FCQM9N5S`; doi 10.1145/2684822.2685307) | The relation between the triggered and diluted effects and their variances | 200–300 | Deng et al. 2021 triggering folder | `DengHuDiluted` |
| 18 | Stevens & Hagar 2022, comparative probability metrics (`Q8Z4N9UA`; doi 10.1080/00031305.2021.2000495); Deng 2015, objective Bayesian two-sample test (Microsoft; `WGZQRMUT`; doi 10.1145/2740908.2742563) | Closed-form posterior probabilities for the A/B comparison and the objective-prior Bayes factor | 200–400 | Gaussian and Beta integrals | `StevensHagar`, `Deng2015Bayes` |
| 19 | Gui, Xu, Bhasin et al. 2015, network A/B testing (LinkedIn; `TD526MAG`; doi 10.1145/2736277.2741081); Katzir et al. 2012, network bucket testing (10.1145/2187836.2187974); Egami 2017 (1708.08171) | Unbiasedness and variance of the sampling-based estimators under a stated spillover model | 300–500 each | `HT`, `ExposureMapping` | `GuiEtAl`, `KatzirEtAl`, `Egami` |
| 20 | Sadeghi et al. 2019, sliced designs (doi 10.1080/00401706.2019.1647288); Sadeghi et al. 2022, novelty and primacy (`RER2PSB2`); Blake & Coey 2014 (10.1145/2600057.2602837) | Orthogonality of sliced designs; the long-term estimator's bias under a stated learning-curve model; the stylized marketplace bias | 200–400 each | elementary | by paper |
| 21 | Variance-reduction add-ons: Poyarkov et al. 2016 (Yandex; `FP73HE6V`; doi 10.1145/2939672.2939688), Zhang, Coey et al. 2021 (`MCHR6ST5`), Tang et al. 2020 (`EH7SBZP9`), Wang, Gupta & Lu 2019 heavy-user bias (`58XUZ2J6`), Xu et al. 2018 SQR (LinkedIn; `JU69S3IH`; doi 10.1145/3219819.3219875), Bui, Steiner & Stevens 2023 (10.51387/23-nejsds29), Van Goffrier et al. 2023 (2302.10625) | Unbiasedness and variance identities for cross-fitted or prediction-based covariates (if the paper states them as exact); a decision-theoretic rule for SQR; the GANEM estimator. Each needs a reading before sizing | ~200–400 each | CUPED folder | by paper |

Rank 1 to 3 are cheap and widely used; 4 and 5 carry the most reuse for the sequential-testing
layer; 6 to 9 extend the interference and marketplace layers that already exist.

## Already covered (a and b)

- **Class a (16):** Deng et al. 2013 CUPED; Deng, Lu & Chen 2016; Deng, Yuan et al. 2023 (one-sided triggering); Deng, Li & Lu 2021 (post-selection); Johari, Koomen, Pekelis & Walsh; Johari, Li & Liskovich; Ham, Bojinov & Lindon; Lindon & Malek; Lindon, Sanden & Shirikian; Eckles, Karrer & Ugander; Ugander et al. (graph cluster randomization); Hu & Wager (switchback); Bojinov, Simchi-Levi & Zhao; Liu, Mao & Kang (budget-split); Basse & Airoldi, "Limitations of design-based inference" (Sociological Methodology); and Neyman 1923, whose variance formula is in `Statistics/DesignBased`.
- **Class b (6):** Basse, Ding & Toulis (industry note, tier 2 #16); the three Athey et al. surrogate papers (tier 2 #8; the bibliography cites them under three entries); Imbens, Kallus, Mao & Wang (tier 2 #19); Waudby-Smith et al. time-uniform CLT (skipped there for needing strong approximation).

## Not formalizable (d)

145 entries: surveys and platform papers (Kohavi et al., Fabijan et al., Gupta et al.), books (Imbens & Rubin, Box et al., Tsiatis), blog and vendor posts (about 45), case studies (LinkedIn, Facebook, Upworthy, OkCupid), ethics pieces, community-detection algorithms, bandit and Bayesian-optimization papers, and asymptotic-only work (Chernozhukov et al., Robinson, Wager & Athey, Nandy et al., Zhou et al., Chan & Lai, Shi et al.). The sequential-testing heuristics (Abhishek & Mannor, Ju et al., Kharitonov et al., Pramanik et al.) were placed here from titles alone and could be revisited. The full per-entry list is in `references.json`.
