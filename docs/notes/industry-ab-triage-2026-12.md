# Formalization triage: industry A/B testing papers (2026-12-12)

Which industry A/B testing papers (Microsoft, Netflix, Spotify, Meta, LinkedIn, Optimizely, …) to
formalize next, ranked by how much industry relies on the method and how much of the paper is an
exact theorem. The candidates come from three places: the Zotero library, the CODE@MIT 2020–2026
programs (`code-mit-papers/final/*.json`, papers that mention an industry company), and the arXiv
papers cited in about 450 experimentation blog posts. Sizes are
rough estimates made before reading the LaTeX; each paper gets a proof-check note when it is
formalized.

These papers are not about network interference. They go in this library anyway because it
already has the finite-design, Horvitz–Thompson and Causalean layers they build on, and the
results-index tooling.

## Tier 1: the papers themselves

| # | Paper (company; Zotero key; arXiv) | What to formalize | Size | Builds on | Folder |
|---|---|---|---|---|---|
| 1 | Deng, Xu, Kohavi & Walker 2013, CUPED (Microsoft; `4R65GSPX`; WSDM, no arXiv) | Unbiasedness, optimal θ = Cov(Y,X)/Var(X), variance factor 1 − ρ², the stratification link. DoorDash's CUPAC and Booking's CUPED posts are the same theorem with a predicted covariate | ~300 | `bipartite-experiments` `CupedVar.lean` (copy, don't import) | `DengXuKohaviWalker` |
| 1b | Deng, Hagar, Stevens et al. 2023, "From Augmentation to Decomposition" (Airbnb; `9IX8GAUB`); Deng, Yuan et al. 2021, one-sided triggering (Airbnb; `J9F7RXEB`) | CUPED as the optimal linear augmentation; the variance identities under triggering | +300–500 | #1 | `DengHagarStevens`, `DengYuanTriggering` |
| 2 | Johari, Koomen, Pekelis & Walsh, always-valid inference (Optimizely; `66K4DBRP`; 1512.04922) | The mixture likelihood ratio is a nonnegative martingale. Ville's inequality then gives always-valid p-values and confidence sequences, with a closed form for the Gaussian mixture | 600–1,000 | Mathlib martingales, Doob's maximal inequality | `JohariKoomenPekelisWalsh` |
| 3 | Ham, Bojinov & Lindon, design-based confidence sequences (Netflix; `P74QMDC4`; 2210.08639) | A finite-population martingale under the randomization alone | ~500 | #2, `FiniteDesign` | `HamBojinovLindon` |
| 4 | Lindon, Ham, Tingley et al., anytime-valid linear models (Netflix; `P5D6BGAV`; 2210.08589) | Sequential F-test and regression adjustment from a Bayes-factor martingale | 800+ | #2 | `LindonHamTingley` |
| 5 | Schultzberg, Ankargren & Frånberg, risk-aware decisions with multiple metrics (Spotify; `V8MXL3DM`; 2402.11609) | Guardrails tested as an intersection–union test need no α correction, but the power analysis needs a β correction | ~200 | elementary | `SchultzbergAnkargrenFranberg` |
| 6 | Schultzberg & Ankargren, resampling-free bootstrap for quantiles (Spotify; `FC7T25QQ`; 2202.10992) | The exact law of the bootstrap order-statistic index (Theorem 1) and its interval; the binomial law is only the paper's Conjecture 1, an approximation | ~250 | combinatorics | `SchultzbergAnkargren` |
| 7 | Deng, Knoblich & Lu, delta method in metric analytics (Microsoft; `NGEAJV72`; 1803.06336) | Variance of ratio metrics; the user-level vs page-level unit-of-analysis argument | 400–600 | Causalean `SmoothTaylor`, `ContinuousMapping` | `DengKnoblichLu` |
| 8 | Bibaut, Chou, Ejdemyr & Kallus, covariance of effects across weak experiments (Netflix; `9M37FSKB`; 2402.17637) | The leave-one-out (jackknife) covariance estimator of §4.2 and its unbiasedness claim (the paper has no split-sample estimator); the identification result | ~300 | elementary | `BibautChouEjdemyrKallus` |
| 9 | Bojinov, Simchi-Levi & Zhao, switchback experiments (`VC7CTVC2`; 2009.00148) | Minimax-optimal switchback design under order-m carryover; exact HT variance | 500–800 | `HT`, `ExposureMapping` | `BojinovSimchiLeviZhao` |
| 10a | Dimmery, Bakshy & Sekhon, shrinkage in online experiments (Meta; `I77MMC3Z`; 1904.12918) | James–Stein dominance (Stein's lemma) | 500–900 | Gaussian integration by parts | `DimmeryBakshySekhon` |
| 10b | Deng, Li & Lu, post-selection inference in A/B tests (Microsoft; `R4SAFACD`; 1910.03788) | Winner's-curse bias of the selected maximum; the paper's correction | 300–600 | | `DengLiLu` |
| 11 | Feit & Berman, Test & Roll (`L6AJWQ9R`; 1811.00457) | Closed-form profit-maximizing test size under normal priors | ~400 | Gaussian integrals | `FeitBerman` |
| 12 | Ba, Liu & Li, optimal budget-split tests (LinkedIn 2026; `6PNGHJFD`) | Extends Liu–Mao–Kang (formalized in `budget-splitting/prior-work`) | ? | standalone copy of the FPPE pieces it needs | `BaLiuLi` |

Smaller exact results (tier 1, after the table):

- **Deng, Lu & Chen 2016**, Bayesian optional stopping (Microsoft; `8N498B2P`; 1602.05549): the posterior stays calibrated under optional stopping when the prior is correct.
- **Bohle, Marynych & Meiners**, hypothesis testing with finite inventory (Booking; `45N49TI9`; 2006.05786).
- **Tang, Lin, Sahni et al.**, fractional-factorial business-policy experiments (DoorDash; 2311.14698): orthogonality and aliasing. It fits `experiment-design/lean/Aliasing.lean`.
- **Lindon & Malek**, anytime-valid inference for multinomial counts and sample ratio mismatch (Netflix; `TCDHXJ62`; 2011.03567), and **Lindon, Sanden & Shirikian**, rapid regression detection with anytime-valid quantile tests (Netflix; `P77CJNPZ`; 2205.14762). Added 2026-12-12 (JRN-686); both build on #2. Folders `LindonMalek`, `LindonSandenShirikian`.
- **Wong, Lewis & Wardrop**, efficient linear-model treatment effects (Netflix; `VAP5PDXB`; 1910.01305), and YOCO (`I2R5U9RY`; 2102.11297): sufficient-statistic identities for OLS.

Already formalized elsewhere (skip):
- **In this library:** Eckles–Karrer–Ugander, Ugander et al., Shi–Bakhitov, Wang–Bakhitov–Coey, Harshaw et al., Jia–Kallus–Yu, and Missault et al.
- **In `budget-splitting/prior-work`:** Johari et al. (two-sided platforms), Liu–Mao–Kang, Bright et al., and Liao–Kroer.

Not formalizable, or too heavy for now:
- **Asymptotics only:** Jin & Ba (LinkedIn) and MLRATE (Meta), which rest on semiparametric efficiency and cross-fitting.
- **No theorems:** Fabijan et al. on SRM, and Kohavi's pitfall papers.
- **Empirical:** the Netflix surrogate-index evaluation, and the 2026 work on LLM surrogacy.
- **Classic interleaving** (team-draft fidelity) is formalizable, but its key papers are from Yahoo and Microsoft Research, not from the industry blogs.

## Tier 2: papers the tier-1 papers cite

The theorems the tier-1 papers rely on, formalized from their original sources: for example Ville's
inequality and Robbins' mixture boundary, Howard et al. on confidence sequences (1810.08240), Lin
(2013) on regression adjustment, and James & Stein / Efron & Morris. The list comes from a sweep of
each tier-1 paper's bibliography and is ranked in the section below once the sweep is done.

Added by request (2026-12-12), because the Netflix long-term-effect papers build on them: Athey's
surrogate-index papers.
- Athey, Chetty, Imbens & Kang, "The Surrogate Index" (`CAV9WJ88`)
- Athey, Chetty, Imbens & Kang, "Estimating Treatment Effects using Multiple Surrogates" (`2XZ2ZVZA`; 1603.09326)
- Athey, Chetty & Imbens, "Using Experiments to Correct for Selection in Observational Studies" (`LP77IPK2`; 2006.09676; earlier titled "Combining Experimental and Observational Data to Estimate Treatment Effects on Long Term Outcomes")

The identification theorems in these papers (surrogacy plus comparability give the long-term effect
from the surrogate index; the latent-unconfoundedness result) are exact and can be formalized.

## Tier 2 ranking

From a Sonnet sweep of the tier-1 bibliographies and the proof steps that cite outside results
(2026-12-12). The rank weighs how many tier-1 papers depend on a result against how
formalizable it is. arXiv ids were checked against arXiv and DOIs against Crossref. Zotero keys updated 2026-12-12 after the missing works were added. "Exact" means finite-sample.

| # | Work | Relied on by | Formalize | Kind, size | Zotero |
|---|---|---|---|---|---|
| 1 | Howard, Ramdas, McAuliffe & Sekhon 2021, time-uniform confidence sequences (1810.08240) | Ham et al., Lindon et al., Johari et al. | Sub-ψ supermartingales, mixture boundaries (sub-Gaussian, Gaussian mixture) | exact, 600–900 | `EC9FJJIC` |
| 2 | Robbins 1970 (10.1214/aoms/1177696786); Robbins & Siegmund 1970 (10.1214/aoms/1177696787), 1974 (10.1214/aos/1176342704) | Johari et al., Lindon et al., Ham et al. | Mixture likelihood ratio martingale, Gaussian-mixture boundary, tests of power one | exact, 300–500 | `MTJF6U7Q`; `KJ2422G4`; `XZIQLQE4` |
| 3 | Ville 1939, Ville's inequality | Ham, Lindon, Johari | Done in `Probability/Martingale/Ville.lean` (from PaperLib) | exact | n/a |
| 4 | Lin 2013, agnostic regression adjustment (1208.2301) | Lindon et al., Dimmery et al., the CUPED family | Interacted OLS is no less efficient; conservative Neyman variance | exact algebra plus asymptotic, 400–600 | `X4WESF47` |
| 5 | Fan, Grama & Liu 2015, exponential inequalities for martingales (1311.6273) | Ham et al. | Fan's inequality, and the supermartingale it gives | exact, 250–400 | `CUDZ8FZ8` |
| 6 | Waudby-Smith et al., off-policy confidence sequences for contextual bandits (2210.10768) | Ham et al. | Theorem 2, the betting / mixture confidence sequence for bounded IPW | exact, 400–600 | `DG427XQU` |
| 7 | James & Stein 1961; Efron & Morris 1973 (10.2307/2284155); Stein 1981 (10.1214/aos/1176345632); Morris 1983 (10.1080/01621459.1983.10477920) | Dimmery et al., Deng–Li–Lu | Stein's lemma, SURE, James–Stein dominance for p ≥ 3, Morris's variance | exact, 500–900 | James–Stein `ILTK8USA`; `BKT9GZ2E`; `K9PIXIVR`; `9UJGAKXR` |
| 8 | Athey, Chetty, Imbens & Kang, surrogate index (`CAV9WJ88`) and multiple surrogates (1603.09326); Athey, Chetty & Imbens (2006.09676) | Bibaut et al., the Netflix long-term papers | Surrogate-index identification, latent unconfoundedness | exact, ~300 each | `CAV9WJ88`, `2XZ2ZVZA`, `LP77IPK2` |
| 9 | Grünwald, de Heide & Koolen, safe testing (1906.07801); Pérez-Ortiz et al., e-statistics and group invariance (2208.07610) | Lindon et al. | GROW optimality; the invariant Bayes factor is an e-variable | exact, 500–800 | `C8ZFT9NS`, `NTQNGKA4` |
| 10 | Azevedo, Deng, Montiel Olea, Rao & Weyl 2020, A/B testing with fat tails (10.1086/710607) | Deng–Li–Lu, Feit & Berman | Bayes-optimal shrinkage and selection-bias formulas | exact, 400–600 | `95T99K97` |
| 11 | Efron 2011, Tweedie's formula and selection bias (10.1198/jasa.2011.tm11181) | Deng–Li–Lu | Tweedie's formula; the bias of the selected maximum | exact, ~250 | `UBV6J4XQ` |
| 12 | Berger 1982 (10.2307/1267823); Berger & Hsu 1996 (10.1214/ss/1032280304), intersection–union tests | Schultzberg et al. (risk-aware) | An IUT has size ≤ α when each component test does | exact, 150–250 | `F6H226E4`, `SAYZL62Q` |
| 13 | Benjamini & Hochberg 1995 (10.1111/j.2517-6161.1995.tb02031.x); Benjamini & Yekutieli 2005, FCR (10.1198/016214504000001907) | Johari et al., Deng–Li–Lu | BH controls the FDR under independence; the FCR adjustment | exact, 400–700 | `5BX8MVJC`, `9PSH5UFS` |
| 14 | Yang & Tsiatis 2001, pretest–posttest efficiency (10.1198/000313001753272466) | CUPED 2013 | Var(ANCOVA) is at most that of the post-only and change-score estimators | exact, ~200 | `89T5PSGX` |
| 15 | Bojinov & Shephard 2019, time series experiments (1706.07840) | Bojinov, Simchi-Levi & Zhao | Non-anticipating outcomes, HT unbiasedness for lag-p estimands | exact, 300–400 | `AGVHHSBV` |
| 16 | Basse, Ding & Toulis, minimax temporal designs (1908.03531) | Bojinov, Simchi-Levi & Zhao | Minimax design under habituation | exact, 400–600 | `XQTEXKC4` |
| 17 | Scheffé & Tukey 1945 (10.1214/aoms/1177731119); Hanley & MacGibbon 2006, Poisson bootstrap (10.1016/j.cmpb.2006.04.006) | Schultzberg & Ankargren | Distribution-free binomial coverage of order statistics; the Poisson-count identity | exact, 150–250 | `A6JVNY3J`, `NT8MXZAH` |
| 18 | Li & Ding 2017, finite-population CLTs (1610.04821) | Bojinov, Simchi-Levi & Zhao | CLT for sampling without replacement | asymptotic, 1,000+ | `CREVL5H3` |
| 19 | Chen & Ritzwoller (2107.14405); Imbens, Kallus, Mao & Wang (2202.07234); Kallus & Mao (2003.12408) | Bibaut et al. | Identification results only | exact, ~300 each | `IIUPIJR5`, `37DDMQI9`, `2XXN8C33` |
| 20 | Peysakhovich & Eckles 2018 (1701.01140) | Bibaut et al. | 2SLS stays biased even with infinitely many experiments | asymptotic, ~300 | `MCJWVBKD` |

Order of work (revised 2026-12-12): tier-2 works are formalized only when a tier-1 proof needs
them, not for their own sake. They are mostly textbook theorems, so formalizing them finds few
errors. That leaves three: Ville's inequality (done inside Johari et al.), the intersection–union
test (#12, in progress as `BergerHsu`), and Robbins's mixture boundary and Howard et al.'s
confidence sequences (#2 and #1), which Ham et al. and Lindon et al. need once the Johari layer
lands. The rest of the table stays as a reference list. A tier-1 paper that turns out to assume
one of them brings it back in.
Skipped for now: 18 (heavy, but it would unlock finite-population CLTs), 20 (asymptotic only),
Ramdas, Ruf, Larsson & Koolen on admissibility (2009.03167; `FCK4SR9A`), and Waudby-Smith et al.'s time-uniform
CLT (2103.06476; `9QDIMVN5`), which needs Strassen strong approximation that Mathlib lacks.

Not swept: Tang et al. (DoorDash), Bohle et al., YOCO, Ba–Liu–Li (no full text), and the two
Airbnb CUPED follow-ups. For the delta method, the intersection–union test and order statistics
the sweep read only the bibliographies, not the proofs.
