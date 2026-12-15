# Reorganizing the library into a theorem base (status 2026-12-13)

The goal changed on 2026-12-12: the library is a reusable base of theorems about experiments,
built by formalizing papers, not a record of errors in papers. This note records the decisions,
what is done, and what is next. Next actions are Linear issues in the `experiment-lib`
project; process rules are in `AGENTS.md`.

## Decisions

- **Dependency order.** Mathlib, then PaperLib, then Causalean, then Statlib and LMLExplore (once
  on Lean v4.37), then other permissive-license libraries (copied with attribution), then this
  repo's own code. Search before proving; `AGENTS.md` lists the libraries.
- **Layout follows Mathlib and PaperLib.** General results go in subject folders
  (`Probability/`, `Statistics/{Sequential,DesignBased,Regression,Testing}/`, `Economics/`),
  upstreamable lemmas in `ForMathlib/` under Mathlib's paths and namespaces. Each paper keeps a
  folder under `Papers/` with its `Paper.lean` (tagged aliases), its own setting, counterexamples
  and corrections. Papers never import other papers.
- **Moving code never changes a paper result.** Alias names, verdicts and severities stay; the
  alias list is compared before and after every move.
- **No GPL code.** `Causal-Inference-Lean` (GPL-3.0) is read for ideas only.

## Done

| Commit | What |
|---|---|
| 1c1bf479 | `docs/notes/upstream-map.md`: which local results exist upstream, and duplicates |
| 24215807 | Sequential testing dedup: Ville and mixture martingales from PaperLib; one copy each of the normal-mixture closed form, always-valid p-values, Fan–Grama–Liu, intersection–union test, fair coin |
| f2037459 | Design-based dedup: one complete-randomization design (Causalean `crdOn`) bridged to PaperLib `uniformSubsetMeasure`; shared Bernoulli/uniform/point designs; variance helpers onto Causalean; `olsCoef` onto PaperLib `multipleOlsEstimate`; one control-variate (CUPED) copy |
| 187e529b | Seven budget-splitting prior-work papers moved in (budget-splitting c61e7d72 removed them there; Bright Corollary 2 stays there, as its proof uses that project's own bound) |
| several | `AGENTS.md`: search-before-proving, Lean conventions, the paper process; `scripts/lake-locked.sh`, `scripts/axcheck.sh` |
| 1a4feef2 | Renamed `network-interference-lean/` and `NetworkInterference` to `experiment-lib/` and `ExperimentLib`; Linear project and vault note renamed; paper sources in `~/data/experiment-lib/` |
| (JRN-687) | `Foundations/` moved: `Probability/{FairCoin,FanGramaLiu}`, `Probability/Martingale/{Ville,Mixture}`, `Statistics/{DesignBased,Regression,Sequential,Testing}`; Mathlib-style module docstrings citing the new `docs/references.bib`; 123 deprecated aliases at the old `Foundations` names; Chawla–Syrgkanis `lemma2`… `theorem1` renamed (deprecated aliases kept) |
| 0f750cff, c6859c87, 9e0667f4, 53e32580, 3e32ca0e, 889d78b5, 78a63d20 (JRN-688) | Dedup round 2. KMS fair coin onto `Probability.fairCoin`. Deng sampling, control-variate and conditional-mean code moved to `Statistics/DesignBased/{IIDSampling,Conditional}` and `Statistics/Regression/ControlVariateSampling`, so DengHagarStevens and DengYuanTriggering no longer import DengXuKohaviWalker. `Results/`→`Papers/` imports removed except Bipartite and MixedSelection (new `Core/Exposure/ClusterIndicators`, `Core/GraphExamples`, `Results/LinearInterference`). Hájek bridges `hajekMeanObs` (ExposureHajek) to `treatedMean`/`controlMean` and `hajekPW`. One copy of the neighbourhood variance bounds (`Statistics/DesignBased/DependencyVariance`). One `ReadsOnly` (`Statistics/DesignBased/Locality`, proved from Causalean's `Cov_prod_disjoint_zero`) with bridges from `DependsOn`, `DepOutside` and `DependsOnBlock`; one event `condE` with bridges to `condMean` and `fibreE`. One design-level growing-degree CLT (`Statistics/DesignBased/GrowingDegreeCLT`) that `localSum_clt` and five paper scaffolds now end with. Skipped, with reasons: below |
| (JRN-696) | Dedup round 3. Cross-paper imports 41 → 3; `Core/` and `Results/` import no paper. Bipartite model to `Core/Model/Bipartite{,ERL,VarianceEst,CAERL}` and `Core/Exposure/BipartiteCluster`; Harshaw's B-series moved from `Papers/Bipartite` to `Papers/Harshaw` (Bipartite keeps Shi et al.). Rinott's error to `Probability/RinottError`. PSIM setting to `Core/Model/InterventionSets{,Bernoulli}`. Hu–Li–Wager's shared results to `Core/Model/DirectIndirectBernoulli`; `Core/Design/{OneOfTwo,ClusterUnitDesign}`, `Core/Dyadic/LinearPair`, `Core/GraphSum`; `Statistics/DesignBased/{FlipBounds,CenteredCoins,BernoulliDepGraph,ProductCoordinate,CompleteRandomizationMoments,Reweight}`; `ForMathlib/LinearAlgebra/Matrix/PosPart`; `Core/Exposure/ThreeNet`, `Core/PairGraphBall`, `Core/Probability/Witness`, `Core/Design/MixedGraphWeights`. One `condDesign` (`reweightDesign`, `condOnDesign`). `export` re-exports replaced by deprecated aliases. Harshaw `erl_clt` is now a corollary of `erl_clt_rate` (Stein proof deleted). |

JRN-688 left these alone. `Results/Bipartite/{CupedVar,VarianceForm}` and `Results/MixedSelection`
still import the Bipartite and JiangWang papers: they extend those papers' models, so fixing them
means moving the papers' settings. Four CLTs are not on the shared design-level CLT: Ogburn
Lemma 1 is measure-level, Leung2022 uses the `_leung` variant, SpilloverHeterogeneity the
fixed-degree CLT and Bipartite Causalean's `dependency_studentized_cdf`. The scaffolds were not
routed through `localSum_clt` itself: their designs are not block products with a fixed summand
bound and a `σ² N` variance floor. `NeymanJackknife.Var_sum_le_hStar` (a Hoeffding bound) and
`Leung2022.var_sum_dep` (indicator-weighted, already from Causalean) stay. The two `condDesign`
(DengXuKohaviWalker, CortezEichhornYu) were not merged. `LuShiDing.condE` stays as its own
definition (arguments swapped) with `condE_eq_condE`. 35 import lines from one paper folder
into another remain, and `Core/Dyadic` imports three papers.

JRN-696 closed most of that. The three remaining cross-paper imports are citations: Li–Wager's
`DirectCLT` imports Park–Wager's `Theorem1` and `Degrees` and `Witness` imports Park–Wager's
`Witness`, to apply Park–Wager's Theorem 1 (a 2,400-line CLT chain), which stays in its paper
folder. `ParkWager/Degrees` (`gamma`, `minDeg`) is general enough for a subject folder later. Basic properties of a definition (expectations, unbiasedness, closed forms) moved
with the definition into subject folders even where a paper numbers them; `Paper.lean` aliases
point there. CLTs: Harshaw's `erl_clt` now follows from its own Rinott-rate theorem; Ogburn
(measure-level), Leung2022 (`_leung` scaling) and SpilloverHeterogeneity (fixed degree, about 10
lines saved at best) stay off `design_cdf_clt_of_depGraph_growing`. Follow-ups: the `Bipartite`
and `PSIM` namespaces and the `hlw_`/`lw_` names now in subject files, `ParkWager/Degrees`, Viviano's own `rinottErr`,
`DiffNbrs.sum_nbr_swap` (same fact as `Core/GraphSum`), and three paper CLTs that build
dependency graphs inline and might use `bernDepGraph`.

Surveys behind these decisions (in `~/data/experiment-lib/`):
`upstream-map-{sequential,design}.md`, `external-martingale-libs-2026-12-13.md`,
`lean-stats-projects-survey-2026-12-13.md`.

## Next, in order

1. **Packaging and index (JRN-648).** Run `tools/papers/package.py` for the 31 folders without a
   README (the industry papers, Kojevnikov–Marmer–Song, Zigler–Papadogeorgou and the seven
   budget-splitting papers), write their Formalization Notes, regenerate `docs/papers.json` and
   republish the results page.
2. **Prove what upstream now makes provable (JRN-689).** The DKW hypothesis in Lindon–Sanden–Shirikian
   (PaperLib `dvoretzkyKieferWolfowitz_massart`); the strong-law assumptions; Prékopa in
   Deng–Li–Lu (`IsLogConcaveMeasure.conv`); Dimmery–Bakshy–Sekhon James–Stein from PaperLib
   `jamesStein_mse_lt_ml`; Shekhar–Howard Theorem 4.2 in general from TauCeti
   `wassersteinEDist_one_eq_iSup`; Bright Corollary 2's M/2 bound by a direct proof. Avoid
   PaperLib's KMT (it rests on an axiom).
3. **Lean v4.37 and Statlib/LMLExplore (JRN-690).** Branch `network-interference-lean-v437` has the dependency bump only. Merge this
   branch into it, then fix the build: the first build failed in 117 modules, rooted in three
   PaperLib files (`SteinMethod/LocalDependence`, `KolmogorovMaximal/OneSeries`,
   `Cdf/LatticeOscillation`) and a few of ours (log:
   `~/data/experiment-lib/v437-upgrade/build1.log`). PaperLib has no v4.37 tag yet;
   it is compiled from source for the modules we import. Then use Statlib/LMLExplore's
   e-process, test-martingale and confidence-sequence API where it replaces local definitions.
4. **Paper-numbered names elsewhere.** About 500 declarations outside `Paper.lean` in some 40
   paper folders still have names like `lemma3` or `thm_2_part`. Rename them to Mathlib style,
   folder by folder, with deprecated aliases (follow-up to JRN-687).
