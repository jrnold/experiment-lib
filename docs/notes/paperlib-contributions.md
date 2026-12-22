# Candidates for contribution to formal-papers / PaperLib

Which of this repo's formalizations could go to Google DeepMind's
[formal-papers](https://github.com/google-deepmind/formal-papers). Keep this list current as papers
are added, reviewed or contributed. Last checked 2026-12-10.

## Rules that decide eligibility

From `.lake/packages/PaperLib/CONTRIBUTING.md` (v4.36.0):

- **Paper license.** The paper must be CC BY, CC0, public domain or a listed permissive code license.
  Third-party papers under arXiv's default license (`arXiv-1.0`, "nonexclusive-distrib") are
  excluded, unless the contributor is an author or copyright holder. CC BY-NC, -ND and -SA are
  excluded.
- **Where it goes.** A paper formalization goes to `formal-papers-<year>` as a self-contained work
  package under `arxiv/<id>/`, in namespace `Papers.<mod_id>`. It may depend only on PaperLib (with
  Mathlib, TauCeti, cslib), so anything it uses from our `Core/` or the vendored Causalean must be
  moved into the package or into PaperLib first. General results go to PaperLib itself, as a PR
  against `formal-papers`; the paper license doesn't apply to those.
- **Process.** Google CLA signed by the contributor. No AI tools as commit authors or
  `Co-Authored-By:` trailers, so commits for these PRs must not carry this repo's usual trailer. No
  raw paper sources in the PR. Gates: `lake exe runLinter`, `lake exe module-system`,
  `lake exe axioms`, `doctor.py check-pr`, a `formalization.yaml`.
- **Review first.** Only papers whose modules have been reviewed against the paper (a
  `docs/notes/*-proof-check.md`) are ready.

## Paper formalizations

Licenses are from arXiv's OAI metadata; presence was checked against `formal-papers-<year>/arxiv/<id>`
and open PRs there. Raw results: `~/data/experiment-lib/paper-licenses.txt`.

### Eligible (permissive license, not yet in formal-papers)

| Paper | arXiv | License | Module | Reviewed | Notes |
|---|---|---|---|---|---|
| Viviano, Lei, Imbens, Karrer, Schrijvers & Shi, causal clustering | 2310.14983 | CC0 1.0 | `Papers/Viviano/` | yes (`viviano-proof-check.md`, JRN-625) | Complete through Theorem 5.3, the heterogeneous theorem and B.1 (finite support); CC0 |
| Jiang & Wang, mixed estimators | 2309.00141 | CC BY 4.0 | `Papers/JiangWang/` | yes (`jiang-wang-proof-check.md`) | Includes a CLT; depends on our dependency-graph CLT wrapper and `MixedDesign` |
| Su & Yan, two-sided marketplace design | 2606.08923 | CC BY 4.0 | `Papers/SuYan/` | yes (`su-yan-proof-check.md`) | |
| Deng & Li, dyadic experiments | 2402.12653 | CC BY 4.0 | `Papers/DengLi/` | yes (`deng-li-proof-check.md`) | Needs `Core/Dyadic/` moved into the package |
| Weinstein & Nevo, misspecified networks | 2302.11322 | CC BY 4.0 | `Papers/WeinsteinNevo/` | yes (`weinstein-nevo-proof-check.md`, JRN-624) | Check the Biometrics version and rejoinder before contributing |
| Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, bipartite experiments under a linear exposure-response model | 2103.06392 | CC BY 4.0 | `Papers/Harshaw/` on the B-series in `Papers/Bipartite/` | yes (`harshaw-proof-check.md`, JRN-630) | Submitted as google-deepmind/formal-papers-2021#6 (open on 2026-12-21) |
| Missault, Masoero, Delbé, Richardson & Imbens, regular balanced switchback designs | 2506.12654 | CC BY 4.0 | `Papers/MissaultEtAl/` | yes (`missault-et-al-proof-check.md`, JRN-643) | Uses `YuAiroldiBorgsChayes.CRDMoments` (arXiv-1.0 paper, but the CRD moments are paper-independent and can move into the package) |

### Which are worth contributing (2026-12-10)

Two things count: how important the paper is, and what our formalization adds. formal-papers
welcomes disproofs (`AGENTS.md`: a counterexample plus the sharp repair under standard axioms,
written up in the package README's "Formalization Notes"), so a verified correction adds value.
Extraction cost matters third. Citations are OpenAlex `cited_by_count` on 2026-12-10; recent
papers have had little time to collect them.

| Paper | Citations | Venue | What we add | Extraction cost |
|---|---|---|---|---|
| Harshaw et al. | 59 (+7 for the EC version) | Electronic Journal of Statistics 2023; EC 2022 | ERL theory confirmed; variance-estimation section has several errors (Thm 5.1 false for general designs, `b_ii` sign, Prop 5.2's proof, Thm 5.3's rate, transposed growth conditions), all repaired | High: B-series, Core, Causalean |
| Viviano, Lei, Imbens et al. | 54 | working paper (2023) | Faithful check; no substantive errors | Medium: Core, Results, Causalean |
| Weinstein & Nevo | 17 | Biometrics 82(1) ujag023, 2026, discussion paper (4 invited discussions, rejoinder) | Theorems 2-5 and the Hájek bound need repairs; Lean counterexamples | Medium |
| Jiang & Wang | 12 | arXiv (2023) | Corollary 1 and Theorems 1, 2, 4 false as stated; corrected bounds | Highest: `MixedDesign`, dependency-graph CLT |
| Missault et al. | 9 | arXiv (2025) | Thm 2 false as stated, Lemma 3 false, the RBSD example empty, the sampler not the RBSD law; repairs | Low: 4 files, Causalean `FiniteDesign`, CRD moments |
| Deng & Li | 4 | arXiv (2024) | Theorem 3.3 false in general; sign error; false remarks | Medium: `Core/Dyadic/` |
| Su & Yan | 0 | KDD 2026 | §6.3 identity false | Low |

Ranking:

1. **Harshaw et al.** Most cited, published in a journal and at EC, the largest formalization
   (71 main results), and real corrections in the variance-estimation section. Highest value,
   but the B-series must be extracted with it.
2. **Weinstein & Nevo.** Featured discussion paper in a major journal, and real gaps. Check the
   published version and rejoinder (doi:10.1093/biomtc/ujag023, ujag028) first.
3. **Viviano et al.** Highly cited, prominent authors, CC0 (no attribution headers). A clean check
   of an influential paper; a confirmation is worth less than a correction.
4. **Missault et al.** Low reach so far, but practitioner-facing (Amazon, Imbens), several real
   errors, and the cheapest to extract. A good first PR to learn the process.
5. **Jiang & Wang.** Strongest corrections, modest reach, highest extraction cost.
6. **Deng & Li, Su & Yan.** Low reach; not worth the extraction work yet. Recheck citations later.

### Already in formal-papers

| Paper | arXiv | Notes |
|---|---|---|
| Eichhorn, Khan, Ugander & Yu, low-order outcomes and clustered designs | 2405.07979 | Present in `formal-papers-2024`. Compare with our `Results/Snipe.lean`; our exact bias under linear exposure (M8, M9, M11) could be offered as an update to that package |

### Not eligible: non-commercial license

| Paper | arXiv | License | Notes |
|---|---|---|---|
| Lu, Shi, Fang, Zhang & Ding, design-based bipartite experiments | 2501.09844 | CC BY-NC-SA 4.0 | Formalized in `Papers/LuShiFangZhangDing/` (JRN-631); can't be contributed (non-commercial) |
| Papadogeorgou, Song, Imbens & Mealli, intervention units and outcome units differ | 2507.20231 | CC BY-NC-ND 4.0 | Formalized in `Papers/PapadogeorgouSongImbensMealli/` (JRN-639); can't be contributed (non-commercial, no derivatives) |

### Not eligible: third-party arXiv-1.0

These can't be contributed unless an author does it or relicenses:

| Paper | arXiv |
|---|---|
| Aronow & Samii | 1305.6156 |
| Basse & Airoldi | 1705.05752 |
| Peng, Ye & Zheng, differences-in-neighbors | 2503.02271 |
| Eckles, Karrer & Ugander | 1404.7530 |
| Faridani & Leung | 2609.08335 |
| Hu, Li & Wager | 2104.03802 |
| Jia, Kallus & Yu | 2312.15574 |
| Leung (2022) | 2111.04219 |
| Li & Miao, dyadic | 2505.20780 |
| Li & Wager | 2007.13302 |
| Park & Wager, Neyman jackknife | 2604.24017 |
| Ogburn, Sofrygin, Díaz & van der Laan | 1705.08527 |
| Park & Wager, convergent interference | 2603.25032 |
| Pollmann | 2011.00373 |
| Spillover heterogeneity | 2502.01106 |
| Sussman & Airoldi | 1702.03578 |
| Ugander, Karrer, Backstrom & Kleinberg | 1305.6979 |
| Ugander & Yin | 2009.02297 |
| Wang & Jetsupphasuk | 2106.15074 |
| Cortez, Eichhorn & Yu (JRN-622) | 2205.14552 |
| Zigler & Papadogeorgou, bipartite causal inference with interference (JRN-642; formalized in `Papers/ZiglerPapadogeorgou/`) | 1807.08660 |

## General results for PaperLib (license-independent)

Results in `Core/` that PaperLib lacks (see the 2026-12-09 overlap survey, summarized in the
README's build notes):

| Result | File | Why it fits PaperLib |
|---|---|---|
| Hoeffding (ANOVA) decomposition over heterogeneous finite product designs, and the subset Efron–Stein inequality `λ Var f ≤ ∑_A q_A E(f − E[f \| W_{−A}])²` | `Core/Probability/Hoeffding.lean` | PaperLib's Efron–Stein files cover i.i.d. or single-alphabet coordinates and have no subset version |
| Growing-degree dependency-graph CLT (`stein_cdf_clt_of_depGraph_growing`, rates `m³NB⁴ → 0`, `m²NB³ → 0`) | `Core/Probability/GrowingDegreeCLT.lean` | A short corollary of PaperLib's Rinott bound that downstream users would otherwise re-derive |
| Fibre expectations and a Poincaré inequality from an eigenvalue bound | `Core/Probability/FibreExpectation.lean` | Finite-design version; PaperLib's spectral-gap results are stated for kernels and matrices |
| Ball and annulus counts for separated point sets in sup-metric ℝ² | `Core/Probability/Packing.lean` | Mathlib has only covering and packing-number definitions |

Each would need restating on Mathlib measures (via `MeasureBridge`) rather than Causalean's
`FiniteDesign`, since PaperLib doesn't depend on Causalean.

## Next steps

1. Confirm the Google CLA is signed for the GitHub account that will open PRs.
2. Viviano et al. is the low-risk first PR (finished, JRN-625). Weinstein & Nevo is reviewed (JRN-624) but
   waits on the published version and rejoinder. For each: scaffold with `doctor.py scaffold`, move the
   needed `Core/` pieces into the package, and run the gates.
3. Then Jiang & Wang.
