# Formalization triage: six interference papers (2026-12-05)

Which results could go into `lean/ClusterSel`, and gaps found while reading. The LaTeX was read
through the arXiv MCP; the PNAS paper through its arXiv version. Shirani–Bayati and
Weinstein–Nevo were read here; the other four by Sonnet reader agents, whose "verified" claims were
spot-checked only where noted.

## Ranking

| Rank | Paper | What to formalize | Size (lines) | Builds on |
|---|---|---|---|---|
| 1 | Weinstein & Nevo, misspecified networks (2302.11322) | Thm 1 bias bound 2κ/n Σ(1 − P(correct exposure given specified exposure)), Thm 2 multi-network (NMR) unbiasedness with joint positivity, counterexample without it | ~250 | `ExposureMapping.lean` (`E_htTotalObs`, `sum_misspecWeight`) |
| 2 | Peng, Ye & Zheng, differences-in-neighbors (2503.02271) | Credit-assignment identity, E[DN] = first-order expansion, d²ε bias bound, cluster block lemma, HT counterexample | 600–900 | `BernoulliPoly.lean`, `HuLiWager.lean`, `DirectIndirect.lean`, `ExposureCluster.lean` |
| 3 | Park & Wager, Neyman jackknife (2604.24017) | E V̂ ≥ Var f with the spectral gap λ as a Poincaré hypothesis; Neyman (Prop 9 in v2) and Newey–West (Prop 10 in v2) identities | ~400 core, +350 identities | New Poincaré/Efron–Stein layer on `FiniteDesign` |
| — | Shirani & Bayati, causal message passing (PNAS 2024, 2311.08340) | Skipped by decision (2026-12-05): no causal message passing papers. Gaps below kept for reference | — | — |
| 5 | Li & Wager, random-graph asymptotics (2007.13302) | Mostly covered by `HuLiWager.lean` / `DirectIndirect.lean`; add packaging for anonymous interference and the asymptotic-variance algebra. Done 2026-12-10 (JRN-654), including Theorem 4 for HT conditional on the graph | 300–500 | Same |
| 6 | Park & Wager, convergent interference (2603.25032) | Only small pieces: relabeling invariance, variance identity, degree chain | ~300 | `Graph.lean`, Bernoulli designs |

Skipped, nothing to formalize: Ohnishi, Karmakar & Sabbaghi, "Degree of Interference" (JMLR 26(120), 2025; arXiv 2210.17516). It has no theorems, only definitions (A-CATE, A-CASE, E-ATE, E-ASE) and assumptions, and a Bayesian nonparametric Gibbs sampler. Its point-mass special case is the exposure-mapping framework already in `ExposureMapping.lean`.

Not feasible near term: the AMP state-evolution theorem (Shirani–Bayati main result, ~3,000 lines of
appendix with Bolthausen conditioning), and every CLT and graphon/cut-norm result (Li–Wager Thm 1–2,
Park–Wager convergent-interference Thm 1).

**Decision 2026-12-05:** formalize Weinstein & Nevo and the three Wager papers (M30–M33), plus the difference-in-means variance inflation from random spillover strengths (M34, `SpilloverHeterogeneity.lean`; the one-step result from 2502.01106, generalized to sparse graphs, no state evolution). Skip all causal message passing papers (2311.08340, 2502.01106, 2411.00945). Differences-in-neighbors (2503.02271) not yet decided.

## Gaps found

**Weinstein & Nevo, Thm 2 (verified by hand).** The theorem assumes positivity for each network
separately, but the proof divides by the joint probability p_i^(𝒜)(c). Counterexample: units i, j,
k; Z_i ~ Bern(½), exactly one of j, k treated; exposure = "at least one neighbor treated"; A1 =
{i–j, j–k}, A2 = {i–k, j–k}. Every unit has both exposures with positive probability under each
network, but for unit i the joint probability is 0 for both exposures, so the estimator is undefined
even when A1 is correct. The fix is joint positivity. Under independent Bernoulli assignment that
reduces to: some z gives exposure c under every network.

**Shirani & Bayati, consistency theorem (proof flaw verified; failure of the estimator inferred).**
Step 1 of the proof says the OLS coefficients are "continuous in the input data". The OLS slope is
discontinuous where the regressor is constant. So the continuous mapping theorem needs the limiting
means to vary within *each* stage, but the stated assumption ("two distinct sample means for some
t′ ≠ t″") is global. Failing case: π₁ = 0 with historical data already at equilibrium, which is the
use the paper suggests. The stage-1 limiting means are then constant and the stage-1 slope is driven
by O(1/√N) noise. The equilibrium bias formula (Thm "Estimator at EQ") checks out by hand: from the
fixed point, (1−ᾱ)(ν₂−ν₁) = β̄(π₂−π₁) + γ̄(π₂ν₂−π₁ν₁). It needs 1−ᾱ ≠ 0.

**Li & Wager, Prop 3 (agent verified; the relabeling step checked by eye here; it is Proposition 5 in the paper's numbering, and Lean now proves the counterexamples, see `li-wager-proof-check.md`).** The proof swaps
i and j and then treats Σ_j b_i E_ij as b_i N_i. After the swap the weight is Σ_j b_j E_ij, a sum
over neighbors' b, so the limit constant ν is wrong; the rate nρ² is unaffected. The proof also
drops a 1/(π(1−π)) factor. Other items are typos (missing ½ in `taylor2`, SE 0.99 for 0.099).

**Peng, Ye & Zheng (agent verified).**
- The HT estimator's product runs over N_i without z_i, so it is not unbiased for the ATE. The
  product should run over N_i ∪ {i}.
- The main-text definition of N_i^C includes i's own cluster; the appendix proof excludes it.
- The multiplicative-model "L = O(δ²)" claim is wrong in the g(x) parameterization; it should be
  ε = O(δ²/d²).
- The Θ claims in Tables 1–2 are proved only as upper bounds.

**Park & Wager, Neyman jackknife (agent).**
- Theorems 1, 5 and 11 (v2 numbering) allow s_eff = 0 while V̂ divides by it (verified); a Lean version needs λ > 0.
- Lemma S-CRT replaces χ_d with χ_1 without an argument (suspected; the conclusion matched
  numerically to 1e-15). 2026-12-10: not an error; on the event used, χ_d ≤ χ_1 pointwise (see
  `park-wager-neyman-jackknife-proof-check.md`).
- Robustness is proved only for IPW with a one-sided buffer, not the Hájek switchback estimator used
  in the experiments.

**Park & Wager, convergent interference (agent verified).** The perturbation lemma preserves
cut-norm convergence but not the minimum-degree condition 3(b) that Thm 1 needs. The half-graph
example violates 3(b). The Hájek estimator is undefined when ΣW ∈ {0, n}.

## Wang & Jetsupphasuk, longitudinal unknown interference (2106.15074), triaged 2026-12-05

Not in the library. A Sonnet reader read the full LaTeX. Its claims have not been rechecked here.

- **Cheap, exact.**
  - Prop 1 (IPW identity) is exact and finite. With T = 1 it is about 60 lines on `htTotalObs`. The sequential version is about 300 lines, as a change of measure on Bool^{N×T}.
  - The saturated-MSM reparameterization is about 100 lines.
  - Lemma 1 is about 200 lines.
  - The finite core of Thm 2: E[ε′K⁺ε] ≥ Var(Σε) when Cov_ij = 0 off the support of K. This is about 300 lines with Mathlib PSD and Causalean's `IsConservativeVarEst`.
- **Not feasible.** Thm 1, the asymptotic normality, rests on ψ-dependence and the Kojevnikov et al. CLT.
- **Gaps (reader).**
  - Stabilized weights w_j = p_j(a)/e_j make each cell estimate a p-weighted average of μ_j(a;d), not the AMR, unless p_j(a) is constant in j. The proof's limit matrix holds only for unstabilized weights. Verified by the reader's matrix algebra.
  - The AMR depends on the design (A_{−j} is marginalized). With time-varying confounders the potential outcome needs the nested form Y_i(a, A_{−j}(a)).
  - "Cov[Q_i, Q_j] = 0 if d_ij ≥ 2d" needs strict inequality. Counterexample: a path i–k–j with d = 1.
  - The ψ-dependence step has no interference assumption for L or the weights.
  - In Thm 2 the variance is truncated at the bandwidth, and the propensity-estimation term is omitted.

## Queue update 2026-12-05

User approved M35 (Wang & Jetsupphasuk), M36 (differences-in-neighbors, 2503.02271) and M37 (Pollmann, spatial treatments, arXiv 2011.00373 v3; same theorems as the July 2026 PDF on his site). Faridani & Leung (2609.08335) is waiting on its triage.

Pollmann triage (Sonnet reader):
- Thm 1(ii)–(iii) are exact unbiasedness results for the *infeasible* recentered estimator τ̃, not the feasible ratio τ̂. Thm 2 is a finite identification result. Both go through the `ExposureMapping.lean` HT layer, indexing (unit, location) pairs. About 250–350 lines.
- Thm 1(iv) gives an exact variance and a conservative bound. It is the larger job, about 400–700 lines.
- Gaps:
  - Assumption 6(iii) requires π̂ ≤ 1 − c, but Theorem 4's type-mean estimator gives π̂ = 1 for a treated singleton type (verified).
  - Thm 1(i) gives only τ̂ − τ̃ = o_p(1), while normality of τ̂ needs o_p(σ).
  - Thm 3 assumes, rather than proves, the CLT for the infeasible estimator.

Faridani & Leung (2609.08335) triage (Sonnet reader). Queued as M38.
- Conditional on the proto-sites, the Matérn II design is a finite product design over (mark ranking × coin flips). It reuses `RandomRanking.lean`.
- Exact finite results:
  - ρ_i = 1/N_i.
  - The pair-probability formula (Se2).
  - The θ̂* HT estimator is unbiased.
  - The exact conditional variance (s2e).
  - A finite bias bound, E|θ̂ − θ̂*| ≤ 2c(r − sup Δ)^{−γ}. The paper's eq. (Zbias) uses r^{−γ}; the radius should be r − sup Δ (verified).
  - The Rademacher / Paley–Zygmund core of the minimax bound. It is not a Le Cam two-point argument, and `LeungLowerBound.lean` is not a template.
- Variance estimator: only asymptotic conservativeness is proved, and the finite bias term B_n can be negative.
- Gaps:
  - Lemma lprod, cases |S| = 3 and 4: the cited one-neighbour bound doesn't cover several overlapping lenses (suspected; d = 1 configuration).
  - Lemma ldt(hbc) is too weak for the N_i = O(nβ^d) step unless nβ^d ≳ log n, which only Thm 3 assumes.
  - The Thm 2 construction satisfies Assumption 1 only if c ≥ 2^γ.

M39 queued: Ogburn, Sofrygin, Díaz & van der Laan, "Causal inference for social network data" (1705.08527, JASA 2024). Not triaged in advance. The prover reads it first and formalizes only the exact parts: g-formula identification, intervention identities, and any exact TMLE or dependency-graph variance identity. The TMLE asymptotics are out of scope.

Note: Causalean already formalizes Sävje–Aronow–Hudgens (2021) unknown interference (`Causalean/Experimentation/UnknownInterference/`: EATE, HT, Hájek, variance bound). M35 should build on it.

Lu, Shi & Ding, randomized saturation designs (2603.19573 v2), triaged by a Sonnet reader. Not queued.
- **Finite content.**
  - The saturation design, as a `mixDesign` over per-cluster saturation draws with Bernoulli units inside each cluster. Cross-cluster independence follows. About 100 lines.
  - HT unbiasedness and the exact variance for each (A, S, H) exposure cell, by applying Causalean directly.
  - E[n·se²] = Var when all π_ij > 0.
  - H ⊥ (A, S), which gives BIE(a) = Σ_s P(S=s | A=a)[Ȳ(a,s,1) − Ȳ(a,s,0)]. So BIE(a) is weighted by the policy's within-cluster saturation distribution.
  - The A&S misspecification identity applied to a wrong between-cluster mapping.
- **No finite conservativeness for contrasts.** The (se₁ + se₂)² contrast variance has no finite E V̂ ≥ Var (Jensen goes the wrong way); the paper proves only an asymptotic statement.
- **Gaps.**
  - The dependency range is understated. Assumption 4 says m = 1 ("units two or more steps apart are independent"). Units i and i′ in different clusters, with neighbours j and j′ in a third cluster k′, are dependent through k′'s saturation draw, at graph distance 3. So the Δ^{2m} constant is not justified; the conclusion probably survives. Checked by reasoning.
  - Theorem S writes V̄ as a product of variances, which is missing a square root (typo).
  - The abstract claims robustness to misspecification, but the exposure mapping is assumed correct.
  - Positivity fails for small clusters: the case π_ij = 0 is handled only in a Remark.

**Decision 2026-12-05 (scope):** include asymptotic results, not only finite ones. The earlier finite-only scope came from my agent prompts and the README's first line ("finite-sample results behind `clustersel`"); the user never asked for it. The library already proves dependency-graph CLTs (`Core/Probability/GrowingDegreeCLT.lean`, after Ross 2011 Thm 3.6; used by `LeungCLT.lean` and `JiangWangCLT.lean`). All provers M30–M40 now put asymptotics in a companion `*CLT.lean` file. Reword the README's first line when the new milestones are added.

**M41 backfill (asymptotics skipped by earlier milestones), started 2026-12-05.**
- **M41a.** Dyadic paper B (2505.20780): rates, the CLT, and the convergence in Thms 5–6. Aronow & Samii §7 asymptotics and Prop 3.1.
- **M41b.**
  - Jiang & Wang's CLT under Algorithm 2.
  - Ugander & Yin Thm 5.1 and the limits of the Thm 4.8 bound.
  - Ugander et al. §4.1 asymptotics.
  - Basse & Airoldi Table 2 limits and the O(1/N) rate.
  - Eku & Holtz: the vanishing gap between E[DIM] and E[τ̂_HT].

Wang, Samii, Chang & Aronow (2010.13599, the cross-sectional predecessor of M35) is folded into M35.

## Queue additions 2026-12-09

- **Lu, Shi, Fang, Zhang & Ding, "Design-based causal inference in bipartite experiments"**
  (arXiv 2501.09844, stat.ME, first posted 2025-01-16; arXiv shows an update dated 2026-12-10).
  Added at the user's request. **Formalized 2026-12-10 (JRN-631)** against v2, the latest version:
  `Papers/LuShiFangZhangDing/`, note `docs/notes/lu-proof-check.md`.
  - **What it is.** A design-based framework for bipartite experiments under a homogeneous
    Bernoulli design, using the sparsity of the treatment-outcome graph. It gives a consistent
    estimator of the total treatment effect, a CLT, and conservative variance estimation.
  - **Reuse.** Same setting as Harshaw et al. (2103.06392, JRN-630). Build on `Core/Model/Bipartite.lean` and PaperLib's
    dependency-graph CLT.
  - **Related work, separate.** CausalSmith's `EXP_BipartiteMinimaxDesign_Research` extends this
    paper's homogeneous analysis to heterogeneous Bernoulli designs. It does not formalize this paper.
  - **License.** CC BY-NC-SA 4.0. Not eligible for formal-papers, which needs CC BY or CC0.
  - **Before starting.** Triage it against the latest version, and start after Harshaw et al.
    lands so the two can share definitions.

## Status when the provers were stopped (2026-12-05, by request)

All twelve provers (M30, M32–M41b) were stopped; the user had stopped M31 earlier. The work is saved as WIP. It has **not been reviewed** against the papers, and `#print axioms` was not checked. None of the new modules is imported by `ClusterSel.lean`, so the default `lake build` is unaffected. No proof-check notes were written, M41a and M41b had started sub-agents. One finished (Aronow & Samii asymptotics, complete); four were stopped later, leaving the Basse & Airoldi, Eku & Holtz, Ugander and Ugander & Yin files below, which build. Their proof-check notes (aronow-samii, basse-airoldi, eku-holtz, ugander) were updated by those agents. Not started: M41a dyadic paper B, and M41b Jiang & Wang Algorithm 2 CLT. (Both done later: the Jiang & Wang CLT under Algorithm 2, conditional on the clustering, in `JiangWangAlgorithm2.lean`; dyadic paper B's rates and CLT on 2026-12-11, JRN-670, see `dyadic-proof-check.md` §8.)

| Module | Lines | Builds | Milestone |
|---|---|---|---|
| WeinsteinNevo | 1033 | yes | M30 (finite; asymptotics not started); 2026-12-09: reviewed against the paper (JRN-624), split into eight files (2,903 lines) with asymptotics, counterexamples to Thms 2–5 and witnesses; `#print axioms` standard; see `weinstein-nevo-proof-check.md` |
| Hoeffding | 450 | yes | M31: Hoeffding decomposition, Efron–Stein (paper-independent) |
| NeymanJackknife | 5792 | yes | M31 setup only until 2026-12-10, when it was proof-checked against v2 (JRN-649), split into 14 files with `Paper.lean`; see `park-wager-neyman-jackknife-proof-check.md` |
| FibreExpectation | 433 | yes | shared helper (conditional expectation over fibres); author not traced |
| LiWager, LiWagerCLT | 838, 538 | yes | M32; 2026-12-10: reviewed against v6 (JRN-654), split into eleven files in `Papers/LiWager/` with Theorem 4 for HT (variance limit as a hypothesis, via Park & Wager), Lemma 2 (HT), Proposition 5 corrected with counterexamples, Example 2 corrected, witnesses and `Paper.lean`; `#print axioms` standard; see `li-wager-proof-check.md` |
| ParkWager, ParkWagerCLT | 1053, 404 | yes | M33; 2026-12-10: reviewed against the paper (JRN-650), split into fifteen files in `Papers/ParkWager/` (3,077 lines) with Theorem 1 for HT (variance limit as a hypothesis), a witness and `Paper.lean`; `#print axioms` standard; see `park-wager-convergent-interference-proof-check.md` |
| SpilloverHeterogeneity, SpilloverHeterogeneityCLT | 1062, 617 | yes | M34 |
| WangJetsupphasuk, WangJetsupphasukSeq, WangJetsupphasukHAC | 832, 399, 295 | yes | M35; 2026-12-11: reviewed against the paper (JRN-668), with `Estimation.lean`, witnesses and `Paper.lean`; Wang, Samii, Chang & Aronow (2010.13599) added in `Papers/WangSamiiChangAronow/`; `#print axioms` standard; see `wang-jetsupphasuk-proof-check.md` and `wang-samii-chang-aronow-proof-check.md` |
| (none) | — | — | M36 differences-in-neighbors: only `tests/test_exact_differences_in_neighbors.py` |
| SpatialTreatment, Pollmann, PollmannVariance | 236, 760, 211 | yes | M37 |
| FaridaniLeung, FaridaniLeungVariance | 665, 310 | yes | M38; 2026-12-11: reviewed against the paper (JRN-666), split into seven files with `Paper.lean`, Lemma B.3 reproved for every `|S|`, Zbias counterexample and corrected bound, witnesses; `#print axioms` standard; see `faridani-leung-proof-check.md` |
| FaridaniLeungWitness | 249 | yes | M38; 2026-12-09: fixed for v4.36 (`noncomputable def zΔ`, dropped a `simp` that `ring_nf` made redundant); 2026-12-11: reviewed, now `Witness.lean` (JRN-666) |
| Ogburn | 1236 | yes | M39; 2026-12-09: fixed for v4.36 (port drift only: `Fin (n + 3)`'s ring instance is now scoped, `open Fin.CommRing`; simp and `rw` patterns changed); 2026-12-11: reviewed against v6 (JRN-667), split into eleven files with `Paper.lean`, Lemma 1 counterexample and corrected CLT, witnesses; `#print axioms` standard; see `ogburn-proof-check.md` |
| SaturationDesign | 571 | yes | M40; 2026-12-11: reviewed (matches the paper's Design Mechanism); the paper's results are in `Papers/LuShiDing/` (JRN-669), with the dependency range corrected from 2m to 2m + 1 and a saturation-design CLT witness; see `lu-shi-ding-proof-check.md` |
| AronowSamiiAsymptotic | 1393 | yes | M41a, Aronow & Samii: Prop 3.1 (SLLN), §7.1–7.2 asymptotics, linearized variance; finished, proof-check finding 7 |
| HajekGap | 575 | yes | M41b, Eku & Holtz: the gap between E[DIM] and E[τ̂_HT] |
| BasseAiroldiAsymptotic | 698 | yes | M41b, Basse & Airoldi limits |
| UganderAsymptotic | 1105 | yes | M41b, Ugander et al. §4.1 cycle asymptotics |
| UganderYinAsymptotic | 1141 | yes | M41b, Ugander & Yin Thm 5.1 and Thm 4.8 limits |

None of these files contains `sorry`. Python mirrors: `tests/test_exact_{differences_in_neighbors,neyman_jackknife,spillover_heterogeneity,weinstein_nevo}.py` (570 passed, 18 skipped); backfill tests `tests/test_exact_{aronow_samii_asymptotic,hajek_gap}.py` plus updated `test_exact_{basse_airoldi,ugander}.py` (170 passed).

Next (the two failing proofs were fixed 2026-12-09): review each module against its paper (and run `#print axioms`), write the proof-check notes, finish the unstarted parts, then add the modules to `ClusterSel.lean` and the README.

## Group 1 finished 2026-12-11

Every WIP module from the 2026-12-05 provers is now reviewed against its paper, with a `Paper.lean`, a proof-check note and exact Python checks. Each paper had an Opus prover and a separate Sonnet review pass, and each review's fixes were applied before the commit.

| Paper | Linear | Folder | Main finding |
|---|---|---|---|
| Faridani & Leung (2609.08335) | JRN-666 | `Papers/FaridaniLeung/` | Lemma B.3's proof fails for \|S\| = 3, 4 (lemma reproved); Lemma B.2 and eq. Norder fail in cases the theorems allow |
| Ogburn et al. (1705.08527) | JRN-667 | `Papers/Ogburn/` | Lemma 1 (the CLT) is false as stated; corrected with a variance floor; the radius-2 dependency claim fails under (A3b) |
| Wang & Jetsupphasuk (2106.15074) | JRN-668 | `Papers/WangJetsupphasuk/` | Prop 1 identifies the nested g-formula under cross-unit confounder feedback; Theorem 1's CLT awaits JRN-602 |
| Wang, Samii, Chang & Aronow (2010.13599) | JRN-668 | `Papers/WangSamiiChangAronow/` | Prop 2's CLT proved; only copy slips |
| Lu, Shi & Ding (2603.19573) | JRN-669 | `Papers/LuShiDing/` | Dependency range is 2m + 1, not 2m; conclusions survive with (Δ + 1)³ |
| Li & Miao, dyadic paper B (2505.20780) | JRN-670 | `Papers/LiMiao/` | Theorem 5 fails at the printed scale; Theorem 6's coverage claim is false (limit 0.386) |
| Wang, Bakhitov & Coey (2410.09267) | JRN-671 | `Papers/WangBakhitovCoey/` | Theorem 1 needs Σ w u ≠ 0 (only for signed weights); the product estimator is unbiased without sample splitting |

## Queue additions 2026-12-16

Added at the user's request, with Lu, Shi, Fang, Zhang & Ding (2501.09844). That paper is
already formalized (JRN-631, `Papers/LuShiFangZhangDing/`) against v2, still the latest
version on 2026-12-16, so nothing new was queued for it.

- **Kurennoy, "EARL: Exposure- and Allocation-Reweighted Linear Estimator for Bipartite
  Experiments with Partial Assignment"** (arXiv 2609.31022v1, stat.ME, posted 2026-09-25).
  Linear JRN-733.
  - **What it is.** The ERL estimator of Harshaw et al. extended to bipartite designs in which
    only some randomization units are assigned. Each outcome is weighted by its centred
    exposure among participating connections and by its number of participating connections,
    each inverse-weighted by its participation propensity. Results: unbiasedness, consistency,
    a CLT, two variance estimators, and minimal variance among linear estimators (5 theorems,
    1 proposition, 4 lemmas). Unbiasedness holds whatever the unassigned units receive, as
    long as their contribution to expected outcomes is additive.
  - **Reuse.** `Core/Model/Bipartite.lean`, `BipartiteERL.lean`, `BipartiteCAERL.lean` and
    `Papers/Harshaw/` (JRN-630). At full participation EARL should reduce to ERL.
  - **Source.** `~/data/experiment-lib/papers/2609.31022/src/main-arxiv.tex`; the proofs are in
    its appendix.
  - **License.** CC BY 4.0, so it is eligible for formal-papers.
- **Yu, Zhao & Liu, "Unbiased Treatment Effect Estimation under Network Interference via
  Neighborhood-Excluded Cross-Fitting"** (arXiv 2609.23284v1, stat.ME, posted 2026-09-20).
  Linear JRN-734.
  - **What it is.** Under interference, cross-fitting alone no longer keeps an HT-weighted
    adjusted estimator unbiased, because evaluation-fold assignments also move training-sample
    outcomes. Training samples that exclude each estimand's neighborhood restore the
    conditional independence needed for finite-sample unbiasedness. Then Wald inference for
    direct and indirect effects under Bernoulli designs and for the GATE under Bernoulli
    cluster randomization, and variance-optimal linear adjustment with a diverging covariate
    dimension (7 theorems, 1 corollary, 8 assumptions in the main text).
  - **Reuse.** `Core/Model/DirectIndirectBernoulli.lean` and `NeighborhoodInterference.lean`.
    PaperLib's `Statistics/Asymptotic/CrossFitSample.lean` covers i.i.d. cross-fitting only;
    check whether its fold machinery fits a design-based setting. Exact unbiasedness first.
  - **Source.** `~/data/experiment-lib/papers/2609.23284/src/main.tex`. The proofs are in a
    Supplementary Material that the arXiv source does not include (only `SM.aux`); get it
    before the proof check.
  - **License.** CC BY 4.0, so it is eligible for formal-papers.
- **Before starting either.** Triage against the latest arXiv version.

## Queue additions 2026-12-17

- **Lin & Crespo, "Variance reduction combining pre-experiment and in-experiment data"**
  (arXiv 2410.09027v2, stat.ME, posted 2026-03-21; accepted at CLeaR 2026). Linear JRN-742.
  - **What it is.** CUPAC followed by a second-stage linear adjustment on post-treatment
    covariates, selected by two-sample tests of mean equality across arms. The setting is
    i.i.d. sampling with Bernoulli(p) assignment. Results: the exact estimand
    `τ − γᵀΔ` (so the bias from a mean imbalance `Δ` is `−γᵀΔ`), Proposition 1
    (`γ̂ − γ = O_P(‖f̂ − f‖₂) + o_P(1)`), a CLT with a variance estimator, exact variance
    comparisons with difference-in-means and CUPAC under an additive model, and Propositions 2
    and 3 on screening with consistent tests.
  - **Reuse.** `Statistics/Regression/ControlVariate.lean` (CUPED on a finite design),
    `Papers/DengXuKohaviWalker/` and `Papers/DengHagarStevens/`, and PaperLib's
    control-variate, cross-fitting and i.i.d. CLT modules. Exact identities first; Propositions
    2 and 3 should need only finite unions of events.
  - **Source.** `~/data/experiment-lib/papers/2410.09027/src/main.tex`; the proofs are in its
    appendix.
  - **License.** CC BY 4.0, so it is eligible for formal-papers.
  - **Before starting.** Triage against the latest arXiv version.

- **Ting & Hung, "On the limits of regression adjustment"** (arXiv 2311.17858v1, 2023).
  Linear JRN-751.
  - **What it is.** A five-page note with one theorem. If `X` is the best covariate for
    regression adjustment and `corr(X, Y_post) ≤ corr(X, Y_pre)`, then
    `(1 − τ²)/(1 − ρ²) ≥ 1/(1 + ρ)`. So feature engineering can cut variance by at most a further
    50% beyond basic CUPED.
  - **Suspected gaps, not yet verified.** The step `τ² ≤ στ` needs `τ ≥ 0`, the Lagrange
    condition needs `|σ| < 1`, and the bound needs `ρ < 1`. Reading "best covariate" as
    maximizing the correlation over the span of `X` and `Y_pre` gives `ρ = στ` directly.
  - **Reuse.** `Statistics/Regression/ControlVariate.lean`. The theorem is a finite
    statement about a 3×3 correlation matrix, so it should formalize fully.
  - **Source.** `~/data/experiment-lib/papers/2311.17858/src/code-5pp.tex`.
  - **License.** CC BY 4.0, so it is eligible for formal-papers.

- **Najmi & Keselman, "Optimal variance reduction in randomized experiments"** (arXiv
  2608.23615v1, August 2026; Zotero 28MZCUG2). Linear JRN-752.
  - **What it is.** Covariate adjustment with arbitrary ML models, in the style of double ML.
    Lemma 1 is the optimal adjustment `f* = (1 − η)E[Y₁ | X] + ηE[Y₀ | X]`, minimizing
    `Var(Y₁ − f)/w₁ + Var(Y₀ − f)/w₀`. Theorems 2 and 4, Lemma 3, and Corollary 1 are calculus
    rules for the paper's delta-method variance `VarDM`. Theorem 5 gives the adjusted estimator
    for a differentiable metric `f(μ₁, μ₀)`, and Theorem 6 shows its optimum is invariant
    under a reparameterization `t`.
  - **Reuse.** Lemma 1 is an exact L² projection (`condExp`, PaperLib's control-variate
    modules). Theorems 2–6 hinge on how `VarDM` is defined in Section 4.1. Settle that first,
    including whether the condition `h′(θ) ≠ 0` is needed.
  - **Source.** `~/data/experiment-lib/papers/2608.23615/src/main.tex`.
  - **License.** arXiv non-exclusive licence, so it is not eligible for formal-papers.
