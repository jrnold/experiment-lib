

## Queue additions 2026-12-17: CODE@MIT 2026

Every paper in the 2026 Conference on Digital Experimentation at MIT program (119 papers, from the
vault note and its Zotero collection) was checked for numbered results with proofs. 23 new papers
qualify and are listed below, best fit first. Each has its own Linear issue. Counts and statements
come from reading the arXiv HTML, often truncated before the appendices, so every suspected gap is
unverified, and each paper needs a full triage against its latest version before it is started.

Not queued:
- **Already in the library or the queue:** Park & Wager's Neyman jackknife
  (`Papers/NeymanJackknife`) and Najmi & Keselman (JRN-752).
- **Unnumbered proof sketches only:** CAQ (Lu & Oh, arXiv 2610.30019).
- **Results without proofs:** arXiv 2611.00326 and 2610.10223.
- **Unread, worth a second look:** Pashley's factorial noncompliance talk (perhaps a new version of
  Blackwell & Pashley, arXiv 2407.12114); van Loon & Kanopka (SocArXiv, under another title); and
  Lee, Letham & Bakshy (SSRN 7813342, which refused the download).
- **About 60 talks:** no public paper was found, and the web-search budget ran out partway, so "not
  found" is weak evidence. The rest are empirical or methods papers.

Per-paper results: `~/data/experiment-lib/reviews/code-2026/`.

### Good fit

- **Molitor, "Anytime-valid optimal policy identification"** (arXiv 2606.17515v1; Zotero RXN9BGPN).
  Linear JRN-762.
  - **What it is.** Anytime-valid identification of the optimal policy in a finite class from logged
    contextual-bandit data. Theorem 1: `P(Π* ⊆ S_t for all t) ≥ 1 − α`, given per-policy
    time-uniform confidence sequences at level `α/m` (Proposition 1, cited from Waudby-Smith et al.
    2024). Theorem 2: under a unique optimum, the stopping time is finite and `S_τ = {π*}` with
    probability at least `1 − α`, with rate `O((log m + log log(1/Δ))/Δ²)`. Lemma 1 is a
    deterministic inequality.
  - **Fit.** Four results, 15 pages. Theorem 1 is a union bound once the confidence-sequence
    coverage is a hypothesis (no stronger than the cited source). How the variance condition gives
    the Theorem 2 rate was not seen.
  - **Reuse.** `Statistics/Sequential/` (`AlwaysValid.lean`), PaperLib confidence sequences and
    Ville.
  - **Source.** https://arxiv.org/abs/2606.17515v1. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Soumalias, Mudd & Zaidi, "Incentive alignment in online experimentation"** (arXiv 2610.05922v2;
  Zotero SJCCR9GA). Linear JRN-763.
  - **What it is.** Experimenters with Gaussian estimates `N(μᵢ, σᵢ²/bᵢ)` launch by a z-test at
    level `α` under a budget. Theorem 1: misaligned incentives can drive platform value to at most 0
    while the optimum is arbitrarily large. Theorem 2: sample splitting equalizes expected rewards.
    Theorem 3: splitting keeps at least `(1 − γ)` of the optimum when `c_α ≤ 2`. Theorem 4:
    shrinkage aligns signs. Theorem 5: shrinkage keeps about 0.1772 of the optimum at `α = 0.05`.
  - **Fit.** Five theorems, all exact and finite-sample, with Gaussian CDF algebra. Theorem 5's
    constant is numerical, so it needs interval bounds on `Φ`.
  - **Reuse.** Gaussian CDF bounds in Mathlib and PaperLib; `Statistics/Testing/`.
  - **Source.** https://arxiv.org/abs/2610.05922v2. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Douglas, Persson & Provost, "Logging policy design for off-policy evaluation"** (arXiv
  2605.15108v2; Zotero MQR75C46). Linear JRN-764.
  - **What it is.** Ten results (Propositions 1–6, Corollaries 1–4) on choosing the logging policy
    to minimize the MSE of IPW off-policy evaluation in a contextual bandit with Bernoulli rewards.
    Proposition 5: with known target policy `π_t` and mean rewards `μ`, the optimal logging policy
    is `π_l*(a | x) ∝ π_t(a | x)·√μ(a, x)`, a Neyman-style allocation.
  - **Fit.** Finite-sample: the IPW variance plus Cauchy–Schwarz. Suspected gap, not verified: the
    full-support condition when `μ(a, x) = 0`. The proofs are in an online appendix; check it is in
    the arXiv source.
  - **Reuse.** IPW and Horvitz–Thompson variance in `Statistics/DesignBased/`; Neyman allocation.
  - **Source.** https://arxiv.org/abs/2605.15108v2. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Yamin, "When and how to pilot: design rules for two-wave experiments"** (arXiv 2607.16982v2;
  Zotero 8ZCJ7EB9). Linear JRN-765.
  - **What it is.** About 16 results on using a pilot wave to choose the second wave's allocation:
    - Proposition 3.1: the minimax risk is 1, attained by balance.
    - Proposition 3.2: feasible Neyman allocation has infinite worst-case risk for every finite
      pilot.
    - Proposition 3.3: the minimax regret is at most 1/4.
    - Proposition 4.1: a closed-form conditional minimax-regret rule.
    - Lemma 4.1: a Maurer–Pontil variance rectangle.
    - Theorem 4.1: a finite-sample regret certificate.
    - Theorems 4.2 and 4.3: rates.
  - **Fit.** The exact part, Propositions 3.1–4.1 and Theorem 4.1, is optimization over variance
    pairs. Lemma 4.1 needs an empirical-Bernstein bound; check PaperLib. The proofs of Propositions
    5.1–5.2 and Appendix F were not seen.
  - **Reuse.** Neyman allocation and difference-in-means variance in `Statistics/DesignBased/`.
  - **Source.** https://arxiv.org/abs/2607.16982v2. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Cytrynbaum & Sävje, "Coupling designs for randomized experiments with complex treatments"**
  (arXiv 2604.09858v2; Zotero 5JQC4Z4M). Linear JRN-766.
  - **What it is.** About 28 results on coupled (negatively dependent) treatment assignment.
    - Exact: Proposition 4.2 (dispersion equals `−(k − 1)` times the pairwise correlation) and
      Theorem 4.4 (the variance ratio against i.i.d. is `1 − Dispersion × MatchQuality`). Also
      Theorem 5.3 (the eigenspace form), Corollaries 4.6, 5.4, 5.7 and 5.9, Theorems 6.2–6.7, and
      the antithetic-variate and stratification special cases.
    - Asymptotic: Section 7 has a CLT.
  - **Fit.** The exact part is variance and spectral identities over a finite assignment space. The
    Gaussian-copula and Hermite results are harder. Some proofs are in a supplement not yet seen.
  - **Reuse.** `Statistics/DesignBased/` variance identities; finite-population CLT for Section 7.
  - **Source.** https://arxiv.org/abs/2604.09858v2. **License.** CC BY-NC-ND 4.0, so it is not
    eligible for formal-papers.

- **Wang, "Experimental design for matching"** (arXiv 2601.21036v1; Zotero CUS6JIIE). Linear
  JRN-767.
  - **What it is.** A design-based comparison of two matching plans on a finite population.
    - Propositions 4.3 and 4.4: the disagreement set splits uniquely into alternating paths and even
      cycles.
    - Lemma 4.6: under the Alternating Path design, each edge is included with probability
      `p/(p + 1)`.
    - Proposition 4.7: HT is unbiased.
    - Theorem 5.2: the path variance `(1/p)ΣYⱼ² + 2Σ_{j<q} p^{q−j−1}YⱼY_q`.
    - Theorem 5.4: the worst-case variance.
    - Corollary 5.5: the minimax `p` tends to `√2 − 1`.
    - Theorem 6.1: a CLT.
  - **Fit.** About 11 results, mostly exact. Suspected gaps, not verified:
    - several proofs are only sketched;
    - Theorem 5.4 is singular at `p = 1` but tabulated there;
    - Corollary 5.5 has no argument that the minimizers converge.
  - **Reuse.** `Statistics/DesignBased/` (`Designs.lean`, `Variance.lean`).
  - **Source.** https://arxiv.org/abs/2601.21036v1. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Schultzberg, "When can you ship on evals alone? Trial-level surrogacy"** (arXiv 2610.10142v1;
  Zotero E83VBV7C). Linear JRN-772.
  - **What it is.** Twelve results on using offline evaluations as trial-level surrogates.
    - Proposition 1: unit-level (Prentice) and trial-level surrogacy are independent.
    - Proposition 2: the naive squared correlation is attenuated by two reliability ratios.
    - Theorem 3: the moment-corrected covariance is unbiased.
    - Theorem 4: the ship/kill gate keeps the conditional sign risk at most `α`.
    - Proposition A.4: balanced judge error scales effects by `Se + Sp − 1`.
    - Theorem A.6: arm-dependent judge error can reverse signs.
    - Proposition A.7: pooling manufactures surrogacy.
  - **Fit.** The exact subset is mostly bivariate-normal algebra; the asymptotic parts need Slutsky
    and the delta method. The proofs (Appendix B) have not been read.
  - **Reuse.** `Statistics/Regression/` (errors in variables); Gaussian algebra.
  - **Source.** https://arxiv.org/abs/2610.10142v1. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Persson, Schultzberg & Ankargren, "Statistical foundations of LLM-based A/B testing: a surrogacy
  framework"** (arXiv 2606.17165v3; Zotero 8SWWHKZH). Linear JRN-774.
  - **What it is.** Five results with short proofs.
    - Theorem 3.1: under surrogacy and comparability, the human ATE equals the difference in mean
      calibrated LLM outcomes.
    - Proposition 3.2: averaged draws converge to the latent mean.
    - Proposition 3.3: averaging preserves identification.
    - Proposition 3.4: OLS calibration with a noisy surrogate attenuates by a reliability ratio.
    - Proposition 3.5: the gap between arm contrasts is at most twice the outcome bound times the
      summed total-variation distances.
  - **Fit.** Theorem 3.1 and Propositions 3.4–3.5 are exact. A witness must show surrogacy and
    comparability can hold together. The last 20% of the paper was not read.
  - **Reuse.** Conditional expectation and total-variation bounds in Mathlib; overlaps the
    Schultzberg trial-level surrogacy paper above.
  - **Source.** https://arxiv.org/abs/2606.17165v3. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Chae, Nwankwo, Qin & Zhou, "Optimal expert annotation for evaluating sequential decision
  policies from text records"** (arXiv 2609.26707v2; Zotero BWTPDCE6). Linear JRN-777.
  - **What it is.** About 14 results on choosing which records to annotate for sequential off-policy
    evaluation.
    - Proposition 1: the oracle sequential doubly robust estimator is unbiased.
    - Proposition 2: a variance decomposition with inverse cumulative annotation probabilities.
    - Theorem 1: the `T = 2` optimum is a square-root (Neyman-like) rule.
    - Theorem 3: a backward-recursion allocation for general `T`.
    - Theorems 2 and 4: asymptotic normality.
  - **Fit.** The finite-sample core (Propositions 1–2, Theorems 1 and 3) is IPW algebra plus a
    Lagrangian optimization. The cross-fitting CLTs are out of reach without martingale CLT tools.
    Lemmas 1–3 had no visible proof.
  - **Reuse.** Horvitz–Thompson and IPW in `Statistics/DesignBased/`; the companion paper below.
  - **Source.** https://arxiv.org/abs/2609.26707v2. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Nwankwo, Goldkind & Zhou, "Optimal causal annotations: an application to casenotes in social
  services"** (arXiv 2502.10605v4; Zotero 8E8QHTVQ). Linear JRN-778.
  - **What it is.** At least five results. Theorem 4.2: the optimal annotation probability is
    `π*(z, x) ∝ σ_z(x)/e_z(x)`, scaled to the budget and clipped where infeasible. Corollary 5.2 is
    exact. Theorem 5.1 says the two-batch cross-fitted AIPW estimator is asymptotically normal with
    the minimum variance.
  - **Fit.** Theorem 4.2 and Corollary 5.2 are a population-level optimization, a good fit. Theorem
    5.1 needs a cross-fitting CLT. Suspected gaps, not verified: the clipping case, and the weak
    cross-batch dependence condition.
  - **Reuse.** Neyman-style allocation; AIPW in `Statistics/DesignBased/`; the companion paper
    above.
  - **Source.** https://arxiv.org/abs/2502.10605v4. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Borusyak, Hull & Munro, "Robust signal maximization in spillover experiments"** (arXiv
  2607.18601v4; Zotero UTKWDXZN). Linear JRN-779.
  - **What it is.** About 48 numbered results; a plenary talk. Theorem 1: for a fixed design under a
    linear exposure model, the minimax recentered instrument is `z* ∝ (S†)^{1/(p+1)} x̃`, with
    worst-case approximate variance `N^{1/p} σ² tr(S^{p/(p+1)})^{(p+1)/p}` over an `ℓp`-ball.
    Propositions 1–3 and Corollaries 1–2 are exact optimality results. Theorem 2 is a CLT under
    Gaussian rounding.
  - **Fit.** Theorem 1 is finite-dimensional convex minimax with pseudoinverses: a good fit, but
    long. Start with the main-text exact results. Suspected gaps, not verified: whether "approximate
    variance" is defined or derived, and the `p = ∞` case (Proposition A5).
  - **Reuse.** Matrix analysis in Mathlib (pseudoinverse, matrix powers); exposure mappings in
    `Statistics/DesignBased/`.
  - **Source.** https://arxiv.org/abs/2607.18601v4. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Lee, Sundberg, Welle et al., "Learning treatment effects during resource allocation via
  priority-queue randomization"** (arXiv 2605.25169v1; Zotero R5D3XNEF). Linear JRN-780.
  - **What it is.** Eleven results. Theorem 1 is identification under exogenous arrivals. Lemma 1 is
    IV validity. Theorem 2 says `β_IV` is a weighted average of LATEs. These three are exact.
    Theorems 3–8 are asymptotic, including Theorem 5: the doubly robust estimator attains the i.i.d.
    efficiency bound.
  - **Fit.** Do Theorem 1, Lemma 1 and Theorem 2 first. The queue asymptotics need an LLN for the
    queue plus DML CLTs. Suspected gap, not verified: the exclusion restriction through "stationary
    outcomes" in Lemma 1.
  - **Reuse.** IV and LATE results (LeanEconometrics, `Statistics/`); design-based identification.
  - **Source.** https://arxiv.org/abs/2605.25169v1. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

### Moderate fit

- **Lin, Ham & Bojinov, "Benefits and costs of adaptive sampling"** (arXiv 2604.24652v2; Zotero
  GK5GN9MQ). Linear JRN-781.
  - **What it is.** At least nine results.
    - Lemma 3.1 splits the post-pilot MSE of a pilot-centered IPW estimator.
    - Theorem 3.1: the MSE gap against uniform allocation is a variance-gap term minus allocation
      and interaction costs.
    - Proposition 1: a Gamma-function inequality under Gaussian rewards.
    - Corollary 3.1: `3K < N₁ ≤ N` suffices.
    - Lemma 4.1 and Theorems 4.1–4.3: `N^{−1/3}` rates for three policies.
  - **Fit.** The first half is exact algebra on a two-stage HT-type estimator. Proposition 1 needs
    chi-square moments. In Theorems 4.1–4.3, taking the regret-controlled algorithm as a hypothesis
    risks an assumed crux.
  - **Reuse.** `Papers/HamBojinovLindon`, `Papers/BojinovSimchiLeviZhao`; IPW variance in
    `Statistics/`.
  - **Source.** https://arxiv.org/abs/2604.24652v2. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Hu, "Spectral design of random-duration switchbacks"** (arXiv 2609.13698v1; Zotero WXTT5B2H).
  Linear JRN-782.
  - **What it is.** Seven results. Theorem 2 is an exact frequency-domain formula for the MSE of the
    Horvitz–Thompson estimator under i.i.d. random run durations, with the bound
    `(B² m/T) sup_x max{f_X, f_H}`. Corollary 4: a regular switchback with block length `m` has
    worst-case MSE at most `16B² m/T`, and this is sharp. Proposition 5 gives the asymptotic
    worst-case constant.
  - **Fit.** The exact MSE is a finite variance computation. The spectral form needs Fourier
    analysis (Plancherel) on renewal processes, and sharpness needs limits. Corollary 4 is a good
    first target.
  - **Reuse.** Switchback papers already in the library (Bojinov et al.); `Statistics/DesignBased/`.
  - **Source.** https://arxiv.org/abs/2609.13698v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Koch, Chou, Bibaut, Kallus et al., "Policy learning with weak signals"** (arXiv 2610.10167v1;
  Zotero AAZJBAFI). Linear JRN-783.
  - **What it is.** At least eight results in a Gaussian sequence model with `K` tasks.
    - Theorem 1: no rule uniformly recovers the oracle policy; the minimax regret constant is
      `max_t t·Φ(−t/σ̄)`.
    - Theorem 2: the value error is of order `(log log K / log K)²`.
    - Theorem 3: a linear-smoother regret bound giving `K^{−β/(2β+d)}`.
    - Theorem 4: a matching lower bound via a weighted Assouad lemma (Lemma 1).
  - **Fit.** Theorems 1 and 3 are tractable. The Assouad bounds are harder. Suspected gaps, not
    verified: the unspecified constant `C`, and "sufficiently large K".
  - **Reuse.** Gaussian tail bounds; minimax lower bounds (search upstream for Assouad).
  - **Source.** https://arxiv.org/abs/2610.10167v1. **License.** CC BY-SA 4.0, so it is not eligible
    for formal-papers.

- **Kuriksha & Hung, "Network experiments with edge treatments and node outcomes"** (arXiv
  2610.07363v1; Zotero KM6SNPXM). Linear JRN-784.
  - **What it is.** Nine results. Lemma 1 is exact. Theorem 2: the Wald estimator, with node
    assignment as the instrument, is consistent for the global average treatment effect even with
    misspecified edge weights. Theorem 4 gives asymptotic normality by Stein's method, and Corollary
    1 conservative intervals.
  - **Fit.** Lemma 1 and the algebra of Theorems 1–2 are feasible. Theorem 4 needs a Stein's-method
    CLT for dependency graphs; check upstream. Suspected gap, not verified: whether assumptions
    A1–A11 can hold together for every `n`.
  - **Reuse.** Exposure mappings and dependency-graph CLTs in `Statistics/DesignBased/`; IV and Wald
    algebra.
  - **Source.** https://arxiv.org/abs/2610.07363v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Rashid & Yoganarasimhan, "Adaptive ad load design for sponsored search markets"** (arXiv
  2607.14418v1; Zotero 78EAIBT9). Linear JRN-785.
  - **What it is.** Six results. Theorem E.1 is a finite-time, high-probability dynamic-regret bound
    for the e-LAAL algorithm under assumptions E1–E4 (bounded rewards, independent cohorts, bounded
    mean-zero noise, conditional cohort invariance). Corollary E.2 gives `Õ(T^{3/4}(KV)^{1/4})`.
  - **Fit.** The target is the abstract lemma chain, not the algorithm. Suspected gaps, not
    verified: the Azuma and union-bound constants, the variation-budget step, and the `ε*`
    optimization in Corollary E.2.
  - **Reuse.** Azuma–Hoeffding in PaperLib; bandit regret.
  - **Source.** https://arxiv.org/abs/2607.14418v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Zeng, Adjaho, Bucarey, Qin, Zhang, Hoban, Johari & Wager, "Sequentially rerandomized switchback
  experiments"** (arXiv 2604.02489v1; Zotero VWUA4842). Linear JRN-786.
  - **What it is.** Rerandomization in each period to balance prognostic variables, with a blocked
    variant for first-order carryover. Theorems 1 and 2: the standardized estimators are
    asymptotically `N(0, 1)` under Lindeberg and stable-variance conditions. The sharp-null
    randomization test is exact but unnumbered.
  - **Fit.** Only two numbered theorems, both martingale-CLT type, with proofs in a supplement.
    Suspected gap, not verified: draws depend on past outcomes, so the stable-variance condition may
    be hard to witness.
  - **Reuse.** PaperLib martingale CLT; the switchback papers in the library.
  - **Source.** https://arxiv.org/abs/2604.02489v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Johari & Murthy, "One-sided randomization in two-sided platform experiments: which side should
  be randomized?"** (arXiv 2611.16406v2; Zotero FM9MKMS9). Linear JRN-787.
  - **What it is.** About ten results in a first-come-first-served booking market with logit
    preferences. The headline: randomizing the short side has bias `o(s_n)`, against `Θ(s_n)` for
    the long side, with variance no worse in order. Lemma A.1 is exact; Propositions 3.2 and 3.4 are
    non-asymptotic bounds.
  - **Fit.** The finite lemmas are feasible. The asymptotics need a model of the booking process
    plus concentration, and the variance result is the hardest.
  - **Reuse.** Two-sided marketplace papers in the library; concentration in PaperLib.
  - **Source.** https://arxiv.org/abs/2611.16406v2. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

### Poor fit

- **Whitehouse, Brunskill, Syrgkanis et al., "Inference on the value of policy improvement in
  adaptive experiments"** (arXiv 2610.15789v1; Zotero UQ6IHBGA). Linear JRN-788.
  - **What it is.** At least five results in 97 pages. Theorem 4.1: the studentized sequential
    estimator of the value of policy improvement is asymptotically normal under adaptively collected
    data, with propensities decaying like `t^{−α}` with `α < 1`, and finite disagreement VC
    dimension. Theorem 5.1 bounds the regret.
  - **Fit.** Needs a martingale CLT, VC chaining and Borel–Cantelli. Corollary 4.3's proof is
    "exactly analogous" and not written.
  - **Reuse.** PaperLib martingale CLT; empirical processes (check upstream).
  - **Source.** https://arxiv.org/abs/2610.15789v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Lan, Kallus & Chou, "Treatment effect modification by latent classes"** (arXiv 2610.10851v1;
  Zotero J6XTXMME). Linear JRN-789.
  - **What it is.** Theorem 4.1: with an externally fitted HMM, the fitting error adds no
    first-order term, and the corrected estimator is asymptotically normal with a sandwich variance.
    Proposition A.1: hard and soft posterior-weighted contrasts converge to convex mixtures of state
    effects.
  - **Fit.** All asymptotic, with HMM regularity and `O_p` remainders. Proposition A.1 is the most
    formalizable. Only the first 60% was read.
  - **Reuse.** Double ML and Neyman orthogonality (check upstream).
  - **Source.** https://arxiv.org/abs/2610.10851v1. **License.** CC BY 4.0, so it is eligible for
    formal-papers.

- **Wen, Chen, Sun & Zhang, "Policy-aware design of large-scale factorial experiments"** (arXiv
  2604.08804v1; Zotero IVRAJIVS). Linear JRN-790.
  - **What it is.** Two-stage tensor completion plus sequential halving for factorial experiments.
    Lemma 3.1: eliminating factor levels does not raise the multilinear rank. Theorem 4.2 is a
    gap-independent simple-regret bound, and Theorem 4.3 a gap-dependent tail bound.
  - **Fit.** Theorem 4.2 rests on a cited tensor-completion guarantee (Proposition 6.1), which would
    enter as a hypothesis. Tensor and Riemannian machinery is probably absent upstream. Lemmas 3.1,
    7.4 and 7.7 are elementary.
  - **Reuse.** Sequential halving (bandits); little else upstream.
  - **Source.** https://arxiv.org/abs/2604.08804v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.

- **Zhang & van der Laan, "Longitudinal adaptive experimental design for learning multiple target
  estimands with semiparametric efficient inference"** (arXiv 2607.29421v1; Zotero J327XE42). Linear
  JRN-791.
  - **What it is.** Oracle design by backward recursion, and an adaptive-design-likelihood
    longitudinal TMLE. Theorem 3 is an exact decomposition. Theorems 1, 2, 4 and 5 are asymptotic
    and partly cited (Theorem 2's proof is in another paper, and Lemma 1 is cited).
  - **Fit.** Realistic targets are the Theorem 3 identity, and Theorem 4 given a martingale CLT.
    Deprioritize.
  - **Reuse.** PaperLib martingale CLT.
  - **Source.** https://arxiv.org/abs/2607.29421v1. **License.** arXiv non-exclusive licence, so it
    is not eligible for formal-papers.
