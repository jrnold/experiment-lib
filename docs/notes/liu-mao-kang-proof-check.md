# Proof check: Liu, Mao & Kang, "Trustworthy Online Marketplace Experimentation with Budget-split Design" (arXiv:2012.08724)

Lean: `ExperimentLib/Papers/LiuMaoKang/` (namespace `ExperimentLib.LiuMaoKang`):
`Design.lean` (the results), `Witness.lean` (non-vacuity), `Paper.lean` (the index). Built by the
`ExperimentLib.Papers.LiuMaoKang.+` glob. Sorry-free; the aliases in `Paper.lean` use only
`propext`, `Classical.choice` and `Quot.sound`. No Python mirror: the source had none, and the
results are identities over finite averages checked by the witnesses.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/` Lake package
(`PriorWork/LiuMaoKang.lean`, `PriorWork/Witness/LiuMaoKang.lean`, written 2026-12-11), with only
namespaces and imports changed. Statements are unchanged.

Source: arXiv v1 (16 Dec 2020, the only version); LaTeX in
`~/data/experiment-lib/papers/2012.08724/src/`. Licence: arXiv non-exclusive
distribution license 1.0 (`formalPapers := .ineligible`). Definitions, assumptions, examples and
theorems have separate counters: Definition 1, Assumption 1, Examples 1 and 2, Definition 2,
Assumptions 2 and 3, Theorem 1.

Read from: LaTeX source (arXiv 2012.08724v1, `budget_split_arxiv.tex`)

The record does not show how the paper was read when the Lean was written (2026-12-11, in the
budget-splitting project): the LaTeX in `~/data/experiment-lib/papers/2012.08724/` was
downloaded on 2026-12-13, when the formalization moved here. On 2026-12-14 every finding below
and every statement in the outline was checked against `budget_split_arxiv.tex`.

## Summary

Theorem 1 is true and holds more generally than printed: the budget-split estimator is unbiased
for any bucket size `0 < N₁ < N` and any treatment probability `p`, not only for equal buckets and
`p = 1/2`. Example 2 has a slip in display (2.5). No result is false.

Findings:

1. **Theorem 1's conditions are unnecessary (remark; Lean).** Each bucket's scaled sum is unbiased
   for its arm's total on its own (Assumption 3 at that bucket's size; the complement of a
   uniform `N₁`-subset is a uniform `(N − N₁)`-subset), so the mean is `p τ + (1 − p) τ = τ` for
   every real `p` (`expBS_eq_tau`). The equal split only lets Assumption 3 be used at one size.
2. **Display (2.5) miscounts control members' treated neighbours (minor; Lean).** It writes
   `|W₋ᵢ| = N₁ − 1` for control members too; a control member sees `N₁` treated others. The
   corrected bias formula is `expNaive_sub_tauC`.
3. **Chain (2.4) has a redundant link (remark; Lean).** Only `Y_i(1, N − 1) ≤ Y_i(1, N₁ − 1)` and
   `Y_i(0, N₁) ≤ Y_i(0, 0)` matter, weakly, with one strict for some member
   (`tauC_lt_expNaive`). The middle link `Y_i(0, 0) < Y_i(1, N − 1)` plays no role in the sign.
4. **Definition 1 prints unnormalized weights (nit; by hand).** It sets `η(W) = 1` for every
   `W` with `Σ Wᵢ = N₁` and 0 otherwise, which sums to `C(N, N₁)` and so is a probability
   distribution only when `N₁ = N`. The intended law is uniform, `1/C(N, N₁)`, and no later result
   uses the printed value. `avgSub` is the uniform average.

## Paper outline

Reconstructed from the LaTeX after the Lean was written (this template postdates the
formalization), so it is not the frozen pre-Lean outline the guide asks for.

```yaml
estimand: |
  \tau_j(\bB) = \sum_{i\in I_j} [Y_{ij}(\bm{1};\bB) - Y_{ij}(\bm{0};\bB)] (Eq. (2.2)), the
  campaign-j term of the total delivered value; its revenue analogue \tau^*_j(\bB) uses Y^*_{ij}
settings:
  fixed-outcomes:
    random: "nothing: a claim about fixed potential outcomes"
    fixed: "the revenue potential outcomes Y^*_{i1}(\\bm{1}; 100) and Y^*_{i1}(\\bm{0}; 100)"
    law: "none"
    results: ["Eq. (2.1)", "Example 1"]
  member-crd:
    random: "the member treatment vector W only"
    fixed: "the potential outcomes Y_{ij}(W; B), the budgets, and N_1"
    law: "member-level completely randomized design (Definition 1): W uniform on {W : sum W_i = N_1}"
    results: ["Definition 1", "Assumption 1", "Eq. (2.3)", "Example 2"]
  budget-split:
    random: "the bucket split d and the bucket-1 treatment indicator tilde W_1"
    fixed: "the full-market outcomes Y_{ij}(1; B), Y_{ij}(0; B) and the restricted-campaign outcomes"
    law: "d a uniform split with N^{(1)} members in bucket 1; tilde W_1 ~ Bernoulli(p), independent of d; tilde W_0 = 1 - tilde W_1"
    results: ["Definition 2", "Assumption 2", "Assumption 3", "Eq. (3.4)", "Theorem 1"]
results:
  - label: "Definition 1"
    kind: definition
    source: own
    statement: |
      [Member-level completely randomized design] A member-level completely randomized design is
      a probability distribution $\eta$ on $\{0,1\}^N$ such that for some $1\leq N_1\leq N$,
      $\eta(\bW) = 1$ if $\sum^N_{i=1} W_i = N_1$ and $\eta(\bW) = 0$ otherwise.
    inherits: []
    depends_on: []
    readings:
      - choice: "the weight of each W with sum N_1; as printed it is 1, which is a probability distribution only when N_1 = N"
        reading: "eta(W) = 1 / binom(N, N_1) on {W : sum W_i = N_1}, the uniform law"
        evidence: "the definition calls eta a probability distribution and a completely randomized design; the printed 1 is a missing normalization"
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      [No interference under unlimited budget] If $B_j = \infty$ for each $j\in[M]$, we have
      $Y_{ij}(\bW; \bm{\infty}) = Y_{ij}(W_i; \bm{\infty})$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (2.1)"
    kind: assumption
    source: own
    statement: |
      Therefore, we have for each $j$,
      \begin{aligned}
      0 \leq Y^*_{ij}(\bW;\bB) & \leq Y_{ij}(\bW;\bB) \\
      \sum\limits_{i\in I_j} Y^*_{ij}(\bW;\bB) &\leq B_j.
      \end{aligned}
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (2.3)"
    kind: definition
    source: own
    statement: |
      \hat\tau_j(\bm{\infty}) = \sum\limits_{i\in I_j} \frac{W_i\cdot Y_{ij}(\bW; \bm{\infty})}{N_1/N}
      - \sum\limits_{i\in I_j} \frac{(1-W_i)\cdot Y_{ij}(\bW; \bm{\infty})}{N_0/N},
      where $N_1 = \sum^{N}_{i=1}w_i$, $N_0 = N - N_1$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the estimator with a finite budget B, which Example 2 calls hat tau_j(B) without displaying it"
        reading: "(2.3) with Y_{ij}(W; B) in place of Y_{ij}(W; infinity)"
        evidence: "Section 2.2 says the naive estimator for tau_j(B) is the one 'as in (2.3)'"
  - label: "Example 1"
    kind: result
    source: own
    statement: |
      [Full budget utilization] Imagine an OAM that has a single buyer with a \$100 budget,
      willing to purchase the sellers attention at \$20 per impression; and many sellers each
      with a different propensity to pay attention to the buyers ads. [...] If the buyer already
      manages to spend the \$100 budget under sub par seller ranking
      ($\sum _{i\in[N]}Y_{i1}^*(\bm{0}; 100) = 100$), then improving seller ranking cannot
      further increase the buyer spending because there simply is no untapped budget (by
      definition, $\sum _{i\in[N]}Y_{i1}^*(\bm{1}; 100) \leq 100$ and $\tau^*_1(100) \leq 0$).
      On the other hand, had we run a member-level completely randomized experiment, with
      sellers in treatment being ranked by a better algorithm, we would have observed a
      positive treatment effect of the improved algorithm from the plug-in estimator.
    inherits: []
    depends_on: ["Eq. (2.1)"]
    readings:
      - choice: "which part is a mathematical claim"
        reading: "the claim is tau^*_1(100) <= 0 given sum_i Y^*_{i1}(0; 100) = 100 and sum_i Y^*_{i1}(1; 100) <= 100"
        evidence: "the last sentence (a positive naive estimate) is asserted about a hypothetical run with no outcomes given, so it is illustration, not a claim"
  - label: "Example 2"
    kind: result
    source: own
    statement: |
      [Universally beneficial treatment with diminishing returns] For some campaign $j$ with
      $I_j = [N]$, suppose that
      \begin{aligned}
      & \hspace{0.3cm} Y_{ij}(0,|\bW_{-i}| = N - 1;\bB)  \\
      &< \cdots \\
      & < Y_{ij}(0,|\bW_{-i}| = 1;\bB) \\
      &< Y_{ij}(0,\bm{0};\bB)  < Y_{ij}(1,  \bm{1};\bB) \\
      & < Y_{ij}(1, |\bW_{-i}| = N-2;\bB) \\
      & < \cdots \\
      & <Y_{ij}(1, |\bW_{-i}| = 0;\bB),
      \end{aligned}  (2.4)
      for any $i\in [N]$, where for $0\leq K < N$, $Y_{ij}(W_i, |\bW_{-i}| = K;\bB) =
      \{Y_{ij}(W_i, \bW_{-i}; \bB):  \sum_{i\in I_j}\bW_{-i} = K \}$. [...] In this case,
      \begin{aligned}
      & \hspace{0.55cm}\E[\hat\tau_j(\bB)] - \tau_j(\bB) \\
      & = \left\{ \E\left[ \sum\limits_{i =1}^N \frac{W_i\cdot Y_{ij}(1, |\bW_{-1}| = N_{1} - 1;\bB)}{N_1/N}\right] - \sum\limits_{i=1}^NY_{ij}(1,\bm{1}; \bB)\right\} \\
      & + \left\{ \sum\limits_{i=1}^NY_{ij}(0,\bm{0}; \bB) - \E\left[ \sum\limits_{i=1}^N \frac{(1-W_i)\cdot Y_{ij}(0, |\bW_{-1}| = |N_{1}| - 1;\bB)}{N_0/N}\right] \right\}.
      \end{aligned}  (2.5)
      By (2.4), the two terms on the RHS are all positive. Thus $\hat\tau_j(\bB)$ has a
      positive bias.
    inherits: []
    depends_on: ["Definition 1", "Eq. (2.3)"]
    readings:
      - choice: "Y_{ij}(W_i, |W_{-i}| = K; B) is printed as a set of outcomes"
        reading: "a member's outcome depends on W_{-i} only through the number K of treated others, so the set is one value"
        evidence: "(2.4) compares these objects with strict inequalities, as numbers"
      - choice: "the expectation in (2.5)"
        reading: "over Definition 1's design with 1 <= N_1 <= N - 1 treated"
        evidence: "the section concerns a member-level completely randomized experiment, and (2.5) divides by N_0/N, so N_1 = N is excluded"
      - choice: "Y_{ij}(1, \\bm{1}; B) and Y_{ij}(0, \\bm{0}; B) in (2.4) and (2.5)"
        reading: "own treatment 1 with all N - 1 others treated, and own treatment 0 with none treated"
        evidence: "they are the summands of tau_j(B) in (2.2); the chain places Y(1, \\bm{1}) just below Y(1, |W_{-i}| = N - 2)"
      - choice: "the number of treated others for a control member in (2.5), printed |W_{-1}| = |N_1| - 1"
        reading: "N_1 (finding 2: the printed N_1 - 1 is a slip; the subscript -1 stands for -i)"
        evidence: "a control member's others include all N_1 treated members"
  - label: "Definition 2"
    kind: definition
    source: own
    statement: |
      [proportionally restricted campaign] For $j\in[M]$, we define a \textit{proportionally
      restricted version} of $\mathcal{C}_j$ as $\mathcal{C}_j(K)$, for $1\leq K\leq N$, such
      that $\mathcal{C}_j(K)$ is only allowed to target at $K$ members completely at random
      with a budget of $\cB_j(K) = KB_j/N$. Moreover, suppose that all campaigns are
      proportionally restricted in a coupled manner, that is, they are restricted to the same
      members. Then for each $i\in [N]$, we can define the potential outcomes associated with
      $\cC(K)$ as $\cY_{ij}(\bW;\cB(K) \mid \bm{d})$, where
      $\cB(K)=\{\cB_1(K), \ldots, \cB_M(K) \}$, $\bm{d} = (d_1, d_2,\ldots, d_N)$, $d_i$ the
      indicator of whether member $i$ is in the restricted target population. For convenience,
      we define $\cY_{ij}(\bW;\cB(K) \mid \bm{d}) = 0$ if $d_i = 0$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the law of the restricted target population d"
        reading: "{i : d_i = 1} is a uniform K-subset of [N]"
        evidence: "'target at K members completely at random'"
  - label: "Assumption 2"
    kind: assumption
    source: own
    statement: |
      [Limited interference] For each $i\in[N]$, $j\in[M]$ and $\bW$, we assume
      $\cY_{ij}(\bW;\cB(K) \mid \bm{d}) = \cY_{ij}(\bW_{\bm{d} = 1};\cB(K) \mid \bm{d})$, where
      $\bW_{\bm{d} = 1}$ represents the elements in $\bW$ with $\bm{d} = 1$.
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Assumption 3"
    kind: assumption
    source: own
    statement: |
      [Stable system] For each $j$ and $1\leq K\leq N$, we assume
      \begin{aligned}
      \frac{1}{N}\sum\limits^{N}_{i=1}Y_{ij}(\bm{1};\bB) & = \E_{\bm{d}}\left[ \frac{1}{K}\sum\limits_{i=1}^N d_i \cY_{ij}(\bm{1}_K;\cB(K) \mid \bm{d}) \right] \\
      \frac{1}{N}\sum\limits^{N}_{i=1}Y_{ij}(\bm{0};\bB) & = \E_{\bm{d}}\left[ \frac{1}{K}\sum\limits_{i=1}^N d_i \cY_{ij}(\bm{0}_K;\cB(K) \mid \bm{d}) \right].
      \end{aligned}
    inherits: []
    depends_on: ["Definition 2", "Assumption 2"]
    readings:
      - choice: "the law of d in E_d"
        reading: "{i : d_i = 1} is a uniform K-subset of [N]"
        evidence: "Definition 2's restricted campaign targets K members completely at random"
      - choice: "the meaning of \\bm{1}_K and \\bm{0}_K"
        reading: "all K members of the restricted population get treatment 1 (respectively 0)"
        evidence: "Assumption 2 makes the outcome depend only on W restricted to {d = 1}, which has K entries"
  - label: "Eq. (3.4)"
    kind: definition
    source: own
    statement: |
      \hat\tau_j^{BS}(\bB) = \sum\limits_{l=0,1} \tilde{W}_l\sum\limits_{i=1}^N\frac{\mathbbm{1}(d_i = l)Y_{ij}^{(l)}(\bm{1}_{N^{(l)}}; \bB^{(l)} \mid \bd)}{N^{(l)}/N}
      - \sum\limits_{l=0,1} (1-\tilde{W}_l) \sum\limits_{i = 1}^N \frac{\mathbbm{1}(d_i = l)Y_{ij}^{(l)}(\bm{0}_{N^{(l)}}; \bB^{(l)} \mid \bd)}{N^{(l)}/N}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      Under Assumption 2 and Assumption 3, if in addition $N^{(0)} = N^{(1)} = N/2$,
      $p = 0.5$, the budget split estimator in (3.4) is unbiased: for each $j\in[M]$,
      \E_{\tilde W_1, \bd}[\hat\tau_j^{BS}(\bB) ] = \tau_j(\bB).
    inherits: []
    depends_on: ["Definition 2", "Assumption 2", "Assumption 3", "Eq. (3.4)"]
    readings:
      - choice: "the joint law of (tilde W_1, d)"
        reading: "d a uniform split with N^{(1)} members in bucket 1, tilde W_1 ~ Bernoulli(p) independent of d"
        evidence: "step 1 of the design is 'a random split'; the proof in Appendix B averages tilde W_1 out inside E_d and uses Assumption 3's E_d for each bucket"
      - choice: "how the bucket outcomes Y^{(l)}_{ij}(. | d) relate to the restricted outcomes"
        reading: "bucket 1 is the campaign restricted to {d = 1} with K = N^{(1)}, bucket 0 the one restricted to {d = 0} with K = N^{(0)}"
        evidence: "the first display of the proof in Appendix B, which uses 1 - d for bucket 0"
symbols:
  - name: "|W_{-i}| = K"
    meaning: "K of the other N - 1 members are treated (defined after (2.4))"
  - name: "\\bm{1}, \\bm{0} inside Y_{ij}(w, .)"
    meaning: "all others treated (N - 1 of them) and none treated; as a full argument Y_{ij}(\\bm{1}; B) means every member treated"
  - name: "d (Definition 2 and Assumption 3) versus d (Section 3 design)"
    meaning: "in Definition 2, d_i = 1 marks the restricted population; in the design, d_i is the bucket, and bucket 0 is the restricted population 1 - d"
  - name: "tilde W_l"
    meaning: "treatment of bucket l: tilde W_1 ~ Bernoulli(p), tilde W_0 = 1 - tilde W_1"
```

## What is formalized

Members are a `Fintype U`. Expectations are finite averages: over `Finset.powersetCard K univ`
for a uniform `K`-subset (`avgSub`, Definition 1), and `p f(1) + (1 − p) f(0)` for the bucket
coin. Restricted-campaign outcomes are `Yr w S i` (Definition 2 with Assumption 2): the outcome
of member `i` when the campaign is restricted to members `S` with budget `|S|B/N` and every
member of `S` gets `w`. Example 1 is `tauStar_nonpos`; Example 2 is `expNaive_sub_tauC`,
`tauC_lt_expNaive` and `tauC_lt_expNaive_of_chain`; Assumption 3 is `StableSystem`; Theorem 1 is
`expBS_eq_tau_half` (as printed) and `expBS_eq_tau` (general).

Not formalized: Assumption 1 (no result needs it); the power analysis and case studies.

## Upstream search

Searched with `scripts/find-upstream.py -s liu-mao-kang` by the re-derivation reviewer
(log `~/data/experiment-lib/logs/upstream-search/2026-12-14-liu-mao-kang.txt`).

- **Uniform subset moments: partial.** PaperLib's `integral_uniformSubsetIndicator`
  (`Statistics/SurveySampling/UniformSubsetMoments.lean`) gives `E[1{i ∈ S}] = K/N`, but as an
  integral over `uniformSubsetMeasure`, not a finite `powersetCard` average; reusing it would need
  a bridge to `avgSub`.
- **Completely randomized design: partial.** Causalean's `crdOn` and `crd`
  (`CompleteRandomization.lean`) are a finite-design form of Definition 1, with no budget-split
  estimator.
- **Budget-split estimator and cannibalization bias: absent.** "cannibali" has no match in any
  library; "budget.?split" matches only this folder and LiaoKroer, a different paper.

The formalization uses Mathlib's `Finset.powersetCard` and finite sums directly; the subset
averages are a few lines and specific to this setting.

## Review

Independent re-derivation (Sonnet, 2026-12-14; report
`~/data/experiment-lib/logs/jrn-714/liu-mao-kang-rederivation.md`): the reviewer reproduced the
Example 2 bias and Theorem 1 from the LaTeX before reading the findings, confirmed findings 1 to 3
and their severities, and found finding 4. Two remarks from the review:

- Example 1 is formalized as its mathematical claim, `τ*₁(100) ≤ 0` (`tauStar_nonpos`). Its last
  sentence, that a completely randomized experiment "would have observed a positive treatment
  effect", gives no outcomes and is read as illustration (the outline's reading).
- Theorem 1 at `K = N/2` is close to Assumption 3 restated: the content sits in the assumption,
  and the proof is the rearrangement that each bucket's scaled sum is unbiased for its arm's total.
  The back-translation graded it matched, not an assumed crux, because Assumption 3 is the paper's
  own hypothesis.

Back-translation (Sonnet, fresh context, 2026-12-14; blind phase in
`~/data/experiment-lib/logs/jrn-714/liu-mao-kang-backtranslation.md`): eight aliases, seven matched
and one regularity (`example_2_bias` adds `1 ≤ N₁ < N`, which (2.3)'s division presupposes).

## Statement grades

```yaml
- alias: "def_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    avgSub K f is the mean of f over a uniformly random K-subset of the N members: the sum of f S
    over the K-subsets S divided by C(N, K). It is the expectation under the uniform law on
    {W : sum W_i = K}, which is the normalized reading of Definition 1.
- alias: "example_1"
  label: "Example 1"
  grade: "matched"
  back_translation: |
    For revenues Y*_i(w) (w in {0,1}, i in U) and a real B, if sum_i Y*_i(1) <= B and
    sum_i Y*_i(0) = B, then sum_i (Y*_i(1) - Y*_i(0)) <= 0. The nonnegativity in (2.1) is not used.
- alias: "example_2_bias"
  label: "Example 2"
  grade: "regularity"
  back_translation: |
    Let Y_i(w, k) be the outcome of member i with own treatment w and k other members treated,
    tau = sum_i [Y_i(1, N-1) - Y_i(0, 0)], and for a treated set T the naive estimator
    sum_{i in T} Y_i(1, |T|-1)/(|T|/N) - sum_{i not in T} Y_i(0, |T|)/(|T^c|/N). Under a uniform
    N1-subset T with 1 <= N1 < N, E[naive] - tau = sum_i [(Y_i(1, N1-1) - Y_i(1, N-1)) +
    (Y_i(0, 0) - Y_i(0, N1))]. Control members see N1 treated others (the outline's reading of the
    printed N1 - 1). The range 1 <= N1 < N is what (2.3)'s division by N0/N presupposes.
- alias: "example_2_pos"
  label: "Example 2"
  grade: "matched"
  back_translation: |
    Same setting with 1 <= N1 < N. If Y_i(1, N-1) <= Y_i(1, N1-1) and Y_i(0, N1) <= Y_i(0, 0) for
    every i, and one of the two is strict for some i, then tau < E[naive]. These hypotheses follow
    from chain (2.4) (strict links, N1 - 1 <= N - 2 and 1 <= N1), so the statement is at least as
    strong as the paper's positive-bias claim.
- alias: "example_2_chain"
  label: "Example 2"
  grade: "matched"
  back_translation: |
    Same setting with 1 <= N1 < N. If for every i both k to Y_i(1, k) and k to Y_i(0, k) are
    strictly decreasing on {0, ..., N-1}, then tau < E[naive]. This is the treated and control
    parts of chain (2.4) without the middle link Y_i(0, 0) < Y_i(1, N-1), so the hypotheses are
    weaker than the paper's.
- alias: "assumption_3"
  label: "Assumption 3"
  grade: "matched"
  back_translation: |
    For full-market outcomes Y(w, i) and restricted-campaign outcomes Yr(w, S, i) (member i when
    the campaign is restricted to S and every member of S gets w; dependence only on (w, S) is
    Assumption 2), and a size K: for both w, (1/K) * E_S[sum_{i in S} Yr(w, S, i)] =
    (1/N) sum_i Y(w, i), with S uniform among K-subsets. This is the paper's display at one K;
    the paper assumes it for each 1 <= K <= N (at K = 0 Lean's 1/0 = 0 gives a degenerate
    condition that no result uses).
- alias: "thm_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    If N = 2 N1 with N1 > 0 and Assumption 3 holds at K = N1, then with bucket 1 a uniform
    N1-subset S, bucket 0 its complement, W~_1 ~ Bernoulli(1/2) independent, and the estimator
    [W~_1 Ŷ_S(1) - (1 - W~_1) Ŷ_S(0)] + [W~_0 Ŷ_{S^c}(1) - (1 - W~_0) Ŷ_{S^c}(0)],
    Ŷ_S(w) = sum_{i in S} Yr(w, S, i)/(|S|/N), W~_0 = 1 - W~_1, the mean equals
    tau = sum_i (Y(1, i) - Y(0, i)).
- alias: "thm_1_general"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    The same estimator and design with any 0 < N1 < N and any real p (W~_1 ~ Bernoulli(p)), if
    Assumption 3 holds at K = N1 and at K = N - N1: the mean equals tau. This contains the
    paper's case N0 = N1 = N/2, p = 1/2 (both hypotheses are then the single Assumption 3 at
    N/2), so it proves more.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    `avgSub K f` is defined as the sum of `f S` over `powersetCard K univ` divided by `N choose K`,
    the mean over a uniformly random K-subset of the members. The printed weights η(W) = 1 are
    unnormalized, so the Lean definition normalizes. There is nothing to prove; the supporting
    lemmas `avgSub_add`, `avgSub_const_mul`, `avgSub_compl` (complementation via `sum_nbij'`
    and `Nat.choose_symm`) and `avgSub_sum_mem` are used by the later results.
- label: "Example 1"
  sketch: |
    `tauStar_nonpos` splits the sum of differences with `sum_sub_distrib` and closes with
    `linarith` from the cap Σ Y*_i(1) ≤ B and the full spend Σ Y*_i(0) = B. Nonnegativity of
    revenues in (2.1) is not used. The "completely randomized experiment would see a positive
    effect" sentence has no outcomes and is not formalized.
- label: "Example 2"
  sketch: |
    The bias identity `expNaive_sub_tauC` applies `avgSub_scaled` (from `avgSub_sum_mem`, which
    counts the C(N-1, K-1) K-subsets containing a member and uses
    N * C(N-1, K-1) = C(N, K) * K) to the treated sum. For the control sum it uses `avgSub_compl`
    to turn the complement of a uniform N1-subset into a uniform (N - N1)-subset, then the same
    scaling. Subtracting τ gives the per-member differences, where control members see N1 treated
    others, not the printed N1 - 1. `tauC_lt_expNaive` applies `sum_pos'` to those differences,
    which are nonnegative under the weak monotonicity and strictly positive for one member.
    `tauC_lt_expNaive_of_chain` derives those two inequalities from `StrictAntiOn` and calls it;
    the middle link of the paper's chain (2.4) is not needed.
- label: "Assumption 3"
  sketch: |
    `StableSystem Y Yr K` is the statement that for both arms the mean per-member outcome of the
    restricted campaign, averaged over uniform K-subsets with `avgSub`, equals the full market's
    mean per-member outcome. It is the paper's hypothesis, so nothing is proved.
- label: "Theorem 1"
  sketch: |
    `avgSub_bucketScaled` rewrites a bucket's scaled total as (N/K) times its sum and, with
    `avgSub_const_mul`, reads Assumption 3 as: the scaled total is unbiased for Σ Y_i(w).
    `expBS_eq_tau` expands the estimator for each of the two coin outcomes into a difference of
    one bucket's treated scaled total and the other bucket's control scaled total. It then uses
    `avgSub_compl` to turn the complement bucket into a uniform (N - N1)-subset, where Assumption 3
    at N - N1 applies, and Assumption 3 at N1 for the bucket itself. The p-weights then sum to
    one, giving τ for any 0 < N1 < N and any p. `expBS_eq_tau_half` is the case N = 2 N1,
    p = 1/2, where the two Assumption 3 instances coincide.
```
