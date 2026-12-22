# Proof check: Schultzberg & Ankargren, "Resampling-free bootstrap inference for quantiles" (arXiv:2202.10992)

Lean: `ExperimentLib/Papers/SchultzbergAnkargren/` (namespace
`ExperimentLib.SchultzbergAnkargren`): `Index.lean`, `Multinomial.lean`, `Coverage.lean`,
`Intervals.lean`, `WitnessApplied.lean`, `Paper.lean`. Sorry-free; all 27 aliases in `Paper.lean`
use only `propext`, `Classical.choice`, and `Quot.sound`. Python mirror:
`tests/test_exact_schultzberg_ankargren.py` (exact `Fraction` enumeration of small bootstrap draws,
plus float sums over the Poisson bootstrap size for Theorem 1's mixture, Conjecture 1, and
Corollary 1; 48 tests). Linear: JRN-677.

Source: arXiv v2 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2202.10992/src/paper_draft20220301.tex`, licence CC BY 4.0
(so `formalPapers := .eligible`). Zotero `FC7T25QQ`. The paper numbers one equation (1), one
definition, one theorem, one corollary, one conjecture and three algorithms.

Read from: LaTeX source. This backfill read the LaTeX on 2026-12-21 (the arXiv v2 e-print,
byte-identical to the saved `src.tar.gz`) to write the source line and the paper outline. The
original check named the same `.tex` file in its source line; it records nothing further about
how the paper was read.

## Summary

**The binomial law is an approximation, not an exact result.** The paper states it as
Conjecture 1: the Kolmogorov–Smirnov distance between the index distribution and `Bin(N + 1, q)`
tends to zero. It gives Monte Carlo support only and says so ("We leave for future research").
The triage entry for this paper ("exactly binomial") overstates it. The conjecture is true: finding 6
proves it by hand for every `q` in `(0, 1)`. That proof is not in Lean.

The exact law is Theorem 1, which the paper calls intractable. Its proof is right, and its statement
has one typo that matters. In Lean, rank `i` is the bootstrap quantile iff `X_{<i} ≤ k`, `Pᵢ > 0`,
and `X_{>i} ≤ n - k - 1` (`bootIdx_eq_iff_three`), with no assumption on the data. The paper does not
give a closed form for the conditional terms; with bootstrap size `S = n` and 0-indexed target
position `k`,

`P(ψ < i | S = n) = P(Bin(n, i/N) > k)`  (`multinomial_index_cdf`, proved as a count).

This is also the exact result for the multinomial (fixed-size) bootstrap, the case `n = N`. The
sum over `n` with the rounding weights, which would give the printed probability mass function, is
not formalized, so Theorem 1 is a partial proof.

I found one moderate error, four minor errors, and several nits:

1. **Corollary 1 is misstated (moderate).** The printed `i_U` is 1 whenever the index weights sum
   to 1. When Definition 1 leaves enough mass undefined, no index satisfies the printed condition and
   `i_U` does not exist. The proof shows only that the analytic interval contains the bootstrap
   percentile interval, which says nothing about coverage. There are two natural repairs of `i_U`, the
   paper does not settle which is meant, and what is true of the coverage depends on the choice
   (finding 1). No coverage statement is formalized.
2. **Theorem 1's second line has `q(n − 1) − r` for `q(n + 1) − r` (minor).** The proof is right.
3. **Eq. (1) prints `(1 − q)ⁱ` for `(1 − q)^{N−i}` (minor).** The corrected formula is proved for
   every continuous `F`.
4. **The binomial-index interval does not "coincide exactly" with the AOS-CI (minor).** `N = 20`,
   `q = 1/2`, `α = 1/20` refutes it under both readings of `i_U`. Whether the interval's coverage is
   bounded below by `1 − α` depends on the reading: no under one, yes under the other.
5. **Definition 1 can select order statistic 0 (minor).** At `N = 100`, `q = 0.01`, a point in
   the paper's own simulation grid, this happens in about 3.5% of Poisson bootstrap samples.

Findings 2 to 5 are verified in Lean, except for the 3.5%, which is a float sum. In finding 1 the
value of the printed `i_U` is verified in Lean, and the coverage numbers under the exact Poisson index
law are float sums. The proof in finding 6 is by hand.

### Verdict changes, 2026-12-21

The re-derivation and back-translation reviews led to these changes.

| Label | Old | New | Reason |
|---|---|---|---|
| Definition 1 | corrected, minor | falseCounterexample, minor | The Lean shows that the target can be 0. No corrected definition is given. |
| Theorem 1 | corrected, minor | partialProof, minor | The aliases state events and counts at a fixed size. The probability mass function, a sum over `n` with rounding weights, is not proved. |
| Corollary 1 | corrected, moderate | notFormalized, moderate | No alias states or refutes a coverage claim. The two aliases concern the printed `i_U` and one step of the proof. |
| Algorithm 3 | asStated, nit | partialProof, nit | Only the independence of the two indices is proved, as a count at fixed sizes. |

Two labels keep their verdicts with different Lean behind them. Equation (1) stays corrected, minor:
the repair was proved only as a count in a finite model and is now proved for continuous `F`
(`aos_coverage`). Section 4.2 stays falseCounterexample, minor: its witness moved from `N = 10`,
which works under only one reading of `i_U`, to `N = 20`, which works under both.

## Paper outline

```yaml
# Statements are copied from paper_draft20220301.tex. Some lines are broken inside math so that
# check-note-outline.py does not read "<...>" as a template placeholder.
estimand: "the population quantile F^{-1}(q), and in the two-sample case the difference in quantiles (treatment minus control)"
settings:
  population-sampling:
    random: "the sample y"
    fixed: "F, q, N, r, s"
    law: "N independent draws from a continuous F"
    results: ["Section 2, sampling model", "Equation (1)"]
  poisson-bootstrap:
    random: "the multiplicities p_1,...,p_N and the rounding variable D"
    fixed: "the observed sample y (its ordering) and q"
    law: "p_i independent Poi(1), D Bernoulli(q(S+1) mod 1) given the size S"
    results: ["Section 3, Poisson bootstrap", "Definition 1", "Algorithm 1", "Section 4.1, notation", "Theorem 1", "Corollary 1", "Conjecture 1", "Section 4.2, coincidence with the AOS-CI"]
  two-sample-bootstrap:
    random: "the multiplicities (Algorithm 2) or drawn indexes (Algorithm 3) of both groups"
    fixed: "the observed samples y_c and y_t, and q"
    law: "independent across units and groups"
    results: ["Section 5, two-sample setup", "Algorithm 2", "Algorithm 3"]
  simulation:
    random: "simulated samples and bootstrap draws"
    fixed: "N_c, N_t, B, q"
    law: "standard normal outcomes (Section 5.1); timing benchmarks (Section 5.2)"
    results: ["Section 5.1", "Section 5.2"]
results:
  - label: "Section 2, sampling model"
    kind: "assumption"
    source: "own"
    statement: |
      Let $Y_i$ be a random variable with cumulative distribution function $F$, and let $\mathbf{y}=(y_1,...,y_i,...,y_N)'$ be a sample of size $N$ obtained by sampling independently from a continuous distribution $F$. Let $0<q<1$ be the population quantile of interest, and $F^{-1}(q)$ be the population value at the quantile. The order-statistic CIs are based on the following simple reasoning. When one observation is sampled from the population, the probability that the observation is smaller than $F^{-1}(q)$ is equal to $q$, and the probability that the observation is larger than $F^{-1}(q)$ is equal to $1-q$. When $N$ observations are sampled from the population independently, this enables the following distribution-free CI. Select integers $r$ and $s$ such that $1\leq r< s \leq N$ and
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: "result"
    source: "cited: gibbons2014, p. 158-159 (also Scheffe1945, david2004order)"
    statement: |
      \begin{equation}
      P(Y_{(r)}<F^{-1}(q)<Y_{(s)}) =\sum_{i=r}^{s-1}\binom{N}{i}q^i(1-q)^i\geq 1- \alpha,
      \end{equation}
      then the interval $(Y_{(r)}, Y_{(s)})$ is a $1- \alpha$ CI for $F^{-1}(q)$, where $Y_{(i)}$ refers to the $i$th order statistic.
    inherits: ["Section 2, sampling model"]
    depends_on: []
    readings:
      - choice: "The relation between the printed probability and the printed sum"
        reading: "P(Y_{(r)}<F^{-1}(q)<Y_{(s)}) equals the sum for Y_{(r)}, Y_{(s)} from an independent sample from continuous F; the exponent of (1-q) is a slip for N-i"
        evidence: "Section 2 states the sampling model and the counting argument; with exponent i the identity is false (finding 3)"
  - label: "Section 3, Poisson bootstrap"
    kind: "definition"
    source: "cited: hanley2006"
    statement: |
      The Poisson bootstrap \citep{hanley2006} works analogously to a standard non-parametric multinomial bootstrap, but it lets the number of observations in each bootstrap vary. Let again $Y_i$ be the random variable of interest and $y_i$ be an observation of that variable. Using the Poisson bootstrap, given a sample of size $N$, we independently generate $p_i^{(b)}\sim \poi(1)$ for all $i=1,...,N$. In each boostrap sample, $y_i$ is included $p_i$ times to form the bootstrap sample $\mathbf{y}^{(b)}$. We repeat the procedure $B\in \mathbbm{Z}^+$ number of times. The size of a given bootstrap sample is $\sum_{i=1}^Np_i^{(b)}$, which is equal to $N$ only in expectation.
      Let $y_{(i)}$ represent the $i$th order statistic in the sample $\mathbf{y}$. In this paper we are studying the quantile estimator of the form given in Definition \ref{def_estimator}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      Define the function $g$ as
      $$g[q,N]=\begin{cases}  q(N+1) & \text{ if } q(N+1)\mod 1 = 0 \\
      (1-D)\left\lfloor {q(N+1)}\right\rfloor + D\left\lceil {q(N+1)}\right\rceil & \text{ if } q(N+1)\mod 1 \neq 0
      \end{cases},$$ where $D\sim Ber(q(N+1)\mod 1)$.
      Define the sample quantile estimator of quantile $q$ as
      \begin{equation*}
      \hat{\tau}_q = Y_{\left(g[q,N]\right)}.
      \end{equation*}
    inherits: ["Section 2, sampling model"]
    depends_on: []
    readings:
      - choice: "What Y_{(0)} or Y_{(N+1)} means when g leaves 1,...,N"
        reading: "No value is assigned; results assume the target position is between 1 and the sample size"
        evidence: "The paper does not say; it changes the pmf of Theorem 1 by the undefined mass (finding 5)"
  - label: "Algorithm 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{enumerate}
      \item Generate $N$ $\poi(1)$ random variables $p^{(b)}_1,\dots,p^{(b)}_i,\dots,p^{(b)}_N$
      \item include each $y_i$ observation $p_i$ times and form the bootstrap sample outcome vector $\mathbf{y}^{(b)}$
      \item Calculate the sample estimate $\hat{\tau}^b_q=y_{(g[q,\sum_{i=1}^Np_i])}^{(b)}$
      \item Repeat steps 1--3 $B$ times
      \item Return the $\alpha/2$ and $1-\alpha/2$ quantiles of the distribution of $\hat{\tau}^b$ as the two-sided $(1-\alpha)100$\% confidence interval
      \end{enumerate}
      The key insight that facilitates our approach is that the estimator $\hat{\tau}_q^{(b)}$ in Definition \ref{def_estimator} applied to the $b$th bootstrap sample only uses order statistics from the original sample.
    inherits: ["Section 3, Poisson bootstrap"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "What is proved about an algorithm"
        reading: "The Section 4 sentence: the bootstrap quantile estimate is an order statistic of the original sample"
        evidence: "Paper.lean tags that observation with this label; the algorithm itself asserts nothing further"
  - label: "Section 4.1, notation"
    kind: "definition"
    source: "own"
    statement: |
      Let $P_i\sim \poi(1)$ for $i=1, \dots, N$ be the frequencies used in the Poisson bootstrap. Denote $X_{<i}=\sum_{j=1}^{i-1}P_j$,
      $X_{>i}=\sum_{j=i+1}^{N}P_j$ and $S=X_{<i}+P_i+
      X_{>i}=\sum_{i=1}^NP_i$. By construction $X_{<i}\sim \poi(i-1)$ for
      $i>1$, $X_{>i}\sim \poi(N-i)$ for $i<N$, and $S\sim \poi(N)$. The following theorem establishes the distribution of $\psi$.
    inherits: ["Section 3, Poisson bootstrap"]
    depends_on: []
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Let $\psi\in \{1,\dots,N\}$ be the random variable that denotes what index of the original order statistics is observed as the bootstrap sample quantile $q$ estimate $\hat{\tau}_q$ (Definition \ref{def_estimator}) in a Poisson bootstrap sample. The probability mass function of $\psi$ is
      \begin{multline*}
      p(\psi=i)=\\
      \sum_{n=0}^\infty p_{X_{<i},P_i,
      X_{>i}|S=n}\left(X_{<i}\leq q(n+1)-1,
      P_i>0, X_{>i}\leq (1-q)(n+1)-1|S= n\right)p_S(S=n)I(r=0)\\
      +r\sum_{n=0}^\infty p_{X_{<i},P_i,
      X_{>i}|S=n}\left(X_{<i}\leq q(n-1)-r,
      P_i>0, X_{>i}\leq (1-q)(n+1)+r-2|S=n\right)p_S\left(S=n\right)I(r\neq 0)\\
      +(1-r)\sum_{n=0}^\infty p_{X_{<i},P_i,
      X_{>i}|S}\left(X_{<i}\leq q(n+1)-r-1,
      P_i>0, X_{>i}\leq (1-q)(n+1)+r-1|S=n\right)p_S\left(S=n\right)I(r\neq 0),
      \end{multline*}
      where $r=q(n+1)\mod 1$.
    inherits: ["Section 3, Poisson bootstrap"]
    depends_on: ["Definition 1", "Section 4.1, notation"]
    readings:
      - choice: "The argument of g in a bootstrap sample"
        reading: "g is applied at the bootstrap size S=n, so the target is q(n+1)"
        evidence: "Algorithm 1 step 3 and the proof"
      - choice: "Whether r is fixed across the sum over n"
        reading: "r = q(n+1) mod 1 depends on the summation index n and belongs inside each sum"
        evidence: "The proof defines r for the realization n of S"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      Denote the lower and upper confidence interval bounds that result from Algorithm \ref{poi-bootstrap-one-sample} as $C^L_{\psi, \alpha/2}$ and $C^U_{\psi, 1-\alpha/2}$. Let $\psi$ be the random variable of the order-statistic index that becomes the quantile estimate in the bootstrap sample as defined in Theorem \ref{thm:index_dist}. Denote $i_L=\max_i \{i: P(\psi\leq i)\leq\alpha/2 \}$ and $i_U=\min_i \{i: P(\psi\geq i)\geq1-\alpha/2 \}.$ Then the confidence interval for the quantile estimator $\hat{\tau}_q$ given by $(Y_{(i_L)}, Y_{(i_U)})$ has coverage $\leq 1- \alpha$.
    inherits: ["Section 2, sampling model", "Section 3, Poisson bootstrap"]
    depends_on: ["Theorem 1", "Algorithm 1", "Definition 1"]
    readings:
      - choice: "Coverage of which quantity"
        reading: "P(Y_{(i_L)} < F^{-1}(q) < Y_{(i_U)}) over the original sample"
        evidence: "Section 2 defines confidence intervals for F^{-1}(q), and the text after the corollary compares it with the AOS-CI"
      - choice: "Which percentile Algorithm 1 returns"
        reading: "The lower quantile of the exact index law, in the limit of infinitely many bootstrap samples"
        evidence: "The corollary is stated in terms of the law of psi; the paper does not fix a finite-B percentile rule"
      - choice: "What i_U is meant to be, since the printed one is 1 for a proper law"
        reading: "Not settled by the paper. Reading (a) is the least i with P(psi at most i) at least 1-alpha/2; reading (b) is the least i with P(psi at least i) at most alpha/2. For a proper law (b) is (a) plus 1"
        evidence: "(a) is the percentile Algorithm 1 returns; (b) mirrors i_L and keeps the printed upper-tail event. The choice changes the coverage, so it is part of finding 1"
  - label: "Conjecture 1"
    kind: "result"
    source: "own"
    statement: |
      Let $X\sim \bin(N+1,q)$ and $G_N$ denote its cdf. Let also $H_N$ be the cdf of the index distribution as defined in Theorem \ref{thm:index_dist}. Then
      \begin{equation*}
      \sup_{x\in \{1, \dots, N\}}|G_N(x)-H_N(x)| \rightarrow 0 \text{ as } N\rightarrow \infty.
      \end{equation*}
    inherits: ["Section 3, Poisson bootstrap"]
    depends_on: ["Theorem 1", "Definition 1"]
    readings:
      - choice: "What H_N is when the pmf of psi sums to less than 1"
        reading: "The cdf of the pmf of Theorem 1, not renormalized"
        evidence: "The conjecture cites Theorem 1; at N=1, q=1/2 neither version equals G_N (finding 6)"
  - label: "Section 4.2, coincidence with the AOS-CI"
    kind: "result"
    source: "own"
    statement: |
      If the binomial distribution is used to approximate the index distribution, the confidence interval in Corollary \ref{clr:one-sample-ci} coincides exactly with the AOS-CI using $\alpha/2$ in each tail of the index distribution. This implies that the coverage for the one-sample CI is exactly bounded by construction, but it says nothing about how similar $G_N(x)$ is to $H_N(x)$. However, the binomial-approximated index distribution and the binomial distribution used to derive AOS-CI are two quite distinct distributions. That is, they here happen to coincide exactly, but they describe fundamentally different things; the distribution of original-sample indexes of order statistics observed as quantiles in bootstrap samples versus the probability of a certain number of order statistics to be above or below the population quantile.
    inherits: ["Section 2, sampling model"]
    depends_on: ["Corollary 1", "Conjecture 1", "Equation (1)"]
    readings:
      - choice: "Which interval Corollary 1 gives under the binomial law"
        reading: "The corollary with psi replaced by Bin(N+1,q) and i_U under reading (a) or (b) of Corollary 1. The paper does not settle which; exact coincidence is refuted under both, and coverage claims are stated per reading"
        evidence: "The printed i_U is degenerate for a proper law (finding 1); 'using alpha/2 in each tail of the index distribution' suggests (b)"
  - label: "Section 5, two-sample setup"
    kind: "definition"
    source: "own"
    statement: |
      We now extend our approach to two-sample difference-in-quantiles inference. Assume that the the control and treatment groups are of sizes $N_c$ and $N_t$, respectively, such that the total sample size is $N_c+N_t$. Let the outcome of the control and treatment groups be denoted $\mathbf{y}_c=(y_{c,1},\dots,y_{c,i},\dots,y_{c,N_c})'$ and $\mathbf{y}_t=(y_{t,1},\dots,y_{t,j},\dots,y_{t,N_t})'$, respectively. Define the difference-in-quantile estimator $\hat{\delta}=\hat{\tau}^b_{t,q}-\hat{\tau}^b_{c,q}$, where subscripts $c$ and $t$ indicates the control and treatment groups, respectively.
    inherits: ["Section 3, Poisson bootstrap"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Algorithm 2"
    kind: "definition"
    source: "own"
    statement: |
      \item Generate $N_c+N_t$ $\poi(1)$ random variables $p^{(b)}_{c,i}, i=1, \dots, N_c$ and $p^{(b)}_{t,j}, j=1, \dots, N_t$.
      \item include each $y_{c,i}$ observation $p_i$ times and each $y_{c,j}$ observation $p_j$ times to form the bootstrap sample outcome vectors $\mathbf{y}_c^{(b)}$ and $\mathbf{y}_t^{(b)}$.
      \item Calculate the sample estimate $\hat{\delta}^b=\hat{\tau}^b_{t,q}-\hat{\tau}^b_{c,q}$
      \item Repeat steps 1--3 $B$ times
      \item Return the $\alpha/2$ and $1-\alpha/2$ quantiles of the distribution of $\hat{\delta}^b$ as the two-sided $(1-\alpha)100$\% confidence interval.
    inherits: ["Section 3, Poisson bootstrap", "Section 5, two-sample setup"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Algorithm 3"
    kind: "result"
    source: "own"
    statement: |
      Using Theorem \ref{thm:index_dist}, it is straightforward to improve the efficiency of Algorithm \ref{poi-bootstrap-two-sample} for difference-in-quantile CIs. Here, we will utilize Conjecture \ref{thm:index_dist_approx_binom} directly to find practically applicable approximations. As before, exact analytical results can be obtained by replacing the binomial distribution with $p(\psi=i)$.
      Let $\mathbf{a}[\mathbf{v}]$ denote extraction of elements from the vector $\mathbf{a}$ according to the vector of indexes $\mathbf{v}$ where elements in $\mathbf{v}$ are bounded between 1 and the length of $\mathbf{a}$. Algorithm \ref{poi-bootstrap-two-sample-fast} displays an efficient algorithm for obtaining CIs for the difference-in-quantiles.
      \item Generate $B$ random numbers from $\bin(N_c+1,q)$ and $B$ random numbers from $\bin(N_t+1,q)$ and save them in two vectors $\mathbf{I}_c$ and $\mathbf{I}_t$, respectively.
      \item Order the outcome vectors $\tilde{\mathbf{y}}_{c}=(y_{c,(1)},\dots,y_{c,(N_c)})'$ and $\tilde{\mathbf{y}}_{t,}=(y_{t,(1)},\dots,y_{c,(N_t)})'$.
      \item Calculate the vector of difference-in-quantiles as $\boldsymbol{\hat{\tau}}=\tilde{\mathbf{y}}_{t}[\mathbf{I}_t]-\tilde{\mathbf{y}}_{c}[\mathbf{I}_c]$
      \item Return the $\alpha/2$ and $1-\alpha/2$ quantiles of $\boldsymbol{\hat{\tau}}$ as the two-sided $(1-\alpha)100$\% confidence interval for the difference-in-quantiles.
    inherits: ["Section 3, Poisson bootstrap", "Section 5, two-sample setup"]
    depends_on: ["Theorem 1", "Conjecture 1", "Algorithm 2"]
    readings:
      - choice: "Which version is exact"
        reading: "With Bin(N_c+1,q) and Bin(N_t+1,q) replaced by the exact index laws, drawn independently for the two groups"
        evidence: "The sentence \"exact analytical results can be obtained by replacing the binomial distribution with p(psi=i)\""
  - label: "Section 5.1"
    kind: "result"
    source: "own"
    statement: |
      In this section, the coverage of the confidence intervals resulting from algorithm \ref{poi-bootstrap-two-sample-fast} are studied using Monte Carlo simulation.
      The data-generating process is similar to the previous simulation. The number of Monte Carlo replications is $10^4$. For each replication, two samples of $N_t=N_c=10^5$, respectively, are generated from a standard normal distribution. The number of bootstrap samples for each Monte Carlo replication is $B=10^5$ and the two-sided 95\% confidence interval is returned. The study is repeated for the quantiles 0.01, 0.1, 0.25, and 0.5. The coverage rate is the proportion of the CIs that covered the true population difference-in-quantiles, i.e., zero. To quantify the error due to a finite number of Monte Carlo replications, the two-sided 95\% confidence intervals of the coverage rate (using standard normal approximation of the proportion) are again presented with the results.
      Again, it is clear that the coverage is close to the intended 95\% for all quantiles, with no observable systematic deviations.
    inherits: []
    depends_on: ["Algorithm 3"]
    readings: []
  - label: "Section 5.2"
    kind: "result"
    source: "own"
    statement: |
      The setup for the comparison is the following. Two samples of floats are generated of size 1000 each. $B$ is set to 10000. The setup is selected to enable 100 evaluations of Algorithm \ref{poi-bootstrap-two-sample} within around 200 seconds on a local machine. The results are displayed in Table \ref{tab:time_and_speed_sim}.
      Clearly, Algorithm \ref{poi-bootstrap-two-sample-fast} outperforms Algorithm \ref{poi-bootstrap-two-sample} both in terms of memory and speed already for small samples and moderately small $B$.
    inherits: []
    depends_on: ["Algorithm 2", "Algorithm 3"]
    readings: []
symbols:
  - name: "X_{<i} and\nX_{>i}"
    meaning: "sums of multiplicities below and above rank i (1-indexed in the paper, 0-indexed in Lean); P_i is one multiplicity, not a probability"
  - name: "N, n"
    meaning: "N is the original sample size; n is the realized bootstrap size S"
  - name: "r"
    meaning: "order statistic index in Equation (1); q(n+1) mod 1 in Theorem 1"
  - name: "i"
    meaning: "summation index in Equation (1), sample index in Section 2, order statistic index psi=i in Theorem 1"
  - name: "X"
    meaning: "the Bin(N+1,q) variable of Conjecture 1, distinct from the binomial count Bin(N,q) behind Equation (1)"
```

## Setting as formalized

- Ranks are 0-indexed (`0, …, N − 1`); the paper's are `1, …, N`. A bootstrap draw is a
  multiplicity vector `p : ℕ → ℕ`. With the original sample sorted once, the sorted bootstrap
  sample of ranks is `bootList p N` (rank `j` repeated `p j` times, in order), and the bootstrap
  sample of values is `(bootList p N).map y`. `bootIdx p N k` is the rank of its `k`-th entry
  (0-indexed), or `N` past the end. `bootList_sorted` and `bootList_map_sorted` show the list is
  sorted, so its `k`-th entry is the `k`-th order statistic; `boot_quantile_eq` shows that entry
  is `y (bootIdx p N k)`. Ties in `y` do no harm.
- `cum p i = X_{<i}` and `xgt p N i = X_{>i}`. Definition 1's target is the 1-indexed position
  `k' = k + 1`; the three cases of Theorem 1 (`q(n+1)` an integer, rounded up, rounded down) are
  `bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up` and `bootIdx_eq_iff_round_down`, with the bounds written over `ℚ` as in
  the paper and `r = Int.fract (q(n+1))`.
- Conditional on `S = n` the Poisson multiplicities are multinomial with equal cell
  probabilities. I model this as `n` uniform draws `f : Fin n → Fin N` (all `Nⁿ` equally likely),
  with `counts f` the multiplicities, and state probabilities as counts out of `Nⁿ`.
  `poisson_factor` proves `∏ⱼ Poi(1)(pⱼ) = Poi(N)(n) · multinomial(n; p) / Nⁿ` (Mathlib's
  `poissonMeasure`), the identity behind the mixture over `n`. I did not formalize the
  unconditional sum over `n`.
- Eq. (1) is proved for `N` independent draws from any law on the reals with a continuous CDF, with
  `F⁻¹(q) = inf {x | q ≤ F x}` (`Coverage.lean`). An older version, `aos_count`, is a count in a
  finite model: `N` draws uniform on `M` values, with the quantile strictly between values `a − 1`
  and `a`, so `q = a/M`.
- The interval claims of Corollary 1 and Section 4.2 are statements about cutoffs of an index CDF
  and about `P(i_L ≤ Bin(N, q) ≤ i_U − 1)`. By `aos_coverage` that probability is the coverage of
  `(Y_(i_L), Y_(i_U))` when `1 ≤ i_L < i_U ≤ N`. The step is by hand; no Lean statement combines them.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (1) | AOS-CI coverage `∑ C(N,i) qⁱ (1−q)ⁱ` | corrected, minor (finding 3) | `aos_coverage`, `aos_coverage_ge`, `aos_count`; `aos_printed_wrong`, `aos_printed_wrong_gaussian` |
| Definition 1 | stochastic-rounding quantile `Y_(g[q,N])` | falseCounterexample, minor (finding 5) | `small_sample_floor_rank_eq_zero` |
| Algorithm 1, §4 | bootstrap quantile is an original order statistic | asStated | `boot_quantile_eq`, `bootList_map_sorted` |
| Theorem 1 | pmf of the index `ψ` | partialProof, minor (finding 2) | `bootIdx_eq_iff_three`, `bootIdx_lt_iff`, `bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up`, `bootIdx_eq_iff_round_down`, `multinomial_index_cdf`, `poisson_factor`; `printed_round_up_bound_counterexample` |
| Corollary 1 | `(Y_(i_L), Y_(i_U))` has coverage `≤ 1 − α` | notFormalized, moderate (finding 1) | substitutes `isLeast_printed_iU`, `iL_le_Q_and_Q_le_iL_succ` |
| Conjecture 1 | KS distance to `Bin(N+1, q)` → 0 | notFormalized, remark; true by hand (finding 6) | substitute `poisson_N1_ne` |
| §4.2 text | binomial-index CI "coincides exactly" with AOS-CI | falseCounterexample, minor (finding 4) | `binom_index_ne_aos`; `binom_index_cover_above`, `binom_index_cover_below`, `binom_index_cover_ge` |
| Algorithm 2 | resampling two-sample bootstrap | definition; typo (nit) | none |
| Algorithm 3 | resampling-free two-sample bootstrap | partialProof, nit (finding 8) | `two_sample_index_indep` |
| §5.1, §5.2 | Monte Carlo coverage, timing | empirical | none |

## Findings

### 1. Corollary 1 is misstated (moderate)

The corollary defines `i_L = max{i : P(ψ ≤ i) ≤ α/2}` and `i_U = min{i : P(ψ ≥ i) ≥ 1 − α/2}`
and concludes that `(Y_(i_L), Y_(i_U))` "has coverage ≤ 1 − α". Two things are wrong.

- **The printed `i_U` is degenerate.** `P(ψ ≥ i)` decreases in `i`, so the printed set, if not empty,
  contains 1. When the index weights sum to 1, `i_U = 1` (`isLeast_printed_iU`), and the proof's
  `C^U ≤ Y_(i_U)` would put the bootstrap upper limit at the sample minimum. When Definition 1 leaves
  mass undefined (finding 5) the set can be empty: at `N = 1`, `q = 1/2`, `α = 0.05`,
  `P(ψ ≥ 1) = 1 − e⁻¹ < 0.975`. With `i_U = 1` and `i_L ≥ 1` the interval is empty, so the printed
  "coverage ≤ 1 − α" holds vacuously. The defect is in the definition and the proof.
- **The proof shows only containment,** `C^L ≥ Y_(i_L)` and `C^U ≤ Y_(i_U)`, and says that the result
  follows. Containment says nothing about coverage of the population quantile. The lower end is right:
  if every index has positive probability, the lower percentile index `Q` satisfies
  `i_L ≤ Q ≤ i_L + 1` (`iL_le_Q_and_Q_le_iL_succ`).

Two repairs of `i_U` are natural, and the paper does not settle which is meant:

- **Reading (a):** `i_U = min{i : P(ψ ≤ i) ≥ 1 − α/2}`, the percentile that Algorithm 1 returns.
- **Reading (b):** `i_U = min{i : P(ψ ≥ i) ≤ α/2}`, the mirror image of `i_L`. It keeps the printed
  upper-tail event and fits §4.2's "using α/2 in each tail". For a proper law it is (a) plus 1.

For continuous `F` the coverage is distribution-free, `P(i_L ≤ Bin(N, q) ≤ i_U − 1)` (`aos_coverage`).
Under the exact Poisson index law with `α = 0.05`:

| `N` | `q` | (a) pair | (a) coverage | (b) pair | (b) coverage |
|---|---|---|---|---|---|
| 20 | 1/2 | (5, 15) | 0.973 | (5, 16) | 0.988 |
| 41 | 9/10 | (32, 40) | 0.920 | (32, 41) | 0.981 |

So "≤ 1 − α" fails under both readings, and "≥ 1 − α" fails under (a). Under (b) the reviewer found
no under-coverage for `N` from 8 to 70 and `q` in {0.1, 0.25, 0.5, 0.75, 0.9}, skipping cases within
`10⁻⁴` of a threshold; that is numerical evidence, not a proof. With the binomial index law in place
of the exact one, (b) does give "≥ 1 − α" (finding 4), which suggests that the intended inequality is
"≥". The numbers in the table are float sums over the Poisson size
(`test_corollary1_exact_index_coverage`), not Lean.

The severity is moderate because the paper's later use of the corollary, that the one-sample bootstrap
interval is close to an order-statistic interval, survives. The verdict is `notFormalized` because no
Lean statement is about the coverage of the corollary's interval.

### 2. Theorem 1's second line has `q(n − 1) − r` (minor)

In the rounding-up term the statement prints `X_{<i} ≤ q(n − 1) − r`; the proof has
`q(n + 1) − r`, which is right. Counterexample (`printed_round_up_bound_counterexample`): `q = 1/2`,
`N = 2`, multiplicities `p = (1, 1)`, so `n = 2`, `q(n + 1) = 3/2`, `r = 1/2` and rounding up
targets position 2. Rank 2 is the bootstrap quantile, but `X_{<2} = 1 > q(n − 1) − r = 0`. Given
`S = 2`, the printed rounding-up term for rank 2 is 1/4 where the true value is 3/4
(`test_theorem1_printed_typo_changes_probability`).

With `q(n + 1) − r`, the events in all three printed cases are exact (`bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up`,
`bootIdx_eq_iff_round_down`), with no assumption on the data. The law of total probability that
turns these events into the printed sum over `n` is not in Lean. Two smaller points: `r` depends on `n` but
is pulled outside the sums (nit), and `Pᵢ > 0` is implied by the other two conditions (remark).
The printed pmf sums to `1 − P(no valid order statistic)`, not 1 (finding 5).

The closed form `P(ψ < i | S = n) = P(Bin(n, i/N) > k)` (`multinomial_index_cdf`) follows from
`ψₖ < i ⟺ k < X_{<i}` (`bootIdx_lt_iff`) and the count `#{f | #{t | f t < a} = m} = C(n,m) aᵐ
(N − a)^{n−m}` (`card_count_lt`). It is not in the paper. With `poisson_factor` it gives, by hand,
the exact CDF `H_N(i) = ∑ₙ Poi(N)(n) ∑_{k'} P(K' = k' | n) P(Bin(n, i/N) ≥ k')`, which the Python mirror
checks against brute-force enumeration of Poisson draws (`test_theorem1_poisson_brute_force`).

### 3. Eq. (1) prints `(1 − q)ⁱ` (minor)

The display is `∑_{i=r}^{s−1} C(N,i) qⁱ (1 − q)ⁱ`; the exponent should be `N − i`. For `N` independent
draws from a law with continuous CDF, `0 < q < 1`, and `1 ≤ r < s ≤ N`, `aos_coverage` proves
`P(Y_(r) < F⁻¹(q) < Y_(s)) = ∑_{r ≤ i < s} C(N,i) qⁱ (1 − q)^{N−i}`, and `aos_coverage_ge` draws the
paper's conclusion that the interval covers with probability at least `1 − α` when the sum is at least
`1 − α`. For three independent standard normal draws with `q = 1/3`, `r = 1`, `s = 2`, the coverage is
`4/9` and the printed sum is `2/3` (`aos_printed_wrong_gaussian`). `aos_count` and `aos_printed_wrong`
are the same facts as counts in a finite model (12 of 27 samples cover).

### 4. The binomial-index interval does not coincide with the AOS-CI (minor)

After Conjecture 1 the paper says that with the binomial approximation the interval of
Corollary 1 "coincides exactly with the AOS-CI using α/2 in each tail", so that "the coverage for
the one-sample CI is exactly bounded by construction". The introduction (end of §1) also says that for
one-sample problems the approach "exactly reproduces" the order-statistic intervals.
`Bin(N + 1, q)` describes the index and `Bin(N, q)` the count below the quantile. They differ by a
`Bernoulli(q)`, so the cutoffs can differ by one.

**The coincidence fails under both readings of `i_U`** (finding 1). At `N = 20`, `q = 1/2`,
`α = 1/20` the index pair is `(5, 15)` under (a) and `(5, 16)` under (b), and the equal-tailed AOS
pair is `(6, 15)` (`binom_index_ne_aos`). At `N = 10`, `q = 1/2`, `α = 1/10`, the witness in earlier
versions of this note, the AOS pair is `(2, 9)`, the index pair is `(2, 8)` under (a), and it is
`(2, 9)` under (b), so that case refutes the claim only under (a).

**The claim that coverage is bounded depends on the reading.**

- Under (a) the coverage falls on both sides of `1 − α`. `N = 20`, `q = 1/2`, `α = 1/20` gives
  `127585/131072 ≈ 0.973` (`binom_index_cover_above`), and `N = 58`, `q = 1/4`, `α = 1/20` gives
  `(8, 21)` and about 0.9495 (`binom_index_cover_below`).
- Under (b) the coverage is at least `1 − α` whenever `i_L ≥ 1` (`binom_index_cover_ge`), so the paper's
  "bounded by construction" is right. At `N = 58`, `q = 1/4` the pair is `(8, 22)` with coverage 0.9676.

These are exact rational statements in Lean, except for the values at `N = 10` and the 0.9676, which
are exact computations in the Python mirror.

### 5. Definition 1 can select a nonexistent order statistic (minor)

`g[q, n]` rounds `q(n + 1)` down to 0 when `q(n + 1) < 1`, and up to `n + 1` when
`q(n + 1) > n`. In a bootstrap sample of size `n` this happens with positive probability. With
`q = 1/100` and `n = 50`, rounding down (probability 49/100) gives index 0
(`small_sample_floor_rank_eq_zero`, the arithmetic only; the case `n + 1` is by hand).
Under the Poisson bootstrap with `N = 100`, `q = 0.01`, the mass with no valid order statistic is
about 0.035 (`test_def1_undefined_mass_q001_N100`), so Theorem 1's pmf sums to about 0.965 there.
`N = 100`, `q = 0.01` is in the grid of the paper's Figure 4. Algorithm 3's `Bin(Nₓ + 1, q)` can
likewise draw index 0 or `Nₓ + 1`, with probability `(1 − q)^{Nₓ+1} + q^{Nₓ+1}`, negligible at
the paper's `Nₓ = 10⁵`. The paper does not say what the estimator is in these cases, and I do not
propose a definition. The Lean results for Theorem 1's three cases assume only `1 ≤ k'`; for `k' > n`
both sides of each equivalence are false.

### 6. Conjecture 1 is true, and is an approximation (remark)

**The binomial law is not exact at `N = 1`, `q = 1/2`.** A valid order statistic exists there iff
`S ≥ 1`, so `H₁(1) = 1 − e⁻¹ ≈ 0.632`, while `G₁(1) = P(Bin(2, 1/2) ≤ 1) = 3/4`. Normalizing `H₁` to
a proper CDF gives 1, which is not `3/4` either. `poisson_N1_ne` proves that `1 − e⁻¹ ≠ 3/4`; the
reduction to `P(S ≥ 1)` is by hand and in the Python mirror. Whether the two laws differ for every `N`
and `q` I have not settled.

**The conjecture holds for every `q` in `(0, 1)`.** This proof is by hand, from the re-derivation
review of 2026-12-21, and is not in Lean. Let `A = X_{≤i} ~ Poi(i)` and `B = X_{>i} ~ Poi(N − i)`,
independent, `S = A + B`, and let `K'` be the randomly rounded value of `q(S + 1)`.

1. `ψ ≤ i` iff `A ≥ K'` and `1 ≤ K' ≤ S`. Since `P(1 ≤ K' ≤ S) → 1` and does not depend on `i`,
   `H_N(i) = P(W ≥ K' − qS) + o(1)` uniformly in `i`, where `W = A − qS = (1 − q)A − qB`. The threshold
   `K' − qS` lies in `(q − 1, q + 1)`, so it is negligible at scale `√N`.
2. `E W = i − qN` and `Var W = (1 − q)² i + q² (N − i) ≤ N`. Take a sequence `i = i_N` with
   `(i − qN)/√N → z` in `[−∞, ∞]`. If `z` is finite, then `i/N → q`, `Var W / N → q(1 − q)`, and the
   central limit theorem gives `H_N(i) → Φ(z/√(q(1 − q)))`. If `z = ±∞`, Chebyshev's inequality gives
   the limit 1 or 0.
3. `G_N(i)`, the CDF of `Bin(N + 1, q)`, has the same limit along the same sequence.
4. Choose `i_N` to attain `sup_i |H_N(i) − G_N(i)|`. Every subsequence has a further subsequence along
   which `(i_N − qN)/√N` converges in `[−∞, ∞]`, and there the difference tends to 0. So the supremum
   tends to 0. `H_N` need not be renormalized.

Numerically, using the exact mixture form, the KS distance is

| `q` | `N = 100` | `N = 1000` | `N = 5000` |
|---|---|---|---|
| 0.01 | 0.137 | 0.048 | 0.019 |
| 0.1 | 0.040 | 0.0115 | 0.0051 |
| 0.5 | 0.0012 | 0.00012 | 0.00002 |

so `KS · √N` is roughly constant for `q ≠ 1/2`, and the distance falls faster at the median. I
suspect a rate of `O((N q (1 − q))^{−1/2})` from a Berry–Esseen bound, and have not proved one.

### 7. Notational slips (nit)

Algorithm 2 step 2 has `y_{c,j}` for `y_{t,j}`; Algorithm 3 step 2 has `y_{c,(N_t)}` for
`y_{t,(N_t)}`; Corollary 1's proof writes `C^U_{ψ,α/2}` for `C^U_{ψ,1−α/2}`; Table 1's caption
lists "0.25, and, 0.25" for 0.5; §5.2 cites an undefined `sec:MC-coverage`.

### 8. Algorithm 3 with the exact index law (nit)

The paper says exact two-sample results follow by replacing the binomial with `p(ψ = i)`. This
is right, by hand: the control and treatment multiplicities are independent, so the joint law of
`(ψ_c, ψ_t)` is the product of the marginals, and the bootstrap difference in quantiles is
`y_t(ψ_t) − y_c(ψ_c)` (`boot_quantile_eq`). The Lean covers the independence step only, as a count at
fixed bootstrap sizes (`two_sample_index_indep`). The printed algorithm uses `Bin(Nₓ + 1, q)`, so it is
approximate, through Conjecture 1. The complexity count `O(max(B, N log N))` is right but not
formalized. The severity is for the subscript slip in finding 7.

## Not formalized

- Conjecture 1. Finding 6 proves it by hand. A Lean proof would need the central limit theorem along
  triangular arrays and the unconditional law of `ψ`; see "Upstream search".
- The unconditional sum over `n` in Theorem 1, with the rounding weights. The events, the
  conditional count (`multinomial_index_cdf`), and the Poisson factorization at a point
  (`poisson_factor`) are proved; the law of total probability over `S` is not.
- Any coverage claim for Corollary 1. Under the exact Poisson index law, coverage is checked
  numerically.
- Algorithm 3 beyond independence: the difference in quantiles, the percentile interval, and the
  binomial draws.
- Algorithm 2, the Monte Carlo study (§5.1), the timing study (§5.2) and the complexity counts.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| `aos_coverage`, `aos_coverage_ge` | The CDF of `F` is continuous, the draws are independent with law `F`, `0 < q < 1`, `1 ≤ r < s ≤ N` | No draw equals `F⁻¹(q)`, and `F(F⁻¹(q)) = q` | Stated in Section 2 |
| `aos_count` | `q = a/M`, uniform draws on `M` labels, no label at the quantile | Turns the probability into a count | Finite model; superseded by `aos_coverage` |
| `bootIdx_eq_iff_of_int`, `bootIdx_eq_iff_round_up`, `bootIdx_eq_iff_round_down` | `1 ≤ k'` | The target position must exist | Omitted by the paper (finding 5) |
| `bootList_map_sorted` | `y` nondecreasing on all of `ℕ` | Models the ordered sample; values past `N` are not used | Implied by the setting |
| `poisson_factor` | `0 < N` | Division by `Nⁿ` | Implied by the setting |
| `isLeast_printed_iU` | Weights sum to 1, `α ≥ 0` | `P(ψ ≥ 1) = 1` | The paper calls the law a pmf; it can fail (finding 5) |
| `iL_le_Q_and_Q_le_iL_succ` | `H` strictly increasing on `{0, …, N}`, `i_L ≤ N` | Gives `i_L ≤ Q` | "Every index has positive probability" is not in the paper; the witness is the uniform law on `{1, …, 100}` |
| `binom_index_cover_ge` | `i_L, i_U ≥ 1` | `Y_(0)` does not exist | Implied by the setting |

Before 2026-12-21, `iL_le_Q_and_Q_le_iL_succ` assumed `H` strictly increasing on all of `ℕ`, which no
CDF of an index on `{1, …, N}` satisfies, since such a CDF is constant from `N` on.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-21-schultzberg-ankargren-rederivation.txt`
(reviewer) and `2026-12-21-schultzberg-ankargren-fix.txt` in the same folder.

- **Law of an order statistic, for Eq. (1):** present.
  `TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid`
  (`TauCeti/Probability/Distributions/OrderStatistic/Basic.lean`) gives `P(X_(k) ≤ t)` as a binomial
  tail in `cdf μ t`. `aos_coverage` uses it twice, with `Measure.cdf_quantile`
  (`TauCeti/Probability/Quantile.lean`). The reviewer also names one-sided bounds in
  `PaperLib/Statistics/Nonparametric/QuantileConfidence.lean`
  (`Statistics.orderStatistic_quantile_confidence`); they are not used.
- **Poisson factorization and the mixture over `n`:** present.
  `TauCeti.Probability.bind_poissonMeasure_multinomialMeasure` and
  `TauCeti.Probability.restrict_pi_poissonMeasure_mul_weights`
  (`TauCeti/Probability/Distributions/Multinomial/Poisson.lean`). `poisson_factor` is the second at a
  single point with equal weights. It keeps its own short proof because it is stated for counts
  `ℕ → ℕ` over `range N`, as the rest of this folder is, while the upstream theorem is about measures on
  `ι → ℕ` for a finite type `ι` with weights in a `StdSimplex`. These are the starting point for
  formalizing Theorem 1's sum.
- **Ingredients for Conjecture 1:** present, with hypotheses not checked against this use.
  Lindeberg–Feller and Lyapunov central limit theorems
  (`PaperLib/Probability/CentralLimitTheorem/LindebergFeller.lean`), Berry–Esseen bounds
  (`PaperLib/Probability/CentralLimitTheorem/BerryEsseen/`), and Dini–Pólya
  `tendstoUniformly_of_monotone` (`PaperLib/Analysis/BoundedVariation/Helly/DiniPolya.lean`).
- **Law of a bootstrap quantile's index:** partial. `PaperLib/Statistics/Resampling/PoissonBootstrap.lean`
  has multiplicity weights and moments, and its declaration list shows nothing on quantile indices.
  `PaperLib/Statistics/Resampling/BootstrapPercentile.lean` matches "bootstrap percentile"; its title
  is about weak convergence and the delta method, and I did not read its statements.

## Statement grades

The back-translations are by a reviewer who read only the Lean. Those of `eq_1_continuous`,
`eq_1_interval`, `eq_1_counterexample_continuous`, `cor_1`, `sec_4_2_coincide`, and `sec_4_2_cover_ge`
were written by the agent that wrote those statements on 2026-12-21. A second reviewer then read
the six from the Lean and agreed with every grade, except that `cor_1` could also be graded side
result (`~/data/experiment-lib/logs/jrn-714/batch-1/new-statement-grades.md`).

```yaml
- alias: "eq_1"
  label: "Equation (1)"
  grade: "weaker"
  back_translation: |
    Notation used below. For counts p, cum p i is the number of draws with rank below i,
    bootList p N lists rank j repeated p j times (j from 0 to N-1), bootIdx p N k is its entry at
    0-indexed position k (N past the end), and for draws f, counts f j is the number of draws
    equal to j.
    For naturals N, M, a, r, s with a at most M and r at least 1: the number of f from N draws into
    M labels whose sorted sample has its entry at position r-1 below a and its entry at position
    s-1 at least a equals the sum over i from r to s-1 of C(N,i) a^i (M-a)^(N-i).
    This is a count in a uniform finite population, so q takes only the values a/M. No continuous F,
    general q, quantile, probability or confidence-interval conclusion is stated.
- alias: "eq_1_continuous"
  label: "Equation (1)"
  grade: "repair"
  back_translation: |
    Let mu be a probability law on the reals with continuous CDF F, X_1, ..., X_N independent with law
    mu on a measure space with measure P, 0 < q < 1, and r, s naturals with 1 <= r < s <= N. Let xi be
    the infimum of the x with q at most F(x). Then the P-probability that the r-th smallest of the X_i
    is below xi and the s-th smallest is above xi equals the sum over i from r to s-1 of
    C(N,i) q^i (1-q)^(N-i).
- alias: "eq_1_interval"
  label: "Equation (1)"
  grade: "repair"
  back_translation: |
    In the same setting, for real alpha: if the sum over i from r to s-1 of C(N,i) q^i (1-q)^(N-i) is
    at least 1 - alpha, then the probability that xi lies strictly between the r-th and the s-th
    smallest of the X_i is at least 1 - alpha.
- alias: "eq_1_counterexample"
  label: "Equation (1)"
  grade: "counterexample"
  back_translation: |
    With 3 draws from 3 labels, exactly 12 samples have their first order statistic below 1 and
    their second at least 1. The rational 12/27 equals the sum over i = 1 of
    C(3,i) (1/3)^i (2/3)^(3-i), and differs from the sum over i = 1 of C(3,i) (1/3)^i (2/3)^i.
    The population is the finite one on 3 labels, not a continuous F.
- alias: "eq_1_counterexample_continuous"
  label: "Equation (1)"
  grade: "counterexample"
  back_translation: |
    For the product of three standard normal laws, the probability that the smallest coordinate is
    below the 1/3-quantile of the standard normal and the middle coordinate is above it equals 4/9. The
    sum over i = 1 of C(3,i) (1/3)^i (1-1/3)^i equals 2/3.
- alias: "def_1_gap"
  label: "Definition 1"
  grade: "counterexample"
  back_translation: |
    The floor of (1/100)(50+1) is 0, and one minus its fractional part is 49/100. So at q = 1/100
    and size 50 the rounded-down target of Definition 1 is 0, drawn with probability 49/100.
    The statement is rational arithmetic; g, D and the estimator are not defined in it. Nothing is
    said about an index of n+1, and no corrected definition is given.
- alias: "alg_1"
  label: "Algorithm 1"
  grade: "matched"
  back_translation: |
    For every y from naturals to reals, counts p, N and k: the entry at position k of bootList p N
    mapped through y (default y N) equals y at bootIdx p N k. So the bootstrap order statistic is
    the original value at the bootstrap index.
- alias: "alg_1_sorted"
  label: "Algorithm 1"
  grade: "side result"
  back_translation: |
    If y is monotone on all naturals, then for all p and N the list bootList p N mapped through y is
    nondecreasing.
- alias: "thm_1"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    For all counts p, ranks i below N (0-indexed) and positions k: bootIdx p N k = i if and only if
    cum p i is at most k, p i is positive, and the number of draws of rank above i plus k+1 is at
    most cum p N. This is an equivalence of events for one fixed count vector. No Poisson law,
    probability mass function, rounding variable or sum over the bootstrap size is stated.
- alias: "thm_1_cdf"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For all p, N, k and i at most N: bootIdx p N k is below i if and only if k is below cum p i.
    This is an event identity for fixed p, not a distribution function.
- alias: "thm_1_case_int"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    Let n = cum p N, q rational, k' at least 1 with q(n+1) = k', and i below N. Then
    bootIdx p N (k'-1) = i if and only if X below i is at most q(n+1)-1, p i is positive, and X
    above i is at most (1-q)(n+1)-1. An event equivalence; no probability is stated.
- alias: "thm_1_case_ceil"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    Let n = cum p N, q rational, k' at least 1 with k' = floor(q(n+1))+1, i below N, and r the
    fractional part of q(n+1). Then bootIdx p N (k'-1) = i if and only if X below i is at most
    q(n+1)-r, p i is positive, and X above i is at most (1-q)(n+1)+r-2. No hypothesis r nonzero,
    no rounding variable, and no probability.
- alias: "thm_1_case_floor"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    Let n = cum p N, q rational, k' at least 1 with k' = floor(q(n+1)), i below N, and r the
    fractional part of q(n+1). Then bootIdx p N (k'-1) = i if and only if X below i is at most
    q(n+1)-r-1, p i is positive, and X above i is at most (1-q)(n+1)+r-1. No rounding variable
    and no probability.
- alias: "thm_1_counterexample"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For two ranks each drawn once: cum p 2 = 2, the entry at position 1 has rank 1, and it is false
    that cum p 1 is at most (1/2)(2-1) minus the fractional part of (1/2)(2+1). So one inequality of
    the printed rounding-up event excludes an outcome where rank 1 is selected. The printed
    probability mass function is not stated or refuted.
- alias: "thm_1_conditional"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For all n, N, k and i at most N: the number of maps f from n draws into N ranks with
    bootIdx (counts f) N k below i equals the sum over m from k+1 to n of C(n,m) i^m (N-i)^(n-m).
    A count at fixed size n, with no rounding and no Poisson weights.
- alias: "thm_1_poisson"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For all counts p and positive N, with n the sum of p j over j below N: the product over j of the
    Poisson(1) mass at p j equals the Poisson(N) mass at n times multinomial(n; p) / N^n. No sum
    over n and no conditional law is stated.
- alias: "cor_1_counterexample"
  label: "Corollary 1"
  grade: "substitute"
  back_translation: |
    For real weights w with sum over j from 1 to N equal to 1, and alpha nonnegative: 1 is the least
    i at least 1 whose tail sum from i to N is at least 1 - alpha/2. So the printed i_U is 1. No
    interval or coverage is stated, and coverage at most 1 - alpha is not refuted.
- alias: "cor_1"
  label: "Corollary 1"
  grade: "substitute"
  back_translation: |
    Let H map naturals to reals, N a natural, H strictly increasing on 0, ..., N, c real, and iL, Q
    naturals with iL at most N, H(iL) at most c, c below H(iL+1), c at most H(Q), and H(j) below c for
    all j below Q. Then iL is at most Q and Q is at most iL+1.
    H is any such function; it is not tied to the index law of Theorem 1. No i_U, order statistic,
    interval or coverage is stated.
- alias: "conj_1_not_exact"
  label: "Conjecture 1"
  grade: "substitute"
  back_translation: |
    One minus the Poisson(1) mass at 0 differs from the Bin(2, 1/2) CDF at 1, that is,
    1 - exp(-1) differs from 3/4. That the left side is H_1(1) is not stated, and no limit is.
- alias: "sec_4_2_coincide"
  label: "Section 4.2, coincidence with the AOS-CI"
  grade: "counterexample"
  back_translation: |
    With F_n the CDF of Bin(n, 1/2) and a = 1/20: the greatest i with F_21(i) at most a/2 is 5; the
    least i with F_21(i) at least 1-a/2 is 15; the least i >= 1 with 1-F_21(i-1) at most a/2 is 16; the
    greatest r >= 1 with F_20(r-1) at most a/2 is 6; the least s >= 1 with 1-F_20(s-1) at most a/2 is 15.
    So for N = 20 the binomial index gives (5, 15) or (5, 16), according to how the upper index is
    defined, and the equal-tailed order-statistic interval gives (6, 15).
- alias: "sec_4_2_cover_above"
  label: "Section 4.2, coincidence with the AOS-CI"
  grade: "side result"
  back_translation: |
    With F_n the CDF of Bin(n, 1/2): F_21(5) is at most 1/40 and F_21(6) exceeds it; F_21(14) is
    below 39/40 and F_21(15) is at least 39/40; F_20(14) - F_20(4) = 127585/131072, which exceeds
    19/20. So the index pair is (5, 15) and P(5 to 14 of Bin(20, 1/2)) is above 0.95. That this
    probability is the interval's coverage is not part of the statement.
    The upper index is the least i with P(psi at most i) at least 39/40.
- alias: "sec_4_2_cover_below"
  label: "Section 4.2, coincidence with the AOS-CI"
  grade: "side result"
  back_translation: |
    With F_n the CDF of Bin(n, 1/4): F_59(8) is at most 1/40 and F_59(9) exceeds it; F_59(20) is
    below 39/40 and F_59(21) is at least 39/40; F_58(20) - F_58(7) is below 19/20. So the index
    pair is (8, 21) and P(8 to 20 of Bin(58, 1/4)) is below 0.95. That this probability is the
    interval's coverage is not part of the statement.
    The upper index is the least i with P(psi at most i) at least 39/40.
- alias: "sec_4_2_cover_ge"
  label: "Section 4.2, coincidence with the AOS-CI"
  grade: "side result"
  back_translation: |
    For every natural N, rational q in [0,1], rational alpha, and iL, iU at least 1, with F_n the CDF of
    Bin(n, q): if F_(N+1)(iL) is at most alpha/2 and 1-F_(N+1)(iU-1) is at most alpha/2, then
    F_N(iU-1) - F_N(iL-1) is at least 1-alpha. That is, if psi ~ Bin(N+1, q) has P(psi at most iL) and
    P(psi at least iU) both at most alpha/2, then Bin(N, q) lies in iL, ..., iU-1 with probability at
    least 1-alpha (for iL at most iU). That this is the coverage of an interval is not stated.
- alias: "alg_3"
  label: "Algorithm 3"
  grade: "weaker"
  back_translation: |
    For all sizes n_c, n_t, N_c, N_t, positions k_c, k_t and ranks a, b: the number of pairs of draw
    maps (f, g) with bootstrap index a for f and b for g equals the number of such f times the number
    of such g. Independence is built into the product sample space. No difference in quantiles,
    percentile interval, Poisson size or agreement with the resampling algorithm is stated.
```

## Proof sketches

```yaml
- label: "Equation (1)"
  sketch: |
    For continuous `F`, no draw equals `ξ = F⁻¹(q)` almost surely, so the event `Y_(r) < ξ <
    Y_(s)` is `{Y_(r) ≤ ξ}` minus the smaller event `{Y_(s) ≤ ξ}`. TauCeti's
    `measureReal_setOf_orderStatistic_le_iid` gives each probability as a binomial tail with
    success probability `F(ξ)`, which is `q` by `Measure.cdf_quantile`, and subtracting the tails
    leaves the terms `r ≤ i < s` (`aos_coverage`). The interval claim `aos_coverage_ge` is a
    rewrite. For three standard normal draws, `q = 1/3`, `r = 1`, `s = 2`, this gives `4/9`, while
    the printed sum with `(1 − q)ⁱ` is `2/3` (`aos_printed_wrong_gaussian`). The finite-model
    versions `aos_count` and `aos_printed_wrong` count draws below the quantile with
    `card_count_mem`.
- label: "Definition 1"
  sketch: |
    A direct floor computation shows that `⌊(1/100) · 51⌋ = 0`, so with `q = 1/100` and `n = 50`
    rounding down, which has probability `49/100`, asks for order statistic 0. No such order
    statistic exists, and the definition does not say what to return.
- label: "Algorithm 1"
  sketch: |
    The bootstrap sample of values is the list of bootstrap ranks mapped through `y`, so its
    `k`-th entry is `y (bootIdx p N k)` (`boot_quantile_eq`). The rank list is sorted by induction
    on `N`, since rank `N` is appended after all smaller ranks (`bootList_sorted`). For monotone
    `y` the value list is therefore sorted too (`bootList_map_sorted`), so that entry is the
    `k`-th bootstrap order statistic.
- label: "Theorem 1"
  sketch: |
    Induction on `N` shows that the `k`-th bootstrap rank is below `i` exactly when more than `k`
    draws have rank below `i` (`bootIdx_lt_iff`). Applying this at `i` and `i + 1`, and using that
    the draws up to rank `i` and those above it total `n`, gives the three conditions on rank `i`
    (`bootIdx_eq_iff_three`); the three rounding cases are the same bounds rewritten over `ℚ`. The
    printed rounding-up bound `q(n − 1) − r` fails for `q = 1/2` and counts `(1, 1)`. Given `S =
    n`, `card_count_lt` shows by induction on `n` that the number of draws below rank `i` is
    binomial, which gives `multinomial_index_cdf`, and `poisson_factor` splits the product of
    Poisson masses into a Poisson mass for `n` times a multinomial mass. The sum over `n` with
    random rounding is not assembled into the printed probability mass function.
- label: "Corollary 1"
  sketch: |
    This is not a proof of the corollary. For weights on `{1, …, N}` with total 1, the tail sum
    from 1 is 1, so the printed `i_U`, a minimum over `i ≥ 1`, equals 1 (`isLeast_printed_iU`).
    The lower-end step `i_L ≤ Q ≤ i_L + 1` follows by two contradictions: `Q < i_L` would
    contradict strict monotonicity of `H` on `{0, …, N}`, and `Q > i_L + 1` would contradict the
    minimality of `Q`. Neither statement concerns the upper end or coverage.
- label: "Conjecture 1"
  sketch: |
    This is not a proof of the conjecture. At `N = 1`, `q = 1/2`, the index distribution function
    at 1 is `1 − P(S = 0) = 1 − e⁻¹`, while the binomial one is `3/4`; equality would force `e =
    4` (`poisson_N1_ne`). The identification of `H₁(1)` with `P(S ≥ 1)` is by hand.
- label: "Section 4.2, coincidence with the AOS-CI"
  sketch: |
    The counterexample is an exact rational evaluation of the CDFs of `Bin(21, 1/2)` and `Bin(20,
    1/2)` around each cutoff, and monotonicity of the CDF (`binCdf_mono`) turns the brackets into
    the greatest and least indices. At `α = 1/20` the index pair is `(5, 15)` or `(5, 16)`, for
    the two readings of `i_U`, and the order-statistic pair is `(6, 15)`. The printed argument
    fails because the index is `Bin(N + 1, q)` and the count below the quantile is `Bin(N, q)`.
    For coverage, `i_U = min{i : P(ψ ≤ i) ≥ 1 − α/2}` gives values above `1 − α` at `N = 20` and
    below it at `N = 58`, by direct evaluation. With `i_U = min{i : P(ψ ≥ i) ≤ α/2}`, conditioning
    on one trial (`binCdf_succ_succ`) shows that `P(Bin(N, q) < i_L) ≤ P(ψ ≤ i_L)` and `P(Bin(N,
    q) ≥ i_U) ≤ P(ψ ≥ i_U)`, so the coverage is at least `1 − α` (`binom_index_cover_ge`).
- label: "Algorithm 3"
  sketch: |
    For fixed bootstrap sizes, the pairs of draws whose control index is `a` and treatment index
    is `b` form a product set, so their number is the product of the two one-group counts
    (`two_sample_index_indep`). This is the independence of the two indices. The statement does
    not involve the binomial draws of the printed algorithm, the difference in quantiles, or the
    interval.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SchultzbergAnkargren.Paper` and
  `scripts/axcheck.sh SchultzbergAnkargren` (27 of 27 aliases) pass.
- The Python mirror passes. It does not replace the Lean: its Poisson sums use floats.
- Reviews on 2026-12-21: a re-derivation from the LaTeX, and a back-translation by a reviewer who read
  only the Lean. The Lean statements added or changed in response have not had a second review.
- Not checked: the Gibbons citation for Eq. (1), and the paper's Monte Carlo and timing results.
