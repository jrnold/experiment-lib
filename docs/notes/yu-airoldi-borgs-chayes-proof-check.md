# Proof check: Yu, Airoldi, Borgs & Chayes, "Estimating Total Treatment Effect in Randomized Experiments with Unknown Network Structure" (PNAS 119(44), 2022; arXiv:2205.12803v2)

Lean: `ExperimentLib/Papers/YuAiroldiBorgsChayes/` (namespace `YuAiroldiBorgsChayes`), sorry-free,
standard axioms only (`scripts/axcheck.sh YuAiroldiBorgsChayes`: `propext`, `Classical.choice`,
`Quot.sound`). Built by the `ExperimentLib.Papers.YuAiroldiBorgsChayes.+` glob in `lakefile.toml`.
Python mirror: `tests/test_exact_yu_airoldi_borgs_chayes.py` (exact `Fraction` enumeration, 69
tests). Linear: JRN-640.

Read from: LaTeX source. `src/arxiv_main_updated.tex` of arXiv v2 (under
`~/data/experiment-lib/papers/2205.12803/`), read on 2026-12-24 for the outline and the reviews. How
the original check read the paper is unrecorded. **The published PNAS version was not read**, so every
finding is about arXiv v2, and some may have been corrected in print.

## Summary

The paper's main message holds. Given the average baseline, the estimator
`(1/p)(mean Y − mean α)` is unbiased under any design with equal marginal treatment
probabilities. Under complete randomization its variance is `(1 − p)/(p(n − 1))` times the
population variance of the influences `L_i`. The unbiasedness theorems, the variance formulas of
Sections 7 and 8, and the appendix's general variance under complete and cluster randomization are
proved in Lean, some of them after a correction.

Eight statements are false as printed. Each entry says what the finding rests on.

1. **Theorem 2 has a sign error (major; Lean).** The printed estimator is
   `(1/n) Σ (z_i/E z_i − (1 − z_i) ρ_i / E[1 − z_i]) (Y_i − α_i)`. The unbiased one has `+`.
   The paper's own proof derives `v_i = +ρ_i/(n E[1 − z_i])`, and Corollary 3 follows only from
   the `+` sign. Two units, one edge, and complete randomization treating one unit give mean `−1/2`
   for the printed estimator and `1/2 = TTE` for the corrected one (the values are from the test;
   Lean proves that the printed estimator is biased and the corrected one is not).
2. **Theorem 1's last sentence is false (moderate; Lean).** It says no unbiased individually weighted
   linear estimator exists on a fully connected network. The all-or-nothing design (everyone treated
   with probability `q`, nobody otherwise) with the Horvitz–Thompson weights is unbiased on any
   network. The repair: on a connected network an unbiased estimator exists if and only if the
   design is all-or-nothing almost surely and `0 < E z_i < 1`. The finding depends on there being no
   hard budget. If every realized treated fraction had to be at most some `p < 1`, nobody could ever
   be treated on a connected network and the sentence would be true. The theorem names no budget, and
   the introduction asks only for a low expected number of treated units. Insight 1 in the conclusion
   ("any unbiased estimate must use knowledge of the network") fails for the same reason.
3. **The comparison of cluster and complete randomization in Section 8.0.2 is false (moderate;
   Lean).** The paper says that if `d_max` is constant and `T` is asymptotically smaller than `n`,
   "then the variance under cluster randomized design is larger than the variance under completely
   randomized design." Take clusters made of pairs with direct effects `1` and `−1`. Every cluster
   then has the same average influence, so the cluster-randomized variance is `0`, while complete
   randomization has variance `(1 − p)/(p(n − 1)) > 0`. For `n = 8`, `T = 4`, and `p = 1/2` that is `0`
   against `1/7`. Lean proves it along a sequence with `T = 2(s + 1)` clusters of `s + 1` pairs, so
   `T/n → 0`, with no edges or with every out-degree equal to one.
   - It is not true on average either. Over a uniformly random partition into equal clusters, the mean
     cluster-randomized variance equals the completely randomized variance (hand derivation, checked by
     enumerating all partitions of six units; not in Lean). `L'_τ` is then the mean of a simple random
     sample of `n/T` influences, so the expected population variance of `L'` is `(T − 1)/(n − 1)` times
     that of `L`, which cancels the change from `n − 1` to `T − 1` in the denominator.
   - What the paper's argument supports is a comparison of bounds: `1/(pT)` exceeds `1/(pn)`, and the
     worst case over bounded influences is worse for clusters (checked for `n = 8`, `T = 4`: `1/3`
     against `1/7`). The claim also holds when clusters group similar influences.
   - The paper's next sentences say how clusters can help: "When `d_max` may be large or even growing
     with `n` then the variance might be improved by using cluster randomized design with an optimal
     choice of clusters. [...] the variance would be minimized by splitting large influence
     individuals across different clusters, and grouping them with low influence individuals, in order
     to try to even out the average influence of each cluster." That is the mechanism of the
     counterexample. It does not need a large `d_max`, because direct effects vary too.
4. **The appendix D.1 variance under complete randomization is missing a factor 2 (moderate;
   Lean).** The `L–H` term should read
   `2 (1 − p) p (np − 1)/((n − 1)(n − 2)) · (n Σ_{j<k} (L_j + L_k) H_jk − 2 Σ L_i S)`, with
   `S = Σ_{j<k} H_jk`. The general display carries the 2, and it is lost when the moments are
   substituted.
5. **The appendix D.2 cluster formula is wrong as printed (moderate; Lean).** Its first term uses
   `L'_τ` instead of `L'_τ + H'_ττ` in the squared mean (four clusters with one edge inside a
   cluster: `1/3` printed against `1/4`). Its pair coefficients `H'_ττ' + H'_τ'τ` either multiply
   every `H–H` term by 4 or drop the `L–H` factor 2, depending on how `H'` is read (one edge between
   two clusters: `35/36` or `17/36` printed against `5/9`). Lean proves both inequalities; the values are
   from the test. The corrected statement, also proved, is the corrected D.1 formula at cluster level.
6. **The appendix D.3 cluster-stratified formulas are wrong as printed (moderate; exact enumeration
   in Python, not Lean).** With `c = (1 − p)p(np − 1)/((n − 1)(n − 2))`, all quantities taken in
   cluster `τ`:
   - the decomposition omits the factor 2 on `Σ Cov(A_τ, B_ττ')`;
   - in `Var A_τ` the `L–H` term `2c(n Σ_{i<j} L_i H_ij − Σ L_i Σ_{i<j} H_ij)` should be
     `2c(n Σ_{i<j} (L_i + L_j) H_ij − 2 Σ L_i Σ_{i<j} H_ij)`;
   - `Cov(A_τ, B_ττ')` prints the term `−2(np − 1)/(n − 2) Σ H Σ H` twice, and is right with one copy;
   - `Var B_ττ'` is right, and so is `Cov(B_ττ', B_ττ'')` once `H_ih` in its last sum is read as
     `H_jh`.

   The errors in `Var A_τ` and `Cov(A_τ, B_ττ')` vanish when one unit of the cluster is treated.
7. **The variance bound in Section 8.0.1 is off by one (minor; Lean).** The paper bounds the
   population variance of the influences by `B² d_max²`. The correct bound is `B²(d_max + 1)²`,
   because the direct effect adds one. For every `d`, two complete groups of `d + 1` units with all
   effects `B` in one and `−B` in the other have out-degree `d` and population variance
   `B²(d + 1)²`, so the printed bound fails, and the corrected one is attained, at every `d_max`.
8. **The bound in Section 8.0.2 has the same slip (minor; Lean).** `B² (max_τ d̄_τ)²` should be
   `B² (max_τ d̄_τ + 1)²`. The same example, with the two groups as clusters, shows that the printed
   bound fails at every average out-degree.

Smaller points, none in a numbered result:

- **Linear contagion display, Section 2 (nit; test).** With `C_{ki} = c_{ki}`, the outcomes are
  `(I − Cᵀ)⁻¹(a + diag(b) z)`. The paper prints `C` for `Cᵀ`, which reverses every edge.
- **First display of the model (nit; read off).** It omits `z_i` and `z_k` and includes `k = i`. The
  second display is right.
- **Appendix C (nit; read off).** The text says that the average baseline of the treated individuals is
  replaced by the population average. The display replaces that of the control individuals.
- **Section 8.0.3 advice (remark; hand derivation and test).** The saturation design is said to improve
  on complete randomization when the average within-cluster variance is significantly smaller than the
  population variance. How much smaller depends on the cluster sizes. Random matched pairs have an
  average within-pair variance of `n/(2(n − 1))`, about half, of the population variance, and on average
  no gain.
- **Insight 3 (remark; test).** "Approximately Gaussian" for large populations needs a condition on the
  influences. On a star with bounded effects the estimator takes two values. The insight does not
  repeat the bounded out-degree that Insight 4 assumes.
- **Theorem 7's proof (remark; Lean).** The first two constraints do not force `w_i = v_i = 0` when
  `E z_i` is `0` or `1`. The conclusion holds in that case too.

The conditions that the estimators presuppose (nonzero denominators) and the ones the model imposes
(no self-edges) are in the "Assumption ledger". They are not errors.

## Paper outline

```yaml
estimand: |
  \TTE = \tfrac{1}{n} \textstyle\sum_{i \in [n]} (Y_i({\bf 1}) - Y_i({\bf 0})); appendices B and C: ATE and AIE
settings:
  general:
    random: "the treatment vector z only"
    fixed: "n, the network cE, alpha, beta, gamma"
    law: "an arbitrary randomized design"
    results: ["Theorem 1", "Display after Theorem 1", "Theorem 2", "Corollary 3", "Section 7", "Section 8", "Theorem 4", "Theorem 6", "Theorem 7", "Theorem 8", "Appendix D (decomposition)", "Appendix D (general variance)", "Appendices B and C (approximations)"]
  bernoulli:
    random: "z"
    fixed: "as above"
    law: "independent Bernoulli assignment"
    results: ["Corollary 5"]
  crd:
    random: "the treated set"
    fixed: "as above"
    law: "uniform over subsets of size pn"
    results: ["Section 8.0.1 (complete randomization)", "Section 8.0.1 (variance bound)", "Appendix D.1 (moments)", "Appendix D.1 (variance)"]
  cluster:
    random: "the treated clusters"
    fixed: "as above, with the partition into T clusters"
    law: "uniform over subsets of pT clusters, each cluster treated or not as a whole"
    results: ["Section 8.0.2 (cluster randomization)", "Section 8.0.2 (variance bound)", "Section 8.0.2 (design comparison)", "Appendix D.2 (cluster randomization)"]
  saturation:
    random: "the treated set within each cluster"
    fixed: "as above, with clusters and p_tau"
    law: "independent complete randomization of p_tau n_tau units in each cluster"
    results: ["Section 8.0.3 (saturation design)", "Section 8.0.3 (design advice)", "Appendix D.3 (stratified randomization)"]
results:
  - label: "Model (heterogeneous additive network effects)"
    kind: "assumption"
    source: "own"
    statement: |
      As we consider the randomized experiment setting, we assume that the treatment vector $\bz$ is sampled from a prescribed distribution as determined by the experimental design; this distribution is referred to as the randomized design. In many practical applications, there is a limit on the fraction of individuals that can be assigned to the treatment group, whether because of a high cost for testing a new treatment, or due to safety considerations of limiting possible unknown adverse effects. Therefore, a desired solution involves proposing an estimator alongside a randomized design for which we can achieve consistent estimation while keeping the expected number of treated individuals low.
      The neighborhood interference assumption posits that an individual's outcome can only depend on the treatment assignments of its direct neighbors in a specified network $\cE$ \cite{UganderKarrerBackstromKleinberg13, SussmanAiroldi17}. We will furthermore assume that the network is unknown. The joint assumptions of additivity of main effects and interference effects as defined in \cite{SussmanAiroldi17} impose that the potential outcomes satisfy
      \[Y_i(\bz) = Y_i(0) + (Y_i(\be_i) - Y_i(0)) + \textstyle\sum_{k\in [n]} (Y_i(\be_k) - Y_i(0)).\]
      This enforces that the outcome of each individual is affected by an additive term for each treated individual in the population, but this additive network interference effects can be fully heterogenous for each pair of individuals.
      By letting $\alpha_i$ denote the individual baseline outcome $Y_i(0)$, $\beta_i$ denote the individual direct effect $(Y_i(\be_i) - Y_i(0))$ and $\gamma_{ki}$ denote the additive network interference effect over the directed pair $(k,i)$ given by $(Y_i(\be_k) - Y_i(0))$, it follows that the potential outcomes model is equivalently represented as
      \[Y_i(\bz) = \alpha_i + \beta_i z_i + \textstyle\sum_{k \in [n]} \gamma_{ki} z_k.\]
      This model trivially satisfies the neighborhood interference assumption with respect to  the network edge set $\cE$ defined as the set of pairs $(k,i)$ where $\gamma_{ki} \neq 0$. The total number of model parameters is $2n + |\cE|$. Without imposing constraints on the sparsity of $\cE$, $|\cE|$ could be as large as $n (n-1)$.
      Our model assumes a finite population of size $n$ with arbitrary values for $\alpha_i, \beta_i, \gamma_{ki}$. Since the model allows for any abitrary values, it also can capture a model in which these unknown parameters are generated from an underlying stochastic process, with respect to which the parameters across individuals could be correlated. For example, in an application such as estimating the efficacy of a vaccine, an underlying network mediates the spread of the epidemic under both control and treatment scenarios. If $\{s_i\}_{i \in [n]}$ describes the initial seeds of an infection, and $T_{ji}$ describes the accumulated transmission (potentially over multiple hopes of the network) from a seed $j$ to individual $i$, then the baseline outcomes would take the form of $\alpha_i = \sum_{j \in [n]} T_{ji} s_j$. The baseline parameters $\alpha_i$ are thus correlated with respect to the shared dependence on the random initial seeds $s_j$, but as the baseline parameters are assumed to be indepedent from the treatment assignments, our results will still hold. In particular, our analysis considers the randomness of the outcomes with respect to the treatment vector $\bz$ conditioned on the realized baseline parameters $\alpha_i$, treating them as constant.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether a self-pair (i,i) can be an edge of cE"
        reading: "no: cE has no self-pairs, gamma_{ii} = 0, and out-degree does not count i"
        evidence: "the model paragraph bounds |cE| by n(n-1), and the AIE display equates Y_i(e_{[n] minus i}) - Y_i(0) with the sum over cE; the displayed sum over all k in [n] reads the other way"
      - choice: "whether the network is known to the estimator"
        reading: "unbiasedness must hold for every parameter configuration supported on cE; the weights may not use cE"
        evidence: "the Theorem 1 proof matches coefficients for any configuration"
  - label: "Definition (TTE)"
    kind: "definition"
    source: "own"
    statement: |
      There are many potential estimands of interest; we focus on the total treatment effect (TTE), defined as the difference between the average outcome if all individuals were treated and the average outcome if nobody were treated.
      \[\text{TTE} := \tfrac{1}{n} \textstyle\sum_{i \in [n]} (Y_i({\bf 1}) - Y_i({\bf 0})),\]
      where ${\bf 1}$ denotes the vector of all ones and ${\bf 0}$ denotes the vector of all zeros. Under heterogeneous additive network effects, the TTE estimand takes value
      \[\TTE = \tfrac{1}{n}\left(\textstyle\sum_i \beta_i + \textstyle\sum_{ki} \gamma_{ki}\right).\]
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Definition (linear estimator)"
    kind: "definition"
    source: "own"
    statement: |
      \[ \est(\bw,\bv) = \textstyle\sum_{i \in [n]} \left(w_i z_i + v_i (1 - z_i)\right) Y_i(\bz), \]
      where the weights $\bw = (w_1, w_2, \dots w_n)$ and $\bv = (v_1, v_2, \dots v_n)$ are deterministic and not a function of the treatment $\bz$. Most notably, the weight $w_i$ or $v_i$ are only selected based on whether individual $i$ is treated or not, and does not depend on the treatment configuration of its neighbors.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Definition (baseline-adjusted estimator)"
    kind: "definition"
    source: "own"
    statement: |
      Let's first assume that we have access to the full individual baselines; it follows naturally to then subtract the baseline $\alpha_i$ from the measurement $Y_i(\bz)$ to remove all contributions of the baseline effects from the linear estimator, resulting in
      \[ \est_{-\alpha}(\bw,\bv) = \textstyle\sum_{i \in [n]} \left(w_i z_i + v_i (1 - z_i)\right) (Y_i(\bz) - \alpha_i).\]
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (linear estimator)"]
    readings: []
  - label: "Treatment budget"
    kind: "assumption"
    source: "own"
    statement: |
      As there are still many different randomized treatment designs one could use, we compare the variance of our proposed estimator under some commonly used randomized designs. Let $p$ denote the treatment budget, such that the size of the treatment group can be at most $p$ fraction of the population.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the budget p < 1 is a hard cap on every realized treatment group, a bound in expectation, or motivation only, and whether it is in force in Theorem 1"
        reading: "not in force in Theorem 1, whose statement names no budget"
        evidence: "the introduction speaks of the expected number of treated individuals; under a hard cap the last sentence of Theorem 1 would hold, so the choice changes its truth"
  - label: "Definition (influence)"
    kind: "definition"
    source: "own"
    statement: |
      We define the ``influence'' of individual $i$ on the estimate as
      \[L_i = \beta_i + \sum_{k \in [n]} \frac{\E[z_i] \gamma_{ik}}{\E[z_k]}.\]
      We refer to this as ``influence'' because $L_i$ captures the contribution that individual $i$ has towards the estimate $\widehat{\TTE}_{-\alpha}$ when $i$ is treated, including the interference effect it has on other individuals as well as the the direct effect it has on itself. $L_i$ does not depend on the realization of the treatment vector.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Design (complete randomization)"
    kind: "definition"
    source: "own"
    statement: |
      The completely randomized design generates the treatment assignment vector $\bz$ by selecting a subset of $pn$ units to treat uniformly at random out of the size $n$ population. This randomized design is commonly used in the classical setting without network interference. Due to the uniform sampling, $\E[z_i]=p$ for all $i \in [n]$, and
    inherits: []
    depends_on: []
    readings:
      - choice: "integrality of pn"
        reading: "pn is an integer"
        evidence: "a subset of pn units is selected"
  - label: "Design (cluster randomization)"
    kind: "definition"
    source: "own"
    statement: |
      The cluster randomized design partitions the population into clusters, and all individuals in each cluster are either jointly placed in the treatment group or the control group. This is also referred to in the literature as block randomized design, where blocks refer to clusters. The treatment assignment vector is generated by selecting a subset of $pT$ clusters to treat uniformly at random amongst the $T$ clusters. In contrast to completely randomized design, the treatment of individuals within a cluster are perfectly correlated. This randomized design is commonly used in the network interference setting, where the clusters are additionally constructed to minimize edges across clusters, so that an individual and its local neighbors are jointly assigned to treatment or control as much as possible. In our setting, we do not require such conditions on the construction of the clusters, and thus our clusters may not correspond to tightly connected communities in the network.
      The probability an individual is treated is equal to the probability that the cluster it belongs to is treated. Due to the uniform sampling across the clusters, it follows that $\E[z_i]=p$ for all $i \in [n]$. Let $T$ denote the number of clusters, assuming clusters of uniform size $n/T$ for simplicity. Let $\pi:[n] \to [T]$ denote the mapping that assigns individuals to clusters. Let $L'_{\tau}$ denote the average value of the influence terms within cluster $\tau$,
      $L'_{\tau} = \frac{T}{n}\textstyle\sum_{i: \pi(i) = \tau} L_i$.
    inherits: ["Treatment budget"]
    depends_on: []
    readings: []
  - label: "Design (saturation)"
    kind: "definition"
    source: "own"
    statement: |
      The saturation randomized design also assumes that the population is partitioned into clusters, but instead each cluster is treated at a specified saturation level, specifying the percentage of individuals in that cluster that are treated. This is also referred to as a cluster stratified randomized design. For a cluster $\tau$, let $p_{\tau}$ denote the fraction of individuals treated in cluster $\tau$, satisfying $\sum_{\tau \in [T]} n_{\tau} p_{\tau} = np$. Let $T$ denote the number of clusters, and let $\pi:[n] \to [T]$ map individuals to clusters. Let $n_{\tau} = |{i: \pi(i) = \tau}|$ denote the size of cluster $\tau$.  Treatment across different clusters are assigned independently. For each cluster $\tau$, a set of $p_{\tau} n_{\tau}$ individuals within the cluster are selected uniformly at random to be treated. Let $V_{\tau}$ denote the variance of the influence terms within cluster $\tau$,
      \[V_{\tau} = \frac{1}{n_{\tau}} \sum_{i: \pi(i) = \tau} L_i^2 - \Big(\frac{1}{n_{\tau}}\sum_{i: \pi(i) = \tau} L_i\Big)^2.\]
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Definition (ATE)"
    kind: "definition"
    source: "own"
    statement: |
      \[\ATE := \frac{1}{n}\sum_{i \in [n]} (Y_i({\bf e}_i) - Y_i({\bf 0}))
      = \frac{1}{n}\sum_{i \in [n]}\beta_i,\]
      where ${\bf e}_i$ is the standard basis vector with 1 at component $i$ and zero elsewhere.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Definition (AIE)"
    kind: "definition"
    source: "own"
    statement: |
      \[\AIE := \frac{1}{n}\sum_{i \in [n]} (Y_i({\bf e}_{[n] \setminus \{i\}}) - Y_i({\bf 0}))
      = \frac{1}{n}\sum_{(k,i) \in \cE} \gamma_{ki},\]
      where ${\bf e}_{\mathcal{S}}$ denotes the $n$-dimensional vector where ${\bf e}_{\cS}(x) = 1$ for $x \in \cS$ and ${\bf e}_{\cS}(x) = 0$ for $x \notin \cS$.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: []
    readings: []
  - label: "Definition (Appendix D, L and H)"
    kind: "definition"
    source: "own"
    statement: |
      Consider the individually weighted linear weighted estimator of the form
      \[\est(\bw,\bv) = \sum_{i \in [n]} (w_i z_i Y_i(\bz) + v_i (1-z_i) Y_i(\bz)),\]
      where $w_i$ and $v_i$ are not functions of the treatment vector $\bz$. When we have baseline estimates available, we would instead subtract them from the outcomes when designing the estimator resulting in
      \[ \est_{-\alpha}(\bw,\bv) = \textstyle\sum_{i \in [n]} \left(w_i z_i + v_i (1 - z_i)\right) (Y_i(\bz) - \alpha_i).\]
      The variance of $\est_{-\alpha}(\bw,\bv)$ will in fact follow from our calculations of the variance of $\est(\bw,\bv)$ with the simplifying condition that all baseline parameters $\alpha_i$ will be set to zero in the variance calculations since we have already subtracted them from the outcomes in the estimator $\est_{-\alpha}(\bw,\bv)$. As such we provide the calculations for the variance of $\est(\bw,\bv)$ as this is strictly more general.
      We define the following expressions
      \[L_i = (w_i - v_i) \alpha_i + w_i \beta_i +  \sum_{k \in [n]} v_k \gamma_{ik} \Ind((i,k) \in \cE) \]
      \[H_{ij} = (w_i - v_i) \gamma_{ji} \Ind((j,i) \in \cE) + (w_j - v_j) \gamma_{ij} \Ind((i,j) \in \cE).\]
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (linear estimator)"]
    readings: []
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:TTE}
      Under heterogeneous additive network effects, any unbiased individually weighted linear estimator for total treatment effect must have the form
      \[ \widehat{\TTE} = \frac{1}{n}\sum_{i \in [n]} \left(\frac{z_i}{\E[z_i]} - \frac{1 - z_i}{\E[1-z_i]}\right) Y_i(\bz), \]
      and the randomized design must satisfy $\Prob(z_k = z_i) = 1$ for all $(k,i) \in \cE$.
      As a result, there does not exist an unbiased individually weighted linear estimator for the total treatment effect if the network is fully connected.
      \end{theorem}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (TTE)", "Definition (linear estimator)"]
    readings:
      - choice: "meaning of fully connected"
        reading: "the complete graph"
        evidence: "usual meaning; the last sentence is stated for it, and a connected network is a stronger claim"
      - choice: "whether all-or-nothing designs are excluded"
        reading: "not excluded"
        evidence: "no hypothesis of the theorem excludes them; a hard budget p < 1 (see Treatment budget) would"
  - label: "Display after Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      When the conditions for unbiasedness are not satisfied, the bias of the above simple estimator will scale with the average network effect across the edges between the treated and control groups, given by the expression
      \[\E[\widehat{\TTE}] - \text{TTE} = \tfrac{1}{n}\textstyle\sum_{(k,i) \in \cE} \left(\tfrac{\Cov[z_i, z_k]}{\Var[z_i]} - 1\right) \gamma_{ki}.\]
      If the randomized design produces high correlation in treatments across pairs of connected individuals in the network, then $\E[\widehat{\TTE}]$ is close in expectation to the total treatment effect. If the design enforces independence of treatments across edges in the network, then $\E[\widehat{\TTE}]$ only captures the direct treatment effects and not the network effects.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "which estimator"
        reading: "the Horvitz-Thompson form of Theorem 1, with 0 < E z_i < 1"
        evidence: "the text says the above simple estimator"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:TTE_2}
      Under heterogeneous additive network effects, for any randomized design such that $\frac{\Prob(z_k = 0 ~|~ z_i = 1)}{\Prob(z_k = 1 ~|~ z_i = 0) } = \rho_i$ for all $(k,i) \in \cE$ for some values of $\{\rho_i\}_{i \in [n]}$, the following estimator
      \[ \widehat{\TTE}_{-\alpha} = \frac{1}{n}\sum_{i \in [n]} \left(\frac{z_i}{\E[z_i]} - \frac{(1 - z_i)\rho_i}{\E[1-z_i]}\right) (Y_i(z) - \alpha_i), \]
      produces an unbiased estimate for the total treatment effect.
      \end{theorem}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (TTE)", "Definition (baseline-adjusted estimator)"]
    readings:
      - choice: "degenerate propensities"
        reading: "0 < E z_i < 1, and the ratio condition read with its denominator nonzero"
        evidence: "the estimator divides by E z_i and E[1 - z_i]"
  - label: "Corollary 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary} \label{thm:TTE_corr}
      For any randomized design such that $\E[z_i] = \E[z_k]$ for all $(k,i) \in \cE$, the following simple estimator
      \[\widehat{\TTE}_{-\alpha}  = \frac{1}{n}\sum_{i \in [n]} \frac{Y_i(\bz) -  \alpha_i}{\E[z_i]}\]
      produces an unbiased estimate for the total treatment effect under heterogeneous additive network effects.
      When  $\E[z_i] =p$ for all $i \in [n]$, the estimator further simplifies to
      \[\widehat{\TTE}_{-\alpha}  = \frac{1}{p} \Big(\frac{1}{n}\sum_{i \in [n]} Y_i(\bz) - \frac{1}{n} \sum_{i \in [n]} \alpha_i\Big).\]
      \end{corollary}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Theorem 2"]
    readings:
      - choice: "degenerate propensities"
        reading: "E z_i > 0"
        evidence: "the estimator divides by E z_i"
  - label: "Section 7"
    kind: "result"
    source: "own"
    statement: |
      \[\widehat{\TTE}_{-\alpha}  = \frac{1}{n}{\sum_{i \in [n]} }\frac{Y_i(\bz) -  \alpha_i}{\E[z_i]}.\]
      It is easy to verify that the bias of the estimator is given by
      \[\E[\widehat{\TTE}_{-\alpha}] - \text{TTE} = \tfrac{1}{n}\textstyle\sum_{(i,k) \in \cE} \left(\tfrac{\E[z_i]}{\E[z_k]} - 1\right) \gamma_{ik},\]
      which is zero when the marginal treatment probabilities are equal across individuals. This estimator is particularly simple because the weights are chosen such that $w_i = v_i$, i.e. each outcome is incorporated to the estimator with the same weight regardless of whether it is treated or not.
      We define the ``influence'' of individual $i$ on the estimate as
      \[L_i = \beta_i + \sum_{k \in [n]} \frac{\E[z_i] \gamma_{ik}}{\E[z_k]}.\]
      We refer to this as ``influence'' because $L_i$ captures the contribution that individual $i$ has towards the estimate $\widehat{\TTE}_{-\alpha}$ when $i$ is treated, including the interference effect it has on other individuals as well as the the direct effect it has on itself. $L_i$ does not depend on the realization of the treatment vector.
      \[\widehat{\TTE}_{-\alpha} = \frac{1}{n}\sum_{i \in [n]} \Big(\frac{\beta_i}{\E[z_i]} + \sum_{k \in [n]} \frac{\gamma_{ik}}{\E[z_k]}\Big) z_i =: \frac{1}{n}\sum_{i \in [n]} \frac{L_i z_i}{\E[z_i]}.\]
      Written in this form, it is clear that the $\widehat{\TTE}_{-\alpha}$ is simply an inverse propensity weighted estimator, although the terms $L_i$ are not actually observed. As a result, analytical expressions of the variance of our estimate will follow from direct calculations over the inverse propensity weighted estimates.
      Furthermore, under the sufficient conditions for unbiasedness when $\E[z_i] = \E[z_k]$ for all $(i,k) \in \cE$, the total treatment effect is equal to the population mean of the influence terms,
      \[TTE = \frac{1}{n} \sum_{i \in [n]} L_i.\]
      As a result, under the mild assumption of having access to baseline estimates, we have reduced the complex task of network causal inference to a simple task of estimating a population mean of the influence via the sample average of the influence of treated individuals. This removes all complexity of network interference as the influence terms do not interact.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Corollary 3", "Definition (influence)"]
    readings: []
  - label: "Section 8"
    kind: "result"
    source: "own"
    statement: |
      As our estimator corresponds to approximating the total treatment effect with the average of the influence of the treated individuals, this estimator directly inherits properties from the analysis of a sample average estimator for the population mean of the influence. The variance of the estimator is
      \begin{align*}
      \Var[\widehat{\TTE}_{-\alpha}] = \sum_{i,j}\frac{L_i L_j \Cov(z_i, z_j)}{n^2 \E[z_i] \E[z_j]}.
      \end{align*}
      The randomized design affects the variance through the covariance matrix of the treatment vector.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Section 7"]
    readings: []
  - label: "Section 8.0.1 (complete randomization)"
    kind: "result"
    source: "own"
    statement: |
      The completely randomized design generates the treatment assignment vector $\bz$ by selecting a subset of $pn$ units to treat uniformly at random out of the size $n$ population. This randomized design is commonly used in the classical setting without network interference. Due to the uniform sampling, $\E[z_i]=p$ for all $i \in [n]$, and
      \[\Var[\widehat{\TTE}_{-\alpha}] = \frac{1-p}{p(n-1)} \Big(\frac{1}{n} \sum_{i\in[n]} L_i^2 - \Big(\frac{1}{n}\sum_{i\in[n]} L_i\Big)^2\Big).\]
    inherits: ["Model (heterogeneous additive network effects)", "Treatment budget"]
    depends_on: ["Design (complete randomization)", "Section 8"]
    readings: []
  - label: "Section 8.0.1 (variance bound)"
    kind: "result"
    source: "own"
    statement: |
      The inner expression is equal to the population variance of the influence terms $\{L_i\}_{i \in [n]}$, which is bounded by $B^2 d^2_{\max}$, where $d_{\max}$ denotes the maximum out-degree of the network, and $B$ is a bound on the direct effect and network effect parameters. A simple bound on the variance thus scales as $B^2 d^2_{\max}/pn$. As a result, the variance will converge to zero for large $n$ as long as the number of treated individuals $pn$ divided by a constant $B^2 d^2_{\max}$ goes to infinity with large $n$. This is an optimally efficient rate when $B$ and $d_{\max}$ are constants, as this only requires the number of treated individuals to be growing larger than a constant as $n$ grows. In fact, even optimal estimators for causal effects under SUTVA, without network interference, results in a variance scaling as $1/pn$. This means that given the mild assumption of having access to baseline estimates, our approach under fully heterogeneous network effects attains a simple, unbiased, and optimally efficient estimate for the total treatment effect, under the simplest randomized design.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Section 8.0.1 (complete randomization)"]
    readings:
      - choice: "whether d_max counts i itself"
        reading: "no"
        evidence: "cE has at most n(n-1) pairs, and the direct effect is carried by beta_i; a d_max that counted i would rescue the printed bound when d_max >= 1"
  - label: "Section 8.0.2 (cluster randomization)"
    kind: "result"
    source: "own"
    statement: |
      The probability an individual is treated is equal to the probability that the cluster it belongs to is treated. Due to the uniform sampling across the clusters, it follows that $\E[z_i]=p$ for all $i \in [n]$. Let $T$ denote the number of clusters, assuming clusters of uniform size $n/T$ for simplicity. Let $\pi:[n] \to [T]$ denote the mapping that assigns individuals to clusters. Let $L'_{\tau}$ denote the average value of the influence terms within cluster $\tau$,
      $L'_{\tau} = \frac{T}{n}\textstyle\sum_{i: \pi(i) = \tau} L_i$.
      The variance of our estimator under this randomized design is given by
      \[\Var[\widehat{\TTE}_{-\alpha} ]
      = \frac{1-p}{p(T-1)} \Big(\frac{1}{T} \sum_{\tau \in [T]} {L'_{\tau}}^2 - \Big(\frac{1}{T}\sum_{\tau \in [T]} L'_{\tau} \Big)^2\Big).\]
    inherits: ["Model (heterogeneous additive network effects)", "Treatment budget"]
    depends_on: ["Design (cluster randomization)", "Section 8"]
    readings:
      - choice: "cluster sizes"
        reading: "uniform size n/T"
        evidence: "assumed for simplicity in the text"
  - label: "Section 8.0.2 (variance bound)"
    kind: "result"
    source: "own"
    statement: |
      Observe that the expression is very similar to the variance under the completely randomized design, except we are randomizing over clusters rather than individuals. The inner expression is equal to the variance across clusters of $L'_{\tau}$, which is the average influence of individuals in cluster $\tau$, bounded by $B^2 (\max_{\tau \in [T]} \bar{d}_{\tau})^2$, where $\bar{d}_{\tau}$ denotes the average out-degree of individuals in cluster $\tau$. A bound on the variance thus scales as $B^2  (\max_{\tau \in [T]} \bar{d}_{\tau})^2 / p T$.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Section 8.0.2 (cluster randomization)"]
    readings:
      - choice: "whether the average out-degree counts i itself"
        reading: "no"
        evidence: "as for d_max in Section 8.0.1"
      - choice: "what B bounds"
        reading: "the absolute values of the direct effects and of the edge effects"
        evidence: "defined in Section 8.0.1"
  - label: "Section 8.0.2 (design comparison)"
    kind: "result"
    source: "own"
    statement: |
      If $d_{\max}$ is constant, and if $T$ is asymptotically smaller than $n$, i.e. the size of each cluster is not constant with respect to the population size $n$, then the variance under cluster randomized design is larger than the variance under completely randomized design. When $d_{\max}$ may be large or even growing with $n$ then the variance might be improved by using cluster randomized design with an optimal choice of clusters. In particular, there would be a tradeoff between the choice of cluster size, and the gain from smoothing out the degree distribution, i.e. the influence, across clusters. In particular, if there is high variation in the influence amongst individuals, then the variance would be minimized by splitting large influence individuals across different clusters, and grouping them with low influence individuals, in order to try to even out the average influence of each cluster. This requires detailed knowledge of the network however, which is often not available.
    inherits: ["Model (heterogeneous additive network effects)", "Treatment budget"]
    depends_on: ["Section 8.0.1 (complete randomization)", "Section 8.0.2 (cluster randomization)"]
    readings:
      - choice: "which sentence is a formal claim"
        reading: "the first: along any sequence with bounded out-degree and T/n tending to 0, at the same p, the cluster-randomized variance is the larger one. The rest is advice"
        evidence: "the first sentence compares the two variances outright; the others say might, tradeoff, and try"
      - choice: "whether the variances or the bounds on them are compared"
        reading: "the variances"
        evidence: "the text says the variance under each design; compared as worst cases over bounded influences, the sentence would be right"
  - label: "Section 8.0.3 (saturation design)"
    kind: "result"
    source: "own"
    statement: |
      Under uniform saturation, i.e. $p_{\tau} = p$ for all $\tau$, the estimator is unbiased as $\E[z_i] = p$ for all $i$, and the variance is
      \[\Var[\widehat{\TTE}_{-\alpha} ] = \frac{1-p}{p n} \sum_{\tau \in [T]} \frac{n_{\tau}^2}{n(n_{\tau}-1)} V_{\tau}.\]
      For a general choice of saturation levels, the estimator may be biased, and the bias will scale proportionally with the sum of the network effect of edges across clusters with different saturation levels. The variance of the estimator is given by
      \[\Var[\widehat{\TTE}_{-\alpha} ] = \sum_{\tau \in [T]} \frac{(1-p_{\tau}) n_{\tau}^2}{p_{\tau} n^2(n_{\tau}-1)} V_{\tau}.\]
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Design (saturation)", "Section 8"]
    readings:
      - choice: "degenerate clusters"
        reading: "n_tau >= 2, 0 < p_tau, and p_tau n_tau an integer"
        evidence: "the formulas divide by n_tau - 1 and p_tau"
  - label: "Section 8.0.3 (design advice)"
    kind: "result"
    source: "own"
    statement: |
      This expression essentially scales as $V_{\text{avg}}/pn$, where $V_{\text{avg}}$ denotes the weighted average across cluster variances $V_{\tau}$. In particular, to minimize the variance, each cluster should be chosen to be as homogeneous as possible, so that there is little variation in the influence parameters within each cluster. If $V_{\text{avg}}$ is significantly smaller than the overall population variance over the influence terms $\{L_i\}_{i \in [n]}$, then the uniform saturation randomized design improves in efficiency upon CRD.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Section 8.0.1 (complete randomization)", "Section 8.0.3 (saturation design)"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:ATE}
      under heterogeneous additive network effects, any unbiased individually weighted linear estimator for average treatment effect must have the form
      \[ \widehat{\ATE} = \frac{1}{n}\sum_{i \in [n]} \left(\frac{z_i}{\E[z_i]} - \frac{1 - z_i}{\E[1-z_i]}\right) Y_i(\bz), \]
      and the randomized design must satisfy $z_k \indep z_i$ for all $(k,i) \in \cE$.
      \end{theorem}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (ATE)", "Definition (linear estimator)"]
    readings: []
  - label: "Corollary 5"
    kind: "result"
    source: "own"
    statement: |
      \begin{corollary}\label{cor:ATE}
      Under heterogeneous additive network effects, the Horvitz-Thompson estimator with Bernoulli randomization is an unbiased estimator for the average treatment effect, even when the interference effects are fully dense.
      \end{corollary}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Theorem 4"]
    readings:
      - choice: "degenerate propensities"
        reading: "0 < E z_i < 1"
        evidence: "the Horvitz-Thompson weights divide by both"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:ATE_2}
      For any randomized design such that $\Prob(z_i =1 | z_k =1) = \rho_i$ for all $(k,i) \in \cE$ for some values of $\{\rho_i\}_{i \in [n]}$, the following simple estimator
      \[ \widehat{\ATE}_{-\alpha} = \frac{1}{n}\sum_{i \in [n]} \left(\frac{z_i}{\E[z_i]} - \frac{(1 - z_i)\rho_i}{\E[z_i](1-\rho_i)}\right) (Y_i(z) - \alpha_i), \]
      produces an unbiased estimate for the average treatment effect under heterogeneous additive network effects.
      \end{theorem}
      Under completely randomized design with a budget of treating $p$ fraction of the population, $\E[z_i] = p$ and $\rho_i = \frac{pn - 1}{n - 1}$ for all $i \in [n]$. As a result,
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (ATE)", "Definition (baseline-adjusted estimator)"]
    readings:
      - choice: "degenerate propensities"
        reading: "E z_i > 0 and rho_i != 1"
        evidence: "the estimator divides by E z_i (1 - rho_i)"
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:AIE}
      Under heterogeneous additive network effects, there does not exist an unbiased individually weighted linear estimator for the average interference effect.
      \end{theorem}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (AIE)", "Definition (linear estimator)"]
    readings:
      - choice: "networks with no edge"
        reading: "the network has an edge, or unbiasedness is required over all networks"
        evidence: "with cE empty AIE = 0 and zero weights are unbiased; the paper treats the network as unknown"
  - label: "Theorem 8"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:AIE_2}
      For any randomized design such that $\Prob(z_k = 1 | z_i = 0) = \rho_i$ for all $(k,i) \in \cE$ for some values of $\{\rho_i\}_{i \in [n]}$, the following simple estimator
      \[ \widehat{\AIE}_{-\alpha} = \frac{1}{n}\sum_{i \in [n]} \frac{(1 - z_i)}{\rho_i \E[1-z_i]} (Y_i(z) - \alpha_i), \]
      produces an unbiased estimate for the average interference effect under heterogeneous additive network effects.
      \end{theorem}
      Under completely randomized design with a budget of treating $p$ fraction of the population, $\E[z_i] = p$ and $\rho_i = \frac{pn}{n - 1}$ for all $i \in [n]$. Furthermore, for large enough $n$ the empirical average baseline of the treated individuals would be similar to the population average baseline, such that this estimator could be computed using the population baseline estimates by
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (AIE)", "Definition (baseline-adjusted estimator)"]
    readings:
      - choice: "degenerate propensities"
        reading: "E z_i < 1 and rho_i != 0"
        evidence: "the estimator divides by rho_i E[1 - z_i]"
  - label: "Appendix D (decomposition)"
    kind: "result"
    source: "own"
    statement: |
      By expanding the expressions for $Y_i(\bz)$ from the heterogeneous additive outcomes model and rearranging terms, we can rewrite the estimator in terms of $L_i$ and $H_{ij}$ according to
      \begin{align*}
      \est(\bw,\bv) &= \sum_{i \in [n]} w_i z_i (\alpha_i + \beta_i + \sum_{k \in [n]} \gamma_{ki} \Ind((k,i) \in \cE) z_k)
      + \sum_{i \in [n]} v_i (1-z_i) (\alpha_i + \sum_{k \in [n]} \gamma_{ki} \Ind((k,i) \in \cE) z_k)   \\
      &= \sum_{i \in [n]} v_i \alpha_i
      + \sum_{i \in [n]} ((w_i - v_i) \alpha_i + w_i \beta_i) z_i
      + \sum_{i \in [n]} \sum_{k \in [n]} (w_i - v_i) \gamma_{ki} \Ind((k,i) \in \cE) z_i z_k  \\
      &\qquad+ \sum_{i \in [n]} v_i (\sum_{k \in [n]} \gamma_{ki} \Ind((k,i) \in \cE) z_k)   \\
      &= \sum_{i \in [n]} v_i \alpha_i
      + \sum_{i \in [n]} ((w_i - v_i) \alpha_i + w_i \beta_i +  \sum_{k \in [n]} v_k \gamma_{ik} \Ind((i,k) \in \cE)) z_i \\
      &\qquad + \sum_{i < j \in [n]^2} ((w_i - v_i) \gamma_{ji} \Ind((j,i) \in \cE) + (w_j - v_j) \gamma_{ij} \Ind((i,j) \in \cE)) z_i z_j   \\
      &= \sum_{i \in [n]} v_i \alpha_i
      + \sum_{i \in [n]} L_i z_i + \sum_{i < j \in [n]^2} H_{ij} z_i z_j.
      \end{align*}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Definition (Appendix D, L and H)"]
    readings:
      - choice: "the k = i term of the double sum"
        reading: "zero"
        evidence: "no self-pairs in cE (see the model entry)"
  - label: "Appendix D (general variance)"
    kind: "result"
    source: "own"
    statement: |
      As a result the variance of $\est(\bw,\bv)$ is given by
      \begin{align*}
      \Var[\est(\bw,\bv)]
      &= \Var[\sum_{i \in [n]} L_i z_i]  + 2 \Cov[\sum_{i \in [n]} L_i z_i,\sum_{i < j \in [n]^2} H_{ij} z_i z_j] + \Var[\sum_{i < j \in [n]^2} H_{ij} z_i z_j]   \\
      &= \sum_{i,j \in [n]^2} L_i L_j \Cov[z_i, z_j] + 2 \sum_{i \in [n]} \sum_{j < k \in [n]^2} L_i H_{jk} \Cov[z_i, z_j z_k]  \\
      &\qquad+ \sum_{i < j \in [n]^2} \sum_{k < \ell \in [n]^2} H_{ij} H_{k \ell} \Cov[z_i z_j, z_k z_\ell]   \\
      &= \sum_{i,j \in [n]^2} L_i L_j \Cov[z_i, z_j] + 2 \sum_{i \in [n]} \sum_{j < k \in [n]^2} L_i H_{jk} \Cov[z_i, z_j z_k]   \\
      &\qquad+ \sum_{i < j \in [n]^2} \sum_{k < \ell \in [n]^2} H_{ij} H_{k \ell} \Cov[z_i z_j, z_k z_\ell]   \\
      &= \sum_{i,j \in [n]^2} L_i L_j \Cov[z_i, z_j] + 2 \sum_{i \in [n]} \sum_{j < k \in [n]^2} L_i H_{jk} \Cov[z_i, z_j z_k]   \\
      &\qquad+ \sum_{i < j \in [n]^2} \sum_{k < \ell \in [n]^2} H_{ij} H_{k \ell} \Cov[z_i z_j, z_k z_\ell] .
      \end{align*}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Appendix D (decomposition)"]
    readings: []
  - label: "Appendix D.1 (moments)"
    kind: "result"
    source: "own"
    statement: |
      Consider the completely randomized design, which generates the treatment assignment vector $\bz$ by selecting a subset of $pn$ units to treat uniformly at random out of the size $n$ population. The second, third, and fourth moments take value:
      \begin{align*}
      \Cov[z_i, z_j] &= \begin{cases}
      p (1-p) &\text{ if } i = j \\
      - \frac{p(1-p)}{n-1} &\text{ if } i \neq j
      \end{cases} \\
      \Cov[z_i, z_j z_k] &= \begin{cases}
      - 2 p(1-p) (\frac{np-1}{(n-1)(n-2)}) &\text{ if } i \notin \{j,k\}, j<k \\
      p(1-p)(\frac{np-1}{n-1}) &\text{ if } i \in \{j,k\}, j < k
      \end{cases} \\
      \Cov[z_i z_j, z_k z_{\ell}] &= \begin{cases}
      p (\frac{np-1}{n-1}) (1 - p (\frac{np-1}{n-1})) &\text{ if } (i,j) = (k,\ell), i < j \\
      p(\frac{np-1}{n-1}) (\frac{np-2}{n-2} - p(\frac{np-1}{n-1})) &\text{ if } |\{i,j,k,\ell\}| = 3 \\
      p(\frac{np-1}{n-1}) (\frac{(np-2)(np-3)}{(n-2)(n-3)} - p(\frac{np-1}{n-1})) &\text{ if } |\{i,j,k,\ell\}| = 4
      \end{cases}
      \end{align*}
    inherits: []
    depends_on: ["Design (complete randomization)"]
    readings: []
  - label: "Appendix D.1 (variance)"
    kind: "result"
    source: "own"
    statement: |
      The variance calculations follow by plugging the expressions for the moments and rearranging the expression algebraically,
      \begin{align*}
      \Var[\est(\bw,\bv)]
      &= (1-p) p \frac{n^2}{n-1} \big(\frac{1}{n} \sum_{i} L_i^2 - \big(\frac{1}{n}\sum_{i} L_i\big)^2\big) \\
      &\qquad+ \frac{(1-p) p (n p -1)}{(n-1)(n-2)}\big( n \sum_{j < k \in [n]^2} (L_j + L_k) H_{jk}  - 2 \sum_{i} L_i \sum_{j < k \in [n]^2} H_{jk} \big) \\
      &\qquad+ p \big(\frac{np-1}{n-1}\big)\big(\big(\frac{np-2}{n-2}\big)\big(\frac{np-3}{n-3}\big) - p \big(\frac{np-1}{n-1}\big)\big) \big(\sum_{i < j \in [n]^2} H_{ij}\big)^2 \\
      &\qquad+ \frac{np(1-p)(np-1)(np-2)}{(n-1)(n-2)(n-3)} \sum_{i \in [n]} \big(\sum_{j \neq i \in [n]} H_{ij}\big)^2  \\
      &\qquad+ \frac{np(1-p)(np-1)}{(n-1)(n-2)} \big(1-\frac{np-2}{n-3}\big)\sum_{i<j \in [n]^2} H_{ij}^2 .
      \end{align*}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Appendix D (general variance)", "Appendix D.1 (moments)"]
    readings:
      - choice: "n small"
        reading: "n >= 4"
        evidence: "the display divides by n - 3"
  - label: "Appendix D.2 (cluster randomization)"
    kind: "result"
    source: "own"
    statement: |
      We can analyze cluster RD using the equations from CRD. Let $z' \in \{0,1\}^T$ denote the cluster treatment vector such that $z_i = z'_{\pi(i)}$. Then the estimator can be written as a sum of $z'_{\tau}$ for $\tau \in T$, in particular
      \[\sum_{i \in [n]} L_i z_i
      = \sum_{i \in [n]} L_i z_i \sum_{\tau \in [T]} \Ind(\pi(i) = \tau)
      = \sum_{\tau \in [T]} \left(\sum_{i: \pi(i) = \tau} L_i\right) z'_{\tau}\]
      and
      \begin{align*}
      \sum_{i < j \in [n]^2} H_{ij} z_i z_j
      &= \sum_{i < j \in [n]^2} H_{ij} z_i z_j \sum_{\tau \leq \tau' \in [T]^2} \Ind(\pi(i) = \tau, \pi(j) = \tau' \text{ or } \pi(i) = \tau', \pi(j) = \tau) \\
      &= \sum_{\tau \in [T]} \left(\sum_{i < j: \pi(i) = \pi(j) = \tau} H_{ij} \right) z'_{\tau}
      + \sum_{\tau < \tau' \in [T]^2} \left(\sum_{i < j: \{\pi(i),\pi(j)\} = \{\tau,\tau'\}} H_{ij} \right) z'_{\tau} z'_{\tau'}.
      \end{align*}
      If we define the notation
      \[L'_{\tau} = \sum_{i: \pi(i) = \tau} L_i
      ~~\text{ and }~~ H'_{\tau \tau'} = \sum_{i < j: \{\pi(i),\pi(j)\} = \{\tau,\tau'\}} H_{ij},\]
      it follows that
      \[\est(\bw,\bv)
      = \sum_{i \in [n]} v_i \alpha_i
      + \sum_{\tau \in [T]} (L'_{\tau} + H'_{\tau \tau}) z'_{\tau} + \sum_{\tau < \tau' \in [T]^2} H'_{\tau \tau'} z'_{\tau} z'_{\tau'}.\]
      We can see that the estimator looks essentially the same as an estimator which operates at the level of the clusters with the modified parameters $L'$ and $H'$. Therefore, the variance can be computed by substituting the relevant quantities into the variance calculations for completely randomized design.
      \begin{align*}
      \Var[\est(\bw,\bv)]
      &= (1-p) p \frac{T^2}{T-1} \left(\frac{1}{T} \sum_{\tau} (L'_{\tau}+H'_{\tau \tau})^2 - \left(\frac{1}{T}\sum_{\tau} L'_{\tau}\right)^2\right) \\
      &\qquad+ \frac{T (1-p) p (T p -1)}{(T-1)(T-2)} \sum\limits_{\tau < \tau' \in [T]^2} (L'_{\tau} + H'_{\tau \tau} + L'_{\tau'} + H'_{\tau' \tau'}) (H'_{\tau, \tau'} + H'_{\tau', \tau}) \\
      &\qquad- \frac{2 (1-p) p (T p - 1)}{(T-1)(T-2)} \sum_{\tau''} (L'_{\tau''} + H'_{\tau'' \tau''}) \sum_{\tau < \tau' \in [T]^2} (H'_{\tau, \tau'} + H'_{\tau', \tau}) \\
      &\qquad+ p \big(\frac{Tp-1}{T-1}\big)\big(\big(\frac{Tp-2}{T-2}\big)\big(\frac{Tp-3}{T-3}\big) - p \big(\frac{Tp-1}{T-1}\big)\big) (\sum\limits_{\tau < \tau' \in [T]^2} (H'_{\tau \tau'} + H'_{\tau' \tau}))^2\\
      &\qquad+ \frac{Tp(1-p)(Tp-1)(Tp-2)}{(T-1)(T-2)(T-3)} \sum_{\tau \in [T]} \big(\sum_{\tau' \neq \tau \in [T]} (H'_{\tau \tau'} + H'_{\tau' \tau}) \big)^2  \\
      &\qquad+ \frac{Tp(1-p)(Tp-1)}{(T-1)(T-2)} \left(1-\frac{Tp-2}{T-3}\right)\sum_{\tau < \tau' \in [T]^2} (H'_{\tau \tau'} + H'_{\tau' \tau})^2.
      \end{align*}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Appendix D.1 (variance)", "Design (cluster randomization)"]
    readings:
      - choice: "H'_{tau tau'} for tau != tau'"
        reading: "symmetric in tau and tau', as its definition over unordered pairs gives"
        evidence: "the printed display adds H'_{tau tau'} and H'_{tau' tau}"
  - label: "Appendix D.3 (stratified randomization)"
    kind: "result"
    source: "own"
    statement: |
      Consider the cluster stratified randomized design, which partitions the population into clusters, and within each cluster a specified fraction of the units are treated uniformly at random amongst all units in that cluster. The assignments in different clusters are fully independent. We can rearrange the estimator and use the independence of assignments across different clusters to simplify the variance calculations. Using the definitions of $L_i$ and $H_{ij}$,
      \[\est(\bw,\bv)
      = \sum_{i \in [n]} v_i \alpha_i
      + \sum_{\tau \in [T]} \left(\sum_{i: \pi(i) = \tau} L_i z_i + \sum_{i < j: \pi(i) = \pi(j) = \tau} H_{ij} z_i z_j\right)
      + \sum_{\tau < \tau' \in [T]^2} \left(\sum_{i < j: \{\pi(i),\pi(j)\} = \{\tau,\tau'\}} H_{ij} z_i z_j\right).\]
      Let us define the notation
      \[A_{\tau} = \sum_{i: \pi(i) = \tau} L_i z_i + \sum_{i < j: \pi(i) = \pi(j) = \tau} H_{ij} z_i z_j
      ~~\text{ and }~~ B_{\tau \tau'} = \sum_{i < j: \{\pi(i),\pi(j)\} = \{\tau,\tau'\}} H_{ij} z_i z_j.\]
      Because the assignments are independent across different clusters, the variance calculation reduces to
      \begin{align*}
      \Var[\est(\bw,\bv)]
      &= \sum_{\tau \in [T]} \Var[A_{\tau}]
      + \sum_{\tau \in [T]} \sum_{\tau' \neq \tau \in [T]} \Cov[A_{\tau}, B_{\tau \tau'}]
      + \sum_{\tau < \tau' \in [T]^2} \Var[B_{\tau \tau'}] \\
      &\qquad+  \sum_{\tau} \sum_{\tau' \neq \tau'', \tau \notin \{\tau' \tau''\}} \Cov[B_{\tau \tau'}, B_{\tau \tau''}].
      \end{align*}
      Observe that $\Var\left[A_{\tau}\right] $ is the same as the variance calculations for completely randomized design restricted to the cluster $\tau$, such that
      \begin{align*}
      \Var\left[A_{\tau}\right]
      &= (1-p_{\tau}) p_{\tau} \frac{n_{\tau}^2}{n_{\tau}-1} \big(\frac{1}{n_{\tau}} \sum_{i: \pi(i) = \tau} L_i^2 - \big(\frac{1}{n_{\tau}}\sum_{i: \pi(i) = \tau} L_i\big)^2\big) \\
      &\qquad+ \frac{2(1-p_{\tau}) p_{\tau} (n_{\tau} p_{\tau} -1)}{(n_{\tau}-1)(n_{\tau}-2)}\big( n_{\tau} \sum_{i<j: \pi(i) = \pi(j) = \tau} L_i H_{ij}  - \sum_{k: \pi(k) = \tau} L_k \sum_{i<j: \pi(i) = \pi(j) = \tau} H_{ij} \big) \\
      &\qquad+ p_{\tau} \left(\frac{n_{\tau}p_{\tau}-1}{n_{\tau}-1}\right)\big(\big(\frac{n_{\tau}p_{\tau}-2}{n_{\tau}-2}\big)\big(\frac{n_{\tau}p_{\tau}-3}{n_{\tau}-3}\big) - p_{\tau} \big(\frac{n_{\tau}p_{\tau}-1}{n_{\tau}-1}\big)\big) \big(\sum_{i<j: \pi(i) = \pi(j) = \tau} H_{ij}\big)^2\\
      &\qquad+ \frac{n_{\tau}p_{\tau}(1-p_{\tau})(n_{\tau}p_{\tau}-1)(n_{\tau}p_{\tau}-2)}{(n_{\tau}-1)(n_{\tau}-2)(n_{\tau}-3)} \sum_{i: \pi(i) = \tau} \big(\sum_{j \neq i: \pi(j) = \tau} H_{ij}\big)^2  \\
      &\qquad+ \frac{n_{\tau}p_{\tau}(1-p_{\tau})(n_{\tau}p_{\tau}-1)}{(n_{\tau}-1)(n_{\tau}-2)} \left(1-\frac{n_{\tau}p_{\tau}-2}{n_{\tau}-3}\right)\sum_{i<j: \pi(i) = \pi(j) = \tau} H_{ij}^2 .
      \end{align*}
      For $\tau \neq \tau'$,
      \begin{align*}
      \Cov[A_{\tau}, B_{\tau \tau'}]
      &= \frac{p_{\tau} (1-p_{\tau}) p_{\tau'}}{n_{\tau}-1} \Big(n_{\tau} \sum_{i,k: \pi(i) = \tau,\pi(k) - \tau'} L_i H_{ik}
      - \sum_{i: \pi(i) = \tau} L_i \sum_{h,k: \pi(h) = \tau, \pi(k) = \tau'} H_{hk} \\
      &\qquad \qquad \qquad \qquad \qquad + \frac{n_{\tau} (n_{\tau} p_{\tau}-1)}{n_{\tau}-2} \sum_{i<j: \pi(i) = \pi(j) = \tau} \sum_{k: \pi(k) = \tau'} H_{ij} (H_{ik} + H_{jk}) \\
      &\qquad \qquad \qquad  \qquad \qquad- \frac{2(n_{\tau} p_{\tau}-1)}{n_{\tau} - 2} \sum_{i<j: \pi(i) = \pi(j) = \tau} H_{ij} \sum_{h,k: \pi(h) = \tau, \pi(k) = \tau'} H_{hk} \\
      &\qquad \qquad \qquad \qquad \qquad- \frac{2(n_{\tau} p_{\tau}-1)}{n_{\tau} - 2} \sum_{i<j: \pi(i) = \pi(j) = \tau} H_{ij} \sum_{h,k: \pi(h) = \tau, \pi(k) = \tau'} H_{hk} \Big).
      \end{align*}
      For $\tau \neq \tau'$,
      \begin{align*}
      &\Var[B_{\tau \tau'}] \\
      &= \frac{n_{\tau}p_{\tau}(1-p_{\tau})n_{\tau'}p_{\tau'}(1-p_{\tau'})}{(n_{\tau}-1)(n_{\tau'}-1)} \sum_{h,k: \pi(h) = \tau, \pi(k) = \tau'} H_{hk}^2 + \frac{p_{\tau} p_{\tau'} n_{\tau'}(1-p_{\tau'})(n_{\tau} p_{\tau} -1)}{(n_{\tau}-1)(n_{\tau'}-1)} \sum_{k: \pi(k) = \tau'} \left(\sum_{i: \pi(i) = \tau} H_{ik} \right)^2 \\
      &\qquad+ \frac{p_{\tau} p_{\tau'} n_{\tau}(1-p_{\tau})(n_{\tau'} p_{\tau'} - 1)}{(n_{\tau}-1)(n_{\tau'}-1)} \sum_{i: \pi(i) =\tau} \left(\sum_{k: \pi(k) = \tau'} H_{ik} \right)^2 \\
      &\qquad+ p_{\tau} p_{\tau'} \left(\left(\frac{n_{\tau'} p_{\tau'} - 1}{n_{\tau'} -1}\right) \left(\frac{n_{\tau}p_{\tau} - 1}{n_{\tau}-1}\right) - p_{\tau} p_{\tau'}\right) \left(\sum_{i,j: \pi(i) = \tau, \pi(j) = \tau'} H_{ij} \right)^2.
      \end{align*}
      For a distinct triple $\tau \neq \tau' \neq \tau''$,
      \begin{align*}
      &\Cov[B_{\tau \tau'}, B_{\tau \tau''}] \\
      &= \frac{p_{\tau} (1-p_{\tau}) p_{\tau'} p_{\tau''}}{n_{\tau}-1}\Big(&n_{\tau} \sum_{i,k,h: \pi(i) = \tau, \pi(k) = \tau', \pi(h) = \tau''} H_{ik} H_{ih}
      - \sum_{i, k: \pi(i) = \tau, \pi(k) = \tau'} H_{ik} \sum_{j,h: \pi(j) = \tau, \pi(h) = \tau''} H_{ih}\Big).
      \end{align*}
      The final variance of the estimator results from combining these expressions together.
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Appendix D (decomposition)", "Appendix D.1 (variance)", "Design (saturation)"]
    readings: []
  - label: "Appendices B and C (approximations)"
    kind: "result"
    source: "own"
    statement: |
      Furthermore, for large enough $n$ the empirical average baseline of the treated individuals would be similar to the population average baseline, such that this estimator could be computed using the population baseline estimates by
      \[ \widehat{\ATE}_{-\alpha} \approx \sum_{i \in [n]} \left(\frac{z_i (n-1) - pn + 1}{(1 - p)pn^2}\right) Y_i(z) - \frac{1}{pn^2} \sum_{i \in [n]} \alpha_i.\]
      Under completely randomized design with a budget of treating $p$ fraction of the population, $\E[z_i] = p$ and $\rho_i = \frac{pn}{n - 1}$ for all $i \in [n]$. Furthermore, for large enough $n$ the empirical average baseline of the treated individuals would be similar to the population average baseline, such that this estimator could be computed using the population baseline estimates by
      \begin{align*}
      \widehat{\AIE}_{-\alpha} &= \frac{n-1}{(1-p) pn^2}\sum_{i \in [n]} (1 - z_i) Y_i(z) - \frac{n-1}{(1-p) pn^2}\sum_{i \in [n]} (1 - z_i)\alpha_i \\
      &\approx \frac{n-1}{(1-p) pn^2}\sum_{i \in [n]} (1 - z_i) Y_i(z) - \frac{n-1}{ pn^2}\sum_{i \in [n]} \alpha_i.
      \end{align*}
    inherits: ["Model (heterogeneous additive network effects)"]
    depends_on: ["Theorem 6", "Theorem 8"]
    readings: []
symbols:
  - name: "cE"
    meaning: "set of pairs (k,i) with gamma_{ki} != 0; (k,i) is an edge from k into i"
  - name: "gamma_{ik}"
    meaning: "effect of i's treatment on k; Section 7 and Appendix D sum over out-neighbors"
  - name: "L_i"
    meaning: "Section 7: beta_i + sum_k E z_i gamma_{ik} / E z_k. Appendix D reuses it for the weighted linear coefficient of z_i"
  - name: "L'_tau"
    meaning: "Section 8.0.2: the average (T/n) sum of L_i in cluster tau. Appendix D.2: the sum without T/n"
  - name: "population variance"
    meaning: "divisor n (or T, or n_tau)"
```

## Severities

The paper numbers theorems and corollaries on one counter: Theorem 1 (`thm:TTE`), Theorem 2
(`thm:TTE_2`), Corollary 3 (`thm:TTE_corr`), Theorem 4 (`thm:ATE`), Corollary 5 (`cor:ATE`),
Theorem 6 (`thm:ATE_2`), Theorem 7 (`thm:AIE`), Theorem 8 (`thm:AIE_2`). Results not listed are
`asStated` with severity `none`.

| Result | Verdict | Severity | Reason |
|---|---|---|---|
| Theorem 2 | corrected | `major` | The sign error makes the estimator biased, so it changes what a reader would compute. |
| Theorem 1 | corrected | `moderate` | The last sentence is false (all-or-nothing design); the characterization and the paper's message survive. |
| Section 8.0.2 (design comparison) | falseCounterexample | `moderate` | A comparison a reader would use to choose a design is false; the variance formulas behind it are right. No repair is formalized. |
| Appendix D.1 (variance) | corrected | `moderate` | The closed form misses a factor 2 on the `L–H` term, so computed variances are wrong. |
| Appendix D.2 (cluster randomization) | corrected | `moderate` | The printed formula is wrong under both readings; the correct reduction is proved. |
| Appendix D.3 (stratified randomization) | notFormalized | `moderate` | The decomposition misses a factor 2 and two block formulas are wrong; Python only. |
| Section 8.0.1 (variance bound) | corrected | `minor` | `B² d_max²` should be `B²(d_max + 1)²`; the rate is unchanged for `d_max ≥ 1`. |
| Section 8.0.2 (variance bound) | corrected | `minor` | `B² (max d̄_τ)²` should be `B² (max d̄_τ + 1)²`; the rate is unchanged once the average out-degree is bounded away from zero. |
| Appendices B and C (approximations) | notFormalized | `nit` | The text of appendix C says treated for control. |
| Corollary 3, Theorems 4, 6, and 8 | asStated | `remark` | The added conditions are nonzero denominators or part of the model (no self-edges); see the ledger. |
| Theorem 7 | asStated | `remark` | Holds as stated for an unknown network; for a given network the empty one has to be excluded. |
| Section 8.0.3 (design advice) | notFormalized | `remark` | Informal; how much smaller the within-cluster variance must be depends on the cluster sizes. |

**Theorem 7.** The two reviews disagreed: one kept `conditional` because the model allows an empty
network, the other proposed `asStated`. The paper settles it. Section 2 says "We will furthermore
assume that the network is unknown", and the proof asks for unbiasedness "for any configuration of"
the parameters and then says that "with zero weights it is impossible to satisfy the constraint
arising from `γ`", which presupposes that there is such a constraint. An estimator that cannot see the
network must be unbiased over all of them. With at least two units the theorem then needs no edge
hypothesis (`thm_AIE_unknown`). For a given network, the only exception is the empty one, where the
AIE is identically zero (`thm_AIE_empty`).

## Setting as formalized

`Model.lean`, `Designs.lean`.

- **Outcomes.** `Params` has `α i`, `β i`, `γ k i` (the effect of `k`'s treatment on `i`), and
  `Y_i(z) = α_i + β_i z_i + Σ_k γ_{ki} z_k`. The network is a relation `E`;
  `Params.Supp E θ` says `γ_{ki} ≠ 0` only on edges. Every unbiasedness claim is "for every
  `θ` with `Supp E`", which is the paper's "for any configuration of the parameters".
- **Estimands.** `tte`, `ate`, `aie` are defined from potential outcomes, and `tte_eq`, `ate_eq`
  and `aie_eq` give the paper's parameter forms. `ate_eq` contains `γ_ii`, which is why the ATE
  results assume no self-edges, as the paper's model does.
- **Estimators.** `linEst w v` is `est(w, v)` and `adjEst w v` is `est_{−α}(w, v)`. `E_linEst` and
  `E_adjEst` write their means as linear forms in `(α, β, γ)`. Coefficient matching (`LF_eq_iff`)
  turns unbiasedness over the model class into the paper's `2n + |𝓔|` equations, in both
  directions.
- **Designs.** Any `FiniteDesign (U → Bool)`. Complete randomization (`crd`) is Causalean's
  uniform law on `k`-subsets, pushed to treatment vectors. Cluster randomization pushes `crd` on
  clusters to units. The saturation design is a `prodDesign` of within-cluster `crd`s. Conditional
  probabilities in the paper's conditions are multiplied out, so no condition divides by zero.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm `thm:TTE` | Unbiased `est(w, v)` must be HT with `P(z_k = z_i) = 1` on edges | Holds, proved as an iff | `unbiasedTTE_iff_coef`, `thm_TTE` |
| Thm `thm:TTE`, last sentence | None exists on a fully connected network | **False** (all-or-nothing design); repaired | `aon_unbiasedTTE`, `thm_TTE_last_sentence_false`, `thm_TTE_connected` |
| Display after `thm:TTE` | HT bias `(1/n) Σ (Cov/Var − 1) γ_{ki}` | Holds for every `θ` | `bias_HT` |
| Thm `thm:TTE_2` | Ratio condition ⇒ printed estimator unbiased | **Sign error**; the `+` version holds; coefficient matching as an iff | `thm_TTE_2`, `thm_TTE_2_printed_biased`, `thm_TTE_2_iff` |
| Cor `thm:TTE_corr` | Equal marginals on edges ⇒ simple estimator unbiased; `(1/p)(mean Y − mean α)` | Holds | `thm_TTE_corr`, `thm_TTE_corr_const` |
| §7 | Bias `(1/n) Σ (E z_i / E z_k − 1) γ_{ik}`; `L_i`; `TTE = mean L` | Holds | `bias_simple`, `bias_simpleEst`, `infl`, `simpleEst_eq_infl`, `tte_eq_mean_infl`, `simpleEst_unbiased` |
| §8 | `Var = Σ L_i L_j Cov(z_i, z_j)/(n² p_i p_j)` | Holds | `var_simpleEst` |
| §8.0.1 CRD | `Var = (1 − p)/(p(n − 1)) · popVar L` | Holds | `cov_crd`, `var_crd_lin`, `var_simpleEst_crd` |
| §8.0.1 bound | `popVar L ≤ B² d_max²` | **False** at every `d_max`; `B²(d + 1)²` holds and is attained | `popVar_bound_paper_false`, `popVar_infl_crd_clique`, `popVar_infl_crd_le`, `var_simpleEst_crd_le` |
| §8.0.2 cluster RD | `Var = (1 − p)/(p(T − 1)) · popVar L'` | Holds, and for any cluster sizes | `pr_clusterRD`, `var_simpleEst_clusterRD` |
| §8.0.2 bound | `popVar L' ≤ B² (max d̄_τ)²` | **False** at every average out-degree; `B² (max d̄_τ + 1)²` holds and is attained | `popVar_clusterInfl_clique`, `popVar_clusterInfl_le`, `var_simpleEst_clusterRD_le` |
| §8.0.2 comparison | `d_max` constant and `T = o(n)` ⇒ cluster RD has the larger variance | **False** | `clusterRD_larger_false`, `var_pair_clusterRD`, `var_pair_crd` |
| §8.0.3 SRD | Uniform and general saturation variances; uniform unbiased | Holds | `pr_satRD`, `var_simpleEst_satRD`, `var_simpleEst_satRD_uniform`, `simpleEst_satRD_unbiased` |
| Thm `thm:ATE` | Unbiased for ATE ⇒ HT and `z_k ⊥ z_i` on edges | Holds as an iff (no self-edges) | `unbiasedATE_iff_coef`, `thm_ATE` |
| Cor `cor:ATE` | HT with Bernoulli is unbiased for ATE, dense effects | Holds | `cor_ATE`, `cor_ATE_bernoulli` |
| Thm `thm:ATE_2` | `P(z_i = 1 \| z_k = 1) = ρ_i` ⇒ estimator unbiased; CRD `ρ = (pn − 1)/(n − 1)` | Holds | `thm_ATE_2`, `thm_ATE_2_crd` |
| Thm `thm:AIE` | No unbiased `est(w, v)` for AIE | Holds for an unknown network with `n ≥ 2`, and for any given network with an edge | `thm_AIE_unknown`, `thm_AIE`, `thm_AIE_empty` |
| Thm `thm:AIE_2` | `P(z_k = 1 \| z_i = 0) = ρ_i` ⇒ estimator unbiased; CRD `ρ = pn/(n − 1)` | Holds | `thm_AIE_2`, `thm_AIE_2_crd` |
| App. D, decomposition | `est = Σ v α + Σ L z + Σ_{i<j} H z z` | Holds | `linEst_eq`, `coefH_symm`, `coefH_diag`, `qstat_eq_lt` |
| App. D, general variance | `Σ LL Cov + 2 Σ LH Cov + Σ HH Cov` | Holds | `Var_qstat_general`, `Var_linEst_general` |
| App. D.1 CRD moments | Second to fourth moments and covariances | Hold (all `k ≤ n`) | `E_crd_prod`, `crdMom_one`…`crdMom_four`, `Cov_crd_*` |
| App. D.1 CRD variance | Closed form | **Missing factor 2** on `L–H`; corrected | `Var_crd_linEst`, `crdVarFormula`, `paperCRDVar_sub`, `paperCRDVar_ne` |
| App. D.2 cluster RD | Closed form | **Wrong as printed**, under both readings of the pair coefficient; correct reduction proved | `paperClusterVar_mean_ne`, `paperClusterVar_pair_ne`, `qstat_cluster`, `Var_clusterCRD_linEst` |
| App. D.3 stratified | Decomposition and four block formulas | Decomposition **missing factor 2**; `Var A`, `Cov(A, B)` wrong; `Var B`, `Cov(B, B)` right | Python only (`test_stratified_decomposition_missing_factor_two`, `test_stratified_three_blocks`, `test_stratified_block_formulas`) |

## Assumption ledger

Hypotheses the Lean carries that the paper does not state where it makes the claim.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Corollary 3 (first part), Section 7, Section 8 | `E z_i > 0` (or `≠ 0`) | the estimator divides by it | regularity, presupposed |
| Display after Theorem 1, Theorem 2, Corollary 5 | `0 < E z_i < 1` | the estimators divide by `E z_i` and `E[1 − z_i]` | regularity, presupposed |
| Theorem 6 | `E z_i > 0`, `ρ_i ≠ 1` | the estimator divides by `E z_i (1 − ρ_i)` | regularity, presupposed. For a unit with no in-edge `ρ_i` is free, so asking for it at every unit loses nothing |
| Theorem 8 | `E z_i < 1`, `ρ_i ≠ 0` | the estimator divides by `ρ_i E[1 − z_i]` | regularity, presupposed; the same remark on units with no in-edge |
| Theorems 4, 6, 7, and 8, Corollary 5, Appendix D (general variance) and D.1 (variance) | no self-edges, `γ_ii = 0` | the ATE and the AIE would otherwise count `γ_ii`; `H_ii` would not vanish | in the paper's model: at most `n(n − 1)` edges, interference from the network "excluding itself", and the AIE display |
| Theorem 7, unknown network | `n ≥ 2` | with one unit there is no interference | degenerate case |
| Theorem 7, given network | at least one edge | with none, `AIE = 0` and zero weights are unbiased | degenerate case, excluded by the paper's unknown network |
| Theorems 2, 6, and 8 | the conditional-probability conditions, multiplied out | no division by a zero probability | equivalent where the printed ratio is defined |
| Theorem 4 | independence on edges written as `E[z_i z_k] = E z_i E z_k` | none | equivalent for binary variables |
| Section 8.0.1 | `n ≥ 2`, `0 < k ≤ n` | denominators `n − 1` and `p` | regularity |
| Section 8.0.2 | `T ≥ 2`, `0 < k ≤ T`; equal cluster sizes for the bound only | denominators `T − 1` and `p`; the bound uses that `L'_τ` is the cluster mean | regularity; equal sizes are the paper's assumption, dropped from the variance formula |
| Section 8.0.3 | `n_τ ≥ 2`, `0 < k_τ ≤ n_τ` | denominators `n_τ − 1` and `p_τ` | regularity |
| Appendix D.1 (variance), D.2 | `n ≥ 4`, `T ≥ 4` | denominators `n − 3`, `T − 3` | regularity |

## Upstream search

Run with `scripts/find-upstream.py`: by the reviewer on 2026-12-24 (`-s yu-rederiv-strat`,
`-s yu-rederiv-quad`), and again for the fixes (`-s yu-airoldi-borgs-chayes`, log
`~/data/experiment-lib/logs/upstream-search/2026-12-24-yu-airoldi-borgs-chayes.txt`; the terms are in the
table and the log). Candidates were judged from their file titles and declaration names, not by
reading every match.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Moments of complete randomization (D.1) | present | `E_crdOn_prod` and `crdMom_one` to `crdMom_four` in `ExperimentLib/Statistics/DesignBased/`, from PaperLib's uniform-subset moments; `E_crd_prod` is an instance |
| Variance of a linear statistic under complete randomization | present | `Var_crdOn_linear'` in `ExperimentLib/Statistics/DesignBased/CompleteRandomization.lean`, used by `var_crd_lin`. TauCeti `Probability/PopulationSampling/SimpleRandom.lean` (`variance_expect_uniformOn_powersetCard`) and PaperLib `Statistics/SurveySampling/BlockDesign.lean` (`variance_subsetSampleMean_uniformSubsetMeasure`) have it for the sample mean |
| Bernoulli design, product of designs | present | Causalean `Designs/Bernoulli.lean`, `Stat/FiniteDesign/Product.lean` |
| Cluster randomization of `k` of `T` clusters | partial | Causalean `Designs/ClusterRandomization.lean` (`clusterDesign`) treats clusters independently. `ExperimentLib/Results/LinearInterference.lean` (`balancedDesign`) has complete randomization of clusters, but its results are means of the Horvitz–Thompson estimator, with no variance |
| Saturation design with fixed saturations | partial | `ExperimentLib/Core/Design/SaturationDesign.lean` (`crSatDesign`) randomizes the saturations and gives treatment probabilities; no variance of a linear statistic |
| Variance of a statistic with pair terms under complete randomization (D.1) | not found | `quadratic (form\|statistic)s?` and `four(th)?[- ](order )?moments?` match many files; the titles listed first concern Gaussian or algebraic quadratic forms. `variance of (a \|the )?(quadratic\|bilinear)`, `finite.?population U.?statistics?`, and `fourth[- ]order inclusion` found only a Gaussian result (TauCeti) and one paper file here. Not all matches were opened, so this is not a claim of absence |
| Cluster-stratified variance with pair terms (D.3) | not found | `(cluster\|block)[- ]stratified` matches only this paper's files; `stratified (randomi[sz]ation\|design\|sampling)` matches `Papers/DengXuKohaviWalker/`, which stratifies means. Again not a claim of absence |

## Not formalized

- **Appendix D.3**, the cluster-stratified closed forms. The decomposition and all four block formulas
  were checked by exact enumeration, as printed and as repaired (finding 6). The repairs are
  confirmed on instances with two and three clusters, not proved in general.
- **Section 8.0.1, after the bound**: consistency when `pn/(B² d_max²) → ∞`, and the optimal rate. For
  `d_max ≥ 1` the corrected bound gives `Var ≤ 8 B² d_max²/(pn)`, since `(d + 1)² ≤ 4d²` and
  `n − 1 ≥ n/2`, so the consistency claim stands (hand derivation). "Optimally efficient" is not made
  precise in the paper.
- **Section 8.0.2, random partitions**: that random equal clusters give the completely randomized
  variance on average (finding 3) is derived by hand and checked in Python.
- **Appendices B and C, the "≈" simplifications.** They replace the average baseline of the treated
  units (appendix B) or of the control units (appendix C) with the population average. Under complete
  randomization the simplified estimators are still exactly unbiased, because the mean baseline of a
  random subset has the population mean as its expectation (hand derivation; checked for `n = 5`).
- **Section 8.0.3, the advice on clusters**, which is informal.
- **Section 8.0.3, the bias for unequal saturations.** The paper describes it in words. The bias formula
  of Section 7 covers it.

## Review

Independent re-derivation, outline check, back-translation, and grading on 2026-12-24 (reports in
`~/data/experiment-lib/logs/jrn-714/batch-9/yu-airoldi-borgs-chayes-*.md`). The re-derivation found the
false design comparison, the bound of Section 8.0.2, and the contagion display, and replaced
`conditional` by `asStated` where the added conditions are presupposed. `VarianceBounds.lean`,
`DesignComparison.lean`, `paperClusterVar_mean_ne`, `paperClusterVar_pair_ne`, and `thm_AIE_unknown` were
written in response. The back-translations and grades of `thm_7_unknown`, `sec_8_0_1_bound_false_all`,
the four other `sec_8_0_2_` aliases on the bound and the comparison, `app_d_2_printed_mean`, and
`app_d_2_printed_pair`, and the regrade of `thm_7`, were written by the agent that made the changes.
A second reader then graded them from the Lean on 2026-12-24 and agreed with every grade.

## Statement grades

Back-translated from the Lean (step 9), then compared with the Paper outline. "Review" says which
entries were not written by a fresh reader.

```yaml
# Notation for every entry (from the blind back-translation; keep with the block):
# U is the finite set of units, n = |U|; z in {0,1}^U; a design D is any law on z.
# theta = (alpha, beta, gamma), gamma_{ki} the effect of k on i, and
# Y_i(z) = alpha_i + beta_i z_i + sum_k gamma_{ki} z_k (all k, including i).
# theta is supported on a network E when gamma_{ki} != 0 implies E(k,i).
# p_i = E[z_i], m_{ki} = E[z_k z_i]. TTE, ATE, AIE are the mean of Y_i(all) - Y_i(0),
# Y_i(only i) - Y_i(0), and Y_i(all but i) - Y_i(0).
# est(w,v) = sum_i (w_i z_i + v_i (1 - z_i)) Y_i(z); adj(w,v) replaces Y_i by Y_i - alpha_i.
# "Unbiased for T over E": E[estimator] = T(theta) for every theta supported on E.
# gcoef_{ki} = w_i m_{ik} + v_i (p_k - m_{ik}). CRD(k): uniform k-subset. Division by 0 is 0.
# simple(z) = (1/n) sum_i (Y_i(z) - alpha_i)/p_i; L_i = beta_i + sum_k p_i gamma_{ik}/p_k.
- alias: thm_1_coef
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every design D, network E, and weights w, v: est(w,v) is unbiased for TTE over E if and
    only if (a) w_i p_i + v_i (1 - p_i) = 0 for all i, (b) w_i p_i = 1/n for all i, and
    (c) gcoef_{ki} = 1/n for every (k,i) with E(k,i).
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For every design D, network E, and weights w, v: est(w,v) is unbiased for TTE over E if and
    only if, for every unit i, 0 < p_i < 1, w_i = 1/(n p_i), v_i = -1/(n (1 - p_i)); and for every
    edge (k,i), Pr(z_k = z_i) = 1.
- alias: thm_1_all_or_nothing
  label: "Theorem 1"
  grade: counterexample
  back_translation: |
    Let 0 < q < 1 and let D put everyone in treatment with probability q and nobody with
    probability 1 - q. Then for every network E, est(w,v) with w_i = 1/(n q),
    v_i = -1/(n (1 - q)) is unbiased for TTE over E.
- alias: thm_1_last_sentence_false
  label: "Theorem 1"
  grade: counterexample
  back_translation: |
    It is false that, on two units joined in both directions (E(k,i) iff k != i), every design D
    admits no weights w, v with est(w,v) unbiased for TTE. Equivalently, some design on two units
    has an unbiased individually weighted estimator on the complete graph.
- alias: thm_1_connected
  label: "Theorem 1"
  grade: repair
  back_translation: |
    Let E be a network whose reflexive-symmetric-transitive closure relates every pair of units.
    For every design D: there exist weights w, v with est(w,v) unbiased for TTE over E if and only
    if Pr(z_i = z_j) = 1 for all i, j and 0 < p_i < 1 for all i.
- alias: display_after_thm_1
  label: "Display after Theorem 1"
  grade: regularity
  back_translation: |
    Let D satisfy 0 < p_i < 1 for all i. For every theta (no network restriction), with the
    Horvitz-Thompson weights w_i = 1/(n p_i), v_i = -1/(n (1 - p_i)):
    E[est(w,v)] - TTE = (1/n) sum_k sum_i ( Cov(z_i, z_k)/Var(z_i) - 1 ) gamma_{ki},
    the sum over all ordered pairs including k = i (whose term is zero).
- alias: thm_2
  label: "Theorem 2"
  grade: repair
  back_translation: |
    Let D satisfy 0 < p_i < 1, let rho: U → R be arbitrary, and suppose that for every edge (k,i)
    (p_i - m_{ik}) (1 - p_i) = rho_i p_i (p_k - m_{ik}),
    that is E[z_i (1 - z_k)] (1 - p_i) = rho_i p_i E[(1 - z_i) z_k]. Then adj(w,v) with
    w_i = 1/(n p_i) and v_i = +rho_i/(n (1 - p_i)) is unbiased for TTE over E.
- alias: thm_2_printed_biased
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    Take U = {0,1}, D = CRD(1), and the single edge (k,i) = (0,1). Then (i) for every edge,
    (p_i - m_{ik}) (1 - p_i) = 1 * p_i (p_k - m_{ik}) (the ratio condition with rho = 1), and
    (ii) adj(w,v) with w_i = 1/(2 p_i), v_i = -1/(2 (1 - p_i)) is not unbiased for TTE over this
    network.
- alias: thm_2_iff
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For every design D, network E, and arbitrary weights w, v: adj(w,v) is unbiased for TTE over E
    if and only if w_i p_i = 1/n for all i and w_i m_{ik} + v_i (p_k - m_{ik}) = 1/n for every
    edge (k,i).
- alias: cor_3
  label: "Corollary 3"
  grade: regularity
  back_translation: |
    Let D satisfy 0 < p_i for all i, and p_k = p_i for every edge (k,i). Then adj(w,w) with
    w_i = 1/(n p_i), that is the statistic (1/n) sum_i (Y_i(z) - alpha_i)/p_i (treated and
    control units weighted alike), is unbiased for TTE over E.
- alias: cor_3_const
  label: "Corollary 3"
  grade: matched
  back_translation: |
    Let p be any real number with p_i = p for all i. Then for every theta and every z:
    adj(w,w)(z) with w_i = 1/(n p_i) equals (1/p) ( (1/n) sum_i Y_i(z) - (1/n) sum_i alpha_i ).
- alias: sec_7_bias
  label: "Section 7"
  grade: regularity
  back_translation: |
    Let D satisfy p_i != 0 for all i. For every theta, with w_i = 1/(n p_i):
    E[adj(w,w)] - TTE = (1/n) sum_k sum_i ( p_k / p_i - 1 ) gamma_{ki}.
- alias: sec_7_bias_simpleEst
  label: "Section 7"
  grade: regularity
  back_translation: |
    Define simple(z) = (1/n) sum_i (Y_i(z) - alpha_i)/p_i. If p_i != 0 for all i, then for every
    theta: E[simple] - TTE = (1/n) sum_i sum_k ( p_i / p_k - 1 ) gamma_{ik}.
- alias: sec_7_estimator_eq_influences
  label: "Section 7"
  grade: regularity
  back_translation: |
    Let p_i != 0 for all i and define the influence L_i = beta_i + sum_k p_i gamma_{ik} / p_k.
    Then for every z: simple(z) = (1/n) sum_i L_i z_i / p_i.
- alias: sec_7_tte_eq_mean_infl
  label: "Section 7"
  grade: regularity
  back_translation: |
    Let p_i != 0 for all i, and p_i = p_k whenever gamma_{ik} != 0. Then TTE = (1/n) sum_i L_i.
- alias: sec_7_unbiased
  label: "Section 7"
  grade: regularity
  back_translation: |
    Let p_i != 0 for all i, and p_i = p_k whenever gamma_{ik} != 0. Then E[simple] = TTE.
- alias: sec_8_variance
  label: "Section 8"
  grade: regularity
  back_translation: |
    For every design with p_i != 0 for all i and every theta:
    Var(simple) = sum_i sum_j L_i L_j Cov(z_i, z_j) / (n^2 p_i p_j).
- alias: sec_8_0_1_crd
  label: "Section 8.0.1 (complete randomization)"
  grade: regularity
  back_translation: |
    Under CRD(k) with 0 < k ≤ n and n ≥ 2, p = k/n, for every theta:
    Var(simple) = (1 - p) / (p (n - 1)) * popVar(L),
    where popVar(f) = (1/n) sum f^2 - ((1/n) sum f)^2 and L is the influence under CRD(k)
    (all marginals are p, so L_i = beta_i + sum_k gamma_{ik}).
- alias: sec_8_0_1_cov_crd
  label: "Section 8.0.1 (complete randomization)"
  grade: side result
  back_translation: |
    Under CRD(k) with 0 ≤ k ≤ n and n ≥ 2, p = k/n, for all units i, j:
    Cov(z_i, z_j) = p (1 - p) if i = j, and -p (1 - p)/(n - 1) otherwise.
- alias: sec_8_0_1_bound_false
  label: "Section 8.0.1 (variance bound)"
  grade: counterexample
  back_translation: |
    For every 0 < B there is a theta on two units with |beta_i| ≤ B, |gamma_{ik}| ≤ B, every
    unit having at most 0 units k with gamma_{ik} != 0, such that for every design D,
    popVar(L) = B^2 and B^2 * 0^2 < popVar(L).
- alias: sec_8_0_1_bound_false_all
  label: "Section 8.0.1 (variance bound)"
  grade: counterexample
  back_translation: |
    Let 0 < B and d ≥ 0. On two groups of d+1 units, let beta_i = B in one group and -B in the
    other, and gamma_{ij} = beta_i for distinct i, j in the same group, 0 otherwise. Then
    |beta_i| ≤ B, |gamma_{ik}| ≤ B, gamma_{ii} = 0, every unit has exactly d units k with
    gamma_{ik} != 0, and under CRD(k) for every 0 < k ≤ 2(d+1): popVar(L) = B^2 (d+1)^2 and
    B^2 d^2 < popVar(L).
- alias: sec_8_0_1_bound_corrected
  label: "Section 8.0.1 (variance bound)"
  grade: repair
  back_translation: |
    Under CRD(k) with 0 < k ≤ n: if |beta_i| ≤ B, |gamma_{ik}| ≤ B for all i, k, and each i has
    at most d units k (itself included if gamma_{ii} != 0) with gamma_{ik} != 0, then
    popVar(L) ≤ B^2 (d + 1)^2.
- alias: sec_8_0_1_variance_bound
  label: "Section 8.0.1 (variance bound)"
  grade: repair
  back_translation: |
    Under CRD(k) with 0 < k ≤ n, n ≥ 2, p = k/n, for every theta with |beta_i| ≤ B and |gamma_{ik}| ≤ B for all i, k, and at most d units k with gamma_{ik} != 0 for each i:
    Var(simple) ≤ (1 - p)/(p (n - 1)) * B^2 (d + 1)^2.
- alias: sec_8_0_2_pr
  label: "Section 8.0.2 (cluster randomization)"
  grade: matched
  back_translation: |
    Let pi: U → C map units to a finite set of T clusters, k ≤ T, and let the cluster design
    draw a CRD(k) on C and give each unit its cluster's treatment. Then p_i = k/T for every i.
- alias: sec_8_0_2_variance
  label: "Section 8.0.2 (cluster randomization)"
  grade: regularity
  back_translation: |
    Under the cluster design with 0 < k ≤ T and T ≥ 2, p = k/T, for every theta:
    Var(simple) = (1 - p)/(p (T - 1)) * popVar_C(L'),
    where L'_tau = (T/n) sum_{i: pi(i) = tau} L_i, popVar_C averages over the T clusters, and L is
    the influence under this design. Cluster sizes are arbitrary (empty clusters allowed).
- alias: sec_8_0_2_bound_false
  label: "Section 8.0.2 (variance bound)"
  grade: counterexample
  back_translation: |
    Let 0 < B and d ≥ 0. In the example of sec_8_0_1_bound_false_all take the two groups as
    clusters (T = 2). Effects are bounded by B, gamma_{ii} = 0, both clusters have n/T units and
    average out-degree d, and under the cluster design with 0 < k ≤ 2 treated clusters:
    popVar_C(L') = B^2 (d+1)^2 and B^2 d^2 < popVar_C(L').
- alias: sec_8_0_2_bound_corrected
  label: "Section 8.0.2 (variance bound)"
  grade: repair
  back_translation: |
    Under the cluster design with 0 < k ≤ T and clusters of equal size n/T: if |beta_i| ≤ B and
    |gamma_{ik}| ≤ B for all i, k, and the average over each cluster of the out-degree
    #{k : gamma_{ik} != 0} is at most the real number d, then popVar_C(L') ≤ B^2 (d+1)^2.
- alias: sec_8_0_2_variance_bound
  label: "Section 8.0.2 (variance bound)"
  grade: repair
  back_translation: |
    Under the hypotheses of sec_8_0_2_bound_corrected and T ≥ 2, with p = k/T:
    Var(simple) ≤ (1 - p)/(p (T - 1)) * B^2 (d+1)^2.
- alias: sec_8_0_2_comparison_false
  label: "Section 8.0.2 (design comparison)"
  grade: counterexample
  back_translation: |
    Let g be any real number. For s = 0, 1, 2, ... take T = 2(s+1) clusters of s+1 pairs, so
    n = 4(s+1)^2, with beta = 1 and -1 in each pair, gamma = g between the two members of a pair
    in both directions, and 0 otherwise. Then T/n → 0, and for every s: |beta_i| and |gamma_{ij}|
    are at most max(1, |g|), gamma_{ii} = 0, every out-degree is at most 1, every cluster has
    2(s+1) units, and both the cluster design treating s+1 clusters and CRD(n/2) have p_i = 1/2.
    Var(simple) = 0 under the cluster design, and Var(simple) > 0 under CRD(n/2).
- alias: sec_8_0_3_pr
  label: "Section 8.0.3 (saturation design)"
  grade: matched
  back_translation: |
    Let pi: U → C, n_tau = #{i: pi(i) = tau}, and k_tau ≤ n_tau. The saturation design runs
    independent CRD(k_tau) within each cluster. Then p_i = k_{pi(i)} / n_{pi(i)}.
- alias: sec_8_0_3_variance
  label: "Section 8.0.3 (saturation design)"
  grade: regularity
  back_translation: |
    Under the saturation design with 0 < k_tau ≤ n_tau and n_tau ≥ 2 for every cluster tau,
    p_tau = k_tau/n_tau, for every theta:
    Var(simple) = sum_tau (1 - p_tau) n_tau^2 / (p_tau n^2 (n_tau - 1)) * V_tau,
    where V_tau is the population variance (divisor n_tau) of L_i over the units of cluster tau,
    and L_i = beta_i + sum_k p_{pi(i)} gamma_{ik} / p_{pi(k)}.
- alias: sec_8_0_3_variance_uniform
  label: "Section 8.0.3 (saturation design)"
  grade: regularity
  back_translation: |
    Under the same hypotheses, if p_tau = p for every tau:
    Var(simple) = (1 - p)/(p n) * sum_tau n_tau^2 / (n (n_tau - 1)) * V_tau.
- alias: sec_8_0_3_unbiased
  label: "Section 8.0.3 (saturation design)"
  grade: regularity
  back_translation: |
    Under the saturation design with 0 < k_tau ≤ n_tau for all tau and a common saturation
    p_tau = p: E[simple] = TTE for every theta (no network restriction).
- alias: thm_4_coef
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Let E have no self-loops. For every design and weights: est(w,v) is unbiased for ATE over E if
    and only if w_i p_i + v_i (1 - p_i) = 0 and w_i p_i = 1/n for all i, and gcoef_{ki} = 0 for
    every edge (k,i).
- alias: thm_4
  label: "Theorem 4"
  grade: regularity
  back_translation: |
    Let E have no self-loops. For every design and weights: est(w,v) is unbiased for ATE over E if
    and only if for every i, 0 < p_i < 1, w_i = 1/(n p_i), v_i = -1/(n (1 - p_i)); and
    E[z_i z_k] = p_i p_k for every edge (k,i).
- alias: cor_5
  label: "Corollary 5"
  grade: regularity
  back_translation: |
    Let 0 < p_i < 1 for all i and E[z_i z_k] = p_i p_k for all i != k. Then est(w,v) with the
    Horvitz-Thompson weights is unbiased for ATE over the complete network without self-loops.
- alias: cor_5_bernoulli
  label: "Corollary 5"
  grade: regularity
  back_translation: |
    Let 0 < q_i < 1 and assign units independently, z_i ~ Bernoulli(q_i). Then est(w,v) with
    w_i = 1/(n q_i), v_i = -1/(n (1 - q_i)) is unbiased for ATE over the complete loop-free
    network.
- alias: thm_6
  label: "Theorem 6"
  grade: regularity
  back_translation: |
    Let E have no self-loops, 0 < p_i and rho_i != 1 for all i, and E[z_i z_k] = rho_i p_k for every
    edge (k,i) (the cross-multiplied form of P(z_i = 1 | z_k = 1) = rho_i). Then adj(w,v) with
    w_i = 1/(n p_i) and v_i = -rho_i / (n p_i (1 - rho_i)) is unbiased for ATE over E.
- alias: thm_6_crd
  label: "Theorem 6"
  grade: regularity
  back_translation: |
    Under CRD(m) with 0 < m < n and E without self-loops, adj(w,v) with w_i = 1/(n (m/n)) and
    v_i = -rho / (n (m/n) (1 - rho)), rho = (m - 1)/(n - 1), is unbiased for ATE over E.
- alias: thm_7_unknown
  label: "Theorem 7"
  grade: regularity
  back_translation: |
    Let n ≥ 2. For every design D and all weights w, v: est(w,v) is not unbiased for AIE over the
    complete loop-free network, that is, E[est(w,v)] = AIE(theta) fails for some theta with
    gamma_{ii} = 0 for all i and no other restriction.
- alias: thm_7
  label: "Theorem 7"
  grade: regularity
  back_translation: |
    Let E have no self-loops and at least one edge. For every design D and all weights w, v:
    est(w,v) is not unbiased for AIE over E.
- alias: thm_7_empty
  label: "Theorem 7"
  grade: side result
  back_translation: |
    For every design D, on the network with no edges, est(0,0) (identically zero) is unbiased for
    AIE.
- alias: thm_8
  label: "Theorem 8"
  grade: regularity
  back_translation: |
    Let E have no self-loops, p_i < 1 and rho_i != 0 for all i, and p_k - m_{ik} = rho_i (1 - p_i)
    for every edge (k,i) (cross-multiplied P(z_k = 1 | z_i = 0) = rho_i). Then adj(w,v) with w = 0
    and v_i = 1/(n rho_i (1 - p_i)) is unbiased for AIE over E.
- alias: thm_8_crd
  label: "Theorem 8"
  grade: regularity
  back_translation: |
    Under CRD(m) with 0 < m < n and E without self-loops, adj(0,v) with
    v_i = 1/(n (m/(n - 1)) (1 - m/n)) is unbiased for AIE over E.
- alias: app_d_decomposition
  label: "Appendix D (decomposition)"
  grade: matched
  back_translation: |
    For all w, v, theta, z:
    est(w,v)(z) = sum_i v_i alpha_i + sum_i L_i z_i + (1/2) sum_i sum_j H_ij z_i z_j,
    where L_i = (w_i - v_i) alpha_i + w_i beta_i + sum_k v_k gamma_{ik} and
    H_ij = (w_i - v_i) gamma_{ji} + (w_j - v_j) gamma_{ij}. The double sum includes i = j.
- alias: app_d_coefH_symm
  label: "Appendix D (decomposition)"
  grade: side result
  back_translation: |
    For all w, v, theta, i, j: H_ij = H_ji.
- alias: app_d_coefH_diag
  label: "Appendix D (decomposition)"
  grade: side result
  back_translation: |
    If gamma_{ii} = 0 for all i, then H_ii = 0 for all i.
- alias: app_d_general_variance
  label: "Appendix D (general variance)"
  grade: regularity
  back_translation: |
    Fix any linear order on U. For every design, w, v, and theta with gamma_{ii} = 0:
    Var(est(w,v)) = sum_i sum_j L_i L_j Cov(z_i, z_j)
      + 2 sum_i sum_{j<k} L_i H_jk Cov(z_i, z_j z_k)
      + sum_{i<j} sum_{k<l} H_ij H_kl Cov(z_i z_j, z_k z_l).
- alias: app_d_1_moments
  label: "Appendix D.1 (moments)"
  grade: matched
  back_translation: |
    Under CRD(k), k ≤ n, for every set A of units:
    E[ prod_{a in A} z_a ] = k(k-1)...(k-|A|+1) / ( n(n-1)...(n-|A|+1) ).
- alias: app_d_1_moment_four
  label: "Appendix D.1 (moments)"
  grade: side result
  back_translation: |
    For all natural numbers n, k:
    (k falling 4)/(n falling 4) = (k/n) ((k-1)/(n-1)) ((k-2)/(n-2)) ((k-3)/(n-3)).
- alias: app_d_1_variance_printed
  label: "Appendix D.1 (variance)"
  grade: counterexample
  back_translation: |
    On U = {0,1,2,3} under CRD(2), take w = 1, v = 0, alpha = (1,0,0,0), beta = 0, and the only
    nonzero effect gamma_{10} = 1. Then Var(est(1,0)) differs from paperCRDVar(L, H), where
    paperCRDVar is the Lean-defined formula equal to the one in app_d_1_variance except that the
    L-H term has coefficient 1 in place of 2.
- alias: app_d_1_variance_sub
  label: "Appendix D.1 (variance)"
  grade: side result
  back_translation: |
    For every finite U, natural k, and any L, H (no symmetry, no k ≤ n), with p = k/n:
    paperCRDVar - crdVarFormula
      = - (1-p) p (np-1)/((n-1)(n-2)) * ( n sum_i L_i sum_j H_ij - 2 (sum_i L_i) S ),
    S = (1/2) sum_{i,j} H_ij.
- alias: app_d_1_variance
  label: "Appendix D.1 (variance)"
  grade: repair
  back_translation: |
    Under CRD(k), 0 ≤ k ≤ n, n ≥ 4, for all w, v and theta with gamma_{ii} = 0, p = k/n:
    Var(est(w,v)) =
      (1-p) p n^2/(n-1) * [ (1/n) sum L_i^2 - ((1/n) sum L_i)^2 ]
    + 2 (1-p) p (np-1)/((n-1)(n-2)) * ( n LH - 2 (sum L_i) S )
    + p (np-1)/(n-1) * [ (np-2)/(n-2) * (np-3)/(n-3) - p (np-1)/(n-1) ] * S^2
    + n p (1-p) (np-1)(np-2)/((n-1)(n-2)(n-3)) * sum_i D_i^2
    + n p (1-p) (np-1)/((n-1)(n-2)) * (1 - (np-2)/(n-3)) * Q,
    with D_i = sum_j H_ij, S = (1/2) sum_i D_i, Q = (1/2) sum_{i,j} H_ij^2,
    LH = sum_i L_i D_i.
- alias: app_d_2_printed_mean
  label: "Appendix D.2 (cluster randomization)"
  grade: counterexample
  back_translation: |
    Take 4 clusters of 2 units, treat 2 clusters by CRD, w = 1, v = 0, alpha = beta = 0, and one
    nonzero effect gamma = 1 between the two units of one cluster. For every real c,
    Var(est(1,0)) differs from paperClusterVar(L', H'_diag, c Ht), where L'_tau is the cluster sum
    of L_i, H'_{tau tau} the sum of H_ij over pairs inside tau, Ht the cluster pair coefficient of
    app_d_2_reduction, and paperClusterVar the Lean-defined formula that follows the printed
    display with G_{tau tau'} = c Ht_{tau tau'} for H'_{tau tau'} + H'_{tau' tau}: the squared mean
    is of L'_tau alone, and the L-H term has coefficient 1.
- alias: app_d_2_printed_pair
  label: "Appendix D.2 (cluster randomization)"
  grade: counterexample
  back_translation: |
    The same design, weights, and formula, with alpha = 1 at one unit of cluster 0, beta = 0, and
    one nonzero effect gamma = 1 into that unit from a unit of cluster 1. For c = 1 and for c = 2,
    Var(est(1,0)) differs from paperClusterVar(L', H'_diag, c Ht).
- alias: app_d_2_reduction
  label: "Appendix D.2 (cluster randomization)"
  grade: side result
  back_translation: |
    For any cluster map pi: U → C, any L: U → R and H: U x U → R (no symmetry), and any cluster
    assignment z':
    Q_U(L,H)(z' o pi) = Q_C(Lt, Ht)(z'),
    where Q(L,H)(z) = sum L_i z_i + (1/2) sum_{i,j} H_ij z_i z_j,
    Lt_tau = sum_{pi(i)=tau} L_i + (1/2) sum_{pi(i)=pi(j)=tau} H_ij, and
    Ht_{tau tau'} = sum_{pi(i)=tau, pi(j)=tau'} H_ij for tau != tau', 0 on the diagonal.
- alias: app_d_2_variance
  label: "Appendix D.2 (cluster randomization)"
  grade: repair
  back_translation: |
    Let pi: U → C with T = |C| ≥ 4, 0 ≤ k ≤ T, and let clusters be treated by CRD(k), units
    taking their cluster's treatment. For all w, v, theta (self-effects allowed):
    Var(est(w,v)) equals the formula of app_d_1_variance evaluated on C (n replaced by T,
    p = k/T) with coefficients Lt, Ht built as above from L and H of app_d_decomposition.
```

## Proof sketches

```yaml
- label: "Theorem 1"
  sketch: |
    `E_linEst` writes E[est(w,v)] as a linear form in (alpha, beta, gamma), and `LF_eq_iff`
    matches coefficients on unit-vector parameters, giving `unbiasedTTE_iff_coef`. The alpha and
    beta equations force 0 < E z_i < 1 and the Horvitz-Thompson weights; each edge equation then
    becomes a sum of two nonnegative terms equal to zero, so E z_i z_k = E z_i = E z_k, that is
    P(z_k = z_i) = 1 (`thm_TTE`). The printed last sentence fails because the all-or-nothing
    design with these weights is unbiased on every network (`aon_unbiasedTTE`, used at two units
    in `thm_TTE_last_sentence_false`); the paper's inference from "every edge is perfectly
    correlated" to nonexistence does not follow. The repair `thm_TTE_connected` chains
    P(z_k = z_i) = 1 along paths of a connected network.
- label: "Display after Theorem 1"
  sketch: |
    `bias_HT` expands E[est] with `E_linEst`; the Horvitz-Thompson weights cancel the alpha
    coefficients and turn the beta coefficients into 1/n. The remaining gamma coefficient minus
    1/n is rewritten with `Cov_zr` and `Var_zr` as (Cov/Var - 1)/n.
- label: "Theorem 2"
  sketch: |
    `thm_TTE_2_iff` matches coefficients for the baseline-adjusted estimator: w_i E z_i = 1/n and
    each edge's gamma coefficient equals 1/n. With v_i = +rho_i/(n (1 - E z_i)) the edge equation
    is the ratio condition multiplied out (`thm_TTE_2`). The printed minus sign fails for two
    units, one edge, one treated by complete randomization, with rho = 1
    (`thm_TTE_2_printed_biased`); the paper's own proof derives the plus sign.
- label: "Corollary 3"
  sketch: |
    `thm_TTE_corr` checks the equations of `thm_TTE_2_iff` with w = v = 1/(n E z_i): on an edge
    the gamma coefficient is w_i E z_k, which is 1/n because the marginals agree. The simplified
    form for a common p is an algebraic identity at every assignment (`thm_TTE_corr_const`).
- label: "Section 7"
  sketch: |
    `simpleEst_eq_infl` regroups the double sum over edges by the treated unit, so the estimator is
    (1/n) sum L_i z_i / E z_i, and `E_simpleEst` gives its mean, the average influence.
    Subtracting `tte_eq` gives the bias (`bias_simpleEst`; `bias_simple` does the same through
    `E_adjEst`). With equal marginals across every nonzero effect the ratios are one.
- label: "Section 8"
  sketch: |
    `var_simpleEst` writes the estimator as a linear combination of the z_i with coefficients
    L_i/(n E z_i) (`simpleEst_eq_infl`) and applies the variance of a linear combination.
- label: "Section 8.0.1 (complete randomization)"
  sketch: |
    `cov_crd` reads the covariances from `pr_crd` and `mm_crd`. `var_simpleEst_crd` notes that all
    marginals equal k/n, applies the variance of a linear statistic under complete randomization
    (`var_crd_lin`, from `Var_crdOn_linear'`), and rearranges into the population variance.
- label: "Section 8.0.1 (variance bound)"
  sketch: |
    The printed bound B^2 d_max^2 drops the direct effect from L_i. It fails for two units with no
    edges and beta = (B, -B) (`popVar_bound_paper_false`), and at every d for two complete groups of
    d + 1 units whose effects are all B in one group and -B in the other: there L_i is B(d + 1) or
    -B(d + 1), so the population variance is B^2 (d + 1)^2 (`popVar_infl_crd_clique`). For the
    repair, `abs_infl_crd_le` bounds |L_i| by B(d + 1), `popVar_le_sq` bounds the population variance
    by the square of that, and `var_simpleEst_crd_le` inserts it into the variance formula.
- label: "Section 8.0.2 (cluster randomization)"
  sketch: |
    `pr_clusterRD` is the pushforward of the cluster-level marginals. `var_simpleEst_clusterRD`
    groups the influence form of the estimator by cluster, obtaining a linear statistic of the
    cluster assignment with coefficients proportional to L'_tau, and applies `var_crd_lin` over
    the clusters. Equal cluster sizes are not used.
- label: "Section 8.0.2 (variance bound)"
  sketch: |
    The same slip and the same example, with the two groups as clusters: the cluster means of L are
    B(d + 1) and -B(d + 1) (`popVar_clusterInfl_clique`). For the repair, all marginals are equal, so
    |L_i| is at most B times one plus the out-degree of i (`abs_infl_le_outDeg`). Averaging over a
    cluster of size n/T gives |L'_tau| at most B(d + 1) (`popVar_clusterInfl_le`, by `popVar_le_sq`),
    and `var_simpleEst_clusterRD_le` inserts this into the variance formula.
- label: "Section 8.0.2 (design comparison)"
  sketch: |
    Build every cluster from pairs with direct effects 1 and -1 and mutual effect g. The influences
    are g + 1 and g - 1, so every cluster mean equals g, and `var_simpleEst_clusterRD` gives variance
    zero (`var_pair_clusterRD`). The population variance of L is 1, so `var_simpleEst_crd` gives
    (1 - p)/(p(n - 1)) under complete randomization, which is positive (`var_pair_crd`).
    `clusterRD_larger_false` takes 2(s + 1) clusters of s + 1 pairs, so that T/n = 1/(2(s + 1)) tends
    to zero while the out-degree stays at most one. The printed argument compares upper bounds of
    the two variances, and a larger bound does not make the variance larger. There is no repair.
- label: "Section 8.0.3 (saturation design)"
  sketch: |
    The design is a product of within-cluster complete randomizations (`satRD`). The estimator
    splits into one linear statistic per cluster, so the variance is the sum of cluster variances
    (`var_prod_sum`), each computed by `var_crd_lin`. The uniform formula is algebra, and
    unbiasedness under a common saturation follows from `simpleEst_unbiased`.
- label: "Theorem 4"
  sketch: |
    `unbiasedATE_iff_coef` matches coefficients on a network without self-edges: the ATE puts
    weight zero on every edge effect. The alpha and beta equations force the Horvitz-Thompson
    weights, and then the edge coefficient is Cov(z_i, z_k) divided by a positive number
    (`gcoef_HT`), so it vanishes exactly when the pair is uncorrelated (`thm_ATE`).
- label: "Corollary 5"
  sketch: |
    `cor_ATE` applies `thm_ATE` to the complete network without self-loops under pairwise
    uncorrelated treatments. `cor_ATE_bernoulli` supplies the marginals and pairwise moments of
    Causalean's Bernoulli design.
- label: "Theorem 6"
  sketch: |
    `unbiasedATEAdj_iff_coef` reduces unbiasedness to w_i E z_i = 1/n and a zero coefficient on
    every edge; substituting E z_i z_k = rho_i E z_k into the stated v_i gives zero (`thm_ATE_2`).
    `thm_ATE_2_crd` verifies the condition with rho = (m - 1)/(n - 1) from `mm_crd`.
- label: "Theorem 7"
  sketch: |
    `thm_AIE` takes one edge (k,i). The alpha and beta equations give w_i E z_i = 0 and
    v_i (1 - E z_i) = 0, and moment bounds then show that the edge coefficient is zero in every
    case, including E z_i in {0,1}, which the paper's proof skips, so it cannot equal 1/n. When the
    network is unknown the model class is the complete network, which has an edge as soon as there
    are two units (`thm_AIE_unknown`). For a given network without edges the AIE is zero and zero
    weights are unbiased (`thm_AIE_empty`).
- label: "Theorem 8"
  sketch: |
    `unbiasedAIEAdj_iff_coef` requires w_i E z_i = 0 and edge coefficient 1/n. With w = 0 and
    v_i = 1/(n rho_i (1 - E z_i)) the coefficient is v_i E[(1 - z_i) z_k] = 1/n (`thm_AIE_2`).
    `thm_AIE_2_crd` verifies rho = m/(n - 1) from `mm_crd`.
- label: "Appendix D (decomposition)"
  sketch: |
    `linEst_eq` expands each unit's term using z_i^2 = z_i, moves the control-weight terms to the
    unit whose treatment they carry, and symmetrizes the product terms into a half-sum over all
    ordered pairs with coefficients H (`coefH_symm`). Without self-edges H_ii = 0 (`coefH_diag`),
    and the half-sum is the printed sum over i < j (`qstat_eq_lt`).
- label: "Appendix D (general variance)"
  sketch: |
    `Var_linEst_general` removes the constant from `linEst_eq`, rewrites the quadratic part over
    pairs i < j, and expands the variance of a sum of two linear combinations
    (`Var_qstat_general`).
- label: "Appendix D.1 (moments)"
  sketch: |
    `E_crd_prod` is the uniform-subset product moment: the expectation of the product over a set of
    m distinct units is the falling-factorial ratio `crdMom n k m`, with closed forms
    `crdMom_one` to `crdMom_four`.
- label: "Appendix D.1 (variance)"
  sketch: |
    `Var_crd_qstat_mom` computes E[Q^2] by writing the second to fourth moments for arbitrary
    indices with Kronecker deltas and collapsing the sums; `Var_crd_qstat` substitutes the closed
    moments for n >= 4. The result is the printed formula with the linear-by-pair term doubled
    (`paperCRDVar_sub`): the factor 2 of the general display is lost on substitution. A four-unit,
    one-edge example shows that the printed value differs from the variance (`paperCRDVar_ne`).
- label: "Appendix D.2 (cluster randomization)"
  sketch: |
    `qstat_cluster` groups the statistic by cluster: within-cluster pair terms become linear in
    the cluster indicator, and cross-cluster pairs give cluster-level pair coefficients.
    `Var_clusterCRD_linEst` then applies the corrected complete-randomization formula
    (`Var_crd_qstat`) to the clusters. The printed display (`paperClusterVar`) is compared with this
    formula on four clusters of two units. With one edge inside a cluster all cross-cluster
    coefficients vanish and only the squared mean is wrong (`paperClusterVar_mean_ne`). With one edge
    between two clusters the pair terms are wrong under either reading of H'
    (`paperClusterVar_pair_ne`).
```
