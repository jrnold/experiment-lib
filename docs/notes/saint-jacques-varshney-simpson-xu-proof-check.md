# Proof check: Saint-Jacques, Varshney, Simpson, and Xu, "Using Ego-Clusters to Measure Network Effects at LinkedIn" (arXiv:1903.08755v1)

Source: arXiv:1903.08755v1 (20 March 2019, the only version), LaTeX e-print `ms.tex` in
`~/data/experiment-lib/papers/1903.08755/src/`, licence arXiv non-exclusive distribution 1.0
(`formalPapers := .ineligible`). Lean: `ExperimentLib/Papers/SaintJacquesVarshneySimpsonXu/`
(namespace `SaintJacquesVarshneySimpsonXu`).

Read from: LaTeX source

## Summary

A short industry paper. It has no numbered theorems; its mathematical content is the one-out
assumption and the ego-level comparison of §2, two pseudocode algorithms, the loss rate of
§3.1, and a three-line argument in §3.3 (two displays for the expected treated share of an
ego's peers, equations (1) and (2), and a monotonicity claim) for why loss makes the test
conservative. The design itself holds up: under neighborhood interference and zero loss the
ego-level difference in means is unbiased for the average pure network effect, and the
conservativeness conclusion is true, in fact more generally than the paper's argument shows.
The supporting displays are loose.

1. **Equation (2) is not what the design estimates (minor; verified in Lean and the mirror
   test).** "We are in fact estimating `Y_i(1, 1 - α(1 - p)) - Y_i(1, α p)`" evaluates the
   outcome at the expected exposures. The design estimates
   `E Y_i(1, p_i^T) - E Y_i(1, p_i^C)`, which equals (2) when `Y_i(1, ·)` is affine. For
   `Y_i(1, x) = x³`, `α = p = 1/2`, and a fair coin for the lost alter, the target is `1/2` and
   (2) is `13/32` (`feasibleEffect_counterexample`).
2. **The §3.3 expected-exposure displays need every lost alter to be treated with probability
   `p` (minor; verified in Lean and the mirror test).** A lost alter can be another cluster's
   ego, and Algorithm 1 treats every ego. In a four-unit instance with two adjacent egos
   (`α = 1/2`, `p = 1/2`), the expected treated shares are `1` and `1/2`, not `3/4` and `1/4`,
   and the claimed symmetry fails (`expectedExposure_counterexample`). §4.1's algorithm gives
   each ego "just enough alters", so an ego's unpicked peers can later become egos, and the
   feed-impressions graph the paper recommends is directed; either way the instance is in the
   paper's setting.
3. **The displayed one-out assumption is weaker than its gloss (minor; verified in Lean).** The
   display `Y_i(Z_i, Z_{N(i)} = 1) = Y_i(Z_i, Z_I = 1)` constrains outcomes only when every
   neighbour is treated, so it does not define `Y_i(Z_i, Z_{-i} = 0)`, which the pure network
   effect uses (`oneOutDisplay_not_nia`). The next sentence states neighborhood interference,
   which I formalize.
4. **Conservativeness holds, and more generally (remark; verified in Lean).** For monotone
   `Y_i(1, ·)`, `|(2)| ≤ |(1)|`, strictly when `α > 0` and `Y_i(1, ·)` is strictly increasing;
   at `α = 0` the two coincide, so "always larger" holds only weakly. More usefully, the actual
   target lies in `[0, (1)]` for every law of the lost alters' treatments
   (`armContrast_mem_Icc`, `egoContrast_mem_Icc`), because the lost alters' treated share has
   the same law in both arms. This survives findings 1 and 2.
5. **"(or control)" in §2 (nit).** With egos all in control the contrast is
   `Y_i(0, 1) - Y_i(0, 0)`, not the displayed `Y_i(1, 1) - Y_i(1, 0)`
   (`egos_control_effect`).
6. **Algorithm 2's pseudocode (nit; checked in the mirror test and in Lean).** It records
   `len(clusters[memberId]) / len(alters)`, the share of alters kept, as `egoLossRate`, and its
   stopping rule averages `lossRates[:-20]` (all but the last 20) instead of the last 20. As
   printed the loop cannot start (the mean of an empty list), and with only the slice fixed it
   stops after the first ego.

## Paper outline

Written on 2026-12-15 from `ms.tex`, before any Lean. The paper has no numbered theorems: its
only numbered displays are equations (1) (`\label{ideal}`) and (2) (`\label{feasible}`), and its
two numbered algorithms (`\label{treatment_assgt_algo}`, `\label{mock_algo}`). The other entries
are labelled by section (the LaTeX section numbering: §2 "Overview of ego-network clustering",
§3.1 "Definitions and Objectives", §3.2 "Toy clustering procedure", §3.3 "Our approach: design
principles", §4 "Proposed algorithm and validation", §5 "Practical considerations", §6
"Application and Results"). Statements are verbatim from `ms.tex`, with `\yi` written `Y_i`;
`[...]` marks omitted prose.

```yaml
estimand: |
  The one-out (pure) network effect on egos,
  Y_{i}(Z_{i} = 1, Z_{-i} = 1) - Y_{i}(Z_{i} = 1, Z_{-i} = 0),
  averaged over the selected egos, estimated by a two-sample t-test between egos
  whose alters are all treated and egos whose alters are all control
settings:
  ego-cluster-design:
    random: "the ego-level coins (one per ego cluster; Algorithm 1 uses flipCoin(probability=0.5)), and, for units outside the clusters, the platform's own Bernoulli(p) assignment"
    fixed: "the network N(i), the potential outcomes Y_i(z) of every member, the clustering (egos, their cluster alters, and hence each ego's loss rate)"
    law: "ego-level Bernoulli randomization: each ego cluster's alters are all treated or all control by one coin; egos are all treated (Algorithm 1), all control, or given their alters' treatment; members outside the clusters are treated with probability p"
    results: ["§2 one-out network effect assumption", "§2 pure and total network effects", "Algorithm 1", "§2 two-sample t-test between egos", "§3.1 loss rate", "§3.3 expected peer exposure", "Equation (1)", "Equation (2)", "§3.3 conservativeness"]
  clustering-procedures:
    random: "the order in which candidate egos are drawn (a uniformly random member in Algorithm 2, a shuffled order within degree bins in §4.1)"
    fixed: "the network"
    law: "sequential greedy selection of egos and their not-yet-selected peers, stopped by a loss-rate rule"
    results: ["Algorithm 2", "§3.2 validity trade-offs", "§4.1 stratified clustering algorithm", "§4.2 automatic validation"]
  empirical:
    random: "LinkedIn data"
    fixed: "not applicable"
    law: "not applicable: empirical tables, figures, and case studies"
    results: ["§5 practical considerations", "§6 applications"]
results:
  - label: "§2 one-out network effect assumption"
    kind: assumption
    source: own
    statement: |
      Call $N(i)$ the neighborhood of user $i$ in the network: Depending on the application,
      this may refer to all other users that $i$ is connected to, or all users that $i$ has
      interacted with in the past, for example. [...] In terms of potential outcomes, we
      assume that:

      \[Y_{i}\left( Z_{i},\ Z_{j \in N\left( i \right)} = 1 \right) = Y_{i}\left( Z_{i},\ Z_{j \in I} = 1 \right)\]

      Where \(Y_{i}\) denotes the potential outcome for individual \emph{i},
      \(Z_{i}\) denotes the individual's own treatment status (Z=1 for
      treated, 0 for control), and \(Z_{j}\) denotes other individual's
      treatment status. In other words, an individual's outcome depends only
      on their own treatment as well as their immediate neighbor's. [...]
      In the following, we simply write \(Z_{j \in N\left( i \right)}\) as \(Z_{- i}\).
    inherits: []
    depends_on: []
    readings:
      - choice: "the display or the sentence after it"
        reading: "neighborhood interference: Y_i(z) = Y_i(z') whenever z_i = z'_i and z_j = z'_j for every j in N(i) (Core's NIA), with N(i) possibly directed"
        evidence: "the next sentence says the outcome 'depends only on their own treatment as well as their immediate neighbor's', and the paper later uses Y_i(Z_i = 1, Z_{-i} = 0), which the display alone does not define; the display (only the all-treated neighbourhood) is strictly weaker, which is a finding"
      - choice: "whether N(i) is symmetric"
        reading: "not assumed: N(i) is an arbitrary set of in-neighbours not containing i"
        evidence: "the paper allows 'all users that i has interacted with in the past' and recommends the past-feed-impressions graph, which is directed"
  - label: "§2 pure and total network effects"
    kind: result
    source: own
    statement: |
      Note that putting
      all egos in treatment (or control) gives us the pure network effect:

      \[Y_{i}\left( Z_{i} = \mathbf{1},\ Z_{- i} = 1 \right) - Y_{i}\left( Z_{i} = \mathbf{1},\ Z_{- i} = 0 \right)\].

      On the other hand, assigning egos the same treatment as their
      alters' gives us the total effect:

      \[Y_{i}\left( Z_{i} = \mathbf{1},\ Z_{- i} = 1 \right) - Y_{i}\left( Z_{i} = \mathbf{0},\ Z_{- i} = 0 \right)\].
    inherits: ["§2 one-out network effect assumption"]
    depends_on: ["Algorithm 1"]
    readings:
      - choice: "'gives us': what is compared"
        reading: "for an ego whose cluster holds all of N(i), the ego's outcome in a cluster whose coin is c equals Y_i(e, c 1_{N(i)}) where e is the ego's own treatment; the contrast between the two coin values is the displayed effect"
        evidence: "§2 describes the design as an A/B test between 'all of my neighbors have been treated with A' and '... with B', with the clusters being ego networks"
      - choice: "bold \\mathbf{1}, \\mathbf{0} for the ego's own treatment"
        reading: "the scalars 1 and 0"
        evidence: "Z_i is a scalar treatment indicator"
  - label: "Algorithm 1"
    kind: definition
    source: own
    statement: |
      cluster = performClustering()
      egoList = cluster.keys()
      \For {memberId in egoList}{
      treatment = flipCoin(probability=0.5) \;
      \eIf{treatment == true}{
          assignments[memberId] = "treated"
          \For{alter in cluster[memberId]}{
          assignments[alter] = "treated"
          }
          }{
              assignments[memberId] = "treated"
          \For{alter in cluster[memberId]}{
          assignments[alter] = "control"
          }
          }
      }
      \caption{assignTreatment(): Treatment Assignment Algorithm, where egos are always treated}
    inherits: []
    depends_on: ["§3.1 loss rate"]
    readings:
      - choice: "what happens to members in no cluster"
        reading: "an arbitrary assignment, left as a parameter (the platform's Bernoulli(p) in §3.3)"
        evidence: "the algorithm assigns only egos and cluster alters; §3.3 says 'we treat [...] 50% of the population outside of our clusters'"
  - label: "§2 two-sample t-test between egos"
    kind: result
    source: own
    statement: |
      In short, this is an A/B test between: \begin{center}
      \emph{
      "all of my neighbors have been treated with A" \\
      vs \\
      "all of my neighbors have been treated with B"}
      \end{center}
      [...]
      The final analysis is simply a two-sample t-test (which is the core
      feature of nearly all experimentation systems) between egos.
    inherits: ["§2 one-out network effect assumption"]
    depends_on: ["Algorithm 1", "§2 pure and total network effects"]
    readings:
      - choice: "what the t-test's mean difference estimates"
        reading: "the difference in mean ego outcomes between the two coin arms is unbiased for the average, over the selected egos, of the pure network effect Y_i(1, 1) - Y_i(1, 0)"
        evidence: "§2 presents the design as measuring the one-out network effect by this comparison"
      - choice: "Bernoulli coins versus a fixed number of treated clusters"
        reading: "complete randomization of n_1 of the n ego clusters, that is, the ego-level Bernoulli design conditional on the number of treated clusters (0 < n_1 < n)"
        evidence: "a difference in means is undefined when an arm is empty; conditional on the arm sizes, i.i.d. fair coins are complete randomization"
      - choice: "loss"
        reading: "every ego's cluster contains all of N(i) (zero loss), the §2 setting in which 'a cluster is comprised of an ego and her alters'"
        evidence: "§2 partitions 'the graph into ego-network clusters'; loss is introduced only in §3"
  - label: "§3.1 loss rate"
    kind: definition
    source: own
    statement: |
      For each ego cluster, we call \emph{loss rate} ($\alpha$) the difference between
      100\% and the ratio of number of alters present in the ego cluster to
      the number of alters present in the ego network. This measures how many
      of an ego's alters were lost during the clustering
    inherits: []
    depends_on: []
    readings:
      - choice: "loss rate of an ego with no original alters"
        reading: "the formula needs |N(i)| > 0; Lean's division gives alpha = 1 there, and every result about alpha assumes N(i) nonempty"
        evidence: "the ratio is undefined for an isolated ego"
  - label: "Algorithm 2"
    kind: definition
    source: own
    statement: |
      alreadySelected = Set()
      lossRates = List(0)
      clusters = \{\} // keys: egos; values: list of alters
      \While {mean(lossRates[:-20]) < 0.25} {
          memberId = getRandomLinkedInMember()
          \If {memberId in alreadySelected} {continue }
          alreadySelected.add(memberId)
          alters = getAllConnectedIndividuals(memberId)
          \For{alter in alters}{
              \If {alter in alreadySelected} {continue}
              clusters[memberId] += alter
              alreadySelected.add(alter)
          }
          egoLossRate = len(clusters[memberId]) / len(alters).toDouble
          lossRates.append(egoLossRate)
      }
      assignment = assignTreatment(clusters)
      \caption{Mock clustering procedure. Note: the algorithm is written for legibility rather than for efficiency.}
    inherits: []
    depends_on: ["§3.1 loss rate", "Algorithm 1"]
    readings:
      - choice: "what egoLossRate is meant to be"
        reading: "the §3.1 loss rate 1 - len(clusters[memberId]) / len(alters)"
        evidence: "the variable name and the stopping rule (stop when the average loss rate of the last 20 egos reaches 25%, enumerated step 4)"
      - choice: "lossRates[:-20]"
        reading: "the last 20 entries, lossRates[-20:]"
        evidence: "step 4 of the enumerated procedure: 'When the average loss rate of the last 20 egos we collected reach ~25%'"
  - label: "§3.2 validity trade-offs"
    kind: result
    source: own
    statement: |
      The most intuitive effect of the above clustering algorithm is that as
      the procedure goes on, the egos that get picked have higher and higher
      losses, as their network alters were already ``taken'' by other egos. [...]
      Indeed, High-degree individuals are more likely than low-degree ones to
      get sampled as an alter early on in the sampling process, and are
      therefore less likely to get sampled as an ego later on due to the above
      shown collisions.
    inherits: []
    depends_on: ["Algorithm 2"]
    readings:
      - choice: "status of the claims"
        reading: "empirical observations on the LinkedIn graph (Figures 2 to 5), not theorems"
        evidence: "each is supported only by a figure"
  - label: "§3.3 expected peer exposure"
    kind: result
    source: own
    statement: |
      For example, if we treat 50\% of our clusters as well as
      50\% of the population outside of our clusters, the effective treatment
      proportion of ego's peers is symmetric in expectation.
      Call $p_i$ the proportion of $i$'s peers that are treated, and write $Y_i(Z_i,p_i)$ $i$'s
      outcome as a function of that proportion. Let us call $p$ the global treatment percentage
      set in our experimentation platform. [...] Call $\alpha$ the average loss rate (i.e. the
      proportion of ego's peers who could not be put into their cluster).
      For treated egos:

      $$ E(p_i)= 100\% \cdot (1-\alpha) + p \alpha $$

      For control egos:

      $$ E(p_i)= 0\% \cdot (1-\alpha) + p \alpha) $$
    inherits: ["§2 one-out network effect assumption"]
    depends_on: ["Algorithm 1", "§3.1 loss rate"]
    readings:
      - choice: "'treated egos' and 'control egos'"
        reading: "egos whose cluster coin is treatment (alters treated) and control (alters control); under Algorithm 1 the ego itself is treated in both"
        evidence: "equation (2) that follows has Z_i = 1 in both terms"
      - choice: "alpha: the average loss rate or the ego's own"
        reading: "ego i's own loss rate alpha_i; the display for E(p_i) is per ego"
        evidence: "p_i and E(p_i) are per ego; with the average alpha the display holds only after averaging over egos (it is linear in alpha_i)"
      - choice: "what E is over"
        reading: "the design, conditional on ego i's own cluster coin"
        evidence: "'for treated egos' and 'for control egos'"
      - choice: "the stray ')' in the control display"
        reading: "a typo; E(p_i) = 0 (1 - alpha) + p alpha"
        evidence: "the parenthesis is unmatched"
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      In other words, we would like to estimate:

      \begin{equation}
      Y_{i}(Z_{i} = 1, p_i = 1 ) - Y_{i}( Z_{i} = 1, p_i = 0)
      \label{ideal}
      \end{equation}
    inherits: ["§3.3 expected peer exposure"]
    depends_on: ["§2 pure and total network effects"]
    readings:
      - choice: "Y_i(Z_i, p_i) as a function of the treated proportion"
        reading: "an outcome model in which, for fixed own treatment, ego i's outcome depends on its peers only through the treated proportion p_i (anonymous interference); f_i(x) = Y_i(1, x) on [0, 1]"
        evidence: "'write Y_i(Z_i,p_i) i's outcome as a function of that proportion'"
  - label: "Equation (2)"
    kind: result
    source: own
    statement: |
      but we are in fact estimating:
      \begin{equation}
      Y_{i}(Z_{i} = 1, p_i = 1-\alpha (1-p) ) - Y_{i}(Z_{i} = 1, p_i = \alpha p )
      \label{feasible}
      \end{equation}

      With $p = 1/2$ and for small values of alpha, the difference between
      \ref{ideal} and \ref{feasible} can be expected to be small.
    inherits: ["§2 one-out network effect assumption"]
    depends_on: ["§3.3 expected peer exposure", "Equation (1)"]
    readings:
      - choice: "'we are in fact estimating'"
        reading: "the expected difference between the two arms of ego i's outcome, E[Y_i(1, p_i) | alters treated] - E[Y_i(1, p_i) | alters control], equals the display, which evaluates Y_i at the expected exposures of §3.3"
        evidence: "the arguments 1 - alpha(1 - p) and alpha p are the two E(p_i) of §3.3"
  - label: "§3.3 conservativeness"
    kind: result
    source: own
    statement: |
      More importantly, for many of
      the features we test, we can assume that the response is an increasing
      function of the number of peers treated:

      $${(Y}_{i}\left( Z_{i},p_{1} \right) < Y_{i}\left( Z_{i},p_{2} \right)) \Leftrightarrow (p_{1} < p_{2})$$

      so that the \ref{ideal} is always larger in absolute value than \ref{feasible}: our test becomes more
      conservative.
    inherits: ["§3.3 expected peer exposure"]
    depends_on: ["Equation (1)", "Equation (2)"]
    readings:
      - choice: "the displayed biconditional"
        reading: "x -> Y_i(Z_i, x) is strictly increasing on [0, 1]"
        evidence: "for real arguments the biconditional is exactly strict monotonicity"
      - choice: "'always larger in absolute value'"
        reading: "|(2)| is at most |(1)| for every alpha and p in [0, 1], strictly less when alpha is positive"
        evidence: "at alpha = 0 the two displays coincide"
      - choice: "'our test becomes more conservative'"
        reading: "the expected arm difference of the ego outcomes lies between 0 and the ideal effect (1)"
        evidence: "the sentence before (2): 'Loss rates will often lead to underestimates, and therefore makes the final t-tests more conservative'"
  - label: "§4.1 stratified clustering algorithm"
    kind: definition
    source: own
    statement: |
      In this algorithm, egos are picked sequentially from degree bins: [...]
      An ego is first picked from the lowest-degree bin: If we can pick alters and loss rate
      is below target, we pick just enough alters so that the ego has the target loss rate.
      [...] This gives us: The maximum number of egos while ensuring no single egos has a loss
      rate higher than a preset maximum. A minimized loss rates across the graph by
      reattaching alters dynamically.
    inherits: []
    depends_on: ["§3.1 loss rate"]
    readings:
      - choice: "'the maximum number of egos', 'minimized loss rates'"
        reading: "informal descriptions of a heuristic; no optimization problem is stated"
        evidence: "the procedure is greedy and the reattachment rule ('subject to an equalization condition') is not specified"
  - label: "§4.2 automatic validation"
    kind: result
    source: own
    statement: |
      First, we validate that the drawn egos are representative in terms of
      the degree distribution of the overall LinkedIn graph.
      This is done with a simple t-test. [...]
      Second, for each run, we validate our treatment/control assignment. For
      degree, as well as various measures of engagement, we produce an AA
      t-test, using pre-experiment data.
    inherits: []
    depends_on: ["§4.1 stratified clustering algorithm"]
    readings:
      - choice: "status"
        reading: "a description of operational checks on data"
        evidence: "no claim beyond 'the relevant t-tests all fail to reject the null'"
  - label: "§5 practical considerations"
    kind: result
    source: own
    statement: |
      As can be seen in Table \ref{table:leftover} and Figure \ref{fig:leftover_traffic}, there
      are significant differences between the leftover population and the overall population.
      Some key metrics are 15-30\% lower in the leftover population, and their
      variance is also lower.
    inherits: []
    depends_on: []
    readings:
      - choice: "status"
        reading: "empirical"
        evidence: "Table 1 and Figure 7 are LinkedIn data"
  - label: "§6 applications"
    kind: result
    source: own
    statement: |
      Egos who were assigned to ``ego with treatment alters'' condition had, relative
      to ``egos with control alters'', higher engagement (+3.1\%, p-value
      0.03), and more scrolling (+2.9\%, p-value 0.02).
    inherits: []
    depends_on: []
    readings:
      - choice: "status"
        reading: "empirical case studies"
        evidence: "reported experiment results"
symbols:
  - name: "alpha"
    meaning: "the loss rate, 1 - |cluster alters| / |original alters| (§3.1); in §3.3 called 'the average loss rate' but used per ego"
  - name: "p"
    meaning: "the platform's global treatment percentage (§3.3), used as the probability that a peer outside the ego's cluster is treated"
  - name: "p_i"
    meaning: "the proportion of ego i's peers N(i) that are treated (§3.3); not the platform's p"
  - name: "Z_{-i}"
    meaning: "the treatments of i's neighbours N(i), not of all other units (§2)"
```

## Findings

Lean declarations are in namespace `SaintJacquesVarshneySimpsonXu`; the mirror test is
`tests/test_exact_saint_jacques_varshney_simpson_xu.py`.

### Conventions settled

- **Random and fixed.** Design-based: the network, the clustering, and all potential outcomes
  are fixed; only the cluster coins (and the platform's assignment of units outside the
  clusters) are random. The §3.3 expectations are over the design, conditional on the ego's own
  coin. I model that by fixing the ego's coin (`withCoin`) and taking a `FiniteDesign` over the
  rest, which is conditioning when the ego's coin is independent of the rest, as with the
  paper's independent coins.
- **Estimand.** The pure network effect `Y_i(1, 1) - Y_i(1, 0)` per ego, averaged over the
  selected egos (not the whole population; §5 says the egos are representative, which is an
  empirical claim).
- **Interference.** Neighborhood interference on a possibly directed in-neighbourhood
  `N(i)` (Core `InNbhd`, `NIA`). For §3.3 the paper adds that, for fixed own treatment, the
  outcome depends on the peers only through the treated share `p_i`; I state this as the
  hypothesis `hY` on ego `k` (`μ (ego k) z = f (peerShare g z (ego k))` when the ego is treated).
- **Loss rate.** Per ego, `α_k = 1 - |cluster alters| / |original alters|`. The paper calls the
  `α` of §3.3 "the average loss rate", but the displays are per ego; with per-ego `α_k` they
  are linear in `α_k`, so averaging over egos is harmless.

### 1. Equation (2) is not the target (minor)

Printed: "we are in fact estimating `Y_i(Z_i = 1, p_i = 1 - α(1 - p)) - Y_i(Z_i = 1, p_i = α p)`".

Reproduced independently: write `c` for the ego's coin, `L` for its lost alters, and `q` for
the treated share of `L`. Cluster alters carry `c`, so in every realization
`p_i = (1 - α) c + α q` (`EgoClustering.peerShare_assign`). The lost alters are not in the
ego's cluster, so their treatments, and `q`, do not depend on `c`
(`EgoClustering.lostShare_withCoin`). With `f = Y_i(1, ·)` the ego's expected contrast is
therefore `E f((1 - α) + α q) - E f(α q)` (`EgoClustering.egoContrast_eq_armContrast`). This
is (2) when `f` is affine and `E q = p` (`armContrast_eq_feasibleEffect_of_affine`), and not
otherwise: `f(x) = x³`, `α = p = 1/2`, `q` a fair coin gives `9/16 - 1/16 = 1/2` against
`27/64 - 1/64 = 13/32` (`feasibleEffect_counterexample`; mirror test
`test_equation_2_counterexample`). A quadratic `f` is not a counterexample here, since the
coupled difference `f(q') - f(q' - (1 - α))` is affine in `q'` for quadratic `f`.

Severity minor: a heuristic display, its conclusion (conservativeness) survives (finding 4).
Verdict `corrected`, the repair being `egoContrast_eq_armContrast`.

### 2. The expected-exposure displays need an unstated hypothesis (minor)

Printed: for treated egos `E(p_i) = 100% (1 - α) + p α`, for control egos
`E(p_i) = 0% (1 - α) + p α` (the second display has a stray `)`, a typo), and with 50% of
clusters and of the rest treated "the effective treatment proportion of ego's peers is
symmetric in expectation".

Exactly, `E(p_i | c) = (1 - α) c + α E q` (`EgoClustering.E_peerShare`), and
`E q = (1/|L|) Σ_{j ∈ L} P(j treated)` (`EgoClustering.E_lostShare`). So the displays hold if
and only if the lost alters' average treatment probability is `p`, and they hold in particular
when each lost alter is treated with probability `p` (`EgoClustering.E_peerShare_of_prob`,
with the symmetry at `p = 1/2` in `EgoClustering.E_peerShare_symm`). Lost alters that are cluster
alters of other egos (coin probability `p`) or outside the clusters (platform probability `p`)
satisfy this. A lost alter that is another ego does not: Algorithm 1 treats every ego, so it
is treated with probability 1.

Witness (`expectedExposure_counterexample`, mirror test
`test_expected_exposure_counterexample`): units 0 and 1 are egos and each other's peers; unit
2 is ego 0's cluster alter, unit 3 ego 1's. Ego 0 has `α = 1/2`. Under Algorithm 1 with fair
coins, `E(p_0) = 1` with alters treated and `1/2` with alters in control, against the printed
`3/4` and `1/4`; the two sum to `3/2`, not 1.

Is this a genuine instance? Algorithm 2 on an undirected graph never makes an ego another
ego's peer (an earlier ego claims all of its unclaimed peers, so a later ego cannot be its
peer). But §4.1's algorithm picks "just enough alters so that the ego has the target loss
rate", which leaves peers unclaimed and free to become egos later, and the paper recommends
directed graphs (past feed impressions). Severity minor: the displays are wrong in the paper's
own setting, but the conclusion they support survives (finding 4).

### 3. The one-out display is weaker than its gloss (minor)

Printed display: `Y_i(Z_i, Z_{j ∈ N(i)} = 1) = Y_i(Z_i, Z_{j ∈ I} = 1)`, followed by "In other
words, an individual's outcome depends only on their own treatment as well as their immediate
neighbor's". Read literally the display says only that, when all of `i`'s neighbours are
treated, nothing else matters. Neighborhood interference implies it
(`oneOutDisplay_of_nia`), but not conversely: on three units with `N(0) = {1}`, let unit 0's
outcome be 1 when unit 1 is in control and unit 2 treated, and 0 otherwise; the display holds
and neighborhood interference fails (`oneOutDisplay_not_nia`; mirror test
`test_one_out_display_weaker_than_nia`). Under the display alone, `Y_i(Z_i, Z_{-i} = 0)` in the
pure network effect is not determined by the neighbours' treatments. Per the guide this is a
slip in an assumption whose meaning the next sentence makes plain, so I formalize neighborhood
interference and grade the slip minor.

### 4. Conservativeness holds, more generally than argued (remark)

Printed: with `(Y_i(Z_i, p_1) < Y_i(Z_i, p_2)) ⇔ (p_1 < p_2)`, "(1) is always larger in absolute
value than (2): our test becomes more conservative".

Reproduced: since `α ≤ 1`, `0 ≤ α p ≤ 1 - α(1 - p) ≤ 1`, so for monotone `f`,
`0 ≤ (2) ≤ (1)` (`abs_feasibleEffect_le_abs_idealEffect`; the antitone case is
`abs_feasibleEffect_le_abs_idealEffect_of_antitone`). For strictly increasing `f` and `α > 0`
the inequality is strict (`abs_feasibleEffect_lt_abs_idealEffect`); at `α = 0`, (1) = (2)
(`feasibleEffect_eq_idealEffect_of_zero`), so "always larger" is only weak there, a degenerate
case.

Because (2) is not the target (finding 1), the statement that matters is about the target.
Pointwise in the coupling, `α q ≤ (1 - α) + α q` with both in `[0, 1]`, so for monotone `f`,
`0 ≤ f((1 - α) + α q) - f(α q) ≤ f(1) - f(0)`; taking expectations,
`0 ≤ armContrast ≤ (1)` for every law of `q` (`armContrast_mem_Icc`). In the design this is
`EgoClustering.egoContrast_mem_Icc`. It needs neither linearity nor the hypothesis of finding 2,
so the paper's conclusion holds even in the counterexample of finding 2. Mirror test:
`test_conservativeness` (random monotone step functions and laws). Verdict `asStated`,
severity remark.

### 5. "(or control)" (nit)

"Putting all egos in treatment (or control) gives us the pure network effect
`Y_i(1, 1) - Y_i(1, 0)`." With egos in control the contrast is `Y_i(0, 1) - Y_i(0, 0)`
(`EgoClustering.egos_control_effect`), the pure network effect on untreated egos. The printed
display is for egos in treatment (`EgoClustering.pure_network_effect`); the total effect
display is right (`EgoClustering.total_network_effect`). Nit.

### 6. Algorithm 2's pseudocode (nit)

`egoLossRate = len(clusters[memberId]) / len(alters)` is one minus the §3.1 loss rate
(`printedLossRate_eq_one_sub`; an ego keeping both of two alters gets `1` instead of `0`,
`printedLossRate_ne_lossRateOf`). The loop condition `mean(lossRates[:-20]) < 0.25` takes all
but the last 20 entries, while step 4 says "the last 20 egos". As printed, `lossRates = [0]`
makes the first window empty, so the loop cannot start; with the slice fixed and the ratio as
printed, the first ego records 1 and the loop stops after one ego; with both fixed it runs as
described (mirror test `test_algorithm_2_as_printed_does_not_run`). The caption says the code
is "written for legibility", so nit. Verdict `corrected`.

### Checked and correct

- Algorithm 1 matches its caption (egos treated in both branches) and the §2 bullets.
- Under neighborhood interference, zero loss, and complete randomization of `n_1` of the `n`
  clusters (`0 < n_1 < n`), the egos' difference in means is unbiased for the average pure
  network effect (`EgoClustering.E_egoDiffInMeans`, from Causalean's
  `E_diffInMeans_eq_sate`; mirror test `test_ego_diff_in_means_unbiased`). The paper's coins
  are Bernoulli(1/2); conditional on the number of treated clusters they are complete
  randomization, and a difference in means needs both arms nonempty.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all | Interference is neighborhood interference (`NIA`) on a possibly directed `N(i)` | The paper's gloss of the one-out assumption | Stated (the gloss; finding 3 on the display) |
| §2 effects, Algorithm 1 exposure, §2 t-test | Zero loss (`ZeroLoss k`: every original alter is in the ego's cluster) | Without it the ego's neighbours do not all carry its coin | Implied by §2's setting ("partition the graph into ego-network clusters"); §3.3 treats loss |
| §2 t-test | Complete randomization of `n_1` clusters, `0 < n_1 < n` | Fixed arm sizes; the difference in means needs nonempty arms | Implied: the paper's Bernoulli coins conditional on the arm sizes |
| §3.3, Equations (1), (2) | `N(ego k)` nonempty | `p_i` and `α` divide by `|N(i)|` | Regularity the paper's expressions presuppose |
| §3.3 | Ego `k`'s own coin is fixed and the rest has a finite design `D` (`withCoin`) | Formal reading of "for treated egos", "for control egos" | Implied by independent ego-level coins |
| §3.3 (displays) | Each lost alter is treated with probability `p` (`E_peerShare_of_prob`) | The displays are false otherwise (finding 2) | Omitted by the paper (finding 2) |
| Equation (2), conservativeness in the design | For a treated ego, `Y_i(z) = f(p_i(z))` (`hY`) | The paper's "write `Y_i(Z_i, p_i)`" | Stated |
| conservativeness | `f` monotone, `α, p ∈ [0, 1]` | The paper's monotonicity assumption, weakened from strict | Stated (strict version also proved) |

## What is formalized

| Label | Verdict | Severity | Main declarations |
|---|---|---|---|
| §2 one-out network effect assumption | asStated | minor | `ExperimentLib.NIA`, `OneOutDisplay`, `oneOutDisplay_of_nia`, `oneOutDisplay_not_nia` |
| §2 pure and total network effects | asStated | nit | `EgoClustering.pure_network_effect`, `total_network_effect`, `egos_control_effect` |
| Algorithm 1 | asStated | none | `EgoClustering.algorithm1`, `assign`, `egoOutcome_eq` |
| §2 two-sample t-test between egos | asStated | none | `EgoClustering.egoDiffInMeans_eq`, `E_egoDiffInMeans` |
| §3.1 loss rate | asStated | none | `EgoClustering.lossRate`, `lossRate_eq`, `lossRate_nonneg`, `lossRate_le_one` |
| Algorithm 2 | corrected | nit | `printedLossRate_eq_one_sub`, `printedLossRate_ne_lossRateOf` |
| §3.3 expected peer exposure | corrected | minor | `expectedExposure_counterexample`, `EgoClustering.peerShare_assign`, `E_peerShare`, `E_peerShare_of_prob`, `E_peerShare_symm` |
| Equation (1) | asStated | none | `idealEffect` |
| Equation (2) | corrected | minor | `feasibleEffect_counterexample`, `EgoClustering.egoContrast_eq_armContrast`, `armContrast_eq_feasibleEffect_of_affine` |
| §3.3 conservativeness | asStated | remark | `abs_feasibleEffect_le_abs_idealEffect`, `abs_feasibleEffect_lt_abs_idealEffect`, `feasibleEffect_eq_idealEffect_of_zero`, `abs_feasibleEffect_le_abs_idealEffect_of_antitone`, `armContrast_mem_Icc`, `EgoClustering.egoContrast_mem_Icc` |

Files: `Setting.lean` (assumption, clustering, loss rate, Algorithm 1, §2 effects, Algorithm 2's
ratio), `Conservative.lean` (equations (1) and (2), conservativeness), `Exposure.lean` (§3.3
exposure, its counterexample, the bridge to the arm contrast), `TTest.lean` (§2 ego-level
difference in means), `Paper.lean` (tags).

## What is not formalized, and why

- §3.2 validity trade-offs: empirical observations (Figures 2 to 5); no theorem is stated.
- §4.1 stratified clustering algorithm: a heuristic whose reattachment rule ("subject to an
  equalization condition") is unspecified; "maximum number of egos" and "minimized loss
  rates" are informal.
- §4.2 automatic validation, §5 practical considerations (Table 1), §6 applications: data and
  operational checks.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-15-saint-jacques-varshney-simpson-xu.txt`
(the last of the first five runs, `Ugander Aronow Saint.?Jacques`; the runs before it, on
neighborhood interference and exposure mappings, difference in means and complete
randomization, and monotone exposure, were read from the terminal and overwritten),
`...-saint-jacques-varshney-simpson-xu-egocluster.txt`, and
`...-saint-jacques-varshney-simpson-xu-attenuation.txt`.

- **Neighborhood interference: present.** `ExperimentLib.NIA` and `ExperimentLib.InNbhd`,
  `ExperimentLib/Core/Model/NeighborhoodInterference.lean` (terms `neighborhood interference`,
  `exposure mapping`, `one.?hop`, `SUTVA`). Used as the one-out assumption.
- **Finite designs and their expectation: present.** `FiniteDesign`, `FiniteDesign.E`,
  `E_congr`, `E_sub`, `E_sum`, `E_const_mul`, `E_nonneg`, `E_ind`,
  `vendor/Causalean/Stat/FiniteDesign/DesignCore.lean`.
- **Unbiased difference in means under complete randomization: present.**
  `Causalean.Experimentation.DesignBased.E_diffInMeans_eq_sate`,
  `vendor/Causalean/Experimentation/DesignBased/Estimators/DifferenceInMeans.lean` (terms
  `difference.?in.?means`, `complete randomization`, `Neyman`, `unbiased`). Used for the §2
  two-sample comparison.
- **Ego clusterings and loss rates: partial, not importable.** The only other ego-cluster code
  is `ExperimentLib/Papers/SuYan/Setting.lean` (a weighted bipartite ego/alter model with
  per-ego loss weights), in a paper folder, which papers must not import; its model (separate
  ego and alter types, no ego-to-ego edges) cannot express finding 2's instance. Terms
  `ego.?cluster`, `ego.?network`, `loss.?rate`, `cluster alters?`; log `...-egocluster.txt`.
  Nothing in Mathlib, PaperLib, Causalean, Statlib, LML, LMLExplore, cslib, or TauCeti.
- **Attenuation of a monotone exposure response: absent.** Terms `attenuat`,
  `treated (share|fraction|proportion)`, `fraction of (treated )?neighbou?rs`,
  `anonymous interference`; log `...-attenuation.txt`. The matches are paper folders
  (`LiWager`, `ParkWager`, `SuYan`) with different estimands, a Hudgens and Halloran variance
  identity in Causalean, and a contagion threshold in cslib-frontier. The proofs here are a few
  lines of monotonicity, so I kept them local to the paper.

No general file was added outside the paper folder.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.SaintJacquesVarshneySimpsonXu.Paper`:
  builds, no `sorry`.
- `scripts/axcheck.sh SaintJacquesVarshneySimpsonXu`: 33 of 33 aliases use only `propext`,
  `Classical.choice`, `Quot.sound`.
- `tests/test_exact_saint_jacques_varshney_simpson_xu.py`: 146 tests pass, exact `Fraction`
  arithmetic. It checks the one-out counterexample, Algorithm 2 as printed and repaired, the
  expected-exposure counterexample, the exposure decomposition and the displays under their
  hypothesis (40 random clusterings, designs enumerated), equation (2)'s counterexample and
  its affine case, conservativeness for random monotone step functions and laws, and the
  unbiasedness of the ego-level difference in means (enumerated complete randomization).
- Review (step 9): not yet done; the "Statement grades" section is left for the
  back-translation reviewer.

## Upstream results used

- `ExperimentLib.NIA`, `ExperimentLib.InNbhd` (`Core/Model/NeighborhoodInterference.lean`).
- `Causalean.Experimentation.DesignBased.FiniteDesign` and its expectation lemmas
  (`vendor/Causalean/Stat/FiniteDesign/DesignCore.lean`).
- `Causalean.Experimentation.DesignBased.completeRandomization`, `diffInMeans`,
  `E_diffInMeans_eq_sate`, `sateEstimand`
  (`vendor/Causalean/Experimentation/DesignBased/`).
