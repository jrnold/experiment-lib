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
The supporting displays are loose. The paper states no unbiasedness result for the ego-level
comparison; the one proved here adds zero loss for every ego and fixed arm sizes, so that
label is `conditional`.

1. **Equation (2) is not what the design estimates (minor; verified in Lean and the mirror
   test).** "We are in fact estimating `Y_i(1, 1 - α(1 - p)) - Y_i(1, α p)`" evaluates the
   outcome at the expected exposures. The design estimates
   `E Y_i(1, p_i^T) - E Y_i(1, p_i^C)`, which equals (2) when `Y_i(1, ·)` is affine. For
   `Y_i(1, x) = x³`, `α = p = 1/2`, and a fair coin for the lost alter, the target is `1/2` and
   (2) is `13/32` (`feasibleEffect_counterexample`).
2. **The §3.3 expected-exposure displays need the lost alters' average treatment probability
   to be `p` (minor; verified in Lean and the mirror test).** Lost alters that are other
   clusters' alters carry a fair coin, so even when no lost alter is an ego the displays need
   `p = 1/2`. A lost alter can also be another cluster's ego, which Algorithm 1 always treats.
   In a four-unit instance with two adjacent egos (`α = 1/2`, `p = 1/2`), the expected treated
   shares are `1` and `1/2`, not `3/4` and `1/4`, and the claimed symmetry fails
   (`expectedExposure_counterexample`). On an undirected graph Algorithm 2 never makes a later
   ego a peer of an earlier one, so the ego case needs §4.1's algorithm (which gives each ego
   "just enough alters", leaving peers free to become egos later) or a directed graph such as
   the feed-impressions graph the paper recommends. The Lean network, with two egos that are
   each other's lost alter, is not an Algorithm 2 output.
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
6. **Algorithm 2's pseudocode (nit; the ratio slip in Lean, the slice in the mirror test).** It
   records `len(clusters[memberId]) / len(alters)`, the share of alters kept, as
   `egoLossRate`, and its stopping rule averages `lossRates[:-20]` (all but the last 20)
   instead of the last 20. Whether the printed loop can start depends on how the mean of an
   empty list is treated (Python's `statistics.mean` raises). With only the slice fixed it
   stops after the first ego when that ego keeps at least half its alters, and seeding the list
   with `List(0)` biases the early windows downward.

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
with the symmetry at `p = 1/2` in `EgoClustering.E_peerShare_symm`). Lost alters outside the
clusters are treated with the platform probability `p`, but lost alters that are cluster
alters of other egos carry their cluster's fair coin (Algorithm 1's
`flipCoin(probability=0.5)`), probability `1/2`. So the displays need `p = 1/2` even under
Algorithm 2, where no lost alter is an ego. A lost alter that is another ego is worse:
Algorithm 1 treats every ego, so it is treated with probability 1.

Witness (`expectedExposure_counterexample`, mirror test
`test_expected_exposure_counterexample`): units 0 and 1 are egos and each other's peers; unit
2 is ego 0's cluster alter, unit 3 ego 1's. Ego 0 has `α = 1/2`. Under Algorithm 1 with fair
coins, `E(p_0) = 1` with alters treated and `1/2` with alters in control, against the printed
`3/4` and `1/4`; the two sum to `3/2`, not 1.

Is this a genuine instance? Algorithm 2 on an undirected graph never makes a later ego a peer
of an earlier one (an earlier ego claims all of its unclaimed peers), so it never produces a
lost alter that is an ego. This particular network, where the two egos are each other's lost
alter, is not an Algorithm 2 output on any graph. But §4.1's algorithm picks "just enough
alters so that the ego has the target loss rate", which leaves peers unclaimed and free to
become egos later, and the paper recommends directed graphs (past feed impressions); on a
directed graph Algorithm 2 itself can make a later ego lose an earlier, always-treated ego. Severity minor: the displays are wrong in the paper's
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
but the last 20 entries, while step 4 says "the last 20 egos". The Lean covers only the ratio
slip; the slice and the loop's behaviour are checked in the mirror test
(`test_algorithm_2_as_printed_does_not_run`). As printed, `lossRates = [0]` makes the first
window empty; whether the loop can start then depends on how the mean of an empty list is
treated (Python's `statistics.mean` raises, as in the test). With the slice fixed and the ratio
as printed, the first ego records its kept share `r` and the window's mean is `r/2`, so the
loop stops after one ego exactly when `r ≥ 1/2` (in the test's 12-cycle, `r = 1`). With both
fixed it runs as described, although the seed entry `0` stays in the window for the first 19
egos and biases the early averages downward, delaying the stop. The caption says the code is
"written for legibility", so nit. Verdict `corrected`.

### Checked and correct

- Algorithm 1 matches its caption (egos treated in both branches) and the §2 bullets.

### The §2 two-sample comparison (conditional, no finding)

The paper says only that the final analysis is a two-sample t-test between egos; it states no
unbiasedness result. What that comparison needs to measure the one-out effect is proved under
added hypotheses: under neighborhood interference, zero loss for every ego, and complete
randomization of `n_1` of the `n` clusters (`0 < n_1 < n`), the egos' difference in means is
unbiased for the average pure network effect (`EgoClustering.E_egoDiffInMeans`, from
Causalean's `E_diffInMeans_eq_sate`; mirror test `test_ego_diff_in_means_unbiased`). Zero loss
for every ego is an extra hypothesis (§3 shows the paper's own clusters have loss), and the
paper's Bernoulli(1/2) coins become complete randomization only conditional on the number of
treated clusters, which a difference in means needs anyway (both arms nonempty). Only the mean
difference is covered, not the t statistic or its variance. Verdict `conditional`.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| all | Interference is neighborhood interference (`NIA`) on a possibly directed `N(i)` | The paper's gloss of the one-out assumption | Stated (the gloss; finding 3 on the display) |
| §2 effects, Algorithm 1 exposure | Zero loss for the ego in question (`ZeroLoss k`: every original alter is in its cluster) | Without it the ego's neighbours do not all carry its coin | Implied by §2's setting ("partition the graph into ego-network clusters"); §3.3 treats loss |
| §2 t-test | Zero loss for every ego (`∀ k, ZeroLoss k`) | Each ego's observed outcome must be `Y_i(1, 1)` or `Y_i(1, 0)` | Extra hypothesis: the paper states no unbiasedness result, and its clusters have loss (§3); verdict `conditional` |
| §2 t-test | Complete randomization of `n_1` clusters, `0 < n_1 < n` | Fixed arm sizes; the difference in means needs nonempty arms | Extra hypothesis, close to the paper's Bernoulli coins conditional on the arm sizes; verdict `conditional` |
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
| §2 two-sample t-test between egos | conditional | none | `EgoClustering.egoDiffInMeans_eq`, `E_egoDiffInMeans` |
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

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline and
`ms.tex` (arXiv:1903.08755v1). Throughout, `g` is a possibly directed in-neighbourhood network
(`N i`, `i` not in `N i`), `μ i z` is unit `i`'s outcome under the full assignment `z`, `NIA`
is neighborhood interference (`μ i z = μ i z'` whenever `z i = z' i` and `z j = z' j` for all
`j` in `N i`), `Y_i(own, nbr)` is `μ i` at the assignment giving `i` the value `own` and everyone
else `nbr`, and an ego clustering has egos `ego k`, clusters of alters `owner v = some k` drawn
from `N (ego k)`, no ego a cluster alter, and each unit in at most one cluster. Zero loss for
ego `k` means every original alter of `k` is in its cluster.

```yaml
- alias: "one_out_assumption"
  label: "§2 one-out network effect assumption"
  grade: "matched"
  back_translation: |
    Core's NIA: unit i's outcome is the same under any two assignments that agree on i and on
    every in-neighbour of i. This is the paper's gloss ("depends only on their own treatment as
    well as their immediate neighbor's"), the reading the outline selects. The literal display
    is the separate alias one_out_display.
- alias: "one_out_display"
  label: "§2 one-out network effect assumption"
  grade: "matched"
  back_translation: |
    For every i and z with z_j = 1 for all j in N(i): Y_i(z) = Y_i(z_i, everyone else treated).
    That is the printed display Y_i(Z_i, Z_{j in N(i)} = 1) = Y_i(Z_i, Z_{j in I} = 1), read
    literally, quantified over all i and all assignments with a fully treated neighbourhood.
- alias: "one_out_display_of_nia"
  label: "§2 one-out network effect assumption"
  grade: "side result"
  back_translation: |
    NIA implies the display (agree on i and N(i) when all of N(i) is treated). Relates the two
    readings; the paper claims neither direction.
- alias: "one_out_display_not_nia"
  label: "§2 one-out network effect assumption"
  grade: "side result"
  back_translation: |
    On three units with N(0) = {1}, N(1) = N(2) = empty, and outcomes Y_0(z) = 1 exactly when
    z_1 = 0 and z_2 = 1 (all other outcomes 0), the display holds (when z_1 = 1 the outcome is 0
    for every z_2, the same as with everyone treated) but NIA fails (z and z' differing only in
    unit 2 give different Y_0 with equal z_0 and z_1). So the literal display is strictly weaker
    than NIA: it constrains nothing when some neighbour is in control.
- alias: "pure_network_effect"
  label: "§2 pure and total network effects"
  grade: "matched"
  back_translation: |
    Under NIA, for ego k with zero loss, two cluster-coin vectors with coin1 k = true and
    coin0 k = false and any assignments of the units outside the clusters: Algorithm 1's outcome
    of ego k under coin1 minus under coin0 equals Y_i(1,1) - Y_i(1,0) for i = ego k. This is the
    paper's pure network effect "putting all egos in treatment", with the zero-loss setting of
    §2 made explicit.
- alias: "total_network_effect"
  label: "§2 pure and total network effects"
  grade: "matched"
  back_translation: |
    Same hypotheses, but egos receive their cluster's coin (ego treatment = coin1 k = 1, or
    coin0 k = 0): the contrast of the ego's outcomes is Y_i(1,1) - Y_i(0,0), the paper's total
    effect "assigning egos the same treatment as their alters".
- alias: "egos_control_effect"
  label: "§2 pure and total network effects"
  grade: "side result"
  back_translation: |
    With every ego in control, the same contrast is Y_i(0,1) - Y_i(0,0), not Y_i(1,1) - Y_i(1,0).
    Records that the paper's parenthetical "(or control)" does not give the displayed pure
    effect; the paper makes no claim this statement proves or refutes beyond that remark.
- alias: "algorithm_1"
  label: "Algorithm 1"
  grade: "matched"
  back_translation: |
    The assignment: ego of cluster k gets treatment 1; every alter of cluster k gets the cluster
    coin coin k (1 treated, 0 control); every unit in no cluster gets rest v. Matches the
    pseudocode, with the unspecified outside assignment left as a parameter (outline reading).
- alias: "algorithm_1_assign"
  label: "Algorithm 1"
  grade: "side result"
  back_translation: |
    The generalization of Algorithm 1 in which egos get an arbitrary egoZ k (ego checked first,
    then cluster ownership, then rest). Algorithm 1 is egoZ = true.
- alias: "algorithm_1_egoOutcome"
  label: "Algorithm 1"
  grade: "side result"
  back_translation: |
    Under NIA, a zero-loss ego k has outcome Y_i(egoZ k, coin k) under the cluster assignment,
    since all of N(i) carry coin k. A proof step for §2, not a printed claim.
- alias: "two_sample_egoDiffInMeans_eq"
  label: "§2 two-sample t-test between egos"
  grade: "extra hypothesis"
  back_translation: |
    Under NIA and zero loss for every ego, for every set S of n1 clusters treated by their coin
    (the others control) under Algorithm 1: (mean of ego outcomes over S) - (mean over the
    complement) equals the classical difference in means of the two potential-outcome vectors
    k -> Y_k(1,1) and k -> Y_k(1,0) at treated set S. Only the mean difference is covered, not
    the t statistic or its variance. Zero loss for every ego is an added hypothesis (the paper
    states no unbiasedness result, and its clusters have loss); n1 fixed is the
    conditional-on-arm-sizes reading of the ego-level Bernoulli coins.
- alias: "two_sample_unbiased"
  label: "§2 two-sample t-test between egos"
  grade: "extra hypothesis"
  back_translation: |
    Under NIA, zero loss for every ego, and 0 < n1 < n (n = number of egos), with S uniform over
    the n1-subsets of clusters: E[difference in mean ego outcomes] = (1/n) sum_k (Y_k(1,1) -
    Y_k(1,0)), the average pure network effect over the egos. The paper never states
    unbiasedness; the statement formalizes what "measures the one-out network effect" requires.
    Complete randomization with 0 < n1 < n replaces independent coins (an arm may be empty).
- alias: "loss_rate"
  label: "§3.1 loss rate"
  grade: "matched"
  back_translation: |
    alpha_k = 1 - |cluster alters of k| / |N(ego k)|, with cluster alters the original alters
    whose owner is k (owner_mem makes every cluster member an original alter). This is
    100% minus the ratio of alters in the cluster to alters in the ego network. For an ego with
    no alters Lean's division gives alpha = 1 where the paper's ratio is undefined; the
    follow-on results assume N nonempty.
- alias: "loss_rate_eq"
  label: "§3.1 loss rate"
  grade: "side result"
  back_translation: |
    If N(ego k) is nonempty, alpha_k = |lost alters| / |N(ego k)|, lost alters being original
    alters outside the cluster. An equivalent form of the definition.
- alias: "loss_rate_nonneg"
  label: "§3.1 loss rate"
  grade: "side result"
  back_translation: |
    alpha_k >= 0. A sanity property of the definition.
- alias: "loss_rate_le_one"
  label: "§3.1 loss rate"
  grade: "side result"
  back_translation: |
    alpha_k <= 1. A sanity property of the definition.
- alias: "algorithm_2_printedLossRate"
  label: "Algorithm 2"
  grade: "repair"
  back_translation: |
    For naturals kept, total: kept/total = 1 - (1 - kept/total), where the subtracted term is
    the §3.1 loss rate formula. Read against the pseudocode, Algorithm 2's
    egoLossRate = len(clusters[memberId]) / len(alters) is the share kept, one minus the §3.1
    loss rate the stopping rule means. Covers the first printed error only; the second
    (lossRates[:-20] versus [-20:]) lives in the Python mirror test, not in Lean.
- alias: "algorithm_2_counterexample"
  label: "Algorithm 2"
  grade: "counterexample"
  back_translation: |
    For an ego that keeps 2 of 2 alters: the printed ratio 2/2 = 1 while the loss-rate formula
    gives 1 - 2/2 = 0. Shows the printed egoLossRate is not the loss rate (a full-loss reading
    would be 0 here, not 1).
- alias: "expected_exposure_counterexample"
  label: "§3.3 expected peer exposure"
  grade: "counterexample"
  back_translation: |
    Four units; ego 0 has N = {1, 2}, ego 1 has N = {0, 3}; clusters {ego 0, alter 2} and
    {ego 1, alter 3}; all egos treated, fair cluster coins, no units outside clusters. Ego 0's
    loss rate is 1/2 (its lost alter is ego 1). Its expected treated peer share is 1 when its
    own coin is treatment and 1/2 when control, not (1-a)+pa = 3/4 and pa = 1/4 for a = p = 1/2.
    The printed expectations fail because a lost alter that is another cluster's ego is always
    treated. Caveat: the example has each ego losing the other, which Algorithm 2 cannot
    produce (the earlier-picked ego would have claimed the other as an alter); one-sided
    variants (a later ego loses an earlier, always-treated ego) can occur, so the conclusion
    stands, but this particular network is not an Algorithm 2 output.
- alias: "expected_exposure_decomposition"
  label: "§3.3 expected peer exposure"
  grade: "repair"
  back_translation: |
    For ego k with nonempty N(ego k), under the cluster assignment, the treated share of the
    ego's peers is p_i = (1 - a) * coin_k + a * q, with a the loss rate and q the treated share
    of the lost alters (0 if none). The exact pointwise statement behind the display.
- alias: "expected_exposure"
  label: "§3.3 expected peer exposure"
  grade: "repair"
  back_translation: |
    For any finite design on the other coins and the outside assignment, conditioning ego k's
    own coin at c: E[p_i] = (1 - a) * c + a * E[q]. This is the correct form of the §3.3 display,
    with E[q] in place of p.
- alias: "expected_exposure_of_prob"
  label: "§3.3 expected peer exposure"
  grade: "extra hypothesis"
  back_translation: |
    If every lost alter of ego k is treated with probability p (under the design), then
    E[p_i] = (1 - a) * c + p * a, the paper's two displays (c = 1 and c = 0). The added
    hypothesis, that lost alters are treated with the platform probability, is implicit in the
    paper and fails when a lost alter is an ego.
- alias: "expected_exposure_symm"
  label: "§3.3 expected peer exposure"
  grade: "extra hypothesis"
  back_translation: |
    Under the same hypothesis with p = 1/2: E[p_i | coin 1] + E[p_i | coin 0] = 1, the paper's
    "symmetric in expectation", for ego k's own loss rate rather than the average.
- alias: "equation_1"
  label: "Equation (1)"
  grade: "matched"
  back_translation: |
    For f x = Y_i(1, p_i = x): idealEffect f = f 1 - f 0 = Y_i(1, p_i = 1) - Y_i(1, p_i = 0).
- alias: "equation_2_counterexample"
  label: "Equation (2)"
  grade: "counterexample"
  back_translation: |
    With f x = x^3 (strictly increasing), a = p = 1/2, and q a fair 0/1 coin (mean p): the
    expected arm contrast E f((1-a) + a q) - E f(a q) = 9/16 - 1/16 = 1/2, while equation (2),
    f(1 - a(1-p)) - f(a p) = f(3/4) - f(1/4) = 13/32. So (2), Y evaluated at the expected
    exposures, is not the expected arm contrast the design estimates when Y is nonlinear (by
    Jensen). The paper's "we are in fact estimating" is loose; against that reading it is false.
- alias: "equation_2_target"
  label: "Equation (2)"
  grade: "repair"
  back_translation: |
    If ego k is treated and N(ego k) is nonempty, and for assignments with the ego treated its
    outcome is f(p_i), then E[Y(alters treated)] - E[Y(alters control)] equals
    E f((1-a) + a q) - E f(a q), with q the lost alters' treated share. The corrected target of
    the design, replacing equation (2).
- alias: "equation_2_of_affine"
  label: "Equation (2)"
  grade: "extra hypothesis"
  back_translation: |
    If f is affine and E q = p, the expected arm contrast equals equation (2). Equation (2) is
    right for linear outcomes with the lost-alter mean equal to p, a hypothesis the paper does
    not state.
- alias: "conservative_abs_le"
  label: "§3.3 conservativeness"
  grade: "matched"
  back_translation: |
    For monotone f and a, p in [0,1]: |f(1 - a(1-p)) - f(a p)| <= |f 1 - f 0|. The paper
    assumes strictly increasing f ("increasing function", the biconditional) and says (1) is
    "always larger in absolute value" than (2). Lean's hypothesis is weaker and the conclusion
    is the weak inequality, which is what holds at a = 0.
- alias: "conservative_abs_lt"
  label: "§3.3 conservativeness"
  grade: "matched"
  back_translation: |
    For strictly increasing f, 0 < a <= 1, p in [0,1]: |(2)| < |(1)|. The paper's claim with the
    strictness it needs (a > 0).
- alias: "conservative_eq_of_zero"
  label: "§3.3 conservativeness"
  grade: "side result"
  back_translation: |
    At a = 0, (2) = (1) for every f and p, so "always larger" can only be weak at a = 0.
- alias: "conservative_abs_le_of_antitone"
  label: "§3.3 conservativeness"
  grade: "side result"
  back_translation: |
    The weak comparison for antitone f, by negating f. An extension beyond the paper's
    increasing-response assumption.
- alias: "conservative_armContrast"
  label: "§3.3 conservativeness"
  grade: "side result"
  back_translation: |
    For monotone f, a in [0,1], and any random q with values in [0,1]: 0 <= E f((1-a)+aq) -
    E f(aq) <= f 1 - f 0. The sharper statement about the actual target, for every law of q; a
    lemma behind the design-level statement conservative_egoContrast.
- alias: "conservative_egoContrast"
  label: "§3.3 conservativeness"
  grade: "regularity"
  back_translation: |
    For a treated ego with nonempty N(ego k) whose outcome on ego-treated assignments is
    f(p_i) with f monotone, under any finite design for the other coins and outside
    assignment: 0 <= E[Y | alters treated] - E[Y | alters control] <= f 1 - f 0, whatever the
    law of the lost alters' treatments. This is the paper's "our test becomes more
    conservative" (outline reading 3) for the true target, which holds as printed even though
    equation (2) is not that target. Adds only N nonempty (a nonzero denominator); monotone is
    weaker than the paper's strictly increasing.
```

## Proof sketches

```yaml
- label: "§2 one-out network effect assumption"
  sketch: |
    The tagged `one_out_assumption` is Core's `NIA` (neighborhood interference on a possibly
    directed in-neighbourhood), the paper's gloss. `oneOutDisplay_of_nia` shows it implies the
    printed display: if all of i's neighbours are treated, apply `NIA` to `z` and to the
    assignment `update (fun _ => true) i (z i)`, which agree on i and on N(i) (i is not its own
    neighbour, by `g.irrefl`). The converse fails. `oneOutDisplay_not_nia` uses three units
    with N(0) = {1} and unit 0's outcome 1 exactly when unit 1 is in control and unit 2 is
    treated. When unit 1 is treated the outcome is 0 whatever unit 2 does, so the display
    holds (checked by cases on the unit). Flipping unit 2 with unit 1 in control changes the
    outcome, so `NIA` fails. The display constrains only the all-treated neighbourhood and so
    does not define the Y_i(Z_i, Z_{-i} = 0) that the pure network effect uses.
- label: "§2 pure and total network effects"
  sketch: |
    Everything rests on `egoOutcome_eq`: under `NIA` and zero loss, every neighbour j of ego
    k is a cluster alter of k, so the Algorithm 1 assignment gives j the coin of k
    (`assign_of_owner`), and `NIA` replaces the realized assignment by `allNbrs`, the one with
    ego treatment egoZ and all other units the coin. `pure_network_effect` then substitutes
    egoZ = 1 and the two coin values to get Y_i(1,1) - Y_i(1,0). `total_network_effect` sets
    the ego's own treatment equal to the coin and gets Y_i(1,1) - Y_i(0,0).
    `egos_control_effect` sets all egos to control and gets Y_i(0,1) - Y_i(0,0), not the
    printed Y_i(1,1) - Y_i(1,0), which is the nit in "(or control)". All three need zero loss,
    which the paper's "all of my neighbors" presupposes.
- label: "Algorithm 1"
  sketch: |
    `assign` gives each unit by cases: an ego k receives `egoZ k`, a cluster alter of k
    receives `coin k`, and any other unit receives `rest`. `algorithm1` is the case egoZ = true
    (egos always treated, as in the caption and both branches of the pseudocode). The ego
    and owner maps are disjoint (`owner_not_ego`), so the cases are exhaustive and
    exclusive. `egoOutcome_eq` is the exposure statement: with zero loss and `NIA`, ego k's
    outcome is Y_i(egoZ k, Z_{-i} = coin k). Units outside the clusters get an arbitrary
    assignment, since the paper leaves them to the platform.
- label: "§2 two-sample t-test between egos"
  sketch: |
    Write the ego-level comparison as the mean observed outcome over egos whose cluster coin
    is treatment minus the mean over the others. `egoDiffInMeans_eq` rewrites each ego's
    observed outcome with `egoOutcome_eq` (zero loss and `NIA`) as Y_i(1,1) if its coin is
    treatment and Y_i(1,0) otherwise, so the comparison is exactly Causalean's `diffInMeans`
    for the two potential-outcome vectors. `E_egoDiffInMeans` then applies Causalean's
    `E_diffInMeans_eq_sate` under `completeRandomization` of n1 of the n clusters with
    0 < n1 < n, giving the average over egos of Y_i(1,1) - Y_i(1,0). The paper's Bernoulli
    coins reduce to this by conditioning on the number of treated clusters; the Lean result
    assumes zero loss and fixed arm sizes, which the paper does not state as assumptions.
- label: "§3.1 loss rate"
  sketch: |
    `lossRate` is 1 - |cluster alters| / |original alters| for ego k, with cluster alters the
    original alters whose owner is k. `lossRate_eq` splits the original alters into cluster
    alters and lost alters (`card_cluster_add_lost`, a filter-and-complement count) and
    rearranges to lost / original when the neighbourhood is nonempty. `lossRate_nonneg` and
    `lossRate_le_one` follow because the cluster alters are a subset, so the kept ratio lies
    in [0, 1]. For an ego with no original alters Lean's x/0 = 0 gives loss 1, so
    results about α assume N(i) nonempty.
- label: "Algorithm 2"
  sketch: |
    This label is `corrected`. `printedLossRate` is the ratio Algorithm 2 records,
    len(clusters[memberId]) / len(alters), and `printedLossRate_eq_one_sub` shows it equals
    one minus the §3.1 loss rate by unfolding both. The counterexample
    `printedLossRate_ne_lossRateOf` is an ego keeping both of two alters: loss rate 0,
    recorded value 1 (`norm_num`). The second slip, `lossRates[:-20]` taking all but the last
    20 entries, is not in Lean; it is checked by the exact Python mirror test, which also
    shows that with only the slice repaired the loop stops after the first ego when that ego
    keeps at least half its alters. The repair is
    to record 1 minus the ratio and slice `lossRates[-20:]`.
- label: "§3.3 expected peer exposure"
  sketch: |
    This label is `corrected`. For ego k with nonempty N(i), `tdeg_assign` splits the treated
    count among the original alters into the cluster part (all or nothing, equal to the
    cluster's coin times the cluster size) and the treated lost alters.
    `peerShare_assign` divides by |N(i)| and gets p_i = (1 - α) coin + α q, with q the
    treated share of the lost alters (`decomp_real`). `lostShare_withCoin` shows q does not
    depend on ego k's own coin, since lost alters are not in k's cluster, so conditioning on
    the coin is overriding it. `E_peerShare` takes expectations: E(p_i | c) =
    (1 - α) c + α E q, and `E_lostShare` writes E q as the average treatment probability of
    the lost alters. `E_peerShare_of_prob` gives the printed displays when every lost alter
    is treated with probability p, and `E_peerShare_symm` the symmetry at p = 1/2. The
    printed displays fail otherwise: `expectedExposure_counterexample` has two adjacent egos
    (units 0 and 1), where ego 1 is always treated, so ego 0 with α = 1/2 has E(p_i) = 1 and
    1/2 in the two arms, not 3/4 and 1/4 (`decide` and `norm_num`).
- label: "Equation (1)"
  sketch: |
    `idealEffect f` is the definition f 1 - f 0 with f x = Y_i(1, p_i = x), the ego's
    outcome as a function of the treated share of its peers. There is nothing to prove. The
    paper's "Y_i(Z_i, p_i)" model is made explicit in the hypothesis `hY` of the design
    lemmas (for a treated ego, μ z = f (peerShare z)).
- label: "Equation (2)"
  sketch: |
    This label is `corrected`. Printed (2) is `feasibleEffect f α p` = f(1 - α(1 - p)) - f(α p),
    which evaluates f at the expected exposures. `egoContrast_eq_armContrast` shows what
    the design estimates: with hY and an ego that is treated, `peerShare_assign` makes ego
    k's expected outcome in an arm with coin c equal to E f((1 - α) c + α q), and the shared
    law of q (`lostShare_withCoin`) turns the contrast into `armContrast` =
    E f((1 - α) + α q) - E f(α q). `armContrast_eq_feasibleEffect_of_affine` shows this is
    (2) when f is affine and E q = p, by linearity of expectation (`E_affine`). The
    counterexample `feasibleEffect_counterexample` takes f x = x^3, α = p = 1/2 and q a fair
    coin: the target is (1/8 + 1)/2 - (0 + 1/8)/2 = 1/2 while (2) is (3/4)^3 - (1/4)^3 =
    13/32. Jensen-type gaps from the nonlinear f are the step that fails.
- label: "§3.3 conservativeness"
  sketch: |
    For printed (2): since 0 ≤ α ≤ 1, 0 ≤ α p ≤ 1 - α(1 - p) ≤ 1 (`feasible_args_le`), so for
    monotone f the difference lies in [0, f 1 - f 0] (`feasibleEffect_mem_Icc`), which gives
    `abs_feasibleEffect_le_abs_idealEffect`; for antitone f apply it to -f. For strictly
    increasing f and α > 0 one of the two endpoint inequalities is strict
    (`abs_feasibleEffect_lt_abs_idealEffect`), and at α = 0 the two effects coincide
    (`feasibleEffect_eq_idealEffect_of_zero`), so the paper's "always larger" holds only
    weakly there. The sharper statement is about the actual target.
    `armContrast_mem_Icc` argues pointwise in the coupling: α q ≤ (1 - α) + α q, both in
    [0, 1], so f((1 - α) + α q) - f(α q) lies in [0, f 1 - f 0], then takes expectations
    (`E_nonneg`). `egoContrast_mem_Icc` transports this to the design through
    `egoContrast_eq_armContrast`. No linearity of f and no assumption on the law of q is
    used, so the paper's conclusion survives its two slips.
```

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
- Review (step 9), 2026-12-15: a re-derivation reviewer re-derived findings 1 to 6 from
  `ms.tex` and confirmed them, reran the upstream searches, found no statement mismatches, and
  wrote the proof sketches; its refinements (the fair-coin point and the Algorithm 2 network
  caveat in finding 2, the Algorithm 2 details in finding 6) are applied. A fresh-context
  back-translation reviewer graded every alias (block above). On review the §2 two-sample label
  moved from `asStated` to `conditional`, its two aliases regraded from regularity to extra
  hypothesis. Review files: `~/data/experiment-lib/reviews/saint-jacques-varshney-simpson-xu/`.

## Upstream results used

- `ExperimentLib.NIA`, `ExperimentLib.InNbhd` (`Core/Model/NeighborhoodInterference.lean`).
- `Causalean.Experimentation.DesignBased.FiniteDesign` and its expectation lemmas
  (`vendor/Causalean/Stat/FiniteDesign/DesignCore.lean`).
- `Causalean.Experimentation.DesignBased.completeRandomization`, `diffInMeans`,
  `E_diffInMeans_eq_sate`, `sateEstimand`
  (`vendor/Causalean/Experimentation/DesignBased/`).
