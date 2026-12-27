# Proof check: Heymann, "Counterfactual simulations for large scale systems with burnout variables" (arXiv:2509.04038v1)

Source: arXiv v1 (4 September 2025), LaTeX in `~/data/experiment-lib/papers/2509.04038/src/`, arXiv
non-exclusive distribution license 1.0.

Read from: LaTeX source

## Summary

The paper replaces a sequential replay of auctions with budgets by a parallel algorithm that removes one
campaign at a time, and bounds the error. The concentration lemma is true. The main theorem and its
corollary are false as stated, for two separate reasons. A version with a two-sided smoothness
assumption and an `epsilon` term that grows with the number of campaigns is true, so the idea of the
algorithm survives.

1. **Theorem 5.2 and Corollary 5.3 are false (major).** Assumption 3.3 bounds how much a campaign can gain
   when another one stops, but not how much it can lose, and the proof uses it for absolute values. In a
   market with three campaigns and `gamma = 1`, one campaign spends nothing in the sequential simulation
   and more than one half in the parallel one, for every order of the events, while the printed bound
   tends to 0. Verified in Lean and in exact arithmetic.
2. **They stay false with smoothness in both directions (major).** The proof counts the additive error
   `epsilon` once, but it enters once for every campaign that is active in one simulation and not in the
   other. With `K + 2` campaigns, `gamma = 1/(K + 2)`, and `epsilon = 1/K`, the error is exactly 1/2, and no
   bound `L (C/N + t + gamma epsilon + epsilon)` with a fixed `L` holds. Found in the independent review
   and verified in Lean.
3. **"For `t` small enough" makes the statement empty (moderate).** For a given market the printed
   probability is at most 0 when `t` is small. The counterexample also covers the reading in which the
   threshold on `t` does not depend on the market. Verified in Lean.
4. **The proof has further gaps (moderate).** The two simulations need not agree between stopping times,
   and the last step, from the errors at stopping times to the final error of every campaign, is not
   argued. The corrected proof is different. Verified by the Lean proof.
5. **Algorithm 2 can step backwards (minor).** A campaign can be past its budget when a block starts, and
   the printed number of events is then negative. Verified in the mirror test.
6. **A large `gamma` does not give smoothness (minor).** The paper says that it does. Verified in Lean.
7. **The trivial algorithm of Section 4 is off by one term (nit).** Verified in Lean.

## Paper outline

```yaml
estimand: "the final spend s_N^c of every campaign in the sequential simulation"
settings:
  random-order:
    random: "the order e_1, ..., e_N of the events"
    fixed: "the finite set of N events, the spend rule f, and the budgets b"
    law: "a uniformly random order (sampling without replacement until the set is exhausted)"
    results: ["Assumption 3.1", "Lemma 5.1", "Theorem 5.2", "Corollary 5.3"]
  deterministic:
    random: "nothing"
    fixed: "the sequence of increments, or the residual operator"
    law: "none"
    results: ["Section 4 (trivial algorithm)", "Section 6 (variational inequality)"]
results:
  - label: "Section 3 (dynamics)"
    kind: "definition"
    source: "own"
    statement: |
      s_0^c &= 0  \quad \forall c\in \mathcal{C},\\
      s_{n}   &= s_{n-1}+ f(\boldsymbol{e}_n ,a_{n-1})\quad \forall n\in [1:N].
    inherits: []
    depends_on: []
    readings:
      - choice: "'a_n^c = 1 if s_n^c < b'"
        reading: "the budget is the campaign's own, b^c"
        evidence: "b is a vector of budgets 'that maps each campaign c to its budget b^c>0'"
      - choice: "the spend of an inactive campaign"
        reading: "f^c(e, a) = 0 when a^c = 0, for every e"
        evidence: "'When a campaign c is not active, the spending is stopped'"
  - label: "Assumption 3.1"
    kind: "assumption"
    source: "own"
    statement: |
      The realized sequence of auctions, denoted by $(\boldsymbol{e_1}\ldots\boldsymbol{e_N})$  is a random sample without replacement from $\mathcal{E}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the size of the sample"
        reading: "all N events, in uniformly random order"
        evidence: "the set of data points has size N and the sequence has length N"
  - label: "Assumption 3.2"
    kind: "assumption"
    source: "own"
    statement: |
      There exists $C>0$ such that for any $e\in\mathcal{E}$, $a\in \{0,1\}^\mathcal{C}$ and $c\in\mathcal{C}$
          \begin{align}
              f^c(e,a)< \frac{C}{N}.
          \end{align}
    inherits: ["Section 3 (dynamics)"]
    depends_on: []
    readings: []
  - label: "Assumption 3.3"
    kind: "assumption"
    source: "own"
    statement: |
      There exists $\gamma>0$, $\delta>0$, $\epsilon>0$, such that with a probability greater than $1-\delta$,
      \begin{align}
      \label{eq:gamma}
          \sum_{i=m}^n\left[ f^{c'}(\boldsymbol{e}_{i},a-\{c\})-f^{c'}(\boldsymbol{e}_{i},a)\right] \leq \gamma \sum_{i=m}^n[f^{c}(\boldsymbol{e}_{i},a)]+\epsilon,
      \end{align}
      for any $(c',c)\in\mathcal{C}$, $(n,m)\in[1:N]$, and $a\in [0,1]^\mathcal{C}$.
    inherits: ["Section 3 (dynamics)"]
    depends_on: []
    readings:
      - choice: "'a in [0,1]^C'"
        reading: "a in {0,1}^C"
        evidence: "f is defined on binary vectors only"
      - choice: "the pair (c', c)"
        reading: "c' different from c"
        evidence: "for c' = c the left side is at most 0, so the case is trivial for the printed condition"
  - label: "Section 3 (overspend)"
    kind: "result"
    source: "own"
    statement: |
      the budget may exceed its limit by a small margin, but Assumption~\ref{assumption:small-individual-contribution} ensures that this excess remains at most \( \frac{C}{N} \).
    inherits: ["Section 3 (dynamics)", "Assumption 3.2"]
    depends_on: []
    readings: []
  - label: "Section 3 (large gamma)"
    kind: "result"
    source: "own"
    statement: |
      The smoothness assumption holds whenever \( \gamma \) is sufficiently large.
    inherits: ["Section 3 (dynamics)", "Assumption 3.2"]
    depends_on: ["Assumption 3.3"]
    readings:
      - choice: "the constant epsilon"
        reading: "any epsilon below 1"
        evidence: "with a large epsilon every rule is smooth, whatever gamma is"
  - label: "Section 3 (first-price auctions)"
    kind: "result"
    source: "own"
    statement: |
      Typically, in a first-price auction, we have \( \gamma \leq 1 \).
    inherits: []
    depends_on: ["Assumption 3.3"]
    readings: []
  - label: "Section 4 (trivial algorithm)"
    kind: "result"
    source: "own"
    statement: |
      S_1 &= 0 \\
      S_{t+1}&=\min(S_t+x_t,B)
      [...]
      \STATE \textbf{return} $\min(B, \sum_{t=1}^{T} x_t)$
    inherits: []
    depends_on: []
    readings:
      - choice: "the cap B"
        reading: "nonnegative"
        evidence: "it is a budget"
  - label: "Algorithm 2"
    kind: "definition"
    source: "own"
    statement: |
      \STATE $F_{i+1} \leftarrow \mathbb{E}\bigl[f(\boldsymbol{e}_{\hat{N}_i + 1}, \hat{a}_i) \,\big|\,
          \{\hat{N}_i, \boldsymbol{e}_1, \ldots, \boldsymbol{e}_{\hat{N}_i}\}\bigr]$
          \STATE $\hat{c}_{i+1} \leftarrow \displaystyle \argmin_{c \in \mathcal{C} \,\text{ s.t. }\, \hat{a}_i^c=1}
          \Bigl(\frac{b^c - \hat{s}_{\hat{N}_i}^c}{F_{i+1}^c}\Bigr)$
          \STATE $\hat{N}_{i+1} \leftarrow \min\Bigl(\hat{N}_i \;+\; \bigl\lfloor\frac{b^{\hat{c}_{i+1}} - \hat{s}_{\hat{N}_i}^{\hat{c}_{i+1}}}{F_{i+1}^{\hat{c}_{i+1}}} \bigr\rfloor,\; N\Bigr)$
    inherits: ["Section 3 (dynamics)", "Assumption 3.1"]
    depends_on: []
    readings:
      - choice: "the conditional expectation"
        reading: "the mean of f over the events not yet seen, with the current active set"
        evidence: "Assumption 3.1: given the first events, the next one is uniform on the rest"
      - choice: "ties in the argmin"
        reading: "any choice; results are for every run"
        evidence: "the paper fixes no rule"
      - choice: "campaigns with F = 0"
        reading: "never chosen, even past their budget; if no active campaign has F > 0, the remaining events are processed with the current set"
        evidence: "the ratio is infinite if budget is left; past the budget it is minus infinity or undefined, and the proof uses F > 0 for the chosen campaign"
      - choice: "a negative floor"
        reading: "zero events, a repair (finding 5)"
        evidence: "the proof treats the stopping times as increasing"
  - label: "Lemma 5.1"
    kind: "result"
    source: "own"
    statement: |
      Let $n\leqslant N$, $c\in\mathcal{C}$, $\alpha\in\{0,1\}^\mathcal{C}$, and $t>0$, set $F=  \mathbb{E}\bigl[f^c(\boldsymbol{e}_{1}, \alpha) \bigr]$ then
      \begin{align*}
          \mathbb{P}\left(\mid\sum_{i=1}^n f^c(\boldsymbol{e}_i,\alpha) - n F\mid \geqslant t \right)\leqslant 2\exp\left(-\frac{2N t^2}{C^2}\right).
      \end{align*}
    inherits: ["Assumption 3.1", "Assumption 3.2"]
    depends_on: []
    readings: []
  - label: "Theorem 5.2"
    kind: "result"
    source: "own"
    statement: |
      For $t$ small enough,  
      for any $c\in\mathcal{C}$,
      with probability at least $1 - \delta- 2K\exp\left(-\frac{2N t^2}{C^2}\right)$,
      \begin{align}
          \mid s_{N}^c-\hat{s}_{N}^c\mid\leq (1+\gamma)^{K}\left(\frac{C}{N}+t+\gamma\epsilon +\epsilon\right).
      \end{align}
    inherits: ["Assumption 3.1", "Assumption 3.2", "Assumption 3.3"]
    depends_on: ["Algorithm 2", "Lemma 5.1"]
    readings:
      - choice: "'for t small enough'"
        reading: "the threshold does not depend on the market; with a threshold that does, the statement is empty (finding 3)"
        evidence: "the statement is offered as a performance guarantee, which an empty statement is not"
      - choice: "K"
        reading: "the number of campaigns"
        evidence: "the proof: 'Remembering the notation K=|C|'"
  - label: "Corollary 5.3"
    kind: "result"
    source: "own"
    statement: |
      Suppose $\gamma \leq \frac{D}{K}$.
        For $t$ small enough,  
      for any $c\in\mathcal{C}$,
      with probability at least $1 - \delta- 2K\exp\left(-\frac{2N t^2}{C^2}\right)$,
      \begin{align}
          \mid s_{N}^c-\hat{s}_{N}^c\mid\leq e^{D}\left(\frac{C}{N}+t+\gamma\epsilon +\epsilon\right).
      \end{align}
    inherits: ["Assumption 3.1", "Assumption 3.2", "Assumption 3.3"]
    depends_on: ["Theorem 5.2"]
    readings: []
  - label: "Section 5 (insights)"
    kind: "result"
    source: "own"
    statement: |
      However, when the depletion order is unknown, the number of required evaluations of the average value of $ f() $ increases from $ O(|\mathcal{C}|) $ to $ 2^{|\mathcal{C}|} $, leading to a significant computational burden.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 6 (variational inequality)"
    kind: "result"
    source: "own"
    statement: |
      0 \le 1-\pi_c, \quad 0 \geq G_c(\pi), \quad
          \underbrace{(1-\pi_c)}_{\text{0 if c finishes the day}} \cdot \underbrace{G_c(\pi)}_{\text{0 if c  cap-out}} = 0,
          \quad \forall c \in \mathcal{C},
      \end{align*}
      which is equivalent to the variational inequality problem $\mathrm{VI}(K,G)$:
      \[
          \text{Find } \pi^\star \in K \text{ such that }
          \langle G(\pi^\star),\, \pi - \pi^\star\rangle \ge 0
          \quad \forall\, \pi \in K,
      \]
      where $K=[0,1]^{|\mathcal{C}|}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the value of G at a campaign that never runs"
        reading: "G_c(pi) <= 0 when pi_c = 0"
        evidence: "G = F - b, a campaign that never runs spends nothing, and b^c > 0"
  - label: "Section 6 (convergence of Algorithm 4)"
    kind: "result"
    source: "own"
    statement: |
      Identification of conditions on the primitive of the problem that ensures convergence is left for further work.
    inherits: []
    depends_on: ["Section 6 (variational inequality)"]
    readings: []
  - label: "Section 6 (computing time)"
    kind: "result"
    source: "own"
    statement: |
      If $A$ is the wall clock time for solving one auction, the sequential simulation should take $N\cdot A$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 7"
    kind: "result"
    source: "own"
    statement: |
      The experimental setup simulates an auction-based advertising system where multiple campaigns compete for impressions in a first-price auction.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "K"
    meaning: "the number of campaigns in Section 5; the unit cube in Section 6"
  - name: "C"
    meaning: "the constant of Assumption 3.2; the set of campaigns is written with a calligraphic C"
```

## Findings

### 1. Theorem 5.2 and Corollary 5.3 are false (major)

**The market.** There are `N = 2M` identical events and three campaigns. While active, campaign 1 spends
`1/N` per event; campaign 2 spends `1/N` while campaign 1 is also active; campaign 3 spends `1/N` while 2
is active and 1 is not. The budgets are `(M - 1/2)/N`, `(M - 1/4)/N`, and 2.

**The two simulations.** In the sequential simulation campaigns 1 and 2 both reach their budgets at event
`M`, so campaign 3 never spends. Algorithm 2 stops campaign 1 after `M - 1` events. Campaign 2 is then one
event short of its budget, but no longer spends, so it stays active, and campaign 3 spends on the
remaining `M + 1` events. Its final spend is `(M + 1)/(2M) > 1/2` in place of 0
(`spend_final`, `parRun_final`).

**The assumptions hold.** Contributions are below `C/N` for every `C > 1`. Assumption 3.3 holds with
`gamma = 1` and every `epsilon >= 0`: the only gain is that of campaign 3 when 1 stops, and it equals the
spend of 1. The events are identical, so nothing depends on their order. For any factor `L` and any `t` and
`epsilon` with `L (t + 2 epsilon) < 1/2`, a large enough `N` makes the printed probability positive and the
bound `L (C/N + t + gamma epsilon + epsilon)` false (`printed_bound_fails`). Theorem 5.2 is the case
`L = (1 + gamma)^K = 8`, and Corollary 5.3 the case `L = e^3` with `D = 3`.

Two smaller points on scope. The Lean theorems say "for every run", and `exists_parRun` shows that there is
one; the run never has a negative step, so the counterexample also applies to the algorithm as printed.

**The failing step.** Term B of the proof bounds an absolute difference of spends by Assumption 3.3, which
bounds only the increase. Here campaign 3 loses all its spend when campaign 2 stops, and campaign 2 was
spending nothing.

**Repair.** Assume the bound of Assumption 3.3 for the absolute value (`SmoothTwo`). Then, with `k`
campaigns, `G = (1 + gamma)^k`, and probability at least
`1 - delta - 2 (N + 1)^2 2^k k exp(-2 N t^2 / C^2)`, every run of Algorithm 2 ends within
`2 (1 + G gamma)^k (2 (C/N + 2t) + G (2k + 1) k epsilon)` of the sequential simulation, for every campaign
(`corrected_main_theorem`). If `gamma <= D/k`, the factors in front are at most `2 exp(D e^D)` and `e^D`
(`corrected_corollary`), but `epsilon` is still multiplied by `(2k + 1) k`, and the union bound by `2^k k`.
Finding 2 shows that the `epsilon` term must grow at least linearly in `k`; whether `k^2` is needed is open.
We did not try to optimize the constants. The larger union bound replaces an
argument at the random stopping times, and costs a term of order `(log N + k)/N` in `t^2`.

A first-price auction satisfies Assumption 3.3 in both directions with `gamma = 1` when a campaign's stop
only moves its own auctions to the next bidder (by hand: other campaigns never lose). So the
counterexample does not come from a first-price auction. It needs a campaign that spends less when
another one stops, as with campaigns that buy complementary placements. The paper states the theorem for a
general spend rule.

### 2. The bound fails under two-sided smoothness too (major)

**The market.** There are `N = 2M` identical events, one first campaign, `K` middle campaigns, and one affected
campaign. The first spends `1/N` per event. Each middle campaign spends `gamma/N` while the first is active,
with `gamma = 1/(K + 2)`. The affected campaign spends `1/(K N)` for each middle campaign that is not
active. The budgets are `(M - 1/2)/N`, `gamma (M - 1/4)/N`, and 2.

**Smoothness.** When the first campaign stops, each middle one loses `gamma/N`, which is `gamma` times the
spend of the first. When a middle one stops, the affected campaign gains `1/(K N)` per event, at most
`epsilon = 1/K` in total. So the assumption holds for absolute values (`manyRule_smoothTwo`).

**The two simulations.** In the sequential simulation the first and all the middle campaigns stop at event
`M`, and the affected one then spends `1/N` per event, 1/2 in total. Algorithm 2 stops the first after
`M - 1` events. The middle ones are then just short of their budgets, spend nothing more, and stay active, so
the affected campaign spends 0 (`many_spend_final`, `many_parRun_final`).

**Consequence.** The error is 1/2 for every `K`, while `C/N`, `epsilon`, and `gamma epsilon` tend to 0. For every `L`
and every `t` with `L t < 1/2` a large `K` and `N` refute the bound with factor `L`
(`two_sided_bound_fails`). Here `(1 + gamma)^(K + 2) <= e`, so both Theorem 5.2 and Corollary 5.3 with `D = 1`
fail for every `t < 1/6` (`two_sided_counterexample`). The failing step is the last line for term B, where one
`epsilon` stands for a sum over `i` intervals. The next display writes `gamma sum (eta_j + epsilon)`, which
does not follow either.

### 3. "For `t` small enough" (moderate)

For a given market, `2 N t^2 / C^2 <= 1/2` makes the printed probability `1 - delta - 2K exp(-2Nt^2/C^2)` at
most 0 (`printed_probability_nonpos`), so with a threshold on `t` that may depend on the market the theorem
says nothing. The proof uses small `t` to claim that the two simulations have the same active campaigns
between stopping times, so the restriction is not a slip. The corrected theorem has no such restriction.

### 4. Further gaps in the proof (moderate)

- The sum over the intervals between the stopping times is set to 0 "since `a_hat_n = a_n` for `t` small
  enough". That needs the campaigns to stop in the same order in both simulations, which `t` does not
  control when two of them stop at nearly the same time.
- The proof bounds `|b^{c_i} - sum f^{c_i}|` at the estimated stopping time of campaign `c_i`, then
  concludes for `|s_N^c - s_hat_N^c|` and every campaign `c`, including those that never stop, without an
  argument.
- Assumption 3.3 removes one campaign at a time, but the active sets of the two simulations can differ in
  several, which needs a chain of removals (`abs_blockSpend_sdiff_le`).
- When a campaign stops later in Algorithm 2, its spend in between is measured along the sequential path
  (`f^{c_j}(e_n, a_n)`), where it is 0.

The corrected proof goes by the first time each campaign's activity differs between the two simulations
(`abs_pathSpend_sub_le`).

### 5. Algorithm 2 can step backwards (minor)

When a block ends, a campaign that was not chosen can be past its budget, because its spend differs from
its expectation. If it is chosen next, the printed floor is negative and the algorithm moves back
(`test_negative_step` has four events and a step of -1). Taking the maximum with 0 repairs it, and that is
the reading formalized.

### 6. A large `gamma` does not give smoothness (minor)

Section 3 says that the smoothness assumption holds whenever `gamma` is sufficiently large. Let campaign 1
spend nothing, and campaign 2 spend `1/N` per event only when 1 is not active. Then stopping 1 raises the
spend of 2 by 1, while the spend of 1 is 0, so no `gamma` works with `epsilon < 1`
(`large_gamma_not_smooth`).

### 7. The trivial algorithm (nit)

With `S_1 = 0` and `S_{t+1} = min(S_t + x_t, B)`, `S_T` is `min(B, x_1 + ... + x_{T-1})`. The printed output
sums `x_1, ..., x_T`, which is `S_{T+1}` (`cappedSum_eq`, `cappedSum_index_counterexample`).

### 8. Nits

- The active set `A_hat_0` is used but not initialized in Algorithm 2; `a_hat_0 = 1` is meant.
- If the loop of Algorithm 2 ends because no campaign is active, `s_hat_N` is never assigned; the last value is
  meant.
- The activation vector compares `s_n^c` with `b`, not `b^c`.
- The recursion for `u_i` starts from `u_1 = C/N + t + gamma epsilon`, which includes a term for `j = 0`,
  where no campaign has stopped. This only enlarges the bound.
- The fixed-point theorem of Section 6 is Tarski's, printed "Tasky's".

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 5.2, Corollary 5.3 | smoothness in both directions, and an `epsilon` term that grows with `k` | findings 1 and 2 | omitted by the paper (finding) |
| Lemma 5.1, Theorem 5.2, Corollary 5.3 | contributions are nonnegative | they are spends | stated in Section 3 (`f` maps to the nonnegative reals) |
| Theorem 5.2, Corollary 5.3 | an inactive campaign spends nothing | the model | stated in Section 3 |
| Theorem 5.2, Corollary 5.3 | budgets are nonnegative | the model | stated in Section 3 (`b^c > 0`) |
| Section 4 (trivial algorithm) | the cap is nonnegative | `S_1 = 0` must be below the cap | implied by the setting |
| Section 6 (variational inequality) | `G_c(p) <= 0` when `p_c = 0` | `vi_not_complementarity` | implied by the setting |

## What is formalized

- Lemma 5.1 (`orderProb_block_le`, `asStated`), for any block of positions, not only the first `n`.
- Theorem 5.2 (`main_theorem_counterexample`, `printed_bound_fails`, `two_sided_counterexample`,
  `printed_probability_nonpos`,
  `corrected_main_theorem`, `corrected`, major).
- Corollary 5.3 (`corollary_counterexample`, `two_sided_bound_fails`,
  `corrected_corollary`, `corrected`, major).
- Section 3: the overspend is below `C/N` (`spend_lt_budget_add`, `asStated`), and a large `gamma` does not give
  smoothness (`large_gamma_not_smooth`, `falseCounterexample`, minor).
- Section 4 (`cappedSum_eq`, `corrected`, nit) and the variational inequality of Section 6
  (`complementarity_iff_vi`, `asStated`).
- The model and Assumptions 3.1 to 3.3 as definitions, and Algorithm 2 with the repair of finding 5
  (`corrected`, minor), with a proof that Algorithm 2 always
  has a run (`exists_parRun`).

## What is not formalized, and why

- Convergence of Algorithm 4 and the computing times of Section 6 are not precise claims; the paper leaves
  conditions for convergence to further work.
- The remarks on first-price auctions in Section 3, and on the number of evaluations and lattice algorithms in
  Section 5, are not precise claims.
- Section 7 has simulations and an experiment on Yahoo data, which we did not rerun.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-27-heymann.txt`, and the reviewer's
`2026-12-27-heymann-review.txt`.

- Hoeffding's inequality without replacement: **present**, in the sharper form of Serfling:
  `ProbabilityTheory.powersetCard_serfling_tail`
  (`PaperLib/Probability/Concentration/Serfling.lean`), for uniformly random subsets.
- The step from a random order to a random subset: **present**, `Finset.map_uniformOn_perm`
  (`TauCeti/Probability/Distributions/Uniform/Permutation.lean`). `orderProb_map` restates it for counts.
- Complementarity and variational inequalities: **partial**,
  `isNCPSolution_iff_isVariationalInequalitySol` (`PaperLib/Optimization/Complementarity/Basic.lean`) is
  the version on the nonnegative orthant; Section 6 uses the unit cube.
- Discrete Gronwall inequalities: **present** (`TauCeti/Analysis/ODE/Gronwall/Discrete.lean` and others), but
  indexed by time. The argument here is by the rank of each campaign's first disagreement, with ties, so
  `sum_rank_le` is proved here.
- Budget pacing or burnout systems: **absent** (terms "budget pacing", "burnout"). For "adwords":
  **partial**, `CslibFrontier/Algorithms/Lean/OnlineMatching/AdWords.lean` has competitive ratios for online
  allocation, not simulation error.

## Statement grades

```yaml
[]
```

## Proof sketches

```yaml
[]
```

## Verification

- Lean: `lake build ExperimentLib.Papers.Heymann.Paper`; `scripts/axcheck.sh Heymann`.
- Mirror test `tests/test_exact_heymann.py`: both simulations in exact arithmetic on the counterexample,
  with every way of breaking ties; the second counterexample for several `K`, with smoothness checked for all
  active sets; the corrected bound on random two-campaign systems, with the smallest `t`
  and `epsilon` they satisfy; Lemma 5.1 over all 120 orders of five events; the negative step; the
  trivial algorithm; and the variational inequality on a grid.

## Upstream results used

- `ProbabilityTheory.powersetCard_serfling_tail` (PaperLib).
- `Finset.map_uniformOn_perm` (TauCeti).
