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
6. **A large `gamma` does not give smoothness when `epsilon` is below 1 (minor).** The paper says that it
   does, without a condition. Verified in Lean.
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
(`large_gamma_not_smooth`). With a large `epsilon` every rule is smooth, whatever `gamma` is, so the sentence is
true only if `epsilon` is also free to be large.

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
- The remarks on first-price auctions in Section 3, on the number of evaluations in Section 5, and on a
  lattice algorithm in Section 6, are not precise claims.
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
- alias: sec_3_dynamics
  label: "Section 3 (dynamics)"
  grade: matched
  back_translation: |
    Given a spend rule f(e, A) in R^C (A the set of active campaigns), budgets b and events e_1, e_2, ...,
    s_0 = 0 and s_n = s_{n-1} + f(e_n, A_{n-1}), where A_{n-1} = {c : s^c_{n-1} < b^c}. (Lean numbers
    events from 0.) The definition alone does not require f >= 0 or inactive campaigns to spend nothing.
- alias: assumption_3_1
  label: "Assumption 3.1"
  grade: matched
  back_translation: |
    For a property P of the orders of N events, its probability is the number of permutations of
    {1, ..., N} with P divided by N!. The events in order pi are x_{pi(1)}, ..., x_{pi(N)} for a fixed
    family x_1, ..., x_N (repeats allowed).
- alias: assumption_3_2
  label: "Assumption 3.2"
  grade: matched
  back_translation: |
    For a given constant K (the paper's C) and number of events N: f^c(e, A) < K/N for every event e,
    active set A and campaign c. (Existence and positivity of the constant are not part of the predicate.)
- alias: assumption_3_3
  label: "Assumption 3.3"
  grade: matched
  back_translation: |
    A property of one sequence of events, for given N, gamma and epsilon: for all campaigns c' != c, all
    intervals of events m+1, ..., n with 0 <= m <= n <= N, and all active sets A, the sum over the
    interval of f^{c'}(e_i, A minus c) - f^{c'}(e_i, A) is at most gamma times the sum of f^c(e_i, A),
    plus epsilon. This is the event inside the printed assumption; the clauses "gamma, delta, epsilon > 0"
    and "with probability greater than 1 - delta" are not part of it. Empty intervals add only
    epsilon >= 0, and the excluded case c' = c is automatic in the model.
- alias: sec_3_overspend
  label: "Section 3 (overspend)"
  grade: matched
  back_translation: |
    Let f >= 0, inactive campaigns spend nothing, f^c(e, A) strictly below K/N everywhere, and every budget
    b^c > 0. Then for every event sequence, every n and every campaign c, the sequential spend after n
    events is strictly below b^c + K/N. The paper says the excess is at most C/N.
- alias: sec_3_large_gamma
  label: "Section 3 (large gamma)"
  grade: counterexample
  back_translation: |
    For every N >= 1 there is a two-campaign rule with f >= 0, f strictly below 2/N and inactive campaigns
    spending nothing, such that for every event sequence, every gamma and every epsilon below 1, the
    increase-only smoothness of Assumption 3.3 fails. (Campaign 1 spends nothing; campaign 2 spends 1/N
    exactly when campaign 1 is inactive and it is active.) Graded against the outline's reading
    "epsilon below 1": the same rule satisfies smoothness with epsilon = 1 and any gamma >= 0, so it does
    not refute the sentence if epsilon may be chosen freely.
- alias: sec_4_trivial
  label: "Section 4 (trivial algorithm)"
  grade: repair
  back_translation: |
    Let x_t >= 0, B >= 0, S_1 = 0 and S_{t+1} = min(S_t + x_t, B). Then for every k >= 0,
    S_{k+1} = min(B, x_1 + ... + x_k). So S_T sums T - 1 terms, and the printed output is S_{T+1}.
- alias: sec_4_trivial_counterexample
  label: "Section 4 (trivial algorithm)"
  grade: counterexample
  back_translation: |
    With every x_t = 1 and B = 5: S_2 = 1, while min(B, x_1 + x_2) = 2.
- alias: algorithm_2
  label: "Algorithm 2"
  grade: repair
  back_translation: |
    A relation "from n processed events, active set A and spends s, the algorithm can end with spends T".
    Let F^c be the mean of f^c(e_i, A) over the events i = n+1, ..., N not yet processed. It ends with
    T = s if n >= N or A is empty. If n < N and F^c = 0 for all c in A, it ends after processing all the
    remaining events with A. Otherwise choose any c in A with F^c > 0 that minimizes (b^c - s^c)/F^c over
    the campaigns of A with positive F, set n' = min(n + max(0, floor((b^c - s^c)/F^c)), N), add the
    spends of events n+1, ..., n' under A, remove c, and continue from n'.
    Differs from the printed algorithm when the floor is negative: the print gives n' < n, Lean n' = n
    (finding 5). Ties and F = 0 are readings recorded in the outline; an active campaign with F = 0 and
    b - s <= 0, where the printed ratio is undefined or minus infinity, is never chosen.
- alias: algorithm_2_exists
  label: "Algorithm 2"
  grade: side result
  back_translation: |
    If f >= 0, then for all b, events, N, active set A, n and s there is some T that the relation of
    algorithm_2 can end with: the algorithm has at least one run. The paper states no such claim.
- alias: lemma_5_1
  label: "Lemma 5.1"
  grade: matched
  back_translation: |
    Let N >= 1, K > 0, 0 <= f^c(e, A) <= K/N for all e, A, c, and x_1, ..., x_N events in uniformly random
    order. For every t > 0, 0 <= m <= n <= N, active set A and campaign c, with F = (1/N) sum_k f^c(x_k, A):
    P(|sum_{i=m+1}^{n} f^c(e_i, A) - (n - m) F| >= t) <= 2 exp(-2 N t^2 / K^2).
    The paper's lemma is m = 0; its strict bound f < C/N is relaxed to <=.
- alias: thm_5_2_counterexample
  label: "Theorem 5.2"
  grade: counterexample
  back_translation: |
    For every t in (0, 1/32) and delta below 1 there are N >= 1, a rule f >= 0 over three campaigns with
    inactive campaigns spending nothing, and budgets b > 0, such that f < 2/N, the increase-only smoothness
    of Assumption 3.3 holds on every event sequence with gamma = 1 and epsilon = 1/64,
    1 - delta - 6 exp(-2 N t^2 / 4) > 0, and for every sequence and every run of algorithm_2 from the start,
    |s_N^3 - s_hat_N^3| > 2^3 (2/N + t + 1/64 + 1/64). All events are identical. A run exists by
    algorithm_2_exists (existence is not in this statement). The run used never meets a negative floor, so
    it is also a run of the printed algorithm.
- alias: thm_5_2_any_factor
  label: "Theorem 5.2"
  grade: counterexample
  back_translation: |
    For all L, t > 0, epsilon > 0 and delta below 1 with L (t + 2 epsilon) below 1/2 there are N and a
    three-campaign market as above (f < 2/N, gamma = 1, the given epsilon, printed probability positive)
    in which every run on every event sequence has |s_N^3 - s_hat_N^3| > L (2/N + t + epsilon + epsilon).
- alias: thm_5_2_two_sided
  label: "Theorem 5.2"
  grade: counterexample
  back_translation: |
    For every t in (0, 1/6) and delta below 1 there are K >= 1, N >= 1 and a market with K + 2 campaigns
    (f >= 0, inactive campaigns spend nothing, f strictly below 2/N, budgets positive) such that on every
    event sequence two-sided smoothness holds with gamma = 1/(K+2) and epsilon = 1/K, the printed
    probability 1 - delta - 2 (K+2) exp(-2 N t^2 / 4) is positive, and every run of algorithm_2 has error
    for one campaign above both e (2/N + t + gamma epsilon + epsilon) and
    (1 + gamma)^(K+2) (2/N + t + gamma epsilon + epsilon). So the bounds of Theorem 5.2 and of
    Corollary 5.3 with D = 1 fail, even under the stronger smoothness. All events are identical; a run
    exists by algorithm_2_exists.
- alias: thm_5_2
  label: "Theorem 5.2"
  grade: repair
  back_translation: |
    Let N >= 1, k campaigns, x_1, ..., x_N events in uniformly random order, K > 0, 0 <= f <= K/N with
    inactive campaigns spending nothing, budgets b >= 0, t > 0, gamma >= 0, epsilon >= 0. Suppose that with
    probability at least 1 - delta the order satisfies two-sided smoothness: for all c' != c, intervals
    inside 1..N and active sets A, |sum [f^{c'}(e_i, A minus c) - f^{c'}(e_i, A)]| <= gamma sum f^c(e_i, A)
    + epsilon. Then, with G = (1 + gamma)^k, with probability at least
    1 - delta - (N+1)^2 2^k k 2 exp(-2 N t^2 / K^2), every run of algorithm_2 from the start satisfies, for
    all campaigns c at once,
    |s_N^c - s_hat_N^c| <= 2 (1 + G gamma)^k (2 (K/N + 2t) + G (2k+1) k epsilon).
    Graded against finding 1.
- alias: thm_5_2_small_t
  label: "Theorem 5.2"
  grade: side result
  back_translation: |
    For all natural N, k >= 1, reals t, C and delta >= 0 with 2 N t^2 / C^2 <= 1/2:
    1 - delta - 2k exp(-2 N t^2 / C^2) <= 0. The printed probability is then not positive (finding 3);
    this does not by itself refute the printed statement.
- alias: cor_5_3_counterexample
  label: "Corollary 5.3"
  grade: counterexample
  back_translation: |
    For every t in (0, 1/100) and delta below 1 there is a three-campaign market as in thm_5_2_counterexample
    (b > 0, f < 2/N, increase-only smoothness with gamma = 1 and epsilon = 1/200 on every sequence, printed
    probability positive) in which every run on every sequence has
    |s_N^3 - s_hat_N^3| > e^3 (2/N + t + 1/200 + 1/200). Here gamma = 1 = D/3 with D = 3; D occurs only as
    the number 3.
- alias: cor_5_3_two_sided
  label: "Corollary 5.3"
  grade: counterexample
  back_translation: |
    For all L > 0, t > 0 and delta below 1 with L t below 1/2 there is a market as in thm_5_2_two_sided
    (two-sided smoothness, gamma = 1/(K+2), so gamma = D over the number of campaigns with D = 1;
    epsilon = 1/K; printed probability positive) in which every run on every sequence has error above
    L (2/N + t + gamma epsilon + epsilon). With L = e this refutes Corollary 5.3 for t below 1/(2e).
- alias: cor_5_3
  label: "Corollary 5.3"
  grade: repair
  back_translation: |
    Under the hypotheses of thm_5_2, with at least one campaign and gamma <= D/k: with probability at least
    1 - delta - (N+1)^2 2^k k 2 exp(-2 N t^2 / K^2), every run satisfies for all c
    |s_N^c - s_hat_N^c| <= 2 exp(D e^D) (2 (K/N + 2t) + e^D (2k+1) k epsilon).
    Graded against finding 1. The epsilon term and the union bound still depend on k.
- alias: sec_6_vi
  label: "Section 6 (variational inequality)"
  grade: regularity
  back_translation: |
    Let C be finite, G : R^C -> R^C arbitrary, p in [0,1]^C, and suppose G_c(p) <= 0 whenever p_c = 0.
    Then [for all c: p_c <= 1, G_c(p) <= 0 and (1 - p_c) G_c(p) = 0] if and only if
    [sum_c G_c(p) (q_c - p_c) >= 0 for all q in [0,1]^C]. The added condition holds in the paper's model,
    where G = F - b, a campaign with p_c = 0 spends nothing and b_c > 0.
- alias: sec_6_vi_condition
  label: "Section 6 (variational inequality)"
  grade: side result
  back_translation: |
    With one campaign, G identically 1 and p = 0: p solves the variational inequality on [0,1] but does not
    satisfy the complementarity conditions. So the condition at zero cannot be dropped for arbitrary G.
```

## Proof sketches

```yaml
- label: "Section 3 (dynamics)"
  sketch: |
    `spend` is defined by recursion on the event index, and `active` collects the campaigns whose
    spend is strictly below their own budget. Event `n` is resolved with the active set computed
    from the spends before it. Events are indexed from 0 in Lean.
- label: "Assumption 3.1"
  sketch: |
    A random order is a uniform permutation of the `N` events: `orderProb` is the share of the `N!`
    permutations with a given property, and `eventAt` reads off the event in each position.
- label: "Assumption 3.2"
  sketch: |
    `SmallContribution` asks that every increment `f e A c` be strictly below `K / N`, where `K` is
    the paper's `C`. The proved bounds use only the weak inequality.
- label: "Assumption 3.3"
  sketch: |
    `SmoothOn` is the printed event for one order of the events: removing campaign `c` from any
    active set raises the spend of another campaign over any interval by at most `γ` times the
    spend of `c`, plus `ε`. It bounds increases only. The counterexample market satisfies it with
    `γ = 1` (`cexRule_smoothOn`), and the repair replaces it by the two-sided `SmoothTwo`.
- label: "Section 3 (overspend)"
  sketch: |
    By induction on the number of events (`spend_lt_budget_add`). A campaign that is active before an
    event is below its budget and gains less than `C / N`; an inactive one gains nothing. Budgets are
    positive, which starts the induction.
- label: "Section 3 (large gamma)"
  sketch: |
    Take two campaigns: the first never spends, and the second spends `1 / N` per event only when the
    first is not active. Removing the first raises the second's spend over all `N` events by 1, while
    `γ` multiplies the first's spend of 0, so the condition fails for every `γ` when `ε < 1`
    (`large_gamma_not_smooth`). With a large enough `ε` the condition holds trivially, so the claim is
    read with `ε` small.
- label: "Section 4 (trivial algorithm)"
  sketch: |
    By induction on `k`, the capped running sum after `k` steps is `min B` of the first `k` terms,
    splitting on whether the cap is already reached (`cappedSum_eq`). The paper's `S_T` therefore
    sums only `T - 1` terms; two terms equal to 1 with a cap of 5 show that the printed output
    differs (`cappedSum_index_counterexample`).
- label: "Algorithm 2"
  sketch: |
    A run is an inductive relation `ParRun`: it ends when no events or no active campaigns remain,
    processes the rest if no active campaign has positive mean spend, or removes a minimizing
    campaign after the floor of its ratio. The printed floor can be negative, which moves the
    algorithm backwards; `ParRun` processes no events there, which is the repair. A run exists by
    strong induction on the active set, taking a minimizer at each step (`exists_parRun`).
- label: "Lemma 5.1"
  sketch: |
    A uniform permutation sends a fixed block of positions to a uniformly random subset of the same
    size (`Finset.map_uniformOn_perm`, restated for counts in `orderProb_map`). Serfling's
    inequality, `ProbabilityTheory.powersetCard_serfling_tail`, then bounds the tail of the block
    sum, and since the block has at most `N` events its exponent is at least as strong as the printed
    one. The paper uses Hoeffding's inequality for the first `n` events; the Lean result covers any
    block.
- label: "Theorem 5.2"
  sketch: |
    First counterexample: with `2M` identical events, campaign 2 spends only while campaign 1 is
    active and campaign 3 only while 2 is active and 1 is not; the algorithm stops campaign 1 one
    event early, so campaign 2 never reaches its budget and campaign 3 ends above one half instead of
    0 (`printed_bound_fails`), because the proof uses a bound on increases for an absolute value.
    Second: even with `SmoothTwo`, `K` campaigns left just short each move one more campaign by up to
    `ε = 1 / K`, giving error 1/2 while the printed bound, which counts `ε` once, is smaller
    (`two_sided_counterexample`). For small `t` the printed probability is not positive
    (`printed_probability_nonpos`). The repair assumes `SmoothTwo`, takes a union bound over all
    intervals and active sets, and shows that both simulations follow budget paths
    (`budgetPath_active`, `exists_budgetPath_of_parRun`). Two such paths are compared by induction on
    the first time each campaign's activity differs, chaining smoothness one removal at a time
    (`abs_blockSpend_sdiff_le`, `abs_pathSpend_sub_le`).
- label: "Corollary 5.3"
  sketch: |
    The three-campaign market with `D = 3` defeats the printed factor `e^D`
    (`corollary_counterexample`), and the market with `K + 2` campaigns, `γ = 1 / (K + 2)`, and
    `ε = 1 / K` shows that no fixed factor helps even with two-sided smoothness
    (`two_sided_bound_fails`). For the repair, `k γ ≤ D` and `1 + y ≤ exp y` give
    `(1 + γ)^k ≤ e^D` and `(1 + (1 + γ)^k γ)^k ≤ exp (D e^D)`, which are substituted into
    `corrected_main_theorem`. The factors in front are then free of `k`, but `ε` is still multiplied
    by `(2k + 1) k`.
- label: "Section 6 (variational inequality)"
  sketch: |
    From complementarity, each term `G_c(p) (q_c - p_c)` equals `G_c(p) (q_c - 1)`, a product of
    two nonpositive numbers. Conversely, changing one coordinate of `p` to 0 or 1 in the
    inequality gives the sign of each `G_c(p)` and the complementary slackness, using
    `G_c(p) ≤ 0` when `p_c = 0` (`complementarity_iff_vi`). One campaign with `G = 1` shows that
    this condition is needed (`vi_not_complementarity`).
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
