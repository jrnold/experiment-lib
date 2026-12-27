# Proof check: Kroer, Peysakhovich, Sodomka, and Stier-Moses, "Computing Large Market Equilibria Using Abstractions" (arXiv:1901.06230v2)

Source: arXiv 1901.06230v2 (September 2021, "Forthcoming in Operations Research (2021)"). LaTeX
source at `~/data/experiment-lib/papers/1901.06230/src/`; `main_abstractionArxiv.tex` inputs
`fisher_markets.tex`, `abstraction.tex`, `applied_abstractions.tex`, `experiments.tex` (which inputs
`saddle_point.tex`), `appendix.tex`, and `appendix_ql.tex`. The files `approximation_results.tex`,
`convex_program.tex`, `quasilinear_results.tex`, and `recursive_market_equilibrium.tex` are in the
source but not in the paper, and are not checked. Licence: arXiv non-exclusive distribution
license 1.0.

Read from: LaTeX source

Each environment has its own counter. Definitions: 1 (demand), 2 (market equilibrium),
3 (abstraction error), 4 (LQFS), 5 (local lift). Theorems: 1 (LQFS properties are preserved),
2 (which properties are LQFS), 3 (regret, envy, MMS, strong Pareto), 4 (Negishi welfare), 5 (NSW),
6 (RRME), 7 (quasi-linear). Examples: 1 (tightness), 2 (local lift), 3 (envy after RRME). Results
1 to 3 are informal. The paper is about computing Fisher market equilibria, not about experiments;
it is the market model behind the interference papers of Liao and Kroer.

## Summary

The core of Section 4 is right: LQFS properties are preserved up to the `l1` error of a buyer's
values (Theorem 1, apart from a misprinted index), the listed properties are LQFS (Theorem 2), the
welfare bound holds (Theorem 4), and Example 1 attains the bounds on regret, envy, strong Pareto
improvements, and welfare (its MMS gap is only `m e / n`). Theorem 6 holds when RRME
means an equilibrium of each local market. The problems come from three places: Nash welfare is
measured with the wrong values, equal budgets are used without being assumed, and Definition 2
(supply-aware demand) admits equilibria that lack the properties of Eisenberg-Gale equilibria.

1. **Theorem 5 is false as stated (major).** Nash welfare is defined with the true values, but the
   proof ends with the Nash welfare of `X̂` under `V̂`. With the true values the right side can be 0
   and the left side 1 (two buyers, two items, equal budgets). The proof also needs equal budgets:
   with budgets 15 and 1 its own version reads `1 <= 15/16`. Two repairs are proved.
2. **Theorems 3 and 7: the envy and MMS bounds, and the proportional share bound of Theorem 7, need
   equal budgets (moderate).** One item and budgets
   2 and 1 give positive envy and a positive MMS gap with `V = V̂`. The regret and strong Pareto
   bounds hold for all budgets.
3. **Equilibria of Definition 2 need not be Pareto optimal (moderate).** So they need not have positive
   welfare weights or maximize Nash welfare, contrary to Sections 4.2 and 4.3. All three claims hold
   for equilibria without supply caps in the demand, which the Eisenberg-Gale program computes.
4. **The proportional lift (Section 5.2) needs the same restriction (moderate).** The lift of an
   equilibrium of Definition 2 can have positive regret with an exact approximation.
5. **The Lipschitz constant in Appendix A.4 is wrong (moderate).** A correct one is
   `max_i B_i |v_i|_2^2 / MMS_i^2`. The convergence rate built on the printed constant is unproved.
6. **Remark 1 is false for allocations (minor).** Equilibrium allocations can jump under arbitrarily
   small changes of the values.
7. **Smaller errors.** The printed RRME program omits the budgets, so its solution need not be a
   local equilibrium (minor), and an RRME need not maximize Nash welfare among local lifts (moderate;
   true with budget weights and without supply caps). Linear
   properties with negative coefficients can move by more than the stated error (Appendix A.1,
   minor). The equilibrium in the Pareto gap example is not unique, and the printed change gains
   `1/2 - e/2`, printed as `1/2 - e` (minor). Theorem 1 prints `w_1` for `w_i`, and the low-rank error sum
   starts one term early (nits).

The counterexamples and repairs behind items 1 to 7 are proved in Lean. The mirror test also checks
them in exact arithmetic, except the low-rank index and Remark 1. The statement in item 5 that the
rate is unproved is an argument by hand.

## Paper outline

```yaml
estimand: "none; the paper bounds regret, envy, MMS gap, Pareto gain, and Nash social welfare of (\\hat p, \\hat X) under V"
settings:
  market:
    random: "nothing"
    fixed: "n buyers, m divisible items, values V >= 0, budgets B > 0, supplies s; an approximate matrix \\hat V >= 0"
    law: "none"
    results: ["Definition 1", "Definition 2", "Definition 3", "Definition 4", "Definition 5", "Theorem 1", "Theorem 2", "Theorem 3", "Theorem 4", "Theorem 5", "Theorem 6", "Example 1", "Example 2", "Example 3"]
  quasilinear-market:
    random: "nothing"
    fixed: "the same market; leftover budget counts as utility"
    law: "none"
    results: ["Theorem 7"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      Given (linear, anonymous) prices $p \in \R_+^m$ for the items, the demand set for buyer $i$ is
      $d_i (p) = \lbrace \arg \max_{x_i \in \R_+^m} v_i \cdot x_i : p \cdot x_i \leq B_i, x_i \leq s\rbrace.$
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      A set of prices and an allocation $(p^*, X^*)$ is a market equilibrium if $x^*_i \in d_i(p^*)$
      for all $i\in[n]$ and $X^*$ is a full allocation.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "'full allocation'"
        reading: "sum_i x_ij = s_j for every item j, also at price zero"
        evidence: "defined in the first paragraph of Section 3"
      - choice: "the supply cap x_i <= s in the demand"
        reading: "kept, as printed; the equilibrium without the cap is a separate predicate (IsWalrasian)"
        evidence: "the text after Definition 1 says buyers are supply-aware"
  - label: "Section 3 (Eisenberg-Gale program)"
    kind: "result"
    source: "cited: eisenberg1959consensus"
    statement: |
      it can be shown that the optimal solution $X^*$ for this convex program is a market equilibrium
      allocation. The corresponding prices are the dual variables associated with each of the supply
      constraints. [...] Formally, in the EG equilibrium $(p^{*}, X^{*})$
      $\text{if } x^{*}_{ij}, x^{*}_{ij'} > 0 \text{ then } \dfrac{v_{ij}}{p^{*}_{j}} = \dfrac{v_{ij'}}{p^{*}_{j'}}.$
      This also corresponds to the unique equilibrium in the case where buyers are not supply-aware.
      From the convex program it can be shown that the set of EG prices and per-buyer utilities are unique.
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "'the unique equilibrium'"
        reading: "prices and utilities are unique; the allocation need not be"
        evidence: "the next sentence says there may be multiple associated allocations"
      - choice: "nondegeneracy"
        reading: "positive budgets and supplies, every item valued by some buyer, every buyer values some item"
        evidence: "assumed throughout in the second paragraph of Section 3"
  - label: "Section 3 (multiple equilibria)"
    kind: "result"
    source: "own"
    statement: |
      Furthermore markets may have multiple equilibria in the case of supply-aware buyers.
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings: []
  - label: "Section 4 (unit supplies)"
    kind: "assumption"
    source: "own"
    statement: |
      Throughout this section and the section on approximation results we assume that $s_j=1$ for all
      $j$. This is only for ease of notation, and is without loss of generality as valuations and
      prices can be rescaled to fit the assumption.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      We define the abstraction error as $\Delta V = V - \hat{V}$. We use $\Delta v_i$ to denote
      $v_i - \hat v_i$. [...] $\|\Delta  V\|_{1,\infty} = \max_{i \in [n]} \|\Delta v_i\|_1.$
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      A property $k$ of an arbitrary tuple of valuations, prices, and allocations $ (V, p, X)$ is
      per-buyer LQFS (linear and quantified over a fixed set) if it can be represented as follows: We
      are given some set of allocations $\mathcal X^k$ that we compare to, a quantifier
      $Q \in \{\exists, \forall\}$, weights $\lambda_1^k, \lambda_2^k \geq 0$, and sets of buyers
      $I_i$ for each $i\in [n]$. We then ask that for all $X' \in \mathcal X^k$, $Qi \in [n]$ (i.e.,
      either for all $i$, or there exists $i$), we have
      $u_i(x_{i}) \geq \lambda_1^k \max_{i'\in[n]} u_i(x_{i'}) +  \lambda_2^k \min_{i' \in I_i} u_i(x_{i'}'),$
      where $I_i$ is the set of buyers we wish to compare $i$'s allocation to.
      A property $k$ of $ (V, p, X)$ is global LQFS if, given $w_i^k \geq 0$ for each $i\in [n]$, it
      can be represented as follows
      $\sum_{i\in [n]} w_i^k u_i(x_{i}) \geq \sum_{i\in [n]} w_i^k u_i(x_i') \ \forall X' \in \mathcal{X}^k.$
      In both cases, $\mathcal{X}^k$ is a subset of all supply-feasible allocations, which is allowed
      to depend on $p$ and $X$, but not $V$.
    inherits: ["Section 4 (unit supplies)"]
    depends_on: []
    readings:
      - choice: "the minimum over an empty I_i (used for envy)"
        reading: "zero; the term has weight lambda_2 = 0"
        evidence: "the proof of Theorem 2 takes I_i empty and lambda_2 = 0"
      - choice: "the order of quantifiers for Q = exists"
        reading: "for every X' there is an i, which may depend on X'"
        evidence: "the text puts 'for all X'' first, and the strong Pareto case needs it"
      - choice: "'can be represented'"
        reading: "on all (V, p, X) with X supply-feasible, the property holds if and only if the inequalities do"
        evidence: "X must be supply-feasible for the envy set {X} to be allowed"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      LQFS properties are approximately preserved under abstraction in the following sense:
      Consider some particular per-buyer LQFS property $k$ which is satisfied under
      $(\hat{V},\hat{p},\hat{X})$. Then the property is approximately satisfied for
      $(V,\hat{p},\hat{X})$. In particular, for all $X' \in \mathcal X^k$, we have that $Qi \in [n]$:
      $u_i(\hat x_{i}) \geq \lambda_1^k \max_{i'\in [n]} u_i(\hat x_{i'}) +  \lambda_2^k \min_{i' \in I_i} u_i(x_{i'}') - \max(1, \lambda_1^k +\lambda_2^k) \|\Delta V\|_{1,\infty}.$
      Consider some global LQFS property $k$, quantified over a set of allocations $\mathcal{X}^k$
      which is satisfied under $(\hat{V},\hat{X},\hat{p})$. Then the property is approximately
      satisfied for $(V,\hat{p},\hat{X})$. In particular,
      $\sum_{i\in [n]} w_i^k u_i(\hat x_{i}) \geq \sum_{i\in [n]} w_1^k u_i(x_{i}') - \sum_{i \in [n]}w_i^k \|\Delta v_i\|_{1}, \ \forall X' \in \mathcal{X}^k.$
    inherits: ["Section 4 (unit supplies)"]
    depends_on: ["Definition 3", "Definition 4"]
    readings: []
  - label: "Section 4.2 (MMS and the proportional share)"
    kind: "result"
    source: "own"
    statement: |
      it generalizes the proportional-share notion of divisible assignment to the indivisible
      setting. In proportional-share assignment, each buyer $i$ is required to receive an allocation
      that they like at least as much as the one where they receive a fraction $\frac{1}{n}$ of each
      item. [...] $\textrm{MMS}_i = \max_{x \in X} \min_{i' \in [n]} u_i(x_{i'}).$
    inherits: ["Section 4 (unit supplies)"]
    depends_on: []
    readings:
      - choice: "the claim"
        reading: "with divisible items MMS_i is the value of 1/n of every item"
        evidence: "the proof of Theorem 2: 'proportionality when goods are divisible'"
  - label: "Section 4.2 (Pareto optimality)"
    kind: "result"
    source: "own"
    statement: |
      For a market equilibrium, we are guaranteed that there does not exist any Pareto-improving
      allocation, and thus there is also no strongly-improving allocation.
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "Pareto-improving"
        reading: "supply-feasible, no buyer worse off, some buyer strictly better off"
        evidence: "the text contrasts it with the strong improvement, where every buyer gains"
  - label: "Section 4.2 (Negishi weights)"
    kind: "result"
    source: "cited: negishi1960welfare"
    statement: |
      given a market equilibrium, there exists a set of utility weights $\{\beta_i\}$ specifying the
      utility weight of each buyer such that the market-equilibrium allocation is the allocation that
      maximizes weighted social welfare (in Fisher markets these weights are simply the inverse
      bang-per-bucks).
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "which weights"
        reading: "positive weights beta_i = B_i / u_i(x_i), the inverse of utility per unit of money"
        evidence: "zero weights would make the claim empty; 'inverse bang-per-buck'"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Regret, envy, MMS, proportional share, and strong Pareto improvement are per-buyer LQFS
      properties. Weighted social welfare maximization is a global LQFS property.
    inherits: ["Section 4 (unit supplies)"]
    depends_on: ["Definition 4"]
    readings:
      - choice: "the properties"
        reading: "zero regret; zero envy; u_i(x_i) >= MMS_i; u_i(x_i) >= u_i(1/n, ..., 1/n); no feasible X' that is strictly better for every buyer; X maximizes sum_i beta_i u_i over feasible allocations, for fixed beta >= 0"
        evidence: "the proof writes each one out"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Let $(\hat{p},\hat{X})$ be equilibrium allocations and prices computed under $\hat{V}$. We can
      give the following bounds for each of the properties under the true valuation matrix $V$:
      1. The regret, envy, and MMS gap for each buyer is at most $\| \Delta V \|_{1, \infty}$
      2. Any strong Pareto improvement from $\hat{X}$ is bounded by $\| \Delta V \|_{1, \infty}.$
    inherits: ["Definition 2", "Section 4 (unit supplies)"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings:
      - choice: "budgets"
        reading: "general budgets, as in Section 3; nothing in Section 4 makes them equal"
        evidence: "Section 4 fixes only s_j = 1; the text says that equal budgets make equilibria envy free, but the theorem does not assume it"
      - choice: "strong Pareto improvement"
        reading: "for a Pareto-improving allocation, the gain of the buyer who gains least"
        evidence: "defined in Section 4.2"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Let $\{\beta_i\}$ the Negishi social-welfare weights for the equilibrium under $\hat{V}$. Then
      $\Xhat$ solves the problem of maximizing social welfare for $V$ under weights $\{\beta_i\}$ up
      to an additive error of at most
      $\sum_{i \in [n]}\beta_i \|\Delta v_i\|_{1} \leq \|\beta\|_1\|\Delta V\|_{1,\infty}$.
    inherits: ["Section 4 (unit supplies)"]
    depends_on: ["Theorem 1", "Section 4.2 (Negishi weights)"]
    readings:
      - choice: "'the Negishi weights'"
        reading: "any nonnegative weights for which \\hat X maximizes weighted welfare under \\hat V"
        evidence: "that is what Section 4.2 says the weights are"
  - label: "Section 4 (indivisible goods)"
    kind: "result"
    source: "own"
    statement: |
      Again, we note that while this paper primarily focuses on the divisible Fisher market setting,
      our results in this section all carry over to the indivisible setting as well as to
      quasi-linear Fisher markets.
    inherits: ["Theorem 1", "Theorem 3"]
    depends_on: ["Theorem 1", "Theorem 3"]
    readings:
      - choice: "the indivisible setting"
        reading: "bundles, demands, and comparison allocations are restricted to a fixed set of allowed bundles (0/1 vectors)"
        evidence: "no definition is given"
  - label: "Section 4.3 (equilibria and NSW)"
    kind: "result"
    source: "own"
    statement: |
      In fact, the EG program computes the solution that maximizes NSW, so market equilibria
      themselves are exactly the set set of NSW maximizers.
    inherits: ["Definition 2"]
    depends_on: ["Section 3 (Eisenberg-Gale program)"]
    readings:
      - choice: "budgets"
        reading: "equal"
        evidence: "Section 3: the EG objective is the NSW 'when budgets are 1'"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      The NSW of the optimal EG solution $\Xhat$ under $\Vhat$ upper bounds the NSW of the optimal
      solution $X^*$ to the original EG problem as follows:
      $\text{NSW}(X^*) \leq \prod_{i \in [n]}\bigg(1 +  \frac{\|\Delta v_i\|_1}{\hat u_i(x_i^*)}\bigg) \text{NSW}(\xhat).$
      This assumes $\hat u_i(x^*_i)>0$ for all $i$, i.e., the difference between $V$ and $\Vhat$
      should be such that the original optimal solution still has nonzero value under $\Vhat$.
    inherits: ["Section 4 (unit supplies)"]
    depends_on: ["Section 3 (Eisenberg-Gale program)"]
    readings:
      - choice: "the values in NSW(\\hat x)"
        reading: "both are formalized. By the definition NSW(X) = prod_i u_i(x_i) they are the true values V, and the display is false. The proof uses \\hat V, and then it holds with equal budgets"
        evidence: "the last line of the proof sets NSW(\\hat X) = prod_i \\hat v_i . \\hat x_i"
  - label: "Section 4.3 (Pareto gap example)"
    kind: "result"
    source: "own"
    statement: |
      In the abstracted valuations $\hat V$ the unique market equilibrium has prices
      $\hat p = (0,2,0)$ and allocates item 1 to buyer 1, item 3 to buyer 2, and splits item 2 in half
      among the buyers. But now, in spite of $\|\Delta V\|_{1,\infty}=\epsilon$, we get that we can
      improve social welfare by $\frac{1}{2}-\epsilon$ under a Pareto-improving allocation by
      splitting item 3 instead of item 2.
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "the range of epsilon"
        reading: "0 < epsilon <= 1/2"
        evidence: "the claimed improvement 1/2 - epsilon must be nonnegative"
  - label: "Example 1"
    kind: "result"
    source: "own"
    statement: |
      There are $n\geq 2$ buyers and $nm$ items with supply equal to one, with $m \geq 1$. Each buyer
      $i$ has value $1$ for every item, except items $(i-1)m+1,\ldots,im$, for which they have value
      $1+\epsilon$. Each buyer has budget $m$. Now consider an abstraction $\hat V$ where every buyer
      has value $1$ for every item, this abstraction has $\|\Delta V\|_{1,\infty}= m\epsilon$ [...]
      Under $\hat V$, every market equilibrium has all prices equal to $1$, and any allocation that
      allocates exactly $m$ units of items to every buyer is a corresponding market equilibrium
      allocation. Consider the allocation where buyer $i$ gets all of items $im+1,\ldots (i+1)m$ (with
      buyer $n$ getting the first $m$ items); this is a market equilibrium allocation under $\hat V$
      with all prices set to $1$. But now $i$ envies buyer $i-1$ by $m\epsilon$, and has regret
      $m\epsilon$. Furthermore, by rotating the allocation we can improve every buyer's utility by
      $m\epsilon$, and improve Negishi-weighted social welfare by $\|\beta\|m\epsilon$ (note that the
      Negishi weights must all be the same in this market).
    inherits: ["Definition 2"]
    depends_on: ["Theorem 3", "Theorem 4"]
    readings:
      - choice: "the item set"
        reading: "pairs (block, position), block k holding the items buyer k values at 1 + epsilon"
        evidence: "a relabeling of items (k-1)m+1, ..., km"
  - label: "Section 5 (Frobenius bound)"
    kind: "result"
    source: "own"
    statement: |
      $\|\Delta V\|_{1,\infty} = \max_{i \in [n]} \|\Delta v_i\|_1 \leq \max_{i \in [n]} \sqrt{m}\|\Delta v_i\|_2 \leq \sqrt{m} \|\Delta V\|_{F}.$
    inherits: []
    depends_on: ["Definition 3"]
    readings: []
  - label: "Section 5 (low-rank error)"
    kind: "result"
    source: "cited: well known (Eckart and Young)"
    statement: |
      it is well known that if $\hat{V}$ is the optimal $k$-rank approximation to $V$ then
      $\| \Delta V \|_{F} = (\sum_{i=k}^{\min(n,m)} \sigma^2_i)^{1/2}$ where $\sigma_i$ is the
      $i^{th}$ singular value of the original matrix~$V$
    inherits: []
    depends_on: []
    readings:
      - choice: "the first singular value"
        reading: "sigma_1, the largest"
        evidence: "the upper limit min(n, m) is the number of singular values counted from 1"
  - label: "Remark 1"
    kind: "result"
    source: "own"
    statement: |
      It is known that the equilibrium $(p,X)$ is continuous in $V$. Thus, we can make the allocation
      and prices arbitrarily close by making $\|\Delta V\|$ sufficiently small. However, unlike quantities
      like regret, envy, etc., there is no linear relationship between $\|\Delta V\|$ and how far the
      abstracted price vector and allocation matrix is from the equilibrium under $V$.
    inherits: []
    depends_on: []
    readings:
      - choice: "'the equilibrium (p,X)'"
        reading: "any choice of an Eisenberg-Gale allocation for each positive V; graded on the allocation part"
        evidence: "EG allocations are what the paper computes; the allocation need not be unique, so continuity needs a choice"
  - label: "Section 5.2 (proportional lift)"
    kind: "result"
    source: "own"
    statement: |
      $x'_{ij} = \dfrac{s_{j}}{\sum_{k \in r(j)} s_k} \tilde x_{i r(j)}$ [...]
      $\hat{x}_{ij} = \dfrac{b_i}{\sum_{k \in r(i)} b_k} x'_{r(i)j}.$ Because everything is allocated
      proportionally we have that the supply constraint binds and thus the allocation is a full
      allocation. The proportional lift has the advantage that it is simple to compute and that our
      bounds can be applied directly. The allocations from the proportional RME are equivalent to
      those which would result if we constructed an approximate valuation matrix $\hat{V}$ by [...]
      replacing $v_{ij}$ by $\text{vec}(r(i)) \cdot \text{vec}(r(j)).$
    inherits: ["Definition 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "'equivalent'"
        reading: "the lifted prices and allocation are an equilibrium of (\\hat V, B, s)"
        evidence: "Section 4 requires the lift to produce such a \\hat V, and the bounds need it"
      - choice: "which representative equilibrium"
        reading: "any equilibrium of Definition 2, as printed; the repair uses one without supply caps, which the EG program computes"
        evidence: "Algorithm 1 says only 'compute market equilibrium in the representative market'"
  - label: "Definition 5"
    kind: "definition"
    source: "own"
    statement: |
      $L(X^R)$ is a local lift if for any representative buyer $\tilde i$, we have that
      $\sum_{i \in r(\tilde i)} L_i(X^R) \leq x^R_{\tilde i}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "nonnegativity"
        reading: "bundles are nonnegative"
        evidence: "allocations are in R_+^{n x m}"
  - label: "Example 2"
    kind: "result"
    source: "own"
    statement: |
      say that the solution to the abstraction is to split each of the two abstracted items in half.
      Then, the proportional lift is for buyers $2$ and $3$ to receive $\frac{1}{4}$ of each of the
      three original items.
    inherits: []
    depends_on: ["Definition 5"]
    readings: []
  - label: "Section 5.2 (RRME and local equilibria)"
    kind: "result"
    source: "own"
    statement: |
      The buyers in the local market are individuals in $r(\tilde i)$, their budgets are their
      original budgets, and supplies are $\tilde{x}^R_{\tilde i}$. The lift $L(X^R)$ is the solution
      to $\max_{X} \left\{ \sum_{i \in r(\tilde i)} \log (v_i \cdot x_i ) : \sum_{i \in r(\tilde i)}{x_i} \leq \tilde{x}^{R}_{\tilde i}\right\} .$
      This lift yields a market equilibrium in the local market.
    inherits: ["Definition 2"]
    depends_on: ["Section 3 (Eisenberg-Gale program)"]
    readings: []
  - label: "Section 5.2 (RRME and NSW)"
    kind: "result"
    source: "own"
    statement: |
      From the way the lift is constructed it is obvious that a local lift maximizes Nash social
      welfare among all local lifts if and only if it is an RRME.
    inherits: []
    depends_on: ["Definition 5"]
    readings:
      - choice: "RRME"
        reading: "an equilibrium of each local market with the original budgets, as in Theorem 6; for the solution of the printed program, which has no budgets, the claim is true but Theorem 6 is false"
        evidence: "the sentence after the program calls the lift a market equilibrium in the local market, and the proof of Theorem 6 uses that"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      Let $(p,X)$ be a solution obtained from proportional allocation from solving a representative
      market instance. Let $(p,X^R)$ be the solution obtained by applying RRME to $(p,X)$. The RRME
      solution leads to weakly lower Pareto gap, regret, and MMS gap, as well as weakly higher NSW.
    inherits: ["Definition 2", "Definition 5"]
    depends_on: ["Section 5.2 (RRME and local equilibria)"]
    readings:
      - choice: "RRME"
        reading: "an equilibrium of each local market with the original budgets"
        evidence: "the proof: 'X^R is a market equilibrium in the recursive market', and a buyer gets 'the budget-proportional allocation in any market equilibrium'"
      - choice: "Pareto gap"
        reading: "the largest gain in total utility over supply-feasible allocations that leave no buyer worse off"
        evidence: "the proof defines it as the value of this linear program"
  - label: "Example 3"
    kind: "result"
    source: "own"
    statement: |
      Consider a 5-buyer-4-item instance with valuations
      $v_1=v_2=[1.5,1.5,0,0], v_3=[0,0,1+\eps,1-\eps], v_4=[0,0,1-\eps,1+\eps], v_5=[1.5,1.5,1+\eps,1-\eps]$,
      and budgets and supplies equal to $1$. Now consider the abstraction where buyers $1,2,5$ are
      clustered to a representative buyer with valuation $v_{\tilde 1}=[1.5,1.5,0,0]$ and budget $3$,
      and buyers $3,4$ are clustered to a representative buyer with valuation
      $v_{\tilde 2}=[0,0,1.5,1.5]$ and budget $2$. The representative market equilibrium with equal
      rates is to assign representative buyer $\tilde 1$ all of items $1$ and $2$, each with price
      $1.5$ and assign representative buyer $\tilde 2$ all of $3$ and $4$ at price $1$ each. This
      assignment leads to no envy when we perform the budget-proportional allocation. However, if we
      apply RME to representative buyer $\tilde 2$ then buyers $3$ and $4$ get assigned all of items
      $3$ and $4$, respectively. Now buyer $5$ envies buyer $3$, as they could get $\eps$ more utility.
    inherits: ["Definition 2"]
    depends_on: ["Section 5.2 (RRME and local equilibria)"]
    readings:
      - choice: "the range of epsilon"
        reading: "0 < epsilon <= 1"
        evidence: "values are nonnegative"
  - label: "Appendix A.1 (linear properties)"
    kind: "result"
    source: "own"
    statement: |
      \citet{balkanski2014simultaneous} defined \emph{linear properties} as properties of allocations that can be represented as an index set $G$ of
      finitely-many linear constraints: $\sum_{i,j} A^k_{ij} u_i(x_j) \geq c^k \quad \forall k \in G$
      such that $\sum_{ij}A^k_{ij} \leq 1$ for all $k\in G$. [...] Thus we can use this general bound
      on linear properties to show that envy and equitability, as well as any other linear property,
      is preserved up to an additive error $\| \Delta V \|_{1,\infty}$.
    inherits: ["Section 4 (unit supplies)"]
    depends_on: ["Definition 3"]
    readings:
      - choice: "the sign of A"
        reading: "any sign"
        evidence: "no envy, which the text includes, needs entries 1 and -1"
  - label: "Appendix A.4 (norms and diameters)"
    kind: "result"
    source: "own"
    statement: |
      we upper bound the price vector $p$ by the sum of budgets $\|B\|_1$, and each allocation vector
      $x_i$ by the supply of each item. This does not change the set of equilibria [...] The norm $L$
      of $K$ is $\sqrt{n}$ [...] The value of $D_x$ is $n\|s\|_2^2$, the maximum is achieved by
      setting $x_{ij}=s_j$ for all $i,j$. The value of $D_p$ is $\sum_{j\in [m]}(\|B\|_1/s_j)^2$, the
      maximum is achieved by setting each price at its upper bound.
    inherits: ["Definition 2"]
    depends_on: []
    readings:
      - choice: "D_x and D_p"
        reading: "the maximum of the squared l2 norm"
        evidence: "the text says 'the l2 norm', but both values are squared norms"
  - label: "Appendix A.4 (gradient bound)"
    kind: "result"
    source: "own"
    statement: |
      agents are always guaranteed to receive their MMS value in equilibrium, and thus we can add the
      additional constraint $v_i\cdot x_i \geq \textrm{MMS}_i$ to the feasible set of each agent,
      thereby bounding the gradient difference $L_f$ by
      $\max_{i\in [n], j \in [m]} \frac{v_{ij}B_i}{\textrm{MMS}_i}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "L_f"
        reading: "a Lipschitz constant of the gradient of f(X) = -sum_i B_i log(v_i . x_i)"
        evidence: "Section 6.1 defines it by |grad f(x) - grad f(x')| <= L_f |x - x'|"
  - label: "Appendix A.4 (convergence rate)"
    kind: "result"
    source: "own"
    statement: |
      $\max_{p \in P} \mathcal L (\bar x, p) - \min_{x\in \cal X}\mathcal L (x, \bar p) \leq O\bigg(\frac{(\sqrt{n} + \max_{i,j} \frac{v_{ij}B_i}{\textrm{MMS}_i})n\|s\|_2^2 + \sqrt{n} \sum_{j\in [m]}(\|B\|_1/s_j)^2}{T}\bigg).$
    inherits: []
    depends_on: ["Appendix A.4 (norms and diameters)", "Appendix A.4 (gradient bound)"]
    readings: []
  - label: "Results 2 and 3 (convergence, informal)"
    kind: "result"
    source: "own"
    statement: |
      Under mild assumptions the PD algorithm reduces the saddle-point residual of the EG problem at a
      rate of $O\left(\frac{n^{7/2}m^2}{T}\right)$. [...] Under mild assumptions the representative
      buyer/item abstraction with proportional lift has a worst case convergence rate that is
      $O(\frac{\hat{n}^{7/2} \hat{m}^2}{n^{7/2} m^2})$ of the convergence rate of the full problem.
    inherits: []
    depends_on: ["Appendix A.4 (convergence rate)"]
    readings: []
  - label: "Theorem 7"
    kind: "result"
    source: "own"
    statement: |
      Envy, regret, MMS, proportional share, and strong Pareto improvement are LQFS properties under
      QL utilities, and are thus bounded by $\|\Delta V\|_{1,\infty}$. Weighted social welfare is LQFS
      and is thus bounded by $\|\hat w \|_1\|\Delta V\|_{1,\infty}$ for weights $\hat w$.
    inherits: ["Theorem 1", "Theorem 3", "Section 4 (unit supplies)"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings:
      - choice: "the utility"
        reading: "u_i(x_i, p) = v_i . x_i + (B_i - x_i . p), so the leftover money is delta_i = B_i - p . x_i"
        evidence: "Section 3.1; a QL demand spends or keeps the whole budget"
      - choice: "'thus bounded'"
        reading: "at a QL equilibrium under \\hat V, as in Theorems 3 and 4"
        evidence: "'The proof is identical to the non-QL case'"
      - choice: "supply caps in the quasi-linear market"
        reading: "regret is measured over bundles y <= s; an equilibrium for the uncapped demand printed in the appendix is also one for the capped demand, so the bounds cover it"
        evidence: "Section 4.2: 'we measure regret with respect to the supply constraints'"
symbols:
  - name: "||.||_{1,infty}"
    meaning: "the largest l1 norm of a row (buyer), not of a column"
  - name: "NSW"
    meaning: "prod_i u_i(x_i) with the true values, except in the proof of Theorem 5, where NSW(\\hat X) uses \\hat V"
  - name: "r(.)"
    meaning: "both the representative of a buyer or item and the set of buyers or items it represents"
```

## Findings

### 1. Theorem 5: which values, and equal budgets (major)

The paper defines `NSW(X) = prod_i u_i(x_i)`, with `u_i` the true utility, and claims
`NSW(X*) <= prod_i (1 + |dv_i|_1 / û_i(x*_i)) NSW(X̂)`. The last line of the proof replaces
`prod_i v̂_i . x̂_i` by `NSW(X̂)`, which is the Nash welfare under `V̂`.

*True values.* Take `V = I`, `V̂ = [[1/2, 1], [1, 1/2]]`, and unit budgets and supplies. The
Eisenberg-Gale solutions are `X* = I` and `X̂` with the items swapped, so `NSW(X*) = 1` and
`NSW(X̂) = 0`, while `û_i(x*_i) = 1/2 > 0` as the theorem assumes
(`nsw_true_values_counterexample`). With equal budgets, a second factor
`prod_i (1 + |dv_i|_1 / u_i(x̂_i))` repairs the bound when `u_i(x̂_i) > 0` (`nsw_le_true`).

*Budgets.* The step `prod_i û_i(x*_i) <= prod_i û_i(x̂_i)` uses that `X̂` maximizes the unweighted
product, which the Eisenberg-Gale program does only for equal budgets. Take `V = I`, `V̂` all ones,
and budgets 15 and 1: the right side is `4 * (15/8)(1/8) = 15/16 < 1`
(`nsw_unequal_budgets_counterexample`). With equal budgets the bound holds in the proof's reading
(`nsw_le_approx`); in general it holds for `prod_i u_i^{B_i}` (`nsw_le_approx_budget`).

The severity is major because the theorem is one of the five main results of Section 4, and as stated
it promises a guarantee for the true welfare of the computed allocation that does not exist.

### 2. Theorems 3 and 7: envy, MMS, and the proportional share need equal budgets (moderate)

Section 4 fixes the supplies at one but not the budgets. Envy-freeness and the maximin share property
hold at an equilibrium when budgets are equal, and the proof uses both. One item worth 6 to two buyers
with budgets 2 and 1, at price 3, gives buyer 2 one third of the item: envy and the MMS gap are
positive in the linear and in the quasi-linear market, and `V = V̂` (`envy_mms_unequal_budgets`).
The same buyer is below the value of half the item, so the proportional share bound that Theorem 7
adds fails too.
Regret and strong Pareto improvements are bounded for all budgets (`metric_bounds`). The claim that
these results carry over to indivisible goods has the same gap.

### 3. Equilibria of Definition 2 (moderate)

Definition 1 caps demand at the supply. A buyer who holds all they want at price zero may then hold a
worthless share of an item somebody else wants. With `V = I`, unit budgets and supplies, prices
`(0, 2)`, and `X = [[1, 1/2], [0, 1/2]]`, all conditions of Definition 2 hold, and `X' = I` is a Pareto
improvement. So three statements fail as printed:

- Section 4.2: no Pareto-improving allocation exists (`equilibrium_not_pareto`). The second half of
  that sentence, that no strongly improving allocation exists, is true
  (`IsEquilibriumOn.exists_util_le`), and Theorem 3 uses only that half.
- Section 4.2: the allocation maximizes welfare for some weights, the inverse bang-per-bucks
  (`equilibrium_no_negishi_weights`, for all positive weights). Theorem 4 assumes such weights.
- Section 4.3: equilibria are exactly the maximizers of Nash welfare (`equilibrium_not_nsw_max`).

For equilibria without supply caps all three hold (`IsWalrasian.value_eq_of_le`,
`walrasian_negishi`, `exists_isWalrasian_iff_prod_max`, the last with equal budgets).

### 4. The proportional lift (moderate)

Section 4 asks that the lifted pair be an equilibrium for some `V̂`, and Section 5.2 says that it is one
for `v̂_ij = ṽ_{r(i) r(j)}`, so that "our bounds can be applied directly". Merge two buyers with values
`(2, 1)` and unit budgets. Prices `(1, 1)` with the whole supply are an equilibrium of Definition 2 for
the representative buyer, whose demand is capped by the supply. After the lift each buyer holds half
of each item and would rather buy all of item 1: regret is 1/2 with `V̂ = V`
(`lift_counterexample`). If the representative equilibrium has no supply caps, the claim is true
(`lift_isWalrasian`, `lift_bounds`). The algorithm says only "compute market equilibrium in the
representative market".

### 5. The Lipschitz constant (moderate)

The gradient of `f(X) = -sum_i B_i log(v_i . x_i)` has entries `-B_i v_ij / (v_i . x_i)`. On
`v_i . x_i >= MMS_i` these entries are at most `B_i v_ij / MMS_i` in size, which is the printed `L_f`. But
`L_f` must bound the change of the gradient per unit of distance. With one item, two buyers, and unit
values and budgets, the printed value is 2, and between `x_1 = 1/2` and `x_1 = 3/4` the gradient changes
by 2/3 over a distance of 1/4 (`gradient_counterexample`). `max_i B_i |v_i|_2^2 / MMS_i^2` works
(`gradient_lipschitz`). The premise that buyers "are always guaranteed to receive their MMS value in
equilibrium" also needs equal budgets (finding 2). The simplified rate comes from the claim that the price
term, of order `n^{5/2} m`, usually dominates. In the worst case it does not: with unit budgets and
supplies, and buyers who each value one item, the corrected constant is `n^2`, and `L_f D_x = n^3 m`.
This is an argument by hand about the bound; it does not show that the method is slower.

Two more slips in this part are not graded separately. Result 2 calls `n^{7/2} m^2 / T` the rate of the
saddle-point residual, but the appendix derives `n^{7/2} m^2` as a running time, with a residual of
order `n^{5/2} m / T` and `nm` work per iteration. The averages `x̄` and `p̄` are printed without the factor
`1/T`.

### 6. RRME, budgets, and Nash welfare (minor for the program, moderate for the equivalence)

The local market has the original budgets, but the program printed for it,
`max sum log(v_i . x_i)`, does not. With one item and budgets 2 and 1 its solution is `(1/2, 1/2)`, which
is no equilibrium allocation at any price, and buyer 1 gets less than under the proportional lift
(`rrme_program_counterexample`). With budget weights, or equal budgets within clusters, the program
yields a local equilibrium (`exists_isWalrasian_of_program`, `isEGOptimal_const_iff`).

The claims about RRME cannot all hold under one reading when budgets differ. As an equilibrium of the
local markets, RRME satisfies Theorem 6 but not "maximizes Nash social welfare among all local lifts if
and only if it is an RRME" (`rrme_not_nsw_max`: 2/9 against 1/4). As the solution of the printed
program it satisfies the second but not the first. We take the first reading, which the proof of
Theorem 6 uses.

The equivalence has a second problem, the one of finding 3: with supply-aware demand in the local
market it fails for equal budgets too (`rrme_supplyAware_not_nsw_max`). It holds for budget-weighted
Nash welfare and local equilibria without supply caps, when every buyer values something their
representative received and representatives receive only items that some member values
(`isMax_budgetNsw_iff_rrme`). The program result above needs the second of these conditions.

### 7. Linear properties (minor)

Appendix A.1 bounds `sum A_ij dv_i . x_j` by its largest term because the coefficients sum to at most
one. That needs nonnegative coefficients. Equitability, `u_1(x_1) - u_2(x_2) >= 0`, moves by `2e` when
the error is `e` (`equitability_counterexample`). In general the error is `sum |A_ij|` times the norm
(`linear_property_bound`). Envy is fine by Theorem 1, not by this argument. The first display of the
appendix also ends in an inequality that the argument does not use.

### 8. The Pareto gap example (minor)

The approximate market has a second equilibrium, with prices `(1, 1/(1+e), e/(1+e))` and items 2 and 3
to buyer 2. The printed one exists only because demand is supply-aware. The welfare gain at the
printed equilibrium is `1/2 - e/2` (`paretoGap_example`). The point of the example stands: the gain does
not vanish with `e`. At the second equilibrium, which the Eisenberg-Gale program computes, the example
no longer shows a gap (checked by hand only).

### 9. Remark 1: continuity (minor)

The remark says that "the equilibrium `(p, X)` is continuous in `V`", so that the allocation can be made
arbitrarily close. With two buyers, two items, and unit budgets and supplies, the values
`[[1+d, 1], [1, 1+d]]` give buyer `i` item `i` for every `d > 0`, and `[[1, 1+d], [1+d, 1]]` give the swap,
each as the only Eisenberg-Gale allocation. Both matrices tend to the matrix of ones, so no choice of
allocations is continuous there (`allocation_not_continuous`). In this example prices and utilities do
not jump. What remains true, by the maximum theorem and by hand only: allocations computed for `V̂` near
`V` are close to some equilibrium allocation of `V`, so the remark holds where that allocation is unique.
We could not obtain the cited paper (Megiddo and Vazirani, 2007), so we do not say whether it makes the
claim, and continuity of prices is not formalized.
The bounds of Section 4 do not use the remark.

### 10. Nits

- Theorem 1 prints `w_1^k` for `w_i^k` on the right of the global bound
  (`global_printed_weight_counterexample`).
- In the proof of Theorem 1 the minimizing buyer `i''` must be chosen for `û_i`, not `u_i`.
- In Section 5 the sum of squared singular values should start at `k + 1`
  (`lowRank_printed_index_counterexample`).
- The quasi-linear program of the appendix omits `delta_i >= 0`. With one buyer, value 2, budget 1, and
  one unit, `delta = -1` then beats every nonnegative choice (by hand; the program is not in the
  outline).
- Appendix A.4 calls `D_x` and `D_p` maxima of the `l2` norm; the values given are for its square.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 3 (Eisenberg-Gale program) | positive budgets and supplies, every buyer values some item, every item is valued | existence, positive utilities, price formula | stated in Section 3 |
| Theorem 2 (regret), Theorem 3, Theorem 7 | `B_i >= 0` | the zero bundle must be affordable | stated in Section 3 |
| Theorems 3 and 7 (envy, MMS), Theorem 7 (proportional share) | equal budgets | finding 2 | omitted by the paper (finding) |
| Theorem 4 | `beta >= 0`, and `X̂` maximizes weighted welfare under `V̂` | the meaning of "Negishi weights" | implied by the setting |
| Theorem 5 | equal budgets, `u_i(x̂_i) > 0` | finding 1 | omitted by the paper (finding) |
| Sections 4.2 and 4.3 | no supply caps in the demand | finding 3 | omitted by the paper (finding) |
| Section 4.3 (Pareto gap example) | `0 < e <= 1/2` | the second equilibrium | implied (the printed gain is nonnegative) |
| Example 1 | `e >= 0`, a rotation without fixed points | the paper's rotation by one block, `n >= 2` | implied by the setting |
| Section 5.2 (lift) | positive budgets and supplies, no empty clusters | the shares divide by cluster totals | implied by the setting |
| Section 5.2 (lift) | no supply caps in the representative demand | finding 4 | omitted by the paper (finding) |
| Theorem 6 | nonnegative values, positive budgets, `sum_k x^R_k <= s` | the Pareto gap is a supremum over feasible allocations | implied by the setting |
| Section 5.2 (RRME and NSW) | budget weights, and no supply caps in the local demand | finding 6 | omitted by the paper (finding) |
| Theorem 7 (regret) | the comparison bundles satisfy `y <= s` | without the cap the bound fails: one buyer, one item, `v̂ = p = 0.1`, `v = 0.2`, budget 1 has error 0.1 and could gain 0.9 by buying ten units | stated in Section 4.2 for regret; the quasi-linear demand of the appendix has no cap |
| Section 5.2 (RRME and NSW) | every buyer values something their representative got, and representatives get only items that some member values | positive utilities; a full allocation | regularity |
| Example 3 | `0 < e <= 1` | nonnegative values | implied by the setting |
| Appendix A.4 (gradient) | utilities at least `mu_i > 0` | the gradient is unbounded near zero | stated in the appendix |

## What is formalized

All definitions, Theorems 1 to 7, Examples 1 to 3, and the precise claims made in the text of Sections 3
to 5 and the appendix. General facts about Fisher markets are in
`ExperimentLib/Economics/Market/Fisher.lean`; the paper's results are in
`ExperimentLib/Papers/KroerEtAl/`, and `Paper.lean` gives the declaration, verdict, and severity of each.
Choices worth knowing:

- Utilities are `v_i . x_i + q (B_i - p . x_i)`, with `q = 0` for the linear and `q = 1` for the
  quasi-linear market, so Theorems 1, 2, 3, 4, and 7 share proofs.
- `IsEquilibrium` is Definition 2; `IsWalrasian` drops the supply cap; `IsEGOptimal` is a solution of the
  Eisenberg-Gale program. Its maximum is over allocations with positive utilities, because Lean sets
  `log 0 = 0`.
- Regret and the maximin share are suprema over the budget set and over feasible allocations, not
  assumed to be attained.
- The indivisible setting restricts bundles to an arbitrary set. Only the bounds of Theorem 3 are
  proved there, so that label is a partial proof.

## What is not formalized, and why

- Appendix A.4 (convergence rate): a precise claim, counted as not formalized. It would follow from a
  convergence theorem for a primal-dual method with an explicit gradient step, which PaperLib has only
  in part (below), and the printed rate uses the wrong Lipschitz constant.
- Results 2 and 3: informal, "under mild assumptions".
- Remark 1: only the allocation part is refuted. Continuity of prices, which it also claims, and "no
  linear relationship", which is not precise, are not formalized.
- Section 4 (unit supplies): a normalization.
- Result 1 (an informal summary of Section 4), Question 1, and the experiments of Section 6 make no
  further mathematical claim.

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-27-kroer-fisher.txt` and
`2026-12-27-kroer-numeric.txt`.

- Linear Fisher markets and the Eisenberg-Gale program: **partial**. cslib-frontier
  `GameTheory/Market/EisenbergGale.lean` (`isEquilibrium_iff_isMaxOn_eisenbergGaleObjective`,
  `buyerUtility_eq_of_isEquilibrium`, `price_eq_of_isEquilibrium`) and `Welfare.lean`
  (`IsEquilibrium.isParetoOptimal`, `envyFree_of_budget_eq`) treat equilibria without supply caps. They
  do not have the supply-aware demand of Definitions 1 and 2 or leftover money. This repository
  searches cslib-frontier but does not import it, so the facts needed are proved again, by a shorter
  route (`IsEGOptimal.sum_ratio_le`).
- Negishi weights: **partial**. cslib-frontier `GameTheory/Market/Negishi.lean`, for general concave
  utilities. The linear case is one line from `sum_ratio_le`.
- Maximin share, envy-freeness: **partial**. The PaperLib fair division files and the maximin share file
  of cslib-frontier are for indivisible items.
- Quasi-linear markets: **partial**. This repository's `IsFPPE`, `buyer_satisfaction`, and
  `egObjective_le` (`ExperimentLib/Economics/Market/`) describe a quasi-linear equilibrium through pacing
  multipliers, with supplies folded into the values, and have no perturbation bounds.
- Best low-rank approximation: **present**. TauCeti `Matrix.isLeast_rankApproximation_frobenius_sq`
  (`TauCeti/Analysis/Matrix/EckartYoung.lean`), used for Section 5.
- Primal-dual convergence: **partial**. PaperLib `ergodic_saddleGap_le`
  (`Optimization/FirstOrder/ExtrapolatedChambollePock.lean`) gives the `O(1/N)` gap when both functions
  enter through proximal steps. The paper's method takes an explicit gradient step for `f`;
  `Optimization/FirstOrder/ProximalSplitting/CondatVu.lean` has that step (`condatVuStep`) and proves
  convergence (`tendsto_condatVuIter_of_finiteDimensional`) and decay of the residual, but not the
  `O(1/N)` bound on the saddle gap of the averages.

## Statement grades

```yaml
- alias: def_1
  label: Definition 1
  grade: matched
  back_translation: |
    Definition. Given values v, budgets B, supplies s, prices p and buyer i, the demand is the set
    of bundles y with 0 ≤ y ≤ s and p.y ≤ B_i that maximize v_i.y over all such bundles.
- alias: def_2
  label: Definition 2
  grade: matched
  back_translation: |
    Definition. (p, x) is a market equilibrium if p ≥ 0, each x_i lies in buyer i's demand (the best
    bundle for v_i.y among 0 ≤ y ≤ s with p.y ≤ B_i), and sum_i x_ij = s_j for every item j,
    including items with price zero.
- alias: sec_3_eg_exists
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    Let there be at least one buyer, v ≥ 0, B > 0, s > 0, and each buyer value some item positively.
    Then there is x with x ≥ 0, sum_i x_ij ≤ s_j, v_i.x_i > 0 for all i, that maximizes sum_i B_i
    log(v_i.y_i) over all supply-feasible y with all v_i.y_i > 0. Grading note: positive supplies,
    positive budgets and a nonempty buyer set are side conditions of the setting.
- alias: sec_3_eg_isWalrasian
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    Let there be at least one buyer, x solve the Eisenberg-Gale program (feasible, positive
    utilities, maximal sum_i B_i log u_i), v ≥ 0, B > 0, s ≥ 0, and every item be valued by some
    buyer or have zero supply. Set p_j = max_i B_i v_ij / (v_i.x_i). Then p ≥ 0, x ≥ 0, p.x_i ≤ B_i,
    x_i maximizes v_i.z over all z ≥ 0 with p.z ≤ B_i (no supply cap), and every item is fully
    allocated.
- alias: sec_3_walrasian_isEquilibrium
  label: Section 3 (Eisenberg-Gale program)
  grade: side result
  back_translation: |
    If (p, x) is an equilibrium without supply caps (p ≥ 0, x ≥ 0, x_i affordable and best among all
    affordable nonnegative bundles, full allocation), then it is an equilibrium with supply-aware
    demand. Grading note: a step that turns the previous alias into an equilibrium of Definition 2.
- alias: sec_3_walrasian_isEGOptimal
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    If v ≥ 0, B > 0, each buyer values some item, and (p, x) is an equilibrium without supply caps,
    then x solves the Eisenberg-Gale program.
- alias: sec_3_bang_per_buck
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    Let (p, x) be an equilibrium without supply caps, v ≥ 0, B > 0, each buyer value some item and
    each item be valued by some buyer. If x_ij > 0 and x_ik > 0 then v_ij / p_j = v_ik / p_k.
- alias: sec_3_utilities_unique
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    If x and x' both solve the Eisenberg-Gale program, v ≥ 0 and B > 0, then v_i.x_i = v_i.x'_i for
    every buyer i.
- alias: sec_3_prices_unique
  label: Section 3 (Eisenberg-Gale program)
  grade: regularity
  back_translation: |
    If (p, x) and (p', x') are equilibria without supply caps of the same market with v ≥ 0, B > 0,
    s > 0 and each buyer valuing some item, then p = p'.
- alias: sec_3_multiple
  label: Section 3 (multiple equilibria)
  grade: matched
  back_translation: |
    There is a market with two buyers and two items, unit budgets and supplies, and two equilibria
    with supply-aware demand, (p, x) and (p', x'), with p != p' and v_i.x_i != v_i.x'_i for some
    buyer i.
- alias: def_3
  label: Definition 3
  grade: matched
  back_translation: |
    Definition (at least one buyer). The error is max_i sum_j |v_ij - v'_ij|.
- alias: def_4_perBuyer
  label: Definition 4
  grade: matched
  back_translation: |
    Definition (unit supplies, at least one buyer, budgets B, money weight q). Let u_i(y) = v_i.y +
    q (B_i - p.y). A property P(v, p, x) is per-buyer LQFS if there are a comparison set X(p, x) of
    allocations not depending on v (containing only supply-feasible allocations when x is
    supply-feasible), a quantifier Q in {for all, exists}, weights lambda1, lambda2 ≥ 0 and groups
    I_i such that, for every v, p and supply-feasible x, P holds iff for every x' in X(p, x), Q
    buyers i satisfy u_i(x_i) ≥ lambda1 max_k u_i(x_k) + lambda2 min_{k in I_i} u_i(x'_k), with the
    minimum over an empty group read as 0. Grading note: q = 0 is the paper's main text and q = 1
    its quasi-linear appendix; the representation is required for every real v, and only at
    supply-feasible x.
- alias: def_4_global
  label: Definition 4
  grade: matched
  back_translation: |
    Definition. With u_i as above, P(v, p, x) is global LQFS if there are weights w ≥ 0 and a
    comparison set X(p, x), not depending on v and supply-feasible when x is, such that for every v,
    p and supply-feasible x, P holds iff sum_i w_i u_i(x_i) ≥ sum_i w_i u_i(x'_i) for all x' in X(p,
    x).
- alias: thm_1_perBuyer
  label: Theorem 1
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer, any B, p, q, v, v'. Let k be per-buyer LQFS data (comparison
    set, quantifier, lambda1, lambda2, groups), x supply-feasible and every x' in X(p, x)
    supply-feasible. If the inequalities hold with utilities under v' and zero slack, then they hold
    with utilities under v with slack max(1, lambda1 + lambda2) max_i sum_j |v_ij - v'_ij|.
- alias: thm_1_global
  label: Theorem 1
  grade: repair
  back_translation: |
    Same setting. If sum_i w_i u'_i(x_i) ≥ sum_i w_i u'_i(x'_i) for every x' in X(p, x), with u' the
    utility under v', then sum_i w_i u_i(x'_i) - sum_i w_i ||v_i - v'_i||_1 ≤ sum_i w_i u_i(x_i) for
    every such x'. Grading note: the printed weight w_1 on the right side is replaced by w_i.
- alias: thm_1_counterexample
  label: Theorem 1
  grade: counterexample
  back_translation: |
    There are two buyers and one item, weights w ≥ 0, and feasible x, x' with sum_i w_i v_i.x'_i ≤
    sum_i w_i v_i.x_i, for which sum_i w_1 v_i.x'_i - sum_i w_i ||v_i - v_i||_1 ≤ sum_i w_i v_i.x_i
    is false (w_1 is the first buyer's weight).
- alias: sec_4_2_mms
  label: Section 4.2 (MMS and the proportional share)
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer, v ≥ 0, linear utilities. For each buyer i, the supremum over
    supply-feasible y of min_k v_i.y_k equals v_i.(1/n, ..., 1/n), n the number of buyers.
- alias: sec_4_2_pareto
  label: Section 4.2 (Pareto optimality)
  grade: repair
  back_translation: |
    Let (p, x) be an equilibrium without supply caps, v ≥ 0, B > 0, each buyer valuing some item. If
    y is supply-feasible and v_i.y_i ≥ v_i.x_i for all i, then v_i.y_i = v_i.x_i for all i. Grading
    note: restricted to equilibria without supply caps, as finding 3 states.
- alias: sec_4_2_strong
  label: Section 4.2 (Pareto optimality)
  grade: matched
  back_translation: |
    Let at least one buyer, (p, x) be a supply-aware equilibrium with bundles in a set D and
    leftover money worth q (D all bundles and q = 0 is Definition 2). For every supply-feasible y
    with all y_i in D, some buyer i has u_i(y_i) ≤ u_i(x_i). Grading note: the "no strongly
    improving allocation" half of the sentence, for Definition 2 as printed.
- alias: sec_4_2_pareto_counterexample
  label: Section 4.2 (Pareto optimality)
  grade: counterexample
  back_translation: |
    There is a two-buyer, two-item market with unit budgets and supplies, a supply-aware equilibrium
    (p, x), and a feasible y with v_i.y_i ≥ v_i.x_i for all i and strict inequality for some i.
- alias: sec_4_2_negishi
  label: Section 4.2 (Negishi weights)
  grade: repair
  back_translation: |
    Let (p, x) be an equilibrium without supply caps, v ≥ 0, B > 0, each buyer valuing some item.
    Then beta_i = B_i / (v_i.x_i) is positive for all i and x maximizes sum_i beta_i v_i.y_i over
    supply-feasible y.
- alias: sec_4_2_negishi_counterexample
  label: Section 4.2 (Negishi weights)
  grade: counterexample
  back_translation: |
    There is a supply-aware equilibrium (p, x) with unit budgets and supplies such that for no
    positive weights beta does x maximize sum_i beta_i v_i.y_i over supply-feasible y.
- alias: thm_2_regret
  label: Theorem 2
  grade: regularity
  back_translation: |
    Unit supplies, at least one buyer, B ≥ 0, any q. The property "for all i, sup{u_i(z) : 0 ≤ z ≤
    1, p.z ≤ B_i} - u_i(x_i) ≤ 0" is per-buyer LQFS. Grading note: B ≥ 0 is part of the setting. The
    property is "no positive regret", which equals zero regret whenever x_i is affordable; it is the
    inequality the paper's proof instantiates.
- alias: thm_2_envy
  label: Theorem 2
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer. The property "for all i, max_k u_i(x_k) - u_i(x_i) ≤ 0" is
    per-buyer LQFS.
- alias: thm_2_mms
  label: Theorem 2
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer. The property "for all i, sup over supply-feasible y of min_k
    u_i(y_k) ≤ u_i(x_i)" is per-buyer LQFS.
- alias: thm_2_proportional
  label: Theorem 2
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer. The property "for all i, u_i(1/n, ..., 1/n) ≤ u_i(x_i)" is
    per-buyer LQFS.
- alias: thm_2_pareto
  label: Theorem 2
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer. The property "there is no supply-feasible y with u_i(y_i) >
    u_i(x_i) for every i" is per-buyer LQFS.
- alias: thm_2_welfare
  label: Theorem 2
  grade: matched
  back_translation: |
    Unit supplies, beta ≥ 0. The property "for all supply-feasible y, sum_i beta_i u_i(y_i) ≤ sum_i
    beta_i u_i(x_i)" is global LQFS.
- alias: thm_3
  label: Theorem 3
  grade: repair
  back_translation: |
    Unit supplies, at least one buyer, B ≥ 0, and (p, x) a supply-aware equilibrium under v'. Under
    v with linear utilities and e = max_i ||v_i - v'_i||_1: every buyer's regret (over 0 ≤ z ≤ 1,
    p.z ≤ B_i) is at most e; if all budgets are equal, every buyer's envy and MMS gap max(0, MMS_i -
    u_i(x_i)) are at most e; and for every supply-feasible y, min_i (u_i(y_i) - u_i(x_i)) ≤ e.
    Grading note: equal budgets added for envy and MMS, as finding 2 states.
- alias: thm_3_counterexample
  label: Theorem 3
  grade: counterexample
  back_translation: |
    For q = 0 and for q = 1 there is a market with two buyers, one item of unit supply, positive
    budgets and a supply-aware equilibrium (p, x) under v itself (so the error is 0) at which the
    second buyer has positive envy and a positive MMS gap.
- alias: thm_4
  label: Theorem 4
  grade: matched
  back_translation: |
    Unit supplies, at least one buyer, any q. Let beta ≥ 0, x supply-feasible and x maximize sum_i
    beta_i u'_i(y_i) (utilities under v') over supply-feasible y. Then for every supply-feasible y,
    sum_i beta_i u_i(y_i) - sum_i beta_i ||v_i - v'_i||_1 ≤ sum_i beta_i u_i(x_i), and sum_i beta_i
    ||v_i - v'_i||_1 ≤ (sum_i |beta_i|) max_i ||v_i - v'_i||_1.
- alias: thm_4_eg
  label: Theorem 4
  grade: side result
  back_translation: |
    Let x solve the Eisenberg-Gale program for v' ≥ 0 with unit supplies and B ≥ 0, and beta_i = B_i
    / (v'_i.x_i). Then for every supply-feasible y, sum_i beta_i v_i.y_i - sum_i beta_i ||v_i -
    v'_i||_1 ≤ sum_i beta_i v_i.x_i. Grading note: a special case of thm_4.
- alias: sec_4_indivisible
  label: Section 4 (indivisible goods)
  grade: weaker
  back_translation: |
    Unit supplies, at least one buyer, any set D of allowed bundles, any q, and (p, x) a
    supply-aware equilibrium under v' with bundles in D. Under v, with e_i = ||v_i - v'_i||_1:
    u_i(z) ≤ u_i(x_i) + e_i for every allowed affordable z ≤ 1; u_i(x_k) ≤ u_i(x_i) + e_i whenever
    B_k ≤ B_i; if budgets are equal, every supply-feasible y with bundles in D has, for each i, some
    k with u_i(y_k) ≤ u_i(x_i) + e_i; and every such y has some i with u_i(y_i) ≤ u_i(x_i) + e_i.
    Grading note: only the Theorem 3 bounds; Theorems 1, 2, 4 and 5 are not restated for restricted
    bundles.
- alias: sec_4_3_nsw
  label: Section 4.3 (equilibria and NSW)
  grade: repair
  back_translation: |
    Let at least one buyer, all budgets equal to b > 0, v ≥ 0, s > 0, each buyer value some item and
    each item be valued. Then x is the allocation of some equilibrium without supply caps iff x is
    supply-feasible and maximizes prod_i v_i.y_i over supply-feasible y. Grading note: equal budgets
    and no supply caps, as finding 3 states.
- alias: sec_4_3_nsw_counterexample
  label: Section 4.3 (equilibria and NSW)
  grade: counterexample
  back_translation: |
    There is a supply-aware equilibrium (p, x) with unit budgets and supplies and a feasible y with
    prod_i v_i.x_i is less than prod_i v_i.y_i.
- alias: thm_5
  label: Theorem 5
  grade: repair
  back_translation: |
    Unit supplies, budgets all equal to b > 0, x a solution of the Eisenberg-Gale program under v',
    v ≥ 0, xs any supply-feasible allocation with v'_i.xs_i > 0, and v_i.x_i > 0 for all i. With e_i
    = ||v_i - v'_i||_1: prod_i v_i.xs_i ≤ prod_i (1 + e_i / v'_i.xs_i) prod_i (1 + e_i / v_i.x_i)
    prod_i v_i.x_i. Grading note: equal budgets and a second factor, as finding 1 states.
- alias: thm_5_approx
  label: Theorem 5
  grade: repair
  back_translation: |
    Same setting without the assumption on v_i.x_i: prod_i v_i.xs_i ≤ prod_i (1 + e_i / v'_i.xs_i)
    prod_i v'_i.x_i. Grading note: equal budgets, with Nash welfare of x measured under v', as
    finding 1 states.
- alias: thm_5_budget
  label: Theorem 5
  grade: repair
  back_translation: |
    Unit supplies, B ≥ 0, x a solution of the Eisenberg-Gale program under v' (so v'_i.x_i > 0), v ≥
    0, xs supply-feasible with v'_i.xs_i > 0: prod_i (v_i.xs_i)^{B_i} ≤ prod_i (1 + e_i /
    v'_i.xs_i)^{B_i} prod_i (v'_i.x_i)^{B_i}.
- alias: thm_5_counterexample_true
  label: Theorem 5
  grade: counterexample
  back_translation: |
    There are nonnegative v, v' (two buyers, two items, unit budgets and supplies), Eisenberg-Gale
    solutions xs for v and x for v', with v'_i.xs_i > 0, such that prod_i (1 + e_i / v'_i.xs_i)
    prod_i v_i.x_i is less than prod_i v_i.xs_i.
- alias: thm_5_counterexample_budgets
  label: Theorem 5
  grade: counterexample
  back_translation: |
    There are nonnegative v, v', positive budgets (15 and 1), Eisenberg-Gale solutions xs for v and
    x for v' with v'_i.xs_i > 0, such that prod_i (1 + e_i / v'_i.xs_i) prod_i v'_i.x_i is less than
    prod_i v_i.xs_i (unweighted products).
- alias: sec_4_3_paretoGap
  label: Section 4.3 (Pareto gap example)
  grade: repair
  back_translation: |
    For 0 is less than eps ≤ 1/2, with v = [[1, eps, eps], [0, 1, eps]], v' = [[1, eps, 0], [0, 1,
    eps]], unit budgets and supplies: the error is eps; prices (0, 2, 0) with x = [[1, 1/2, 0], [0,
    1/2, 1]] form a supply-aware equilibrium of v'; y = [[1, 0, 1/2], [0, 1, 1/2]] is feasible,
    gives no buyer less under v than x, and raises total utility by 1/2 - eps/2; and prices (1,
    1/(1+eps), eps/(1+eps)) with [[1, 0, 0], [0, 1, 1]] form a second supply-aware equilibrium of
    v'.
- alias: example_1
  label: Example 1
  grade: matched
  back_translation: |
    Finite nonempty sets of buyers and of positions; items are pairs (block, position), m positions
    per block, one block per buyer; supplies 1, budgets m; v_i is 1 + eps on block i and 1 elsewhere
    with eps ≥ 0; v' is all ones; sigma a permutation of buyers with no fixed point. Then: the error
    is m eps; every supply-aware equilibrium of v' has all prices 1; every nonnegative full
    allocation giving each buyer m units is an equilibrium of v' at unit prices, in particular
    giving buyer i block sigma(i); at that allocation each buyer's envy and regret under v (unit
    prices) equal m eps; giving buyer i block i is feasible, raises each utility by exactly m eps
    and weighted welfare by (sum_i beta_i) m eps; and any beta for which the sigma allocation
    maximizes weighted welfare under v' is constant across buyers.
- alias: sec_5_frobenius
  label: Section 5 (Frobenius bound)
  grade: matched
  back_translation: |
    At least one buyer, m items: max_i ||v_i - v'_i||_1 ≤ sqrt(m) max_i ||v_i - v'_i||_2 ≤ sqrt(m)
    ||v - v'||_F.
- alias: sec_5_lowRank
  label: Section 5 (low-rank error)
  grade: repair
  back_translation: |
    Let V, W be real matrices with rank W ≤ k and W at least as close to V in Frobenius norm as
    every matrix of rank ≤ k. Then ||V - W||_F = sqrt(sum of sigma_i(V)^2 over the (k+1)-th through
    m-th singular values, largest first, m the number of columns; those beyond the rank are zero).
    Grading note: the sum starts at k + 1, not k.
- alias: sec_5_lowRank_counterexample
  label: Section 5 (low-rank error)
  grade: counterexample
  back_translation: |
    For a 1 by 1 matrix V = (1) and k = 1, rank V ≤ 1 and the error ||V - V|| is 0, but sqrt of the
    sum of squared singular values from the k-th (that is, the first) on is not 0.
- alias: sec_5_2_full
  label: Section 5.2 (proportional lift)
  grade: regularity
  back_translation: |
    Buyers and items are mapped onto representatives by surjections r and c, B > 0, s > 0, and the
    representative allocation xt satisfies sum_k xt_kl = total supply of item cluster l. The lift
    xhat_ij = B_i / (cluster budget of r(i)) * s_j / (cluster supply of c(j)) * xt_{r(i) c(j)}
    satisfies sum_i xhat_ij = s_j for every j.
- alias: sec_5_2_lift
  label: Section 5.2 (proportional lift)
  grade: repair
  back_translation: |
    With r, c surjective, B > 0, s > 0, let (pt, xt) be an equilibrium without supply caps of the
    representative market (values vt, summed budgets and supplies). Then prices p_j = pt_{c(j)} with
    the lift xhat form an equilibrium without supply caps of (vhat_ij = vt_{r(i) c(j)}, B, s).
    Grading note: no supply caps in the representative demand, as finding 4 states.
- alias: sec_5_2_bounds
  label: Section 5.2 (proportional lift)
  grade: repair
  back_translation: |
    Unit supplies, at least one buyer, r, c surjective, B > 0, (pt, xt) an equilibrium without
    supply caps of the representative market, v any values. At the lifted prices and allocation,
    with e = max_i sum_j |v_ij - vt_{r(i) c(j)}|: regret is at most e for every buyer; with equal
    budgets envy and MMS gap are at most e; and no supply-feasible y gives every buyer a gain above
    e (linear utilities).
- alias: sec_5_2_counterexample
  label: Section 5.2 (proportional lift)
  grade: counterexample
  back_translation: |
    There are a representative market with one buyer cluster of two buyers and two unclustered
    items, values (2, 1), cluster budget 2 and unit supplies, such that unit prices with the
    representative holding everything form a supply-aware equilibrium, while in the lifted market
    with unit budgets and the same values the first buyer has positive regret at unit prices.
- alias: def_5
  label: Definition 5
  grade: matched
  back_translation: |
    Definition. x is a local lift of the representative allocation xR if x ≥ 0 and, for every buyer
    cluster k and item j, the sum of x_ij over buyers i in cluster k is at most xR_kj.
- alias: example_2
  label: Example 2
  grade: matched
  back_translation: |
    Three buyers and three items with unit budgets and supplies, buyers 2 and 3 merged and items 2
    and 3 merged; each representative holds half of each representative item's supply. After the
    supply-share item lift and budget-share split, buyers 2 and 3 each hold 1/4 of every original
    item; and x is a local lift iff x ≥ 0 and for every item j, x_1j ≤ 1/2 and x_2j + x_3j ≤ 1/2.
- alias: sec_5_2_program
  label: Section 5.2 (RRME and local equilibria)
  grade: repair
  back_translation: |
    Let v ≥ 0, B > 0, xR ≥ 0, every buyer cluster nonempty, each item a representative receives
    (xR_kj > 0) valued by some buyer of that cluster, and in every cluster k let the restriction of
    x solve the budget-weighted Eisenberg-Gale program with supplies xR_k. Then in every cluster
    there are prices with which the restriction of x is an equilibrium without supply caps. Grading
    note: budget weights and the condition on what representatives receive, as finding 6 states.
- alias: sec_5_2_program_const
  label: Section 5.2 (RRME and local equilibria)
  grade: side result
  back_translation: |
    For a common budget b > 0, x solves the Eisenberg-Gale program with all budgets b iff it solves
    the program with all budgets 1. Grading note: a step that carries the previous alias to the
    printed program when budgets are equal.
- alias: sec_5_2_program_counterexample
  label: Section 5.2 (RRME and local equilibria)
  grade: counterexample
  back_translation: |
    There are two buyers, one item of unit supply, positive budgets (2 and 1) and x solving the
    unweighted Eisenberg-Gale program such that no prices make x a supply-aware equilibrium for
    those budgets, and the first buyer gets less value than under the budget-proportional split.
- alias: sec_5_2_nsw
  label: Section 5.2 (RRME and NSW)
  grade: repair
  back_translation: |
    Let v ≥ 0, B > 0, xR ≥ 0, clusters nonempty, each buyer value some item their representative
    holds, and each item a representative holds be valued by a member. Then x is a local lift that
    maximizes prod_i (v_i.y_i)^{B_i} over local lifts iff in every cluster x is an equilibrium
    without supply caps of the local market (original budgets, supplies xR_k). Grading note: budget
    weights, no supply caps and the two conditions on values, as finding 6 and the assumption ledger
    state.
- alias: sec_5_2_nsw_counterexample
  label: Section 5.2 (RRME and NSW)
  grade: counterexample
  back_translation: |
    There are two buyers in one cluster, one item, budgets 2 and 1, an RRME x (supply-aware local
    equilibrium) and a local lift y with prod_i v_i.x_i is less than prod_i v_i.y_i.
- alias: sec_5_2_nsw_counterexample_caps
  label: Section 5.2 (RRME and NSW)
  grade: counterexample
  back_translation: |
    There are values, a clustering of buyers, a representative allocation xR, an RRME x with all
    budgets 1 (supply-aware local equilibria) and a local lift y with prod_i v_i.x_i less than
    prod_i v_i.y_i. Grading note: the printed equivalence fails with equal budgets when local demand
    is capped by the supply.
- alias: thm_6
  label: Theorem 6
  grade: matched
  back_translation: |
    At least one buyer, v ≥ 0, B > 0, representative allocation xR ≥ 0 with sum_k xR_kj ≤ s_j, x an
    RRME (in every cluster a supply-aware equilibrium with the original budgets and supplies xR_k),
    and any prices p. Compared with the budget-proportional split of xR, x has weakly smaller regret
    and MMS gap for every buyer, weakly smaller Pareto gap (the supremum of total gain over
    supply-feasible allocations leaving no buyer worse off), and weakly larger prod_i v_i.x_i.
- alias: thm_6_step
  label: Theorem 6
  grade: side result
  back_translation: |
    With B > 0, xR ≥ 0 and x an RRME, every buyer's value of x_i is at least their value of the
    budget-proportional split. Grading note: the key step of the proof.
- alias: example_3
  label: Example 3
  grade: matched
  back_translation: |
    For 0 is less than eps ≤ 1, the five-buyer, four-item market with unit budgets and supplies and
    clusters {1, 2, 5}, {3, 4}: prices (3/2, 3/2, 1, 1) with representative 1 holding items 1, 2 and
    representative 2 items 3, 4 is an equilibrium without supply caps of the representative market;
    the budget-proportional split has no envy at any prices; the allocation giving buyers 1, 2, 5 a
    third of items 1 and 2 each, buyer 3 item 3 and buyer 4 item 4 is an RRME; every equilibrium
    without supply caps of the {3, 4} local market has that allocation; and there buyer 5's envy is
    exactly eps, attained toward buyer 3 (linear utilities).
- alias: remark_1
  label: Remark 1
  grade: counterexample
  back_translation: |
    There is no map X from value matrices (two buyers, two items) to allocations such that X(v) solves the Eisenberg-Gale program with unit budgets and supplies for every entrywise positive v, and X is continuous at the matrix of all ones. Grading note: refutes that allocations arbitrarily close to a given equilibrium allocation under V can be had by taking the perturbation small. It does not refute upper hemicontinuity (nearby equilibria are near some equilibrium under V), and says nothing about prices.
- alias: app_A_1
  label: Appendix A.1 (linear properties)
  grade: repair
  back_translation: |
    Unit supplies, at least one buyer, any coefficients A, x supply-feasible. If sum_{i,k} A_ik
    v'_i.x_k ≥ c then sum_{i,k} A_ik v_i.x_k ≥ c - (sum_{i,k} |A_ik|) max_i ||v_i - v'_i||_1.
    Grading note: the error carries sum |A_ik|, as finding 7 states.
- alias: app_A_1_nonneg
  label: Appendix A.1 (linear properties)
  grade: repair
  back_translation: |
    Same, with A ≥ 0 and sum A_ik ≤ 1: the constraint holds under v up to max_i ||v_i - v'_i||_1.
    Grading note: the printed bound with the nonnegativity that finding 7 says it needs.
- alias: app_A_1_counterexample
  label: Appendix A.1 (linear properties)
  grade: counterexample
  back_translation: |
    For 0 is less than eps ≤ 1 there are nonnegative v, v' (two buyers, two items), a feasible x and
    coefficients A with sum at most 1 such that the error is eps, sum A_ik v'_i.x_k ≥ 0 and sum A_ik
    v_i.x_k = -2 eps.
- alias: app_A_4_constants
  label: Appendix A.4 (norms and diameters)
  grade: matched
  back_translation: |
    At least one buyer and item, B ≥ 0, s > 0. Every supply-aware equilibrium (any v) has p_j ≤
    (sum_i B_i)/s_j and x_ij ≤ s_j; the maximum of sum_i p.x_i over sum x_ij^2 ≤ 1 and sum p_j^2 ≤ 1
    is sqrt(n); the maximum of sum x_ij^2 over 0 ≤ x_ij ≤ s_j is n sum_j s_j^2; and the maximum of
    sum p_j^2 over 0 ≤ p_j ≤ (sum B)/s_j is sum_j ((sum B)/s_j)^2. Grading note: D_x and D_p are
    read as maxima of squared norms; the text calls them maxima of the norm.
- alias: app_A_4_gradient
  label: Appendix A.4 (gradient bound)
  grade: repair
  back_translation: |
    Let mu_i > 0, B ≥ 0, L ≥ 0 with L ≥ B_i ||v_i||_2^2 / mu_i^2 for every i, and x, y allocations
    with v_i.x_i ≥ mu_i and v_i.y_i ≥ mu_i. With G_ij(x) = -B_i v_ij / (v_i.x_i), ||G(x) - G(y)||_2
    ≤ L ||x - y||_2. Grading note: the constant of finding 5, with mu_i in place of MMS_i.
- alias: app_A_4_isGradient
  label: Appendix A.4 (gradient bound)
  grade: side result
  back_translation: |
    At an allocation with all v_i.x_i > 0, the derivative at t = 0 of t -> -sum_i B_i log(v_i.(x_i +
    t d_i)) is sum_{i,j} G_ij(x) d_ij. Grading note: shows that G is the gradient.
- alias: app_A_4_counterexample
  label: Appendix A.4 (gradient bound)
  grade: counterexample
  back_translation: |
    There are two buyers and one item, unit budgets and supply, and x, y with entries in [0, 1] and
    utilities at least MMS_i = 1/2 such that v_ij B_i / MMS_i = 2 for all i, j but ||G(x) - G(y)||_2
    > 2 ||x - y||_2. Grading note: x and y lie in the paper's box domain; y is not supply-feasible
    (3/4 + 1/2 > 1).
- alias: thm_7
  label: Theorem 7
  grade: repair
  back_translation: |
    Unit supplies, at least one buyer, B ≥ 0, any q (q = 1 quasi-linear, u_i(y) = v_i.y + q (B_i -
    p.y)), and (p, x) a supply-aware equilibrium under v'. Under v, with e = max_i ||v_i - v'_i||_1:
    regret over 0 ≤ z ≤ 1, p.z ≤ B_i is at most e; with equal budgets envy and the MMS gap are at
    most e and u_i(1/n, ..., 1/n) ≤ u_i(x_i) + e; no supply-feasible y gives every buyer a gain
    above e. Grading note: equal budgets added for envy, MMS and the proportional share. Regret
    keeps the supply cap, as the outline reading and ledger state; an equilibrium for the uncapped
    quasi-linear demand is also one for the capped demand.
- alias: thm_7_welfare
  label: Theorem 7
  grade: matched
  back_translation: |
    Unit supplies, any q. If beta ≥ 0 and the feasible x maximizes beta-weighted welfare under v',
    then under v it does so up to sum_i beta_i ||v_i - v'_i||_1, which is at most (sum_i |beta_i|)
    max_i ||v_i - v'_i||_1.
- alias: thm_7_regret
  label: Theorem 7
  grade: regularity
  back_translation: |
    For B ≥ 0 and any q (including q = 1), "every buyer has regret at most 0 over supply-capped
    affordable bundles" is per-buyer LQFS. Grading note: B ≥ 0 is part of the setting.
- alias: thm_7_envy
  label: Theorem 7
  grade: matched
  back_translation: |
    For any q, "every buyer has envy at most 0" is per-buyer LQFS.
- alias: thm_7_mms
  label: Theorem 7
  grade: matched
  back_translation: |
    For any q, "every buyer gets at least their maximin share" is per-buyer LQFS.
- alias: thm_7_proportional
  label: Theorem 7
  grade: matched
  back_translation: |
    For any q, "every buyer gets at least the utility of 1/n of every item" is per-buyer LQFS.
- alias: thm_7_pareto
  label: Theorem 7
  grade: matched
  back_translation: |
    For any q, "no supply-feasible allocation makes every buyer strictly better off" is per-buyer
    LQFS.
- alias: thm_7_isGlobal
  label: Theorem 7
  grade: matched
  back_translation: |
    For any q and beta ≥ 0, "x maximizes beta-weighted welfare over supply-feasible allocations" is
    global LQFS.
- alias: thm_7_counterexample
  label: Theorem 7
  grade: counterexample
  back_translation: |
    For q = 0 and q = 1 there is a supply-aware equilibrium under v itself, with positive unequal
    budgets, at which one buyer has positive envy and a positive MMS gap although the error is 0.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    `demand` is the set of bundles that maximize the linear value over `budgetSet`: nonnegative,
    costing at most the budget, and at most the supply of each item. The supply cap is kept as
    printed, and it is what separates these buyers from those of the Eisenberg-Gale program.
- label: "Definition 2"
  sketch: |
    `IsEquilibrium` asks for nonnegative prices, a demanded bundle for every buyer, and allocation of
    the whole supply of every item, including items with price zero. `IsWalrasian` is the same
    without the supply cap, and `IsWalrasian.isEquilibrium` shows that it implies Definition 2.
- label: "Section 3 (Eisenberg-Gale program)"
  sketch: |
    Existence maximizes the product of `u_i^{B_i}` over the compact set of feasible allocations.
    A segment toward any feasible `y` gives the variational inequality
    `sum B_i u_i(y_i)/u_i(x_i) <= sum B_i` (`IsEGOptimal.sum_ratio_le`). Testing it on the allocation
    that gives each item to a highest bidder shows that the prices `p_j = max_i B_i v_ij/u_i` support
    the solution (`IsEGOptimal.isWalrasian`), and applying it both ways gives unique utilities.
    Conversely `IsWalrasian.bid_le` bounds every bid by the price, so an equilibrium without supply
    caps solves the program, spends equally per unit of value on the items held, and has unique prices.
- label: "Section 3 (multiple equilibria)"
  sketch: |
    Two buyers each value one of two items. Prices `(0, 2)` with buyer 1 also holding half of item 2,
    and prices `(1, 1)` with each buyer holding their own item, both satisfy Definition 2. The two
    differ in prices and in buyer 2's utility.
- label: "Definition 3"
  sketch: |
    `rowError` is the `l1` distance between a buyer's true and approximate values, and `normError`
    is its maximum over buyers.
- label: "Definition 4"
  sketch: |
    A property is per-buyer or global LQFS if a fixed comparison set of feasible allocations, which
    may depend on prices and the allocation but not on values, together with a quantifier, weights,
    and groups, represents it on every feasible allocation. The minimum over an empty group is read
    as zero.
- label: "Theorem 1"
  sketch: |
    For one buyer, pick the maximizer of the true utility over the allocation's bundles and a
    minimizer of the approximate utility over the comparison group (`perBuyer_step`). The difference
    of bundles `x_i - l1 x_a - l2 z` has entries at most `max(1, l1 + l2)` in size, so the error is at
    most that times `|dv_i|_1` (`neg_mul_rowError_le`). The global bound sums the same estimate with
    weights `w_i`. The printed display has `w_1` for `w_i`: with one item, values 1 and 3, weights 1
    and 0, and no approximation error, the printed inequality fails.
- label: "Section 4.2 (MMS and the proportional share)"
  sketch: |
    If every one of the `n` bundles of a feasible allocation were worth more than `1/n` of every item,
    their sum would be worth more than the whole supply. So the maximin share is at most the value of
    `1/n` of every item, and the equal split attains it.
- label: "Section 4.2 (Pareto optimality)"
  sketch: |
    With `V = I`, prices `(0, 2)`, and buyer 1 holding item 1 and half of item 2, Definition 2
    holds, yet giving each buyer their own item is a Pareto improvement, so the printed claim is
    false. Its second half survives: in any feasible allocation some buyer can afford their new bundle
    at the equilibrium prices, so that buyer does not gain (`IsEquilibriumOn.exists_util_le`).
    Without supply caps full Pareto optimality follows from the Eisenberg-Gale variational inequality
    with weights `B_i/u_i`.
- label: "Section 4.2 (Negishi weights)"
  sketch: |
    For an equilibrium without supply caps, `IsWalrasian.isEGOptimal` and `IsEGOptimal.negishi` show
    that the allocation maximizes `sum B_i/u_i(x_i) u_i` over feasible allocations. Under Definition 2
    this fails: in the two-buyer example with a wasted half item, giving each buyer their own item
    raises the weighted sum for every positive weight vector.
- label: "Theorem 2"
  sketch: |
    Each property is written in the LQFS form with a comparison set that does not use the values:
    budget-feasible allocations for regret, the allocation itself for envy, all feasible allocations
    for the maximin share, strong Pareto improvement, and weighted welfare, and the equal split for
    the proportional share. For regret, a single buyer's deviation is embedded in an allocation that
    gives everyone else nothing. The equivalences follow from `regret_le_iff` and `mms_le_iff`.
- label: "Theorem 3"
  sketch: |
    At an equilibrium of the approximate market each comparison holds exactly under the approximate
    values, and `util_le_add_rowError` moves it to the true values at a cost of `|dv_i|_1`. Regret
    uses demand optimality, and the strong Pareto bound uses that some buyer can afford their
    alternative bundle. Envy and the maximin share need every buyer to afford another's bundle, hence
    equal budgets, which the paper omits: one item worth 6 to buyers with budgets 2 and 1, at price 3,
    gives positive envy and a positive maximin share gap with `V = V̂`.
- label: "Theorem 4"
  sketch: |
    Weighted welfare is a global LQFS property over all feasible allocations, so
    `Global.holds_of_holds` gives the error `sum beta_i |dv_i|_1`, which is at most
    `|beta|_1 |dV|`. The weights may be any nonnegative weights for which the allocation maximizes
    welfare under the approximate values; `welfare_bound_eg` supplies `B_i/u_i` for an Eisenberg-Gale
    solution by `IsEGOptimal.negishi`.
- label: "Section 4 (indivisible goods)"
  sketch: |
    Bundles are restricted to an arbitrary set `D`, and the arguments of Theorem 3 are repeated for a
    supply-aware equilibrium on `D`: demand optimality for regret and envy, and the existence of a
    buyer who can afford their part of any feasible allocation for the maximin share and strong
    Pareto bounds. Envy of a buyer with a larger budget is not covered, and the maximin share needs
    equal budgets. Theorems 1, 2, and 4 are not restated for this setting.
- label: "Section 4.3 (equilibria and NSW)"
  sketch: |
    With equal budgets the Eisenberg-Gale objective is the common budget times the logarithm of the
    Nash product, so equilibria without supply caps are exactly the maximizers of Nash welfare
    (`exists_isWalrasian_iff_prod_max`, using `IsEGOptimal.isWalrasian`). The printed claim fails for
    Definition 2: the equilibrium with a wasted half item has Nash welfare `1/2`, while giving each
    buyer their own item has 1.
- label: "Theorem 5"
  sketch: |
    With the true values on both sides the printed bound fails: for `V = I` and approximate values
    that make each buyer prefer the other item, the approximate solution has true Nash welfare 0.
    The last step of the printed proof silently uses the approximate values, and even then it needs
    equal budgets, since with budgets 15 and 1 the right side is `15/16 < 1`. The repair bounds each
    `u_i(x*_i)` by `(1 + |dv_i|_1/û_i(x*_i)) û_i(x*_i)` and uses optimality of the approximate
    solution for the budget-weighted product (`nsw_le_approx_budget`), takes a root when budgets are
    equal, and adds a second factor to return from approximate to true values at that solution.
- label: "Section 4.3 (Pareto gap example)"
  sketch: |
    The printed prices `(0, 2, 0)` and allocation are checked to be an equilibrium, and splitting the
    third item in place of the second is a Pareto improvement under the true values with total gain
    `1/2 - e/2`, not the printed `1/2 - e`. The claim that the equilibrium is unique is false: prices
    `(1, 1/(1+e), e/(1+e))` with the second and third items to buyer 2 also satisfy Definition 2.
    The Lean proof exhibits the improvement and does not prove that no larger one exists.
- label: "Example 1"
  sketch: |
    In the approximate market all buyers are identical, so every equilibrium gives each buyer the same
    number of units, and `unit_market_price_eq_one` shows that unequal prices would leave a cheaper,
    larger bundle affordable. Giving buyer `i` the block of buyer `sigma i`, for a permutation without
    fixed points, gives envy and regret `m e` under the true values, and rotating back raises every
    utility by `m e`. Moving one buyer's bundle to another shows that all welfare weights are equal.
    The maximin share gap in this example is only `m e/n`.
- label: "Section 5 (Frobenius bound)"
  sketch: |
    Cauchy-Schwarz bounds each row's `l1` error by `sqrt m` times its `l2` norm, and each row's `l2`
    norm is at most the Frobenius norm.
- label: "Section 5 (low-rank error)"
  sketch: |
    TauCeti's Eckart-Young theorem (`Matrix.isLeast_rankApproximation_frobenius_sq`, with the
    truncated singular value decomposition) identifies the squared error of any best rank `k`
    approximation with the tail sum of squared singular values after the first `k`. The printed sum
    starts at the `k`-th value: for the matrix `(1)` and `k = 1` the error is 0 and the printed sum
    is 1.
- label: "Section 5.2 (proportional lift)"
  sketch: |
    The lift preserves cluster totals, so it allocates the whole supply. If the representative
    equilibrium has no supply caps, a buyer's deviation aggregated over item clusters and scaled by
    the inverse budget share is affordable for the representative, which gives optimality at the lifted
    prices (`lift_isWalrasian`), and Theorem 3 then applies. With the supply-aware equilibrium of
    Definition 2 this fails: merge two buyers with values `(2, 1)` and unit budgets; at prices `(1, 1)`
    the representative takes everything, and after the lift each buyer has regret `1/2` although the
    approximation is exact.
- label: "Definition 5"
  sketch: |
    `IsLocalLift` asks for nonnegative bundles such that the buyers of each cluster together receive at
    most their representative's bundle of each item.
- label: "Example 2"
  sketch: |
    Cluster sums give each representative half of every original item, and the budget split gives each
    of the two merged buyers a quarter. The local lift condition then reduces, by summing over the
    three buyers, to the stated caps of one half.
- label: "Section 5.2 (RRME and local equilibria)"
  sketch: |
    The printed program omits the budgets: with one item and budgets 2 and 1 it gives `(1/2, 1/2)`,
    which is not an equilibrium allocation at any price and gives buyer 1 less than the proportional
    split. With budget weights, `IsEGOptimal.isWalrasian` applied to each cluster yields a local
    equilibrium, and with a common budget the printed and weighted programs have the same solutions.
- label: "Section 5.2 (RRME and NSW)"
  sketch: |
    The budget-weighted log objective splits into a sum over clusters, so a local lift maximizes the
    weighted Nash product exactly when each cluster solves its Eisenberg-Gale program
    (`isMax_budgetNsw_iff`), which holds exactly when each cluster is in equilibrium without supply
    caps. The unweighted claim fails with budgets 2 and 1, where the equilibrium `(2/3, 1/3)` has Nash
    welfare `2/9` and the split `(1/2, 1/2)` has `1/4`. The repaired equivalence also needs local
    demand without supply caps, which is stricter than the local equilibria used for Theorem 6.
- label: "Theorem 6"
  sketch: |
    In a local equilibrium of Definition 2 the budget-proportional share of the representative's bundle
    is affordable and within the supply (`IsEquilibrium.share_le`), so every buyer is at least as well
    off as under the proportional split. Regret and the maximin share gap fall because only the
    subtracted utility changes, the Pareto gap falls because its feasible set shrinks and the
    subtracted total rises, and Nash welfare rises factor by factor.
- label: "Example 3"
  sketch: |
    The representative allocation and the local allocations are checked to be equilibria with explicit
    prices, and the proportional split is checked to be envy free. In the cluster of buyers 3 and 4,
    uniqueness of Eisenberg-Gale utilities forces each to receive their preferred item, so every
    equilibrium without supply caps is the stated one. Buyer 5 then values buyer 3's bundle at `e` more
    than their own.
- label: "Appendix A.1 (linear properties)"
  sketch: |
    Each term `A_ik u_i(x_k)` moves by at most `|A_ik| |dV|` on a feasible allocation, so the error is
    `(sum |A_ik|) |dV|`, which is the printed `|dV|` when the coefficients are nonnegative and sum to
    at most one. The printed condition `sum A <= 1` allows negative coefficients: equitability
    `u_1(x_1) - u_2(x_2) >= 0` with `V̂ = I` and `V = diag(1 - e, 1 + e)` is violated by `2e`.
- label: "Appendix A.4 (norms and diameters)"
  sketch: |
    The price bound follows from the supply costing at most the sum of the budgets, and the bundle
    bound from feasibility. The norm of `K` is at most `sqrt n` by Cauchy-Schwarz and attains it at a
    vector concentrated on one item. The two diameters are maxima of squared `l2` norms over boxes,
    attained at the upper corners.
- label: "Appendix A.4 (gradient bound)"
  sketch: |
    The printed `max v_ij B_i/MMS_i` bounds the size of the gradient entries, not their rate of change:
    with one item, two buyers, and unit values and budgets it equals 2, but between `x_1 = 1/2` and
    `x_1 = 3/4` the gradient moves by `2/3` over a distance `1/4`. The repair writes the difference of
    gradients for buyer `i` as `B_i v_i (a - b)/(ab)`, bounds `(a - b)^2` by Cauchy-Schwarz and `ab`
    below by `mu_i^2`, and sums over buyers to get the constant `max B_i |v_i|_2^2/mu_i^2`.
- label: "Theorem 7"
  sketch: |
    Leftover money enters utility with a coefficient `q` that does not involve the values, so the
    proofs of Theorems 2, 3, and 4 are stated for every `q` and `q = 1` is the quasi-linear market,
    with demand capped at the supply as in Definition 1. Regret and strong Pareto improvements are
    bounded for all budgets, and weighted welfare by Theorem 1. Envy and the maximin share need equal
    budgets: the example of Theorem 3 also has positive envy and gap when `q = 1`.
- label: "Remark 1"
  sketch: |
    Two buyers and two items, with unit budgets and supplies. For d > 0 the values [[1+d, 1], [1, 1+d]] have only one Eisenberg-Gale allocation, in which buyer i gets item i. This follows from the uniqueness of utilities (IsEGOptimal.value_eq): both buyers must reach 1+d, and the supply allows that only if the diagonal entries sum to two (eq_vId_of_isEGOptimal). With the larger values off the diagonal the items are swapped (eq_xSwap_of_isEGOptimal). Both matrices tend to the matrix of ones as d tends to zero, so a choice of allocations continuous there would have to give buyer 1 both all and none of item 1.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.KroerEtAl.Paper` and
  `scripts/axcheck.sh KroerEtAl`.
- `tests/test_exact_kroer_et_al.py`: exact rational checks of Theorem 1 on random small markets, of the
  counterexamples, and of Examples 1 and 3.
- Two independent reviews by fresh-context agents: a re-derivation from the LaTeX, and a
  back-translation of every tagged Lean statement. They led to the supply-cap condition in finding 6,
  the proportional share bound in Theorem 7, finding 9, and the worst-case remark in finding 5.
