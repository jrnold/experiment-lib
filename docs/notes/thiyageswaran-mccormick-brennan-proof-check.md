# Proof check: Thiyageswaran, McCormick, and Brennan, "Data-adaptive exposure thresholds for the Horvitz-Thompson estimator of the Average Treatment Effect in experiments with network interference" (arXiv:2405.15887v2)

Source: arXiv v2 (4 February 2025), LaTeX source in
`~/data/experiment-lib/papers/2405.15887/src/new_draft_arxiv.tex` (PDF beside it,
`2405.15887v2.pdf`, used to confirm the numbering). Licence CC BY 4.0 (arXiv abs page,
`creativecommons.org/licenses/by/4.0/`).

Read from: LaTeX source

Lean: `ExperimentLib/Papers/ThiyageswaranMcCormickBrennan/` (namespace `ExperimentLib.TMB`).
Python mirror: `tests/test_exact_thiyageswaran_mccormick_brennan.py` (exact `Fraction`
enumeration of every assignment on small cycle graphs).

## Summary

The paper proposes choosing the exposure threshold `h` of a Horvitz-Thompson (HT) estimator by
minimizing an estimated mean squared error. Its formal content is four closed-form toy results on
`k`-th power cycle graphs (Propositions 1 to 4), a concentration bound for the selected threshold
(Theorem 1, Corollary 1), and an equicontinuity claim (Proposition 5). The exact toy bias of
Proposition 1 holds, up to its sign, and the first, union-bound inequality of Theorem 1 holds. The
other three toy formulas are false as printed, and the proofs of Theorem 1 and Corollary 1 have
gaps that the printed arguments do not close.

1. **Proposition 3 is false (moderate).** Under cluster randomization with clusters of `2k + 1`
   consecutive units, the bias at `h = l/d ≥ 1/2` is exactly
   `−γ(1 − h)(d(1 − h) + 1)/(d + 1)`, independent of `n`, not "approximately `2γ(h − 1)`". The
   printed value is at least twice the true bias in absolute value for every `k` and every
   `h ∈ [1/2, 1)`. At `k = 1`, `h = 1/2` the bias is `−γ/3` against the printed `−γ`. Verified in
   Lean at `k = 1` with two clusters. The general formula is verified by exact enumeration only
   (mirror test for `k ≤ 3` with two or three clusters, and the step-9 review at `k = 1, 2`), not
   in Lean.
2. **Proposition 2 is false (moderate).** The printed variance order
   `O((1/(n p^{dh}))[(α + β + γdh)² + (α + β + γd(1 − h))² − 2γh(1 − h)d])` has a bracket that
   vanishes (or is negative) at admissible parameters: at `k = 1`, `h = 1/2`, `α = 0`, `β = −1`,
   `γ = 2` it is `0`, while the HT variance is positive for every `n ≥ 3`, so the variance is
   not `O(0)`. Verified in Lean. That instance is an edge case but a fair one; the stronger
   evidence is that the variance is not proportional to the bracket at generic parameters: at
   `(α, β, γ) = (0, 1, 0)` and `(0, 0, 1)` the exact `n Var` is the same while the brackets are
   `2` and `1`, and at `(1, 0, 0)` the bracket is `2` with a different `n Var` (mirror test
   only). The mirror test also shows that `n Var` is constant in `n` once `n ≥ 4k + 2`.
3. **Proposition 4's display is false at an edge (minor).** It equates
   `(1/(np²))(3d + 1 − 2dh)[(β + γh)² + (γ(1 − h))²]` with `Θ(β²h²/(np^{2h}))`. For fixed
   `h > 0` and `β ≠ 0` both sides are `Θ(1/n)` and the equality holds trivially; it fails at
   `h = 0` (admissible), where the left side is a positive multiple of `1/n` and the right side is
   `0`, and at `β = 0`, `γ ≠ 0`. Verified in Lean at `h = 0`; this refutes the display's
   arithmetic, not a design variance. The proportionality claim fails too: for `k = 1` with three
   clusters the exact `n Var` is the same at `h = 0` and `h = 1/2` while the left side differs
   (mirror test only).
4. **Theorem 1's proof does not prove the bound (moderate, verified).** The proof passes from
   `(b̂ − b*)² > x` to `(γ̂_n − γ*_n)² > x`, but `b̂ = γ̂_n W(Z)` carries a random HT weight
   `W(Z)` and `b* = γ*_n w*` a deterministic one, so the events are not nested: with `β = 0` the
   regression slope is exact and the second event is empty, while the first has probability one (mirror test,
   7-cycle), also when `b*` is replaced by the true HT bias `γ* E W(Z)`. The appendix's `b*` and `v*` are also not the bias and
   variance of `τ̂_h`: `b*` averages `1 − x` uniformly over the possible exposure values instead
   of weighting by their probabilities, and `v*` replaces the random `Y_i` on the exposure event by
   an average outcome (both differ from the exact values in the mirror test). The final bound has
   unspecified constants `c`, `C` and rests on two cited concentration results whose hypotheses
   are asserted rather than checked, so it is neither proved nor refuted here.
5. **Corollary 1's proof drops the variance difference (moderate, verified).** Its first line
   writes `|M*_n(h) − M**_n(h)| = |b*_n(h)² − b**_n(h)²|`, which assumes that the variance under
   the best linear fit equals the true variance. For a nonlinear `f` they differ. The rest of the
   arithmetic (`|b*² − b**²| ≤ (b* − b**)² + 2U*|b* − b**|` and the triangle inequality) is right
   and is proved in Lean, as is the corollary's first inequality with `≥ Δ/2` around `M**`. The
   Lean triangle step takes `|M* − M**| ≤ δ̃` as a hypothesis, which the paper gets only by
   dropping the variance difference.
6. **Proposition 1 calls a signed bias "absolute" (minor).** The printed value
   `γ[∑_{r ≥ l}(r/k − 1)C(2k, r)/∑_{r ≥ l} C(2k, r) − 1]` is the signed bias `E τ̂_h − τ`, which
   is negative for `γ > 0` and `l < 2k`. The absolute bias is `|γ|(1 − ratio)`. Proved in Lean
   for every `k ≥ 1`, `n ≥ 2k + 1` and `l ≤ 2k` (the printed range `l = 0, 2, …, 2k` is a slip:
   the formula holds for every `l`).
7. **Theorem 1's union bound needs non-strict events (remark).** The first inequality
   `P{ĥ_n ≠ h*_n} ≤ ∑_h P{|M̂_n(h) − M*_n(h)| > Δ_n/2}` fails when `M̂_n` ties at exactly
   `Δ_n/2` from `M*_n` and the argmin breaks the tie the wrong way. It holds with `≥ Δ_n/2`, or
   under the hypothesis that `|M̂_n(h) − M*_n(h)| = Δ_n/2` has probability zero; both are proved
   in Lean. `Δ_n` must also be read as a minimum over `h ≠ h'` (as printed it includes `h = h'`
   and is `0`).

Proposition 5 is not formalized: its function classes and "double prediction" are not defined,
its proof is a sketch through Donsker conditions for dependent data, and with a finite `H` the
supremum is over an empty set once `δ` is below the spacing of `H`, so the claim is vacuous.

## Paper outline

```yaml
estimand: |
  \tau = \frac{1}{n}\sum_{i=1}^n Y_i(1,1) - \frac{1}{n}\sum_{i=1}^n Y_i(0,0)
  = \frac{1}{n}\sum_{i=1}^n (\beta_i + \gamma_i) under the linear model (3)
settings:
  cycle-unit:
    random: "the assignment vector Z in {0,1}^n only, hence the exposures e_i"
    fixed: "the k-th power cycle graph on n nodes (each node joined to its 2k nearest nodes), the linear potential outcomes Y_i = alpha + beta z_i + gamma e_i with no epsilon"
    law: "unit-level Bernoulli(p) with p = 1/2: the z_i independent fair coins"
    results: ["Proposition 1", "Proposition 2"]
  cycle-cluster:
    random: "the cluster assignment, each cluster treated independently with probability p = 1/2"
    fixed: "the k-th power cycle graph on n nodes, partitioned into consecutive clusters of 2k + 1 nodes, and the linear potential outcomes with no epsilon"
    law: "cluster-level Bernoulli(1/2); every unit takes its cluster's treatment"
    results: ["Proposition 3", "Proposition 4"]
  general:
    random: "the assignment vector Z (unit- or cluster-level Bernoulli(p)), hence z_i, e_i, the observed Y_i, the regression slope gamma_hat_n, the estimated MSE M_hat_n(h), and the selected threshold h_hat_n"
    fixed: "a sequence of finite populations of size n with graphs, a finite set H of candidate thresholds, and potential outcomes y_i(z_i, e_i) = alpha + psi(z_i, e_i) + epsilon_i with epsilon_i uniformly bounded and non-random"
    law: "Bernoulli(p) at the unit or cluster level; limits and bounds as n grows"
    results: ["Eq. (1)", "Eq. (3)", "Eq. (4)", "Eq. (7)", "Eq. (9)", "Assumption 1", "Assumption 2", "Assumption 3", "Theorem 1", "Corollary 1", "Proposition 5"]
results:
  - label: "Eq. (1)"
    kind: definition
    source: own
    statement: |
      y_i(\mathbf{Z}) = y_i(z_i, e_i) = \alpha + g(z_i) + f(e_i) + \epsilon_i
      \equiv \alpha + \psi(z_i, e_i) + \epsilon_i, where $z_i \in \{0,1\}$ is the treatment
      assignment of unit $i$, $e_i \in [0,1]$ is the fraction of treated neighbors of unit $i$
      (not including $i$ itself), and the $\epsilon_i$ are uniformly-bounded and non-random.
    inherits: []
    depends_on: []
    readings:
      - choice: "the fraction e_i for a unit with no neighbors"
        reading: "units have at least one neighbor; e_i = (number of treated neighbors)/d_i"
        evidence: "e_i is a fraction of the neighborhood, and every graph the paper uses (cycle powers, SBM after removing isolated nodes, the Amazon subgraph of non-isolated nodes) has d_i >= 1"
  - label: "Eq. (3)"
    kind: definition
    source: own
    statement: |
      y_i(\mathbf{Z}) = \alpha + \psi(z_i, e_i) + \epsilon_i
      = \alpha + \beta_i z_i + \gamma_i e_i + \epsilon_i.
    inherits: []
    depends_on: ["Eq. (1)"]
    readings: []
  - label: "Eq. (4)"
    kind: definition
    source: own
    statement: |
      \tau = \frac{1}{n}\sum_{i=1}^n Y_i(1,1) - \frac{1}{n}\sum_{i=1}^n Y_i(0,0)
      = \frac{1}{n}\sum_{i=1}^n (\alpha_i + \beta_i + \gamma_i + \epsilon_i - \alpha_i - \epsilon_i)
      = \frac{1}{n}\sum_{i=1}^n (\beta_i + \gamma_i)
    inherits: []
    depends_on: ["Eq. (3)"]
    readings:
      - choice: "what Y_i(1,1) and Y_i(0,0) mean"
        reading: "the outcome when every unit is treated (z_i = 1, e_i = 1) and when none is (z_i = 0, e_i = 0)"
        evidence: "the second line evaluates the linear model at (z_i, e_i) = (1, 1) and (0, 0)"
  - label: "Eq. (7)"
    kind: definition
    source: own
    statement: |
      \hat{\tau}_h = \frac{1}{n} \sum_{i=1}^n
      \frac{\mathbf{1}\{z_i = 1, e_i \geq h \}}{\mathbb{P}\{ z_i = 1, e_i \geq h\}} Y_i
      - \frac{1}{n} \sum_{i=1}^n
      \frac{\mathbf{1}\{z_i = 0, e_i \leq 1-h \}}{\mathbb{P}\{ z_i = 0, e_i \leq 1- h\}} Y_i
    inherits: ["Eq. (1)"]
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "what is random in the probabilities"
        reading: "P is the design probability over the assignment Z; Y_i is the observed outcome y_i(Z)"
        evidence: "the HT construction and the variance estimator of Appendix A.1 use design probabilities pi_i^1, pi_i^0"
  - label: "Eq. (9)"
    kind: definition
    source: own
    statement: |
      h^* := \argmin_{h \in H} \text{MSE}(\hat{\tau}_h)
      = \argmin_{h \in H} \text{Bias}(\hat{\tau}_h)^2 + \text{Var}(\hat{\tau}_h).
    inherits: ["Eq. (7)"]
    depends_on: ["Eq. (7)"]
    readings:
      - choice: "ties in the argmin"
        reading: "h^* is any minimizer; Theorem 1 assumes Delta_n > 0, which makes it unique"
        evidence: "Theorem 1's bound is only informative when Delta_n > 0"
  - label: "Proposition 1"
    kind: result
    source: own
    statement: |
      When $p = 1/2$ and the potential outcome model is simply linear, i.e.
      $Y_i = \alpha + \beta z_i + \gamma e_i$, the absolute bias of the Horvitz-Thompson
      estimator for a given threshold $h \equiv l/2k$ for $l=0,2,...,2k$, in the $k$th-power
      cycle graph, under unit-level randomization, is equal to
      $\gamma \times \left[ \frac{\sum_{r=l}^{2k}\left( r/k - 1\right)\binom{2k}{r}}{\sum_{r=l}^{2k} \binom{2k}{r}} - 1\right].$
    inherits: ["Eq. (7)", "Eq. (4)"]
    depends_on: ["Eq. (3)", "Eq. (4)", "Eq. (7)"]
    readings:
      - choice: "bias"
        reading: "E[tau_hat_h] - tau, the design expectation over Z with the potential outcomes fixed"
        evidence: "the proof computes the HT expectation minus (beta + gamma)"
      - choice: "'absolute bias' versus the signed value printed"
        reading: "the printed expression is compared with |E tau_hat_h - tau|; it equals the signed bias, so as an absolute bias it is false for gamma > 0 (finding 6)"
        evidence: "the proof has no absolute value, and the printed value is negative for gamma > 0, l < 2k"
      - choice: "the range of l"
        reading: "l in {0, 1, ..., 2k}"
        evidence: "the formula is valid for every l (mirror test), and Proposition 3's setting uses h = l/d with l = 0, 1, ..., d; 'l = 0, 2, ..., 2k' reads as a slip"
      - choice: "size of the cycle"
        reading: "n >= 2k + 1, so each node has exactly 2k distinct neighbors"
        evidence: "the definition: an edge between each node and 2k of its nearest neighbors"
  - label: "Proposition 2"
    kind: result
    source: own
    statement: |
      Denote the degree of the nodes by $d (=2k)$. When $p = 1/2$ and the potential outcome model
      is simply linear, i.e. $Y_i = \alpha + \beta z_i + \gamma e_i$, the variance of the
      Horvitz-Thompson estimator for a given threshold $h$, in the $k$-th power cycle graph, under
      unit-level randomization is proportional to
      \mathcal{O} \Bigg(\frac{1}{np^{dh}} \bigg[(\alpha + \beta + \gamma dh )^2
      + (\alpha + \beta + \gamma d(1-h))^2 - 2 \gamma h(1-h)d \bigg]\Bigg).
    inherits: ["Eq. (7)"]
    depends_on: ["Eq. (3)", "Eq. (7)"]
    readings:
      - choice: "'proportional to O(...)' and the asymptotic regime"
        reading: "as n -> infinity with k, h, p, alpha, beta, gamma fixed, Var(tau_hat_h) = O(g(n)) with g(n) the displayed function (and a fortiori any reading 'Var = c g(n)')"
        evidence: "the paper's asymptotics are in n (Theorem 1), and the display has an explicit 1/n; with g identically 0 both readings say the variance is eventually 0, which the counterexample refutes; the paper does not settle the regime, which is part of finding 2"
  - label: "Proposition 3"
    kind: result
    source: own
    statement: |
      When $p=1/2$, and the potential outcome model is simply linear, i.e.
      $Y_i = \alpha + \beta z_i + \gamma e_i$, the bias of the Horvitz-Thompson estimator for a
      given threshold $h$ in the k-th power cycle graph under cluster randomization, with
      cluster-sizes $2k+1$, is approximately $2\gamma (h-1)$ for $h \geq 1/2$.
    inherits: ["Eq. (7)", "Eq. (4)"]
    depends_on: ["Eq. (3)", "Eq. (4)", "Eq. (7)"]
    readings:
      - choice: "the clusters"
        reading: "consecutive blocks of 2k + 1 nodes around the cycle, n a multiple of 2k + 1, at least two clusters"
        evidence: "Figure 2 (right) shows the 2nd-power cycle with clusters of 5 consecutive nodes"
      - choice: "'approximately'"
        reading: "the bias equals 2 gamma (h - 1) up to an error small relative to it; in particular the ratio of the true bias to 2 gamma (h - 1) is not at most 1/2"
        evidence: "no regime is stated, and the exact bias does not depend on n (mirror test), so no limit in n can rescue the claim; the proof's last line has O(2 gamma (h - 2)) instead"
      - choice: "h"
        reading: "h = l/d with l = 0, 1, ..., d (stated before the proposition), d = 2k"
        evidence: "the sentence introducing Propositions 3 and 4"
  - label: "Proposition 4"
    kind: result
    source: own
    statement: |
      When $p = 1/2$ and the potential outcome model is simply linear, i.e.
      $Y_i = \alpha + \beta z_i + \gamma e_i$, the variance of the Horvitz-Thompson estimator for a
      given threshold $h$, in the $k$-th power cycle graph under cluster-level randomization, with
      cluster-sizes $2k + 1$, is proportional to
      \frac{1}{np^2}  (3d + 1 - 2dh) [(\beta + \gamma h)^2 + (\gamma(1-h))^2]
      = \Theta(\frac{\beta^2h^2}{np^{2h}}).
    inherits: ["Eq. (7)"]
    depends_on: ["Eq. (3)", "Eq. (7)"]
    readings:
      - choice: "what the Theta equality asserts"
        reading: "as functions of n -> infinity with d, h, p, beta, gamma fixed, the left side is Theta of the right side"
        evidence: "the display has an explicit 1/n and the paper's asymptotics are in n"
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      [Positivity] For all $i \in [n]$, $r \in \{ 0, 1\}$, $\mathbb{P}(Z_i = r) > 0$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: assumption
    source: own
    statement: |
      [Bounded variation treatment-exposure function] Let the potential outcome function be
      $y_i = \alpha + \psi(z_i, e_i) + \epsilon_i$ as in (1). The function $\psi(z_i, e_i)$ has
      bounded variation.
    inherits: ["Eq. (1)"]
    depends_on: ["Eq. (1)"]
    readings:
      - choice: "bounded variation of a function of (z, e) in {0,1} x [0,1]"
        reading: "for each z in {0,1}, e -> psi(z, e) has bounded variation on [0,1]"
        evidence: "z takes two values, so variation is only meaningful in e"
  - label: "Assumption 3"
    kind: assumption
    source: own
    statement: |
      [Bounded first-order interactions] Let $B_r(i)$ denote the ball of radius $r$ around unit
      $i$. For all $i \in [n]$, $|B_1(i)| = O(1)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "O(1) uniformly in what"
        reading: "along the sequence of graphs there is a constant bounding |B_1(i)| for every n and every i"
        evidence: "Theorem 1 uses d_max as this bound"
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      Suppose Assumptions 1, 2, and 3 hold. Let $\Delta_n := \min_{h,h' \in H} |M_n^*(h) - M_n^*(h') |.$
      Let $U_n \in \mathbb{R}$ be such that $\max_h |b_n^*(\hat{\tau}_h)| \leq U_n$ (such a $U_n$
      exists by Conditions 1, 2), and let $h_n^*$ denote the optimal threshold under the true
      average best fit line, while $\hat{h}_n$ denotes the threshold chosen by our methods. Denote
      also the treatment assignment probability under unit-level Bernoulli randomization by $p$,
      and D is such that $D \geq |H|$, where $H$ the set of exposures. Then,
      \mathbb{P}\{\hat{h}_n \neq h_n^* \}
      \leq \sum_{h \in H} \mathbb{P}\{| \hat{M}_n(h) - M_n^*(h) | > \Delta_n / 2\}
      \leq 3D \max \{ \exp( -\frac{\Delta_n n p(1-p)}{8 c d_{\max}} + 1 ),
      \exp( -\frac{ \Delta_n^2 n p(1-p)}{(16U_n)^2 cd_{\max}} + 1 ),
      6\exp( - \frac{C n (\frac{\Delta_n}{4} - \frac{c d_{max}^2 }{n})}{
      \sqrt{A_{n,2}} + \sqrt{(\frac{\Delta_n}{4} - \frac{c d_{max}^2}{n} )M_{n,2}}}) \},
      for some constants $c, C$, and where $A_{n,p} \leq 16 \| \Tilde{v} \|_{L_1}^2\{c_1 +
      \frac{(\log n)^4}{n}\}^2$, for some constant $c_1$ and $\Tilde{v}$ is the Fourier transform
      of the summands of the variance components, and $M_{n,2} = 4 \| \Tilde{v} \|_{L_1} (\log n)^4.$
      If, instead, the design is cluster-level Bernoulli randomization with probability $p$, denote
      the maximum number (plus one) of edges between clusters by $s_{\max}.$ Then, [the same bound
      with $d_{\max}$ replaced by $s_{\max}$].
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Eq. (9)"]
    depends_on: ["Eq. (7)", "Eq. (9)", "Assumption 1", "Assumption 2", "Assumption 3"]
    readings:
      - choice: "the pairs in Delta_n"
        reading: "Delta_n = min over h != h' in H of |M*_n(h) - M*_n(h')|"
        evidence: "with h = h' allowed Delta_n = 0 and the bound is vacuous; the text calls Delta_n the 'MSE gap'"
      - choice: "M*_n, gamma*, and h*_n"
        reading: "M*_n(h) is the squared bias plus variance of tau_hat_h when the outcomes are replaced by the best linear fit Y_i = alpha + beta z_i + gamma* e_i; h*_n minimizes M*_n; h_hat_n minimizes M_hat_n(h) = b_hat(h)^2 + v_hat(h)"
        evidence: "the paragraph before Theorem 1; gamma* := argmin_gamma E[Y - gamma e] as printed is not a minimization with a minimum and is read as the least-squares slope"
      - choice: "how the selected threshold breaks ties"
        reading: "h_hat_n is any minimizer of M_hat_n over H"
        evidence: "'the threshold chosen by our methods' with no tie rule"
      - choice: "the constants"
        reading: "c, C, c_1 are unspecified constants not depending on n"
        evidence: "'for some constants'"
  - label: "Corollary 1"
    kind: result
    source: own
    statement: |
      Suppose that $\sup_{e_i}| f(e_i) - \gamma^* e_i| \leq \delta$. Let
      $\Tilde{\delta}:= 16 \delta^2  + 8 \delta U_n^*$ . Then,
      \mathbb{P}\{ \hat{h}_n \neq  \hat{h}_n^{**} \}
      \leq \sum_{h \in H} \mathbb{P}\{ |\hat{M}_n(h) -  M_n^{**}(h)| > \Delta/2 \}
      \leq 3D \max \{ \exp( -\frac{(\Delta/8 - \Tilde{\delta}) n p(1-p)}{c d_{\max}} + 1 ),
      \exp( -\frac{ (\Delta^2/(16U_n)^2 - \Tilde{\delta}) n p(1-p)}{ cd_{\max}} + 1 ),
      6\exp( - \frac{C n (\frac{\Delta_n}{4} - \frac{c d_{max}^2 }{n} - \Tilde{\delta} )}{
      \sqrt{A_{n,2}} + \sqrt{(\frac{\Delta_n}{4} - \frac{c d_{max}^2 }{n} - \Tilde{\delta} )M_{n,2}}}) \},
      for some constants $c, C$ [...]. If, instead, the design is cluster-level Bernoulli
      randomization with probability $p$ [...] we can replace $d_{\max}$ by $s_{\max}$ in the
      bounds above.
    inherits: ["Theorem 1"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "the hat on h_n^{**}"
        reading: "h_n^{**}, the minimizer of the true MSE M**_n"
        evidence: "the preceding paragraph defines h_n^{**} as the optimal threshold of M_n^{**}; h_hat_n is the selected one"
      - choice: "U*_n"
        reading: "a bound on max_h |b**_n(h)|, the true bias"
        evidence: "stated before the corollary"
  - label: "Proposition 5"
    kind: result
    source: own
    statement: |
      Suppose that Conditions 1, 2, and 3 are satisfied. The corresponding bias terms in the
      estimated and true MSE, $\hat{M}_n^b$, and $M_n^b$, under ``double prediction", satisfy
      \mathbb{E}\left[\sup_{\delta/2 < |h_n^*-\hat{h}_n| < \delta} \sqrt{n}
      \left(\hat{M}_n^b(\hat{h}_n) - M_n^b(\hat{h}_n) - \hat{M}_n^b(h^*) - M_n^b(h^*)\right)\right]
      \to 0, as $\delta \to 0$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3"]
    depends_on: ["Theorem 1"]
    readings:
      - choice: "the sign of the last term"
        reading: "- (M_hat^b(h*) - M^b(h*)), as in the proof's display (maximal_ineq_proofb)"
        evidence: "the proof's maximal inequality has the parenthesized difference"
symbols:
  - name: "e_i"
    meaning: "fraction of i's neighbors that are treated, i excluded (Section 2)"
  - name: "h"
    meaning: "the treated threshold; the control threshold is 1 - h (Section 1.2)"
  - name: "b^*, v^*, b^{**}"
    meaning: "bias and variance under the best linear fit (b*, v*), and the true bias (b**); Appendix A.6 writes b* with uniform averages over the possible exposures X_i, which is not the HT bias (finding 4)"
```

## Findings

### 1. Proposition 3: the cluster-design bias is not approximately `2γ(h − 1)` (moderate)

Let unit `i` sit at offset `j` in its cluster `{0, …, 2k}` and put `j' = min(j, 2k − j)`. Its
`k + j'` in-cluster neighbors take its own cluster's treatment and its `k − j'` other neighbors
all lie in one adjacent cluster. With own and adjacent cluster coins `a`, `b`,
`e_i = ((k + j')a + (k − j')b)/(2k)`. The treated event `{a = 1, e_i ≥ h}` is
`{b = 1} ∪ {(k + j')/(2k) ≥ h}`, and the control event `{a = 0, e_i ≤ 1 − h}` is its mirror. For a
unit with `j' < k(2h − 1)` both events force `e_i ∈ {0, 1}` and its HT term is unbiased. For the
others each conditional mean averages the two values of `b` and the unit's bias is
`γ(j'/(2k) − 1/2)`. Averaging over the cluster (one unit with `j' = k`, two with each smaller
`j'`) gives, for `h = l/d ≥ 1/2`,

`E τ̂_h − τ = −γ(2k − l)(2k − l + 1)/(2k(2k + 1)) = −γ(1 − h)(d(1 − h) + 1)/(d + 1)`,

for every number of clusters `m ≥ 2`. Its ratio to `2γ(h − 1)` is
`(d(1 − h) + 1)/(2(d + 1)) ≤ 1/2`, so the printed value overstates the bias by a factor of at
least two everywhere it is claimed (for `h < 1`; both are `0` at `h = 1`). As `d → ∞` the exact
bias tends to `−γ(1 − h)²`. For `h < 1/2` the bias equals its value at `h = 1/2`. The proof's
last line, `O(2γ(h − 2))`, is inconsistent with the statement. Severity moderate: a secondary,
illustrative claim whose value is off by a factor of at least two.

Checked: Lean `prop3_counterexample` (`k = 1`, two clusters, `n = 6`, `h = 1/2`: bias `−γ/3`,
printed `−γ`; the second conjunct only says the two differ, and the factor-three gap in the first
carries the finding, since "approximately" has no tolerance); mirror test
`test_prop3_exact_bias` (`k ≤ 3`, two or three clusters, every `l ≥ k`) and
`test_prop3_printed_at_least_twice`. The general formula is verified by exact enumeration only,
not in Lean; the step-9 review re-derived it independently (`k = 1` with two and three clusters,
`k = 2` with three clusters).

### 2. Proposition 2: the variance order has a bracket that can vanish (moderate)

At `k = 1` (`d = 2`), `h = 1/2`, `α = 0`, `β = −1`, `γ = 2` the bracket is
`(−1 + 2)² + (−1 + 2)² − 2·2·(1/4)·2 = 0`, so the display is identically `0` in `n`. The
estimator is not constant: at the all-treated assignment every unit is in the treated event with
outcome `α + β + γ = 1`, so `τ̂_h = (1/n)∑_i 1/π_i^1 > 0`; at the all-control assignment every
unit is in the control event with outcome `α = 0`, so `τ̂_h = 0`. Every assignment has
probability `2^{−n} > 0`, so `Var τ̂_h > 0` for every `n ≥ 3`, and `Var τ̂_h` is not `O(0)`. The
bracket is negative at nearby parameters, which no variance can be proportional to. Independently
of the sign: for the `k`-th power cycle the HT terms of units more than `2k` apart are independent,
so `n Var τ̂_h` is exactly constant in `n` once `n ≥ 4k + 2` (mirror test), and that constant is
not proportional to the bracket (mirror test, three parameter sets). The scale `p^{dh}` does not
match the exposure probability `π_i^1 = (1/2)P(Bin(d, 1/2) ≥ dh)` either. The proof gives a
different exact expression (`(1/n)∑_l …`, with `p^{2l}`) and says "considering the dominating
terms gives us the result". Severity moderate: an illustrative claim about how the variance
depends on `h`, false at admissible parameters.

With fixed parameters, `Var = O(bracket/n)` is trivially true whenever the bracket is nonzero,
since `Var` is `Θ(1/n)` anyway, so the claim has content only in how it depends on the
parameters. The zero-bracket instance is therefore a fair refutation of the printed `O`-claim,
and the stronger evidence is the proportionality failure at generic parameters: at `k = 1`,
`h = 1/2`, `n = 9`, `(α, β, γ) = (0, 1, 0)` and `(0, 0, 1)` give the same `n Var = 31/9` with
brackets `2` and `1`, and `(1, 0, 0)` gives bracket `2` with `n Var = 104/9`.

Checked: Lean `prop2_counterexample`; mirror test `test_prop2_counterexample`,
`test_prop2_n_var_constant`, `test_prop2_not_proportional`, `test_prop2_not_proportional_generic`
(the generic-parameter failure is in the mirror test only).

### 3. Proposition 4: the `Θ` equality fails at `h = 0` (minor)

`h = 0` is admissible (`h = l/d`, `l = 0, …, d`). There the left side is
`(3d + 1)(β² + γ²)/(np²)`, positive unless `β = γ = 0`, and the right side `β²h²/(np^{2h})` is
`0`. A positive multiple of `1/n` is not `Θ(0)`. The same happens at `h = 1/2` with `β = 0`,
`γ ≠ 0`. For fixed `h > 0` and `β ≠ 0` both sides are `Θ(1/n)` and the equality holds trivially,
so the Lean counterexample is an edge case of an illustrative display, and it refutes the
display's arithmetic, not a statement about a design variance. The proportionality claim fails
too: for `k = 1` with three clusters the exact `n Var` is the same at `h = 0` and `h = 1/2`
(`3`, `10/3`, `37/3` for `(β, γ) = (1, 0), (0, 1), (1, 1)`), while the left side differs (`7`
against `5`, `7` against `5/2`, `14` against `25/2`, in units of `1/(np²)`). Severity minor,
lowered from moderate at step 9: the refuted part is an edge case of an illustrative display.

Checked: Lean `prop4_counterexample`; mirror test `test_prop4_theta_fails_at_h0`,
`test_prop4_not_proportional`, `test_prop4_same_variance_at_h0_and_half` (the last two in the
mirror test only).

### 4. Theorem 1: the proof's reduction to the regression slope is invalid (moderate)

The proof's chain is (Appendix A.7):

1. `P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| > Δ_n/2}` (union bound; see finding 7);
2. `≤ D(P{|b̂² − b*²| > Δ_n/4} + P{|v̂ − v*| > Δ_n/4})` (correct);
3. `P{|b̂² − b*²| > Δ_n/4} ≤ P{(b̂ − b*)² > Δ_n/8} + P{(b̂ − b*)² > Δ_n²/(16U_n)²}` (correct,
   using `|b*| ≤ U_n`; proved in Lean as `bias_sq_event_subset`);
4. `P{(b̂ − b*)² > x} ≤ P{(γ̂_n − γ*_n)² > x}` (invalid);
5. concentration of `γ̂_n` [Ziemann et al. 2024, Theorem 3.1] and of `v̂` [Shen et al. 2020,
   Theorem 2.1].

Step 4 would need `b̂ − b* = (γ̂_n − γ*_n)·w` with `|w| ≤ 1`. But
`b̂ = γ̂_n W(Z)` with `W(Z) = (1/n)∑_i [(1 − e_i)1{A_i}/π_i^1 + e_i 1{B_i}/π_i^0]`, a random HT
sum, while (Appendix A.6) `b* = γ*_n w*` with a deterministic `w*`. So
`b̂ − b* = (γ̂_n − γ*_n)W(Z) + γ*_n(W(Z) − w*)`, and the second term is not controlled. With
`β = 0` the outcomes are exactly `α + γe_i`, the least-squares slope of `Y` on `e` equals `γ`
whenever the exposures vary, and `{(γ̂_n − γ*_n)² > x}` is empty, but
`P{(b̂ − b*)² > 10^{-3}} > 0` on the 7-cycle (mirror test `test_thm1_step_d_fails`). The
probability inequality fails even with the correct `b*`: with `α = β = 0`, `γ = 1`, `h = 1/2`
on the 7-cycle, `E W(Z) = 2/3` (the true bias magnitude), and with `b* = γ* E W(Z)` one has
`P{(b̂ − b*)² > 10^{-3}} = 1`, while `P{(γ̂ − γ*)² > 10^{-3}}` is at most the probability `1/64`
that the exposures are constant, under any convention for the undefined slope (mirror test
`test_thm1_step_d_fails_with_true_bias`). So the failure comes from the random weight `W(Z)`,
not only from the appendix's `b*`. Lean `step_slope_counterexample` shows only that the
pointwise implication fails, for abstract weights in `[0, 1]`; the probability statement is in
the mirror test only.

Two further defects in the objects the theorem is about. The appendix's `b*` averages
`(1 − x)` over the possible exposure values `x ∈ X_i` with equal weights, while the HT bias under
the linear fit weights them by `P(e_i = x | A_i)`; these differ (mirror test
`test_thm1_bstar_not_bias`, 5-node 2nd-power cycle). The appendix's `v*` uses the average outcome
`y_i(h^+)` in place of the random `Y_i` on the exposure event, which is the HT variance only when
`Y_i` is constant on the event; under the linear model it is not (mirror test
`test_thm1_vstar_not_variance`). The `v*` display also has typos (an extra `1/π_i^0` in its third
term and a product of squares `y_i(h^+)² y_j(h^-)²` in the last), and step (a) of the variance
bound is printed as an equality with a dangling `+`.

The second inequality of Theorem 1 has unspecified constants and rests on two cited theorems whose
hypotheses (blocking for `γ̂`, Fourier conditions for `v̂`) are asserted to hold, not checked; it
is not formalized, and nothing here shows it false. Severity moderate: the main theorem's proof
does not establish it, but its conclusion is not refuted.

### 5. Corollary 1: the proof drops the variance difference (moderate)

The proof begins `|M*_n(h) − M**_n(h)| = |b*_n(h)² − b**_n(h)²|`, which holds only if the
variances under the best linear fit and under the true outcomes agree. They depend on the outcomes
and differ for a nonlinear `f`. The next line writes `|(b* − b**)(b* − b**)|` for
`|(b* − b**)(b* + b**)|` (a typo the following line repairs). Given `|b* − b**| ≤ 4δ` and
`|b**| ≤ U*_n`, the bound `|b*² − b**²| ≤ 16δ² + 8δU*_n = δ̃` is right (Lean
`abs_sq_sub_sq_le_deltaTilde`), as is the bias bound `|b* − b**| ≤ 4δ` from
`sup|f(e) − γ*e| ≤ δ` (Lean `abs_bias_sub_le`) and the triangle step
`{|M̂ − M**| > Δ/2} ⊆ {|M̂ − M*| > Δ/2 − δ̃}` (Lean `event_subset_of_close`). The Lean triangle
step takes `|M* − M**| ≤ δ̃` as a hypothesis; the paper gets it only by dropping the variance
difference, so the Lean does not certify it. The corollary's first inequality
`P{ĥ ≠ h**} ≤ ∑_h P{|M̂ − M**| ≥ Δ/2}` is proved with the non-strict event, as for Theorem 1
(Lean `cor1_selection_error_le`).

Two further points from the step-9 review, not settled here. The final display's second term
has `Δ²/(16U)² − δ̃`; substituting `Δ/2 − δ̃` for `Δ/2` in Theorem 1 gives `(Δ/2 − δ̃)²`-type terms
instead, so that term does not follow by substitution (the first term's `Δ/8 − δ̃` is a valid
weakening). And the union bound for `ĥ` against `h**` needs the gap of `M**`, while Theorem 1's
concentration is centered at `M*`. The statement also
writes `ĥ_n^{**}` for `h_n^{**}` (nit), and mixes `Δ` and `Δ_n`. Severity moderate.

### 6. Proposition 1: a signed bias called absolute (minor)

Proved: for `k ≥ 1`, `n ≥ 2k + 1`, `0 ≤ l ≤ 2k`, `h = l/(2k)` and `Y_i = α + βz_i + γe_i`,
`E τ̂_h − τ = γ(ρ_l − 1)` with `ρ_l = ∑_{r ≥ l}(r/k − 1)C(2k, r)/∑_{r ≥ l} C(2k, r)`. Since
`ρ_l ≤ 1` (equality only at `l = 2k`), the printed "absolute bias" is negative when `γ > 0` and
`l < 2k`; the absolute bias is `|γ|(1 − ρ_l)`. At `k = 1`, `l = 0`, `γ = 1` the printed value is
`−1` and the absolute bias is `1`. The proof's intermediate lines have slips (an extra division by
`|{x_i ≥ h}|`, `p^{2r}` for the probability `p^{2k}`), which the final line does not carry.
Severity minor: a sign slip.

### 7. Theorem 1's union bound and `Δ_n` (remark)

With `H = {h₁, h₂}`, `M*(h₁) = 0`, `M*(h₂) = 1`, `Δ = 1` and `M̂ ≡ 1/2`, no event
`|M̂(h) − M*(h)| > 1/2` occurs, yet an argmin of `M̂` that picks `h₂` is wrong. The bound holds
with `≥ Δ_n/2`, and with `> Δ_n/2` when the boundary events have probability zero
(`selection_error_le`, `selection_error_le_strict`). As printed, `Δ_n` includes `h = h'`; it is
read over `h ≠ h'`. The text's remark that `Δ_n ≥ min_{h,h'} |b*_n(h) − b*_n(h')|` does not
follow either, since `M* = b*² + v*`. Severity remark.

### Other slips (nit)

`γ* := argmin_γ E[Y − γe]` has no square; Proposition 5 writes `− M̂^b(h*) − M^b(h*)` for
`− (M̂^b(h*) − M^b(h*))`; the variance estimator's `π_ij^{10}` has `e_i` where `e_j` is meant.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (1), Eq. (7) | every unit has at least one neighbor | `e_i` divides by the degree | implied by the setting (every graph used has `d_i ≥ 1`) |
| Proposition 1 | `n ≥ 2k + 1`, `k ≥ 1` | the `2k` nearest neighbors are distinct | implied by the definition of the `k`-th power cycle |
| Proposition 1 | `l ≤ 2k` | `h = l/(2k) ≤ 1` | stated (`l = 0, …, 2k`) |
| Theorem 1 (union bound) | `Δ > 0` and `Δ ≤ |M*(h) − M*(h')|` for `h ≠ h'` | the gap the bound uses | stated (`Δ_n`, read over `h ≠ h'`) |
| Theorem 1 (strict form) | `P{|M̂(h) − M*(h)| = Δ/2} = 0` for each `h` | ties at the boundary | omitted by the paper (finding 7, remark) |
| Eq. (7) | `P{zᵢ = 1, eᵢ ≥ h} > 0` and `P{zᵢ = 0, eᵢ ≤ 1 − h} > 0` | the estimator divides by them; Lean's `x/0 = 0` makes a zero denominator silently give `0` | implied in the paper's settings (Bernoulli designs); Assumption 1 alone does not imply it for a general design |
| Corollary 1 (`abs_bias_sub_le`) | positive exposure probabilities `hπ1`, `hπ0` | division by `π¹ᵢ`, `π⁰ᵢ` | presupposed by the paper's HT estimator, not implied by Assumption 1 |
| Corollary 1 (`abs_bias_sub_le`) | a nonempty population (`[Nonempty U]`) | the bound `4δ` needs `δ ≥ 0`, which an empty population does not give | implied (`n ≥ 1`) |
| Corollary 1 (`cor1_selection_error_le`) | `Δ ≤ M**(h) − M**(h**)` for `h ≠ h**` | the gap of the true criterion | stated (`Δ`, read over `h ≠ h'`) |
| Corollary 1 (deterministic steps) | `|b**| ≤ U*`, `|M* − M**| ≤ δ̃` | the proof's inputs | stated (`U*`), and the second is the proof's unproved first line (finding 5) |

## What is formalized

Folder `ExperimentLib/Papers/ThiyageswaranMcCormickBrennan/`, namespace `ExperimentLib.TMB`.

- `Setting.lean`: the exposure `eᵢ` (`expo`), the outcome models of Eqs. (1) and (3)
  (`outcome`, `linOutcome`), the events and the estimator of Eq. (7) (`treatEvt`, `ctrlEvt`,
  `htH`, Core's `htExp`), the MSE criterion of Eq. (9) (`mse`, `IsMSEOptimal`), Assumptions 1 to
  3 (`Positivity`, `BoundedVariationPsi` through Mathlib's `BoundedVariationOn`,
  `BoundedFirstOrder`), the `k`-th power cycle (`powerCycle`, `card_powerCycle_N`: degree `2k`
  for `n ≥ 2k + 1`), Eq. (4)–(6) under the linear model (`gate_linOutcome`), and the expectation of
  the exposure HT estimator for arbitrary outcomes (`E_htExp_eq`).
- `CycleUnit.lean`: Proposition 1 for every `k ≥ 1`, `n ≥ 2k + 1`, `l ≤ 2k` (`cycleBias_eq`,
  the signed bias; `abs_cycleBias_eq`, the corrected absolute bias; `prop1_counterexample`) and
  the Proposition 2 counterexample (`cycleVar_pos`, `prop2_counterexample`, stated as
  `¬ Var =O[atTop] bound` along `n = m + 3`).
- `Cluster.lean`: the Proposition 3 counterexample on the 6-cycle with clusters `{0, 1, 2}` and
  `{3, 4, 5}` (`prop3_counterexample`: bias `−γ/3` against the printed `−γ`) and the
  Proposition 4 counterexample (`prop4_counterexample`, `¬ Lhs =Θ[atTop] Rhs` at `h = 0`).
- `Selection.lean`: Theorem 1's union bound with `≥ Δ/2` (`selection_error_le`) and with
  `> Δ/2` under null boundary events (`selection_error_le_strict`), proof step 3
  (`bias_sq_event_subset`), the failure of step 4 as a pointwise implication
  (`step_slope_counterexample`; the probability inequality fails in the mirror test only),
  Corollary 1's first inequality with `≥ Δ/2` around `M**` (`cor1_selection_error_le`), and its
  deterministic steps (`abs_bias_sub_le`, `abs_sq_sub_sq_le_deltaTilde`,
  `event_subset_of_close`, the last taking `|M* − M**| ≤ δ̃` as a hypothesis).
- Subject folder: `ExperimentLib/Statistics/DesignBased/FairCoinCount.lean` (new) gives the
  law of `(zᵢ, #treated in S)` under the fair-coin Bernoulli design
  (`bernUniform_half_E_unit_count`), which Proposition 1 needs for every `k`.
  `Var_pos_of_ne` moved from `Papers/ZiglerPapadogeorgou/DesignCLT.lean` to
  `Statistics/DesignBased/Variance.lean`; the Zigler and Papadogeorgou lemma now calls it, with
  its statement unchanged.

Verdicts: Eqs. (1), (3), (4), (7), (9) and Assumptions 1 to 3 `asStated`; Proposition 1
`corrected` (minor); Propositions 2 and 3 `falseCounterexample` (moderate); Proposition 4
`falseCounterexample` (minor, lowered at step 9); Theorem 1 and
Corollary 1 `partialProof` (moderate); Proposition 5 not formalized (remark).

## What is not formalized, and why

- **Proposition 3 in general.** The exact bias `−γ(1 − h)(d(1 − h) + 1)/(d + 1)` for every `k`
  and every number of clusters is checked only in the mirror test (`k ≤ 3`, two or three
  clusters). A counterexample at one instance refutes the printed claim, so the general formula
  was not needed for the verdict.
- **Proposition 2's and 4's exact variances.** The claims that `n Var` is constant once
  `n ≥ 4k + 2` and is not proportional to the printed brackets are checked in the mirror test
  only. The Lean counterexamples refute the displays without them.
- **The concentration half of Theorem 1 and Corollary 1.** The bounds have unspecified constants
  `c`, `C`, `c₁`, and rest on Ziemann et al. (2024, Theorem 3.1) for the least-squares slope
  under mixing and Shen et al. (2020, Theorem 2.1) for the variance estimator, whose hypotheses
  the paper asserts. Neither is upstream (see below). The appendix's `b*`, `v*` are not the bias
  and variance of `τ̂_h` (finding 4; mirror test only).
- **Proposition 5.** Its function classes and "double prediction" are not defined, the proof is a
  Donsker sketch for dependent data, and the claim is vacuous for finite `H`.

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`, files `2026-12-15-thiyageswaran-mccormick-brennan-{ht,binomial,argmin,concentration,misc}.txt`.

- **Exposure HT estimator and its expectation: present.** `ExperimentLib.htExp`, `expProb`,
  `expInd`, `gate` (`ExperimentLib/Core/Exposure/Exposure.lean`); Core's `E_htExp` needs the
  exposure specification to hold, which fails here (the threshold events are not
  exposure-correct), so `E_htExp_eq` restates the expectation without it (log `…-ht.txt`: terms
  `Horvitz.?Thompson`, `exposure mapping`, `fractional exposure`).
- **Fair-coin law of a unit and a neighbor count: absent as such.** Nearest: Mathlib
  `Finset.sum_powerset_apply_card` (sums over subsets by size, no design) and Causalean
  `bernoulliDesign` (no count law). Terms `binomial`, `sum_powerset_apply_card`, `card.?filter`,
  `Bernoulli design`, `number of treated` (log `…-binomial.txt`). Proved in
  `Statistics/DesignBased/FairCoinCount.lean` from `sum_powerset_apply_card`.
- **Power of a cycle graph: partial.** `JiangWang.cycleGraph` (`Papers/JiangWang/JiangWangCycle.lean`)
  is the plain cycle and lives in a paper folder; PaperLib's cycle graphs are `SimpleGraph`s, not
  `ExperimentLib.Graph`. Terms `cycle graph`, `circulant`, `power of a cycle` (log `…-misc.txt`).
- **Positive variance of a non-constant statistic: present** as
  `ZP.Var_pos_of_ne` (`Papers/ZiglerPapadogeorgou/DesignCLT.lean`), now moved to
  `ExperimentLib.Statistics.DesignBased.Var_pos_of_ne` (terms `Var_pos`, `variance (is
  )?positive`, log `…-misc.txt`).
- **Expectation monotonicity: present.** Causalean `FiniteDesign.E_mono`
  (`DesignBased/EdgeVarianceBound.lean`).
- **`O` and `Θ` against zero: present.** Mathlib `Asymptotics.isBigO_zero_right_iff`,
  `Asymptotics.isTheta_zero_right`.
- **Bounded variation: present.** Mathlib `BoundedVariationOn`.
- **Argmin selection consistency / union bound for a selected index: absent.** Terms `argmin`,
  `argmin` followed by `consistent` or `consistency` (one regex), `model selection`, `union bound`, `selection consistency` (log
  `…-argmin.txt`); the hits are optimization and Bayes-estimator results, none bounds
  `P{argmin M̂ ≠ argmin M}`.
- **Least-squares concentration under mixing (Ziemann et al. 2024): partial.** PaperLib has
  mixing coefficients and covariance inequalities (`Statistics/TimeSeries/Mixing.lean`,
  `MixingMoments.lean`, `Probability/Moments/SpatialMixing.lean`) but no least-squares
  concentration bound for dependent data; the `least squares` hits are numerical linear algebra
  and kriging. Terms `Ziemann`, `alpha.?mixing`, `learning with little mixing`,
  `least squares`, `Bernstein` (log `…-concentration.txt`). Not used, since the concentration
  half is not formalized.
- **Variance-estimator concentration (Shen et al. 2020): absent.** Terms `Shen`, `Bernstein`
  (log `…-concentration.txt`); the `Shen` hits are other authors (Finsler geometry, Legendre
  bases, Gabor frames).
- **Stochastic equicontinuity / Donsker for dependent data (Proposition 5): partial.**
  Causalean and PaperLib have stochastic-equicontinuity and bracketing files for i.i.d. empirical
  processes, not for network-dependent designs; terms `Donsker`, `bracketing`, `stochastic
  equicontinuity` (log `…-concentration.txt`). Not used, since Proposition 5 is not formalized.

Step-9 review search (log `~/data/experiment-lib/logs/upstream-search/2026-12-15-thiyageswaran-mccormick-brennan-review.txt`;
terms Azuma, Bernstein, concentration, dependency graph, Janson, Chernoff, weak or local
dependence, m-dependent, Stein-Chen, Aronow, Ugander, Leung, Donsker, empirical process,
stochastic equicontinuity, bracketing, mixing, exposure threshold, exposure mapping,
Horvitz-Thompson, argmin, model selection, Lepski, least-squares concentration, OLS). It confirms
the verdicts above and adds these nearby results, none used:

- **HT concentration: partial.** PaperLib `isSubgaussian_horvitzThompsonEst_rel`
  (`Statistics/SurveySampling/HorvitzThompson.lean`): sub-Gaussian HT tails for sampling
  without replacement, not network-dependent designs.
- **Dependent-data tools: partial.** PaperLib `Probability/Ergodic/WeakDependence.lean`
  (Rosenblatt alpha-mixing, m-dependence), `Probability/SteinMethod/DependencyGraph.lean` (a
  dependency-graph Stein bound, CLT-type rather than concentration),
  `Probability/Concentration/NegAssocChernoff.lean`; and in paper folders, so not importable
  here, `Papers/KojevnikovMarmerSong/SteinBound.lean`, `Papers/Leung2022`, `Papers/UganderYin`
  (candidates to move to a subject folder).
- **OLS under dependence: partial.** PaperLib `Statistics/HighDimensional/RandomDesignOLS.lean`
  is i.i.d. random-design OLS with sub-Gaussian quadratic forms, not Ziemann et al.
- **Proposition 5 tools: partial.** Causalean `AsymptoticEquicont`, `StochEquicontAt`
  (`Stat/EmpiricalProcess/Equicontinuity/Modulus.lean`), PaperLib
  `Statistics/Asymptotic/StochasticEquicontinuity.lean` and
  `Probability/EmpiricalProcess/Bracketing.lean`; all i.i.d. or non-network.
- **Argmin selection and exposure thresholds: absent.** The `argmin`, `model selection` and
  `Lepski` hits are optimization, Bayes-estimator and convex-argmin asymptotics; `exposure
  threshold` matches only exposure-mapping files (`Core/Exposure/ExposureMapping.lean`,
  Causalean `Variance/Conservative.lean`). Shen et al. (2020): no hit.

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline and the LaTeX
source (arXiv:2405.15887v2).

```yaml
- alias: "eq_1"
  label: "Eq. (1)"
  grade: "matched"
  back_translation: |
    For a finite-unit graph G, constant alpha, g : {0,1} → R, f : R → R and fixed residuals
    eps : U → R, unit i under assignment z has outcome alpha + g(z_i) + f(e_i) + eps_i, where
    e_i = (number of neighbors j of i with z_j = 1) / deg(i), i excluded from its own
    neighborhood. A unit with no neighbors gets e_i = 0 by Lean's x/0 = 0, a convention that
    never matters in the paper (every graph used has deg ≥ 1). f is defined on all of R, not
    only [0,1]; the paper evaluates it only on [0,1]. Residual boundedness is automatic on a
    finite population. This is the paper's definition with psi(z,e) = g(z) + f(e).
- alias: "eq_3"
  label: "Eq. (3)"
  grade: "matched"
  back_translation: |
    Same exposure e_i; unit i has outcome alpha + beta_i * 1{z_i = true} + gamma_i * e_i + eps_i
    with unit-specific beta, gamma, eps and a common alpha. This is the paper's linear model.
    (The paper's Eq. (4) prints alpha_i in one line; the Lean follows Eq. (1) and (3), which use
    a common alpha, and alpha cancels in tau either way.)
- alias: "eq_4"
  label: "Eq. (4)"
  grade: "regularity"
  back_translation: |
    For a finite graph in which every unit has at least one neighbor (deg i > 0 for all i) and
    any alpha, beta, gamma, eps: tau = (1/n) sum_i [Y_i(all treated) - Y_i(none treated)] equals
    (1/n) sum_i (beta_i + gamma_i). Y_i(1,1) is the linear-model outcome at z = all true, where
    e_i = 1, and Y_i(0,0) the outcome at z = all false, where e_i = 0. The only added hypothesis
    is deg i > 0, which the paper presupposes when it writes e_i as a fraction (outline
    reading for Eq. (1)). The Lean proves the closing identity; the definition of tau is Core's
    gate, which is the paper's first line.
- alias: "eq_7"
  label: "Eq. (7)"
  grade: "matched"
  back_translation: |
    For a finite design D on Omega, a unit assignment a : Omega → (U → Bool), a graph G, a
    threshold h and potential outcomes mu: tau_hat_h(omega) = (1/n) sum_i [ 1{z_i = 1, e_i ≥ h}
    / P{z_i = 1, e_i ≥ h} - 1{z_i = 0, e_i ≤ 1 - h} / P{z_i = 0, e_i ≤ 1 - h} ] * mu_i(z),
    where z = a(omega) is the realized assignment, so mu_i(z) is the observed Y_i, and P is the
    design probability. The sign and indicator structure match (7). A zero denominator gives 0
    by Lean's division convention, where the paper leaves the estimator undefined; Assumption 1
    and Bernoulli designs rule that out in the paper's settings, so no extra hypothesis is
    needed for the definition.
- alias: "eq_9"
  label: "Eq. (9)"
  grade: "matched"
  back_translation: |
    For any criterion M : H → R on a type of candidates, h* is IsMSEOptimal iff M(h*) ≤ M(h)
    for every h in H, i.e. h* is an argmin (any minimizer; ties allowed). The alias itself is
    the argmin predicate for an arbitrary criterion, so it is more general than the paper's
    h* := argmin_h MSE; the identification M = Bias^2 + Var is the separate definition mse
    ((E tau_hat - tau)^2 + Var tau_hat), which is the paper's decomposition. The paper's
    "argmin" as a single point is read as any minimizer (outline reading).
- alias: "prop_1"
  label: "Proposition 1"
  grade: "repair"
  back_translation: |
    For k ≥ 1, n ≥ 2k + 1, l in {0, ..., 2k}, h = l/(2k), any alpha, beta, gamma, unit-level
    Bernoulli(1/2) assignment on the k-th power of the n-cycle, outcomes
    Y_i = alpha + beta z_i + gamma e_i (no residual): the ABSOLUTE value of the bias of
    tau_hat_h, |E tau_hat_h - tau|, equals |gamma| * (1 - rho_l), where
    rho_l = sum_{r=l}^{2k} (r/k - 1) C(2k,r) / sum_{r=l}^{2k} C(2k,r). This is the corrected
    form of the printed claim (printed: the absolute bias is gamma * (rho_l - 1), which is
    negative for gamma > 0, l < 2k). The range of l is widened from "l = 0, 2, ..., 2k" to every
    l ≤ 2k, per the outline reading. Graded against the note's finding 6, not the printed text.
- alias: "prop_1_signed"
  label: "Proposition 1"
  grade: "repair"
  back_translation: |
    Same setting (k ≥ 1, n ≥ 2k + 1, l ≤ 2k, h = l/(2k), Bernoulli(1/2), linear outcomes):
    the SIGNED bias E tau_hat_h - tau equals gamma * (rho_l - 1) exactly, the paper's printed
    expression. So the printed value is true as a signed bias and false as an absolute bias.
    This is the repair's other half (what the printed formula does equal), graded against
    finding 6.
- alias: "prop_1_counterexample"
  label: "Proposition 1"
  grade: "counterexample"
  back_translation: |
    On the triangle (n = 3, k = 1) at l = 0 (h = 0) with gamma = 1 and any alpha, beta: the
    printed value gamma(rho_0 - 1) is -1, while the absolute bias |E tau_hat_h - tau| is 1. So
    the printed "absolute bias" is not the absolute bias. n = 3 meets n ≥ 2k + 1 and l = 0 is
    admissible under the outline reading (l = 0, ..., 2k); the argument does not use l = 0 in
    an essential way (any l below 2k with gamma positive gives a negative printed value). The cast
    ((0:N)/(2*1:N)) is 0 either way.
- alias: "prop_2_counterexample"
  label: "Proposition 2"
  grade: "counterexample"
  back_translation: |
    On the k = 1 power cycle (d = 2) with n = m + 3 units, unit-level Bernoulli(1/2), h = 1/2,
    alpha = 0, beta = -1, gamma = 2, p = 1/2: the sequence m → Var(tau_hat_h) (design variance)
    is not O(.) of the sequence m → (1/(n p^{dh})) [(alpha+beta+gamma dh)^2 +
    (alpha+beta+gamma d(1-h))^2 - 2 gamma h(1-h) d], as m → infinity. The displayed bound is
    identically 0 at these parameters, while the variance is positive for every n ≥ 3 (the
    all-treated assignment gives tau_hat > 0, the all-control one gives 0, and every assignment
    has probability 2^-n). It refutes "Var = O(display)" and a fortiori "Var proportional to
    the display" in the asymptotic-in-n reading of the outline; the paper states no regime.
- alias: "prop_3_counterexample"
  label: "Proposition 3"
  grade: "counterexample"
  back_translation: |
    On the 6-cycle with k = 1, two clusters {0,1,2} and {3,4,5} each treated by an independent
    fair coin (cluster size 2k + 1 = 3, units take their cluster's coin), h = 1/2 (in the
    claimed range h ≥ 1/2), outcomes alpha + beta z_i + gamma e_i: the bias E tau_hat_h - tau
    is -gamma/3, and for gamma ≠ 0 it differs from 2 gamma (h - 1) = -gamma. Two clusters on a
    cycle is the smallest instance of the outline's reading (at least two clusters, consecutive
    blocks). The Lean refutes equality and records the exact value; "approximately" has no
    tolerance in the paper, so the factor-of-three gap in the first conjunct is what carries
    the finding (the note's "ratio ≤ 1/2" reading). It is a single instance, not the
    all-parameters statement of finding 1.
- alias: "prop_4_counterexample"
  label: "Proposition 4"
  grade: "counterexample"
  back_translation: |
    Define L(n) = 1/(n p^2) (3d + 1 - 2dh)((beta + gamma h)^2 + (gamma(1-h))^2) and
    R(n) = beta^2 h^2 / (n p^{2h}). At d = 2, p = 1/2, h = 0, beta = 1, gamma = 0: L(n) = 28/n,
    R(n) = 0, and L is not Theta(R) as n → infinity (R is identically 0, L is positive). The
    display is a statement about two explicit functions of n, so this is the paper's equality
    "= Theta(...)" in the outline's reading (n → infinity, d, h, p, beta, gamma fixed). It
    relies on h = 0 being admissible (h = l/d with l = 0). At h = 0 the Theta has beta^2 h^2 = 0
    on the right, so a reader who excludes h = 0 would not be refuted; the note's finding 3
    states this.
- alias: "assumption_1"
  label: "Assumption 1"
  grade: "matched"
  back_translation: |
    For a finite design D and unit assignment a: for every unit i and each value r in {true,
    false}, D.Pr(a_i = r) > 0. This is "for all i and r in {0,1}, P(Z_i = r) > 0".
- alias: "assumption_2"
  label: "Assumption 2"
  grade: "matched"
  back_translation: |
    A function psi : {true,false} → (R → R) satisfies: for each z, e → psi z e has bounded
    variation on [0,1] (Mathlib's BoundedVariationOn on Icc 0 1). The paper says psi(z,e) "has
    bounded variation" on {0,1} x [0,1]; since z takes two values, variation only matters in e
    (outline reading). The predicate stands alone, not tied to a particular outcome function.
- alias: "assumption_3"
  label: "Assumption 3"
  grade: "matched"
  back_translation: |
    For a sequence of finite populations V n with graphs G n: there is a single constant C with
    |B_1(i)| ≤ C for every n and every unit i, where B_1(i) = {i} union N(i) is the closed
    neighborhood (Graph.cnbhd inserts i). This is "|B_1(i)| = O(1)" uniformly in n and i,
    the outline reading.
- alias: "thm_1_union_bound"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    For a finite design D, any criterion M* : H → R, any random criterion Mhat : Omega → H →
    R, a candidate h* with M*(h*) + Delta ≤ M*(h) for every h ≠ h* (a gap of at least Delta),
    and ĥ(omega) a pointwise minimizer of Mhat(omega, .): P{ĥ ≠ h*} ≤ sum_h P{|Mhat(h) -
    M*(h)| ≥ Delta/2}, with a NON-strict event. The paper's first inequality uses the strict
    event > Delta_n/2, whose probability is smaller or equal, so the Lean right side is larger:
    a weaker conclusion. The strict form is false at ties (outline finding 7), so the
    non-strict form is the nearest true statement. The hypotheses match the paper's setting
    (Delta_n is the minimal gap over h ≠ h', so the gap condition holds for the minimizer
    h*). The second inequality (the concentration bound with unspecified constants) is not
    stated.
- alias: "thm_1_union_bound_strict"
  label: "Theorem 1"
  grade: "extra hypothesis"
  back_translation: |
    Same hypotheses as thm_1_union_bound plus: for every h the boundary event
    {|Mhat(h) - M*(h)| = Delta/2} has D-probability zero. Conclusion: P{ĥ ≠ h*} ≤ sum_h
    P{|Mhat(h) - M*(h)| > Delta/2}, the printed first inequality. The paper does not assume
    the boundary events are null, and the printed inequality fails without it (finding 7), so
    this is the printed claim under an added hypothesis.
- alias: "thm_1_step_3"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    For reals bhat, bstar, U > 0, Delta > 0 with |bstar| ≤ U: if |bhat^2 - bstar^2| > Delta/4
    then (bhat - bstar)^2 > Delta/8 or (bhat - bstar)^2 > Delta^2/(16U)^2. This is the
    pointwise event inclusion behind the third inequality of the proof (A.7, step 3); it
    holds, and U > 0 and Delta > 0 are implied by the paper's use (U_n bounded below,
    Delta_n > 0). A proof step, not a version of Theorem 1.
- alias: "thm_1_step_4_fails"
  label: "Theorem 1"
  grade: "side result"
  back_translation: |
    It is false that for all reals gammahat, gammastar, W, w, x with 0 ≤ W ≤ 1, 0 ≤ w ≤ 1,
    x > 0: (gammahat W - gammastar w)^2 > x implies (gammahat - gammastar)^2 > x. Witness:
    gammahat = gammastar = 2, W = 1, w = 1/2, x = 1/2. This is the pointwise form of the
    proof's step 4 (bhat = gammahat W, b* = gamma* w); the probabilistic failure is by the
    mirror test, and the Lean only shows the deterministic implication is not available. A
    check on a proof step, not a version of Theorem 1.
- alias: "cor_1_union_bound"
  label: "Corollary 1"
  grade: "weaker"
  back_translation: |
    For a finite design D, the true criterion M** : H → R, a random criterion Mhat : Omega →
    H → R, a candidate h** with M**(h**) + Delta ≤ M**(h) for every h ≠ h** (a gap of at
    least Delta), and ĥ(omega) a pointwise minimizer of Mhat(omega, .): P{ĥ ≠ h**} ≤ sum_h
    P{|Mhat(h) - M**(h)| ≥ Delta/2}. This is the corollary's first inequality with the
    non-strict event in place of the printed > Delta/2, which can only enlarge the right side,
    so it is weaker than the printed claim; the strict form fails at ties as in Theorem 1
    (finding 7). The second inequality (the concentration bound with delta-tilde) is not
    stated. Graded by the implementing agent at the lead's request (the alias was added after
    the back-translation review); the Lean statement is `selection_error_le` at M**.
- alias: "cor_1_bias"
  label: "Corollary 1"
  grade: "weaker"
  back_translation: |
    For a finite design D with unit assignment a, exposure events sigma1, sigma0 with positive
    probabilities for every unit (pi^1_i, pi^0_i > 0), a nonempty population, and two outcome
    families mu, nu with |mu_i(z) - nu_i(z)| ≤ delta for every unit and every assignment z:
    the biases (E tau_hat - tau) computed under mu and under nu differ by at most 4 delta.
    This is the corollary's bias step |b* - b**| ≤ 4 delta, with b the HT bias under a fixed
    estimator, from sup_e |f(e) - gamma* e| ≤ delta (mu - nu = f(e) - gamma* e plus matching
    terms). The positivity hypotheses are the paper's presupposition for the HT estimator. The
    corollary's own claim (P{ĥ ≠ ĥ**} ≤ sum_h P{|Mhat - M**| > Delta/2} ≤ the concentration
    bound) is not stated by any alias; this is the deterministic bias component, under the
    HT-bias reading of b (the appendix's printed b* averages exposures uniformly and is not the
    HT bias, finding 4).
- alias: "cor_1_sq_bias"
  label: "Corollary 1"
  grade: "side result"
  back_translation: |
    For reals bs, bss, delta, U with |bs - bss| ≤ 4 delta and |bss| ≤ U:
    |bs^2 - bss^2| ≤ 16 delta^2 + 8 delta U. This is the arithmetic of the proof's display
    (delta-tilde = 16 delta^2 + 8 delta U*), correcting the printed (b* - b**)(b* - b**) to
    (b* - b**)(b* + b**). A proof step.
- alias: "cor_1_triangle"
  label: "Corollary 1"
  grade: "side result"
  back_translation: |
    For reals Mhat, Ms, Mss, Delta, deltatilde with |Ms - Mss| ≤ deltatilde and
    |Mhat - Mss| > Delta/2: |Mhat - Ms| > Delta/2 - deltatilde. The triangle step. It takes
    |M* - M**| ≤ deltatilde as a hypothesis, which the paper's proof derives from the bias
    bounds only by dropping the variance difference (finding 5), so the Lean does not
    certify that hypothesis. A proof step, not a version of Corollary 1.
```

## Proof sketches

```yaml
- label: "Eq. (1)"
  sketch: |
    A definition: `outcome G α g f ε i z = α + g (z i) + f (expo G z i) + ε i`, where `expo G z i`
    is the treated share `nbrCount G true z i / deg i` of the neighbors of `i` (`i` excluded).
    Nothing is proved. The reading that every unit has a neighbor is used wherever `expo` is
    divided out (`gate_linOutcome`).
- label: "Eq. (3)"
  sketch: |
    A definition: `linOutcome G α β γ ε i z = α + β i · 1{z i} + γ i · expo G z i + ε i`, the
    special case of `outcome` with `g(z) = β z` and `f(e) = γ e`. Nothing is proved.
- label: "Eq. (4)"
  sketch: |
    `gate_linOutcome` evaluates the all-treated and all-control assignments. Under the full
    treatment `nbrCount = deg`, so `expo = 1`; under no treatment `nbrCount = 0`, so `expo = 0`.
    The linear model then gives `Y_i(1,1) − Y_i(0,0) = β_i + γ_i` (the `α` and `ε` terms cancel), and
    averaging over units gives `τ = (1/n) ∑ (β_i + γ_i)`. It needs `deg i > 0` to divide by
    the degree.
- label: "Eq. (7)"
  sketch: |
    A definition: `htH` is Core's exposure estimator `htExp` with the treated event
    `{z_i = 1, e_i ≥ h}` and the control event `{z_i = 0, e_i ≤ 1 − h}`, each divided by its design
    probability `expProb`. Its expectation for arbitrary outcomes is `E_htExp_eq`: expand the
    sum and use linearity of `E` (`E_sum`, `E_const_mul`, `E_mul_const`). That lemma needs no
    exposure specification, which Core's `E_htExp` does.
- label: "Eq. (9)"
  sketch: |
    A definition: `IsMSEOptimal M hs` says `M hs ≤ M h` for every candidate `h`; with
    `M = mse D (htH ...) τ`, where `mse = (E τ̂ − τ)² + Var τ̂`, it is the paper's
    `argmin Bias² + Var`. A minimizer need not be unique; Theorem 1 supplies uniqueness through
    the gap `Δ_n > 0`.
- label: "Assumption 1"
  sketch: |
    `Positivity D a` says `0 < D.Pr (a ω i = r)` for every unit `i` and arm `r`. It is a
    definition. Proposition 2's counterexample uses the stronger fact, proved from the fair-coin
    design, that every assignment has probability `2^{-n} > 0` (`bernUniform_half_p`).
- label: "Assumption 2"
  sketch: |
    `BoundedVariationPsi ψ` says that for each arm `z` the function `e ↦ ψ z e` has bounded
    variation on `[0, 1]` in Mathlib's sense (`BoundedVariationOn`). A definition. The
    two-valued `z` makes variation meaningful only in `e`.
- label: "Assumption 3"
  sketch: |
    `BoundedFirstOrder V G` says that along the graph sequence the closed neighborhood
    `cnbhd i` has at most `C` elements, `C` independent of `n` and `i`. A definition; the
    paper's `|B_1(i)| = O(1)` is read as uniform in both.
- label: "Proposition 1"
  sketch: |
    For `n ≥ 2k + 1` each node has `2k` neighbors (`card_powerCycle_N`), so
    `e_i = cnt/(2k)` with `cnt` the treated-neighbor count and the events become
    `{z_i = 1, cnt ≥ l}` and `{z_i = 0, cnt ≤ 2k − l}` (`treatEvt_iff`, `ctrlEvt_iff`). Under fair
    coins `z_i` is independent of `cnt ~ Bin(2k, 1/2)` (`bernUniform_half_E_unit_count`), so
    both exposure probabilities equal `2^{-(2k+1)} ∑_{r ≥ l} C(2k, r)` (the control one after
    reflecting `m ↦ 2k − r`, `sum_choose_reflect`). Each unit's term of `E τ̂_h` is then
    `β + γ ρ_l` (`unit_term`), with `ρ_l = ∑_{r ≥ l}(r/k − 1) C(2k, r) / ∑_{r ≥ l} C(2k, r)`,
    and subtracting `τ = β + γ` (`gate_linOutcome`) gives `E τ̂_h − τ = γ(ρ_l − 1)` (`cycleBias_eq`).
    So the printed value is the signed bias; since `ρ_l ≤ 1` (`prop1Ratio_le_one`) the absolute
    bias is `|γ|(1 − ρ_l)` (`abs_cycleBias_eq`). The counterexample is `k = 1`, `l = 0`, `γ = 1`
    on the triangle, where `ρ_0 = 0`: printed `−1`, absolute bias `1`. The Lean route avoids
    the printed proof's slips (an extra division by the number of exposure values, `p^{2r}` for
    `p^{2k}`) by working with the exact binomial law.
- label: "Proposition 2"
  sketch: |
    Counterexample at `k = 1`, `h = 1/2`, `α = 0`, `β = −1`, `γ = 2`, where the printed bracket is
    `1 + 1 − 2 = 0` for every `n`, so `prop2Bound` is identically zero (`norm_num`) and
    `isBigO_zero_right_iff` turns `Var = O(0)` into `Var = 0` eventually. Against that, the
    all-treated assignment puts every unit in its treated event with outcome `α + β + γ = 1`, so
    `τ̂_h = (1/n) ∑ 1/π_i^1 > 0`, and the all-control assignment puts every unit in its control
    event with outcome `α = 0`, so `τ̂_h = 0`. Both have probability `2^{-n} > 0` and differ, so
    `Var_pos_of_ne` (moved to `Statistics/DesignBased/Variance.lean`) gives `Var τ̂_h > 0` for
    every `n ≥ 3` (`cycleVar_pos`). The printed proof says "considering the dominating terms"
    and gives no route to the bound, so there is no step to compare; the Lean refutes the
    statement at one parameter point.
- label: "Proposition 3"
  sketch: |
    Counterexample on the 6-cycle (`k = 1`) with clusters `{0, 1, 2}` and `{3, 4, 5}`, two
    cluster coins, `h = 1/2`. `expo_cluster` (from `nbrCount_cluster`, by `decide`) gives
    `e_i = (a + b)/2` for the boundary units `0, 2, 3, 5` and `e_i = a` or `b` for the interior
    units `1, 4`. The interior units are unbiased. For a boundary unit both events hold for
    either value of the other coin, with probability `1/2` each, so each conditional mean
    averages `b ∈ {0, 1}` and the unit's bias is `−γ/2`. Averaging over six units gives
    `−γ/3`, which `simp` and `norm_num` verify by summing the four coin pairs
    (`prop3_counterexample`); the printed `2γ(h − 1) = −γ`. The note's general formula
    `−γ(1 − h)(d(1 − h) + 1)/(d + 1)` is not proved in Lean. The printed proof's last line
    `O(2γ(h − 2))` disagrees with its own statement.
- label: "Proposition 4"
  sketch: |
    Counterexample to the `Θ` equality of the display at `d = 2`, `p = 1/2`, `h = 0`, `β = 1`,
    `γ = 0`. The right side `β² h² / (n p^{2h})` is identically `0` because of the factor `h²`,
    and `isTheta_zero_right` says `f = Θ(0)` exactly when `f` is eventually `0`. The left side is
    `(1/(n p²))(3d + 1 − 2dh)[(β + γh)² + (γ(1 − h))²] = 28/n > 0` for every `n > 0`
    (`prop4_counterexample`). The statement refuted is the arithmetic of the display, not the
    variance of a design: the claim that the variance is proportional to the left side is
    checked only in the mirror test. The printed proof ("considering the dominating terms")
    does not reach the `Θ` equality.
- label: "Theorem 1"
  sketch: |
    Only the deterministic parts are in Lean. First inequality (`selection_error_le`): if
    `ĥ ≠ h*` and every `|M̂(h) − M*(h)| < Δ/2`, then `M̂(ĥ) > M*(ĥ) − Δ/2 ≥ M*(h*) + Δ/2 > M̂(h*)`,
    contradicting that `ĥ` minimizes `M̂`; so some deviation is `≥ Δ/2`, the indicator of
    `{ĥ ≠ h*}` is at most the sum of the indicators, and `E_mono` finishes. The printed strict `>`
    needs the boundary events `|M̂ − M*| = Δ/2` to be null (`selection_error_le_strict`, split
    `≥` into `>` plus `=`); a tie at exactly `Δ/2` is a counterexample otherwise. Step 3
    (`bias_sq_event_subset`): write `b̂² − b*² = d(d + 2b*)` with `d = b̂ − b*` and
    `|b*| ≤ U`, so `|b̂² − b*²| ≤ d² + 2U|d|`, which is `≤ Δ/4` when `d² ≤ Δ/8` and `|d| ≤ Δ/(16U)`.
    Step 4 (`b̂ − b* = (γ̂ − γ*)·w`) is not a valid inclusion even for weights in `[0, 1]`
    (`step_slope_counterexample`, a universally quantified real inequality); the actual failure
    is in the mirror test: with `β = 0` on the 7-cycle `γ̂ = γ*` whenever the exposures vary,
    while `b̂ = γ̂ W(Z)` has a random HT weight `W(Z)` and `b*` a fixed one. The concentration
    bounds for `γ̂` and `v̂` (Ziemann et al., Shen et al.) are not formalized.
- label: "Corollary 1"
  sketch: |
    The first inequality is proved with non-strict events (`cor1_selection_error_le`, Theorem
    1's `selection_error_le` at the true criterion `M**`). Three deterministic steps of the second
    are proved; the concentration bound is not. (1) If two outcome
    models differ by at most `δ` everywhere, each treated and control HT term moves by at most `δ`
    (`E_mono` against `±δ·1{event}` and division by the positive exposure probability), and the two
    `gate` terms move by at most `δ` each, so the biases differ by at most `4δ`
    (`abs_bias_sub_le`). (2) With `|b* − b**| ≤ 4δ` and `|b**| ≤ U*`, the identity
    `b*² − b**² = (b* − b**)((b* − b**) + 2b**)` gives `|b*² − b**²| ≤ 16δ² + 8δU* = δ̃`
    (`abs_sq_sub_sq_le_deltaTilde`). (3) The triangle inequality turns `|M̂ − M**| > Δ/2` and
    `|M* − M**| ≤ δ̃` into `|M̂ − M*| > Δ/2 − δ̃` (`event_subset_of_close`). The printed proof sets
    `|M* − M**| = |b*² − b**²|`, which drops the variance difference `|v* − v**|`; the Lean
    carries `|M* − M**| ≤ δ̃` as a hypothesis, so that gap is not hidden. The final bound
    additionally rests on Theorem 1's concentration half, which is not formalized.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.ThiyageswaranMcCormickBrennan.Paper`:
  passes, no `sorry`.
- `scripts/axcheck.sh ThiyageswaranMcCormickBrennan`: 22/22 aliases use only `propext`,
  `Classical.choice`, `Quot.sound`. `scripts/axcheck.sh ZiglerPapadogeorgou`: 107/107 after the
  `Var_pos_of_ne` move.
- `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_thiyageswaran_mccormick_brennan.py -q`: 24 passed.
- `scripts/check-outline-coverage.py --require`, `scripts/check-note-outline.py --require`,
  `scripts/check-grades.py --require`, `scripts/check-sketches.py --require` and `typos`: clean.
- Step 9: re-derivation review (all findings confirmed, Proposition 4 lowered to minor) and
  back-translation grades, applied 2026-12-15.

## Upstream results used

- Mathlib: `Finset.sum_powerset_apply_card`, `Finset.sum_powerset_insert`,
  `Finset.sum_range_reflect`, `Nat.choose_symm`, `Asymptotics.isBigO_zero_right_iff`,
  `Asymptotics.isTheta_zero_right`, `BoundedVariationOn`.
- Causalean: `FiniteDesign` and its linearity lemmas, `FiniteDesign.E_mono`.
- ExperimentLib: `htExp`, `expProb`, `expInd`, `gate`, `nbrCount`, `Graph`
  (`Core/Exposure/Exposure.lean`), `bernUniform` (`Statistics/DesignBased/Designs.lean`).
