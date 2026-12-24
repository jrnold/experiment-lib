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
Proposition 1 holds, up to its sign. The other three toy formulas are false as printed; corrected
forms are proved for every `k`. The printed proofs of Theorem 1 and Corollary 1 have gaps, but both
inequalities of each hold, by a different argument, with a constant `c` that may depend on the
degree bound (and, for cluster randomization, with clusters of bounded size).

1. **Proposition 3 is false (moderate).** Under cluster randomization with clusters of `2k + 1`
   consecutive units, the bias at `h = l/d ≥ 1/2` is exactly
   `−γ(1 − h)(d(1 − h) + 1)/(d + 1)`, independent of `n`, not "approximately `2γ(h − 1)`". The
   printed value is at least twice the true bias in absolute value for every `k` and every
   `h ∈ [1/2, 1)`. At `k = 1`, `h = 1/2` the bias is `−γ/3` against the printed `−γ`. Proved in
   Lean for every `k ≥ 1`, `m ≥ 2` clusters and `l ≤ 2k`, with the counterexample at `k = 1`.
2. **Proposition 2 is false (moderate).** The printed variance order
   `O((1/(n p^{dh}))[(α + β + γdh)² + (α + β + γd(1 − h))² − 2γh(1 − h)d])` has a bracket that
   vanishes (or is negative) at admissible parameters: at `k = 1`, `h = 1/2`, `α = 0`, `β = −1`,
   `γ = 2` it is `0`, while the HT variance is positive for every `n ≥ 3`, so the variance is
   not `O(0)`. Verified in Lean. That instance is an edge case but a fair one; the stronger
   evidence is that the variance is not proportional to the bracket at generic parameters: at
   `(α, β, γ) = (0, 1, 0)` and `(0, 0, 1)` the exact `n Var` is the same while the brackets are
   `2` and `1`, and at `(1, 0, 0)` the bracket is `2` with a different `n Var` (mirror test
   only). The mirror test also shows that `n Var` is constant in `n` once `n ≥ 4k + 2`.
   Corrected bound, proved in Lean: `Var ≤ 4(d + 1)²(|α| + |β| + |γ|)²/(n p^{dh})`. The printed
   order in `n` holds for fixed parameters whenever the bracket is not zero, in absolute value.
3. **Proposition 4's formula omits `α`, and its display fails at an edge (moderate).** At
   `β = γ = 0` the printed expression is zero while the variance is positive for every `α ≠ 0`,
   so the variance is not proportional to it (proved in Lean for every `k ≥ 1`, `m ≥ 2` and
   `h = l/(2k)`). Corrected bound, proved in Lean:
   `Var ≤ 4(2d + 1)(|α| + |β| + |γ|)²/(n p²)`, linear in the degree. The display equates
   `(1/(np²))(3d + 1 − 2dh)[(β + γh)² + (γ(1 − h))²]` with `Θ(β²h²/(np^{2h}))`. For fixed
   `0 < h ≤ 1` and `β ≠ 0` both sides are `Θ(1/n)` and the equality holds trivially (proved in
   Lean), unless `h = 1` and `γ = −β`; it fails at
   `h = 0` (admissible), where the left side is a positive multiple of `1/n` and the right side is
   `0`, and at `β = 0`, `γ ≠ 0`. Verified in Lean at `h = 0`; this refutes the display's
   arithmetic, not a design variance. The proportionality claim also fails at `α = 0`: for `k = 1` with three
   clusters the exact `n Var` is the same at `h = 0` and `h = 1/2` while the left side differs
   (mirror test only).
4. **Theorem 1 holds, but not by the printed proof (moderate, verified).** The proof passes from
   `(b̂ − b*)² > x` to `(γ̂_n − γ*_n)² > x`, but `b̂ = γ̂_n W(Z)` carries a random HT weight
   `W(Z)` and `b* = γ*_n w*` a deterministic one, so the events are not nested: with `β = 0` the
   regression slope is exact and the second event is empty, while the first has probability one (mirror test,
   7-cycle), also when `b*` is replaced by the true HT bias `γ* E W(Z)`. The appendix's `b*` and `v*` are also not the bias and
   variance of `τ̂_h`: `b*` averages `1 − x` uniformly over the possible exposure values instead
   of weighting by their probabilities, and `v*` replaces the random `Y_i` on the exposure event by
   an average outcome (both differ from the exact values in the mirror test). The printed
   proof also rests on two cited concentration results whose hypotheses are asserted rather than
   checked. Lean proves both inequalities, with the non-strict events of item 7, for unit and
   cluster randomization by another route: McDiarmid's inequality for `W(Z)` and for the averages
   in `γ̂_n`, and `O(1/n)` bounds on `v̂` and `v*`. The constant `c` may depend on `d_max` (or
   `s_max`), so the printed dependence of the rate on the degree is not established, and the
   cluster form assumes clusters of at most `κ` units.
5. **Corollary 1's proof drops the variance difference (moderate, verified).** Its first line
   writes `|M*_n(h) − M**_n(h)| = |b*_n(h)² − b**_n(h)²|`, which assumes that the variance under
   the best linear fit equals the true variance. For a nonlinear `f` they differ. The rest of the
   arithmetic (`|b*² − b**²| ≤ (b* − b**)² + 2U*|b* − b**|` and the triangle inequality) is right
   and is proved in Lean, as is the corollary's first inequality with `≥ Δ/2` around `M**`. The
   Lean triangle step takes `|M* − M**| ≤ δ̃` as a hypothesis, which the paper gets only by
   dropping the variance difference. The corollary's two inequalities are proved in Lean by the
   route of item 4, which bounds `v̂ − v**` directly by `O(1/n)`.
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
8. **Under cluster randomization the rule can fail for a linear model (moderate).** The regression
   of §3 is of the outcome on the exposure alone, and clustering correlates `z_i` with `e_i`, so
   `γ*` absorbs part of the direct effect. On the cycle with clusters of three and
   `Y_i = α + βz_i + γe_i`, `γ* = γ + β`. The remark after Corollary 1, that the estimator is
   optimal with high probability when `f(x) = γx`, then fails: at `α = 0.4`, `β = −1`, `γ = 1` with
   13 clusters, the rule picks the non-optimal of `h = 1/2` and `h = 1` with probability `0.93`.
   Verified by enumeration (mirror test), not in Lean. No numbered result is contradicted.

Proposition 5 is proved only for a finite `H`, the paper's setting in §4, where it is trivial: the
supremum is over an empty set once `δ` is below the spacing of `H`, and the empty supremum is read
as `0`. Its function classes and "double prediction" are not defined, and its proof, a sketch
through Donsker conditions for dependent data, is not formalized.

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
    meaning: "bias and variance under the best linear fit (b*, v*), and the true bias (b**); Appendix A.4 writes b* with uniform averages over the possible exposures X_i, which is not the HT bias (finding 4)"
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
carries the finding, since "approximately" has no tolerance); Lean `clusterCycleBias_eq` (every
`k ≥ 1`, `m ≥ 2`, `l ≤ 2k`: the bias is `−γ t(t + 1)/(2k(2k + 1))` with `t = min(k, 2k − l)`),
`clusterCycleBias_eq_of_half_le` (the display above), `two_mul_abs_clusterCycleBias_le` (the factor
of two), and `prop3_not_approx` (the printed value is off by at least `|γ|(1 − h)` for every
number of clusters); mirror test
`test_prop3_exact_bias` (`k ≤ 3`, two or three clusters, every `l ≥ k`) and
`test_prop3_printed_at_least_twice`, `test_cluster_general_forms`. The step-9 review re-derived it independently (`k = 1` with two and three clusters,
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

Repair: `Var τ̂_h ≤ 4(d + 1)²(|α| + |β| + |γ|)²/(n p^{dh})` for every `k ≥ 1`, `n ≥ d + 1` and
`l ≤ d`. Each exposure event has probability at least `p^{dh + 1}`, so each HT term has second
moment at most a multiple of `1/p^{dh}`, and a term is correlated with at most `(d + 1)²` others.
The factor `1/(n p^{dh})` is the paper's; the bracket is not recovered.

Checked: Lean `prop2_counterexample`, `cycleVar_le`, `cycleVar_isBigO_prop2Bound`; mirror test
`test_prop2_corrected_bound`, `test_prop2_counterexample`,
`test_prop2_n_var_constant`, `test_prop2_not_proportional`, `test_prop2_not_proportional_generic`
(the generic-parameter failure is in the mirror test only).

### 3. Proposition 4: the formula omits `α`, and the `Θ` equality fails at `h = 0` (moderate)

The printed variance does not involve `α`. At `β = γ = 0` it is zero for every `n`, `d`, `p` and
`h`, while `τ̂_h` is `α` times a non-constant statistic, so its variance is positive for `α ≠ 0`
(Lean `prop4_variance_counterexample`, every `k ≥ 1`, `m ≥ 2`, `l ≤ 2k`). Repair (Lean
`clusterCycleVar_le`): `Var τ̂_h ≤ 4(2d + 1)(|α| + |β| + |γ|)²/(n p²)`, since each unit reads at most
two cluster coins and each coin is read by at most `2d + 1` units. This is linear in the degree, as
the paper says after the proposition.

The display is a separate claim. `h = 0` is admissible (`h = l/d`, `l = 0, …, d`). There the left side is
`(3d + 1)(β² + γ²)/(np²)`, positive unless `β = γ = 0`, and the right side `β²h²/(np^{2h})` is
`0`. A positive multiple of `1/n` is not `Θ(0)`. The same happens at `h = 1/2` with `β = 0`,
`γ ≠ 0`. For fixed `h > 0` and `β ≠ 0` both sides are `Θ(1/n)` and the equality holds trivially,
so the Lean counterexample is an edge case of an illustrative display, and it refutes the
display's arithmetic, not a statement about a design variance. The proportionality claim also
fails at `α = 0`: for `k = 1` with three clusters the exact `n Var` is the same at `h = 0` and `h = 1/2`
(`3`, `10/3`, `37/3` for `(β, γ) = (1, 0), (0, 1), (1, 1)`), while the left side differs (`7`
against `5`, `7` against `5/2`, `14` against `25/2`, in units of `1/(np²)`). Step 9
of the first check graded this minor, when only the edge case of the display was refuted in Lean. It
is moderate since the backport of the general results: the variance formula itself is wrong for
every `α ≠ 0` with `β = γ = 0`, the same kind of error as in Proposition 2.

Checked: Lean `prop4_counterexample`, `prop4_variance_counterexample`, `clusterCycleVar_le`,
`prop4_display_isTheta`; mirror test `test_cluster_general_forms`, `test_prop4_theta_fails_at_h0`,
`test_prop4_not_proportional`, `test_prop4_same_variance_at_h0_and_half` (the last two in the
mirror test only).

### 4. Theorem 1: the proof's reduction to the regression slope is invalid (moderate)

The proof's chain is (Appendix A.5):

1. `P{ĥ ≠ h*} ≤ ∑_h P{|M̂(h) − M*(h)| > Δ_n/2}` (union bound; see finding 7);
2. `≤ D(P{|b̂² − b*²| > Δ_n/4} + P{|v̂ − v*| > Δ_n/4})` (correct);
3. `P{|b̂² − b*²| > Δ_n/4} ≤ P{(b̂ − b*)² > Δ_n/8} + P{(b̂ − b*)² > Δ_n²/(16U_n)²}` (correct,
   using `|b*| ≤ U_n`; proved in Lean as `bias_sq_event_subset`);
4. `P{(b̂ − b*)² > x} ≤ P{(γ̂_n − γ*_n)² > x}` (invalid);
5. concentration of `γ̂_n` [Ziemann et al. 2024, Theorem 3.1] and of `v̂` [Shen et al. 2020,
   Theorem 2.1].

Step 4 would need `b̂ − b* = (γ̂_n − γ*_n)·w` with `|w| ≤ 1`. But
`b̂ = γ̂_n W(Z)` with `W(Z) = (1/n)∑_i [(1 − e_i)1{A_i}/π_i^1 + e_i 1{B_i}/π_i^0]`, a random HT
sum, while (Appendix A.4) `b* = γ*_n w*` with a deterministic `w*`. So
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

The two cited theorems have hypotheses (blocking for `γ̂`, Fourier conditions for `v̂`) that are
asserted to hold, not checked.

The conclusion holds by another argument (Lean `theorem1_unit`, `theorem1_cluster`). Each of
`W(Z)` and the averages of `e_i`, `Y_i`, `e_i²`, `e_i Y_i` is an average of bounded statistics
that read boundedly many independent coins, so McDiarmid's inequality bounds its deviation. The
exposure's variance, pooled over the units and the design, is bounded away from zero, so `b̂ = γ̂_n W(Z)` is
close to `b*` when those averages are close to their means. For the variance, `v̂` and `v*` are both
`O(1/n)` for every assignment, so no concentration result is needed. What the Lean does not
establish:

- the constant `c` may depend on `p`, `α`, `g`, `f`, the residual bound, and `d_max` (or `s_max`
  and the cluster-size bound), so the printed dependence of the rate on `d_max` or `s_max` is not
  shown;
- the first inequality is with `≥ Δ/2` (finding 7);
- the cluster form assumes clusters of at most `κ` units, which the paper does not state.

The third term of the maximum is not needed: the bound holds with the first two terms, so it holds
for all values of `C`, `A_{n,2}` and `M_{n,2}`. Severity moderate: the main theorem's proof does not
establish it, but its conclusion survives in this form.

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

Two further points from the step-9 review, about the printed proof. The final display's second term
has `Δ²/(16U)² − δ̃`; substituting `Δ/2 − δ̃` for `Δ/2` in Theorem 1 gives `(Δ/2 − δ̃)²`-type terms
instead, so that term does not follow by substitution (the first term's `Δ/8 − δ̃` is a valid
weakening). And the union bound for `ĥ` against `h**` needs the gap of `M**`, while Theorem 1's
concentration is centered at `M*`. Lean `corollary1_unit` and `corollary1_cluster` prove both of
the corollary's inequalities with the printed `δ̃` in each exponent, `Δ` the gap of `M**`, and the
constants read as in finding 4. The Lean bounds `v̂ − v**` directly by `O(1/n)`, so `v*` does not
enter. The statement also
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

### 8. Cluster randomization: the rule can fail for a linear model (moderate)

`γ̂` and `γ*` regress the outcome on the exposure alone (§3). Under unit randomization `z_i` and
`e_i` are independent, so for a linear model `γ* = γ`. Under cluster randomization they are
correlated. On the 6-cycle with two clusters of three, `Cov(z_i, e_i) = Var(e_i) = 1/6` over the
design and the units, so `Y_i = α + βz_i + γe_i` has `γ* = γ + β`. The outcomes behind `M*`,
`α + βz_i + γ*e_i`, then count `β` twice: they are not the least-squares fit of the outcome on
`(z_i, e_i)`, and `M*` differs from the true mean squared error although the model is linear.

The paper says after Corollary 1 that if `f(x) = γx` on `[0, 1]`, then "with high probability for
large n, our estimator is optimal", and the corollary covers cluster designs. This fails when
`γ + β = 0`. Then `γ*` is `0`, so the estimated bias is near `0`, while the true bias at `h = 1/2`
is `−γ/3` for every number of clusters (finding 1) and is `0` at `h = 1`. The rule compares
variances only, and prefers `h = 1/2`. At `α = 0.4`, `β = −1`, `γ = 1`, `k = 1` and
`H = {1/2, 1}`, with 13 clusters the true mean squared errors are `0.169` and `0.137`, and `M̂`
picks `h = 1/2` with probability `0.93` (`0.91` with 10 clusters). The argument for large `n` is a
sketch; the finite cases are enumerated.

This does not contradict Theorem 1, which is about `M*`, or Corollary 1, whose `δ` must be at least
`|β|` here. It limits what both say about cluster designs. Regressing on `z_i` and `e_i` together
would remove this source of error. Severity moderate: a stated consequence of the main result is
wrong for one of the two designs. Checked: mirror tests `test_cluster_slope_absorbs_direct_effect`
and `test_cluster_rule_picks_non_optimal_threshold` (the second in floating point); not in Lean.

### Other slips (nit)

`γ* := argmin_γ E[Y − γe]` has no square; Proposition 5 writes `− M̂^b(h*) − M^b(h*)` for
`− (M̂^b(h*) − M^b(h*))`; the variance estimator's `π_ij^{10}`, `π_ij^{11}`, `π_ij^{01}`, and `π_ij^{00}` have `e_i` where `e_j` is meant.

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
| Propositions 2 to 4 (general forms) | `k ≥ 1`; `n ≥ 2k + 1`, or `n = m(2k + 1)` with `m ≥ 2` | the power cycle and its blocks | implied by the setting (outline readings) |
| Proposition 2 (`cycleVar_isBigO_prop2Bound`) | the bracket is not zero | the printed bound is `0` otherwise | omitted by the paper (finding 2) |
| Proposition 4 (`prop4_display_isTheta`) | `0 < h ≤ 1`, `β ≠ 0`, and not both `h = 1` and `γ = −β` | one side is `0` otherwise | omitted by the paper (finding 3) |
| Theorem 1, Corollary 1 (full bounds) | `0 < p < 1`, residuals bounded by `E₀`, degrees between `1` and `d_max` | bounded HT terms | stated (Assumptions 1 and 3, Eq. (1)); a neighbor for every unit is implied |
| Theorem 1, Corollary 1 (full bounds) | `h ≤ 1` for `h ∈ H`, and `|H| ≥ 2` | the exposure events have positive probability; the gap is a minimum over pairs | implied (`h ∈ [0, 1]`, `Δ_n` over `h ≠ h'`) |
| Theorem 1, Corollary 1 (full bounds) | `c` may depend on `p, α, g, f, E₀` and `d_max` (or `s_max`, `κ`) | the proof's constants grow with the locality of the design | weaker than printed: the rate's dependence on `d_max`, `s_max` is not established (finding 4) |
| Theorem 1, Corollary 1 (full bounds) | `γ̂ = 0` when the exposure does not vary across units | the least-squares slope is undefined there | a convention for a case the paper leaves open |
| Theorem 1, Corollary 1 (cluster forms) | clusters of at most `κ` units | a coin is read by its whole cluster | added; the paper bounds only the edges between clusters |
| Theorem 1, Corollary 1 (cluster forms) | `s_max` is at least the number of edges from any one cluster to all others, plus one | bounds the coins a unit reads | a reading of "maximum number (plus one) of edges between clusters" |
| Proposition 5 | `H` finite, `sup ∅ = 0` | the range of the supremum is then empty | `H` finite is stated in §4; the value of the empty supremum is a convention |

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
- `LocalDesign.lean`: the estimators of §3 and Appendix A.1 under independent coins (`varEst`,
  `slopeHat`, `slopeStar`, `biasHat`, `mseHat`), with `slopeStar_isMin`, and the coins each unit
  reads (`reads`, `IsLocal`).
- `VarianceBounds.lean`, `Concentration.lean`, `SelectionRate.lean`: `O(1/n)` bounds on the
  variance and its estimator, the deviation of `b̂`, and the rate for `∑_h P{|M̂ − M*| ≥ Δ/2}`.
- `Theorem1.lean`: Theorem 1 and Corollary 1 for unit and cluster randomization, with witnesses in
  `WitnessTheorem1.lean` (two units joined by an edge, `Y_i = e_i`, `H = {0, 1}`; the witnesses
  show that the hypotheses can hold together, and the bounds there are not informative).
- `ClusterBias.lean`, `CycleVariance.lean`: the general forms of Propositions 2 to 4.
- `Proposition5.lean`: Proposition 5 for a finite `H`.
- Subject folder: `ExperimentLib/Statistics/DesignBased/LocalAverages.lean` (new) has the variance
  and concentration of an average of statistics that each read a few independent coins.
- Subject folder: `ExperimentLib/Statistics/DesignBased/FairCoinCount.lean` gives the
  law of `(zᵢ, #treated in S)` under the fair-coin Bernoulli design
  (`bernUniform_half_E_unit_count`), which Proposition 1 needs for every `k`.
  `Var_pos_of_ne` moved from `Papers/ZiglerPapadogeorgou/DesignCLT.lean` to
  `Statistics/DesignBased/Variance.lean`; the Zigler and Papadogeorgou lemma now calls it, with
  its statement unchanged.

Verdicts: Eqs. (1), (3), (4), (7), (9) and Assumptions 1 to 3 `asStated`; Proposition 1
`corrected` (minor); Propositions 2, 3 and 4 `corrected` (moderate); Theorem 1 and
Corollary 1 `partialProof` (moderate), because the printed dependence on `d_max` and `s_max` is not
established; Proposition 5 `partialProof` (remark).

These general results were first written for the paper's package in `google-deepmind/formal-papers-2024`
(pull request 19) and ported here on 2026-12-23.

## What is not formalized, and why

- **The rate's dependence on `d_max` and `s_max`** in Theorem 1 and Corollary 1. The constant `c`
  may depend on them (finding 4), so the Lean says nothing about how the bound degrades with the
  degree.
- **The printed proof of Theorem 1**, through Ziemann et al. (2024, Theorem 3.1) and Shen et al.
  (2020, Theorem 2.1). Neither is upstream, and the Lean proof does not need them.
- **The exact variances behind Propositions 2 and 4.** That `n Var` is constant once
  `n ≥ 4k + 2`, and that it is not proportional to the printed brackets at generic parameters, are
  checked in the mirror test only.
- **Proposition 5 beyond a finite `H`.** Its function classes and "double prediction" are not
  defined, and the proof is a Donsker sketch for dependent data.
- **Finding 8** is checked in the mirror test only.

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
- **Least-squares concentration under mixing (Ziemann et al. 2024): partial, and not needed.** PaperLib has
  mixing coefficients and covariance inequalities (`Statistics/TimeSeries/Mixing.lean`,
  `MixingMoments.lean`, `Probability/Moments/SpatialMixing.lean`) but no least-squares
  concentration bound for dependent data; the `least squares` hits are numerical linear algebra
  and kriging. Terms `Ziemann`, `alpha.?mixing`, `learning with little mixing`,
  `least squares`, `Bernstein` (log `…-concentration.txt`). Not used: the Lean proof bounds the
  slope through McDiarmid's inequality.
- **Variance-estimator concentration (Shen et al. 2020): absent.** Terms `Shen`, `Bernstein`
  (log `…-concentration.txt`); the `Shen` hits are other authors (Finsler geometry, Legendre
  bases, Gabor frames).
- **Stochastic equicontinuity / Donsker for dependent data (Proposition 5): partial.**
  Causalean and PaperLib have stochastic-equicontinuity and bracketing files for i.i.d. empirical
  processes, not for network-dependent designs; terms `Donsker`, `bracketing`, `stochastic
  equicontinuity` (log `…-concentration.txt`). Not used: Proposition 5 is proved only for finite
  `H`.

Backport search (logs `2026-12-23-tmb-missing-proofs.txt` and `2026-12-23-tmb-backport.txt`; terms
`McDiarmid`, `bounded.?differences`, `reads only`, `dependency degree`, `local statistics`,
`product design`):

- **McDiarmid's inequality: present** as PaperLib
  `ProbabilityTheory.HasBoundedDifferences.measureReal_abs_sub_integral_ge_le`
  (`Probability/Concentration/BoundedDifferences.lean`), for product measures. `mcdiarmid`
  (`Statistics/DesignBased/LocalAverages.lean`) carries it to a finite product design through
  Causalean `prodDesign_toMeasure_eq_pi`.
- **Variance of a sum of local statistics: present** as `Var_sum_le_sum_card_mul_Var`
  (`Statistics/DesignBased/DependencyVariance.lean`) with `Cov_eq_zero_of_disjoint`
  (`Statistics/DesignBased/Locality.lean`); `Var_avg_le` combines them.
- **Concentration of an average of statistics that each read a few coordinates: partial.** The
  nearest is McDiarmid's inequality itself; `Pr_avg_dev_le` computes the difference constants from
  the number of readers of each coordinate.
- **A floor on the probability of a local event: partial.** `Pr_all`
  (`Core/Model/InterventionSetsBernoulli.lean`) is exact for a common probability, and
  `p_le_Pr_agree` (`Statistics/DesignBased/BlockIndependence.lean`) gives a weaker floor.
  `pow_le_Pr_of_agree` allows unequal coins.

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
    Fix a finite design D, a unit assignment a, a graph G, outcomes mu, a finite set H of real
    thresholds, and a real hs. The predicate holds iff hs is in H and MSE(hs) ≤ MSE(h) for every
    h in H, where MSE(h) = (E tau_hat_h - tau)^2 + Var(tau_hat_h), tau_hat_h is the estimator of
    Eq. (7), and tau is the mean over units of mu_i(all treated) minus mu_i(none treated). Ties are
    allowed (any minimizer). An exposure probability of zero makes its term 0 by x/0 = 0. This is
    a definition; it asserts no existence or uniqueness.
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
    Take the cycle (k = 1) on n = m + 3 nodes, independent fair coins, h = 1/2, and outcomes
    Y_i = -z_i + 2 e_i. Then Var(tau_hat_h) is not O, as m tends to infinity, of the printed bound
    (1/(n p^(dh))) [(a+b+g d h)^2 + (a+b+g d (1-h))^2 - 2 g h (1-h) d] with p = 1/2, d = 2. That
    bound is identically zero here, so the claim is that the variance is not eventually zero.
- alias: "prop_2_corrected"
  label: "Proposition 2"
  grade: "repair"
  back_translation: |
    For every k ≥ 1, n ≥ 2k+1, integer l in {0, ..., 2k}, and real alpha, beta, gamma: on the
    k-th power of the n-cycle with independent fair coins, outcomes
    Y_i = alpha + beta z_i + gamma e_i, and h = l/(2k),
    Var(tau_hat_h) ≤ 4 (2k+1)^2 (|alpha|+|beta|+|gamma|)^2 / (n (1/2)^l).
    The constant is explicit and (1/2)^l is p^(dh). This is an upper bound only, with the
    printed bracket replaced by the squared sum of absolute coefficients.
- alias: "prop_2_of_bracket_ne_zero"
  label: "Proposition 2"
  grade: "repair"
  back_translation: |
    Fix k ≥ 1, l ≤ 2k, h = l/(2k), and alpha, beta, gamma for which the printed bracket is not
    zero. Along n = m + 2k + 1, Var(tau_hat_h) = O(printed bound) as m tends to infinity, in the
    sense |Var| ≤ C |bound| for large m. The constant C may depend on k, l, and the coefficients,
    so only the rate 1/n is asserted. The bracket may be negative (for instance k = 1, h = 1/2,
    alpha = 0, beta = -2, gamma = 2 gives -1); the statement then compares with its absolute
    value, which is not the printed claim read as an upper bound.
- alias: "prop_3_counterexample"
  label: "Proposition 3"
  grade: "counterexample"
  back_translation: |
    On the 6-node cycle (k = 1) with clusters {0,1,2} and {3,4,5}, each treated by an independent
    fair coin, outcomes Y_i = alpha + beta z_i + gamma e_i, and h = 1/2, the bias
    E tau_hat_h - tau equals -gamma/3 for all alpha, beta, gamma. If gamma is not zero this
    differs from the printed 2 gamma (h - 1) = -gamma. The Lean proves inequality of the two
    values; "approximately" has no formal tolerance, and the factor of three carries the point.
- alias: "prop_3_corrected"
  label: "Proposition 3"
  grade: "repair"
  back_translation: |
    For every k ≥ 1, m ≥ 2 clusters of 2k+1 consecutive nodes of the k-th power cycle on
    m(2k+1) nodes, independent fair cluster coins, outcomes Y_i = alpha + beta z_i + gamma e_i,
    and h = l/(2k) with 0 ≤ l ≤ 2k: the bias E tau_hat_h - tau equals
    -gamma t (t+1) / (2k (2k+1)) with t = min(k, 2k - l). It does not depend on m, alpha, or beta.
- alias: "prop_3_corrected_of_half_le"
  label: "Proposition 3"
  grade: "repair"
  back_translation: |
    Same design and outcomes, with k ≤ l ≤ 2k, so h = l/d is in [1/2, 1] where d = 2k. The bias
    equals -gamma (1-h) (d (1-h) + 1) / (d + 1), for every m ≥ 2.
- alias: "prop_3_factor_two"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    Same design and outcomes, k ≥ 1, m ≥ 2, k ≤ l ≤ 2k, h = l/(2k). Twice the absolute value
    of the bias is at most |2 gamma (h - 1)|. At h = 1 or gamma = 0 both sides are zero.
- alias: "prop_3_not_approx"
  label: "Proposition 3"
  grade: "counterexample"
  back_translation: |
    Fix k ≥ 1, k ≤ l < 2k (so h = l/(2k) is in [1/2, 1)), alpha, beta, and gamma not zero. Then
    |gamma| (1-h) > 0, and for every number of clusters m ≥ 2 the printed value 2 gamma (h - 1)
    differs from the bias by at least |gamma| (1-h). The lower bound is uniform in m for fixed k
    and l. It rules out convergence of the bias to the printed value as the population grows.
- alias: "prop_4_counterexample"
  label: "Proposition 4"
  grade: "counterexample"
  back_translation: |
    With d = 2, p = 1/2, h = 0, beta = 1, gamma = 0, the function of n
    (1/(n p^2)) (3d+1-2dh) [(beta + gamma h)^2 + (gamma (1-h))^2], which is 28/n, is not Theta of
    beta^2 h^2 / (n p^(2h)), which is identically zero, as n tends to infinity. This is a fact
    about the two printed expressions; no design or variance appears in the statement.
- alias: "prop_4_variance_counterexample"
  label: "Proposition 4"
  grade: "counterexample"
  back_translation: |
    For every k ≥ 1, m ≥ 2, l ≤ 2k, and alpha not zero: under the cluster design on the k-th
    power cycle with m clusters of 2k+1 nodes, with constant outcomes Y_i = alpha (beta = gamma =
    0) and h = l/(2k), Var(tau_hat_h) > 0. Also, for every real d, p, h and natural n, the left
    side of the printed display at beta = gamma = 0 is zero. So no constant of proportionality can
    turn the printed expression into the variance.
- alias: "prop_4_corrected"
  label: "Proposition 4"
  grade: "repair"
  back_translation: |
    For every k ≥ 1, m ≥ 2, l ≤ 2k, h = l/(2k), and alpha, beta, gamma: with independent fair
    cluster coins and n = m(2k+1),
    Var(tau_hat_h) ≤ 4 (4k+1) (|alpha|+|beta|+|gamma|)^2 / (n (1/2)^2).
    Here 4k+1 = 2d+1. It is an upper bound only; no matching lower bound or proportionality is
    claimed.
- alias: "prop_4_display"
  label: "Proposition 4"
  grade: "repair"
  back_translation: |
    For real d ≥ 0, p > 0, 0 < h ≤ 1, beta not zero, gamma arbitrary, except the case h = 1 and
    gamma = -beta: the left side of the printed display is Theta of beta^2 h^2 / (n p^(2h)) as n
    tends to infinity. Both sides are a nonzero constant times 1/n, so the statement says nothing
    about dependence on d, p, h, beta, or gamma, and nothing about a variance.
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
    pointwise event inclusion behind the third inequality of the proof (A.5, step 3); it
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
- alias: "thm_1_unit"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    Fix 0 < p < 1, an integer dmax ≥ 1, alpha, g, f with e → g(z) + f(e) of bounded variation on
    [0,1] for each z, and E0. There is c > 0, depending only on these, such that the following
    holds for every finite nonempty population, every graph with all degrees in [1, dmax], all
    residuals with |eps_i| ≤ E0, every finite H of at least two thresholds h ≤ 1, all Delta > 0
    and U > 0, under independent Bernoulli(p) unit assignment. Let gamma* be the slope of the
    least squares fit with intercept of Y on e, pooled over units and the design. Let M*(h) be the
    MSE of tau_hat_h for outcomes alpha + g(z_i) + gamma* e_i (no residual), b*(h) its bias, and
    M_hat(h) = b_hat^2 + v_hat from the observed data (b_hat uses the sample slope, 0 if exposure
    does not vary). Assume |b*(h)| ≤ U on H, distinct h, h' in H have |M*(h) - M*(h')| ≥ Delta,
    hs in H minimizes M*, and hhat(z) in H minimizes M_hat for every z. Then for every Dc ≥ |H|
    and all real C, A, M:
    P(hhat != hs) ≤ sum over H of P(|M_hat(h) - M*(h)| ≥ Delta/2) ≤ 3 Dc max{
    exp(1 - (Delta/8) n p(1-p)/(c dmax)), exp(1 - (Delta^2/(16U)^2) n p(1-p)/(c dmax)),
    6 exp(- C n x / (sqrt A + sqrt(x M))) }, with x = Delta/4 - c dmax^2/n.
    Square roots of negatives and division by zero are 0; this cannot lower the maximum of the
    first two terms. Against the paper: events are ≥ rather than >, and c may depend on dmax.
- alias: "thm_1_cluster"
  label: "Theorem 1"
  grade: "weaker"
  back_translation: |
    As thm_1_unit, with independent Bernoulli(p) coins on clusters. Fix also integers smax ≥ 1
    and kappa. The constant c > 0 is chosen after p, smax, kappa, alpha, g, f, and E0, and before
    the population, cluster set, graph, and cluster map. Every unit has a neighbor, every cluster
    has at most kappa units, and for every cluster the number of (member, outside neighbor) pairs
    plus one is at most smax. gamma*, M*, and b* are as before under the cluster design; gamma*
    then also picks up the direct effect because z_i and e_i are correlated. The conclusion is the
    same pair of inequalities with smax in place of dmax. The bound on cluster size is not in the
    paper, and c may depend on smax and kappa.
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
- alias: "cor_1_unit"
  label: "Corollary 1"
  grade: "weaker"
  back_translation: |
    Setting and order of quantifiers as in thm_1_unit (c depends on p, dmax, alpha, g, f, E0).
    Let M**(h) be the true MSE of tau_hat_h and b** its true bias. Assume |b*(h)| ≤ U,
    |b**(h)| ≤ Us, |f(e) - gamma* e| ≤ delta for all e in [0,1], distinct h, h' in H have
    |M**(h) - M**(h')| ≥ Delta > 0, hs minimizes M**, and hhat minimizes M_hat. With
    dt = 16 delta^2 + 8 delta Us, for Dc ≥ |H| and all C, A, M:
    P(hhat != hs) ≤ sum over H of P(|M_hat(h) - M**(h)| ≥ Delta/2) ≤ 3 Dc max{
    exp(1 - (Delta/8 - dt) n p(1-p)/(c dmax)),
    exp(1 - (Delta^2/(16U)^2 - dt) n p(1-p)/(c dmax)),
    6 exp(- C n x / (sqrt A + sqrt(x M))) }, with x = Delta/4 - c dmax^2/n - dt.
    Delta is read as the gap of the true criterion. Events are ≥ rather than >, and c may depend
    on dmax.
- alias: "cor_1_cluster"
  label: "Corollary 1"
  grade: "weaker"
  back_translation: |
    As cor_1_unit under independent cluster coins, with the cluster hypotheses of thm_1_cluster
    (every degree at least 1, cluster size at most kappa, outgoing edges of each cluster plus one
    at most smax) and smax in place of dmax. The constant c may depend on smax and kappa. The
    bound on cluster size is not in the paper.
- alias: "prop_5_finite"
  label: "Proposition 5"
  grade: "weaker"
  back_translation: |
    Fix a finite design, a finite set H of thresholds, hs in H, a natural number n, and arbitrary
    functions Mhat(omega, h) and M(h). Then, as delta decreases to 0,
    E[ sup over h in H with delta/2 < |hs - h| < delta of
    sqrt(n) (Mhat(h) - M(h) - Mhat(hs) - M(hs)) ] tends to 0.
    For small delta the index set is empty and Lean reads the supremum as 0 (not minus
    infinity), so the statement holds for any criteria and carries no rate information. The
    design, n, and the criteria are fixed; there is no limit in n. The last term has the printed
    sign, which is harmless here because the index set is empty.
- alias: "prop_5_range"
  label: "Proposition 5"
  grade: "side result"
  back_translation: |
    For every finite set H of reals there is delta0 > 0 such that for all 0 < delta ≤ delta0 no
    hs, h in H satisfy delta/2 < |hs - h| < delta.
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
    Counterexample (`prop2_counterexample`): at `k = 1`, `h = 1/2`, `α = 0`, `β = −1`, `γ = 2` the
    printed bracket is `1 + 1 − 2 = 0`, so `prop2Bound` is identically zero, while the all-treated
    and all-control assignments give different values of `τ̂_h`, each with probability `2^(−n)`, so
    `Var_pos_of_ne` gives a positive variance for every `n ≥ 3` (`cycleVar_pos`). Repair
    (`cycleVar_le`): with `d = 2k`, `h = l/d`, and `B = |α| + |β| + |γ|`,
    `Var τ̂_h ≤ 4(d + 1)² B² / (n p^(dh))` for `p = 1/2`. Each exposure event has probability at
    least `p^(l+1)` because it suffices that the unit and `l` neighbors agree (`pow_le_cycle_prob`),
    and the treated and control events are disjoint, so each unit's term has second moment at most
    `4B² · 2^l` (`Var_htH_le_of_floor`). Each term shares a coin with at most `(d + 1)²` terms
    (`card_not_disjoint_le`), and `Var_avg_le` sums these covariances. When the printed bracket is
    not zero, this bound is a constant multiple of the printed one for fixed parameters, so the
    printed order in `n` holds (`cycleVar_isBigO_prop2Bound`). The corrected bound does not recover
    the paper's dependence on the parameters through the bracket.
- label: "Proposition 3"
  sketch: |
    Counterexample (`prop3_counterexample`): on the 6-cycle with two clusters of three at `h = 1/2`,
    summing over the four coin pairs gives bias `−γ/3`, not `2γ(h − 1) = −γ`. In general a unit at
    distance `r` from the center of its cluster has `2k − r` neighbors in its own cluster and `r` in
    a single other cluster (`own_count`, `cluster_nbrs`), so its exposure is `((2k − r)a + rb)/(2k)`
    for two independent fair coins `a` and `b` (`expo_cluster_cycle`). If `r ≤ 2k − l` the events
    put no condition on `b` and the unit's bias is `−γr/(2k)`; otherwise they force `b = a` and the
    unit is unbiased (`cluster_unit_term`, using `bias_outcome`). Summing `r` over one cluster
    (`sum_centerDist`) gives the bias `−γt(t + 1)/(2k(2k + 1))` with `t = min(k, 2k − l)`, for every
    `m ≥ 2` clusters (`clusterCycleBias_eq`). For `h ≥ 1/2` and `d = 2k` this is
    `−γ(1 − h)(d(1 − h) + 1)/(d + 1)` (`clusterCycleBias_eq_of_half_le`). Hence the printed value is
    at least twice the bias in absolute value (`two_mul_abs_clusterCycleBias_le`), and for `h < 1`
    and `γ ≠ 0` they differ by at least `|γ|(1 − h)` for every `m` (`prop3_not_approx`).
- label: "Proposition 4"
  sketch: |
    The printed formula has no `α`: at `β = γ = 0` it is zero, but the all-treated and all-control
    assignments give `α` times a positive number and `−α` times a positive number, so the variance
    is positive when `α ≠ 0` (`prop4_variance_counterexample`, by `Var_pos_of_ne`). Repair
    (`clusterCycleVar_le`): a unit reads at most two cluster coins and each coin is read by at most
    `2d + 1` units (`cluster_reads_card`, `cluster_readers_card`), so each exposure event has
    probability at least `1/4` and each term shares a coin with at most `2(2d + 1)` terms. The
    bounds `Var_htH_le_of_floor` and `Var_avg_le` then give
    `Var τ̂_h ≤ 4(2d + 1)(|α| + |β| + |γ|)² / (n p²)` with `p = 1/2`. The printed equality with
    `Θ(β²h²/(n p^(2h)))` fails at `h = 0`, `β = 1`, `γ = 0`, where the left side is `28/n` and the
    right side is zero (`prop4_counterexample`). For `0 < h ≤ 1` and `β ≠ 0`, except `h = 1` with
    `γ = −β`, both sides are nonzero constants times `1/n`, so the display holds as an order in `n`
    with `d` fixed (`prop4_display_isTheta`), which says nothing about the dependence on `d`.
- label: "Theorem 1"
  sketch: |
    The first inequality is a union bound: if every `|M̂(h) − M*(h)| < Δ/2`, the minimizer of `M̂`
    is `h*` (`selection_error_le`); the printed strict events need the ties to have probability zero
    (`selection_error_le_strict`). Step 3 of the paper's proof is correct (`bias_sq_event_subset`),
    but the pointwise inclusion behind step 4 fails (`step_slope_counterexample`), so the full bound
    (`theorem1_unit`, `theorem1_cluster`) takes another route. The bias signal is `γ̂` times a
    Horvitz-Thompson weight, a smooth function of five averages of statistics that each read few
    coins, and the pooled variance of the exposure over units and design is at least `q^s/2` with
    `q = min(p, 1 − p)` (`expo_variation_ge`). McDiarmid's inequality for each average
    (`Pr_avg_dev_le`) and a perturbation bound (`slope_mul_close`) give a sub-Gaussian tail for
    `b̂ − γ*E W` (`Pr_biasHat_dev_le`). The estimator `v̂` and the variance in `M*` are both
    `O(1/n)` for every assignment (`abs_varEst_le`, `Var_htH_le`), so no concentration of `v̂` is
    used, and step 3 turns the tail into the first two exponentials (`Pr_mse_dev_le`), which makes
    the third term unnecessary. The constant `c` may depend on `p`, `α`, `g`, `f`, the residual
    bound, and `d_max` (or `s_max` and the cluster size bound), so the printed dependence on the
    degree is not established, and the events are `≥ Δ/2`.
- label: "Corollary 1"
  sketch: |
    The first inequality is Theorem 1's union bound applied to the true criterion `M**`
    (`cor1_selection_error_le`). If two outcome models differ by at most `δ` everywhere, their
    biases differ by at most `4δ` (`abs_bias_sub_le`), and `|b**| ≤ U*` then gives
    `|b*² − b**²| ≤ 16δ² + 8δU* = δ̃` (`abs_sq_sub_sq_le_deltaTilde`). The triangle step
    (`event_subset_of_close`) takes `|M* − M**| ≤ δ̃` as a hypothesis, which the paper obtains only
    by dropping the difference of the variances. The full bounds (`corollary1_unit`,
    `corollary1_cluster`) do not use that step: they center directly at `M**`, where `v̂` and the
    true variance are within `O(1/n)` of each other (`var_terms_le`). The bias signal still
    concentrates around `γ*E W = |b*|` (`bias_linear`), and `δ̃` enters only as the gap between
    `b*²` and `b**²` (`Pr_mse_dev_le`). When `δ̃ ≥ Δ/8` the bound holds trivially. The constants are
    those of Theorem 1, and the events are `≥ Δ/2`.
- label: "Proposition 5"
  sketch: |
    Only the case of a finite set `H` of thresholds is proved. The smallest distance between two
    distinct elements of `H` is positive, so for small `δ` no `h` in `H` satisfies
    `δ/2 < |h* − h| < δ` (`prop5_range_empty`). The supremum is then over the empty set, which Lean
    reads as `0`, so the expectation is eventually `0` as `δ → 0` (`prop5_finite`). The argument
    works for any criteria and uses nothing about their rate of convergence, and the paper's Donsker
    sketch and "double prediction" are not formalized.
```

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.ThiyageswaranMcCormickBrennan.Paper`:
  passes, no `sorry`.
- `scripts/axcheck.sh ThiyageswaranMcCormickBrennan`: 44/44 aliases use only `propext`,
  `Classical.choice`, `Quot.sound`. `scripts/axcheck.sh ZiglerPapadogeorgou`: 107/107 after the
  `Var_pos_of_ne` move.
- `uv run -q --with pytest --with scipy --with numpy --with mpmath pytest
  tests/test_exact_thiyageswaran_mccormick_brennan.py -q`: 39 passed.
- `scripts/check-outline-coverage.py --require`, `scripts/check-note-outline.py --require`,
  `scripts/check-grades.py --require`, `scripts/check-sketches.py --require` and `typos`: clean.
- Step 9: re-derivation review (all findings confirmed, Proposition 4 lowered to minor) and
  back-translation grades, applied 2026-12-15.
- Backport review, 2026-12-23: a second re-derivation review and back-translation of the new
  aliases. Findings 1 to 4 were confirmed, Proposition 4 was raised to moderate, and finding 8 was
  extended after the reviewer's suggestion was checked by enumeration.

## Upstream results used

- PaperLib: `HasBoundedDifferences.measureReal_abs_sub_integral_ge_le` (McDiarmid).
- Mathlib: `Finset.sum_powerset_apply_card`, `Finset.sum_powerset_insert`,
  `Finset.sum_range_reflect`, `Nat.choose_symm`, `Asymptotics.isBigO_zero_right_iff`,
  `Asymptotics.isTheta_zero_right`, `BoundedVariationOn`.
- Causalean: `FiniteDesign` and its linearity lemmas, `FiniteDesign.E_mono`,
  `prodDesign_toMeasure_eq_pi`.
- ExperimentLib: `ReadsOnly`, `Var_sum_le_sum_card_mul_Var`, `htExp`, `expProb`, `expInd`, `gate`, `nbrCount`, `Graph`
  (`Core/Exposure/Exposure.lean`), `bernUniform` (`Statistics/DesignBased/Designs.lean`).
