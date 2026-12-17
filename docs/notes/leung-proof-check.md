# Proof check: Leung (2022), "Rate-optimal cluster-randomized designs for spatial interference"

**Date:** 2026-09-29
**Source:** *Annals of Statistics* 50(5):3064–3087, DOI 10.1214/22-AOS2224.

- The arXiv version is 2111.04219 v4. I read its LaTeX (main text and Appendix B).
- The supplement (proofs of Theorems 2 and 4) is appended to the arXiv PDF, and I
  read it there.
- Project Euclid's PDF isn't reachable by automated fetch; the arXiv v4 text matches
  the published theorem numbering.

Read from: LaTeX source (main text and Appendices A and B, `manuscript.tex`). The supplement (proofs of Theorems 2 and 4) exists only as a PDF and was read from text extraction; page 1 (the Theorem 2 construction) was checked against the page image.

**Method.**

- **Read by hand:** every proof.
- **Numerical checks:** in the scratchpad and in `tests/test_exact_leung.py` (exact
  enumeration).
- **Lean (M13):** `ExperimentLib/Papers/Leung2022/*.lean`, with supporting results in
  `ExperimentLib/Core/Probability/` (`GrowingDegreeCLT.lean`, `Harris.lean`, `Packing.lean`).
  The growing-degree CLT is a corollary of Rinott's Kolmogorov bound, the Harris inequality
  duplicates one in PaperLib, and Ibragimov's inequality comes from PaperLib; "Upstream
  search" below gives the evidence for each.

## Summary

  | Result                                               | Verdict                                                                                            | Lean                                                                                                                                      |
  | ---------------------------------------------------- | -------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------- |
  | Proposition 1 (Cliff–Ord ⇒ Assumption 3)             | Correct (the `s < 1` branch uses Assumption 1, which the proposition does not list)                | `cliffOrd_assumption3` (packaged: `ψ = c·min{s^{−γ},1}` satisfies Assumption 3); key bound `interference_cliffOrd`, `summable_rate` |
  | Remark 3 (at most 4 clusters, overlap)               | Correct                                                                                            | `card_cells_near_le_four`, `E_T1`, `E_T0`                                                                                                 |
  | Theorem 1, bias `≲ ψ(rₙ/2)`                          | Correct (constant 2)                                                                               | `abs_bias_expHat_le`; grid: `expHat_bias_var_le`                                                                                              |
  | Theorem 1, variance `≲ 1/mₙ`                         | Correct                                                                                            | `var_expHat_le`, `expHat_bias_var_le`, `rate_of_bound`                                                                                        |
  | Lemma B.1 (`[B] ≲ (n mₙ)^{-1/2}`)                    | Correct, with a minor slip in step 1 (finding 3)                                                   | `abs_termB_le_sqrt` (rate, explicit constant), `abs_termB_le_grid`; step 1 corrected: `abs_Cov_expZ_le_disjoint`; witness: `abs_termB_le_sqrt_witness` |
  | Section 3.2 (design examples)                        | Correct (Lean: the minimization of the MSE proxy only)                                             | `worstCase_mse_*`; side results for the Viviano comparison, not in the paper: `untrimmed_mse_*`                                           |
  | Theorem 2 (lower bound)                              | **The proof's construction violates Assumption 3**; the theorem holds with a repaired construction | `gate_interference_lower`; repaired: `ringOut_bias_var_ge`, `ringOut_bias_var_ge_powerLaw`                                                          |
  | Theorem 3 (CLT)                                      | Correct                                                                                            | grid, under the paper's assumptions: `expHat_clt_grid`; abstract form `expHat_clt`; Step 1: `tendsto_var_remZ_grid`; satisfiable: `expHat_clt_witness` |
  | Ross (2011) Thm 3.6 as quoted                        | Typo: `W = ∑Xᵢ/σ²` should be `/σ`                                                                  | growing-degree version: `Core/Probability/GrowingDegreeCLT.lean`                                                                                      |
  | Section 7, eq. (A.1) kernel bounds                   | **Upper bandwidth `2rₙ + κₙ` is wrong**; it should be `3rₙ`                                        | `dep_dist_counterexample`, `dist_lt_of_dep`                                                                                               |
  | Theorem 4 (variance estimator)                       | Correct                                                                                            | grid, under the paper's assumptions: `sigmaHat_consistent_grid`; abstract form `sigmaHat_consistent`, `sigmaHat_bound`, `var_G_le`; satisfiable: `sigmaHat_consistent_witness` |
  | Theorem SA (Section 7, `Rₙ = o_p(1)` under α-mixing) | Correct conclusion, under weaker conditions; a harmless centering slip and two typos               | `tendsto_prob_biasR_of_mixing`, `tendsto_prob_biasR_of_separated`, `integral_hac_eq_of_cover`, `var_hac_le`; Ibragimov: PaperLib, via `abs_cov_comp_le_of_mixing`                 |
  | Theorem SA(a) (`E σ̃̂² → σ̃²`)                          | **Omitted hypothesis; false as printed**: needs `κₙ → ∞` (`mₙ = o(n)`), not just `mₙ → ∞` (finding 7)                    | counterexample: `hac_unbiased_fails_of_fixed_kappa`; repaired, under α-mixing: `tendsto_integral_hac_of_mixing`; witness: `tendsto_integral_hac_of_mixing_witness` |
  | Theorem SA(b) (`Var σ̃̂² = O(n²/m³)`)                 | Correct, at the sharper rate `O(n/m²)`; typo `var(σ̃̂)` for `var(σ̃̂²)`                               | under α-mixing of pairs: `isBigO_var_hac_paperRate_of_mixing`, `isBigO_var_hac_of_mixing`, `var_hac_le_of_separated_mixing`; finite-range: `var_hac_le` |
  | Eq. (nointer) (`Rₙ = (1/n)∑(τᵢ − τ̄)²` without interference) | Correct                                                                                     | `leung_nointer`                                                                                                                           |
  | Remark "Necessity of rate condition" (`8s` lattice points) | Correct                                                                                       | `card_sphere`, `card_box`, `card_sphere_inter_le`                                                                                         |

## Paper outline

Written from the paper alone (2026-12-16 re-derivation review). Labels follow `Paper.lean`; `SA` stands for Appendix A of the arXiv v4 numbering (Theorem A.1, Assumptions A.1 and A.2).

```yaml
estimand: "theta_n = (1/n) sum_{i in N_n} (Y_i(1_n) - Y_i(0_n)), the global average treatment effect (all units treated against none)"
settings:
  finite-population:
    random: "the treatment vector D only, through a cluster-randomized design (clusters assigned independently, Bernoulli(p), all units of a cluster get the cluster's treatment)"
    fixed: "the unit locations N_n in R^2 (sup metric rho), the clusters (squares of side 2 r_n), and the potential outcomes Y_i(.), which are non-random functions of d in {0,1}^n"
    law: "Assumption 4: D is realized by the cluster-randomized design with m_n clusters, m_n in {4^s}, m_n at most n, r_n = R_n / sqrt(m_n) greater than 1, no unit on a cluster boundary, p in (0,1) fixed"
    results: ["Proposition 1", "Remark 3", "Theorem 1", "Section 3.2", "Section 3.2, design discussion", "Lemma B.1", "Theorem 2", "Theorem 3", "Theorem 4", "Eq. (nointer)", "Remark: Confidence interval"]
  superpopulation:
    random: "the potential outcomes {Y_i(d)} (a weakly dependent spatial process, independent of D) and D"
    fixed: "locations, clusters and the design as in finite-population"
    law: "Appendix A: Z~_i = E[Z_i | potential outcomes] is alpha-mixing (Assumption SA.1) with a common mean (Assumption SA.2(a)); E in the HAC statistic is over the potential outcomes"
    results: ["Eq. (A.1)", "Theorem SA", "Theorem SA(a)", "Theorem SA(b)", "Theorem SA under near-epoch dependence"]
  lattice-process:
    random: "a spatial process {Z_i} on the integer lattice Z^2 with cov(Z_i, Z_j) = f(rho(i, j))"
    fixed: "the lattice positions of the units"
    law: "second-order stationary in the sense that the covariance depends on the sup distance only"
    results: ["Remark: Necessity of rate condition", "Remark: variance identity in Necessity of rate condition"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \sup_{n\in\mathbb{N}} \max_{i\in\N_n} \max_{\bm{d}\in\{0,1\}^n} \abs{Y_i(\bm{d})} < \infty.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      There exists $\rho_0>0$ such that, for any $n\in\mathbb{N}$ and $i,j\in\N_n$, $\rho(i,j) \geq \rho_0$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the pair i = j"
        reading: "the separation is required for i different from j"
        evidence: "rho(i,i) = 0, so the printed statement would be false for every set; the text says units are 'minimally separated by some distance rho_0'"
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      There exists a non-increasing function $\psi\colon \R_+ \rightarrow \R_+$ such that $\psi(0) \in (0,\infty)$, $\sum_{s=1}^\infty s\, \psi(s) < \infty$, and, for all $s\in\mathbb{R}_+$,
      \begin{equation*}
        \sup_{n\in\mathbb{N}} \max_{i\in\N_n} \max\big\{\abs{Y_i(\bm{d}) - Y_i(\bm{d}')}\colon \bm{d},\bm{d}'\in\{0,1\}^n, d_j=d_j' \,\,\forall j\in\N(i,s)\big\} \leq \psi(s).
      \end{equation*}
    inherits: ["Assumption 2"]
    depends_on: []
    readings:
      - choice: "N(i, s) for s below the unit spacing"
        reading: "N(i, s) = Q(i, s) intersected with N_n, a closed ball, so it contains i for every s at least 0"
        evidence: "the definition N(i, K) = Q(i, K) intersect N_n with Q a closed ball (rho at most r)"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      For any $n$, $\bm{D}$ is realized according to a cluster-randomized design with $m_n$ clusters constructed as above.
    inherits: []
    depends_on: ["Definition: design and clusters"]
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      $\liminf_{n\rightarrow\infty} \sigma_n^2 > 0$, where $\sigma_n^2 = \var(\sqrt{m_n}\hat\theta)$.
    inherits: []
    depends_on: ["Definition: exposure indicator and estimator"]
    readings: []
  - label: "Definition: design and clusters"
    kind: "definition"
    source: "own"
    statement: |
      We assign units to mutually exclusive clusters by partitioning the population region $Q(\bm{0},R_n)$ into $m_n \leq n$ equally sized squares, assuming for simplicity that $m_n \in \{4^s\colon s\in\mathbb{N}\}$. ... Label the $m_n$ squares $Q_1, \dots, Q_{m_n}$, and call $C_k = Q_k \medcap \N_n$ cluster $k$. Then the number of units in each cluster is uniformly $O(n/m_n)$ under Assumption 2, and the radius of each cluster is $r_n \equiv R_n/\sqrt{m_n} = \sqrt{n/m_n} + o(1)$, which we assume is greater than 1. We also assume there are no units on the common boundaries of different squares, so the squares partition $\N_n$. A cluster-randomized design first independently assigns each cluster to treatment and control with some probability $p \in (0,1)$ that is fixed with respect to $n$. Then within a treated (control) cluster $C_k$, all $i\in C_k$ are assigned $D_i=1$ ($D_i=0$).
    inherits: ["Assumption 2"]
    depends_on: []
    readings:
      - choice: "the constant in r_n"
        reading: "r_n = R_n / sqrt(m_n) with R_n n^{-1/2} tending to the constant c of the population region; a cluster is a square of side 2 r_n"
        evidence: "the displayed definition r_n = R_n / sqrt(m_n); the population-region display gives R_n n^{-1/2} tending to c in (0, infinity), so 'sqrt(n/m_n) + o(1)' holds only for c = 1; the supplement's proof of Theorem 2 takes R_n = 0.5 sqrt(n)"
  - label: "Definition: exposure indicator and estimator"
    kind: "definition"
    source: "own"
    statement: |
      $T_{ti} = \prod_{j\in \N(i,\kappa_n)} \bm{1}\{D_j=t\}$ for $t \in \{0,1\}$, $\kappa_n = r_n/2$. Let $p_{ti} = \E[T_{ti}]$. $\hat\theta = \frac{1}{n} \sum_{i\in\N_n} Z_i$ for $Z_i = \left( \frac{T_{1i}}{p_{1i}} - \frac{T_{0i}}{p_{0i}} \right) Y_i$, $Y_i = Y_i(\bm{D})$.
    inherits: []
    depends_on: ["Definition: design and clusters"]
    readings: []
  - label: "Definition: Lambda and the decomposition (AB)"
    kind: "definition"
    source: "own"
    statement: |
      \Lambda_i = \{j\in\N_n\colon \exists \,k \,\text{ s.t. }\, C_k \cap \N(i,\kappa_n) \neq \emptyset,\, C_k \cap \N(j,\kappa_n) \neq \emptyset\}.
      \var\left( \frac{1}{n} \sum_{i\in\N_n} Z_i \right) = \frac{1}{n^2} \sum_{i\in\N_n} \sum_{j \in \Lambda_i} \cov(Z_i,Z_j) + \frac{1}{n^2} \sum_{i\in\N_n} \sum_{j \not\in \Lambda_i} \cov(Z_i,Z_j) \equiv [A] + [B].
    inherits: []
    depends_on: ["Definition: exposure indicator and estimator"]
    readings: []
  - label: "Definition: variance estimator"
    kind: "definition"
    source: "own"
    statement: |
      Define $A_{ij} = \bm{1}\{j \in \Lambda_i\}$, where $\Lambda_i$ is defined in (Lambdai), and note that $A_{ii}=1$ and $A_{ij}=A_{ji}$. Let $\bar{Z} = n^{-1}\sum_{i\in\N_n} Z_i$, which is equivalent to $\hat\theta$. Our proposed variance estimator is
      \hat\sigma^2 = \frac{m_n}{n^2} \sum_{i\in\N_n} \sum_{j\in\N_n} (Z_i - \bar{Z}) (Z_j - \bar{Z}) A_{ij}.
    inherits: []
    depends_on: ["Definition: Lambda and the decomposition (AB)"]
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      Suppose potential outcomes are given by (clifford) and spatial weights satisfy (coani) for some $\gamma > 2$. Then Assumption 3 holds with $\psi(s) = c\,\min\{s^{-\gamma},1\}$ for some $c \in (0,\infty)$ that does not depend on $s$.
      Here (clifford) is $Y_i(\bm{D}) \equiv Y_i = \sum_{j\in\mathcal{N}_n} V_{ij}(\alpha + D_j\beta + \varepsilon_j)$ with $\bm{V} = (\bm{I} - \lambda \bm{W})^{-1}$, $\varepsilon_i$ uniformly bounded, and (coani) is $\sup_{n\in\mathbb{N}} \max_{i\in\N_n} \sum_{j\in\N_n} \abs{V_{ij}} \rho(i,j)^\gamma < \infty$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Assumption 3"]
    readings:
      - choice: "which standing assumptions the proposition uses"
        reading: "Assumption 1 (bounded outcomes) and Assumption 2 (separation) are inherited"
        evidence: "the proof defines c_1 = 2 sup_n max_i max_d |Y_i(d)| for s below 1, and the text says epsilon is bounded 'to satisfy Assumption 1'; (coani) weights j = i by rho(i,i)^gamma = 0, so it does not bound V_ii and cannot give boundedness by itself"
      - choice: "what 'Assumption 3 holds with psi' includes"
        reading: "psi(s) = c min{s^-gamma, 1} is non-increasing on R_+, psi(0) = c is in (0, infinity), the sum of s psi(s) over s at least 1 is finite, and the interference inequality holds for every s at least 0"
        evidence: "Assumption 3 lists exactly these four requirements, and the proof checks the inequality separately for s below 1 and s at least 1"
  - label: "Remark 3"
    kind: "result"
    source: "own"
    statement: |
      Overlap. Under Bernoulli randomization, overlap needs to be imposed as a separate assumption for asymptotic inference. By overlap we mean the probability weights $p_{1i}$ and $p_{0i}$ are uniformly bounded away from zero and one, ... In our setup, however, overlap is directly satisfied because $p_{1i} = p^k$ and $p_{0i}=(1-p)^k$, where $k$ is the number of clusters that intersect $i$'s $\kappa_n$-neighborhood. Our choice of $\kappa_n$ implies $k\in [1,4]$ for all $i$, so overlap holds.
    inherits: ["Assumption 4"]
    depends_on: ["Definition: exposure indicator and estimator"]
    readings:
      - choice: "the remark's number"
        reading: "Remark 3 is the third remark environment, 'Overlap' (the remark counter is global: Necessity of rate condition, Literature, Overlap)"
        evidence: "the order of the remark environments in the LaTeX source; the proofs and the supplement cite 'Remark 3' for overlap"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1--4, $\abs{\E[\hat\theta] - \theta_n} \lesssim \psi(r_n/2)$ and $\var(\hat\theta) \lesssim m_n^{-1}$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Lemma B.1", "Definition: Lambda and the decomposition (AB)"]
    readings:
      - choice: "what the symbol 'lesssim' hides"
        reading: "a constant depending on p, rho_0, psi (through psi(0) and the sum of s psi(s)) and the sup of |Y|, not on n or m_n, along m_n at most n with r_n greater than 1"
        evidence: "the definition 'a_n lesssim b_n means a_n / b_n = O(1)' and the proof's use of universal constants"
  - label: "Section 3.2"
    kind: "result"
    source: "own"
    statement: |
      Theorem 1 implies the mean-squared error of $\hat\theta$ is at most of order $\psi(r_n/2)^2 + m_n^{-1}$, and Theorem 2 provides a similar asymptotic lower bound. ... Worst-case decay. In practice, we may have little prior knowledge about $\psi(s)$. Recall that Assumption 3 requires the rate of decay to be no slower than $s^{-2(1+\epsilon)}$ for $\epsilon>0$. ... For this rate, since $R_n$ is order $\sqrt{n}$, the bias is order $(n/m_n)^{-(1+\epsilon)}$. Without knowledge of $\epsilon$, we can settle for a nearly rate-optimal design by setting $\epsilon=0$ and choosing $m_n$ to minimize $(n/m_n)^{-2} + m_n^{-1}$, which yields $m_n = n^{2/3}$ and an $n^{-1/3}$-rate of convergence. Under this design, cluster sizes grow at the rate $r_n^2 = n^{1/3}$.
    inherits: ["Theorem 1", "Theorem 2"]
    depends_on: ["Theorem 1", "Theorem 2"]
    readings:
      - choice: "what is minimized"
        reading: "the proxy (n/m)^-2 + m^-1 over m, as a function of the real variable m, with minimizer of order n^{2/3} and minimum of order n^{-2/3}, whose square root is the n^{-1/3} rate"
        evidence: "the sentence 'choosing m_n to minimize (n/m_n)^{-2} + m_n^{-1}'; the claim that this gives an n^{-1/3} rate then rests on Theorem 1"
  - label: "Section 3.2, design discussion"
    kind: "result"
    source: "own"
    statement: |
      Oracle design. Suppose $\psi(s)$ is known to decay with $s$ at some rate $\phi(s)$. Then by definition of $r_n$, a rate-optimal design chooses $m_n$ to minimize $\phi( 0.5R_nm_n^{-1/2} )^2 + m_n^{-1}$. Exposure mappings. If we assume (cspec) holds for some $K$-neighborhood exposure mapping, then $\psi(s) = 0$ for all $s>K$. If $K$ is known, then by choosing $m_n = R_n^2(2K)^{-2}$, we have $\kappa_n = K$ and zero bias. ... Exponential decay. ... we may choose $m_n = n^{1-\epsilon}$ for any small $\epsilon>0$ for a nearly rate-optimal design, which yields a rate of convergence of $n^{-0.5(1-\epsilon)}$.
    inherits: ["Theorem 1"]
    depends_on: ["Theorem 1"]
    readings: []
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |
      Recall the definition of $[B]$ from (AB). Under the assumptions of Theorem 1, $[B] \lesssim (nm_n)^{-1/2}$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4"]
    depends_on: ["Definition: Lambda and the decomposition (AB)"]
    readings:
      - choice: "the number of the lemma"
        reading: "the first lemma of Appendix B (label Bbound, in the section 'Proofs')"
        evidence: "the text of Theorem 1's proof cites it as Lemma B.1 'in Appendix B'; the LaTeX counter seclemma is numbered within the section"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Suppose $\psi(s) = \min\{s^{-\gamma},0.5\}$ for some $\gamma>2$. Under Assumption 4, there exists a sequence of units and potential outcomes $\{\{Y_i(\cdot)\}_{i\in\mathcal{N}_n}\colon n\in\mathbb{N}\}$ satisfying Assumptions 1--3 such that $\abs{\E[\hat\theta] - \theta_n} \gtrsim \psi(1.5r_n)$ and $\var(\hat\theta) \gtrsim m_n^{-1}$.
    inherits: ["Assumption 4"]
    depends_on: ["Assumption 1", "Assumption 2", "Assumption 3"]
    readings:
      - choice: "quantifiers"
        reading: "for every design sequence (m_n) allowed by Assumption 4, there exist populations and outcomes for every n such that bias / psi(1.5 r_n) and m_n var are bounded below by positive constants (for all n, or all large n)"
        evidence: "the supplement builds N_n and the outcomes for each n and bounds the bias and variance below with explicit n-free constants"
      - choice: "the meaning of 'gtrsim' for the bias"
        reading: "psi(1.5 r_n) divided by the absolute bias is O(1)"
        evidence: "the definition of 'a_n gtrsim b_n' as b_n / a_n = O(1)"
      - choice: "the constant in r_n"
        reading: "r_n = 0.5 sqrt(n / m_n), from R_n = 0.5 sqrt(n)"
        evidence: "the first line of the supplement's proof sets R_n = 0.5 sqrt(n) (page 1 of the supplement, checked on the page image)"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Suppose $m_n\rightarrow\infty$ and $m_n=o(n)$. Under Assumptions 1--5,
      \sigma_n^{-1} \sqrt{m_n} (\hat\theta - \E[\hat\theta]) \dlimarrow \N(0,1).
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 1", "Lemma B.1"]
    readings:
      - choice: "the non-degeneracy hypothesis"
        reading: "liminf of sigma_n^2 = Var(sqrt(m_n) theta_hat) is positive (Assumption 5), not the same for the conditional-expectation part"
        evidence: "Assumption 5 as printed; the proof moves to the conditional-expectation part through (mink), which is the source of the equivalence up to the step-1 remainder"
      - choice: "cited Lemma B.2 (Ross 2011, Theorem 3.6), used in the proof"
        reading: "for a dependency graph with maximal degree Psi, mean-zero summands with finite fourth moments and W = sum X_i / sigma, the Wasserstein distance is at most Psi^2 sigma^-3 sum E|X_i|^3 + sqrt(28) Psi^{3/2} (sqrt(pi) sigma^2)^-1 (sum E X_i^4)^{1/2}"
        evidence: "the printed lemma has W = sum X_i / sigma^2; with that W the variance is not 1, while the bound is the unit-variance bound rescaled by sigma (checked by rescaling against the unit-variance form in ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean, not against Ross's text)"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Suppose $m_n\rightarrow\infty$ and $m_n=o(n)$. Under Assumptions 1--5, $(\hat\sigma^2-\mathcal{R}_n)/\sigma_n^2 \plimarrow 1$, where
      \mathcal{R}_n = \frac{m_n}{n} \hat{\tilde{\sigma}}^2 \quad\text{and}\quad \hat{\tilde{\sigma}}^2 = \frac{1}{n} \sum_{i\in\N_n} \sum_{j\in\N_n} (\E[Z_i] - \E[\bar{Z}]) (\E[Z_j] - \E[\bar{Z}]) A_{ij}.
    inherits: ["Assumption 1", "Assumption 2", "Assumption 3", "Assumption 4", "Assumption 5"]
    depends_on: ["Theorem 1", "Theorem 3", "Definition: variance estimator"]
    readings:
      - choice: "E[Z-bar]"
        reading: "E[Z-bar] = E[theta_hat], the mean of the average of the Z_i, so (E[Z_i] - E[Z-bar]) is the centered expected summand"
        evidence: "Z-bar = n^-1 sum Z_i is declared equivalent to theta_hat"
  - label: "Eq. (A.1)"
    kind: "result"
    source: "own"
    statement: |
      Observe that $m_n/n=o(1)$, and $\hat{\tilde{\sigma}}^2$ is essentially a HAC variance estimator with ``kernel'' $A_{ij}$. More precisely, $A_{ij}$ is sandwiched between two uniform kernels:
      \bm{1}\{\rho(i,j) \leq \kappa_n\} \leq A_{ij} \leq \bm{1}\{\rho(i,j) \leq 2r_n+\kappa_n\}.
      This is a consequence of the construction of clusters. The lower bound holds because $\Lambda_i$ must include $i$'s $\kappa_n$-neighborhood. The upper bound is achieved if $i$ is located at a corner shared by four clusters, and each such cluster intersects some $\kappa_n$-neighborhood that is maximally distant from the cluster.
    inherits: ["Assumption 4"]
    depends_on: ["Definition: Lambda and the decomposition (AB)", "Definition: variance estimator"]
    readings:
      - choice: "the equation number"
        reading: "the first numbered equation of Appendix A, label Asw"
        evidence: "numberwithin equation section in Appendix A, and no earlier numbered display in the appendix"
  - label: "Definition: mixing coefficient"
    kind: "definition"
    source: "own"
    statement: |
      $\alpha(\mathcal{A},\mathcal{B}) = \sup\{ \abs{\prob(A \cap B) - \prob(A) \prob(B)}; A \in \mathcal{A}, B \in \mathcal{B} \}$. For $U,V \subseteq \N_n$, let $\alpha_n(U,V) = \alpha(\sigma_n(U), \sigma_n(V))$, where $\sigma_n(U)$ is $\sigma$-algebra generated by $\{\tilde{Z}_i\}_{i\in U}$. The $\alpha$-mixing coefficient of $\{\tilde{Z}_i\}_{i\in\N_n}$ is $\bar{\alpha}(u,v,r) = \sup_n \sup_{U,V} \{\alpha_n(U,V); \abs{U}\leq u, \abs{V}\leq v, \rho(U,V) \geq r\}$ for $u,v\in\mathbb{N}$, $r\in\R_+$, and $\rho(U,V) = \min\{\rho(i,j)\colon i \in U, j \in V\}$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption SA.1"
    kind: "assumption"
    source: "own"
    statement: |
      The mixing coefficient satisfies $\bar{\alpha}(u,v,r) \leq (u+v)^\varsigma \hat{\alpha}(r)$ for $\varsigma \geq 0$ and $\sum_{r=1}^\infty r^{2(\varsigma+1)-1} \hat\alpha(r) < \infty$.
    inherits: []
    depends_on: ["Definition: mixing coefficient"]
    readings:
      - choice: "the number"
        reading: "Assumption A.1 of the arXiv v4 numbering (the first secassump of Appendix A); the library writes it SA.1"
        evidence: "secassump is numbered within the section, and Appendix A is the section 'Bias of the Variance Estimator'"
  - label: "Assumption SA.2"
    kind: "assumption"
    source: "own"
    statement: |
      (a) $\E[\tilde{Z}_i]=\E[\tilde{Z}_j]$ for all $i,j$. (b) $\var(n^{-1/2} \sum_{i=1}^n \tilde{Z}_i) \plimarrow \tilde\sigma^2 < \infty$.
    inherits: []
    depends_on: []
    readings:
      - choice: "mode of convergence in (b)"
        reading: "the variance is a number, so the arrow is ordinary convergence of reals"
        evidence: "the variance of a sum is deterministic; the text says 'the only substance of the assumption is the existence of a limit'"
  - label: "Theorem SA"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1, 2, SA.1, and SA.2, if $m_n \rightarrow \infty$, then (a) $\E[\hat{\tilde{\sigma}}^2] \rightarrow \tilde\sigma^2$, and (b) $\var(\hat{\tilde{\sigma}}) = O(n^2 / m_n^3)$. ... In this case, Theorem SA yields
      \mathcal{R}_n = \underbrace{\frac{m_n}{n}}_{o(1)} \underbrace{\hat{\tilde{\sigma}}^2}_{\plimarrow \tilde\sigma^2 \geq 0} \plimarrow 0.
      ... we still have $\var(\mathcal{R}_n) = O(m_n^{-1})$, so again $\mathcal{R}_n = o_p(1)$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption SA.1", "Assumption SA.2"]
    depends_on: ["Theorem SA(a)", "Theorem SA(b)", "Eq. (A.1)", "Theorem 4"]
    readings:
      - choice: "which number the paper gives it"
        reading: "Theorem A.1 of the arXiv v4 numbering (the only sectheorem of Appendix A); the library labels the theorem 'Theorem SA' and its two parts 'Theorem SA(a)' and 'Theorem SA(b)'. The label 'Theorem SA' here carries the theorem together with the claim R_n = o_p(1) that the text derives from it"
        evidence: "sectheorem is numbered within the section; the text after the theorem derives R_n = o_p(1) from (a) and (b) and m_n / n = o(1)"
      - choice: "which statistic R_n is"
        reading: "R_n as in Theorem 4, with E[Z_i] replaced by Z~_i and E[Z-bar] by the sample mean of the Z~_i; Section 7 writes R_n = (m_n / n) times the HAC statistic centered at E[Z-bar~] instead, which is a different object"
        evidence: "Theorem 4 defines R_n through E[Z_i] - E[Z-bar] for the fixed potential outcomes; conditioning on the outcomes turns these into Z~_i and the mean of the Z~_i, not E[Z-bar~]"
      - choice: "m_n = o(n)"
        reading: "the consequence R_n = o_p(1) uses m_n / n = o(1)"
        evidence: "the underbrace marks m_n / n as o(1), and Theorem 4 assumes m_n = o(n)"
  - label: "Theorem SA(a)"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1, 2, SA.1, and SA.2, if $m_n \rightarrow \infty$, then (a) $\E[\hat{\tilde{\sigma}}^2] \rightarrow \tilde\sigma^2$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption SA.1", "Assumption SA.2"]
    depends_on: ["Eq. (A.1)"]
    readings:
      - choice: "what sigma-tilde-hat-squared is"
        reading: "(1/n) sum_i sum_j (Z~_i - E[Z-bar~]) (Z~_j - E[Z-bar~]) A_ij, centered at the population mean, which under SA.2(a) is the common mean nu"
        evidence: "the displayed definition in Appendix A has the second factor Z~_i where Z~_j is meant (typo); the proof's use of U_in = Z~_i - E[Z~_i] fixes the intended reading"
  - label: "Theorem SA(b)"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions 1, 2, SA.1, and SA.2, if $m_n \rightarrow \infty$, then ... (b) $\var(\hat{\tilde{\sigma}}) = O(n^2 / m_n^3)$.
    inherits: ["Assumption 1", "Assumption 2", "Assumption SA.1", "Assumption SA.2"]
    depends_on: ["Eq. (A.1)"]
    readings:
      - choice: "var of sigma-tilde-hat or of its square"
        reading: "the variance of the squared statistic, var(sigma-tilde-hat^2)"
        evidence: "Section 4 states 'var(sigma-tilde-hat^2) = O(n^2 / m_n^3)' and deduces var(R_n) = O(1/m_n) by multiplying by (m_n / n)^2; sigma-tilde-hat itself is the square-form statistic, so the printed var(sigma-tilde-hat) is a typo"
  - label: "Theorem SA under near-epoch dependence"
    kind: "result"
    source: "cited: Jenish (2016), Theorem 4"
    statement: |
      The results we use in fact apply to the weaker concept of near-epoch dependence, but we focus on mixing since it requires less exposition.
    inherits: []
    depends_on: ["Theorem SA"]
    readings:
      - choice: "whether the paper states a near-epoch-dependence theorem"
        reading: "no: the sentence is a remark, and the proof of Theorem SA sets the near-epoch terms H_2n, H_3n, H_4n of Jenish's proof to zero"
        evidence: "the proof of Theorem SA in Appendix A"
  - label: "Eq. (nointer)"
    kind: "result"
    source: "own"
    statement: |
      In this case, $Y_i(\bm{D}) = Y_i(D_i)$, and we replace $T_{1i}$ with $D_i$ and $T_{0i}$ with $1-D_i$ ... we set $A_{ij}=0$ for all $i\neq j$ ... and set $m_n=n$ ... With these changes, $Z_i = (D_i/p - (1-D_i)/(1-p))Y_i$, and
      \mathcal{R}_n = \frac{1}{n} \sum_{i\in\N_n} (\tau_i - \bar{\tau})^2
      for $\tau_i = Y_i(1)-Y_i(0)$ and $\bar{\tau} = n^{-1} \sum_{i\in\N_n} \tau_i$.
    inherits: []
    depends_on: ["Theorem 4"]
    readings:
      - choice: "no-interference setting"
        reading: "each unit is its own cluster (A_ij = 1 only for i = j), m_n = n, exposure T_1i = D_i and T_0i = 1 - D_i, with the p of the Bernoulli(p) design"
        evidence: "the replacements listed in the paragraph before the display"
  - label: "Remark: Necessity of rate condition"
    kind: "result"
    source: "own"
    statement: |
      Assumption 3(b) of Jenish and Prucha (2009) and Assumption 4(c) of Jenish and Prucha (2012) impose the same minimum rate of decay as Assumption 3 on various measures of spatial dependence ... to establish central limit theorems. If the rate is slower, then the variance can be infinite. ... Note that $\abs{\{j\colon \rho(i,j)=s\}} \leq 8s$, with equality achieved for all $i$ not near the boundary of the population region. Thus, for large $n$, a finite variance requires that $f(s)$ decay with $s$ faster than $s^{-2}$.
    inherits: ["Assumption 2"]
    depends_on: ["Remark: variance identity in Necessity of rate condition"]
    readings:
      - choice: "the set whose cardinality is counted"
        reading: "lattice points of Z^2 at sup distance exactly s from i, in the lattice setting of the remark (units on the integer lattice, boundary ignored for the equality)"
        evidence: "the remark places the units on Z^2, and the count 8s is that of a square shell"
  - label: "Remark: variance identity in Necessity of rate condition"
    kind: "result"
    source: "own"
    statement: |
      \var\left( \frac{1}{\sqrt{n}} \sum_{i=1}^n Z_i \right) = \frac{1}{n} \sum_{i=1}^n \sum_{s=0}^\infty \sum_{j: \rho(i,j)=s} \cov(Z_i,Z_j) = \sum_{s=0}^\infty f(s) \frac{1}{n} \sum_{i=1}^n \abs{\{j\colon \rho(i,j)=s\}}.
    inherits: []
    depends_on: []
    readings: []
  - label: "Remark: Confidence interval"
    kind: "result"
    source: "own"
    statement: |
      As previously discussed, the bias of $\hat\theta_n$ is $o(m_n^{-1/2})$ for the near-optimal designs discussed at the end of Section 3. Thus, for such designs, the preceding discussion justifies the use of $\hat\theta \pm 1.96 \cdot \hat\sigma m_n^{-1/2}$ as an asymptotic 95-percent CI for $\theta_n$, where $\hat\sigma^2$ is defined in (hatsigma).
    inherits: ["Theorem 1", "Theorem 3", "Theorem 4"]
    depends_on: ["Theorem 1", "Theorem 3", "Theorem 4", "Theorem SA"]
    readings: []
symbols:
  - name: "a_n lesssim b_n"
    meaning: "a_n / b_n = O(1); a_n gtrsim b_n means b_n / a_n = O(1) (defined before Theorem 1)"
  - name: "Z~_i"
    meaning: "E[Z_i | {Y_i(d)} for all d], the expectation over D given the potential outcomes, in Appendix A (potential outcomes random); distinct from E[Z_i | F_i], the conditional expectation given the treatments of i's own cluster and kappa_n-neighborhood"
  - name: "sigma_n^2, sigma-tilde_n^2"
    meaning: "sigma_n^2 = Var(sqrt(m_n) theta_hat); sigma-tilde_n^2 = Var(sqrt(m_n) n^-1 sum_i E[Z_i | F_i]) in the proof of Theorem 3"
  - name: "psi(s) and s^-gamma"
    meaning: "psi takes real arguments; the sums of s psi(s) run over integers s at least 1"
  - name: "SA"
    meaning: "the library's label for Appendix A of the arXiv v4 numbering (Theorem A.1, Assumptions A.1 and A.2)"
```

## Findings

### 1. The Theorem 2 construction violates Assumption 3

**The supplement's construction** is
`Yᵢ(d) = (∏_{j∈Q(i, rₙ/2)} dⱼ) · ∑ₛ |ψ'(s)| · (treated share at distance s)`.

**The flawed step.** To verify Assumption 3 the supplement writes: "If it is not the
case that dⱼ = 1 for all j ∈ Q(i, rₙ/2), then |Yᵢ(d) − Yᵢ(d′)| = 0." That holds only
when `s ≥ rₙ/2`.

- For `s < rₙ/2`, `d` and `d′` can agree on `N(i, s)` and still differ at a unit
  inside the gate `Q(i, rₙ/2)`.
- Then `|Yᵢ(d) − Yᵢ(d′)| = Yᵢ(1) = ∑ₜ |ψ'(t)|`, a constant that doesn't depend on `n`.

**Numerically** (`γ = 3`, `rₙ = 8`), flipping one unit at distance `s + 1` moves
`Yᵢ` by 0.247, against `ψ(2) = 0.125` and `ψ(3) = 0.037`.

**Why no ψ can work.** `rₙ → ∞` whenever `mₙ = o(n)`, so Assumption 3 would need
`ψ(s) ≥ 0.247` for every `s`, which contradicts `∑ s ψ(s) < ∞`. Lean has both halves:
`gate_interference_lower` and `not_summable_of_const_le`.

**The repair.**

- Drop the gate. Use the linear outcome `linB` with
  `B_ij = w_{ρ(i,j)} / |ring|` and `w_t = ψ(t) − ψ(t+1)`, which satisfies Assumption 3
  with ψ itself (`interference_linB`: the tail mass telescopes).
- For the variance lower bound, add a constant outcome.

With the repair:

- **Bias.** The exact bias is `−(1/n) ∑ᵢ ∑_{j: C(j) ∉ Γᵢ} Bᵢⱼ` (`bias_expHat_linB`,
  checked to 12 digits by enumeration), which is `≳ ψ(1.5 rₙ)` from interior units.
- **Variance.** For `1 + ε·linB`, Harris gives nonnegative covariances, so the
  variance is `≳ 1/m`.

The Lean proof of the repaired theorem is in `LeungLowerBound.lean`.

- **`ringOut_bias_var_ge`.** On the lattice `{0,…,L−1}²` with `L = 2rk` (so `m = k²` clusters),
  with `ψ ≥ 0` antitone and `∑ (s+1)ψ(s/6) ≤ Sψ`, the outcome
  `Yᵢ(d) = 1 + ε ∑ⱼ Bᵢⱼ dⱼ` has these properties, for an explicit `ε ∈ (0, 1]`
  depending only on `p, ψ(0), Sψ`:
  - it satisfies Assumption 1 (`|Y| ≤ 1 + ψ(0)`) and Assumption 3 with `ψ`;
  - `|bias| ≥ (ε/4)(ψ(⌈3r/2⌉) − ψ(rk + 1))`;
  - `Var θ̂ ≥ 1/(64 p(1−p) k²)`.
- **How the variance bound is proved.** Harris applied to the constant part, plus a
  subtraction bound `Var(X + εL) ≥ Var X/2 − ε² Var L`, with `Var L` bounded by
  `expHat_bias_var_le`.
- **`ringOut_bias_var_ge_powerLaw`.** For Leung's `ψ(s) = min(s^{−γ}, 1/2)`, `γ > 2`, `r ≥ 4`,
  `k ≥ 2`, the bias bound becomes a positive constant times `ψ(1.5 r)`, which is exactly
  the paper's `≳ ψ(1.5 rₙ)`.
- **Scope of the repair.** The repaired lower bounds are proved on the lattice
  `{0, …, 2rk − 1}²` with integers `r, k`, so `n = 4r²k²`, `mₙ = k²` and `rₙ` an integer. The
  constants do not depend on `r` or `k`, so this gives a sequence of populations along
  `n = 4r²k²`. The paper claims the bounds for every `n` and every design sequence
  `mₙ ∈ {4ˢ}`; other `n` need padding units outside the lattice (as the supplement does) or a
  boundary-adjusted construction, and that step is not formalized. The supplement takes
  `Rₙ = 0.5√n`, so `rₙ = 0.5√(n/mₙ)`, matching the Lean; Section 2.2's `rₙ = √(n/mₙ) + o(1)` is
  right only for the region constant `c = 1`.
- **A second slip in the supplement's check of Assumption 3.** It verifies the construction with
  `ψ̃(s) = |ψ'(s)| + ψ(s)` ("`∑ s(|ψ'(s)| + ψ(s)) < ∞`, as desired"), not with the stated
  `ψ = min{s^{−γ}, 0.5}`. For this `ψ`, `ψ̃ ≤ (1 + γ)ψ`, so rescaling the outcomes by
  `1/(1 + γ)` would fix it; harmless next to the gate problem, and the Lean repair uses `ψ` itself.

### 2. Eq. (A.1)'s upper bandwidth

Section 7 sandwiches the dependency kernel as
`1{ρ ≤ κₙ} ≤ Aᵢⱼ ≤ 1{ρ ≤ 2rₙ + κₙ}`.

- **The lower bound is right.**
- **The upper bound is not.** Unit `i` can be `κ` outside one side of a cluster and
  `j` `κ` outside the other. Then `ρ(i,j)` approaches `2κ + 2r = 3r`. With `r = 4`:
  `ρ = 11 > 10 = 2r + κ`. Enumeration on `r = 6` finds 17 > 15.
- The proof of Theorem 3 uses the correct `3rₙ`.
- **Only a constant changes:** the bandwidth stays of order `rₙ`, which is all Theorem
  SA uses.

### 3. Lemma B.1, step 1

**The slip.** The covariance bound is stated as `c ψ(max{t, κₙ})` with `t` the
distance from `i` to its cluster boundary. But the `Cov(Xᵢ, Rⱼ)` term is controlled by
`ψ(max{tⱼ, κₙ})`, not `tᵢ`.

**Why it's harmless.** The subsequent double sum is symmetric in `i, j`, so the bound
holds with `tᵢ` and `tⱼ` summed.

**What the formal proof does.** It avoids contour sums altogether:

- **Near pairs** (`ρ < 2κ + D`) get the crude bound `2(W·Y)²`.
- **Far pairs** use `L^∞` approximations `E[Zᵢ | Fᵢ(a)]` with `a = (ρ − D)/2`
  (`abs_Cov_le_of_approx`).
- That gives `Var(θ̂) ≲ r²/n + 1/n ≍ 1/m`, which is Theorem 1.

**What is lost.** Leung's sharper `[B] ≲ (n m)^{-1/2}` isn't needed for Theorem 1. Nor
is it needed for Theorem 3's step 1, where the crude bounds already give
`e_n ≤ C ψ(rₙ/2)² + C′ mₙ/n → 0` (`var_sum_remZ_bound_le`).

**Lemma B.1 in full (2026-12-09, `LeungLemmaB1.lean`).** The sharper bound is now proved,
with the step-1 slip corrected.

- `var_expHat_eq_termA_add_termB` splits `Var(θ̂)` as in eq. (AB): `[A]` sums over pairs whose
  watched clusters meet (`j ∈ Λᵢ`, `Aᵢⱼ = 1`), and `[B]` over pairs whose watched clusters are
  disjoint (`j ∉ Λᵢ`, `Aᵢⱼ = 0`). Lemma B.1 bounds `[B]` (Lean's `termB`).
- **Step 1, corrected (`abs_Cov_expZ_le_disjoint`).** For a pair with disjoint watched
  clusters, `|Cov(Zᵢ, Zⱼ)| ≤ K (ψ(max{κ, tᵢ}) + ψ(max{κ, tⱼ}))` with
  `K = 2W₄²(2Y + Ψ₀)`, `W₄ = 1/p⁴ + 1/(1−p)⁴` and `tᵢ` the depth of `i` inside its cell. Both
  depths appear, as finding 3 says. Far pairs get `K ψ((ρ − D)/2)` (`abs_Cov_expZ_le_far`).
- **Step 2, the contour sum (`sum_psi_depth_le`).** `∑ᵢ ψ(depth(i)) ≤ |cells| · c(r + 1)(2Ψ₀ + Sψ)`
  with `c = 4(1/ρ₀ + 1)(2/ρ₀ + 1)` and `Sψ ≥ ∑ₛ (s + 1) ψ(s/6)`. Units at depth in
  `[s, s+1)` lie in an annulus about the cell centre, which holds `≤ c(s+1)` separated points.
- **Rate (`abs_termB_le_sqrt`).** If `m ≤ n`, `1 ≤ r`, `r² ≤ c₀ n/m` and the grid has at most `m`
  cells, then
  `|[B]| ≤ (2 · 2Kc(2Ψ₀ + Sψ)(6/ρ₀ + 1)² c₀^{3/2} + K c Sψ) / √(n m)`.
  The factor `(6/ρ₀ + 1)²` counts the units within `3r` of a unit (`card_near_le`).
- **Witness (`abs_termB_le_sqrt_witness`).** On the `(16 · 2^q)²` lattice with `r = 2`,
  `m = (4 · 2^q)²` and `c₀ = 1/4`, every hypothesis holds for the spillover outcomes
  `Yᵢ(d) = d_{partner(i)}`. Partners are 8 apart, beyond the exposure radius `κ = 1`. The
  interference bound is `ψ(s) = 1[s < 8]`, so `ψ(0) = 1 > 0` as Assumption 3 requires,
  `Ψ₀ = 1` and `Sψ = 1176`. `μD_interferes` shows that fixing every treatment within 7 of `i`
  does not fix `Yᵢ`.
  - An earlier witness (`Yᵢ(d) = dᵢ`, `ψ(s) = 1[s < 0]`) was vacuous. It had `ψ(0) = 0`, against
    Assumption 3. Each `Zᵢ` then depended only on `i`'s watched clusters, so `[B] = 0`
    identically. The test also summed the meeting pairs, which is `[A]`.
  - `test_lemmaB1_witness_grid` enumerates all `2^16` cluster assignments at `q = 0` with
    `p = 1/2`. It checks that `[A] + [B] = Var(θ̂)` and that `[B]`, the sum over pairs with
    `Aᵢⱼ = 0`, is `70/1024 ≈ 0.068 > 0`. It also checks that `[B]` is within the Lean bound.
    The bound's constant is loose: about `6.9 × 10⁷`.
  - `[B] ≠ 0` is checked in Python only. The Lean witness proves the hypotheses and the bound.

### 4. Smaller points

- **Ross (2011) Thm 3.6 is quoted with `W = ∑Xᵢ/σ²`.** It should be `∑Xᵢ/σ`.
- **Theorem 3's CLT uses a dependency graph of degree `≍ n/mₙ`.** The CLT in
  Causalean assumed bounded degree. `Core/Probability/GrowingDegreeCLT.lean` proves the Ross-type
  bound `Var(∑ XᵢTᵢ) ≤ 8Ψ³NB⁴`. With Leung's scaling (`Ψ ≍ n/m`, `B ≍ √m/n`) this is
  `≍ 1/m`, so the CLT holds for every `mₙ → ∞`, including `n^{2/3}`. Causalean's
  cruder `Ψ⁵` bound would have required `mₙ ≫ n^{2/3}`.
- **Non-degeneracy form.** `expHat_clt` and `sigmaHat_consistent` assume
  non-degeneracy as `sd(√m (1/n) ∑ Xᵢ) ≥ σmin` for all large `n`
  (`∀ᶠ n in atTop`), for the conditional-expectation part. Leung assumes
  `liminf σₙ > 0`. The two are equivalent up to finitely many `n`, since
  `|σₙ − σ̃ₙ| ≤ √eₙ → 0`, which the formal proof establishes. Until 2026-10-01 the
  hypothesis read "for every `n`", which made both theorems vacuous (finding 6).
- **Supplement Theorem 2, check of Assumption 3.** The sum starts at `t = max{s, rₙ/2}`
  but should start at `t > s`. This is secondary to finding 1.

### 6. Our own error: `expHat_clt` and `sigmaHat_consistent` were vacuous

**The bug.** This was an error in the formal statements, not in the paper.

- The statements had `hcard : ∀ n, card (U n) = n` together with
  `hσ : ∀ n, σmin ≤ sd(kₙ ∑ Xᵢ)` and `0 < σmin`.
- At `n = 0` there are no units. The sum is empty, its variance is 0, and `hσ 0` says
  `σmin ≤ 0`. So the hypotheses were inconsistent, and both theorems held vacuously.
- The dependency `Deps.stein_cdf_clt_of_depGraph_leung` had the same flaw. With `n`
  summands at stage `n`, `hvar : ∀ n, E[(∑ Xᵢ)²] = 1` fails at `n = 0`.
- fix-jw-upper found it. The inconsistency is confirmed by a Lean proof of `False` from
  the old hypotheses (scratch file).

**The fix** (authorized change of statement).

- The non-degeneracy hypotheses `hσ` (both theorems) and `hvar` (Stein lemma) now hold
  eventually (`∀ᶠ n in atTop`). That is Leung's own `liminf σₙ > 0`.
- The Stein lemma applies the growing-degree CLT to the shifted stages `n + N`.
- `expHat_clt` standardizes by `max(σ'ₙ, σmin)`, which equals `σ'ₙ` eventually.
- The helper `cdf_tendsto_of_decomp` now takes an eventual hypothesis too.
- No other hypothesis or conclusion changed.

**Satisfiability is now checked in Lean** (`LeungWitness.lean`).

- **The model.** Units `Fin n`, each its own cluster with `Γᵢ = {i}`, `Mₙ = n + 1`, and
  no interference: `Yᵢ(d) = 1[dᵢ]`.
- **What holds.** The remainder is zero, and `Var(kₙ ∑ Xᵢ) = ((n+1)/n)(1−p)/p`.
- **Result.** `expHat_clt_witness` and `sigmaHat_consistent_witness` apply the theorems
  to this model with every hypothesis discharged. For Theorem 4 that means `εₙ = 0` and
  `V = 2(1−p)/p`.

**Audit of the other M13 statements.**

- **Not sequence-indexed:** `ringOut_bias_var_ge` and `ringOut_bias_var_ge_powerLaw` (concrete
  constructions; for example `ψ ≡ 0`, or `r = 4, k = 2`), `rate_of_bound`,
  `var_sum_remZ_bound_le`, `var_sum_remZ_grid_le` and `expHat_bias_var_le`. Each has fixed parameters
  with satisfiable hypotheses.
- **Theorem SA (`tendsto_prob_biasR_of_separated*`):** `hcard` is harmless here, since every
  `n`-indexed hypothesis is universally quantified over units, or is a bound that holds
  at `n = 0`. Constant potential outcomes satisfy them all, including independence and
  mixing.

### 5. Theorem SA: the bias term vanishes

**The claim.** Section 7 makes the potential outcomes random and writes
`Z̃ᵢ = E[Zᵢ | potential outcomes]`. Under Assumptions SA.1 (α-mixing of `Z̃`, with
`ᾱ(u,v,r) ≤ (u+v)^ς α̂(r)` and `∑ r^{2ς+1} α̂(r) < ∞`) and SA.2 (a common mean, and a
limit for `Var(n^{-1/2} ∑ Z̃ᵢ)`), with `mₙ → ∞`, it claims:

- (a) `E σ̃̂² → σ̃²`;
- (b) `Var σ̃̂² = O(n²/m³)`;
- hence `Rₙ = (m/n) σ̃̂² = o_p(1)`.

The proof applies Jenish's (2016) spatial-HAC Theorem 4 wholesale.

**What the formal proof does instead.** It skips HAC theory and bounds `E[Rₙ²]` directly.

- **Exact algebra (`sum_centered_eq`).** Theorem 4's `Rₙ` centers at the sample mean
  `Z̃̄`. It is exactly the quadratic form `(m/n²) ∑ᵢⱼ wᵢⱼ XᵢXⱼ` in `Xᵢ = Z̃ᵢ − ν`, with
  centered weights `wᵢⱼ = Aᵢⱼ − rᵢ/n − cⱼ/n + T/n²`. So `|wᵢⱼ| ≤ Aᵢⱼ + 3Δ_A/n`.
- **Second moment (`integral_quadForm_sq_le`).** `E[(∑ wXX)²] ≤ ∑ |w||w| β + (∑ |w| γ)²`,
  where `β` bounds the fourth-order covariances `Cov(XᵢXⱼ, XₖXₗ)` and `γ` bounds `E[XᵢXⱼ]`.
- **Mixing gives `β` and `γ`.** By Ibragimov's inequality,
  `|Cov(XᵢXⱼ, XₖXₗ)| ≤ 4 α({i,j},{k,l}) B⁴` (`abs_cov4_le_of_mixing`). Mathlib has no
  mixing theory; PaperLib's `abs_covariance_le_four_mul_alphaMixing` proves `|Cov(f, g)| ≤ 4αFG`
  for bounded `f, g` measurable for σ-algebras with α-mixing coefficient `α`, and
  `abs_cov_comp_le_of_mixing` applies it to the σ-algebras generated by `(Zᵢ, Zⱼ)` and
  `(Zₖ, Zₗ)`. (An earlier in-repo proof, `Core/Probability/Ibragimov.lean`, used a discrete
  layer-cake argument; it was removed 2026-12-09.) Equality holds for a fair sign, `f = g = ±1`.
- **Counting.** `sum_quad_decay_le` gives `≤ 4 n a² Λ`, where `Λ = supₓ ∑ₖ α̃(ρ(x, k))`.
  On a `ρ₀`-separated set, `Λ ≤ 4(1/ρ₀ + 1)(2/ρ₀ + 1) ∑ₛ (s+1) α̃(s)` (`decay_sum_le`,
  annulus counts).
- **Result (`integral_biasR_sq_le_of_mixing`).**
  `E[Rₙ²] ≤ (2W₄Y)⁴ (256 c² Λ/n + 256 ((m + 3c) Λ/n)²)` when the rows of `A` sum to at
  most `c n/m`. Chebyshev then gives `tendsto_prob_biasR_of_mixing`: `Rₙ → 0` in probability
  whenever `mₙ/n → 0`.
- **Finite-range dependence (`tendsto_prob_biasR_of_separated`, `tendsto_prob_biasR_of_depGraph`).** Pairs are
  independent once all cross distances exceed `h`. This is proved separately via
  `IndepFun`, with constants `128, 1` and `Δ ≤ (2h/ρ₀ + 1)²`.

**Hypotheses compared with the paper's.**

  | Paper                                                     | Formal version                                                                                                                                                                        |
  | --------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | SA.1: mixing over sets of any size, `∑ r^{2ς+1} α̂(r) < ∞` | Mixing over pairs only, with `α̃(r) ≥ ᾱ(2,2,r)` nonincreasing and `∑ (s+1) α̃(s) < ∞`. SA.1 implies this, taking `α̃(r) = ᾱ(2,2,r) ≤ 4^ς α̂(r)`, since `s ≤ s^{2ς+1}`. `ς` plays no role. |
  | SA.2(a): common mean                                      | Same (`hν`). It is necessary: with a deterministic smooth `τᵢ` and `m = 64`, `Rₙ ≈ 1.4` on grids of both 1,024 and 4,096 units (`test_superpop_bias_term_vanishes_monte_carlo`).      |
  | SA.2(b): `Var(n^{-1/2}∑Z̃) → σ̃²`                           | Not needed for `Rₙ → 0`.                                                                                                                                                              |
  | `mₙ → ∞`                                                  | Not needed. `mₙ/n → 0` is needed, and Theorem 4 already assumes it.                                                                                                                   |
  | Assumptions 1–2, Remark 3                                 | Bounded outcomes `\|μ\| ≤ Y`, `ρ₀`-separated units, `\|Γᵢ\| ≤ 4`, and rows of `A` summing to at most `c n/m`, as in `sigmaHat_consistent`.                                                 |
  | Near-epoch dependence (mentioned)                         | Not covered.                                                                                                                                                                          |

**Parts (a) and (b), for the `ν`-centered statistic.** Part (a) is proved exactly under
finite-range dependence, and as a limit under mixing in finding 7. Part (b) is proved under
both.

- **(a) (`integral_hac_eq_of_cover`).** Once `A` covers every dependent pair, `E σ̃̂²` equals
  `Var(n^{-1/2} ∑ Z̃ᵢ)` exactly, not just in the limit. That holds once `κₙ ≥ h`, by the
  lower sandwich in (A.1).
- **(b) (`var_hac_le`).** `Var σ̃̂² ≤ 8 (2W₄Y)⁴ c² Δ n/m²`, which is `O(n/m²)`. This
  is sharper than the paper's `O(n²/m³)` because `m ≤ n`. The paper's bound comes from
  Jenish's generic `β^{3d}/n` and is conservative, not wrong.
- **(b) under α-mixing (`var_hac_le_of_mixing`, `var_hac_le_of_separated_mixing`,
  `isBigO_var_hac_of_mixing`, 2026-12-16).** The same calculation, with Ibragimov's
  inequality in place of independence, gives `Var σ̃̂² ≤ 16 B⁴ c² Λ n/m²`, where `B = 2W₄Y`
  and `Λ ≤ 4(1/ρ₀ + 1)(2/ρ₀ + 1) ∑ₛ (s+1) α̃(s)`. The constant does not depend on `n`, so
  `Var σ̃̂² = O(n/m²)`; with `mₙ ≤ n` (Assumption 4) this gives the paper's `O(n²/m³)`
  (`isBigO_var_hac_paperRate_of_mixing`).
  - **Is pair mixing enough?** Yes. `Var σ̃̂²` is a sum of `uᵢⱼ uₖₗ Cov(XᵢXⱼ, XₖXₗ)`, and
    `XᵢXⱼ` is a bounded function of the pair `(Z̃ᵢ, Z̃ⱼ)`. So Ibragimov's inequality needs only
    the α-mixing coefficient between the σ-algebras of two pairs, `ᾱ(2, 2, r)` with `r` the
    minimum cross distance, which is the hypothesis `tendsto_prob_biasR_of_mixing` already
    carries. SA.1 implies it with `α̃(r) = ᾱ(2, 2, r) ≤ 4^ς α̂(r)`. `ᾱ(2, 2, ·)` is
    nonincreasing by definition, and `∑ₛ (s+1) α̃(s) ≤ α̃(0) + 2 · 4^ς ∑_{s≥1} s^{2ς+1} α̂(s)`
    is finite. Overlapping or coincident pairs have cross distance 0 and are bounded by `α̃(0)`,
    which is at most `1/4`.
  - **Not needed:** `mₙ → ∞` and SA.2(b). The bound holds at every `n`.

**Findings in Section 7.**

- **Centering slip (harmless).**
  - Theorem 4 defines `Rₙ` with `E[Zᵢ] − E[Z̄]`. Given the outcomes, that is
    `Z̃ᵢ − Z̃̄`, centered at the sample mean.
  - Section 7 rewrites it as `(m/n) σ̃̂²` with `σ̃̂²` centered at `E[Z̃̄]`, the population
    mean. That is not an identity. For symmetric `A`, with `Xᵢ = Z̃ᵢ − ν`, row sums `sᵢ`
    and `T = ∑ sᵢ`, the two differ by `(m/n²)(−2 X̄ ∑ᵢ sᵢXᵢ + X̄² T)`.
  - The formal proof handles the sample-centered `Rₙ` directly through the `centW`
    weights, so the conclusion stands.
- **Typos.**
  - The display defining `σ̃̂²` has `(Z̃ᵢ − ·)(Z̃ᵢ − ·)`. The second factor should be `Z̃ⱼ`.
  - Part (b) is stated for `var(σ̃̂)`. It should be `var(σ̃̂²)`.
- **Bandwidth.** The proof takes `βₙ = 2rₙ + κₙ` from the wrong upper bound in (A.1)
  (finding 2). Only constants change.
- **Missing hypothesis in (a).** Part (a) needs the kernel bandwidth `κₙ` to diverge, that
  is `mₙ = o(n)`, not just `mₙ → ∞`. With bounded clusters (`mₙ = n/4`), `A` has bounded
  reach. Under general mixing, `E σ̃̂²` then misses the long-range covariances. Finding 7
  proves a counterexample and the repaired limit statement.

**Python checks** (`tests/test_exact_leung.py`):

- `test_superpop_centering_identity`;
- `test_superpop_second_moment_finite_range`, by exact enumeration of a finite-range
  process on a line: the covariances vanish off near quadruples, and the
  `E[Rₙ²]` bound holds with Lean's constants;
- `test_superpop_parts_a_b`;
- `test_superpop_part_b_mixing`: for a Markov chain of signs on a line, with the pair
  α-mixing coefficients enumerated exactly, the bound of `var_hac_le_of_mixing` holds;
- `test_ibragimov_covariance_inequality`, on random laws, including the equality case;
- `test_superpop_conditional_mean_is_local_effect`, which checks `Z̃ᵢ = τᵢ` by enumerating
  all 2¹⁶ assignments;
- `test_superpop_bias_term_vanishes_monte_carlo`: `E[Rₙ²]` falls by 16 when `m/n` falls
  by 4, and `Rₙ` stays of order one without mean homogeneity.

### 7. Theorem SA(a) omits the hypothesis `κₙ → ∞` (2026-12-09)

**The statement.** Theorem SA assumes Assumptions 1, 2, SA.1, SA.2 and `mₙ → ∞`, and part
(a) concludes `E σ̃̂² → σ̃²`. I re-read the LaTeX (Section 7, `\begin{theorem}[SA]` and its
proof). The proof cites Step 2 of Jenish's (2016) Theorem 4, which needs the HAC bandwidth to
diverge. The theorem doesn't assume that: on the grid the kernel's reach is `κₙ = rₙ/2`,
and `mₙ → ∞` allows `rₙ` to stay bounded.

**Where the proof needs it.** The proof says Jenish's `a_{r,n} = max_{ρ(i,j) ∈ [r, r+1]} |Aᵢⱼ − 1|`
"is in fact exactly zero for `n` sufficiently large due to (Asw)". The lower bound in (Asw) is
`1{ρ(i,j) ≤ κₙ}`, so that claim needs `κₙ → ∞`.

**Rating: an omitted hypothesis.** The theorem as printed is false, because it allows
bounded `rₙ` and so `mₙ ≍ n`. But the paper evidently intends `mₙ = o(n)`: Theorem 4
assumes it, and the surrounding discussion uses `mₙ = n^{2/3}`. Adding that one hypothesis
repairs the result.

**Counterexample (`hac_unbiased_fails_of_fixed_kappa`, `LeungSuperpopReach.lean`).**

- Units are the lattice points `(x + ½, y + ½)`, `0 ≤ x, y < 16 · 2^q`, so `n = (16 · 2^q)²`
  and `ρ₀ = 1`. They lie in a sup-ball of radius `Rₙ` with `Rₙ/√n = 1/2`
  (`pos_mem_region`, `region_ratio`).
- The grid radius is `r = 2` (cells of side 4, `κ = 1`), giving `m = (4 · 2^q)² → ∞` clusters
  (`card_cells_two`).
- Outcomes are random: one fair coin per unit, and `Yᵢ(d) = dᵢ · 1[ω(rep i)]`, where `rep`
  pairs columns `x` and `x + 8` within each block of 16 columns. The conditional means are
  `Z̃ᵢ = 1[ω(rep i)]` (`condMean_R`), with common mean `1/2` (SA.2(a)).
- Units at cross distance `> 8` depend on disjoint coins and are independent
  (`indep_sets`). So SA.1 holds with `α̂(s) = 0` for `s > 8`, for sets of any size.
- `Var(n^{-1/2} ∑ Z̃ᵢ) = 1/2` at every stage (SA.2(b), `σ̃² = 1/2`).
- Partners are `8 ≥ 3r = 6` apart, so `A` never links them (`depA_partner`, via
  `dist_lt_of_dep`). Hence `E σ̃̂² = 1/4` at every stage, and `E σ̃̂² ↛ σ̃²`.

`test_reach_counterexample_moments` checks the two moments, the dependence range and
`A = 0` on partners at `q = 0`.

**Repair (`tendsto_integral_hac_of_mixing`, `LeungSuperpopMixing.lean`).** Replace `mₙ → ∞` with
`κₙ → ∞`; on the grid that is `mₙ = o(n)`, which Theorem 4 already assumes. Then
`E σ̃̂² → σ̃²` under:

- bounded outcomes, `|Γᵢ| ≤ 4`, `ρ₀`-separated units, and SA.2(a) and (b);
- α-mixing between **single** units, `|P(Z̃ᵢ ∈ S, Z̃ₖ ∈ T) − P(Z̃ᵢ ∈ S) P(Z̃ₖ ∈ T)| ≤ α̃(ρᵢₖ)`,
  with `α̃` nonincreasing and `∑ₛ (s + 1) α̃(s) < ∞` (implied by SA.1);
- the lower sandwich of (A.1): `Aᵢⱼ = 1` when `ρᵢⱼ ≤ κₙ` (`depA_gridΓ_of_dist_le` on the grid).

The proof is a finite-sample bound (`abs_sigmaTilde_sub_le`):
`|E σ̃̂² − Var(n^{-1/2} ∑ Z̃ᵢ)| ≤ 4B² c Tₙ`, with `B = 2W₄Y` and `Tₙ = ∑_{s ≥ ⌊κₙ⌋} (s + 1) α̃(s)`
the tail of the decay sum (`decay_tail_sum_le`). Each covariance comes from PaperLib's
Ibragimov inequality through `abs_cov_comp_le_of_mixing`, applied to `(Z̃ᵢ, Z̃ᵢ)` and
`(Z̃ₖ, Z̃ₖ)`. `Tₙ → 0` when `κₙ → ∞` (`tendsto_sum_nat_add`).

**Witness (`tendsto_integral_hac_of_mixing_witness`, `WitnessSuperpopMixing.lean`).** The same
paired-coin model with `r_q = q + 1` meets every hypothesis, with `α̃(s) = 1[s ≤ 8]` and
`∑ (s + 1) α̃(s) = 45`; the theorem gives `E σ̃̂² → 1/2`. `test_reach_repair_covers_partners`
checks that `E σ̃̂² = 1/2` exactly once `r ≥ 16`.

**Near-epoch dependence.** Not formalized. The paper itself only states the mixing case
(Section 7: "we only focus on mixing"; the proof sets Jenish's NED terms `H₂ₙ, H₃ₙ, H₄ₙ` to
zero). A clean NED statement would need Jenish's `L²`-NED definition on an α-mixing input
field, plus the covariance bound it implies, `|Cov(Z̃ᵢ, Z̃ₖ)| ≲ α(ρ/3) + ν(ρ/3)`. Neither is in
Mathlib or PaperLib. The finite-sample bound above uses mixing only through a summable
covariance bound, so an NED version of part (a) would follow once that covariance
inequality is proved; part (b) and `Rₙ = o_p(1)` would also need fourth-order covariance
bounds under NED.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 2 | corrected | moderate | The supplement's construction violates Assumption 3 and no `ψ` can repair it (finding 1), but the theorem holds with the repaired linear construction (`ringOut_bias_var_ge`), so the main conclusion survives: a wrong proof step. |
| Theorem SA(a) | corrected | moderate | False as printed (omitted `κₙ → ∞`, finding 7); the extension is secondary and the repair is one hypothesis the paper already assumes in Theorem 4. |
| Lemma B.1 | asStated | minor | Step 1 carries the depth of the wrong unit in one covariance term; harmless by symmetry (finding 3). |
| Eq. (A.1) | corrected | minor | The upper bandwidth `2rₙ + κₙ` should be `3rₙ`; only a constant changes (finding 2). |
| Theorem SA(b) | asStated | nit | Typo `var(σ̃̂)` for `var(σ̃̂²)`; proved under α-mixing of pairs (implied by SA.1) at the sharper rate `O(n/m²)`, which gives the printed `O(n²/m³)` since `mₙ ≤ n`. |
| Theorem SA | asStated | nit | Centering slip, a typo in the `σ̃̂²` display and the bandwidth carried over from (A.1); the conclusion `Rₙ = o_p(1)` stands (finding 5). |
| Theorem 3 | asStated | nit | Quotes Ross (2011) Theorem 3.6 with `∑Xᵢ/σ²` for `∑Xᵢ/σ`. |

## Relation to Viviano et al. (causal clustering, arXiv 2310.14983)

**Two ways to fight the same trade-off.** Both papers choose a clustering to trade bias
against variance under interference, but they fight bias differently.

  |              | Viviano et al.                                                  | Leung (2022)                                                                                                        |
  | ------------ | --------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------- |
  | Interference | Local, through a known graph `A`; spillover size bounded by `φ̄` | Any, decaying with distance: `ψ(s)`, with `∑ s ψ(s) < ∞`                                                            |
  | Estimator    | Horvitz–Thompson or difference in means on `Dᵢ` (no trimming)   | Horvitz–Thompson on neighborhood exposure `T_{1i}, T_{0i}` with radius `κ ≍ r` (trims to homogeneous neighborhoods) |
  | Bias         | `≤ φ̄ · bₙ` (cut share; Lemma 3.1, attained)                     | `≤ 2ψ(rₙ/2)` (Theorem 1)                                                                                            |
  | Variance     | `≈ (ξ/n²) ∑ nₖ²`                                                | `≲ 1/mₙ` (`= ∑ nₖ²/n²` for equal clusters)                                                                          |
  | Output       | A finite-sample optimal clustering of the given graph           | Rates for `mₙ` on a spatial grid                                                                                    |

**The link, formally.**

- **Both estimators are special cases of one exact bias formula.** Under the linear
  model, the exposure estimator has bias `−(1/n) ∑ᵢ ∑_{C(j) ∉ Γᵢ} Bᵢⱼ`
  (`bias_expHat_linB`).
- **Viviano's estimator is the case `Γᵢ = {C(i)}`** (`expHat_singleton`). Its bias is
  the cut mass of `B`, which is `−φ bₙ` for Viviano's linear exposure model (M12
  `bias_linB`, M3).
- **Leung widens `Γᵢ` to every cluster touching `i`'s `κ`-ball.** The remaining bias
  comes only from interference beyond `κ`. This is the same "uncovered interference"
  logic as our SNIPE result M9, where the bias is `−φ·uₙ` for the share of true
  neighbors outside the analysis graph.

**What this means for rates on a grid.**

- **Without trimming** (Viviano's estimator), bias scales like the cut share
  `bₙ ≍ 1/r`. On a 64×64 grid with the repaired decaying spillovers:
  - `r·bₙ ≈ 0.6` and `r·bias_HT ≈ −0.3`, constant across `r ∈ {2, …, 16}`;
  - Leung's `bias × r³` is roughly constant, i.e. `≍ ψ(r/2)` with `ψ ∝ s⁻³`.
  - The MSE proxy `a·m/n + b/m` is minimized at `m ≍ √n`, with RMSE `≍ n^{−1/4}`
    (`untrimmed_mse_*`).
- **With trimming** (Leung), bias is `ψ(r/2)`. Under the worst-case decay
  `ψ ≍ s^{−2}`, the proxy `(m/n)² + 1/m` is minimized at `m = (n²/2)^{1/3}`, with
  RMSE `≍ n^{−1/3}` (`worstCase_mse_*`). With exponential decay, rates approach
  `n^{−1/2}`.
- **So Leung's design is asymptotically better** than any untrimmed design, provided
  the geometry keeps the overlap penalty bounded.

**Why Viviano et al. don't use Leung's estimator.**

- Trimming costs overlap: weights `p^{−|Γᵢ|}`.
- In the plane, `|Γᵢ| ≤ 4` (Remark 3, `card_cells_near_le_four`). On social networks a
  one-hop neighborhood can touch many clusters, so `p^{−|Γᵢ|}` explodes.
- Viviano et al. say they choose difference in means "for robustness to poor overlap"
  and list non-local interference (Leung 2022a) as future work.
- Leung's recommendation of low-conductance (spectral) clusters is exactly the property
  that keeps `|Γᵢ|` small.

**Where each result sits.**

- Viviano's Lemma 3.1 worst case (bias `φ̄ bₙ`, attained) plays the same role for the
  untrimmed estimator as Leung's Theorem 2 lower bound (bias `≳ ψ(1.5 rₙ)`) does for
  the trimmed one. Both show that with bounded clusters the bias doesn't vanish. They
  are separate theorems, not one an instance of the other.
- Leung's Theorem 1 upper bound, specialized to a `K`-local model (`ψ = φ̄·1{s ≤ K}`),
  gives zero bias once `κₙ ≥ K`. That is a regime Viviano's objective can't reach with
  an untrimmed estimator.

**For clustersel.**

- **The exposure estimator belongs in the menu.** It is the analysis-side counterpart of
  choosing clusters, just as SNIPE is; its exact bias formula is `bias_expHat_linB`.
- **The selection criterion should price overlap.** Replace the variance term with
  `∑ nₖ²/n²` scaled by the exposure weights `p^{−|Γᵢ|}` computed on the validation
  graph, which is what `clusters_touching` measures.
- **Held-out scoring is well posed for the trimmed estimator.** Its bias is the
  interference mass from unwatched clusters, estimable from a validation graph exactly
  as `uₙ` is.

## Status of the formalization

- **Proved (standard axioms only):**
  - Proposition 1, packaged as the paper states it (`cliffOrd_assumption3`); Remark 3;
    Theorem 1, in finite-sample form and as a rate;
  - the Section 3.2 optima of the MSE proxy; Lemma B.1 step 1;
  - Theorems 3 and 4 on the grid under the paper's Assumptions 1 to 5 with `mₙ → ∞`,
    `mₙ = o(n)` (`expHat_clt_grid`, `sigmaHat_consistent_grid`, 2026-12-16): Step 1, the
    degree bound, the remainder bound, the covariance-sum bound and the transfer of
    non-degeneracy from `Var(√m θ̂)` are all proved, not assumed;
  - the finite-sample identity behind Theorem 4;
  - the counterexamples to eq. (A.1) and to the Theorem 2 construction;
  - dependency theorems: Stein CLT with growing degree, Harris inequality, packing
    counts.
- **Repaired Theorem 2:** `LeungLowerBound.lean` (`ringOut_bias_var_ge`,
  `ringOut_bias_var_ge_powerLaw`), standard axioms only.
- **Theorem SA:** `LeungSuperpop.lean`, with PaperLib's α-mixing covariance inequality, standard axioms only.
  - `Rₙ = o_p(1)` under α-mixing of pairs: `tendsto_prob_biasR_of_mixing`.
  - The same under finite-range dependence: `tendsto_prob_biasR_of_separated`.
  - Parts (a) and (b) for the `ν`-centered statistic: `integral_hac_eq_of_cover`,
    `var_hac_le`, proved under finite-range dependence.
  - Part (b) under α-mixing of pairs, at the paper's rate and the sharper `O(n/m²)`:
    `isBigO_var_hac_paperRate_of_mixing`, `isBigO_var_hac_of_mixing`, with the finite-sample
    bound `var_hac_le_of_separated_mixing` (`LeungSuperpopMixing.lean`, 2026-12-16).
    Witnesses on the block model of `WitnessSuperpop.lean`: `isBigO_var_hac_of_mixing_witness`,
    `isBigO_var_hac_paperRate_of_mixing_witness`. A first version quantified `mₙ ≤ n` over
    every `n`, which with `mₙ > 0` was vacuous at `n = 0`; the grader caught it and the
    witnesses now guard against it.
  - Part (a) as a limit under α-mixing of single units, with `κₙ → ∞`:
    `tendsto_integral_hac_of_mixing` (`LeungSuperpopMixing.lean`). The paper's version, with
    only `mₙ → ∞`, is false (an omitted hypothesis): `hac_unbiased_fails_of_fixed_kappa`
    (`LeungSuperpopReach.lean`). Witnesses: `WitnessSuperpopMixing.lean`.
  - Not covered: near-epoch dependence (finding 7 explains why).
- **Lemma B.1 in full:** `abs_termB_le_sqrt`, `abs_termB_le_grid` (`LeungLemmaB1.lean`).
- **Main-text remarks:** eq. (nointer) (`leung_nointer`) and the `8s` count of Remark
  "Necessity of rate condition" (`card_sphere`), in `LeungRemarks.lean`.
- **Not formalized from the main text:** the variance identity in Remark "Necessity of rate
  condition" (a regrouping of a double sum), Remark "Confidence interval" (an informal
  consequence of Theorems 1, 3 and 4), and the design discussion of Section 3.2 beyond the
  `worstCase_mse_*` optima.

## Assumption ledger

Hypotheses the Lean carries that the paper does not state. The tagged statements for
Theorems 3 and 4 (`expHat_clt_grid`, `sigmaHat_consistent_grid`) carry none of the earlier
`hstep1`, `hdeg`, `hΓ4`, `hself`, `hR`, `hV`; those remain hypotheses only of the supporting
abstract theorems `expHat_clt` and `sigmaHat_consistent` (aliases `thm_3_general`,
`thm_4_general`), and the grid corollaries prove them.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Proposition 1 | `hY : ∀ i d, \|Yᵢ(d)\| ≤ Ymax` | The paper's `s < 1` branch bounds the change by `c₁ = 2 sup \|Y\|`; eq. (coani) weights `j = i` by `ρ(i,i)^γ = 0`, so it gives no bound on `Vᵢᵢ` and no boundedness | stated elsewhere in the paper (Assumption 1, a standing assumption); the proposition omits it |
| Proposition 1 | `ρ` any nonnegative function, not the sup metric | none; more general | implied by the setting |
| Theorems 3, 4 (grid) | `c₁ n/Mₙ ≤ rₙ² ≤ c n/Mₙ` for all large `n` | ties the cell radius to the number of clusters | implied by the setting: `rₙ = Rₙ/√mₙ` with `Rₙ/√n → c ∈ (0, ∞)` |
| Theorems 3, 4 (grid) | clusters are the occupied cells `⌊x/(2r)⌋` anchored at the origin, and `Mₙ` is a scaling sequence rather than the number of occupied cells | the statistic `√Mₙ(θ̂ − Eθ̂)/sd(√Mₙ θ̂)` and `(σ̂² − Rₙ)/σₙ²` do not depend on the scale of `Mₙ`; the paper's dyadic squares of `Q(0, Rₙ)` are the same partition up to translation, and empty squares do not enter | implied by the setting |
| Theorems 3, 4 (grid) | Assumption 5 as `σmin ≤ sd(√Mₙ θ̂)` for all large `n`, some `σmin > 0` | the CLT's standardization | equivalent to `liminf σₙ² > 0` (the paper's Assumption 5) |
| Theorems 1, 3, 4, Lemma B.1 (grid) | `ψ` on all of `ℝ`, antitone, `ψ ≤ Ψ₀`, with the interference bound at negative radii | Lean's `ψ : ℝ → ℝ`; for `s < 0` the ball is empty, so the bound forces `ψ(s) ≥ 2 Ymax` there | regularity: the paper's `ψ : ℝ₊ → ℝ₊` extends by the constant `max(ψ(0), 2Ymax)` (`extPsi`); the grid corollaries of Theorems 3 and 4 take `ψ` on `[0, ∞)` only and build the extension |
| Theorems 1, 3, 4, Lemma B.1 (finite forms) | `hS : ∑_{s<N} (s+1) ψ(s/6) ≤ Sψ` | a quantitative form of the summability | implied: equivalent to `∑ s ψ(s) < ∞` for nonincreasing `ψ` (`partial_sum_le_of_summable`) |
| Lemma B.1 | `hr1`, `hr2`, `hcells` (`rₙ ≥ 1`, `rₙ² ≤ c n/mₙ`, at most `mₙ` cells) | the rate step | implied by the setting (`rₙ > 1` is assumed in Section 2.2) |
| Theorem SA (all aliases) | `mₙ/n → 0`, row sums of `A` at most `c n/Mₙ`, `\|Γᵢ\| ≤ 4` | Chebyshev on `E[Rₙ²]` | stated elsewhere: Theorem 4's standing assumption `mₙ = o(n)` and the grid design; the paper's Theorem A.1 assumes only `mₙ → ∞` |
| Theorem SA | `Y > 0` (`hY0`) in `tendsto_prob_biasR_of_mixing` | positivity of the bound | regularity |
| Theorem SA(a) repair | `κₙ → ∞` and the cover `1{ρ ≤ κₙ} ≤ Aᵢⱼ` | the omitted hypothesis (finding 7) | omitted by the paper (a finding); on the grid `mₙ = o(n)` gives it |
| Theorem SA(b) (mixing aliases) | row sums of `A` at most `c n/mₙ`, `\|Γᵢ\| ≤ 4`, `ρ₀`-separated units, `\|μ\| ≤ Y` | counting the quadruples and bounding `σ̃̂²` | stated elsewhere: the grid design (Remark 3, Assumptions 1, 2), as for Theorem SA |
| Theorem SA(b) (paper rate) | `mₙ ≤ n` for `n ≥ 1` (`hmn`) | turns `O(n/m²)` into the printed `O(n²/m³)` | stated elsewhere: Assumption 4 |
| Theorem SA(b) (mixing aliases) | pair α-mixing `≤ α̃(min cross distance)` for all `i, j, k, l`, `α̃` antitone, `∑ (s+1) α̃(s) ≤ S_α` | Ibragimov's inequality for `Cov(XᵢXⱼ, XₖXₗ)` | implied by SA.1 with `α̃ = ᾱ(2, 2, ·)` (finding 5) |
| Theorem 3 (abstract `expHat_clt`) | `hstep1`, `hdeg`, `hΓ4`, `hself`, non-degeneracy of `sd(kₙ ∑ Xᵢ)` | the abstract statement has no geometry | proved on the grid by `tendsto_var_remZ_grid`, `exists_card_dep_le`, `card_gridΓ_le` and `eventually_sd_condZ_ge`; the tagged `thm_3` does not assume them |
| Theorem 4 (abstract `sigmaHat_consistent`) | the above plus `hR` (`\|Rᵢ\| ≤ εₙ → 0`) and `hV` (`∑∑ \|Cov(Zᵢ, Zⱼ)\| ≤ V n²/Mₙ`) | as above | proved on the grid by `abs_remZ_grid_le` and `sum_abs_Cov_grid_le` with `exists_const_bound`; the tagged `thm_4` does not assume them |

## Upstream search

Runs of `scripts/find-upstream.py` by the re-derivation reviewer (2026-12-16); logs
`~/data/experiment-lib/logs/upstream-search/2026-12-16-leung2022-review.txt` and
`...-leung2022-review2.txt`.

- **Present:**
  - Ibragimov's covariance inequality: PaperLib `Statistics/TimeSeries/MixingCovariance.lean`
    (`abs_covariance_le_four_mul_alphaMixing`), used via `abs_cov_comp_le_of_mixing`.
  - Rinott's Kolmogorov bound for dependency graphs: PaperLib
    `Probability/SteinMethod/DependencyGraph/Rinott.lean`; `Core/Probability/GrowingDegreeCLT.lean`
    derives the growing-degree CLT used for Theorem 3 from it.
  - The Wasserstein dependency-graph bound (Ross Theorem 3.5 form): PaperLib
    `Probability/CentralLimitTheorem/NormalStein/DependencyGraphCLT.lean`, copied to
    `ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`.
  - The Harris inequality for product Bernoulli measures: PaperLib
    `Probability/Percolation/CorrelationInequality.lean`
    (`integral_mul_ge_bernoulliProdMeasure_of_monotone`). The repo's
    `Core/Probability/Harris.lean` duplicates it on `FiniteDesign`; recorded in
    `docs/notes/upstream-map.md` (section 1g) for a later deduplication of shared code.
- **Partial:**
  - Growing-degree dependency-graph CLT: Causalean `Mathlib/Probability/SteinMethod/DepGraphCLT.lean`
    fixes the degree, which grows as `n/mₙ` here; the growing version is the repo's corollary
    of Rinott.
  - Spatial α-mixing: PaperLib `Probability/Moments/SpatialMixing.lean` has continuum radial
    decay conditions, not sums over separated lattice points.
  - Near-epoch dependence: PaperLib `Statistics/TimeSeries/MApproximability.lean` covers
    time-series `m`-approximability only.
- **Absent:**
  - Near-epoch dependence for spatial fields (terms `near.?epoch`, `near.?epoch dependen`,
    `NED`, `approximab`, `Jenish`).
  - Packing counts for `ρ₀`-separated points in a sup-metric ball or annulus (terms
    `separated (set|points?)`, `lattice points?`, `packing`); PaperLib's
    `Topology/MetricSpace/SeparatedSet.lean` has no counting bound, so
    `Core/Probability/Packing.lean` is the repo's own.
  - Spatial HAC theory (terms `spatial (HAC|dependence)`, `Newey.?West`,
    `kernel (variance|estimator)`).
  - Cliff–Ord theory (`Cliff.?Ord|spatial autoregress` matches only Clifford-algebra files);
    Proposition 1 is proved directly.

## Statement grades

Back-translations by the step-9 grades reviewer (2026-12-16), who read only the Lean. The
review fixes retargeted `prop_1`, `thm_3` and `thm_4` and added `thm_3_step1_tendsto`; a second
independent reviewer, reading the new Lean first, wrote those four entries. `prop_1_bound`,
`thm_3_general` and `thm_4_general` are the first reviewer's entries for the old targets,
regraded as side results.

The four "Theorem SA(b)" entries (`thm_SA_b_mixing`, `thm_SA_b_mixing_sharp`,
`thm_SA_b_mixing_fixed`, `thm_SA_b`) were written on 2026-12-16 by an independent grader who
read the Lean first (`~/data/experiment-lib/reviews/leung2022/sa-b-mixing-grades.md`). The
grader found `thm_SA_b_mixing` vacuous as first committed (`0 < M 0 ≤ 0` from `hMpos` and a
`hmn` quantified over every `n`); `hmn` now holds for `n ≥ 1` only, the entry is updated to
that hypothesis and regraded from drift to matched, and the witnesses
`witness_thm_SA_b` and `witness_thm_SA_b_sharp` show both rate aliases are satisfiable.

```yaml
- alias: prop_1
  label: "Proposition 1"
  grade: regularity
  back_translation: |
    Finite U; V: UxU -> R; alpha, beta; eps: U -> R; rho: UxU -> [0, inf) (only nonnegative).
    Y_i(d) = sum_j V_ij (alpha + beta 1[d_j] + eps_j). gamma > 2, sum_j |V_ij| rho(i,j)^gamma ≤ K for
    all i, and |Y_i(d)| ≤ Ymax for all i, d. With c = max(2 Ymax, |beta| K) + 1 and
    psi(s) = c max(s, 1)^(-gamma) on R (= c min{s^-gamma, 1} for s > 0, psi(0) = c): c > 0; psi
    nonincreasing; sum_{s in N} s psi(s) < inf; and for every real s, i, and d, d' agreeing on
    {j : rho(i,j) ≤ s}, |Y_i(d) - Y_i(d')| ≤ psi(s). The constant depends only on (Ymax, beta, K).
    The bounded-outcome hypothesis is not in the proposition's text, but the paper maintains
    Assumption 1 and its proof uses c_1 = 2 sup|Y|, so regularity.
- alias: prop_1_bound
  label: "Proposition 1"
  grade: side result
  back_translation: |
    For a finite unit set U, a real matrix V, reals alpha, beta, a vector eps, nonnegative
    "distances" rho(i,j) ≥ 0, gamma ≥ 0, radius s > 0 and unit i, with
    Y_i(d) = sum_j V_ij (alpha + beta d_j + eps_j): if d, d' in {0,1}^U agree on every j with
    rho(i,j) ≤ s, then |Y_i(d) - Y_i(d')| ≤ s^(-gamma) |beta| sum_j |V_ij| rho(i,j)^gamma.
    This is the key inequality in the paper's proof for s ≥ 1 (for a general rho and any s > 0).
    The key estimate of the proof; prop_1 packages the proposition from it.
- alias: prop_1_summable
  label: "Proposition 1"
  grade: side result
  back_translation: |
    For gamma > 2, the series sum_{s in N} s * s^(-gamma) converges. This is the summability
    sum s psi(s) < infinity for the power-law psi, a step of the paper's proof (the paper's psi is
    c min{s^-gamma, 1}, which differs in finitely many terms).
- alias: remark_3_cells
  label: "Remark 3"
  grade: matched
  back_translation: |
    For a cell side 2r with r > 0, a radius kappa < r, a point x, and a finite set P of points all
    within sup-distance kappa of x, the image of P under the grid-cell map (x1, x2) -> (floor(x1/2r),
    floor(x2/2r)) has at most 4 elements. With kappa_n = r_n/2 this is the paper's claim that a
    unit's kappa_n-neighborhood meets at most 4 clusters (the paper's k in [1, 4]; the lower
    bound k ≥ 1 is trivial for a nonempty neighborhood). The anchored grid coincides with the
    paper's dyadic squares up to translation.
- alias: remark_3_E_T1
  label: "Remark 3"
  grade: matched
  back_translation: |
    Under independent Bernoulli(p) cluster assignments z in {0,1}^C (any p in [0,1]), for every finite
    set S of clusters, E[prod_{c in S} 1{z_c = 1}] = p^|S|. With S the clusters meeting unit i's
    kappa_n-neighborhood this is p_1i = p^k.
- alias: remark_3_E_T0
  label: "Remark 3"
  grade: matched
  back_translation: |
    Same design: E[prod_{c in S} 1{z_c = 0}] = (1 - p)^|S|, the paper's p_0i = (1 - p)^k.
- alias: thm_1_bias
  label: "Theorem 1"
  grade: matched
  back_translation: |
    Finite U, finite C, p in (0,1), clustering clus : U -> C, watched sets Gamma_i of clusters, sets
    S_i of units with clus j in Gamma_i for every j in S_i, potential outcomes mu_i(d) on {0,1}^U and
    numbers psi_i with |mu_i(d) - mu_i(d')| ≤ psi_i whenever d, d' agree on S_i. Then under
    cluster Bernoulli(p) assignment, |E[theta_hat] - GATE| ≤ (1/n) sum_i 2 psi_i, where theta_hat =
    (1/n) sum_i (T1_i/p^|Gamma_i| - T0_i/(1-p)^|Gamma_i|) Y_i(lift z) and GATE = (1/n) sum_i (mu_i(1) - mu_i(0)).
    With S_i = N(i, kappa_n) and psi_i = psi(kappa_n) this is the paper's bias bound 2 psi(kappa_n),
    the paper's proof step by step. More general (abstract S_i).
- alias: thm_1_var
  label: "Theorem 1"
  grade: side result
  back_translation: |
    In a pseudometric space of positions with clusters of diameter < D, watched sets contained in
    the clusters of the units within kappa, at most 4 watched clusters, outcomes bounded by Ymax,
    an interference bound psi(s) (with psi bounded by Psi0, nonnegative), the variance of theta_hat
    is at most (1/n)^2 sum_{i,j} [ 2 (W Ymax)^2 if dist(i,j) < 2 kappa + D, else
    2 W^2 (2 Ymax + Psi0) psi((dist(i,j) - D)/2) ], W = 1/p^4 + 1/(1-p)^4. A geometry-free
    intermediate bound toward Theorem 1's variance claim.
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For units at positions pos in R^2 (sup metric) that are rho0-separated, any r > 0, p in (0,1),
    potential outcomes bounded by Ymax, an antitone nonnegative psi ≤ Psi0 with
    |mu_i(d) - mu_i(d')| ≤ psi(s) whenever d, d' agree on the units within s of i, and
    sum_{s<N} (s+1) psi(s/6) ≤ S_psi for all N: for the grid design (cells of side 2r, units watching
    clusters within r/2, cluster Bernoulli(p)) the exposure estimator satisfies
    |E[theta_hat] - GATE| ≤ 2 psi(r/2) and
    Var(theta_hat) ≤ (1/n)(2 (W Ymax)^2 (6r/rho0 + 1)^2 + 2 W^2 (2 Ymax + Psi0) 4 (1/rho0 + 1)(2/rho0 + 1) S_psi).
    With r = r_n the paper's bias bound psi(r_n/2); the variance bound is O(1/m_n) via thm_1_rate
    when r_n^2 ≤ c n/m_n. The hypotheses on psi are the paper's Assumption 3 (extended to s < 0 by a
    constant, see observation 1) plus the quantitative summability constant S_psi.
- alias: thm_1_rate
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For reals rho0 > 0, 0 < m ≤ n, A, B ≥ 0 and r^2 ≤ c n/m:
    (1/n)(A (2 (3r)/rho0 + 1)^2 + B) ≤ (72 A c/rho0^2 + 2A + B)/m. Real arithmetic turning the
    explicit variance bound into the 1/m_n rate.
- alias: sec_3_2_worstCase_lower
  label: "Section 3.2"
  grade: matched
  back_translation: |
    For all n, m > 0: (m/n)^2 + 1/m ≥ 3 (4 n^2)^(-1/3). The bias^2 + variance proxy
    (n/m)^-2 + m^-1 of the paper's worst-case decay example has minimum at least 3 (4n^2)^(-1/3),
    of order n^(-2/3), i.e. RMSE order n^(-1/3).
- alias: sec_3_2_worstCase_attained
  label: "Section 3.2"
  grade: matched
  back_translation: |
    For n > 0 and m = (n^2/2)^(1/3): (m/n)^2 + 1/m = 3 (4 n^2)^(-1/3). The minimum is attained at
    m of order n^(2/3), the paper's m_n = n^(2/3) choice (exact constant instead of a rate).
- alias: sec_3_2_untrimmed_lower
  label: "Section 3.2"
  grade: side result
  back_translation: |
    For n, m, a, b > 0: a m/n + b/m ≥ 2 sqrt(a b/n). The MSE proxy of the untrimmed estimator
    (bias^2 of order m/n). Not in Leung's Section 3.2; it supports the note's comparison with
    Viviano et al.
- alias: sec_3_2_untrimmed_attained
  label: "Section 3.2"
  grade: side result
  back_translation: |
    For n, a, b > 0 and m = sqrt(b n/a): a m/n + b/m = 2 sqrt(a b/n). The minimum of the untrimmed
    proxy is attained at m = sqrt(bn/a), RMSE order n^(-1/4). Not in the paper.
- alias: lemma_B_1
  label: "Lemma B.1"
  grade: matched
  back_translation: |
    Under the grid hypotheses of thm_1 (rho0-separated units, bounded outcomes, antitone psi with
    constant S_psi), and numbers m > 0 with m ≤ n, c0, r ≥ 1, r^2 ≤ c0 n/m and at most m occupied
    cells: |[B]| ≤ (2 (2 K c (2 Psi0 + S_psi)) (6/rho0 + 1)^2 c0 sqrt(c0) + K c S_psi)/sqrt(n m),
    with K = 2 W^2 (2 Ymax + Psi0), c = 4(1/rho0 + 1)(2/rho0 + 1), where [B] = (1/n^2) sum_i
    sum_{j: Gamma_i, Gamma_j disjoint} Cov(Z_i, Z_j). This is the paper's [B] <~ (n m_n)^(-1/2)
    with explicit constant, under the paper's setting (r_n > 1, m_n ≤ n, r_n^2 <~ n/m_n).
- alias: lemma_B_1_grid
  label: "Lemma B.1"
  grade: side result
  back_translation: |
    Grid hypotheses as above, no growth conditions: |[B]| ≤ (1/n)^2 (2 K (6r/rho0 + 1)^2
    (#cells * c (r+1)(2 Psi0 + S_psi)) + n K c S_psi). The finite-sample bound from which
    abs_termB_le_sqrt follows by the growth conditions.
- alias: lemma_B_1_step1
  label: "Lemma B.1"
  grade: side result
  back_translation: |
    If every unit within kappa ≥ 0 of i lies in a cluster i watches, every unit within tau_i of i
    lies in i's own cluster, and Gamma_i, Gamma_j are disjoint, then |Cov(Z_i, Z_j)| ≤
    2 W^2 (2 Ymax + Psi0)(psi(max(kappa, tau_i)) + psi(max(kappa, tau_j))). This is Step 1 of
    the proof with both depths (the paper prints only that of unit i).
- alias: thm_2_construction_fails
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    If Y(d) = (prod_{j in G} d_j) L(d) for a finite gate G, a gate unit j0 outside the agreement set
    S, and Y changes by at most b whenever d, d' agree on S, then |L(1)| ≤ b. With the
    supplement's gate Q(i, r_n/2) and L(1) = sum_t |psi'(t)| (independent of n), Assumption 3 at
    radius s below r_n/2 would need psi(s) ≥ L(1), a positive constant. The instantiation to the supplement's
    L is not in Lean (see observation 4).
- alias: thm_2_not_summable
  label: "Theorem 2"
  grade: side result
  back_translation: |
    If psi(s) ≥ c > 0 for every natural s, then sum_s s psi(s) diverges. Together with the
    previous fact, no summable psi can bound the gate construction's interference.
- alias: thm_2_linB
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For the linear outcome Y_i(d) = a_i + sum_j B_ij d_j and any set S of units, if d, d' agree on S
    then |Y_i(d) - Y_i(d')| ≤ sum_{j not in S} |B_ij|. With ring weights whose mass beyond radius s
    telescopes to ≤ psi(s), this gives Assumption 3 with psi for the repaired construction.
- alias: thm_2
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For integers r, k > 0, p in (0,1), an antitone nonnegative psi with sum_{s<N}(s+1) psi(s/6) ≤
    S_psi: on the lattice {0,...,2rk-1}^2 (n = (2rk)^2, grid cells of side 2r so m = k^2), with the
    linear ring-weight outcome mu_i(d) = 1 + eps sum_j B_ij d_j, B_ij = (psi(t) - psi(t+1)) /
    #{units at ring t} for t = ceil(dist), and eps = min(1, V/(64(K+1))) depending only on p, psi(0),
    S_psi: 0 < eps ≤ 1; |mu| ≤ 1 + psi(0); mu satisfies the interference bound with psi for all
    s and all unit; |E[theta_hat] - GATE| ≥ (eps/4)(psi(2r - floor(r/2)) - psi(rk + 1)); and
    Var(theta_hat) ≥ (1/p + 1/(1-p))/(64 k^2). This is Theorem 2's lower bounds (bias ~ psi(1.5 r_n),
    variance ~ 1/m_n) with the supplement's non-Assumption-3 construction replaced by a
    linear one; lattice sizes n = 4 r^2 k^2 only (observation 5).
- alias: thm_2_powerLaw
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For gamma > 2, p in (0,1), integers r ≥ 4, k ≥ 2, psi(s) = min{max(s,1)^-gamma, 1/2} (= the
    paper's min{s^-gamma, 0.5}): the ring-weight lattice outcome satisfies |mu| ≤ 3/2, Assumption 3
    with psi, and |E[theta_hat] - GATE| ≥ (eps/4)((7/4)^-gamma - 2^-gamma)(3/2)^gamma psi(3r/2) and
    Var(theta_hat) ≥ (1/p + 1/(1-p))/(64 k^2), with eps a constant depending only on p, gamma.
    This is Theorem 2 for the paper's psi on the subfamily n = 4 r^2 k^2.
- alias: thm_3
  label: "Theorem 3"
  grade: matched
  back_translation: |
    n units at rho0-separated positions in R x R (sup metric); deterministic mu_n(i, d),
    |mu_n| ≤ Y; psi ≥ 0 nonincreasing on [0, inf), sum s psi(s) < inf, bounding
    |mu_n(i,d) - mu_n(i,d')| when d, d' agree on the closed ball of radius s ≥ 0. r_n > 0, M_n > 0,
    M_n -> inf, M_n/n -> 0, c1 n/M_n ≤ r_n^2 ≤ c n/M_n eventually; p in (0,1). Clusters are the
    occupied cells of the origin-anchored grid of side 2 r_n, Bernoulli(p) per cell; Gamma_i is
    the cells of units within r_n/2 of i (including its own cell); theta_hat = (1/n) sum Z_i with
    the paper's Z_i. sd(sqrt(M_n) theta_hat) ≥ sigma_min > 0 eventually. Conclusion: the
    standardized sqrt(M_n)(theta_hat - E theta_hat) converges in CDF to Phi. Step 1, the
    dependency degree and the non-degeneracy transfer are proved, not assumed. With M_n = m_n,
    r_n = R_n/sqrt(m_n), m_n in {4^s}, the grid is the paper's partition; the Lean is more general
    (free r_n and M_n, psi(0) ≥ 0, no population region).
- alias: thm_3_general
  label: "Theorem 3"
  grade: side result
  back_translation: |
    For sequences of finite unit sets U_n (n units) and cluster sets C_n, p in (0,1), watched sets
    Gamma_n(i) that contain i's own cluster and have at most 4 clusters, outcomes bounded by Y,
    M_n -> infinity with M_n > 0, at most c n/M_n units j whose watched set meets i's, and
    eventually sd(sqrt(M_n)/n sum_i X_i) ≥ sigma_min > 0 (X_i = E[Z_i | clusters in Gamma_i]), and,
    as a hypothesis, Var((sqrt(M_n)/n) sum_i R_i) -> 0 (R_i = Z_i - X_i): then for every x,
    P(sqrt(M_n)(theta_hat - E theta_hat)/sd(sqrt(M_n) theta_hat) ≤ x) -> Phi(x). The paper's
    Theorem 3 is for the grid design under Assumptions 1-5 with m_n -> infinity, m_n = o(n). The
    abstract-Gamma statement assumes the paper's own Step 1 (negligible remainder) and the
    dependency-degree bound; thm_3 (expHat_clt_grid) derives them on the grid, so this is the
    supporting general form.
- alias: thm_3_step1_tendsto
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Under thm_3's grid hypotheses without M_n -> inf and Assumption 5, with
    R_i = Z_i - E[Z_i | Gamma_i]: Var((sqrt(M_n)/n) sum_i R_i) -> 0. Exactly Step 1 of the paper's
    proof of Theorem 3.
- alias: thm_3_step1_grid
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Under the grid hypotheses (rho0-separated, bounded-oscillation psi antitone, constant S_psi), for
    any constant k: Var(k sum_i R_i) ≤ k^2 n (2 (W psi(r/2))^2 (6r/rho0 + 1)^2 + 6 W^2 Psi0 *
    4(1/rho0 + 1)(2/rho0 + 1) S_psi). Step 1's variance bound on the grid, before taking limits.
- alias: thm_3_step1
  label: "Theorem 3"
  grade: side result
  back_translation: |
    For reals with rho0 > 0, 0 < M ≤ n and r^2 ≤ c n/M: (sqrt(M)/n)^2 n (2 (W psi_r)^2
    (6r/rho0 + 1)^2 + 6 W^2 Psi0 c' S_psi) ≤ 2 W^2 (72 c/rho0^2 + 2) psi_r^2 + (M/n) 6 W^2 Psi0 c' S_psi.
    Pure arithmetic: converts the Step-1 variance bound into psi(r/2)^2 + M/n, which tends to 0 when
    psi(r_n/2) -> 0 and M_n/n -> 0.
- alias: thm_4
  label: "Theorem 4"
  grade: matched
  back_translation: |
    The hypotheses of thm_3, plus eta > 0. With A_ij = 1[Gamma_i meets Gamma_j],
    sigma_hat^2 = (M_n/n^2) sum_ij A_ij (Z_i - Zbar)(Z_j - Zbar),
    R_n = (M_n/n^2) sum_ij A_ij (E Z_i - E Zbar)(E Z_j - E Zbar) and
    sigma_n^2 = Var(sqrt(M_n) theta_hat): P(|(sigma_hat^2 - R_n)/sigma_n^2 - 1| ≥ eta) -> 0 for
    every eta > 0. The remainder bound, the dependency degree and the covariance-sum bound are
    derived, not assumed. This matches the paper's sigma_hat^2 and R_n = (m_n/n) sigma_tilde^2 at
    M = m_n.
- alias: thm_4_general
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Same abstract setting as thm_3 (including the hypotheses sd(...) ≥ sigma_min and
    Var((sqrt(M_n)/n) sum R_i) -> 0), with the dependency-count bound sum_j A_ij ≤ c n/M_n,
    a uniform remainder bound |R_i(z)| ≤ eps_n with eps_n -> 0, and sum_{i,j} |Cov(Z_i, Z_j)| ≤
    V n^2/M_n: for every eta > 0, P(|(sigma_hat^2 - R_n)/Var(sqrt(M_n) theta_hat) - 1| ≥ eta) -> 0,
    where sigma_hat^2 = (M/n^2) sum_{i,j} A_ij (Z_i - Zbar)(Z_j - Zbar), R_n =
    (M/n^2) sum A_ij (E Z_i - E Zbar)(E Z_j - E Zbar). The remainder-variance step, the
    remainder bound and the covariance-sum bound are hypotheses here; thm_4
    (sigmaHat_consistent_grid) derives them on the grid, so this is the supporting general form.
- alias: thm_4_sigmaHat
  label: "Theorem 4"
  grade: side result
  back_translation: |
    A deterministic decomposition bound: |sigma_hat^2 - R_n - (M/n^2) sum A_ij Cov(X_i, X_j)| ≤
    |(M/n^2) sum A_ij (centered X_i X_j - Cov)| + 2|(M/n^2) sum_i (Z_i - EZ_i) sum_j A_ij (EZ_j - E Zbar)|
    + 10 W Y c |theta_hat - E theta_hat| + (c eps^2 + 4 W Y c eps), for remainder bound eps.
    Steps 1-3 of the supplement's proof of Theorem 4.
- alias: thm_4_var_G
  label: "Theorem 4"
  grade: side result
  back_translation: |
    If x_i(z) depends on z only through the clusters in Gamma_i, |x_i| ≤ b, and every row of A sums
    to at most Delta, then Var(sum_{i,j} A_ij x_i x_j) ≤ 8 b^4 n Delta^3. The variance bound for the
    term (S.4) of the supplement's Step 3.
- alias: eq_A_1_counterexample
  label: "Eq. (A.1)"
  grade: counterexample
  back_translation: |
    With cell side 8 (r = 4), kappa = 2 = r/2, points i = (-1.5, 4), j = (9.5, 4), y = (0.1, 4),
    y' = (7.9, 4): dist(i, y) ≤ kappa, dist(j, y') ≤ kappa, y and y' lie in the same cell, yet
    dist(i, j) = 11 > 2r + kappa = 10. So units whose kappa-neighborhoods meet a common cluster
    can be farther apart than the printed upper bandwidth 2r_n + kappa_n.
- alias: eq_A_1_repair
  label: "Eq. (A.1)"
  grade: repair
  back_translation: |
    For r > 0, points i, j, y, y' with dist(i, y) ≤ kappa, dist(j, y') ≤ kappa and y, y' in the same
    cell of side 2r: dist(i, j) < 2 kappa + 2r. With kappa = r/2 this is dist < 3r, the bandwidth the
    paper itself uses in the proof of Theorem 3 ("if j in Lambda_i then rho(i,j) ≤ 3 r_n").
- alias: thm_SA_mixing
  label: "Theorem SA"
  grade: matched
  back_translation: |
    Sequence of finite unit sets (n units, positions rho0-separated), p in (0,1), at most 4 watched
    clusters, random potential outcomes mu_n(omega) measurable and bounded by Y > 0, M_n > 0 with
    M_n/n -> 0, at most c n/M_n dependent units per unit, E Z~_i = nu_n for all i (Z~_i = E[Z_i |
    potential outcomes]), and pair mixing: for sigma(Z~_i, Z~_j) and sigma(Z~_k, Z~_l) events S, T,
    |P(S and T) - P(S)P(T)| ≤ alpha(min of the four cross distances), alpha nonincreasing
    nonnegative with sum_s (s+1) alpha(s) ≤ S_alpha. Then for every eta > 0,
    P(|R_n| ≥ eta) -> 0, R_n = (M_n/n^2) sum A_ij (Z~_i - Zbar~)(Z~_j - Zbar~) (sample-centred, as in
    Theorem 4). The paper's SA.1 implies the pair-mixing hypothesis; SA.2(b) and m_n -> infinity
    are not needed; m_n = o(n) is the paper's Theorem 4 setting. Matches the paper's conclusion
    R_n = o_p(1).
- alias: thm_SA_mixing_fixed
  label: "Theorem SA"
  grade: side result
  back_translation: |
    Finite-sample form: for fixed n with the same boundedness, degree and common-mean hypotheses and
    pair-mixing coefficients bounded by a_{ijkl} ≤ g_ik + g_il + g_jk + g_jl with row sums of g
    at most Lambda: E[R_n^2] ≤ (2 W Y)^4 (256 c^2 Lambda/n + 256 ((M + 3c) Lambda/n)^2).
- alias: thm_SA
  label: "Theorem SA"
  grade: side result
  back_translation: |
    As thm_SA_mixing, but the mixing hypothesis is replaced by independence of the pairs
    (Z~_i, Z~_j) and (Z~_k, Z~_l) whenever all four cross distances exceed a fixed h: then
    R_n -> 0 in probability. A finite-range-dependence special case of the mixing statement, not
    stated in the paper.
- alias: thm_SA_depGraph
  label: "Theorem SA"
  grade: side result
  back_translation: |
    As thm_SA, with an abstract relation near_n having at most Delta neighbours per unit and
    independence of the pairs whenever no cross pair is near: R_n -> 0 in probability. A dependency-
    graph special case, not in the paper.
- alias: thm_SA_fixed
  label: "Theorem SA"
  grade: side result
  back_translation: |
    Finite-sample form of thm_SA: E[R_n^2] ≤ (2 W Y)^4 (128 c^2 Delta/n + ((M + 3c) Delta/n)^2).
- alias: thm_SA_a_counterexample
  label: "Theorem SA(a)"
  grade: counterexample
  back_translation: |
    A sequence of lattice populations with side 16 * 2^q (n = (16 * 2^q)^2, units at the half-integer
    points, rho0 = 1, in a square with R_n/sqrt(n) = 1/2), grid radius r = 2 fixed (cells of side 4,
    so kappa = 1 and m_q = (4 * 2^q)^2 -> infinity), random outcomes Y_i(d) = d_i * w_{rep(i)} with
    one fair coin per pair of units 8 apart: |mu| ≤ 1; the Z~_i are independent for index sets more
    than 8 apart (so SA.1 holds with alpha-hat = 0 beyond 8, for sets of any size); E Z~_i = 1/2
    (SA.2(a)); Var(n^(-1/2) sum Z~_i) = 1/2 for all q (SA.2(b), sigma~^2 = 1/2); but
    E sigma_hat~^2 = 1/4 for all q, so E sigma_hat~^2 does not converge to sigma~^2 = 1/2. The
    printed hypotheses of Theorem SA(a) hold and the conclusion fails.
- alias: thm_SA_a_mixing
  label: "Theorem SA(a)"
  grade: repair
  back_translation: |
    Sequence of finite populations, p in (0,1), at most 4 watched clusters, bounded random outcomes,
    E Z~_i = nu_n, rho0-separated positions, single-unit mixing |P(Z~_i in S, Z~_k in T) - P(Z~_i in S)
    P(Z~_k in T)| ≤ alpha(dist(i,k)) with alpha antitone nonnegative and sum (s+1) alpha(s) < infinity,
    kappa_n -> infinity with A_ij = 1 whenever dist(i,j) ≤ kappa_n, and (1/n) E[(sum_i (Z~_i - nu_n))^2]
    -> sigma2: then E[(1/n) sum_{i,j} A_ij (Z~_i - nu_n)(Z~_j - nu_n)] -> sigma2. This is the paper's
    SA(a) with m_n -> infinity replaced by kappa_n -> infinity (= m_n = o(n) on the grid), mixing
    for single units only (implied by SA.1), and the nu-centred statistic.
- alias: thm_SA_a_finite
  label: "Theorem SA(a)"
  grade: side result
  back_translation: |
    Fixed n: for bounded centred variables Z_i - nu, rho0-separated positions, single-unit mixing
    with antitone alpha, 0 ≤ A_ij ≤ 1 with A_ij = 1 when dist(i,j) ≤ kappa and tail sum
    sum_{s ≥ floor(kappa)} (s+1) alpha(s) ≤ T: |E[(1/n) sum A_ij (Z_i - nu)(Z_j - nu)] -
    E[(1/n)(sum_i (Z_i - nu))^2]| ≤ 4 B^2 (4(1/rho0 + 1)(2/rho0 + 1)) T. The finite-sample bound
    behind the repaired limit.
- alias: thm_SA_a
  label: "Theorem SA(a)"
  grade: weaker
  back_translation: |
    Fixed n, common mean E Z~_i = nu, bounded outcomes, a relation near such that pairs (Z~_i, Z~_j)
    and (Z~_k, Z~_l) are independent unless some cross pair is near, and A_ij = 1 whenever near(i,j):
    E[(1/n) sum A_ij (Z~_i - nu)(Z~_j - nu)] = E[(1/n)(sum_i (Z~_i - nu))^2] exactly. Exact
    unbiasedness of the nu-centred statistic under finite-range dependence, not the limit statement
    E sigma_hat~^2 -> sigma~^2 under mixing; a special case.
- alias: thm_SA_b_mixing
  label: "Theorem SA(b)"
  grade: matched
  back_translation: |
    For each n: a finite set U_n with exactly n units, a probability space (Omega_n, P_n), p in
    (0,1), a cluster map clus_n and for each unit i a set Gamma_n(i) of at most 4 clusters,
    potential outcomes mu_n(omega, i, d) measurable in omega and bounded by Y (uniform in n), and
    Z~_i = E_D[Z_i | mu] = condMean. Positions pos_n(i) in R^2 with sup metric, rho0-separated.
    A_ij = depA(Gamma_n) is 1 iff Gamma_n(i) and Gamma_n(j) share a cluster, else 0, with row sums
    at most c n / M_n, where M_n positive for all n and M_n ≤ n for all n ≥ 1. E Z~_i = nu_n for
    all i. Pair mixing: for all i,j,k,l and Borel S,T in R^2, |P(S' ∩ T') - P(S')P(T')| ≤
    alpha(min cross distance), where S' = {(Z~_i,Z~_j) in S}, T' = {(Z~_k,Z~_l) in T}; alpha ≥ 0
    nonincreasing on R with all partial sums sum_{s=0}^{N-1}(s+1)alpha(s) ≤ S_alpha. Conclusion:
    Var((1/n) sum_ij A_ij (Z~_i - nu_n)(Z~_j - nu_n)) = O(n^2 / M_n^3). Compared with the
    paper (rate n^2/m_n^3, m_n ≤ n, m_n → infinity, SA.1, SA.2) the content matches. The paper
    prints var(sigma-hat~) for var(sigma-hat~^2) and (Z~_i - E)(Z~_i - E) for
    (Z~_i - E)(Z~_j - E); Lean uses the corrected forms.
- alias: thm_SA_b_mixing_sharp
  label: "Theorem SA(b)"
  grade: matched
  back_translation: |
    Same setting and hypotheses as thm_SA_b_mixing but with no mn ≤ n and with M_n positive for all n
    (satisfiable: M_0 only has to be positive and U_0 is empty). Conclusion: the nu_n-centred HAC
    statistic has variance O(n / M_n^2). Weaker hypotheses than the paper (no m_n → infinity, no
    SA.2(b), pair mixing only, abstract design with hGamma4 and hdeg that the paper's grid design
    satisfies). Under the paper's m_n ≤ n, n/m^2 ≤ n^2/m^3, so this implies the paper's rate;
    nothing in the paper's setting is excluded. It carries the claim on its own.
- alias: thm_SA_b_mixing_fixed
  label: "Theorem SA(b)"
  grade: side result
  back_translation: |
    Fixed n >= 1 (card U > 0), the same hypotheses at a single stage: for rho0-separated units
    and pair mixing with alpha nonincreasing, sum_{s<N}(s+1)alpha(s) <= S_alpha for all N, the
    variance of S = (1/n) sum A_ij (Z~_i - nu)(Z~_j - nu) is at most
    16 (2 W Y)^4 c^2 * 4(1/rho0 + 1)(2/rho0 + 1) S_alpha * n / M^2 with W = 1/p^4 + 1/(1-p)^4.
    The finite-sample bound behind the rate; the paper states no finite-sample bound.
- alias: thm_SA_b
  label: "Theorem SA(b)"
  grade: side result
  back_translation: |
    Fixed n >= 1, bounded random outcomes, common mean nu, row sums of A at most c n/M, a relation
    near with at most Delta related units per unit, and pairs (Z~_i,Z~_j), (Z~_k,Z~_l) independent
    whenever no cross pair is near: Var(S) <= 8 (2 W Y)^4 c^2 Delta n/M^2. A finite-range
    special case with its own hypothesis (not a consequence of SA.1 and not a weakening of it),
    so it is a related fact, not a version of the paper's claim.
- alias: eq_nointer
  label: "Eq. (nointer)"
  grade: matched
  back_translation: |
    With every unit its own cluster (clus = id, Gamma_i = {i}, so A_ij = 1{i = j}), M = n, p in (0,1)
    and no-interference outcomes Y_i(d) = y1_i if d_i else y0_i: R_n = (1/n) sum_i (tau_i - taubar)^2
    with tau_i = y1_i - y0_i, taubar = (1/n) sum_j tau_j.
- alias: remark_necessity_sphere
  label: "Remark: Necessity of rate condition"
  grade: matched
  back_translation: |
    For every natural s ≥ 1 the lattice points of Z^2 at sup-distance exactly s from the origin number
    exactly 8 s. This is the paper's "|{j : rho(i,j) = s}| ≤ 8s, with equality achieved for i not near
    the boundary". The conclusion about finite variance requiring f(s) to decay faster than s^-2
    is informal in the paper and not formalized.
- alias: remark_necessity_box
  label: "Remark: Necessity of rate condition"
  grade: side result
  back_translation: |
    The box [-s, s]^2 of Z^2 has (2s + 1)^2 points. A counting fact used to derive the sphere count.
- alias: remark_necessity_sphere_inter
  label: "Remark: Necessity of rate condition"
  grade: matched
  back_translation: |
    For any finite set N of lattice points, any point i and s ≥ 1, the number of j in N at
    sup-distance exactly s from i is at most 8 s. This is the paper's "|{j : rho(i,j) = s}| ≤ 8s".
```

## Proof sketches

Written from the Lean proofs (2026-12-16 re-derivation review).

```yaml
- label: "Proposition 1"
  sketch: |
    The Cliff-Ord reduced form is a linear outcome (`cliffOrd_eq_linB`), and `interference_linB` bounds the change of a linear outcome, when two assignments agree on a set `S`, by the weights outside `S`. In `interference_cliffOrd` `S` is the ball of radius `s`; each unit `j` outside it has `rho(i, j) > s`, so `1 <= s^{-gamma} rho(i, j)^gamma`, and the omitted weights sum to at most `s^{-gamma} |beta| sum_j |V_ij| rho(i, j)^gamma <= s^{-gamma} |beta| K`. `cliffOrd_assumption3` packages the proposition with `psi = powerRate c gamma`, `psi(s) = c max(s, 1)^{-gamma}` (equal to `c min{s^{-gamma}, 1}` for `s > 0`, `powerRate_eq_min`) and `c = max(2 Ymax, |beta| K) + 1`: for `s >= 1` the key bound gives `c s^{-gamma}`; for `s < 1` the change is at most `2 Ymax <= c` by bounded outcomes (Assumption 1, as in the paper's proof); `psi` is antitone because `max(s, 1)^{-gamma}` is (`powerRate_antitone`), `psi(0) = c > 0`, and `sum s psi(s) < infinity` follows from `summable_rate` (`Real.summable_nat_rpow`, `gamma > 2`).
- label: "Remark 3"
  sketch: |
    `card_cells_near_le_four` puts every point within `kappa < r` of `x` in a cell of side `2r`, and floor division by `2r` takes at most two values in each coordinate (`floor_mem_pair`), so at most `2 * 2 = 4` cells. `E_T1` and `E_T0` (`Core/Exposure/ClusterIndicators.lean`) give `E[T1] = p^|S|` and `E[T0] = (1-p)^|S|` for a set `S` of clusters by independence of the cluster coordinates of the design (`E_prod_coords`). Together, with `S = Gamma_i`, the exposure probabilities are `p^k` and `(1-p)^k` with `k <= 4`.
- label: "Theorem 1"
  sketch: |
    Bias (`abs_bias_expHat_le`): `E[Y_i T1_i / p1_i] = E[Y_i | T1_i = 1]` (`E_T1`, `abs_E_mul_ind_le`), and on `{T1_i = 1}` every watched cluster is treated, so Assumption 3 at radius `kappa` bounds `|Y_i(D) - Y_i(1)|` by `psi(kappa)`; the control arm is the same, which gives the factor 2. Variance (`var_expHat_le`, `expHat_bias_var_le`): `Var = n^{-2} sum_ij Cov(Z_i, Z_j)`; pairs closer than `2 kappa + D` get the crude bound `2 (W4 Y)^2`, and farther pairs use `L^infty` approximations of `Z_i` by its conditional expectation on a ball (`abs_Cov_le_of_approx`), giving `psi((rho - D)/2)`; the packing counts `card_near_le` and `far_sum_le` (separated points in `R^2`) turn the sums into `O(n/m)` per unit, and `rate_of_bound` converts to `1/m`. The route avoids the paper's split into `[A]` and `[B]` with contour sums (Lemma B.1 is proved separately).
- label: "Section 3.2"
  sketch: |
    `worstCase_mse_lower` minimizes the proxy `(m/n)^2 + 1/m` over real `m > 0` by weighted AM-GM on the three terms `(m/n)^2`, `1/(2m)`, `1/(2m)`, whose product is `(4 n^2)^{-1}`; the minimum `3 (4 n^2)^{-1/3}` is attained at `m* = (n^2/2)^{1/3}` (`worstCase_mse_attained`). So this is the calculus behind 'm_n = n^{2/3}'; the step from Theorem 1 to the proxy (bias `psi(r/2)` with `psi(s) = s^{-2}`) is not formalized. `untrimmed_mse_lower` and `untrimmed_mse_attained` do the same for `a m/n + b/m` by Cauchy-Schwarz; they belong to the comparison with Viviano et al., not to this paper's Section 3.2.
- label: "Lemma B.1"
  sketch: |
    `var_expHat_eq_termA_add_termB` splits the variance as in (AB). For `j` outside `Lambda_i` (disjoint watched clusters), `abs_Cov_expZ_le_disjoint` gives `|Cov(Z_i, Z_j)| <= K (psi(max(kappa, t_i)) + psi(max(kappa, t_j)))` by approximating `Z_i` by its conditional expectation on the watched clusters, whose covariance with `Z_j`'s approximation is zero by independence of disjoint clusters; this is the paper's step 1 with both depths (the paper writes only `t_i`), and `abs_Cov_expZ_le_far` gives `K psi((rho - D)/2)` for far pairs. `sum_psi_depth_le` sums `psi(depth)` over a cell by annulus counts of separated points, and `abs_termB_le_grid` combines these with `card_near_le`; `abs_termB_le_sqrt` then uses `r^2 <= c0 n/m`, `m <= n`, and at most `m` cells to reach `C / sqrt(n m)`.
- label: "Theorem 2"
  sketch: |
    The supplement's gated outcome `Y_i = (prod_{j in Q(i, r/2)} d_j) * L(d)` violates Assumption 3 for `s < r/2`: take `d` all ones and `d'` equal to `d` on the ball of radius `s` but with a zero at a gate unit outside it, so `|Y_i(d) - Y_i(d')| = L(1) = sum_t |psi'(t)|`, a constant (`gate_interference_lower`). As `r_n -> infinity` Assumption 3 would need `psi(s) >= L(1) > 0` for every `s`, contradicting `sum s psi(s) < infinity` (`not_summable_of_const_le`). The repair drops the gate: the linear outcome `Y_i = 1 + eps sum_j B_ij d_j` with ring weights `psi(t) - psi(t+1)` has Assumption 3 with `psi` itself because the tail mass telescopes (`interference_linB`, `interference_ringB`). Bias (`abs_bias_ringOut_ge`) is `-(1/n) sum_i sum_{j: cluster not watched} B_ij`, bounded below from interior units on the `2rk` lattice; variance (`var_ringOut_ge`) is the Harris lower bound for the constant part (`harris_design`, `var_const_ge`) minus `eps^2 Var(linear part)` (`var_add_ge`, `var_linear_le`). `ringOut_bias_var_ge_powerLaw` specializes to `min(s^{-gamma}, 1/2)` using `psiPow_gap`.
- label: "Theorem 3"
  sketch: |
    Write `Z_i = X_i + R_i` with `X_i = E[Z_i | watched clusters]` (`condZ`, `remZ`). The abstract theorem `expHat_clt` takes Step 1, the degree bound and non-degeneracy of `sum X_i` as hypotheses; `expHat_clt_grid` discharges them on the grid. Step 1 (`tendsto_var_remZ_grid`): `var_sum_remZ_grid_le` and `var_sum_remZ_bound_le` bound `Var((sqrt m/n) sum R_i)` by `const * psi(r/2)^2 + (m/n) * const` for large `n` (`m <= n` eventually from `m = o(n)`), and `psi(r_n/2) -> 0` because `r_n -> infinity` (`tendsto_r_atTop`, from `r^2 >= c1 n/m` and `n/m -> infinity`) and a nonincreasing `psi` with `sum s psi(s) < infinity` tends to 0 (`tendsto_zero_of_summable_mul`); `psi` is extended to negative radii by `max(psi(0), 2Y)` (`extPsi`). Degree (`exists_card_dep_le`): units sharing a watched cluster are within `3r` (`dist_lt_of_dep`), so at most `(6r/rho0 + 1)^2 <= (72c/rho0^2 + 2) n/m` of them (`card_near_le`), and `exists_const_bound` absorbs the finitely many early `n`. Non-degeneracy (`eventually_sd_condZ_ge`): Minkowski (`sqrt_var_add_le`) gives `sd(k sum X) >= sd(sqrt m theta_hat) - sd(k sum R) >= sigma_min/2` eventually. The CLT for `sum X_i` uses the dependency graph `A` in `stein_cdf_clt_of_depGraph_leung` (`Core/Probability/GrowingDegreeCLT.lean`), a corollary of Rinott's Kolmogorov bound rather than the Ross Wasserstein bound the paper cites (stated there with the typo `sum X_i / sigma^2`), and `cdf_tendsto_of_decomp` (Slutsky) removes the remainder.
- label: "Theorem 4"
  sketch: |
    `sigmaHat_bound` proves a pathwise inequality: `|sigma_hat^2 - R_n - sigma_tilde^2|` is at most `|G| + 2|H| + 10 W4 Y c |theta_hat - E theta_hat| + (c eps^2 + 4 W4 Y c eps)`, where `sigma_tilde^2 = (m/n^2) sum A_ij Cov(X_i, X_j)`, `G` is the centered quadratic form in the `X_i`, `H` the cross term with the expected summands, and `eps` bounds the remainders `R_i`; this reproduces the supplement's steps 1 to 3 as one bound. `var_G_le` bounds `Var(G)` by `8 b^4 n Delta^3` (the supplement's (S.4)-(S.5)) because quadruples with no shared watched cluster have zero covariance (`abs_cov_prod_le`, `var_sum_dep`). `sigmaHat_consistent` combines these with Chebyshev (`pr_tendsto_zero_of_le`, `pr_tendsto_zero_of_var`); `sigmaHat_consistent_grid` supplies its hypotheses on the grid: Step 1, the degree bound and non-degeneracy as for Theorem 3, the remainder bound `|R_i| <= W4 psi(r/2) -> 0` (`abs_remZ_grid_le`), and the covariance sum `sum |Cov(Z_i, Z_j)| <= V n^2/m` from the pairwise bounds of Theorem 1 (`sum_abs_Cov_expZ_le`, `sum_abs_Cov_grid_le`, `rate_of_bound`) with `exists_const_bound` for early `n`.
- label: "Eq. (A.1)"
  sketch: |
    The lower sandwich holds because `Gamma_i` contains every cluster meeting the `kappa`-ball of `i` (`depA_gridΓ_of_dist_le`). For the upper bound, if `i` and `j` are each within `kappa` of a point of a common cell of side `2r`, then `rho(i, j) < 2 kappa + 2 r = 3r` (`dist_lt_of_dep`), and the printed `2r + kappa` is too small: with `r = 4`, `kappa = 2`, `i = (-1.5, 4)` and `j = (9.5, 4)` are within `kappa` of `(0.1, 4)` and `(7.9, 4)` in the cell `[0, 8)^2`, so `A_ij = 1` at distance `11 > 10` (`dep_dist_counterexample`). The printed bandwidth omits the second `kappa`: `i` and `j` can each lie `kappa` outside the cluster, on opposite sides.
- label: "Theorem SA"
  sketch: |
    Lean bounds `E[R_n^2]` directly, not through HAC theory. `sum_centered_eq` writes `R_n` (centered at the sample mean of `Z~_i`) as the quadratic form `(m/n^2) sum w_ij X_i X_j` with `X_i = Z~_i - nu` and centered weights `w_ij` with `|w_ij| <= A_ij + 3 Delta_A/n`. `integral_quadForm_sq_le` bounds `E[(sum w X X)^2]` by covariances of products plus a squared mean term; under finite-range dependence the covariances vanish off near quadruples (`abs_cov4_le_of_indep`, `sum_quad_le`), and under alpha-mixing they are at most `4 alpha B^4` by Ibragimov's inequality in PaperLib (`abs_covariance_le_four_mul_alphaMixing`, via `abs_cov_comp_le_of_mixing`), summed by `sum_quad_decay_le` and `decay_sum_le`. This gives `integral_biasR_sq_le_of_mixing` and `integral_biasR_sq_le_of_indep`; Chebyshev gives `R_n -> 0` in probability when `m/n -> 0` (`tendsto_prob_biasR_of_mixing`, `_of_separated`, `_of_depGraph`). The route avoids the paper's use of Jenish's Theorem 4 and its centering identity.
- label: "Theorem SA(a)"
  sketch: |
    As printed, `E sigma_tilde_hat^2 -> sigma_tilde^2` needs the kernel reach `kappa_n` to diverge: Jenish's `a_{r,n}` is zero for large `n` only if `1{rho <= kappa_n} <= A_ij` covers distance `r + 1` eventually. `hac_unbiased_fails_of_fixed_kappa` gives the counterexample: on the grid with `r = 2` (`kappa = 1`, `m -> infinity`), outcomes `Y_i(d) = d_i * 1[omega(rep i)]` with one fair coin per unit pair at distance 8; every hypothesis of the theorem holds, `A` never links partners (`3r = 6 < 8`), so `E sigma_tilde_hat^2 = 1/4` while `sigma_tilde^2 = 1/2`. The repair `tendsto_integral_hac_of_mixing` assumes `kappa_n -> infinity`; `abs_sigmaTilde_sub_le` bounds `|E sigma_tilde_hat^2 - Var(n^{-1/2} sum Z~)|` by `4 B^2 c T_n`, with each far covariance from Ibragimov's inequality and `T_n` the tail of `sum (s+1) alpha(s)` (`decay_tail_sum_le`), which tends to 0. `integral_hac_eq_of_cover` is the exact finite-range case.
- label: "Theorem SA(b)"
  sketch: |
    `var_hac_le_of_mixing` writes the `nu`-centered HAC statistic as the quadratic form `quadForm u X` with `u_ij = A_ij/n` and `X_i = Z~_i - nu`. `var_quadForm_le` bounds its variance by `sum |u_ij| |u_kl| |Cov(X_i X_j, X_k X_l)|`. Each `X_i X_j` is a function of the pair `(Z~_i, Z~_j)` bounded by `B^2`, so Ibragimov's inequality (PaperLib's `abs_covariance_le_four_mul_alphaMixing`, via `abs_cov_comp_le_of_mixing`) gives `|Cov| <= 4 a_ijkl B^4`, with `a_ijkl` the alpha-mixing coefficient of the two pairs. With `a_ijkl <= g_ik + g_il + g_jk + g_jl` (`min4_le_sum`, `g_ik = alpha(rho(i, k))`), `sum_quad_decay_le` counts with row sums `c/M` and `Lambda = sup_x sum_k g_xk`, giving `Var <= 16 B^4 c^2 Lambda n/M^2`; `decay_sum_le` bounds `Lambda <= 4 (1/rho0 + 1)(2/rho0 + 1) S_alpha` on a separated set (`var_hac_le_of_separated_mixing`). The constant does not depend on `n`, so `isBigO_var_hac_of_mixing` gives `O(n/m^2)`, and `n/m^2 <= n^2/m^3` when `m <= n` gives the paper's rate (`isBigO_var_hac_paperRate_of_mixing`). `var_hac_le` is the finite-range case, where the covariance vanishes unless a cross pair is near (`abs_cov4_le_of_indep`, `sum_quad_le`), giving `8 (2 W4 Y)^4 c^2 Delta n/m^2`. The paper's `var(sigma_tilde_hat)` is a typo for `var(sigma_tilde_hat^2)`.
- label: "Eq. (nointer)"
  sketch: |
    Take every unit as its own cluster (`id`, `Gamma_i = {i}`, so `A_ij = 1{i = j}` by `depA_singleton`), `M = n`, and the no-interference outcome `y1_i` if `d_i` and `y0_i` otherwise (`noInterf`). `E_expZ_noInterf` gives `E[Z_i] = y1_i - y0_i = tau_i` from `E_T1` and `E_T0`, so `E[Z_bar] = tau_bar`. In `biasR` only the diagonal terms survive, giving `(n/n^2) sum_i (tau_i - tau_bar)^2 = (1/n) sum_i (tau_i - tau_bar)^2` (`leung_nointer`).
- label: "Remark: Necessity of rate condition"
  sketch: |
    The shell `{(a, b) in Z^2 : max(|a|, |b|) = s}` is the box of side `2s + 1` minus the box of side `2s - 1`, so it has `(2s+1)^2 - (2s-1)^2 = 8s` points (`card_box`, `card_sphere`). `card_sphere_inter_le` shows that any finite set of lattice units has at most `8s` members at sup distance exactly `s` from a given unit, by translating the shell to the unit. The informal consequence that a finite variance needs `f(s)` to decay faster than `s^{-2}` is not formalized.
```

## Review 2026-10-04

An independent review of the work committed in 3b40cd0 (Theorem SA, the `∀ᶠ` repair of
Theorems 3 and 4, the Stein lemma, the witnesses). Statements were compared with the arXiv
v4 LaTeX (Sections 4 and 7), not with memory. Full `lake build` passes (8825 jobs); no
`sorry`, `admit` or added `axiom` in the six files; `#print axioms` on every theorem below
gives `[propext, Classical.choice, Quot.sound]`.

  | Theorem                                  | Verdict                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
  | ---------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | `tendsto_prob_biasR_of_mixing`                 | Disclosed difference. Pair-only mixing with `α̃` nonincreasing and `∑ (s+1) α̃(s) < ∞`; implied by SA.1 (`(u+v)^ς` with `u = v = 2` gives `4^ς`; the paper sums from `r = 1`, and `α̃(0)` is a finite constant). `mₙ → ∞` and SA.2(b) are dropped, `mₙ/n → 0` and bounded `Y > 0`, `\|Γᵢ\| ≤ 4`, bounded row sums are added (they are Theorem 4's). The conclusion `Rₙ → 0` in probability is what Section 7 derives from (a) and (b).                                                                                                     |
  | `integral_biasR_sq_le_of_mixing`           | OK. Finite-sample bound with Lean's constants; now mirrored in Python (below).                                                                                                                                                                                                                                                                                                                                                                                                                                                          |
  | `tendsto_prob_biasR_of_separated`, `_depGraph`, `_fixed` | Disclosed difference: finite-range dependence is a special case of mixing, not in the paper.                                                                                                                                                                                                                                                                                                                                                                                                                                            |
  | `integral_hac_eq_of_cover`                      | Disclosed difference. Proves exact unbiasedness for the `ν`-centered statistic when `A` covers all dependent pairs, not `E σ̃̂² → σ̃²` for the sample-centered statistic under general mixing. Not a faithful formalization of the paper's (a); the note says so.                                                                                                                                                                                                                                                                          |
  | `var_hac_le`                      | Disclosed difference: `O(n/m²)` for `var(σ̃̂²)`, finite range only (the paper's `O(n²/m³)` is for `var(σ̃̂)`, a typo).                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | `abs_cov_comp_le_of_mixing`              | OK. Ibragimov's inequality `\|Cov\| ≤ 4αFG` (the standard constant with `α = sup \|P(AB) − P(A)P(B)\|`), from PaperLib's `abs_covariance_le_four_mul_alphaMixing` with the σ-algebras generated by the pairs; replaces the removed `abs_cov_le_four_alpha_mul`. Equality case checked in Python.                                                                                                                                                                                                                                        |
  | `expHat_clt`, `sigmaHat_consistent`       | Disclosed difference (finding 6, finding 4). `hσ` eventual is Leung's `liminf σₙ > 0` (Assumption `anondeg`), stated for the conditional-expectation part; the paper's version for `Var(√m θ̂)` implies it with `σmin/2` because `\|σₙ − σ̃ₙ\| ≤ √eₙ → 0`. Step 1 (`hstep1`), a dependency-graph degree bound, and `Γ` bounded by 4 are hypotheses rather than consequences of Assumptions 1-3, as before. The statement does not assume `mₙ = o(n)` (the paper does); the conclusions hold under the more general degree bound `c n/Mₙ`. |
  | `stein_cdf_clt_of_depGraph_leung`        | OK. `hvar` eventual is needed (stage 0 has no summands); the proof shifts to stages `n + N`.                                                                                                                                                                                                                                                                                                                                                                                                                                            |

**Vacuity.**

- No other hypothesis fails at a degenerate `n`. At `n = 0` the `∀ n` conditions `hdeg`,
  `hV`, `hY`, `hM` and the Stein `hm`, `hBle` hold (empty sums, division by zero gives 0),
  and `hMpos`, `hε0` are satisfiable.
- `LeungWitness.lean` applies the main theorems `expHat_clt` and `sigmaHat_consistent`
  themselves (not copies) and discharges every hypothesis, including `hdeg` and `hV` at all
  `n`. Limits of the witness: it has `Mₙ = n + 1`, so `mₙ/n ↛ 0`, and the remainder is
  identically zero, so `hstep1` and `hR` are tested only trivially. It shows consistency of
  the hypotheses, not that the regime `mₙ = o(n)` with a nonzero remainder is inhabited.
- The Theorem SA hypotheses are satisfiable by constant outcomes, and they do not force
  `Rₙ = 0`: with deterministic heterogeneous `τᵢ` (violating `hν`) `Rₙ ≈ 1.4`, so `hν`
  and the mixing condition carry the conclusion.
- The Python mirrors can fail. Mutating `centW` (`T/n²` to `T/n³`), the Ibragimov constant
  (4 to 3), the part (b) constant, or the Monte Carlo scaling each fails a test. Mutating the
  finite-range constants `128` or `3c` in `test_superpop_second_moment_finite_range` does
  not: that bound is slack on the test process, so the test checks the inequality, not that
  the constant is tight.

**Added.** `test_superpop_mixing_second_moment` mirrors `integral_biasR_sq_le_of_mixing` by
exact enumeration of a stationary three-state Markov chain (mixing, not finite range). It
checks `|Cov(XᵢXⱼ, XₖXₗ)| ≤ 4 a B⁴` with `a` the total-variation dependence of the two pairs
(which dominates the α-mixing coefficient), `a ≤ ∑ α(cross distance)`, and the
`256`-constant bound on `E[Rₙ²]`. It fails when the constant, the factor 4 or the
dependence measure is weakened.

**Not checked.** The arXiv text of Jenish (2016) Theorem 4 (only quoted through Leung's
proof), and the supplement's proof of Theorem 4, which is not in the LaTeX main file.
