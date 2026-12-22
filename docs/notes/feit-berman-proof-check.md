# Proof check: Feit & Berman, "Test & Roll: Profit-Maximizing A/B Tests" (arXiv:1811.00457)

Lean: `ExperimentLib/Papers/FeitBerman/` (namespace `ExperimentLib.FeitBerman`).
Sorry-free; `#print axioms` on every alias in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.FeitBerman.+` glob
in `lakefile.toml`. Python mirror: `tests/test_exact_feit_berman.py` (exact `Fraction` checks of
the first-order condition, the Eq. (8) and Eq. (9) counterexamples, footnote 2's variance, the
Beta-Binomial Proposition B.1, and the incumbent relations; quadrature, grid search, and seeded
simulation for the Gaussian formulas and the paper's application numbers; 54 tests pass).

Source: arXiv v2 (latest on 2026-12-12; the Marketing Science 2019 version), LaTeX source in
`~/data/experiment-lib/papers/1811.00457/src/` (`main.tex`, `appendix.tex`), licence
arXiv non-exclusive distribution 1.0 (so `formalPapers := .ineligible`). Zotero `L6AJWQ9R`.
Numbering is from a compile of that source (`build/main.aux`, `build/appendix.aux`): main-text
equations (1)–(18), appendix Propositions A.1, A.2, A.4, B.1, C.1 and Corollaries A.3, A.5.

Read from: LaTeX source (this backfill read the LaTeX on 2026-12-21; the original check also
read the LaTeX source, as the "Source" paragraph above records)

## Summary

The paper's central formulas are correct: the asymmetric roll-stage profit (Eq. (18)), the
profit-maximizing sample size `n*` (Eq. (10)), the bound `n* ≤ √N s/(2σ)`, the regret formula
(14) with its `3 s √N/√π` bound, the `Ω(N)` regret of hypothesis-test sample sizes, and the
incumbent/challenger formulas once the population is large enough. All of these are proved in Lean,
Eq. (18) from the probability model (four independent Gaussians and the posterior-mean rule).
Two proofs are incomplete in ways the Lean closes: Proposition A.2 asserts without proof that
equal arms are optimal and stops at the first-order condition, and the proof of the explicit
regret bound assumes `N > 4s²/σ²`.

Findings, most severe first. Each says what it rests on.

1. **Eq. (9) is wrong when `n₁ ≠ n₂` (moderate; Lean).** It is the expected profit of "pick the
   winner", not of the posterior-mean rule (8) that the text says produces it.
2. **Corollary A.3 and Eq. (12) report a joint probability as an error rate (moderate; Lean).**
   With equal arms the printed `1/4 − arctan(·)/(2π)` is `P(deploy 1 and m₁ < m₂)`; the
   conditional error rate the notation names is twice that. For `n₁ ≠ n₂` even the doubled value
   is wrong for rule (8).
3. **Pricing tests do not "translate directly" into the asymmetric model (moderate; Lean for
   non-independence, hand derivation for the consequences).** Both arms' means are functions of
   the one price sensitivity `m`, so their priors are perfectly correlated, not independent.
4. **Footnote 2's finite population correction does not apply to a difference in means (moderate;
   Lean and exact enumeration for the counterexamples, hand derivation for the general formula).**
   `n_FPC` is too small, and a test of that size does not have the power it is meant to have:
   about 0.67 instead of 0.80 in the website example.
5. **Proposition B.1's outer sum omits `y₂ = 0` (minor; exact enumeration).** The printed
   Beta-Binomial roll profit is too small in the cases enumerated.
6. **The appendix statement of Proposition A.1 drops the baseline `μ₂` (minor; Lean)** and defines
   `e` with the opposite sign to the main text.
7. **Corollary A.5 fails at `μ = 0` (minor; Lean).** The relative regret then has no maximizer. For
   `μ > 0` the corollary holds, now proved in Lean.
8. **Proposition C.1, item 1 is false for small `N` (minor; Lean).** Below item 3's threshold the
   printed `n₁*` is not positive and the printed `n₂*` is not the optimum. At or above the
   threshold the printed sizes are the global maximizer, now proved in Lean.
9. **Eq. (8) omits `n_j` in front of `ȳ_j` (minor; Lean).** The printed rule can deploy the arm
   with the lower posterior mean.
10. **Section 3 gives the wrong mean for `|m₁ − m₂|` (minor; Lean).** It is `2σ/√π`, not
    `√2 σ/√π`.
11. **The Bernoulli approximation is printed as `s = μ(1 − μ)`, the variance (minor; arithmetic),**
    and Appendix E.1 calls `s = 0.25` conservative although `s` can be 0.5.
12. **Two application numbers are wrong (minor; numerical):** `n* = 234,361` at `N = 10,000,000`
    (Section 5.2; the formula gives 72,929), and "23.2% of catalog campaigns" (Section 5.3; the
    stated priors give 34.6%).
13. **Proposition A.2's proof has two gaps (remark; Lean):** equal arms and global optimality. Both
    hold.
14. **Eq. (14)'s explicit bound needs no condition on `N` (remark; Lean).** The proof covers only
    `N > 4s²/σ²`.
15. Nits, listed below.

A sharpening: the first-order condition gives `N = 4n*²σ²/s² + 6n*`, so `6n* < N`; a
profit-maximizing test never uses a third of the population (`six_nStar_lt`).

## Paper outline

```yaml
estimand: "The a priori expected total profit E[Pi_T] + E[Pi_D] of a test and roll with sample sizes (n_1, n_2), its maximizer, and its regret against E[Pi|PI]."
settings:
  symmetric-normal:
    random: "mean responses m_1, m_2 and the test outcomes"
    fixed: "N, mu, sigma, s, n_1, n_2 (and d, alpha, beta for the hypothesis test)"
    law: "m_j iid N(mu, sigma^2); outcomes of arm j are N(m_j, s^2)"
    results: ["Section 3, mean absolute difference", "Equation (8)", "Equation (9)", "Equation (10)", "Section 3, bound after Equation (10)", "Proposition A.2", "Equation (12)", "Corollary A.3", "Equation (13)", "Equation (14)", "Equation (15)", "Equation (16)", "Proposition A.4, part 1", "Proposition A.4, part 2", "Proposition A.4, part 3", "Corollary A.5"]
  hypothesis-test:
    random: "test-group mean responses"
    fixed: "d, alpha, beta, s, N"
    law: "two-sample z-test with common response standard deviation s"
    results: ["Equation (2)", "Footnote 2, finite population correction"]
  asymmetric-normal:
    random: "mean responses m_1, m_2 and the test outcomes"
    fixed: "N, mu_j, sigma_j, s_j, n_1, n_2"
    law: "m_j ~ N(mu_j, sigma_j^2) independently; outcomes of arm j are N(m_j, s_j^2)"
    results: ["Equation (18)", "Proposition A.1"]
  beta-binomial:
    random: "success probabilities p_1, p_2 and conversion counts"
    fixed: "N, v_1, v_2, alpha, beta, n_1, n_2"
    law: "p_j iid Beta(alpha, beta); counts are Binomial(n_j, p_j)"
    results: ["Proposition B.1"]
  pricing:
    random: "price sensitivity m and customer demand shocks"
    fixed: "a, p_1, p_2, mu, sigma, s"
    law: "m ~ N(mu, sigma^2), one for both prices; y_ij = p_j (a - m p_j + eps_ij)"
    results: ["Section 4.2, pricing tests"]
  incumbent-challenger:
    random: "mean responses m_1, m_2 and the test outcomes"
    fixed: "N, mu, sigma_1, c, s, n_1, n_2"
    law: "asymmetric Normal with mu_1 = mu_2, s_1 = s_2 = s, sigma_2 = c sigma_1, c > 1"
    results: ["Proposition C.1"]
results:
  - label: "Section 2, test and roll setup"
    kind: "assumption"
    source: "own"
    statement: |
      A test \& roll with a population of $N$ customers has two stages: a test stage and a roll stage. In the test stage, a random sample of $n_1$ customers are exposed to treatment 1 and a random non-overlapping sample of $n_2$ customers are exposed to treatment 2, with $n_1+n_2 < N$. In the roll stage, all remaining $N-n_1-n_2$ customers receive either treatment 1 or treatment 2 based on a decision rule that incorporates the data observed in the test stage. The marketer's goal is to maximize the cumulative profit earned in both stages.
      Assuming the profit for each customer receiving treatment $j$ is an independent random variable $Y_j$ that follows a distribution with parameters $\theta_j$, the expected profit earned during the test phase is:
      \begin{equation}
      E_{Y_1,Y_2}[\Pi_{\textnormal{T}}|\theta_1, \theta_2] = n_1 E[Y_1|\theta_1] + n_2 E[Y_2|\theta_2]
      \label{eq:exp_profit_test_conditional}
      \end{equation}
      $Y_j$ is the profit net of any costs related to the treatments, e.g., media costs or discounts. In website and email tests, for example, the cost of both treatments is the same and can be ignored.

      Denote the vector of observed profit from customers exposed to treatment $j$ in the test as $y_j = y_{j,1}, \ldots, y_{j,n_j}$. Once $y_1$ and $y_2$ are observed, the analyst chooses a treatment to deploy with the remaining $N - n_1 - n_2$ customers. Let $\delta(y_1, y_2)$ be the decision rule which takes the value 1 for the decision to deploy treatment 1 and 0 for treatment 2. The optimal decision rule is to select the treatment with the highest posterior predictive mean $E[Y_j|y_j]$ \citep{DeGroot1970}.

      Depending on the decision rule, the expected profit in the roll stage is:
      \begin{equation}
      E_{Y_1,Y_2}[\Pi_{\textnormal{D}}|\theta_1, \theta_2] = (N-n_1-n_2) E_{Y_1,Y_2}[\delta(y_1,y_2)Y_1+(1-\delta(y_1,y_2))Y_2|\theta_1,\theta_2]
      \label{eq:exp_profit_deploy_conditional}
      \end{equation}

      Designing the test entails selecting the sample sizes $n_1$ and $n_2$ that maximize the total expected profit:
      \begin{equation}
      (n_1^*, n_2^*) = \underset{n_1, n_2}{\mathrm{argmax}}~ E_{\theta_1,\theta_2}[E_{Y_1,Y_2}[\Pi_{\textnormal{T}}|\theta_1, \theta_2]+E_{Y_1,Y_2}[\Pi_{\textnormal{D}}|\theta_1, \theta_2]]
      \label{eq:sample_size_prob}
      \end{equation}

      Thus a profit-maximizing test \& roll runs a test with the sample size in \eqref{eq:sample_size_prob} and deploys one treatment based on the decision rule $\delta$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (2)"
    kind: "definition"
    source: "own"
    statement: |
      When using hypothesis testing, the sample size is fixed prior to data collection and $n_1$ and $n_2$ are set to detect an effect of at least $d$ with probability $1 - \beta$. When $s_1 = s_2 = s$, the recommended sample size is:
      \begin{equation}
      n_{HT}=n_1 = n_2 \approx (z_{1-\alpha/2} + z_\beta)^2 \left( \frac{2 s^2}{d^2} \right)\\
      \label{eq:nht_sample_size}
      \end{equation}
      The recommendation is to set $n_1 = n_2$ because this maximizes the statistical power of the experiment when $s_1 = s_2$.
    inherits: []
    depends_on: []
    readings:
      - choice: "which quantile z_beta is (the introduction calls beta the type II error, Section 5.1 sets beta = 0.8)"
        reading: "z_beta is the quantile at the power"
        evidence: "Section 5.1 uses alpha = 0.05 and beta = 0.80, and the printed sample sizes use z_0.8"
  - label: "Footnote 2, finite population correction"
    kind: "definition"
    source: "own"
    statement: |
      \footnote{\label{eq:nht_fpc_sample_size} The seldom-used finite population correction (FPC) will recommend sample sizes smaller than the population, however this correction does not account for the opportunity cost of the test and does not maximize profit. The FPC adjusts the standard error to correct for the inaccuracy of the central limit theorem when sampling from a finite population of size $N$ without replacement resulting in a recommended sample size of
      $n_{FPC} = \frac{2 N (z_{1-\alpha/2}+z_{\beta})^2 s^2}{ (N-1) d^2 + 4 s^2 (z_{1-\alpha/2}+z_{\beta})^2}
      $. We thank an anonymous reviewer for suggesting this as a benchmark.}
    inherits: []
    depends_on: ["Equation (2)"]
    readings: []
  - label: "Section 3, symmetric Normal model"
    kind: "assumption"
    source: "own"
    statement: |
      To derive a profit-maximizing sample size formula, we assume $Y_1 \sim \mathcal{N}(m_1, s^2)$ and $Y_2 \sim \mathcal{N}(m_2, s^2)$ with identical priors $m_1, m_2 \sim \mathcal{N}(\mu, \sigma^2)$. The variance of the response, $s^2$ is known; in practice it can be estimated from previously observed responses.\footnote{The assumption that $s_1$ and $s_2$ are known could easily be relaxed by putting priors on them, but this is not necessary for deriving key insights.} The hyper-parameters $\mu$ and $\sigma$ represent expectations for how the two treatments may perform, which can be be informed by previous similar marketing campaigns (as illustrated in Section \ref{sec:applications}).
      The expected profit in the test stage for this model is:
      \begin{equation}
      E[\Pi_{\textnormal{T}}] = (n_1 + n_2) \mu
      \label{eq:NN_exp_profit_test}
      \end{equation}
    inherits: ["Section 2, test and roll setup"]
    depends_on: []
    readings: []
  - label: "Section 3, mean absolute difference"
    kind: "result"
    source: "own"
    statement: |
      The implied prior on the treatment effect $m_1 - m_2$ is $\mathcal{N}(0, 2\sigma^2)$ and the absolute difference between treatments $|m_1 - m_2|$ is distributed half-normal with mean $\frac{\sqrt{2}}{\sqrt{\pi}} \sigma$.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: []
    readings: []
  - label: "Equation (8)"
    kind: "result"
    source: "own"
    statement: |
      The expected profit in the roll stage depends on the decision rule $\delta(y_1, y_2$). The profit-maximizing decision rule is to choose the treatment with the greater expected posterior mean response:
      \begin{equation}
      \delta(y_1, y_2)  = I\left( \left( \frac{1}{\sigma^2} + \frac{n_1}{s^2} \right)^{-1} \left( \frac{\mu}{\sigma^2} + \frac{\overline{y}_1}{s^2} \right) > \left( \frac{1}{\sigma^2} + \frac{n_2}{s^2} \right)^{-1} \left( \frac{\mu}{\sigma^2} + \frac{\overline{y}_2}{s^2} \right) \right)
      \label{eq:decision_rule_post_mean}
      \end{equation}
      where $\overline{y}_j$ is the average response observed for treatment $j$ and $I(\cdot)$ is the indicator function.
      Since the priors are symmetric, this reduces to $\delta(y_1, y_2) = I\left( \overline{y}_1 > \overline{y}_2 \right)$ if $n_1 = n_2$, i.e., the highly-intuitive ``pick the winner" in the test.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: []
    readings:
      - choice: "which arm is deployed on a tie"
        reading: "arm 2 (the indicator is strict); ties are a null event"
        evidence: "Equation (8) prints a strict inequality"
      - choice: "whether the bracketed quantity is the posterior mean, although the display lacks n_j in front of the arm mean"
        reading: "the posterior mean is intended; the display as printed is a different rule when n_1 != n_2 (finding 9)"
        evidence: "the text calls it the expected posterior mean response, and the appendix's a_j and b_j give the posterior mean"
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |
      Proposition \ref{prop:exp-prof} shows that the decision rule in \eqref{eq:decision_rule_post_mean} yields an expected roll-stage profit of:
      \begin{equation}
      E[\Pi_{\textnormal{D}}] = (N - n_1 - n_2) \left[ \mu + \frac{\sqrt{2} \sigma^2}{\sqrt{\pi} \sqrt{2\sigma^2 + \frac{n_1 + n_2}{n_1 n_2}s^2} }\right]
      \label{eq:NN_exp_profit_deploy_symmetric}
      \end{equation}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (8)", "Proposition A.1"]
    readings:
      - choice: "whether the display is claimed for all n_1, n_2 or only n_1 = n_2"
        reading: "all n_1, n_2 > 0"
        evidence: "the display is written in n_1 and n_2 separately, and only the decision rule is specialized to n_1 = n_2"
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      To find the optimal sample size, the sum of the test profit in (\ref{eq:NN_exp_profit_test}) and the deployment profit in (\ref{eq:NN_exp_profit_deploy_symmetric}) can be maximized over $n_1$ and $n_2$ resulting in optimal sample sizes (Proposition \ref{prop:sample-size}):
      \begin{equation}
      n^* = n_1^* = n_2^* %= \frac{\sqrt{9\sigma^4 + 4 n \sigma^2 \sigma_0^2} - \frac{3}{4} \sigma^2}{4\sigma_0^2}
      = \sqrt{\frac{N}{4}\left( \frac{s}{\sigma} \right)^2 + \left( \frac{3}{4} \left( \frac{s}{\sigma} \right)^2  \right)^2 } -  \frac{3}{4} \left(\frac{s}{\sigma} \right)^2
      \label{eq:NN_sample_size}
      \end{equation}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (9)", "Proposition A.2"]
    readings:
      - choice: "whether sample sizes are integers"
        reading: "real n_1, n_2 >= 0 with n_1 + n_2 <= N"
        evidence: "the optimum is a square-root formula from a first-order condition"
  - label: "Section 3, bound after Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      Since $\frac{N}{4}\left( \frac{s}{\sigma} \right)^2 + \left( \frac{3}{4} \left( \frac{s}{\sigma} \right)^2  \right)^2 \le \left(\sqrt{N} \frac{s}{2 \sigma}+ \frac{3}{4} \left( \frac{s}{\sigma} \right)^2\right)^2$, \eqref{eq:NN_sample_size} implies that $n_1^* = n_2^* \le \sqrt{N} \frac{s}{2 \sigma}$. The profit-maximizing sample size is always less than the population size $N$ and grows sub-linearly with the standard deviation of the response $s$. By contrast, the recommended sample size for a hypothesis test in \eqref{eq:nht_sample_size} grows linearly with the variance $s^2$ without regard to $N$. This explains why, for noisy responses, hypothesis tests frequently require sample sizes that are larger than the available population \citep{LewisRao2015}.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (10)"]
    readings: []
  - label: "Proposition A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Profit maximizing sample size]
      \label{prop:sample-size}
      When the mean profits $y_j$ are distributed $y_j \sim \mathcal{N}(m_j,s^2/n_j)$ with prior $m_j \sim \mathcal{N}(\mu,\sigma^2)$, the profit-maximizing sample size is:
      \[n_1^* = n_2^* %= \frac{\sqrt{9\sigma^4 + 4 n \sigma^2 \sigma_0^2} - \frac{3}{4} \sigma^2}{4\sigma_0^2}
      = \sqrt{\frac{N}{4}\left( \frac{s}{\sigma} \right)^2 + \left( \frac{3}{4} \left( \frac{s}{\sigma} \right)^2  \right)^2 } -  \frac{3}{4} \left(\frac{s}{\sigma} \right)^2 \]
      \end{prop}
    inherits: ["Section 2, test and roll setup"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "whether sample sizes are integers"
        reading: "real n_1, n_2 >= 0 with n_1 + n_2 <= N"
        evidence: "the optimum is a square-root formula from a first-order condition"
      - choice: "whether y_j is one observation or the arm mean"
        reading: "the arm mean, with variance s^2/n_j"
        evidence: "the statement gives y_j variance s^2/n_j"
  - label: "Equation (12)"
    kind: "result"
    source: "own"
    statement: |
      Integrating (\ref{eq:NN_error_rate_conditional}) over the priors on $m_1$ and $m_2$, the expected error rate is (Corollary \ref{cor:error-rate}):
      \begin{align}
      E[Pr(\delta(y_1, y_2) = 1 & | m_1 <
       m_2)] = E[Pr(\delta(y_1, y_2) = 0 | m_1 > m_2)] = \nonumber \\ &\frac{1}{4} - \frac{1}{2 \pi}\arctan\left(\frac{\sqrt{2}\sigma}{s} \sqrt{\frac{n_1 n_2}{n_1+n_2}}\right)
      \label{eq:NN_error_rate}
      \end{align}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (8)", "Corollary A.3"]
    readings:
      - choice: "whether Pr(delta = 1 | m_1 < m_2) is conditional or joint with the event m_1 < m_2"
        reading: "conditional on m_1 < m_2"
        evidence: "the notation is a conditional probability and the text calls it the expected error rate; the printed value is the joint one (finding 2)"
  - label: "Corollary A.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{cor}[Expected error rate]
      \label{cor:error-rate}
      Under symmetric priors, the expected rates of making the incorrect choice in the roll stage, $E[Pr(\delta(y_1, y_2) = 1 | m_1 <
       m_2)]$ and $E[Pr(\delta(y_1, y_2) = 0 | m_1 > m_2)]$, both equal $\frac{1}{4} - \frac{1}{2 \pi}\arctan\left(\frac{\sqrt{2}\sigma}{s} \sqrt{\frac{n_1 n_2}{n_1+n_2}}\right)$.
      \end{cor}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "conditional or joint error probability, as in Equation (12)"
        reading: "conditional"
        evidence: "the notation is a conditional probability; the printed value is the joint one (finding 2)"
  - label: "Equation (13)"
    kind: "result"
    source: "own"
    statement: |
      To provide an upper bound on the total expected profit, we compute the expected profit with perfect information (PI). If an omniscient marketer were able to deploy the treatment with higher expected profit to all $N$ customers without testing, the expected profit would be (Proposition \ref{prop:regret}, part 1):
      \begin{equation}
      E[\Pi|\textnormal{PI}] = \left(\mu + \frac{\sigma}{\sqrt{\pi}}\right) N
      \label{eq:exp_profit_perfect_information}
      \end{equation}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Proposition A.4, part 1"]
    readings: []
  - label: "Equation (14)"
    kind: "result"
    source: "own"
    statement: |
      The expected regret of the profit-maximizing test \& roll experiment is (Proposition \ref{prop:regret}, part 2):
      \begin{align}\label{eq:exp-regret}
          E[\Pi|PI] - E[\Pi^*_D+\Pi^*_T] = & N \frac{\sigma}{\sqrt{\pi}}\left(1-\frac{\sigma}{\sqrt{\sigma^2+\frac{s^2}{n^*}}}\right)+\frac{2n^*\sigma^2}{\sqrt{\pi}\sqrt{\sigma^2+\frac{s^2}{n^*}}} \nonumber \\
          & \le \frac{3s\sqrt{N}}{\sqrt{\pi}}= O(\sqrt{N})
      \end{align}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (10)", "Equation (13)", "Proposition A.4, part 2"]
    readings: []
  - label: "Equation (15)"
    kind: "definition"
    source: "own"
    statement: |
      To gain further insight into these results, we look at the expected relative regret of the profit-maximizing test \& roll with respect to the expected profit from perfect information:
      \begin{equation}
      \frac{E[\Pi|PI] - E[\Pi^*_D+\Pi^*_T]}{E[\Pi|PI]}
      \end{equation}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (13)", "Equation (14)"]
    readings: []
  - label: "Equation (16)"
    kind: "result"
    source: "own"
    statement: |
      In contrast, using the sub-optimal sample size recommended for a hypothesis test produces substantially greater regret. Assuming that the better performing treatment will be deployed after the test regardless of significance,\footnote{As noted in the introduction, it is not clear what should be done if the null hypothesis cannot be rejected.} we can substitute the value of $n_{HT}$ from \eqref{eq:nht_sample_size} for $n^*$ in \eqref{eq:exp-regret}. The regret from using the larger sample size is (Proposition \ref{prop:regret}, part 3):
      \begin{equation}
      E[\Pi|PI] - E[\Pi_D+\Pi_T|HT] \ge N \frac{\sigma}{\sqrt{\pi}}\frac{d^2}{4(z_{(1-\alpha)/2}+z_{\beta})^2\sigma^2+2d^2)} = \Omega(N)
      \end{equation}
      implying that hypothesis testing has a lower bound expected regret of $\Omega(N)$, substantially larger than the profit-maximizing sample size with regret $O(\sqrt{N})$ as $N$ becomes large.\footnote{$\Omega$ denotes a lower asymptotic bound while $O$ denotes an upper asymptotic bound.} Proposition \ref{prop:regret} also shows that this bound holds when a finite-population correction is included in the sample size formula.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (2)", "Equation (14)", "Proposition A.4, part 3"]
    readings:
      - choice: "what z_{(1-alpha)/2} denotes"
        reading: "z_{1-alpha/2}"
        evidence: "the appendix plugs in the sample size of Equation (2), which has z_{1-alpha/2}"
  - label: "Proposition A.4, part 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Regret]
      \label{prop:regret}
      In the symmetric Normal-Normal model with a population size $N$:
          \item The expected value of perfect information is $E[\Pi|\textnormal{PI}] = N\left(\mu + \frac{\sigma}{\sqrt{\pi}}\right)$.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: []
    readings: []
  - label: "Proposition A.4, part 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Regret]
      \label{prop:regret}
      In the symmetric Normal-Normal model with a population size $N$:
          \item The regret of the profit-maximizing design is $O(\sqrt{N})$.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (10)", "Proposition A.4, part 1"]
    readings: []
  - label: "Proposition A.4, part 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Regret]
      \label{prop:regret}
      In the symmetric Normal-Normal model with a population size $N$:
          \item The regret from using a classic hypothesis test is $\Omega(N)$.
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (2)", "Footnote 2, finite population correction", "Proposition A.4, part 1"]
    readings:
      - choice: "what is held fixed in Omega(N)"
        reading: "mu, sigma, s, d, alpha, beta fixed as N grows"
        evidence: "the sample size of Equation (2) does not depend on N, and the proof bounds regret by N times a constant"
  - label: "Corollary A.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{cor}[Maximum relative regret]
      \label{cor:max-regret}
      There is an intermediate value of $\sigma$ for which the profit-maximizing test \& roll achieves the maximum relative regret.
      \end{cor}
    inherits: ["Section 3, symmetric Normal model"]
    depends_on: ["Equation (14)", "Equation (15)"]
    readings:
      - choice: "the sign of mu"
        reading: "any real mu, as the model allows"
        evidence: "no restriction on mu is stated; the claim fails at mu = 0 (finding 7)"
  - label: "Section 4, asymmetric Normal model"
    kind: "assumption"
    source: "own"
    statement: |
      Relaxing the assumptions from the previous section, assume $Y_1 \sim \mathcal{N}(m_1, s_1^2)$ and $Y_2 \sim \mathcal{N}(m_2, s_2^2)$ with priors $m_1 \sim \mathcal{N}(\mu_1, \sigma_1^2)$ and $m_2 \sim \mathcal{N}(\mu_2, \sigma_2^2)$ that represent the information about the treatments available prior to the test.
      Under these priors, the \emph{a priori} expected profit in the test stage is:
      \begin{align}
      E[\Pi_\textnormal{T}] = \mu_1n_1 + \mu_2n_2
      \label{eq:NNasym_exp_profit_test}
      \end{align}
    inherits: ["Section 2, test and roll setup"]
    depends_on: []
    readings: []
  - label: "Equation (18)"
    kind: "result"
    source: "own"
    statement: |
      Decision rule \eqref{eq:decision_rule_post_mean} is still optimal in this case, but does not imply selecting the treatment that performs better in the test anymore; the prior information now also affects the decision. Using the decision rule in \eqref{eq:decision_rule_post_mean}, the \emph{a priori} expected profit in the roll stage is (Proposition \ref{prop:exp-prof}):
      \begin{equation}
      \begin{gathered}
      E[\Pi_{\textnormal{D}}] = (N-n_1-n_2) \left[\mu_1 + e\Phi\left(\frac{e}{v}\right) + v\phi\left(\frac{e}{v}\right)\right]\\
      \textnormal{where } e = (\mu_2 - \mu_1) \textnormal{ and } v =  \sqrt{\frac{\sigma_1^4}{\sigma_1^2+s_1^2/n_1}+\frac{\sigma_2^4}{\sigma_2^2+s_2^2/n_2}} \\
      \end{gathered}
      \label{eq:NNasym_exp_profit_deploy}
      \end{equation}
    inherits: ["Section 4, asymmetric Normal model"]
    depends_on: ["Equation (8)", "Proposition A.1"]
    readings: []
  - label: "Proposition A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Expected roll stage profit]
      \label{prop:exp-prof}
      When the mean profit $y_j$ is distributed $y_j \sim \mathcal{N}(m_j,s_j^2/n_j)$ with prior $m_j \sim \mathcal{N}(\mu_j,\sigma_j^2)$, and when the decision rule picks the arm with the highest posterior mean, the expected profit in the roll stage is:
      \begin{align}
      & E[\Pi_D] = (N-n_1-n_2)\left[\sqrt{\frac{\sigma_1^4}{\sigma_1^2+s_1^2/n_1}+\frac{\sigma_2^4}{\sigma_2^2+s_2^2/n_2}}\phi\left(\frac{\mu_1-\mu_2}{\sqrt{\frac{\sigma_1^4}{\sigma_1^2+s_1^2/n_1}+\frac{\sigma_2^4}{\sigma_2^2+s_2^2/n_2}}}\right)\right.\nonumber\\
      &\left.+(\mu_1-\mu_2)\Phi\left(\frac{\mu_1-\mu_2}{\sqrt{\frac{\sigma_1^4}{\sigma_1^2+s_1^2/n_1}+\frac{\sigma_2^4}{\sigma_2^2+s_2^2/n_2}}}\right)\right]
      \end{align}
      \end{prop}
    inherits: ["Section 4, asymmetric Normal model"]
    depends_on: ["Equation (8)"]
    readings:
      - choice: "what the rule \"highest posterior mean\" is when the priors differ"
        reading: "each arm is compared by its own posterior mean a_j + b_j y_j"
        evidence: "the proof defines a_j and b_j this way"
  - label: "Appendix B, Beta-Binomial model"
    kind: "assumption"
    source: "own"
    statement: |
       Let the profit $y_{ij}$ from customer $i$ exposed to treatment arm $j$ be $v_j$ with probability $p_j$ and $0$ with probability $1-p_j$, and let $y_j=\frac{\sum_{i=1}^{n_j} y_{ij}}{n_j}$ be the average number of conversions with treatment $j$, when $n_j$ is the number of individuals assigned to treatment $j$. We put a $Beta(\alpha,\beta)$ prior distribution on $p_j$ and denote its pdf as $f(\cdot)$.
    inherits: ["Section 2, test and roll setup"]
    depends_on: []
    readings:
      - choice: "whether y_j is the average, as defined, or the count of conversions"
        reading: "the count of conversions"
        evidence: "the sums in Proposition B.1 run y_j from 0 or 1 to n_j with binomial coefficients"
  - label: "Proposition B.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Beta-Binomial expected profit] If profit $y_{ij}$ from customer $i$ exposed to treatment $j$ is $v_j$ with probability $p_j$ and zero otherwise with priors $p_j \sim Beta(\alpha,\beta)$:
      \begin{enumerate}
      \item The expected profit in the test stage is $ (n_1 v_1+n_2 v_2) \frac{\alpha}{\alpha+\beta}$
      \item The expected profit in the roll stage is:
      {\footnotesize
      \begin{align}
          & (N-n_1-n_2)  \sum_{y_2=1}^{n_2} \binom{n_2}{y_2}\frac{\Gamma (y_2+\alpha ) \Gamma (n_2-y_2+\beta )}{B(\alpha ,\beta ) \Gamma (n_2+\alpha +\beta )} \cdot \nonumber \\
          & \left(\sum_{y_1=\tilde{y}_1}^{n_1} \binom{n_1}{y_1}\frac{\Gamma (y_1+\alpha ) \Gamma (n_1-y_1+\beta )}{B(\alpha ,\beta ) \Gamma (n_1+\alpha +\beta )}  v_1 \frac{\alpha+y_1}{\alpha+\beta+n_1} +\sum_{y_1=0}^{\tilde{y}_1-1} \binom{n_1}{y_1}\frac{\Gamma (y_1+\alpha ) \Gamma (n_1-y_1+\beta )}{B(\alpha ,\beta ) \Gamma (n_1+\alpha +\beta )}  v_2 \frac{\alpha+y_2}{\alpha+\beta+n_2}\right)
      \end{align}
      }
      with
      \[\tilde{y}_1 = \alpha\left(\frac{v_2}{v_1}\frac{\alpha+\beta+n_1}{\alpha+\beta+n_2}-1\right)+y_2\left(\frac{v_2}{v_1}\frac{\alpha+\beta+n_1}{\alpha+\beta+n_2}\right)\]
      \end{enumerate}
      \label{prop:exp_profit_bb}
      \end{prop}
    inherits: ["Appendix B, Beta-Binomial model"]
    depends_on: []
    readings: []
  - label: "Section 4.2, pricing tests"
    kind: "result"
    source: "own"
    statement: |
      An example application that fits our framework is as following. Suppose the firm would like to pick between two known prices, $p_1$ and $p_2$, and that demand from customer $i$ presented with price $j$ is $d_{ij}=a-m\cdot p_j+\varepsilon_{ij}$. In this model, demand is linear in price, $a$ is the  willingness to pay for the product, $m$ is the uncertain price sensitivity with a prior distribution $\mathcal{N}(\mu, \sigma^2)$, and $\varepsilon_{ij} \sim \mathcal{N}(0,s^2)$. The profit from a customer $i$ presented with price $j$ will be $y_{ij}=p_j d_{ij}$.
      This model translates directly to a Normal-Normal model with asymmetric priors, when we denote $\mu_j=p_j(a-\mu p_j)$, $\sigma_j=p_j^2 \sigma$ and $s_j=p_j s$. Consequently, the profit and optimal sample size formulas derived for the asymmetric case can be applied directly to pricing experiments, and will recommend different sample sizes depending on the levels of prices being tested. A marketer could further optimize the test prices, $p_1$ and $p_2$. More distant prices help to identify $m$, but increase the opportunity cost of the test.
    inherits: ["Section 4, asymmetric Normal model"]
    depends_on: ["Equation (18)"]
    readings: []
  - label: "Appendix C.1, incumbent/challenger setting"
    kind: "assumption"
    source: "own"
    statement: |
      In an incumbent/challenger test more is known about one treatment than the other. Denote $\sigma_2 = c \sigma_1$ with $c>1$. To analyze this scenario in closed form, we will assume that $\mu_1=\mu_2$ and that $s_1=s_2=s$, although the solution can be found numerically for any set of values. Because the uncertainty is larger for treatment $2$, it is always the case that $n_2^*>n_1^*$ in an incumbent/challenger test. When the population size is small enough, it is too wasteful to experiment with treatment $1$, and the test will only include exposures to treatment $2$. After this test phase, comparison will be made to the prior on treatment $1$ to select which treatment to deploy. This is shown formally in Proposition \ref{prop:incumbent}:
    inherits: ["Section 4, asymmetric Normal model"]
    depends_on: []
    readings: []
  - label: "Proposition C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{prop}[Incumbent/Challenger sample sizes]
      \label{prop:incumbent}
      In an asymmetric test when treatment $1$ is an incumbent and treatment $2$ is a challenger such that $\mu_1=\mu_2$, $s_1=s_2=s$ and $\sigma_2 = c \cdot \sigma_1$ with $c>1$:
      \begin{enumerate}
          \item The optimal sample sizes are:
          \begin{align}
          n_1^* & = \frac{s \left(\sqrt{2 c^2 \left(c^2+1\right) N \sigma_1^2+\left(2 c^4+5 c^2+2\right) s^2}-c s(1+2 c^2)\right)}{2 \left(c^3+c\right) \sigma_1^2} \\
          n_2^* & = \frac{s \left(c \sqrt{2 c^2 \left(c^2+1\right) N \sigma_1^2+\left(2 c^4+5 c^2+2\right) s^2}-\left(c^2+2\right) s\right)}{2 c^2 \left(c^2+1\right) \sigma_1^2}.
      \end{align}
          \item $n_2^*>n_1^*$ for any value of $N$, $s$, $c>1$ and $\sigma$.
          \item $n_2^*>0$, for any value of $N$, $s$, $c>1$ and $\sigma$. $n_1^*>0 \iff N>\frac{\left(2 c^4-c^2-1\right) s^2}{c^2 \sigma_1^2}$
      \end{enumerate}
      \end{prop}
    inherits: ["Appendix C.1, incumbent/challenger setting"]
    depends_on: ["Proposition A.1"]
    readings:
      - choice: "whether item 1 is claimed for every N, although item 3 gives n_1^* <= 0 for small N"
        reading: "for every N, as printed"
        evidence: "item 1 has no condition and items 2 and 3 say 'for any value of N'; the text before the proposition says that for small N the test includes only treatment 2, but gives no formula (finding 8)"
symbols:
  - name: "y_j"
    meaning: "a single profit draw, the vector of test outcomes, or their mean in Section 3; variance s_j^2/n_j in Propositions A.1 and A.2, so the arm mean there; a conversion count in Proposition B.1"
  - name: "s"
    meaning: "response standard deviation; the Bernoulli approximation printed as mu(1-mu) means sqrt(mu(1-mu))"
  - name: "e"
    meaning: "mu_2 - mu_1 in Equation (18); the appendix after Proposition A.1 says mu_1 - mu_2"
  - name: "beta"
    meaning: "type II error in the introduction, power (0.8) in Section 5.1, and a Beta prior parameter in Appendix B"
  - name: "delta"
    meaning: "the decision rule (1 deploys treatment 1); in the hypothesis-test step of the proof of Proposition A.4 it stands for the effect size d"
  - name: "m"
    meaning: "difference m_1 - m_2 in the proof of Corollary A.3; price sensitivity in Section 4.2"
```

## Setting as formalized

- `SampleSize.lean` is real algebra on the closed forms, with real-valued (relaxed) sample sizes,
  as in the paper. `info σ s n = σ⁴ n/(nσ² + s²)` is the prior variance of an arm's posterior mean
  (`σ⁴/(σ² + s²/n)` for `n > 0`, `0` at `n = 0`). `profitSym μ σ s N n₁ n₂ = Nμ + (N − n₁ − n₂)
  √(info n₁ + info n₂)/√(2π)` is the symmetric total profit. `nStar` is Eq. (10), `regret` is
  `N(μ + σ/√π) − profitSym(n, n)`, `nHT` and `nFPC` are Eq. (2) and footnote 2, `relRegret` is the
  display before Corollary A.5, and `incN₁`, `incN₂` are Proposition C.1's formulas.
- `Gaussian.lean` is the probability model of Proposition A.1: `m₁, m₂, ε₁, ε₂` independent,
  `m_j ~ N(μ_j, σ_j²)`, `ε_j ~ N(0, τ_j²)` with `τ_j² = s_j²/n_j`, test means `ȳ_j = m_j + ε_j`,
  posterior means `X_j = μ_j + b_j(ȳ_j − μ_j)`, `b_j = σ_j²/(σ_j² + τ_j²)`. The roll stage
  deploys arm 1 when `X₂ < X₁` (ties to arm 2; a null event). `prop_A1` computes the expectation
  of the deployed arm's mean. `prop_A1_symmetric` is the identity between its closed form and
  `profitSym`.
- `RollStage.lean` packages the model as `TestRollModel` (which exists for all parameters,
  `exists_testRollModel`) and states the results as expectations and probabilities:
  `expected_total_profit` (Eq. (17) plus Eq. (18)), its special case `profitEq` for a common prior
  mean, the "pick the winner" profit, the error rates of Corollary A.3, and the optimality of the
  posterior-mean rule (`postMean_rule_optimal`).
- `Optimality.lean` proves that the first-order conditions are sufficient
  (`profitEq_le_of_tangent`), and from that Proposition C.1 at and below its threshold. It also has
  Corollary A.5 for `μ > 0` and footnote 2's counterexamples. An arm with `n_j = 0` has `info = 0`:
  its posterior mean stays at the prior mean. The link from the closed form to the model
  (`expected_profit_eqMeans`) is proved for `n₁, n₂ > 0` only.
- The proof of `prop_A1` follows the paper's idea in a different order. It writes
  `m_j = X_j + R_j`; the vector `(R₁, R₂, ȳ₁, ȳ₂)` is a linear image of the Gaussian vector
  `(m₁, m₂, ε₁, ε₂)` with zero cross-covariances, so it has independent components
  (`HasGaussianLaw.iIndepFun_of_covariance_eq_zero`). Then `E[δ R₁] = E[(1 − δ) R₂] = 0`, the
  payoff's mean is `E[X₁] + E[(X₂ − X₁)⁺]`, `X₂ − X₁ ~ N(μ₂ − μ₁, v²)`, and
  `E[Z⁺] = v φ(e/v) + e Φ(e/v)` is PaperLib's `smoothedRelu_eq_gaussianPDFReal_add_mul_cdf`.
  The paper instead integrates `Φ` against Gaussian densities with identities (21)–(22); both are
  correct.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eq. (2) | `n_HT = (z_{1−α/2} + z_β)² 2s²/d²` | definition | `nHT` |
| Footnote 2 | `n_FPC` | false for a difference in means (finding 4) | `fpc_size_counterexample`, `fpc_counterexample`, `nFPC_spec` |
| Section 3 | `E\|m₁ − m₂\| = √2 σ/√π` | it is `2σ/√π` (finding 10) | `mean_abs_diff` |
| Eq. (8) | posterior-mean rule | `n_j` missing (finding 9); repaired rule is optimal | `printedPost_counterexample`, `postMean_rule_optimal`, `postMean_eq`, `condExp_postMean` |
| Eq. (7) + (9) | symmetric profit; (9) for any `n₁, n₂` | false for `n₁ ≠ n₂` (finding 1); exact for `n₁ = n₂` | `printed_eq9_counterexample`, `printed_eq9_lt`, `printed_eq9_diag`, `expected_profit_symmetric`, `pickWinner_roll` |
| Eq. (10), Prop. A.2 | `n* = √((N/4)(s/σ)² + ((3/4)(s/σ)²)²) − (3/4)(s/σ)²` maximizes profit | correct; proof gaps closed (finding 13) | `profitSym_le_nStar`, `profitSym_le_avg`, `sq_mul_info_le`, `nStar_foc`, `nStar_pos` |
| After Eq. (10) | `n* ≤ √N s/(2σ)` | correct; sharpened to `6n* < N` | `nStar_le`, `six_nStar_lt` |
| Eq. (12), Cor. A.3 | expected error rate `1/4 − arctan(·)/(2π)` | joint, not conditional (finding 2) | `errorRate_ne_printed`, `errorRate_eq`, `errorRate_equal_arms`, `joint_error_equal_arms`, `errorRate_lt`, `pickWinner_errorRate` |
| Eq. (13), Prop. A.4.1 | `E[Π \| PI] = N(μ + σ/√π)` | correct | `prop_A4_pi` |
| Eq. (14), Prop. A.4.2 | regret formula, `≤ 3s√N/√π` | correct for every `N` (finding 14) | `regret_eq`, `regret_nStar_le` |
| Eq. (16), Prop. A.4.3 | HT regret `≥ Nσ/√π · d²/(4z²σ² + 2d²)`; with FPC | correct; nits | `regret_HT_gt`, `regret_FPC_gt`, `regret_gt` |
| Cor. A.5 | relative regret has an interior maximum | false at `μ = 0` (finding 7); true for `μ > 0` | `corA5_no_max`, `relRegret_zero_bounds`, `corA5_exists_max` |
| Eq. (18), Prop. A.1 | asymmetric roll profit | main text correct; appendix drops `μ₂` (finding 6) | `prop_A1`, `prop_A1_symmetric`, `integral_max_zero_gaussianReal`, `appendix_A1_eq` |
| Prop. B.1 | Beta-Binomial profit | outer sum from `y₂ = 1` (finding 5) | not formalized; exact Python check |
| Prop. C.1 | incumbent/challenger `n₁*`, `n₂*`; `n₂* > n₁*`; `n₁* > 0` threshold | item 1 false below item 3's threshold (finding 8); global maximizer from the threshold on; items 2 and 3 correct | `incumbent_item1_counterexample`, `incumbent_optimal`, `incumbent_corner_optimal`, `expected_profit_eqMeans`, `incumbent_foc`, `incumbent_sub`, `incumbent_lt`, `incumbent_N₂_pos`, `incumbent_N₁_pos_iff` |
| Section 4.2 | pricing test maps to the asymmetric model | the arm means are not independent (finding 3) | `pricing_not_indep` |

## Findings

### 1. Eq. (9) is the profit of "pick the winner", not of rule (8) (moderate)

Section 3 says Proposition A.1 shows that rule (8) yields Eq. (9) for any `n₁, n₂`. Setting
`μ₁ = μ₂`, `σ₁ = σ₂`, `s₁ = s₂` in Proposition A.1 gives the gain
`√(info n₁ + info n₂)/√(2π)`, with `info n = σ⁴/(σ² + s²/n)`. Eq. (9) prints
`√2 σ²/(√π √(2σ² + s²(1/n₁ + 1/n₂)))`. With `a = σ² + s²/n₁` and `b = σ² + s²/n₂` the squares are
`(1/a + 1/b)σ⁴/(2π)` and `4σ⁴/(2π(a + b))`, which agree only when `a = b` (AM–HM). For
`σ = s = 1`, `n₁ = 1`, `n₂ = 3`: `2π × gain² = 5/4` against `6/5` printed
(`rollGainPrinted_counterexample`, and the exact Python check). `expected_profit_symmetric` proves
that rule (8) earns the corrected value, `printed_eq9_lt` that Eq. (9) is strictly below it for
`n₁ ≠ n₂`, and `pickWinner_roll` that Eq. (9) is the gain of deploying
the arm with the higher test mean (`Cov(m₁ − m₂, ȳ₁ − ȳ₂)/sd(ȳ₁ − ȳ₂) · φ(0)`), which the paper's
rule matches only when `n₁ = n₂` (the paragraph after Eq. (8) says so). A seeded simulation
confirms both values (`test_eq9_is_pick_the_winner`).

Consequence: the optimization of Section 3 is unaffected, because the optimum has `n₁ = n₂`
(finding 13) and Eq. (9) is exact there (`printed_eq9_diag`). A reader who uses Eq. (9) to
value an unbalanced symmetric test underestimates its profit and the advantage of rule (8) over
"pick the winner".

### 2. Corollary A.3 and Eq. (12) give a joint probability, not an error rate (moderate)

Eq. (12) and Corollary A.3 label `1/4 − arctan((√2σ/s)√(n₁n₂/(n₁ + n₂)))/(2π)` as
`E[Pr(δ = 1 | m₁ < m₂)]`. The proof integrates `Pr(ȳ₁ − ȳ₂ > 0 | m)` against the full
`N(0, 2σ²)` density over `m < 0` without dividing by `Pr(m < 0) = 1/2`, which is
`Pr(δ = 1, m₁ < m₂)`. At `n = 0` the formula gives `1/4`, not the coin-flip `1/2`. The
conditional error rate, and the overall probability of deploying the worse arm, is
`1/2 − arctan(·)/π` when `n₁ = n₂`. The website example's "10.0%" and the error column of Table 1 (3.6%, 4.2%,
10.0%) use the doubled value (Python check reproduces all three), so the text's numbers are right
and the formula's label is wrong; a reader who evaluates Eq. (12) gets half the error rate. The
proof also swaps `m₁ > m₂` and `m₁ < m₂` between its displays, and its first step uses
"pick the winner", which is rule (8) only for `n₁ = n₂` (see finding 1).

For `n₁ ≠ n₂` the argument of the printed formula is wrong too. Under rule (8) the conditional
error rate is `1/2 − arcsin(v/(√2σ))/π` with `v² = info n₁ + info n₂`, which is strictly below
twice the printed value (`errorRate_lt`); twice the printed value is the error rate of "pick the
winner" (`pickWinner_errorRate`). At `σ = s = 1`, `n = (1, 3)` the two are 0.2098 and 0.2180.

Proved in Lean from PaperLib's quadrant probability of a Gaussian vector: `errorRate_eq` (any
`n₁, n₂`), `errorRate_equal_arms`, `joint_error_equal_arms`, and `errorRate_ne_printed`. Quadrature
and simulation agree (`test_cor_A3_is_joint_not_conditional`, `test_error_rate_unequal_arms`).

### 3. The pricing model has perfectly correlated priors (moderate)

Section 4.2 sets `y_ij = p_j(a − m p_j + ε_ij)` with one uncertain slope `m ~ N(μ, σ²)` and says
this "translates directly" to the asymmetric Normal-Normal model with `μ_j = p_j(a − μ p_j)`,
`σ_j = p_j² σ`, `s_j = p_j s`. The marginals match, but the arm means `m_j = p_j a − p_j² m` are
both affine in the same `m`, so `Corr(m₁, m₂) = 1`; the asymmetric model of Section 4 assumes
independent priors. With one parameter, the test on either price informs the other, the
posterior-mean rule differs, and Proposition A.1's `v` is wrong. Lean proves that the two arm means
are not independent for any nonzero prices (`pricing_not_indep`, from
`Cov(m₁, m₂) = p₁² p₂² σ² ≠ 0`); the perfect correlation and the consequences for the rule and for
`v` are by hand.

### 4. Footnote 2's correction does not apply to a difference in means (moderate)

`n_FPC` solves `z² · (2s²/n) · (N − 2n)/(N − 1) = d²` (`nFPC_spec`): it takes the variance of
`ȳ₁ − ȳ₂` to be `2s²/n` shrunk by a finite population factor. That factor is right for the mean of
one simple random sample of `2n` units. For two disjoint samples from the same population the
negative covariance `−S²/N` between the two sample means cancels it: with `S²` the variance with
divisor `N − 1` and a constant treatment effect, `Var(ȳ₁ − ȳ₂) = 2S²/n` exactly. (In general it is
`S₁²/n + S₂²/n − S_τ²/N`.) And under the paper's own model, where outcomes are independent draws
from `N(m_j, s²)`, there is no finite population and the variance is `2s²/n`.

Counterexample: the population `{0, 0, 1, 1}`, one unit per arm, no effect. Over the 12 ordered
pairs the difference has variance `2/3`. The corrected formula gives `1/3` when `s²` has divisor
`N` (the convention that goes with the factor `(N − 2n)/(N − 1)`) and `4/9` with divisor `N − 1`
(`fpc_counterexample`). With either value of `s²`, some `z` makes `n_FPC = 1` at `d = 1` while
`z² Var ≠ d²` (`fpc_size_counterexample`). The identity `Var = 2S²/n` is checked by enumeration for
that population and for a population of six with `n = 1, 2, 3` (`test_fpc_variance_general_n`); the
general formula is by hand (it is Neyman's), not proved here.

Consequence: a test with `n_FPC` units per arm does not have the stated power of 0.80. With
variance `2s²/n` the power is about 0.67 at the website example's 13,487 and about 0.14 at the
display example's 452,673 (`test_fpc_power`). The "FPC" rows of Tables 1 to 3 report profits and
error rates for that `n`, so they are not wrong as statements about that `n`, but the `n` is not
the size a hypothesis test with a finite population needs. `regret_FPC_gt` remains true as a
statement about `n_FPC`.

### 5. Proposition B.1's outer sum starts at `y₂ = 1` (minor)

The printed roll-stage profit sums over `y₂ = 1, …, n₂`, omitting `y₂ = 0` (the proof's first
display also starts both sums at 1). Exact enumeration with integer `α, β` (`Fraction`
arithmetic, `test_prop_B1_outer_sum_must_start_at_zero`) matches the true roll profit, computed
directly from Beta moments, when the sum starts at 0, and falls short when it starts at 1.
The lower limit `ỹ₁` of the inner sum should also be `⌈ỹ₁⌉`. The test-stage profit is correct. Not
formalized.

### 6. The appendix statement of Proposition A.1 drops `μ₂` (minor)

The appendix states `E[Π_D] = (N − n₁ − n₂)[v φ((μ₁ − μ₂)/v) + (μ₁ − μ₂) Φ((μ₁ − μ₂)/v)]`. Its
proof's "using symmetry" step adds `μ₁ Φ(z)` and `μ₂ (1 − Φ(z))` but keeps only `(μ₁ − μ₂) Φ(z)`.
The correct value is `μ₂` plus the printed bracket, which is the main text's Eq. (18):
`appendix_A1_eq` proves `appendixA1 = rollValue − μ₂`, and `prop_A1` proves Eq. (18). The appendix
then says "in the text we set `e = μ₁ − μ₂`", while Eq. (18) defines `e = μ₂ − μ₁`; Eq. (18) is
right with its own definition.

### 7. Corollary A.5 fails at `μ = 0` (minor)

The corollary claims that the relative regret `regret/E[Π | PI]` tends to 0 as `σ → 0` and as
`σ → ∞`, so it has an interior maximum. As `σ → 0`, `E[Π | PI] = N(μ + σ/√π) → Nμ`, which is 0
when `μ = 0`. Then the relative regret is `1 − (N − 2n*)σ/(N√(σ² + s²/n*))`, which lies in
`[1 − σ√N/s, 1)` (`relRegret_zero_bounds`), tends to 1, and is never attained, so no `σ`
maximizes it (`corA5_no_max`). For `μ < 0` the denominator vanishes at `σ = −μ√π` and the ratio is
unbounded as `σ` decreases to that value, so there is no maximizer either (by hand, and
numerically; not in Lean).

The corollary holds for `μ > 0`, as in the paper's applications: `corA5_exists_max` proves that some
`σ₀ > 0` maximizes the relative regret. The proof bounds it by `σ/(√π μ)` and by `3s/(√N σ)`, so it
is small at both ends, and uses compactness in between.

### 8. Proposition C.1, item 1 fails below item 3's threshold (minor)

Item 1 says "the optimal sample sizes are" the printed `n₁*`, `n₂*`, with no condition on `N`.
Item 3 gives `n₁* > 0` only for `N > (2c⁴ − c² − 1)s²/(c²σ₁²)`. Below that, `n₁*` is negative: at
`c = 2`, `s = σ₁ = 1`, the threshold is 6.75, and at `N = 4` the printed values are
`n₁* = −0.169`, `n₂* = 0.581`. At `N = 1/10` the printed `n₂* = 0.231` exceeds the population
(`incumbent_item1_counterexample`). The optimum then is `n₁ = 0` and
`n₂ = s(√(8c²σ₁²N + 9s²) − 3s)/(4c²σ₁²)` (`incumbent_corner_optimal`), which is 0.544 at `N = 4`.
The text before the proposition says that a small population calls for testing only treatment 2,
but gives no formula.

At or above the threshold item 1 is right: `incumbent_optimal` proves that the printed sizes are
feasible and maximize expected profit over all `n₁, n₂ ≥ 0` with `n₁ + n₂ ≤ N`. The paper only
solves the first-order conditions. The Lean proof uses the tangent-line bound for the concave
`info` and `t²(3T − 2t) ≤ T³`.

### 9. Eq. (8) omits `n_j` (minor)

The printed rule compares `(1/σ² + n_j/s²)⁻¹(μ/σ² + ȳ_j/s²)`, with `ȳ_j` "the average response". The
posterior mean has `n_j ȳ_j/s²`. The slip is harmless when `n₁ = n₂` and the arms have the same
prior (both rules then pick the larger `ȳ_j`). Otherwise the printed rule can choose the worse arm:
at `σ = s = μ = 1`, `n = (1, 3)`, `ȳ₁ = ȳ₂ = 2`, the posterior means are `3/2` and `7/4`, but the
printed quantities are `3/2` and `3/4` (`printedPost_counterexample`). The appendix's `a_j`, `b_j`
are right. The corrected formula is `postMean_eq`; `condExp_postMean` proves that it is the
conditional expectation of `m_j` given `ȳ_j`, and `postMean_rule_optimal` that deploying the arm
with the larger posterior mean earns at least as much as any other rule based on `(ȳ₁, ȳ₂)`.

### 10. The mean of `|m₁ − m₂|` (minor)

Section 3 says `|m₁ − m₂|` is half-normal with mean `(√2/√π)σ`. Since `m₁ − m₂ ~ N(0, 2σ²)`, the
mean is `√(2/π) · √2 σ = 2σ/√π` (`mean_abs_diff`), consistent with
`E[max(m₁, m₂)] = μ + σ/√π`. Section 5.1 reports `E|m₁ − m₂| = 0.023`; at `σ = 0.03` the correct
value is 0.034. Someone who elicits `σ` from an expected difference with the printed formula
overstates it by `√2`. (Section 5.1's "25.1%-tile" uses the correct scale `√2 σ`.)

### 11. `s = μ(1 − μ)` for the Bernoulli approximation (minor)

The end of Section 3 recommends "the standard approximation `s = μ(1 − μ)`", and Appendix E.1
repeats it. That is the variance; the standard deviation is `√(μ(1 − μ))`, which Section 5.1 and
Appendix B use. In the website example the printed version gives `n* = 1,108` instead of 2,284.
Appendix E.1 adds that `s` can be "conservatively set at 0.25", but 0.25 is the maximum of `s²`;
the maximum of `s` is 0.5. At `N = 100,000`, `σ = 0.03`, `s = 0.25` gives `n* = 1,267` and
`s = 0.5` gives 2,435 (`test_bernoulli_s`), so 0.25 understates the sample size.

### 12. Application numbers (minor)

Computed from the paper's rounded inputs (`test_display_numbers`, `test_catalog_share`):

- Section 5.2: "if we cut the prior variance `σ` in half and increase the population to
  `N = 10,000,000`", `n*` is said to be 234,361. With `s = 103.77`, `σ = 2.2`, Eq. (10) gives
  72,929 at `N = 10⁷`; 234,178 is the value at `N = 10⁸`.
- Section 5.3: "23.2% of catalog campaigns are expected to decrease profit" is
  `Φ((0.80 − 10.67)/13.48)`, which uses the treated arm's prior s.d. for the lift. With the stated
  independent priors the s.d. of the lift is `√(13.48² + 20.97²) = 24.93`, and the share is 34.6%.

### 13. Proposition A.2: equal arms and global optimality (remark)

The proof begins "Because the priors are symmetric, the optimal sample sizes will be equal" and
then solves the first-order condition on the diagonal. Symmetry alone does not give either
step. Both hold:

- `info` is midpoint concave (`info_add_le`: `2 info((n₁ + n₂)/2) − info n₁ − info n₂ =
  s²σ⁶(n₁ − n₂)²/(2AB M)` with positive denominators), so replacing `(n₁, n₂)` by their average
  never lowers profit (`profitSym_le_avg`).
- On the diagonal, at the root `k = n*` of `4k²σ² + 6ks² = Ns²`,
  `s²[(N − 2k)² k (nσ² + s²) − (N − 2n)² n (kσ² + s²)] = 4(k − n)²(kσ² + s²)(4k²σ² + 4ks² − ns²)`,
  and the last factor is positive for `2n ≤ N` (`sq_mul_info_le`).

So `profitSym(n₁, n₂) ≤ profitSym(n*, n*)` for all `n₁, n₂ ≥ 0` with `n₁ + n₂ ≤ N`
(`profitSym_le_nStar`). The paper's FOC display (proof of A.2) is correct.

### 14. Eq. (14)'s explicit bound needs no condition on `N` (remark)

The proof bounds the first addend of the regret by `2s√N/√π` using `2n*σ²/s² > (σ/s)√N/2`, which
holds iff `N > 4s²/σ²`; Eq. (14) states `≤ 3s√N/√π` without that condition. (Proposition A.4,
part 2 states only `O(√N)` as `N` grows, which the printed proof does establish.)
For `N ≤ 4s²/σ²`, the regret is at most the no-test regret `Nσ/√π` (Proposition A.2), and
`Nσ ≤ 2s√N ≤ 3s√N`. `regret_nStar_le` proves the bound for every `N > 0`.

### 15. Nits

- Eq. (16) and display (51) write `z_{(1−α)/2}` for `z_{1−α/2}`; Eq. (16) has an unbalanced
  parenthesis; display (51) writes `δ` for `d`.
- The FPC chain's last step is `≥`, not `>`, at `N = 2` (`N/2 ≤ N − 1`).
- Eq. (2) uses `z_β` with `β` the type II error ("probability `1 − β`"); Section 5.1 sets
  "`β = 0.8`", the power. The numbers use `z_{0.8} = 0.84`.
- Eq. (1) rejects when `ȳ₁ − ȳ₂` is above the two-sided critical value `z_{1−α/2}`, a one-sided
  rejection region.
- Appendix B defines `y_j` as the average of the `y_ij`, but Proposition B.1 uses it as the count of
  conversions, and the proof of its item 1 writes `n_j` for `n₁`.
- Section 4.1 says that when `σ₁ < σ₂` the optimal sample is larger for the challenger. Proposition
  C.1 proves this with `μ₁ = μ₂` and `s₁ = s₂`, which Section 4.1 does not mention, and it fails
  without them: at `N = 1000`, `σ = (1, 1.5)`, a grid search over integers up to 120 gives
  `(39, 13)` for `s = (10, 1)` with equal means, and `(22, 5)` for `s = (1, 1)`, `μ₂ − μ₁ = −2`
  (`test_section_4_1_challenger_not_always_larger`; numerical, not proved).
- Table 3's caption gives the treated arm `s₁ = 87.69`; the text's sizes (588 control, 1,884
  treated) fit 87.69 as the control arm's s.d., as in Appendix E. The table also has 15,999 where
  the text has 15,996, and 3,476 thousand where the text has $3,463,250.
- Suspected only: Table 3's expected sales are 1.2 to 1.6% below Eq. (18) at the stated inputs. They
  may come from simulation or unrounded inputs; I did not establish an error.
- Section 5.1 says the sample size "grows linearly with the response noise `s`" (Figure 4b), while
  the introduction says sub-linearly; `n*` is increasing in `s` and bounded by `N/6`.

## Checked and correct (not formalized)

- The website example (Section 5.1, Table 1): `n* = 2,284`, 3,106 test and 66,430 roll
  conversions, `n_HT = 18,468`, `n_FPC = 13,487` (the arithmetic of the printed
  formula only; the formula is wrong, finding 4), error rates 3.6%, 4.2%, 10.0% (with the doubled
  formula of finding 2), and `d` at the 25.1% quantile of `|m₁ − m₂|` (Python).
- Identities (21) and (22) (Gaussian integrals of `Φ`); the arctan identity in the proof of
  Corollary A.3 (checked by quadrature).
- The relative-regret closed form in the proof of Corollary A.5 agrees with `regret/E[Π | PI]`
  numerically.

## Not formalized

- Proposition B.1 (Beta-Binomial; exact Python enumeration).
- Corollary A.5 for `μ < 0` (the failure is by hand and numerical).
- Footnote 2's general variance formula (only the counterexamples are in Lean).
- Section 4.2's correct model with one shared `m`: its optimal rule and profit.
- Section 4.1's unconditional claim about the challenger (a nit above; numerical counterexamples).
- Integer sample sizes: the paper and the formalization optimize over real `n`.
- The Thompson-sampling comparison (Appendix D; cited `O(√N)` regret of Agrawal and Goyal 2013),
  the empirical applications (Section 5, Appendix E), and the `K > 2` simulations.
## Assumption ledger

Hypotheses in the Lean that the paper does not state.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All closed-form results | real `n₁, n₂`, not integers | the optimum is a root of a first-order condition | the paper's own relaxation (outline readings) |
| All closed-form results | `σ, s, N > 0` (some need less) | standard deviations and a population size | implied by the setting |
| Eq. (9), Corollary A.3, Eq. (12), Eq. (18) | `n₁, n₂ > 0` (`τ_j > 0` in `prop_A1`) | the test error has variance `s²/n_j` | implied by the setting |
| Eq. (9), Proposition C.1 | link from `profitSym`, `profitEq` to the model proved for `n₁, n₂ > 0`; at `n_j = 0` the closed form has `info = 0` | the optimum is taken over `n_j ≥ 0` | a convention: an untested arm keeps its prior mean |
| Eq. (8) optimality | rules are measurable functions of `(ȳ₁, ȳ₂)` with values in `[0, 1]` | the expectation must exist | regularity; includes randomized rules |
| Eq. (8), `condExp_postMean` | `m`, `ε` measurable | Mathlib's `condExp` is taken with respect to the sigma-algebra of `m + ε` | regularity |
| Corollary A.5 (`corA5_exists_max`) | `μ > 0` | false at `μ = 0` | omitted by the paper (finding 7) |
| Proposition C.1 (`incumbent_optimal`) | `N ≥ (2c⁴ − c² − 1)s²/(c²σ₁²)` | false below it | omitted by the paper's item 1 (finding 8) |
| Proposition A.4, part 3 with FPC | `N ≥ 2` | the denominator of `n_FPC` and the last step of the chain | implied by the setting (two arms) |
| Footnote 2 counterexamples | constant effect of 0, population of four | an explicit instance | a counterexample, not a restriction |
| Section 4.2 | `p₁, p₂ ≠ 0`, `σ > 0` | with a zero price the arm mean is constant | implied by the setting |

## Upstream search

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-21-feit-berman-fixes.txt` (this pass) and
the reviewer's `2026-12-21-feit-berman-rederive.txt` and `-rederive2.txt`.

- **Bivariate Gaussian orthant probability** (Corollary A.3): present.
  `measureReal_multivariateGaussian_inner_nonpos_and_inner_nonpos`
  (`PaperLib/Probability/Distributions/BivariateGaussianOrthant.lean`), used here in
  `quadrant_real`. cslib-frontier also has
  Sheppard's formula (`CslibFrontier/Foundations/Probability/Gaussian/Sheppard.lean`).
- **`E[max(Z, 0)]` for a Gaussian** (Proposition A.1): present.
  `smoothedRelu_eq_gaussianPDFReal_add_mul_cdf` (`PaperLib/Probability/Gaussian/SmoothedRelu.lean`),
  used. The same identity is in another form in
  `PaperLib/Statistics/Bayesian/ExpectedImprovement.lean`
  (`expectedImprovement_eq_integral_of_pos`).
- **Independence of uncorrelated jointly Gaussian variables**: present in Mathlib
  (`HasGaussianLaw.iIndepFun_of_covariance_eq_zero`,
  `HasGaussianLaw.indepFun_of_covariance_eq_zero`), used.
- **Conjugate Normal posterior mean** (Eq. (8)): present for coordinatewise models with nonzero noise
  variance, `ProbabilityTheory.condExp_add_diagonal_gaussian`
  (`PaperLib/Statistics/Bayesian/DiagonalGaussianPosterior.lean`). I found it after proving the
  scalar version `condExp_postMean`, which also allows zero noise. The scalar case with nonzero noise
  would follow from it with a one-point index type, by projecting the conditional expectation to a
  coordinate; that derivation is not done. Optimality of the rule (`postMean_rule_optimal`) was not
  searched for.
- **Variance of a difference in means under complete randomization** (footnote 2): partial.
  `variance_diffInMeans_uniformSubsetMeasure` (`PaperLib/Statistics/Causal/FinitePopulation.lean`,
  in the version searched; no longer in PaperLib v4.37.0) is Neyman's formula when the two arms split the whole population (`n₁ + n₂ = N`). Footnote 2 has
  `n₁ + n₂ < N`. The Lean here computes one instance directly.
- **Beta-Binomial distribution** (Proposition B.1): present
  (`TauCeti/Probability/Distributions/BetaBinomial/Basic.lean`). Proposition B.1 is not formalized
  because it was not attempted, not for lack of a tool.

## Statement grades

The step-9 back-translation reviewer (fresh context, Lean only) graded the 33 aliases that existed
before the review fixes. Entries for aliases added or retargeted since (Footnote 2, Section 3's mean
absolute difference, Equations (8), (9), and (12), Corollary A.3, `cor_A5_repair`, Section 4.2, and
`prop_C1_counterexample`, `prop_C1_repair`, `prop_C1_corner`, `prop_C1_objective`) and the changed
grade of `prop_C1_foc` were written by the agent that wrote that Lean. A second reader then graded them
from the Lean and agreed (`~/data/experiment-lib/logs/jrn-714/batch-2/new-statement-grades.md`).

```yaml
- alias: eq_2
  label: "Equation (2)"
  grade: matched
  back_translation: |
    Definition: for real z, s, d, n_HT = z^2 (2 s^2 / d^2), with z standing for z_{1-alpha/2} +
    z_beta.
- alias: footnote_2_size
  label: "Footnote 2, finite population correction"
  grade: counterexample
  back_translation: |
    Let s be real with s^2 = 1/4 or s^2 = 1/3. Then there is z > 0 with n_FPC(z,s,1,4) = 1 and
    z^2 V != 1, where n_FPC(z,s,d,N) = 2 N z^2 s^2/((N-1) d^2 + 4 s^2 z^2), and V is the
    variance of y_i - y_j over the 12 equally likely ordered pairs of distinct units of the
    population y = (0,0,1,1).
- alias: footnote_2_variance
  label: "Footnote 2, finite population correction"
  grade: counterexample
  back_translation: |
    For the population (0,0,1,1): the variance with divisor 4 is 1/4; the variance of y_i - y_j
    over the 12 equally likely ordered pairs of distinct units is 2/3; 2 (1/4)(4 - 2)/(4 - 1) =
    1/3; and 2 (4/3)(1/4)(4 - 2)/(4 - 1) = 4/9.
- alias: footnote_2_spec
  label: "Footnote 2, finite population correction"
  grade: side result
  back_translation: |
    For z, s, d > 0 and N > 1, with n = 2 N z^2 s^2/((N-1) d^2 + 4 s^2 z^2): z^2 (2 s^2/n)(N -
    2n)/(N - 1) = d^2.
- alias: sec_3_mean_abs_diff
  label: "Section 3, mean absolute difference"
  grade: repair
  back_translation: |
    Let m1, m2 be independent N(mu, sigma^2), sigma > 0. Then E|m1 - m2| = 2 sigma/sqrt(pi), and
    (sqrt2/sqrt(pi)) sigma < E|m1 - m2|.
- alias: eq_8_counterexample
  label: "Equation (8)"
  grade: counterexample
  back_translation: |
    At mu = sigma = s = 1 with test means 2 and 2: the posterior mean mu + b_j (2 - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j), is smaller for n = 1 than for n = 3, but the printed quantity
    (1/sigma^2 + n/s^2)^{-1} (mu/sigma^2 + 2/s^2) is larger for n = 1 than for n = 3.
- alias: eq_8_repair
  label: "Equation (8)"
  grade: repair
  back_translation: |
    Let m1, m2, e1, e2 be independent, m_j ~ N(mu_j, sigma_j^2) with sigma_j > 0, e_j ~ N(0,
    tau_j^2), ybar_j = m_j + e_j, X_j = mu_j + sigma_j^2/(sigma_j^2 + tau_j^2) (ybar_j - mu_j).
    For every measurable g : R^2 -> [0,1], E[g(ybar_1, ybar_2) m1 + (1 - g(ybar_1, ybar_2)) m2]
    <= E[m1 if X2 < X1, else m2].
- alias: eq_8_formula
  label: "Equation (8)"
  grade: side result
  back_translation: |
    For real mu, y and sigma, s, n > 0: mu + sigma^2/(sigma^2 + s^2/n) (y - mu) = (1/sigma^2 +
    n/s^2)^{-1} (mu/sigma^2 + n y/s^2).
- alias: eq_8_condExp
  label: "Equation (8)"
  grade: side result
  back_translation: |
    Let m ~ N(mu, sigma^2) and e ~ N(0, tau^2) be independent measurable variables, sigma > 0.
    Then E[m | m + e] = mu + sigma^2/(sigma^2 + tau^2) (m + e - mu) almost surely.
- alias: eq_9_counterexample
  label: "Equation (9)"
  grade: counterexample
  back_translation: |
    There is a probability space with independent m1, m2 ~ N(0,1), e1 ~ N(0,1), e2 ~ N(0,1/3) on
    which, with ybar_j = m_j + e_j and X_j the posterior mean of m_j given ybar_j (n1 = 1, n2 =
    3, sigma = s = 1, mu = 0), E[m1 if X2 < X1, else m2] != 0 + G(1,3), where G(n1,n2) = sqrt2
    sigma^2/(sqrt(pi) sqrt(2 sigma^2 + s^2 (n1+n2)/(n1 n2))), the printed gain.
- alias: eq_9_lt
  label: "Equation (9)"
  grade: counterexample
  back_translation: |
    Let sigma, s, n1, n2 > 0, n1 != n2, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then mu + G(n1,n2) < E[m1 if X2 < X1, else m2], where G(n1,n2)
    = sqrt2 sigma^2/(sqrt(pi) sqrt(2 sigma^2 + s^2 (n1+n2)/(n1 n2))), the printed gain.
- alias: eq_9_diag
  label: "Equation (9)"
  grade: side result
  back_translation: |
    Let sigma, s, n > 0 and n1 = n2 = n; suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then E[m1 if X2 < X1, else m2] = mu + G(n,n), where G(n1,n2) =
    sqrt2 sigma^2/(sqrt(pi) sqrt(2 sigma^2 + s^2 (n1+n2)/(n1 n2))), the printed gain.
- alias: eq_9_repair
  label: "Equation (9)"
  grade: repair
  back_translation: |
    Let sigma, s, n1, n2 > 0 and N real; suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then E[n1 m1 + n2 m2 + (N - n1 - n2)(m1 if X2 < X1, else m2)] =
    profitSym(n1,n2), where profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) +
    info(n2))/sqrt(2 pi), info(n) = sigma^4 n/(n sigma^2 + s^2).
- alias: eq_9_pick_winner
  label: "Equation (9)"
  grade: side result
  back_translation: |
    Let sigma, s, n1, n2 > 0 and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu, sigma^2),
    e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j. Then E[m1 if ybar_2 < ybar_1, else m2] = mu +
    G(n1,n2), where G(n1,n2) = sqrt2 sigma^2/(sqrt(pi) sqrt(2 sigma^2 + s^2 (n1+n2)/(n1 n2))),
    the printed gain.
- alias: prop_A2
  label: "Proposition A.2"
  grade: matched
  back_translation: |
    For all real mu, all sigma, s, N > 0 and all real n1, n2 >= 0 with n1 + n2 <= N:
    profitSym(n1,n2) <= profitSym(n*,n*), where profitSym(n1,n2) = N mu + (N - n1 - n2)
    sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4. Maximality only;
    uniqueness is not stated.
- alias: prop_A2_equal_arms
  label: "Proposition A.2"
  grade: side result
  back_translation: |
    For all real mu, sigma, N, all s > 0 and n1, n2 >= 0 with n1 + n2 <= N: profitSym(n1,n2) <=
    profitSym((n1+n2)/2, (n1+n2)/2), where profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1)
    + info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2).
- alias: prop_A2_foc
  label: "Proposition A.2"
  grade: side result
  back_translation: |
    For all sigma != 0, N >= 0 and real s: 4 n*^2 sigma^2 + 6 n* s^2 = N s^2, where n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4.
- alias: eq_10
  label: "Equation (10)"
  grade: matched
  back_translation: |
    For all real mu, all sigma, s, N > 0 and all real n1, n2 >= 0 with n1 + n2 <= N:
    profitSym(n1,n2) <= profitSym(n*,n*), where profitSym(n1,n2) = N mu + (N - n1 - n2)
    sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4. Maximality only;
    uniqueness is not stated.
- alias: eq_10_pos
  label: "Equation (10)"
  grade: side result
  back_translation: |
    For all sigma != 0, s != 0, N > 0: n* > 0, where n* = sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2
    / 4)^2) - 3 (s/sigma)^2 / 4.
- alias: sec_3_nstar_le
  label: "Section 3, bound after Equation (10)"
  grade: matched
  back_translation: |
    For sigma > 0, s >= 0, N >= 0: n* <= sqrt(N) s / (2 sigma), where n* = sqrt((N/4)(s/sigma)^2
    + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4. An upper bound only.
- alias: sec_3_nstar_sixth
  label: "Section 3, bound after Equation (10)"
  grade: matched
  back_translation: |
    For sigma != 0, s != 0, N > 0: 6 n* < N, where n* = sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 /
    4)^2) - 3 (s/sigma)^2 / 4.
- alias: prop_A4_1
  label: "Proposition A.4, part 1"
  grade: matched
  back_translation: |
    Let m1, m2 be independent N(mu, sigma^2) variables, sigma > 0. Then E[max(m1,m2)] = mu +
    sigma/sqrt(pi).
- alias: eq_13
  label: "Equation (13)"
  grade: matched
  back_translation: |
    Let m1, m2 be independent N(mu, sigma^2) variables, sigma > 0. Then E[max(m1,m2)] = mu +
    sigma/sqrt(pi). The factor N of the paper's display does not appear.
- alias: eq_14_formula
  label: "Equation (14)"
  grade: matched
  back_translation: |
    For real mu, N and sigma, s, n > 0, with q = sqrt(sigma^2 + s^2/n): regret(n) = (N
    sigma/sqrt(pi)) (1 - sigma/q) + 2 n sigma^2 / (sqrt(pi) q), where regret(n) = N (mu +
    sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) +
    info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2).
- alias: eq_14_bound
  label: "Equation (14)"
  grade: matched
  back_translation: |
    For all real mu and all sigma, s, N > 0: regret(n*) <= 3 s sqrt(N) / sqrt(pi), where
    regret(n) = N (mu + sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 -
    n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4.
- alias: prop_A4_2
  label: "Proposition A.4, part 2"
  grade: matched
  back_translation: |
    For all real mu and all sigma, s, N > 0: regret(n*) <= 3 s sqrt(N) / sqrt(pi), where
    regret(n) = N (mu + sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 -
    n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4.
- alias: prop_A4_3
  label: "Proposition A.4, part 3"
  grade: matched
  back_translation: |
    For real mu, sigma, s, N > 0 and 0 < n <= nbar: (N sigma/sqrt(pi)) s^2/(2 (nbar sigma^2 +
    s^2)) < regret(n), where regret(n) = N (mu + sigma/sqrt(pi)) - profitSym(n,n),
    profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) =
    sigma^4 n / (n sigma^2 + s^2). Both arms have n units.
- alias: prop_A4_3_HT
  label: "Proposition A.4, part 3"
  grade: matched
  back_translation: |
    For all real mu and all sigma, s, N, z, d > 0: (N sigma/sqrt(pi)) d^2/(4 z^2 sigma^2 + 2
    d^2) < regret(2 z^2 s^2/d^2), where regret(n) = N (mu + sigma/sqrt(pi)) - profitSym(n,n),
    profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) =
    sigma^4 n / (n sigma^2 + s^2). The design need not satisfy 2n <= N.
- alias: prop_A4_3_FPC
  label: "Proposition A.4, part 3"
  grade: matched
  back_translation: |
    For real mu, sigma, s, z, d > 0 and N >= 2, with n = 2 N z^2 s^2 / ((N-1) d^2 + 4 s^2 z^2):
    (N sigma/sqrt(pi)) / (2 (4 z^2 sigma^2/d^2 + 1)) < regret(n), where regret(n) = N (mu +
    sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) +
    info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2).
- alias: eq_16
  label: "Equation (16)"
  grade: matched
  back_translation: |
    For all real mu and all sigma, s, N, z, d > 0: (N sigma/sqrt(pi)) d^2/(4 z^2 sigma^2 + 2
    d^2) < regret(2 z^2 s^2/d^2), where regret(n) = N (mu + sigma/sqrt(pi)) - profitSym(n,n),
    profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi), info(n) =
    sigma^4 n / (n sigma^2 + s^2). The design need not satisfy 2n <= N.
- alias: cor_A5_counterexample
  label: "Corollary A.5"
  grade: counterexample
  back_translation: |
    For all s, N > 0, at mu = 0, there is no sigma0 > 0 with relRegret(0,sigma) <=
    relRegret(0,sigma0) for every sigma > 0, where relRegret(mu,sigma) = regret(n*) / (N (mu +
    sigma/sqrt(pi))), with n* depending on sigma; regret(n) = N (mu + sigma/sqrt(pi)) -
    profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) + info(n2)) / sqrt(2
    pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* = sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2 /
    4)^2) - 3 (s/sigma)^2 / 4.
- alias: cor_A5_repair
  label: "Corollary A.5"
  grade: repair
  back_translation: |
    For mu, s, N > 0 there is sigma0 > 0 with relRegret(mu,sigma) <= relRegret(mu,sigma0) for
    every sigma > 0, where relRegret(mu,sigma) = regret(n*)/(N (mu + sigma/sqrt(pi))), regret(n)
    = N (mu + sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 - n2)
    sqrt(info(n1) + info(n2))/sqrt(2 pi), info(n) = sigma^4 n/(n sigma^2 + s^2), and n* =
    sqrt((N/4)(s/sigma)^2 + (3 (s/sigma)^2/4)^2) - 3 (s/sigma)^2/4.
- alias: cor_A5_bounds
  label: "Corollary A.5"
  grade: side result
  back_translation: |
    For all sigma, s, N > 0: 1 - sigma sqrt(N)/s <= relRegret(0,sigma) < 1, where
    relRegret(0,sigma) = regret(n*)/(N sigma/sqrt(pi)) at mu = 0; regret(n) = N (mu +
    sigma/sqrt(pi)) - profitSym(n,n), profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) +
    info(n2)) / sqrt(2 pi), info(n) = sigma^4 n / (n sigma^2 + s^2); n* = sqrt((N/4)(s/sigma)^2
    + (3 (s/sigma)^2 / 4)^2) - 3 (s/sigma)^2 / 4.
- alias: cor_A3_counterexample
  label: "Corollary A.3"
  grade: counterexample
  back_translation: |
    Let sigma, s, n > 0, n1 = n2 = n, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) != err(n,n), where err(n1,n2) = 1/4 -
    arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2 pi), the printed value.
- alias: cor_A3_repair
  label: "Corollary A.3"
  grade: repair
  back_translation: |
    Let sigma, s, n1, n2 > 0 and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu, sigma^2),
    e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) and P(not X2 < X1 | m2 < m1) both
    equal 1/2 - arcsin(sqrt(info(n1) + info(n2))/(sqrt2 sigma))/pi, where info(n) = sigma^4 n/(n
    sigma^2 + s^2).
- alias: cor_A3_equal_arms
  label: "Corollary A.3"
  grade: repair
  back_translation: |
    Let sigma, s, n > 0, n1 = n2 = n, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) and P(not X2 < X1 | m2 < m1) both
    equal 2 err(n,n), where err(n1,n2) = 1/4 - arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2
    pi), the printed value.
- alias: cor_A3_joint
  label: "Corollary A.3"
  grade: side result
  back_translation: |
    Let sigma, s, n > 0, n1 = n2 = n, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 and m1 < m2) = err(n,n), where err(n1,n2) = 1/4
    - arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2 pi), the printed value.
- alias: cor_A3_lt
  label: "Corollary A.3"
  grade: side result
  back_translation: |
    Let sigma, s, n1, n2 > 0 and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu, sigma^2),
    e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). If n1 != n2, then P(X2 < X1 | m1 < m2) < 2 err(n1,n2), where
    err(n1,n2) = 1/4 - arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2 pi), the printed value.
- alias: cor_A3_pick_winner
  label: "Corollary A.3"
  grade: side result
  back_translation: |
    Let sigma, s, n1, n2 > 0 and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu, sigma^2),
    e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j. Then P(ybar_2 < ybar_1 | m1 < m2) and P(not ybar_2
    < ybar_1 | m2 < m1) both equal 2 err(n1,n2), where err(n1,n2) = 1/4 - arctan((sqrt2 sigma/s)
    sqrt(n1 n2/(n1+n2)))/(2 pi), the printed value.
- alias: eq_12_counterexample
  label: "Equation (12)"
  grade: counterexample
  back_translation: |
    Let sigma, s, n > 0, n1 = n2 = n, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) != err(n,n), where err(n1,n2) = 1/4 -
    arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2 pi), the printed value.
- alias: eq_12_repair
  label: "Equation (12)"
  grade: repair
  back_translation: |
    Let sigma, s, n1, n2 > 0 and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu, sigma^2),
    e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) and P(not X2 < X1 | m2 < m1) both
    equal 1/2 - arcsin(sqrt(info(n1) + info(n2))/(sqrt2 sigma))/pi, where info(n) = sigma^4 n/(n
    sigma^2 + s^2).
- alias: eq_12_equal_arms
  label: "Equation (12)"
  grade: repair
  back_translation: |
    Let sigma, s, n > 0, n1 = n2 = n, and suppose m1, m2, e1, e2 are independent, m_j ~ N(mu,
    sigma^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + b_j (ybar_j - mu), b_j =
    sigma^2/(sigma^2 + s^2/n_j). Then P(X2 < X1 | m1 < m2) and P(not X2 < X1 | m2 < m1) both
    equal 2 err(n,n), where err(n1,n2) = 1/4 - arctan((sqrt2 sigma/s) sqrt(n1 n2/(n1+n2)))/(2
    pi), the printed value.
- alias: eq_18
  label: "Equation (18)"
  grade: matched
  back_translation: |
    Let m1, m2, e1, e2 be mutually independent with m_j ~ N(mu_j, sigma_j^2), e_j ~ N(0,
    tau_j^2), sigma_j, tau_j > 0. Let y_j = m_j + e_j and X_j = mu_j +
    sigma_j^2/(sigma_j^2+tau_j^2) (y_j - mu_j). Then E[m1 if X2 < X1, else m2] = rollValue(mu1,
    mu2, v), where rollValue(mu1,mu2,v) = mu1 + v phi(e/v) + e Phi(e/v), e = mu2 - mu1, phi and
    Phi the standard Normal density and CDF; v = sqrt(sigma1^4/(sigma1^2 + tau1^2) +
    sigma2^4/(sigma2^2 + tau2^2)).
- alias: prop_A1_appendix
  label: "Proposition A.1"
  grade: side result
  back_translation: |
    For all real mu1, mu2 and v > 0: v phi((mu1-mu2)/v) + (mu1-mu2) Phi((mu1-mu2)/v) =
    rollValue(mu1,mu2,v) - mu2, where rollValue(mu1,mu2,v) = mu1 + v phi(e/v) + e Phi(e/v), e =
    mu2 - mu1, phi and Phi the standard Normal density and CDF. An identity between formulas
    with v free.
- alias: prop_A1_repair
  label: "Proposition A.1"
  grade: repair
  back_translation: |
    Let m1, m2, e1, e2 be mutually independent with m_j ~ N(mu_j, sigma_j^2), e_j ~ N(0,
    tau_j^2), sigma_j, tau_j > 0. Let y_j = m_j + e_j and X_j = mu_j +
    sigma_j^2/(sigma_j^2+tau_j^2) (y_j - mu_j). Then E[m1 if X2 < X1, else m2] = rollValue(mu1,
    mu2, v), where rollValue(mu1,mu2,v) = mu1 + v phi(e/v) + e Phi(e/v), e = mu2 - mu1, phi and
    Phi the standard Normal density and CDF; v = sqrt(sigma1^4/(sigma1^2 + tau1^2) +
    sigma2^4/(sigma2^2 + tau2^2)).
- alias: prop_A1_relu
  label: "Proposition A.1"
  grade: side result
  back_translation: |
    For real e and v > 0, with Z ~ N(e, v^2): E[max(Z,0)] = v phi(e/v) + e Phi(e/v).
- alias: prop_A1_sym
  label: "Proposition A.1"
  grade: side result
  back_translation: |
    For all real mu, sigma, N and all s, n1, n2 > 0: (n1+n2) mu + (N-n1-n2) rollValue(mu, mu, v)
    = profitSym(n1,n2), where v is taken with sigma1 = sigma2 = sigma and tau_j = s/sqrt(n_j).
    Here rollValue(mu1,mu2,v) = mu1 + v phi(e/v) + e Phi(e/v), e = mu2 - mu1, phi and Phi the
    standard Normal density and CDF; v = sqrt(sigma1^4/(sigma1^2 + tau1^2) + sigma2^4/(sigma2^2
    + tau2^2)); profitSym(n1,n2) = N mu + (N - n1 - n2) sqrt(info(n1) + info(n2)) / sqrt(2 pi),
    info(n) = sigma^4 n / (n sigma^2 + s^2). An identity between formulas; no expectation
    appears.
- alias: sec_4_2_counterexample
  label: "Section 4.2, pricing tests"
  grade: counterexample
  back_translation: |
    Let m ~ N(mu, sigma^2) with sigma > 0, a real, and p1, p2 nonzero. Then p1 (a - m p1) and p2
    (a - m p2) are not independent.
- alias: prop_C1_counterexample
  label: "Proposition C.1"
  grade: counterexample
  back_translation: |
    With c = 2, s = sigma1 = 1: n1* is negative at N = 4, and n2* exceeds N at N = 1/10, where R
    = 2 c^2 (c^2+1) N sigma1^2 + (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt R - c s (1 + 2 c^2))/(2
    (c^3 + c) sigma1^2), n2* = s (c sqrt R - (c^2 + 2) s)/(2 c^2 (c^2+1) sigma1^2).
- alias: prop_C1_repair
  label: "Proposition C.1"
  grade: repair
  back_translation: |
    For c greater than 1, sigma1 and s positive, real mu, and N at least (2 c^4 - c^2 - 1)
    s^2/(c^2 sigma1^2): n1* >= 0, n2* >= 0, n1* + n2* is less than N, and profitEq(n1,n2) <=
    profitEq(n1*,n2*) for all real n1, n2 >= 0 with n1 + n2 <= N. Here R = 2 c^2 (c^2+1) N
    sigma1^2 + (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt R - c s (1 + 2 c^2))/(2 (c^3 + c)
    sigma1^2), n2* = s (c sqrt R - (c^2 + 2) s)/(2 c^2 (c^2+1) sigma1^2); profitEq(n1,n2) = N mu
    + (N - n1 - n2) sqrt(info1(n1) + info2(n2))/sqrt(2 pi), with info_j(n) = sigma_j^4 n/(n
    sigma_j^2 + s^2) and sigma2 = c sigma1.
- alias: prop_C1_corner
  label: "Proposition C.1"
  grade: repair
  back_translation: |
    For c greater than 1, sigma1, s, and N positive, real mu, and N at most (2 c^4 - c^2 - 1)
    s^2/(c^2 sigma1^2), let k = s (sqrt(8 c^2 sigma1^2 N + 9 s^2) - 3 s)/(4 c^2 sigma1^2). Then
    k is strictly between 0 and N, and profitEq(n1,n2) is at most profitEq(0,k) for all real n1,
    n2 >= 0 with n1 + n2 <= N. Here profitEq(n1,n2) = N mu + (N - n1 - n2) sqrt(info1(n1) +
    info2(n2))/sqrt(2 pi), with info_j(n) = sigma_j^4 n/(n sigma_j^2 + s^2) and sigma2 = c
    sigma1.
- alias: prop_C1_objective
  label: "Proposition C.1"
  grade: side result
  back_translation: |
    Let sigma1, sigma2, s, n1, n2 > 0 and N real; suppose m1, m2, e1, e2 are independent, m_j ~
    N(mu, sigma_j^2), e_j ~ N(0, s^2/n_j), ybar_j = m_j + e_j, X_j = mu + sigma_j^2/(sigma_j^2 +
    s^2/n_j) (ybar_j - mu). Then E[n1 m1 + n2 m2 + (N - n1 - n2)(m1 if X2 < X1, else m2)] =
    profitEq(n1,n2), where profitEq(n1,n2) = N mu + (N - n1 - n2) sqrt(info1(n1) +
    info2(n2))/sqrt(2 pi), with info_j(n) = sigma_j^4 n/(n sigma_j^2 + s^2).
- alias: prop_C1_foc
  label: "Proposition C.1"
  grade: side result
  back_translation: |
    For c > 1 and sigma1, s, N > 0, at (n1,n2) = (n1*,n2*), with A = n1 sigma1^2 + s^2, B = c^2
    n2 sigma1^2 + s^2 and T = 2 (c^4 n2/B + n1/A): -s^2 (-N + n1 + n2)/A^2 = T and c^4 s^2 (N -
    n1 - n2)/B^2 = T. Here R = 2 c^2 (c^2+1) N sigma1^2 + (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt
    R - c s (1 + 2 c^2)) / (2 (c^3 + c) sigma1^2), n2* = s (c sqrt R - (c^2 + 2) s) / (2 c^2
    (c^2+1) sigma1^2). No objective or optimality is stated. The objective is in prop_C1_repair.
- alias: prop_C1_sub
  label: "Proposition C.1"
  grade: side result
  back_translation: |
    For c > 0, sigma1 > 0 and any real N, s: n2* - n1* = (c^2 - 1) s^2 / (c^2 sigma1^2), where R
    = 2 c^2 (c^2+1) N sigma1^2 + (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt R - c s (1 + 2 c^2)) /
    (2 (c^3 + c) sigma1^2), n2* = s (c sqrt R - (c^2 + 2) s) / (2 c^2 (c^2+1) sigma1^2).
- alias: prop_C1_lt
  label: "Proposition C.1"
  grade: matched
  back_translation: |
    For c > 1, sigma1 > 0, s > 0 and any real N: n1* < n2*, where R = 2 c^2 (c^2+1) N sigma1^2 +
    (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt R - c s (1 + 2 c^2)) / (2 (c^3 + c) sigma1^2), n2* =
    s (c sqrt R - (c^2 + 2) s) / (2 c^2 (c^2+1) sigma1^2).
- alias: prop_C1_n2_pos
  label: "Proposition C.1"
  grade: matched
  back_translation: |
    For c > 1 and sigma1, s, N > 0: n2* > 0, where R = 2 c^2 (c^2+1) N sigma1^2 + (2 c^4 + 5 c^2
    + 2) s^2, n1* = s (sqrt R - c s (1 + 2 c^2)) / (2 (c^3 + c) sigma1^2), n2* = s (c sqrt R -
    (c^2 + 2) s) / (2 c^2 (c^2+1) sigma1^2).
- alias: prop_C1_n1_pos
  label: "Proposition C.1"
  grade: matched
  back_translation: |
    For c > 1, sigma1, s > 0 and N >= 0: n1* > 0 if and only if N > (2 c^4 - c^2 - 1) s^2 / (c^2
    sigma1^2), where R = 2 c^2 (c^2+1) N sigma1^2 + (2 c^4 + 5 c^2 + 2) s^2, n1* = s (sqrt R - c
    s (1 + 2 c^2)) / (2 (c^3 + c) sigma1^2), n2* = s (c sqrt R - (c^2 + 2) s) / (2 c^2 (c^2+1)
    sigma1^2).
```

## Proof sketches

Written by the step-9 re-derivation reviewer, then adjusted or added to for the review fixes (the
labels listed under "Statement grades").

```yaml
- label: "Equation (2)"
  sketch: |
    A definition, `nHT z s d = z^2 (2 s^2 / d^2)`, with `z` standing for the sum of the two
    Normal quantiles. No statement about test size or power is proved; the definition is used
    only as the sample size plugged into the regret bound `regret_HT_gt`.
- label: "Footnote 2, finite population correction"
  sketch: |
    Counterexample. `nFPC_spec` rewrites the size as the solution of `z^2 (2s^2/n)(N-2n)/(N-1) =
    d^2`, so the footnote takes the variance of the difference in means to be
    `(2s^2/n)(N-2n)/(N-1)`. For the population `{0,0,1,1}` with one unit per arm, summing over
    the 12 ordered pairs gives variance `2/3`, not `1/3` or `4/9` (`fpc_counterexample`, by
    computation). Choosing `z^2 = 3` (for `s^2 = 1/4`) or `z = 3/2` (for `s^2 = 1/3`) makes
    `n_FPC = 1` at `d = 1` while `z^2 * 2/3` is `2` or `3/2` (`fpc_size_counterexample`). The
    printed factor belongs to the mean of one sample; the negative covariance between two
    disjoint samples cancels it.
- label: "Section 3, mean absolute difference"
  sketch: |
    Write `|m1 - m2| = 2 max(m1, m2) - (m1 + m2)` and use `E[max(m1, m2)] = mu + sigma/sqrt(pi)`
    (`prop_A4_pi`), which gives `2 sigma/sqrt(pi)` (`mean_abs_diff`). The printed `sqrt2
    sigma/sqrt(pi)` is the half-normal mean for scale `sigma`; the difference has scale `sqrt2
    sigma`.
- label: "Equation (8)"
  sketch: |
    Counterexample: at `sigma = s = mu = 1`, `n = (1,3)`, and test means `2, 2`, the posterior
    means are `3/2 < 7/4`, but the printed quantities are `3/2 > 3/4`
    (`printedPost_counterexample`). Repair: with `n ybar` in place of `ybar` the display is
    `postMean` (`postMean_eq`), which is the conditional expectation because the residual `m -
    X` is Gaussian and uncorrelated with the test mean (`condExp_postMean`). For optimality
    (`postMean_rule_optimal`), the residuals `m_j - X_j` are independent of `(ybar_1, ybar_2)`,
    so any rule's expected profit changes only through `X_1 - X_2`, and the indicator of `X_2 <
    X_1` maximizes that pointwise.
- label: "Equation (9)"
  sketch: |
    Under rule (8), Equation (18) with a common prior gives the expected roll-stage profit `mu +
    sqrt(info n1 + info n2)/sqrt(2 pi)` (`expected_roll_symmetric`), and adding the test stage
    gives `profitSym` (`expected_profit_symmetric`, the repair). With `a = sigma^2 + s^2/n1` and
    `b = sigma^2 + s^2/n2`, the squared printed gain is `2 sigma^4/(pi (a+b))` and the squared
    true gain is `sigma^4 (1/a + 1/b)/(2 pi)`, so `4ab < (a+b)^2` gives a strict shortfall
    whenever `n1 != n2` (`rollGainPrinted_lt`, `printed_eq9_lt`). `printed_eq9_counterexample`
    applies this to a model with `n = (1,3)`. For "pick the winner" (`pickWinner_roll`), split
    `m2 - m1` into its regression on `D = ybar_2 - ybar_1` and an independent residual, which
    leaves `beta E max(D, 0)`, the printed gain.
- label: "Proposition A.2"
  sketch: |
    First, `info` is midpoint concave (`info_add_le`, an explicit square), so replacing `(n1,
    n2)` by their average never lowers profit (`profitSym_le_avg`). Then, on the diagonal, the
    first-order condition at `k = n*` (`nStar_foc`) turns the difference of `(N - 2n)^2 info n`
    between `k` and `n` into `(k - n)^2` times a factor that is nonnegative for `0 <= n <= N/2`
    (`sq_mul_info_le`), and `6 n* < N` keeps `n*` feasible. The paper asserts equal arms and
    stops at the first-order condition; the Lean proves global optimality over real sample
    sizes.
- label: "Equation (10)"
  sketch: |
    Positivity of `n*` follows by comparing squares under the root (`nStar_pos`). Optimality is
    the Proposition A.2 argument: average the arms using midpoint concavity of `info`, then use
    the factorization at the root of the first-order condition (`profitSym_le_nStar`).
- label: "Section 3, bound after Equation (10)"
  sketch: |
    `nStar_le` moves `(3/4)(s/sigma)^2` to the right and compares squares, the gap being the
    cross term. `six_nStar_lt` is a separate sharpening read off the first-order condition `4
    n*^2 sigma^2 + 6 n* s^2 = N s^2` with `n* > 0`. Neither gives a lower bound on the growth.
- label: "Proposition A.4, part 1"
  sketch: |
    Write `max(m1, m2) = m1 + max(m2 - m1, 0)`. The difference is `N(0, 2 sigma^2)`, so
    `integral_max_zero_gaussianReal_eq_smoothedRelu` and PaperLib's `smoothedRelu_zero` give `E
    max(m2 - m1, 0) = sqrt 2 sigma / sqrt(2 pi) = sigma / sqrt pi`.
- label: "Equation (13)"
  sketch: |
    The same theorem, `prop_A4_pi`: `E[max(m1, m2)] = mu + sigma/sqrt(pi)`, from the
    decomposition `m1 + max(m2 - m1, 0)`. The factor `N` is the population count and is not part
    of the Lean statement.
- label: "Equation (14)"
  sketch: |
    `regret_eq` is algebra from the diagonal form of the profit (`profitSym_diag`). For the
    bound (`regret_nStar_le`), clear denominators and split on `sqrt N sigma <= 2 s`. In that
    case the regret is at most the no-test regret `N sigma/sqrt pi`, which is below the bound.
    Otherwise the first-order condition gives `4 n* sigma >= s sqrt N`, which bounds the first
    addend by `2 s sqrt N`, and `n* <= sqrt N s/(2 sigma)` bounds the second by `s sqrt N`. The
    paper's proof treats only the large-`N` case.
- label: "Proposition A.4, part 2"
  sketch: |
    `regret_nStar_le` gives the explicit bound `3 s sqrt N / sqrt pi` for every `N > 0`, hence
    `O(sqrt N)`. It splits on the population size: for small `N` the regret is at most the
    no-test regret, and for large `N` it uses `4 n* sigma >= s sqrt N` and `n* <= sqrt N s/(2
    sigma)`.
- label: "Proposition A.4, part 3"
  sketch: |
    Drop the positive test-cost addend of `regret_eq` and bound `sigma/sqrt(sigma^2 + s^2/n)` by
    `(2 n sigma^2 + s^2)/(2 (n sigma^2 + s^2))` by squaring, which leaves regret above `N
    sigma/sqrt pi * s^2/(2 (nbar sigma^2 + s^2))` for any equal-arm design with `0 < n <= nbar`
    (`regret_gt`). Plugging in `nHT` gives the printed bound, and with the finite-population
    correction `nFPC <= 4 z^2 s^2/d^2` when `N >= 2` (`regret_FPC_gt`).
- label: "Equation (16)"
  sketch: |
    `regret_HT_gt` applies `regret_gt` at `n = nbar = nHT z s d` and simplifies `s^2/(2 (nHT
    sigma^2 + s^2))` to `d^2/(4 z^2 sigma^2 + 2 d^2)`. Since `nHT` does not depend on `N`, the
    bound is linear in `N`.
- label: "Corollary A.5"
  sketch: |
    Counterexample at `mu = 0`: there the relative regret is `1 - (N - 2n*) sigma/(N r)` with `r
    = sqrt(sigma^2 + s^2/n*)`, and `s <= sqrt N r` shows it lies in `[1 - sigma sqrt N/s, 1)`
    (`relRegret_zero_bounds`), so any proposed maximizer is beaten by a small enough `sigma`
    (`corA5_no_max`). The printed argument fails as `sigma -> 0`, where the denominator also
    tends to 0. Repair for `mu > 0` (`corA5_exists_max`): the no-test regret bounds the ratio by
    `sigma/(sqrt(pi) mu)` and Equation (14) bounds it by `3s/(sqrt N sigma)`, so outside a
    compact interval it is below its positive value at `sigma = 1`; a continuous function
    attains its maximum on the interval.
- label: "Corollary A.3"
  sketch: |
    Under rule (8) with symmetric priors, `X2 - X1` and `m1 - m2` are jointly Gaussian and
    centered with correlation `-v/(sqrt2 sigma)`, `v^2 = info n1 + info n2`. PaperLib's
    quadrant formula for a Gaussian vector gives `quadrant_real`, so
    the joint error probability is `1/4 - arcsin(v/(sqrt2 sigma))/(2 pi)`, and dividing by `P(m1
    < m2) = 1/2` gives the conditional rate (`errorRate_eq`). With equal arms the arcsine is the
    printed arctangent, so the rate is twice the printed value (`errorRate_equal_arms`), which
    is positive, so the two differ (`errorRate_ne_printed`). The printed proof integrates over
    `m1 < m2` without dividing by its probability. The same argument with equal weights gives
    "pick the winner" (`pickWinner_errorRate`), whose rate is strictly higher when `n1 != n2`
    (`errorRate_lt`).
- label: "Equation (12)"
  sketch: |
    Under rule (8) with symmetric priors, `X2 - X1` and `m1 - m2` are jointly Gaussian and
    centered with correlation `-v/(sqrt2 sigma)`, `v^2 = info n1 + info n2`. PaperLib's
    quadrant formula for a Gaussian vector gives `quadrant_real`, so
    the joint error probability is `1/4 - arcsin(v/(sqrt2 sigma))/(2 pi)`, and dividing by `P(m1
    < m2) = 1/2` gives the conditional rate (`errorRate_eq`). With equal arms the arcsine is the
    printed arctangent, so the rate is twice the printed value (`errorRate_equal_arms`), which
    is positive, so the two differ (`errorRate_ne_printed`). The printed proof integrates over
    `m1 < m2` without dividing by its probability.
- label: "Equation (18)"
  sketch: |
    Set `X_j` to the shrinkage posterior means and `R_j = m_j - X_j` plus a constant. The vector
    `(R_1, R_2, ybar_1, ybar_2)` is a linear image of the independent Gaussians with zero
    cross-covariances, hence independent (`iIndepFun_of_covariance_eq_zero`), so the residual
    terms have mean zero on either deployment event. The payoff mean is then `mu_1 + E max(X_2 -
    X_1, 0)` with `X_2 - X_1 ~ N(mu_2 - mu_1, v^2)`, and `integral_max_zero_gaussianReal`
    finishes. The paper instead integrates Normal CDFs against Normal densities.
- label: "Proposition A.1"
  sketch: |
    The appendix display equals the true value minus `mu_2` (`appendix_A1_eq`, using the
    reflection identity `smoothedRelu_sub_self_eq`), so it is wrong whenever `mu_2 != 0`; the
    printed proof loses `mu_2` when it combines `mu_1 Phi(z)` and `mu_2 (1 - Phi(z))`. The
    repair is Equation (18) (`prop_A1`), proved through independence of the posterior-mean
    residuals from the test means and the identity `E max(Z, 0) = v phi(e/v) + e Phi(e/v)`
    (`integral_max_zero_gaussianReal`). `prop_A1_symmetric` identifies its closed form at
    symmetric priors with `profitSym`.
- label: "Section 4.2, pricing tests"
  sketch: |
    Counterexample to the reduction. Each arm mean is an affine function `p_j a - p_j^2 m` of
    the same `m`, so their covariance is `p1^2 p2^2 sigma^2`, which is positive for nonzero
    prices. Independent square-integrable variables have covariance zero, so the arm means are
    not independent (`pricing_not_indep`), as the asymmetric model requires.
- label: "Proposition C.1"
  sketch: |
    Counterexample to item 1: at `c = 2`, `s = sigma1 = 1`, bounding the square root gives `n1*
    < 0` at `N = 4` and `n2* > N` at `N = 1/10` (`incumbent_item1_counterexample`). Repair:
    `info` lies below its tangent lines, so with `T = N - k1 - k2` and `t = N - n1 - n2` the
    first-order conditions at `(k1, k2)` give `H(n) T <= H(k) (3T - 2t)` for `H = info1 +
    info2`, and `t^2 (3T - 2t) <= T^3` gives `t^2 H(n) <= T^2 H(k)` (`profitEq_le_of_tangent`).
    At or above item 3's threshold the printed sizes are nonnegative and satisfy the conditions,
    by a polynomial identity in the square root (`incumbent_optimal`). Below it the point `(0,
    incCorner)` satisfies them, with an inequality in the first coordinate
    (`incumbent_corner_optimal`). Items 2 and 3 are algebra on the printed formulas: `n2* - n1*
    = (c^2 - 1) s^2/(c^2 sigma1^2)` and comparisons of squares.
```

## Verification

Run on 2026-12-21 in the worktree `experiment-lib.backfill-2`, after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.FeitBerman.Paper`: "Build completed
  successfully (7282 jobs)", no `sorry`. Only this target was built, not the whole library.
- `scripts/axcheck.sh FeitBerman`: "ok FeitBerman: 57/57 aliases", none vacuous.
- `tests/test_exact_feit_berman.py`: 54 passed.
- The outline, coverage, grades, and sketches checks (`--require`) and `typos` pass.

## Independent re-derivation review (2026-12-21)

A second reviewer re-derived every tagged result from the LaTeX before opening this note. It
confirmed the earlier findings, corrected the attribution in finding 14 (the explicit bound is
Eq. (14)'s, not Proposition A.4's), and added findings 4, 8, 9, 10, 11, and 12, the extension of
finding 2 to `n₁ ≠ n₂`, and several nits. Each was checked again against the LaTeX, and by Lean or
exact or numerical computation as stated in the finding, before it was recorded. One difference: the
reviewer's counterexample for footnote 2 gave `4/9` for the corrected variance, which assumes `s²`
has divisor `N − 1`; the factor `(N − 2n)/(N − 1)` goes with divisor `N`, which gives `1/3`. The
finding holds under both.

## Independent review (2026-12-12)

A separate reviewer re-derived the findings with its own code and confirmed all of them. It adds:

- Corollary A.3: the paper's table (10.0%, 3.6%, 4.2%) already uses the conditional error rate,
  twice the printed formula. Only the formula's label is wrong; the reported numbers are right.
- The website example's `n* = 2,284` needs `s = √(μ(1 − μ)) = 0.46648`. The figure caption's
  rounded `s = 0.466` gives `n* = 2,282`.
- "`d` at the 25.1% quantile" means `P(|m₁ − m₂| < d) = 0.251`, a quantile of the half-normal
  `|m₁ − m₂|`. As a quantile of the signed difference, `d` sits at the 62.6th percentile.
