# Proof check: Bibaut, Chou, Ejdemyr & Kallus, "Learning the Covariance of Treatment Effects Across Many Weak Experiments" (arXiv:2402.17637)

Lean: `ExperimentLib/Papers/BibautChouEjdemyrKallus/` (namespace
`ExperimentLib.BibautChouEjdemyrKallus`). Sorry-free; `scripts/axcheck.sh` reports that all 41
aliases in `Paper.lean` (33 `paper_result`, 8 `paper_witness`) use only `propext`,
`Classical.choice`, and `Quot.sound`. Built by the `ExperimentLib.Papers.BibautChouEjdemyrKallus.+`
glob in `lakefile.toml`. The files import Mathlib, and TauCeti for the Taylor bound of
Proposition 1. Python mirror: `tests/test_exact_bibaut_chou_ejdemyr_kallus.py` (exact `Fraction`
arithmetic; 53 tests pass). Linear: JRN-679.

Source: arXiv v2 (30 July 2024, the KDD '24 camera-ready), LaTeX in
`~/data/experiment-lib/papers/2402.17637/src/kdd-camera-ready.tex`. The arXiv licence
is the default non-exclusive distribution licence, but the document itself (and the ACM version,
DOI 10.1145/3637528.3672034) carries a CC BY 4.0 notice, so I set `formalPapers := .eligible`;
the lead should confirm. The paper numbers only Propositions 1–2 and Assumptions 1–2. Other claims
are unnumbered displays, labelled here by section: §2 setup, §3.1 no direct effects, §3.2 INSIDE
direct effects, §3.3 NPIV, §4.1 naive estimator, §4.2 jackknife, §4.3 LIMLK, §4.4 total
covariance (TC).

The brief asked for a "split-sample (cross-fold)" estimator. The paper has none; its §4.2
estimator is a leave-one-out (jackknife) product within each experiment. I formalized the paper's
jackknife, found it biased under the paper's design, and proved that a split-sample product is
the unbiased repair.

Read from: LaTeX source. This backfill read `src/kdd-camera-ready.tex` (arXiv v2) on 2026-12-24.
The original check names the same LaTeX file in the Source paragraph above.

## Summary

The identification claims of §3.1 are correct and proved from the structural model, and the
noise-subtraction idea of §4 is sound. Three exact moment claims in §4 are wrong for the paper's
design, and two identification claims need a stronger hypothesis than printed.

1. **The jackknifed second moment is biased when arm sizes are fixed (major).** The paper calls
   `E Λ̂₂(t) = τ(t)τ(t)ᵀ` "immediate". With `n/2` units per arm,
   `E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`, where `μₜₐ` are the arm means. The
   bias is of order `1/n`, scales with the outcome level, and does not shrink as `K → ∞`. So
   Proposition 2's `O(M/N)` bound is false (`jk_no_uniform_bound`), and `θ₁(Λ̂ᴶᴷ_K)` is not
   consistent: with `n = 100` and `β = 0` it equals `−20/73` for every even `K`
   (`jk_theta1_inconsistent`). Proved in Lean.
2. **Proposition 1 is false as stated (moderate).** Its leading term uses uncentred moments, but
   `θ₁` is built from centred covariances. A two-experiment example with `h(s) = s²/2` has
   `θ₁ = 2 + 3ε/2` and leading term `4/5` (`uncentred_lead_counterexample`). With the centred
   leading term and a lower bound on `Var_K(π_S)` the remainder is `O(Mε)`, proved from the model for
   one secondary metric (`prop1_centred`). That leading term can put negative weight on a gradient
   (`centred_lead_negative_weight`). Proved in Lean.
3. **The printed INSIDE condition does not identify `β` (moderate).** `π_Yᵀ Π_S = 0`
   (uncentred orthogonality) leaves `θ₁ = β + Λ_SS⁻¹ Cov_K(Π_S, π_Y)` (`inside_counterexample`,
   `theta1_eq_add`). The centred condition `Cov_K(Π_S, π_Y) = 0` is needed and suffices
   (`theta1_eq_iff`, `lam_inside`). The `S`-mediated ATE fails and is repaired in the same way
   (`mediated_counterexample`, `mediated_ate`). Proved in Lean.
4. **The `k`-class identity does not reproduce TC (moderate).** It holds only if `Ω` is
   estimated by the within-experiment covariance of `D̃ = 2(2A − 1)D`, which estimates `4Ω̄` plus a
   level term, not `Ω`. Derived by hand and checked in exact arithmetic on one random data set.
5. **The naive bias and TC unbiasedness are off by `1 − 1/K` (minor).**
   `E Σ̂_K = Λ_K + (1 − 1/K)(4/n)Ω̄_K` (`integral_sigmaHat`), so `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω`, not
   `Λ_K` (`integral_tcHat`). Subtracting `(1 − 1/K)(4/n)Ω` is exactly unbiased
   (`integral_tcHat_fixed`). The gap is `O(1/N)`. Proved in Lean.
6. **The rule "smallest `κ ≥ 0`" makes `θ₂,Ψ` jump on indefinite estimates (minor).** At a `Λ_K` with
   `β = 1` and no direct effects, `θ₂` jumps from 1 to −1 along a path of matrices that leaves the
   positive semidefinite cone (`isTheta2_nearSingular`). Proved in Lean for the matrices; what it
   does to the estimators' limits is suspected only.
7. **Smaller points:** the §3.1 error conditions are degenerate (minor), and there are several nits.
   By hand.

## Paper outline

Backfilled on 2026-12-24, after the Lean was written. Statements are cut from the LaTeX by line range.

```yaml
estimand: "theta_1(Lambda_K) and theta_{2,Psi}(Lambda_K), functionals of the covariance Lambda_K of the true ATEs over K experiments, and under the structural models the parameter beta"
settings:
  identification:
    random: "Unit-level U, errors, and treatment assignment inside each population expectation"
    fixed: "The K experiments, their first-stage and direct effects, and hence the true ATEs tau(t) and Lambda_K"
    law: "The superpopulation of each experiment under the stated structural model; Lambda_K is a finite average over the K experiments"
    results: ["Section 2.2, Λ_K", "Section 2.3, θ₁", "Section 2.3, θ₂", "Section 3.1, linear model", "Section 3.1, error conditions", "Section 3.1, β = θ₁ = θ₂", "Section 3.1, surrogate index", "Section 3.2, linear model with direct effects", "Section 3.2, Λ_K under INSIDE", "Section 3.2, S-mediated ATE", "Section 3.3, NPIV model", "Assumption 1", "Assumption 2", "Proposition 1"]
  estimation:
    random: "Unit outcomes and the assignment of units to experiment-by-arm cells"
    fixed: "K, n, the true ATEs, and the within-cell covariances Omega_{t,a}"
    law: "N = Kn units assigned completely at random to cells; observations independent given experiment and arm"
    results: ["Section 2.1, data", "Section 4.1, naive estimator", "Section 4.1, naive estimator bias", "Section 4.1, 2SLS equivalence", "Section 4.2, jackknife estimator", "Section 4.2, jackknifed second moment", "Proposition 2", "Section 4.2, consistency corollary", "Section 4.3, homoskedasticity", "Section 4.3, LIMLK", "Section 4.4, TC estimator", "Section 4.4, TC unbiasedness", "Section 4.4, k-class identity"]
  empirical:
    random: "Simulated draws (Section 5) and Netflix experiment data (Section 6)"
    fixed: "Not stated in the compiled text for the simulation parameters"
    law: "Simulation from the models of Sections 3.1 and 3.2, and an application to 96 treatment-control comparisons"
    results: ["Section 5", "Section 6"]
results:
  - label: "Section 2.1, data"
    kind: "definition"
    source: "own"
    statement: |
      We observe $N$ unit-level quadruples $O=(T, A, S, Y)$ where $T \in \{1,\ldots,K\}$ is the experiment index, $A \in \{0,1\}$ is the treatment arm index, $S$ is a $(G-1)$-dimensional vector of secondary metrics, and $Y$ is the primary metric of interest. We observe $N=Kn$ units divided between $K$ experiments, each of which has two arms with $n$ units.\footnote{While our results extend to the more realistic setting of multiple treatment arms of varying size per experiment, we focus on the two-arm, constant sample size case for ease of exposition.} Units in different experiments may be drawn from different superpopulations, but are assigned uniformly completely at random to cells. The observations $O_1,\dots,O_N\sim O$ are each identically distributed. They may not be independent due to the restriction of having exactly $n$ units in each experiment. Conditional on $T_1,\ldots,T_N$ and $A_1, \ldots, A_N$, any two observations are nonetheless independent.
    inherits: []
    depends_on: []
    readings:
      - choice: "The arm sizes: the text says each experiment has two arms with n units, but N = Kn"
        reading: "Each experiment has n units, exactly n/2 in each arm, assigned completely at random"
        evidence: "Section 2.1 assigns units completely at random to cells, so arm sizes are fixed however n is counted. N = Kn, and the estimator in Section 4.1 divides each arm sum by n/2. Section 2.1 itself does not state n/2."
  - label: "Section 2.2, Λ_K"
    kind: "definition"
    source: "own"
    statement: |
      For any $t=1,\ldots,K$, let $\tau_S(t) = E[S\mid A=1,T=t] - E[S\mid A=0,T=t]$ and $\tau_Y(t) = E[Y\mid A=1,T=t] - E[Y\mid A=0,T=t]$ be the true ATEs in experiment $t$ on the vector $S$ and on the scalar $Y$, respectively.
      Let
      \begin{align}
          \Lambda_K =
          \begin{bmatrix}
          \Lambda_{YY,K} & \Lambda_{SY,K}^T \\
          \Lambda_{SY,K} & \Lambda_{SS,K}
          \end{bmatrix}
      \end{align}
      with
      \begin{align}
          \Lambda_{YY,K} =& \frac{1}{K} \sum_{t=1}^K \tau_Y(t)^2 - \left(\frac{1}{K} \sum_{t=1}^K \tau_Y(t)\right)^2, \\
          \Lambda_{SY,K} =& \frac{1}{K} \sum_{t=1}^K \tau_S(t) \tau_Y(t)- \left( \frac{1}{K} \sum_{t=1}^K \tau_S(t) \right) \left( \frac{1}{K} \sum_{t=1}^K \tau_Y(t) \right), \\
          \Lambda_{SS,K} =& \frac{1}{K} \sum_{t=1}^K \tau_S(t) \tau_S(t)^\top - \left( \frac{1}{K} \sum_{t=1}^K \tau_S(t) \right) \left( \frac{1}{K} \sum_{t=1}^K \tau_S(t) \right)^\top.
      \end{align}
      That is, $\Lambda_K$ is the covariance matrix of true ATEs across the primary metric and secondary metrics over the population of experiments. We assume throughout that $\Lambda_{SS,K}$ is positive definite, meaning all its eigenvalues are strictly positive. Note that this requires at least $K\geq G-1$ tests.
    inherits: []
    depends_on: ["Section 2.1, data"]
    readings: []
  - label: "Section 2.3, θ₁"
    kind: "definition"
    source: "own"
    statement: |
      We consider two statistical parameters. Our first parameter is
      \begin{align}
          \theta_1(\Lambda_K) = \Lambda_{SS,K}^{-1} \Lambda_{SY,K}.
      \end{align}
      This is the OLS in the scatterplot of the $K$ true treatment effects.
    inherits: ["Section 2.2, Λ_K"]
    depends_on: ["Section 2.2, Λ_K"]
    readings: []
  - label: "Section 2.3, θ₂"
    kind: "definition"
    source: "own"
    statement: |
      Our second parameter is more complex:
      \begin{align}
          \theta_{2, \Psi}(\Lambda_K) = -\gamma_{\Psi,S}(\Lambda_K) / \gamma_{\Psi,Y}(\Lambda_K),
      \end{align}
      where $[\gamma_{\Psi,Y}(\Lambda_K),  \gamma_{\Psi,S}(\Lambda_K)^T]^T$ is a generalized eigenvector solving $(\Lambda_K - \kappa \Psi) \gamma = 0$ for the smallest possible $\kappa\geq0$ for which a solution exists, where $\Psi$ is a given positive definite matrix.
    inherits: ["Section 2.2, Λ_K"]
    depends_on: ["Section 2.2, Λ_K"]
    readings:
      - choice: "The ratio needs a nonzero primary coordinate of the eigenvector"
        reading: "The parameter is read where gamma_{Psi,Y} is nonzero, as a relation; uniqueness is proved in theta2_eq_beta"
        evidence: "The displayed ratio is undefined or not single-valued otherwise."
  - label: "Section 3.1, linear model"
    kind: "assumption"
    source: "own"
    statement: |
      Consider the following linear structural model with experiment-level fixed-effects and unmeasured confounding $U$ between $S$ and $Y$:
      \begin{align}
          S &= \mu_S(T) + \pi_S(T) A + \gamma U + \eta \\
          Y &= \mu_Y(T) + S \beta + \delta U + \epsilon.
      \end{align}
      Here, $\pi_S(T)$ is the $(G - 1) \times 1$ vector of first-stage effects in experiment $T$ (that is, the ATEs on the $G - 1$ secondary metrics $S$ of the intervention trialed in experiment $T$), $\mu_S(T)$ is a $(G - 1) \times 1$ vector of per-experiment fixed effects on $S$, and $\mu_Y(T)$ is a scalar per-experiment fixed effect on $Y$.
    inherits: []
    depends_on: ["Section 2.1, data"]
    readings: []
  - label: "Section 3.1, error conditions"
    kind: "assumption"
    source: "own"
    statement: |
      Suppose that $A$ is randomized, and that the errors are such that $E[\eta \mid S, U, A] = 0$ and $E[\epsilon \mid S, U, A] = 0$.
    inherits: ["Section 3.1, linear model"]
    depends_on: []
    readings:
      - choice: "The condition on eta as printed forces eta = 0, since eta is a function of (S, U, A) within an experiment"
        reading: "E[eta | U, A] = 0, with E[epsilon | S, U, A] = 0 as printed"
        evidence: "The printed condition on eta is degenerate (Findings, smaller points). The identification of tau_S and tau_Y uses only mean independence from A."
  - label: "Section 3.1, β = θ₁ = θ₂"
    kind: "result"
    source: "own"
    statement: |
      Then the statistical estimands $\tau_S(t)$ and $\tau_Y(t)$ identify the causal parameters $\pi_S(t)$ and $\pi_S(t) \beta$. It is straightforward to check that under the data-generating process induced by this structural model,
      \begin{align}
          \beta = \theta_1(\Lambda_K) = \theta_{2,\Psi}(\Lambda_K)
      \end{align}
      for any positive definite $\Psi$.
      The equality of the two statistical parameters can be understood as follows. Under the DGP induced by the above structural model, in which $S$ fully mediates the effect of $A$ on $Y$, $\tau_Y(t) = \tau_S(t) \beta$ for every $t \in [K]$.  This implies that $[1, -\beta]^T$ is an eigenvector associated with eigenvalue 0, which must be the smallest as $\Lambda_K$ is positive semi-definite.  Therefore, the TLS estimand is also the OLS estimand.
    inherits: ["Section 3.1, linear model", "Section 3.1, error conditions", "Section 2.2, Λ_K"]
    depends_on: ["Section 2.3, θ₁", "Section 2.3, θ₂"]
    readings: []
  - label: "Section 3.1, surrogate index"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{Relationship to proxies.} Now consider a new experiment $T=K+1$, in which we also randomize units equiprobably between treatment ($A=1$) and control ($A=0$). Denoting $S(t,a)$, $Y(t,a)$ the potential outcomes generated by the structural model (that is, the random variables obtained by setting values $T=t$ and $A=a$ and sampling $U$ and the error terms in the above equations), the ATE on $Y$ is related to the difference in arm-specific means on $S$ as follows:
      \begin{align}
          &E[Y(K+1,1) - Y(K+1,0)] \\
          &= E[S(K+1,1) - S(K+1,0)] \beta \\
          &= (E[S \mid T=K+1, A=1] - E[S \mid T=K+1, A=0]) \theta_i(\Lambda_K),
      \end{align}
      where $i =1$ or $i=(2,\Psi)$.
      In words, given the data-generating distribution in $K$ historical experiments in which we observe $Y$ and $S$, and the data-generating distribution in an experiment in which we observe only the short-term outcome $S$, we can estimate the ATE on the long-term outcome. That is, $h(S) = \theta_i(\Lambda_K) S$ is an unbiased surrogate index for $Y$, meaning that ATEs on $h(S)$ equal ATEs on $Y$.
    inherits: ["Section 3.1, linear model", "Section 3.1, error conditions"]
    depends_on: ["Section 3.1, β = θ₁ = θ₂"]
    readings: []
  - label: "Section 3.2, linear model with direct effects"
    kind: "assumption"
    source: "own"
    statement: |
      We now enrich the above linear structural model with direct effects $\pi_Y(T)$ on $Y$ that are not mediated by $S$:
      \begin{align}
          S &= \mu_S(T) + \pi_S(T) A + \gamma U + \eta \\
          Y &= \mu_Y(T) + \pi_Y(T)A +  S \beta + \delta U + \epsilon.
      \end{align}
      It is generally impossible to disentangle the direct ($\pi_Y(T)$) and indirect/mediated ($\pi_S(T)\beta$) effects.  Still, it is possible to estimate meaningful causal parameters under the assumption of INstrument Strength Independent of Direct Effect (INSIDE) from the Mendelian randomization literature \cite{burgess2017interpreting}, which states that the first-stage effects of $A$ on $S$ are independent of the direct effects of $A$ on $Y$. In particular, INSIDE requires that the vector $\bm \pi_Y = [\pi_Y(1), \ldots, \pi_Y(K)]^\top$ of direct effects is orthogonal to the columns of the matrix $\bm{\Pi}_S = [\pi_S(1)^\top,\ldots,\pi_S(K)^T]^\top$ of first-stage effects on $S$, that is, $\bm\pi_Y^T \bm \Pi_S = 0$.
    inherits: []
    depends_on: ["Section 3.1, linear model"]
    readings:
      - choice: "INSIDE is described as independence but written as the uncentred orthogonality pi_Y^T Pi_S = 0"
        reading: "The displayed condition, pi_Y^T Pi_S = 0, is the printed hypothesis"
        evidence: "It is the only formula given. Whether centred covariance was meant changes the result, so it is finding 3 and not a reading."
  - label: "Section 3.2, Λ_K under INSIDE"
    kind: "result"
    source: "own"
    statement: |
      Under the data-generating distribution induced by randomized treatment assignment and the INSIDE-consistent causal model, the covariance matrix $\Lambda_K$ of true treatment effects is
      \begin{align}
          \Lambda_K =
          \begin{bmatrix}
              \beta^T \Lambda_{SS,K} \beta  & (\Lambda_{SS,K} \beta)^\top \\
              \Lambda_{SS,K} \beta & \Lambda_{SS,K}
          \end{bmatrix}
          +
          \begin{bmatrix}
              \frac{\pi_Y^\top\pi_Y}{K} - \frac{(\pi_Y^\top \bm{1})^2}{K^2} & 0 \\
              0 & 0,
          \end{bmatrix}
      \end{align}
      with $\Lambda_{SS,K} = \frac{\Pi_S^\top \Pi_S}{K} - \frac{\bm{1}^\top \Pi_S \Pi_S^\top \bm 1}{K^2}$.

      As can be seen from the above matrix expression, $\theta_1(\Lambda_K)=\beta$ identifies the structural parameter $\beta$. However, with direct effects, it is no longer the case in general that $[1, -\beta]^\top$ is an eigenvector of $\Lambda_K$ and therefore the TLS estimand $\theta_{2,\Psi}(\Lambda_K)$ diverges in general from $\beta$.
    inherits: ["Section 3.2, linear model with direct effects", "Section 2.2, Λ_K"]
    depends_on: ["Section 3.2, linear model with direct effects", "Section 2.3, θ₁", "Section 2.3, θ₂"]
    readings: []
  - label: "Section 3.2, S-mediated ATE"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{$S$-mediated ATE} In the presence of direct effects, it is no longer the case that ATEs on $Y$ are given by ATEs on $S$ times $\beta$, as $S$ no longer mediates the effect of the treatment fully. Still, $\beta$, which coincides with the OLS estimand $\theta_1(\Lambda_K)$, has a causal interpretation under the linear structural model. Let us introduce the potential outcomes $S(t,a)$ and $Y(t,a,s)$ generated by the structural model (that is, the random variables obtained by setting $T=t,A=a,S=s$ in the above equations and independently sampling $U$ and the error terms). It holds that the natural indirect effect on $Y$ through $S$ is given by
      \begin{align}
          &E[Y(K+1, a, S(K+1, 1)) - Y(K+1, a, S(K+1, 0)]\\
          &= E[ S(K+1, 1) - S(K+1, 0)] \beta \\
          &= (E[S \mid T=K+1, A=1] - E[S \mid T=K+1, A=0]) \theta_1(\Lambda_K),
      \end{align}
      for either $a\in\{0,1\}$.
      That is, we can identify from the population distribution of historical experiments a proxy $h(S) = \theta_1(\Lambda_K)S$ such that in a new experiment, the ATE on $h(S)$ equals the part of the effect of the intervention on $Y$ that is mediated by $S$.
    inherits: ["Section 3.2, linear model with direct effects"]
    depends_on: ["Section 3.2, Λ_K under INSIDE", "Section 2.3, θ₁"]
    readings: []
  - label: "Section 3.3, NPIV model"
    kind: "definition"
    source: "own"
    statement: |
      Relaxing the assumption of linearity, we now consider the following nonparametric IV model:
      \begin{align}
          S &= \mu_S(T) + \pi_S(T) A + \eta \\
          Y &= \mu_Y(T) +  h(S) + \epsilon,
      \end{align}
      where $E[\eta \mid A, T] = 0$ and $E[\epsilon \mid A, T] = 0$.
    inherits: []
    depends_on: ["Section 2.1, data"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Small effects]\label{asm:small_effects}
          $\left\lVert \pi_S(t) \right\rVert_\infty \leq \epsilon$ for every $t \in [K]$ for some $\epsilon >0$.
      \end{assumption}
    inherits: ["Section 3.3, NPIV model"]
    depends_on: []
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Bounded Hessian]\label{asm:bounded_hessian}
          $h$ is twice-differentiable and $\left\lVert \nabla^2 h \right\rVert \leq M$ for some $M >0$, where the norm is the nuclear norm.
      \end{assumption}
    inherits: ["Section 3.3, NPIV model"]
    depends_on: []
    readings: []
  - label: "Proposition 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
          Suppose that Assumptions 1-2 hold. Then,
          \begin{align}
              \theta_1(\Lambda_K) =& \left(\sum_{t=1}^K \pi_S(t) \pi_S(t)^\top \right)^{-1} \sum_{t=1}^K  \pi_S(t) \pi_S(t)^\top E[\nabla h(S(t,0))] \\
              &+ O(M \epsilon),
          \end{align}
      where $S(t,0)$ is the potential outcome generated by the structural model under the control treatment in experiment $t$.
      \end{proposition}
    inherits: ["Section 3.3, NPIV model", "Assumption 1", "Assumption 2", "Section 2.2, Λ_K"]
    depends_on: ["Section 2.3, θ₁"]
    readings:
      - choice: "The quantities over which the O(M epsilon) remainder is uniform"
        reading: "The constant does not depend on epsilon or M"
        evidence: "This is what the notation asserts. No condition on the conditioning of the first-stage effects is printed (finding 2)."
  - label: "Section 4.1, naive estimator"
    kind: "definition"
    source: "own"
    statement: |
      In what follows, we will concatenate the variables $S$ and $Y$ in the vector $D = [Y, S]$ and also write $\tau(t)=[\tau_Y(t),\tau_S(t)]$.
      \begin{align}
          \widehat \Sigma_K = \frac{1}{K} \sum_{t=1}^K \widehat \tau(t) \widehat \tau(t)^\top - \left(\frac{1}{K} \sum_{t=1}^K \widehat \tau(t)\right) \left(\frac{1}{K} \sum_{t=1}^K \widehat \tau(t)\right)^\top,
      \end{align}
      with $\widehat \tau(t) = \frac{1}{n/2} \sum_{i=1: A_i=1, T_i=t} D_i - \frac{1}{n/2} \sum_{i=1: A_i=0, T_i=t} D_i$.
    inherits: []
    depends_on: ["Section 2.1, data"]
    readings: []
  - label: "Section 4.1, naive estimator bias"
    kind: "result"
    source: "own"
    statement: |
      What is the target estimand of $\widehat \Sigma_K$? The total variance formula yields that:
      \begin{align}
          E \widehat \Sigma_K = \Lambda_K + \frac{4}{n} \bar\Omega_K,
      \end{align}
      where
      \begin{align}
          \bar\Omega_K =& \frac{1}{K} \sum_{t=1}^K  \frac{\Omega_{t,1} + \Omega_{t,0}}{2}
      \end{align}
      and $\Omega_{t,a} = \mathrm{Cov}(D \mid T=t, A=a)$ is the within-cell covariance matrix of $D$. In other words, $4 \bar\Omega_K / n$ is the covariance of the unit-level sampling variance, or ``noise.''
    inherits: ["Section 2.1, data", "Section 2.2, Λ_K"]
    depends_on: ["Section 4.1, naive estimator"]
    readings:
      - choice: "What the expectation is over"
        reading: "Unit outcomes and the within-experiment assignment, with the K experiments and their true effects fixed"
        evidence: "Lambda_K is defined from the K fixed true effects, and the text calls the second term sampling noise."
  - label: "Section 4.1, 2SLS equivalence"
    kind: "result"
    source: "own"
    statement: |
      Since the two-stage least squares estimator under a categorical instrument equals OLS on the group means, it holds that
      $\widehat \beta$ is 2SLS with
      \begin{itemize}
          \item dependent variable $(2A-1) Y$,
          \item endogenous variable $(2A-1) S$,
          \item instrument $T$.
      \end{itemize}
    inherits: []
    depends_on: ["Section 4.1, naive estimator", "Section 2.3, θ₁"]
    readings: []
  - label: "Section 4.2, jackknife estimator"
    kind: "definition"
    source: "own"
    statement: |
      We propose an estimator of $\Lambda_K$ inspired by the JIVE estimator \cite{angrist1999jackknife}. Consider the transformed vector $\widetilde D = 2(2A - 1) D$. Observe that $E[\widetilde D \mid T = t]  =\tau(t)= E[D \mid T=t, A=1] - E[E \mid T=t, A=0]$.

      For any $t,a,i$, let
      \begin{align}
          \widehat \tau(t) = \frac{1}{n} \sum_{i:T_i  = t} \widetilde D_i \qquad \text{and} \qquad \widehat \tau_{-i}(t) = \frac{1}{n-1} \sum_{\substack{j \neq i \\ T_j = t}} \widetilde D_j
      \end{align}
      be the estimated ATE on $D$ in experiment $t$, and its counterpart that leaves out observation $i$. Let
      \begin{align}
          \widehat\Lambda_2 (t) = \frac{1}{n} \sum_{i: T_i = t} \widehat \tau_{-i}(t) \widetilde D_i ^\top
      \end{align}
      be the Jackknifed second-order moments matrix in experiment $t$, and let
      \begin{align}
          \widehat \Lambda_K^{\mathrm{JK}} = \frac{1}{K} \sum_{t=1}^K \widehat\Lambda_2 (t) - \left(\frac{1}{K} \sum_{t=1}^K \widehat \tau(t)\right) \left( \frac{1}{K} \sum_{t=1}^K \widehat \tau(t) \right)^\top
      \end{align}
      be the Jackknifed covariance matrix.
    inherits: []
    depends_on: ["Section 2.1, data", "Section 4.1, naive estimator"]
    readings: []
  - label: "Section 4.2, jackknifed second moment"
    kind: "result"
    source: "own"
    statement: |
      It is immediate that the Jackknifed second-order moment matrix is an unbiased estimate of the second-order moment matrix of the true treatment effects.
    inherits: ["Section 2.1, data"]
    depends_on: ["Section 4.2, jackknife estimator"]
    readings:
      - choice: "The assignment design under which unbiasedness is claimed"
        reading: "The design of Section 2.1 with n/2 units per arm"
        evidence: "It is the only design the paper gives for the K experiments. Under independent Bernoulli(1/2) assignment the second moment would be unbiased (finding 1)."
  - label: "Proposition 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}
          Suppose that $\max_{t,a}\left\lVert \Omega_{t,a} \right\rVert \leq M$ for some $M >0$, where the norm is any matrix norm. Then $E[\widehat \Lambda_K^{\mathrm{JK}}] = \Lambda_K + O(M/N)$.
      \end{proposition}
    inherits: ["Section 2.1, data", "Section 2.2, Λ_K"]
    depends_on: ["Section 4.2, jackknife estimator", "Section 4.2, jackknifed second moment"]
    readings:
      - choice: "What the O(M/N) constant may depend on"
        reading: "It does not depend on M, K, n, or the outcome means"
        evidence: "The text before the proposition says the bias scales with the total number of units, not the units per experiment."
  - label: "Section 4.2, consistency corollary"
    kind: "result"
    source: "own"
    statement: |
      As a corollary, if it admits a probability limit, the plug-in estimator $\theta_i(\widehat \Lambda_K^{\mathrm{JK}})$ for either $i =1$ or $i=(2,\Psi)$ is a consistent estimator of the parameter $\theta_i(\Lambda_K)$ as the number of experiments grows, $K \to \infty$, even as the size of each experiment remains fixed. The former is equivalent to the JIVE estimator, while the latter is equivalent to the estimator proposed in \cite{hahn2004estimation}.
    inherits: ["Section 2.1, data"]
    depends_on: ["Proposition 2", "Section 2.3, θ₁", "Section 2.3, θ₂"]
    readings: []
  - label: "Section 4.3, homoskedasticity"
    kind: "assumption"
    source: "own"
    statement: |
      In this section and the next, we assume a common noise covariance matrix $\Omega$ across all experiments and treatment arms, that is, $\Omega_{t,a} = \Omega$ for every $t,a$. We will further assume that we know $\Omega$ to a high relative precision.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 4.3, LIMLK"
    kind: "result"
    source: "own"
    statement: |
      Under the homoskedasticity assumption, the total covariance formula yields that
      \begin{align}
          E\widehat \Sigma_K = \Lambda_K + \frac{4}{n} \Omega.
      \end{align}
      Under known $\Omega$, we can multiply $\widehat \Sigma_K$ on both sides by $\Omega^{-1/2}$ to obtain a transformed $\Lambda_K$ plus isotropic noise:
      \begin{align}
          E\Omega^{-1/2}\widehat \Sigma_K \Omega^{-1/2} = \Omega^{-1/2}\Lambda_K\Omega^{-1/2} + \frac{4}{n} I_G.
      \end{align}
      Because adding a multiple of the identity to a matrix does not affect its eigenvectors nor the rank of their corresponding eigenvalues, the smallest eigenvector of $\Omega^{-1/2}\Lambda_K\Omega^{-1/2}$ is the smallest eigenvector of $E\Omega^{-1/2}\widehat \Sigma_K \Omega^{-1/2}$ (where by smallest eigenvector we mean an eigenvector assoicated with the smallest eigenvalue). Denote this eigenvector by $\widetilde \gamma_K$. Because $\Lambda_K$ and $\Omega$ both have non-negative eigenvalues, applying the transformation $\Omega^{-1/2}$ also does not affect the ordering of their eigenvectors, so we can recover the smallest eigenvector of $\Lambda_K$ by applying $\Omega^{-1/2}$ to $\widetilde \gamma_K$. Denote by $\widehat \gamma_K$ the result of this procedure applied to the estimate $\widehat \Sigma_K$ itself (that is, rather than its unknown expectation), and let $\widehat \theta^{LIMLK} = -\widehat \gamma_{K,S} / \widehat \gamma_{K,Y}$. Under the existence of the appropriate probability limits, $\widehat \theta^{LIMLK}$ is a consistent estimate of $\theta_{2,\Omega}(\Lambda_K)$.

      As our notation suggests, $\widehat \theta^{LIMLK}$ is equal to the LIMLK (LIML with Known noise covariance matrix) estimate with dependent variable $\widetilde Y= 2(2A-1)Y$, endogenous predictors $\widetilde S = 2(2A-1)S$, and instrument $T$. (This can be observed directly from the definition of LIMLK \cite{anderson2009limited}.)

      As the smallest eigenvector of the covariance matrix of observations is the statistical target of Total Least Squares (TLS), the procedure we just described, and thus LIMLK, can be implemented by: (1) transforming the observations by applying $\Omega^{-1/2}$, (2) running TLS in the transformed space, and (3) transforming the smallest eigenvector obtained from TLS by applying $\Omega^{-1/2}$.  We illustrate this procedure visually in Section~\ref{sec:simulations}.
    inherits: ["Section 4.3, homoskedasticity", "Section 2.1, data"]
    depends_on: ["Section 4.1, naive estimator", "Section 2.3, θ₂"]
    readings: []
  - label: "Section 4.4, TC estimator"
    kind: "definition"
    source: "own"
    statement: |
      Under known $\Omega$, there is a perhaps more straightforward estimation procedure for $\Lambda_K$: subtract $(4/n) \Omega$ from $\widehat \Sigma_K$. Formally, letting $\widehat \Lambda_K^{\mathrm{TC}} = \widehat \Sigma_K - (4/n) \Omega$ (where TC stands for Total Covariance)
    inherits: ["Section 4.3, homoskedasticity"]
    depends_on: ["Section 4.1, naive estimator"]
    readings: []
  - label: "Section 4.4, TC unbiasedness"
    kind: "result"
    source: "own"
    statement: |
      we have that
      \begin{align}
          E \widehat \Lambda_K^{\mathrm{TC}}  = \Lambda_K,
      \end{align}
      and therefore, under the existence of the appropriate probability limits, the plug-in estimator $\theta_i(\widehat \Lambda_K^{\mathrm{TC}})$, for either $i =1$ or $i=(2,\Psi)$, provides a consistent estimator for $\theta_i(\Lambda_K)$.  In particular, when either $S$ fully mediates the effect of $A$ on $Y$ (no direct effects) or when direct effects follow the INSIDE assumption, we can consistently estimate the structural parameter $\beta$ with $\theta_1(\widehat \Lambda_K^{\mathrm{TC}})$.
    inherits: ["Section 4.3, homoskedasticity", "Section 2.1, data"]
    depends_on: ["Section 4.4, TC estimator", "Section 2.3, θ₁", "Section 2.3, θ₂"]
    readings: []
  - label: "Section 4.4, k-class identity"
    kind: "result"
    source: "own"
    statement: |
      \paragraph{Connection with IV-estimators.} Defining the matrix of centered observations  $\widetilde D^0 = [\widetilde Y^0, \widetilde S^0]$ as $\widetilde D^0 = D (I -N^{-1} \bm{1} \bm{1}^\top) \widetilde D$, and using the empirical within-experiment covariance for $\Omega$, we can readily check that
      \begin{align}
          \theta_1(\widehat \Lambda_K^{\mathrm{TC}}) = \frac{ (\widetilde S^0)^\top (I -  (1 + 4/n) M_T) \widetilde Y^0}{(\widetilde S^0)^\top (I -  (1 + 4/n) M_T) \widetilde S^0}, \label{eq:k-class}
      \end{align}
      with $M_T = I - P_T$, $P_T = \widetilde{T} (\widetilde{T}^\top \widetilde{T})^{-1} \widetilde{T}^\top$, and  $\widetilde T$ is the $N \times K$ matrix of one-hot encodings of experiment membership $T$ (that is $\widetilde T_{i,t} = \bm{1}\{ T_i = t \}$). One might recognize from \eqref{eq:k-class} that $\theta_1(\widehat \Lambda_K^{\mathrm{TC}})$ is a so-called $k$-class IV estimator, with $k = 1 + 4 / n$.
    inherits: ["Section 4.3, homoskedasticity", "Section 2.1, data"]
    depends_on: ["Section 4.4, TC estimator", "Section 2.3, θ₁"]
    readings:
      - choice: "Which variable's within-experiment covariance estimates Omega"
        reading: "The text does not say; Omega is defined in Section 4.1 as the within-cell covariance of D"
        evidence: "The identity depends on the choice, so it is finding 4 and not a reading."
  - label: "Section 5"
    kind: "result"
    source: "own"
    statement: |
      As Figure \ref{fig:no-direct-effects} shows, the naive estimator is heavily biased.  LIMLK and TC are substantially much more accurate than the naive estimator.  The relative accuracy of LIMLK and TC is more apparent for $\beta_1$, which has the greater distortion from the unit-level covariance.  Without direct effects, LIMLK is more efficient compared to TC, with a considerably smaller standard error at smaller values of $n$.

      However, LIMLK is highly sensitive to the assumption of no direct effects.  As Figure \ref{fig:direct-effects} shows, when we introduce direct effects, LIMLK is clearly inconsistent for $\beta$.  In contrast, TC is robust and remains consistent for $\beta$.
    inherits: []
    depends_on: ["Section 4.1, naive estimator bias", "Section 4.3, LIMLK", "Section 4.4, TC estimator"]
    readings: []
  - label: "Section 6"
    kind: "result"
    source: "own"
    statement: |
      In the bottom panel of Figure~\ref{fig:netflix}, we plot the absolute bias of the observed covariance between the Short- and Long-term Metrics at various subsample sizes, using as ground truth the TC-corrected covariance across non-downsampled experiments.  We also plot the absolute bias of the TC-corrected covariance for comparison.  The median absolute bias reduction from applying our TC estimator is substantial --- approximately 63\%.
    inherits: []
    depends_on: ["Section 4.4, TC estimator"]
    readings: []
symbols:
  - name: "n"
    meaning: "Units per experiment (N = Kn); Section 2.1 also calls it the units per arm"
  - name: "Λ_K"
    meaning: "Covariance of the true ATEs over the K experiments, divisor K (Section 2.2)"
  - name: "Ω_{t,a}, Ω̄_K"
    meaning: "Within-cell covariance of D, and its average over experiments and arms (Section 4.1); Sections 4.3 and 4.4 assume a common Ω"
  - name: "D̃"
    meaning: "2(2A - 1)D (Section 4.2)"
  - name: "τ̂(t)"
    meaning: "Difference in arm means of D (Section 4.1), rewritten as the average of D̃ (Section 4.2)"
  - name: "D̃⁰"
    meaning: "Printed as D(I - N^{-1} 1 1^T) D̃ (Section 4.4); read as the column-centred D̃"
  - name: "ε"
    meaning: "A structural error in Sections 3.1 to 3.3, and the bound on the first-stage effects in Assumption 1"
  - name: "M"
    meaning: "Hessian bound in Assumption 2, noise covariance bound in Proposition 2, and M_T = I - P_T in Section 4.4"
```

## Setting as formalized

- **Moments** (`Moments.lean`). A `UnitModel` is a family of pairs `(Xᵤ, Yᵤ)` of square-integrable
  real random variables on any measure space, uncorrelated across distinct units
  (`UnitModel.ofIndep` derives this from pairwise independence). `X` is metric `g` and `Y` metric
  `h` of `D = [Y, S]`, so every matrix identity is proved entry by entry. The master identity
  `integral_lin_mul_lin` gives `E[(∑ aᵤXᵤ)(∑ bᵥYᵥ)]` for any weights; every moment below is a
  corollary of it or of `integral_offDiag'` (leave-one-out sums).
- **The design** (`Estimators.lean`). The paper's units are independent given the assignment
  (§2.1), so I condition on it: a unit is a cell label `(t, a, j) : Fin K × Bool × Fin m`, with
  `m = n/2` units per arm. A `CellModel` adds cell means `μX t a`, `μY t a` and within-cell
  covariances `Ωc t a = Ω_{t,a}[g, h]`, heteroskedastic in general. Because every result holds for
  every assignment with `m` per arm, it holds unconditionally under complete randomization.
- `tauHat` is `τ̂(t) = n⁻¹ ∑ D̃ᵢ` (treated mean minus control mean); `sigmaHat` is `Σ̂_K`,
  `tcHat` is `Λ̂ᵀᶜ_K`, `tauLoo` is `τ̂₋ᵢ(t)`, `lam2Hat` is `Λ̂₂(t)`, `jkHat` is `Λ̂ᴶᴷ_K`, and
  `cfHat` is the split-sample estimator. `CellModel.LamK` is `Λ_K[g, h]`.
- **Identification algebra** (`Identification.lean`) is deterministic: `covK` is the divisor-`K`
  covariance over experiments, `lamSS`, `lamSY`, `lamYY` are the blocks of `Λ_K` built from the
  true ATE vectors, and `theta1` is `Λ_SS⁻¹ Λ_SY` with Mathlib's matrix inverse.
- **The structural models** (`Structural.lean`). A `LinExperiment` is one experiment under §3.2's
  equations on its own probability measure (its superpopulation), with the arm `A` independent of
  `U`, `E[η | U, A] = 0`, and `E[ε | S, U, A] = 0`; §3.1 is `π_Y = 0`. `armMean` is `E[Z | A = a]`,
  `tauS` and `tauY` are the differences in arm means, and `Sdo`, `Ydo` are the potential outcomes
  `S(t, a)` and `Y(t, a, s)`. The relation `τ_Y(t) = τ_S(t)ᵀβ + π_Y(t)` is a theorem (`tauY_eq`).
- **`θ₂,Ψ`** is `IsTheta2`: `θ = −γ_S/γ_Y` for a generalized eigenvector at the smallest `κ ≥ 0` that
  has one, with `γ_Y ≠ 0`.
- **Proposition 1** (`NPIVModel.lean`) is for one secondary metric. An `NPIVExperiment` is one
  experiment under §3.3's equations with `A` independent of `η`, which the paper's proof uses
  ("the randomization of `A`"). The Taylor bound is proved, not assumed.
- **Counterexamples and centring for the jackknife** are in `Jackknife.lean`, and `θ₂` on an indefinite
  matrix is in `Theta2.lean`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.2 | `Λ_K` | definition | `CellModel.LamK`, `covK`, `lamSS`, `lamSY`, `lamYY` |
| §2.3 | `θ₁ = Λ_SS⁻¹Λ_SY` | definition | `theta1` |
| §2.3 | `θ₂,Ψ`, smallest `κ ≥ 0` | definition; jumps off the semidefinite cone (finding 6, minor) | `IsTheta2`, `isTheta2_nearSingular` |
| §3.1 | `β = θ₁(Λ_K) = θ₂,Ψ(Λ_K)` with no direct effects | correct | `theta1_eq_beta`, `theta2_eq_beta`, `lam_kernel_witness` |
| §3.1 | error conditions `E[η \| S, U, A] = 0` | degenerate (finding 7, minor) | none |
| §3.1 | `h(S) = θᵢ(Λ_K)S` is a surrogate index | correct | `surrogate_index` |
| §3.2 | `Λ_K` block form and `θ₁ = β` under INSIDE `π_YᵀΠ_S = 0` | false; holds under centred INSIDE (finding 3) | `inside_counterexample`, `inside_counterexample_value`, `theta1_eq_add`, `theta1_eq_iff`, `lam_inside` |
| §3.2 | `θ₂,Ψ ≠ β` in general with direct effects | correct | `not_isTheta2_of_direct` |
| §3.2 | `S`-mediated ATE equals the ATE on `θ₁ᵀS` | false; holds under centred INSIDE (finding 3) | `mediated_counterexample`, `mediated_ate` |
| Assumptions 1 and 2 | small effects, bounded Hessian | hypotheses | `hπ`; `hd1`, `hd2`, `hH` of `prop1_centred` |
| Proposition 1 | `θ₁ = (∑ππᵀ)⁻¹∑ππᵀE∇h + O(Mε)` | false; repaired for one secondary metric (finding 2) | `uncentred_lead_counterexample`, `prop1_centred`, `centred_lead_negative_weight` |
| §4.1 | `E Σ̂_K = Λ_K + (4/n)Ω̄_K` | factor `1 − 1/K` missing (finding 5) | `integral_tauHat_mul`, `integral_sigmaHat` |
| §4.1 | naive `β̂` is 2SLS | not formalized | none |
| §4.2 | `E Λ̂₂(t) = τ(t)τ(t)ᵀ` | false with fixed arm sizes (finding 1) | `integral_lam2Hat`, `lam2_counterexample`; repairs `integral_lam2HatC`, `integral_cfHat`, `integral_cfHat_cell` |
| Proposition 2 | `E Λ̂ᴶᴷ_K = Λ_K + O(M/N)` | false; exact formula, repaired under centring (finding 1) | `integral_jkHat`, `jk_no_uniform_bound`, `abs_integral_jkHat_sub_le`, `integral_jkHatC` |
| §4.2 | `θᵢ(Λ̂ᴶᴷ_K)` consistent as `K → ∞` | false for `i = 1` (finding 1) | `jk_theta1_inconsistent` |
| §4.3 | LIMLK = TLS on `Ω^{-1/2}`-transformed scatter | conclusion stands (finding 7, nit) | none |
| §4.4 | `E Λ̂ᵀᶜ_K = Λ_K` | off by `−(4/N)Ω` (finding 5) | `integral_tcHat`, `integral_tcHat_fixed` |
| §4.4 | `k`-class identity, `k = 1 + 4/n` | needs `Ω̂` from `D̃` (finding 4) | Python only |
| §5 and §6 | simulations, Netflix application | not formalized | none |

## Findings

### 1. The jackknifed second moment is biased with fixed arm sizes (major)

§4.2 defines `D̃ = 2(2A − 1)D`, `τ̂₋ᵢ(t) = (n − 1)⁻¹ ∑_{j ≠ i} D̃ⱼ` and
`Λ̂₂(t) = n⁻¹ ∑ᵢ τ̂₋ᵢ(t) D̃ᵢᵀ = (n(n − 1))⁻¹ ∑_{i ≠ j} D̃ⱼD̃ᵢᵀ`, and says "It is immediate that the
Jackknifed second-order moment matrix is an unbiased estimate" of `τ(t)τ(t)ᵀ`. That holds when the
`D̃ᵢ` are independent with mean `τ(t)`, as under independent Bernoulli(1/2) assignment. The design
has fixed arm sizes: §2.1 assigns units completely at random to cells, and §4.1's `τ̂` divides each
arm sum by `n/2`. (§2.1 does not itself state `n/2`; it attributes the dependence between
observations to the fixed `n` per experiment.) Given the assignment,
`E D̃ⱼD̃ᵢᵀ = 4(2Aⱼ − 1)(2Aᵢ − 1) μ_{Aⱼ} μ_{Aᵢ}ᵀ` for `i ≠ j`, and summing over the `n(n − 1)` ordered
pairs, of which `n(n − 2)/2` are in the same arm, gives

`E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`

(`integral_offDiag'`, `integral_lam2Hat`). Same-arm pairs contribute `+4μₐμₐᵀ` and cross-arm pairs
`−4μ₁μ₀ᵀ`, and same-arm pairs are slightly rarer than under independent assignment, so the level
`μₜ₁ + μₜ₀` leaks in.

Consequences, all proved in Lean:

- `E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K − K⁻¹ ∑ₜ (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)` (`integral_jkHat`). The
  middle term is the `O(M/N)` of Proposition 2; the last term is `O(‖μ‖²/n)`, is not controlled by
  the bound `M` on `Ω`, and does not shrink with `K`.
- Counterexample. Every unit has `Y = 1`; `S = 1` in control; in treatment `S = 2` in every other
  experiment and `S = 1` in the rest; there is no unit-level noise. This is §3.1's model with
  `β = 0`, and `Λ_SS = 1/4` for even `K`, as the paper's standing assumption of positive
  definiteness requires. Then `Λ̂ᴶᴷ_SS = 1/4 − 13/(2(n − 1))` and `Λ̂ᴶᴷ_SY = −5/(n − 1)`
  (`altModel_jk`).
  - In an experiment with means 2 and 1 and `n = 100`, `τ² = 1` but `E Λ̂₂ = 10/11`
    (`lam2_counterexample`).
  - `Ω = 0` satisfies Proposition 2's bound for every `M > 0`, so no constant `C` gives
    `|E Λ̂ᴶᴷ_K − Λ_K| ≤ CM/N` (`jk_no_uniform_bound`).
  - For `n = 100`, `Λ̂ᴶᴷ_SS = 73/396` and `Λ̂ᴶᴷ_SY = −5/99`, so `θ₁(Λ̂ᴶᴷ_K) = −20/73` for every even
    `K`, against `θ₁(Λ_K) = β = 0` (`jk_theta1_inconsistent`; in general `−20/(n − 27)`). The
    estimator is not random here, so along even `K` it has a limit and the limit is wrong. The
    corollary covers `i = 1` and `i = (2, Ψ)`; only `i = 1` is refuted.
- `jk_counterexample` gives the simpler value `E Λ̂ᴶᴷ_K = −4c²/(n − 1)` for constant outcomes `c`.
  There `Λ_SS = 0`, which the paper excludes, so it is not used as the counterexample.
- For metrics whose mean is comparable to their standard deviation, this bias is of the same size
  as the naive estimator's `(4/n)Ω̄` that the jackknife was meant to remove.

**Bernoulli assignment.** With `n` units per experiment and independent Bernoulli(1/2) arms, `Λ̂₂(t)`
is unbiased, but `E Λ̂ᴶᴷ_K − Λ_K = −N⁻¹ avg_t[4Ω̄_t + (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ]`. This vanishes as
`K → ∞`, so the level bias above is gone, but a bound in `M` alone still fails. Derived by hand;
checked exactly for `K = 1`, `n = 3`. Not in Lean.

Repairs, all proved in Lean:

- Centre the outcomes at the true experiment means. Then the bias is at most `4M/N`
  (`abs_integral_jkHat_sub_le`), and `integral_jkHat` gives it exactly as `−(4/N)Ω̄_K`. This is an
  oracle repair.
- Centre at each experiment's pooled sample mean, which is feasible. The estimated ATEs do not
  change, and `E Λ̂₂(t) = τ(t)τ(t)ᵀ + (4/n)Ω̄_t/(n − 1)` (`integral_lam2HatC`), so
  `E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K + 4Ω̄_K/(n(n − 1))` (`integral_jkHatC`). The remaining term is `O(M/n²)`
  and free of the outcome level, but it does not vanish in `K`, so the `O(M/N)` rate still fails
  when `K` is much larger than `n`. (An earlier version of this note said that sample-mean centring
  leaves an `O(1/n)` bias. That was wrong.)
- Use a split-sample product. If `τ̂⁽¹⁾(t)` and `τ̂⁽²⁾(t)` are differences in arm means over two
  disjoint folds of experiment `t`, then `E τ̂⁽¹⁾_g τ̂⁽²⁾_h = τ_g τ_h` exactly, because the folds share
  no unit (`integral_lin_mul_lin_disjoint`). The estimator
  `(1 − 1/K) K⁻¹ ∑ₜ τ̂⁽¹⁾(t)τ̂⁽²⁾(t)ᵀ − K⁻² ∑_{s ≠ t} τ̂(s)τ̂(t)ᵀ` is exactly unbiased for `Λ_K` under
  heteroskedastic noise and uncentred outcomes (`integral_cfHat`; with folds of `r` units per arm,
  so an even number of units per arm, `integral_cfHat_cell`).

Severity: major. The jackknife is one of the paper's three proposed estimators, and under the
paper's design its central property fails, and with it consistency in `K`.

### 2. Proposition 1 is false as stated (moderate)

The proof writes `θ₁(Λ_K) = (∑ τ_Sτ_Sᵀ)⁻¹ ∑ π_S E[h(S(t,0) + π_S) − h(S(t,0))]`, replacing the
centred covariances in `Λ_K` with uncentred sums. These agree if the effects average to zero across
experiments, not in general. Counterexample (`uncentred_lead_counterexample`, Lean): one secondary
metric, `K = 2`, `η = 0`, `S(t, 0) = μₜ` with `μ = (0, 1)`, `π = (ε, 2ε)`, `h(s) = s²/2` (`M = 1`).
Then `τ_Y(t) = πₜμₜ + πₜ²/2`, `θ₁ = Cov_K(π, τ_Y)/Var_K(π) = 2 + 3ε/2`, but the printed leading term is
`(ε²·0 + 4ε²·1)/(5ε²) = 4/5`. The gap `6/5 + 3ε/2` tends to `6/5` as `ε → 0`, so it is not `O(Mε)`.

There is a second gap: even with centred moments the remainder is `Λ_SS⁻¹ Cov_K(π, r)` with
`|rₜ| ≤ Mπₜ²/2`, and the bound `O(Mε)` needs `Λ_SS ≳ ε²`, a lower bound on the spread of the
first-stage effects. The proof's last line skips this.

Repair (`prop1_centred`, Lean, one secondary metric): under the model of §3.3 with `A` randomized,
`h` twice differentiable, `|h''| ≤ M`, `|π_S(t)| ≤ ε`, and `Var_K(π_S) ≥ cε²`,
`|θ₁ − Cov_K(π, πg)/Var_K(π)| ≤ Mε/c` with `gₜ = E h'(S(t, 0))`. The Taylor step
`|τ_Y(t) − πₜgₜ| ≤ Mπₜ²/2` is proved (`abs_taylor_two_le`, `NPIVExperiment.tauY_taylor`). The vector
case, which needs a lower bound on the smallest eigenvalue of `Λ_SS`, is not formalized.

The repaired leading term is not the "instrument-strength-weighted average of the expected
gradient" that the paper describes. Its weights are proportional to `(πₜ − π̄)πₜ`, which can be
negative: with `μ = (1, 0)`, `π = (ε, 2ε)`, and `h(s) = s²/2` the gradients are 1 and 0, but the
leading term is `−1` and `θ₁ = −1 + 3ε/2` (`centred_lead_negative_weight`, Lean).

The proof also drops the factor `1/2` from the second-order term (nit, by hand).

Severity: moderate. The leading term changes, and the reading of `θ₁` as a weighted average of
gradients fails unless the first-stage effects average to zero, but the estimators do not depend
on it.

### 3. The printed INSIDE condition does not identify `β` (moderate)

§3.2 writes INSIDE as `π_Yᵀ Π_S = 0` and then gives `Λ_K` with zero off-diagonal blocks in the
direct-effect part, concluding `θ₁(Λ_K) = β`. The off-diagonal block is
`Cov_K(Π_S, π_Y) = K⁻¹ Π_Sᵀπ_Y − Π̄_S π̄_Y`, so uncentred orthogonality leaves `−Π̄_S π̄_Y`. In
general `θ₁(Λ_K) = β + Λ_SS⁻¹ Cov_K(Π_S, π_Y)` (`theta1_eq_add`), and `θ₁ = β` iff
`Cov_K(Π_S, π_Y) = 0` (`theta1_eq_iff`). Counterexample (`inside_counterexample`,
`inside_counterexample_value`): `K = 3`, `Π_S = (1, 2, 3)`, `π_Y = (2, −1, 0)`; then
`π_YᵀΠ_S = 0` but `Cov_K = −2/3`, `Var_K(Π_S) = 2/3`, and `θ₁ = β − 1`. Under centred INSIDE the
printed block form holds: `Λ_SY = Λ_SS β` and `Λ_YY = βᵀΛ_SSβ + Var_K(π_Y)` (`lam_inside`). All of
this is proved in Lean.

The slip carries into later claims.

- **The `S`-mediated ATE (§3.2).** The first equality, that the natural indirect effect is
  `E[S(1) − S(0)]ᵀβ`, needs no INSIDE condition (`natural_indirect_effect`). The second replaces `β`
  by `θ₁(Λ_K)`. With the three experiments above and a new one with first-stage effect 1, the natural
  indirect effect is `β` but `τ_S θ₁(Λ_K) = β − 1` (`mediated_counterexample`). Under centred INSIDE
  the claim holds (`mediated_ate`). Both are in Lean.
- **Consistency for `β` (§4.4, §5, and the Conclusion).** §4.4 says that `θ₁(Λ̂ᵀᶜ_K)` estimates `β`
  consistently under INSIDE, §5 repeats it, and the Conclusion drops INSIDE altogether. Repeating the
  three experiments keeps `π_YᵀΠ_S = 0` and `θ₁(Λ_K) = β − 1` for every `K` (exact check), so an
  estimator consistent for `θ₁(Λ_K)` tends to `β − 1`. The last step is by hand.

The Mendelian-randomization INSIDE assumption the paper cites is independence, whose sample
analogue is zero covariance, so the intent is clear; the printed formula is the error. The same
display writes `Λ_SS,K = Π_SᵀΠ_S/K − 1ᵀΠ_SΠ_Sᵀ1/K²`, whose second term is a scalar; it should be
`Π_Sᵀ11ᵀΠ_S/K²` (nit).

Severity: moderate. A reader who checks the printed orthogonality on data with nonzero mean effects
would conclude `θ₁ = β` when it is not.

### 4. The `k`-class identity does not reproduce TC (moderate)

§4.4 claims `θ₁(Λ̂ᵀᶜ_K) = S̃⁰ᵀ(I − (1 + 4/n)M_T)Ỹ⁰ / S̃⁰ᵀ(I − (1 + 4/n)M_T)S̃⁰` "using the
empirical within-experiment covariance for `Ω`", where `M_T` removes experiment means. Since
`D̃⁰ᵀP_TD̃⁰ = NΣ̂_K`, the right side is `θ₁` of `Σ̂_K − (4/n)W/N` with `W = D̃⁰ᵀM_TD̃⁰`, the
within-experiment scatter of `D̃ = 2(2A − 1)D`. Within experiment `t`, treated and control rows of
`D̃` have means `2D̄ₜ₁` and `−2D̄ₜ₀`, so `W/N` estimates `4Ω̄ + (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ` averaged
over experiments, not `Ω`. With `Ω̂` the within-cell covariance of `D` (divisor `N`), TC is
`N⁻¹ D̃⁰ᵀ(P_T − n⁻¹M_{T×A})D̃⁰`, with the projection on experiment-by-arm cells and coefficient
`1/n`. Checked exactly in Python on random rational data (`K = 3`, `m = 2`): the printed form and
TC differ, the corrected projection form equals TC, and adding a constant to every outcome changes
the printed `k`-class estimate but not TC. The definition `D̃⁰ = D(I − N⁻¹11ᵀ)D̃` is also garbled
(nit). The algebra is by hand and not in Lean (projection matrices).

Severity: moderate. The claimed equivalence is a practical recipe; implementing it as printed
gives a level-dependent estimator that subtracts about four times the noise.

### 5. The naive bias and TC unbiasedness are off by `1 − 1/K` (minor)

`Cov(τ̂(t)) = (4/n)Ω̄_t` (`integral_tauHat_mul`), and the second term of `Σ̂_K` contributes
`−K⁻² ∑ₜ (4/n)Ω̄_t`, so `E Σ̂_K = Λ_K + (1 − 1/K)(4/n)Ω̄_K` (`integral_sigmaHat`), not
`Λ_K + (4/n)Ω̄_K`. `Λ_K` uses divisor `K` and the `τ(t)` are fixed, so no divisor change fixes
this. Under homoskedasticity, `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω` with `N = Kn` (`integral_tcHat`), and
`Σ̂_K − (1 − 1/K)(4/n)Ω` is exactly unbiased (`integral_tcHat_fixed`). The §4.3 display
`E Ω^{-1/2}Σ̂_KΩ^{-1/2} = Ω^{-1/2}Λ_KΩ^{-1/2} + (4/n)I` has the same slip; the noise is still
isotropic, so the LIMLK argument is unaffected. Severity: minor; the gap is `O(1/N)` and every
consistency claim survives.

### 6. The smallest-`κ ≥ 0` rule on indefinite estimates (minor)

§2.3 defines `θ₂,Ψ` through the smallest `κ ≥ 0` for which `(Λ − κΨ)γ = 0` has a solution. For the
positive semidefinite `Λ_K` the sign restriction does nothing, but §4.2 and §4.4 apply `θ₂,Ψ` to
`Λ̂ᴶᴷ_K` and `Λ̂ᵀᶜ_K`, which need not be positive semidefinite. Take `Ψ = I` and
`Λ̂(u) = [[1 − (u − 1/u), 1], [1, 1]]` in the order `(Y, S)`, with eigenvalues `1 − u` and `1 + 1/u`. At
`u = 1` this is the `Λ_K` of a model with `β = 1`, `Λ_SS = 1`, and no direct effects. For `u ≤ 1`
the rule gives `θ₂ = 1/u`; for `u > 1` it skips the negative eigenvalue and gives `θ₂ = −u`
(`isTheta2_nearSingular`, Lean). So `θ₂` jumps from 1 to −1 at a matrix of the kind §3.1 is about,
where the smallest eigenvalue of `Λ_K` is exactly 0. Taking the smallest `κ` with no sign
restriction gives `1/u` on both sides (exact check at five values of `u`).

What is exhibited is a discontinuity of the map `θ₂`, not a failure of either estimator. That
`Λ̂ᴶᴷ_K` or `Λ̂ᵀᶜ_K` has a negative eigenvalue with probability bounded away from 0 as `K` grows, so that
the plug-in fails to converge, is suspected and not proved. The paper hedges with "if it admits a
probability limit". Severity: minor.

### 7. Smaller points

- **§3.1 error conditions (minor).** `E[η | S, U, A] = 0` forces `η = 0`: within an experiment,
  `η = S − μ_S(T) − π_S(T)A − γU` is a function of `(S, U, A)`. The condition on `ε` is fine,
  since `ε` is not a function of `(S, U, A)`. The intended condition for `η` is
  `E[η | U, A] = 0`, which the printed one implies. By hand.
- **§2.1 arm sizes (nit).** "Two arms with `n` units" conflicts with `n/2` per arm in §4.1's
  `τ̂` and with `N = Kn`.
- **§2.2 number of experiments (nit).** `Λ_SS` is a centred covariance of `K` vectors of length
  `G − 1`, so its rank is at most `K − 1` and positive definiteness needs `K ≥ G`, not the printed
  `K ≥ G − 1`. By hand.
- **§4.2 typo (nit).** `E[E | T = t, A = 0]` should be `E[D | T = t, A = 0]`.
- **§4.3 wording (nit).** "We can recover the smallest eigenvector of `Λ_K` by applying `Ω^{-1/2}`"
  should say the smallest generalized eigenvector of `(Λ_K, Ω)`, which is what `θ₂,Ω` uses; the
  stated reason ("both have non-negative eigenvalues") does not imply the claim. The target,
  `θ₂,Ω(Λ_K)`, is right. By hand.
- **Proposition 2's proof (remark).** The bias of the second term is exactly `−(4/N)Ω̄_K`
  (`integral_comb`), so the CLT detour is unnecessary. As written it would need uniform integrability
  to pass from `Z_N ⇝ Z` to `E Z_NZ_Nᵀ → E ZZᵀ`, and the covariance of `Z` is `4 lim Ω̄_K`, twice the
  printed `Ω = lim K⁻¹ ∑ₜ (Ω_{t,1} + Ω_{t,0})`. By hand.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| §3.1 and §3.2 (`LinExperiment`) | `E[η \| U, A] = 0` in place of `E[η \| S, U, A] = 0` | the printed condition forces `η = 0` | weaker than printed (finding 7) |
| §3.1 and §3.2 | `U`, `η`, `ε` measurable and integrable, both arms of positive probability | the conditional means divide by `P(A = a)` | regularity the paper's expressions presuppose |
| §3.1 and §3.2 | `A` independent of `U` | arm means of `U` must agree | the paper's "`A` is randomized" |
| §3.1 and §3.2 | `det Λ_SS ≠ 0` | `θ₁` inverts `Λ_SS` | stated in §2.2 (positive definite) |
| `isTheta2_iff`, `IsTheta2` | `γ_Y ≠ 0` in the definition of `θ₂,Ψ` | the ratio divides by `γ_Y` | presupposed; proved to hold in §3.1 |
| `theta1_eq_iff`, `lam_inside`, `mediated_ate` | centred INSIDE, `Cov_K(Π_S, π_Y) = 0` | the printed uncentred condition is not enough | omitted by the paper (finding 3) |
| `not_isTheta2_of_direct` | centred INSIDE, `β ≠ 0`, `Var_K(π_Y) ≠ 0`, `Ψ = I` | one class of cases for "in general" | a choice of cases; the paper's claim is existential |
| `prop1_centred` | `A` independent of `η` | `h` is nonlinear, so mean independence is not enough | the paper's proof uses "the randomization of `A`" |
| `prop1_centred` | `h(S(t, 0))` integrable | `τ_Y(t)` must exist | regularity |
| `prop1_centred` | `Var_K(π_S) ≥ cε²` | the remainder divides by `Var_K(π_S)` | omitted by the paper (finding 2) |
| `prop1_centred` | one secondary metric | scope of the formalization | special case |
| §4 (`CellModel`) | square-integrable outcomes, uncorrelated across units given the assignment | second moments | implied by §2.1 (conditional independence) with finite `Ω_{t,a}` |
| §4 | `n = 2m`, `m ≥ 1` units per arm | §4.1's `τ̂` divides by `n/2` | reading of §2.1 (finding 7) |
| `abs_integral_jkHat_sub_le` | `μₜ₁ + μₜ₀ = 0` for one metric | removes the level term | omitted by the paper (finding 1) |
| `integral_cfHat_cell` | an even number of units per arm | equal folds | hypothesis of the repair |

## Not formalized

- Section 4.1's 2SLS equivalence and Section 4.3's LIMLK equivalence: they need the estimators'
  definitions and matrix square roots, and no finding depends on them.
- Section 4.4's `k`-class identity: projection matrices; checked in Python (finding 4).
- Convergence as `K → ∞`: only exact expectations are formalized. PaperLib has Kolmogorov's strong
  law for independent sums that are not identically distributed; it is not applied here. It needs
  mutual independence across experiments, which `UnitModel` (uncorrelated units) does not carry,
  and bounds on fourth moments. The jackknife's inconsistency needs no limit theorem, because the
  estimator in the counterexample is not random.
- Proposition 1 for more than one secondary metric.
- The effect of finding 6 on the limits of `θ₂,Ψ(Λ̂ᴶᴷ_K)` and `θ₂,Ψ(Λ̂ᵀᶜ_K)`.
- Sections 5–6 (simulations and the Netflix application).

## Upstream search

Searches: `scripts/find-upstream.py`, logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-bibaut-chou-ejdemyr-kallus.txt` (1), `-2.txt` (2), `-3.txt` (3), and the reviewer's
`2026-12-24-bibaut-rederiv-{lln,iv,misc}.txt`.

- **Second-order Taylor bound:** present. TauCeti's `TauCeti.abs_sub_sub_apply_le_of_norm_sub_le`
  (`TauCeti/Analysis/Calculus/MeanValue.lean`, the two-sided descent lemma), used in
  `abs_taylor_two_le`. Mathlib's `taylor_mean_remainder_bound` assumes a continuous second
  derivative, which Assumption 2 does not.
- **Conditional expectation and independence:** present (Mathlib `setIntegral_condExp`,
  `IndepFun.integral_fun_mul_eq_mul_integral`), used in `Structural.lean`.
- **Natural indirect effect in a linear model:** present. PaperLib
  `ProbabilityTheory.linearSem_avgNaturalIndirectEffect` (`Statistics/Causal/Mediation.lean`, term
  `natural indirect`, log 1), read after `natural_indirect_effect` was proved. Its hypotheses fit,
  with `δᵀU + ε` as the outcome disturbance. The local version duplicates it: it is a short pointwise
  cancellation stated in the paper's coordinates. PaperLib has nothing on `θ₁(Λ_K)` or INSIDE in that
  file.
- **Law of large numbers for independent, non-identically distributed sums:** present. PaperLib
  `ae_tendsto_inv_mul_sum_range_zero_of_summable_sq_div`
  (`Probability/Independence/CesaroStrongLaw/KolmogorovSLLN.lean`). Not used; see "Not formalized".
- **Generalized symmetric eigenproblem:** present for a Hermitian pencil. PaperLib
  `Matrix.IsHermitian.exists_isHermitianPencilEigenpair_minPencilEigenvalue`
  (`Analysis/Matrix/HermitianPencil.lean`). Not used: it takes the smallest eigenvalue with no sign
  restriction, and §3.1 needs only the kernel of `Λ_K`.
- **Total least squares:** partial. `PaperLib/NumericalAnalysis/LinearAlgebra/TotalLeastSquares/`
  has the perturbation form; the reviewer read its names and headers only.
- **Frisch-Waugh-Lovell and projections:** present
  (`PaperLib/Statistics/LinearModel/FrischWaughLovell.lean`). Not used.
- **2SLS, LIML, `k`-class, and JIVE estimators:** absent. Terms
  `two.?stage least squares|2SLS`, `LIML|limited information`, `k.?class`,
  `JIVE|jackknife instrumental` (log 2); the hits are unrelated or in this folder.
- **Leave-one-out second moments under fixed arm sizes:** partial. TauCeti's `integral_uStatistic`
  (`Statistics/Samples/UStatistic.lean`) and PaperLib's `Statistics/Resampling/Jackknife.lean` are
  for i.i.d. samples; here the two arms have different means and fixed sizes. Terms `jackknife`,
  `leave.?one.?out` (log 2).
- **Difference in means under complete randomization:** partial. Causalean's
  `Var_diffInMeans_eq_neyman` (`Experimentation/TwoStageInterference/DesignBasedDifferenceInMeans.lean`)
  is a design-based variance for fixed potential outcomes. §4.1 needs the covariance of two metrics
  with random outcomes given the assignment, which `integral_lin_mul_lin` gives. Terms
  `completely.randomi[sz]ed|complete.randomi[sz]ation`, `difference.in.means` (log 3).

## Statement grades

Back-translated from the Lean alone by a reviewer who had not seen the paper or this note, then
compared with the Paper outline by a second reviewer (2026-12-24). They graded three aliases as
assuming the crux (`sec_3_1_proxy`, `sec_3_2_mediated`, and `prop_1_repaired`) and two as weaker
(`sec_3_1_ols` and `sec_3_1_tls`); those now point to theorems proved from the structural models. The
agent that applied the fixes wrote the entries for these five and for `sec_2_3_theta2`,
`sec_2_3_theta2_jump`, `sec_3_2_tls`, `sec_3_2_mediated_counterexample`, `prop_1_negative_weight`,
`sec_4_2_counterexample`, `sec_4_2_centred`, `prop_2_counterexample`, `prop_2_centred`, and
`sec_4_2_inconsistent`. A separate reader (2026-12-24)
checked those fifteen and agreed with each grade.

```yaml
- alias: sec_2_2_lamK
  label: "Section 2.2, Λ_K"
  grade: matched
  back_translation: |
    For any two metrics g, h with cell means in K experiments, the entry Λ_K[g,h] is (1/K) Σ_t
    τ_g(t) τ_h(t) − ((1/K) Σ_t τ_g(t)) ((1/K) Σ_t τ_h(t)), where τ(t) is the treatment cell mean
    minus the control cell mean. It is one entry of the G × G matrix, divisor K.
- alias: sec_2_3_theta1
  label: "Section 2.3, θ₁"
  grade: matched
  back_translation: |
    For true ATE vectors τ_S(t) in R^k and scalars τ_Y(t), θ₁ = Λ_SS^{-1} Λ_SY, where the blocks
    are empirical covariances over the K experiments with divisor K. (θ₁ = 0 by convention when
    Λ_SS is singular, which the paper excludes.)
- alias: sec_2_3_theta2
  label: "Section 2.3, θ₂"
  grade: matched
  back_translation: |
    For matrices Ψ and Λ in blocks (Y, S), θ is a value of θ₂,Ψ(Λ) when there are κ ≥ 0 and γ ≠
    0 with Λγ = κΨγ, κ is the smallest nonnegative number for which such a γ exists, γ_Y ≠ 0,
    and θ = −γ_S/γ_Y. Ψ is not required to be positive definite.
- alias: sec_2_3_theta2_jump
  label: "Section 2.3, θ₂"
  grade: side result
  back_translation: |
    For u > 0 let Λ(u) = [[1 − (u − 1/u), 1], [1, 1]] and Ψ = I. If u ≤ 1, θ is a value of
    θ₂(Λ(u)) if and only if θ = 1/u. If u > 1, if and only if θ = −u.
- alias: sec_3_1_ols
  label: "Section 3.1, β = θ₁ = θ₂"
  grade: regularity
  back_translation: |
    K experiments, each on its own probability measure, follow S = μ_S + π_S A + ΓU + η and Y =
    μ_Y + Sᵀβ + δᵀU + ε with common β, Γ, δ, where A is independent of U, E[η | U, A] = 0, E[ε |
    S, U, A] = 0, the variables are integrable, and both arms have positive probability. If det
    Λ_SS ≠ 0, then τ_S(t) = π_S(t), τ_Y(t) = π_S(t)ᵀβ, and θ₁(Λ_K) = β, where τ_S, τ_Y are
    differences of conditional means given the arm.
- alias: sec_3_1_tls
  label: "Section 3.1, β = θ₁ = θ₂"
  grade: regularity
  back_translation: |
    Under the same model and det Λ_SS ≠ 0, for every matrix Ψ: any generalized eigenvector for
    the smallest κ ≥ 0 has κ = 0 and γ_Y ≠ 0, and θ is a value of θ₂,Ψ(Λ_K) if and only if θ =
    β.
- alias: sec_3_1_kernel
  label: "Section 3.1, β = θ₁ = θ₂"
  grade: side result
  back_translation: |
    If τ_Y(t) = τ_S(t)ᵀβ for every t and det Λ_SS ≠ 0, then (1, −β) is in the kernel of Λ_K (a
    step of the paper's argument).
- alias: sec_3_1_proxy
  label: "Section 3.1, surrogate index"
  grade: regularity
  back_translation: |
    K historical experiments and a new one follow the model above with the same β, Γ, δ and no
    direct effects, and det Λ_SS ≠ 0. If θ = θ₁(Λ_K), or θ is a value of θ₂,Ψ(Λ_K) for some Ψ,
    then in the new experiment E[Y(1, S(1)) − Y(0, S(0))] = E[S(1) − S(0)]ᵀβ = τ_Sᵀθ, and τ_Sᵀθ
    is the difference in arm means of Sᵀθ.
- alias: sec_3_2_counterexample
  label: "Section 3.2, Λ_K under INSIDE"
  grade: counterexample
  back_translation: |
    With K = 3, one secondary metric, τ_S = (1,2,3), π_Y = (2,−1,0), any β, and τ_Y(t) = τ_S(t)β
    + π_Y(t): π_Yᵀτ_S = 0, Cov_K(τ_S, π_Y) = −2/3, and θ₁ ≠ β.
- alias: sec_3_2_counterexample_value
  label: "Section 3.2, Λ_K under INSIDE"
  grade: side result
  back_translation: |
    In the same three-experiment instance, θ₁ = β − 1 for every real β.
- alias: sec_3_2_formula
  label: "Section 3.2, Λ_K under INSIDE"
  grade: repair
  back_translation: |
    If τ_Y(t) = τ_S(t)ᵀβ + π_Y(t) for every t and det Λ_SS ≠ 0, then θ₁ = β + Λ_SS^{-1}
    Cov_K(Π_S, π_Y).
- alias: sec_3_2_iff
  label: "Section 3.2, Λ_K under INSIDE"
  grade: repair
  back_translation: |
    Under the same hypotheses, θ₁ = β if and only if Cov_K(Π_S, π_Y) = 0.
- alias: sec_3_2_blocks
  label: "Section 3.2, Λ_K under INSIDE"
  grade: repair
  back_translation: |
    If τ_Y(t) = τ_S(t)ᵀβ + π_Y(t) for every t and Cov_K(Π_S, π_Y) = 0, then Λ_YY = βᵀΛ_SS β +
    Var_K(π_Y) and Λ_SY = Λ_SS β.
- alias: sec_3_2_tls
  label: "Section 3.2, Λ_K under INSIDE"
  grade: matched
  back_translation: |
    If τ_Y(t) = τ_S(t)ᵀβ + π_Y(t) for every t, Cov_K(Π_S, π_Y) = 0, β ≠ 0, and Var_K(π_Y) ≠ 0,
    then β is not a value of θ₂,Ψ(Λ_K) for Ψ = I. This gives a class of cases for the paper's
    statement that θ₂,Ψ diverges from β in general.
- alias: sec_3_2_mediated_counterexample
  label: "Section 3.2, S-mediated ATE"
  grade: counterexample
  back_translation: |
    For any real b and either arm a: three fair-coin experiments under the model with β = b, no
    noise, π_S = (1, 2, 3), and π_Y = (2, −1, 0), and a new one with π_S = 1, have Σ_t π_Y(t)
    π_S(t) = 0, natural indirect effect E[Y(a, S(1)) − Y(a, S(0))] = b, and τ_S θ₁(Λ_K) = b − 1.
- alias: sec_3_2_mediated
  label: "Section 3.2, S-mediated ATE"
  grade: repair
  back_translation: |
    K historical experiments under the model with direct effects satisfy Cov_K(Π_S, π_Y) = 0 and
    det Λ_SS ≠ 0. In a new experiment with the same β, Γ, δ and any direct effect, for either
    arm a, E[Y(a, S(1)) − Y(a, S(0))] = E[S(1) − S(0)]ᵀβ = τ_Sᵀθ₁(Λ_K), which is the difference
    in arm means of Sᵀθ₁(Λ_K).
- alias: prop_1_counterexample
  label: "Proposition 1"
  grade: counterexample
  back_translation: |
    For every ε ≠ 0, with K = 2, one secondary metric, control means μ = (0,1), effects π = (ε,
    2ε), h(s) = s²/2 and τ_Y(t) = h(μ_t + π_t) − h(μ_t): θ₁ = 2 + 3ε/2, while (Σ π_t²)^{-1} Σ
    π_t² μ_t = 4/5. The difference tends to 6/5 as ε → 0.
- alias: prop_1_repaired
  label: "Proposition 1"
  grade: repair
  back_translation: |
    K experiments follow S = μ_S + π_S A + η, Y = μ_Y + h(S) + ε with S real, A independent of
    η, and E[ε | A] = 0. If h is twice differentiable with |h''| ≤ M, each h(S(t,0)) is
    integrable, |π_S(t)| ≤ ε, and Var_K(π_S) ≥ cε² with ε, c > 0, then |θ₁(Λ_K) − Cov_K(π_S, π_S
    g)/Var_K(π_S)| ≤ Mε/c, where g(t) = E h'(S(t,0)).
- alias: prop_1_negative_weight
  label: "Proposition 1"
  grade: side result
  back_translation: |
    For ε ≠ 0, K = 2, control means (1, 0), effects (ε, 2ε), and h(s) = s²/2: θ₁ = −1 + 3ε/2 and
    Cov_K(π, πμ)/Var_K(π) = −1.
- alias: sec_4_1_second_moment
  label: "Section 4.1, naive estimator bias"
  grade: side result
  back_translation: |
    Conditional on an assignment with m units per arm (n = 2m), with units uncorrelated and
    square integrable: E[τ̂_g(t) τ̂_h(s)] = τ_g(t) τ_h(s) + 1{t = s} (Ω_{t,1} + Ω_{t,0})[g,h] /
    m.
- alias: sec_4_1_bias
  label: "Section 4.1, naive estimator bias"
  grade: repair
  back_translation: |
    In the same design, E Σ̂_K = Λ_K + (1 − 1/K)(4/n) Ω̄_K.
- alias: sec_4_2_lam2
  label: "Section 4.2, jackknifed second moment"
  grade: repair
  back_translation: |
    In the same design, E Λ̂₂(t)[g,h] = τ_g(t) τ_h(t) − (μ_{t1} + μ_{t0})_g (μ_{t1} + μ_{t0})_h
    / (n − 1).
- alias: sec_4_2_counterexample
  label: "Section 4.2, jackknifed second moment"
  grade: counterexample
  back_translation: |
    With K = 2, n = 100, no unit-level noise, and an experiment t whose units have value 2 in
    treatment and 1 in control, τ(t)² = 1 but E Λ̂₂(t) = 10/11 (diagonal entry).
- alias: sec_4_2_centred
  label: "Section 4.2, jackknifed second moment"
  grade: repair
  back_translation: |
    In the design with m units per arm, n = 2m, replace each outcome by its difference from the
    experiment's pooled sample mean in Λ̂₂(t). Its expectation is τ_g(t) τ_h(t) + (4/n)
    Ω̄_t[g,h]/(n − 1).
- alias: sec_4_2_split_sample
  label: "Section 4.2, jackknifed second moment"
  grade: repair
  back_translation: |
    With r + r units per arm (r ≠ 0), let τ̂⁽¹⁾, τ̂⁽²⁾ be differences in arm means over the
    first and last r units of each arm and τ̂ over all. Then (1 − 1/K) K^{-1} Σ_t τ̂⁽¹⁾_g(t)
    τ̂⁽²⁾_h(t) − K^{-2} Σ_{s≠t} τ̂_g(s) τ̂_h(t) has expectation Λ_K[g,h].
- alias: sec_4_2_split_sample_general
  label: "Section 4.2, jackknifed second moment"
  grade: repair
  back_translation: |
    For uncorrelated units and weights w, w1, w2 whose weighted means equal τ_g(t) (w, w1 on X)
    and τ_h(t) (w, w2 on Y), with w1_t, w2_t of disjoint support and w_s, w_t of disjoint
    support for s ≠ t, the split-sample statistic has expectation Cov_K(τ_g, τ_h).
- alias: prop_2_exact
  label: "Proposition 2"
  grade: repair
  back_translation: |
    In the design with n = 2m units per experiment, N = Kn: E Λ̂^JK_K = Λ_K − (4/N) Ω̄_K −
    K^{-1} Σ_t (μ_{t1} + μ_{t0})_g (μ_{t1} + μ_{t0})_h / (n − 1).
- alias: prop_2_counterexample
  label: "Proposition 2"
  grade: counterexample
  back_translation: |
    There is no real C such that for every B > 0, K, m ≥ 1, and every model (on a one-point
    space) with X = Y, Λ_K > 0, and |Ω_{t,a}| ≤ B, |E Λ̂^JK_K − Λ_K| ≤ C B/N with N = 2Km.
- alias: prop_2_repaired
  label: "Proposition 2"
  grade: repair
  back_translation: |
    If K ≠ 0, μ_{t1,g} + μ_{t0,g} = 0 for every t, and |Ω_{t,a}[g,h]| ≤ B, then |E Λ̂^JK_K[g,h]
    − Λ_K[g,h]| ≤ 4B/N with N = 2Km.
- alias: prop_2_centred
  label: "Proposition 2"
  grade: repair
  back_translation: |
    With outcomes centred at each experiment's pooled sample mean in Λ̂₂(t), E Λ̂^JK_K = Λ_K −
    K⁻² Σ_t (4/n) Ω̄_t + K⁻¹ Σ_t (4/n) Ω̄_t/(n − 1).
- alias: sec_4_2_inconsistent
  label: "Section 4.2, consistency corollary"
  grade: counterexample
  back_translation: |
    For every L ≥ 1, with K = 2L, n = 100, no unit-level noise, Y = 1 for all units, S = 1 in
    control, and S = 2 in treatment in every other experiment and 1 in the rest: Λ_SS = 1/4,
    θ₁(Λ_K) = 0, and Λ̂^JK_SY/Λ̂^JK_SS = −20/73.
- alias: sec_4_4_tc
  label: "Section 4.4, TC unbiasedness"
  grade: repair
  back_translation: |
    On a probability space, with K ≠ 0 and Ω_{t,a}[g,h] = Ω for all t, a: E(Σ̂_K − (4/n) Ω) =
    Λ_K − (4/N) Ω, where Ω is the true common covariance.
- alias: sec_4_4_tc_fixed
  label: "Section 4.4, TC unbiasedness"
  grade: repair
  back_translation: |
    Under the same hypotheses, E(Σ̂_K − (1 − 1/K)(4/n) Ω) = Λ_K.
```

## Proof sketches

```yaml
- label: "Section 2.2, Λ_K"
  sketch: |
    This is a definition, so there is nothing to prove. `CellModel.LamK` is one entry of
    $\Lambda_K$: the divisor-$K$ covariance over experiments of the differences of treated and
    control cell means for two metrics. The other results are stated entry by entry in the same
    way.
- label: "Section 2.3, θ₁"
  sketch: |
    This is a definition. `theta1` is $\Lambda_{SS}^{-1}\Lambda_{SY}$, with both blocks built
    from `covK` and Mathlib's nonsingular matrix inverse (zero when $\Lambda_{SS}$ is singular).
    With one secondary metric, `theta1_fin_one` reduces it to $\Lambda_{SY}/\Lambda_{SS}$.
- label: "Section 2.3, θ₂"
  sketch: |
    `IsTheta2` is a definition. For the jump, `nearSingular_eig` solves the $2\times2$ system by
    hand: the only eigenvalues of $\hat\Lambda(u)$ are $1-u$ and $1+1/u$, with
    $\gamma_Y=(\kappa-1)\gamma_S$, so $\theta_2=-1/(\kappa-1)$. The smallest nonnegative one is
    $1-u$ when $u\le1$, which gives $1/u$, and $1+1/u$ when $u>1$, which gives $-u$.
- label: "Section 3.1, β = θ₁ = θ₂"
  sketch: |
    On the event $A=a$ each structural equation is linear, so its arm mean splits into terms
    (`armMean_add`). The term in $U$ is the same in both arms by independence
    (`armMean_of_indepFun`), and the error terms vanish because the event lies in the
    conditioning $\sigma$-algebra (`armMean_eq_zero_of_condExp`, from `setIntegral_condExp`).
    This gives $\tau_S=\pi_S$ and $\tau_Y=\pi_S^\top\beta$ (`tauS_eq`, `tauY_eq`). Linearity of
    the covariance (`lamSY_linear`) gives $\Lambda_{SY}=\Lambda_{SS}\beta$, hence
    $\theta_1=\beta$. For $\theta_2$, $(1,-\beta)$ is in the kernel of $\Lambda_K$, so the
    smallest $\kappa\ge0$ is 0 for every $\Psi$, and every kernel vector has
    $\gamma_S=-\gamma_Y\beta$ (`lam_kernel_iff`, `isTheta2_iff`). The paper argues through
    positive semidefiniteness, which is not needed because the definition already restricts to
    $\kappa\ge0$.
- label: "Section 3.1, surrogate index"
  sketch: |
    The difference of potential outcomes $Y(1,S(1))-Y(0,S(0))$ is computed pointwise: the
    confounder and the errors cancel, leaving $\pi_S^\top\beta$ (`integral_Ydo_sub`,
    `integral_Sdo_sub`). In the new experiment $\tau_S=\pi_S$ by randomization (`tauS_eq`), and
    the historical experiments give $\theta=\beta$ for either parameter (`theta1_eq_beta`,
    `theta2_eq_beta`). Linearity of arm means turns $\tau_S^\top\theta$ into the difference in
    arm means of $S^\top\theta$ (`index_ate`).
- label: "Section 3.2, Λ_K under INSIDE"
  sketch: |
    The printed condition is uncentred orthogonality, and it is not enough: with $K=3$,
    $\tau_S=(1,2,3)$ and $\pi_Y=(2,-1,0)$ it holds, but the centred covariance is $-2/3$ and
    $\theta_1=\beta-1$. In general, linearity of the covariance and the inverse of
    $\Lambda_{SS}$ give $\theta_1=\beta+\Lambda_{SS}^{-1}\mathrm{Cov}_K(\Pi_S,\pi_Y)$
    (`theta1_eq_add`). So $\theta_1=\beta$ exactly when the centred covariance vanishes
    (`theta1_eq_iff`). Under that condition the printed block form of $\Lambda_K$ follows by
    expanding $\mathrm{Var}_K(\tau_S^\top\beta+\pi_Y)$ (`lam_inside`). The remark on TLS follows
    from the block form: $\Lambda_K(1,-\beta)=(\mathrm{Var}_K(\pi_Y),0)$, which is not a
    multiple of $(1,-\beta)$ when $\beta\ne0$ and $\mathrm{Var}_K(\pi_Y)\ne0$
    (`not_isTheta2_of_direct`).
- label: "Section 3.2, S-mediated ATE"
  sketch: |
    Pointwise, $Y(a,S(1))-Y(a,S(0))$ is $\pi_S^\top\beta$, since the direct effect, the
    confounder, and the error cancel (`natural_indirect_effect`); this needs no INSIDE
    condition. The printed argument then replaces $\beta$ by $\theta_1(\Lambda_K)$, which fails
    under uncentred orthogonality: the three experiments of `inside_counterexample`, realized
    with a fair coin and no noise, give $\theta_1=\beta-1$ (`mediated_counterexample`). Under
    $\mathrm{Cov}_K(\Pi_S,\pi_Y)=0$, `theta1_eq_iff` gives $\theta_1=\beta$, and `tauS_eq` and
    `index_ate` finish the repair.
- label: "Proposition 1"
  sketch: |
    The counterexample takes one metric, two experiments, $h(s)=s^2/2$, control means $(0,1)$,
    and effects $(\varepsilon,2\varepsilon)$: $\theta_1=2+3\varepsilon/2$, but the printed
    leading term is $4/5$. The printed proof fails where it replaces centred covariances by
    uncentred sums. For the repair, the mean value theorem makes $h'$ $M$-Lipschitz, and
    TauCeti's `abs_sub_sub_apply_le_of_norm_sub_le` gives $|h(x+v)-h(x)-vh'(x)|\le Mv^2/2$
    (`abs_taylor_two_le`). Integrating over $S(t,0)$, with arm means equal to means of potential
    outcomes by randomization, gives $\tau_Y=\pi g+r$ with $|r_t|\le M\pi_t^2/2$
    (`tauY_taylor`). Then $\theta_1$ is the centred leading term plus
    $\mathrm{Cov}_K(\pi,r)/\mathrm{Var}_K(\pi)$, and $|\mathrm{Cov}_K(\pi,r)|\le M\varepsilon^3$
    (`abs_covK_le`) with the added condition $\mathrm{Var}_K(\pi)\ge c\varepsilon^2$ gives
    $M\varepsilon/c$.
- label: "Section 4.1, naive estimator bias"
  sketch: |
    Everything is conditional on the assignment, with units uncorrelated across one another. The
    identity `UnitModel.integral_lin_mul_lin` gives the expectation of a product of two linear
    statistics as the product of their means plus the diagonal unit covariances. Applied to the
    difference-in-means weights (`integral_comb`), it shows that noise enters only within an
    experiment. The cross-product of the averages then carries $1/K$ of the average noise, so
    $E\hat\Sigma_K=\Lambda_K+(1-1/K)(4/n)\bar\Omega_K$, not $\Lambda_K+(4/n)\bar\Omega_K$.
- label: "Section 4.2, jackknifed second moment"
  sketch: |
    `integral_lam2Hat` writes $\hat\Lambda_2(t)$ as a sum over ordered pairs of distinct units,
    whose expectation has no covariance term (`integral_offDiag'`), and evaluates it as the full
    product of sums minus the diagonal. With fixed arm sizes this leaves
    $\tau\tau^\top-(\mu_{t1}+\mu_{t0})(\mu_{t1}+\mu_{t0})^\top/(n-1)$; the paper's claim would
    hold under independent Bernoulli assignment. Noiseless outcomes with arm means 2 and 1 and
    $n=100$ give $10/11$ in place of 1. Centring at the pooled sample mean turns
    $\hat\Lambda_2(t)$ into a product of the two contrasts minus four times the pooled scatter
    (`lam2HatC_eq`), and taking expectations term by term leaves
    $\tau\tau^\top+(4/n)\bar\Omega_t/(n-1)$ (`integral_lam2HatC`). The split-sample repair
    multiplies estimates from disjoint folds, which factor in expectation
    (`integral_lin_mul_lin_disjoint`), so it is exactly unbiased (`integral_cfHat`,
    `integral_cfHat_cell`).
- label: "Proposition 2"
  sketch: |
    `integral_jkHat` averages the exact value of $E\hat\Lambda_2(t)$ and subtracts the second
    moment of the averaged estimates (`integral_comb`). The result is
    $\Lambda_K-(4/N)\bar\Omega_K$ minus the average of
    $(\mu_{t1}+\mu_{t0})(\mu_{t1}+\mu_{t0})^\top/(n-1)$, and the last term is not controlled by
    $M$. The printed proof fails at its first step, the unbiasedness of $\hat\Lambda_2(t)$. A
    noiseless model has $\Omega=0$, so it meets the bound for every $M>0$, and letting $M\to0$
    rules out any constant (`jk_no_uniform_bound`). If the arm means of one metric sum to zero
    in each experiment the level term is gone, and the triangle inequality bounds the rest by
    $4M/N$. Centring at the sample mean instead leaves $4\bar\Omega_K/(n(n-1))$
    (`integral_jkHatC`).
- label: "Section 4.2, consistency corollary"
  sketch: |
    The counterexample has no unit-level noise, so $\hat\Lambda^{JK}_K$ equals its expectation
    and `integral_jkHat` gives it. With $Y=1$ throughout, $S=1$ in control, and treated $S$
    alternating between 1 and 2 across experiments, sums over an even number of experiments
    reduce to two terms (`sum_alternate`). This gives $\Lambda_{SS}=1/4$ and $\Lambda_{SY}=0$,
    but $\hat\Lambda^{JK}_{SS}=1/4-13/(2(n-1))$ and $\hat\Lambda^{JK}_{SY}=-5/(n-1)$
    (`altModel_jk`). At $n=100$ the ratio is $-20/73$ for every even $K$, so the limit in $K$ is
    not $\theta_1(\Lambda_K)=0$. The printed argument fails because it takes the bias from
    Proposition 2, which drops the level term.
- label: "Section 4.4, TC unbiasedness"
  sketch: |
    Under a common covariance $\Omega$, `integral_sigmaHat` gives
    $E\hat\Sigma_K=\Lambda_K+(1-1/K)(4/n)\Omega$. Subtracting the known constant $(4/n)\Omega$
    therefore leaves $\Lambda_K-(4/N)\Omega$, so the printed unbiasedness fails when
    $\Omega\neq0$. Subtracting $(1-1/K)(4/n)\Omega$ instead is exactly unbiased
    (`integral_tcHat_fixed`).
```
