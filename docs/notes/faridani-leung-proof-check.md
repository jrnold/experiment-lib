# Proof check: Faridani & Leung, "Designing Spatial Treatments" (arXiv:2609.08335)

Lean: `ExperimentLib/Papers/FaridaniLeung/` (namespace `ExperimentLib.FaridaniLeung`;
the index is `ExperimentLib.FaridaniLeung.Paper`). It has no `sorry`. `#print axioms` on
every `Paper.lean` alias shows only `propext`, `Classical.choice` and `Quot.sound`. The
`ExperimentLib.Papers.FaridaniLeung.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_faridani_leung.py` (exact `Fraction` enumeration of rankings and coins on small
point sets in one and two dimensions, the Rademacher and Paley–Zygmund facts and the witnesses).

Source: arXiv v1 (submitted 2026-09-08, the only version as of 2026-12-11), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/2609.08335/`. The complete source is
`src/space_treats.tex`. The top-level `space_treats.tex` there is an earlier copy whose tail was
truncated in transfer (the end of Lemma B.6's proof and the bibliography). The restored part is
one sentence, which deduces the two-ball volume bound from the cone at `x` alone ("Hence ..."),
the step that fails (finding 8), followed by the bibliography.

Read from: LaTeX source (`src/space_treats.tex`), read by the outline backfill on 2026-12-24. The
original check also read LaTeX source, the truncated top-level copy downloaded on 2026-12-11.

Assumptions 1–5, Theorems 1–4, Remarks 1–3 and Examples 1–2 have their own counters.
The appendix numbers by section: Definition A.1 and Lemma A.1 (§A), Lemmas B.1 (`ldt`), B.2
(`lNm`), B.3 (`lprod`), B.4 (`lovar`), B.5 (`lstein`) and B.6 (`lballprob`) and Definitions B.1
and B.2 (§B). `Paper.lean` uses these numbers.

## Summary

The design-based core of the paper is right. Conditional on the proto-sites, the Matérn II
thinning gives `ρᵢ = 1/Nᵢ`, the pair probabilities of eq. `Se2` are exact and at most `2/(NᵢNⱼ)`,
eq. `s2e` is the exact variance, and the oracle variance estimator has mean `Var(θ̂*) + B̃` exactly.
Averaged over the proto-sites, `θ̂*` is unbiased for `θ₀`. Lean proves all of these, Lemma B.5 (from
PaperLib), the corrected bias bound of Theorem 1 for a general unit measure `η`, and the Rademacher
and Paley–Zygmund steps of the minimax lower bound (Theorem 2).

I found no error that changes a headline rate. Five proofs have gaps that need new arguments:

- **Lemma B.3 (moderate).** True, but its proof for `|S| = 3, 4` is wrong. It bounds
  three-way ratios by products of pairwise ratios, and the three-way ratio is unbounded when the
  pairwise ones are at most 2. Lean proves the lemma for every `|S|` with the bound `|S|!`,
  deterministically, by a different argument (induction on the earliest-ranked point of the union
  of balls).
- **Lemma B.2 (moderate).** False when `supp(f)` has a boundary point where it is locally a
  cone of aperture at most 120° (an interval end in `d = 1`; a corner of the paper's own
  simulation square in `d = 2`), and, when `nβₙᵈ = o(log n)`, false in the interior too. These are
  hand arguments; Lean has a deterministic grid. Only Lemma B.3 uses the lemma, and B.3 holds
  anyway.
- **Lemma B.1 and eq. `Norder` (moderate).** `(hbc)`'s absolute `o(1)` accuracy is useless
  because the probabilities it approximates go to zero, and `maxᵢ N(i, c rₙ) = O(nβₙᵈ)` a.s. is
  false when `nβₙᵈ = o(log n)`, which Theorems 1 and 4 allow. By a hand check, the proofs that use
  the maximum go through with sums.
- **Theorem 3 (moderate).** The step "uniformly `Nᵢ = nω_dβₙᵈ f(X̃ᵢ)(1 + o(1))`" fails near the
  boundary and, for fixed `c`, everywhere. The limit formula agrees with a hand derivation, since
  only averages of `Nᵢ` enter, but the proof needs that argument.
- **Theorem 2, Step 1 (minor).** The outcome it constructs satisfies Assumption 1 for no constant,
  because units far from the region still respond to treatments near their cover point (Lean).
  Setting the outcome to zero at those units repairs it (Lean).

Two examples are false as printed, and both are easy to repair (minor, Lean both ways). Example 2
says translation-invariant outcomes satisfy Assumption 5; the unit measure `η` must be translation
invariant too. Example 1 says scale-normalized outcomes satisfy it; the two means converge as
`n → ∞` but are not free of `n`.

Smaller problems, all minor. Eq. `Zbias` has `r^{−γ}` where `(r − sup Δ)^{−γ}` is needed (Lean
counterexample under Assumptions 1 and 2; the rate survives). Eq. `Bconv` is missing a factor
`βₙ^{−d}`, and Theorem 4's proof drops a mean-zero cross term that needs an `o_p(1)` argument.
Lemma B.6's two-ball version is false at a reentrant corner, though only the one-ball case is used.
Assumption 2 as written fails in the paper's own simulation, and read literally it makes Theorem 2
false; a version for sets of bounded diameter is what the proofs use. Theorem 2's class of linear
estimators does not contain `θ̂`. The printed simulation design gives `θ₀ = 0.544`, while the table
reports `0.816`. The rest are typos.

The paper says the variance estimator is only asymptotically conservative, and that is right:
Lean gives a three-site configuration with `ℬₙ = −8/9` on which `E σ̃² < Var(θ̂*)` for every `p`.

Not formalized: the CLT of Theorem 1, the minimax rate (Theorem 2, with Lemmas A.1 and B.6), the
limits in Theorems 3 and 4, the rate in Lemma B.4, and Lemmas B.1 and B.2. These are asymptotic
statements about random proto-sites or packings in `ℝᵈ`. "Upstream search" says which tools exist.

## Paper outline

Backfilled on 2026-12-24, after the Lean was written. Statements are copied by line range from
`src/space_treats.tex`, with comment lines dropped. `§2.1` and `§3` are setup entries that the
results inherit. `Eq. Zbias`, `Eq. Se2`, `Eq. s2e`, and `Eq. optr` are the LaTeX labels used in
`Paper.lean`; the paper numbers these equations (A.1), (B.5), (B.6), and (3).

```yaml
estimand: $\theta_0 = \int_x \tau(x)\,dF$, with $\tau(s)=\mu(s,\{s\})-\mu(s,\emptyset)$
settings:
  design:
    random: the Matern marks $U_i$ (i.i.d. uniform) and the coins $D_i$ (i.i.d. Ber(p))
    fixed: the proto-sites $\mathcal{X}_n$ (conditioned on), the potential outcomes $Y_x$, and the
      unit measure $\eta$
    law: Matern type II thinning at radius r, then Bernoulli(p) assignment of potential sites, independent
      of $\mathcal{X}_n$
    results:
    - §2.2
    - §2.3
    - §3.1
    - Eq. Zbias
    - Eq. Se2
    - Eq. s2e
    - Lemma B.3
    - Lemma B.4
    - Theorem 4
    - Remark 2
  sequence:
    random: proto-sites $X_i=\lambda_n\tilde X_i$ with $\tilde X_i$ i.i.d. $f$, marks, and coins
    fixed: $Y_x$ (may change with n), $\eta$, $\mathcal{R}_0$, $f$, $p$, $\Delta$
    law: $\lambda_n\to\infty$, $\lambda_n=O(n^{1/d})$, $r_n=\beta_n\lambda_n$, $\beta_n\to0$, $\lambda_n^{-1}=o(\beta_n)$
    results:
    - Theorem 1
    - Remark 1
    - Eq. optr
    - Remark 2
    - Theorem 2
    - Theorem 3
    - Theorem 4
    - Example 1
    - Example 2
    - Lemma B.1
    - Lemma B.2
    - Lemma B.3
    - Lemma B.4
    - Lemma B.6
results:
- label: §2.1
  kind: definition
  source: own
  statement: |-
    Let $\norm{\cdot}$ denote the Euclidean norm on $\R^d$, and let $\Delta \subseteq \R$ be an interval. For any $s \in \mathcal{R}$ and $S \subseteq \mathcal{R}$, define as in \cite{wang2023design}
    \begin{equation*}
      \mu(s, S) = \frac{\int_x Y_x(S) \bm{1}\{\norm{x-s} \in \Delta\} \,\text{d}\eta}{\int_x \bm{1}\{\norm{x-s} \in \Delta\} \,\text{d}\eta}
    \end{equation*}

    \noindent with $\frac{0}{0} \equiv 0$. This is the average potential outcome of units within an annulus around $s$ defined by $\Delta$, under the counterfactual that the set of spatial treatments is $S$. It is possible to consider other functionals besides the average, but we focus our exposition on $\mu(s,S)$.

    Define the site-specific causal effect
    \begin{equation*}
      \tau(s) = \mu(s, \{s\}) - \mu(s, \emptyset) = \frac{\int_x \big( Y_x(\{s\}) - Y_x(\emptyset) \big) \bm{1}\{\norm{x-s} \in \Delta\} \,\text{d}\eta}{\int_x \bm{1}\{\norm{x-s} \in \Delta\} \,\text{d}\eta}.
    \end{equation*}

    \noindent This is the effect of a single treatment $s$ on units within the annulus around $s$. To aggregate up to an average effect over hypothetical locations $s$, the analyst specifies a continuous distribution $F$ supported on $\mathcal{R}$. The estimand of interest is
    \begin{equation*}
      \theta_0 = \int_x \tau(x) \,\text{d}F,
    \end{equation*}
  inherits: []
  depends_on: []
  readings: []
- label: §3
  kind: definition
  source: own
  statement: |-
    We study the asymptotic properties of the estimators by taking limits along a sequence of spatial regions such that $\text{Vol}(\mathcal{R})$ diverges with the number of proto-sites $n$.\footnote{For any $A \subseteq \R^d$, $\text{Vol}(A) = \int_{x \in A} \,\text{d}\mu$ where $\mu$ is the Lebesgue measure.} This is intended to approximate a relatively large spatial region, which in practice is necessary to construct sufficiently separated spatial treatments. If a region is small in the sense that its volume is fixed with respect to $n$, then every unit lies within a fixed distance of every treatment, so asymptotically negligible bias is only achieved in the case of no spillovers beyond a sufficiently short distance.

    Let $\mathcal{R}_0$ be a compact subset of $\R^d$ and $\{\lambda_n\}$ be any sequence of positive numbers such that
    \begin{equation*}
      \lambda_n = O(n^{1/d}) \quad\text{and}\quad \lambda_n \rightarrow \infty.
    \end{equation*}

    \noindent We take
    \begin{equation*}
      \mathcal{R} = \big\{\lambda_n x\colon x \in \mathcal{R}_0\big\}.
    \end{equation*}

    \noindent Then the volume of $\mathcal{R}$ is order $\lambda_n^d$, and slow rates of divergence for $\lambda_n$ correspond to smaller spatial regions. Note that $\lambda_n$ may diverge at an arbitrarily slow rate.

    Let $f$ be a density function and $\{\tilde X_i\}_{i=1}^n \stackrel{iid}\sim f$. For any $n\in\mathbb{N}$, we take proto-sites to be
    \begin{equation*}
      X_i = \lambda_n \tilde X_i,
    \end{equation*}

    \noindent so that $F$ has density $\lambda_n^{-d}f(\lambda_n^{-1}x)$. In special case where $\lambda_n$ is exactly of order $n^{1/d}$, this corresponds to an increasing domain setup since the proportion of proto-sites lying within a fixed ball about $X_i$ is asymptotically constant. When $\lambda_n$ diverges more slowly, this corresponds to infill-increasing asymptotics where the number within a fixed ball diverges with $n$.

    We set the radius of the Mat\'{e}rn thinning design to be
    \begin{equation*}
      r \equiv r_n = \beta_n \lambda_n \quad\text{where}\quad \beta_n \rightarrow 0 \quad\text{and}\quad \lambda_n^{-1} = o(\beta_n).
    \end{equation*}

    \noindent The rates imply $r_n \rightarrow \infty$, which is needed to ensure that the bias of $\hat\theta$ is asymptotically negligible. Since $\lambda_n = O(n^{1/d})$, they also imply $n\beta_n^d \rightarrow \infty$.

    To summarize, we take limits along a sequence such that $r$, $\mathcal{R}$, and $F$ change with $n$ under the aforementioned rate restrictions. We also allow potential outcomes to change with $n$, subject to satisfying \autoref{aani} {\em with $c$ and $\gamma$ being universal constants that do not depend on $n$}. All other quantities are held fixed. We also maintain the following regularity conditions.

    \noindent We state the result before discussing the assumption. Let $\omega_d = \text{Vol}(B(0,1))$ and $v_d(\delta) \equiv \text{Vol}(B(0,1) \cap B(\delta e_1, 1))$ where $e_1 = (1,0,0,\ldots,0)$ is the first standard basis vector in $\R^d$.

    Throughout we let $N(i,r) = \abs{B(i,r) \cap \X_n}$.
  inherits: []
  depends_on:
  - §2.1
  readings: []
- label: §2.2
  kind: result
  source: own
  statement: |-
    In order to identify an uncontaminated effect, we seek to randomize treatment to locations that are sufficiently geographically separated. We employ the following Mat\'{e}rn type II ``thinning'' process. Let $\X_n = \{X_i\}_{i=1}^n \stackrel{iid}\sim F$ be a set of $n$ {\em proto-sites} and $\{U_i\}_{i=1}^n \stackrel{iid}\sim \mathcal{U}([0,1])$ be {\em marks} associated the proto-sites, generated independently of $\X_n$. Let
    \begin{equation*}
      \M_r = \left\{ i \in \{1,\ldots,n\}\colon U_i \leq U_j \,\,\forall j \text{ s.t. } X_j \in B(X_i,r) \right\}.
    \end{equation*}

    \noindent That is, we obtain $\M_r$ from $\X_n$ by dropping sites with a higher mark than any other site in its $r$-ball. Then each pair of elements of $\M_r$ is separated by a distance of at least $r$.

    Call site $i$ a {\em potential site} if $i \in \M_r$. We randomize potential sites into treatment with probability $p \in (0,1)$. Draw i.i.d.\ treatment assignments $\{D_i\}_{i=1}^n \stackrel{iid}\sim \text{Ber}(p)$ independently of $\{X_i\}_{i=1}^n$. The set of spatial treatments consists of potential sites that are randomized to treatment:
    \begin{equation*}
      \bm{S} = \big\{X_i\colon i \in \M_r, D_i=1\big\}.
    \end{equation*}
  inherits: []
  depends_on:
  - §3
  readings:
  - choice: '"separated by a distance of at least r"'
    reading: distinct potential sites satisfy $\norm{X_i-X_j}>r$
    evidence: the display of $\M_r$ uses the closed ball $B(X_i,r)$ and $U_i \leq U_j$, and marks
      are continuous, so ties have probability zero
- label: §2.3
  kind: result
  source: own
  statement: |-
    Let $\rho_i = \prob(i \in \M_r \mid \X_n)$. By design, any proto-site in the $r$-ball of $i$ is equally likely to have the lowest mark, so $\rho_i = \abs{B(X_i,r) \cap \X_n}^{-1}$. We estimate $\theta_0$ using the Horvitz-Thompson estimator
    \begin{equation*}
      \hat\theta = \frac{1}{n} \sum_{i=1}^n \mu(X_i,\bm{S}) \frac{\bm{1}\{i \in \M_r\}}{\rho_i} \left( \frac{D_i}{p} - \frac{1-D_i}{1-p} \right),
    \end{equation*}

    \noindent which simply compares treated and untreated potential sites. Inverse probability weighting by $\rho_i$ adjusts for the possibility that certain proto-sites are more likely to be selected as potential sites due to a paucity of neighboring sites.

    The summands of $\hat\theta$ are not independent due to spillovers in $\mu(X_i,\bm{S})$ and correlation across the indicators $\bm{1}\{i \in \M_r\}$. Under the ``undersmoothed design'' discussed in \autoref{spi}, the correlation in the indicators is first-order. These have a local dependence structure in that $\bm{1}\{i \in \M_r\} \indep \bm{1}\{j \in \M_r\} \mid \X_n$ if $\norm{X_i-X_j} > 2r$. We therefore consider the natural variance estimator that accounts for covariances between sites up to distance $2r$:
    \begin{multline*}
      \hat\sigma^2 = \frac{1}{n^2} \sum_{i=1}^n \sum_{j=1}^n \ind\{ \norm{X_i-X_j} \leq 2r \} (Z_i - \hat\theta) (Z_j - \hat\theta), \\ \text{where}\quad Z_i = \mu(X_i,\bm{S}) \frac{\bm{1}\{i \in \M_r\}}{\rho_i} \left( \frac{D_i}{p} - \frac{1-D_i}{1-p} \right).
    \end{multline*}
  inherits: []
  depends_on:
  - §2.1
  - §2.2
  readings: []
- label: Assumption 1
  kind: assumption
  source: own
  statement: |-
    \begin{assump}[Spillovers]\label{aani}
      There exist $c,\gamma>0$ such that for all $s\in\mathbb{R}_+$,
      \begin{equation*}
        \sup_{x\in\R^d} \max\big\{\abs{Y_x(S) - Y_x(S')}\colon S,S' \subseteq \R^d \text{ finite}, S \cap B(x,s) = S' \cap B(x,s) \big\} \leq c\,s^{-\gamma}.
      \end{equation*}
    \end{assump}
  inherits: []
  depends_on: []
  readings:
  - choice: whether $c$ and $\gamma$ are chosen with the outcomes or fixed in advance
    reading: universal constants along the sequence; whether Theorem 2 may choose them is recorded
      under Theorem 2
    evidence: line 297 says "with $c$ and $\gamma$ being universal constants that do not depend on
      $n$"
- label: Assumption 2
  kind: assumption
  source: own
  statement: |-
    \begin{assump}[Bounded Response]\label{aboundY}
      There exists $c_0>0$ such that $\int_x \bm{1}\{\norm{x-s} \in \Delta\} \,\text{d}\eta > c_0$ for all $s \in \R^d$. There exists $M < \infty$ such that $\int_{x \in B} \abs{Y_x(S)} \,\text{d}\eta < M$ for any bounded $B \subseteq \R^d$, finite $S \subseteq \mathcal{R}$, and $n\in\mathbb{N}$.
    \end{assump}

    \noindent This implies that $\mu(s,S)$ is bounded uniformly over the sequence.
  inherits: []
  depends_on: []
  readings:
  - choice: '"any bounded $B$" with $M$ uniform over $B$'
    reading: read as printed in the statement; the proofs only integrate over sets of bounded diameter
      (finding 9)
    evidence: the quantifier order "There exists $M<\infty$ such that ... for any bounded $B$" makes
      $M$ independent of $B$
- label: Assumption 3
  kind: assumption
  source: own
  statement: |-
    \begin{assump}[Density]\label{adensity}
      On its support, $f$ is continuous, bounded, and bounded away from zero. Furthermore, its support is bounded with nontrivial volume and a Lipschitz boundary.
    \end{assump}
  inherits: []
  depends_on:
  - Definition B.1
  readings:
  - choice: dimension of the Lipschitz-boundary condition
    reading: Definition B.1 defines it for $d\geq 2$ only; the paper does not say what it means for
      $d=1$
    evidence: Definition B.1 opens "for $d\geq 2$"
- label: Assumption 4
  kind: assumption
  source: own
  statement: |-
    \noindent Let $\sigma_n^2 = \var(\hat\theta^* \mid \X_n)$, the conditional variance of the second term. We assume it is asymptotically nondegenerate in the following sense.

    \begin{assump}[Non-degeneracy]\label{anondeg}
      $\liminf_{n\rightarrow\infty} \beta_n^{-d} \sigma_n^2 > 0$ a.s.
    \end{assump}
  inherits: []
  depends_on:
  - §3.1
  - §3
  readings: []
- label: Assumption 5
  kind: assumption
  source: own
  statement: |-
    \begin{assump}\label{astat}
      There exist continuous functions $\mu^1, \mu^0 : \mathrm{supp}(f) \to \R$ that do not depend on $n$ such that $\mu(X_1, \{X_1\}) = \mu^1(\tilde X_1)$ and $\mu(X_1,\emptyset) = \mu^0(\tilde X_1)$ a.s.\ for any $n$.
    \end{assump}
  inherits: []
  depends_on:
  - §2.1
  - §3
  readings: []
- label: §3.1
  kind: result
  source: own
  statement: |-
    Define the infeasible estimator
    \begin{equation*}
      \hat\theta^* = \frac{1}{n} \sum_{i=1}^n \frac{\bm{1}\{i \in \M_{r_n}\}}{\rho_i} \left( \frac{\mu(X_i,\{X_i\})D_i}{p} - \frac{\mu(X_i,\{\emptyset\})(1-D_i)}{1-p} \right),
    \end{equation*}

    \noindent which is unbiased for $\theta_0$. Decompose
    \begin{equation}
      \hat\theta - \theta_0 = \big(\hat\theta - \hat\theta^*\big) + \big(\hat\theta^* - \E[\hat\theta^* \mid \X_n]\big) + \big(\E[\hat\theta^* \mid \X_n] - \theta_0\big), \label{decomp}
    \end{equation}

    \noindent and note that $\E[\hat\theta^* \mid \X_n] = n^{-1} \sum_{i=1}^n \tau(X_i)$. The first term of \eqref{decomp} is the bias term, which will be shown to be $O_p(r_n^{-\gamma})$. The third term is mean zero with variance $n^{-1}\var(\tau(X_1))$, which is second-order relative to the other terms. It remains to derive the asymptotic distribution of the second term, which is an average of variables
    \begin{multline}
      Z_i^* = \frac{\bm{1}\{i \in \M_{r_n}\}}{\rho_i} \left( \frac{\mu(X_i,\{X_i\})D_i}{p} - \frac{\mu(X_i,\{\emptyset\})(1-D_i)}{1-p} \right) \\ - \big( \mu(X_i,\{X_i\}) - \mu(X_i,\emptyset) \big). \label{Zistar}
    \end{multline}

    \noindent Let $\sigma_n^2 = \var(\hat\theta^* \mid \X_n)$, the conditional variance of the second term. We assume it is asymptotically nondegenerate in the following sense.
  inherits: []
  depends_on:
  - §2.3
  - §2.1
  - §3
  readings:
  - choice: $\mu(X_i,\{\emptyset\})$
    reading: $\mu(X_i,\emptyset)$
    evidence: eq. Zistar and the definition of $\tau$ use $\emptyset$
- label: Theorem 1
  kind: result
  source: own
  statement: |-
    \begin{theorem}\label{tclt}
      Under Assumptions \ref{aani} and \ref{aboundY}, $\abs{\hat\theta - \hat\theta^*} = O_p(r_n^{-\gamma})$. Additionally, under Assumptions \ref{adensity} and \ref{anondeg}, $(\hat\theta^* - \theta_0) / \sigma_n \dlimarrow \N(0,1)$, so $\abs{\hat\theta^* - \theta_0} = O_p(\beta_n^{d/2})$.
    \end{theorem}
  inherits:
  - Assumption 1
  - Assumption 2
  depends_on:
  - §3.1
  - §3
  - Assumption 3
  - Assumption 4
  readings:
  - choice: which assumptions each claim uses
    reading: the bias claim uses Assumptions 1 and 2; the normal limit uses Assumptions 1 to 4
    evidence: the statement says "Additionally, under Assumptions ..."
  - choice: conditioning of the $O_p$ and the limit in distribution
    reading: unconditional over proto-sites, marks and coins
    evidence: the proof conditions on $\X_n$ and then passes to the unconditional limit by bounded
      convergence
- label: Eq. Zbias
  kind: result
  source: own
  statement: |-
    {\bf Bias.} For $X_i \in \bm{S}$, under the event $\{D_i = 1 \cap i \in \M_{r_n}\}$,
    \begin{equation}
      \abs{\mu(X_i,\bm{S}) - \mu(X_i,\{X_i\})} \leq \frac{\int_x \abs{Y_x(\bm{S}) - Y_x(\{X_i\})} \bm{1}\{\norm{X_i-x} \in \Delta\} \,\text{d}\eta}{\int_x \bm{1}\{\norm{X_i-x} \in \Delta\} \,\text{d}\eta} \leq c\,r_n^{-\gamma} \quad\text{a.s.} \label{Zbias}
    \end{equation}

    \noindent under Assumptions \ref{aani} and \ref{aboundY}. Thus
    \begin{equation*}
      \abs{\hat\theta - \hat\theta^*} \leq c\,r_n^{-\gamma} \cdot \frac{1}{n} \sum_{i=1}^n \frac{\bm{1}\{i \in \M_{r_n}\}}{\rho_i} \left( \frac{D_i}{p} + \frac{1-D_i}{1-p} \right).
    \end{equation*}

    \noindent The mean of $n^{-1} \sum_{i=1}^n \rho_i^{-1} \bm{1}\{i \in \M_{r_n}\}$ is 1, so it remains to show that its variance concentrates. Conditional on $\X_n$, the variance equals
  inherits:
  - Assumption 1
  - Assumption 2
  depends_on:
  - §2.3
  - §3.1
  readings:
  - choice: range of the bound
    reading: for every potential and treated site and every $n$, a.s., as printed; only the treated
      case is displayed, and the next display also uses the control case
    evidence: lines 540 and 545-548
- label: Remark 1
  kind: result
  source: own
  statement: |-
    \begin{remark}
      Standard formulations of the local dependence central limit theorem, for example \cite{ross2011fundamentals} Theorem 3.6 and \cite{penrose2003} Theorem 2.4, require an asymptotic bound on $\Psi^2 (n\sigma_n)^{-3} \sum_{i=1} \E[\abs{Z_i^*}^3 \mid \X_n]$ where $\Psi = \max_i \sum_{j=1}^n \ind\{\norm{X_i-X_j} \leq 2r_n\}$ is the maximum degree of the dependency graph. This is significantly more conservative than the bound in \autoref{lstein}. To see this, note that $\Psi = O_p(n\beta_n^d)$ by \autoref{ldt}, $\liminf_n \beta_n^{d/2}\sigma_n > 0$ by \autoref{anondeg}, and $\E[\abs{Z_i^*}^3 \mid \X_n] = O_p( (n\beta_n^d)^2 )$ as shown prior to \eqref{Norder}. Therefore,
      \begin{equation*}
        \frac{\Psi^2}{(n\sigma_n)^3} \sum_{i=1} \E[\abs{Z_i^*}^3 \mid \X_n] = O_p\left( \frac{(n\beta_n^d)^2}{(n\beta_n^{d/2})^3} \right) \cdot n \cdot O_p(  (n\beta_n^d)^2 ) = O_p(n^2\beta_n^{5d/2}).
      \end{equation*}

      \noindent Whereas \autoref{tclt} only requires $\beta_n \rightarrow 0$, the above expression is only $o_p(1)$ if $\beta_n = o(n^{-4/(5d)})$. In order for the rate-optimal choice of $\beta_n$ (discussed in the next subsection) to satisfy this requirement in the increasing domain case of $\lambda_n = n^{1/d}$, we need $\gamma > 2d$, whereas \autoref{tclt} holds for any $\gamma > 0$.

    \end{remark}
  inherits: []
  depends_on:
  - Theorem 1
  - Lemma B.5
  - Eq. optr
  - Assumption 4
  readings:
  - choice: '"$\liminf_n \beta_n^{d/2}\sigma_n > 0$"'
    reading: $\liminf_n \beta_n^{-d/2}\sigma_n > 0$
    evidence: Assumption 4 is $\liminf\beta_n^{-d}\sigma_n^2>0$, and the next display uses $\sigma_n$
      of order $\beta_n^{d/2}$
- label: Eq. optr
  kind: result
  source: own
  statement: |-
    By \autoref{tclt}, the squared bias is order $r_n^{-2\gamma}$ while the variance is order $\beta_n^d$. Equating the two and solving for $\beta_n$, we obtain the optimal rate
    \begin{equation}
      \beta_n = \lambda_n^{-\frac{1}{1+0.5d/\gamma}}. \label{optr}
    \end{equation}

    \noindent Under \eqref{optr}, the rate of convergence of $\hat\theta$ is $\lambda_n^{-\frac{d}{2 + d/\gamma}}$, which we will show is minimax. In the increasing domain case where $\lambda_n = n^{1/d}$, this rate equals $n^{-\frac{1}{2 + d/\gamma}}$, which matches the minimax rate in \cite{faridani2023rate}. In this sense, rate-optimal design of spatial treatments is as difficult a problem as rate-optimal design for spatial interference. In the increasing domain case, $\hat\theta$'s rate of convergence is always below the parametric rate but approaches $n^{-1/2}$ as $\gamma$ increases, meaning as spillovers become less persistent.
  inherits: []
  depends_on:
  - Theorem 1
  - §3
  readings: []
- label: Remark 2
  kind: result
  source: own
  statement: |-
    \begin{remark}\label{r.n}
      An interesting feature of the rates is that they depend directly on $\lambda_n^d$, the asymptotic order of $\text{Vol}(\mathcal{R})$, but not on $n$. Thus for a given spatial region, an unlimited budget for experimentation to increase the number of proto-sites does not translate to improved power. This is because the Mat\'{e}rn thinning design discards excess proto-sites until the remainder is well separated, so adding more sites by increasing $n$ eventually only results in them being discarded. Formally, choosing larger $n$ does not increase the effective sample size $\E[\abs{\M_r}] \leq n \E[\rho_i]$. By \autoref{ldt}, this is $O(\beta_n^{-d})$ and hence is determined by the Mat\'{e}rn radius and not $n$ (provided $n$ is large enough).
    \end{remark}
  inherits: []
  depends_on:
  - §2.3
  - Lemma B.1
  readings: []
- label: Theorem 2
  kind: result
  source: own
  statement: |-
    We next show that $\hat\theta$ with the rate-optimal choice of $\beta_n$ for the Mat\'{e}rn thinning design achieves the minimax rate of convergence. Formally, for any design, distribution of units $\eta$, and linear estimator, there exist potential outcomes such that the estimator's rate of convergence is no faster than $\lambda_n^{-\frac{d}{2 + d/\gamma}}$. By ``linear estimators'' we mean those that can be written as
    \begin{equation}\label{eq:linear_estimators}
      \hat{\theta}_\omega \equiv \int_x \omega_x(\bm{S}) Y_x(\bm{S})\text{d}\eta
    \end{equation}

    \noindent for weights $\omega_x(\bm{S})$ that may depend on $x$, $\bm{S}$, and $n$ but not on $Y_x(\cdot)$.

    \begin{theorem}\label{thm:minimax_rate}
      Let $\hat{\theta}_\omega$ be any estimator of the form \eqref{eq:linear_estimators}. Fix any sequence $b_n\rightarrow\infty$, sequence of designs (i.e.\ distributions of $\bm{S}$), and distribution of units $\eta$ satisfying \autoref{aboundY}. There exists a sequence of potential outcomes satisfying Assumptions \ref{aani} and \ref{aboundY} and $\delta>0$ such that:
      $${\limsup_{n\to\infty} \prob\big(b_n\lambda_n^{\frac{d}{2+d/\gamma}} \abs{\hat{\theta}_\omega - \theta_0} > \delta\big) >0.}$$
    \end{theorem}

    {\bf Step 1:}  Define the random variable $D_k$ as the indicator that at least one location within distance $a_n^{1/\gamma}$ of location $k$ was treated. Consider the potential outcomes: $Y_x(S)=a_n^{-1}D_{k(x)}$. These potential outcomes satisfy Assumptions 1--2 and do not depend on the distribution of $S$, the estimator, or $\eta$. They guarantee that any linear estimator of the form \eqref{eq:linear_estimators} can be reduced to the following weighted sum:

    \begin{multline}\label{eq:pz_bound}
        \prob\left(|S_n| \geq \sqrt{\frac{1}{2}\sum_{k=1}^{|\mathcal{J}_n|} c_k^2} \,\bigg|\, \mathbf{c}\right) = \prob\left(S_n^2 \geq \frac{1}{2}\mathbb{E}\left[S_n^2 \mid \mathbf{c}\right] \,\bigg|\, \mathbf{c}\right) \\
        \geq \left(1-\frac{1}{2}\right)^2 \frac{\E\left[S_n^2 \mid \mathbf{c}\right]^2}{\E\left[S_n^4 \mid \mathbf{c}\right]}
        \geq \frac{\left(\sum_{k=1}^{|\mathcal{J}_n|} c_k^2\right)^2}{4\times 3\left(\sum_{k=1}^{|\mathcal{J}_n|} c_k^2\right)^2} \geq \frac{1}{12}.
    \end{multline}

    Now consider the potential outcomes $Y_x(S)=r_{k(x)}$ where the vector $\mathbf{r}$ for each $n$ is the maximizer in the limit above. Since these do not depend on treatment at all, $\theta_0=0$. These satisfy Assumptions \ref{aani} and \ref{aboundY}. Under these potential outcomes:
  inherits:
  - Assumption 1
  - Assumption 2
  depends_on:
  - §2.1
  - §3
  - Definition A.1
  - Lemma A.1
  - Lemma B.6
  readings:
  - choice: whether the outcomes may choose the constant $c$ of Assumption 1
    reading: 'the paper does not settle it: the theorem asks for outcomes "satisfying Assumptions
      1 and 2", whose constants are existential in Assumption 1 and universal along $n$ at line 297;
      read here as leaving the choice of $c$ to the proof, which needs $c\geq 2^\gamma$ in Step 1
      (finding 6)'
    evidence: lines 194, 297 and 381
  - choice: the last four displayed pieces
    reading: the lines after the theorem statement are proof steps (Step 1 outcome, eq. pz_bound,
      Step 3 outcome) that the Lean aliases match; they are not part of the theorem
    evidence: lines 699, 741-745 and 768 of the source
- label: Theorem 3
  kind: result
  source: own
  statement: |-
    \noindent We state the result before discussing the assumption. Let $\omega_d = \text{Vol}(B(0,1))$ and $v_d(\delta) \equiv \text{Vol}(B(0,1) \cap B(\delta e_1, 1))$ where $e_1 = (1,0,0,\ldots,0)$ is the first standard basis vector in $\R^d$.

    \begin{theorem}\label{tlimvar}
      Suppose $n\beta_n^d / \log(n) \rightarrow c$ for some sufficiently large $c \in (0,\infty]$. Under Assumptions \ref{aboundY}, \ref{adensity}, and \ref{astat},
      \begin{multline*}
        \beta_n^{-d} \sigma_n^2 \stackrel{a.s.}\longrightarrow \left( \frac{\omega_d}{p(1-p)}\int_x \big((1-p)\mu^1(x)+p\mu^0(x)\big)^2 f(x)^2 \,\text{d}x \right. \\ \left. + \int_{\norm{z}\in (1,2)} \frac{v_d(\norm{z})}{2\omega_d-v_d(\norm{z})} \,\text{d}z \int_x (\mu^1(x)-\mu^0(x))^2 f(x)^2 \,\text{d}x \right).
      \end{multline*}
    \end{theorem}
  inherits:
  - Assumption 2
  - Assumption 3
  - Assumption 5
  depends_on:
  - §3
  - §3.1
  - Eq. s2e
  - Lemma B.1
  readings:
  - choice: which variance is normalized
    reading: $\sigma_n^2=\var(\hat\theta^* \mid \X_n)$, scaled by $\beta_n^{-d}$ with no factor $n$
    evidence: line 330 defines $\sigma_n^2$
- label: Theorem 4
  kind: result
  source: own
  statement: |-
    Let $\bar{\sigma}_n^2 = \var(\hat\theta^*)$, the unconditional variance. The last result characterizes the bias of the variance estimator and provides conditions under which $\hat\sigma^2$ is asymptotically conservative, both for the conditional and unconditional variance.

    \begin{theorem}\label{tvar}
      Under Assumptions \ref{aani}--\ref{anondeg}, $(\hat\sigma^2-\mathcal{B}_n) / \sigma_n^2 \plimarrow 1$ for
      \begin{equation*}
        \mathcal{B}_n = \frac{1}{n^2} \sum_{i=1}^n \sum_{j\neq i} \ind\{\norm{X_i-X_j} \leq 2r_n\} (\tau(X_i) - \bar\tau) (\tau(X_j) - \bar\tau), \quad \bar\tau = \frac{1}{n} \sum_{i=1}^n\tau(X_i).
      \end{equation*}

      \noindent If additionally $n\beta_n^d / \log(n) \rightarrow c$ for some sufficiently large $c \in (0,\infty]$, then $(\hat\sigma^2-\mathcal{B}_n) / \bar\sigma_n^2 \plimarrow 1$. Under Assumptions \ref{aboundY} and \ref{adensity}, if there exists $\tau_\infty(\cdot)$ such that $\tau(X_1) \stackrel{a.s.}\longrightarrow \tau_\infty(\tilde{X}_1)$, then for $\bar{\tau}_\infty = \int_x \tau_\infty(x) f(x) \,\text{d}x$,
      \begin{equation}
        \mathcal{B}_n \plimarrow \mathrm{Vol}(B(0,2)) \int_x (\tau_\infty(x) - \bar{\tau}_\infty)^2 f(x)^2 \,\text{d}x. \label{Bconv}
      \end{equation}
    \end{theorem}
  inherits:
  - Assumption 1
  - Assumption 2
  - Assumption 3
  - Assumption 4
  depends_on:
  - §2.3
  - §3.1
  - Theorem 1
  - Theorem 3
  - Assumption 5
  readings:
  - choice: eq. Bconv scaling
    reading: as printed $\mathcal{B}_n$ has the displayed limit; the proof computes the limit of
      $\beta_n^{-d}\mathcal{B}_n$ (finding 7)
    evidence: line 902 writes $[II]$ with $\beta_n^{-d}\mathcal{B}_n$, and $\mathcal{B}_n$ carries
      $n^{-2}$
- label: Example 1
  kind: result
  source: own
  statement: |-
    \begin{example}
      The requirement holds if potential outcomes scale-normalize the inputs such that $Y_x(S) = g(x/\lambda_n, S/\lambda_n)$ for some $n$-independent function $g$. This says that responses vary at the scale of the study region $\lambda_n$. For instance, suppose $\mathcal{R} = \lambda_n \cdot [-1,1]^2$ and $Y_x(S) = \sum_{s\in S} w_{xs} \kappa_s$ where $w_{xs}$ is some continuous, decaying function of $\norm{x-s}$ (to satisfy \autoref{aani}). Then $Y_x(\{s\}) = w_{xs} \kappa_s$. The requirement holds if $\kappa_s$ is a continuous function of $s/\lambda_n$, for example $\kappa_s = \abs{s_1/\lambda_n}$ where $s_1$ is the first coordinate of $s$. This says that responses are increasing in the spatial treatment's proximity to the eastern or western boundary, where distance is measured as a proportion of the region's width.
    \end{example}
  inherits:
  - Assumption 1
  depends_on:
  - Assumption 5
  readings: []
- label: Example 2
  kind: result
  source: own
  statement: |-
    \begin{example}
      The requirement holds if potential outcomes are {\em translation-invariant} in that $Y_x(S) = Y_{x+z}(S+z)$ for any $z$. This means only relative distances matter in the model, not absolute locations, which is a strong spatial stationarity condition.
    \end{example}
  inherits: []
  depends_on:
  - Assumption 5
  readings: []
- label: Remark 3
  kind: result
  source: own
  statement: |-
    \begin{remark}
      Given \autoref{aboundY}, $\mu^1(s), \mu^0(s)$ are continuous if $\eta$ is absolutely continuous with respect to the Lebesgue measure, $s \mapsto Y_x(\{s\})$ is a continuous function, and $\sup_{s \in \text{supp}(f)} \abs{Y_x(\{s\})}$ is an $\eta$-integrable function of $x$.
    \end{remark}
  inherits:
  - Assumption 2
  depends_on:
  - Assumption 5
  readings: []
- label: Definition A.1
  kind: definition
  source: own
  statement: |-
    \begin{secdefinition}
      For any $\mathcal{A}\subseteq \mathbb{R}^d$, the {\em packing number} $P_{s}\left(\mathcal{A}\right)$ is the maximal number of disjoint balls of radius $s$ with centers in $A$.
    \end{secdefinition}
  inherits: []
  depends_on: []
  readings: []
- label: Lemma A.1
  kind: result
  source: own
  statement: |-
    \begin{seclemma}\label{lemma:packingnumber}
      Under \autoref{adensity}, for all sequences $s_n \to \infty$, the packing number satisfies
      $$ P_{s_n}\left(\lambda_n^{-1}\text{supp}(f)\right) \asymp  \max\left\{\frac{\lambda_n^d}{s_n^d},1 \right\}.$$
    \end{seclemma}
  inherits:
  - Assumption 3
  depends_on:
  - Definition A.1
  - §3
  readings: []
- label: Definition B.1
  kind: definition
  source: 'cited: adams2003sobolev 4.9'
  statement: |-
    \begin{secdefinition}[\cite{adams2003sobolev}, 4.9]\label{dlipbd}
      A bounded set $\Omega \subset \R^d$ for $d\geq 2$ has a {\em Lipschitz boundary} if there exist $\delta,M>0$, a locally finite open cover $\{U_j\}$ of $\Omega$, and, for each $j$, a function $f_j\colon \R^{d-1} \rightarrow \R$ such that the following hold.
      \begin{enumerate}[(a)]
        \item For some finite $R$, every collection of $R+1$ of the sets $U_j$ has empty intersection.
        \item Let $\partial \Omega$ denote the boundary of $\Omega$ and $\Omega_\delta = \{x \in \Omega\colon \norm{x-y} < \delta, \forall y \in \partial\Omega\}$. For every $x,y \in \Omega_\delta$ such that $\norm{x-y} < \delta$, there exists $j$ such that $x,y \in \{z \in U_j\colon \norm{z-w} < \delta, \forall z \in \partial U_j\}$.
        \item There exists $M>0$ such that each $f_j$ is Lipschitz with constant $M$.
        \item For some Cartesian coordinate system $(\zeta_{j,1}, \ldots, \zeta_{j,n})$ in $U_j$, $\Omega \cap U_j$ is represented by the inequality $\zeta_{j,n} < f_j(\zeta_{j,1}, \ldots, \zeta_{j,n-1})$.
      \end{enumerate}
    \end{secdefinition}

    \noindent This definition states that each point $x$ on the boundary of $\Omega$ has a neighborhood $U_x$ whose intersection with the boundary is the graph of a Lipschitz function.
  inherits: []
  depends_on: []
  readings: []
- label: Definition B.2
  kind: definition
  source: 'cited: adams2003sobolev 4.6'
  statement: |-
    \begin{secdefinition}[\cite{adams2003sobolev}, 4.6]\label{dcc}
      A bounded set $\Omega \subset \R^d$ for $d\geq 2$ satisfies the {\em cone condition} if there exists a finite cone (with height $\rho$, axis direction $v$, aperture angle $\kappa$, and vertex at the origin)
      \begin{equation*}
        C \equiv C(\rho, v, \kappa) = \left\{ x \in \R^d \colon x=0 \text{ or } 0<\abs{x}<\rho, \angle(x,v) \leq \kappa/2 \right\},
      \end{equation*}

      \noindent where $\angle(x,v)$ is the angle between position vector $x$ and $v$, such that each $x \in \Omega$ is the vertex of a finite cone $C_x$ contained in $\Omega$ and congruent to $C$.
    \end{secdefinition}
  inherits: []
  depends_on: []
  readings: []
- label: Lemma B.1
  kind: result
  source: own
  statement: |-
    Throughout we let $N(i,r) = \abs{B(i,r) \cap \X_n}$.

    \begin{seclemma}\label{ldt}
      Let $\omega(x) = \text{Vol}(B(x,1) \cap \text{supp}(f))$ and $p_i = \int_{B(\tilde X_i, \beta_n)} f(z) \,\text{d}z$. If $\beta_n \to 0$, then
      \begin{equation}
        \max_i \left| \frac{N(i,r_n)}{n} - p_i \right| = o(1) \quad\text{a.s.}
        \label{hbc}
      \end{equation}

      \noindent and
      \begin{equation}
        \frac{p_i}{\beta_n^d} \longrightarrow \omega(\tilde{X}_i) f(\tilde X_i) > 0 \quad\text{a.s.} \label{lebdt}
      \end{equation}

      \noindent Furthermore, if $f$ is continuous on its support, then \eqref{lebdt} holds uniformly over $i$.
    \end{seclemma}
  inherits: []
  depends_on:
  - §3
  readings:
  - choice: standing hypotheses
    reading: $\tilde X_i$ i.i.d. with density $f$; uniformity in (lebdt) needs continuity of $f$,
      as the last sentence says
    evidence: lines 283 and 976
- label: Lemma B.2
  kind: result
  source: own
  statement: |-
    \begin{seclemma}\label{lNm}
      Under \autoref{adensity}, if $\beta_n \to 0$, then
      \begin{equation*}
        \max_{i,j\colon \norm{X_i-X_j} > r_n} \frac{N(i,r_n)}{N(i,r_n) - \abs{B(X_i,r_n) \cap B(X_j,r_n) \cap \X_n}} = O(1) \quad\text{a.s.}
      \end{equation*}
    \end{seclemma}
  inherits:
  - Assumption 3
  depends_on:
  - §3
  - Lemma B.1
  - Definition B.2
  readings: []
- label: Lemma B.3
  kind: result
  source: own
  statement: |-
    \begin{seclemma}\label{lprod}
      Let $M_i = \ind\{i \in \M_{r_n}\}$ and $N_i = N(i,r_n)$. Then $\max\{ \prod_{s \in S} N_s \E[\prod_{s\in S} M_s \mid \X_n]\colon S \subseteq \{1,\ldots,n\}, \abs{S}\leq 4\} = O(1)$ a.s.
    \end{seclemma}
  inherits:
  - Assumption 3
  depends_on:
  - §2.2
  - §3
  - Lemma B.2
  readings:
  - choice: the meaning of $O(1)$
    reading: a constant that does not depend on $n$ or on $S$, a.s.; the lemma names no numerical
      constant and does not restate Assumption 3, which its proof uses through Lemma B.2
    evidence: lines 1057 and 1104
- label: Eq. Se2
  kind: result
  source: own
  statement: |2-
      \noindent {\bf Case $\abs{S}=2$.} Take $S=\{i,j\}$. If $\norm{X_i-X_j}\leq r_n$, then $M_i M_j=0$ a.s. If $\norm{X_i-X_j} > 2r_n$, then $M_i \indep M_j \mid \X_n$, so $N_i N_j\,\E[M_i M_j \mid \X_n] = 1$. If $\norm{X_i-X_j} \in (r_n,2r_n]$, then both $i \in \M_{r_n}$ and $j \in \M_{r_n}$ if and only if the other locations in the $i$ and $j$'s $r_n$-balls all have larger marks than $U_i,U_j$. That is,

      \begin{equation*}
        m_{ij} = \abs{B(X_i,r_n) \cap B(X_j,r_n) \cap \X_n}.
      \end{equation*}

      \noindent Therefore,
      \begin{equation}
        N_i N_j\,\E[M_i M_j\mid\X_n] = \frac{N_i+N_j}{N_i+N_j-m_{ij}} \leq 2. \label{Se2}
      \end{equation}
  inherits: []
  depends_on:
  - §2.2
  - §2.3
  readings: []
- label: Lemma B.4
  kind: result
  source: own
  statement: |-
    \begin{seclemma}\label{lovar}
      Under \autoref{aboundY}, both $\var(\sum_{i=1}^n Z_i^* \mid \X_n)$ and $\sum_{i=1}^n \var(Z_i^* \mid \X_n)$ are $O(n^2\beta_n^d)$ a.s.
    \end{seclemma}
  inherits:
  - Assumption 2
  depends_on:
  - §3.1
  - §3
  - Lemma B.3
  readings: []
- label: Eq. s2e
  kind: result
  source: own
  statement: |2-
      \noindent the previous derivations yield
      \begin{multline}
        \var\left(\sum_{i=1}^n Z_i^* \,\bigg|\, \X_n\right) = \frac{1}{p(1-p)} \sum_{i=1}^n N(i,r_n) \big((1-p)\mu(X_i,\{X_i\}) + p\mu(X_i,\emptyset)\big)^2 \\ + \sum_{\substack{i < j \\ \norm{X_i-X_j}\leq r_n}} (\tau(X_i) - \tau(X_j))^2 + \sum_{\substack{j \neq i \\ r_n < \norm{X_i-X_j} \leq 2r_n}} \frac{m_{ij}}{N(i,r_n)+N(j,r_n)-m_{ij}} \,\tau(X_i) \tau(X_j). \label{s2e}
      \end{multline}

      \noindent The first two terms are non-negative, while the third can have either sign. Also $m_{ij}/(N(i,r_n)+N(j,r_n)-m_{ij}) \leq 1$ since $m_{ij} \leq \min\{N(i,r_n), N(j,r_n)\}$. Then by \autoref{aboundY} and \eqref{Norder}, the right-hand side is $O(n^2\beta_n^d)$ a.s.
  inherits: []
  depends_on:
  - §3.1
  - Eq. Se2
  readings: []
- label: Lemma B.5
  kind: result
  source: 'cited: ross2011fundamentals Theorem 3.1 and eqs. (3.9)-(3.12)'
  statement: |-
    \begin{seclemma}\label{lstein}
      Let $\{Z_i\}_{i=1}^n$ be random variables with dependency graph $\bm{A}$ such that $\E[Z_i^4]<\infty$ and $\E[Z_i]=0$.\footnote{For a graph $\bm{A}$, let $A_{ij}$ be an indicator for whether nodes $i,j$ are connected in $\bm{A}$. We say $\bm{A}$ is a {\em dependency graph} for $\{Z_i\}_{i=1}^n$ if for any $S_1,S_2 \subseteq \{1,\ldots,n\}$ such that $A_{k\ell}=0$ for all $k \in S_1, \ell \in S_2$, we have $\{Z_k\}_{k \in S_1} \indep \{Z_\ell\}_{\ell \in S_2}$.} Define $\sigma^2 \equiv \var(\sum_{i=1}^n Z_i)$ and $\mathcal{W} = \sum_{i=1}^n Z_i/\sigma$. For $\mathcal{Z} \sim \mathcal{N}(0,1)$,
      \begin{equation}
        d(\mathcal{W},\mathcal{Z}) \leq \frac{1}{\sigma^3} \sum_{i=1}^n \sum_{j=1}^n \sum_{k=1}^n \E[\abs{Z_iZ_jZ_k}] A_{ij} A_{ik} + \frac{\sqrt{2}}{\sqrt{\pi}\sigma^2} \var\left( \sum_{i=1}^n \sum_{j=1}^n Z_iZ_j A_{ij} \right)^{1/2}, \label{wass2}
      \end{equation}

      \noindent where $d(\cdot,\cdot)$ is the Wasserstein distance.
    \end{seclemma}
  inherits: []
  depends_on: []
  readings: []
- label: Lemma B.6
  kind: result
  source: own
  statement: |-
    \begin{seclemma}\label{lballprob}
      Suppose $\text{supp}(f)$ has a Lipschitz boundary, and $\underline{f} = \inf_{x\in\text{supp}(f)} f(x) > 0$. Then there exists $c_0 \in (0,1]$ and $\rho > 0$ such that for any $x,x' \in \text{supp}(f)$ and $r,r' \geq 0$,
      \begin{equation*}
        \prob(\tilde{X}_1 \in B(x,r) \cap B(x',r')) \geq \underline{f}\, c_0 \text{Vol}(B(x,\min\{r,\rho\}) \cap B(x',\min\{r',\rho\})).
      \end{equation*}
    \end{seclemma}
  inherits: []
  depends_on:
  - Definition B.1
  - Definition B.2
  readings:
  - choice: restriction on $x$, $x'$, $r$, $r'$
    reading: none beyond $x,x'\in\text{supp}(f)$ and $r,r'\geq 0$
    evidence: the statement; no bound on $\norm{x-x'}$ is printed
symbols:
- name: $\sigma_n^2$, $\bar\sigma_n^2$
  meaning: $\var(\hat\theta^*\mid\X_n)$ and $\var(\hat\theta^*)$, variances of the estimator, not
    of an outcome; inside Lemma B.5 $\sigma^2$ is $\var(\sum_i Z_i)$
- name: $r$, $r_n$, $\beta_n$
  meaning: $r_n=\beta_n\lambda_n$ is the radius for $X_i$; $\beta_n$ is the radius for $\tilde X_i$
- name: $N(i,r)$, $N_i$, $\rho_i$
  meaning: $\abs{B(X_i,r)\cap\X_n}$, including i; $\rho_i=1/N_i$
- name: $\mathcal{B}_n$
  meaning: off-diagonal sum over pairs within $2r_n$, divided by $n^2$
- name: $c$
  meaning: the constant of Assumption 1; in Theorems 3 and 4 also the limit of $n\beta_n^d/\log n$
- name: $c_0$
  meaning: the lower bound in Assumption 2; in Lemmas B.2 and B.6 a volume fraction
```

## Setting as formalized

- **Proto-sites.** Finitely many proto-sites `X : ι → E` in a pseudometric space, fixed (the paper
  conditions on `𝒳ₙ` throughout its design-based steps). The radius `r = λβ` is a positive real.
  `integral_E_thetaStar` averages over random proto-sites, each with law `F`.
- **Units.** A measure `η` on `E` (the paper's `η` may be random; here it is fixed, which is what
  the conditional statements need).
- **Design.** A uniformly random ranking of the proto-sites (Matérn marks; ties have probability
  zero), independent of i.i.d. Bernoulli(`p`) coins (`flDesign`). Site `i` is potential
  (`IsPotential`) when its mark is the lowest in `B(Xᵢ, r) ∩ 𝒳ₙ`, and treated when it is potential
  and its coin is heads. `treated` is the set `𝐒` of treated points.
- **Outcomes.** `Y : E → Finset E → ℝ`, the outcome of the unit at `x` when a finite set of points
  is treated. `PtSpillover Y c γ` is Assumption 1 for given constants, `BoundedResponse` is
  Assumption 2 as printed, for given constants, and `ScaledSiteMeans` is Assumption 5.
- **Site means.** `siteMean η Δ Y s S` is the paper's `μ(s, S)`, the `η`-mean of `Yₓ(S)` over the
  annulus `{x : ‖x − s‖ ∈ Δ}`, with `0/0 = 0`. `Δ` is any set of distances.
- **Variance estimator.** `σ̃²` (`sigmaOracle`) is the paper's `σ̂²` with the uncontaminated
  summands `Wᵢ` of `θ̂*` and centred at the oracle `τ̄ = E[θ̂* | 𝒳ₙ]` in place of `θ̂`, as in the
  paper's proof of Theorem 4; the kernel is `1{‖Xᵢ − Xⱼ‖ ≤ 2r}`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 1 | spillovers decay like `c s^{−γ}` | As stated | `PtSpillover` |
| Assumption 2 | bounded response | As stated; too strong as printed (finding 9) | `BoundedResponse` |
| Assumption 5 | `μ(X₁, ·)` free of `n` on the rescaled region | As stated | `ScaledSiteMeans`; witness `scaledSiteMeans_nearY` |
| §2.2 | potential sites are more than `r` apart | As stated ("at least `r`" in the text is `> r`) | `not_isPotential_pair` |
| §2.3 | `ρᵢ = 1/Nᵢ` | As stated | `Pr_isPotential` |
| §3.1 | `θ̂*` unbiased for `θ₀`, and for `n⁻¹∑τ(Xᵢ)` given `𝒳ₙ` | As stated; display typo `μ(Xᵢ, {∅})` | `integral_E_thetaStar`, `E_thetaStar`; witness `witness_unbiased` |
| Eq. `Zbias` | `|θ̂ − θ̂*| ≤ c r^{−γ}·W` | **Corrected** to `(r − sup Δ)^{−γ}` (finding 5) | `zbias_counterexample`, `abs_siteMean_treated_sub_le`, `abs_thetaHat_sub_le`, `treated_agree` |
| Thm 1 | bias `O_p(r^{−γ})` and a CLT | Partial: bias with `E W = 2` exactly and an explicit Markov bound; CLT not formalized; its proof uses eq. `Norder` (finding 3) | `E_wBound`, `abs_bias_thetaHat_le`, `abs_bias_le_rpow`, `Pr_abs_thetaHat_sub_ge_le`; witness `witness_bias` |
| Remark 1 | the bound is `O_p(n²βₙ^{5d/2})`; the optimal `β` meets Ross's condition iff `γ > 2d` | Partial: the exponent comparison for `λₙ = n^{1/d}` (the case the remark treats) | `four_fifths_lt_rate_exp_iff` |
| Eq. `optr` | bias and SD rates balance at `λ^{−d/(2+d/γ)}` | As stated | `optBeta_balance` |
| Remark 2 | `E|ℳ_r| ≤ nE[ρᵢ] = O(βₙ^{−d})` | Partial: `E[|ℳ_r| given 𝒳ₙ] = ∑ 1/Nᵢ` exactly; the order uses Lemma B.1 and is not formalized | `E_card_potential` |
| Thm 2 | minimax lower bound | Not formalized. Steps proved: Paley–Zygmund, `ES⁴ ≤ 3(ES²)²`, eq. `pz_bound` (`1/12`), the `1/24` tail, Step 3, and a repaired Step 1 (finding 6) | `paley_zygmund`, `E_radSum_four_le`, `Pr_radSum_sq_ge`, `Pr_radSum_ge_of_abs`, `exists_signs`, `stepYLocal_spillover`, `stepY_not_spillover`, `stepYLocal_not_spillover`; witness `ptSpillover_stepYLocal_zero` |
| Thm 3 | limit of `β^{−d}Var(θ̂* | 𝒳ₙ)` | Not formalized; the exact `T₁ + T₂ + T₃` decomposition is proved (finding 4) | `var_sum_zStar` |
| Thm 4 | `σ̂²` asymptotically conservative | Not formalized. Proved for the oracle `σ̃²`: `E σ̃² = Var + B̃` and `B̃ = ℬₙ + n⁻²∑(τᵢ − τ̄)²`; `ℬₙ < 0` possible; eq. `Bconv` scaling and a dropped cross term (finding 7) | `E_sigmaOracle`, `bTilde_eq`, `bPaper_neg`, `E_sigmaOracle_lt_var` |
| Example 1 | `Yₓ(S) = g(x/λₙ, S/λₙ)` satisfies Assumption 5 | **Corrected**: the means converge, and equality can fail at every `n` (finding 12) | `scaledOutcome_not_scaledSiteMeans`, `tendsto_siteMean_scaledOutcome`, `eq_of_scaledOutcome_spillover`; witness `tendsto_siteMean_capSq` |
| Example 2 | translation-invariant `Y` satisfies Assumption 5 | **Corrected**: `η` must be translation invariant too (finding 11) | `translationInvariant_not_scaledSiteMeans`, `scaledSiteMeans_of_translationInvariant`; witness `scaledSiteMeans_nearY` |
| Eq. `Se2` | `NᵢNⱼP(i, j ∈ ℳ) = (Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ) ≤ 2`; zero within `r`; independent beyond `2r` | As stated | `mul_Pr_isPotential_pair`, `mul_Pr_isPotential_pair_le_two`, `Pr_isPotential_pair_of_le`, `Pr_isPotential_pair_indep` |
| Lemma B.1 | local volumes, eq. `Norder` | Not formalized; **wrong as used** (finding 3) | — |
| Lemma B.2 | `Nᵢ/(Nᵢ − mᵢⱼ) = O(1)` a.s. | Not formalized; **false** at sharp boundary points, and in the interior when `nβₙᵈ = o(log n)` (finding 2): the finite analogue fails in Lean, and the a.s. statement is refuted by argument and checked numerically in Python | `lNm_ratio_unbounded` |
| Lemma B.3 | `∏Nₛ·P(S ⊆ ℳ) = O(1)` for `|S| ≤ 4` | As stated, for every `|S|` with `|S|!` (24 for `|S| ≤ 4`); proof wrong for `|S| = 3, 4` (finding 1) | `prod_mul_Pr_allPotential_le`, `prod_nCount_E_mInd_le`, `prod_mul_Pr_and_allPotential_le`, `lprod_ratio_unbounded` |
| Lemma B.4 | `∑ᵢⱼ` of the covariances of `Zᵢ*`, `Zⱼ*` is `O(n²βᵈ)` | Not formalized; exact covariances proved; the rate's proof rests on `Norder` | `E_wStar_mul_sub`, `E_wStar_sq` |
| Eq. `s2e` | exact variance | As stated | `var_sum_zStar` |
| Lemma B.5 | local-dependence Wasserstein bound | As stated, from PaperLib | `wassersteinEDist_dependencyGraph_le` |
| Lemma B.6 | ball probabilities | Not formalized; two-ball form false (finding 8) | — |
| Lemma A.1, Def A.1 | packing numbers | Not formalized; typos (finding 10) | — |
| Assumptions 3–4, Remark 3, Defs B.1–B.2 | regularity and limits | Not formalized | — |

## Findings

Each finding says what it rests on: Lean, exact computation, numerical computation, or a hand
argument.

1. **Lemma B.3's proof is wrong for `|S| = 3, 4`; the lemma is true (moderate; Lean).** For three
   sites the proof writes `P(i, j, k ∈ ℳ)` with the denominator
   `Nᵢ − mᵢⱼ − mᵢₖ` (after a union bound on the overlaps) and bounds `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ)` by the
   pairwise ratios of Lemma B.2. The three-way ratio is not controlled by the pairwise ones: put
   `j` and `k` at distance `3r/2` on either side of `i` on a line with `K` proto-sites in each
   lens. Then `Nᵢ = 2K + 1`, `mᵢⱼ = mᵢₖ = K`, the pairwise ratios are below 2, and the three-way
   ratio is `2K + 1` (`lprod_ratio_unbounded`). In `d ≥ 2`, overlapping lenses can make
   `Nₛ − mₛₚ − mₛ_q ≤ 0`, so the denominator is not even positive (by hand). The four-site case also
   writes `ã_s^{−1}` for `(ã_s + 1)^{−1}`.

   The statement survives with a better argument. Let `U` be the union of the balls of `S`. Some
   site of `S` must hold the lowest mark in `U` for every site of `S` to be potential, and since
   the sites of `S` are more than `r` apart, that site's ball contains no other site of `S`.
   Conditioning on which site is lowest and swapping marks inside `U` gives
   `∏ₛNₛ·P(S ⊆ ℳ) ≤ |S|!` for every `S`, deterministically
   (`prod_mul_Pr_allPotential_le`, by induction through `prod_mul_Pr_and_allPotential_le`).
   `prod_nCount_E_mInd_le` is the paper's case `|S| ≤ 4`, with 24 for the paper's `O(1)`. Theorems 1
   and 4 use only this bound, so nothing downstream changes.

2. **Lemma B.2 is false (moderate; hand argument with numerical checks, Lean for a grid).** The
   lemma claims `maxᵢ maxⱼ:‖Xᵢ−Xⱼ‖>rₙ Nᵢ/(Nᵢ − mᵢⱼ) = O(1)` a.s. Take `i` at a corner of `supp(f)`
   where the support is locally a cone of aperture `θ ≤ 120°` (the paper's simulation uses a square,
   `θ = 90°`) and `j` on the bisector at distance `r(1 + ε)`. Then `B(Xᵢ, r) ∩ supp(f)` is a
   sector, and when `θ ≤ 120°` `B(Xⱼ, r)` covers all of it except a sliver whose share of the
   sector vanishes as `ε → 0` (the far corners of the sector are within `r` of `Xⱼ` exactly when
   `θ ≤ 120°`). For the quarter disc (`θ = 90°`, `r = 1`) quadrature gives a volume ratio of
   about 18, 309 and 7,800 at `ε = 0.2, 0.05, 0.01`, growing like `0.78/ε²`
   (`test_lemma_b2_quarter_disc`). With `nβᵈ → ∞` proto-sites, the count ratio tracks the volume
   ratio, and there are sites this close to the corner and pairs at such small `ε` with high
   probability, so `Nᵢ/(Nᵢ − mᵢⱼ)` is unbounded. In
   `d = 1` an interval endpoint does the same, more simply: take `i` the leftmost proto-site and
   `j` the first proto-site beyond `Xᵢ + r`. Then `Nᵢ − mᵢⱼ` counts the proto-sites in
   `[Xᵢ, Xⱼ − r)`, a gap of order `1/n`, so it is `O_p(1)` while `Nᵢ ≍ nr`. A seeded sampling
   test with `n` up to 20,000 uniform points agrees (`test_lemma_b2_sampling_d1`).

   No boundary is needed when `μₙ = nβₙᵈ → ∞` with `μₙ = o(log n)`, which the lemma allows. Take `f`
   uniform and lengths in units of `r`, and cut the interior into about `n/μₙ` cells of side 4. In
   one cell, ask for a site `i` near the centre, a site `j` at distance between 1 and 1.01 from it,
   no other site in the crescent `B(i, 1) \ B(j, 1)`, and at least `c′μₙ` sites in the lens. The
   probability is at least `e^{−Cμₙ}` up to polynomial factors in `μₙ`, which is `n^{−o(1)}`, so
   with probability tending to one some cell has this configuration, and there
   `Nᵢ/(Nᵢ − mᵢⱼ) ≥ c′μₙ`. (Hand argument; independence between cells comes from Poissonization.)

   `lNm_ratio_unbounded` proves the finite analogue on the unit grid `0, …, 2m + 1` with `r = m +
   1/2`, where the end site and the site at `m + 1` give `Nᵢ/(Nᵢ − mᵢⱼ) = m + 1`. The proof's step
   `c_{x,x′} ≤ c_x` also fails (a half-plane boundary already breaks it). Only Lemma B.3 uses this
   lemma, and finding 1's argument needs nothing from it.

3. **Lemma B.1 and eq. `Norder` (moderate; hand argument).** `(hbc)` approximates
   `P(Xᵢ ∈ B(x, βₙ))/βₙᵈ` within `o(1)` uniformly, but the quantity it is used for,
   `pᵢ = P(·)`, tends to zero, so the absolute bound says nothing about `pᵢ/(ω_dβₙᵈf)`; a relative
   bound is needed and holds in the interior (`f` continuous and bounded below). `(lebdt)` writes
   `Vol(B(x, 1) ∩ supp f)·f(x)`; at interior points it is `ω_d f(x)`, and at boundary points the
   intersection is with the rescaled support, not `supp f`. Eq. `Norder` claims
   `maxᵢ N(i, c rₙ) = O(nβₙᵈ)` a.s. With `nβₙᵈ = μₙ`, the maximum of `n` counts that are each
   binomial with mean of order `μₙ` is of order `log n/log(log n/μₙ)` when `μₙ = o(log n)`, which
   is much larger than `μₙ`. Theorems 1 and 4 allow such rates (for example `λ = n^{1/d}` and
   `nβᵈ = log log n` meets their conditions).

   Sums replace the maximum wherever the proofs use it. With `degᵢ` the number of sites within `2r`,
   `E∑ᵢNᵢᵃdegᵢᵇ = O(nμₙ^{a+b})` at every rate, and this gives the orders the proofs of Theorem 1
   (`n³βₙ^{2d}` and `n⁴βₙ^{3d}`), Theorem 4, and Lemma B.4 need, in probability. The re-derivation
   review checked this by hand; it is not in Lean, and the almost-sure version of Lemma B.4's rate
   was only sketched.

4. **Theorem 3's steps `T₁` and `T₃` (moderate; hand argument).** The proof replaces `Nᵢ` by
   `nω_dβₙᵈf(X̃ᵢ)(1 + o(1))` uniformly in `i`, in `T₁` and again in `T₃`. This fails near the
   boundary (finding 3) and, with `c` fixed, everywhere: when `nβᵈ = c log n` and `f` is uniform,
   the maximum relative error tends to the positive root of `(1 + δ)log(1 + δ) − δ = 1/(ω_d f c)`,
   about `√(2/(ω_d f c))` for large `c`, and not to zero. (An earlier version of this note said "at
   least `√(3/c)` by a Chernoff bound". That was wrong: a Chernoff bound gives no lower bound, and
   for uniform `f` on an interval and `c = 100` the limit is about 0.10, below `√(3/100) = 0.17`;
   `test_max_relative_error`.) The limit formula agrees term by term with the reviewer's own hand
   derivation, in probability, because `T₁` and `T₃` are averages and a law of large numbers for
   `n⁻¹∑Nᵢ g(X̃ᵢ)` gives them. The almost-sure limit for fixed `c` was not checked. Lean proves the
   exact decomposition (`var_sum_zStar`).

5. **Eq. `Zbias` (minor; Lean).** The paper bounds the difference between an outcome under all
   treated sites and under site `i` alone by `c r^{−γ}`. The two treatment sets agree only on
   `B(x, r − Δᵢ)` (the nearest other potential site is more than `r` from `Xᵢ` and the unit is at
   distance `Δᵢ` from `Xᵢ`), so Assumption 1 gives `c(r − Δᵢ)^{−γ}` (`treated_agree`,
   `abs_siteMean_treated_sub_le`, `abs_thetaHat_sub_le`).

   `zbias_counterexample` has `c = γ = r = 1`, `Δ = [0, 1/2]`, `η` equal to Lebesgue measure on the
   line plus an atom of mass 3 at `1/2`, and `Yₓ(S) = (5/3)·1{x = 1/2}·1{S ∩ [21/20, 11/10] ≠ ∅}`.
   Assumptions 1 and 2 hold as printed. Whenever `X₁ ∈ [0, 1/20)` and `X₂ ∈ [21/20, 11/10]` are both
   treated, `|μ(X₁, 𝐒) − μ(X₁, {X₁})| = 5/4 > 1`, while the corrected bound is 2. The positions
   fill a set with interior, so with a density that is positive there the printed bound fails with
   positive probability. `test_zbias_paper_setting` checks a second instance, on a lattice of atoms,
   in exact arithmetic.

   Since `sup Δ ≤ r/2` eventually, the rate `O_p(r^{−γ})` of Theorem 1 survives with the constant
   `2^{γ+1}c` (`abs_bias_le_rpow`, `Pr_abs_thetaHat_sub_ge_le`). The paper also argues that `W`
   concentrates; `E W = 2` exactly (`E_wBound`), so Markov's inequality suffices.

6. **Theorem 2 (minor; Lean for the outcomes, by hand for the class).** Three points.

   *Step 1's outcome violates Assumption 1.* The outcome is `a⁻¹D_{k(x)}(S)`, with `a = h^γ`, `k(x)`
   the cover point nearest `x`, and `D` an indicator of a treated point within `h` of `k(x)`. The
   proof says `‖x − k(x)‖ ≤ h` by construction. The cover gives that near the region, but
   Assumption 1 takes a supremum over every `x ∈ ℝᵈ`. For a unit at distance `L > h` from `k(x)`, a
   treatment on the far side of `k(x)`, at distance `L + h` from `x`, changes the outcome by
   `h^{−γ}`, so `c` would have to exceed `(1 + L/h)^γ` for every `L`. `stepY_not_spillover` proves
   that no `c` works for `γ = 1`, `k ≡ 0`. The outcome `a⁻¹D_{k(x)}·1{‖x − k(x)‖ ≤ h}` satisfies
   Assumption 1 with `c = 2^γ` for every map `k` (`stepYLocal_spillover`), and the rest of the proof
   integrates only over units near the region.

   *The constant (a reading, not an error).* Even the repaired outcome needs `c ≥ 2^γ`
   (`stepYLocal_not_spillover`, `γ = 1`). An earlier version of this note counted that as an error.
   Assumption 1 says "there exist `c, γ > 0`" and the theorem asks only for outcomes that satisfy
   it, so the proof may take `c = 2^γ`. If `c` is fixed in advance, scaling the outcome by `min(1,
   c/2^γ)` changes only the constant.

   *The class of estimators.* The theorem covers weights `ω_x(𝐒)` that depend on `x`, `𝐒`, and `n`.
   The weights of `θ̂` also depend on the proto-sites and on which untreated sites are potential,
   and `𝐒` does not determine those, so `θ̂` is outside the class for which "`θ̂` achieves the
   minimax rate" is claimed. The proof covers weights that depend on any randomness of the design
   that is independent of the outcomes, and `exists_signs` (Step 3) is already stated that way.

   Lean also proves the Paley–Zygmund chain of Step 2 with the paper's constants (`1/12` in eq.
   `pz_bound`, then `1/24`) and Step 3.

7. **Eq. `Bconv` scaling and a dropped cross term in Theorem 4 (minor; hand argument, Lean for the
   three-site example).** As displayed, `ℬₙ` converges to `Vol(B(0, 2))∫(τ_∞ − τ̄_∞)²f²`. With the
   paper's normalization `ℬₙ` is of order `βₙᵈ` and tends to zero; `βₙ^{−d}ℬₙ` has the displayed
   limit, which is what Theorem 4 compares with `βₙ^{−d}σₙ²`. The last display of Step 4 in the
   proof also drops `β^{−d}` factors (nit).

   Separately, `ℬₙ` can be negative in finite samples: on three sites at `0, 3/2, 3` with
   `r = 1` and `τ = (1, −2, 1)`, `ℬₙ = −8/9` and `B̃ = −2/9`, so `E σ̃² = Var(θ̂*) − 2/9` for
   every `p` (`bPaper_neg`, `E_sigmaOracle_lt_var`). The paper only claims asymptotic
   conservativeness, which this does not contradict; I tag it as context for Theorem 4.

   Step 1 of the proof also drops a cross term. Writing `Wᵢ − τ̄ = Zᵢ* + (τᵢ − τ̄)` with `Zᵢ* = Wᵢ −
   τᵢ`, the double sum `n⁻²βₙ^{−d}∑ᵢⱼKᵢⱼ(Wᵢ − τ̄)(Wⱼ − τ̄)` splits into the `Z*Z*` term, the
   `ℬₙ`-type term, and `2n⁻²βₙ^{−d}∑ᵢ∑ⱼKᵢⱼZᵢ*(τⱼ − τ̄)`. The proof treats only the first two. The
   cross term has mean zero given `𝒳ₙ`. It is `n⁻²βₙ^{−d}∑ᵢaᵢZᵢ*` with `aᵢ = 2∑ⱼKᵢⱼ(τⱼ − τ̄)`, and
   `|aᵢ| ≤ C·N(i, 2rₙ)`. The covariance bounds of Lemma B.4, with sums of powers of `N(i, 2rₙ)` in
   place of a maximum, give it variance `O_p(βₙᵈ)`, so it is `o_p(1)`. (An earlier version of this
   note had `O(βₙᵈ/n)`, which was an arithmetic slip.) The proof does not make this argument.

8. **Lemma B.6, two-ball form (minor; hand argument, with an exact grid check).** The lemma bounds
   `P(X̃ ∈ B(x, r) ∩ B(x′, r′))` below by a multiple of `Vol(B(x, min{r, ρ}) ∩ B(x′, min{r′, ρ}))`,
   for any `x, x′ ∈ supp f` and `r, r′ ≥ 0`. At a reentrant corner in `d = 2` this fails at every
   scale. Let `supp f` be L-shaped, locally the plane minus the open first quadrant, and take `x =
   (t, 0)`, `x′ = (0, t)`, and `r = r′ = s` with `t/√2 < s < t` and `s ≤ ρ`. The lens is nonempty
   and lies inside the removed quadrant, so the probability is zero and the bound is positive
   (`test_lemma_b6_lens`). (An earlier version of this note described the lemma as one about points
   at distance at most `s`, which it is not.) The proof deduces the two-ball bound from the cone at
   `x` alone. Theorem 2 uses only `x = x′`, where the cone condition gives the bound, and TauCeti
   has that case for its Lipschitz domains (see "Upstream search").

9. **Assumption 2 (minor; hand argument).** It asks for one `M` with `∫_B |Yₓ(S)| dη(x) < M` for
   every bounded `B` and every `n`. Lean states it that way (`BoundedResponse`).

   *It fails in the paper's simulation.* There `η` is Poisson with intensity 1 on a growing region
   and outcomes have `N(0, 1)` noise, so the integral over a large ball grows with its volume. A
   version with `B` of bounded diameter also fails there, because the noise and the Poisson counts
   are unbounded over a growing region; it holds in expectation. The first clause,
   `η`-mass above `c₀` in every annulus, fails too: the annulus is a disc of radius `1/2`, which is
   empty with probability `e^{−π/4} ≈ 0.456`.

   *Read literally, it makes Theorem 2 false.* Average the site means over a grid of spacing `L`
   placed at a uniformly random offset in the region, with all its points treated. By Assumption 1
   each `μ(s, S)` is within `c(L − sup Δ)^{−γ}` of `μ(s, {s})`. For `L > 2 sup Δ` the annuli are
   disjoint, so `∑ₛ|μ(s, S)| ≤ M/c₀` over the grid, and the same holds for `S = ∅`. Averaging over
   the offset, with `f` bounded, gives `|θ₀| ≤ C(L^{−γ} + (L/λₙ)ᵈ)`. The choice
   `L = λₙ^{d/(d+γ)}` makes `θ₀ = O(λₙ^{−dγ/(d+γ)})`, which is smaller than the rate
   `λₙ^{−dγ/(d+2γ)}` of Theorem 2, so the estimator that is always zero beats the lower bound. The
   outcomes of the proof, of size `a⁻¹` or a constant over the whole region, also break the printed
   assumption. An independent reader rederived this argument, for bounded `f`.

   The proofs integrate only over sets of bounded diameter (balls of radius of order `sup Δ`), so
   the intended assumption is one `M` for all `B` of diameter at most a fixed bound. The outcomes in
   the proof of Theorem 2 are bounded, so they satisfy that version when `η` gives bounded mass to
   such sets.

10. **Typos and small points (nit, except where noted).** The `θ̂*` display writes `μ(Xᵢ, {∅})` for
    `μ(Xᵢ, ∅)`. "Separated by at least `r`" is "more than `r`". "‖X̃ᵢ − X̃ⱼ‖ > 2rₙ" should be in
    `X`, not `X̃`. Remark 1 writes `liminf βₙ^{d/2}σₙ > 0` for `liminf βₙ^{−d/2}σₙ > 0`. Lemma A.1
    is stated for `λ⁻¹supp(f)` where `λ supp(f)` is meant, and its proof writes `o(tₙᵈ)` for
    `o(tₙ^{−d})` and `sₙ` for `tₙ`. The case list in Theorem 1's CLT omits the pattern `i = k ≠ j =
    l`, which has the same order as cases it lists. Theorem 4's proof gets `τ(λₙ(x + βₙu)) → τ_∞(x)`
    from convergence at `x` alone; continuity of translations in `L²` gives what it needs. Theorem 2
    needs `a^{1/γ} = o(λₙ)`, so `bₙ` must first be reduced. The interval `Δ` must be bounded, since
    the proofs use `sup Δ`. (Source reading and hand checks.)

11. **Example 2 is false as printed (minor; Lean).** It says Assumption 5 holds if the outcomes are
    translation invariant, `Yₓ(S) = Y_{x+z}(S + z)`. The site means also depend on where the units
    are. Take `η` = Lebesgue measure plus a unit atom at 0, `Δ = [0, 1]`, and
    `Yₓ(S) = 1{S ∩ B(x, 1/2) ≠ ∅}`, which is translation invariant and satisfies Assumption 1 with
    `c = γ = 1`. Then `μ(s, {s})` is `2/3` for `|s| ≤ 1/2` and `1/2` for `|s| > 1`, so
    `μ(λₙX̃₁, {λₙX̃₁})` depends on `n` (`translationInvariant_not_scaledSiteMeans`, with
    `λₙ = n + 1` and `X̃₁` uniform on `[0, 1]`). Neither a finite set of units
    nor a draw of the simulation's Poisson process is translation invariant. If `η` is translation
    invariant as well, `μ¹` and `μ⁰` are constants and Assumption 5 holds
    (`scaledSiteMeans_of_translationInvariant`).

    The outcome is bounded, and every annulus has mass at least 2, but the outcome meets Assumption
    2 only in the bounded-diameter form of finding 9. Both the example and its repair take one
    outcome model for all `n`; translation-invariant outcomes that change with `n` break Assumption
    5 even with Lebesgue `η`. The review proposed moderate. I use minor: this is a missing
    hypothesis in an example, and no theorem uses it.

12. **Example 1 is false as printed (minor; Lean).** Its first sentence says Assumption 5 holds if
    `Yₓ(S) = g(x/λₙ, S/λₙ)` with `g` free of `n`. The annulus does not scale with `λₙ`, so the mean
    over it does depend on `n`: for `g(y, S) = min(y², 1)`, Lebesgue `η`, and `Δ = [0, 1]`,
    `μ(λₙx, ∅) = x² + 1/(3λₙ²)` while `λₙ(1 − |x|) ≥ 1` (`scaledOutcome_not_scaledSiteMeans`). The
    dependence vanishes in the limit: where `g(·, {x})` and `g(·, ∅)` are continuous,
    `μ(λₙx, {λₙx}) → g(x, {x})` and `μ(λₙx, ∅) → g(x, ∅)` (`tendsto_siteMean_scaledOutcome`). A
    version of Assumption 5 with uniform convergence should serve Theorems 3 and 4; I did not check
    their proofs line by line.

    This class also has no spillovers under Assumption 1. If `c` and `γ` do not depend on `n`, then
    `g(y, S)` depends on `S` only through whether `y ∈ S` (`eq_of_scaledOutcome_spillover`), so a
    treatment affects no unit at another location, and `τ = 0` when `η` has no atoms.

    The example's second instance, `Yₓ(S) = ∑_{s∈S} w_{xs}κ_s` with `κ_s` a continuous function of
    `s/λₙ`, is not of the form `g(x/λₙ, S/λₙ)`, since `w` is a function of the unscaled distance.
    For it `μ(s, {s})` is `κ_s` times the mean of `w` over the annulus, so Assumption 5 does hold
    exactly, at every `n`, when that mean is the same at every site, in particular when `η` is
    translation invariant (by hand). It also violates Assumption 1 as printed, because the supremum
    there is over every finite `S` and the sum is unbounded.

13. **The simulation (minor; numerical and by hand).** The design has units from a Poisson process
    of intensity 1, `Δ = [0, 0.5]`, and `αₓ = 1 + x₁/λₙ` on a region symmetric about 0. The weights
    are `min{‖x − s‖^{−4}, 1} = 1` inside the disc, so `τ(s)` is the mean of `αₓ` over the units in
    the disc. With the paper's convention that an empty disc counts as 0 (`0/0 = 0`), and averaging
    over the Poisson units, `θ₀ = (1 − e^{−π/4})·1 = 0.544`. The table reports `0.8157` to `0.8165`,
    which is `1.5 × 0.544 = 0.816`. A mean of `αₓ` equal to 1.5 would fit, for example
    `1 + |x₁|/λₙ`; I cannot tell whether the text or the code is off. If empty discs were left out,
    the printed design would give `θ₀ = 1`, which does not fit either.

    The same paragraph says Assumption 1 holds for any `γ ∈ (0, 3)`. It holds for no `γ`, because
    Assumption 1 ranges over all finite sets `S`: `m` treated points at distance about 2 from `x`
    move `Yₓ` by about `m/16` (`test_simulation_assumption1_fails`). Sets with separated points
    are what the design produces, and for those the weights do decay.

14. **The variance estimator can be negative (remark; exact computation).** The kernel
    `1{‖Xᵢ − Xⱼ‖ ≤ 2r}` is not positive semidefinite. With sites at `0, 3/2, 3`, `r = 1`,
    `p = 1/2`, `Y ≡ 1`, and coins `(1, 0, 1)`, `σ̂² = −32/81`
    (`test_variance_estimator_can_be_negative`), so the recommended interval need not exist in a
    finite sample. If Theorem 4 holds, the probability of this tends to zero.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Lemma B.3 | asStated | moderate | True, but the proof for `|S| = 3, 4` fails (finding 1). |
| Lemma B.2 | notFormalized | moderate | False at sharp boundary points and, for slow rates, in the interior (finding 2). |
| Lemma B.1 | notFormalized | moderate | `(hbc)` too weak; eq. `Norder` false for slow rates (finding 3). |
| Thm 1 | partialProof | moderate | CLT proof uses eq. `Norder` (finding 3); bias part proved. |
| Thm 3 | notFormalized | moderate | Uniform `Nᵢ` approximation fails (finding 4). |
| Eq. `Zbias` | corrected | minor | `r^{−γ}` for `(r − sup Δ)^{−γ}` (finding 5). |
| Thm 2 | notFormalized | minor | Step 1's outcome violates Assumption 1 away from the region; the class omits `θ̂` (finding 6). |
| Thm 4 | notFormalized | minor | Eq. `Bconv` missing `βₙ^{−d}`; Step 1 drops a mean-zero cross term (finding 7). |
| Lemma B.4 | notFormalized | moderate | The proof of the rate uses eq. `Norder`, which is false for slow rates (finding 2); the covariances are exact. |
| Lemma B.6 | notFormalized | minor | Two-ball form false; unused (finding 8). |
| Assumption 2 | asStated | minor | One `M` for every bounded `B` is too strong (finding 9). |
| Example 1 | corrected | minor | Convergence holds, not equality (finding 12). |
| Example 2 | corrected | minor | `η` must be translation invariant (finding 11). |
| Lemma A.1, §3.1, Remark 1 | notFormalized, asStated, partialProof | nit | Typos (finding 10). |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| All design results | proto-sites fixed, `η` fixed | the statements condition on `𝒳ₙ` | as in the paper's design-based steps |
| Eq. `Zbias`, Theorem 1 (bias) | `sup Δ` strictly below `r`, or at most `r/2` for the rate | the corrected radius is `r − sup Δ` | the paper has `Δ` fixed and `r → ∞`; that `Δ` is bounded is not stated |
| Eq. `Zbias`, Theorem 1 (bias) | proto-sites in the region | Assumption 2 is about `S ⊆ ℛ` | implied by the setting |
| Assumption 2 | `x ↦ Yₓ(S)` is measurable | the integral presupposes it | implicit |
| §3.1 | `τ` integrable under `F` | `θ₀` is an integral of `τ` | presupposed by the definition of `θ₀`; independence of the proto-sites is not needed |
| Theorem 2, Step 1 (`stepY_spillover`) | `‖x − k(x)‖ ≤ h` for every `x` | the printed outcome fails without it | not true of the paper's cover away from the region (finding 6); `stepYLocal_spillover` drops it |
| Theorem 2, Step 1 | `c ≥ 2^γ` | the outcome moves by `h^{−γ}` within `2h` | allowed by the existential `c` in Assumption 1 |
| Example 2 (repair) | `η` translation invariant, outcomes free of `n`, `Δ` measurable | without the first the example is false | added (finding 11) |
| Example 1 (repair) | `λₙ → ∞`, `Δ` bounded, annuli of positive finite mass, integrable outcomes, `g(·, {x})` and `g(·, ∅)` continuous at `x` | convergence of the mean over a shrinking set | the last two are added; the others are in the setting or Assumption 2 |
| Lemma B.5 | `σ > 0`; `A` relates each `i` to itself unless `Zᵢ` is constant | division by `σ`; the neighbourhood of `i` must contain `i` | the first is implicit; the second follows from the definition of a dependency graph with `S₁ = S₂ = {i}` |
| Lemma B.3 | none | the bound holds for every finite configuration | — |

## Not formalized

- **The CLT (Theorem 1).** Lemma B.5 is proved, so what is missing is the asymptotic part: the
  orders of its two terms under random proto-sites, and the step from the Wasserstein distance to
  convergence in distribution.
- **Random proto-sites.** Lemmas B.1 and B.2, the rate in Lemma B.4, the limits in Theorems 3 and 4,
  eq. `Bconv`, and the almost-sure statements need counts of `n` i.i.d. points in shrinking balls,
  with their moments and maxima, and volumes of balls intersected with a Lipschitz domain. Not
  attempted.
- **The minimax rate (Theorem 2).** The probabilistic steps are proved. The reduction from a linear
  estimator to a signed sum, the packing asymptotics (Lemma A.1), and the one-ball case of
  Lemma B.6 are not.
- **Assumptions 3 and 4, Remark 3.** Continuity and limit conditions on `f` and on the outcome
  means.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-24-faridani-leung-rederiv.txt`, `2026-12-24-faridani-leung-rederiv2.txt`, and
`2026-12-24-faridani-leung-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Local-dependence Wasserstein bound (Lemma B.5; Ross 2011) | present, used | `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le` (PaperLib, `Probability/SteinMethod/LocalDependence.lean`), applied to `Zᵢ/σ` in `Stein.lean` |
| Ball mass in a Lipschitz domain (Lemma B.6, `x = x′`) | present, not used | `Set.IsLipschitzDomain.exists_pos_mul_measure_closedBall_le_measure_closedBall_inter` (TauCeti, `Analysis/Sobolev/LipschitzDomain/MeasureDensity.lean`), for a compact frontier |
| Cone condition (Definition B.2) | present, not used | `TauCeti.InteriorConeCondition` (`NumericalAnalysis/KernelInterpolation/InteriorCone.lean`); `HasInteriorConeCondition` (PaperLib, `NumericalAnalysis/ScatteredData/LocalReproduction.lean`). Not compared with Adams's definition |
| Packing numbers (Lemma A.1) | partial | Mathlib `Topology/MetricSpace/CoveringNumbers.lean`; `TauCeti.packingNumber_mul_le_measure_cthickening` (`MeasureTheory/Covering/PackingNumber.lean`) gives an upper bound by volume. No two-sided asymptotic for a scaled set was found |
| Poisson point processes | partial | TauCeti `Probability/PointProcess/Poisson/`, PaperLib `Probability/PointProcess/`. The proto-sites are `n` i.i.d. points; the search `binomial (point )?process` finds only the negative binomial process |
| Matérn type II thinning | absent | terms `Mat(e|é)rn` (covariance kernels only), `hard.?core` (the lattice and complexity-theory notions only), `dependent thinning` (no hits), and `thinning` (independent thinning only). Proved in `Design.lean` |
| U-statistic limits (Theorems 3 and 4) | present, not checked against the proofs | PaperLib `Statistics/Asymptotic/UStatisticWLLN.lean`, `UStatisticLaw.lean`, and `Probability/Concentration/UStatisticHoeffding.lean`; TauCeti `Statistics/Samples/UStatistic.lean`. The paper's kernels change with `n`, which these may not allow |
| Paley–Zygmund | present, proved again | TauCeti `Probability/Moments/PaleyZygmund.lean` and PaperLib have it for random variables; `paley_zygmund` is the `FiniteDesign` form without square roots |
| Fourth moment of a Rademacher sum | present in other forms, proved again | Khintchine's inequality in PaperLib `Analysis/BanachLocalTheory/Kahane.lean`; `E_radSum_four_le` has the constant 3 in the `FiniteDesign` form |

## Modules

| File | Contents |
|---|---|
| `Setting.lean` | Assumptions 1, 2, and 5, annuli, `μ(s, S)`, `τ(s)` |
| `Design.lean` | Rankings, `IsPotential`, `ρᵢ`, eq. `Se2`, the design, `θ̂*` and its mean, Remark 2 |
| `Bias.lean` | `θ̂`, eq. `Zbias` corrected, `E W = 2`, Theorem 1's bias bound and rate, unbiasedness for `θ₀` |
| `Product.lean` | Lemma B.3 for every `|S|` |
| `Variance.lean` | Lemma B.4's covariances, eq. `s2e`, the oracle variance estimator, `B̃ = ℬₙ + …` |
| `Stein.lean` | Lemma B.5 |
| `Minimax.lean` | Paley–Zygmund, Rademacher sums, Theorem 2 Steps 1–3, eq. `optr`, Remark 1 |
| `Examples.lean` | Examples 1 and 2: counterexamples, repairs, and witnesses |
| `Witness.lean` | counterexamples (eq. `Zbias`, `ℬₙ < 0`, Lemmas B.2 and B.3) and witnesses |
| `Paper.lean` | the index, by the paper's numbering |

## Statement grades

Back-translated by a reviewer who read only the Lean, then updated on 2026-12-24 by the session that
changed the statements. The entries for the statements that session added or changed (Assumptions 1, 2,
and 5, §3.1, eq. `Zbias`, Theorem 1's bias bounds, Theorem 2's Step 1, Examples 1 and 2, and
Lemma B.5) were then checked by an independent reader, who agreed with every grade.

```yaml
- alias: assumption_1
  label: "Assumption 1"
  grade: matched
  back_translation: |
    Definition. Assumption 1 for (c,gamma): for all x, all s > 0 and all finite A, A' with the same
    members within closed distance s of x, |Y_x(A) - Y_x(A')| ≤ c s^-gamma. The point x ranges over
    a whole pseudometric space and A, A' over all its finite subsets; c and gamma are given.
- alias: assumption_2
  label: "Assumption 2"
  grade: regularity
  back_translation: |
    Definition, for one measure eta, one outcome model and given constants. Ann(s) = {x : dist(x,s)
    in Delta}. Assumption 2 for (c0,M) on a region R: c0 > 0, eta(Ann(s)) exceeds c0 for every point
    s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)| over B is below M for every bounded B
    and finite A in R. M does not depend on B. Measurability is stated explicitly. The paper's
    uniformity in n is uniformity of c0 and M over a sequence of such models.
- alias: assumption_5
  label: "Assumption 5"
  grade: matched
  back_translation: |
    Definition. Given a unit measure eta, distances Delta, outcome models Y^n, scales lambda_n and a
    law F0 on the space: there are functions m1, m0, continuous on the support of F0 and not
    depending on n, such that for every n and F0-almost every x, mu_n(lambda_n x, {lambda_n x}) =
    m1(x) and mu_n(lambda_n x, empty) = m0(x), where mu_n(s,A) is the eta-average of Y^n_x(A) over
    the points x whose distance to s is in Delta.
- alias: sec_2_2_separation
  label: "§2.2"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: for every ranking theta, two
    distinct sites i != j with dist(X_i,X_j) ≤ r cannot both be potential. So distinct potential
    sites are strictly more than r apart.
- alias: sec_2_3_rho
  label: "§2.3"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0, then for every i,
    P(M_i = 1) = 1/N_i.
- alias: sec_3_1_unbiased
  label: "§3.1"
  grade: regularity
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. The space carries a measure eta (the units). Outcomes Y_x(A) are real,
    for x a point and A a finite set of points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in
    Delta} and mu(s,A) is the integral of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S
    = {X_j : M_j = 1 and D_j = 1}, thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)),
    theta* = n^-1 sum_i M_i N_i (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). tau(s) =
    mu(s,{s}) - mu(s,empty). Claim: let r ≥ 0, p in the open interval (0,1), I nonempty, and let the
    proto-sites be random, each X_i having the same law F (independence not assumed), with tau
    integrable under F. Then the average over the proto-sites of E[theta*] equals the integral of
    tau against F, which is theta_0.
- alias: sec_3_1_conditional_mean
  label: "§3.1"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. Claim: for r ≥ 0, p in the
    open interval (0,1) and any fixed mu1, mu0: E[theta*] = n^-1 sum_i (mu1_i - mu0_i).
- alias: eq_zbias_counterexample
  label: "Eq. Zbias"
  grade: counterexample
  back_translation: |
    On the real line let eta be Lebesgue measure plus an atom of mass 3 at 1/2, Delta = [0,1/2], r =
    1, and Y_x(A) = 5/3 if x = 1/2 and A meets [21/20, 11/10], else 0. Claim: Assumption 1 holds
    with c = gamma = 1; Assumption 2 holds with c0 = 1/2, M = 6, on the whole line; and for any two
    proto-sites X_0 in [0,1/20) and X_1 in [21/20,11/10], both are potential under every ranking
    and, when both coins are heads, |mu(X_0,S) - mu(X_0,{X_0})| exceeds 1 * 1^-1. So the printed
    bound c r^-gamma fails, for an open set of positions, under the paper's assumptions.
- alias: eq_zbias_site
  label: "Eq. Zbias"
  grade: repair
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The space
    carries a measure eta (the units). Outcomes Y_x(A) are real, for x a point and A a finite set of
    points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in Delta} and mu(s,A) is the integral
    of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S = {X_j : M_j = 1 and D_j = 1},
    thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)), theta* = n^-1 sum_i M_i N_i
    (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). Assumption 1 for (c,gamma): for all x, all s
    > 0 and all finite A, A' with the same members within closed distance s of x, |Y_x(A) - Y_x(A')|
    ≤ c s^-gamma. Assumption 2 for (c0,M) on a region R: c0 > 0, eta(Ann(s)) exceeds c0 for every
    point s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)| over B is below M for every
    bounded B and finite A in R. Claim: if c ≥ 0, Assumptions 1 and 2 hold, every X_i is in R, every
    t in Delta is ≤ delta, delta strictly below r, and site i is potential, then |mu(X_i,S) -
    mu(X_i,A_i)| ≤ c (r - delta)^-gamma, where A_i = {X_i} if D_i = 1 and A_i is empty if D_i = 0.
    This is the printed display with r - delta for r, and it also covers untreated potential sites.
- alias: eq_zbias_corrected
  label: "Eq. Zbias"
  grade: repair
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. The space carries a measure eta (the units). Outcomes Y_x(A) are real,
    for x a point and A a finite set of points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in
    Delta} and mu(s,A) is the integral of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S
    = {X_j : M_j = 1 and D_j = 1}, thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)),
    theta* = n^-1 sum_i M_i N_i (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). Assumption 1 for
    (c,gamma): for all x, all s > 0 and all finite A, A' with the same members within closed
    distance s of x, |Y_x(A) - Y_x(A')| ≤ c s^-gamma. Assumption 2 for (c0,M) on a region R: c0 > 0,
    eta(Ann(s)) exceeds c0 for every point s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)|
    over B is below M for every bounded B and finite A in R. W = n^-1 sum_i M_i N_i (1/p if D_i = 1,
    else 1/(1-p)). Claim: if c ≥ 0, Assumptions 1 and 2 hold, every X_i is in R, every t in Delta is
    ≤ delta, delta strictly below r and p in the open interval (0,1), then for every draw |thetahat
    - theta*| ≤ c (r - delta)^-gamma W.
- alias: eq_zbias_geometry
  label: "Eq. Zbias"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. S = {X_j : j
    potential and D_j = 1}. Claim: if site i is potential and x is within delta of X_i, then every
    point y with dist(x,y) ≤ r - delta belongs to S iff it belongs to ({X_i} if D_i = 1, else the
    empty set).
- alias: thm_1_EW
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. W = n^-1 sum_i M_i N_i (1/p if D_i = 1, else 1/(1-p)). Claim: if I is
    nonempty, r ≥ 0 and 0 < p < 1, then E[W] = 2.
- alias: thm_1_bias
  label: "Theorem 1"
  grade: weaker
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. The space carries a measure eta (the units). Outcomes Y_x(A) are real,
    for x a point and A a finite set of points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in
    Delta} and mu(s,A) is the integral of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S
    = {X_j : M_j = 1 and D_j = 1}, thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)),
    theta* = n^-1 sum_i M_i N_i (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). Assumption 1 for
    (c,gamma): for all x, all s > 0 and all finite A, A' with the same members within closed
    distance s of x, |Y_x(A) - Y_x(A')| ≤ c s^-gamma. Assumption 2 for (c0,M) on a region R: c0 > 0,
    eta(Ann(s)) exceeds c0 for every point s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)|
    over B is below M for every bounded B and finite A in R. Claim: if I is nonempty, r ≥ 0, c ≥ 0,
    Assumptions 1 and 2 hold, every X_i is in R, every t in Delta is ≤ delta, delta strictly below r
    and p in the open interval (0,1), then (i) E|thetahat - theta*| ≤ 2c (r-delta)^-gamma and (ii)
    |E[thetahat] - n^-1 sum_i (mu(X_i,{X_i}) - mu(X_i,empty))| ≤ 2c (r-delta)^-gamma. No normal
    limit is stated.
- alias: thm_1_bias_rate
  label: "Theorem 1"
  grade: weaker
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. The space carries a measure eta (the units). Outcomes Y_x(A) are real,
    for x a point and A a finite set of points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in
    Delta} and mu(s,A) is the integral of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S
    = {X_j : M_j = 1 and D_j = 1}, thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)),
    theta* = n^-1 sum_i M_i N_i (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). Assumption 1 for
    (c,gamma): for all x, all s > 0 and all finite A, A' with the same members within closed
    distance s of x, |Y_x(A) - Y_x(A')| ≤ c s^-gamma. Assumption 2 for (c0,M) on a region R: c0 > 0,
    eta(Ann(s)) exceeds c0 for every point s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)|
    over B is below M for every bounded B and finite A in R. Claim: if I is nonempty, r > 0, gamma ≥
    0, c ≥ 0, Assumptions 1 and 2 hold, every X_i is in R, every t in Delta is ≤ delta, delta ≤ r/2
    and p in the open interval (0,1), then E|thetahat - theta*| ≤ 2 * 2^gamma c r^-gamma. No normal
    limit is stated.
- alias: thm_1_Op
  label: "Theorem 1"
  grade: weaker
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. The space carries a measure eta (the units). Outcomes Y_x(A) are real,
    for x a point and A a finite set of points. For a set Delta of reals, Ann(s) = {x : dist(x,s) in
    Delta} and mu(s,A) is the integral of Y_x(A) over Ann(s) divided by eta(Ann(s)), with 0/0 = 0. S
    = {X_j : M_j = 1 and D_j = 1}, thetahat = n^-1 sum_i M_i N_i mu(X_i,S)(D_i/p - (1-D_i)/(1-p)),
    theta* = n^-1 sum_i M_i N_i (mu(X_i,{X_i}) D_i/p - mu(X_i,empty)(1-D_i)/(1-p)). Assumption 1 for
    (c,gamma): for all x, all s > 0 and all finite A, A' with the same members within closed
    distance s of x, |Y_x(A) - Y_x(A')| ≤ c s^-gamma. Assumption 2 for (c0,M) on a region R: c0 > 0,
    eta(Ann(s)) exceeds c0 for every point s, x ↦ Y_x(A) is measurable, and the integral of |Y_x(A)|
    over B is below M for every bounded B and finite A in R. Claim: if I is nonempty, r > 0, gamma ≥
    0, c ≥ 0, Assumptions 1 and 2 hold, every X_i is in R, every t in Delta is ≤ delta, delta ≤ r/2
    and p in the open interval (0,1), then for every K > 0: P(|thetahat - theta*| ≥ K r^-gamma) ≤
    2^(gamma+1) c / K. The bound is the same for all positions and all n, so it gives the
    O_p(r^-gamma) claim. No normal limit is stated.
- alias: remark_1
  label: "Remark 1"
  grade: weaker
  back_translation: |
    For all real d > 0 and gamma > 0: 1/(1 + d/(2 gamma)) exceeds 4/5 if and only if gamma exceeds
    2d.
- alias: eq_optr
  label: "Eq. optr"
  grade: matched
  back_translation: |
    For all real lambda > 0, d > 0, gamma > 0, with beta = lambda^(-1/(1 + d/(2 gamma))): (beta
    lambda)^-gamma = beta^(d/2), and beta^(d/2) = lambda^(-d/(2 + d/gamma)).
- alias: remark_2
  label: "Remark 2"
  grade: weaker
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0, E[sum_i M_i] = sum_i
    1/N_i.
- alias: thm_2_pz
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Generic Paley-Zygmund. For any probability distribution on a finite set, any Z ≥ 0 and theta in
    [0,1]: (1-theta)^2 (E Z)^2 ≤ P(Z ≥ theta E Z) E[Z^2].
- alias: thm_2_fourth
  label: "Theorem 2"
  grade: side result
  back_translation: |
    R = (R_k), k in a finite set K, are independent uniform signs +-1; w_k are arbitrary fixed
    reals. For every subset T of K: E (sum_{k in T} w_k R_k)^4 ≤ 3 (sum_{k in T} w_k^2)^2.
- alias: thm_2_pz_bound
  label: "Theorem 2"
  grade: side result
  back_translation: |
    R = (R_k), k in a finite set K, are independent uniform signs +-1; w_k are arbitrary fixed
    reals. With S = sum_{k in K} w_k R_k: P(S^2 ≥ (1/2) sum_k w_k^2) ≥ 1/12.
- alias: thm_2_step_2
  label: "Theorem 2"
  grade: side result
  back_translation: |
    R = (R_k), k in a finite set K, are independent uniform signs +-1; w_k are arbitrary fixed
    reals. K nonempty, J = |K|. If t ≥ 0 and 2 t^2 J ≤ (sum_k |w_k|)^2, then P(sum_k w_k R_k ≥ t) ≥
    1/24.
- alias: thm_2_step_3
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For any finite probability space Omega with any distribution, any nonempty finite K (J = |K|),
    any random weights w_k(omega), and reals t ≥ 0, C ≥ 0 with 2 t^2 J ≤ C^2: there is one fixed
    sign vector s in {+-1}^K (not depending on omega) such that P(sum_k |w_k(omega)| ≥ C)/24 ≤
    P(sum_k w_k(omega) s_k ≥ t).
- alias: thm_2_step_1
  label: "Theorem 2"
  grade: side result
  back_translation: |
    For any map k : E → E on a pseudometric space and reals h, gamma, define Y_x(A) = h^-gamma if
    dist(x,k(x)) ≤ h and some y in A has dist(k(x),y) ≤ h, and Y_x(A) = 0 otherwise. Claim: if h >
    0, gamma ≥ 0 and c ≥ 2^gamma, this Y satisfies Assumption 1 with constants c, gamma.
- alias: thm_2_step_1_counterexample
  label: "Theorem 2"
  grade: side result
  back_translation: |
    On the real line with gamma = 1, h > 0 and k identically 0, define Y_x(A) = h^-1 if some y in A
    has |y| ≤ h, else 0. Claim: for every real c, this Y does not satisfy Assumption 1 with
    constants c, 1.
- alias: thm_2_step_1_constant
  label: "Theorem 2"
  grade: side result
  back_translation: |
    On the real line with gamma = 1, h > 0 and k identically 0, define Y_x(A) = h^-1 if |x| ≤ h and
    some y in A has |y| ≤ h, else 0. Claim: for every c below 2, this Y does not satisfy Assumption
    1 with constants c, 1.
- alias: thm_3_decomposition
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. Claim: for r ≥ 0, 0 < p <
    1, any mu1, mu0: Var(sum_i (w_i - tau_i)) = (p(1-p))^-1 sum_i N_i ((1-p) mu1_i + p mu0_i)^2 +
    (1/2) sum_i sum_j 1{d_ij ≤ r} (tau_i - tau_j)^2 + sum_i sum_j 1{r < d_ij ≤ 2r} m_ij/(N_i + N_j -
    m_ij) tau_i tau_j, where d_ij = dist(X_i,X_j).
- alias: thm_4_mean
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. taubar = n^-1 sum_i tau_i;
    k_ij = 1{dist(X_i,X_j) ≤ 2r}. sigma~^2 = n^-2 sum_ij k_ij (w_i - taubar)(w_j - taubar); Btilde =
    n^-2 sum_ij k_ij (tau_i - taubar)(tau_j - taubar). Claim: for r ≥ 0, 0 < p < 1: E[sigma~^2] =
    Var(theta*) + Btilde.
- alias: thm_4_bias_term
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. For site
    means mu1, mu0, tau_i = mu1_i - mu0_i, taubar their mean, k_ij = 1{dist ≤ 2r}: with Btilde =
    n^-2 sum_ij k_ij (tau_i - taubar)(tau_j - taubar) and Bn the same sum restricted to j != i, if r
    ≥ 0 then Btilde = Bn + n^-2 sum_i (tau_i - taubar)^2.
- alias: thm_4_negative
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Instance: three proto-sites on the line at 0, 3/2, 3, r = 1, mu1 = (1,-2,1), mu0 = 0 (so tau =
    (1,-2,1), taubar = 0); kernel k_ij = 1{dist ≤ 2}. Claim: n^-2 sum_i sum_{j != i} k_ij (tau_i -
    taubar)(tau_j - taubar) = -8/9.
- alias: thm_4_not_conservative
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Instance: three proto-sites on the line at 0, 3/2, 3, r = 1, mu1 = (1,-2,1), mu0 = 0 (so tau =
    (1,-2,1), taubar = 0); kernel k_ij = 1{dist ≤ 2}. Design: uniform ranking and iid Bernoulli(p)
    coins. Claim: for every 0 < p < 1, E[sigma~^2] < Var(theta*), where sigma~^2 = n^-2 sum_ij k_ij
    (w_i - taubar)(w_j - taubar), w_i = M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = mean
    of w_i.
- alias: example_1_counterexample
  label: "Example 1"
  grade: counterexample
  back_translation: |
    On the real line let eta be Lebesgue measure, Delta = [0,1], lambda_n = n + 4, F0 uniform on
    [0,1], and Y^n_x(A) = min((x/lambda_n)^2, 1), which is g(x/lambda_n, A/lambda_n) for g(y,A) =
    min(y^2,1). Claim: every Y^n satisfies Assumption 1 with c = gamma = 1, and Assumption 5 fails
    for this sequence.
- alias: example_1_limit
  label: "Example 1"
  grade: repair
  back_translation: |
    Let g be a real function of a point and a finite set of points of a real normed space, and
    Y^n_x(A) = g(x/lambda_n, A/lambda_n). Suppose lambda_n → infinity, Delta is bounded above, every
    annulus Ann(s) has nonzero finite eta-mass, and every Y^n_x(A) is integrable over every annulus.
    Claim: at every x where y ↦ g(y,{x}) and y ↦ g(y,empty) are continuous, mu_n(lambda_n x,
    {lambda_n x}) → g(x,{x}) and mu_n(lambda_n x, empty) → g(x,empty). This is a limit statement in
    place of the printed equality for every n.
- alias: example_1_no_spillovers
  label: "Example 1"
  grade: side result
  back_translation: |
    With Y^n_x(A) = g(x/lambda_n, A/lambda_n) and lambda_n → infinity: if gamma > 0 and every Y^n
    satisfies Assumption 1 with the same c, gamma, then g(y,A) = g(y,A') whenever A and A' agree on
    whether they contain y.
- alias: example_2_counterexample
  label: "Example 2"
  grade: counterexample
  back_translation: |
    On the real line let eta be Lebesgue measure plus a unit atom at 0, Delta = [0,1], Y_x(A) = 1 if
    A has a point within 1/2 of x, else 0. Claim: Y_x(A) = Y_(x+z)(A+z) for all z; Assumption 1
    holds with c = gamma = 1; Y takes values in [0,1]; every annulus has mass at least 2; and
    Assumption 5 fails for the constant sequence Y, lambda_n = n + 1 and F0 uniform on [0,1].
- alias: example_2_repaired
  label: "Example 2"
  grade: repair
  back_translation: |
    On a normed space with a measure eta invariant under right translation and a measurable set
    Delta: if Y_x(A) = Y_(x+z)(A+z) for all x, z, A, then for every sequence lambda_n and every law
    F0, Assumption 5 holds for the constant sequence Y. The invariance of eta is the hypothesis the
    example omits.
- alias: lemma_B2_grid
  label: "Lemma B.2"
  grade: substitute
  back_translation: |
    Instance family: for each natural m, 2m+2 proto-sites at the integers 0..2m+1, r = m + 1/2, i
    the site at 0 and j the site at m+1. Claim: dist(X_i,X_j) > r and N_i/(N_i - m_ij) = m + 1.
- alias: lemma_B3_general
  label: "Lemma B.3"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0, for every set S of
    (distinct) proto-sites: (prod_{s in S} N_s) P(all s in S potential) ≤ |S|!.
- alias: lemma_B3_stated
  label: "Lemma B.3"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0 and S is a set of at
    most 4 distinct proto-sites: (prod_{s in S} N_s) E[prod_{s in S} M_s] ≤ 24.
- alias: lemma_B3_induction
  label: "Lemma B.3"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: let r ≥ 0, S a set of size k
    whose distinct members are pairwise more than r apart, and Phi an event about theta that is
    unchanged when the ranks of any two elements of the union of the balls B_s, s in S, are swapped.
    Then (prod_{s in S} N_s) P(Phi and all s in S potential) ≤ k! P(Phi).
- alias: lemma_B3_proof_gap
  label: "Lemma B.3"
  grade: side result
  back_translation: |
    Instance family: for each natural K, proto-sites on the line: i at 0, j at 3/2, k at -3/2, K
    points 3/4 + l/(8(K+1)) and K points at their negatives (l = 0..K-1); r = 1. Claim: i, j, k are
    pairwise more than 1 apart; N_i/(N_i - m_ij - m_ik) = 2K+1; N_i/(N_i - m_ij) ≤ 2 and N_i/(N_i -
    m_ik) ≤ 2.
- alias: eq_se2
  label: "Eq. Se2"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0 and dist(X_i,X_j) > r:
    N_i N_j P(i and j both potential) = (N_i + N_j)/(N_i + N_j - m_ij).
- alias: eq_se2_bound
  label: "Eq. Se2"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0 and i != j: N_i N_j
    P(both potential) ≤ 2.
- alias: eq_se2_within
  label: "Eq. Se2"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if i != j and dist(X_i,X_j) ≤ r,
    then P(both potential) = 0.
- alias: eq_se2_indep
  label: "Eq. Se2"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. Probability
    is over a uniformly random theta only (positions fixed). Claim: if r ≥ 0 and dist(X_i,X_j) > 2r:
    P(both potential) = P(i potential) P(j potential).
- alias: lemma_B4_cov
  label: "Lemma B.4"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. Claim: for r ≥ 0, 0 < p <
    1 and all i, j (equal or not), with d = dist(X_i,X_j): E[w_i w_j] - tau_i tau_j = 1{i=j} [N_i
    ((1-p)mu1_i + p mu0_i)^2/(p(1-p)) + N_i tau_i^2] - 1{d ≤ r} tau_i tau_j + 1{r < d ≤ 2r}
    m_ij/(N_i + N_j - m_ij) tau_i tau_j.
- alias: lemma_B4_var
  label: "Lemma B.4"
  grade: side result
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. Claim: for r ≥ 0, 0 < p <
    1: E[w_i^2] = N_i (mu1_i^2/p + mu0_i^2/(1-p)).
- alias: eq_s2e
  label: "Eq. s2e"
  grade: matched
  back_translation: |
    Setting. Finitely many proto-sites i in I (n = |I|) at fixed positions X_i in a pseudometric
    space (coincident sites allowed); r real. B_i = {j : dist(X_i,X_j) ≤ r} (closed ball, contains i
    when r ≥ 0), N_i = |B_i|, m_ij = |B_i intersect B_j|. theta is a ranking (bijection I →
    {0..n-1}); site i is potential, M_i = 1, iff no j in B_i has a higher rank than i. The design
    draws theta uniformly and, independently, coins D_i iid Bernoulli(p); E, P, Var are over this
    design, positions fixed. For fixed real site means mu1_i, mu0_i: tau_i = mu1_i - mu0_i, w_i =
    M_i N_i (mu1_i D_i/p - mu0_i (1-D_i)/(1-p)), theta* = n^-1 sum_i w_i. Claim: for r ≥ 0, 0 < p <
    1, any mu1, mu0: Var(sum_i (w_i - tau_i)) = (p(1-p))^-1 sum_i N_i ((1-p) mu1_i + p mu0_i)^2 +
    (1/2) sum_i sum_j 1{d_ij ≤ r} (tau_i - tau_j)^2 + sum_i sum_j 1{r < d_ij ≤ 2r} m_ij/(N_i + N_j -
    m_ij) tau_i tau_j, where d_ij = dist(X_i,X_j).
- alias: lemma_B5
  label: "Lemma B.5"
  grade: matched
  back_translation: |
    Let Z_i, i in a finite set, be measurable real variables on a probability space with finite
    fourth moments and mean zero, and let A be a relation such that whenever no element of S1 is
    related to an element of S2 the families (Z_k), k in S1, and (Z_l), l in S2, are independent.
    Let σ > 0 with Var(sum_i Z_i) = σ^2. Claim: the 1-Wasserstein distance between the law of sum_i
    Z_i / σ and N(0,1) is at most σ^-3 sum_ijk E|Z_i Z_j Z_k| A_ij A_ik + sqrt(2)/(sqrt(pi) σ^2) *
    Var(sum_ij Z_i Z_j A_ij)^(1/2).
```

## Proof sketches

Written by the re-derivation reviewer and updated on 2026-12-24 for the statements that changed.

```yaml
- label: "Assumption 1"
  sketch: |
    This is a definition, with nothing to prove. `PtSpillover` states the decay condition for given
    `c` and `γ`, for every point `x` of the space and all finite treatment sets that agree on the
    closed ball `B(x, s)`.
- label: "Assumption 2"
  sketch: |
    This is a definition, with nothing to prove. `BoundedResponse` states both clauses for given
    `c₀` and `M`, with one `M` for every bounded set as printed, and adds that the outcomes are
    measurable.
- label: "Assumption 5"
  sketch: |
    This is a definition, with nothing to prove. `ScaledSiteMeans` asks for two functions,
    continuous on the support of the law of `X̃₁` and free of `n`, that agree with the site means at
    `λₙX̃₁` almost surely for every `n`.
- label: "§2.2"
  sketch: |
    Suppose two distinct potential sites are within `r`. Each lies in the other's ball, so neither
    mark ranks above the other, and injectivity of the ranking makes the two sites equal
    (`not_isPotential_pair`). The i.i.d. uniform marks are replaced by a uniformly random ranking,
    so ties do not occur.
- label: "§2.3"
  sketch: |
    Site `i` is potential exactly when it tops its own ball in the ranking. By symmetry of the
    uniform ranking each of the `Nᵢ` members of the ball is equally likely to be on top
    (`Pr_above`), which gives `1/Nᵢ`.
- label: "§3.1"
  sketch: |
    The mark ranking and the coins are independent, so each summand's mean given the proto-sites
    factors into `E[Mᵢ]·Nᵢ = 1` (from `Pr_isPotential`) times the coin average `p(μ¹ᵢ/p) − (1 −
    p)(μ⁰ᵢ/(1 − p))`. Summing gives `n⁻¹∑τ(Xᵢ)` (`E_thetaStar`). Every `Xᵢ` has law `F`, so
    averaging over the proto-sites turns each `τ(Xᵢ)` into `θ₀ = ∫τ dF` (`integral_E_thetaStar`).
    Independence of the proto-sites is not used.
- label: "Eq. Zbias"
  sketch: |
    In the counterexample an atom of mass `3` at `1/2` lies in the annulus of a site near `0` and
    responds to treatments in `[21/20, 11/10]`. A second site there is more than `r = 1` from the
    first but within `3/5` of the atom, so treating it moves the first site's mean by `5/4`, above
    `c r^{−γ} = 1`. The printed step fails because a unit at distance up to `sup Δ` from `Xᵢ` is
    only guaranteed to be `r − sup Δ` from the other treated sites. The repair uses that agreement
    ball (`treated_agree`), applies Assumption 1 at every unit of the annulus, and averages against
    `η`, which is where Assumption 2 supplies integrability (`abs_siteMean_treated_sub_le`).
    Weighting by `Mᵢ Nᵢ` and the inverse coin probabilities gives `c(r − δ)^{−γ}·W` for every draw
    (`abs_thetaHat_sub_le`).
- label: "Theorem 1"
  sketch: |
    Only the bias claim is proved, given the proto-sites. The corrected pointwise bound
    `abs_thetaHat_sub_le` reduces it to the weight `W`, whose mean is exactly `2` because `E[Mᵢ Nᵢ]
    = 1` and the two inverse-probability coin terms average to `2`. So `E|θ̂ − θ̂*| ≤ 2c(r −
    δ)^{−γ}`, which is at most `2^{γ+1}c r^{−γ}` once `δ ≤ r/2`, and Markov's inequality gives the
    tail bound. Unlike the paper, no variance of `W` is computed. The normal limit is not
    formalized.
- label: "Remark 1"
  sketch: |
    Lean proves only the comparison of exponents: `4/5` is below `1/(1 + d/(2γ))` if and only if
    `2d` is below `γ`, by clearing denominators. The Wasserstein bound's order `n² β^{5d/2}` and the
    translation into a little-o statement about `β` are not formalized.
- label: "Eq. optr"
  sketch: |
    With `β = λ^{−1/(1 + d/(2γ))}`, the radius `βλ` equals `λ^{d/(2γ + d)}`. Real-power algebra then
    shows that `(βλ)^{−γ}` and `β^{d/2}` both equal `λ^{−d/(2 + d/γ)}`.
- label: "Remark 2"
  sketch: |
    Linearity of expectation and `ρᵢ = 1/Nᵢ` give the expected number of potential sites as `∑ᵢ
    1/Nᵢ`, given the proto-sites (`E_card_potential`). The order `O(β^{−d})`, which needs a lower
    bound on ball probabilities, is not formalized.
- label: "Theorem 2"
  sketch: |
    Lean proves steps of the proof, not the theorem. A Paley–Zygmund inequality for finite designs
    and the bounds `E S² = ∑wₖ²` and `E S⁴ ≤ 3(∑wₖ²)²` for Rademacher sums, by induction on the
    index set, give `P(S² ≥ ½∑wₖ²) ≥ 1/12`; symmetry and Cauchy–Schwarz then give `P(S ≥ t) ≥ 1/24`.
    Averaging over the signs picks one fixed sign vector that does at least as well
    (`exists_signs`). For Step 1, the printed outcome fails Assumption 1 for every constant, because
    a unit at distance `(c + 1)h` from its cover point `0` still responds to a treatment at `−h`
    (`stepY_not_spillover`). With the outcome set to zero at units farther than `h` from their cover
    point, two treatment sets that agree on `B(x, s)` give the same outcome when `s ≥ 2h`, and
    otherwise the change `h^{−γ}` is at most `2^γ s^{−γ}` (`stepYLocal_spillover`). The reduction to
    a signed sum and the packing argument are not formalized.
- label: "Theorem 3"
  sketch: |
    Only the exact finite decomposition that the proof starts from is proved (`var_sum_zStar`):
    expand the variance into pairwise covariances (`E_wStar_mul_sub`) and regroup the diagonal and
    the within-`r` pairs into a sum of squared differences of site effects. The limit is not
    formalized.
- label: "Theorem 4"
  sketch: |
    Lean treats the oracle estimator, which uses the uncontaminated summands and the true mean
    effect `τ̄`. Expanding each product shows its mean is the sum of pairwise covariances plus `B̃`,
    and the kernel `1{‖Xᵢ − Xⱼ‖ ≤ 2r}` is one wherever a covariance is nonzero, so `E σ̃² = Var(θ̂*)
    + B̃`. Splitting off the diagonal gives `B̃ = ℬₙ + n⁻²∑(τᵢ − τ̄)²`. Three sites at `0, 3/2, 3`
    with `τ = (1, −2, 1)` make `ℬₙ` and `B̃` negative. Consistency and the limit of `ℬₙ` are not
    formalized.
- label: "Example 1"
  sketch: |
    For `g(y, S) = min(y², 1)` the site mean is an average of `(u/λₙ)²` over `[s − 1, s + 1]`, which
    integrates to `x² + 1/(3λₙ²)` at `s = λₙx` (`siteMean_capSq`), so no single function of `x`
    matches it at two values of `n`. For the repair, the annulus around `λₙx` rescales to a set of
    points within `sup Δ/λₙ` of `x`; continuity of `g(·, {x})` and `g(·, ∅)` makes the integrand
    uniformly close to its value at `x`, and an average of such values is as close. For
    `eq_of_scaledOutcome_spillover`, two sets that agree about `y` agree on a small ball `B(y, t)`;
    scaled by `λₙ` they agree on `B(λₙy, λₙt)`, and Assumption 1's bound `c(λₙt)^{−γ}` tends to
    zero.
- label: "Example 2"
  sketch: |
    With an atom at `0` the mean is `η([s − 1/2, s + 1/2])/η([s − 1, s + 1])`, which is `2/3` when
    both intervals contain `0` and `1/2` when neither does (`siteMean_nearY`). A point `x` in `(0,
    1/2)` has `λ₀x` in the first case and `λₙx` in the second for large `n`, and such points have
    positive probability, so no function of `x` matches both. For the repair, substitute `x ↦ x + s`
    in the numerator and the denominator; invariance of `η` and of the outcomes turns `μ(s, {s})`
    and `μ(s, ∅)` into `μ(0, {0})` and `μ(0, ∅)` (`siteMean_translate`), which are constants.
- label: "Lemma B.2"
  sketch: |
    The lemma is not formalized; the tagged result is a finite analogue of its failure. On the grid
    `0, …, 2m + 1` with `r = m + 1/2`, the ball of the end site has `m + 1` members and the ball of
    the site at `m + 1` contains all of them but the end site, so `Nᵢ/(Nᵢ − mᵢⱼ) = m + 1`
    (`lNm_ratio_unbounded`).
- label: "Lemma B.3"
  sketch: |
    Lean bounds `∏ₛNₛ·P(S ⊆ ℳ_r)` by `|S|!` for every `S`, by induction on `|S|`, not by the paper's
    ratios. If all of `S` is potential, the top of the union `U` of their balls is some `a ∈ S`.
    Sites of `S` are more than `r` apart, so `a` lies in no other ball, and `Pr_and_top` peels off a
    factor `1/|U| ≤ 1/Nₐ`. If two sites are within `r` the probability is zero. A three-site
    configuration (`lprod_ratio_unbounded`) shows the ratio in the printed proof is unbounded while
    the pairwise ratios stay at most `2`.
- label: "Eq. Se2"
  sketch: |
    Beyond `r`, both sites are potential exactly when one of them tops the union `C` of the two
    balls and the other tops its own ball, two disjoint events each of probability `1/(|C|·N)`
    (`Pr_top_top`). Inclusion–exclusion gives `|C| = Nᵢ + Nⱼ − mᵢⱼ`, and `mᵢⱼ ≤ min(Nᵢ, Nⱼ)` gives
    the bound `2`. Within `r` the event is empty, and beyond `2r` the balls are disjoint, so `mᵢⱼ =
    0` and the events are independent.
- label: "Lemma B.4"
  sketch: |
    The second moment of a summand follows from `Mᵢ² = Mᵢ`, `E Mᵢ = 1/Nᵢ`, and independence of the
    coin. A cross moment factors into the pair probability times the two coin means, and eq. `Se2`
    supplies the pair probability in each distance range (`E_wStar_mul_sub`). The order `O(n² βₙᵈ)`
    is not formalized.
- label: "Eq. s2e"
  sketch: |
    Write the variance of the sum as the sum of the covariances from `E_wStar_mul_sub`. The diagonal
    contributes `Nᵢ((1 − p)μ¹ᵢ + pμ⁰ᵢ)²/(p(1 − p)) + Nᵢτᵢ²`, and subtracting the within-`r` products
    turns the second part into half the ordered-pair sum of `(τᵢ − τⱼ)²` (`half_sum_sq_eq`). The
    pairs between `r` and `2r` remain as printed.
- label: "Lemma B.5"
  sketch: |
    Apply PaperLib's bound for local dependence to `ξᵢ = Zᵢ/σ` with neighbourhoods `{j : Aᵢⱼ}`. Its
    hypothesis, that `ξᵢ` is independent of the sum of `ξⱼ` over the complement of the
    neighbourhood, follows from the dependency graph with `S₁ = {i}`. The variance term scales by
    `σ^{−2}` and is the paper's second term. In the other term, expand the square of the
    neighbourhood sum and use the triangle inequality to get the triple sum with factor `σ^{−3}`;
    finite fourth moments make the triple products integrable.
```

## Verification

Run on 2026-12-24 in the worktree of the review.

- `scripts/lake-locked.sh build ExperimentLib.Papers.FaridaniLeung.Paper` succeeds.
- `scripts/axcheck.sh FaridaniLeung`: 54 of 54 aliases use only `propext`,
  `Classical.choice`, and `Quot.sound`; none is vacuous, and no sequence label lacks a witness.
- `tests/test_exact_faridani_leung.py`: 310 passed.
- `scripts/check-note-outline.py`, `scripts/check-outline-coverage.py --require`,
  `scripts/check-grades.py --require`, and `scripts/check-sketches.py --require` pass on this note.
- Findings 1, 5, 6 (Step 1), 11, and 12 rest on Lean. Findings 2, 3, 4, 7, 8, 9, and 13 rest on
  hand arguments, with the Python checks named there. The literal reading of Assumption 2 in
  finding 9 is a hand argument that an independent reader rederived.
