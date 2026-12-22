# Proof check: Bohle, Marynych & Meiners, "A fundamental problem of hypothesis testing with finite inventory in e-commerce" (arXiv:2006.05786)

Lean: `ExperimentLib/Papers/BohleMarynychMeiners/` (namespace
`ExperimentLib.BohleMarynychMeiners`), 19 aliases in `Paper.lean`. Python mirror:
`tests/test_exact_bohle_marynych_meiners.py`. What was run is under "Verification".

Source: arXiv v1 (the only version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2006.05786/src/main.tex`, licence arXiv non-exclusive
distribution 1.0 (so `formalPapers := .ineligible`). Results are numbered within sections
(Example 1.1, Example 2.1, Theorem 3.1 to Theorem 3.9, Lemmas 4.1–4.2, Proposition 4.3) and
equations as `(s.k)`.

Read from: LaTeX source (the backfill of the outline read `src/main.tex` on 2026-12-21; the Source
line above records that the original check also used the LaTeX source)

## Summary

I found no error in the paper's main claim. With a rare good of inventory `c_n ~ d_∞√n` shared
between arms, the chi-squared statistic converges to `(𝒩 − a)²` with
`a = d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))` (Theorem 3.1). The theorem itself is not
formalized. Lean has the algebra that follows the weak limit: the limit printed in Corollary 3.7
reduces to `W²/(p(1 − p)p_θ(1 − p_θ))`, and the quadratic form and drift of `W` are as the paper
needs. That algebra gives `𝒩 + a` rather than `𝒩 − a`; the two squares have the same law. Lean also
has the identity for (3.1), the matrix `V₁` as the covariance of one post-sell-out step, and the
arithmetic of the ranking examples. No limit theorem of the paper is formalized.

The errors are in the regime `c_∞ = lim c_n/n > 0`, which the paper treats as a theoretical
extension. Theorems 3.1, 3.3 and 3.5 have `c_∞ = 0` and are unaffected.

1. **Theorems 3.4 and 3.9, and displays (3.9) and (3.10), are wrong for `c_∞ > 0` (moderate;
   checked by hand and in Python, not in Lean).**
   - The boundary between the two regimes is printed as `1/m^η`; it should be `m^η`. If `(ξ, η)` is
     uniform on `{0,1}²` in both arms, `p = 1/2`, `θ = 0` and `c_n = n + 1`, the good never sells
     out and `L⁽⁰⁾_n/n → 3/8`. Theorem 3.4 gives `3/4`, more than the share `1/2` of visitors in
     arm 0.
   - For `0 < c_∞ < m^η` the limit law in (3.9) is also wrong. On a test case its variance at
     `t = 1` is `0.0429`; the variance derived from the walk is `0.0319`, and a simulation gives
     `0.032 ± 0.001`.
2. **The covariance of the mixture `μ_p` is not `pC₁ + (1 − p)C₀` (minor; in Lean for laws of
   finite support).** The mixture adds `p(1 − p)(m₁ − m₀)(m₁ − m₀)ᵀ`. The error carries into the
   `(ξ, η)` block of `V` in (3.8), and so into Proposition 4.3.
3. **The proofs of Lemmas 4.1 and 4.2 fail at `q = 0`, which (A1) allows (minor; by hand).** Both
   statements stay true, by a small change that uses (A2)'s positivity.
4. **The test keeps its level for the null it tests (remark; by hand from Theorem 3.1).** When
   `p₀ = p₁` the drift `a` is zero, so Section 3.2's statement that the test "may fail to hold the
   specified significance level" does not hold for the null `p₀ = p₁`. It holds for the null that
   the two designs perform equally on separate inventory.
5. **Example 3.8's power has a closed form (remark).** The joint event reduces to one inequality
   (in Lean), so the power is one normal tail, `1 − Φ(z_{1−α/2} + a)` (by hand).
6. **Nits**, listed below.

## Paper outline

Statements are copied from `src/main.tex` (custom macros left unexpanded, `[...]` marks a skip,
figures and leading indentation dropped). Theorem and equation numbers follow the section-wise
counters of the LaTeX source.

```yaml
estimand: 'the limit law of chi^2 under (A1) to (A5), and which website version has the larger conversion rate C_n^(p) under P_p, p in {0,1}'
settings:
  inventory:
    random: 'I_k, J_k, (xi_k, eta_k), theta_k, and hence the walk R_k'
    fixed: 'c_n, p, q, and the laws mu_0, mu_1, nu'
    law: 'i.i.d. triples of coins, demands, and post-sell-out demands, independent across sequences, with R_k given by the step rule (A5); P_p makes p explicit; limits as n grows'
    results: ['Section 2, sample notation', 'Section 2, strip C_n', 'Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)', 'Section 2, notation for moments', 'Section 2, covariance of mu_p', 'Section 2, conversion rates', 'Equation (2.1)', 'Section 3, group sizes, purchases, and conversion rates', 'Equation (3.1)', 'Theorem 3.1', 'Theorem 3.3', 'Theorem 3.4', 'Theorem 3.5', 'Equation (3.4)', 'Equation (3.5)', 'Equation (3.6)', 'Corollary 3.7', 'Equation (3.8)', 'Theorem 3.9', 'Equation (3.9)', 'Equation (3.10)', 'Section 4, stopping times', 'Lemma 4.1', 'Lemma 4.2', 'Section 4, the sums X_n and Y_n', 'Proposition 4.3']
  ranking:
    random: 'the version shown to each customer and the customer behaviour'
    fixed: 'n = 4000000, c_n = 1000, and the decision-tree probabilities'
    law: 'fair coin p = 1/2 with the decision trees of Examples 1.1 and 3.8, shared inventory unless said otherwise'
    results: ['Example 1.1', 'Example 2.1', 'Equation (3.2)', 'Example 3.2', 'Example 3.6', 'Example 3.8']
  gaussian_limit:
    random: 'the Gaussian vector (G_1, G_2, G_3)'
    fixed: 'p, p_theta, d_2, d_3'
    law: 'centered Gaussian with covariance V_1'
    results: ['Equation (3.4)', 'Equation (3.7)']
results:
  - label: 'Section 2, sample notation'
    kind: 'definition'
    source: 'own'
    statement: |
      We thus observe a sample $((x_1,y_1,i_1),\ldots,(x_n,y_n,i_n)) \in(\N_0^2 \times \{0,1\})^n$ where $\N_0 \defeq \N \cup \{0\}$.
      Here,
      $x_k$ and $y_k$ are the numbers of goods of type $1$ and $2$, respectively, that have been bought by the $k^{\rm th}$ visitor of the website during the test phase,
      while $i_k = 1$ if the new design has been displayed to the $k^{\rm th}$ visitor, and $i_k = 0$, otherwise.
      We consider $((x_1,y_1,i_1),\ldots,(x_n,y_n,i_n))$ as the realization of a random vector
      $((X_1,Y_1,I_1),\ldots,(X_n,Y_n,I_n))$. We define $Z_k \defeq \1_{\{X_k+Y_k > 0\}}$ to be the indicator
      of the event that the $k^{\rm th}$ customer bought something.
      Further, we set $\br_k \defeq (s_k,t_k) \defeq (x_1,y_1)+\ldots+(x_k,y_k)$ and
      $\bR_k \defeq (S_k,T_k) \defeq (X_1,Y_1)+\ldots+(X_k,Y_k)$
      for $k=0,\ldots,n$ where the empty sum is defined to be the zero vector.
      [...]
      Notice that in both models, $\Prob$ depends on $p$, which is not explicit in the notation.
      While in large parts of the paper, $p$ is fixed, in some places, however, it is important to make the dependence
      of $\Prob$ on $p$ explicit. In these places, we write $\Prob_p$. Often, this will be $\Prob_0$ or $\Prob_1$,
      which correspond to the situations where only one version of the website is used.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 2, strip C_n'
    kind: 'definition'
    source: 'own'
    statement: |
      Let $C_n \defeq \N_0 \times ([0,c_n] \cap \N_0)$,
      $C_n^\circ \defeq \N_0 \times ([0,c_n) \cap \N_0)$
      and $\partial C_n \defeq C_n \setminus C_n^\circ = \N \times \{c_n\}$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption (A1)'
    kind: 'assumption'
    source: 'own'
    statement: |
      \item[(A1)]
      There are two sequences $(I_1,I_2,\ldots)$
      and $(J_1,J_2,\ldots)$ of i.i.d.\ copies of Bernoulli variables $I$ and $J$, respectively,
      with $\Prob(I=1)=p=1-\Prob(I=0) \in (0,1)$ and $\Prob(J=1)=q=1-\Prob(J=0) \in [0,1]$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption (A2)'
    kind: 'assumption'
    source: 'own'
    statement: |
      \item[(A2)]
      There are a sequence
      $(\xi_1,\eta_1),(\xi_2,\eta_2),\ldots$ of i.i.d.\ copies of 		a random variable $(\xi,\eta)$
      and two probability measures $\mu_0$, $\mu_1$ on $\N_0^2$
      satisfying $\mu_i(\{(a,b)\}) > 0$
      for all $(a,b) \in \{0,1\}^2$ and $i=0,1$
      such that
      \begin{equation*}
      \Prob((\xi_k,\eta_k) \in \cdot | I_k = i)
      = \Prob((\xi,\eta) \in \cdot | I=i) = \mu_i(\cdot)
      \end{equation*}
      for all $k \in \N$ and $i=0,1$.
      We set $\mu_p(\cdot) \defeq p \mu_1(\cdot) + (1-p) \mu_0(\cdot)
      = \Prob((\xi,\eta) \in \cdot)$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption (A3)'
    kind: 'assumption'
    source: 'own'
    statement: |
      \item[(A3)]
      There are a probability measure $\nu$ on $\N_0$
      and i.i.d.\ copies $\theta_1,\theta_2,\ldots$
      of a random variable $\theta$ with $\Prob(\theta \in \cdot) = \nu(\cdot)$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption (A4)'
    kind: 'assumption'
    source: 'own'
    statement: |
      \item[(A4)]
      The sequences $(I_k)_{k \in \N}$, $(J_k)_{k \in \N}$, $((\xi_k,\eta_k))_{k \in \N}$
      and $(\theta_k)_{k \in \N}$ are independent; all random variables have finite second moments.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Assumption (A5)'
    kind: 'assumption'
    source: 'own'
    statement: |
      \item[(A5)]
      Let $k \in \N$. If $\bR_{k-1} = (S_{k-1},T_{k-1}) \in C_n^\circ$, then
      \begin{equation*}
      \bR_k =	\begin{cases}
      \bR_{k-1} + (\xi_k,\eta_k)					&	\text{if }	T_{k-1}+\eta_k \leq c_n,	\\
      (S_{k},(T_{k-1} + \eta_k) \wedge c_n)	&	\text{if }	T_{k-1}+\eta_k > c_n	\text{ and } J_k = 1,	\\
      \bR_{k-1}								&	\text{if }	T_{k-1}+\eta_k > c_n	\text{ and } J_k = 0.
      \end{cases}
      \end{equation*}
      On the other hand, if $\bR_{k-1} \in \partial C_n$, then $T_{k-1} = c_n$.
      In this case,
      \begin{equation*}
      \bR_k = \bR_{k-1} + (\theta_k,0).
      \end{equation*}

      \noindent
      Finally, define $(X_k,Y_k) \defeq \bR_k-\bR_{k-1}$.
    inherits: []
    depends_on: ['Section 2, strip C_n', 'Section 2, sample notation', 'Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)']
    readings:
      - choice: 'The second case defines R_k through S_k.'
        reading: 'R_k = (S_{k-1} + xi_k, (T_{k-1} + eta_k) wedge c_n).'
        evidence: 'The prose after (A5) says a user with J_k = 1 buys as much as possible of each good, and the introduction of the model says the walk moves in each coordinate as far as possible.'
  - label: 'Section 2, notation for moments'
    kind: 'definition'
    source: 'own'
    statement: |
      We set ${\bf m}_0\defeq (m^{\xi}_0,m^{\eta}_0) \defeq \E[(\xi,\eta) | I=0]$,
      ${\bf m}_1 \defeq (m^{\xi}_1,m^{\eta}_1) \defeq \E[(\xi,\eta) | I=1]$
      and ${\bf m} \defeq (m^{\xi},m^{\eta}) \defeq \E[(\xi,\eta)] = p{\bf m}_1+(1-p){\bf m}_0$.
      Notice that $m^{\xi}$ and $m^{\eta}$ depend on $p$ even though this is not explicit in the notation.
      [...]
      We denote by $m^{\theta}=\E[\theta]$ and $\sigma^2_{\theta}= \Var[\theta]$,
      the mean and the variance of the probability measure $\nu$.
    inherits: []
    depends_on: ['Assumption (A2)', 'Assumption (A3)']
    readings: []
  - label: 'Section 2, covariance of mu_p'
    kind: 'definition'
    source: 'own'
    statement: |
      The covariance matrices of the probability measures $\mu_i$, $i=0,1$
      are denoted by ${\bf C}_i$, $i=0,1$, respectively.
      The covariance matrix of the probability measure $\mu_p$ is then
      \begin{equation*}
      {\bf C} = p{\bf C}_1+(1-p){\bf C}_0
      =\left(\begin{matrix}\sigma_\xi^2 & \rho_{\xi\eta}	\\ \rho_{\xi\eta} & \sigma^2_{\eta}\end{matrix}\right).
    inherits: []
    depends_on: ['Assumption (A2)']
    readings:
      - choice: 'Whether C is a definition of the matrix or a claim about the covariance of mu_p.'
        reading: 'A claim: C is the covariance matrix of mu_p and equals p C_1 + (1-p) C_0.'
        evidence: 'The sentence says the covariance matrix of the probability measure mu_p is then this expression.'
  - label: 'Section 2, conversion rates'
    kind: 'definition'
    source: 'own'
    statement: |
      we set $p_i \defeq \mu_i(\{(0,0)^\comp\}) = \Prob(\xi+\eta > 0 | I = i)$
      for $i=0,1$
      and $p_\theta \defeq \Prob(\theta>0)$.
      The $p_i$, $i=0,1$ and $p_\theta$
      are the theoretical conversion rates.
    inherits: []
    depends_on: ['Assumption (A2)', 'Assumption (A3)']
    readings: []
  - label: 'Equation (2.1)'
    kind: 'assumption'
    source: 'own'
    statement: |
      By $c_n \in \N$ we denote the quantity at which the rare good is available.
      The most important case we consider is where $c_n$ is asymptotically equivalent to a constant times $\sqrt{n}$.
      However, as we need this assumption only occasionally,
      throughout the paper, we only assume that $(c_n)_{n\in\N}$ is a non-decreasing unbounded sequence of integers
      which is regularly varying with index $\rho\in(0,1]$ at infinity\footnote{see \cite{Bingham+Goldie+Teugels:1987} for a standard textbook reference}, that is,
      \begin{equation}	\label{eq:c_n reg var}
      \lim_{n\to\infty}\frac{c_{\lfloor nt\rfloor}}{c_n}=t^{\rho},	\quad	t \geq 0
      \end{equation}
      and further $c_n = O(n)$ as $n\to\infty$, which is relevant only if $\rho = 1$.
    inherits: []
    depends_on: []
    readings: []
  - label: 'Section 3, group sizes, purchases, and conversion rates'
    kind: 'definition'
    source: 'own'
    statement: |
      More formally, for $i=0,1$, we define
      \begin{align*}
      N_n^{(i)}	\defeq \sum_{k=1}^n \1_{\{I_k=i\}}
      \quad	\text{and}	\quad
      L_n^{(i)}	\defeq \sum_{k=1}^n \1_{\{Z_k > 0,\, I_k=i\}},
      \end{align*}
      which model the number of visitors of website version $i$
      and the number of those visitors who make a purchase.
      We set $L_n \defeq L_n^{(0)}+L_n^{(1)}$, which is the total number of purchases,
      and notice that $N_n^{(0)} + N_n^{(1)} = n$.
      Then
      \begin{equation*}
      C_n^{(i)} \defeq \tfrac{L_n^{(i)}}{N_n^{(i)}}
      \end{equation*}
      is the empirical conversion rate in group $i$.
      We stipulate that $C_n^{(i)} \defeq 0$ on $\{N_n^{(i)}=0\}$.
    inherits: []
    depends_on: ['Section 2, sample notation']
    readings: []
  - label: 'Example 1.1'
    kind: 'result'
    source: 'own'
    statement: |
      We consider a ranking experiment with two types of goods, one rare good, which is very attractive (good $2$),
      and a second, less attractive good (good $1$) available in practically unlimited quantities.
      In applications, there may be more than two types of goods, but the less attractive ones are labeled as type-$1$ goods,
      while the most attractive ones are labeled as type-$2$ goods.
      Suppose that in total there are $1\,000$ goods of type $2$ and $1\,000\,000$ goods of type $1$.

      A website displays the available goods to each visitor.
      The goods are displayed in a certain order, which depends on the ranking algorithm used.
      The owner of the website wants to compare two different algorithms.
      The default algorithm, Algorithm $0$, displays the goods such that the type-$2$ goods have a low ranking and appear late in the list.
      Thus, only a fraction of the visitors gets to see them.
      The new algorithm, Algorithm $1$, displays the goods such that the type-$2$ goods have the highest ranking and appear first in the list.
      Every visitor seeing the goods ranked by Algorithm $1$ will see both, type-$1$ and type-$2$ goods (as long as they are available).
      The goal is to find out which of the two algorithms leads to a higher overall conversion rate, i.e., to a higher empirical probability to make a sale.

      Suppose that during a test phase, $n=4\,000\,000$ customers visit the website.
      Whenever a customer visits the website, a fair coin is tossed.
      If the coin shows heads, the products are displayed ranked according to Algorithm $1$,
      if the coin shows tails, the products are displayed ranked according to Algorithm $0$.

      We now make the following model assumptions.
      We assume that, independent of all other customers,
      each customer has a chance of $20\%$ of preferring good $1$ over good $2$
      and an $80\%$ chance of preferring good $2$ over good $1$.
      When the goods are ranked according to Algorithm $0$,
      the customer first sees type-$1$ goods.
      There is a $5\%$ chance that the customer scrolls down and spots a type-$2$ good (if still available).
      A customer who sees both goods and has a preference for good $2$ will buy good $2$ with $10\%$ chance
      and will not buy at all with $90\%$ chance.
      A customer who either sees both goods and has a preference for good $1$
      or sees only good $1$ will buy good $1$ with a $5\%$ chance and will not make a buy at all with $95\%$ chance.
      For simplicity, we assume that each customer buys at most one good.
      [...]
      The data collected is a sample $(x_1,y_1,i_1),\ldots,(x_n,y_n,i_n)$ where $n$ is the sample size,
      i.e., the number of customers visiting the website during a certain test period.
      Here, $i_k$ is either $0$ or $1$, depending on whether Algorithm $0$ or $1$ was used to display the goods to the $k^{\rm th}$ customer.
      Further, $x_k=1$ or $x_k=0$ depending on whether good 1 was bought or not and, analogously,
      $y_k=1$ or $y_k=0$ depending on whether good 2 was bought or not.
      Notice that by our assumption that each customer buys at most one good, we have $x_k+y_k \in \{0,1\}$.
      Those $(x_k,y_k,i_k)$ with $i_k=0$ are assigned to sample $0$ and the others to sample $1$.
      We write $n_0 \defeq \sum_{k=1}^n (1-i_k)$ and $n_1 \defeq \sum_{k=1}^n i_k$
      for the corresponding sample sizes.
      The numbers of sales in each group are $\ell_0 = \sum_{k=1}^n (x_k+y_k) (1-i_k)$
      and $\ell_1 = \sum_{k=1}^n (x_k+y_k) i_k$,
      the total number of sales is $\ell = \ell_0 + \ell_1$.
      The empirical probabilities for sales in samples $0$ and $1$ are
      \begin{equation*}
      p_0 \defeq \frac1{n_0} \sum_{k=1}^n (x_k+y_k) (1-i_k) = \frac{\ell_0}{n_0}
      \quad	\text{and}	\quad
      p_1 \defeq \frac1{n_1} \sum_{k=1}^n (x_k+y_k) i_k  = \frac{\ell_1}{n_1}.
      \end{equation*}
      The website owner wants to find out whether Algorithm $1$ performs better than Algorithm $0$.
      [...]
      \subcaption{Simulation of sales for Algorithms $0$ and $1$ run on separate inventories.
      Both algorithms sell all 1\,000 attractive goods.
      Algorithm $0$ additionally sells $199\,528$ goods of type $1$, Algorithm $1$ sells $199\,325$.
      The differences between the two algorithms are within the fluctuations one expects.
      Surely, this simulation does not give rise to the conclusion that Algorithm $1$ outperforms Algorithm $0$.
      However, Algorithm $1$ sells the attractive goods earlier.}
      [...]
      \subcaption{Simulation of sales for Algorithms $0$ and $1$ run on shared inventory.
      Algorithm $0$ sells $99\,224$ items of good $1$ and $43$ items of good $2$,
      while Algorithm $1$ sells $99\,229$ items of product $1$ and the remaining $957$ items of product $2$.
      The huge difference in sales of the attractive good
      leads to a rejection of the null hypothesis (of both algorithms performing equally well) by the chi-squared test,
      the $p$-value in this simulation is $0.0369\ldots < 0.05$.}
      [...]
      It is a common approach to test for the higher probability of a sale by assuming an independent sample and using a $G$-test
      or the asymptotically equivalent two-sample chi-squared test.
      The hypothesis is that the conversion rates are identical in both samples.
      For simplicity, in the paper at hand, we shall always consider the chi-squared test.
      The test statistics for the latter is
      \begin{equation*}
      \chi^2 = \sum_{i=0,1} \frac{(\ell_i-\ell\frac{n_i}{n})^2}{\ell \frac{n_i}{n}}
      + \sum_{i=0,1} \frac{(n_i\!-\!\ell_i-\ell\frac{n_i}{n})^2}{(n-\ell) \frac{n_i}{n}}.
      \end{equation*}
      The hypothesis is rejected if $\chi^2 > q_{1-\alpha}$ where $\alpha \in (0,1)$ is the significance level
      and $q_{1-\alpha}$ is the $(1\!-\!\alpha)$-quantile of the chi-squared distribution with one degree of freedom,
      see \cite[Chapter 17]{vdVaart:1998}.
    inherits: []
    depends_on: []
    readings:
      - choice: 'p_0 and p_1 here are empirical proportions, while Section 2 reuses the symbols for theoretical rates.'
        reading: 'In this entry p_0 = l_0/n_0 and p_1 = l_1/n_1.'
        evidence: 'Defined by display in the example itself.'
  - label: 'Example 2.1'
    kind: 'result'
    source: 'own'
    statement: |
      We return to Example \ref{Exa:ranking experiment} and briefly explain how this example fits into the framework
      of the above model.
      The number of visitors during the test phase is $n=4 \cdot 10^6$.
      The quantity of the attractive good $2$ is $c_n = 1\,000 = \frac12 \cdot \sqrt{n}$.
      Website visitors view each version of the website with equal probability,
      so $I_1,I_2,\ldots$ have success probability $p = \frac12$.

      Further, as can be readily seen from Figure \ref{fig:Algo 0},
      \begin{align*}	\textstyle
      \mu_0 = \frac{96}{100} (\frac1{20} \delta_{(1,0)} + \frac{19}{20} \delta_{(0,0)})
      + \frac{4}{100} (\frac1{10} \delta_{(0,1)} + \frac{9}{10} \delta_{(0,0)})
      = \frac{948}{1\,000} \delta_{(0,0)} + \frac{4}{1\,000} \delta_{(0,1)} + \frac{48}{1\,000} \delta_{(1,0)}.
      \end{align*}
      Analogously, from Figure \ref{fig:Algo 1}, we deduce
      \begin{align*}	\textstyle
      \mu_1 = \frac{1}{5} (\frac1{20} \delta_{(1,0)} + \frac{19}{20} \delta_{(0,0)})
      + \frac45 (\frac1{10} \delta_{(0,1)} + \frac{9}{10} \delta_{(0,0)})
      = \frac{91}{100} \delta_{(0,0)} + \frac8{100} \delta_{(0,1)} + \frac1{100} \delta_{(1,0)}.
      \end{align*}
      Moreover, the law of $\theta$ is given by $\frac{19}{20} \delta_{(0,0)}+\frac1{20} \delta_{(1,0)}$.
      The variables $J_k$ are irrelevant in the given situation as step sizes here are at most one,
      hence there will never be the situation where a visitor attempts to buy more of the popular good
      than what is left.
      We conclude that the theoretical conversion rates are given by
      \begin{equation*}	\textstyle
      p_0 = \mu_0(\{(0,0)\}^\comp) = \frac{52}{1\,000},
      \quad
      p_1 = \mu_1(\{(0,0)\}^\comp) = \frac{9}{100}
      \quad	\text{and}	\quad
      p_\theta = \frac{5}{100}.
      \end{equation*}
      We shall see that if $c_n = c \sqrt{n}$, then the chi-squared test will reject the hypothesis with probability tending to $1$
      as $c$ becomes large.
      On the other hand, we shall demonstrate that Algorithm $2$ does not perform better
      given the model assumptions (A1) through (A5).
    inherits: []
    depends_on: ['Example 1.1', 'Section 2, conversion rates', 'Section 2, notation for moments', 'Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    readings:
      - choice: 'The law of theta, a variable on N_0, is written with delta_(0,0) and delta_(1,0).'
        reading: 'theta has law (19/20) delta_0 + (1/20) delta_1.'
        evidence: '(A3) puts nu on N_0, and the example then states p_theta = 5/100.'
      - choice: 'Which algorithm the closing sentence means by Algorithm 2.'
        reading: 'Algorithm 1.'
        evidence: 'Only Algorithms 0 and 1 exist.'
  - label: 'Equation (3.1)'
    kind: 'definition'
    source: 'own'
    statement: |
      \begin{equation}\label{eq:chi_square}
      \chi^2	\defeq	 \sum_{i=0,1} \frac{\big(L_n^{(i)} - L_n \frac{N_n^{(i)}}{n}\big)^2}{L_n \frac{N_n^{(i)}}{n}}
      + \sum_{i=0,1} \frac{\big(N_n^{(i)}\!-\!L_n^{(i)}-(n\!-\!L_n)\frac{N_n^{(i)}}{n}\big)^2}{(n\!-\!L_n) \frac{N_n^{(i)}}{n}}.
      \end{equation}
    inherits: []
    depends_on: ['Section 3, group sizes, purchases, and conversion rates']
    readings: []
  - label: 'Theorem 3.1'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) and \eqref{eq:c_n reg var} are in force.
      Assume additionally that
      \begin{equation*}
      d_\infty \defeq \lim_{n\to\infty}\frac{c_n}{\sqrt{n}}\in [0,\infty).
      \end{equation*}
      Then the chi-squared statistics defined by \eqref{eq:chi_square} satisfies
      \begin{align*}	\textstyle
      \chi^2
      &\distto
      \left(\Normal-\frac{d_\infty(p_0-p_1)\sqrt{p(1-p)}}{m^{\eta}\sqrt{p_\theta(1-p_\theta)}}\right)^{\!\! 2}
      \qquad	\text{as }	n \to \infty
      \end{align*}
      where $\Normal$ is a standard normal random variable.
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.1)', 'Section 2, conversion rates', 'Section 2, notation for moments', 'Corollary 3.7']
    readings:
      - choice: 'The expression divides by m^eta and sqrt(p_theta(1-p_theta)) without stating they are nonzero.'
        reading: 'm^eta > 0 and p_theta in (0,1).'
        evidence: '(A2) gives positive mass to (0,1) and (1,1), so m^eta > 0; p_theta in (0,1) is presupposed by the displayed quotient.'
  - label: 'Example 3.2'
    kind: 'result'
    source: 'own'
    statement: |
      Recall the situation of Example \ref{Exa:ranking experiment}.
      Then, see also Example \ref{Exa:ranking experiment as special case of our model},
      we have
      \begin{equation*}	\textstyle
      p = \frac12,
      \qquad	p_\theta = \frac1{20},
      \qquad	p_0 = \frac{52}{1\,000},	\qquad p_1 = \frac{9}{100},
      \qquad	m^\eta=\frac{42}{1\,000}
      \qquad	\text{and}	\qquad
      d_\infty = \frac12.
      \end{equation*}
      Consequently,
      [...]
      Hence, in the given situation, the chi-squared test rejects the hypothesis with (asymptotic) probability
      \begin{align*}	\textstyle
      \Prob\left((\Normal+1.037833)^{2} > q_{95\%}\right)
      = 0.1795898\ldots > 0.05.
      \end{align*}
      [...]
      At first glance, this may occur to be no problem as $p_1 > p_0$,
      so one is tempted to guess that algorithm $1$ performs better than algorithm $0$
      and what we see above is just the power of the test, which becomes better as $d_\infty$ becomes large.
      However, we shall argue in Example \ref{Exa:same performance in ranking experiment} below
      that the two algorithms perform equally well when used separately.
    inherits: []
    depends_on: ['Example 2.1', 'Equation (3.2)', 'Theorem 3.1']
    readings: []
  - label: 'Equation (3.2)'
    kind: 'result'
    source: 'own'
    statement: |
      \begin{equation}	\label{eq:parameters in ranking experiment}
      \frac{d_\infty(p_0-p_1)\sqrt{p(1-p)}}{m^{\eta}\sqrt{p_\theta(1-p_\theta)}}
      = \frac{\frac12 \cdot \frac{-38}{1\,000} \cdot \frac12}{\frac{42}{1\,000} \cdot \sqrt{\frac{19}{400}}}
      = - \frac{ \sqrt{19} \cdot 5}{21}
      = -1.037833\ldots
      \end{equation}
    inherits: []
    depends_on: ['Example 2.1', 'Theorem 3.1']
    readings: []
  - label: 'Theorem 3.3'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) hold and that $c_\infty \defeq \lim_{n \to \infty} \frac{c_n}{n} = 0$.
      Then, for $p \in \{0,1\}$,
      \begin{equation*}
      \lim_{n \to \infty} C_n^{(p)} = p_\theta \quad	\Prob_p\text{-a.\,s.}
      \end{equation*}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Section 3, group sizes, purchases, and conversion rates', 'Section 2, sample notation', 'Theorem 3.4']
    readings: []
  - label: 'Theorem 3.4'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) are in force and that the limit
      \begin{equation*}
      c_{\infty}\defeq\lim_{n\to\infty}\frac{c_n}{n}\in [0,\infty)
      \end{equation*}
      exists\footnote{In the applications we have in mind, $c_{\infty}=0$
      because the quantity of good 2 should be much smaller than the total number of observations.
      But from a theoretical perspective positive values of $c_{\infty}$ are also interesting
      because of the occurrence of different asymptotic regimes.
      Let us also stress that $c_{\infty}>0$ necessitates $\rho=1$,
      where the definition of $\rho$ may be recalled from \eqref{eq:c_n reg var}.}. If $c_{\infty}\in [0,\frac{1}{m^{\eta}})$, then
      \begin{align*}
      \tfrac1n L_n^{(0)} \to (1-p)p_\theta+c_{\infty}(1-p)\tfrac{1}{m^{\eta}}(p_0-p_\theta)
      \quad	\text{and}	\quad
      \tfrac1n L_n^{(1)} \to pp_\theta+c_{\infty}p\tfrac{1}{m^{\eta}}(p_1-p_\theta)	\quad	\text{a.\,s.}
      \end{align*}
      In particular, in the most relevant case $c_\infty=0$,
      \begin{align*}
      \tfrac1n L_n^{(0)} \to (1-p)p_\theta
      \quad	\text{and}	\quad
      \tfrac1n L_n^{(1)} \to pp_\theta	\quad	\text{a.\,s.}
      \end{align*}
      If $c_{\infty}>\frac{1}{m^{\eta}}$, then
      \begin{align*}
      \tfrac1n L_n^{(0)} \to (1-p)p_0
      \quad\text{and}\quad
      \tfrac1n L_n^{(1)} \to pp_1	\quad	\text{a.\,s.}
      \end{align*}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Section 3, group sizes, purchases, and conversion rates', 'Section 2, notation for moments', 'Section 2, conversion rates']
    readings: []
  - label: 'Theorem 3.5'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) are in force and suppose in addition to \eqref{eq:c_n reg var} that the limit
      \begin{equation*}
      d_\infty = \lim_{n\to\infty}\frac{c_n}{\sqrt{n}}\in [0,\infty)
      \end{equation*}
      exists, we have, as $n\to\infty$,
      \begin{multline}	\label{eq:cor weak convergence2}
      \bigg(\frac{N^{(0)}_{n}-(1-p)n}{\sqrt{n}},\frac{N^{(1)}_{n}-pn}{\sqrt{n}},\frac{L_{n}^{(0)}-n(1-p)p_\theta}{\sqrt{n}},\frac{L_{n}^{(1)}-npp_\theta}{\sqrt{n}}\bigg)\\
      \distto d_\infty \big(0,0,(1\!-\!p)\tfrac{1}{m^\eta}(p_0\!-\!p_\theta),p\tfrac{1}{m^\eta}(p_1\!-\!p_\theta)\big)+ (G_1,-G_1,G_2,G_3)
      \end{multline}
      where $\left(G_1,G_2,G_3\right)$ is a centered Gaussian vector with covariance matrix
      [...]
      \begin{equation}	\label{eq:covariance_matrix_v1}
      \mathbf{V_1}=\left(
      \begin{matrix}
      p(1\!-\!p)			&  p(1\!-\!p)p_\theta					& -p(1\!-\!p)p_\theta		\\
      p(1\!-\!p)p_\theta	& p_\theta(1\!-\!p)(1\!-\!p_\theta(1\!-\!p))	& -p(1\!-\!p)p_\theta^2	\\
      -p(1\!-\!p)p_\theta	& -p(1\!-\!p)p_\theta^2				& pp_\theta(1\!-\!pp_\theta)\\
      \end{matrix}\right).
      \end{equation}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.4)', 'Section 3, group sizes, purchases, and conversion rates', 'Section 2, notation for moments', 'Section 2, conversion rates', 'Theorem 3.9']
    readings: []
  - label: 'Equation (3.4)'
    kind: 'definition'
    source: 'own'
    statement: |
      \begin{equation}	\label{eq:covariance_matrix_v1}
      \mathbf{V_1}=\left(
      \begin{matrix}
      p(1\!-\!p)			&  p(1\!-\!p)p_\theta					& -p(1\!-\!p)p_\theta		\\
      p(1\!-\!p)p_\theta	& p_\theta(1\!-\!p)(1\!-\!p_\theta(1\!-\!p))	& -p(1\!-\!p)p_\theta^2	\\
      -p(1\!-\!p)p_\theta	& -p(1\!-\!p)p_\theta^2				& pp_\theta(1\!-\!pp_\theta)\\
      \end{matrix}\right).
      \end{equation}
    inherits: []
    depends_on: ['Section 2, conversion rates', 'Assumption (A1)']
    readings:
      - choice: 'Which coordinates of (G_1, G_2, G_3) the rows index.'
        reading: 'Rows and columns follow (G_1, G_2, G_3), the limits for N^(0), L^(0), L^(1); N^(1) has limit -G_1.'
        evidence: 'The display in Theorem 3.5 writes the limit vector as (G_1, -G_1, G_2, G_3).'
  - label: 'Equation (3.5)'
    kind: 'result'
    source: 'own'
    statement: |
      by choosing $p=0$ and projecting on the third coordinate or by choosing $p=1$ and projecting on the fourth component, respectively.
      This gives, with $\Normal(\mu,\sigma^2)$ denoting a normal random variable with mean $\mu$ and variance $\sigma^2$,
      \begin{align}
      \frac{L_{n}^{(0)}-np_\theta}{\sqrt{n}} &\distto \Normal(d_\infty \tfrac{p_0\!-\!p_\theta}{m_0^\eta},p_\theta(1\!-\!p_\theta))
      \quad	\text{under }	\Prob_0	\label{eq:limit theorem for C_n^0}	\\
      [...]
      where $m^\eta = pm^\eta_1+(1-p)m^\eta_0$ with $p=0$ and $p=1$, respectively, has been used.
      Hence, if the two expectations in \eqref{eq:limit theorem for C_n^0} and \eqref{eq:limit theorem for C_n^1}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Theorem 3.5', 'Section 2, notation for moments', 'Section 2, conversion rates']
    readings: []
  - label: 'Equation (3.6)'
    kind: 'result'
    source: 'own'
    statement: |
      by choosing $p=0$ and projecting on the third coordinate or by choosing $p=1$ and projecting on the fourth component, respectively.
      This gives, with $\Normal(\mu,\sigma^2)$ denoting a normal random variable with mean $\mu$ and variance $\sigma^2$,
      [...]
      \text{and}\qquad
      \frac{L_{n}^{(1)}-np_\theta}{\sqrt{n}} &\distto \Normal(d_\infty \tfrac{p_1\!-\!p_\theta}{m_1^\eta},p_\theta(1\!-\!p_\theta))
      \quad	\text{under }	\Prob_1	\label{eq:limit theorem for C_n^1}
      \end{align}
      where $m^\eta = pm^\eta_1+(1-p)m^\eta_0$ with $p=0$ and $p=1$, respectively, has been used.
      Hence, if the two expectations in \eqref{eq:limit theorem for C_n^0} and \eqref{eq:limit theorem for C_n^1}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Theorem 3.5', 'Section 2, notation for moments', 'Section 2, conversion rates']
    readings: []
  - label: 'Example 3.6'
    kind: 'result'
    source: 'own'
    statement: |
      Recall the situation of Example \ref{Exa:ranking experiment} and the calculations of Example \ref{Exa:main theorem in ranking experiment}:
      \begin{equation*}	\textstyle
      p_\theta = \frac1{20},
      \qquad	p_0 = \frac{52}{1\,000},	\qquad p_1 = \frac{9}{100},
      \qquad	m_0^\eta=\frac{4}{1\,000},
      \qquad	m_1^\eta=\frac{8}{100}
      \qquad	\text{and}	\qquad
      d_\infty = \frac12.
      \end{equation*}
      Consequently,
      \begin{equation*}
      \tfrac{p_0\!-\!p_\theta}{m_0^\eta} = \frac{\frac2{1\,000}}{\frac{4}{1\,000}} = \frac12
      =\frac{\frac4{100}}{\frac{8}{100}} = \tfrac{p_1\!-\!p_\theta}{m_1^\eta}.
      \end{equation*}
      This means that the two limits in \eqref{eq:limit theorem for C_n^0} and \eqref{eq:limit theorem for C_n^1}
      coincide in the given example even though $p_1 > p_0$.
    inherits: []
    depends_on: ['Example 2.1', 'Example 3.2', 'Equation (3.5)', 'Equation (3.6)']
    readings: []
  - label: 'Corollary 3.7'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) and \eqref{eq:c_n reg var} are in force and that the limit
      \begin{equation*}
      d_\infty = \lim_{n\to\infty}\frac{c_n}{\sqrt{n}}\in [0,\infty)
      \end{equation*}
      exists, we have the following limit theorem for the chi-squared statistics defined by \eqref{eq:chi_square}
      \begin{align*}
      \chi^2 &\distto
      \frac{(d_2+G_2-p_\theta G_1-(1-p)(d_2+d_3+G_2+G_3))^2}{(1-p_\theta)p_\theta(1-p)}	\\
      &\hphantom{\distto\ }+\frac{(d_3+G_3+p_\theta G_1-p(d_2+d_3+G_2+G_3))^2}{(1-p_\theta)p_\theta p}
      \qquad	\text{as }	n \to \infty
      \end{align*}
      where $(0,0,d_2,d_3)$ denotes the expectation of the right-hand side in \eqref{eq:cor weak convergence2}
      and $(G_1,G_2,G_3)$ is the Gaussian vector from Theorem \ref{Thm:joint cvgce var in chi^2 statistics}.
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.1)', 'Theorem 3.5']
    readings:
      - choice: 'The statement does not restate that p_theta is in (0,1).'
        reading: 'p_theta in (0,1).'
        evidence: 'The displayed quotient divides by (1-p_theta) p_theta.'
  - label: 'Example 3.8'
    kind: 'result'
    source: 'own'
    statement: |
      We consider a variant of Example \ref{Exa:ranking experiment}
      in which there are picky customers that will only buy the rare good.
      This time, we use the former Algorithm $1$ from above as the default algorithm displaying the rare goods first.
      The former Algorithm $0$ strategically keeps the rare inventory for later arrival of picky customers
      by ranking the rare good low.
      In an experiment with shared inventory, Algorithm $1$ sells off the rare good greedily,
      and the value of Algorithm $0$'s strategy will not be properly assessed in the model ignoring dependencies.
      We make this precise in the following.

      Again suppose that during a test phase, $n=4\,000\,000$ customers visit the website.
      Again, there are $c_n = 1\,000$ rare goods while good $1$ is available at sufficient quantities.

      The algorithms work as in Example \ref{Exa:ranking experiment}, but there is a difference
      in the behavior of the customers.
      We assume that, independent of all other customers,
      each customer has a $1\%$ chance of being picky.
      If not picky, the customer behaves like the customers of Example \ref{Exa:ranking experiment}.
      A picky customer, however, will search as long as required to check whether
      there is something of the rare good left. If the rare good is still available,
      the picky customer buys one unit with $50\%$ chance.
      Otherwise, the customer leaves the website.
      The overviews given in Figure \ref{fig:Algo 1} still apply to regular customers,
      for picky customers and when good 2 is still available, there is a simplified decision tree:
      [...]
      A calculation of the relevant model parameters in this example
      based on the corresponding parameter values from Example \ref{Exa:main theorem in ranking experiment}
      gives $p=\frac12$ and $d_\infty = \frac12$ as before and
      \begin{align*}	\textstyle
      p_\theta = \frac{99}{100} \cdot \frac1{20},
      \quad 	p_0 = \frac{99}{100} \cdot\frac{52}{1\,000} + \frac1{100} \cdot \frac12,
      \quad  	p_1 = \frac{99}{100} \cdot \frac{9}{100} + \frac1{100} \cdot \frac12,
      \quad 	m^\eta = \frac{99}{100} \cdot \frac{42}{1\,000} + \frac1{100} \cdot \frac12.
      \end{align*}
      We shall now show that Algorithm $0$ performs actually better than Algorithm $1$.
      We have
      \begin{align*}	\textstyle
      m_0^\eta=\frac{99}{100} \cdot\frac{4}{1\,000} + \frac1{100} \cdot \frac12
      \quad	\text{and}	\quad
      m_1^\eta=\frac{99}{100} \cdot\frac{8}{100}  + \frac1{100} \cdot \frac12.
      \end{align*}
      Consequently,
      \begin{equation*}
      d_\infty \cdot \tfrac{p_0\!-\!p_\theta}{m_0^\eta} = \frac{349}{896} >
      \frac{223}{842} = d_\infty \cdot \tfrac{p_1\!-\!p_\theta}{m_1^\eta}.
      \end{equation*}
      In view of \eqref{eq:limit theorem for C_n^0} and \eqref{eq:limit theorem for C_n^1},
      Algorithm $0$ does perform better than Algorithm $1$.
      Now let us calculate the probability that the chi-squared test
      rejects the hypothesis that Algorithm $0$ and Algorithm $1$ perform equally well.
      To this end, we first calculate
      \begin{align*}
      \frac{d_\infty (p_1-p_0) \sqrt{p(1-p)}}{m^\eta \sqrt{p_\theta(1-p_\theta)}}
      = 0.930852\ldots.
      \end{align*}
      According to Theorem \ref{Thm:cvgce chi^2 statistics},
      the chi-squared test (with significance level $5\%$) rejects the hypothesis with probability $0.1536348\dotsc$.
      However, it is a standard practice to say that Algorithm $0$ is significantly better than Algorithm $1$
      only when $\chi^2 > q_{1-\alpha}$ and $C_n^{(0)} > C_n^{(1)}$ (with $\alpha \in (0,1)$ being the significance level).
      So, asymptotically, the power of the test is $\lim_{n \to \infty} \Prob(C_n^{(0)} > C_n^{(1)}, \chi^2 > q_{1-\alpha})$.
      We shall now calculate this probability in the given situation with $d_\infty = 1/2$ but also as a function
      of $d_\infty$ to point out that the probability becomes arbitrarily small as $d_\infty$ becomes large.
      We begin by reformulating the condition $C_n^{(0)} > C_n^{(1)}$.
      Recall that $C_n^{(i)} = L_n^{(i)}/N_n^{(i)}$ for $i=0,1$. Hence,
      \begin{align*}
      &C_n^{(0)} > C_n^{(1)}
      \quad	\text{iff}	\quad
      L_n^{(0)} N_n^{(1)} - L_n^{(1)} N_n^{(0)} > 0	\\
      &\text{iff}	\quad
      (L_n^{(0)}-\tfrac{n p_\theta}2) (N_n^{(1)}-\tfrac{n}2) - (L_n^{(1)}-\tfrac{n p_\theta}2) (N_n^{(0)}-\tfrac{n}2)
      + \tfrac{np_\theta}{2} (N_n^{(1)}-N_n^{(0)})
      + \tfrac{n}2 (L_n^{(0)}-L_n^{(1)}) > 0 	\\
      &\text{iff}	\quad
      \frac2{\sqrt{n}} \frac{L_n^{(0)}-n p_\theta/2}{\sqrt{n}} \cdot \frac{N_n^{(1)}-n/2}{\sqrt{n}}
      - \frac2{\sqrt{n}} \frac{L_n^{(1)}- n p_\theta/2}{\sqrt{n}} \cdot \frac{N_n^{(0)}-n/2}{\sqrt{n}}	\\
      &\hphantom{\text{iff}}	\quad
      - p_\theta \frac{N_n^{(0)} - n/2}{\sqrt{n}} + p_\theta \frac{N_n^{(1)} - n/2}{\sqrt{n}}
      + \frac{L_n^{(0)}-np_\theta/2}{\sqrt{n}} - \frac{L_n^{(1)}-n p_\theta/2}{\sqrt{n}}  > 0.
      \end{align*}
      [...]
      By Theorem \ref{Thm:joint cvgce var in chi^2 statistics} and Slutsky's theorem,
      the two terms in the penultimate line tend to $0$ in probability as $n \to \infty$.
      By Theorem \ref{Thm:joint cvgce var in chi^2 statistics}, the other summands converge in distribution
      so that in the limit, the above inequality becomes
      \begin{align*}
      -2 p_\theta G_1 + d_\infty \tfrac{p_0\!-\!p_\theta}{2 m^\eta} + G_2 - d_\infty \tfrac{p_1\!-\!p_\theta}{2 m^\eta} - G_3 > 0,
      \end{align*}
      which can be simplified to
      \begin{align*}
      -2 p_\theta G_1 + G_2 - G_3 > d_\infty \tfrac{p_1\!-\!p_0}{2 m^\eta}.
      \end{align*}
      By Theorem \ref{Thm:cvgce chi^2 statistics}, $\chi^2$ converges also in distribution.
      According to Corollary \ref{Cor:cvgce chi^2 statistics}, we can express the condition
      $\chi^2>q_{1-\alpha}$ in the limit as $n \to \infty$ in the form
      [...]
      and since the law of $(G_1,G_2,G_3)$ on $\R^3$
      is absolutely continuous with respect to Lebesgue measure, the Portmanteau theorem
      implies that
      \begin{align*}
      \lim_{n \to \infty} \Prob(\chi^2 > q_{1-\alpha}, C_n^{(0)} > C_n^{(1)})
      = \Prob\big(\text{\eqref{eq:chi^2 > q_1-alpha in terms of Gs} holds and }-2 p_\theta G_1 + G_2 - G_3 > d_\infty \tfrac{p_1\!-\!p_0}{2 m^\eta}\big).
      \end{align*}
      In the given situation (with $d_\infty = \frac12$), we have used a Monte Carlo simulation (with $2 \cdot 10^6$ iterations)
      to estimate the power of the test resulting in an estimate of $0.001933\ldots$
      Further, it is already immediate that the power tends to $0$ as $d_\infty$ tends to $\infty$
      since $p_1 > p_0$.
      To get a better quantitative picture, we have performed Monte Carlo simulations
      for 200 equidistant values of $d_\infty$ between $0$ and $1$, each with $2 \cdot 10^6$ iterations.
      The results of the Monte Carlo simulations are displayed in Figure \ref{fig:false_negatives}.
      [...]
      In particular, for every value $d_\infty > 0$, the estimate of the power of the test is strictly smaller than $0.025 = \frac\alpha2$.
    inherits: []
    depends_on: ['Example 1.1', 'Example 2.1', 'Theorem 3.1', 'Theorem 3.5', 'Corollary 3.7', 'Equation (3.5)', 'Equation (3.6)', 'Equation (3.7)']
    readings: []
  - label: 'Equation (3.7)'
    kind: 'result'
    source: 'own'
    statement: |
      By Theorem \ref{Thm:cvgce chi^2 statistics}, $\chi^2$ converges also in distribution.
      According to Corollary \ref{Cor:cvgce chi^2 statistics}, we can express the condition
      $\chi^2>q_{1-\alpha}$ in the limit as $n \to \infty$ in the form
      \begin{align}
      (d_2+G_2-p_\theta G_1-\tfrac12(d_2+d_3+G_2+G_3))^2
      + (d_3+G_3+p_\theta G_1-\tfrac12(d_2+d_3+G_2+G_3))^2	\notag	\\
      > \tfrac12 (1-p_\theta)p_\theta q_{1-\alpha}		\label{eq:chi^2 > q_1-alpha in terms of Gs}
      \end{align}
      where $(0,0,d_2,d_3)$ is the expectation vector in \eqref{eq:cor weak convergence2},
      i.e.,
      $(0,0,d_2,d_3)
      = d_\infty \big(0,0,\tfrac{p_0\!-\!p_\theta}{2 m^\eta},\tfrac{p_1\!-\!p_\theta}{2m^\eta}\big)$.
      Since the convergence in Theorem \ref{Thm:joint cvgce var in chi^2 statistics} is jointly
    inherits: []
    depends_on: ['Corollary 3.7', 'Theorem 3.5']
    readings: []
  - label: 'Equation (3.8)'
    kind: 'definition'
    source: 'own'
    statement: |
      Henceforth, convergence in distribution of random elements in the Skorohod spaces
      $D([0,\infty),\R^d)$ and $D((0,\infty),\R^d)$ of $\R^d$-valued, right-continuous functions with existing left limits
      is with respect to the standard $J_1$-topology
      and will be denoted by $\Longrightarrow$.
      To distinguish between convergence in the above two spaces we adopt the following convention.
      The convergence is in $D([0,\infty),\R^d)$ if the processes are written with subscript $(\cdot)_{t \geq 0}$,
      whilst if the subscript is $(\cdot)_{t > 0}$, the convergence is in $D((0,\infty),\R^d)$.

      Let $({\bf B}(t))_{t\geq 0}=\left((B_1(t),\ldots,B_7(t))\right)_{t\geq 0}$ be a centered $7$-dimensional Brownian motion with covariance matrix
      \begin{multline}	\label{eq:covariance matrix V}
      \mathbf{V}=\left(
      \begin{matrix}
      p_0(1\!-\!p)(1\!-\!p_0(1\!-\!p))		& -p_0p_1p(1\!-\!p)		& -p_0(1\!-\!p)p			& (1\!-\!p)(m_0^{\xi}-m^{\xi}p_0)\\
      -p_0p_1p(1\!-\!p)				& pp_1(1\!-\!pp_1)		& pp_1(1\!-\!p)			& p(m_1^{\xi}-p_1m^{\xi}) \\
      -p_0(1\!-\!p)p					& pp_1(1\!-\!p)			& p(1\!-\!p)			& p(m_1^{\xi}-m^{\xi}) \\
      (1\!-\!p)(m_0^{\xi}-m^{\xi}p_0)		& p(m_1^{\xi}-p_1m^{\xi})	& p(m_1^{\xi}-m^{\xi})	& \sigma^2_{\xi}	\\
      (1\!-\!p)(m_0^{\eta}-m^{\eta}p_0)	& p(m_1^{\eta}-p_1m^{\eta})& p(m_1^{\eta}-m^{\eta})& \rho_{\xi\eta} \\
      p_0(1\!-\!p)pp_\theta				& -p_1p(1\!-\!p)p_\theta	& -p(1\!-\!p)p_\theta		& (1\!-\!p)p_\theta(m_0^{\xi}-m^{\xi}) \\
      -p_0p(1\!-\!p)p_\theta			& pp_1(1\!-\!p)p_\theta	& p(1\!-\!p)p_\theta		& pp_\theta(m_1^{\xi}-m^{\xi}) \\
      \end{matrix}\right.\\
      \left.\begin{matrix}
      (1\!-\!p)(m_0^{\eta}-m^{\eta}p_0)	& p_0(1\!-\!p)pp_\theta				& -p_0p(1\!-\!p)p_\theta\\
      p(m_1^{\eta}-p_1m^{\eta})			& -p_1p(1\!-\!p)p_\theta				& pp_1(1\!-\!p)p_\theta\\
      p(m_1^{\eta}-m^{\eta})			& -p(1\!-\!p)p_\theta					& p(1\!-\!p)p_\theta\\
      \rho_{\xi\eta}					& (1\!-\!p)p_\theta(m_0^{\xi}-m^{\xi})		& pp_\theta(m_1^{\xi}-m^{\xi})\\
      \sigma_{\eta}^2					& (1\!-\!p)p_\theta(m_0^{\eta}-m^{\eta})	& pp_\theta(m_1^{\eta}-m^{\eta})\\
      (1\!-\!p)p_\theta(m_0^{\eta}-m^{\eta})& p_\theta(1\!-\!p)(1\!-\!p_\theta(1\!-\!p))	& -p(1\!-\!p)p_\theta^2\\
      pp_\theta(m_1^{\eta}-m^{\eta})		& -p(1\!-\!p) p_\theta^2				& pp_\theta(1\!-\!pp_\theta)\\
      \end{matrix}\right),
      \end{multline}
      that is, ${\bf B}(t)={\bf V}^{1/2}{\bf B}^{\prime}(t)$, $t\geq 0$ where ${\bf B}^{\prime}(t)$ is a $7$-dimensional Brownian motion
      with independent components each being a one-dimensional standard Brownian motion,
      and ${\bf V}^{1/2}$ is the square root of the positive semi-definite matrix ${\bf V}$.
    inherits: []
    depends_on: ['Section 2, notation for moments', 'Section 2, covariance of mu_p', 'Section 2, conversion rates']
    readings: []
  - label: 'Theorem 3.9'
    kind: 'result'
    source: 'own'
    statement: |
      Suppose that (A1) through (A5) and \eqref{eq:c_n reg var} are in force and that the limit
      \begin{equation*}
      c_\infty = \lim_{n\to\infty} \frac{c_n}{n} \in [0,\infty)
      \end{equation*}
      exists.
      If $c_\infty \in [0,\frac{1}{m^{\eta}})$, then, as $n \to \infty$,
      \begin{align}
      &\Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},\frac{N^{(1)}_{\lfloor nt\rfloor}-pnt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(0)}-(1-p)\tfrac{1}{m^\eta}(p_0 -p_\theta) c_{\lfloor nt\rfloor}-nt(1-p)p_\theta}{\sqrt{n}},	\notag	\\
      &\hphantom{\Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},}\frac{L_{\lfloor nt\rfloor}^{(1)} - p\tfrac{1}{m^\eta}(p_1-p_\theta)c_{\lfloor nt\rfloor}-nt pp_\theta}{\sqrt{n}}\Bigg)_{t> 0}\notag\\
      &\Longrightarrow \Big(-B_3(t),B_3(t),c_\infty^{\frac12}\big(B_1\big(\tfrac{t}{m^{\eta}}\big)+(1\!-\!p)(p_\theta-p_0)(m^{\eta})^{\frac32}B_5(t)-B_6\big(\tfrac{t}{m^{\eta}}\big)\big)+B_6(t),\notag\\
      &\hphantom{\Longrightarrow \big(-B_3(t),B_3(t),}c_\infty^{\frac12}\big(B_2\big(\tfrac{t}{m^{\eta}}\big)+p(p_\theta-p_1)(m^{\eta})^{\frac32}B_5(t)-B_7\big(\tfrac{t}{m^{\eta}}\big)\big)+B_7(t)\Big)_{\! t > 0}\!\!.	\label{eq:joint FCLT small c_n}
      \end{align}
      On the other hand, if $c_{\infty}>\frac1{m^{\eta}}$, then, as $n \to \infty$,
      \begin{align}
      \Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},\frac{N^{(1)}_{\lfloor nt\rfloor}-pnt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(0)}-(1-p)p_0 nt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(1)}	- pp_1 nt}{\sqrt{n}}\Bigg)_{t> 0}	\notag	\\
      \Longrightarrow \left(-B_3(t),B_3(t),B_1(t),B_2(t)\right)_{t > 0}.	\label{eq:joint FCLT large c_n}
      \end{align}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.8)', 'Equation (3.9)', 'Equation (3.10)', 'Section 3, group sizes, purchases, and conversion rates', 'Section 2, notation for moments', 'Section 2, conversion rates']
    readings: []
  - label: 'Equation (3.9)'
    kind: 'result'
    source: 'own'
    statement: |
      If $c_\infty \in [0,\frac{1}{m^{\eta}})$, then, as $n \to \infty$,
      \begin{align}
      &\Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},\frac{N^{(1)}_{\lfloor nt\rfloor}-pnt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(0)}-(1-p)\tfrac{1}{m^\eta}(p_0 -p_\theta) c_{\lfloor nt\rfloor}-nt(1-p)p_\theta}{\sqrt{n}},	\notag	\\
      &\hphantom{\Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},}\frac{L_{\lfloor nt\rfloor}^{(1)} - p\tfrac{1}{m^\eta}(p_1-p_\theta)c_{\lfloor nt\rfloor}-nt pp_\theta}{\sqrt{n}}\Bigg)_{t> 0}\notag\\
      &\Longrightarrow \Big(-B_3(t),B_3(t),c_\infty^{\frac12}\big(B_1\big(\tfrac{t}{m^{\eta}}\big)+(1\!-\!p)(p_\theta-p_0)(m^{\eta})^{\frac32}B_5(t)-B_6\big(\tfrac{t}{m^{\eta}}\big)\big)+B_6(t),\notag\\
      &\hphantom{\Longrightarrow \big(-B_3(t),B_3(t),}c_\infty^{\frac12}\big(B_2\big(\tfrac{t}{m^{\eta}}\big)+p(p_\theta-p_1)(m^{\eta})^{\frac32}B_5(t)-B_7\big(\tfrac{t}{m^{\eta}}\big)\big)+B_7(t)\Big)_{\! t > 0}\!\!.	\label{eq:joint FCLT small c_n}
      \end{align}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.8)']
    readings: []
  - label: 'Equation (3.10)'
    kind: 'result'
    source: 'own'
    statement: |
      On the other hand, if $c_{\infty}>\frac1{m^{\eta}}$, then, as $n \to \infty$,
      \begin{align}
      \Bigg(\frac{N^{(0)}_{\lfloor nt\rfloor}-(1-p)nt}{\sqrt{n}},\frac{N^{(1)}_{\lfloor nt\rfloor}-pnt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(0)}-(1-p)p_0 nt}{\sqrt{n}},\frac{L_{\lfloor nt\rfloor}^{(1)}	- pp_1 nt}{\sqrt{n}}\Bigg)_{t> 0}	\notag	\\
      \Longrightarrow \left(-B_3(t),B_3(t),B_1(t),B_2(t)\right)_{t > 0}.	\label{eq:joint FCLT large c_n}
      \end{align}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (2.1)', 'Equation (3.8)']
    readings: []
  - label: 'Section 4, stopping times'
    kind: 'definition'
    source: 'own'
    statement: |
      Formally, the two natural stopping times associated with the stochastic process $(\bR_k)_{k \in \N_0}$
      are defined as follows:
      \begin{itemize}
      \item $\tau_1(n)\defeq\inf\{k \in \N: T_{k-1}+\eta_k\geq c_n\}$,
      the first attempt to reach the half-plane $\N_0 \times [c_n,\infty)$, and
      \item $\tau_2(n)\defeq\inf\{k \in \N: T_k=c_n\}$,
      the first entrance to the horizontal line $\N_0 \times \{c_n\}$.
      \end{itemize}
      We stipulate that $\tau_1(0)=\tau_2(0)=0$.
      To simplify notation later on, we set $\tau_j(t) \defeq \tau_j(\lfloor t \rfloor)$
      for $t \geq 0$ and $j=1,2$.
      The above quantities are stopping times with respect to the natural filtration of $(\bR_k)_{k \in \N_0}$.
    inherits: []
    depends_on: ['Assumption (A5)']
    readings: []
  - label: 'Lemma 4.1'
    kind: 'result'
    source: 'own'
    statement: |
      For arbitrary $T>0$ we have
      \begin{equation*}
      \sup_{t\in [0,\,T]} \frac{|\tau_2(nt)-\tau_1(nt)|}{\sqrt{c_n}}\Probto 0\quad \text{as } n \to \infty.
      \end{equation*}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)', 'Equation (2.1)']
    depends_on: ['Section 4, stopping times']
    readings: []
  - label: 'Lemma 4.2'
    kind: 'result'
    source: 'own'
    statement: |
      It holds that
      \begin{equation*}
      \lim_{n\to\infty}\frac{\tau_2(n)-\tau_1(n)}{c_n}= 0	\quad	\text{a.\,s.}
      \end{equation*}
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)', 'Equation (2.1)']
    depends_on: ['Section 4, stopping times']
    readings: []
  - label: 'Section 4, the sums X_n and Y_n'
    kind: 'definition'
    source: 'own'
    statement: |
      Define $X_n\in D([0,\infty),\R^5)$ and $Y_n\in D([0,\infty),\R^2)$ via
      \begin{align*}
      X_n(t)
      &= \sum_{k=1}^{\lfloor nt \rfloor}\left(\1_{\{\xi_k+\eta_k>0,I_k=0\}},\1_{\{\xi_k+\eta_k>0,I_k=1\}} ,I_k,\xi_k,\eta_k\right)\\
      \text{and}	\quad
      Y_n(t)
      &= \sum_{k=1 }^{\lfloor nt \rfloor}\left(\1_{\{\theta_k>0,I_k=0\}},\1_{\{\theta_k>0,I_k=1\}}\right)
      \end{align*}
    inherits: []
    depends_on: ['Assumption (A2)', 'Assumption (A3)']
    readings: []
  - label: 'Proposition 4.3'
    kind: 'result'
    source: 'own'
    statement: |
      If the assumptions of Theorem \ref{Thm:joint CLT} hold, then, as $n\to\infty$,
      \begin{equation*}
      \bigg(\frac{X_n(t)-nt\big((1\!-\!p)p_0,pp_1,p,m^{\xi},m^{\eta}\big)}{\sqrt{n}},
      \frac{Y_n(t)-nt\big((1\!-\!p)p_\theta,pp_\theta\big)}{\sqrt{n}}\bigg)_{\! t\geq 0}
      \! \Longrightarrow ({\bf B}(t))_{t\geq 0},
      \end{equation*}
      where $({\bf B}(t))_{t\geq 0}$ is a centered Brownian motion with covariance matrix $\mathbf{V}$ as in \eqref{eq:covariance matrix V}.
    inherits: ['Assumption (A1)', 'Assumption (A2)', 'Assumption (A3)', 'Assumption (A4)', 'Assumption (A5)']
    depends_on: ['Equation (3.8)', 'Section 4, the sums X_n and Y_n', 'Theorem 3.9']
    readings: []
symbols:
  - name: 'p_0, p_1'
    meaning: 'theoretical conversion rates mu_i({(0,0)}^c) from Section 2 on; empirical proportions l_i/n_i in Example 1.1'
  - name: 'm^eta'
    meaning: 'p m_1^eta + (1-p) m_0^eta, so it depends on p; in (3.5) and (3.6) it is m_0^eta and m_1^eta'
  - name: 'C_n, C_n^(i), C_i'
    meaning: 'C_n is the strip, C_n^(i) the empirical conversion rate of group i, C_i the covariance matrix of mu_i'
  - name: 'q'
    meaning: 'P(J = 1) in (A1); q_{1-alpha} is the chi-squared quantile'
  - name: 'c_n, c_infty, d_infty'
    meaning: 'inventory of good 2, lim c_n/n, and lim c_n/sqrt(n)'
  - name: 'Normal(mu, sigma^2)'
    meaning: 'second argument is the variance'
  - name: 'chi^2 limit sign'
    meaning: 'the paper writes (Normal - a)^2 with a proportional to p_0 - p_1'
```

## Setting as formalized

- `chiSq N₀ N₁ L₀ L₁` is the four-term statistic (3.1). `chiInf p pθ d₂ d₃ G₁ G₂ G₃` is the
  expression printed as the limit in Corollary 3.7, as a function of real numbers. `V1 p pθ` is the
  matrix (3.4) and `quad V w = wᵀVw`.
- `step p pθ (I, Z)` is the post-sell-out step `(1{I = 0} − (1 − p), (1 − I)Z − (1 − p)p_θ,
  I·Z − p p_θ)` with `I ~ Ber(p)` and `Z = 1{θ > 0} ~ Ber(p_θ)` independent (`wJoint`). By hand:
  after the rare good sells out (at time `O(√n)`), the centred `N⁽⁰⁾`, `L⁽⁰⁾` and `L⁽¹⁾` are sums of
  these steps.
- `ex μ f`, `var μ f` are the mean and variance of `f` under weights `μ` on a finite type. The
  paper's laws live on `ℕ₀²` with finite second moments, so `mixVar_eq` covers only laws of finite
  support.
- The ranking examples are exact arithmetic on the printed numbers (`Ranking.*`). No decision tree,
  law, or walk is defined.

## Findings

### 1. Theorems 3.4 and 3.9, (3.9) and (3.10) for `c_∞ > 0` (moderate)

**The regime boundary.** By the strong law for `τ₁` in Section 4.1, `τ₁(n)/c_n → 1/m^η`, so `τ₁(n)/n → c_∞/m^η`. The
good sells out within the first `n` visitors when `c_∞ < m^η` and does not when `c_∞ > m^η`. The
paper prints `c_∞ < 1/m^η` and `c_∞ > 1/m^η`. The slip enters the proof of Theorem 3.9 where
`τ_i(nt)/c_n → t/m^η` is taken to imply `τ_i(nt) ≤ ⌊nt⌋`; the proof of Theorem 3.4 doesn't compare
`τ₁(n)` with `n` at all. The displayed limits are right once the conditions are corrected (for
Theorem 3.4, by hand; the two formulas agree at `c_∞ = m^η`). When `m^η = 1` the two boundaries
coincide.

*Witness 1 (`m^η < 1`).* Let `p = 1/2`, `μ₀ = μ₁` uniform on `{0,1}²`, `θ = 0`, any `q`, and
`c_n = n + 1`. (A1) to (A5) and (2.1) hold, `m^η = 1/2`, and `c_∞ = 1 < 2 = 1/m^η`. Since `η ≤ 1`,
`T_n ≤ n < c_n`: the good never sells out, for certain. Every step is `(ξ_k, η_k)`, so
`L⁽⁰⁾_n/n → (1 − p)p₀ = 3/8` almost surely. Theorem 3.4 prints
`(1 − p)p_θ + c_∞(1 − p)(p₀ − p_θ)/m^η = 3/4`. That is impossible, because `L⁽⁰⁾_n ≤ N⁽⁰⁾_n` and
`N⁽⁰⁾_n/n → 1/2`. The same example refutes (3.9), whose centring is off by order `n`.

*Witness 2 (`m^η > 1`).* Let `p = 1/2`, `η ∈ {0, 1, 3}` with probabilities `0.2, 0.2, 0.6`,
`ξ ~ Ber(1/2)` independent of `η`, the same laws in both arms, `θ = 0`, and `c_n = n`. Then
`m^η = 2`, `p₀ = 0.9`, and `c_∞ = 1 > 1/2 = 1/m^η`, so Theorem 3.4 and (3.10) give the rate
`(1 − p)p₀ = 0.45`. The good sells out near `n/2`, and `L⁽⁰⁾_n/n → 0.225`.

I rechecked both witnesses against the LaTeX on 2026-12-21. `test_thm_3_4_regime_boundary` and
`test_eq_3_10_regime_boundary` compute the printed and true limits exactly and simulate the walk.
Neither witness is in Lean.

**The limit law in (3.9) for `0 < c_∞ < m^η`.** Before the good sells out, `L⁽⁰⁾` grows at rate
`(1 − p)p₀`; afterwards at `(1 − p)p_θ`. The sell-out time is
`τ₁ ≈ c_n/m^η − √n B₅(c_n/(n m^η))/m^η`. So at `t = 1`, with `s = c_∞/m^η`,

`(L⁽⁰⁾_n − (1 − p)(p₀ − p_θ)c_n/m^η − n(1 − p)p_θ)/√n → B₁(s) + ((1 − p)(p_θ − p₀)/m^η) B₅(s) + B₆(1) − B₆(s)`,

where the three Brownian coordinates are read at the same time `s`. For general `t`, read `s` as
`c_∞t/m^η` and `B₆(1)` as `B₆(t)`. The printed limit is
`c_∞^{1/2}(B₁(t/m^η) + (1 − p)(p_θ − p₀)(m^η)^{3/2} B₅(t) − B₆(t/m^η)) + B₆(t)`. It has two errors:

- *Coordinates rescaled separately.* `√c_∞ B₁(t/m^η)` has the law of `B₁(c_∞t/m^η)`, but `B₁` and
  `B₅` are correlated and are read at different times, and `√c_∞ B₆(t/m^η)` and `B₆(t)` are no
  longer values of one path. The joint convergence stated after the limit for `τ₁` pairs `𝐁(t)` with
  `−B₅(t^ρ)`; the limit of `τ₁(nt)` is `B₅` read near time `c_∞t/m^η` and rescaled, which is not
  `B₅(t)` jointly with `𝐁(t)`.
- *An inverted exponent.* The proof normalizes `τ₁` by `(m^η)^{−3/2}√c_n` and then writes
  `(m^η)^{3/2}`. The variance of the printed `B₅` term is `(m^η)⁶` times that of the correct term
  (`10⁻⁶` on the test case).

Test case: `p = 1/2`, `p_θ = 0.05`, `μ₀ = (0.9, 0.05, 0.05)`, `μ₁ = (0.8, 0.05, 0.15)` on
`(0,0), (1,0), (0,1)`, `c_∞ = 0.04`, so `m^η = 0.1`. The printed limit has variance `0.0429`, the
derived one `0.0319`, and 3000 simulated walks with `n = 20000` give `0.032 ± 0.001`
(`test_thm_3_9_variance_mc`). Correcting only the exponent gives `0.0442`. These laws put no mass on
`(1,1)`, so they violate (A2) as printed; with mass `0.001` moved there the two variances still
differ by more than `0.01` (`test_thm_3_9_variance_inside_a2`). The derivation of the correct limit
is a first-passage heuristic, not a proof of `J₁` convergence.

Severity moderate: a stated theorem is wrong in one regime, but the regime `c_∞ = 0` that carries
the paper's message is unaffected. There the condition `c_∞ < m^η` holds automatically and every
term with `c_∞^{1/2}` vanishes.

### 2. The covariance of `μ_p` (minor)

Section 2 says "the covariance matrix of the probability measure `μ_p` is then
`C = pC₁ + (1 − p)C₀`". For a mixture of laws with finite support,
`Var_{μ_p} f = p Var_{μ₁} f + (1 − p) Var_{μ₀} f + p(1 − p)(E_{μ₁} f − E_{μ₀} f)²` for every real `f`
(`mixVar_eq`); taking `f` linear in `(ξ, η)` gives the matrix identity with the extra term
`p(1 − p)(m₁ − m₀)(m₁ − m₀)ᵀ`. The identity holds for any laws with finite second moments (law of
total variance), but the Lean statement is for finite support only.

Two counterexamples are in Lean. For `μ₀ = δ₀`, `μ₁ = δ₁` and `p = 1/2`, both component variances
are zero and the mixture variance is `1/4` (`mixVar_counterexample`); point masses violate (A2). For
two laws positive on all of `{0,1}²` with `P(η = 1) = 1/4` and `3/4`, the mixture variance of `η` is
`1/4` and the printed formula gives `3/16` (`mixVar_counterexample_pos`).

`C` enters the matrix `V` of (3.8) as `σ²_ξ`, `ρ_ξη`, `σ²_η`. All other entries of `V` match the step
covariance (`test_printed_V_matches_step_covariance`). Proposition 4.3 states that the limit of the
step sums has covariance `V`, so it is false as printed whenever `m₁ ≠ m₀`. The later results use
the block only through `B₅`, which appears only for `c_∞ > 0`; `B₄` appears in no limit.

### 3. Lemmas 4.1 and 4.2 at `q = 0` (minor)

(A1) allows `q ∈ [0, 1]`. Both proofs bound `τ₂ − τ₁` by the time the sum of `η_j 1{J_j = 1}` needs
to cover the remaining stock, and use that its mean `q m^η` is positive: Lemma 4.1 picks
`δ ∈ (0, ε q m^η)`, and Lemma 4.2 states `ε q m^η > 0`. At `q = 0` that sum is always zero and the
bound is infinite.

The statements stay true. A step with `η = 1` always fits while `T < c_n`, and (A2) gives
`P(η = 1) > 0`, so replace `η_j 1{J_j = 1}` by `1{η_j = 1}`. Without (A2)'s positivity they are
false: with `q = 0`, `η ∈ {0, 2}` and `c_n` odd, the walk never reaches `c_n` and `τ₂ = ∞`
(`test_lemma_4_1_needs_eta_one_when_q_is_zero`). The running example has `η ∈ {0, 1}` and is
unaffected. The repair is by hand.

### 4. The test keeps its level for the null it tests (remark)

The drift `a` in Theorem 3.1 is proportional to `p₀ − p₁`, so it is zero under the null `p₀ = p₁`.
By Theorem 3.1, which is not formalized, the chi-squared test of `p₀ = p₁` then has the right
asymptotic level even though the samples are dependent. (`drift_zero` states only that the numerator
of the drift is zero.)

Section 3.2 says that under (A1) to (A5) the test "may fail to hold the specified significance
level", because "the distribution of `χ²` under the null hypothesis is different". For the null
`p₀ = p₁`, which Section 3.1 states as `H₀`, Theorem 3.1 contradicts this. It is right for another
null, that the designs perform equally on separate inventory: in Example 3.6
`(p₀ − p_θ)/m₀^η = (p₁ − p_θ)/m₁^η = 1/2` although `p₁ > p₀`, and the test rejects with probability
`0.18`. The paper makes this argument in Examples 3.2 and 3.6; the abstract's attribution of the
false positives to the violated independence assumption compresses it.

### 5. Example 3.8's power has a closed form (remark)

With `p = 1/2`, set `A = d₂ + G₂ − p_θG₁ − ½(d₂ + d₃ + G₂ + G₃)`. The second squared term in
(3.7) is `A²` again, and the limit form of `C⁽⁰⁾ > C⁽¹⁾` is `2A > 0`. So the two conditions hold
together iff `A > ½√(p_θ(1 − p_θ)q)` (`power_event_iff`, for real numbers). The rest is by hand and in
Python: `A` is Gaussian with standard deviation `½√(p_θ(1 − p_θ))`, so the power is
`1 − Φ(z_{0.975} + a)` with `a = 0.930852…`, about `0.00192`, matching the Monte Carlo `0.001933`.
Since `a > 0` scales with `d_∞`, the power is below `α/2 = 0.025` for every `d_∞ > 0`, which the
paper reads off a plot.

### 6. Nits

- Example 2.1's laws give `(1,1)` probability zero, but (A2) requires `μᵢ{(a,b)} > 0` for all
  `(a,b) ∈ {0,1}²` (`Ranking.not_forall_mu0_pos_and_mu1_pos`). No printed proof cites the positivity,
  but it gives `m^η > 0` and, at `q = 0`, makes `τ₂` finite (finding 3).
- (A5)'s second case defines `R_k = (S_k, (T_{k−1} + η_k) ∧ c_n)`, with `S_k` on both sides; it
  should be `S_{k−1} + ξ_k`.
- Section 2 writes `∂C_n = C_n ∖ C_n° = ℕ × {c_n}`, but the difference is `ℕ₀ × {c_n}`. As printed,
  (A5) defines no step from `(0, c_n)`, which the walk can reach.
- Example 1.1's display of `χ²` has `n_i − ℓ_i − ℓn_i/n` in the second numerator; it should be
  `n_i − ℓ_i − (n − ℓ)n_i/n`, as in (3.1).
- Example 2.1 gives the law of `θ ∈ ℕ₀` as `(19/20)δ_{(0,0)} + (1/20)δ_{(1,0)}`; it means
  `δ₀` and `δ₁`. It also says "Algorithm 2 does not perform better" for Algorithm 1.
- After Theorem 3.1, `P((𝒩 − a)² > q) > α` is strict only when `a ≠ 0`, that is, `d_∞ > 0` and
  `p₀ ≠ p₁`. The claim that the probability tends to 1 as `d_∞ → ∞` also needs `p₀ ≠ p₁`.
- The proof of Theorem 3.9 for large `c_∞` writes `P(B^{a,b,1}_n ∩ B^{a,b,1}_n)`, the same set
  twice.

### Checked and correct

In Lean: (3.1) equals `n(L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))`; the algebra in the proof of Theorem 3.1
after Corollary 3.7; `V₁` is the covariance of the post-sell-out step; `−5√19/21`, `349/896`,
`223/842` and the other rational numbers in Examples 2.1, 3.2, 3.6 and 3.8.

In Python: `−1.037833…`, `0.930852…`, the rejection probabilities `0.1795898…` and `0.1536348…`, and
every entry of `V` outside the `(ξ, η)` block.

By hand: the displayed limits in Theorem 3.4 once the boundary reads `m^η`, Theorem 3.3, the
consistency of (3.5) and (3.6) with `V₁` at `p ∈ {0, 1}`, and the expansion of `C⁽⁰⁾ > C⁽¹⁾` in
Example 3.8.

Not checked: the simulated counts and `p`-value in Example 1.1 (no seed or code), the figures, and
the results cited from Whitt and Billingsley.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Eq. (3.1) (`chiSq_eq`) | `N₀, N₁ > 0`, `L₀ + L₁ > 0`, `n − L > 0` | Denominators of the printed statistic | Regularity: the display presupposes them |
| Theorem 3.1 and Corollary 3.7, algebra (`chiInf_eq`, `drift_eq`) | `p_θ ∈ (0, 1)` | The printed limits divide by `p_θ(1 − p_θ)` | Not stated by the paper; presupposed by the display (remark) |
| Theorem 3.1, algebra (`drift_eq`) | `m^η > 0` | The drift divides by `m^η` | Implied by (A2): positive mass at `(0,1)` and `(1,1)` |
| Theorem 3.1 and Corollary 3.7, algebra | `0 < p < 1` | Division by `p(1 − p)` | Stated in (A1) |
| Example 3.8 (`power_event_iff`) | `0 < p_θ < 1`, `q ≥ 0` | The threshold is a square root | `p_θ` is given in the example; `q` is a chi-squared quantile |
| Section 2, covariance (`mixVar_eq`) | `μ₀, μ₁` have finite support | `var` is a finite sum | Narrower than the paper, which asks for finite second moments; said in finding 2 |

## What is formalized

| Paper | Verdict | Severity | Lean |
|---|---|---|---|
| Section 2, covariance of `μ_p` | corrected | minor | `mixVar_eq`, `mixVar_counterexample`, `mixVar_counterexample_pos` |
| Example 2.1 | partialProof | nit | `Ranking.alg0_tree_probs`, `Ranking.alg1_tree_probs`, `Ranking.ranking_rates`, `Ranking.not_forall_mu0_pos_and_mu1_pos` |
| Eq. (3.1) | asStated | none | `chiSq_eq` |
| Eq. (3.2) | asStated | none | `Ranking.ranking_drift_eq` |
| Eq. (3.4) | asStated | none | `V1_eq_stepCov` (centred: `step_mean`) |
| Example 3.6 | partialProof | none | `Ranking.drift_ratios_eq_half` |
| Example 3.8 | partialProof | remark | `Ranking.picky_drift_ratios`, `power_event_iff` |

Two labels are `notFormalized` but have aliases for algebraic steps of their proofs: Theorem 3.1
(remark; `chiInf_eq`, `var_W`, `mean_W`, `drift_eq`, `drift_zero`) and Corollary 3.7 (`chiInf_eq`).

**Verdicts and severities changed on 2026-12-21**, after the re-derivation and back-translation
reviews:

| Label | Old | New | Reason |
|---|---|---|---|
| Theorem 3.1 | partialProof, remark | notFormalized, remark | Its aliases are identities between real numbers; none states or follows from the convergence |
| Corollary 3.7 | partialProof, none | notFormalized, none | Its alias only simplifies the printed limit |
| Example 2.1 | asStated, nit | partialProof, nit | Arithmetic on typed-in numbers; the laws are not derived from the trees and `p_θ` is absent |
| Example 3.6 | asStated, none | partialProof, none | The two ratios are proved; that the limit laws coincide is not |
| Example 3.8 | asStated, remark | partialProof, remark | One inequality between ratios and one event identity; no probability or comparison of the algorithms |
| Theorem 3.4 | notFormalized, remark | notFormalized, moderate | Wrong regime boundary (finding 1); the note had called the limits right |
| Eq. (3.10) | notFormalized, none | notFormalized, moderate | Wrong regime boundary (finding 1) |
| Lemmas 4.1 and 4.2 | notFormalized, none | notFormalized, minor | The proofs need `q > 0` (finding 3) |
| Proposition 4.3 | notFormalized, none | notFormalized, minor | `V` inherits the mixture error (finding 2) |

Theorem 3.9 and (3.9) stay notFormalized, moderate; the boundary error is added to their finding.

## What is not formalized, and why

- **Theorems 3.1 and 3.5, and Corollary 3.7.** These need no functional limit theorem and look
  formalizable from existing results; that is future work. Since `c_n = O(√n)`, the sell-out time is
  `O_P(√n)`, so `L⁽ⁱ⁾_n` is the i.i.d. sum of `1{θ_k > 0, I_k = i}` plus a sum over `k < τ₁(n)` that the
  strong law turns into the deterministic drift, up to `o_P(√n)`. A multivariate CLT, the strong
  law, Lemma 4.1 and Slutsky's lemma then give Theorem 3.5, and continuous mapping gives
  Corollary 3.7. The algebra from there to Theorem 3.1 is already in Lean. This plan is a sketch;
  the upstream statements were read, not instantiated.
- **Theorems 3.3 and 3.4, and Lemmas 4.1 and 4.2.** Strong laws for the hitting times of the walk.
  Not attempted. The witnesses in finding 1 are also not in Lean.
- **Theorem 3.9, (3.9), (3.10) and Proposition 4.3.** Functional limits in `D([0, ∞), ℝ⁷)` and
  `D((0, ∞), ℝ⁴)`. PaperLib has the scalar Donsker theorem and the Skorokhod space; the
  seven-dimensional theorem and the first-passage functional CLT were not found (next section).
- **Equations (3.5) to (3.7).** Consequences of Theorem 3.5 and Corollary 3.7.
- **Example 1.1.** A simulation. **Example 3.2** and the probabilities in Example 3.8 are checked in
  Python.
- **(2.1), (A5) and (3.8).** Definitions and assumptions that only the limit theorems use.

## Upstream search

Until 2026-12-21 this note said that no library here has Donsker's theorem or the Skorokhod
topology. That was wrong: PaperLib has both.

Run by the re-derivation reviewer on 2026-12-21, and extended the same day for the rows on
`D((0, ∞))`, regular variation, and mixtures. Logs, in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-21-bohle-marynych-meiners-rederiv.txt`, `2026-12-21-bohle-marynych-meiners-rederiv2.txt`
and `2026-12-21-bohle-marynych-meiners-fix.txt` (called rederiv, rederiv2 and fix below). PaperLib
paths are under `PaperLib/Probability/` unless they say otherwise.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Scalar Donsker on `C[0,1]` | present | PaperLib `FunctionalLimit/Donsker.lean` (`tendsto_donskerWalk_sub_mean`) |
| Scalar Donsker on `D([0, ∞), ℝ)` | present | PaperLib `FunctionalLimit/HalfLineDonsker.lean` (`tendstoInDistribution_cadlagFloorSumPath_of_iid`) |
| Skorokhod `J₁` space on `[0, ∞)` and random time change | present | PaperLib `SkorokhodSpace/HalfLine.lean` (`SkorokhodSpace`), `FunctionalLimit/TimeChange.lean` (`tendstoInDistribution_comp_timeChange_add`) |
| Seven-dimensional Donsker (Proposition 4.3) | partial | Scalar only, as above. `multivariate Donsker` and `vector.valued (Donsker\|invariance)` match nothing (rederiv2); `EmpiricalProcess/MultivariateDonsker.lean` is about Skorokhod spaces for empirical processes |
| First-passage functional CLT (Whitt 2002, Corollary 7.3.1) | absent | `inverse (map\|function) theorem.*(FCLT\|limit)`, `renewal.*(FCLT\|functional\|strong law)` (rederiv2), `first passage` (rederiv), `first.?passage.*(CLT\|central limit\|FCLT\|functional)`, `inverse process`, `Whitt` (fix) find nothing relevant |
| Skorokhod space on the open half line `D((0, ∞), ℝᵈ)` | absent | `open half.?line`, `Set.Ioi 0.*(Skorok?hod\|cadlag)`, `(Skorok?hod\|cadlag).*Set.Ioi 0` (fix) |
| Multivariate i.i.d. CLT | present | Causalean `Stat/CLT/MultivariateCLT.lean` (`IIDSample.clt_normalizedSum_vec_of_charFun`); Cramér–Wold in Mathlib `Probability/CramerWold.lean` (`tendstoInDistribution_iff_tendstoInDistribution_inner`) |
| Random-index (Anscombe) CLT | present | PaperLib `CentralLimitTheorem/PolyaSlutsky.lean` (`tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub`, scalar); `CentralLimitTheorem/AnscombeRenyi.lean` (`tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian`) |
| Strong law | present | Mathlib `Probability/StrongLaw.lean` (`ProbabilityTheory.strong_law_ae_real`) |
| Continuous mapping and Slutsky | present | Mathlib `MeasureTheory/Function/ConvergenceInDistribution.lean` (`TendstoInDistribution.continuous_comp`, `TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const`) |
| Regular variation, uniform convergence theorem | present | PaperLib `PaperLib/Analysis/Asymptotics/RegularVariation.lean` (`IsRegularlyVarying.tendstoUniformlyOn_div`) and `RegularlyVaryingSeq.lean` |
| Variance of a mixture | present | TauCeti `Probability/Moments/Mixture.lean` (`covariance_bind`, `variance_bind`), for `L²` functions under a measurable mixture. Found on 2026-12-21, after `mixVar_eq` was written; `mixVar_eq` is the finite, elementary case for real weights and doesn't use it. Restating finding 2 through `covariance_bind` would remove the finite-support restriction |

## Statement grades

From the back-translation review of 2026-12-21. `sec_2_cov_counterexample_pos` was added after that
review by the agent that wrote its entry. A second reviewer then read it from the Lean and agreed
with the grade (`~/data/experiment-lib/logs/jrn-714/batch-1/new-statement-grades.md`).
No other statement changed.

```yaml
- alias: sec_2_cov
  label: "Section 2, covariance of mu_p"
  grade: repair
  back_translation: |
    For a finite set A, any real p, and any real functions mu0, mu1, f on A, write E_mu f for
    sum_a mu(a) f(a) and Var_mu f = E_mu f^2 - (E_mu f)^2. With mu_p = p mu1 + (1 - p) mu0,
    Var_{mu_p} f = p Var_{mu1} f + (1 - p) Var_{mu0} f + p (1 - p) (E_{mu1} f - E_{mu0} f)^2.
    Applied to all linear f this gives the matrix identity for laws on a finite set. Laws on
    N_0^2 with infinite support are not covered.
- alias: sec_2_cov_counterexample
  label: "Section 2, covariance of mu_p"
  grade: side result
  back_translation: |
    On {false, true} with f = 1{true}: Var f is 0 under the point mass at true, 0 under the point
    mass at false, and 1/4 under their equal-weight mixture. The point masses do not satisfy the
    positivity on {0,1}^2 that (A2) imposes on mu_0 and mu_1.
- alias: sec_2_cov_counterexample_pos
  label: "Section 2, covariance of mu_p"
  grade: counterexample
  back_translation: |
    On {false, true}^2 with second coordinate eta, let mu0 have mass 1/8 where eta = 1 and 3/8 where
    eta = 0, and let mu1 have mass 3/8 where eta = 1 and 1/8 where eta = 0. Both are positive at
    every point and sum to 1. The variance of 1{eta = 1} under (1/2) mu1 + (1/2) mu0 is 1/4, but
    (1/2) Var_{mu1} + (1/2) Var_{mu0} = 3/16.
- alias: ex_2_1_mu0
  label: "Example 2.1"
  grade: weaker
  back_translation: |
    In Q: .95*.05 + .05*.20*.05 = 48/1000; .05*.80*.10 = 4/1000; 1 - 48/1000 - 4/1000 = 948/1000.
    No law or decision tree is defined, and mu0 is not mentioned.
- alias: ex_2_1_mu1
  label: "Example 2.1"
  grade: weaker
  back_translation: |
    In Q: .20*.05 = 1/100; .80*.10 = 8/100; 1 - 1/100 - 8/100 = 91/100. No law or decision tree
    is defined, and mu1 is not mentioned.
- alias: ex_2_1_rates
  label: "Example 2.1"
  grade: weaker
  back_translation: |
    In Q: 48/1000 + 4/1000 = 52/1000; 1/100 + 8/100 = 9/100;
    (1/2)(8/100) + (1/2)(4/1000) = 42/1000. The rates are not derived from mu0 or mu1, and
    p_theta = 5/100 does not appear.
- alias: ex_2_1_A2
  label: "Example 2.1"
  grade: side result
  back_translation: |
    For the hand-entered masses mu0 = (948, 4, 48, 0)/1000 and mu1 = (91, 8, 1, 0)/100 on
    (0,0), (0,1), (1,0), (1,1), it is false that every atom of mu0 has positive mass, and the same
    holds for mu1.
- alias: eq_3_1
  label: "Equation (3.1)"
  grade: regularity
  back_translation: |
    For real N0, N1, L0, L1 with N0 > 0, N1 > 0, L = L0 + L1 > 0, and n - L > 0 (n = N0 + N1), the
    four-term Pearson statistic of (3.1) equals n (L0 N1 - L1 N0)^2 / (N0 N1 L (n - L)).
- alias: thm_3_1_reduce
  label: "Theorem 3.1"
  grade: side result
  back_translation: |
    For p, q in (0,1) (q is p_theta) and any reals d2, d3, G1, G2, G3, the two-term expression
    printed as the limit in Corollary 3.7 equals
    (p (d2+G2) - (1-p)(d3+G3) - q G1)^2 / (p (1-p) q (1-q)). No random variable or convergence
    appears.
- alias: thm_3_1_var
  label: "Theorem 3.1"
  grade: side result
  back_translation: |
    For all real p, q, the quadratic form w' V1 w, with V1 the matrix (3.4) and
    w = (-q, p, -(1-p)), equals p (1-p) q (1-q). No random vector appears.
- alias: thm_3_1_mean
  label: "Theorem 3.1"
  grade: side result
  back_translation: |
    For all reals p, q, p0, p1, m, d:
    p [d (1-p)(p0-q)/m] - (1-p)[d p (p1-q)/m] = d p (1-p)(p0-p1)/m. No expectation appears.
- alias: thm_3_1_drift
  label: "Theorem 3.1"
  grade: side result
  back_translation: |
    For p, q in (0,1), m > 0, and any reals p0, p1, d:
    [d p (1-p)(p0-p1)/m] / sqrt(p(1-p) q(1-q)) = d (p0-p1) sqrt(p(1-p)) / (m sqrt(q(1-q))).
- alias: thm_3_1_null
  label: "Theorem 3.1"
  grade: side result
  back_translation: |
    For all reals p, p1, m, d: d p (1-p)(p1-p1)/m = 0.
- alias: eq_3_2
  label: "Equation (3.2)"
  grade: matched
  back_translation: |
    [(1/2)(-38/1000)(1/2)] / [(42/1000) sqrt(19/400)] = -(5 sqrt(19)/21). The decimal -1.037833
    is not part of the statement.
- alias: eq_3_4
  label: "Equation (3.4)"
  grade: matched
  back_translation: |
    For all real p, q, with (I, Z) distributed as independent Ber(p) and Ber(q) weights and
    X = (p - I, (1-I) Z - (1-p) q, I Z - p q), E[X_i X_j] = V1_ij for the matrix printed in (3.4).
    (X is centred by the untagged step_mean.)
- alias: ex_3_6
  label: "Example 3.6"
  grade: weaker
  back_translation: |
    In Q: (52/1000 - 1/20)/(4/1000) = 1/2 and (9/100 - 1/20)/(8/100) = 1/2. Nothing about the
    limit laws (3.5) and (3.6) is stated.
- alias: cor_3_7
  label: "Corollary 3.7"
  grade: side result
  back_translation: |
    For p, q in (0,1) and any reals d2, d3, G1, G2, G3, the two-term expression printed as the
    limit in Corollary 3.7 equals
    (p (d2+G2) - (1-p)(d3+G3) - q G1)^2 / (p (1-p) q (1-q)). No convergence is stated.
- alias: ex_3_8_rates
  label: "Example 3.8"
  grade: weaker
  back_translation: |
    With q = .99/20, p0 = .99*.052 + .005, p1 = .99*.09 + .005, m0 = .99*.004 + .005, and
    m1 = .99*.08 + .005: (1/2)(p0-q)/m0 = 349/896, (1/2)(p1-q)/m1 = 223/842, and
    223/842 < 349/896.
- alias: ex_3_8_power
  label: "Example 3.8"
  grade: side result
  back_translation: |
    For q in (0,1), c >= 0, and any reals d2, d3, G1, G2, G3, let
    A = d2 + G2 - q G1 - (d2+d3+G2+G3)/2 and B = d3 + G3 + q G1 - (d2+d3+G2+G3)/2. Then
    [A^2 + B^2 > (1/2)(1-q) q c and -2 q G1 + d2 + G2 - d3 - G3 > 0] iff
    A > (1/2) sqrt((1-q) q c). No Gaussian law or probability appears.
```

## Proof sketches

```yaml
- label: "Section 2, covariance of mu_p"
  sketch: |
    For weights on a finite type and a real function `f`, `ex_mix` shows that the mean under
    `p mu1 + (1 - p) mu0` is linear in the weights. Applying it to `f` and `f^2` and expanding
    gives `mixVar_eq`: the mixture variance is `p Var1 + (1 - p) Var0 + p (1 - p) (m1 - m0)^2`,
    so the printed `C = p C1 + (1 - p) C0` omits the last term (the matrix statement follows by
    applying this to linear functions of `(xi, eta)`). The counterexample
    `mixVar_counterexample` takes two point masses on `Bool` with `p = 1/2`: both component
    variances are 0 and the mixture variance is 1/4. Those laws violate (A2), so
    `mixVar_counterexample_pos` repeats the check for two laws positive on `{0,1}^2`, where the
    mixture variance is 1/4 and the printed formula gives 3/16.
- label: "Example 2.1"
  sketch: |
    Only arithmetic is proved. The tree probabilities and rates are exact rational identities closed by `norm_num`
    (`alg0_tree_probs`, `alg1_tree_probs`, `ranking_rates`). For (A2),
    `not_forall_mu0_pos_and_mu1_pos` evaluates the hand-entered laws `mu0` and `mu1` at `(1,1)`,
    where both are 0.
- label: "Equation (3.1)"
  sketch: |
    `chiSq_eq` unfolds the four-term statistic, clears the denominators (all nonzero because the
    four margins are positive) with `field_simp`, and closes the polynomial identity with `ring`.
- label: "Theorem 3.1"
  sketch: |
    Not formalized: no convergence in distribution is stated, only the algebra after it. The
    Corollary 3.7 limit `chiInf` equals `W^2 / (p (1 - p) p_theta (1 - p_theta))` with
    `W = p (d2 + G2) - (1 - p) (d3 + G3) - p_theta G1` (`chiInf_eq`). `var_W` expands the
    quadratic form of `V1` at the coefficient vector of the Gaussian part of `W`, `mean_W`
    computes `p d2 - (1 - p) d3`, and `drift_eq` divides by the standard deviation. By hand, this
    gives a limit `(N + a)^2`, equal in law to the printed `(N - a)^2`, and `drift_zero` records that the
    numerator of `a` vanishes at `p0 = p1`.
- label: "Equation (3.2)"
  sketch: |
    `ranking_drift_eq` rewrites `sqrt (19/400)` as `sqrt 19 / 20` and then uses
    `sqrt 19 * sqrt 19 = 19` to identify the quotient with `-5 sqrt 19 / 21`.
- label: "Equation (3.4)"
  sketch: |
    One step after sell-out is modelled as a function of two independent Bernoulli variables, the
    version `I` and the purchase indicator `Z`. `V1_eq_stepCov` sums the product of two
    coordinates over the four outcomes and checks each of the nine entries against `V1`;
    `step_mean` shows the step is centred, so these second moments are covariances.
- label: "Example 3.6"
  sketch: |
    `drift_ratios_eq_half` is exact rational arithmetic: both ratios `(p_i - p_theta) / m_i^eta`
    reduce to 1/2. That the limit laws (3.5) and (3.6) then coincide is not stated.
- label: "Corollary 3.7"
  sketch: |
    Not formalized. Only the simplification of the displayed limit is proved (`chiInf_eq`). The first squared term
    equals `W^2` and the second equals `(-W)^2`, and the two denominators add to give
    `p (1 - p) p_theta (1 - p_theta)`. The continuous-mapping step from the joint limit theorem is
    not formalized.
- label: "Example 3.8"
  sketch: |
    Only two exact steps are proved. `picky_drift_ratios` checks the two ratios 349/896 and 223/842 by `norm_num`.
    `power_event_iff` sets `A` equal to the first squared term's argument; the second argument is
    `-A` and the sales-rate inequality is `2 A > 0`, so the joint event is
    `A > (1/2) sqrt ((1 - p_theta) p_theta q)`. It is a pointwise equivalence: the Gaussian law of
    `A`, which gives the power as one normal tail (about 0.00192), is not in Lean.
```

## Verification

- Lean: `scripts/lake-locked.sh build ExperimentLib.Papers.BohleMarynychMeiners.Paper` succeeds;
  `scripts/axcheck.sh BohleMarynychMeiners` passes for all 19 aliases (only `propext`,
  `Classical.choice` and `Quot.sound`, none flagged vacuous). No `sorry`. No label is a sequence
  statement, so none needs a witness.
- Mirror test, 64 tests pass: exact `Fraction` checks of the chi-squared algebra, `V₁`, the mixture
  counterexamples, the example numbers and the witnesses in finding 1; float checks of the normal
  probabilities; every printed entry of `V` against the step covariance; seeded simulations of the
  walk for Theorems 3.4 and 3.9 and (3.10); and the stuck walk of finding 3.
- Reviews, 2026-12-21, reports in `~/data/experiment-lib/logs/jrn-714/batch-1/`: a re-derivation from
  the LaTeX (`bohle-marynych-meiners-rederivation.md`), which found the boundary error, finding 3 and
  the false upstream claim; a blind back-translation (`bohle-marynych-meiners-backtranslation.md`);
  and statement grades (`BohleMarynychMeiners-stage2.md`). The corrections were rechecked against the
  LaTeX when they were applied.
