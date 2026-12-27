# Proof check: Athey, Eckles, and Imbens, "Exact P-values for Network Interference" (arXiv:1506.02084v1)

Source: arXiv version 1 (5 June 2015, the only version), LaTeX in
`~/data/experiment-lib/papers/1506.02084/src/paper.tex`.

Read from: LaTeX source

## Summary

The method is right, and all of it is proved in Lean: the strata partition the assignments
(Proposition 4.1), every null hypothesis is sharp for the focal units on a stratum, and the
conditional p-value is valid within each stratum and overall. Appendix A is also right that the test
of Bond et al. is not valid when the treatment has a direct effect: in its example the test rejects
too often. But the general statement about the direction of the error is false. The other errors are
in side formulas:

1. **Appendix A, the p-values of Bond et al. (moderate).** Said to be too small "in general". They
   can also be too large: with two pairs and own effects -2, 0, 0, and 1 the p-value is 1 at every
   assignment.
2. **Appendix A, the expected value of the Bond et al. statistic (moderate).** Said to be zero
   under no spillovers. In the paper's own example with N pairs it is -1/(2N - 1).
3. **Section 5.3.2, Remark 3, the endogenous model (minor).** Its score statistic is
   proportional to that of the exogenous model if no two focal units are neighbors. Otherwise the
   score has a second term, and the claim fails in general. Appendix B also needs every focal unit to have a neighbor.
4. **Section 5.1.2, the edge-level contrast for dyads (minor).** The factor N1/N0 in the second
   expression should be N1 N0/N_F^2, with N1 and N0 the numbers of focal units with a treated and
   with a control neighbor. The general statistic of Section 5.3.1 reduces to the dyad statistic
   only up to that factor.
5. **Appendix A, the rejection rate (minor).** P(|Z| > 1.96/sqrt(2)) is 0.166, not 0.157, which is
   P(|Z| > sqrt(2)).
6. **Appendix A, the expected number of pairs (minor).** E[M] is N(N - 1)/(2(2N - 1)), not
   N(N - 1)/(4N). The approximation N/4 is right.
7. **Appendix A, the joint limit (minor).** The variance of the second component is 8/16, not
   12/16, and the component must be centered at 1. The correlation and the conditional variance that
   follow use the right value.
8. **Sections 7 and 8, the level sets (minor).** They fix the own treatment, but Hypotheses 6 and 7
   as printed do not mention it, so the printed sets are smaller than the level sets of the printed
   hypotheses. The tests stay valid.
9. **Sections 6.1, 7, and 8, the score statistics (minor).** The printed covariances are not
   restricted to focal units, unlike that of Section 5.3.2.
10. **Section 9, the text (minor).** Two conclusions disagree with Table 1.

## Paper outline

Written on 2026-12-25, before any Lean. The paper numbers only its definitions, hypotheses, one
assumption, and one proposition; other claims are listed by section. Section 9 is the simulations.

```yaml
estimand: "none; the paper tests null hypotheses about Y(w) and controls the rejection rate"
settings:
  mechanism:
    random: "the assignment vector W only"
    fixed: "the potential outcome function, the network, and the attributes"
    law: "an arbitrary assignment mechanism p on a finite set of assignments"
    results: ["Definition 1", "Definition 2", "Section 3.1 (p-value)", "Section 3.1 (Monte Carlo p-value)", "Section 3.1 (two-sided p-value)", "Definition 3", "Section 3.1 (examples of level sets)", "Section 3.1 (partition for one unit)", "Hypothesis 1", "Hypothesis 2", "Section 3.2 (sharpness)", "Section 3.2 (no spillovers is not sharp)", "Hypothesis 3", "Hypothesis 4", "Section 3.2 (special cases)", "Hypothesis 5", "Hypothesis 6", "Hypothesis 7", "Section 3.4 (relation to Hypothesis 3)", "Hypothesis 8", "Proposition 4.1", "Section 4 (assignment mechanism)", "Section 4 (sharpness)", "Section 4 (validity)", "Definition 4", "Section 5.4.2 (independent sets)", "Section 5.4.3 (edge gain)", "Section 5.4.3 (regular graphs)", "Section 5.4.3 (dyads)", "Section 5.4.3 (relation to 2-nets)", "Section 5.5 (artificial experiment)", "Section 5.5 (clusters of focal units)", "Section 6 (restricted assignments)", "Section 6 (three units)", "Section 6.1 (edge-level contrast)", "Section 6.1 (score statistic)", "Section 6.2 (edge gain)", "Section 7 (level sets)", "Section 7 (edge-level contrast)", "Section 7 (score statistic)", "Section 8 (level sets)", "Section 8 (score statistic)", "Section 9"]
  complete:
    random: "the assignment vector W only"
    fixed: "the potential outcome function, the network, and the focal units"
    law: "complete randomization, M of N units treated"
    results: ["Assumption 5.1", "Section 5.1.1", "Section 5.1.2 (score)", "Section 5.1.2 (score statistic)", "Section 5.1.2 (edge-level contrast)", "Section 5.2", "Section 5.3.1 (Bond et al. statistic)", "Section 5.3.1 (reduction to dyads)", "Section 5.3.2, Remark 1", "Section 5.3.2, Remark 3", "Section 5.3.3", "Appendix B (derivative)", "Appendix B (score statistic)"]
  pairs:
    random: "the assignment of 2N units"
    fixed: "the pairs; Y_i(0) = 0, Y_i(1) = 1, no spillovers"
    law: "complete randomization, N of 2N units treated, with N tending to infinity for the limits"
    results: ["Appendix A (p-values too small)", "Appendix A (expected value)", "Appendix A (setting)", "Appendix A (expected number of pairs)", "Appendix A (joint limit)", "Appendix A (limit of the number of pairs)", "Appendix A (value and limit of the statistic)", "Appendix A (randomization distribution)", "Appendix A (rejection rate)", "Appendix A (simulation)"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    # paper.tex 222-222
    statement: |2
      A null hypothesis on treatment effects $H_0$  is a set of restrictions on the potential outcome function $\by:\mmw\mapsto \mmy^N$.
    inherits: []
    depends_on: []
    readings:
      - choice: "what a restriction is"
        reading: "a set of potential outcome functions; those the paper uses say Y_i is constant on given sets of assignments"
        evidence: "the hypotheses of Sections 3.2 to 3.4"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    # paper.tex 226-227
    statement: |2
      A null hypothesis on treatment effects $H_0$ is sharp for $(\mmw,\mmp)$  if, given the value of  $(\bww,\by(\bww))$ for a single  assignment $\bww\in\mmw$, under $H_0$ we can infer
       the value of $\by(\bww')$ for any other $\bww'\in\mmw$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Section 3.1 (p-value)"
    kind: "definition"
    source: "own"
    # paper.tex 229-230
    statement: |2
      The p-value for the statistic under the null hypothesis is then the probability that the realization of the test statistic is at least as extreme as the observed value:
      \[ \text{p-value}={\rm pr}\Bigl(|T(\by(\bw),\bw)|\geq |T(\by(\bw^\obs),\bw^\obs)|\Bigr).\]
    inherits: []
    depends_on: ["Definition 2"]
    readings: []
  - label: "Section 3.1 (Monte Carlo p-value)"
    kind: "result"
    source: "own"
    # paper.tex 232-234
    statement: |2
      approximate it arbitrarily accurately by taking $B$ independent draws $\bw_b$ from the distribution of the assignment, $p(\cdot)$, and calculating the proportion of these $B$ draws that would have led to value for the statistic larger than or equal to the observed value of the statistic:
      \[ \widehat{\text{p-value}}=\frac{1}{B}\sum_{b=1}^B\Bigl(|T(\bw_b,\by(\bw_b))|\geq |T(\bw^\obs,\by(\bw^\obs))|\Bigr),\]
      for some large value of $B$. This estimate is unbiased for the true p-value, and its variance is bounded by $1/(4B)$, which can be made arbitrarily small by choosing $B$ large enough.
    inherits: []
    depends_on: ["Section 3.1 (p-value)"]
    readings:
      - choice: "what is random"
        reading: "the B draws only, with the observed assignment held fixed"
        evidence: "the estimate is called unbiased for the p-value, which is a function of the observed assignment"
  - label: "Section 3.1 (two-sided p-value)"
    kind: "definition"
    source: "own"
    # paper.tex 236-240
    statement: |2
      In some cases the statistic does not have a symmetric distribution under the null, and we may look at twice the minimum of the tail probabilities,
      \[ \widehat{\text{p-value}}=%\]\[\hskip1cm
      2\times \min\Big\{{\rm pr}\Bigl(T(\by(\bw),\bw)\geq T(\by(\bw^\obs),\bw^\obs)\Bigr)
      ,\]
      \[\hskip3cm {\rm pr}\Bigl(T(\by(\bw),\bw)\leq T(\by(\bw^\obs),\bw^\obs)\Bigr)\Bigr\}
    inherits: []
    depends_on: ["Section 3.1 (p-value)"]
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    # paper.tex 245-246
    statement: |2
      Given a null hypothesis $H_0$, for each individual $i$  and for each treatment level $\bww$, define the level set $\mmv(i,\bww,H_0)$ as follows:
      \[ \mmv(i,\bww,H_0)=\{\bww'\in\mmw| Y_i(\bww')=Y_i(\bww)\ {\rm given\ } H_0\}.\]
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "equality given H_0"
        reading: "Y_i(w') = Y_i(w) for every potential outcome function that satisfies H_0"
        evidence: "the examples after the definition: without restrictions the level sets are singletons, which is false for a particular function with ties"
  - label: "Section 3.1 (examples of level sets)"
    kind: "result"
    source: "own"
    # paper.tex 253-253
    statement: |2
      For the sharp null hypothesis that there is no treatment effect whatsoever, $\mmv(i,\bww,H_0)$ is equal to $\mmw$ for all $i$ and all $\bww$. With non-sharp null hypotheses, however, the set $\mmv(i,\bww,H_0)$ may vary, both  by individual and by treatment.  For example, in the setting where $\mmw=\{0,1\}^N$, if the null hypothesis allows for a direct effect of an individual's own treatment, but not for any effects of other individuals' treatment status, the set $\mmv(i,\bww,H_0)$ equals $\{\bww'\in\mmw|\bww'_i=\bww_i\}$, so that for each individual there are two possible values for the set, depending on the individual's own treatment status. At the other extreme, if the null hypothesis does not impose any restrictions, then level sets consist of singletons: $\mmv(i,\bww,H_0)=\{\bww\}$.
    inherits: []
    depends_on: ["Definition 3", "Hypothesis 1", "Hypothesis 2"]
    readings: []
  - label: "Section 3.1 (partition for one unit)"
    kind: "result"
    source: "own"
    # paper.tex 256-256
    statement: |2
      It will play an important role later that in general for each unit $i$ these level sets define a partition of the assignment space $\mmw$ into $J$ level sets $\mmw_1,\ldots,\mmw_J$ such that for all $\bww\in\mmw$, $\mmv(i,\bww,H_0)\in\{\mmw_1,\ldots,\mmw_J\}$. If there are no restrictions at all, the elements of this partition consist of singletons, but in many interesting cases the number of elements of this partition is small. For example, for the null hypothesis that there are no spillovers, the partition contains two sets.
    inherits: []
    depends_on: ["Definition 3"]
    readings: []
  - label: "Hypothesis 1"
    kind: "definition"
    source: "own"
    # paper.tex 265-265
    statement: |2
      $Y_i(\bww)=Y_i(\bww')$ for all  $i$, and all pairs of assignments $\bww,\bww'\in\mmw$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Hypothesis 2"
    kind: "definition"
    source: "own"
    # paper.tex 271-272
    statement: |2
      $Y_i(\bww)=Y_i(\bww')$ for all $i$, and all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $\bww_i=\bww_i'$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Section 3.2 (sharpness)"
    kind: "result"
    source: "own"
    # paper.tex 267-267
    statement: |2
      This is a sharp null hypothesis in the original experiment, because for all $\bww'\in\mmw$ the potential outcomes $Y_i(\bww')$ can be inferred from the observed treatment and observed outcomes $(\bww,\by(\bww))$ under the null hypothesis.
    inherits: []
    depends_on: ["Definition 2", "Hypothesis 1"]
    readings: []
  - label: "Section 3.2 (no spillovers is not sharp)"
    kind: "result"
    source: "own"
    # paper.tex 274-274
    statement: |2
      It is not sharp, because it does not rule out that exposure to the treatment affects the outcome for the unit exposed.
    inherits: []
    depends_on: ["Definition 2", "Hypothesis 2"]
    readings: []
  - label: "Hypothesis 3"
    kind: "definition"
    source: "own"
    # paper.tex 280-283
    statement: |2
      \begin{hypothesis}\label{nohigher}{\sc (No Second and  Higher-Order Spillovers)}
       $Y_i(\bww)=Y_i(\bww')$ for
      all  $i$, and for all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $\bww_j=\bww'_j$ for all units $j$ such that $d(i,j)<2$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Hypothesis 4"
    kind: "definition"
    source: "own"
    # paper.tex 301-303
    statement: |2
      For  unit $i$, for $i=1,\ldots,N$, $Y_i(\bww)=Y_i(\bww')$ for
       all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $w_j=w'_j$ for all units $j$ such that $d(i,j)<k$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Section 3.2 (special cases)"
    kind: "result"
    source: "own"
    # paper.tex 306-307
    statement: |2
      The assumption of no effects  (Hypothesis \ref{kthorder} with $k=0$) is equivalent to Hypothesis \ref{noeffects}, and the assumption of no  first  and higher order peer effects   (Hypothesis \ref{kthorder} with $k=1$) is equivalent to Hypothesis \ref{nopeer},
      and the Hypothesis of no  second and higher order peer effects   (Assumption \ref{kthorder} with $k=2$) is equivalent to Hypothesis \ref{nohigher}.
    inherits: []
    depends_on: ["Hypothesis 1", "Hypothesis 2", "Hypothesis 3", "Hypothesis 4"]
    readings: []
  - label: "Hypothesis 5"
    kind: "definition"
    source: "own"
    # paper.tex 310-313
    statement: |2
      \begin{hypothesis}\label{nohigher}{\sc (No Direct Effects)}
       $Y_i(\bww)=Y_i(\bww')$ for
      all  $i$, and for all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $\bww_j=\bww'_j$ for all units $j$ such that $d(i,j)=1$.
    inherits: []
    depends_on: ["Definition 1"]
    readings: []
  - label: "Hypothesis 6"
    kind: "definition"
    source: "own"
    # paper.tex 330-333
    statement: |2
      \begin{hypothesis}\label{sparsehyp}
       $Y_i(\bww)=Y_i(\bww')$ for all $i$, and for
       all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $w_j=w'_j$ for all units $j$ such that $G_{1,ij}=1$.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "own treatment"
        reading: "the condition does not mention the own treatment, since G_ii = 0"
        evidence: "the convention in Section 2 that diagonal elements are zero"
  - label: "Hypothesis 7"
    kind: "definition"
    source: "own"
    # paper.tex 347-350
    statement: |2
      \begin{hypothesis}\label{noheterohyp}{\sc (No Peer Effect Heterogeneity)}
       $Y_i(\bww)=Y_i(\bww')$ for
      all  $i$, and for all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      $\sum_{j=1}^N \bww_j\cdot G_{ij}=\sum_{j=1}^N\bww'_j\cdot G_{ij}$.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "own treatment"
        reading: "the condition does not mention the own treatment, since G_ii = 0"
        evidence: "the convention in Section 2 that diagonal elements are zero"
  - label: "Section 3.4 (relation to Hypothesis 3)"
    kind: "result"
    source: "own"
    # paper.tex 353-353
    statement: |2
      This hypothesis implies no second and higher order peer effects, but it is stronger than that. It restricts the range of first order peer effects that is allowed.
    inherits: []
    depends_on: ["Hypothesis 3", "Hypothesis 7"]
    readings: []
  - label: "Hypothesis 8"
    kind: "definition"
    source: "own"
    # paper.tex 356-359
    statement: |2
      \begin{hypothesis}\label{thresholdhyp}{\sc (Threshold Peer Effects)}
       $Y_i(\bww)=Y_i(\bww')$ for
      all  $i$, and for all pairs of assignment vectors $\bww,\bww'\in\mmw$ such that
      ${\bf 1}\left\{\sum_{j=1}^N \bww_j\cdot G_{ij}>0\right\}={\bf 1}\left\{\sum_{j=1}^N\bww'_j\cdot G_{ij}>0\right\}$.
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "own treatment"
        reading: "the condition does not mention the own treatment, since G_ii = 0"
        evidence: "the convention in Section 2 that diagonal elements are zero"
  - label: "Proposition 4.1"
    kind: "result"
    source: "own"
    # paper.tex 386-388
    statement: |2
      \begin{proposition}{\sc (Partition of the Assignment Space)}
      $\mms$ is a partition of $\mmw$.
      \end{proposition}
    inherits: []
    depends_on: ["Definition 3"]
    readings: []
  - label: "Section 4 (assignment mechanism)"
    kind: "result"
    source: "own"
    # paper.tex 411-414
    statement: |2
      Now we can think of the original experiment $\cale$ as a stratified experiment where we first draw the stratum $S$, with $\pr(S=j)=\pr(\bw\in\mmw_j)$, followed by the second stage where we draw $\bw$  conditional on $S$, with
      \[p'(\bww)=\pr(\bw=\bww|S=j)=
      \left\{\begin{array}{ll}\frac{p(\bww)}{\sum_{\bww'\in\mmw_j} p(\bww')},\hskip0.5cm & {\rm  if }\ \pr(S=j)>0,\bww\in\mmw_S,\\
       0 & {\rm otherwise.}\end{array}\right.\]
    inherits: []
    depends_on: ["Proposition 4.1"]
    readings: []
  - label: "Section 4 (sharpness)"
    kind: "result"
    source: "own"
    # paper.tex 420-420
    statement: |2
      the set of assignments $\mmw$ and the focal population $\mmp_F$ are chosen so that the null hypothesis is sharp for this artificial experiment. Formally, for any pair $(\bww,\by_F(\bww))$ with $\bww\in\mmw_S$, we can infer the values of $\by_F(\bww')$ for any other value $\bww'\in \mmw_S$.
    inherits: []
    depends_on: ["Definition 2", "Proposition 4.1"]
    readings:
      - choice: "the set of assignments"
        reading: "the stratum W_S that contains the observed assignment"
        evidence: "the next sentence quantifies over W_S"
  - label: "Section 4 (validity)"
    kind: "result"
    source: "own"
    # paper.tex 423-425
    statement: |2
      A key insight is that a randomization-based analysis of the artificial experiment $\cale'$ is validated by the design of the original experiment $\cale$. Let us consider the two modifications--changing the population and using a conditional assignment mechanism--in turn and justify this claim. Choosing a subpopulation of units based on fixed attributes or pretreatment variables  such that the test statistic varies only with outcomes for these units does cannot invalidate the p-value because it is valid for any statistic.
      Second, consider the change in the assignment mechanism. We can think of the original assignment mechanism, corresponding to the distribution $p(\cdot)$, as a two-stage procedure: first we choose $S$, and then the actual assignment is determined either by drawing according to $p'(\cdot)$ where  $p'(\bww)={\rm pr}(\bw=\bww|\bw\in\mmw_S)$.
      Thus the artificial experiment conditions on the value of $S$ and only exploits the second stage randomization. In general this may discard information, but it does not affect the validity.
    inherits: []
    depends_on: ["Section 4 (assignment mechanism)", "Section 4 (sharpness)", "Section 3.1 (p-value)"]
    readings:
      - choice: "validity"
        reading: "under the null the probability, over the original assignment, that the p-value is at most alpha is at most alpha, within each stratum and overall"
        evidence: "the paper's use of exact p-values and the rejection rates in Section 9"
  - label: "Assumption 5.1"
    kind: "assumption"
    source: "own"
    # paper.tex 433-434
    statement: |2
      \[ {\rm pr}(\bw=\bww)=1\biggl/\left(\begin{array}{c}N \\ M\end{array}\right),\]
      for all $\bww \in \{0,1\}^N$ such that $\sum_{i=1}^N \bww_i=M$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 5.1.1"
    kind: "result"
    source: "own"
    # paper.tex 452-460
    statement: |2
      For individual $i$, $\mmv(i,\bww,H_0)=\{\bww'\in\mmw|\bww_i=\bww'_i\}$.
      Hence
      \[ \mmw_S=\cap_{i\in\mmp_F} \mmv(i,\bw,H_0)=
      \{\bww\in\mmw|\bww_i=W_i\ {\rm for\ all}\ i\in\mmp_F\},\]
      allowing only the treatments for the non--focal, or auxiliary units, to vary.
      Let $M_F=\sum_{i:F_i=1} W_i$ be the number of treated focal individuals, and $M-M_F$ the number of treated auxiliary individuals. Then, because there are $N/2$ auxiliary individuals, the distribution of assignments $p'(\cdot)$ in the artificial experiment satisfies
      \[ p'(\bww)=
      {\rm pr}(\bw={\bww}|S)=1\biggl/\left(\begin{array}{c}N/2 \\ M-M_F\end{array}\right),\]
       for $\bww\in\mmw_S$, and zero otherwise.
    inherits: ["Assumption 5.1"]
    depends_on: ["Hypothesis 2"]
    readings: []
  - label: "Section 5.1.2 (score)"
    kind: "result"
    source: "own"
    # paper.tex 477-485
    statement: |2
      In this parametric model the likelihood function for the focal units
      is
      \[{\cal L}(\sigma^2,\alpha,\tau_\direct,\tau_\spill)
      =\prod_{i:F_i=1} \frac{1}{\sqrt{2\pi\sigma^2}}\exp\left(-\frac{1}{2\sigma^2}
      \left(Y^\obs_i-\alpha-W_i\cdot\tau_\direct-W_{\ell(i)}\cdot \tau_\spill\right)^2\right),\]
      where $\sigma^2$ is the variance of $\varepsilon_i$.
      The sum of the scores, that is, the  sum over the focal units of the derivative of the logarithm of the density under this model with respect to $\tau_\spill$, evaluated at $\tau_\spill=0$, is equal to
      \[ {\cal S}=\frac{1}{\sigma^2}\sum_{i=1}^N W_{\ell(i)} \cdot \Bigl(
      Y^\obs_i- \alpha-\tau_{\direct}\cdot W_i\Bigr).\]
    inherits: []
    depends_on: []
    readings:
      - choice: "the index set of the sum"
        reading: "focal units only"
        evidence: "the sentence before the display says the sum is over the focal units"
  - label: "Section 5.1.2 (score statistic)"
    kind: "definition"
    source: "own"
    # paper.tex 486-496
    statement: |2
      The statistic we focus on is this sum with $\alpha$ and $\tau_\direct$ replaced by estimates based on the outcomes for only the focal units. These estimates are
      \[ \hat\alpha=\oy^\obs_{F,0},\hskip1cm
      \hat\tau_\direct=\oy^\obs_{F,1}-\oy^\obs_{F,0},\]
      where, for $w=0,1$, $\oy^\obs_{F,w}$ is the average outcome for focal units with $W_i=w$ and $N_{F,w}$ is the number of focal units with $W_i=w$.
      This leads to the statistic, after normalizing by the number of focal units,
      \begin{equation}\label{dyad1} T_{\text{score}}^{\text{dyad}}=\frac{1}{N_F}\sum_{i:F_i=1}  \Bigl(
      Y^\obs_i-\oy^\obs_{F,0}-W_i\cdot\left(\oy^\obs_{F,1}-\oy^\obs_{F,0}\right)
      \Bigr)
      \cdot W_{\ell(i)}
      .\end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 5.1.2 (edge-level contrast)"
    kind: "result"
    source: "own"
    # paper.tex 504-509
    statement: |2
      Then the Lagrange multiplier approach leads to the statistic
      \begin{equation}\label{dyad2} T_{\text{elc}}^{\text{dyad}}=\frac{1}{N_F}\sum_{i:F_i=1} W_{\ell(i)}\cdot \Bigl(
      Y^\obs_i-\oy^\obs_F
      \Bigr)=\frac{N_{F,(1)}}{N_{F,(0)}}\cdot\Bigl(\oy^\obs_{F,(1)}-\oy^\obs_{F,(0)}\Bigr),\end{equation}
      where
      for $w=0,1$, $\oy^\obs_{F,(w)}$ is the average outcome for focal units with neighbors whose treatment status is $W_{\ell(i)}=w$ and $N_{F,(w)}$ is the number of focal individuals whose neighbor has treatment status $w$.
    inherits: []
    depends_on: ["Section 5.1.2 (score)"]
    readings: []
  - label: "Section 5.2"
    kind: "result"
    source: "own"
    # paper.tex 521-522
    statement: |2
      The restricted set of assignments  fixes the assignments for the focal individuals:
      $ \mmw_S=\{\bww\in\mmw|\bww_F=\bw^\obs_F\},$ allowing only the treatments for the non-focal or auxiliary units to vary.
    inherits: ["Assumption 5.1"]
    depends_on: ["Hypothesis 2"]
    readings: []
  - label: "Section 5.3.1 (Bond et al. statistic)"
    kind: "result"
    source: "own"
    # paper.tex 535-540
    statement: |2
      \[ T_{\rm B}(\bw,\by^\obs,\ba)=\frac{\sum_{i,j\neq i} G_{ij}\cdot W_j\cdot Y_i^\obs}
      {\sum_{i,j\neq i} G_{ij}\cdot W_j}
      -\frac{\sum_{i,j\neq i} G_{ij}\cdot (1-W_j)\cdot Y_i^\obs}
      {\sum_{i,j\neq i} G_{ij}\cdot (1-W_j)}.\]
      We cannot infer the randomization distribution of this statistic if we only impose the null hypothesis of no spillovers  but allow for direct effects of the treatment (which is the null hypothesis of interest). Bond et al. report p-values based on the additional assumption that there are no own effects of the treatment.
      Without this additional assumption the p-values reported based on this statistic are therefore not generally valid.
    inherits: []
    depends_on: ["Hypothesis 2"]
    readings: []
  - label: "Section 5.3.1 (reduction to dyads)"
    kind: "result"
    source: "own"
    # paper.tex 543-549
    statement: |2
      \begin{equation}\label{mbf} T_{\elc}(\bw,\by^\obs_F,\ba)\end{equation}
      \[\hskip1cm=\frac{\sum_{i,j\neq i} F_i\cdot G_{ij}\cdot (1-F_j)\cdot W_j\cdot Y^\obs_i}
      {\sum_{i,j\neq i} F_i\cdot G_{ij}\cdot (1-F_j)\cdot W_j}
      -\frac{\sum_{i,j\neq i} F_i\cdot G_{ij}\cdot (1-F_j)\cdot (1-W_j)\cdot Y^\obs_i}
      {\sum_{i,j\neq i} F_i\cdot G_{ij}\cdot (1-F_j)\cdot (1-W_j)}.\]
      We refer to this as the edge-level-contrast statistic.
      In the case where the network consists of dyads, it reduces to our second test statistic for the case of dyads, $T^{\rm dyad}_{\text{elc}}$ in (\ref{dyad2}).
    inherits: []
    depends_on: ["Section 5.1.2 (edge-level contrast)"]
    readings: []
  - label: "Section 5.3.2, Remark 1"
    kind: "result"
    source: "own"
    # paper.tex 584-584
    statement: |2
      If the network consists of dyads, with one unit in each dyad designated focal and the other auxiliary, then this statistic is identical to the statistic $T^{\rm dyad}_{\text{score}}$ in (\ref{dyad1}).
    inherits: []
    depends_on: ["Section 5.1.2 (score statistic)"]
    readings: []
  - label: "Section 5.3.2, Remark 3"
    kind: "result"
    source: "own"
    # paper.tex 596-597
    statement: |2
      Although this endogenous peer effects model implies that spillover effects propagate throughout one's network, the score statistic for this model is identical to that in (\ref{lim}), because close to the null of no spillover effects the effects are dominated by those of direct neighbors.
      Details for this calculation are presented in Appendix B.
    inherits: []
    depends_on: ["Appendix B (derivative)", "Appendix B (score statistic)"]
    readings: []
  - label: "Section 5.3.3"
    kind: "definition"
    source: "own"
    # paper.tex 603-607
    statement: |2
      This statistic is the correlation between this indicator and the outcome, both for focal units:
      \[ T_{\rm htn}=\frac{1}{S_{Y^\obs_F}\cdot S_{\rm TA}}\frac{1}{N_F}\sum_{i\in \mmp_F}
      \left(Y^\obs_i-\overline{Y}_F^\obs\right)
      \cdot {\bf 1}_{\sum_{j} G_{ij}\cdot W_j\cdot (1-F_j)>0},\]
      where $S_{Y^\obs_F}$ and $S_{\rm TA}$ are the sample standard deviation of the outcome for focal units and the standard deviation for the indicator, for focal units, of having at least one treated auxiliary neighbor.
    inherits: []
    depends_on: []
    readings:
      - choice: "the sample standard deviations"
        reading: "divisor N_F, as in the covariance"
        evidence: "the statistic is called a correlation"
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    # paper.tex 629-630
    statement: |2
      An $\varepsilon$-net is a set of vertices $\mms \subseteq \mmp$ such that: (a) the vertices are mutually at distance at least $\varepsilon$ from each other, $d(i, j) \geq \varepsilon$ for all $i, j \in \mms$; and (b) the union of all of their $\varepsilon$-balls covers all vertices,
      $\mmp \subseteq \cup_{i \in \mms} B_\varepsilon(s)$.
    inherits: []
    depends_on: []
    readings:
      - choice: "the pairs in (a)"
        reading: "distinct units, since d(i, i) = 0"
        evidence: "no nonempty set satisfies (a) with i = j"
      - choice: "the index of the balls"
        reading: "the union is over i in S of B_eps(i)"
        evidence: "B_eps is defined with the index i just before"
  - label: "Section 5.4.2 (independent sets)"
    kind: "result"
    source: "own"
    # paper.tex 626-626
    statement: |2
      A 2-net is also called an \emph{independent set} and the greedy algorithm we give here constructs a maximal independent set.
    inherits: []
    depends_on: ["Definition 4"]
    readings:
      - choice: "the claim"
        reading: "the vertices of a 2-net are pairwise non-adjacent; the greedy algorithm returns a maximal set of this kind, which is a 2-net"
        evidence: "an independent set need not cover, so the first clause is read as one implication"
  - label: "Section 5.4.3 (edge gain)"
    kind: "result"
    source: "own"
    # paper.tex 656-657
    statement: |2
      For  auxiliary individual $i$ consider adding them to the focal subpopulation. That would change $N(\bff,\ba)$ by the number of the auxiliary neighbors of $i$  minus  the number of  focal neighbors of $i$:
      \[ \Delta_{N,i}=K_{A,i}- K_{F,i}.\]
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 5.4.3 (regular graphs)"
    kind: "result"
    source: "own"
    # paper.tex 660-660
    statement: |2
      In regular graphs (i.e., where all units have the same number of neighbors) this change does not matter
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 5.4.3 (dyads)"
    kind: "result"
    source: "own"
    # paper.tex 662-662
    statement: |2
      In settings where the network consists of dyads, both the $\varepsilon$-net approach and maximizing the number of edge comparisons leads to the same result: in each dyad one randomly selected vertex will be the focal unit and the other vertex in the dyad will be the auxiliary unit.
    inherits: []
    depends_on: ["Definition 4", "Section 5.4.3 (edge gain)"]
    readings: []
  - label: "Section 5.4.3 (relation to 2-nets)"
    kind: "result"
    source: "own"
    # paper.tex 664-664
    statement: |2
      With the modified, fractional criterion $\delta_{N,i}$, this method first selects a 2-net as the focal units and then continues to add focal units.
    inherits: []
    depends_on: ["Definition 4", "Section 5.4.3 (edge gain)"]
    readings:
      - choice: "units without neighbors"
        reading: "excluded: the criterion divides by the number of neighbors"
        evidence: "the displayed ratio is 0/0 for them"
  - label: "Section 5.5 (artificial experiment)"
    kind: "result"
    source: "own"
    # paper.tex 678-683
    statement: |2
      The restricted set of assignments is, as in the general case, the intersection of these  sets over all focal individuals:
      \[ \mmw_S=\prod_{i\in\mmp_F} \mmv(i,\bw,H_0).\]
      The  distribution of the assignments in the artificial experiment is, as before, the conditional probability given that $\bw\in\mmw_R$:
      \[ p'(\bww)=\frac{p(\bww)}{\sum_{\bww'\in\mmw_S} p(\bww')},\]
      for $\bww\in\mmw_S$, and zero elsewhere.
      The artificial experiment is now characterized by the triple $(\mmw_S,\mmp_F,p'(\cdot))$.
    inherits: []
    depends_on: ["Section 4 (validity)"]
    readings:
      - choice: "the product sign"
        reading: "an intersection"
        evidence: "the sentence before the display says intersection"
  - label: "Section 5.5 (clusters of focal units)"
    kind: "result"
    source: "own"
    # paper.tex 690-690
    statement: |2
      Because treatments for units in the same clusters as  focal units do not vary in $\mmw_S$ because of the cluster randomization
    inherits: []
    depends_on: ["Section 5.5 (artificial experiment)"]
    readings: []
  - label: "Section 6 (restricted assignments)"
    kind: "result"
    source: "own"
    # paper.tex 707-717
    statement: |2
      Given this null hypothesis, for individual $i$, the level set $\mmv(i,\bww,H_0)$ now consists of the set of assignments $\bww'$ such that the assignments are the same for $i$ and for all $i$'s neighbors
      \[ \mmv(i,\bww,H_0)=\{\bww'\in\mmw|\bww'_i=\bww_i\wedge \left(\bww'_j=\bww_j{\rm \ for\ all}\ j \ {\rm s.t.}\ G_{ij}=1\right)\}.\]
      Then, as before, the restricted set of assignments is the intersection over all focal units of these sets:
      \[ \mmw_S=\cap_{i\in\mmp_F} \mmv(i,\bw,H_0).\]
      We can conceptualize this set in terms of a partition of the population into three subpopulations. Given the subpopulation of focal units $\mmp_F$, define the set of buffer units $\mmp_B$ who are not focal, but who have one or more neighbors who are focal:
      \[ \mmp_B=\left\{i\in\mmp\left| F_i=0\wedge \left(\sum_{j=1}^N G_{ij}\cdot F_j>0\right)\right.\right\},\]
      and the set of auxiliary units $\mmp_A$ who are not focal, nor do they have neighbors who are focal:
      \[ \mmp_A=\left\{i\in\mmp\left| F_i=0\wedge \left(\sum_{j=1}^N G_{ij}\cdot F_j=0\right)\right.\right\}.\]
      Then the restricted set of assignments keeps fixed the assignment for units who are not auxiliary, that is, for focal and buffer units:
      \[ \mmw_S=\{\bww\in\mmw|\bww_i=\bw_i{\rm \ if\ } i\in\mmp_F\cup\mmp_B\}.\]
    inherits: []
    depends_on: ["Hypothesis 3"]
    readings: []
  - label: "Section 6 (three units)"
    kind: "result"
    source: "own"
    # paper.tex 720-734
    statement: |2
      To visualize this consider a very simple example with a population with three units, with the only edge between individuals 1 and 2, corresponding to the following adjacency matrix:
      \[ \ba=\left(\begin{array}{ccc}
      0 & 1 & 0 \\
      1 & 0 & 0\\
      0 & 0 & 0\\
      \end{array}
      \right).\]
      Suppose we choose unit 1 to be the focal unit, $\mmp_F=\{1\}$. Then
       the set of neighbors of focal units, or the set of buffer units
       is $\mmp_B=\{2\}$ and  the set of auxiliary units is $\mmp_F=\{3\}$.
      Suppose the actual assignment is $\bw=(0,0,0)$.
      Then
      \[ \mmw_S=\mmw(1,\bw,H_0)=\{(0,0,0),(0,0,1)\},\]
      allowing only the assignments for the auxiliary unit to vary.
    inherits: []
    depends_on: ["Section 6 (restricted assignments)"]
    readings:
      - choice: "the second set called P_F"
        reading: "the set of auxiliary units P_A = {3}"
        evidence: "the words before the display"
  - label: "Section 6.1 (edge-level contrast)"
    kind: "definition"
    source: "own"
    # paper.tex 755-758
    statement: |2
      \begin{equation}\label{mbf2} T_{\rm elc}^{\rm HO}=\frac{\sum_{i,j\neq i} F_i\cdot H_{ij}\cdot A_j\cdot W_j\cdot Y^\obs_i}
      {\sum_{i,j\neq i} F_i\cdot  H_{ij}\cdot A_j\cdot W_j}
      -\frac{\sum_{i,j\neq i} F_i\cdot H_{ij}\cdot A_j\cdot (1- W_j)\cdot Y_i^\obs}
      {\sum_{i,j\neq i} F_i\cdot H_{ij}\cdot A_j\cdot (1-W_j)}.\end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 6.1 (score statistic)"
    kind: "definition"
    source: "own"
    # paper.tex 786-795
    statement: |2
      The score statistic for the second-order spillover effect $\tau_{\rm second}$ is then proportional to the covariance between the estimated residual from this regression and the fraction of second-order neighbors who are treated:
      \begin{equation}\label{corr_high} T_{\rm score}^{\rm high}=
      {\rm Cov}\left(\left.
      Y^\obs_i-\hat\alpha-\hat\tau_\direct\cdot W_i-\hat\tau_\spill
      \cdot\sum_{j=1}^N W_j\cdot \overline{G}_{ij}%\frac{\sum_{j=1}^N W_j\cdot G_{ij}}{\sum_{j=1}^N G_{ij}}
      ,
      \sum_{j=1}^N W_j\cdot \overline{H}_{ij}%\frac{\sum_{j=1}^N W_j\cdot H_{ij}}{\sum_{j=1}^N H_{ij}}
      \right| \sum_{j=1}^N H_{ij}>0
      \right)
      .\end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "the units in the covariance"
        reading: "focal units only, F_i = 1, which the display omits"
        evidence: "the display for no spillovers has F_i = 1; outcomes of other units are not determined under the null"
  - label: "Section 6.2 (edge gain)"
    kind: "result"
    source: "own"
    # paper.tex 807-829
    statement: |2
      Consider adding a currently non-focal (buffer or auxiliary) individual $i$ to the focal subpopulation, changing the focal subpopulation to $\tilde \mmp_F$ and the auxiliary subpopulation to $\tilde\mmp_A$. Then $\tilde F_j=F_j$ if $j\neq i$, and $\tilde F_i=1$, $F_i=0$.
      In addition, $\tilde A_i=0$, and $\tilde A_j=A_j\cdot (1-G_{ij})$ for $j\neq i$: neighbors of $i$ are removed from the set of auxiliary units.
      The number of new edges used in the edge-level-contrast statistic as a result of the change is the number of auxiliaray units that are neighbors of neighbors of $i$:
      \[ \sum_{j=1}^N \tilde A_j\cdot H_{ij}=\sum_{j=1}^N  A_j\cdot(1-G_{ij})\cdot H_{ij}=\sum_{j=1}^N A_j\cdot H_{ij}.
      \]
      The number of old edges no longer used in the statistic after adding unit $i$ to the focal subpopulation is determined by the set of individuals who used to be auxiliary
      but become buffer units as a result of being neighbors of $i$. This leads to number of edges being dropped equal to
      \[ \sum_{k=1}^N\sum_{j=1}^N  F_k\cdot (A_j-\tilde A_j)\cdot H_{kj}
      +\sum_{k=1}^N F_k\cdot A_i\cdot H_{ki}\]
      \[\hskip1cm
      =\sum_{k=1}^N\sum_{j=1}^N  F_k\cdot  A_j\cdot G_{ij}\cdot H_{kj}
      +\sum_{k=1}^N F_k\cdot A_i\cdot H_{ki}
      \]
      Thus, the addition of unit $i$ to the focal subpopulation
      would increase the number of comparisons by
      \[ \Delta_{N,i}=\sum_{j=1}^N A_j\cdot H_{ij}
      -\sum_{k=1}^N\sum_{j=1}^N  F_k\cdot  A_j\cdot G_{ij}\cdot H_{kj}
      -\sum_{k=1}^N F_k\cdot A_i\cdot H_{ki}
      \]
      \[ \hskip1cm=\sum_{j=1}^N (A_j-A_i\cdot F_j)\cdot H_{ij}
      -\sum_{k=1}^N\sum_{j=1}^N  F_k\cdot  A_j\cdot G_{ij}\cdot H_{kj}
      .
      \]
    inherits: []
    depends_on: ["Section 6 (restricted assignments)"]
    readings: []
  - label: "Section 7 (level sets)"
    kind: "result"
    source: "own"
    # paper.tex 850-853
    statement: |2
      Given a set of focal units, the buffer subpopulation is now the subpopulation of units that are not focal, but that are neighbors with focal units under network $\ba_1$. The set of auxiliary units is the set of non-focal and non-buffer units.
      \[ \mmv(i,\bww,H_0)=\{\bww'\in\mmw|\bww'_i=\bww_i\wedge \left(\bww'_j=\bww_j{\rm \ for\ all}\ j \ {\rm s.t.}\ G_{ij}=1\right)\}.\]
      Then, as before, the restricted set of assignments is the intersection over all focal units of these sets:
      \[ \mmw_S=\cap_{i\in\mmp_F} \mmv(i,\bw,H_0).\]
    inherits: []
    depends_on: ["Hypothesis 6", "Definition 3"]
    readings:
      - choice: "the network in the display"
        reading: "G_ij stands for G_1,ij"
        evidence: "the sentence before defines buffers by the first network"
  - label: "Section 7 (edge-level contrast)"
    kind: "definition"
    source: "own"
    # paper.tex 858-861
    statement: |2
      \begin{equation}\label{mbf3} T_{\rm elc}^{\rm CN}=\frac{\sum_{i,j} F_i\cdot G_{2,ij}\cdot A_j\cdot W_j\cdot Y^\obs_i}
      {\sum_{i,j} F_i\cdot  G_{2,ij}\cdot A_j\cdot W_j}
      -\frac{\sum_{i,j} F_i\cdot G_{2,ij}\cdot A_j\cdot (1- W_j)\cdot Y_i^\obs}
      {\sum_{i,j} F_i\cdot G_{2,ij}\cdot A_j\cdot (1-W_j)}.\end{equation}
    inherits: []
    depends_on: []
    readings: []
  - label: "Section 7 (score statistic)"
    kind: "definition"
    source: "own"
    # paper.tex 863-870
    statement: |2
      \begin{equation}\label{corr_competing} T_{\rm score}^{\rm CN}=
      {\rm Cov}\left(\left.
      Y^\obs_i-\hat\alpha-\hat\tau_\direct\cdot W_i-\hat\tau_\spill
      \cdot\frac{\sum_{j=1}^N W_j\cdot G_{1,ij}}{\sum_{j=1}^N G_{1,ij}},
      \frac{\sum_{j=1}^N W_j\cdot G_{2,ij}}{\sum_{j=1}^N G_{2,ij}}
      \right| \sum_{j=1}^N G_{2,ij}>0
      \right)
      .\end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "the units in the covariance"
        reading: "focal units only, F_i = 1, which the display omits"
        evidence: "the display for no spillovers has F_i = 1; outcomes of other units are not determined under the null"
  - label: "Section 8 (level sets)"
    kind: "result"
    source: "own"
    # paper.tex 882-883
    statement: |2
      Given a focal subpopulation, the level set is
      \[ \mmv(i,\bww,H_0)=\left\{\bww'\in\mmw\left|\bww'_i=\bww_i\wedge \left(\sum_{j=1}^N\bww'_j\cdot G_{ij}=\sum_{j=1}^N\bww_j\cdot  G_{ij}\right)\right.\right\}.\]
    inherits: []
    depends_on: ["Hypothesis 7", "Definition 3"]
    readings: []
  - label: "Section 8 (score statistic)"
    kind: "definition"
    source: "own"
    # paper.tex 890-896
    statement: |2
      \begin{equation}\label{wat}{\rm Cov}\left(\left.
      Y^\obs_i-\hat\alpha-\hat\tau_\direct\cdot W_i-\hat\tau_\spill
      \cdot\frac{\sum_{j=1}^N W_j\cdot G_{ij}}{\sum_{j=1}^N G_{ij}},
      \frac{\sum_{j=1}^N W_j\cdot K_j\cdot G_{ij}}{\sum_{j=1}^N K_j\cdot G_{ij}}
      \right| \sum_{j=1}^N K_j\cdot G_{ij}>0
      \right)
      .\end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "the units in the covariance"
        reading: "focal units only, F_i = 1, which the display omits"
        evidence: "the display for no spillovers has F_i = 1; outcomes of other units are not determined under the null"
  - label: "Appendix A (p-values too small)"
    kind: "result"
    source: "own"
    # paper.tex 1020-1020
    statement: |2
      In general, because their calculations ignore one source of variation in the distribution of the statistic, the p-values will be too small, leading to rejections of 0.05-level tests at rates as high as 0.20.
    inherits: []
    depends_on: []
    readings:
      - choice: "in general"
        reading: "for any potential outcomes without spillovers in the example of pairs"
        evidence: "the sentence precedes the example"
  - label: "Appendix A (expected value)"
    kind: "result"
    source: "own"
    # paper.tex 1011-1011
    statement: |2
      Under Hypothesis \ref{nopeer} the expected value of this statistic is zero, which makes it promising for testing this hypothesis.
    inherits: []
    depends_on: ["Section 5.3.1 (Bond et al. statistic)"]
    readings: []
  - label: "Appendix A (setting)"
    kind: "definition"
    source: "own"
    # paper.tex 1022-1026
    statement: |2
      The population consists of $2\cdot N$ units, partitioned into $N$ pairs. Out of these $2\cdot N$ units $N$ units are  randomly selected to be exposed to the active treatment. We maintain the assumption that there are no spillovers. The potential outcomes are
      \[Y_i(0)=0, \hskip1cm {\rm and}\  \
      Y_i(1)=1, \]
      so that the direct treatment effect is equal to 1.
      The $N$ pairs can be partitioned into three sets: $M_{00}$ pairs with both units exposed to the control treatment, $M_{01}$ pairs with exactly one unit exposed to the control treatment and one unit exposed to the active treatment, and $M_{11}$ pairs with both units exposed to the active treatment. The number of each of these sets, $M_{00}$, $M_{01}$, and $M_{11}$ are random, but, because the total number of pairs is fixed at $N$, it follows that  $M_{00}+M_{01}+M_{11}=N$, and because exactly $N$ units are exposed to the active treatment, it must be the case that $M_{00}=M_{11}$. Hence we can rewrite these numbers in terms of a scalar random integer: define $M=M_{11}$, so that $M_{00}=M$, and $M_{01}=N-2\cdot M$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Appendix A (expected number of pairs)"
    kind: "result"
    source: "own"
    # paper.tex 1027-1027
    statement: |2
      The expected value of $M$ is $N\cdot (1/2)\cdot((N-1)/(2\cdot N))\approx N/4$.
    inherits: []
    depends_on: ["Appendix A (setting)"]
    readings: []
  - label: "Appendix A (joint limit)"
    kind: "result"
    source: "own"
    # paper.tex 1031-1061
    statement: |2
      based on independent random assignment to the treatment for each unit. This leads to
      \[ \left(\begin{array}{c}
      \sqrt N\cdot (M_{00}/N-1/4)\\
      \sqrt N\cdot (M_{01}/N-1/2)\\
      \sqrt N\cdot (M_{11}/N-1/4)\end{array}\right)\stackrel{d}{\longrightarrow} {\cal N}
      \left(\left(\begin{array}{c}
      0\\
      0\\
      0\end{array}\right)
      ,\frac{1}{16}\cdot \left(\begin{array}{ccc}
      3 & -2& -1\\
      &4 & -2\\
      & & 3\end{array}\right)
      \right).
      \]
      This implies that
      \[ \left(\begin{array}{c}
      \sqrt N\cdot (M_{11}/N-1/4)\\
      \sqrt N\cdot (2\cdot M_{11}/N+M_{01}/N)\\
      \end{array}\right)\stackrel{d}{\longrightarrow} {\cal N}
      \left(\left(\begin{array}{c}
      0\\
      0
      \end{array}\right)
      ,\frac{1}{16}\cdot \left(\begin{array}{cc}
      3 & 4\\
       & 12\end{array}\right)
      \right).
      \]
      Now define $M=M_{11}$ and condition on $M_{01}/N+2\cdot M_{11}/N=0$. Because the correlation between $\sqrt N\cdot (M_{11}/N-1/4)$ and $\sqrt{N}\cdot (M_{01}/N+2\cdot M_{11}/N$ is $\rho=4/sqrt{24}$, the conditional variance of
      $\sqrt N\cdot (M_{11}/N-1/4)$ given $\sqrt{N}\cdot (M_{01}/N+2\cdot M_{11}/N=0$ is $(3/16)\cdot (1-\rho^2)=1/16$
    inherits: []
    depends_on: ["Appendix A (setting)"]
    readings: []
  - label: "Appendix A (limit of the number of pairs)"
    kind: "result"
    source: "own"
    # paper.tex 1063-1064
    statement: |2
      \[ \sqrt N\cdot \left(\frac{M}{N}-\frac{1}{4}\right)\stackrel{d}{\longrightarrow}
      {\cal N}\left(0,\frac{1}{16}\right).
    inherits: []
    depends_on: ["Appendix A (setting)"]
    readings: []
  - label: "Appendix A (value and limit of the statistic)"
    kind: "result"
    source: "own"
    # paper.tex 1068-1076
    statement: |2
      There are $2\cdot N$ edges. Out of these $N$ have treated alters and $N$ have control alters. For the $N$ edges with treated alters $2\cdot M_{11}=2\cdot M$ have treated egos, and so have realized outcome equal to $Y_i(1)=1$, and $M_{01}=N-2\cdot M$ have control egos, and so have realized outcomes equal to $Y_i(0)=0$. The average realized outcome for egos with treated alters is therefore $2\cdot M/N$.
      Similarly, for the $N$ edges with control alters, there are $2\cdot M_{00}=2\cdot M$  edges with control egos and realized outcomes $Y_i(0)=0$, and $M_{01}=N-2\cdot M$ edges with treated egos and thus $Y_i(1)=1$, leading to an average realized outcome equal to $1-2\cdot M/N$. Hence the value of the statistic is
      \[ T_{\bondfowler}=2\cdot \frac{M}{N}-\left(1-2\cdot\frac{M}{N}\right)=4\cdot\left(\frac{M}{N}-\frac{1}{4}\right).\]
      The actual distribution of the normalized statistic, under random assignment, is
      \[ \sqrt{N}\cdot T_{\bondfowler}
      =\sqrt{N}\cdot \left(\frac{4\cdot M}{N}-1\right)
      \stackrel{d}{\longrightarrow}
       {\cal N}\left(0,1\right)
      .\]
    inherits: []
    depends_on: ["Appendix A (setting)", "Appendix A (limit of the number of pairs)"]
    readings: []
  - label: "Appendix A (randomization distribution)"
    kind: "result"
    source: "own"
    # paper.tex 1079-1106
    statement: |2
      Under this randomization distribution, there are always $N$ egos with treated alters, and $N$ egos with control alters. Out of the $2\cdot N$ units there are $N$ with realized outcome equal to 1 and $N$ with realized outcome equal to 0, so that the total average outcome is exactly $1/2$. Hence, if the average of the outcome for the egos with treated alters is equal to $\overline{Y}_{\rm t}$, the average of the outcome for egos with control alters is equal to $\overline{Y}_{\rm c}=1-\overline{Y}_{\rm t}$. Therefore the difference in the average outcome for egos with treated alters and the average outcome for egos with control alters is equal to $2\cdot\overline{Y}_{\rm t}-1$.
      To infer the randomization distribution used by Bond et al, we need to infer the distribution of $\overline{Y}_{\rm t}$ under their randomization distribution.
      We can write $\overline{Y}_{\rm t}$ as
      \[ \overline{Y}_{\rm t}=\frac{1}{N}\sum_{i=1}^{2N} W^p_i\cdot Y_i,\]
      where $W^p_i$ is an indicator for unit $i$ having a treated alter. We are interested in this distribution under random assignment of $Z_i$, with $\sum_{i=1}^{2N} Z_i=N$, for fixed ${\bf Y}$.
      (It is the treating of $\by$ as fixed that is not correct here -- if we change the treatment of the alter  for unit $i$ we may be changing the value of the outcome for unit$i$'s alter. Thus the $Y_i$ are stochastic, leading to additional variation in the test statistic that is not taken into account in the B procedure.) Note that $\sum_{i=1}^{2\cdot N} Y_i=N$ and $\sum_{i=1}^{2\cdot N} W^p_i=N$. The treatments (and thus the peer treatments) are randomly assigned, with ${\rm pr}(W^p_i=1)=1/2$ and ${\rm pr}(W^p_i=1|W^p_j=1)=(N-1)/(2\cdot N-1)$. Define $D_i=2\cdot W^p_i-1$ so that $W_i^p=(D_i+1)/2$, and
      \[ \mme[D_i]=0,\hskip1cm D^2_i=1,\hskip1cm \mme[D_i\cdot D_j]=-\frac{1}{2\cdot N-1},\ {\rm for}\ j\neq i.\]
      Now
      \[ \overline{Y}_{\rm t}=\frac{1}{N}\sum_{i=1}^{2N}  Y_i\cdot \frac{D_i+1}{2}\]
      \[\hskip1cm =\frac{1}{N}\sum_{i=1}^{2N}  Y_i\cdot \frac{1}{2}
      +\frac{1}{2N}\sum_{i=1}^{2N}  Y_i\cdot D_i=\frac{1}{2}+\frac{1}{2N}\sum_{i=1}^{2N}  Y_i\cdot D_i.\]
      Then
      \[ \mme\left[\overline{Y}_{\rm t}\right]=1/2,\]
      and
      \[ \mmv\left(\overline{Y}_{\rm t}\right)=\frac{1}{4\cdot N^2}\cdot\mme\left[\left(\sum_{i=1}^{2N} Y_i\cdot D_i\right)^2\right]
      =\frac{1}{4\cdot N^2}\cdot\mme\left[\sum_{i=1}^{2N} D_i^2\cdot Y_i^2+
      \sum_{i=1}^{2N}\sum_{j\neq i} D_i\cdot D_j\cdot Y_i\cdot Y_j
      \right]
      \]
      \[\hskip1cm =\frac{1}{4\cdot N^2}\cdot \sum_{i=1}^{2N}  Y_i+
      \frac{1}{4\cdot N^2}\cdot\sum_{i=1}^{2N}\sum_{j\neq i} Y_i\cdot Y_j\cdot \mme[D_1\cdot D_2]
      \]
      \[\hskip1cm =\frac{1}{4\cdot N}-
      \frac{1}{4\cdot N^2}\cdot N\cdot (N-1)\cdot\frac{1}{2\cdot N-1}
      \]
      \[\hskip1cm =\frac{1}{4\cdot N}-
      \frac{1}{4\cdot N}\cdot \frac{N-1}{2\cdot N-1}\approx \frac{1}{8\cdot N}.
      \]
    inherits: []
    depends_on: ["Appendix A (setting)"]
    readings: []
  - label: "Appendix A (rejection rate)"
    kind: "result"
    source: "own"
    # paper.tex 1107-1112
    statement: |2
      Hence the variance of $N\cdot \overline{Y}_{\rm t}$ is equal to $1/8$, and thus the variance of Bond et al randomization distribution is $4\cdot N\cdot \mathbb{V}( \overline{Y}_{\rm t})$ which is equal to 0.5. The actual distribution has variance equal to 1, which is twice as large. The implication is that the for a two-sided test at the 0.05 level the rejection probability based on using the incorrect Bond et al randomization distribution is 0.157. Bond et al implicitly use the wrong variance of 0.5 for the test statistic, leading to
      \[ {\rm pr}\left(\sqrt{2}\cdot |T_\bondfowler|>1.96\right)
      ={\rm pr}\left(|T_\bondfowler|>\sqrt{2}\cdot 1.96\right)\]
      \[\hskip1cm ={\rm pr}\left(|T_\bondfowler|>\frac{ 1.96}{\sqrt{2}}\right)
      \approx{\rm pr}\left(|T_\bondfowler|>1.386\right)\approx 0.157.
      \]
    inherits: []
    depends_on: ["Appendix A (value and limit of the statistic)", "Appendix A (randomization distribution)"]
    readings:
      - choice: "the variance equal to 1/8"
        reading: "of sqrt(N) times the mean"
        evidence: "the display before gives 1/(8N) for the mean, and the next clause 4N times it as 0.5"
  - label: "Appendix A (simulation)"
    kind: "result"
    source: "own"
    # paper.tex 1114-1114
    statement: |2
      We carried out a small simulation study to verify these analytic calculations. We use $N=1000$ pairs,  10,000 replications, and use 1,000 draws from the randomization distribution. We reject the null hypothesis if the  Bond et al p-value is less than 0.05. This leads us to reject at a rate equal to 0.153, close to the theoretical rejection rate we calculated above which is equal to 0.157. (A 95\% confidence interval for the rejection rate is $(0.144, 0.163)$).
    inherits: []
    depends_on: ["Appendix A (rejection rate)"]
    readings: []
  - label: "Appendix B (derivative)"
    kind: "result"
    source: "own"
    # paper.tex 1151-1159
    statement: |2
      The derivative of the expectation at $\tau_{\rm endog}=0$ is
      \[ \frac{\partial}{\partial\tau_\direct}\mme[\by^\obs|\bw]=
      \alpha_0\cdot\overline{\ba}
      \iota_N
      +
      \tau_\direct\cdot \overline{\ba}\bw=
      \alpha_0\cdot \overline{\ba}(\iota_N-\bw)+
      (\tau_\direct+\alpha_0)\cdot\overline{\ba}\bw
      .\]
    inherits: []
    depends_on: []
    readings:
      - choice: "the variable of differentiation"
        reading: "tau_endog, though the display prints tau_direct"
        evidence: "the sentence before the display"
  - label: "Appendix B (score statistic)"
    kind: "result"
    source: "own"
    # paper.tex 1164-1188
    statement: |2
      This leads to the following average score:
      \[ \frac{1}{N_F}\sum_{i\in\mmp_F} \left\{\left( Y^\obs_i-\overline{Y}^\obs_{F,0}
      -W_i\cdot (\overline{Y}^\obs_{F,1}-\overline{Y}^\obs_{F,0})
      \right)\cdot
      \sum_{j=1}^N \overline{G}_{ij}\cdot \Bigl(
      (1-W_j)\cdot \overline{Y}^\obs_{F,0}+W_j\cdot \overline{Y}^\obs_{F,1}\Bigr)
      \right\}
      .\]
      Because $\sum_{j=1}^N \overline{G}_{ij}=1$, in combination with the fact that the residuals average to zero, it follows that the score statistic is proportional to the covariance between the residual under the null and $\sum_{j=1}^N \overline{G}_{ij}\cdot W_j$, which is the fraction of treated neighbors, leading to the score statistic
      \[ T_{\rm score}=
      {\rm Cov}\left(\left.Y^\obs_i-\overline{Y}^\obs_{F,0}
      -W_i\cdot (\overline{Y}^\obs_{F,1}-\overline{Y}^\obs_{F,0}),
      \sum_{j=1}^N W_j\cdot \overline{G}_{ij}
      \right| \sum_{j=1}^N G_{ij}>0,F_i=1
      \right)\]
      \[\hskip2cm
      =
      {\rm Cov}\left(\left.
      Y^\obs_i-\hat\alpha-\hat\tau_\direct\cdot W_i,
      \sum_{j=1}^N W_j\cdot \overline{G}_{ij}
      \right| \sum_{j=1}^N G_{ij}>0,F_i=1
      \right)
      ,\]
      which is the expression in (\ref{corr}).
    inherits: []
    depends_on: ["Appendix B (derivative)"]
    readings:
      - choice: "the average"
        reading: "over focal units with at least one neighbor"
        evidence: "the step uses that the rows of the normalized matrix sum to one, and the covariance conditions on it"
  - label: "Section 9"
    kind: "result"
    source: "own"
    # paper.tex 957-958
    statement: |2
      The results are presented in Table \ref{tab:een}. We note a couple of the findings. First of all,
      when the null hypothesis is true, the tests all perform as expected, with the p-values less than 0.05 the appropriate number of times.
    inherits: []
    depends_on: ["Section 4 (validity)"]
    readings: []
symbols:
  - name: "W_S"
    meaning: "the stratum, the intersection over focal units of the level sets, that contains the observed assignment; also written W_R in Sections 5.5 and 6.1"
  - name: "S"
    meaning: "a set of strata in Section 4, a stratum indicator in p', a set of vertices in Definition 4"
  - name: "N"
    meaning: "the number of units in the text, the number of pairs in Appendix A"
  - name: "M"
    meaning: "the number of treated units in Section 5, the number of pairs with two treated units in Appendix A"
```

## Findings

### 1. The p-values of Bond et al. are not always too small (Appendix A; moderate)

Printed: "In general, because their calculations ignore one source of variation in the distribution
of the statistic, the p-values will be too small, leading to rejections of 0.05-level tests at rates
as high as 0.20."

Counterexample (`bondPval_eq_one`): two pairs, two of the four units treated, no spillovers, control
outcomes 0, own effects -2 and 0 in the first pair and 0 and 1 in the second. The test of Bond et al.
gives the p-value 1 at every assignment. The p-value from the true distribution of the statistic is
1/3 if the first pair is treated. The two distributions differ, but the one that holds the outcomes
fixed need not be the narrower one. By exact enumeration, not in Lean: with four pairs and effects 1
and -1 in each pair, the p-value is never below the exact one, and is above it at 32 of the 70
assignments (`~/data/experiment-lib/logs/jrn-878/conserv.py`).

Severity: moderate. The conclusion that the test is not valid stands, since one example of
over-rejection is enough for it and the paper's example is one (finding 5). What fails is that the
error always has this direction.

### 2. The expected value of the Bond et al. statistic (Appendix A; moderate)

Printed: "Under Hypothesis 2 the expected value of this statistic is zero, which makes it promising
for testing this hypothesis."

In the paper's example (N pairs, N of 2N units treated, outcome equal to the own treatment, no
spillovers) the statistic is 4(M/N - 1/4), and E[M] = N(N - 1)/(2(2N - 1)), so its mean is
-1/(2N - 1) (`E_bond`). The own treatment is negatively correlated with the neighbor's under
complete randomization, so a direct effect enters the contrast.

Severity: moderate. It is a stated property of the statistic, and false, but the bias is of smaller
order than the standard deviation 1/sqrt(N) and no later result uses it.

### 3. The score of the endogenous model (Section 5.3.2, Remark 3, and Appendix B; minor)

Printed: "the score statistic for this model is identical to that in (lim)", and in Appendix B,
"Under normality of the outcome the score for tau_endog = 0 is proportional to the covariance of the
residual under the null and the derivative of the expectation".

The outcomes solve Y = alpha + tau_d W + tau G-bar Y + eps, so their covariance matrix depends on tau
too. The derivative of the normal log-likelihood of the focal outcomes at tau = 0 is 1/v times the
sum of the paper's term and the quadratic form of the residuals in the links between focal units
(`hasDerivAt_endogLogLikelihood`, `endogScore_eq_add`). The second term is zero if no two focal
units are neighbors, as for dyads and 2-nets, and then the claim holds (`endogScore_eq`). Randomly
selected focal units, and those the fractional rule adds after its first maximal independent set, can
be neighbors. With two dyads, all four units focal, and outcomes (2, 0, 0, 0) for treatments
(1, 1, 0, 0), the statistic is 0 and the score is -2/v (`endogScore_ne`).

Appendix B's algebra also needs every focal unit to have a neighbor (`averageScore_eq`). Its final
expression restricts the covariance to focal units with neighbors, but the residuals average to zero
over all focal units, not over those. The test `test_endogenous_score_needs_neighbors` has a
four-unit example where the two sides differ.

Severity: minor. The remark motivates a statistic, and the test is valid for any statistic.

### 4. The edge-level contrast for dyads (Section 5.1.2; minor)

With N1 + N0 = N_F, the first expression, the average over focal units of W_l(i) times the centered
outcome, is N1 N0/N_F^2 times the difference of the two means (`elcDyad_eq`). The printed factor is
N1/N0 (`elcDyad_ne`). Section 5.3.1 then says that the general statistic, which is the difference of
means alone, reduces to this one with dyads. It does up to the factor (`elcDyad_eq_mul_elc`).
With dyads and complete randomization N1 and N0 are fixed in the artificial experiment, so the two
statistics give the same p-values.

### 5. The rejection rate (Appendix A; minor)

The limit of the rejection probability at level alpha is P(|Z| > z/sqrt(2)), with z the two-sided
critical value (`tendsto_rejection`). For alpha = 0.05 this is between 0.165 and 0.167
(`rejection_limit_bounds`); by hand 0.1658. The paper prints 0.157, which is P(|Z| > sqrt(2)). The
lines leading to it have two more slips: pr(sqrt(2)|T| > 1.96) is followed by
pr(|T| > sqrt(2) * 1.96), which the next line corrects, and T stands for sqrt(N) T throughout.

The statistic is discrete, and the exact rates vary a lot with N
(`~/data/experiment-lib/logs/jrn-878/rate.py`, exact arithmetic, not in Lean): 0.200 for N = 10,
0.088 for N = 50, 0.119 for N = 200, 0.180 for N = 500, and 0.146 for N = 1000, where the paper's
simulation gives 0.153. Agreement with that simulation is therefore no check of the limit. The paper
mentions rejection rates as high as 0.20; in this example the limit is 0.166, and 0.200 is the rate
for N = 10. With two pairs the p-value is 1/3 at every
assignment (`bondPval_two`), so the test at level 1/3 always rejects.

### 6. The expected number of pairs (Appendix A; minor)

Printed: "The expected value of M is N (1/2)((N - 1)/(2N))". Given that one unit of a pair is
treated, the other is one of the 2N - 1 remaining units, of which N - 1 are treated, so the last
denominator is 2N - 1 (`E_both`, `E_both_ne`). The paper uses the right probability later in the
appendix, for pr(W_i = 1 | W_j = 1).

### 7. The joint limit (Appendix A; minor)

The first display, for three counts, is right (`tendstoInDistribution_counts`). The second is for
sqrt(N)(M11/N - 1/4) and sqrt(N)(2 M11/N + M01/N). The second variable is the number of treated
units over sqrt(N); it must be centered at 1, and its variance is 4(3) + 4 + 2(2)(-2) = 8
sixteenths, not 12 (`tendstoInDistribution_counts₂`, `not_tendstoInDistribution_printed`). The
following text uses the correlation 4/sqrt(24), which is that for 8/16, and conditions on the
variable being 0, where 1 is meant.

The paper goes from this limit to the limit of M given the number of treated units by conditioning
in the limit law. That step is a heuristic: convergence in distribution does not by itself give
convergence of conditional distributions. The conclusion is right, and the Lean proves it directly
from the finite-population central limit theorem (`tendstoInDistribution_both`).

### 8. The level sets of Sections 7 and 8 (minor)

Hypotheses 6 and 7 say that the outcome depends only on the treatments of the neighbors in the first
network, and only on the number of treated neighbors. Neither mentions the own treatment, since
G_ii = 0, so both also exclude direct effects. The level sets printed in Sections 7 and 8 fix the own
treatment as well, and are strictly smaller (`levelSet_sparse_ne`, `levelSet_noHeterogeneity_ne`).
They are the level sets of the hypotheses with the own treatment added (`levelSet_sparseOwn`,
`levelSet_noHeterogeneityOwn`), which the tests need. The printed hypotheses imply the amended ones
(`sparse_subset`, `noHeterogeneity_subset_own`), so the tests stay valid for both. Hypothesis 8 has
the same omission, but the paper gives no level set for it.

### 9. The score statistics are not restricted to focal units (Sections 6.1, 7, and 8; minor)

The covariance of Section 5.3.2 is over units with F_i = 1 and a neighbor. Those of Sections 6.1, 7,
and 8 are only over units with a second-order neighbor, a neighbor in the second network, and a
neighbor with a positive degree. As printed they use the outcomes of units that are not focal, which
the null hypothesis does not determine at other assignments. The Lean definitions add the
restriction (`IsScoreHigh`, `IsScoreCompeting`, `IsScoreDegree`).

### 10. Two conclusions from the simulations (Section 9; minor)

Section 9 is numerical and is not formalized, but two sentences do not match Table 1. "Results for
the Add Health network and the small world network are similar": the power of the score statistic is
0.35 to 0.53 for the first and 0.09 to 0.16 for the second. Both systematic choices of focal units
"work substantially better" than a random one: in the small world network the 2-net has less power
than the random choice for the score statistic (0.090 against 0.155, and 0.095 against 0.153), and
the fractional rule has about the same or less (0.131 against 0.155, and 0.154 against 0.153).

### 11. A 2-net is not always a maximal independent set (Section 5.4.2, footnote; remark)

The footnote calls a 2-net an independent set, which is right (`IsNet.indep`), and says the greedy
algorithm gives a maximal one, which is also right (`maxIndep_of_seeds`). The converse fails because
the balls in Definition 4 are closed: on a path of three units, one end alone is a 2-net and is not
maximal (`isNet_not_maximal`).

### 12. Slips without consequence (nit)

- Section 5.1.2: the sum of the scores runs over all units; it should run over the focal ones.
- Definition 4: condition (a) is for all i and j; it can only hold for distinct ones.
- Section 5.5: there are "M - N control units", which should be N - M, and the restricted set is
  written as a product of sets instead of an intersection.
- Section 6: the set of auxiliary units in the example is printed as P_F.
- Section 6.2: the first expression for the lost comparisons counts those with the new unit twice.
  The second expression and the result are right.
- Appendix A: 1/8 is given as the variance of N times the mean; it is that of sqrt(N) times it.
- Appendix B: the derivative is written with respect to tau_direct; it is with respect to tau_endog.
- Proposition 4.1, proof: it goes from equal outcomes to membership in a level set. Membership needs
  equality for every function in the null hypothesis, as in the Lean proof.
- The label of Hypothesis 3 is used twice in the LaTeX source, for Hypotheses 3 and 5.

Suspected, not verified: the criteria for choosing focal units in Sections 6.2 (the fractional one),
7, and 8 do not quite fit the statistics they are meant for. They are heuristics without a claim.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Section 3.1 (examples), and the level sets and restricted sets | the outcome space has two elements | with one possible outcome every level set is the whole space | regularity |
| Section 3.1 (Monte Carlo p-value) | the draws have the law of the assignment mechanism, and are independent for the variance bound | a simulated p-value | implied by the setting |
| Section 4 (validity) | the stratum has positive probability | the conditional probabilities exist | regularity; not needed for the overall statement |
| Section 5.1.2 (edge-level contrast), Section 5.3.1 (dyads) | some focal unit has a treated and some a control neighbor | the two means exist | regularity |
| Section 5.3.2, Remark 3, and Appendix B (score statistic) | every focal unit has a neighbor | the residuals average to zero | extra hypothesis |
| Section 5.3.2, Remark 3 | no two focal units are neighbors | the covariance of the outcomes adds no term to the score | part of the repair |
| Appendix B (derivative) | I - tau G-bar is invertible, for the structural equation only | the solution exists | regularity; true near tau = 0, where the derivative is taken |
| Section 5.4.3 (relation to 2-nets) | every unit has a neighbor | the criterion divides by the number of neighbors | regularity |
| Appendix A (expected number of pairs, printed value) | two or more pairs | with one pair both values are 0 | regularity |

## What is formalized

All in `ExperimentLib/Papers/AtheyEcklesImbens/`; `Paper.lean` lists the aliases.

- Null hypotheses, sharpness, level sets, strata, and the artificial experiment, for any finite set of
  assignments and any assignment mechanism: `Setup.lean`. Hypotheses 1 to 8 with their level sets
  and restricted sets: `Hypotheses.lean`.
- The test statistics: `Statistics.lean`. Complete randomization, clusters, and simulated p-values:
  `Random.lean`. The choice of focal units: `Focal.lean`. Appendix B: `LinearInMeans.lean` and `EndogenousScore.lean`. The
  comparison of Hypotheses 3 and 7, the three-unit example, and the statistics of Sections 6.1, 7, and 8:
  `Examples.lean`.
- Appendix A: `Pairs.lean` (exact), `PairsLimits.lean` (the two limits of the statistic),
  `JointLimit.lean`, and `Rejection.lean`.
- General results went to `Statistics/Testing/RandomizationPValue.lean` (unconditional and
  conditional randomization p-values) and `Statistics/DesignBased/CompleteRandomizationMass.lean`. The p-values of the Wang, Bakhitov, and Coey folder now come from the first of these.

## What is not formalized, and why

- Section 9 and the simulation at the end of Appendix A are numerical.
- Claims about power, and that the score statistic is optimal for its model, are motivation without
  a precise statement, and are not in the outline.

## Upstream search

Log `~/data/experiment-lib/logs/upstream-search/2026-12-25-athey-eckles-imbens.txt`.

- **Randomization tests:** partial. PaperLib `Statistics/Resampling/PermutationTest.lean` and
  `Statistics/TwoSampleTest/PairedSignWilcoxon.lean` have tests under a group of transformations
  that leaves the law unchanged. The paper needs an arbitrary finite assignment mechanism. Terms
  `randomization tests?`, `permutation tests?`, `Fisher.{0,20}(exact|randomization)`.
- **Conditional randomization tests, sharp null hypotheses, and level sets of assignments:** absent.
  Terms `conditional randomization`, `sharp null`, `level sets?`, `super-?uniform`. This
  repository's Wang, Bakhitov, and Coey folder had the unconditional p-value, now shared.
- **Finite-population central limit theorem:** present. PaperLib
  `Probability/CentralLimitTheorem/FinitePopulationCLT.lean`, used through
  `tendstoInDistribution_diffInMeans_of_fourth_moment` in this repository. Terms
  `combinatorial (CLT|central limit)`, `finite.?population.{0,30}(CLT|central limit)`.
- **Multivariate central limit theorem:** present, in PaperLib
  `Probability/CentralLimitTheorem/MultivariateDelta.lean`, used for the joint limit.
- **Uniform convergence of distribution functions (Polya):** present, in PaperLib's
  `PolyaSlutsky.lean`, used for the rejection rate.
- **Numerical bounds for the normal distribution function:** present. TauCeti
  `Analysis/SpecialFunctions/Erf/Series.lean` (`mul_sum_range_two_mul_le_erf`,
  `erf_le_mul_sum_range_two_mul_add_one`) and `Probability/Distributions/Gaussian/Cdf.lean`
  (`one_sub_cdf_gaussianReal_eq_erfc`), used for the rejection rate. Found by the reviewer, log
  `2026-12-25-athey-eckles-imbens-review.txt`.
- **Derivatives of the inverse and the log-determinant of a matrix:** present. PaperLib
  `Statistics/Multivariate/MatrixNormalMLE.lean` (`hasFDerivAt_matrix_inv`,
  `hasFDerivAt_log_det_posDef`), used for the likelihood score.
- **Maximal independent sets and nets in graphs:** partial. Mathlib has `Maximal G.IsIndepSet`
  for `SimpleGraph`, and PaperLib `Combinatorics/Domination/Independent.lean` has its equivalence
  with independent dominating sets (`isIndepDominatingSet_iff_maximal_isIndepSet`), which is
  `MaxIndep`. The paper's networks are this repository's `Graph`, with computable neighborhoods and
  hop balls, so the short facts needed are proved for it. No library has a greedy rule by edge
  gain. Term `maximal independent`.

## Statement grades

```yaml
- alias: "def_1"
  label: "Definition 1"
  grade: "matched"
  back_translation: |
    A null hypothesis is an arbitrary set of potential outcome functions Y from assignments (any type) and units to outcome values (any type).
- alias: "def_2"
  label: "Definition 2"
  grade: "matched"
  back_translation: |
    A hypothesis H is sharp for a set F of units and a set A of assignments when, for every w in A and all Y, Y' in H that agree on F at w, Y and Y' agree on F at every w' in A.
- alias: "sec_3_1_pval"
  label: "Section 3.1 (p-value)"
  grade: "matched"
  back_translation: |
    For a finite design, a real statistic S, and an assignment w, the p-value is the design probability that S(w') is at least S(w). No absolute value is built in.
- alias: "sec_3_1_pvalTwo"
  label: "Section 3.1 (two-sided p-value)"
  grade: "matched"
  back_translation: |
    Twice the minimum of P(S(w') at least S(w)) and P(S(w') at most S(w)). It is not truncated at one.
- alias: "sec_3_1_mc_mean"
  label: "Section 3.1 (Monte Carlo p-value)"
  grade: "matched"
  back_translation: |
    Let B be positive and let W_1, ..., W_B be measurable random assignments on a probability space, each with the law of the finite design. The expected share of draws with S(W_b) at least S(w) equals the p-value of S at w. Independence of the draws is not assumed.
- alias: "sec_3_1_mc_var"
  label: "Section 3.1 (Monte Carlo p-value)"
  grade: "matched"
  back_translation: |
    Let B be positive and let W_1, ..., W_B be measurable and independent random assignments (any laws). The variance of the share of draws with S(W_b) at least S(w) is at most 1/(4B).
- alias: "def_3"
  label: "Definition 3"
  grade: "matched"
  back_translation: |
    The level set of unit i at assignment w under H is the set of assignments w' with Y_i(w') = Y_i(w) for every Y in H.
- alias: "sec_3_1_all"
  label: "Section 3.1 (examples of level sets)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values and binary treatment, under the hypothesis that each unit's outcome is the same at all assignments, every level set is the whole assignment space. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_3_1_own"
  label: "Section 3.1 (examples of level sets)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values, under the hypothesis that Y_i depends only on the own treatment, the level set of i at w is the set of w' with w'_i = w_i. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_3_1_none"
  label: "Section 3.1 (examples of level sets)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values and any assignment type, when the hypothesis contains all potential outcome functions, the level set of i at w is the singleton {w}. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_3_1_partition"
  label: "Section 3.1 (partition for one unit)"
  grade: "matched"
  back_translation: |
    For any hypothesis H and unit i, the distinct level sets of i form a partition of the assignment space (nonempty, disjoint, covering).
- alias: "sec_3_1_two"
  label: "Section 3.1 (partition for one unit)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values and binary treatment, under the hypothesis of no spillovers a unit has exactly two distinct level sets. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "hyp_1"
  label: "Hypothesis 1"
  grade: "matched"
  back_translation: |
    Binary treatment: the set of Y with Y_i(w) = Y_i(w') for all units i and all assignments w, w'.
- alias: "hyp_2"
  label: "Hypothesis 2"
  grade: "matched"
  back_translation: |
    The set of Y with Y_i(w) = Y_i(w') whenever w_i = w'_i.
- alias: "hyp_3"
  label: "Hypothesis 3"
  grade: "matched"
  back_translation: |
    For a graph G: the set of Y with Y_i(w) = Y_i(w') whenever w and w' agree on i and all neighbors of i (units at distance less than 2).
- alias: "hyp_4"
  label: "Hypothesis 4"
  grade: "matched"
  back_translation: |
    For a graph G and a natural number k: the set of Y with Y_i(w) = Y_i(w') whenever w and w' agree on all units at distance less than k from i.
- alias: "hyp_5"
  label: "Hypothesis 5"
  grade: "matched"
  back_translation: |
    The set of Y with Y_i(w) = Y_i(w') whenever w and w' agree on the neighbors of i (units at distance exactly one). The own treatment and more distant units are not mentioned.
- alias: "hyp_6"
  label: "Hypothesis 6"
  grade: "matched"
  back_translation: |
    For a first network G1: the set of Y with Y_i(w) = Y_i(w') whenever w and w' agree on the G1-neighbors of i. The own treatment is not in the condition.
- alias: "hyp_7"
  label: "Hypothesis 7"
  grade: "matched"
  back_translation: |
    The set of Y with Y_i(w) = Y_i(w') whenever i has the same number of treated neighbors under w and w'. The own treatment is not in the condition.
- alias: "hyp_8"
  label: "Hypothesis 8"
  grade: "matched"
  back_translation: |
    The set of Y with Y_i(w) = Y_i(w') whenever i has at least one treated neighbor under w exactly when it has one under w'. The own treatment is not in the condition.
- alias: "sec_3_2_sharp"
  label: "Section 3.2 (sharpness)"
  grade: "matched"
  back_translation: |
    The hypothesis of no effects (binary treatment) is sharp for all units and all assignments.
- alias: "sec_3_2_not_sharp"
  label: "Section 3.2 (no spillovers is not sharp)"
  grade: "regularity"
  back_translation: |
    With at least one unit and at least two outcome values, the hypothesis of no spillovers is not sharp for all units and all assignments. Grading note: Side conditions: a nonempty population and two outcome values.
- alias: "sec_3_2_zero"
  label: "Section 3.2 (special cases)"
  grade: "matched"
  back_translation: |
    The no k-th order spillovers hypothesis with k = 0 equals the hypothesis of no effects, as sets.
- alias: "sec_3_2_one"
  label: "Section 3.2 (special cases)"
  grade: "matched"
  back_translation: |
    With k = 1 it equals the hypothesis of no spillovers.
- alias: "sec_3_2_two"
  label: "Section 3.2 (special cases)"
  grade: "matched"
  back_translation: |
    With k = 2 it equals the hypothesis of no second-order and higher-order spillovers.
- alias: "sec_3_4"
  label: "Section 3.4 (relation to Hypothesis 3)"
  grade: "matched"
  back_translation: |
    With real outcomes: for every graph, no heterogeneity (as printed) is contained in no heterogeneity with the own treatment added, which is contained in no second-order spillovers. On the path of three units there is Y with no second-order spillovers that is not in no heterogeneity with own treatment (hence not in the printed form either).
- alias: "prop_4_1"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    For any hypothesis H and any set F of focal units, the distinct restricted sets (intersections over i in F of the level sets of i at w, as w varies) partition the assignment space.
- alias: "sec_4_mass"
  label: "Section 4 (assignment mechanism)"
  grade: "matched"
  back_translation: |
    For a finite design with mass p and a set A of assignments, p'(w) = p(w)/P(A) if w is in A and 0 otherwise (all zero when P(A) = 0).
- alias: "sec_4_sum"
  label: "Section 4 (assignment mechanism)"
  grade: "matched"
  back_translation: |
    For any set A with P(A) nonzero, the values p'(w) sum to one.
- alias: "sec_4_two_stage"
  label: "Section 4 (assignment mechanism)"
  grade: "matched"
  back_translation: |
    For any set A and w in A, P(A) p'_A(w) = p(w).
- alias: "sec_4_sharp"
  label: "Section 4 (sharpness)"
  grade: "matched"
  back_translation: |
    For any H, focal set F, and w0, H is sharp for the focal units on the restricted set of w0.
- alias: "sec_4_valid_stratum"
  label: "Section 4 (validity)"
  grade: "regularity"
  back_translation: |
    Let Y be in H, T any real function of the focal outcome vector and the assignment, alpha nonnegative, and the restricted set A of w0 of positive probability. Define the p-value at w as the sum of p'(w') over w' in the restricted set of w with |T(y,w')| at least |T(y,w)|, where y is the focal outcomes observed at w. The p'_A mass of the w in A whose p-value is at most alpha is at most alpha. Grading note: Side conditions: alpha nonnegative and a restricted set of positive probability.
- alias: "sec_4_valid"
  label: "Section 4 (validity)"
  grade: "regularity"
  back_translation: |
    With the same Y, T, and alpha, the probability under the original design that the artificial-experiment p-value (computed with the restricted set of the realized w) is at most alpha is at most alpha. Grading note: Side condition: alpha nonnegative.
- alias: "asm_5_1"
  label: "Assumption 5.1"
  grade: "matched"
  back_translation: |
    For M at most N, under the completely randomized design with M treated, an assignment with exactly M treated has probability 1/C(N,M) and any other has probability zero.
- alias: "sec_5_1_1_set"
  label: "Section 5.1.1"
  grade: "regularity"
  back_translation: |
    With at least two outcome values, under no spillovers the restricted set of focal set F at w is the set of all w' that agree with w on F (no condition on the number treated). Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_5_1_1"
  label: "Section 5.1.1"
  grade: "regularity"
  back_translation: |
    Complete randomization of M of N units, at least two outcome values, a focal set F with 2|F| = N, and w0 with M treated. Then p'(w) on the restricted set of w0 for no spillovers is 1/C(N/2, M - M_F) if w agrees with w0 on F and has M treated, and 0 otherwise, where M_F is the number of treated focal units under w0. No network or dyad structure is assumed. Grading note: Weaker hypotheses than the paper (only 2|F| = N); zero also for assignments with a different number of treated, which the paper's W excludes.
- alias: "sec_5_1_2_score"
  label: "Section 5.1.2 (score)"
  grade: "regularity"
  back_translation: |
    For focal set F, a map l from units to units, assignment w, outcomes y, variance v > 0, and alpha, tau_d: the derivative at tau_s = 0 of the log of the product over focal i of normal densities of y_i with mean alpha + W_i tau_d + W_{l(i)} tau_s and variance v is (1/v) times the sum over focal i of W_{l(i)} (y_i - alpha - tau_d W_i). Grading note: Side condition v > 0. Matches the reading that the sum runs over focal units; the printed display sums to N.
- alias: "sec_5_1_2_stat"
  label: "Section 5.1.2 (score statistic)"
  grade: "matched"
  back_translation: |
    The dyad score statistic is (1/N_F) times the sum over focal i of e_i W_{l(i)}, with e_i = y_i - Ybar_{F,0} - W_i (Ybar_{F,1} - Ybar_{F,0}), the means being over focal units by own treatment (zero if the arm is empty).
- alias: "sec_5_1_2_elc"
  label: "Section 5.1.2 (edge-level contrast)"
  grade: "repair"
  back_translation: |
    Let N1 and N0 be the numbers of focal units whose l(i) is treated and control, both positive. Then (1/N_F) sum over focal i of W_{l(i)} (y_i - Ybar_F) equals (N1 N0 / N_F^2) times (mean y over focal with treated l(i) minus mean y over focal with control l(i)).
- alias: "sec_5_1_2_printed"
  label: "Section 5.1.2 (edge-level contrast)"
  grade: "counterexample"
  back_translation: |
    There exist a graph on four units, a focal set F, and a map l forming a dyad network with one focal unit per dyad (N(i) = {l(i)}, i in F exactly when l(i) is not), an assignment, and outcomes, with N1, N0 > 0, for which (1/N_F) sum over focal i of W_{l(i)} (y_i - Ybar_F) differs from (N1/N0) times the difference in mean outcomes between focal units with treated and control l(i). Grading note: A dyad network with one focal unit per dyad, so it refutes the printed factor in the paper's setting.
- alias: "sec_5_2_set"
  label: "Section 5.2"
  grade: "regularity"
  back_translation: |
    As sec_5_1_1_set: under no spillovers the restricted set is the set of assignments that agree with the realized one on the focal units. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_5_2"
  label: "Section 5.2"
  grade: "side result"
  back_translation: |
    Complete randomization of M of N units, at least two outcome values, any focal set F, w0 with M treated. p'(w) = 1/C(N - |F|, M - M_F) if w agrees with w0 on F and has M treated, else 0. Grading note: The paper states only the restricted set in Section 5.2; the probability formula is an addition.
- alias: "sec_5_3_1_bond"
  label: "Section 5.3.1 (Bond et al. statistic)"
  grade: "matched"
  back_translation: |
    On the network of two pairs there are assignments w, w' with two treated each and Y, Y' with no spillovers that agree on all units at w, such that the statistic of Bond et al. (mean outcome over edges to treated units minus mean over edges to control units) at w' differs between Y and Y'.
- alias: "sec_5_3_1_invalid"
  label: "Section 5.3.1 (Bond et al. statistic)"
  grade: "matched"
  back_translation: |
    Two pairs, two of four treated, outcomes equal to own treatment (no spillovers). For every such realized w, the p-value of |statistic of Bond et al.| under complete randomization with outcomes held fixed equals 1/3.
- alias: "sec_5_3_1_dyads"
  label: "Section 5.3.1 (reduction to dyads)"
  grade: "repair"
  back_translation: |
    On a network of dyads (N(i) = {l(i)}) with exactly one focal unit per dyad and N1, N0 > 0: the dyad edge-level contrast equals (N1 N0 / N_F^2) times the general edge-level contrast (difference of mean focal outcomes over focal-to-auxiliary edges with treated and control auxiliary ends).
- alias: "sec_5_3_2_rem_1"
  label: "Section 5.3.2, Remark 1"
  grade: "matched"
  back_translation: |
    On a dyad network with one focal unit per dyad, the general score statistic (covariance over focal units with neighbors of the residual e_i and the fraction of treated neighbors) equals the dyad score statistic.
- alias: "sec_5_3_2_rem_3"
  label: "Section 5.3.2, Remark 3"
  grade: "repair"
  back_translation: |
    Define the endogenous-model score as the derivative at tau = 0 of the Gaussian log-density of the focal outcomes with mean alpha (I - tau Gbar)^{-1} 1 + tau_d (I - tau Gbar)^{-1} W and covariance v (I - tau Gbar)^{-1} (I - tau Gbar)^{-T} (both restricted to the focal units), at alpha = Ybar_{F,0}, tau_d = Ybar_{F,1} - Ybar_{F,0}. If no two focal units are neighbors, every focal unit has a neighbor, and v > 0, this score equals (N_F / v) (Ybar_{F,1} - Ybar_{F,0}) times the general score statistic. Grading note: Graded as the repair: adds that no two focal units are neighbors and that each has a neighbor, and gives the multiple (N_F / v)(Ybar_1 - Ybar_0).
- alias: "sec_5_3_2_rem_3_general"
  label: "Section 5.3.2, Remark 3"
  grade: "repair"
  back_translation: |
    For any focal set and v > 0, the endogenous-model score equals (1/v) (N_F times the average score of Appendix B plus the sum over focal i, j of e_i Gbar_{ij} e_j), e the residuals from the focal arm means. Grading note: Graded as the repair: the general score, with the term for links between focal units.
- alias: "sec_5_3_2_rem_3_printed"
  label: "Section 5.3.2, Remark 3"
  grade: "counterexample"
  back_translation: |
    On the network of two dyads with all four units focal there are an assignment and outcomes such that every focal unit has a neighbor, the general score statistic is zero, and for every v > 0 the endogenous-model score is -2/v. Grading note: All units are focal, so there are no auxiliary units; the printed remark does not exclude focal neighbors.
- alias: "sec_5_3_3"
  label: "Section 5.3.3"
  grade: "matched"
  back_translation: |
    The statistic is (1/(s_y s_h)) (1/N_F) sum over focal i of (y_i - Ybar_F) h_i, where h_i indicates a treated auxiliary neighbor and s_y, s_h are standard deviations over the focal units with divisor N_F. It is zero when a standard deviation is zero. Grading note: The divisor N_F makes the statistic a correlation, as the paper calls it; the paper says 'sample standard deviation'.
- alias: "def_4"
  label: "Definition 4"
  grade: "matched"
  back_translation: |
    S is a k-net when distinct members are at distance at least k from each other and every unit is within distance at most k of some member.
- alias: "sec_5_4_2_indep"
  label: "Section 5.4.2 (independent sets)"
  grade: "matched"
  back_translation: |
    A 2-net contains no two neighbors.
- alias: "sec_5_4_2_greedy"
  label: "Section 5.4.2 (independent sets)"
  grade: "matched"
  back_translation: |
    Start with the empty set; at each of n steps add a unit not in the set and not a neighbor of any member; suppose at step n no such unit remains. Then the set is independent and every unit outside it has a neighbor in it (maximal independent).
- alias: "sec_5_4_2_net"
  label: "Section 5.4.2 (independent sets)"
  grade: "matched"
  back_translation: |
    A maximal independent set is a 2-net.
- alias: "sec_5_4_2_converse"
  label: "Section 5.4.2 (independent sets)"
  grade: "side result"
  back_translation: |
    On the path of three units, {end unit} is a 2-net but not a maximal independent set.
- alias: "sec_5_4_3_gain"
  label: "Section 5.4.3 (edge gain)"
  grade: "matched"
  back_translation: |
    With edges(F) the sum over focal i of the number of non-focal neighbors, adding a non-focal i changes edges by (number of non-focal neighbors of i) minus (number of focal neighbors of i).
- alias: "sec_5_4_3_regular"
  label: "Section 5.4.3 (regular graphs)"
  grade: "regularity"
  back_translation: |
    For units i, j with the same number of neighbors, i having at least one, delta_i is at most delta_j if and only if Delta_i is at most Delta_j, where Delta is non-focal minus focal neighbors and delta = Delta divided by degree. Grading note: Needs only that the two units have equal degree; side condition that the degree is positive. It states the ordering, not that the stopping rule (positive value) is unchanged, which follows from dividing by a positive degree.
- alias: "sec_5_4_3_net"
  label: "Section 5.4.3 (dyads)"
  grade: "matched"
  back_translation: |
    On a dyad network (N(i) = {l(i)}), a set F is a 2-net if and only if each unit is in F exactly when l of it is not.
- alias: "sec_5_4_3_edges"
  label: "Section 5.4.3 (dyads)"
  grade: "matched"
  back_translation: |
    On a finite dyad network, 2 edges(F) is at most the number of units, with equality if and only if F has exactly one unit of each dyad.
- alias: "sec_5_4_3_prefix"
  label: "Section 5.4.3 (relation to 2-nets)"
  grade: "regularity"
  back_translation: |
    Finite population, every unit with a neighbor. Run from the empty set the rule that adds a non-focal unit with the largest (gain/degree), provided it is positive (ties arbitrary), until no non-focal unit has a positive value. Then some stage m of the run is a maximal independent set contained in the final set. Grading note: Side condition: every unit has a neighbor, presupposed by the ratio gain over degree and needed for the set to cover.
- alias: "sec_5_5_set"
  label: "Section 5.5 (artificial experiment)"
  grade: "matched"
  back_translation: |
    The restricted set at w is the intersection over focal units of the level sets at w.
- alias: "sec_5_5_mass"
  label: "Section 5.5 (artificial experiment)"
  grade: "matched"
  back_translation: |
    p'(w) = p(w)/P(A) on A and 0 elsewhere, for any finite design and set A.
- alias: "sec_5_5_sum"
  label: "Section 5.5 (artificial experiment)"
  grade: "matched"
  back_translation: |
    If P(A) is nonzero, p' sums to one.
- alias: "sec_5_5_cluster"
  label: "Section 5.5 (clusters of focal units)"
  grade: "regularity"
  back_translation: |
    Treatments are given by cluster (w_i = z_{c(i)}), at least two outcome values. If z'-assignment is in the restricted set of the z-assignment for no spillovers, i is focal, and j is in the cluster of i, then j has the same treatment under both. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_6_level"
  label: "Section 6 (restricted assignments)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values, under no second-order spillovers the level set of i at w is the set of w' that agree with w on i and on all neighbors of i. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_6_partition"
  label: "Section 6 (restricted assignments)"
  grade: "matched"
  back_translation: |
    The complement of the union of the focal set F and the buffer set (non-focal with a focal neighbor) is the auxiliary set (non-focal with no focal neighbor).
- alias: "sec_6_set"
  label: "Section 6 (restricted assignments)"
  grade: "regularity"
  back_translation: |
    With at least two outcome values, the restricted set for no second-order spillovers is the set of w' that agree with w on all focal and buffer units. Grading note: Side condition: at least two outcome values (not needed for the truth of sec_3_1_all).
- alias: "sec_6_three"
  label: "Section 6 (three units)"
  grade: "matched"
  back_translation: |
    Three units with one edge between units 1 and 2, unit 1 focal: the buffer set is {2}, the auxiliary set is {3}, and at the all-control assignment the restricted set is {(0,0,0), (0,0,1)}.
- alias: "sec_6_1_elc"
  label: "Section 6.1 (edge-level contrast)"
  grade: "matched"
  back_translation: |
    The statistic is the difference between the mean of y_i over the pairs (i focal, j) with j treated and the mean over such pairs with j control, where j ranges over second-order neighbors of i (neighbor of a neighbor, neither i nor a neighbor of i) that are not focal and have no focal neighbor. An empty mean is zero. Grading note: Empty denominators are presupposed away by the printed ratios.
- alias: "sec_6_1"
  label: "Section 6.1 (score statistic)"
  grade: "matched"
  back_translation: |
    A number t is the second-order score statistic when there are alpha, tau_d, tau_s minimizing over all real triples the sum over focal units of (y_i - alpha - tau_d W_i - tau_s times the fraction of treated neighbors) squared, such that t is the covariance, over focal units with a second-order neighbor, of that residual with the fraction of treated second-order neighbors. Grading note: Least squares is over the focal units, which the printed display leaves implicit.
- alias: "sec_6_2"
  label: "Section 6.2 (edge gain)"
  grade: "matched"
  back_translation: |
    Let H_i be the neighbors of neighbors of i excluding i and its neighbors, A_j mean j is non-focal with no focal neighbor, and E(F) count pairs (k focal, j in H_k with A_j). For non-focal i, E(F with i) - E(F) = #{j in H_i with A_j} - sum over focal k of #{j in H_k with A_j and j a neighbor of i} - (|H_i intersect F| if A_i, else 0).
- alias: "sec_7_printed"
  label: "Section 7 (level sets)"
  grade: "counterexample"
  back_translation: |
    With at least two outcome values, under the sparsification hypothesis as defined (own treatment free) the level set of i at w is never equal to {w' : w'_i = w_i and w' agrees with w on the G1-neighbors of i}.
- alias: "sec_7_level"
  label: "Section 7 (level sets)"
  grade: "repair"
  back_translation: |
    Under the hypothesis that Y_i depends only on the own treatment and the G1-neighbors' treatments, the level set of i at w is {w' : w'_i = w_i and w' agrees with w on the G1-neighbors}.
- alias: "sec_7_set"
  label: "Section 7 (level sets)"
  grade: "repair"
  back_translation: |
    Under that hypothesis with own treatment, the restricted set is the set of w' agreeing with w on the focal units and on the non-focal units with a focal G1-neighbor.
- alias: "sec_7_subset"
  label: "Section 7 (level sets)"
  grade: "side result"
  back_translation: |
    The sparsification hypothesis without own treatment is contained in the one with own treatment.
- alias: "sec_7_elc"
  label: "Section 7 (edge-level contrast)"
  grade: "matched"
  back_translation: |
    For networks G1 and G2: the difference between the mean of y_i over pairs (i focal, j a G2-neighbor of i that is not focal and has no focal G1-neighbor) with j treated and the mean over such pairs with j control. Grading note: Auxiliary is taken relative to the first network.
- alias: "sec_7_score"
  label: "Section 7 (score statistic)"
  grade: "matched"
  back_translation: |
    t is the statistic when, for some least-squares coefficients of the focal outcomes on the own treatment and the fraction of treated G1-neighbors, t is the covariance, over focal units with a G2-neighbor, of the residual with the fraction of treated G2-neighbors. Grading note: Covariance over focal units, which the printed condition omits; least squares over focal units.
- alias: "sec_8_printed"
  label: "Section 8 (level sets)"
  grade: "counterexample"
  back_translation: |
    With at least two outcome values, under no heterogeneity as defined (own treatment free) the level set of i at w is never equal to {w' : w'_i = w_i and the number of treated neighbors of i is the same}.
- alias: "sec_8_level"
  label: "Section 8 (level sets)"
  grade: "repair"
  back_translation: |
    Under the hypothesis that Y_i depends only on the own treatment and the number of treated neighbors, the level set of i at w is {w' : w'_i = w_i and the same number of treated neighbors}.
- alias: "sec_8_subset"
  label: "Section 8 (level sets)"
  grade: "side result"
  back_translation: |
    No heterogeneity without own treatment is contained in no heterogeneity with own treatment.
- alias: "sec_8_score"
  label: "Section 8 (score statistic)"
  grade: "matched"
  back_translation: |
    t is the statistic when, for some least-squares coefficients of the focal outcomes on the own treatment and the fraction of treated neighbors, t is the covariance, over focal units i whose neighbors' degrees have a positive sum, of the residual with the degree-weighted fraction of treated neighbors, sum_j G_ij W_j deg_j divided by sum_j G_ij deg_j. Grading note: Covariance over focal units, which the printed condition omits; least squares over focal units.
- alias: "app_A_too_small"
  label: "Appendix A (p-values too small)"
  grade: "counterexample"
  back_translation: |
    Two pairs, two of four treated, outcome W_i times a unit effect, the effects being -2 and 0 in one pair and 0 and 1 in the other. These outcomes have no spillovers. At every realized assignment the p-value of |Bond statistic| with outcomes held fixed is 1. There is a realized assignment at which the exact randomization p-value of |Bond statistic|, with outcomes recomputed at each assignment, is 1/3. Grading note: Counterexample at two pairs to the reading 'for any potential outcomes without spillovers'; it does not address large samples or the quoted rate of 0.20.
- alias: "app_A_mean"
  label: "Appendix A (expected value)"
  grade: "repair"
  back_translation: |
    N at least 1 pairs, N of 2N units treated by complete randomization, outcome equal to own treatment: the expected value of the statistic of Bond et al. is -1/(2N - 1).
- alias: "app_A_equal"
  label: "Appendix A (setting)"
  grade: "matched"
  back_translation: |
    For an assignment of N pairs with N treated units, the number of pairs with no treated unit equals the number with two.
- alias: "app_A_mixed"
  label: "Appendix A (setting)"
  grade: "matched"
  back_translation: |
    Under the same condition the number of pairs with one treated unit is N - 2 M, M the number with two.
- alias: "app_A_EM"
  label: "Appendix A (expected number of pairs)"
  grade: "repair"
  back_translation: |
    Under complete randomization of N of 2N units, E[M] = N(N-1)/(2(2N-1)).
- alias: "app_A_EM_printed"
  label: "Appendix A (expected number of pairs)"
  grade: "counterexample"
  back_translation: |
    For N at least 2, E[M] differs from N (1/2) ((N-1)/(2N)).
- alias: "app_A_joint"
  label: "Appendix A (joint limit)"
  grade: "matched"
  back_translation: |
    Let Q_k (treatments of pair k) be independent across k and uniform on the four possibilities. Then sqrt(n) (M00/n - 1/4, M01/n - 1/2, M11/n - 1/4) converges in distribution to a centered normal vector with covariance (1/16) [[3,-2,-1],[-2,4,-2],[-1,-2,3]].
- alias: "app_A_joint_two"
  label: "Appendix A (joint limit)"
  grade: "repair"
  back_translation: |
    Under the same independent assignment, (sqrt(n)(M11/n - 1/4), sqrt(n)(2 M11/n + M01/n - 1)) converges to a centered normal vector with covariance (1/16)[[3,4],[4,8]].
- alias: "app_A_joint_printed"
  label: "Appendix A (joint limit)"
  grade: "counterexample"
  back_translation: |
    The same vector does not converge to a centered normal vector with covariance (1/16)[[3,4],[4,12]]. Grading note: Refutes the printed variance 12/16 with the centering already corrected by -1; it does not literally state that the printed uncentered vector fails to converge.
- alias: "app_A_M"
  label: "Appendix A (limit of the number of pairs)"
  grade: "matched"
  back_translation: |
    Under complete randomization of n of 2n units in n pairs, sqrt(n)(M/n - 1/4) converges in distribution to N(0, 1/16).
- alias: "app_A_T"
  label: "Appendix A (value and limit of the statistic)"
  grade: "regularity"
  back_translation: |
    For N at least 1 and an assignment with N of 2N units treated, outcome equal to own treatment, the statistic of Bond et al. is 4 (M/N - 1/4). Grading note: Side condition N at least 1.
- alias: "app_A_T_limit"
  label: "Appendix A (value and limit of the statistic)"
  grade: "matched"
  back_translation: |
    Under complete randomization of n of 2n, with outcomes equal to the treatments of the same assignment, sqrt(n) times the statistic converges to N(0, 1).
- alias: "app_A_perm"
  label: "Appendix A (randomization distribution)"
  grade: "matched"
  back_translation: |
    For w' with N treated and any outcome vector y summing to N (held fixed), the statistic at w' is 2 Ybar_t - 1, where Ybar_t = (1/N) sum over units i of W'_{partner of i} y_i.
- alias: "app_A_perm_moments"
  label: "Appendix A (randomization distribution)"
  grade: "matched"
  back_translation: |
    For a realized w with N treated, y the realized outcomes, and w' drawn by complete randomization: E Ybar_t = 1/2 and Var Ybar_t = 1/(4N) - (1/(4N)) (N-1)/(2N-1), which equals 1/(4(2N-1)).
- alias: "app_A_perm_limit"
  label: "Appendix A (randomization distribution)"
  grade: "matched"
  back_translation: |
    For any sequence of realized assignments with n of 2n treated, with outcomes held fixed at them and w' drawn by complete randomization, sqrt(n) times the statistic converges to N(0, 1/2).
- alias: "app_A_rate"
  label: "Appendix A (rejection rate)"
  grade: "repair"
  back_translation: |
    For alpha in (0,1), the probability (over the realized w) that the fixed-outcome p-value of |statistic| is at most alpha converges to P(|Z| > z_alpha / sqrt 2), Z standard normal and z_alpha its 1 - alpha/2 quantile.
- alias: "app_A_rate_gt"
  label: "Appendix A (rejection rate)"
  grade: "side result"
  back_translation: |
    For alpha in (0,1), that limit exceeds alpha. Grading note: Qualitative consequence (over-rejection), not a printed statement.
- alias: "app_A_rate_exact"
  label: "Appendix A (rejection rate)"
  grade: "repair"
  back_translation: |
    P(|Z| > z_{0.05} / sqrt 2) lies strictly between 0.165 and 0.167.
- alias: "app_A_rate_printed"
  label: "Appendix A (rejection rate)"
  grade: "counterexample"
  back_translation: |
    P(|Z| > 1.96 / sqrt 2) lies strictly between 0.165 and 0.167.
- alias: "app_B_model"
  label: "Appendix B (derivative)"
  grade: "side result"
  back_translation: |
    For any square matrix A, alpha, tau_d, vector w, and tau with I - tau A invertible, mu = alpha (I - tau A)^{-1} 1 + tau_d (I - tau A)^{-1} w satisfies mu = alpha 1 + tau_d w + tau A mu. Grading note: Proof step behind the derivative (needs I - tau A invertible).
- alias: "app_B_deriv"
  label: "Appendix B (derivative)"
  grade: "matched"
  back_translation: |
    The derivative of mu in tau at 0 is alpha A 1 + tau_d A w, which also equals alpha A (1 - w) + (tau_d + alpha) A w.
- alias: "app_B_score"
  label: "Appendix B (score statistic)"
  grade: "extra hypothesis"
  back_translation: |
    If every focal unit has a neighbor, then (1/N_F) sum over focal i of e_i sum_j Gbar_{ij} ((1 - W_j) Ybar_{F,0} + W_j Ybar_{F,1}) equals (Ybar_{F,1} - Ybar_{F,0}) times the general score statistic, where e_i are the residuals from the focal arm means and Gbar is the row-normalized adjacency matrix. Grading note: Requires every focal unit to have a neighbor, which the setting does not entail.
```

## Proof sketches

```yaml
- label: "Definition 1"
  sketch: |
    `Null` is a set of potential outcome functions from assignments and units to outcomes. It is a
    definition, so there is nothing to prove.
- label: "Definition 2"
  sketch: |
    `IsSharp H F A` says that two members of `H` that give the units in `F` the same outcomes at
    one assignment in `A` give them the same outcomes at every assignment in `A`. It is a
    definition, stated for a chosen set of units and assignments so that it also covers the
    artificial experiment.
- label: "Section 3.1 (p-value)"
  sketch: |
    `pval` is the probability under the design that a statistic is at least its value at the
    observed assignment; the paper's p-value applies it to the absolute value of `T`. Its validity
    is `pval_valid`, obtained from `condPval_valid` with a constant conditioning map.
- label: "Section 3.1 (two-sided p-value)"
  sketch: |
    `pvalTwo` is twice the smaller of the two tail probabilities, the second one computed as
    `pval` of the negated statistic. It is a definition; `pvalTwo_valid` shows validity by a union
    bound over the two tails at level half of alpha.
- label: "Section 3.1 (Monte Carlo p-value)"
  sketch: |
    Each draw contributes the indicator that its statistic is at least the observed one, and by the
    change of variables to the law of the draw its mean is `pval`, so linearity gives
    unbiasedness. Each indicator lies in [0, 1], so its variance is at most 1/4, and with
    independent draws the variances add, which gives 1/(4B).
- label: "Definition 3"
  sketch: |
    `levelSet H i w` is the set of assignments at which unit `i` has the same outcome as at `w`
    under every potential outcome function in `H`. It is a definition.
- label: "Section 3.1 (examples of level sets)"
  sketch: |
    Each hypothesis has the form `invariant R` with `R` an equivalence relation, and
    `levelSet_invariant` identifies the level set with the equivalence class: the converse
    inclusion uses the function that takes one of two distinct values on the class of `w` and the
    other off it. This gives the whole space with no effects, the assignments with the same own
    treatment with no spillovers, and, taking equality for `R`, singletons with no restriction.
- label: "Section 3.1 (partition for one unit)"
  sketch: |
    Equality of outcomes under every function in `H` is an equivalence relation on assignments, so
    `isPartition_strata` with the single focal unit `i` shows that the level sets partition the
    space. Without spillovers the level sets are the assignments with unit `i` treated and those
    with it untreated, which are two different sets (`ncard_levelSet_noSpillovers`).
- label: "Hypothesis 1"
  sketch: |
    `noEffects` is the invariance hypothesis in which every pair of assignments is related. It is a
    definition.
- label: "Hypothesis 2"
  sketch: |
    `noSpillovers` relates two assignments for unit `i` when they give `i` the same treatment. It
    is a definition.
- label: "Hypothesis 3"
  sketch: |
    `noSecondOrder` relates two assignments for unit `i` when they agree on every unit at distance
    below two, that is on `i` and its neighbors (`hopLT_two`). It is a definition.
- label: "Hypothesis 4"
  sketch: |
    `noKthOrder` relates two assignments for unit `i` when they agree on every unit at distance
    below `k`. It is a definition.
- label: "Hypothesis 5"
  sketch: |
    `noDirect` relates two assignments for unit `i` when they agree on the units at distance
    exactly one, which are its neighbors (`hopLT_two_not_one`). It is a definition.
- label: "Hypothesis 6"
  sketch: |
    `sparse` relates two assignments for unit `i` when they agree on its neighbors in the first
    network. As printed, the unit's own treatment is free. It is a definition.
- label: "Hypothesis 7"
  sketch: |
    `noHeterogeneity` relates two assignments for unit `i` when `i` has the same number of treated
    neighbors under both. As printed, the own treatment is free. It is a definition.
- label: "Hypothesis 8"
  sketch: |
    `threshold` relates two assignments for unit `i` when `i` has some treated neighbor under both
    or under neither. It is a definition.
- label: "Section 3.2 (sharpness)"
  sketch: |
    Under no effects each unit's outcome is the same at every assignment, so two potential outcome
    functions that agree at one assignment agree at all of them (`isSharp_noEffects`).
- label: "Section 3.2 (no spillovers is not sharp)"
  sketch: |
    Take a constant potential outcome function and one that switches to a second value when the own
    treatment is on. Both satisfy no spillovers and agree when nobody is treated, but they differ
    when everyone is treated (`not_isSharp_noSpillovers`), given a unit and two outcome values.
- label: "Section 3.2 (special cases)"
  sketch: |
    No unit is at distance below 0 (`not_hopLT_zero`), only `i` itself is at distance below 1
    (`hopLT_one`), and distance below 2 is how Hypothesis 3 is defined. Hypothesis 4 therefore
    reduces to Hypotheses 1, 2, and 3.
- label: "Section 3.4 (relation to Hypothesis 3)"
  sketch: |
    Agreement on a unit and its neighbors gives the same number of treated neighbors, so
    Hypothesis 7, with or without the own treatment, is contained in Hypothesis 3. For strictness,
    on a path of three units let the middle unit's outcome be the treatment of one end: it depends
    only on neighbors, but two assignments that swap the treatment between the ends have equal
    counts and different outcomes.
- label: "Proposition 4.1"
  sketch: |
    Membership of one assignment in the stratum of another means equal focal outcomes under every
    function in the null hypothesis, which is reflexive, symmetric, and transitive
    (`stratumSetoid`). The strata are its classes, so they form a partition. This uses
    transitivity over all functions in the hypothesis, where the printed proof chains equalities
    of potential outcome values.
- label: "Section 4 (assignment mechanism)"
  sketch: |
    `artificialMass` is the design probability divided by the stratum probability inside the
    stratum and zero outside. The masses sum to one when the stratum has positive probability, and
    the stratum probability times the conditional mass recovers the design probability, also in
    the zero-probability case since every assignment in such a stratum has mass zero.
- label: "Section 4 (sharpness)"
  sketch: |
    Any two assignments in one stratum give each focal unit the same outcome under every function
    in the null hypothesis. So two such functions that agree on the focal units at one assignment
    of the stratum agree at all of them (`isSharp_stratum`).
- label: "Section 4 (validity)"
  sketch: |
    Under the null hypothesis the imputed focal outcomes are the same throughout the stratum, so
    the artificial p-value equals the conditional randomization p-value
    (`artificialPval_eq_condPval`). Within a fiber, `condPval_valid_fiber` takes the rejected
    assignment with the smallest statistic: all rejected assignments lie in its upper tail, whose
    conditional probability is at most alpha. Summing over fibers with `condPval_valid` gives
    validity over the original design.
- label: "Assumption 5.1"
  sketch: |
    `crdOn_p` computes the mass function of complete randomization: it applies the expectation
    formula `E_crdOn` to the indicator of one assignment, which is one over the binomial
    coefficient if it has `M` treated units and zero otherwise.
- label: "Section 5.1.1"
  sketch: |
    The restricted set fixes the focal treatments (`stratum_noSpillovers`). `card_agree` counts the
    assignments with the observed number of treated units that agree with the observed one on the
    focal set, by mapping each to the set of treated auxiliary units. Dividing the design mass by
    the stratum probability leaves a uniform law (`artificialMass_noSpillovers`), and with half of
    the units focal this is `artificialMass_dyads`.
- label: "Section 5.1.2 (score)"
  sketch: |
    The logarithm of the product of normal densities is a sum over the focal units of a constant
    plus a squared residual times a negative constant. Differentiating each term in the spillover
    coefficient at zero and adding gives the score, with the sum over focal units only
    (`hasDerivAt_logLikelihood`).
- label: "Section 5.1.2 (score statistic)"
  sketch: |
    `scoreDyad` is the average over the focal units of the residual from the two arm means times
    the neighbor's treatment. It is a definition.
- label: "Section 5.1.2 (edge-level contrast)"
  sketch: |
    Split the focal units by the neighbor's treatment; the overall mean is the weighted mean of the
    two group means, and algebra gives the factor N1 N0 / N_F^2 when both groups are nonempty
    (`elcDyad_eq`). The printed factor N1 / N0 fails on two dyads with one focal unit each and
    outcomes 1 and 0 (`elcDyad_ne`).
- label: "Section 5.2"
  sketch: |
    Without spillovers the level set of a focal unit fixes its own treatment, so the restricted set
    fixes all focal treatments (`stratum_noSpillovers`). Counting with `card_agree` shows that the
    artificial design is complete randomization of the remaining treated units among the auxiliary
    units (`artificialMass_noSpillovers`).
- label: "Section 5.3.1 (Bond et al. statistic)"
  sketch: |
    With two pairs, `bond_not_determined` exhibits two potential outcome functions without
    spillovers that agree at the observed assignment but give the statistic different values at
    another one. For invalidity, `bondPval_two` writes the statistic through the overlap of treated
    units and treated alters (`bond_eq_meanTreatedAlter`) and counts the assignments by decision:
    the p-value is 1/3 at every assignment, so the test at level 1/3 always rejects.
- label: "Section 5.3.1 (reduction to dyads)"
  sketch: |
    With one focal unit in each dyad, each focal unit has one auxiliary neighbor, so the general
    contrast is the plain difference in means by the neighbor's treatment (`elc_dyad`). Combined
    with `elcDyad_eq`, the dyad statistic is N1 N0 / N_F^2 times the general one, so the printed
    reduction holds up to that factor.
- label: "Section 5.3.2, Remark 1"
  sketch: |
    With dyads every focal unit has one neighbor, so no focal unit is dropped and the fraction of
    treated neighbors is the neighbor's treatment. The residuals sum to zero (`sum_resid`), so the
    covariance is the mean of residual times treatment, which is the dyad statistic
    (`score_dyad`).
- label: "Section 5.3.2, Remark 3"
  sketch: |
    The covariance of the focal outcomes depends on tau too. Differentiating the normal log density
    at 0, with `hasFDerivAt_log_det_posDef` and `hasFDerivAt_matrix_inv`, gives 1/v times the residuals
    against the derivative of the mean plus a quadratic form in the links among focal units, and the
    determinant term vanishes because the diagonal of G is zero (`hasDerivAt_endogLogLikelihood`,
    `endogScore_eq_add`). If focal units are not neighbors and each has a neighbor, the quadratic form
    is zero and the score is a multiple of the statistic (`endogScore_eq`). The printed identity fails
    on two dyads with all units focal, outcomes (2, 0, 0, 0) and treatments (1, 1, 0, 0): the statistic
    is 0 and the score -2/v (`endogScore_ne`).
- label: "Section 5.3.3"
  sketch: |
    `htn` is the covariance of the outcome with the indicator of a treated auxiliary neighbor over
    the focal units, divided by the product of the two standard deviations, all with divisor the
    number of focal units. It is a definition.
- label: "Definition 4"
  sketch: |
    `IsNet` asks that distinct members are not at distance below `k` and that every unit lies in
    the closed ball of radius `k` around some member. It is a definition.
- label: "Section 5.4.2 (independent sets)"
  sketch: |
    Neighbors are at distance one, so a 2-net has none (`IsNet.indep`), and a maximal independent
    set covers every unit within distance one (`MaxIndep.isNet`). For the algorithm, induction on
    the steps shows that each new seed keeps the set independent, and the stopping rule shows that
    every other unit has a focal neighbor (`maxIndep_of_seeds`). On a path of three units one end
    is a 2-net that is not maximal (`isNet_not_maximal`).
- label: "Section 5.4.3 (edge gain)"
  sketch: |
    Adding an auxiliary unit `i` adds the edges from `i` to its auxiliary neighbors and removes,
    from each focal neighbor of `i`, the edge to `i`. By symmetry of the graph the second count is
    the number of focal neighbors of `i` (`edges_insert`).
- label: "Section 5.4.3 (regular graphs)"
  sketch: |
    The relative gain is the gain divided by the number of neighbors. Two units with the same positive
    number of neighbors have the same positive divisor, so the order is unchanged
    (`relGain_le_relGain_iff`).
- label: "Section 5.4.3 (dyads)"
  sketch: |
    In a network of dyads a 2-net is exactly a set with one unit of each dyad (`isNet_dyads`,
    through `maxIndep_dyads`). Twice the number of focal-auxiliary edges counts the units whose
    dyad is split, so it is at most the population size, with equality exactly for those sets
    (`edges_dyads`). The second statement is about exact maximizers, not the greedy run.
- label: "Section 5.4.3 (relation to 2-nets)"
  sketch: |
    The fractional gain is at most one, and equals one exactly when the unit has no focal neighbor
    (`relGain_eq_one`). So while such a unit exists the greedy rule picks one and the focal set
    stays independent (`Step.indep`). At the first step where none exists the set is maximal
    independent (`covers_of_no_free`), and the run only adds units afterwards. Every unit is
    assumed to have a neighbor.
- label: "Section 5.5 (artificial experiment)"
  sketch: |
    The restricted set is the `stratum`, an intersection of level sets (the printed product sign is
    read as intersection), with conditional masses `artificialMass` for any assignment mechanism.
    They sum to one when the stratum has positive probability (`sum_artificialMass`).
- label: "Section 5.5 (clusters of focal units)"
  sketch: |
    Membership in the stratum fixes the treatment of every focal unit. Under cluster assignment
    that treatment is its cluster's, so every unit in the cluster keeps its treatment
    (`eq_of_mem_stratum_cluster`).
- label: "Section 6 (restricted assignments)"
  sketch: |
    Distance below two means the unit or a neighbor, so `levelSet_invariant` gives the printed level
    set. The focal, buffer, and auxiliary units partition the population
    (`focal_buffer_auxiliary`), and fixing each focal unit and its neighbors is the same as fixing
    the focal and buffer units, by symmetry of the graph (`stratum_noSecondOrder`).
- label: "Section 6 (three units)"
  sketch: |
    The buffer and auxiliary sets are checked by enumeration. By `stratum_noSecondOrder` the
    restricted set fixes units 1 and 2 at control and leaves unit 3 free, which gives the two
    assignments (`threeUnits`).
- label: "Section 6.1 (edge-level contrast)"
  sketch: |
    `elcHigh` is the difference of the means of the outcome over pairs of a focal unit and a treated or
    control auxiliary second-order neighbor (`pairContrast`). It is a definition, so there is nothing
    to prove.
- label: "Section 6.1 (score statistic)"
  sketch: |
    `IsScoreHigh` says that t is the covariance, over focal units with a second-order neighbor, of
    least-squares residuals and the fraction of treated second-order neighbors. It is a definition, so
    there is nothing to prove. The restriction to focal units is added: the printed condition omits it.
- label: "Section 6.2 (edge gain)"
  sketch: |
    Adding `i` removes `i` and its neighbors from the auxiliary units (`isAux_insert`). The new
    focal unit keeps all its second-order auxiliary pairs, each old focal unit loses those that end
    at a neighbor of `i`, and, if `i` was auxiliary, those that end at `i`, whose number is the
    number of focal second-order neighbors of `i` by symmetry (`edges₂_insert`).
- label: "Section 7 (level sets)"
  sketch: |
    Hypothesis 6 as printed leaves the own treatment free, so its level set contains the assignment
    with unit `i` switched, which the printed set excludes (`levelSet_sparse_ne`). The printed set
    is the level set of `sparseOwn` (`levelSet_sparseOwn`), whose restricted set fixes focal and
    buffer units (`stratum_sparseOwn`). Hypothesis 6 implies `sparseOwn` (`sparse_subset`), so a
    valid test of the latter is valid for the former.
- label: "Section 7 (edge-level contrast)"
  sketch: |
    `elcCompeting` is the same contrast over pairs of a focal unit and a neighbor in the second network
    that is auxiliary with respect to the first. It is a definition, so there is nothing to prove.
- label: "Section 7 (score statistic)"
  sketch: |
    `IsScoreCompeting` says that t is the covariance, over focal units with a neighbor in the second
    network, of least-squares residuals from the first network and the fraction treated in the second.
    It is a definition; the restriction to focal units is added to the printed condition.
- label: "Section 8 (level sets)"
  sketch: |
    As in Section 7, switching the own treatment does not change the number of treated neighbors,
    so the printed set is not the level set of Hypothesis 7 (`levelSet_noHeterogeneity_ne`). It is
    that of the hypothesis with the own treatment added (`levelSet_noHeterogeneityOwn`), which
    Hypothesis 7 implies (`noHeterogeneity_subset_own`).
- label: "Section 8 (score statistic)"
  sketch: |
    `IsScoreDegree` says that t is the covariance, over focal units with a neighbor of positive degree,
    of least-squares residuals and the degree-weighted fraction of treated neighbors. It is a
    definition; the restriction to focal units is added to the printed condition.
- label: "Appendix A (p-values too small)"
  sketch: |
    Take two pairs, control outcomes 0, and own effects -2 and 0 in the first pair and 0 and 1 in the
    second, so there are no spillovers. Enumerating the six assignments (`pval_pairDesign_two`,
    `decide`) shows that the p-value with the outcomes held fixed is 1 at every assignment, while the
    p-value from the true distribution of the statistic is 1/3 when the first pair is treated
    (`bondPval_eq_one`). So the paper's "too small" fails in this example; that the test can also
    over-reject is the separate rate result.
- label: "Appendix A (expected value)"
  sketch: |
    The statistic is 4(M/N - 1/4) on the support of the design (`bond_pairs`), and E[M] is
    N(N - 1)/(2(2N - 1)) (`E_both`). Substituting gives mean -1/(2N - 1), so the printed claim of
    mean zero fails in the paper's own example (`E_bond`).
- label: "Appendix A (setting)"
  sketch: |
    Counting pairs by their number of treated units gives M00 + M01 + M11 = N, and counting treated
    units gives 2 M11 + M01. With N treated units these give M00 = M11 (`both_eq_neither`) and
    M01 = N - 2M (`mixed_eq`).
- label: "Appendix A (expected number of pairs)"
  sketch: |
    M is a sum over pairs of the indicator that both units are treated, and each has probability
    N(N - 1)/(2N(2N - 1)) under complete randomization (`crdOn_prob_pair`), giving `E_both`. The
    printed value equals (N - 1)/4, which differs from it whenever N is at least 2 (`E_both_ne`).
- label: "Appendix A (joint limit)"
  sketch: |
    The pairs are independent and uniform on four states, so the multivariate central limit theorem
    for the indicator vector gives the three-count limit (`IndepAssign.clt`,
    `tendstoInDistribution_counts`). The same theorem applied to the pair count and the number of
    treated units, centered at 1/4 and 1, gives the covariance with 8/16 in the second place. The
    printed 12/16 would force two different variances for the same limit law
    (`not_tendstoInDistribution_printed`).
- label: "Appendix A (limit of the number of pairs)"
  sketch: |
    M/N - 1/4 is one quarter of the statistic (`bond_pairs`), so the limit N(0, 1) of the scaled
    statistic (`tendstoInDistribution_bond`) gives N(0, 1/16) by `tendstoInDistribution_affine`.
    This replaces the paper's conditioning inside the joint limit law.
- label: "Appendix A (value and limit of the statistic)"
  sketch: |
    Counting the directed edges by pair gives 4(M/N - 1/4) (`bond_pairs`). For the limit, condition
    on the first unit of each pair (`pairDesign_E_condition`): the second units are then completely
    randomized and 4M/N is an affine function of a difference in means. Chebyshev's inequality
    shows the number of treated first units concentrates at N/2 (`tendsto_bad`), the
    finite-population central limit theorem gives N(0, 1) given such first units
    (`tendstoInDistribution_join`), and `tendsto_E_of_good` averages.
- label: "Appendix A (randomization distribution)"
  sketch: |
    With outcomes summing to N the two edge averages add to one, so the statistic is 2 Ybar_t - 1
    (`bond_eq_meanTreatedAlter`). The mean and variance of Ybar_t follow from the variance of a
    linear statistic under complete randomization (`Var_crdOn_linear`). The statistic is also a
    difference in means of the alters' outcomes, whose finite-population central limit theorem
    gives N(0, 1/2) for any sequence of realized assignments (`tendstoInDistribution_perm`).
- label: "Appendix A (rejection rate)"
  sketch: |
    The permutation limit shows that the p-value is uniformly close to the two-sided normal tail at
    sqrt(2) times the absolute scaled statistic (`tendsto_tail_sub` at the worst realized
    assignment). The test therefore rejects, up to vanishing error, when that statistic exceeds
    z/sqrt(2), and its actual limit is N(0, 1), so the rate tends to P(|Z| > z/sqrt(2))
    (`tendsto_rejection`). This exceeds alpha, and series bounds on the error function
    (`twoTail_bounds`) put it between 0.165 and 0.167 at level 0.05 (`rejection_limit_bounds`),
    against the printed 0.157.
- label: "Appendix B (derivative)"
  sketch: |
    Multiplying by I - tau G shows that the expected outcomes solve the structural equation when
    that matrix is invertible (`expected_eq`). The derivative of its inverse at zero is G, from the
    derivative of the ring inverse, so the derivative of the expectation is alpha G 1 plus tau_d
    G w, and rearranging gives the second printed form (`hasDerivAt_expected`).
- label: "Appendix B (score statistic)"
  sketch: |
    When every focal unit has a neighbor the rows of the normalized matrix sum to one, so the
    regressor is the control mean plus the difference of the arm means times the fraction of
    treated neighbors. The residuals sum to zero (`sum_resid`), which removes the constant and
    leaves that difference times the covariance (`averageScore_eq`).
```

## Verification

- `scripts/axcheck.sh AtheyEcklesImbens`: 109 of 109 aliases use only the three standard axioms,
  none is flagged vacuous, and every sequence label has a witness.
- `tests/test_exact_athey_eckles_imbens.py`: 40 tests. They enumerate the assignments of small
  populations for the partition, the validity of the p-values, the statistics for dyads, the gains
  of the greedy rules, the example of Appendix A, and the case of p-values that are too large, and
  compare the likelihood score with numerical derivatives.
- An independent reviewer re-derived the findings from the source. The reviewer found the false
  claim about p-values that are too small, the second term in the score of the endogenous model, the
  statistics without a restriction to focal units, the conclusions of Section 9, and TauCeti's bounds
  for the error function. All are taken up here, and the reviewer checked the corrections.
- A second reviewer translated the 103 tagged statements back from the Lean and then graded them: 59
  matched, 17 regularity, 12 repair, 8 counterexample, 6 side result, and 1 extra hypothesis. Two
  statements were changed after this review: `elcDyad_ne` now requires a network of dyads, and the
  statistic of Section 6.1 requires least-squares coefficients.
