# Proof check: Shekhar & Howard, "Choosing Online Experiment Designs under Interference in Ads, Recommendations, and Member-Experience Systems" (arXiv:2605.25290)

Lean: `ExperimentLib/Papers/ShekharHoward/` (namespace `ExperimentLib.ShekharHoward`):
`DesignChoice.lean` (Section 4, Definitions 2 and 3, Lemma B.1), `Duality.lean` (Theorem 4.2 in
general, 2026-12-13, JRN-689), `Geometry.lean` (eq. (4), 2026-12-24), `Witness.lean`
(non-vacuity), `Paper.lean` (the index). Built by the `ExperimentLib.Papers.ShekharHoward.+` glob.
Sorry-free; the aliases use only `propext`, `Classical.choice`, and `Quot.sound`. Python mirror:
`tests/test_exact_shekhar_howard.py`, in exact arithmetic (2026-12-24).

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/ShekharHoward.lean`, `PriorWork/Witness/ShekharHoward.lean`, written 2026-12-11; these
are historical paths, not files of this repository). The statements moved then are unchanged. The
2026-12-24 review replaced the Definition 3 alias and added eq. (4), Lemma B.1, and
`surrogate_order_ne_risk_order`.

Source: arXiv v1 (24 May 2026, the only version); LaTeX in
`~/data/experiment-lib/papers/2605.25290/src/`. Licence: arXiv non-exclusive
distribution license 1.0 (`formalPapers := .ineligible`). Theorems, propositions and lemmas
share one counter per section (Theorem 4.1, Theorem 4.2, Proposition 4.3, Proposition 4.4,
Theorem 4.5, Lemma B.1); definitions are numbered 1 to 3.

Read from: LaTeX source. The 2026-12-24 backfill that wrote the outline below read
`~/data/experiment-lib/papers/2605.25290/src/main.tex` (v1, by the file name of the arXiv e-print,
whose `main.tex` is identical to `src/main.tex`). The 2026-12-13 check cites the same LaTeX (the
"Source:" paragraph above); how the original formalization of 2026-12-11 read the paper is
unrecorded.

## Summary

Every numbered theorem, proposition, and lemma is true as printed, and Lean proves each of them.
Theorem 4.2's equality is Kantorovich–Rubinstein duality; it is proved for all probability measures
with finite first moments on a Polish exposure space, with the supremum attained. The findings
concern the scores that feed the theorems and what the paper concludes from them.

Findings:

1. **The geometry score has the same mean for every design that treats the same fraction of units
   (moderate; Lean and exact computation).** In eq. (4) every exposure coordinate lies in `[0, 1]` and
   equals one at launch, so `|1 − x| = 1 − x` and the score is linear in the assignment. If every unit
   is treated with probability `p`, now and in the previous period, the expected score is exactly
   `1 − p`: for any joint law of the assignment, any graph, any budget pools, and any grid point
   (`integral_empiricalGeometry`). The population term behaves the same way under the paired `L¹`
   metric that the paper uses: launch is a point mass, so `W1(P_d, P_⋆)` is the mean distance to it,
   `(1 + γ_g + γ_b + λ)(1 − p)` (`W1_designExposure`). Enumerating four units in two clusters gives 1/2
   for user Bernoulli, cluster Bernoulli, complete, and cluster complete randomization at three grid
   points.

   The eq. (4) formula is not wrong, and no numbered result is false. What fails is the use made of
   the score. The paper "introduces exposure geometry as the common scale for comparing designs that
   randomize different objects", says that "A more protective design, such as cluster randomization or
   a switchback, may have a smaller \(g_d\)", explains the regime plot by "Cluster randomization wins
   once spillover is strong enough that exposure geometry dominates power", and says that "Clustered
   or saturation-style designs can improve exposure geometry while paying in power or implementation
   burden". Under eq. (4), clustering at a fixed treated fraction changes nothing in the mean. A
   reader who wants a score that rewards clustering needs another one, for example one that measures
   treated units against launch and control units against no launch (our suggestion, not checked).

   Limits of the finding. The catalog mentions "budget-split fractions, and saturation levels", and
   designs with different treated fractions do have different scores. A single draw can differ from
   its mean; when the shares are taken within a partition, one draw's score depends on the
   assignment only through its current and lagged treated fractions
   (`empiricalGeometry_eq_of_balanced`), so replays differ only by those. The other five components
   can still rank designs, so this does not show that a reported selection is wrong. We have not seen
   the authors' code, and the paper does not print the treated fraction of any design, so we don't
   know what produces the differences in its figures.
2. **The variance score is not a precision, and it moves with the size of the assignment unit
   (moderate; exact computation).** `V̂_d` is the sample variance of the assignment-unit outcomes,
   not divided by their number. Take independent unit-variance outcomes grouped into units of size
   `m`. If the unit outcome is a mean, `E V̂_d = 1/m`; if it is a total, `E V̂_d = m`. In both cases the
   per-user MDE is the same for every `m` (by hand for every `m`; checked by enumerating eight fair
   0/1 outcomes for `m = 1, 2, 4`). The term `w_v Ṽ_d`, with weight 0.80, therefore rewards
   coarse units or penalizes them when precision is identical, depending on an aggregation that the
   paper doesn't state ("computed after aggregating outcomes to the design's assignment unit"). With
   means it contradicts "larger assignment units, which increases variance and MDE". Precision is
   already in the MDE term. The definition of `V̂_d` is consistent with Definition 2, which calls it a
   "variance proxy", so Definition 2 carries no severity.
3. **The reported shortlists are not certified by Theorem 4.5 (moderate; exact computation).** The
   theorem needs `ε_T` to bound the weighted component errors. Algorithm 1 sets `ε_T` to a tenth of
   the smallest estimated risk, "a pre-specified conservative fraction", which nothing ties to those
   errors. The empirical section still presents "the \(2\epsilon_T\) uncertainty shortlist from
   Theorem 4.5" and says that the choice "makes the shortlist conservative". With the paper's weights
   and max-normalized scores, take two designs with true risks 91/40 and 41/10 whose estimates are
   swapped. The shortlist is the worse design alone, its regret is 73/40, and the claimed bound `4 ε_T`
   is 91/100. The theorem is true and says nothing about this case. We don't claim that the errors in
   the paper's cases are this large; they are not reported.
4. **Theorem 4.1 rests on a representation that a treated-minus-control estimator need not satisfy
   (remark; exact computation).** The theorem assumes `τ_d = ∫ r dP_d`, the mean response over the
   exposures of all units, treated and control together. It states this, so nothing in it is wrong.
   The abstract ("design bias is bounded by Wasserstein distance to the launch exposure
   distribution") and the introduction ("the Wasserstein distance between design-induced and launch
   exposure distributions controls design bias") omit it. Example: four units in two pairs, `Y_i =
   Z_partner`, which is 1-Lipschitz in `(Z_i, Z_partner)` under the `L¹` metric, with each unit
   treated independently with probability `p`. The launch effect is 1 and equals the response at
   launch, so `E_d = 0`. The difference in means has expectation 0, so its bias is 1 in size, while `L G_d
   = 2(1 − p)`. At `p = 99/100` that is 1/50. At `p = 1/2` it is 1, with equality. In general the bound
   needs the extra term `|τ_d − ∫ r dP_d|`.
5. **Proposition 4.4 orders upper bounds, not risks (remark; Lean).** The proposition says that it
   compares "the upper-bound surrogate". The text after it says that above the threshold "the
   interference-protective design \(d_2\) becomes preferred because geometry mismatch dominates the
   planning risk". With `Ḡ_1 = 0`, `Ḡ_2 = γ/2`, `g_1 = 1`, and `g_2 = 1/2`, the surrogate prefers `d_2`
   and the risk prefers `d_1`, for every `γ > 0` (`surrogate_order_ne_risk_order`). By hand from
   finding 1: under eq. (4)'s metric the geometry term does not vanish at `γ = 0` when `p < 1`, so the
   hypothesis `Ḡ_d ≤ γ g_d` fails for small `γ`.

Suspected, not verified: the MDE display `(z + z) √(2V̂/N_d)` is the two-sample formula with `N_d`
units per arm, while the text calls `N_d` the units "available over duration \(T\)". If `N_d` is the
total, the MDE is too small by a factor `√2`; the common factor cancels in the max normalization, so
rankings don't change (a reading, no severity). The estimand-mismatch score is described as "the
average distance between the exposure profile induced by design \(d\) and the full-launch exposure
profile"; if it is computed as in eq. (4), finding 1 applies to it too, but its formula is not printed.

Withdrawn on 2026-12-24: an earlier version said that the paper states only the "if" direction of
Proposition 4.4. The appendix proof says "exactly when", so the equivalence is the paper's own. The
earlier sentence that no errors were found covered the numbered results only.

## Paper outline

Written on 2026-12-24, after the Lean (a backfill). Statements are verbatim from `src/main.tex`.

```yaml
estimand: "tau*(theta), the launch estimand under mechanism theta, usually the effect of applying the treatment platform-wide; the design bias is B_d(theta) = tau_d(theta) - tau*(theta) with tau_d(theta) = E_theta of the estimator"
settings:
  assignment:
    random: "the assignment vector Z, under the design's randomization rule"
    fixed: "the graph, the platform history, and the potential outcome functions"
    law: "the design d's assignment rule; no specific law"
    results: ["Definition 1"]
  exposure:
    random: "the exposure feature of each unit, through Z"
    fixed: "the metric exposure space, the mechanism theta, the launch features, and the response function"
    law: "P = average over units of the laws of the exposure features under d; P_star = average of the point masses at the launch features; the theorems allow any P, Q with finite first moments"
    results: ["Exposure geometry (Eq. 3)", "Empirical exposure geometry (Eq. 4)", "Theorem 4.1", "Theorem 4.2"]
  planning:
    random: "nothing; every claim holds for any fixed values of the component scores and their estimates"
    fixed: "the catalog or design class, the ambiguity set, the weights, and the scores"
    law: "none (deterministic); Theorem 4.5 assumes uniform componentwise error bounds"
    results: ["Definition 2", "Definition 3", "Assignment-unit variance score (Section 3)", "Shortlist tolerance (Algorithm 1)", "Geometry-aware planning risk (Eq. 7)", "Empirical risk and selector (Eqs. 8 and 9)", "Proposition 4.3", "Proposition 4.4", "Theorem 4.5", "Lemma B.1"]
results:
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      An exposure mapping is a function \(e_i(Z; \G, H_t)\) that summarizes the part of the assignment vector relevant for unit \(i\). The arguments may include a network or marketplace graph \(\G\), historical platform state \(H_t\), and time \(t\). A potential outcome is exposure-compatible if
      \[
      Y_i(Z) = Y_i\big(e_i(Z; \G, H_t)\big).
      \]
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      For design \(d\) and mechanism \(\theta\), define planning risk as
      \begin{equation}
      \label{eq:design-risk}
      \mathcal R(d;\theta)
      =
      w_g \widetilde B_d(\theta)
      + w_v \widetilde V_d(\theta)
      + w_m \widetilde M_d(T;\theta)
      + w_c \widetilde C_d(\theta)
      + w_o \widetilde O_d
      + w_e \widetilde E_d(\theta),
      \end{equation}
      where \(B_d(\theta)\) is design bias, \(V_d(\theta)\) is the assignment-unit variance proxy used for power planning, \(M_d(T;\theta)\) is a planning-scale minimum detectable effect at duration \(T\), \(C_d(\theta)\) is contamination or carryover risk, \(O_d\) is operational cost, \(E_d(\theta)\) is residual estimand mismatch, tildes denote within-case normalized component scores, and all weights are nonnegative application-specific priorities.
    inherits: []
    depends_on: []
    readings:
      - choice: "Which scores the risk weighs"
        reading: "Six real scores per design and mechanism, with every weight nonnegative; the operational score does not depend on the mechanism"
        evidence: "The display writes O_d without theta, and the definition ends with the nonnegativity of all weights"
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      Given a feasible design set \(\D_{\mathrm{feas}}\) and ambiguity set \(\U\), the robust design target is
      \begin{equation}
      \label{eq:robust-objective}
      d^\star_{\mathrm{rob}}
      \in
      \argmin_{d\in\D_{\mathrm{feas}}}
      \sup_{\theta\in\U}\mathcal R(d;\theta).
      \end{equation}
    inherits: []
    depends_on: ["Definition 2"]
    readings:
      - choice: "Whether the minimum and supremum are attained"
        reading: "Membership in the argmin, with the supremum in the extended reals; existence is not claimed. With a finite catalog and a finite ambiguity set the supremum is a maximum and a minimizer exists"
        evidence: "The definition writes argmin; Theorem 4.5 assumes both sets finite; the text does not say when a minimizer exists for a general feasible set"
  - label: "Exposure geometry (Eq. 3)"
    kind: "definition"
    source: "own"
    statement: |
      For mechanism
      $
      \theta=(\gamma_g,\gamma_b,\lambda,\ell),
      $
      let \(\phi_i^d(Z;\theta)\in(\M,\rho)\) denote the exposure feature for unit \(i\) under design \(d\), where \((\M,\rho)\) is a metric exposure-feature space. The feature may include direct treatment, graph or producer-side exposure, shared-budget exposure, and lagged treatment. The parameters \(\gamma_g\), \(\gamma_b\), and \(\lambda\) weight graph spillover, budget spillover, and temporal carryover. The locality index \(\ell\) controls the granularity at which exposure neighborhoods are constructed. Let \(\mathcal L_d(\phi_i^d(Z;\theta))\) be the law of the exposure feature induced by the random assignment rule of design \(d\). We define
      $
      P_d^\theta
      =
      \frac{1}{n}\sum_{i=1}^n
      \mathcal L_d\!\left(\phi_i^d(Z;\theta)\right),
      $ $
      P_\star^\theta
      =
      \frac{1}{n}\sum_{i=1}^n
      \delta_{\phi_i^\star(\theta)}
      $
      as the experimental exposure distribution and the full-launch exposure distribution. The population geometry term is
      \begin{equation}
      \label{eq:exposure-geometry}
      G_d(\theta)
      =
      W_1(P_d^\theta,P_\star^\theta),
      \end{equation}
      the Wasserstein-1 distance between the exposure distribution created by the experiment and the exposure distribution expected under launch.
    inherits: []
    depends_on: []
    readings:
      - choice: "The sigma-field on the exposure space"
        reading: "Borel sigma-field of the metric rho, and W_1 the infimum over couplings of the expected distance"
        evidence: "The paper calls (M, rho) a metric space and W_1 the Wasserstein-1 distance; its proofs use Kantorovich-Rubinstein duality"
  - label: "Empirical exposure geometry (Eq. 4)"
    kind: "definition"
    source: "own"
    statement: |
      The empirical implementation of the geometry term uses the finite panel generated by each replayed design. For unit \(i\), the design produces direct treatment \(Z_i\), shared-budget exposure \(\bar Z_{\mathrm{budget}(i),t}\), graph or cluster exposure \(\bar Z_{\mathrm{graph}(i),t}\), and lagged treatment \(Z_{i,t-1}\). The full-launch benchmark is the all-treated exposure profile, so each of these exposure coordinates equals one under launch. The empirical geometry score used in the code is
      \begin{equation}
      \label{eq:empirical-exposure-geometry}
      \widehat G_d(\theta)
      =
      \frac{1}{1+\gamma_g+\gamma_b+\lambda}
      \cdot
      \frac{1}{n}
      \sum_{i=1}^n
      \left[
      |1-Z_i|
      +
      \gamma_b\left|1-\bar Z_{\mathrm{budget}(i),t}\right|
      +
      \gamma_g\left|1-\bar Z_{\mathrm{graph}(i),t}\right|
      +
      \lambda\left|1-Z_{i,t-1}\right|
      \right].
      \end{equation}
      The denominator puts grid points with different spillover and carryover weights on a common scale. Thus \(\widehat G_d(\theta)\) is a computable proxy for Eq.~\eqref{eq:exposure-geometry}. It is small when the experimental design creates exposure profiles close to full launch, and large when the design leaves many units far from their launch exposure.
    inherits: []
    depends_on: ["Exposure geometry (Eq. 3)"]
    readings:
      - choice: "What the exposure shares are"
        reading: "Averages of the current treatments with nonnegative weights that sum to one for each unit"
        evidence: "Section 3 calls them treated shares; a unit with an empty neighborhood has no share"
      - choice: "The metric of the population term it approximates"
        reading: "The L1 metric on (Z, gamma_b budget share, gamma_g graph share, lambda lag), before the normalizer"
        evidence: "The operational example defines this feature vector, and Section 3 takes D to be the paired L1 gap"
  - label: "Assignment-unit variance score (Section 3)"
    kind: "definition"
    source: "own"
    statement: |
      where \(D\) is the exposure-distance metric used in the empirical case. In the framework, \(D\) is the paired \(L_1\) gap between experimental exposure and full-launch exposure over normalized direct-treatment, budget-exposure, cluster-exposure, and lagged-treatment coordinates. This is the empirical proxy used to populate the Wasserstein geometry term. The assignment-unit variance is computed after aggregating outcomes to the design's assignment unit \(a\in\mathcal A_d\),
      \[
      \widehat V_d(\theta)
      =
      \frac{1}{|\mathcal A_d|-1}
      \sum_{a\in\mathcal A_d}
      \left(Y_a-\bar Y_{\mathcal A_d}\right)^2.
      \]
    inherits: []
    depends_on: ["Definition 2"]
    readings:
      - choice: "How outcomes are aggregated to an assignment unit"
        reading: "Not settled; a mean and a total give opposite effects of unit size (finding 2)"
        evidence: "The text says only that it is computed after aggregating outcomes to the design's assignment unit"
  - label: "Shortlist tolerance (Algorithm 1)"
    kind: "definition"
    source: "own"
    statement: |
      Finally, the planning-error budget is set to
      $
      \epsilon_T
      =
      0.10\,\widehat Q_T(\widehat d_T),
      $
      so the reported shortlist is
      \[
      \widehat{\mathcal S}
      =
      \left\{
      d\in\D_{\mathrm{cat}}:
      \widehat Q_T(d)
      \le
      \widehat Q_T(\widehat d_T)+2\epsilon_T
      \right\}.
      \]
    inherits: []
    depends_on: ["Empirical risk and selector (Eqs. 8 and 9)"]
    readings: []
  - label: "Geometry-aware planning risk (Eq. 7)"
    kind: "definition"
    source: "own"
    statement: |
      The selector uses this minimax result to justify \(G_d(\theta)\) as the geometry component in the planning score. The implemented score keeps the components separate, because exposure mismatch and residual estimand mismatch are measured differently in logs. Let \(\bar G_d,\bar V_d,\bar M_d,\bar C_d,\bar O_d,\bar E_d\) denote the population analogues of the case-level normalized component scores. For example, \(\bar G_d\) is obtained by scaling the exposure distance \(G_d\) to the same unit-free planning scale as the other components. The geometry-aware planning risk is
      \begin{equation}
      \label{eq:geometry-aware-risk}
      \mathcal R_T^{\mathrm{geo}}(d;\theta)
      =
      w_g\bar G_d(\theta)
      +w_v\bar V_d(\theta)
      +w_m\bar M_d(T;\theta)
      +w_c\bar C_d(\theta)
      +w_o\bar O_d
      +w_e\bar E_d(\theta) .
      \end{equation}
    inherits: ["Definition 2"]
    depends_on: ["Exposure geometry (Eq. 3)"]
    readings: []
  - label: "Empirical risk and selector (Eqs. 8 and 9)"
    kind: "definition"
    source: "own"
    statement: |
      Using the geometry-aware planning risk in Eq.~\eqref{eq:geometry-aware-risk}, the empirical selector replaces each component by an estimate. Its estimated risk surface is
      \begin{equation}
      \label{eq:empirical-geometry-risk}
      \widehat{\mathcal R}_T^{\mathrm{geo}}(d;\theta)
      =
      w_g\widetilde G_d(\theta)
      +w_v\widetilde V_d(\theta)
      +w_m\widetilde M_d(T;\theta)
      +w_c\widetilde C_d(\theta)
      +w_o\widetilde O_d
      +w_e\widetilde E_d(\theta) .
      \end{equation}
      The tildes denote the normalized empirical component scores produced by Algorithm~\ref{alg:robust-selector}.
      The empirical selector chooses
      \begin{equation}
      \label{eq:empirical-selector}
      \widehat d_T
      \in
      \argmin_{d\in\D_{\mathrm{cat}}}
      \sup_{\theta\in\U}
      \widehat{\mathcal R}_T^{\mathrm{geo}}(d;\theta).
      \end{equation}
    inherits: ["Definition 2"]
    depends_on: ["Geometry-aware planning risk (Eq. 7)"]
    readings: []
  - label: "Theorem 4.1"
    kind: "result"
    source: "own"
    statement: |
      \label{thm:geometry-bias}
      Suppose \(P_d^\theta\) and \(P_\star^\theta\) have finite first moments on \((\M,\rho)\). Suppose there exists a measurable exposure-response function \(r_\theta:\M\to\R\) that is \(L_\theta\)-Lipschitz and satisfies
      \[
      \tau_d(\theta)
      =
      \int r_\theta(\phi)\,dP_d^\theta(\phi),
      \qquad
      \left|
      \tau^\star(\theta)
      -
      \int r_\theta(\phi)\,dP_\star^\theta(\phi)
      \right|
      \le
      E_d(\theta).
      \]
      If \(\widehat\tau_d\) is unbiased for \(\tau_d(\theta)\), then
      \begin{equation}
      \label{eq:transport-bias-bound}
      |B_d(\theta)|
      \le
      L_\theta G_d(\theta)+E_d(\theta).
      \end{equation}
    inherits: []
    depends_on: ["Exposure geometry (Eq. 3)"]
    readings:
      - choice: "Role of the unbiasedness hypothesis"
        reading: "B_d = tau_d - tau*, with tau_d = E of the estimator, so the bound is on |tau_d - tau*|"
        evidence: "Section 3 defines tau_d as the expectation of the estimator and B_d as this difference; the appendix proof uses unbiasedness only for this identification"
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |
      \label{thm:geometry-necessity}
      Let \(P\) and \(Q\) be probability measures with finite first moments on the Polish metric space \((\M,\rho)\). For \(L>0\), define
      \[
      \mathcal F_L
      =
      \{r:\M\to\R:\ |r(x)-r(y)|\le L\rho(x,y)\ \text{for all }x,y\in\M\}.
      \]
      Then
      \begin{equation}
      \label{eq:minimax-geometry}
      \sup_{r\in\mathcal F_L}
      \left|
      \int r\,dP-\int r\,dQ
      \right|
      =
      L\Wass(P,Q).
      \end{equation}
      Consequently, under the representation in Theorem~\ref{thm:geometry-bias},
      \[
      \sup_{\substack{r_\theta\in\mathcal F_{L_\theta}\\ |\Delta_E|\le E_d(\theta)}}
      \left|
      \int r_\theta\,dP_d^\theta
      -
      \int r_\theta\,dP_\star^\theta
      -
      \Delta_E
      \right|
      =
      L_\theta G_d(\theta)+E_d(\theta).
      \]
    inherits: ["Exposure geometry (Eq. 3)"]
    depends_on: ["Exposure geometry (Eq. 3)", "Theorem 4.1"]
    readings:
      - choice: "Sign of the residual bound in the second display"
        reading: "E_d(theta) >= 0"
        evidence: "It bounds an absolute value in Theorem 4.1; a negative value would leave the constraint set empty"
      - choice: "Range of L in the second display"
        reading: "L_theta >= 0; the first display takes L > 0 and the case L_theta = 0 holds trivially"
        evidence: "F_L is defined for L > 0, and Theorem 4.1 only says r is L-Lipschitz"
      - choice: "Attainment"
        reading: "The displays assert equality of suprema, not that they are attained"
        evidence: "The statement writes sup"
  - label: "Proposition 4.3"
    kind: "result"
    source: "own"
    statement: |
      \label{prop:catalog-approximation}
      Let \((\mathfrak D,\rho_{\mathfrak D})\) be a continuous feasible design class and let \(\D_{\mathrm{cat}}\subset \mathfrak D\) be an \(\eta\)-net, so for every \(d\in\mathfrak D\) there exists \(d'\in\D_{\mathrm{cat}}\) with \(\rho_{\mathfrak D}(d,d')\le \eta\). If the robust geometry-aware risk
      \[
      \mathcal R_{\mathrm{rob}}(d)
      =
      \sup_{\theta\in\U}\mathcal R_T^{\mathrm{geo}}(d;\theta)
      \]
      is \(L_{\mathfrak D}\)-Lipschitz in \(d\), then
      \[
      \min_{d\in\D_{\mathrm{cat}}}\mathcal R_{\mathrm{rob}}(d)
      \le
      \inf_{d\in\mathfrak D}\mathcal R_{\mathrm{rob}}(d)
      +L_{\mathfrak D}\eta .
      \]
    inherits: ["Geometry-aware planning risk (Eq. 7)"]
    depends_on: ["Geometry-aware planning risk (Eq. 7)"]
    readings:
      - choice: "Finiteness of the catalog"
        reading: "The catalog is finite and nonempty, so the minimum on the left exists"
        evidence: "Section 3 takes a finite catalog; the statement writes min over it"
      - choice: "Finiteness of the ambiguity set"
        reading: "Any set for which the supremum is a real number for every design"
        evidence: "The statement writes sup over U and assumes the result Lipschitz"
  - label: "Proposition 4.4"
    kind: "result"
    source: "own"
    statement: |
      \label{prop:regime-threshold}
      Consider two feasible designs \(d_1,d_2\) under a mechanism \(\theta_\gamma\) whose interference strength is indexed by \(\gamma\ge0\). Suppose \(\bar G_d(\theta_\gamma)\le \gamma g_d\), where \(g_d\) is the design's normalized exposure-geometry coefficient. Ignore common terms shared by the two designs and compare the upper-bound surrogate
      \[
      \widetilde{\mathcal R}_T(d;\theta_\gamma)
      =
      w_g\gamma g_d
      +w_v\bar V_d+w_m\bar M_d(T)+w_c\bar C_d+w_o\bar O_d+w_e\bar E_d .
      \]
      If \(g_2<g_1\), then design \(d_2\) has smaller surrogate risk than \(d_1\) whenever
      \[
      \gamma
      >
      \frac{
       w_v(\bar V_2-\bar V_1)+w_m(\bar M_2(T)-\bar M_1(T))+w_c(\bar C_2-\bar C_1)+w_o(\bar O_2-\bar O_1)+w_e(\bar E_2-\bar E_1)
      }{
       w_g(g_1-g_2)
      },
      \]
      provided the denominator is positive.
    inherits: ["Definition 2", "Geometry-aware planning risk (Eq. 7)"]
    depends_on: ["Geometry-aware planning risk (Eq. 7)"]
    readings:
      - choice: "The meaning of V_1, V_2 and the other indexed scores"
        reading: "The scores of d_1 and d_2, the same for every gamma"
        evidence: "The surrogate writes them without theta or gamma"
      - choice: "The positive-denominator proviso"
        reading: "w_g > 0, since g_2 < g_1"
        evidence: "The denominator is w_g (g_1 - g_2)"
      - choice: "Direction of the claim"
        reading: "The statement asserts sufficiency (whenever); the appendix proof asserts the equivalence (exactly when)"
        evidence: "Line 1647 of main.tex"
  - label: "Theorem 4.5"
    kind: "result"
    source: "own"
    statement: |
      \label{thm:geometry-robust-selector}
      Let \(\D_{\mathrm{cat}}\) and \(\U\) be finite. Suppose that, uniformly over \(d\in\D_{\mathrm{cat}}\) and \(\theta\in\U\),
      \[
      |\widetilde G_d(\theta)-\bar G_d(\theta)|\le \epsilon_G,\quad
      |\widetilde E_d(\theta)-\bar E_d(\theta)|\le \epsilon_E,
      \]
      \[
      |\widetilde V_d(\theta)-\bar V_d(\theta)|\le \epsilon_V,\quad
      |\widetilde M_d(T;\theta)-\bar M_d(T;\theta)|\le \epsilon_M,\quad
      |\widetilde C_d(\theta)-\bar C_d(\theta)|\le \epsilon_C,\quad
      |\widetilde O_d-\bar O_d|\le \epsilon_O .
      \]
      Define
      \begin{equation}
      \label{eq:selector-error-budget}
      \epsilon_T
      =
      w_g\epsilon_G
      +w_v\epsilon_V+w_m\epsilon_M+w_c\epsilon_C+w_o\epsilon_O+w_e\epsilon_E .
      \end{equation}
      Let \(d_T^\star\) minimize \(\sup_{\theta\in\U}\mathcal R_T^{\mathrm{geo}}(d;\theta)\) over \(\D_{\mathrm{cat}}\), and let \(\widehat d_T\) minimize \(\sup_{\theta\in\U}\widehat{\mathcal R}_T^{\mathrm{geo}}(d;\theta)\). Then
      \begin{equation}
      \label{eq:selector-excess-risk}
      \sup_{\theta\in\U}\mathcal R_T^{\mathrm{geo}}(\widehat d_T;\theta)
      -
      \sup_{\theta\in\U}\mathcal R_T^{\mathrm{geo}}(d_T^\star;\theta)
      \le
      2\epsilon_T .
      \end{equation}
      Let
      $
      Q(d)=\sup_{\theta\in\U}\mathcal R_T^{\mathrm{geo}}(d;\theta),
      $ $
      Q^\star=\min_{d\in\D_{\mathrm{cat}}}Q(d),
      $ and let \(\D^\star=\{d\in\D_{\mathrm{cat}}:Q(d)=Q^\star\}\). If the separation margin
      $
      \Delta_{\mathrm{sep}}
      =
      \min_{d\in\D_{\mathrm{cat}}\setminus\D^\star}\{Q(d)-Q^\star\}
      $
      is well-defined and satisfies \(\Delta_{\mathrm{sep}}>2\epsilon_T\), then \(\widehat d_T\in\D^\star\). If \(\D_{\mathrm{cat}}=\D^\star\), every design is robust-optimal. More generally, for any shortlist tolerance \(\kappa\ge0\), define the empirical shortlist
      \begin{equation}
      \label{eq:empirical-shortlist}
      \widehat{\mathcal S}_\kappa
      =
      \left\{
      d\in\D_{\mathrm{cat}}:
      \widehat Q(d)
      \le
      \min_{d'\in\D_{\mathrm{cat}}}\widehat Q(d')+\kappa
      \right\},
      \qquad
      \widehat Q(d)=\sup_{\theta\in\U}\widehat{\mathcal R}_T^{\mathrm{geo}}(d;\theta).
      \end{equation}
      Then, every \(d\in\widehat{\mathcal S}_\kappa\) satisfies \(Q(d)-Q^\star\le\kappa+2\epsilon_T\), and at least one robust-optimal design belongs to \(\widehat{\mathcal S}_{2\epsilon_T}\).
    inherits: ["Definition 2", "Geometry-aware planning risk (Eq. 7)", "Empirical risk and selector (Eqs. 8 and 9)"]
    depends_on: ["Geometry-aware planning risk (Eq. 7)", "Empirical risk and selector (Eqs. 8 and 9)"]
    readings:
      - choice: "Signs of the weights"
        reading: "All six weights are nonnegative"
        evidence: "Definition 2; the appendix proof invokes nonnegative planning weights"
      - choice: "Emptiness of the finite sets and suprema"
        reading: "The catalog and ambiguity set are nonempty, so each supremum is a maximum and each minimum exists"
        evidence: "The statement takes minimizers over both"
      - choice: "Which minimizers"
        reading: "Any minimizer d*_T of Q and any empirical minimizer d-hat_T"
        evidence: "The statement does not fix a tie-breaking rule and the proof uses only minimality"
      - choice: "The last shortlist claim"
        reading: "Some robust-optimal design is in the shortlist at kappa = 2 epsilon_T"
        evidence: "The statement says at least one; the appendix proof applies to any minimizer d*_T and so gives every one"
  - label: "Lemma B.1"
    kind: "result"
    source: "own"
    statement: |
      Let each feasible design \(d\in\D_{\mathrm{feas}}\) have a nonnegative risk-vector
      \[
      q(d;\theta)
      =
      \big(\widetilde G_d(\theta),\widetilde V_d(\theta),\widetilde M_d(T;\theta),\widetilde C_d(\theta),\widetilde O_d,\widetilde E_d(\theta)\big)
      \]
      for every mechanism \(\theta\in\U\). Suppose a design \(d_0\) minimizes \(w^\top q(d;\theta)\) over \(\D_{\mathrm{feas}}\) for every \(\theta\in\U\) and every nonnegative weight vector \(w\). Then \(d_0\) componentwise dominates every other design, meaning \(q_k(d_0;\theta)\le q_k(d;\theta)\) for every component \(k\), every design \(d\), and every mechanism \(\theta\).
    inherits: ["Definition 2"]
    depends_on: []
    readings:
      - choice: "Quantifier order"
        reading: "If d_0 minimizes the weighted sum for every mechanism and every nonnegative weight vector, it is componentwise no larger than every feasible design under every mechanism"
        evidence: "The statement and its proof"
symbols:
  - name: "E_d(theta)"
    meaning: "residual estimand mismatch, an upper bound in Theorems 4.1 and 4.2; in the planning risk a normalized component score; not an expectation"
  - name: "G_d(theta), G-bar, G-hat, G-tilde"
    meaning: "the Wasserstein distance (Eq. 3), its population normalized score (Eq. 7), an empirical proxy (Eq. 4), and its normalized estimate (Eq. 8)"
  - name: "L_theta, L_D"
    meaning: "Lipschitz constants of the response function in the exposure, and of the robust risk in the design"
  - name: "g_d"
    meaning: "the design's geometry coefficient in the surrogate of Proposition 4.4, with G-bar_d at most gamma g_d"
  - name: "epsilon_T"
    meaning: "the weighted sum of the componentwise error bounds (Eq. 10); Algorithm 1 instead sets it to 0.10 of the selected risk"
```

## What is formalized

`W1 P Q` is the infimum over couplings of `∫⁻ edist`. Theorem 4.1 in coupling, `W1` and bias forms
(`enorm_integral_sub_le_coupling`, `abs_integral_sub_le_W1`, `abs_bias_le`); Theorem 4.2 in
general (`isGreatest_absLipGaps`, `isGreatest_lipGaps`, `isGreatest_biasGaps`, `W1_eq_iSup`), with
the earlier `≤` and Dirac forms kept, including the adversarial-residual consequence;
Proposition 4.3 (`finiteCatalog_le`), with the step of its appendix proof that a maximum of Lipschitz
risks is Lipschitz, for a finite ambiguity set (`lipschitzWith_sup'`); Proposition 4.4
(`surrogate_lt_iff`), with `surrogate_order_ne_risk_order` beside it; Theorem 4.5 with the uniform
error bound for the `ε_T` of eq. (10), the excess-risk bound of eq. (11), exact recovery under the
margin, and the shortlist certificate (`robustSelector`). Lean proves that every robust-optimal
design is in the `2 ε_T` shortlist; the paper says at least one, and its proof gives every one.
Lemma B.1 is `componentwise_le_of_forall_weights`.

Definition 2 is `risk`. Definition 3 is `IsRobustTarget`: membership in the argmin over any feasible
set of the supremum over any ambiguity set, taken in the extended reals.
`isRobustTarget_univ_iff` shows that over finite sets it is `Q(d) = Q⋆`, the form of Theorem 4.5.

Eq. (4) is `empiricalGeometry`, with its mean over a design (`integral_empiricalGeometry`), the
population term under the same metric (`W1_designExposure`), and its value on one draw
(`empiricalGeometry_eq_of_balanced`).

Not formalized: Definition 1 (exposure mappings, a modelling definition); the assignment-unit variance
score and the tolerance of Algorithm 1 (findings 2 and 3, checked exactly in Python); the MDE formula,
the operational score, the outcome simulation, and the empirical results.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 4.1 (`abs_bias_le`) | `τ_d = ∫ r dP_d` | The bound compares two means of `r` | Stated by the paper; omitted in its abstract and introduction (finding 4) |
| Theorem 4.2, residual display (`isGreatest_biasGaps`) | `E ≥ 0` | Otherwise no residual is allowed | Implied: `E_d` bounds an absolute value |
| Theorem 4.2 | Borel sigma-field on the exposure space | Integrals and couplings | Implied by "Polish metric space" |
| Proposition 4.3 (`finiteCatalog_le`) | Finite nonempty catalog | The minimum exists | Implied: Section 3 takes a finite catalog |
| Proposition 4.3, Lipschitz step (`lipschitzWith_sup'`) | Finite nonempty ambiguity set | The supremum is a real maximum | Not stated in the proposition; affects this side result only |
| Proposition 4.4 (`surrogate_lt_iff`) | `w_g > 0`, `g_2 < g_1` | Positive denominator | Stated |
| Theorem 4.5 (`robustSelector`) | Nonnegative weights; nonempty catalog and ambiguity set | Triangle inequality; the extrema exist | Stated in Definition 2; implied |
| Eq. (4), mean (`integral_empiricalGeometry`) | Each unit's shares have nonnegative weights with sum one | They are treated shares | Implied; excludes units with no neighbors |
| Eq. (4), mean | Every unit is treated with probability `p`, now and in the previous period | The mean is then the same for all units | Hypothesis of our result, not of the paper; it excludes, for example, an untreated first period |
| Eq. (4), population term (`W1_designExposure`) | `γ_g, γ_b, λ ≥ 0` | Distances are weighted by them | Implied by the paper's grids |
| Eq. (4), one draw (`empiricalGeometry_eq_of_balanced`) | Share weights also sum to one over units | Each unit counts once in total | Holds for shares within a partition (`sum_groupWeights_left`), not for a general graph |

## Theorem 4.2 in general (2026-12-13, JRN-689)

**What was missing.** The source formalization proved Theorem 4.2's `≤` direction for all `P`,
`Q` and equality only for a Dirac mass, because it predated TauCeti's Kantorovich–Rubinstein
duality.

**Upstream used.**

- `TauCeti.wassersteinEDist_one_eq_iSup` (TauCeti
  `MeasureTheory/OptimalTransport/Wasserstein/KantorovichRubinstein.lean`): for probability
  measures with `HasFiniteMoment 1` on a pseudometric space with `OpensMeasurableSpace`,
  `SecondCountableTopology` and `StandardBorelSpace`,
  `wassersteinEDist 1 μ ν = ⨆_{f 1-Lipschitz} ofReal(∫ f dμ − ∫ f dν)`.
- `MeasureTheory.exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one` (PaperLib
  `MeasureTheory/OptimalTransport/RubinsteinAttainment.lean`): on a Polish pseudometric Borel space,
  some `1`-Lipschitz `f` attains `(wassersteinEDist 1 μ ν).toReal`. It rests on TauCeti's
  dual attainment (`exists_kantorovichDualValue_eq_of_le_add`), not on KMT or any axiom;
  `scripts/axcheck.sh ShekharHoward` reports only `propext`, `Classical.choice`, `Quot.sound`.

**How the hypotheses were met.**

- *`W1` versus `wassersteinEDist 1`.* The folder's `W1` is the infimum over couplings of
  `∫⁻ edist`; TauCeti's is the infimum of `eLpNorm edist 1 π`. The couplings agree
  (`isCoupling_iff_tauCeti`: `π.map Prod.fst = P` is TauCeti's `π.fst = P`). Mathlib's `eLpNorm`
  is `∞` for a function that is not almost everywhere strongly measurable, so the two costs agree
  only when `edist` is jointly measurable on `M × M`. `W1_le_wassersteinEDist_one` gives `≤` on
  any pseudometric space; `W1_eq_wassersteinEDist_one` gives equality on a second-countable Borel
  space (Mathlib's `measurable_edist`). `W1` was kept, not rebased, so no existing statement
  changed.
- *Space.* The paper states Theorem 4.2 on "the Polish metric space `(M, ρ)`" (the only place the
  uncommented source says Polish). The general results assume `[PseudoMetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [PolishSpace M]`. Polish gives `SecondCountableTopology` and,
  with `BorelSpace`, `StandardBorelSpace`, so TauCeti's hypotheses hold; PaperLib's attainment
  assumes exactly Polish and Borel. The class allows a pseudometric, but a Polish space is T0, so
  this is the paper's metric case. `W1_eq_iSup` keeps TauCeti's weaker hypotheses (second-countable,
  standard Borel, no completeness), as an `ℝ≥0∞` supremum without attainment.
- *Finite first moments.* The paper assumes them for `P` and `Q`. The folder's
  `HasFiniteFirstMoment P` (`∃ x₀, ∫⁻ edist(x, x₀) dP < ∞`) is equivalent to TauCeti's
  `HasFiniteMoment 1 P` (`∃ x, MemLp (edist x ·) 1 P`) on a Borel space
  (`hasFiniteFirstMoment_iff_hasFiniteMoment_one`).
- *`L`.* The paper takes `L > 0`; the Lean statements take `L : ℝ≥0`, so `L = 0` is included.
  `F_L` is the paper's class (all `L`-Lipschitz `r`, no measurability required: Lipschitz
  functions are continuous).

**New declarations** (`Duality.lean`): `isCoupling_iff_tauCeti`, `transportCost_le_eLpNorm`,
`transportCost_eq_eLpNorm`, `W1_le_wassersteinEDist_one`, `W1_eq_wassersteinEDist_one`,
`hasFiniteFirstMoment_iff_hasFiniteMoment_one`, `HasFiniteFirstMoment.hasFiniteMoment_one`,
`W1_eq_iSup`, `lipschitzWith_const_mul_of_one`, `exists_lipschitzWith_integral_sub_eq_W1`,
`isGreatest_lipGaps` (signed gaps), `absLipGaps` and `isGreatest_absLipGaps` (eq. (6) as
printed, with the absolute value), `isGreatest_biasGaps` (the "consequently" part, for `E ≥ 0`).
`Witness.lean` adds `Q = (δ₀ + δ₂)/2` and `witness_minimax_general`, the general theorem on two
non-Dirac measures on `ℝ`.

**Tag changes** (`Paper.lean`). Every "Theorem 4.2" alias goes from `partialProof` with severity
`remark` to `asStated` with no severity: the printed equality is now proved under the printed
hypotheses. New aliases: `thm_4_2` (`isGreatest_absLipGaps`), `thm_4_2_signed`
(`isGreatest_lipGaps`), `thm_4_2_bias` (`isGreatest_biasGaps`), `thm_4_2_iSup` (`W1_eq_iSup`); new
witness `witness_thm_4_2_general`. The existing `thm_4_2_le`, `_dirac_right`, `_dirac_left`,
`thm_4_2_bias_le`, `_bias_dirac_right` and `_bias_dirac_left` keep their names and targets.

## Upstream search

TauCeti, which PaperLib brings in, has the full Kantorovich–Rubinstein duality:
`TauCeti.wassersteinEDist_one_eq_iSup` (probability measures with finite first moments on a
second-countable pseudometric space with a standard Borel structure, in particular a Polish
space), with weak duality `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one` and
couplings in `TauCeti/MeasureTheory/OptimalTransport/`. PaperLib's
`MeasureTheory/OptimalTransport/RubinsteinAttainment.lean` adds attainment on Polish spaces. The
source formalization predates this check and defines its own `IsCoupling`, `transportCost` and
`W1`; they are kept so that every statement stays as in the source, and `Duality.lean` proves
that they agree with TauCeti's (above).

No ingredient is claimed to be missing upstream. Verdicts:

- Kantorovich–Rubinstein duality and its attainment: **present**, in the two files above.
- `W1` to a point mass: proved here (`W1_dirac_right`) for the folder's own `W1`, on any pseudometric
  Borel space. Whether upstream has it for `wassersteinEDist` was not searched.
- `η`-nets: **present** in Mathlib (`Topology/MetricSpace/Cover.lean`, `CoveringNumbers.lean`); the
  three-line proof of Proposition 4.3 doesn't need them.

Logs: `~/data/experiment-lib/logs/upstream-search/2026-12-24-shekhar-howard.txt` (the review) and
`2026-12-24-shekhar-howard-fixes.txt` in the same folder.

## Statement grades

From the back-translation review of 2026-12-24. The entries for `def_3`, `def_3_finite`, the four
`eq_4` aliases, `prop_4_4_risk_order`, and `lemma_B_1` were written after that review by the agent that
wrote their Lean, and a second fresh reader agreed with them. No other statement changed.

```yaml
- alias: def_2
  label: "Definition 2"
  grade: matched
  back_translation: |
    A definition. For any six real weights w_g, w_v, w_m, w_c, w_o, w_e and six real component scores,
    risk = w_g G + w_v V + w_m Mde + w_c C + w_o O + w_e E. The first score is named G (geometry) where
    Definition 2 writes the bias score. Dependence on the design and mechanism is through the scores
    supplied; nonnegativity of the weights is a separate predicate assumed by the theorems that need it.
- alias: def_3
  label: "Definition 3"
  grade: matched
  back_translation: |
    A definition. For any R : designs x Theta -> R, any set F of designs, and any subset U of Theta,
    d is a robust target when d is in F and, for every d' in F,
    sup over theta in U of R(d, theta) <= sup over theta in U of R(d', theta), both suprema in the
    extended reals. That is, d is in the argmin over F. Existence is not asserted.
- alias: def_3_finite
  label: "Definition 3"
  grade: side result
  back_translation: |
    For finite nonempty sets of designs and mechanisms and any R, d is a robust target over all designs
    and all mechanisms if and only if max over theta of R(d, theta) equals the minimum over designs of
    that maximum.
- alias: eq_4
  label: "Empirical exposure geometry (Eq. 4)"
  grade: matched
  back_translation: |
    A definition. For real gamma_g, gamma_b, lambda, weight matrices A and B, a current assignment z,
    and a lagged assignment z', the score is 1/(1 + gamma_g + gamma_b + lambda) times the average over
    units of |1 - z_i| + gamma_b |1 - (B z)_i| + gamma_g |1 - (A z)_i| + lambda |1 - z'_i|.
    That A and B hold share weights is a separate predicate, assumed by the theorems.
- alias: eq_4_mean
  label: "Empirical exposure geometry (Eq. 4)"
  grade: side result
  back_translation: |
    On any probability space let Z and Z' be random vectors with entries in [0, 1], each entry of both with
    mean p, and any joint law. Let A and B have nonnegative entries and rows summing to one, and let
    1 + gamma_g + gamma_b + lambda > 0. Then the expected score of eq. (4) is 1 - p.
- alias: eq_4_population
  label: "Empirical exposure geometry (Eq. 4)"
  grade: side result
  back_translation: |
    Under the same hypotheses with gamma_g, gamma_b, lambda >= 0, let P_d be the average over units of the
    laws of (Z_i, gamma_b (B Z)_i, gamma_g (A Z)_i, lambda Z'_i) in R^4 with the L1 metric. Then W1 from P_d
    to the point mass at (1, gamma_b, gamma_g, lambda) is (1 + gamma_g + gamma_b + lambda)(1 - p).
- alias: eq_4_realized
  label: "Empirical exposure geometry (Eq. 4)"
  grade: side result
  back_translation: |
    For fixed assignments z and z' with entries at most 1, and share weights A and B whose columns also
    sum to one, the score is ((1 + gamma_g + gamma_b)(1 - mean z) + lambda (1 - mean z')) divided by
    1 + gamma_g + gamma_b + lambda. No condition on the normalizer or the grid signs is needed.
- alias: thm_4_1
  label: "Theorem 4.1"
  grade: matched
  back_translation: |
    Let P, Q be probability measures with finite first moments on a pseudometric Borel space, r
    L-Lipschitz, tau_d = integral of r dP, and |tau* - integral of r dQ| <= E. Then
    |tau_d - tau*| <= L W1(P, Q) + E, where W1 is the infimum over couplings of the expected distance.
    The bias appears as tau_d - tau*.
- alias: thm_4_1_W1
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    For probability measures P, Q with finite first moments and every L-Lipschitz r,
    |integral r dP - integral r dQ| <= L W1(P, Q). This is the transport step of the proof.
- alias: thm_4_1_coupling
  label: "Theorem 4.1"
  grade: side result
  back_translation: |
    For any measures P, Q, any coupling pi of them, and r L-Lipschitz and integrable under P and Q,
    |integral r dP - integral r dQ| <= L times the integral of d(x, y) dpi, in [0, infinity].
- alias: thm_4_2
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    On a Polish (pseudo)metric Borel space, for probability measures P, Q with finite first moments and
    L >= 0, L W1(P, Q) is the greatest element of {|integral r dP - integral r dQ| : r L-Lipschitz}:
    it bounds every member and is attained.
- alias: thm_4_2_signed
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Under the same hypotheses, L W1(P, Q) is the greatest element of the signed gaps
    {integral r dP - integral r dQ : r L-Lipschitz}. The class is closed under negation, so this is
    equivalent to the absolute-value display.
- alias: thm_4_2_bias
  label: "Theorem 4.2"
  grade: matched
  back_translation: |
    Under the same hypotheses and E >= 0, L W1(P, Q) + E is the greatest element of
    {|integral r dP - integral r dQ - Delta| : r L-Lipschitz, |Delta| <= E}, and is attained.
- alias: thm_4_2_iSup
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On a second-countable, standard Borel pseudometric space, for probability measures with finite
    first moments, W1(P, Q) = sup over 1-Lipschitz f of (integral f dP - integral f dQ), in
    [0, infinity]. No attainment is claimed. This is the duality representation the proof starts from.
- alias: thm_4_2_le
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for probability measures with finite first moments and L >= 0,
    L W1(P, Q) is an upper bound of the signed gaps over L-Lipschitz r. Upper-bound half only.
- alias: thm_4_2_dirac_right
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for a probability P with finite first moment, any point y, and
    L >= 0, L W1(P, delta_y) is the greatest element of {integral r dP - r(y) : r L-Lipschitz}.
- alias: thm_4_2_dirac_left
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for a probability Q with finite first moment, any point x, and
    L >= 0, L W1(delta_x, Q) is the greatest element of {r(x) - integral r dQ : r L-Lipschitz}.
- alias: thm_4_2_bias_le
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for probability measures with finite first moments, L >= 0 and
    any real E, L W1(P, Q) + E is an upper bound of
    {|integral r dP - integral r dQ - Delta| : r L-Lipschitz, |Delta| <= E} (empty when E < 0).
- alias: thm_4_2_bias_dirac_right
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for a probability P with finite first moment, any point y,
    L >= 0 and E >= 0, L W1(P, delta_y) + E is the greatest element of
    {|integral r dP - r(y) - Delta| : r L-Lipschitz, |Delta| <= E}.
- alias: thm_4_2_bias_dirac_left
  label: "Theorem 4.2"
  grade: side result
  back_translation: |
    On any pseudometric Borel space, for a probability Q with finite first moment, any point x,
    L >= 0 and E >= 0, L W1(delta_x, Q) + E is the greatest element of
    {|r(x) - integral r dQ - Delta| : r L-Lipschitz, |Delta| <= E}.
- alias: prop_4_3
  label: "Proposition 4.3"
  grade: matched
  back_translation: |
    Let D be a pseudometric space, C a nonempty finite subset with every d in D within eta of some
    point of C, and R : D -> R any L_D-Lipschitz function. Then min over C of R <= inf over D of R
    + L_D eta. The infimum is genuine: R is bounded below under these hypotheses.
- alias: prop_4_3_lipschitz
  label: "Proposition 4.3"
  grade: side result
  back_translation: |
    For a nonempty finite set U and R(., theta) L_D-Lipschitz for every theta in U,
    d -> max over theta in U of R(d, theta) is L_D-Lipschitz.
- alias: prop_4_4
  label: "Proposition 4.4"
  grade: matched
  back_translation: |
    With surrogate(g, x) = w_g gamma g + (the five non-geometry weighted scores of x), w_g > 0,
    g2 < g1, any real gamma and any scores x1, x2: surrogate(g2, x2) < surrogate(g1, x1) if and only if
    gamma > (nongeo(x2) - nongeo(x1)) / (w_g (g1 - g2)).
- alias: prop_4_4_surrogate
  label: "Proposition 4.4"
  grade: side result
  back_translation: |
    If w_g >= 0 and the geometry score of x is at most gamma g, then the planning risk of x is at most
    the surrogate w_g gamma g + nongeo(x).
- alias: prop_4_4_risk_order
  label: "Proposition 4.4"
  grade: side result
  back_translation: |
    For every gamma > 0 there are nonnegative weights with w_g > 0, coefficients g2 < g1, and component
    vectors x1, x2 with 0 <= G1 <= gamma g1 and 0 <= G2 <= gamma g2, such that the surrogate of
    (g2, x2) is below that of (g1, x1) while the risk of x1 is below the risk of x2.
- alias: thm_4_5
  label: "Theorem 4.5"
  grade: matched
  back_translation: |
    Let the catalog and ambiguity set be finite and nonempty, the weights nonnegative, all six
    component estimates within eps_k of their population values uniformly, eps_T the weighted sum of
    the eps_k, and dhat a minimizer of the empirical worst-case risk. Then (i) |Rhat - R| <= eps_T;
    (ii) Q(dhat) <= Q* + 2 eps_T; (iii) if every d with Q(d) != Q* has Q(d) - Q* above 2 eps_T then
    Q(dhat) = Q*; (iv) for every real kappa, every d in the empirical kappa-shortlist has
    Q(d) - Q* <= kappa + 2 eps_T; (v) every d with Q(d) = Q* is in the 2 eps_T-shortlist.
- alias: thm_4_5_eq_10
  label: "Theorem 4.5"
  grade: side result
  back_translation: |
    For nonnegative weights and component vectors a, b, eps with |a_k - b_k| <= eps_k for all six k,
    |risk(a) - risk(b)| <= risk(eps). This is the first step of the proof; the paper's eq. (10) is the
    definition of eps_T.
- alias: thm_4_5_eq_11
  label: "Theorem 4.5"
  grade: matched
  back_translation: |
    For any set of designs and a finite nonempty ambiguity set, if |Rhat - R| <= eps everywhere and
    dhat minimizes the empirical worst-case risk, then Q(dhat) - Q(d) <= 2 eps for every d.
- alias: thm_4_5_recovery
  label: "Theorem 4.5"
  grade: matched
  back_translation: |
    For finite nonempty catalog and ambiguity set with |Rhat - R| <= eps, and dhat an empirical
    minimizer: if every d with Q(d) != Q* has Q(d) - Q* > 2 eps, then Q(dhat) = Q*.
- alias: thm_4_5_shortlist
  label: "Theorem 4.5"
  grade: matched
  back_translation: |
    For finite nonempty catalog and ambiguity set with |Rhat - R| <= eps, every real kappa and every d
    with Qhat(d) <= min Qhat + kappa: Q(d) - Q* <= kappa + 2 eps.
- alias: thm_4_5_coverage
  label: "Theorem 4.5"
  grade: matched
  back_translation: |
    For finite nonempty catalog and ambiguity set with |Rhat - R| <= eps, every d with Q(d) = Q*
    satisfies Qhat(d) <= min Qhat + 2 eps.
- alias: lemma_B_1
  label: "Lemma B.1"
  grade: matched
  back_translation: |
    For any sets of designs and mechanisms and any real six-component vectors q(d, theta), if d0 minimizes
    the weighted sum of q(., theta) over designs for every theta and every nonnegative weight vector, then
    each component of q(d0, theta) is at most that of q(d, theta), for every d and theta.
    Nonnegativity of q, which the paper assumes, is not needed.
```

## Proof sketches

```yaml
- label: "Definition 2"
  sketch: |
    A definition, with nothing to prove. `risk w x` is the linear form `w.g * x.G + nonGeo w x` in
    six real scores (`Components`, `Weights`), where `nonGeo` collects the five non-geometry terms.
    The geometry score `G` stands where Definition 2 writes the bias score, as in eq. (7), and
    nonnegativity of the weights is assumed only by the theorems that need it (`Weights.Nonneg`).
- label: "Definition 3"
  sketch: |
    A definition, with one fact proved about it. `IsRobustTarget R feas U d` says that `d` is feasible and
    minimizes `worstRisk R U`, the supremum over `U` in the extended reals. Over a finite nonempty
    ambiguity set that supremum is the maximum `robustRisk R d` (`worstRisk_univ`), and over a finite
    nonempty catalog minimizing it means `robustRisk R d = optRisk R` (`isRobustTarget_univ_iff`), which
    is how Theorem 4.5 refers to an optimal design.
- label: "Empirical exposure geometry (Eq. 4)"
  sketch: |
    On `[0, 1]` each bracket `|1 − x|` is `1 − x`, and a share with nonnegative weights summing to one stays
    in `[0, 1]` (`IsShare.share_le_one`), so unit `i`'s gap is linear in the assignment
    (`exposureGap_eq`). Each coordinate has mean `p`, so the gap has mean `(1 + γ_g + γ_b + λ)(1 − p)`
    (`integral_exposureGap`), and the normalizer cancels (`integral_empiricalGeometry`). For the
    population term, `W1` to a point mass is the mean distance to it (`W1_dirac_right`), and the `L¹`
    distance from a feature to launch is the same gap (`dist_exposureFeature`), which gives
    `W1_designExposure`. For one draw, exchanging the two sums shows that shares with unit column sums
    average to the treated fraction (`empiricalGeometry_eq_of_balanced`).
- label: "Theorem 4.1"
  sketch: |
    For any coupling `π` the gap `∫ r dP − ∫ r dQ` is `∫ (r x − r y) dπ`, at most `L` times the
    transport cost (`enorm_integral_sub_le_coupling`). Taking the infimum over couplings, which
    are nonempty by the product measure, gives `L W1(P, Q)`, finite under finite first moments
    (`W1_lt_top`, `integrable_of_lipschitzWith`). The bias bound `abs_bias_le` adds `E` by the
    triangle inequality. Only weak duality is used. Unbiasedness serves only to identify the
    bias with `τ_d − τ⋆`; the load is on the separate assumption `τ_d = ∫ r dP`, which a
    treated-minus-control estimator need not satisfy.
- label: "Theorem 4.2"
  sketch: |
    The upper bound is Theorem 4.1. For attainment, the folder's `W1` equals TauCeti's
    `wassersteinEDist 1` (`W1_eq_wassersteinEDist_one`), and PaperLib's
    `exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one` gives a 1-Lipschitz `f`
    attaining it on a Polish space, which is scaled by `L` (`isGreatest_lipGaps`,
    `isGreatest_absLipGaps`). The residual version takes `ΔE = −E` (`add_mem_biasGaps`), and
    `W1_eq_iSup` is `TauCeti.wassersteinEDist_one_eq_iSup`. When one measure is a Dirac mass no
    duality theorem is needed: `r = L dist(·, y)` attains the bound (`W1_dirac_right`).
- label: "Proposition 4.3"
  sketch: |
    Every design `d` has a catalog point `d'` within `η`, so the catalog minimum is at most
    `R d' ≤ R d + L_D η`. Hence the minimum minus `L_D η` is a lower bound of `R`, and therefore
    of its infimum (`finiteCatalog_le`); this replaces the paper's near-minimizer argument.
    `lipschitzWith_sup'` shows that a maximum over a finite nonempty set of `L_D`-Lipschitz risks
    is `L_D`-Lipschitz, a step the paper states inside its proof.
- label: "Proposition 4.4"
  sketch: |
    The denominator `w_g (g₁ − g₂)` is positive, so clearing it (`div_lt_iff₀`) turns the threshold
    condition into the comparison of the two surrogates, in both directions (`surrogate_lt_iff`), as in the
    paper's appendix proof. Separately, `risk_le_surrogate` multiplies `Ḡ ≤ γ g` by `w_g ≥ 0`. The
    surrogates need not order the risks: with geometry scores `0` and `γ/2` and coefficients `1` and `1/2`
    the two orders are opposite (`surrogate_order_ne_risk_order`).
- label: "Theorem 4.5"
  sketch: |
    Each weighted component error is bounded and the six bounds are summed, giving
    `|R̂ − R| ≤ ε_T` (`abs_risk_sub_le`), and the bound passes to maxima over mechanisms
    (`abs_robustRisk_sub_le`). Comparing `Q(d̂)`, `Q̂(d̂)`, `Q̂(d)`, and `Q(d)` gives excess risk at
    most `2 ε_T` (`excess_le`), and exact recovery follows by contradiction with the margin. The
    shortlist regret bound compares with a true optimum, and coverage compares with an empirical
    minimizer, so every optimal design is shortlisted at `2 ε_T`, not only one
    (`mem_shortlist_of_opt`). `robustSelector` assembles these from componentwise errors.
- label: "Lemma B.1"
  sketch: |
    Apply the hypothesis to the six unit weight vectors. Each reduces the weighted sum to one component,
    which gives the six inequalities (`componentwise_le_of_forall_weights`). This is the paper's argument;
    nonnegativity of the scores is not used.
```
