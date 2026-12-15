# Proof check: limits of design-based inference under interference (Basse & Airoldi)

**Date:** 2026-09-30
**Source:** Basse & Airoldi, "Limitations of design-based causal inference and A/B
testing under arbitrary and network interference", *Sociological Methodology*
48(1):136–151 (2018), doi:10.1177/0081175018782569; arXiv:1705.05752, LaTeX
`paper_both.tex`:

- §2: Assumption 1 (bounded outcomes), Definition 1 (unbiasedness), Theorem 1,
  Proposition 1, Example 2, Theorem 2 and the remark after it; the §2.2 variance
  bound under no interference;
- §3: Assumption 3 (`k`-local interference), the HT estimator, Proposition 2
  (variance under the Bernoulli design), Example 3 (Erdős–Rényi networks);
- §4: Proposition 3 (average primary effect, §4.1), effective treatments and
  informative sets (§4.2), eq. (5) and Tables 1–2 (§4.3);
- the technical appendix: proofs of Theorems 1–2 and Propositions 1–3, the
  derivations for Example 3 and for §4.

(The appendix restates results under continued numbers, Theorem 3, Proposition 4, Theorem 4,
Proposition 5 and Proposition 6; below, "Proposition 2" is the §3 variance proposition and
"Proposition 3" the §4.1 one, as in the main text. Equation numbers are v1's: (1) the difference in
means, (2) the exposed sets, (4) the reference group, (5) `Fᵢ = 1/Eᵢ`.)

Read from: LaTeX source (arXiv 1705.05752v1, `paper_both.tex`; v1 is the only arXiv version)

The first version of this note (commit `5e6c7144` in `jrnold-projects`, 2026-10-01) already names
"LaTeX `paper_both.tex`", the single TeX file of the v1 e-print, so the paper was read from the
LaTeX. Where that copy was kept is not recorded, and no transcript of the session survives. The
M41b additions (2026-12-06) read sections of the same LaTeX through the arXiv MCP server. The copy
in `~/data/experiment-lib/papers/1705.05752/src/` was downloaded on 2026-12-14. On that date every
finding below that depends on a printed symbol was checked against it, and all hold, with two
corrections to the labels. First, the equation numbers this note and the Lean used ("estimator
(2)", "eq. (7)", "eq. (8)") were not v1's: v1 prints the difference in means as (1), the
reference-group equation as (4), and `Fᵢ = 1/Eᵢ` as (5); its (7) and (8) are displays inside
the appendix proof of Proposition 1. All were changed to v1's numbers on 2026-12-14, including
the tag "Equation (5)", now "Equation (5)" (alias names `eq_8_*` kept).
Second, the appendix's counters continue rather than restart: the restatements print as Theorem 3,
Proposition 4, Theorem 4, Proposition 5, and Proposition 6, and duplicated `\label`s make the main
text's cross-references print those numbers too ("Theorem 3 and Proposition 4 formalize ...").
This note and the outline use the main-text numbers.

**Method.**

- **Read by hand:** every statement and proof listed above.
- **Numerical checks:** exact enumeration in `tests/test_exact_basse_airoldi.py`
  (designs and, for Example 3, Erdős–Rényi graphs enumerated in full, in
  `fractions.Fraction`).
- **Lean (M21):** `lean/ClusterSel/ReferenceGroups.lean` and
  `lean/ClusterSel/ErdosRenyi.lean` (paper-independent), `BasseAiroldi.lean` (§2,
  §4.1) and `BasseAiroldiNetwork.lean` (§3, §§4.2–4.3).
- **Lean (M41b):** `BasseAiroldiAsymptotic.lean`, the asymptotic claims: §2.2's
  `O(1/N)` variance and Table 2's limits.

## Summary

  | Claim                                                                      | Kind                             | Verdict                                                                                                                                                                                                                                |
  | -------------------------------------------------------------------------- | -------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Theorem 1 (no unbiased estimator if `P(A) = P(B) = 0`)                     | impossibility                    | **True** (`not_unbiasedOn_of_Pr_eq_zero`); for the ATE it is an iff (`exists_unbiased_gate_iff_arbitrary`)                                                                                                                                   |
  | Proposition 1 (BD: only additive estimands, and their unbiased estimators) | impossibility + characterization | **True** (`unbiasedOn_additive_iff`); the "only additive" half holds under **every** design (`estimand_additive_of_unbiasedOn`)                                                                                                               |
  | Example 2 (the only unbiased estimator of `Ȳ(A) − Ȳ(B)` under BD)          | example                          | **Off by `2ᴺ`**: the printed estimator has mean `τ/2ᴺ` (`not_unbiasedOn_gateEstPrinted`)                                                                                                                                               |
  | Theorem 2 (`MSE ≥ M²/8` for some outcomes, CRD or BD)                      | no design-based guarantee        | **True for CRD** (with `M²/4`) and **for BD when `N ≥ 2`**; **false for BD with `N = 1`** (`mse_lower_bound_fails_bd_one`). The proof covers only estimators constant off `{A, B}`; a corrected proof covers all (`mse_lower_bound`) |
  | "no consistent estimator under arbitrary interference"                     | no design-based guarantee        | **True**, with a probability bound the paper doesn't state (`prob_error_lower_bound`, `no_consistent_gate_estimator`)                                                                                                                  |
  | Remark: `Ȳ(A) − Ȳ(B)` is onto `[0, M]`                                     | side remark                      | **False** under Assumption 1's strict bounds (the range is `(−M, M)`); harmless, see `gate_error_lower_bound`                                                                                                                          |
  | §2.2: `Var(DIM) ≤ 4M²/(N − 1)` under no interference                       | positive (classical)             | **The last step needs `N_A = N_B`** (`paper_step_le_four_iff`). Corrected: `Var ≤ N M²/(4(N − 1))·(1/N_A + 1/N_B)` (`var_dim_noInt_le`). The printed bound holds when `N² ≤ 16 N_A N_B` (`var_dim_noInt_le_printed`) and fails for `N_A = 1`, `N ≥ 28` (`var_dim_printed_bound_fails`) |
  | §2.2: "variance of order `O(1/N)`"                                         | positive (classical)             | **Needs balance**: `O(1/N)` if `cN ≤ N_A ≤ (1 − c)N` (`var_diffInMeans_isBigO`); with `N_A = 1` the variance is `M²/16` for every `N` (`var_dim_rate_fails_unbalanced`)                                                                    |
  | Proposition 2 (variance of the `k`-local HT under BD)                      | exact formula                    | **True** as printed (`var_htExp_grpExp_eq`)                                                                                                                                                                                            |
  | Example 3, `E_G Var` for `G(N, p)`, appendix closed form                   | exact formula                    | **Corrected** (`E_er_hGrp`): the appendix's final `h_N` drops `(N−1)/N` on the pair terms, so its exact sandwich fails (`N = 2`, `p = 1`: `8C²`, printed `12C²`); the main-text display has a stray `N(N−1)/2` |
  | Example 3, sparse `p < 1/N`: `E_G Var = O(1/N)`                            | positive                         | **True** (`E_var_htExp_le_sparse`: `≤ 41M²/N`)                                                                                                                                                                                               |
  | Example 3, dense `p ≥ 1/√N`: `E_G Var ≥ 4e^{(N−1)/√N}K²/N`                 | no design-based guarantee        | **False** (`E_var_htExp_printed_dense_fails`, `N = 36`); corrected to `4K²e^{√N−1}/N` (`E_var_htExp_ge_dense`), so the conclusion stands                                                                                             |
  | Proposition 3 (primary effect, BD)                                         | characterization                 | **True** in the main text (`unbiasedOn_primaryEffect_iff`); the appendix restatement drops the `1/N` and has mean `N·θ`                                                                                                                         |
  | Eq. (5), `Fᵢ = 1/Eᵢ` under BD; Table 1                                     | counting                         | **True** (`fraction_informative`)                                                                                                                                                                                                      |
  | Table 2 (`E_G Eᵢ`, `E_G Fᵢ` under `G(N, p)`)                               | exact formula                    | **True** (`E_er_effective`, `E_er_fraction`)                                                                                                                                                                                           |
  | Table 2 limits (`2e`, `1/(2√e)` at `p = 1/N`; `∞`, `0` at `p = 1/√N`)      | asymptotic                       | **True** (`tendsto_E_card_effTreat_sparse`, `tendsto_E_infoSet_frac_sparse`, `tendsto_E_card_effTreat_dense`, `tendsto_E_infoSet_frac_dense`); the appendix's dense-case approximations are off by constant factors `e^{−1/2}`, `e^{−1/8}`, which the limits don't see |

## Paper outline

Reconstructed from the v1 LaTeX on 2026-12-14, after the Lean was written (this template
postdates the formalization), so it is not the frozen pre-Lean outline the guide asks for.
Statements are verbatim from `paper_both.tex`, with the paper's macros (see `symbols`). Labels
are the ones `Paper.lean` tags; results without a theorem number take the section or a
description.

```yaml
estimand: |
  \theta(\A,\B) = g(\VYA, \VYB), chiefly the average total treatment effect
  \theta(\A,\B) = \overline{Y}(\A) - \overline{Y}(\B); in Section 4.1 the average primary causal
  effect \theta = \frac{1}{N} \sum_i Y_i(Z_i=A, \Z_{-i}=\B)
settings:
  arbitrary-interference:
    random: "the assignment vector Z only"
    fixed: "the potential outcomes Y_i(Z) for every unit i and every Z in {A, B}^N, unrestricted across assignments"
    law: "a design R: the Bernoulli design (each unit to A or B independently with probability 1/2), the completely randomized design (N_A of N units to A), the conditional Bernoulli design (the Bernoulli design without Z = A and Z = B), or, in Theorem 1, any design with P(Z = A) = P(Z = B) = 0"
    results: ["Assumption 1", "Example 1", "Definition 1", "Theorem 1", "Proposition 1", "Example 2", "Theorem 2", "Remark after Theorem 2", "Consequence of Theorem 2", "§2.2 difference in means under interference", "Average primary causal effect", "Proposition 3"]
  no-interference-crd:
    random: "the assignment vector Z only"
    fixed: "the potential outcomes Y_i(A), Y_i(B) of each unit (Assumption 2)"
    law: "complete randomization, N_A of the N units to A and N_B = N - N_A to B"
    results: ["Assumption 2", "Equation (1)", "§2.2 variance bound", "§2.2 rate"]
  local-interference-bd:
    random: "the assignment vector Z only"
    fixed: "the network (so the neighborhoods or reference groups) and potential outcomes that respect it"
    law: "the Bernoulli design with probability 1/2"
    results: ["Assumption 3", "Equation (2)", "Proposition 2", "Equation (4)", "Informative set", "Equation (5)"]
  erdos-renyi:
    random: "the network G and the assignment Z, independent; the variance is over Z given G and is then averaged over G"
    fixed: "potential outcomes with K strictly below every Y_i(Z) and every Y_i(Z) strictly below M"
    law: "G an Erdos-Renyi graph ER(N, p); Z from the Bernoulli design with probability 1/2; k = 1"
    results: ["Example 3 (closed form)", "Example 3 (sparse)", "Example 3 (dense)", "Table 2"]
results:
  - label: "Assumption 1"
    kind: assumption
    source: own
    statement: |
      [bounded outcomes] There exists $M$ such that for all $N$:
      \begin{equation*}
        0 < Y_i(\Z) < M \quad \forall \,\, i = 1,\ldots N
      \end{equation*}
    inherits: []
    depends_on: []
    readings:
      - choice: "whether the bound is for every assignment and whether it is strict"
        reading: "0 strictly below Y_i(Z) strictly below M for every unit and every Z, with M not depending on N"
        evidence: "the display is written for Y_i(Z) with strict inequalities, and 'for all N' precedes it"
  - label: "Example 1"
    kind: definition
    source: own
    statement: |
      The most popular estimand in causal inference is the average total treatment effect
      \citep{imbens2015causal}:
      \begin{equation*}
        \theta(\A,\B) = \overline{Y}(\A) - \overline{Y}(\B)
      \end{equation*}
      but our results are stated in greater generality.
    inherits: []
    depends_on: []
    readings:
      - choice: "what Ybar(A) averages"
        reading: "Ybar(A) = (1/N) sum_i Y_i(A), the mean outcome when every unit gets A"
        evidence: "Section 2.2 writes the same estimand as (1/N) sum_i (Y_i(A) - Y_i(B))"
  - label: "Definition 1"
    kind: definition
    source: own
    statement: |
      Let $\theta(\A,\B) = g(\VYA,\VYB)$ be the estimand of interest. An estimator
      $\hat{\theta}(Z)$ is said to be unbiased if:
      \begin{equation*}
        \sexp[\hat{\theta}(\Z)] = \theta(\A,\B)
      \end{equation*}
      for all values of the potential outcomes $\{\VYZ\}_\Z$ (the expectation being taken with
      respect to the assignment mechanisms).
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "the range of 'all values of the potential outcomes'"
        reading: "all potential outcomes allowed by the section's assumptions (Assumption 1 under arbitrary interference)"
        evidence: "Assumption 1 is introduced 'to avoid pathological cases' as a standing assumption, and Theorem 2 quantifies over 'potential outcomes satisfying Assumption 1'"
      - choice: "what an estimator may depend on"
        reading: "a function of the realized assignment Z and the observed outcomes Y(Z)"
        evidence: "estimators are written theta-hat(Z); Proposition 1's term C(Z) depends on Z, and estimator (1) uses the indicators of Z_i"
  - label: "Assumption 2"
    kind: assumption
    source: own
    statement: |
      [No interference]
      \begin{equation*}
        Y_i(\Z) = Y_i(Z_i) \quad \forall \,\, i=1, \ldots, N
      \end{equation*}
    inherits: []
    depends_on: []
    readings: []
  - label: "Equation (1)"
    kind: definition
    source: own
    statement: |
      \begin{equation}\label{eq:basic-estimator}
        \hat{\theta}(\Z) = \frac{1}{N_A} \sum_i^N \iv(Z_i=A) Y_i(\Z) - \frac{1}{N_B} \sum_i^N \iv(Z_i=B) Y_i(\Z)
      \end{equation}
    inherits: []
    depends_on: []
    readings:
      - choice: "the number of this display"
        reading: "v1 prints it as (1); the note and the Lean called it 'estimator (2)' until 2026-12-14"
        evidence: "the equation counter in paper_both.tex and the v1 PDF (Zotero E9K49XBQ, page 8)"
  - label: "§2.2 variance bound"
    kind: result
    source: own
    statement: |
      can easily be shown to be unbiased for $\theta(\A,\B)$ under the \CRD. [...] and the
      variance is (see e.g \cite{imbens2015causal} chapter 6):
      \begin{flalign*}
        \svar[\hat{\theta}] &= \frac{V_A}{N_A} + \frac{V_B}{N_B} -  \frac{V_\theta}{N}\\
         &\leq \frac{1}{N_A}\frac{1}{N-1} \sum_i (Y_i(\A) - \overline{Y}(\A))^2 \\
         &+ \frac{1}{N_B}\frac{1}{N-1} \sum_i (Y_i(\B) - \overline{Y}(\B))^2 \\
        &\leq \frac{1}{N_A(N-1)}NM^2 + \frac{1}{N_B(N-1)}NM^2\\
        &\leq \frac{4M^2}{N-1}
      \end{flalign*}
      where the terms $V_A$, $V_B$, and $V_\theta$ are defined in appendix.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (1)"]
    readings:
      - choice: "the variance divisors"
        reading: "V_A, V_B, V_theta use the divisor N - 1"
        evidence: "the appendix's 'Variance terms in Section 2' defines them with 1/(N-1)"
      - choice: "the range of N_A"
        reading: "any 0 below N_A below N, as the CRD is defined with a fixed N_A and no balance is stated"
        evidence: "N_A is free in the setup of Section 2.1; the last step needs N_A = N_B (the note's finding, not a reading)"
  - label: "§2.2 rate"
    kind: result
    source: own
    statement: |
      So under Assumption~\ref{bounded-outcomes} and Assumption~\ref{no-interference} there
      exists an unbiased estimator, with variance of order $O(1/N)$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["§2.2 variance bound"]
    readings:
      - choice: "the sequence of designs along which N grows"
        reading: "complete randomization with N_A and N_B unrestricted, the reading under which the display above is used"
        evidence: "the sentence follows the bound 4M^2/(N-1), which is stated for any N_A; under the existential reading (some N_A, e.g. balanced) the claim is true, under this one it needs balance (the note's finding)"
  - label: "§2.2 difference in means under interference"
    kind: result
    source: own
    statement: |
      Under arbitrary interference, the outcome for unit $i$ depends on the entire assignment
      vector $\Z$, not just on its own assignment $Z_i$. We show in this section that not only is
      the estimator in Equation~\eqref{eq:basic-estimator} biased, but that unbiased estimators
      (in the sense of Definition~\ref{def:unbiased}) simply do not exist for a wide class of
      designs which includes both the \CRD and the \CBD
    inherits: ["Assumption 1"]
    depends_on: ["Equation (1)", "Definition 1", "Theorem 1"]
    readings:
      - choice: "the meaning of 'biased'"
        reading: "under complete randomization, some potential outcomes satisfying Assumption 1 give estimator (1) a mean different from the average total treatment effect"
        evidence: "Definition 1 makes unbiasedness a statement for all potential outcomes, so 'biased' is its negation"
  - label: "Theorem 1"
    kind: result
    source: own
    statement: |
      Consider any non-degenerate \footnote{This excludes estimands that are constant, i.e
      that don't depend on $\Y(\A)$ and $\Y(\B)$.} estimand $\theta(\A, \B)$, and any assignment
      mechanism $\R$ such that $\sprob_\R(\Z = \A) = \sprob_\R(\Z=\B) = 0$. There exists no
      unbiased estimator of $\theta(\A,\B)$ under $\R$.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "non-degenerate"
        reading: "g is not constant on the potential outcomes allowed by Assumption 1"
        evidence: "the footnote and the appendix restatement ('that is not constant'); the proof uses only two allowed outcome vectors with different values of g"
      - choice: "the designs the proof names"
        reading: "'Both CRD and CRB' in the proof means the CRD and the CBD"
        evidence: "the main text names the CRD and the CBD as the designs with P(Z = A) = P(Z = B) = 0; CRB is a typo"
  - label: "Proposition 1"
    kind: result
    source: own
    statement: |
      Consider the Bernoulli Design. If the estimand is of additive form
      $\theta(\A,\B) = \theta_1(\A) + \theta_2(\B)$, then unbiased estimators are of the form
      \begin{equation*}
        \hat{\theta}(\Z) = C(\Z) + 2^N \iv(\Z = \A)\theta_1(\A) + 2^N\iv(\Z = \B)\theta_2(\B)
      \end{equation*}
      where $C(\Z)$ does not depend on any potential outcomes \footnote{This term may incorporate
      covariates, as with \textit{model-assisted} estimators. In the absence of external
      information, we focus on the case $C(\Z) = 0$.} and satisfies:
      \begin{equation*}
        \sum_{\Z\in\mathcal{Z}} C(\Z) = 0
      \end{equation*}
      For other types of estimands $\theta(\A,\B)$, there exist no unbiased estimators.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: "whether 'are of the form' is a characterization"
        reading: "an estimator is unbiased if and only if it has this form, with C a function of Z alone summing to 0"
        evidence: "the proof derives the form from unbiasedness, and any estimator of the form has mean theta_1 + theta_2 under the Bernoulli design"
      - choice: "theta_1(A) and theta_2(B)"
        reading: "theta_1(A) = g_1(Y(A)) and theta_2(B) = g_2(Y(B)), functions of the all-A and all-B outcome vectors"
        evidence: "the proof's first line: 'we use the notation theta_1(A) = g_1(Y(A))'"
      - choice: "g_1(Y(B)) in the proof's final display"
        reading: "g_2(Y(B)); the printed g_1 is a typo (the note's nit)"
        evidence: "the line before derives g-hat(Y(B)) = C_2 + |Z| g_2(Y(B))"
  - label: "Example 2"
    kind: result
    source: own
    statement: |
      Consider the following estimand:
      \begin{equation*}
        \theta(\A, \B) = \overline{Y}(\A) - \overline{Y}(\B)
      \end{equation*}
      and let $0 < N_1 < N$. $\theta(\A,\B)$ has the additive form of
      Proposition~\ref{prop:bias-extended} with $\theta_1(\A) = \overline{Y}(\A)$ and
      $\theta_2(\B) = -\overline{Y}(\B)$, so under \BD and in the absence of external
      information (that is, setting $C(\Z) = 0$ for all $\Z$), the only unbiased estimator
      of $\theta(\A, \B)$ is:
      \begin{equation*}
      \hat{\theta}(\Z) = \begin{cases}
        \overline{Y}(\A) & \mbox{ if } \Z = \A \\
        -\overline{Y}(\B) & \mbox{ if } \Z = \B \\
        0 & \mbox{otherwise}
      \end{cases}
      \end{equation*}
      Theorem~\ref{th:bias}, however, states there exist no unbiased
      estimators for this estimand under \CRD and \CBD, both of which
      assign zero probability to assignments $\A$ and $\B$.
    inherits: ["Assumption 1"]
    depends_on: ["Example 1", "Proposition 1", "Theorem 1"]
    readings:
      - choice: "'let 0 below N_1 below N'"
        reading: "a leftover from the CRD that plays no role under the Bernoulli design"
        evidence: "the example's estimator is for the Bernoulli design, which has no fixed N_1"
      - choice: "the displayed estimator against Proposition 1"
        reading: "as printed, without the factor 2^N that Proposition 1 gives (the note's finding: the printed estimator has mean theta/2^N)"
        evidence: "Proposition 1's form is C(Z) + 2^N I(Z = A) theta_1(A) + 2^N I(Z = B) theta_2(B)"
  - label: "Theorem 2"
    kind: result
    source: own
    statement: |
      Consider any estimand $\theta(\A,\B) = g(\VYA, \VYB)$, and suppose that $g$ is onto
      \footnote{see appendix for technical details} [0, M].
      Then for all sample size $N$ and estimator $\hat{\theta}(\Z)$ there exist potential
      outcomes satisfying Assumption~\ref{bounded-outcomes} such that:
      \begin{equation*}
        MSE(\hat{\theta}, \theta) \geq \frac{M^2}{8}
      \end{equation*}
      where the MSE is taken under \CRD or \BD.
      [Appendix restatement:] suppose that $g$ is onto the interval [0, M]. That is,
      \begin{equation*}
      \forall x \in [0,M], \, \exists \,\,\, \VYA, \VYB\, \quad s.t\quad g(\VYA, \VYB) = x
      \end{equation*}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "whether the outcome vectors that make g onto must satisfy Assumption 1"
        reading: "yes: for each x in [0, M] some Y(A), Y(B) with entries strictly between 0 and M give g = x"
        evidence: "the conclusion quantifies over 'potential outcomes satisfying Assumption 1', and the proof picks Y(A), Y(B) among them"
      - choice: "what the estimator may depend on"
        reading: "Z and the observed outcomes (Definition 1's reading)"
        evidence: "the main text writes theta-hat(Z); the proof's 'C = g-hat(Y)' treats it as a function of the outcomes only, which is the note's proof gap"
      - choice: "'for all sample size N'"
        reading: "every N of at least 1, and for the CRD every 0 below N_A below N"
        evidence: "no lower bound is stated; the BD step (|Z| - 2)/|Z| M^2/4 at least M^2/8 needs |Z| = 2^N of at least 4, so N = 1 fails (the note's finding)"
      - choice: "the CRD step '(C - g)^2 > M^2/4'"
        reading: "the bound holds with at least, not strictly greater: with g = M when |C - M| is at least M/2, C = M/2 gives (C - g)^2 = M^2/4 exactly"
        evidence: "the choice rule in the appendix proof; a new nit found on 2026-12-14, harmless since the theorem claims M^2/8"
  - label: "Remark after Theorem 2"
    kind: result
    source: own
    statement: |
      The condition on $g$ in Theorem~\ref{th:mse} can be relaxed, without affecting the main
      idea behind the theorem. It is useful to note that the difference in means estimand
      $\theta(\A, \B) = \overline{Y}(\A) - \overline{Y}(\B)$ satisfies this condition.
      [Appendix, Remark 2:] Note that the popular average total effect estimand satisfies the
      conditions of the theorem.
    inherits: ["Assumption 1"]
    depends_on: ["Theorem 2", "Example 1"]
    readings:
      - choice: "'this condition'"
        reading: "g onto [0, M] over outcomes satisfying Assumption 1"
        evidence: "Theorem 2's hypothesis; under Assumption 1's strict bounds Ybar(A) - Ybar(B) takes exactly the values in (-M, M), which misses M (the note's finding)"
  - label: "Consequence of Theorem 2"
    kind: result
    source: own
    statement: |
      Theorem~\ref{th:mse} states that under arbitrary interference, this is no longer the case:
      whether one is conducting a small study or a large scale experiment on a social network,
      no estimator will perform well for all values of the potential outcomes. A direct
      consequence of the theorem is that there exists no consistent estimator under arbitrary
      interference.
    inherits: ["Assumption 1"]
    depends_on: ["Theorem 2", "Definition 1"]
    readings:
      - choice: "the meaning of consistency"
        reading: "no sequence of estimators, under the CRD or the BD as N grows, has error tending to 0 in probability for every sequence of potential outcomes satisfying Assumption 1"
        evidence: "Section 2.1: 'Similar considerations apply to the concept of consistency', i.e. it must hold for all potential outcomes, as unbiasedness does"
  - label: "Assumption 3"
    kind: assumption
    source: own
    statement: |
      [k-local interference]
      \begin{equation*}
      Y_i(\Z) = Y_i(\Z_{\Ni_i^{(k)}})
      \end{equation*}
      where $\Z_{\Ni_i^{(k)}}$ denotes the sub vector of $\Z$ containing the assignments of the
      k-step neighbors of unit $i$.
    inherits: []
    depends_on: []
    readings:
      - choice: "whether unit i is in its own neighborhood"
        reading: "yes: N_i^(k) = {j : d(i, j) at most k} contains i"
        evidence: "the definition of the k-step neighborhood, with d(i, i) = 0"
  - label: "Equation (2)"
    kind: definition
    source: own
    statement: |
      \begin{equation}
        \calZ_i^{(k)}(\A) = \{\Z: \Z_{\Ni_i^{(k)}} = \A_{\Ni_i^{(k)}} \}
      \end{equation}
      where $\calZ_i^{(k)}(\B)$ is defined similarly. [...] Consider the following
      Horvitz-Thompson estimator for the average causal effect:
       \begin{flalign*}
         \hat{\theta}(\Z) &= \hat{\theta}_{\textbf{A}}(\Z) - \hat{\theta}_\textbf{B}(\Z) \\
         &= \frac{1}{N} \sum_i \frac{\iv(Z \in \calZ_i^{(k)}(\A))}{P(\Z\in \calZ_i^{(k)}(\A)} Y_i(\A) \\
         &- \frac{1}{N} \sum_i \frac{\iv(Z \in \calZ_i^{(k)}(\B))}{P(\Z\in \calZ_i^{(k)}(\B)} Y_i(\B)
      \end{flalign*}
    inherits: ["Assumption 3"]
    depends_on: []
    readings: []
  - label: "Proposition 2"
    kind: result
    source: own
    statement: |
      \begin{equation*}
        \svar[\hat{\theta}] = \svar[\hat{\theta}_{\textbf{A}}] + \svar[\hat{\theta}_{\textbf{B}}] - 2 \scov[\hat{\theta}_{\textbf{A}}, \hat{\theta}_{\textbf{B}}]
      \end{equation*}
      where:
      \begin{flalign*}
        \svar[\hat{\theta}_{\textbf{A}}] &= \frac{1}{N^2}\bigg[ \sum_i (2^{|\Ni^{(k)}_i|}-1) Y_i(\A)^2 \\
        &+ \sum_i\sum_{j\neq i}  (2^{|\Ni_i^{(k)}(\A) \cap \Ni_j^{(k)}(\A)|}-1) Y_i(\A) Y_j(\A)\bigg]
      \end{flalign*}
      and similarly for $\svar[\hat{\theta}_{\textbf{B}}]$, and:
      \begin{flalign*}
        \scov[\hat{\theta}_{\textbf{A}}, \hat{\theta}_{\textbf{B}}] &= -\frac{1}{N^2} \bigg[ \sum_i Y_i(\A) Y_i(\B) \\
        &+ \sum_i\sum_{j\neq i} Y_i(\A) Y_j(\B) \iv(|\Ni^{(k)}_i\cap\Ni^{(k)}_j|>0)\bigg]
      \end{flalign*}
    inherits: ["Assumption 3"]
    depends_on: ["Equation (2)"]
    readings:
      - choice: "the '(A)' in N_i^(k)(A) and N_j^(k)(A)"
        reading: "the plain neighborhoods: the exponent is |N_i^(k) intersect N_j^(k)|"
        evidence: "the proof computes P_ij(A, A) from |N_i^(k) intersect N_j^(k)| and its last display has no '(A)'"
      - choice: "the design"
        reading: "the Bernoulli design with probability 1/2"
        evidence: "'Under the Bernoulli Design, the variance has the following expression'; the proof uses P_i(A) = (1/2)^|N_i^(k)|"
  - label: "Example 3 (closed form)"
    kind: result
    source: own
    statement: |
      For this example, we will assume that:
      \begin{equation*}
        0 < K < \Y(\Z) < M
      \end{equation*}
      and will focus on the case where $k=1$. If we model the network as an Erdos-Renyi graph
      with probability $p$ of connection between nodes, we can show that:
      \begin{flalign*}
      \sexpg\bigg[\svar[\hat{\theta}]\bigg] &=  O\bigg(\frac{2(1+p)^{N-1} -1}{N}\\
      &+ (1+3p)(1+p^2)^{(N-2)} - 1 \\
      &+ \frac{1}{N} + \frac{N(N-1)}{2} (1 - (1-p)(1-p^2)^{N-2}) \bigg)
      \end{flalign*}
      [Appendix:] Since all the quantities are positive, it is easy to verify that:
      \begin{equation*}
        h_N(K) \leq E_\G(\svar(\hat{\theta})) \leq h_N(M)
      \end{equation*}
      [...] and so
      \begin{flalign*}
        h_N(C) &= 2 \bigg[  \frac{2(1+p)^{N-1} - 1}{N} C^2 \\
        &+  \bigg( (3p+1)(p^2 + 1)^{N-2} -1\bigg) C^2 \\
        &+ \frac{C^2}{N} \\
        &+  \bigg(1 - (1-p)(1-p^2)^{N-2} \bigg)C^2\bigg]
      \end{flalign*}
    inherits: []
    depends_on: ["Proposition 2", "Equation (2)"]
    readings:
      - choice: "the main text's factor N(N-1)/2 on the last term"
        reading: "a stray factor; the appendix has 1 (the note's nit)"
        evidence: "the appendix derivation of h_N; with N(N-1)/2 the sparse case would be O(N), not O(1/N)"
      - choice: "the appendix's pair terms"
        reading: "they drop a factor (N - 1)/N, which (2/N^2) times N(N - 1) pairs gives"
        evidence: "the first, unsimplified definition of h_N has 2/N^2 in front of double sums over j different from i"
      - choice: "whether outcomes may depend on the graph"
        reading: "yes, provided they satisfy 1-local interference on that graph and the bounds K and M"
        evidence: "the bounds are stated per outcome, and h_N(K) at most E_G Var at most h_N(M) uses only the bounds"
  - label: "Example 3 (sparse)"
    kind: result
    source: own
    statement: |
      if $p < \frac{1}{N}$, we have: $\sexpg\bigg[\svar[\hat{\theta}]\bigg] \leq O(1/N)$,
      [...] In this case, the expected variance of the estimator goes to zero if $p < 1/N$
    inherits: []
    depends_on: ["Example 3 (closed form)"]
    readings:
      - choice: "what the O(1/N) constant may depend on"
        reading: "only on M (uniform over graphs, outcomes, and p below 1/N)"
        evidence: "the appendix bounds E_G Var by h_N(M, p) at most h_N(M, 1/N), using that h_N is non-decreasing in p"
  - label: "Example 3 (dense)"
    kind: result
    source: own
    statement: |
      if $p \geq 1/\sqrt{N}$, we have:
      $\sexpg\bigg[\svar[\hat{\theta}]\bigg] \geq \frac{4e^{\frac{N-1}{\sqrt{N}}}}{N}K^2$,
      [...] but not if $p \geq 1 / \sqrt{N}$.
    inherits: []
    depends_on: ["Example 3 (closed form)"]
    readings:
      - choice: "a bound for each N, or asymptotically"
        reading: "a bound for each N, as displayed; the appendix reaches it through '(N - 1) log(1 + 1/sqrt N) = (N - 1)/sqrt N' as N grows"
        evidence: "the appendix's final display is a chain of inequalities; either way it fails, since the ratio of the two sides tends to e^(-1/2) (the note's finding)"
      - choice: "p at least 1/sqrt N (main text) against p strictly greater (appendix heading)"
        reading: "p at least 1/sqrt N"
        evidence: "the appendix sets p_N = 1/sqrt N itself"
  - label: "Average primary causal effect"
    kind: definition
    source: own
    statement: |
      For the rest of this section, consider treatment A to be an ``active treatment'', while
      treatment B is a ``control'' or ''no treatment'', and define the \textit{average primary
      causal effect}:
      \begin{equation*}
        \theta = \frac{1}{N} \sum_i Y_i(Z_i=A, \Z_{-i}=\B)
      \end{equation*}
    inherits: []
    depends_on: []
    readings: []
  - label: "Proposition 3"
    kind: result
    source: own
    statement: |
      Denote by $\Z^{(i)}$ the assignment such that $Z_i=A$ and $Z_j = B$ for all $j\neq i$.
      Under arbitrary interference, the only unbiased estimators of $\theta$ under the \BD are of
      the form:
      \begin{equation}\label{eq:unbiased-primary}
      \hat{\theta}(\Z) = C(\Z) + \frac{2^N}{N} \sum_i \iv(\Z = \Z^{(i)}) Y_i(\Z^{(i)})
      \end{equation}
      where $\sum_\Z C(\Z) = 0$.
    inherits: ["Assumption 1"]
    depends_on: ["Average primary causal effect", "Definition 1", "Proposition 1"]
    readings:
      - choice: "whether the form is a characterization"
        reading: "an estimator is unbiased if and only if it has this form, with C a function of Z alone"
        evidence: "as for Proposition 1, whose proof the appendix says this one follows"
      - choice: "the appendix restatement, with 2^N in place of 2^N/N"
        reading: "the main-text form; the restatement is a typo (the note's nit)"
        evidence: "the appendix proof ends with |Z|/N = 2^N/N"
  - label: "Equation (4)"
    kind: definition
    source: own
    statement: |
      This concept can be generalized by defining the \textit{reference group} of user $i$
      \citep{manski2013identification} to be the smallest set of units
      $G_i \subset \{1, \ldots, N\}$ such that:
      \begin{equation}\label{eq:exposure}
        Y_i(\Z) = Y(\Z_{G_i}) \quad \forall \Z
      \end{equation}
      This generalizes Equation~\ref{no-interference} and suggests that $Z_{G_i}$, called the
      \textit{effective treatment} of unit $i$ [...], is more relevant than its treatment $Z_i$.
    inherits: []
    depends_on: []
    readings:
      - choice: "Y(Z_{G_i}) on the right"
        reading: "Y_i(Z_{G_i}): unit i's outcome depends on Z only through Z restricted to G_i"
        evidence: "the left side is Y_i(Z), and the no-interference case is G_i = {i}"
      - choice: "the number of this display"
        reading: "v1 prints it as (4); the note and Core/Model/ReferenceGroups.lean called it 'eq. (7)' until 2026-12-14"
        evidence: "the equation counter in paper_both.tex and the v1 PDF"
  - label: "Informative set"
    kind: definition
    source: own
    statement: |
      We thus define the \textit{informative set} for $Y_i(\Z)$:
      \begin{equation*}
        \calZ_i(\Z) = \{\Z'  \, : \, \Z'_{G_i} = \Z_{G_i} \quad and \quad \sprob_\R(\Z') > 0\}
      \end{equation*}
    inherits: []
    depends_on: ["Equation (4)"]
    readings: []
  - label: "Equation (5)"
    kind: result
    source: own
    statement: |
      Denote by $E_i = |\{\Z_{G_i}\}_\Z|$ the number of effective treatments for unit $i$ and
      $S_i(\Z) = |\calZ_i(\Z)|$ the size of the informative set for the outcome $Y_i(\Z)$. We
      call $F_i(\Z) = S_i(\Z) / |\calZ|$ the fraction of informative assignments for $Y_i(\Z)$.
      Under the Bernoulli Design, we show in Appendix that:
      \begin{equation}
        \forall \,i,\, \Z \quad F_i(\Z) = F_i  \quad \mbox{and} \quad E_i = \frac{1}{F_i}
      \end{equation}
      [...] Table~\ref{table:comparisons} illustrates this relation for different interference
      structures.
       \begin{tabular}{|c|c|c|c|}
       interference & no & 1-local & arbitrary\\
       $E_i$ & 2 & $2^{|\Ni_i|}$ & $2^N$ \\
       $F_i(\Z)$& $\frac{1}{2}$ & $\frac{1}{2^{|\Ni_i|}}$ & $\frac{1}{2^N}$ \\
       \end{tabular}
       \caption{Expected number of effective treatments and fraction of informative assignments
       for different interference structures, under the \BD}
    inherits: []
    depends_on: ["Equation (4)", "Informative set"]
    readings:
      - choice: "the label"
        reading: "v1 prints this display as (5); the label was 'Equation (8)' until 2026-12-14"
        evidence: "the equation counter in paper_both.tex and the v1 PDF; v1's (8) is a display in the appendix proof of Proposition 1"
      - choice: "'Expected number' in Table 1's caption"
        reading: "exact counts for a fixed network: G_i = {i}, the closed neighborhood N_i, and all units"
        evidence: "the appendix derives E_i = 2, 2^|N_i|, 2^N with no expectation"
  - label: "Table 2"
    kind: result
    source: own
    statement: |
      Applying these insights to Example~\ref{example:inconsistent},
      Table~\ref{table:comparisons-2} contrasts the behaviors of $\sexpg[E_i]$ and
      $\sexpg[F_i(\Z)]$ as $N \rightarrow \infty$ for sparser networks ($p = 1/N$) and denser
      networks ($p=1/\sqrt{N}$).
      \begin{tabular}{|c|c|c|}
       & p = 1/N & $p = 1/\sqrt{N}$ \\
      $\sexpg[E_i]$ & 2e & $\infty$ \\
      $\sexpg[F_i(\Z)]$ & $\frac{1}{2e^{1/2}}$ & 0\\
      \end{tabular}
      \caption{Asymptotic expected number of effective treatments and fraction of
      $\Z-exposed$ sets for the two different Erdos-Renyi specifications of
      Example~\ref{example:inconsistent}, under 1-local interference.}
    inherits: []
    depends_on: ["Equation (5)", "Example 3 (closed form)"]
    readings:
      - choice: "E_G[F_i(Z)] against 1/E_G[E_i]"
        reading: "the expectation of the fraction, (1 - p/2)^(N-1)/2"
        evidence: "the appendix computes E_G(S_i(Z))/|Z|; the two differ by Jensen's inequality"
      - choice: "'fraction of Z-exposed sets' in the caption"
        reading: "the fraction of informative assignments F_i(Z)"
        evidence: "the table's row is E_G[F_i(Z)], and the appendix computes it from S_i"
      - choice: "the appendix's dense-case approximations"
        reading: "the table's limits (infinity and 0) as printed; the intermediate 2e^((N-1)/sqrt N) and e^(-sqrt N/2)/2 are off by the constant factors e^(-1/2) and e^(-1/8) (the note's nit)"
        evidence: "(N - 1) log(1 + 1/sqrt N) = sqrt N - 1/2 + o(1) and (N - 1) log(1 - 1/(2 sqrt N)) = -sqrt N/2 - 1/8 + o(1)"
symbols:
  - name: "A and B in bold (macros A, B)"
    meaning: "the all-A and all-B assignment vectors; Z = A means every unit gets A"
  - name: "Y(A), Y(B) in bold (macros VYA, VYB)"
    meaning: "the vectors of all N outcomes at the all-A and all-B assignments"
  - name: "E_R, V_R, Cov_R (macros sexp, svar, scov) and E_G (sexpg)"
    meaning: "expectation, variance, and covariance over the design R; E_G is over the random graph"
  - name: "I (macro iv)"
    meaning: "the indicator function"
  - name: "N_i^(k) (macro Ni)"
    meaning: "the k-step neighborhood of unit i, which contains i; for k = 1 the closed neighborhood, so |N_i| = d_i + 1"
  - name: "|Z| (calZ)"
    meaning: "the number of assignments, 2^N"
  - name: "N_1 in Example 2"
    meaning: "the number treated under the CRD (N_A elsewhere); unused under the Bernoulli design"
  - name: "theorem numbers in the appendix"
    meaning: "the counters continue: the appendix restatements print as Theorem 3, Proposition 4, Theorem 4, Proposition 5, Proposition 6, and the main text's cross-references to Theorem 1 and Proposition 1 print as Theorem 3 and Proposition 4 because of duplicated labels; this outline uses the main-text numbers"
```

## Setting and conventions

Units `U`, `N = |U|`; treatment `A` is `true`, `B` is `false`. A schedule is
`μ : U → (U → Bool) → ℝ` (the `Estimator.lean` convention). A design is any
`FiniteDesign Ω` with a unit-level assignment map `a : Ω → U → Bool`. An estimator
`T : Ω → (U → ℝ) → ℝ` sees the design point and the observed vector
`(μ i (a ω))ᵢ` and nothing else. Unbiasedness is B&A Definition 1: `E T = θ(μ)` for
**every** schedule in a class (`UnbiasedOn`); the classes are "outcomes in a set `𝒴`"
(arbitrary interference, Assumption 1 is `𝒴 = (0, M)`) and "respects reference
groups `G`" (`RespectsGroups`: `μ i z` depends on `z` only through `z|_{G i}`,
B&A eq. (4); `G i = {i}` is no interference, the `k`-hop ball is Assumption 3,
`G i = univ` is arbitrary interference). BD is `design (C := U) (1/2)`; CRD is
Causalean's `completeRandomization` with `a S = (i ∈ S)`.

The paper writes estimators as `ĝ(Y(Z))`, a function of the observed outcomes only.
In design-based practice (and in the paper's own `C(Z)` terms) they may also depend on
`Z`; the formalization allows this throughout, and it matters for Theorem 2 (below).

## 1. Theorem 1: true, and an iff for the ATE

**Statement checked.** Any design with `P(Z = A) = P(Z = B) = 0` and any estimand
`g(Y(A), Y(B))` that is non-constant on outcomes in `𝒴`: no estimator is unbiased
over all schedules with outcomes in `𝒴` (`not_unbiasedOn_of_Pr_eq_zero`). CRD with
`0 < N_A < N` is an instance (`not_unbiasedOn_crd`).

**Proof.** As in the paper: the two schedules that agree off `{A, B}` and realize two
different values of `g` give the same law of the observed data (`E_obs_congr`), so
`not_unbiasedOn_of_agree` applies. The paper's footnote defines "non-degenerate" as
"not constant"; the formal hypothesis is non-constancy on `𝒴`-valued inputs, which is
what the proof uses (constancy on unattainable inputs is irrelevant).

**Generalization (new).** Under reference-group interference with outcomes in any set
with two points, the ATE has *some* unbiased estimator iff every unit's group is
all-`A` and all-`B` with positive probability (`exists_unbiased_gate_iff`). `⇐` is the
Aronow–Samii/Ugander HT estimator (`unbiasedOn_htGrp`, via M15's `E_htExp`); `⇒` bumps
`Yᵢ` on the never-observed exposure (`not_unbiasedOn_gate_of_expProb_eq_zero`). With
`G i = univ` this is Theorem 1 for the ATE, now as an iff for every design
(`exists_unbiased_gate_iff_arbitrary`: unbiased estimation is possible iff
`P(A) > 0` and `P(B) > 0`).

**This is a genuine impossibility result** (non-identification), not a
no-guarantee statement.

## 2. Proposition 1: true, and the negative half holds for every design

**Only additive estimands (any design).** If some estimator is unbiased for
`g(Y(A), Y(B))` over outcomes in `𝒴`, then
`g(a, b) + g(f, f) = g(a, f) + g(f, b)` on `𝒴`, i.e. `g = θ₁ + θ₂`
(`estimand_additive_of_unbiasedOn`, `not_unbiased_of_not_additive`). The paper proves
this for BD; the argument (expectations are sums of slice functions) never uses the
design.

**The characterization (BD).** For additive `g`, `T` is unbiased iff on `𝒴`
`T(Z, y) = C(Z) + 2ᴺ1(Z = A)θ₁(y) + 2ᴺ1(Z = B)θ₂(y)` with `Σ_Z C(Z) = 0`
(`unbiasedOn_additive_iff`). Both come from `unbiasedOn_separable_iff`: under any
full-support design, `T` is unbiased for `Σ_z φ_z(Y(z))` iff
`T(z, ·) = C(z) + φ_z/p(z)` with `Σ p(z)C(z) = 0`.

Minor: the appendix's final display has `g₁(Y(B))` for `g₂(Y(B))`.

**Impossibility status.** The "no other estimands" half is an impossibility result.
The characterization shows the remaining estimators are degenerate: with `C = 0`
the estimator is `0` on all but two of `2ᴺ` assignments, so its variance is of order
`2ᴺ`. That is the paper's point, and Theorem 2 makes it quantitative.

## 3. Example 2: the displayed estimator is missing `2ᴺ`

The example says the only unbiased estimator (with `C = 0`) is `Ȳ(A)` if `Z = A`,
`−Ȳ(B)` if `Z = B`, `0` otherwise. Its BD mean is `τ/2ᴺ`
(`E_gateEstPrinted`), so it is biased whenever `τ ≠ 0` (`not_unbiasedOn_gateEstPrinted`).
Proposition 1 gives `2ᴺȲ(A)` and `−2ᴺȲ(B)` (`unbiasedOn_gateEstCorrected`).

## 4. Theorem 2: right for CRD and for BD with `N ≥ 2`; the proof needs repair

**Statement.** `g` onto `[0, M]`; for all `N` and estimators, some outcomes with
`0 < Y < M` give `MSE ≥ M²/8`, under CRD or BD.

**Proof gap.** The proof sets `Y(Z) ≡ Y` off `{A, B}` and writes the estimator as the
constant `C = ĝ(Y)` there. An estimator may depend on `Z` (the difference in means
does), and then it isn't constant. The corrected argument averages: with two
schedules sharing the filler `f`, and `t(ω) = T(ω, f)` off `{A, B}`,
`(t − u)² + (t − v)² ≥ (v − u)²/2` pointwise, so one of the two has
`MSE ≥ (1 − P(A) − P(B))((v − u)/2)²` (`mse_lower_bound`). The same pointwise
argument with `|t − u| + |t − v| ≥ v − u` gives
`P(|θ̂ − θ| ≥ (v − u)/2) ≥ (1 − P(A) − P(B))/2` (`prob_error_lower_bound`). The factor
`1/2` there is needed: a CRD estimator equal to `u` on half the assignments and `v` on
the other half has error `≥ (v − u)/2` with probability exactly `1/2` on both
schedules (Python `test_theorem2_paper_proof_gap_z_dependent_estimator`).

**The stated bound.**

- CRD (`0 < N_A < N`): `MSE ≥ M²/4` (`exists_mse_ge_crd`), stronger than stated.
- BD, `N ≥ 2`: `P(A) + P(B) = 2^{1−N} ≤ 1/2`, so `MSE ≥ M²/8`
  (`exists_mse_ge_bd`; generally `exists_mse_ge_of_Pr_le`).
- **BD, `N = 1`: false.** The proof's last step `(|𝒵| − 2)/|𝒵| · M²/4 ≥ M²/8` needs
  `|𝒵| = 2ᴺ ≥ 4`. With `φ(t) = clamp(2t − M/2, 0, M)` (onto `[0, M]` from `(0, M)`),
  `g = (φ(Y(A)) + φ(Y(B)))/2` and `T(Z, y) = φ(y)/2 + M/4`, every schedule has
  `MSE ≤ M²/16` (`mse_lower_bound_fails_bd_one`). Trivial in practice (one unit), but
  "for all sample size `N`" is false.

**The remark** says `Ȳ(A) − Ȳ(B)` satisfies "onto `[0, M]`". Under Assumption 1's
strict bounds its range is `(−M, M)`, which misses `M`. The general theorem needs only
two attained values, and for the ATE gives the sharper
`P(|θ̂ − τ| ≥ M − δ) ≥ (1 − P(A) − P(B))/2` for any `δ > 0`
(`gate_error_lower_bound`).

**Consistency.** The paper says Theorem 2 implies no consistent estimator. An MSE
bound alone does not rule out convergence in probability; the probability bound does:
along any designs with `P(A) + P(B) ≤ 1/2` (CRD, BD with `N ≥ 2`), some schedules
have error `≥ M − δ` with probability `≥ 1/4` for every `N ≥ 2`
(`no_consistent_gate_estimator`). The first version indexed the designs by `N = n + 1`
and was vacuous: on one unit `P(A) + P(B) = 1`, and the one-unit conclusion is false
(the 2026-10-04 vacuity sweep, `vacuity-sweep.md`). It now starts at `N = 2`.

**These are "no design-based guarantee" results**: they say no estimator is good for
*all* schedules, not that the estimand is unidentified. Under CRD they combine with
Theorem 1; under BD the estimand is identified but the guarantee still fails.

## 5. A/B testing and the difference in means

- **Under interference:** with CRD and any `0 < N_A < N`, the schedule that is `M/2` off
  `{A, B}`, `M − δ/2` at `A` and `δ/2` at `B` has difference in means identically `0`
  while `τ = M − δ` (`dim_blind_crd`): bias `−(M − δ)`, variance `0`, for every `N`.
  Large samples don't help.
- **Under no interference** it is unbiased (Causalean `unbiased_diffInMeans`, used in
  M12d).
- **§2.2's variance bound** (M41b, `BasseAiroldiAsymptotic.lean`). The chain is
  `Var = V_A/N_A + V_B/N_B − V_θ/N ≤ V_A/N_A + V_B/N_B ≤ (N M²/(N − 1))(1/N_A + 1/N_B)
  ≤ 4M²/(N − 1)`. The first step is Neyman's conservative bound
  (`var_diffInMeans_le_neyman`, from Causalean's exact `Var_diffInMeans_eq_neyman`).
  The last step uses `N/N_A + N/N_B ≤ 4`, but `N/N_A + N/N_B = 4 + (N_A − N_B)²/(N_A N_B)`,
  so it holds **only** for `N_A = N_B` (`paper_step_le_four_iff`). The middle step
  (`∑ (Yᵢ − Ȳ)² ≤ N M²`) is four times loose: Popoviciu gives `N M²/4`
  (`sum_sq_sub_popMeanV_le`), so the corrected bound is
  `Var ≤ N M²/(4(N − 1)) · (1/N_A + 1/N_B) = M²N²/(4(N − 1)N_A N_B)`
  (`var_diffInMeans_le_range` for outcomes in `[lo, hi]`; `var_dim_noInt_le` for B&A's
  estimator (1) under Assumptions 1–2, via `estimate_dimObs_noIntSched`). It is nearly
  attained with `N_A = 1` (below), where it tends to `M²/4`.
- **What survives of `4M²/(N − 1)`.** The slack in the middle step pays for moderate
  imbalance: the printed bound holds whenever `N² ≤ 16 N_A N_B`, i.e.
  `N_A/N ∈ [(2 − √3)/4, (2 + √3)/4] ≈ [0.067, 0.933]` (`var_dim_noInt_le_printed`); under
  balance the bound is `M²/(N − 1)` (`var_dim_noInt_le_of_half`). It fails for very unbalanced
  designs. **Counterexample**: `N_A = 1`, treated outcomes `M/10` on half the units and
  `9M/10` on the other half, control outcomes `M/2`: the variance is exactly
  `((b − a)/2)² = 4M²/25` for every even `N` (`var_dim_halves`), which exceeds
  `4M²/(N − 1)` for `N ≥ 28` (`var_dim_printed_bound_fails`; at `N = 26` they are equal).
  Python `test_section22_variance_bound_needs_balance` has the alternating version with
  `ε = 1/100`, failing already at `N = 20`.
- **The `O(1/N)` rate needs balance.** If `cN ≤ N_A ≤ (1 − c)N` for a fixed `c > 0` and
  outcomes lie in `[lo, hi]`, then `Var ≤ (hi − lo)²/(cN)` (`var_diffInMeans_le_of_balanced`),
  so `Var = O(1/N)` along any eventually balanced sequence (`var_diffInMeans_isBigO`). The
  paper states the rate without this condition. Without it the rate fails: with `N_A = 1`
  and treated outcomes `M/4`, `3M/4` on the two halves the variance is `M²/16` for every
  `N`, so it is not `O(1/N)` (`var_dim_rate_fails_unbalanced`). All of this is classical;
  the paper's conclusion ("an unbiased estimator with variance `O(1/N)` exists") is right,
  since the balanced CRD attains it.

## 6. §3: Proposition 2 and Example 3

**Proposition 2** (`var_htExp_grpExp_eq`) is proved exactly as printed: the
decomposition `Var θ̂ = Var θ̂_A + Var θ̂_B − 2Cov` and the three displays, for any
reference groups containing their unit (so any `k`). It rests on the exposure
probabilities `p^|Sᵢ|`, `p^|Sᵢ ∪ Sⱼ|`, `p^|Sᵢ|(1 − p)^|Sⱼ|1(Sᵢ ∩ Sⱼ = ∅)` and M15's
`var_hatY`, `cov_hatY`, `var_htExp_decomp`. The all-pairs form for any `p`
is `var_htGrp_bernoulli`.

**Example 3's closed form** (`k = 1`, `G(N, p)`). The appendix's
`h_N(C) = 2C²[(2(1 + p)^{N−1} − 1)/N + ((1 + 3p)(1 + p²)^{N−2} − 1) + C²/N + (1 − (1 −
p)(1 − p²)^{N−2})]` drops a factor `(N − 1)/N` on the pair terms. That is fine for the
asymptotics but makes the printed exact sandwich `h_N(K) ≤ E_G Var ≤ h_N(M)` false: at `N = 2`,
`p = 1` and outcomes `≡ C`, `E_G Var = 8C²` (each HT term has variance `3C²`, their covariance is
`−C²`) while the printed `h_2(C) = 12C²` (checked by hand by the back-translation reviewer and the
lead, 2026-12-14). So the label is `corrected`, minor. With it, the expected BD variance for outcomes `≡ C` is exactly
`E_er_hGrp`:

```
2C²[2(1 + p)^{N−1}/N + ((N − 1)/N)((1 + 3p)(1 + p²)^{N−2} − (1 − p)(1 − p²)^{N−2})],
```

using `E 2^{|N̄ᵢ|} = 2(1 + p)^{N−1}`, `E 2^{|N̄ᵢ ∩ N̄ⱼ|} = (1 + 3p)(1 + p²)^{N−2}` and
`P(N̄ᵢ ∩ N̄ⱼ = ∅) = (1 − p)(1 − p²)^{N−2}` (all as in the appendix; `ErdosRenyi.lean`).
The sandwich `h_N(K) ≤ E_G Var ≤ h_N(M)` holds (`E_er_var_bounds`; schedules may
depend on the graph and must respect it). The **main-text** display has
`N(N − 1)/2` in front of the last term instead of `(N − 1)/N`; with that factor the
sparse case would be `O(N)`, not `O(1/N)`. The appendix is right.

**Sparse case** (`p ≤ 1/N`): `E_G Var ≤ 41M²/N` (`E_var_htExp_le_sparse`). The paper's
`O(1/N)` is right.

**Dense case** (`p ≥ 1/√N`): the paper claims `E_G Var ≥ 4e^{(N−1)/√N}K²/N`, via
`(1 + 1/√N)^{N−1} ≈ e^{(N−1)/√N}`. But `(1 + x)^n ≤ e^{nx}`, and in fact
`(1 + 1/√N)^{N−1} ~ e^{√N − 1/2}`, smaller by `≈ e^{−1/2}`; the other terms of `h_N`
are `O(1)`, so the claim fails for large `N`. For `p = 1/√N` it fails for every
`N ≥ 26` and holds for `N ≤ 25` (Python). **Counterexample** (Lean,
`E_var_htExp_printed_dense_fails`): `N = 36`, `p = 1/6`, `K = 20 < Y ≡ 21 < M = 22`;
`E_G Var = h_36(21) ≈ 13789 < 4e^{35/6}·400/36 ≈ 15178`. **Corrected**
(`E_var_htExp_ge_dense`): `E_G Var ≥ 4K²(1 + p)^{N−1}/N ≥ 4K²e^{√N−1}/N`, from
`log(1 + t) ≥ t/(1 + t)` and `(N − 1)/(√N + 1) = √N − 1`. It still diverges, so the
conclusion (the unbiased estimator is inconsistent on dense ER graphs) stands.

**Status.** Proposition 2 and Example 3 are not impossibility theorems: they show
that `k`-local interference restores unbiasedness (§1's iff) but not a variance
guarantee. In M15 terms, the dense-case bound is Ugander et al.'s exponential-in-degree
lower bound (`var_htExp_fullExp_ge`) averaged over `G(N, p)`.

## 7. §4.1: Proposition 3

The main text's `θ̂ = C(Z) + (2ᴺ/N)Σᵢ 1(Z = Z⁽ⁱ⁾)Yᵢ(Z⁽ⁱ⁾)`, `Σ C = 0`, is exactly the
set of unbiased estimators of the average primary effect under BD
(`unbiasedOn_primaryEffect_iff`). The appendix restates it with `2ᴺ` instead of `2ᴺ/N`; that
estimator has mean `N·θ` (`E_singletonPrimaryEst`, `not_unbiasedOn_primaryEstAppendix` for `N ≥ 2`).
The appendix proof itself ends with `|𝒵|/N`, so this is a typo in the restatement.

## 8. §§4.2–4.3: effective treatments and informative sets

Under BD with reference group `Gᵢ`: the informative set of `Yᵢ(Z)` has `2^{N−|Gᵢ|}`
assignments (`card_informative`), there are `Eᵢ = 2^{|Gᵢ|}` effective treatments
(`card_effective`), so `Fᵢ = 1/Eᵢ` (eq. (5), `fraction_informative`). Table 1 is
`Gᵢ = {i}`, `N̄ᵢ`, `univ`. Table 2's expectations under `G(N, p)` are
`E_G Eᵢ = 2(1 + p)^{N−1}` and `E_G Fᵢ = (1 − p/2)^{N−1}/2` (`E_er_effective`,
`E_er_fraction`), which match the appendix. The second row of Table 2
is `E_G Fᵢ`, which is not `1/E_G Eᵢ` (Jensen); the appendix computes `E_G Fᵢ`, so the
table is consistent.

**Table 2's limits** (M41b, `BasseAiroldiAsymptotic.lean`) are stated about the
expectations themselves, for any sequence of populations with `N → ∞` and any choice of
unit (and assignment): `E_G Eᵢ → 2e` and `E_G Fᵢ → 1/(2√e)` at `p = 1/N`
(`tendsto_E_card_effTreat_sparse`, `tendsto_E_infoSet_frac_sparse`, from
`(1 + t/N)^{N−1} → eᵗ`); `E_G Eᵢ → ∞` and `E_G Fᵢ → 0` at `p = 1/√N`
(`tendsto_E_card_effTreat_dense`, `tendsto_E_infoSet_frac_dense`, from
`(1 + 1/√N)^{N−1} ≥ e^{√N − 1}` and `(1 − 1/(2√N))^{N−1} ≤ e^{−(√N − 1)/2}`). All four are
as printed. In the sparse column the approach is monotone (`E_G Eᵢ` increases to `2e`,
`E_G Fᵢ` decreases to `1/(2√e)`; Python `test_table2_limits`).

**Minor gap (appendix, dense case).** The appendix writes
`E_G Eᵢ "→" 2e^{(N−1)/√N}` and `E_G Fᵢ "=" e^{−√N/2}/2` as asymptotic equalities. Both drop
the second-order term of `log(1 ± x)`: `(N − 1)log(1 + 1/√N) = √N − 1/2 + o(1)` and
`(N − 1)log(1 − 1/(2√N)) = −√N/2 − 1/8 + o(1)`, so the ratios tend to `e^{−1/2}` and
`e^{−1/8}`, not `1` (Python, `N = 10⁸`). This is the same slip as Example 3's dense case
(§6); here it is harmless, since the table only claims `∞` and `0`.

## 9. How this relates to the positive results in the repo and Causalean

- **Aronow & Samii (M16, Causalean `ExposureMappingInterference`) and Ugander et al.
  (M15):** HT under a correctly specified exposure mapping is unbiased when exposure
  probabilities are positive. `exists_unbiased_gate_iff` shows positivity is also
  *necessary* for any unbiased estimator of the ATE under reference-group
  interference, and Theorem 1 is the case `Gᵢ = univ`.
- **Sävje, Aronow & Hudgens (Causalean `UnknownInterference`):** under arbitrary
  interference they change the estimand to the EATE. Its HT estimator is an
  estimator in B&A's sense and is unbiased for every schedule under a Bernoulli
  design (`unbiasedOn_htEst_EATE`, from Causalean `htEst_unbiased`). The EATE depends
  only on outcomes at assignments the design produces, which is exactly what Theorem 1
  and Proposition 1 require.
- **Difference in means (M12d, Causalean):** unbiased under no interference
  (`unbiased_diffInMeans`); `dim_blind_crd` shows how badly it can fail without that
  assumption.

## Files

- `lean/ClusterSel/ReferenceGroups.lean`: framework, identification, reference groups,
  `exists_unbiased_gate_iff`, the EATE bridge.
- `lean/ClusterSel/BasseAiroldi.lean`: §2, §4.1, A/B results.
- `lean/ClusterSel/ErdosRenyi.lean`: `G(N, p)` as a product design; neighborhood
  expectations.
- `lean/ClusterSel/BasseAiroldiNetwork.lean`: §3, §§4.2–4.3.
- `lean/ClusterSel/BasseAiroldiAsymptotic.lean` (M41b): §2.2's variance bound and rate,
  Table 2's limits, with satisfiability witnesses for each main theorem.
- `tests/test_exact_basse_airoldi.py`.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Example 2 | corrected | moderate | The printed "only unbiased estimator" is off by `2ᴺ` (`not_unbiasedOn_gateEstPrinted`). An example whose estimator a reader would implement, but Prop. 1 gives the right one. |
| Theorem 2 | corrected | moderate | False for the Bernoulli design with `N = 1` (`mse_lower_bound_fails_bd_one`), and the proof covers only estimators constant off `{A, B}`. The statement holds for CRD and for `N ≥ 2`, so the main conclusion survives. |
| §2.2 variance bound | corrected | moderate | The last step `N/N_A + N/N_B ≤ 4` needs `N_A = N_B`; the printed `4M²/(N − 1)` fails for `N_A = 1`, `N ≥ 28` (`var_dim_printed_bound_fails`). A secondary claim with a corrected bound. |
| Example 3 (dense) | corrected | moderate | The printed lower bound fails at `N = 36` (`E_var_htExp_printed_dense_fails`); the corrected bound still diverges, so the conclusion stands. Moderate rather than minor: the printed bound is a displayed secondary claim that is false for every large `N` (off by `e^{−1/2}`), not a local slip, which is the README's `moderate` (the 2026-12-14 re-derivation reviewer suggested minor). |
| Example 3 (closed form) | corrected | minor | The appendix's final `h_N` drops `(N − 1)/N` on the pair terms, so the printed exact sandwich fails (`N = 2`, `p = 1`: `8C²` against `12C²`); `E_er_hGrp` and `E_er_var_bounds` are the repair. The main-text display also has a stray `N(N − 1)/2`. Changed from asStated/nit on 2026-12-14 (JRN-714 back-translation). |
| §2.2 rate | conditional | minor | `O(1/N)` needs balance `cN ≤ N_A ≤ (1 − c)N`; a missing hypothesis, and the paper's conclusion holds for the balanced design. |
| Consequence of Theorem 2 | asStated | minor | "No consistent estimator" needs the probability bound (`prob_error_lower_bound`), not only the MSE bound; a missing step, true as stated. |
| Remark after Theorem 2 | corrected | nit | `Ȳ(A) − Ȳ(B)` is onto `(−M, M)`, not `[0, M]`, under Assumption 1's strict bounds; harmless, since `gate_error_lower_bound` needs only two attained values. |
| Proposition 1, Proposition 3, Table 2 | asStated | nit | Typos with no mathematical consequence: `g₁` for `g₂` in the appendix display of Prop. 1; the appendix restatement of Prop. 3 drops `1/N`; the appendix's dense-case approximations behind Table 2 are off by constants `e^{−1/2}`, `e^{−1/8}`, which the limits do not see. |

## Other nits found on 2026-12-14

From the outline transcription and the re-derivation review, all nits and not tagged separately:
Theorem 2's complete-randomization proof prints `(C − g)² > M²/4`, an equality at `C = M/2`
(harmless, since the theorem claims `M²/8`); "Both CRD and CRB" means CRD and CBD; Example 2's
`0 < N₁ < N` is a leftover from complete randomization; the appendix heading says `p > 1/√N`
where the main text and the derivation use `p ≥ 1/√N`.

## Upstream search

Rerun by the re-derivation reviewer with `scripts/find-upstream.py -s basse-airoldi` (log
`~/data/experiment-lib/logs/upstream-search/2026-12-14-basse-airoldi.txt`; terms: complete
randomization, completely randomized, Bernoulli design, Erdos.?Renyi, binomial degree,
Horvitz.?Thompson variance, Neyman variance, difference in means).

| Ingredient | Verdict | Evidence |
|---|---|---|
| Complete randomization moments | present | Causalean `TwoStageInterference/CompleteRandomization.lean` (`crdOn_mean`, `crdOn_pair`, `crd_mean`, `crd_pair`) |
| Neyman difference-in-means variance | present | Causalean `DesignBased/Estimators/NeymanVariance.lean`; the corrected bound with `1/N_A + 1/N_B` is this repo's (`var_dim_noInt_le`) |
| Bernoulli design variance and pair moments | present | Causalean `DesignBased/Designs/Bernoulli.lean` (`bernoulliDesign_Var_treatInd`, `bernoulliDesign_E_treatInd_pair`) |
| HT variance under exposure mappings | partial | Causalean `DesignBased/HT/Variance.lean` gives the general form; the `k`-local closed form is the paper's (`var_htExp_grpExp_eq`) |
| Erdős–Rényi graph as an object | partial | Mathlib `BinomialRandomGraph/Defs.lean` (`binomialRandom`), PaperLib `ExponentialRandomGraph.lean` (`erdosRenyiPMF`); neither gives neighbourhood moments, so `Core/Design/ErdosRenyi.lean` uses its own product-Bernoulli design |
| Erdős–Rényi neighbourhood moments (`E 2^{dᵢ}`, `E 2^{\|N̄ᵢ ∩ N̄ⱼ\|}`, disjointness) | absent | searched `Erdos.?Renyi`, `binomial degree`; proved in `Core/Design/ErdosRenyi.lean` |
| Two-point minimax lower bound (Le Cam) | not searched | the proof is the paper's direct argument |

## Review

Independent re-derivation (Sonnet, 2026-12-14; report
`~/data/experiment-lib/logs/jrn-714/basse-airoldi-rederivation.md`): every main result reproduced
from the LaTeX before the findings were read; every finding confirmed, none refuted, no missed
false statement. It confirmed the equation-numbering mismatch and the nits above.

Back-translation (Sonnet, fresh context, 2026-12-14; blind phase in
`~/data/experiment-lib/logs/jrn-714/basse-airoldi-backtranslation.md`): 49 aliases, no drift or
assumed crux. It graded Example 3 (closed form) `repair`, which led to the verdict change above.

## Statement grades

Back-translated from the Lean alone (step 9), then compared with the Paper outline. Throughout,
A is `true` and B is `false`, `Y(A)` and `Y(B)` are the all-A and all-B outcome vectors, an
estimator `T(ω, y)` sees the design point and the observed outcomes, and "unbiased over 𝒴" means
unbiased for every schedule whose outcomes all lie in 𝒴.

```yaml
- alias: "thm_1"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Any finite design D with assignment map a such that Pr(Z = all A) = 0 and Pr(Z = all B) = 0,
    any set 𝒴 and any g with g(ya, yb) ≠ g(ya', yb') for some outcome vectors in 𝒴. Then no
    estimator is unbiased for g(Y(A), Y(B)) over 𝒴-valued schedules. The paper's non-degenerate
    estimand is g non-constant on the Assumption 1 outcomes (𝒴 = (0, M)); Lean allows any 𝒴 and
    estimators that also see the design point, so it is at least as strong.
- alias: "thm_1_crd"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Complete randomization with 0 below n₁ below N, assignment S to 1_S, and the same non-constant g
    on 𝒴: no estimator T(S, y) is unbiased for g(Y(A), Y(B)) over 𝒴-valued schedules. The CRD
    instance of Theorem 1, since Pr(Z = A) = Pr(Z = B) = 0 there.
- alias: "thm_1_iff"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    N ≥ 1, any design, 𝒴 with two distinct points. Some estimator is unbiased for the global
    effect (1/N) sum_i (Y_i(A) - Y_i(B)) over 𝒴-valued schedules iff Pr(Z = A) ≠ 0 and
    Pr(Z = B) ≠ 0. The only-if half is Theorem 1 for the ATE; the if half is extra.
- alias: "thm_1_groups"
  label: "Theorem 1"
  grade: "matched"
  back_translation: |
    Reference groups G_i, 𝒴 with two distinct points. Some estimator is unbiased for the global
    effect over schedules with Y_i(z) depending on z only through z restricted to G_i and all
    values in 𝒴, iff for every unit i both Pr(z on G_i all A) and Pr(z on G_i all B) are nonzero.
    With G_i the whole population it is Theorem 1 for the ATE (and its converse); in general it
    proves more than the paper states.
- alias: "prop_1_additive"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Any design (not only Bernoulli) and any 𝒴. If some estimator is unbiased for g(Y(A), Y(B))
    over 𝒴-valued schedules, then g(ya, yb) + g(f, f) = g(ya, f) + g(f, yb) for all ya, yb, f in
    𝒴^U. On a product of boxes this rectangle identity is equivalent to the additive form
    g = theta_1(Y(A)) + theta_2(Y(B)), so this is the paper's "only additive estimands", for every
    design.
- alias: "prop_1_not_additive"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Any design and 𝒴. If the rectangle identity fails for some ya, yb, f in 𝒴^U, no estimator is
    unbiased for g(Y(A), Y(B)) over 𝒴-valued schedules. Contrapositive of prop_1_additive; the
    paper's "for other types of estimands there exist no unbiased estimators".
- alias: "prop_1"
  label: "Proposition 1"
  grade: "matched"
  back_translation: |
    Bernoulli(1/2) design on {A, B}^U, a reference f in 𝒴^U, arbitrary g₁, g₂ on outcome vectors,
    theta = g₁(Y(A)) + g₂(Y(B)). An estimator T(z, y) is unbiased for theta over 𝒴-valued
    schedules iff there is C(z) with sum_z C(z) = 0 and, for every z and every y in 𝒴^U,
    T(z, y) = C(z) + 2^N 1(z = A) g₁(y) + 2^N 1(z = B) g₂(y). An iff, which is the reading the
    outline takes of "are of the form".
- alias: "example_2_printed"
  label: "Example 2"
  grade: "side result"
  back_translation: |
    N ≥ 1, Bernoulli(1/2) design, every schedule. The printed estimator (mean of observed y if
    z = A, minus that mean if z = B, else 0) has expectation 2^(-N) times the global effect.
    The computation behind the finding; the refutation is example_2_printed_biased.
- alias: "example_2_printed_biased"
  label: "Example 2"
  grade: "counterexample"
  back_translation: |
    N ≥ 1, 𝒴 with two distinct points. Under the Bernoulli(1/2) design the printed estimator is not
    unbiased for the global effect over 𝒴-valued schedules. This refutes the paper's "the only
    unbiased estimator is" the displayed one.
- alias: "example_2_corrected"
  label: "Example 2"
  grade: "repair"
  back_translation: |
    N ≥ 1, any 𝒴. Under the Bernoulli(1/2) design, 2^N times the printed estimator is unbiased
    for the global effect over 𝒴-valued schedules. The finding's corrected estimator (the C = 0
    member of Proposition 1's family).
- alias: "thm_2_mse"
  label: "Theorem 2"
  grade: "side result"
  back_translation: |
    Any design, 𝒴, g, and reals u, v each attained as g(ya, yb) with ya, yb in 𝒴^U. For every
    estimator there is a 𝒴-valued schedule whose mean squared error for g(Y(A), Y(B)) is at least
    (1 - Pr(Z = A) - Pr(Z = B)) ((v - u)/2)^2. The general bound that repairs the proof; it has no
    onto hypothesis and no M, so it is not a version of the printed claim itself.
- alias: "thm_2_of_Pr_le"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    Any design with Pr(Z = A) + Pr(Z = B) ≤ 1/2, M ≥ 0, and g onto [0, M] from (0, M)-boxes. For
    every estimator some schedule with all outcomes in (0, M) has MSE ≥ M^2/8. Replaces the paper's
    "any N, under CRD or BD" by the condition that covers CRD and BD with N ≥ 2, which the finding
    shows is needed.
- alias: "thm_2_crd"
  label: "Theorem 2"
  grade: "matched"
  back_translation: |
    Complete randomization with 0 below n₁ below N, M ≥ 0, g onto [0, M] from (0, M)-boxes. For
    every estimator some schedule with outcomes in (0, M) has CRD mean squared error ≥ M^2/4,
    which is sharper than the paper's M^2/8.
- alias: "thm_2_bd"
  label: "Theorem 2"
  grade: "repair"
  back_translation: |
    N ≥ 2, Bernoulli(1/2) design, M ≥ 0, g onto [0, M] from (0, M)-boxes. For every estimator some
    schedule with outcomes in (0, M) has MSE ≥ M^2/8. The paper claims every N ≥ 1; the
    hypothesis N ≥ 2 is the finding's repair, shown necessary by thm_2_bd_one_counterexample.
- alias: "thm_2_bd_one_counterexample"
  label: "Theorem 2"
  grade: "counterexample"
  back_translation: |
    M positive, N = 1, Bernoulli(1/2) design. With phi(t) = max(0, min(M, 2t - M/2)), the estimand
    g(ya, yb) = (phi(ya) + phi(yb))/2 is onto [0, M] from (0, M)-boxes, and the estimator
    T(z, y) = phi(y)/2 + M/4 has MSE ≤ M^2/16 at every schedule (any real values), and
    M^2/16 is below M^2/8. So the printed M^2/8 fails for N = 1.
- alias: "remark_thm_2_gate"
  label: "Remark after Theorem 2"
  grade: "repair"
  back_translation: |
    N ≥ 1, any design, 0 below delta below M. For every estimator some schedule with outcomes in
    (0, M) has Pr(|T - global effect| ≥ M - delta) ≥ (1 - Pr(Z = A) - Pr(Z = B))/2. The sharper
    form that replaces "the ATE is onto [0, M]", which fails under strict bounds (the ATE is onto
    (-M, M)).
- alias: "thm_2_prob_error"
  label: "Consequence of Theorem 2"
  grade: "matched"
  back_translation: |
    Any design, 𝒴, g, attained u and v. For every estimator some 𝒴-valued schedule has
    Pr(|T - g(Y(A), Y(B))| ≥ (v - u)/2) ≥ (1 - Pr(Z = A) - Pr(Z = B))/2. The probability bound the
    non-existence of consistent estimators needs, at each N.
- alias: "thm_2_no_consistent"
  label: "Consequence of Theorem 2"
  grade: "matched"
  back_translation: |
    Populations of size n + 2 (n ≥ 0), designs with Pr(A) + Pr(B) ≤ 1/2 at every size, 0 below
    delta below M, any estimators T_n. There is a sequence of schedules with outcomes in (0, M)
    such that for every n, Pr(|T_n - global effect| ≥ M - delta) ≥ 1/4. So no estimator sequence
    is consistent for the ATE; stated for the ATE only (the general g follows from thm_2_prob_error).
- alias: "sec_2_2_dim_blind"
  label: "§2.2 difference in means under interference"
  grade: "matched"
  back_translation: |
    CRD with 0 below n₁ below N, 0 below delta below M. Some schedule with outcomes in (0, M) has
    difference in means of the observed outcomes (treated mean minus control mean, estimator (1))
    equal to 0 for every treated set while the global effect is M - delta. Estimator (1) is
    biased, with a bias of M - delta; this proves more than the paper's "biased".
- alias: "sec_2_2_neyman"
  label: "§2.2 variance bound"
  grade: "matched"
  back_translation: |
    n units, 0 below K below n, any no-interference outcomes Y1, Y0. Under CRD with K treated,
    Var(treated mean of Y1 minus control mean of Y0) ≤ S1^2/K + S0^2/(n - K), where
    S_x^2 = sum (y_i - ybar)^2/(n - 1). The printed first inequality of the variance chain.
- alias: "sec_2_2_range"
  label: "§2.2 variance bound"
  grade: "repair"
  back_translation: |
    Same setting, every Y1_i and Y0_i in [lo, hi]: Var(DIM) ≤ n (hi - lo)^2/(4 (n - 1)) (1/K + 1/(n - K)).
    The corrected bound that replaces the printed 4M^2/(N - 1) for unbalanced K.
- alias: "sec_2_2_step_iff"
  label: "§2.2 variance bound"
  grade: "counterexample"
  back_translation: |
    For NA, NB positive, (NA + NB)/NA + (NA + NB)/NB ≤ 4 iff NA = NB. The printed last step
    N/N_A + N/N_B ≤ 4 holds only for N_A = N_B.
- alias: "sec_2_2_var_le"
  label: "§2.2 variance bound"
  grade: "repair"
  back_translation: |
    0 below K below n, Y1, Y0 with entries in (0, M), no-interference schedule (Y_i(z) is Y1_i if
    z_i = A, else Y0_i). Under CRD the variance of estimator (1) applied to the observed outcomes
    is ≤ n M^2/(4 (n - 1)) (1/K + 1/(n - K)). The corrected bound for the paper's estimator under
    Assumptions 1 and 2.
- alias: "sec_2_2_printed_bound"
  label: "§2.2 variance bound"
  grade: "repair"
  back_translation: |
    Same setting plus n^2 ≤ 16 K (n - K): the variance is ≤ 4 M^2/(n - 1). The printed bound with
    the hypothesis under which it is true (it is the printed statement with a hypothesis added).
- alias: "sec_2_2_balanced"
  label: "§2.2 variance bound"
  grade: "repair"
  back_translation: |
    Same setting with 0 below K and 2K = n: the variance is ≤ M^2/(n - 1). The balanced-design
    case of the corrected bound (a factor 4 below the printed 4M^2/(N - 1)).
- alias: "sec_2_2_var_halves"
  label: "§2.2 variance bound"
  grade: "side result"
  back_translation: |
    m ≥ 1, reals a, b, c, n = 2m, K = 1, treated outcomes Y1 equal to a on the first m units and b
    on the other m, control outcomes constant c. Then Var(DIM) = ((b - a)/2)^2. The computation
    used by sec_2_2_printed_false.
- alias: "sec_2_2_printed_false"
  label: "§2.2 variance bound"
  grade: "counterexample"
  back_translation: |
    M positive, m ≥ 14 (n = 2m ≥ 28), K = 1. The values M/10, 9M/10 and M/2 lie in (0, M), and
    for the no-interference schedule with Y1 = (M/10 on m units, 9M/10 on m units), Y0 constant
    M/2, the CRD variance of estimator (1) exceeds the printed 4M^2/(n - 1). So the printed bound
    fails for N_A = 1 and N ≥ 28.
- alias: "sec_2_2_balanced_rate"
  label: "§2.2 rate"
  grade: "extra hypothesis"
  back_translation: |
    n positive, c positive, c n ≤ K ≤ (1 - c) n, all outcomes in [lo, hi]: the CRD variance of the
    difference in means is ≤ (hi - lo)^2/(c n). The paper's O(1/N) with the balance hypothesis
    that the unrestricted-N_A reading of the paper lacks.
- alias: "sec_2_2_isBigO"
  label: "§2.2 rate"
  grade: "extra hypothesis"
  back_translation: |
    Treated counts K_n ≤ n, c positive, eventually c n ≤ K_n ≤ (1 - c) n, outcomes in a fixed
    [lo, hi]: the CRD variance of the difference in means is O(1/n). Needs the eventual balance.
- alias: "sec_2_2_rate_needs_balance"
  label: "§2.2 rate"
  grade: "side result"
  back_translation: |
    M positive. Along n = 2(m + 1), K = 1, Y1 = (M/4 on half the units, 3M/4 on the rest),
    Y0 constant M/2 (all in (0, M)), the sequence of CRD variances of estimator (1) is not
    O(1/n). Shows the balance hypothesis of the rate cannot be dropped.
- alias: "prop_2"
  label: "Proposition 2"
  grade: "matched"
  back_translation: |
    Bernoulli(1/2) design, groups S_i containing i, a schedule respecting S, a_i = Y_i(A),
    b_i = Y_i(B). With theta-hat the HT estimator of the global effect for the exposures
    "S_i all A" and "S_i all B": (1) Var theta-hat = Var A-part + Var B-part - 2 Cov;
    (2) Var A-part = N^(-2) [sum_i (2^|S_i| - 1) a_i^2 + sum_i sum_{j≠i} (2^|S_i ∩ S_j| - 1) a_i a_j];
    (3) the same for B with b; (4) Cov = -N^(-2) [sum_i a_i b_i + sum_i sum_{j≠i} 1(S_i ∩ S_j nonempty) a_i b_j].
    Exactly the printed display with plain neighborhoods, for any groups containing their unit.
- alias: "prop_2_all_pairs"
  label: "Proposition 2"
  grade: "side result"
  back_translation: |
    Product Bernoulli(p) design, 0 below p below 1, any groups S, a respecting schedule:
    Var theta-hat = N^(-2) sum over all ordered pairs (i, j) of [a_i a_j (p^(-|S_i ∩ S_j|) - 1)
    + b_i b_j ((1 - p)^(-|S_i ∩ S_j|) - 1) + (a_i b_j + b_i a_j) 1(S_i ∩ S_j nonempty)]. The
    any-p all-pairs form behind Proposition 2; not the three-part decomposition the paper prints.
- alias: "example_3_closed_form"
  label: "Example 3 (closed form)"
  grade: "repair"
  back_translation: |
    N ≥ 1, G(N, p) with p in [0, 1], level C, hGrp(S, C) = (2C^2/N^2) sum_i sum_j
    (2^|S_i ∩ S_j| - 1(S_i ∩ S_j empty)). Then E_G hGrp(closed neighborhoods, C) equals
    2C^2 [2 (1 + p)^(N-1)/N + ((N - 1)/N) ((1 + 3p)(1 + p^2)^(N-2) - (1 - p)(1 - p^2)^(N-2))].
    This is the exact value (with the factor (N - 1)/N on the pair terms). The printed appendix
    h_N(C) has the same terms without that factor, so it is not the printed formula; the alias is
    the corrected one, and its statement does not mention a variance (the link to the HT variance
    for constant outcomes is a separate lemma).
- alias: "example_3_bounds"
  label: "Example 3 (closed form)"
  grade: "repair"
  back_translation: |
    N ≥ 1, G(N, p), schedules respecting the closed neighborhoods of each graph with
    Y_i(A), Y_i(B) in [K, M] on every graph, K ≥ 0. Then hER(N, p, K) ≤ E_G Var_BD(theta-hat)
    ≤ hER(N, p, M), where hER carries the factor (N - 1)/N of example_3_closed_form. The printed
    sandwich uses h_N without that factor; with the printed h_N the lower bound is false
    (N = 2, p = 1, constant outcome C: E_G Var = 8C^2 below the printed 12C^2).
- alias: "example_3_sparse"
  label: "Example 3 (sparse)"
  grade: "matched"
  back_translation: |
    N ≥ 1, G(N, p) with p ≤ 1/N, graph-dependent schedules respecting closed neighborhoods with
    Y_i(A), Y_i(B) in [K, M], K ≥ 0: E_G Var theta-hat ≤ 41 M^2/N. The paper's O(1/N) with an
    explicit constant depending on M only, for p ≤ 1/N (weaker than strict).
- alias: "example_3_dense_counterexample"
  label: "Example 3 (dense)"
  grade: "counterexample"
  back_translation: |
    N = 36, p = 1/6 = 1/sqrt(N). The constant schedule Y_i(z) = 21 respects the closed
    neighborhoods on every graph, with K = 20 below 21 below M = 22, and
    E_G Var_BD(theta-hat) is below 4 e^((N - 1)/sqrt(N)) K^2/N with K = 20. This contradicts
    the printed lower bound at p ≥ 1/sqrt(N).
- alias: "example_3_dense_corrected"
  label: "Example 3 (dense)"
  grade: "repair"
  back_translation: |
    N ≥ 1, G(N, p) with p ≥ 1/sqrt(N), graph-dependent respecting schedules with Y_i(A), Y_i(B)
    in [K, M], K ≥ 0: 4 K^2 e^(sqrt(N) - 1)/N ≤ 4 K^2 (1 + p)^(N-1)/N ≤ E_G Var theta-hat. The
    corrected lower bound; it still diverges.
- alias: "prop_3"
  label: "Proposition 3"
  grade: "matched"
  back_translation: |
    Bernoulli(1/2) design, a reference f in 𝒴^U, theta = (1/N) sum_i Y_i(Z(i)) with Z(i) the
    assignment treating only unit i. An estimator is unbiased for theta over 𝒴-valued schedules iff
    for some C with sum_z C(z) = 0, T(z, y) = C(z) + (2^N/N) sum_i 1(z = Z(i)) y_i for all z and
    y in 𝒴^U. The main-text form, as an iff.
- alias: "prop_3_appendix_mean"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    N ≥ 1, Bernoulli(1/2) design, every schedule: the estimator 2^N sum_i 1(z = Z(i)) y_i (the
    appendix restatement, without 1/N) has mean N theta. A fact about the typo'd restatement.
- alias: "prop_3_appendix_biased"
  label: "Proposition 3"
  grade: "side result"
  back_translation: |
    N ≥ 2, 𝒴 containing a nonzero y₁: the appendix-restatement estimator is not unbiased for theta
    over 𝒴-valued schedules. A fact about the typo'd restatement.
- alias: "eq_8_card_effective"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    For any set s of units, the set of restrictions of {A, B}^U to s has 2^|s| elements. So the
    number of effective treatments E_i is 2^|G_i|.
- alias: "eq_8_card_informative"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    Bernoulli(1/2) design (every assignment has positive probability), s a set of units, z any
    assignment: the informative set (assignments equal to z on s with positive probability) has
    2^(N - |s|) elements, so S_i(Z) = 2^(N - |G_i|), independent of Z.
- alias: "eq_8_fraction"
  label: "Equation (5)"
  grade: "matched"
  back_translation: |
    Bernoulli(1/2) design, s, z: |informative set|/2^N = 1/|effective treatments of s|, i.e.
    F_i(Z) = F_i = 1/E_i.
- alias: "table_2_E_effective"
  label: "Table 2"
  grade: "side result"
  back_translation: |
    G(N, p), any unit i: E_G |effective treatments of the closed neighborhood of i| =
    2 (1 + p)^(N-1). The exact finite-N expectation behind the E_i row of the table.
- alias: "table_2_E_fraction"
  label: "Table 2"
  grade: "side result"
  back_translation: |
    G(N, p), unit i, assignment z: E_G [|informative set of the closed neighborhood of i at z|/2^N]
    = (1/2)(1 - p/2)^(N-1). The exact finite-N expectation of F_i(Z) behind the F_i row.
- alias: "table_2_effective_sparse"
  label: "Table 2"
  grade: "matched"
  back_translation: |
    Populations U_n with size tending to infinity and a unit i_n in each: under G(N, 1/N),
    E_G |effective treatments of i_n's closed neighborhood| tends to 2e.
- alias: "table_2_effective_dense"
  label: "Table 2"
  grade: "matched"
  back_translation: |
    Same, with p = 1/sqrt(N): E_G |effective treatments| tends to infinity.
- alias: "table_2_fraction_sparse"
  label: "Table 2"
  grade: "matched"
  back_translation: |
    Same populations, units i_n and assignments z_n, p = 1/N: E_G [fraction of informative
    assignments of i_n at z_n] tends to 1/(2 sqrt(e)).
- alias: "table_2_fraction_dense"
  label: "Table 2"
  grade: "matched"
  back_translation: |
    Same, with p = 1/sqrt(N): E_G [fraction of informative assignments] tends to 0.
```

## Proof sketches

```yaml
- label: "Theorem 1"
  sketch: |
    Take two schedules that agree off the two assignments Z = A and Z = B (`abSched` with the same
    filler `f`, differing in `ya, yb` versus `ya', yb'`) and have different values of
    `g(Y(A), Y(B))`. If Pr(Z = A) = Pr(Z = B) = 0, the observed data have the same value at every
    design point of positive probability, so `not_unbiasedOn_of_agree` (via `E_obs_congr`) shows
    no estimator can have expectation `g` at both. This is `not_unbiasedOn_of_Pr_eq_zero`;
    `not_unbiasedOn_crd` supplies the two zero probabilities from `crd_Pr_all` (a set of size
    `0 < N_A < N` is neither everything nor empty). For the ATE the iff `thm_1_groups` uses
    `unbiasedOn_htGrp` (the Horvitz-Thompson estimator `htGrp`, unbiased by `E_htExp`) for the
    positive-probability direction and `not_unbiasedOn_gate_of_expProb_eq_zero` for the other,
    where `Yᵢ` is bumped on the never-observed exposure (`bumpSched`). `thm_1_iff` is the case
    `G i = univ`.
- label: "Proposition 1"
  sketch: |
    For any design, if `T` is unbiased then each of the four schedules `abSched f x w`
    (`(x, w)` in `{ya, f} × {yb, f}`) has expectation `g x w`. On `Z = A` and `Z = B` the
    observed data pick out `x` and `w`, and elsewhere all four agree, so the combination
    `E T(ya, yb) + E T(f, f) - E T(ya, f) - E T(f, yb)` vanishes pointwise
    (`estimand_additive_of_unbiasedOn`); the contrapositive is `not_unbiased_of_not_additive`. The
    characterization (`unbiasedOn_additive_iff`) goes through `unbiasedOn_separable_iff`: with
    full-support design, probing with slice schedules (`sliceSched`) gives
    `T(z, y) = C(z) + φ_z(y)/p(z)` and `Σ p(z) C(z) = 0`. Under the Bernoulli design `p = 2⁻ᴺ`
    (`bd_p`), and `φ` is `g₁` at A and `g₂` at B, which gives the factor `2ᴺ`. The Lean route
    proves the negative half for every design, where the paper uses the Bernoulli design.
- label: "Example 2"
  sketch: |
    Corrected: the displayed estimator is missing the factor `2ᴺ`. Under the Bernoulli design
    only the assignments A and B give nonzero terms, each with probability `2⁻ᴺ`, so its
    expectation is `2⁻ᴺ(Ȳ(A) - Ȳ(B))` (`E_gateEstPrinted`, using `bd_E` and `gate_eq_abEstimand`).
    Taking a schedule with `τ ≠ 0` and `2⁻ᴺ < 1` shows it is biased
    (`not_unbiasedOn_gateEstPrinted`, with `Ȳ(A) = y₁`, `Ȳ(B) = y₀`). Multiplying by `2ᴺ`
    (`gateEstCorrected`) cancels the factor, so it is unbiased for every schedule
    (`unbiasedOn_gateEstCorrected`); it is the `C = 0` member of Proposition 1's family.
- label: "Theorem 2"
  sketch: |
    Corrected: the paper's proof treats the estimator as a constant off `{A, B}`, which fails when
    it depends on `Z`. The Lean route (`mse_lower_bound`) takes two schedules `abSched ua ua ub`
    and `abSched ua va vb` that share the filler `ua`, so on the event W = {Z ∉ {A, B}} both
    estimates equal `t(ω) = T ω ua` (`estimate_abSched_of_ne`). Pointwise
    `(t - u)² + (t - v)² ≥ (v - u)²/2` on W, and `Pr(W) ≥ 1 - Pr(A) - Pr(B)`
    (`Pr_uninformative_ge`), so one of the two schedules has MSE at least
    `(1 - Pr(A) - Pr(B))((v - u)/2)²`. With `u = 0`, `v = M` and `Pr(A) + Pr(B) ≤ 1/2` this gives
    `M²/8` (`exists_mse_ge_of_Pr_le`). CRD has both probabilities zero (`crd_Pr_all`), giving
    `M²/4` (`exists_mse_ge_crd`); BD with `N ≥ 2` has `Pr(A) + Pr(B) = 2·2⁻ᴺ ≤ 1/2`
    (`bd_Pr_eq`, `exists_mse_ge_bd`). For `N = 1` the paper's `M²/8` is false:
    with `φ(t) = clampTwo M t`, the estimand `(φ(Y(A)) + φ(Y(B)))/2` is onto `[0, M]` but
    `T = φ(y)/2 + M/4` has MSE at most `M²/16` at every schedule: with one unit every
    assignment is A or B, and the bound follows from `0 ≤ φ ≤ M` by a quadratic inequality
    (`mse_lower_bound_fails_bd_one`).
- label: "Remark after Theorem 2"
  sketch: |
    Corrected: under strict bounds `0 < Y < M` the ATE `Ȳ(A) - Ȳ(B)` takes values in `(-M, M)`, so
    it is not onto `[0, M]` and the remark's claim fails as stated. `gate_attains` shows it takes
    the values `±(M - δ)` for every `0 < δ < M` (constant schedules `δ/2` and `M - δ/2`). Feeding
    these into the probability bound `prob_error_lower_bound` with `g = vmean ya - vmean yb`
    (`gate_eq_abEstimand`) gives some schedule with
    `Pr(|T - τ| ≥ M - δ) ≥ (1 - Pr(A) - Pr(B))/2` (`gate_error_lower_bound`).
- label: "Consequence of Theorem 2"
  sketch: |
    The paper's "no consistent estimator" needs a probability bound, not the MSE bound. With the
    same two schedules and event W as in `mse_lower_bound`, if the error is below `(v - u)/2` at
    `t` under both schedules then `|v - u| ≤ |t - u| + |t - v| < v - u`, which is impossible, so
    on W at least one schedule has error at least `(v - u)/2`. Summing the two indicators gives
    `Pr(W) ≤` the sum of the two error probabilities, so one is at least `(1 - Pr(A) - Pr(B))/2`
    (`prob_error_lower_bound`). The factor `1/2` is needed. For the sequence statement
    (`no_consistent_gate_estimator`) one chooses, for each `n`, the schedule from
    `gate_error_lower_bound`, and `Pr(A) + Pr(B) ≤ 1/2` gives the bound `1/4`. Units start at
    `N = 2`, since on one unit the hypothesis cannot hold.
- label: "§2.2 difference in means under interference"
  sketch: |
    Under CRD with `0 < N_A < N`, take the schedule `abSched (M/2) (M - δ/2) (δ/2)`, which is
    `M/2` at every assignment other than A and B. CRD never assigns A or B (`crdAssign_ne`), so
    every observed outcome is `M/2`, and the difference in means of a constant vector is `0`
    (`dimObs_const`). The ATE of this schedule is `(M - δ/2) - δ/2 = M - δ`, so the estimator is
    identically `0` while `τ = M - δ`: bias `-(M - δ)` and variance `0` for every `N`.
- label: "§2.2 variance bound"
  sketch: |
    Corrected: the printed chain ends with `N/N_A + N/N_B ≤ 4`, which holds only for
    `N_A = N_B`. The Lean chain is `Var ≤ V_A/N_A + V_B/N_B` (`var_diffInMeans_le_neyman`, from
    Causalean's exact `Var_diffInMeans_eq_neyman`, dropping the nonnegative `Stau/N` term), then
    `V_A, V_B ≤ N M²/(4(N - 1))` by Popoviciu (`sum_sq_sub_popMeanV_le`, `S1_le`), which is four
    times tighter than the paper's `N M²`; this is `var_diffInMeans_le_range` and, for B&A's
    estimator (through `estimate_dimObs_noIntSched`), `var_dim_noInt_le`. The printed
    `4M²/(N - 1)` then holds whenever `N² ≤ 16 N_A N_B` (`var_dim_noInt_le_printed`, via
    `var_dim_bound_eq`), and `M²/(N - 1)` under balance (`var_dim_noInt_le_of_half`). The
    printed last step is exactly `N/N_A + N/N_B = 4 + (N_A - N_B)²/(N_A N_B)`
    (`paper_step_le_four_iff`). Counterexample for very unbalanced designs: with `N_A = 1`,
    treated outcomes `M/10` on half the units and `9M/10` on the rest, and control `M/2`, the
    variance is the population variance of the treated outcomes, `((b - a)/2)²`
    (`var_dim_halves`, from `var_diffInMeans_one_const`), which equals `4M²/25` and exceeds
    `4M²/(N - 1)` once `N ≥ 28` (`var_dim_printed_bound_fails`).
- label: "§2.2 rate"
  sketch: |
    Conditional: the `O(1/N)` rate needs `N_A` to stay away from `0` and `N`. If
    `cN ≤ N_A ≤ (1 - c)N`, then both `1/N_A` and `1/N_B` are at most `1/(cN)`, and combining with
    `var_diffInMeans_le_range` gives `Var ≤ (hi - lo)²/(cN)` (`var_diffInMeans_le_of_balanced`).
    Along an eventually balanced sequence this is a `Asymptotics.IsBigO` bound with constant
    `(hi - lo)²/c` (`var_diffInMeans_isBigO`). Without balance the rate fails: with `N_A = 1` and
    treated outcomes `M/4`, `3M/4` on the two halves the variance is the constant `M²/16`
    (`var_dim_halves`), which is not `O(1/N)` since `1/N → 0`
    (`var_dim_rate_fails_unbalanced`).
- label: "Proposition 2"
  sketch: |
    The Lean proof is the paper's exact computation. First the variance of the Horvitz-Thompson
    estimator is split as `Var θ̂_A + Var θ̂_B - 2 Cov` (`var_htExp_decomp`). Then `var_hatY` and
    `cov_hatY` express each term through the exposure probabilities, which under the Bernoulli
    design are `p^|Sᵢ|`, `p^|Sᵢ ∪ Sⱼ|` and `p^|Sᵢ|(1 - p)^|Sⱼ|·1(Sᵢ ∩ Sⱼ = ∅)`
    (`expProb_grp_true`, `jointProb_grp_true_true`, `jointProb_grp_true_false`). At `p = 1/2`,
    `pow_div_pow_union` and `(1 - 2⁻ⁿ)/2⁻ⁿ = 2ⁿ - 1` turn these into the displayed coefficients
    `2^|Sᵢ ∩ Sⱼ| - 1` and the overlap indicator. The all-pairs form for any `p`
    (`var_htGrp_bernoulli`) is the same computation without the substitution `p = 1/2`.
- label: "Example 3 (closed form)"
  sketch: |
    Corrected: the appendix's `h_N` drops a factor `(N - 1)/N` on the pair terms, so its exact
    sandwich is false (at `N = 2`, `p = 1`, outcomes `≡ C`, the variance is `8C²`, not the printed
    `12C²`). The Lean route first fixes one graph: for constant outcomes `var_htGrp_bernoulli`
    gives `hGrp S C = (2C²/N²) Σᵢ Σⱼ (2^|Sᵢ ∩ Sⱼ| - 1(Sᵢ ∩ Sⱼ = ∅))` (`var_htGrp_const`). Then
    it takes the expectation over `G(N, p)` termwise, using `E 2^|N̄ᵢ| = 2(1 + p)^{N-1}`
    (`E_two_pow_card_cnb`), `E 2^|N̄ᵢ ∩ N̄ⱼ| = (1 + 3p)(1 + p²)^{N-2}` (`E_two_pow_card_inter`) and
    `Pr(N̄ᵢ ∩ N̄ⱼ = ∅) = (1 - p)(1 - p²)^{N-2}` (`Pr_disjoint_cnb`), diagonal separately from the
    `N - 1` off-diagonal terms per row (`E_er_hGrp`). The sandwich `h_N(K) ≤ E_G Var ≤ h_N(M)`
    (`E_er_var_bounds`) follows by comparing each graph's variance with `hGrp` at `K` and `M`
    (`hGrp_le_var_le`, which uses nonnegativity of the coefficients) and applying monotonicity of
    expectation.
- label: "Example 3 (sparse)"
  sketch: |
    Start from the upper half of the sandwich, `E_G Var ≤ h_N(M)` (`E_er_var_bounds`). For
    `p ≤ 1/N`, `(1 + p)^{N-1} ≤ e^{(N-1)p} ≤ e`; the pair term
    `(1 + 3p)(1 + p²)^{N-2} - (1 - p)(1 - p²)^{N-2}` is bounded by `(e + 1)x + 4pe` with
    `x = (N - 2)p²`, using `(1 + p²)^n ≤ e^x ≤ 1 + e x` (`exp_le_one_add_e_mul`) and Bernoulli's
    inequality `1 - x ≤ (1 - p²)^n`. Since `x N ≤ 1` and `p N ≤ 1`, the pair term times `N` is at
    most `5e + 1`, so `N · h_N(M)/(2M²) ≤ 20.5` and `E_G Var ≤ 41 M²/N`
    (`E_var_htExp_le_sparse`). This proves the paper's `O(1/N)` with an explicit constant.
- label: "Example 3 (dense)"
  sketch: |
    Corrected: the paper claims `E_G Var ≥ 4e^{(N-1)/√N}K²/N`, but `(1 + 1/√N)^{N-1}` is about
    `e^{√N - 1/2}`, smaller than `e^{(N-1)/√N}`. Counterexample: with `N = 36`, `p = 1/6`, outcomes
    `≡ 21` and `K = 20`, the exact value `hER 36 (1/6) 21` (from `E_er_hGrp`) is below
    `4 · 310.3 · 400/36`, and `310.3 < e^{35/6}` (`exp_35_div_6_gt`), so the printed bound fails
    (`E_var_htExp_printed_dense_fails`). The repair drops the pair term, which is nonnegative
    (`pair_term_nonneg`), to get `h_N(K) ≥ 4K²(1 + p)^{N-1}/N` (`hER_ge`), and then uses
    `(1 + 1/√N)^{N-1} ≥ e^{√N - 1}`, proved from `log(1 + t) ≥ t/(1 + t)`
    (`one_add_inv_sqrt_pow_ge`), for `E_G Var ≥ 4K²e^{√N - 1}/N` (`E_var_htExp_ge_dense`).
    The bound still diverges.
- label: "Proposition 3"
  sketch: |
    The main-text form is another instance of `unbiasedOn_separable_iff`: the average primary
    effect `(1/N) Σᵢ Yᵢ(Z⁽ⁱ⁾)` is `Σ_z φ_z(Y(z))` with `φ_z(y) = (1/N) Σᵢ 1(z = Z⁽ⁱ⁾) yᵢ`, so
    under the Bernoulli design (`p = 2⁻ᴺ`) unbiased estimators are exactly
    `C(z) + (2ᴺ/N) Σᵢ 1(z = Z⁽ⁱ⁾) yᵢ` with `Σ C = 0` (`unbiasedOn_primaryEffect_iff`). The
    appendix restatement with `2ᴺ` in place of `2ᴺ/N` has mean `N θ`
    (`E_singletonPrimaryEst`), so for `N ≥ 2` it is biased at a constant schedule
    (`not_unbiasedOn_primaryEstAppendix`); this is a typo in the restatement.
- label: "Equation (5)"
  sketch: |
    Counting. The effective treatments of a reference group `s` are all restrictions `z|_s`, and
    every pattern in `s → Bool` occurs, so there are `2^|s|` of them (`card_effective`). The
    informative set of `Yᵢ(Z)` is the product set that fixes the coordinates in `s` to `z` and
    leaves the others free, with full support under the Bernoulli design, so it has
    `2^{N - |s|}` elements (`card_informative`, via `Fintype.piFinset`). Dividing by the `2ᴺ`
    assignments gives `2^{-|s|} = 1/Eᵢ` (`fraction_informative`).
- label: "Table 2"
  sketch: |
    The expectations come from the Erdős-Rényi moments: `E_G Eᵢ = E 2^|N̄ᵢ| = 2(1 + p)^{N-1}`
    (`E_er_effective`, via `card_effective` and `E_two_pow_card_cnb`) and
    `E_G Fᵢ = (1 - p/2)^{N-1}/2` (`E_er_fraction`, via `fraction_informative` and
    `E_half_pow_card_cnb`). The limits are then statements about these closed forms. At
    `p = 1/N`, `(1 + t/N)^{N-1} → eᵗ` (`tendsto_one_add_div_pow_pred`) gives `2e` and
    `1/(2√e)` (`tendsto_effective_sparse`, `tendsto_fraction_sparse`). At `p = 1/√N`,
    `(1 + 1/√N)^{N-1} ≥ e^{√N - 1}` (`one_add_inv_sqrt_pow_ge`) sends the first row to `∞`, and
    `(1 - 1/(2√N))^{N-1} ≤ e^{-(√N - 1)/2}` (`one_sub_inv_two_sqrt_pow_le`) with squeezing sends
    the second to `0` (`tendsto_effective_dense`, `tendsto_fraction_dense`). The statements
    about the expectations themselves, for any sequence of populations, are
    `tendsto_E_card_effTreat_sparse` and its three siblings.
```
