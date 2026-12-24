# Proof check: average direct and indirect effects (Hu, Li & Wager)

**Date:** 2026-10-01; reviewed and revised 2026-12-23
**Source:** Hu, Li & Wager, "Average direct and indirect causal effects under interference",
*Biometrika* 109(4), 1165–1172, 2022; doi:10.1093/biomet/asac008; arXiv:2104.03802v4. Citation
checked against Crossref (title, authors, volume, issue, pages) and the arXiv listing. LaTeX
`main.tex` from the arXiv source (the Biometrika-class manuscript), read in full:

- §1–2: Assumption 1, Definitions 1–4 (ADE, AIE, AOE, infinitesimal policy effect), Theorem 1,
  Remark 1;
- §3: the Hudgens–Halloran direct effect, `τ_IE(π, π')`, exposure-mapping contrasts, `τ_AMR`, and
  Remark 2 (the `1/n` scaling);
- §4: Examples 1–3; §5 (Discussion) and its three plotted settings (Figure 1);
- Appendix A (HT estimators, condition (A.2), Theorem 2) and Appendix B (proofs of Theorems 1–2
  and the derivations for Examples 1–3).

**Numbering.** Definitions 1–4 are `defi:ADE`, `defi:AIE`, `defi:AOE`, `defi:NUDGE`; Theorem 1
is `theo:overall`, Theorem 2 `theo:unbiased`. Remark 1 is the "accurate estimation" remark in §2,
Remark 2 the scaling remark in §3. Equations are cited by label (`exam1`, `exam3_targets2`,
`eq:HT-AIE`, `eq:network`, called (A.2) below).

**Method.**

- **Read by hand:** every statement and every proof in Appendix B.
- **Lean:** the paper-independent files are `ExperimentLib/Core/Design/BernoulliPoly.lean`
  (Bernoulli expectations as polynomials in `π`, their partial and diagonal derivatives),
  `ExperimentLib/Core/Model/DirectIndirect.lean` (the estimands for any design, the `linB` and HT
  building blocks), and `ExperimentLib/Core/Model/DirectIndirectBernoulli.lean` (Theorems 1 and 2,
  Appendix A). The rest is in `ExperimentLib/Papers/HuLiWager/` ("Files" below). They build on
  Causalean's `DesignBased` designs (Bernoulli, complete randomization, compound two-stage) and its
  Sävje–Aronow–Hudgens layer (`UnknownInterference.EATE`, `htEst_unbiased`, `E_htSummand`).
- **Exact computation:** `tests/test_exact_hu_li_wager.py` (50 tests, all passing). Designs are
  explicit probability tables over all assignments of 2 to 9 units, outcomes are integer tables or
  the paper's models, everything in `fractions.Fraction`; derivatives of `E_π[Ȳ]` are taken on its
  exact polynomial.
- **Review:** the 2026-12-23 review re-derived every result from the v4 LaTeX before reading this
  note, and a second reviewer back-translated the Lean without the paper. Their findings were
  checked against the LaTeX and the Lean before being applied ("Verification").

**Modeling choices.**

- *Potential outcomes* are `y j z` for the full assignment `z : U → Bool`, as in Causalean's
  `UnknownInterference`. The pair effect `pairEffect y i j z = Yⱼ(wᵢ = 1; z₋ᵢ) − Yⱼ(wᵢ = 0; z₋ᵢ)`
  is the paper's building block; `ade`, `aie`, `aoe` take any `FiniteDesign (U → Bool)`, so
  non-Bernoulli designs (Example 3, cluster randomization) are covered.
- *Bernoulli expectations off `[0, 1]`.* Definition 4 differentiates `π ↦ E_π[Ȳ]`, which needs
  `π` in an open set. `bernPoly π f` is the same sum of products for every real `π`
  (`bernPoly_eq_E` on `[0, 1]ⁿ`), and `infEffect` differentiates it.
- *Structural models.* Noise `εᵢ` with `E(εᵢ | W) = 0` is read, as the paper says, structurally:
  `εᵢ` is part of the fixed potential outcome and does not depend on `w`.
- *Condition (A.2)* is imposed only for `i ≠ j` (`RespectsGraph`). Read literally for `i = j`
  with `E_ii = 0` it would rule out direct effects; the estimator never uses `j = i`.

Read from: LaTeX source, arXiv v4. The 2026-12-23 backfill (source line and paper outline) read
`main.tex` of arXiv:2104.03802v4 in `~/data/experiment-lib/papers/2104.03802/src/` on 2026-12-23. The original
check (2026-10-01) read the LaTeX `main.tex` from the arXiv source; which arXiv version it read
is unrecorded. The published Biometrika text was not compared.

## Summary

The paper's definitions, both theorems, the estimators in Appendix A, and the final displays of
Examples 1 to 3 are right. One displayed value is wrong, `τ_AIE = √n` in Remark 2, and six
places have misprints with no consequence ("Severities"). "Lean" below means a theorem in this
repository, and "exact" means the Python test with rational arithmetic.

| Claim | Verdict | Finding | Rests on |
|---|---|---|---|
| Definition 3: `τ_AOE = τ_ADE + τ_AIE` | asStated | none | Lean, any design (`aoe_eq_ade_add_aie`) |
| §2: without interference `τ_ADE` is the ATE and `τ_AIE = 0` | asStated | none | Lean, any design (`ade_sutva`, `aie_eq_zero_of_noInterference`) |
| §2: `τ_ADE` is Sävje et al.'s estimand | asStated | none; their Definition of the EATE was read (arXiv:1711.06399) | Lean (`ade_eq_EATE`) |
| **Theorem 1**: `τ_AOE(π) = τ_INF(π)` in a Bernoulli design | asStated | none | Lean, `π ∈ [0, 1]ⁿ` (`infEffect_eq_aoe`) |
| §2: with constant `π`, `τ_INF = d/dπ₀ E_{π₀}[Ȳ]` | asStated | none | Lean (`infEffect_const`, `deriv_bernPoly_const_eq_aoe`) |
| Remark 1: both effects always admit unbiased estimators in Bernoulli experiments | asStated | none | Lean (`exists_unbiased_ade_aie`) |
| Appendix A: the HT estimator of `τ_ADE` is unbiased | asStated | none | Lean (`hlw_ht_ade_unbiased`) |
| **Theorem 2**: the HT estimator of `τ_AIE` is unbiased under (A.2) | asStated | none; (A.2), which the theorem's text leaves implicit, cannot be dropped | Lean (`E_htAIE_eq_aie_of_respectsGraph`, `htAIE_biased_of_missing_edge`) |
| §3: `τ_HH,DE = τ_ADE` in a Bernoulli design; under complete randomization `τ_HH,DE ≠ 0` is possible with no direct effects | asStated | none | Lean (`hhDE_bernoulli`, `hh_crd_counterexample`) |
| §3: display of `τ_IE(π, π')` | asStated, nit | misprint: `E_π` appears in both terms, the second should be `E_π'` | Lean for the intended display (`hhIE_bernoulli`) and for the literal one being zero (`ieContrast_self`) |
| §3: normalizing like `τ_AMR` "would invalidate Theorem 1" | asStated | none | Lean (`amr_normalization_counterexample`) |
| **Remark 2**: `Yᵢ(w) = (∑wⱼ − nπ)/√(nπ(1 − π))` gives `τ_AIE = √n` | corrected, minor | **wrong value**: `τ_AIE = (n − 1)/√(nπ(1 − π))`; at `n = 4`, `π = 1/2` it is `3`, not `2`. It does diverge at the rate `√n`, with constant `1/√(π(1 − π)) ≥ 2` | Lean (`remark_aie`, `remark_aie_counterexample`, `remark_aie_tendsto`) |
| Example 1: `τ_ADE = β₂`, `τ_AIE = β₃`, any design | asStated, nit | needs every unit to have a neighbour (else the model has a `0/0`); the derivation swaps `i` and `j` in the effect of `i` on `j`, and the sum is unchanged | Lean (`ade_aie_limOutcome`, `aie_limOutcome_eq`, `pairEffect_limOutcome`); exact for the swap |
| Example 2: `τ_ADE = mean βᵢ`, `τ_AIE = (1/n)∑ᵢ∑_{j≠i} νᵢⱼ`, any design | asStated, nit | the derivation writes `νᵢⱼ` for the effect of `i` on `j`, which is `νⱼᵢ`; the sum is unchanged | Lean (`ade_aie_satOutcome`); exact for the swap |
| Example 3 (`exam3_targets2`), two-stage design | asStated, nit | the line before the display of `τ_AIE` prints `P(Cᵢ = 1)` for `P(Cᵢ = 0)`; the display is right | Lean (`ade_aie_twoStage_expoOutcome`, `twoStage_spill_coef`) |
| Example 3, large clusters | corrected, nit | the sentence prints "`τ_ADE` is approximately `τ_SPILL,0` times …" where `τ_AIE/(m − 1)` is meant; the corrected approximations have error `ρ/m` times a fixed contrast | Lean (`twoStage_large_cluster`, `twoStage_large_cluster_counterexample`) |
| Consistency, CLT | not in the paper | its remarks defer to Sävje et al. and Li and Wager (2022, AoS) | |

Beyond the paper, §6 relates the AIE to this library's cluster-randomization results:
`ht_bias_linB_eq_neg_aieCross`, `E_tauHat_linB_eq`, `aie_linearOutcome`, `aieCross_linearOutcome`,
`aoe_linearOutcome_sub_gate`, and `bias_linearOutcome_eq_aieCross`.

## Paper outline

Added by the 2026-12-23 backfill, after the Lean was written. Statements are cut from the v4
LaTeX by line range, with comments removed; the paper's macros are left as written (`\cb` is
braces, `\p` parentheses, `\EE[\pi]{X}` is `E_\pi(X)`, `\PP` is a probability, `\NUDGE` is INF).
Entries named by section or appendix are unnumbered claims.

```yaml
estimand: 'tau_ADE, tau_AIE, and their sum tau_AOE (Definitions 1-3), and the infinitesimal policy effect tau_INF(pi) (Definition 4)'
settings:
  any-design:
    random: 'the assignment vector W only'
    fixed: 'potential outcomes Y_i(w), w in {0,1}^n'
    law: 'any distribution of W on {0,1}^n'
    results: ["Definition 1", "Definition 2", "Definition 3", "Section 2, no interference", "Section 2, ADE is the SAH estimand", "Section 3, exposure-mapping contrasts", "Remark 2", "Example 1", "Example 2"]
  bernoulli:
    random: 'the assignment vector W only'
    fixed: 'potential outcomes and the probabilities pi'
    law: 'W_i independent Bernoulli(pi_i), pi in (0,1)^n'
    results: ["Definition 4", "Theorem 1", "Section 2, constant π", "Remark 1", "Appendix A, HT estimator of the ADE", "Appendix A, HT estimator of the AIE", "Theorem 2", "Section 3, Hudgens–Halloran direct effect", "Section 3, τ_IE display", "Section 3, τ_AMR normalization", "Remark 2, distributional claims", "Figure 1"]
  complete-or-stratified:
    random: 'the assignment vector W only'
    fixed: 'potential outcomes'
    law: 'completely randomized or stratified designs'
    results: ["Section 3, Hudgens–Halloran direct effect"]
  two-stage:
    random: 'which clusters are treated and which unit in each treated cluster'
    fixed: 'potential outcomes, which depend on own treatment and on whether a cluster-mate is treated'
    law: 'n/m clusters of size m; rho n/m clusters treated by complete randomization, then one uniformly chosen unit treated in each'
    results: ["Example 3", "Example 3, large clusters"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}
      \label{assu:PO}
      For units $i = 1, \, \ldots, \, n$, there are potential outcomes \smash{$Y_i(w) \in \RR$},
      \smash{$w \in \cb{0, \, 1}^n$} such that, given a treatment vector
      \smash{$W \in \cb{0, \, 1}^n$}, we observe outcomes \smash{$Y_i = Y_i(W)$}.
      \end{assumption}
    inherits: []
    depends_on: []
    readings:
      - choice: 'Which randomness expectations are over'
        reading: 'over the treatment assignment only, with potential outcomes held fixed'
        evidence: 'Section 2 says so just before Assumption 1 (main.tex 279-280)'
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{defi:ADE}
      Under Assumption \ref{assu:PO}, the average direct effect of a binary treatment
      is
      \begin{equation}
      \label{eqn:ADE}
      \tau_{\ADE} = \frac{1}{n} \sum_{i=1}^n E\cb{Y_i(w_i = 1; W_{-i}) - Y_i(w_i = 0; W_{-i})}.
      \end{equation}
      \end{definition}
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{defi:AIE}
      Under Assumption \ref{assu:PO}, the average indirect effect of a binary treatment
      is
      \begin{equation}
      \label{eqn:AIE}
      \tau_{\AIE} = \frac{1}{n}\sum_{i = 1}^n \sum_{j \neq i}  E \cb{Y_j(w_i=1;W_{-i})-Y_j(w_i=0;W_{-i}) }.
      \end{equation}
      \end{definition}
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{defi:AOE}
      Under Assumption \ref{assu:PO}, the average overall effect of a binary treatment is
      \begin{align}
      \label{eqn:AOE}
      \tau_{\AOE} = \tau_{\ADE} + \tau_{\AIE} =\frac{1}{n}\sum_{i = 1}^n \sum_{j=1}^n  E\cb{Y_j(w_i=1;W_{-i})-Y_j(w_i=0;W_{-i}) }.
      \end{align}
      \end{definition}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings: []
  - label: "Section 2, Bernoulli design"
    kind: "definition"
    source: "own"
    statement: |
      We use the term Bernoulli design to refer to an experiment where there is
      a deterministic vector $\pi \in (0, \, 1)^n$ such that the treatments $W_i$
      are generated as
      $W_i \, \sim \, \operatorname{Bernoulli}(\pi_i)$ for all $i = 1, \, \ldots, \, n$,
      independently of each other and of the potential outcomes $\cb{Y_i(w)}$.
      For a Bernoulli design with treatment probabilities $\pi \in [0, \, 1]^n$, we write
      $\EE[\pi]{\cdot}$ for expectations over the random treatment assignment, and write $\tau_{\ADE}(\pi)$, $\tau_{\AIE}(\pi)$ and
      $\tau_{\AOE}(\pi)$ for the corresponding direct, indirect and overall effects.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: 'The range of pi'
        reading: 'pi in (0,1)^n for the design; E_pi is also written for pi in [0,1]^n'
        evidence: 'the two ranges are stated in consecutive sentences'
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}
      \label{defi:NUDGE}
      Under Assumption \ref{assu:PO} and in a Bernoulli design, the infinitesimal policy effect is
      \begin{equation}
      \label{eqn:NUDGE}
      \tau_{\NUDGE}(\pi) = \mathbf{1} \cdot \nabla_{\pi} \EE[\pi]{\frac{1}{n}\sum_{i = 1}^n Y_i} = \sum_{k=1}^n \frac{\partial}{\partial \pi_k} \EE[\pi]{\frac{1}{n}\sum_{i = 1}^n Y_i}.
      \end{equation}
      \end{definition}
    inherits: ["Assumption 1"]
    depends_on: ["Section 2, Bernoulli design"]
    readings:
      - choice: 'How E_pi is differentiated at a point of the boundary'
        reading: 'derivatives are taken at pi in (0,1)^n, where the Bernoulli design is defined'
        evidence: 'Definition 4 is stated in a Bernoulli design, which has pi in (0,1)^n'
  - label: "Section 2, no interference"
    kind: "result"
    source: "own"
    statement: |
      In a study without interference, $\tau_{\ADE}$ matches the usual average treatment effect \eqref{eq:ATE}.
      The definition of $\tau_{\AIE}$ formally mirrors that of $\tau_{\ADE}$, and in the no-interference case we clearly have
      $\tau_{\AIE} = 0$.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: 'What no interference means'
        reading: 'Y_i(w) depends on w only through w_i'
        evidence: 'the introduction: Y_i is not affected by W_j for any j != i'
  - label: "Section 2, ADE is the SAH estimand"
    kind: "result"
    source: "cited: savje2017average"
    statement: |
      The definition of the direct effect $\tau_{\ADE}$ is standard. It follows from averaging $Y_i(w_i = 1; W_{-i}) - Y_i(w_i = 0; W_{-i})$, referred to as the direct causal effect by \citet{halloran1995causal}.
      \citet{savje2017average} provide a recent in-depth discussion on this estimand.
      This estimand measures the average effect of an intervention $W_i$
      on the unit being intervened on---while marginalizing over the rest of the treatment assignments.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings:
      - choice: 'Whether the sentence asserts an identity of estimands'
        reading: 'tau_ADE is the direct-effect estimand that Savje, Aronow and Hudgens study'
        evidence: 'the text only says they discuss this estimand; Definition def:eate of arXiv:1711.06399 is the design expectation of the assignment-conditional average effect'
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{theo:overall}
      Under Assumption \ref{assu:PO} and in a Bernoulli design,
      \smash{$\tau_{\AOE}(\pi) = \tau_{\NUDGE}(\pi)$}.
      \end{theorem}
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 3", "Definition 4"]
    readings: []
  - label: "Section 2, constant π"
    kind: "result"
    source: "own"
    statement: |
      If treatment assignment probabilities are constant, i.e., there is a $\pi_0 \in (0, \, 1)$ such that $\pi_i = \pi_0$ for all $i = 1, \, \ldots, \, n$, then $\tau_{\NUDGE}(\pi)$ takes on a particularly simple form,
      \smash{$\tau_{\NUDGE}(\pi) =  {d}/{d\pi_0} \, \EE[\pi_0]{n^{-1} \sum_{i=1}^n Y_i}$}.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 4"]
    readings: []
  - label: "Remark 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      Accurate estimation of $\tau_{\ADE}$ and $\tau_{\AIE}$ is an interesting
      question beyond the scope of this paper. In Appendix
      \ref{sec:unbiased}, we show that both $\tau_{\ADE}$ and $\tau_{\AIE}$
      always admit unbiased estimators in Bernoulli experiments.
      However, the precision of these unbiased estimators
      will depend on the interference pattern. \citet{li2020random}
      study estimators for $\tau_{\ADE}$ and $\tau_{\AIE}$ in the context of a
      random graph model for interference, including improvements in settings where simple
      unbiased estimators are unstable.
      \end{remark}
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 1", "Definition 2", "Appendix A, HT estimator of the ADE", "Theorem 2"]
    readings:
      - choice: 'What "always admit unbiased estimators" means'
        reading: 'for every pi in (0,1)^n there is a function of W and the observed outcomes whose mean is the effect for every outcome schedule, with no interference graph assumed'
        evidence: 'Appendix A says the graph condition is not required in principle and is vacuous for the complete graph'
  - label: "Appendix A, HT estimator of the ADE"
    kind: "result"
    source: "cited: savje2017average, technical appendix (implicit)"
    statement: |
      As above, the case of the average direct effect is already well understood in the literature. The Horvitz-Thompson
      estimator for $\tau_{\ADE}(\pi)$ is \citep{savje2017average}
      \begin{equation}
      \label{eq:HT-ADE}
      \htau_{\ADE}(\pi) = \frac{1}{n} \sum_{i = 1}^n \cb{\frac{W_i Y_i}{\pi_i} - \frac{(1 - W_i) Y_i}{1 - \pi_i}}.
      \end{equation}
      Furthermore, as is implicitly established in the technical appendix of \citet{savje2017average}, this estimator is
      unbiased in Bernoulli-randomized experiments, i.e., \smash{$E\cb{\htau_{\ADE}(\pi)} = \tau_{\ADE}(\pi)$}.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Condition (A.2)"
    kind: "assumption"
    source: "own"
    statement: |
      Next, in discussing estimators for $\tau_{\AIE}(\pi)$, we will work under a
      network interference model whereby the analyst has access to an interference graph $E_{ij} \in \cb{0, \, 1}$
      and knows that the $j$-th unit's potential outcomes are unaffected by the treatment given to the $i$-th unit
      whenever $E_{ij} = 0$, i.e.,
      \begin{equation}
      \label{eq:network}
      Y_j(w_i = 0; \, w_{-i}) = Y_j(w_i = 1; \, w_{-i}) \text{   whenever   } E_{ij} = 0,
      \end{equation}
      for all $i,j = 1, \, \ldots, \, n$ and $w_{-i} \in {0, \, 1}^{n-1}$. This type of assumption is not required in principle; and
      in particular, the condition \eqref{eq:network} is vacuous if $E_{ij} = 1$ for all pairs $(i, \, j)$, i.e., if we assume that
      any treatment can affect any outcome. However, assumptions of this type are ubiquitous in practice, see, e.g.,
      Examples \ref{exam:1} and \ref{exam:3} considered in Section \ref{sec:models}, and when we have access to a sparse interference graph
      they can considerably improve the precision with which we can estimate indirect effects.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: 'Whether the condition applies to i = j'
        reading: 'it is used for i != j only'
        evidence: 'read for i = j with E_ii = 0 it would remove direct effects; the estimator and the proof of Theorem 2 use j != i only'
      - choice: 'Direction of the edge E_ij'
        reading: 'E_ij = 0 means the treatment of i does not affect the outcome of j'
        evidence: 'the display (eq:network); Example 1 uses the opposite direction'
  - label: "Appendix A, HT estimator of the AIE"
    kind: "definition"
    source: "own"
    statement: |
      Given this setup, the Horvitz-Thompson estimator for $\tau_{\AIE}(\pi)$ is
      \begin{equation}
      \label{eq:HT-AIE}
      \htau_{\AIE}(\pi) = \frac{1}{n} \sum_{i = 1}^n \sum_{\cb{j \neq i \, : \, E_{ij} = 1}} \cb{\frac{W_i Y_j}{\pi_i} - \frac{(1 - W_i) Y_j}{1 - \pi_i}}.
      \end{equation}
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Condition (A.2)"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}
      \label{theo:unbiased}
      Under Assumption \ref{assu:PO} and in a Bernoulli trial, the Horvitz-Thompson estimator \eqref{eq:HT-AIE} is unbiased
      for the average indirect effect, \smash{$E\cb{\htau_{\AIE}(\pi)} = \tau_{\AIE}(\pi)$}.
      \end{theorem}
    inherits: ["Assumption 1", "Section 2, Bernoulli design", "Condition (A.2)"]
    depends_on: ["Definition 2", "Appendix A, HT estimator of the AIE"]
    readings:
      - choice: 'Whether the interference graph condition is a hypothesis; the statement names only Assumption 1 and a Bernoulli trial'
        reading: 'the graph in the estimator satisfies (eq:network)'
        evidence: 'the text before the theorem sets up the estimator under that model, and the proof uses it for pairs with no edge'
      - choice: 'Range of pi'
        reading: 'pi in (0,1)^n'
        evidence: 'the Bernoulli design of Section 2; the estimator divides by pi_i and 1 - pi_i'
  - label: "Section 3, Hudgens–Halloran direct effect"
    kind: "result"
    source: "own"
    statement: |
      In the case of direct effects, the main alternative to Definition \ref{defi:ADE} is the following proposal from
      \citet{hudgens2008toward} that relies on conditional expectations,
      \begin{equation*}
      \label{eqn:HH_ADE}
      \tau_{\HH, \operatorname{DE}} =  \frac{1}{n} \sum_{i=1}^n \cb{\EE{Y_i \cond W_i = 1} - \EE{Y_i \cond W_i = 0}}.
      \end{equation*}
      In a Bernoulli design, $\tau_{\HH, \operatorname{DE}} = \tau_{\ADE}$. However, in other designs, e.g., completely
      randomized designs or stratified designs, these two estimands do not match.
      As discussed in \citet{vanderweele2011effect} and \citet{savje2017average}, a major drawback of the definition $\tau_{\HH, \operatorname{DE}}$
      is that it conflates the effect of setting $w_i = x$ on the $i$-th unit's outcome, and the effect of setting $w_i = x$ on
      the distribution of $W_{-i}$. In particular, in completely randomized experiments, it's possible to have
      $\tau_{\HH, \operatorname{DE}} \neq 0$ even when $Y_i(w_i = 1, \, w_{-i}) = Y_i(w_i = 0, \, w_{-i})$ for
      all units and all possible treatment assignments. In contrast, $\tau_{\ADE}$ as defined in Definition \ref{defi:ADE}
      has a robust causal interpretation as a direct effect.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 1"]
    readings:
      - choice: 'Whether "these two estimands do not match" in other designs is a claim about every such design'
        reading: 'they need not match: there is a completely randomized design with tau_HH,DE != 0 and no direct effects'
        evidence: 'the following sentence says it is possible; without interference the two agree in a completely randomized design'
  - label: "Section 3, τ_IE display"
    kind: "definition"
    source: "cited: hudgens2008toward and vanderweele2011effect"
    statement: |
      Meanwhile, as discussed in the introduction, most available notions of indirect effects rely on explicit
      comparisons between two overall treatment assignment strategies.
      For example, \citet{hudgens2008toward} and \citet{vanderweele2011effect} propose a number of
      indirect effect estimands that, in the case of comparing two Bernoulli trials with randomization probabilities $\pi$ and $\pi'$, reduce to
      \begin{equation*}
      \label{eqn:HH}
      \tau_{\IE}(\pi, \, \pi') = \frac{1}{n} \sum_{i = 1}^{n} \sqb{E_\pi\cb{Y_{i}(w_i = 0 ; W_{-i})} - E_\pi\cb{Y_{i}(w_i = 0; W_{-i})}}.
      \end{equation*}
      In the case of non-Bernoulli trials, there are a number of subtleties analogous to the ones noted above; see
      \citet{vanderweele2011effect} for an in-depth discussion. \smash{$\tau_{\IE}(\pi, \, \pi')$}
      is an interesting quantity to consider if we can run many independent experiments that test different overall treatment level but,
      unlike $\tau_{\AIE}$, does not enable a researcher to describe indirect effects in a single randomized study.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: []
    readings:
      - choice: 'The printed display takes both expectations under pi'
        reading: 'the second expectation is under pi prime'
        evidence: 'tau_IE(pi, pi prime) compares two Bernoulli trials; as printed it is identically zero'
      - choice: 'What the display is claimed to be'
        reading: 'the value, for two Bernoulli trials, of the difference between the two designs in the mean of E(Y_i | W_i = 0)'
        evidence: 'the text says the cited estimands reduce to the display, and Section 3 describes the proposal of Hudgens and Halloran as relying on conditional expectations; the cited papers were not read'
  - label: "Section 3, exposure-mapping contrasts"
    kind: "definition"
    source: "cited: aronow2017estimating"
    statement: |
      Another popular approach to capturing indirect effects is via the exposure mapping approach developed in \citet{aronow2017estimating}.
      The main idea is to assume existence of functions $h_i : \cb{0, \, 1}^n \rightarrow \cb{1, \, \ldots, \, K}$ such that potential
      outcomes $Y_i(w)$ only depend on $w$ via the compressed representation $h_i(w)$, i.e., $Y_i(w) = Y_i(w')$ whenever
      $h_i(w) = h_i(w')$; see also \citet{karwa2018systematic}, \citet{leung2020treatment}
      and \citet{savje2021causal} for further discussions and extensions.
      One can then consider estimators of
      averages of potential outcome types and define treatment effects in terms of their contrasts,
      \begin{equation*}
      \label{eq:AS}
      \mu(k) = \frac{1}{n} \sum_{i = 1}^n E\cb{Y_i \cond h_i(W_i) = k}, \ \ \ \ \ \tau(k, \, k') = \mu(k') - \mu(k), \ \ \ \ \ 1 \leq k \neq k' \leq K.
      \end{equation*}
      Definitions of this type are again conceptually attractive and sometimes enable us to very clearly express
      the answer to a natural policy question; see, e.g., \citet{basse2019randomization}. However, they again require the
      analyst to consider specific policy interventions to be able to even talk about indirect effects, and can also be unwieldy
      to use as the number of possible exposure types $K$ gets large.
    inherits: ["Assumption 1"]
    depends_on: []
    readings: []
  - label: "Section 3, τ_AMR normalization"
    kind: "result"
    source: "own"
    statement: |
      Closest to the definition of $\tau_{\AIE}$ is the average marginalized response of \citet{aronow2020design}.
      They consider a setting where treatments are assigned to points in a geographic space, and seek to estimate
      the average effect of treatment at an intervention point outcomes at points that are a distance $d$ away,
      \begin{equation*}
      \label{eqn:AMR}
      \tau_{\AMR}(d;\pi) = \frac{1}{n} \sum_{i = 1}^{n} \sum_{j \in \mathcal{S}_i(d)} \frac{E_{\pi}\cb{Y_{j}(w_i = 1 ; W_{-i}) - Y_{j}(w_i = 0; W_{-i})}}{|\mathcal{S}_i(d)|},
      \ \ \mathcal{S}_i(d) = \{j : \Delta(i, \, j) = d\},
      \end{equation*}
      where $\Delta(i, \, j)$ measures the distance between points $i$ and $j$.
      This circle average bears resemblance to Definition \ref{defi:AIE} in the sense that both of them are marginalized
      over variation in $W_{-i}$ holding the treatment $W_i$ fixed. However, one key difference is the normalization factor
      $|\mathcal{S}_i(d)|^{-1}$ used in $\tau_{\AMR}$. Adding similar normalization to $\tau_{\AIE}$ would invalidate Theorem \ref{theo:overall}.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 2", "Theorem 1"]
    readings:
      - choice: 'What similar normalization of tau_AIE is'
        reading: 'divide unit i''s sum over j != i by n - 1, the case S_i = all other units'
        evidence: 'tau_AIE sums over all j != i; the paper does not spell out the normalized estimand'
      - choice: 'What it means to invalidate Theorem 1'
        reading: 'the sum of tau_ADE and the normalized effect differs from tau_INF for some potential outcomes'
        evidence: 'Theorem 1 is an identity over all potential outcomes, so one schedule where it fails suffices'
  - label: "Remark 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      Our definition of $\tau_{\AIE}(\pi)$ is normalized by $n$, not
      by the total number of summands $n(n-1)$, and one can ask whether this scaling is always the most natural one.
      We argue below that, in a number of popular models,
      $\tau_{\AIE}(\pi)$ coincides with interesting and interpretable quantities and converges as the number of units $n$ goes to infinity.
      In other models, however, our $1/n$ scaling may not be the best choice. For example,
      if we have a data-generating distribution with $Y_i(w) = (\sum_{j = 1}^n w_j - n \pi) / \sqrt{n \pi (1 - \pi)}$,
      the observed outcomes $Y_i$ will have a standard normal marginal distribution,
      but $\tau_{\AIE} = \sqrt{n}$ diverges. One should also note, however, that in this example $1/n \sum_{i = 1}^n Y_i$ does not concentrate.
      \end{remark}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 2"]
    readings:
      - choice: 'The design under which tau_AIE is computed'
        reading: 'any design: every pair effect of this outcome is the same constant'
        evidence: 'the pair effect does not depend on the other treatments'
  - label: "Remark 2, distributional claims"
    kind: "result"
    source: "own"
    statement: |
      if we have a data-generating distribution with $Y_i(w) = (\sum_{j = 1}^n w_j - n \pi) / \sqrt{n \pi (1 - \pi)}$,
      the observed outcomes $Y_i$ will have a standard normal marginal distribution,
      but $\tau_{\AIE} = \sqrt{n}$ diverges. One should also note, however, that in this example $1/n \sum_{i = 1}^n Y_i$ does not concentrate.
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Remark 2"]
    readings:
      - choice: 'Sense of "have a standard normal marginal distribution"'
        reading: 'approximately, as n grows, with W_j i.i.d. Bernoulli(pi)'
        evidence: 'Y_i is a standardized binomial for finite n, so it is not exactly normal'
  - label: "Example 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}
      \label{exam:1}
      In studying the spillover effects of insurance training sessions on insurance purchase, \citet{cai2015social}
      work in terms of a network model: There is an edge matrix $E_{ij} \in \cb{0, \,1}$, such that $W_j$ can only
      affect $Y_i$ if the corresponding units are connected by an edge, i.e., if $E_{ij} = 1$. They then consider a
      linear-in-means model parametrized in terms of this network. For our purpose,
      we focus on a simple variant of the model of \citet{cai2015social} considered in \citet{leung2020treatment},
      where only the effects of ego's treatment and the proportion of treated neighbors are considered as covariates.
      This results in a linear model induced by the structural equation
      \begin{equation}
      \label{exam1}
      Y_i = \beta_1+\beta_2 W_i +\beta_3 \frac{\sum_{j\ne i} E_{ij}W_j}{\sum_{j\ne i} E_{ij}} + \varepsilon_i, \ \ \EE{\varepsilon_i \cond W} = 0.
      \end{equation}
      In words, the probability of insurance purchase is modeled as a linear function of whether the farmer attends the insurance training sessions, and the proportion of friends who attend the session. The relation \eqref{exam1} should be taken as a structural model, meaning that we can generate potential outcomes $Y_i(w)$ by plugging candidate assignment vectors $w$ into \eqref{exam1}, i.e., \smash{$Y_i(w) = \beta_1 + \beta_2 w_i + \beta_3 \sum_{j \neq i} E_{ij} w_j / \sum_{j \neq i} E_{ij} + \varepsilon_i$}, for all $w \in \cb{0, \, 1}^n$.
      Under this model, it can be shown that under Assumption \ref{assu:PO},
      $\tau_{\ADE} = \beta_2$, and $\tau_{\AIE}=\beta_3$,
      i.e., the estimands from Definitions \ref{defi:ADE} and \ref{defi:AIE}
      map exactly to the parameters in model \eqref{exam1} regardless of the experimental design.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: 'Direction of the edge E_ij'
        reading: 'E_ij = 1 means W_j can affect Y_i'
        evidence: 'the example says so; Condition (A.2) uses the opposite direction'
      - choice: 'Units with no neighbour, where the proportion is 0/0'
        reading: 'every unit has a neighbour'
        evidence: 'the model is otherwise undefined; the derivation of tau_AIE = beta_3 needs it'
      - choice: 'The derivation in Appendix B gives the effect of i on j as beta_3 E_ij / sum_(j != i) E_ij'
        reading: 'beta_3 E_ji divided by the number of units that affect j'
        evidence: 'equation (exam1) with i and j exchanged; the double sum is the same'
  - label: "Example 2"
    kind: "result"
    source: "own"
    statement: |
      The model in Example \ref{exam:1} assumes the the $i$-th unit responds in the same way to treatment assigned to any of
      its neighbors. However, this restriction may be implausible in many areas; for example, in social networks, there is evidence
      that some ties are stronger than others, and that peer effects are larger along strong ties \citep{bakshy2012role}.
      A natural generalization of Example \ref{exam:1} that allows for variable strength ties is to consider a saturated structural linear model
      \begin{equation}
      \label{exam2}
      Y_i = \alpha_i + \beta_iW_i + \sum_{j\ne i}\nu_{ij}W_j  + \varepsilon_i, \ \ \EE{\varepsilon_i \cond W} = 0,
      \end{equation}
      which allows for both unit-specific direct and indirect effects. Here the individual parameters in this model are
      not identifiable; however, under \eqref{exam2},
      $\tau_{\ADE}=\frac{1}{n}\sum_{i=1}^n \beta_i$, and
      $\tau_{\AIE}=\frac{1}{n}\sum_{i=1}^n\sum_{j\ne i} \nu_{ij}$,
      i.e., our estimands can be understood as averages of the unit-level parameters, again regardless of the design.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: 'The derivation in Appendix B gives the effect of i on j as nu_ij'
        reading: 'nu_ji'
        evidence: 'equation (exam2) for unit j; the double sum is the same'
  - label: "Example 2, identifiability"
    kind: "result"
    source: "own"
    statement: |
      which allows for both unit-specific direct and indirect effects. Here the individual parameters in this model are
      not identifiable; however, under \eqref{exam2},
    inherits: ["Assumption 1"]
    depends_on: ["Example 2"]
    readings: []
  - label: "Example 3"
    kind: "result"
    source: "own"
    statement: |
      In studying the effect of persuasion campaigns or other types of messaging, one may assume
      that people respond most strongly if they get a communication directly addressed to them, but can also
      respond if a member of their neighborhood or their household gets a communication. This assumption can
      be formalized in terms of the following model: Each unit has 4 potential outcomes defined as
      \begin{equation}
      \label{exam3}
      Y_i = \begin{cases}
      Y_i(\text{treated \& exposed}) & \text{if $W_i = 1$ and $i$ has a treated neighbor}, \\
      Y_i(\text{treated}) & \text{if $W_i = 1$ but $i$ has no treated neighbors}, \\
      Y_i(\text{exposed}) & \text{if $W_i = 0$ but $i$ has a treated neighbor}, \\
      Y_i(\text{none}) & \text{if $W_i = 0$ and $i$ has no treated neighbors}.
      \end{cases}
      \end{equation}
      Models of this type are considered by \citet{sinclair2012detecting} for studying voter mobilization, and by
       \cite{basse2018analyzing} and \citet{basse2019randomization} for studying anti-absenteeism interventions.
      Natural treatment effect parameters to consider following \eqref{eq:AS} include the average self-treatment
      and spillover effects
      \begin{alignat*}{2}
      \label{eq:self_spill}
      \tau_{\text{SELF},1} &= \frac{1}{n} \sum_{i = 1}^n \cb{Y_i(\text{treated \& exposed}) - Y_i(\text{exposed})}, \quad
      \tau_{\text{SELF},0} &&= \frac{1}{n} \sum_{i = 1}^n \cb{Y_i(\text{treated}) - Y_i(\text{none})},\nonumber\\
      \tau_{\text{SPILL},1} &= \frac{1}{n} \sum_{i = 1}^n \cb{Y_i(\text{treated \& exposed}) - Y_i(\text{treated})}, \quad
      \tau_{\text{SPILL},0} &&= \frac{1}{n} \sum_{i = 1}^n \cb{Y_i(\text{exposed}) - Y_i(\text{none})}.
      \end{alignat*}
      Unlike the previous two examples, the connection between $\tau_{\ADE}$ and $\tau_{\AIE}$ to $\tau_{\text{SELF}}$ and $\tau_{\text{SPILL}}$ differs substantially across experimental designs, especially when the design introduces correlation between the units. For the purpose of illustration, we study it in a multi-stage completely randomized design considered in previous works \citep{sinclair2012detecting, basse2018analyzing, basse2019randomization}. In particular, we focus on the case where there are in total $n/m$ clusters of size $m$. On the first stage, $\rho\cdot n/m$ clusters are assigned to treatment, and $(1-\rho)\cdot n/m$ clusters are assigned to control; on the second stage, a single unit in each treated cluster is randomly chosen to be treated, and all the other units are assigned to control. We can then calculate the marginal distribution of $W_{-i}$ and obtain
      \begin{equation}
      \label{exam3_targets2}
      \begin{split}
      &\tau_{\ADE} = \p{\rho-\frac{\rho}{m}}\tau_{\text{SELF},1}+\p{1-\rho+\frac{\rho}{m}}\tau_{\text{SELF},0},\\
      &\tau_{\AIE} = (m-1)\cb{\frac{\rho}{m}\tau_{\text{SPILL},1}+\p{1-\rho+\frac{\rho}{m}}\tau_{\text{SPILL},0} }.
      \end{split}
      \end{equation}
      Therefore, our estimands can be regarded as weighted averages of the treatment effect parameters. Moreover, when the cluster size $m$ is large, $\tau_{\ADE}$ is approximately the average of $\tau_{\text{SELF},1}$ and $\tau_{\text{SELF},0}$, weighted by the assignment probability during the first stage, while  $\tau_{\ADE}$ is approximately $\tau_{\text{SPILL},0}$ times the probability of being assigned to the control group during the first stage, and the factor $m-1$ simply
      accounts for the fact that, any treatment will spread spillover effects to $m-1$ neighbors.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1", "Definition 2"]
    readings:
      - choice: 'Which units are neighbours'
        reading: 'the other m - 1 units of the same cluster'
        evidence: 'the design paragraph and the derivation in Appendix B'
      - choice: 'Whether the counts are integers'
        reading: 'n/m, rho n/m are integers, clusters have equal size m'
        evidence: 'the design assigns rho n/m clusters of size m'
      - choice: 'The line before the final display of tau_AIE in Appendix B, whose coefficient on Y_i(exposed) - Y_i(none) is (m - 1) pr(C_i = 1) + pr(W_i = 0 and C_i = 1)'
        reading: '(m - 1) pr(C_i = 0) + pr(W_i = 0 and C_i = 1)'
        evidence: 'the next line, the final display, is (m - 1)(1 - rho + rho/m), which is the second expression; the first equals it only at rho = 1/2'
  - label: "Example 3, large clusters"
    kind: "result"
    source: "own"
    statement: |
      Moreover, when the cluster size $m$ is large, $\tau_{\ADE}$ is approximately the average of $\tau_{\text{SELF},1}$ and $\tau_{\text{SELF},0}$, weighted by the assignment probability during the first stage, while  $\tau_{\ADE}$ is approximately $\tau_{\text{SPILL},0}$ times the probability of being assigned to the control group during the first stage, and the factor $m-1$ simply
      accounts for the fact that, any treatment will spread spillover effects to $m-1$ neighbors.
    inherits: ["Assumption 1"]
    depends_on: ["Example 3"]
    readings:
      - choice: 'The second "tau_ADE"'
        reading: 'tau_AIE/(m - 1)'
        evidence: 'the display for tau_AIE and the clause on the factor m - 1; tau_ADE has no SPILL term'
      - choice: 'Sense of "approximately" when m is large'
        reading: 'the difference is rho/m times a contrast of the four average effects, so it vanishes as m grows with those bounded'
        evidence: 'the display (exam3_targets2)'
  - label: "Figure 1"
    kind: "result"
    source: "own"
    statement: |
      In Figure \ref{fig:curves}, we illustrate this phenomenon in a Bernoulli experiment by plotting $\tau_{\ADE}(\pi)$ and $\tau_{\AIE}(\pi)$
      as a function of $\pi$ in the following three structural models with constant treatment probabilities $\pi$,
      \begin{equation}
      \label{eq:settings}
      \begin{split}
      &\text{\it 1:} \ \ Y_i = \frac{\sum_{i \neq j} E_{ij}W_j}{300} + \frac{2 W_i}{3} + \varepsilon_i, \ \ \ \ \ \
      \text{\it 2:} \ \ Y_i = 1 - \p{1 - \frac{\sum_{i \neq j} E_{ij}W_j}{\sum_{i \neq j} E_{ij} }}^2 \p{1 - \frac{W_i}{2}} + \varepsilon_i, \\
      &\text{\it 3:} \ \  Y_i = W_i\cb{e_i - 3\p{e_i - \frac{1}{2}}^3} + \varepsilon_i, \ \ \ e_i = \frac{\sum_{i \neq j} E_{ij}W_j}{\sum_{i \neq j} E_{ij} },
      \end{split}
      \end{equation}
      where in each case $\EE{\varepsilon_i \cond W} = 0$. Here, qualitatively, Setting 1 resembles the one considered
      by \citet{cai2015social} and \citet{leung2020treatment} as discussed in Example 1 from Section \ref{sec:models},
      Setting 2 exhibits a type of herd immunity where units are more sensitive to treatment when most of their neighbors
      are untreated, while Setting 3 has complicated non-linear interference effects. We then see that, in Setting 1,
      $\tau_{\ADE}(\pi)$ and $\tau_{\AIE}(\pi)$ do not vary with $\pi$, but in Settings 2 and 3 they do---and may even
      change signs.
      \caption[LoF entry]{
      Illustration of $\tau_{\ADE}$, $\tau_{\AIE}$, $\tau_{\NUDGE}$ and $\EE[\pi]{Y_i}$: The purple curve corresponds to the expected potential outcome $\EE[\pi]{Y_i}$. The slope of the line segments on the purple curve, i.e., the derivative of $\EE[\pi]{Y_i}$, is the same as the value of the blue curve ($\tau_{\NUDGE}$). Theorem \ref{theo:overall} establishes that $\tau_{\NUDGE} = \tau_{\ADE} + \tau_{\AIE}$.
      In the plots, the blue curve ($\tau_{\NUDGE}$) corresponds to the sum of the red curve and the green curve.
      We consider the three settings listed in \eqref{eq:settings} where, in all cases, we
      assume constant treatment assignment probabilities $\pi_i = \pi_0$ and take the
      number of neighbors to be $\sum_{i \neq j} E_{ij} = 100$. \vspace{-\baselineskip}}
    inherits: ["Assumption 1", "Section 2, Bernoulli design"]
    depends_on: ["Definition 1", "Definition 2", "Definition 4", "Theorem 1"]
    readings: []
symbols:
  - name: 'E_ij'
    meaning: 'interference edge; in Appendix A i acts on j, in Example 1 and the settings of Figure 1 j acts on i'
  - name: 'pi'
    meaning: 'vector of treatment probabilities; pi_0 the common value'
  - name: '1/n'
    meaning: 'tau_AIE is a sum over ordered pairs i != j divided by n, not by n(n-1)'
  - name: 'rho'
    meaning: 'share of clusters treated in the first stage of Example 3'
  - name: 'C_i'
    meaning: 'indicator that unit i is in a treated cluster (Appendix B, Example 3)'
  - name: 'W_{-i}'
    meaning: 'in the derivations for Example 3, only the other units of the cluster of i'
```

## 1. Definitions 1–3

- `τ_AOE = τ_ADE + τ_AIE` splits the double sum into its diagonal and off-diagonal parts
  (`aoe_eq_ade_add_aie`).
- Without interference (`sutvaOutcome`), every off-diagonal pair effect is zero, so
  `τ_AIE = 0`, and `τ_ADE` is the ATE (`ade_sutva`), for every design.
- `τ_ADE` is `D.E (ACATE y)`, Causalean's `EATE` for Sävje, Aronow & Hudgens (`ade_eq_EATE`).
  So Causalean's SAH results (unbiasedness, consistency under restricted interference) apply to
  `ade` directly.

## 2. Theorem 1

The proof writes `E_π'[Yᵢ]` as affine in `π'_k` and differentiates. In Lean:

- `bernPoly_update`: `bernPoly (π with πₖ = t) f = t·E_π[f(wₖ = 1)] + (1 − t)·E_π[f(wₖ = 0)]`
  for every real `π`, `t`. The key step (`sum_prod_erase_ite`) sums the other coordinates'
  weights against `f` on the slice `zₖ = b`; the off-slice sum equals the on-slice sum by flipping
  coordinate `k`.
- So the partial derivative is the switch effect `margEffect π f k`, at every point
  (`hasDerivAt_bernPoly_update`), and `τ_INF(π) = ∑ₖ margEffect` (`infEffect_eq_sum_margEffect`).
- `margEffect π Ȳ k = (1/n) ∑ⱼ E_π[pairEffect k j]` on `[0, 1]ⁿ` (`margEffect_meanOutcome`), which
  gives `infEffect_eq_aoe`.
- Constant probabilities: the derivative of `t ↦ E_t[Ȳ]` is computed by the product rule on
  `∏ᵢ wᵢ(t)` (`hasDerivAt_bernPoly_const`); it is the same sum of switch effects. So
  `τ_INF(t·1) = d/dt E_t[Ȳ]` (`infEffect_const`) and both equal `τ_AOE` (`deriv_bernPoly_const_eq_aoe`).

The paper's Bernoulli design has `π ∈ (0, 1)ⁿ` (the paragraph before Definition 3).
`infEffect_eq_aoe` covers `[0, 1]ⁿ`; for every real `π`, `infEffect_eq_sum_margEffect` gives `τ_INF`
as the sum of the switch effects. Exact: `test_theorem1_partials`, `test_theorem1_constant_pi`,
`test_theorem1_any_real_pi` (also checks that `E_π[Ȳ]` is affine in each `πₖ`).

## 3. Remark 1, Appendix A, and Theorem 2

- **HT for the ADE.** The paper credits Sävje et al. Causalean proves it (`htEst_unbiased`);
  `hlw_ht_ade_unbiased` restates it for `ade`.
- **Theorem 2.** For every pair, `E[Wᵢ Yⱼ/πᵢ − (1 − Wᵢ) Yⱼ/(1 − πᵢ)] = E[pairEffect i j]`
  (`E_htPair`). This is Causalean's `E_htSummand` applied to the outcome `y j`, because unit `i`'s
  coin is independent of the rest. Pairs without an edge have zero pair effect by (A.2), so
  summing over edges gives `τ_AIE` (`E_htAIE_eq_aie_of_respectsGraph`). The proof in Appendix B is correct.
- **(A.2) is needed.** If unit 1's outcome is unit 0's treatment and the analyst's graph omits
  `0 → 1`, the estimator has mean zero while `τ_AIE = 1/2` (`htAIE_biased_of_missing_edge`). This is
  one instance, not a proof that (A.2) is necessary for every schedule.
- Unbiasedness needs `π ∈ (0, 1)ⁿ` (the estimator divides by `πᵢ` and `1 − πᵢ`).
- **Remark 1.** On the complete graph (A.2) is vacuous, so for every `π ∈ (0, 1)ⁿ` both effects have
  an unbiased estimator that uses only `W` and the observed outcomes (`exists_unbiased_ade_aie`).
- **Edge direction (not an error).** Example 1 sets `E_ij = 1` when `j` affects `i`; Appendix A when
  `i` affects `j`. Each section defines its own, and each Lean statement follows its section. A
  reader who puts Example 1's matrix into the estimator of Appendix A needs its transpose: on a
  directed 3-cycle with `β₃ = 1` and `π = 1/2` the estimator has mean 0 with the matrix as given and
  1 = `τ_AIE` with the transpose (exact, `test_edge_direction_conventions`).

Exact: `test_theorem2_ht_aie_unbiased` (random directed graphs, outcomes respecting them),
`test_theorem2_needs_graph_condition`.

## 4. §3: alternative definitions

- **Hudgens–Halloran direct effect.** With `E[Yᵢ | Wᵢ = b] = E[1(Wᵢ = b) Yᵢ]/P(Wᵢ = b)` (`armMean`),
  a Bernoulli design gives `E[1(Wᵢ = b) g(W)] = P(Wᵢ = b)·E[g(W with wᵢ = b)]`
  (`E_ind_mul_bernoulli`), so `τ_HH,DE = τ_ADE` (`hhDE_bernoulli`, `π ∈ (0, 1)ⁿ`).
- **Complete randomization.** Two units, exactly one treated, unit 0's outcome equal to unit 1's
  treatment, unit 1's outcome zero. No unit's own treatment changes its outcome at any assignment,
  so `τ_ADE = 0`, but `E[Y₀ | W₀ = 1] = 0`, `E[Y₀ | W₀ = 0] = 1`, so `τ_HH,DE = −1/2`
  (`hh_crd_counterexample`). The paper says that in completely randomized or stratified designs the
  two estimands "do not match"; this is read as "need not match", since without interference both
  are the ATE. A completely randomized design is a stratified design with one stratum, so the
  example covers both.
- **`τ_IE(π, π')`.** The display reads `E_π{Yᵢ(wᵢ = 0; W₋ᵢ)} − E_π{Yᵢ(wᵢ = 0; W₋ᵢ)}`, which is zero
  for every outcome (`ieContrast_self`). The second expectation should be under `π'`. With that
  reading the paper's claim is that the proposals of Hudgens and Halloran and of VanderWeele and
  Tchetgen Tchetgen reduce to the display for two Bernoulli trials. `hhIE_bernoulli` proves it for
  the difference between designs in the average of `E[Yᵢ | Wᵢ = 0]`, the form §3 gives for the
  direct effect. The two cited papers were not read.
- **`τ_AMR` normalization.** Three units, each adding 1 to the others' outcomes: `τ_AIE = 2`, the
  normalized version `1`, `τ_ADE = 0`, so `τ_ADE + normalized = 1 ≠ 2 = τ_INF` under every
  Bernoulli design (`amr_normalization_counterexample`).
- Not formalized: exposure-mapping contrasts `μ(k)`, `τ(k, k')` (the Aronow–Samii estimands,
  `ExperimentLib/Papers/AronowSamii/`). The display writes `hᵢ(Wᵢ)` where `hᵢ(W)` is meant, since
  `hᵢ` is defined on `{0, 1}ⁿ` (read in the LaTeX).

Exact: `test_hh_equals_ade_bernoulli`, `test_hh_crd_counterexample`, `test_ie_corrected_and_printed`,
`test_amr_normalization_breaks_theorem1`.

## 5. Remark 2 and the examples of §4

- **Remark 2: the value is wrong.** Every pair effect of
  `Yᵢ(w) = (∑ⱼ wⱼ − nπ)/√(nπ(1 − π))` is `1/√(nπ(1 − π))`, so
  `τ_AIE = (n − 1)/√(nπ(1 − π))` under every design (`remark_aie`), not `√n`. At `n = 4`,
  `π = 1/2` the scale is `1` and `τ_AIE = 3 ≠ 2` (`remark_aie_counterexample`). On the grid
  `n = 2, …, 6` and `π ∈ {1/4, 1/3, 1/2, 2/3}` the two agree only at `n = 2`, `π = 1/2` (exact). The
  remark's point holds: `τ_AIE/√n → 1/√(π(1 − π))`, so `τ_AIE` diverges at the rate `√n`
  (`remark_aie_tendsto`). The limit is at least 2, so `√n` is not the leading term either. The
  other claims (`Yᵢ` is approximately standard normal; `Ȳ` does not concentrate) are distributional
  and were not formalized.
- **Example 1.** Pair effects: `β₂` on oneself, `β₃ E_ji/dⱼ` from `i` to `j` (`pairEffect_limOutcome`).
  Summing over `i` first gives `β₃` for each unit with `dⱼ > 0`, so
  `τ_AIE = β₃ · #{j : dⱼ > 0}/n` (`aie_limOutcome_eq`) and `τ_AIE = β₃` when every unit has a
  neighbour (`ade_aie_limOutcome`), for every design. The appendix writes `β₃ E_ij/∑_{j≠i} E_ij` for
  the effect of `i` on `j`, with `i` and `j` swapped relative to the model. On the path 0–1–2 the
  effect of 0 on 1 is `β₃/2` and the printed value is `β₃`; the double sums agree (exact,
  `test_example1_printed_pair_effect`).
- **Example 2.** The saturated model is `linB` with `B_ii = βᵢ`, `B_ij = νᵢⱼ`
  (`satOutcome_eq_linB`); then `pairEffect_linB` (`= B_ji`) gives both formulas for every design
  (`ade_aie_satOutcome`, via `ade_linB`, `aie_linB'`). The appendix writes `νᵢⱼ` for the effect of
  `i` on `j`; the model gives `νⱼᵢ`. With two units, `ν₀₁ = 1` and `ν₁₀ = 0`, unit 0 has no effect on
  unit 1 and the printed value is 1; the double sum is unchanged (exact,
  `test_example2_printed_pair_effect`). Not formalized: "the individual parameters are not
  identifiable".
- **Example 3.** Proved in two steps.
  - *General form.* For any design that treats at most one unit per cluster
    (`AtMostOnePerCluster`), treats each unit with probability `q`, and clusters of size `m`:
    exposure is the cluster-mates' treated count (`nbrInd_eq_sum`), with mean `(m − 1)q`; within a
    cluster, unit `i`'s effect on `j` is `1(Wⱼ) τ_SPILL,1,j + 1(no cluster-mate of i treated)
    τ_SPILL,0,j` on the support (`pairEffect_expo_same_cluster`); across clusters it is zero. So
    `τ_ADE = (m − 1)q τ_SELF,1 + (1 − (m − 1)q) τ_SELF,0` and
    `τ_AIE = (m − 1)(q τ_SPILL,1 + (1 − (m − 1)q) τ_SPILL,0)` (`ade_expoOutcome_eq`, `aie_expoOutcome_eq`).
  - *The paper's design.* `twoStageDesign`: Causalean's complete randomization of `R` of `K`
    clusters, compounded with a uniform member per cluster, pushed to unit assignments. It treats
    at most one unit per cluster (`twoStage_atMostOne`) and each unit with probability
    `(R/K)/m` (`twoStage_marg`, from `E_compound_factor` and `completeRandomization_incl`). With
    `ρ = R/K`, `q = ρ/m`, `(m − 1)q = ρ − ρ/m` and `1 − (m − 1)q = 1 − ρ + ρ/m`, which is
    `exam3_targets2` (`ade_aie_twoStage_expoOutcome`).
  - *A typo in the derivation.* The line before the final display of `τ_AIE` has `τ_SPILL,0`
    coefficient `(m − 1)P(Cᵢ = 1) + P(Wᵢ = 0, Cᵢ = 1)`. With `P(Cᵢ = 0)` in the first term it is
    `(m − 1)(1 − ρ + ρ/m)`, the coefficient of the display; as printed it is
    `(m − 1)ρ + ρ(m − 1)/m`, which equals that only at `ρ = 1/2`. `twoStage_spill_coef` proves both
    with the probabilities computed from `twoStageDesign`. With `K = 3` clusters of size 3 and one
    treated, the enumerated coefficient is 14/9 and the printed line gives 8/9 (exact). One symbol is
    wrong and the next line is right, so this is a nit.
  - *Large clusters.* The sentence after the display says "`τ_ADE` is approximately `τ_SPILL,0`
    times the probability of control" where it means `τ_AIE/(m − 1)`. The corrected approximations
    have exact errors: `τ_ADE − (ρτ_SELF,1 + (1 − ρ)τ_SELF,0) = (ρ/m)(τ_SELF,0 − τ_SELF,1)` and
    `τ_AIE/(m − 1) − (1 − ρ)τ_SPILL,0 = (ρ/m)(τ_SPILL,1 + τ_SPILL,0)` (`twoStage_large_cluster`). Read
    literally the sentence fails: with own effect 1 and no spillover, `τ_ADE = 1` at every `m` and
    `τ_SPILL,0 = 0` (`twoStage_large_cluster_counterexample`).

Exact: `test_example1_linear_in_means`, `test_example1_isolated_unit`, `test_example2_saturated`,
`test_example3_formulas` (four `(K, m, R)` designs, enumerated), `test_example3_printed_intermediate_line`,
`test_example3_large_clusters`, `test_remark_scaling`, `test_remark_scaling_squares`.

Not checked: the Figure 1 curves (Settings 2–3 are nonlinear; Setting 1 is Example 1 with
`β₂ = 2/3`, `β₃ = 100/300`, so its flat curves follow from `ade_aie_limOutcome`). By hand only: in
Setting 3 the slope `1 − 9(e − 1/2)²` of `e − 3(e − 1/2)³` is negative near `e = 0` and positive at
`e = 1/2`, which fits the text's "may even change signs".

## 6. Links to the cluster-randomization results

The AIE gives `b_n` a causal reading.

- **The linear interference model `linB`** (`ExperimentLib/Results/LinearInterference.lean`). The cross-cluster AIE, `(1/n) ∑ᵢ ∑_{j : C(j) ≠ C(i)} E[pairEffect i j]`, is
  `cutMass(B, C)/n` under every design (`aieCross_linB`). The cluster HT bias is `−cutMass/n` (`bias_linB`), so **the
  cluster HT bias is exactly minus the cross-cluster AIE** (`ht_bias_linB_eq_neg_aieCross`). The
  HT estimator targets `ADE + AIE − AIE_cross`, the direct effect plus the within-cluster indirect
  effect (`E_tauHat_linB_eq`). The GATE is the AOE for linear outcomes (`aoe_linB`).
- **Linear exposure model** (Viviano et al., Example 1;
  `ExperimentLib/Results/LinearExposure.lean`). For any unit-level design with
  marginals `p` (Bernoulli or cluster randomization, `unitDesign_marg`), with `s` the share of
  units that have a neighbour (`nbrShare`):
  - `τ_ADE = τd + (φ₁ − φ₀)p s` and `τ_AIE = (φ₁p + φ₀(1 − p)) s` (`ade_linearOutcome`,
    `aie_linearOutcome`). With `φ₁ = φ₀ = φ` the AIE is `φ s`, Example 1's `β₃`.
  - The cross-cluster AIE is `(φ₁p + φ₀(1 − p))·b_n` (`aieCross_linearOutcome`).
  - The HT bias is `−(φ₁(1 − p) + φ₀p)·b_n` (`bias_linearOutcome`), which is
    `−AIE_cross − (φ₁ − φ₀)(1 − 2p)·b_n` (`bias_linearOutcome_eq_aieCross`). So "bias = minus
    the cut indirect effect" holds exactly when `φ₁ = φ₀`
    (`bias_linearOutcome_equal_eq_neg_aieCross`) or `p = 1/2`. Otherwise the bias weights the
    spillovers with `1 − p` and `p` swapped.
  - `AOE − GATE = (φ₁ − φ₀)(2p − 1) s` (`aoe_linearOutcome_sub_gate`). The policy-relevant AOE
    and the project's GATE coincide at `p = 1/2` (the outcome is quadratic in the assignment, and
    a quadratic's secant slope over `[0, 1]` is its slope at the midpoint), and not otherwise
    when `φ₁ ≠ φ₀`.
- **For the write-up.** Under equal spillovers, `b_n` is the fraction of the average indirect
  effect that the clustering cuts, and choosing a clustering trades the bias `φ b_n` (the cut
  AIE) against variance. This is a design-free reading of the bias, since `τ_AIE` is defined
  from a single experiment.

Exact: `test_bridge_linear_exposure` (path, star with an isolated unit, 5-cycle; Bernoulli and
cluster designs; `p ∈ {1/4, 1/2, 2/3}`), `test_bridge_linB_bias_is_cross_aie`.

## Severities

The tags in `ExperimentLib/Papers/HuLiWager/Paper.lean` must agree with this list. Results not
listed have severity `none`. The levels are defined in the README ("Verdicts and severities"), and
misprints are graded by `docs/proof-check-guide.md`, section 1.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Remark 2 | corrected | minor | The displayed `τ_AIE = √n` is wrong (`(n − 1)/√(nπ(1 − π))`); the rate, and so the remark's point, stands. |
| Example 3, large clusters | corrected | nit | A slip in what the sentence asserts, so the printed claim fails, but it is one symbol: `τ_ADE` for `τ_AIE/(m − 1)`. |
| Example 3 | asStated | nit | A slip in the derivation that the next line corrects: `P(Cᵢ = 1)` for `P(Cᵢ = 0)`. |
| Section 3, `τ_IE` display | asStated | nit | A slip in a displayed definition whose meaning is plain: `E_π` for `E_π'`. The intended display is what is formalized. |
| Example 1 | asStated | nit | The derivation swaps `i` and `j`; the sum is unchanged. That every unit needs a neighbour is a condition the model presupposes, not an error. |
| Example 2 | asStated | nit | The derivation writes `νᵢⱼ` for `νⱼᵢ`; the sum is unchanged. |
| Section 3, exposure-mapping contrasts | notFormalized | nit | The display writes `hᵢ(Wᵢ)` for `hᵢ(W)`. |

Changes on 2026-12-23: "Example 3, intermediate line" (`falseCounterexample`, minor) is now part of
Example 3 as a nit, because the guide treats a proof slip that the next line corrects as a typo;
Example 3 and Example 2 went from none to nit; Example 1 from remark to nit; "Remark 1" and
"Example 3, large clusters" are new labels.

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 2, Remark 1, Appendix A, `τ_HH,DE` | `πᵢ ≠ 0` and `1 − πᵢ ≠ 0`, with `0 ≤ πᵢ ≤ 1` | the estimators and conditional means divide by them | stated: a Bernoulli design has `π ∈ (0, 1)ⁿ` |
| Theorem 2 | `RespectsGraph`: no edge `i → j` means no effect of `i` on `j`, for `i ≠ j` | without it the estimator can be biased (`htAIE_biased_of_missing_edge`) | stated before the theorem as (A.2), not in its text; restricting it to `i ≠ j` is weaker than the display |
| §3 `τ_IE` display | `1 − πᵢ ≠ 0`, `1 − π'ᵢ ≠ 0` | conditioning on `Wᵢ = 0` | stated: Bernoulli design |
| Example 1 | every unit has a neighbour | the model divides by the number of neighbours | presupposed by the display; `aie_limOutcome_eq` gives the value with `0/0` read as `0` |
| Examples 1 and 2 | `εᵢ` is a fixed number | the outcome is a function of `w` | the paper's structural reading of the models |
| Example 1, Remark 2 | at least one unit | division by `n` | implied by the setting |
| Example 3 | clusters of equal size `m ≥ 1`, and `R ≤ K` treated clusters | the design | stated |
| Example 3, large clusters; the corrected coefficient | `m > 1` | division by `m − 1`; at `m = 1` there is no indirect effect | implied: the claim is about large `m` |
| Remark 2, rate | `0 < π < 1` | the scale `√(nπ(1 − π))` is nonzero | implied by the display |

No cited result enters as a hypothesis.

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
`2026-12-23-hu-li-wager-review.txt` and `2026-12-23-hu-li-wager-fixes.txt`. The statements named
here were read. Paths are relative to `.lake/packages/` unless they start with `vendor/`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Partial derivatives of `E_π[f]` in `πₖ` (Theorem 1) | present, not used | `Optimization.hasDerivAt_multilinearExtension_update` and `Optimization.multilinearPartialDeriv_eq_expectation` (`PaperLib/PaperLib/Optimization/Combinatorial/MultilinearCalculus.lean`), for set functions `Finset E → ℝ` at every real point |
| Derivative along constant `π` (Margulis–Russo) | present, not used | `Cslib.BitString.hasDerivAt_bernoulliAverage` (`cslib-frontier/CslibFrontier/Foundations/BooleanAnalysis/MargulisRusso.lean`), for `(ι → Bool) → ℝ` at every real `p` |
| Unbiasedness of the HT summand and of the ADE estimator | present, used | `E_htSummand`, `htEst_unbiased` (`vendor/Causalean/Experimentation/UnknownInterference/Unbiased.lean`) |
| The expected average treatment effect | present, used | `EATE` (`vendor/Causalean/Experimentation/UnknownInterference/Basic.lean`) |
| Central limit theorem for Remark 2's `Yᵢ` | present, not used | `iIndepFun.tendstoInDistribution_bernoulli_sum` (`PaperLib/PaperLib/Probability/Concentration/BernoulliLil.lean`), for i.i.d. Bernoulli variables with exactly this normalization; `tendstoInDistribution_inv_sqrt_mul_sum_sub` (`mathlib/Mathlib/Probability/CentralLimitTheorem.lean`) for i.i.d. square-integrable ones |
| Exposure mappings and their estimands | present | `vendor/Causalean/Experimentation/DesignBased/PotentialOutcome.lean` (`Yobs`, `ProperlySpecified`), and `ExperimentLib/Papers/AronowSamii/` here |
| Non-identifiability of a saturated linear model (Example 2) | not found | terms `identifiab(le\|ility)`; the top files are about mixtures, codes, and language learning. Not needed: two parameter vectors with the same observed law would do |

`ExperimentLib/Core/Design/BernoulliPoly.lean` proves its own derivative lemmas. They predate the
search. They are kept because they are stated for `(U → Bool) → ℝ` with a separate `πᵢ` for each
unit, the form of Causalean's designs, and several papers use them; deriving them from the PaperLib
theorem would need the `Finset`-to-`Bool` translation and is a change to shared code.

## Not formalized or not checked

- Remark 2's distributional claims. The central limit theorem they need is upstream (above); they
  were not attempted.
- The exposure-mapping contrasts of §3, Example 2's identifiability remark, and Figure 1.
- Asymptotics: the paper has none. Consistency of the HT AIE estimator under bounded or growing
  degree would follow the pattern of the Aronow–Samii and Sävje et al. results and the
  dependency-graph CLT (`ExperimentLib/Core/Probability/GrowingDegreeCLT.lean`), but it is not a
  claim of this paper and was not attempted.
- Hudgens and Halloran, VanderWeele and Tchetgen Tchetgen, Aronow et al., and Li and Wager were not
  checked against the paper's descriptions of them. Sävje et al. (arXiv:1711.06399) was, for the
  estimand and for unbiasedness of the HT estimator.

## Files

In `ExperimentLib/Core/`:

- `Design/BernoulliPoly.lean`: `bernPoly`, `margEffect`, `bernPoly_update`, derivatives.
- `Design/OneOfTwo.lean`: two units, one treated.
- `Model/DirectIndirect.lean`: `pairEffect`, `ade`, `aie`, `aoe`, `aieCross`, `linB` lemmas,
  `htPair`, `E_htPair`, `E_ind_mul_bernoulli`.
- `Model/DirectIndirectBernoulli.lean`: `infEffect`, Theorems 1 and 2, the HT estimators.

In `ExperimentLib/Papers/HuLiWager/`:

- `HuLiWager.lean`: Remark 1, §3, Remark 2.
- `HuLiWagerExamples.lean`: Examples 1 and 2, the `linB` and linear exposure results of §6.
- `HuLiWagerExample3.lean`: Example 3.
- `Witness.lean`: satisfiability witnesses.
- `Paper.lean`: the index, by the paper's numbering.

Exact checks: `tests/test_exact_hu_li_wager.py`.

## Verification

Run on 2026-12-23, after the review fixes:

- `scripts/lake-locked.sh build ExperimentLib.Papers.HuLiWager.Paper` succeeds. The full library was
  not rebuilt.
- `scripts/axcheck.sh HuLiWager`: 31 `paper_result` aliases and 5 witnesses pass (standard axioms
  only, no vacuous alias, no missing witness).
- `tests/test_exact_hu_li_wager.py`: 50 tests pass in about 2 seconds.
- `check-note-outline.py`, `check-outline-coverage.py`, `check-grades.py`, and `check-sketches.py`
  pass with `--require`.
- The statements added in the fixes were graded by their author; a separate reader (2026-12-23)
  checked those grades and agreed with each.

## Statement grades

The reviewer's grades, updated for the statements changed on 2026-12-23. `d_ij(z)` is the effect of
unit `i`'s treatment on unit `j`'s outcome at `z`. The entries for `remark_1`, `sec_3_hh_crd`, `sec_3_ie`,
`remark_2_rate`, `example_3_printed_line`, `example_3_large_m`, and `example_3_large_m_counterexample`
were written by the agent that wrote those statements.

```yaml
- alias: def_3
  label: "Definition 3"
  grade: matched
  back_translation: |
    For every design D on assignments of a finite set of n units and every outcome schedule Y:
    AOE(D) = ADE(D) + AIE(D), where AOE = (1/n) sum_i sum_j E_D d_ij, ADE = (1/n) sum_i E_D d_ii,
    AIE = (1/n) sum_i sum_{j != i} E_D d_ij, and d_ij(z) = Y_j(z[i:=1]) - Y_j(z[i:=0]).
- alias: sec_2_ade_sutva
  label: "Section 2, no interference"
  grade: matched
  back_translation: |
    Let Y_i(z) = y1_i if z_i = 1 and y0_i if z_i = 0 (every schedule in which Y_i depends on z only
    through z_i has this form). Then for every design D: ADE(D) = (1/n) sum_i (y1_i - y0_i).
- alias: sec_2_aie_zero
  label: "Section 2, no interference"
  grade: matched
  back_translation: |
    If d_ij(z) = 0 for all i != j and all z (equivalently, each Y_j depends on z only through z_j),
    then AIE(D) = 0 for every design D.
- alias: sec_2_ade_eq_EATE
  label: "Section 2, ADE is the SAH estimand"
  grade: matched
  back_translation: |
    For every design D and schedule Y: ADE(D) = E_D[ (1/n) sum_i d_ii(W) ], Causalean's expected
    average treatment effect of Savje, Aronow and Hudgens.
- alias: thm_1_switch
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every real vector pi: tau_INF(pi) = sum_k [ P(pi, Ybar(.[k:=1])) - P(pi, Ybar(.[k:=0])) ],
    with P(pi, f) the Bernoulli expectation as a polynomial in pi and tau_INF the sum of its partial
    derivatives at Ybar. This is the derivative step of the proof, not tau_AOE = tau_INF.
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For every pi in [0,1]^n and every schedule Y: sum_k (d/dpi_k) E_pi[Ybar] = AOE(Bernoulli(pi)),
    the derivative being that of the polynomial extension of E_pi[Ybar].
- alias: sec_2_constant_pi
  label: "Section 2, constant π"
  grade: side result
  back_translation: |
    For every t in [0,1]: the derivative at t of s -> E_{s,...,s}[Ybar] equals AOE(Bernoulli(t,...,t)).
    This is the constant-probability form of Theorem 1; it does not mention tau_INF.
- alias: sec_2_constant_pi_deriv
  label: "Section 2, constant π"
  grade: matched
  back_translation: |
    For every real t: tau_INF(t,...,t) equals the derivative at t of s -> P((s,...,s), Ybar).
- alias: remark_1
  label: "Remark 1"
  grade: matched
  back_translation: |
    Let 0 < pi_i < 1 for every i. There are two functions T_ADE and T_AIE of an assignment and a
    vector of n reals such that, for every outcome schedule Y, under independent Bernoulli(pi_i)
    assignment: E[ T_ADE(W, (Y_j(W))_j) ] = ADE(Bernoulli(pi)) and
    E[ T_AIE(W, (Y_j(W))_j) ] = AIE(Bernoulli(pi)). The functions may depend on pi, not on Y.
- alias: app_A_ht_ade
  label: "Appendix A, HT estimator of the ADE"
  grade: matched
  back_translation: |
    For 0 < pi_i < 1 and every schedule Y, under independent Bernoulli(pi_i) assignment:
    E[ (1/n) sum_i ( W_i Y_i/pi_i - (1 - W_i) Y_i/(1 - pi_i) ) ] = ADE(Bernoulli(pi)).
- alias: thm_2
  label: "Theorem 2"
  grade: matched
  back_translation: |
    Let 0 < pi_i < 1 and G be a directed graph on the units such that for all i != j with no edge
    i -> j, d_ij(z) = 0 for every z. Then under independent Bernoulli(pi_i) assignment,
    E[ (1/n) sum_i sum_{j != i, i -> j} ( W_i Y_j/pi_i - (1 - W_i) Y_j/(1 - pi_i) ) ]
    = AIE(Bernoulli(pi)).
- alias: thm_2_complete
  label: "Theorem 2"
  grade: side result
  back_translation: |
    The special case of Theorem 2 with the complete graph: for 0 < pi_i < 1 and every schedule Y,
    E[ (1/n) sum_i sum_{j != i} ( W_i Y_j/pi_i - (1 - W_i) Y_j/(1 - pi_i) ) ] = AIE(Bernoulli(pi)).
    It records the paper's sentence that the network condition is vacuous for the complete graph.
- alias: thm_2_graph_needed
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Two units, Y_1(z) = z_0, Y_0 = 0, empty graph, any pi in [0,1]^2: the schedule violates the
    network condition, the expectation of the graph HT estimator is 0, and AIE = 1/2.
- alias: sec_3_hh_bernoulli
  label: "Section 3, Hudgens–Halloran direct effect"
  grade: matched
  back_translation: |
    For 0 < pi_i < 1 and every schedule Y, under Bernoulli(pi):
    (1/n) sum_i ( E[Y_i | W_i = 1] - E[Y_i | W_i = 0] ) = ADE(Bernoulli(pi)).
- alias: sec_3_hh_crd
  label: "Section 3, Hudgens–Halloran direct effect"
  grade: matched
  back_translation: |
    Two units, exactly one treated, each with probability 1/2, Y_0(z) = z_1, Y_1 = 0. Then
    d_ii(z) = 0 for both units and every assignment z; ADE = 0; and
    (1/n) sum_i ( E[Y_i | W_i = 1] - E[Y_i | W_i = 0] ) = -1/2.
- alias: sec_3_ie
  label: "Section 3, τ_IE display"
  grade: matched
  back_translation: |
    For pi, pi' in [0,1)^n and every schedule Y:
    (1/n) sum_i ( E_pi[Y_i | W_i = 0] - E_pi'[Y_i | W_i = 0] )
    = (1/n) sum_i ( E_pi[Y_i(w_i = 0; W_{-i})] - E_pi'[Y_i(w_i = 0; W_{-i})] ),
    with E_pi, E_pi' under independent Bernoulli assignment. The right side is the display of
    tau_IE(pi, pi') with its second expectation under pi', the reading in the outline.
- alias: sec_3_ie_typo
  label: "Section 3, τ_IE display"
  grade: side result
  back_translation: |
    With IE(D, D') = (1/n) sum_i ( E_D[Y_i(W[i:=0])] - E_D'[Y_i(W[i:=0])] ): for every design D and
    schedule Y, IE(D, D) = 0. So the display as printed (both expectations under the same design) is
    identically zero.
- alias: sec_3_amr_normalization
  label: "Section 3, τ_AMR normalization"
  grade: matched
  back_translation: |
    Three units, Y_j(z) = sum_{k != j} z_k. For every pi in [0,1]^3 under Bernoulli(pi): AIE = 2,
    (1/n) sum_i (1/(n-1)) sum_{j != i} E d_ij = 1, and ADE plus this normalized effect differs from
    tau_INF(pi). So the normalized analogue does not satisfy Theorem 1.
- alias: remark_2
  label: "Remark 2"
  grade: repair
  back_translation: |
    For a nonempty set of n units, any real pi, Y_i(z) = (sum_k z_k - n pi)/sqrt(n pi (1 - pi)) and
    every design D: AIE(D) = (n - 1)/sqrt(n pi (1 - pi)). (Outside 0 < pi < 1 both sides are 0 by
    Lean's sqrt and division conventions.)
- alias: remark_2_counterexample
  label: "Remark 2"
  grade: counterexample
  back_translation: |
    For n = 4, pi = 1/2, the outcomes of Remark 2 and every design D: AIE(D) = 3, while
    sqrt(4) = 2 (the printed value sqrt(n)).
- alias: remark_2_rate
  label: "Remark 2"
  grade: repair
  back_translation: |
    Let 0 < pi < 1 and, for each n, let D_n be any design on n + 1 units, with the outcomes of
    Remark 2 on n + 1 units. Then AIE(D_n)/sqrt(n + 1) -> 1/sqrt(pi (1 - pi)), AIE(D_n) -> infinity,
    and 1/sqrt(pi (1 - pi)) >= 2.
- alias: example_1_ade
  label: "Example 1"
  grade: matched
  back_translation: |
    U nonempty, N_i = { j != i : E_ij = 1 },
    Y_i(z) = b1 + b2 z_i + b3 (sum_{j in N_i} z_j)/|N_i| + eps_i with fixed eps_i and 0/0 = 0.
    For every design D: ADE(D) = b2 (no assumption that N_i is nonempty).
- alias: example_1_aie
  label: "Example 1"
  grade: matched
  back_translation: |
    Same model. For every design D: AIE(D) = b3 #{ i : N_i nonempty }/n, which is b3 when every unit
    has a neighbour.
- alias: example_1
  label: "Example 1"
  grade: regularity
  back_translation: |
    Same model, U nonempty and every N_i nonempty (so no denominator is zero): for every design D,
    ADE(D) = b2 and AIE(D) = b3.
- alias: example_2
  label: "Example 2"
  grade: matched
  back_translation: |
    Y_i(z) = alpha_i + beta_i z_i + sum_{j != i} nu_ij z_j + eps_i with fixed coefficients. For every
    design D: ADE(D) = (1/n) sum_i beta_i and AIE(D) = (1/n) sum_i sum_{j != i} nu_ij.
- alias: example_3_ade
  label: "Example 3"
  grade: matched
  back_translation: |
    Clusters of common size m; a unit is exposed if another member of its cluster is treated;
    Y_i = Y11_i, Y10_i, Y01_i, Y00_i by (own treatment, exposed). D is any design treating at most one
    unit per cluster on its support with P(W_k = 1) = q for all k. Then
    ADE(D) = (m-1) q S1 + (1 - (m-1) q) S0, where S1 = mean(Y11 - Y01), S0 = mean(Y10 - Y00).
- alias: example_3_aie
  label: "Example 3"
  grade: matched
  back_translation: |
    Same setting: AIE(D) = (m-1) ( q P1 + (1 - (m-1) q) P0 ), where P1 = mean(Y11 - Y10),
    P0 = mean(Y01 - Y00).
- alias: example_3
  label: "Example 3"
  grade: matched
  back_translation: |
    K clusters of size m >= 1; R of them chosen by complete randomization and one uniformly chosen
    member of each chosen cluster treated; rho = R/K. Then
    ADE = (rho - rho/m) S1 + (1 - rho + rho/m) S0 and
    AIE = (m-1) ( (rho/m) P1 + (1 - rho + rho/m) P0 ).
- alias: example_3_printed_line
  label: "Example 3"
  grade: side result
  back_translation: |
    K clusters of size m > 1, R of them chosen by complete randomization and one uniformly chosen
    member of each treated; rho = R/K; C_i = 1 if some member of the cluster of i is treated. For
    every unit i: (m-1) P(C_i = 0) + P(W_i = 0, C_i = 1) = (m-1)(1 - rho + rho/m); and
    (m-1) P(C_i = 1) + P(W_i = 0, C_i = 1) = (m-1)(1 - rho + rho/m) if and only if rho = 1/2.
    The first is the corrected proof line, the second the printed one.
- alias: example_3_large_m
  label: "Example 3, large clusters"
  grade: repair
  back_translation: |
    The design and outcomes of Example 3, with cluster size m > 1. Exactly, for every m:
    ADE - (rho S1 + (1 - rho) S0) = (rho/m)(S0 - S1), and
    AIE/(m - 1) - (1 - rho) P0 = (rho/m)(P1 + P0), where S1 = mean(Y11 - Y01),
    S0 = mean(Y10 - Y00), P1 = mean(Y11 - Y10), P0 = mean(Y01 - Y00).
- alias: example_3_large_m_counterexample
  label: "Example 3, large clusters"
  grade: counterexample
  back_translation: |
    The same design with any cluster size m >= 1 and a nonempty set of units, Y11 = Y10 = 1 and
    Y01 = Y00 = 0: ADE = 1, while (1 - rho) mean(Y01 - Y00) = 0. So the printed approximation of
    ADE by (1 - rho) P0 is off by 1 at every m.
```

## Proof sketches

```yaml
- label: "Definition 3"
  sketch: |
    For each unit `i`, split the sum over all `j` of the design expectation of the pair effect
    into the term `j = i` and the sum over `j ≠ i`. Summing over `i` and dividing by `n` gives
    `τ_AOE = τ_ADE + τ_AIE` (`aoe_eq_ade_add_aie`), for any design.
- label: "Section 2, no interference"
  sketch: |
    For outcomes `y1ᵢ` if treated and `y0ᵢ` if not, each own-treatment pair effect is the constant
    `y1ᵢ − y0ᵢ`, so `τ_ADE` is their average (`ade_sutva`). If every effect of `i` on `j ≠ i` is
    zero, each off-diagonal expectation vanishes and `τ_AIE = 0`
    (`aie_eq_zero_of_noInterference`). Both hold for any design.
- label: "Section 2, ADE is the SAH estimand"
  sketch: |
    Causalean's `EATE` is the design expectation of the average own-treatment effect with the
    others' assignments held fixed. Pulling the factor `1/n` and the finite sum out of the
    expectation gives `ade` (`ade_eq_EATE`).
- label: "Theorem 1"
  sketch: |
    Extend `E_π` to every real `π` as the polynomial `bernPoly`. It is affine in each `π_k`
    (`bernPoly_update`, obtained by flipping coordinate `k`), so each partial derivative is the
    effect of switching `k` from control to treatment (`hasDerivAt_bernPoly_update`), and `τ_INF`
    is their sum at any real `π` (`infEffect_eq_sum_margEffect`). On `[0, 1]ⁿ` each switch effect
    on `Ȳ` is `(1/n) ∑ⱼ E_π` of the pair effects of `k` (`margEffect_meanOutcome`), and summing
    over `k` gives `τ_AOE` (`infEffect_eq_aoe`).
- label: "Section 2, constant π"
  sketch: |
    Differentiate `t ↦ E_t[Ȳ]` by the product rule over the coin weights
    (`hasDerivAt_bernPoly_const`); the derivative is the sum over `k` of the switch effects. On
    `[0, 1]` this sum is `τ_AOE` (`deriv_bernPoly_const_eq_aoe`), and at every real `t` it is the
    sum of partial derivatives that defines `τ_INF` (`infEffect_const`).
- label: "Remark 1"
  sketch: |
    Take the Horvitz–Thompson estimators of Appendix A as functions of the assignment and the observed
    outcomes. The one for `τ_ADE` is unbiased by `hlw_ht_ade_unbiased`. The one for `τ_AIE`, on the
    complete graph, is unbiased for every outcome schedule by `E_htAIE_eq_aie_complete`, since the graph
    condition is then vacuous.
- label: "Appendix A, HT estimator of the ADE"
  sketch: |
    Rewrite `τ_ADE` as Causalean's `EATE` (`ade_eq_EATE`) and apply Causalean's unbiasedness of
    the Horvitz–Thompson estimator under a Bernoulli design with probabilities in `(0, 1)`
    (`htEst_unbiased`).
- label: "Theorem 2"
  sketch: |
    By linearity, take one ordered pair at a time. Unit `i`'s coin is independent of the others,
    so the weighted term for `(i, j)` has the expectation of the effect of `i` on `j`
    (`E_htPair`, from Causalean's `E_htSummand`). A pair with no edge has zero effect by the graph
    condition, so the sum over edges has mean `τ_AIE` (`E_htAIE_eq_aie_of_respectsGraph`). The
    complete graph is a special case. If unit 1's outcome is unit 0's treatment and the graph has
    no edges, the estimator is an empty sum while `τ_AIE = 1/2` (`htAIE_biased_of_missing_edge`).
- label: "Section 3, Hudgens–Halloran direct effect"
  sketch: |
    Under a Bernoulli design `E[1(Wᵢ = b) g(W)] = P(Wᵢ = b) E[g(W with wᵢ = b)]`
    (`E_ind_mul_bernoulli`), so each arm mean is the expectation with `wᵢ` set to `b`, and their
    differences average to `τ_ADE` (`hhDE_bernoulli`). For the failure under complete
    randomization, take two units with exactly one treated and let unit 0's outcome be unit 1's
    treatment: there are no direct effects, but direct computation gives the contrast `−1/2`
    (`hh_crd_counterexample`).
- label: "Section 3, τ_IE display"
  sketch: |
    Under a Bernoulli design the mean of `Yᵢ` given `Wᵢ = 0` is the mean of `Yᵢ` with `wᵢ` set to 0
    (`armMean_bernoulli`), because unit `i`'s coin is independent of the others. Apply this under `π`
    and under `π'` and average the differences (`hhIE_bernoulli`). As printed, both expectations are
    under `π`, and then each difference is zero whatever the outcomes (`ieContrast_self`).
- label: "Section 3, τ_AMR normalization"
  sketch: |
    Three units each add 1 to the outcome of each other unit. Every off-diagonal effect is 1 and
    every direct effect 0, so `τ_AIE = 2` and the version divided by `n − 1` is 1. Theorem 1
    (`infEffect_eq_aoe`) gives `τ_INF = 2`, which `τ_ADE` plus the normalized effect misses
    (`amr_normalization_counterexample`).
- label: "Remark 2"
  sketch: |
    Every pair effect of the printed outcome is `1/√(nπ(1 − π))`, so `τ_AIE` is that constant times
    the `n(n − 1)` ordered pairs over `n`, giving `(n − 1)/√(nπ(1 − π))` under any design
    (`remark_aie`). At `n = 4` and `π = 1/2` this is 3, while the printed `√n` is 2
    (`remark_aie_counterexample`). Dividing the corrected value by `√n` leaves `(n − 1)/n` times
    `1/√(π(1 − π))`, so the effect still diverges at the rate `√n` (`remark_aie_tendsto`).
- label: "Example 1"
  sketch: |
    The effect of `i` on `j` is `β₂` when `j = i`, plus `β₃` divided by `j`'s number of neighbors
    when `i` is one of them (`pairEffect_limOutcome`); this gives `τ_ADE = β₂`. For `τ_AIE`, swap
    the order of the double sum (`sum_sum_erase_swap`) and sum over the units that affect `j`
    first: each `j` with a neighbor contributes `β₃`, so `τ_AIE = β₃` times the share of such
    units (`aie_limOutcome_eq`). When every unit has a neighbor this is `β₃`.
    The paper's derivation has `i` and `j` exchanged in the effect of `i` on `j`, which does not change
    the double sum.
- label: "Example 2"
  sketch: |
    The saturated model is the linear model `linB` with `βᵢ` on the diagonal and `νᵢⱼ` off it
    (`satOutcome_eq_linB`), under which the effect of `i` on `j` is the coefficient `B_ji`
    (`pairEffect_linB`). The diagonal gives `τ_ADE` (`ade_linB`), and relabeling the off-diagonal
    double sum gives `τ_AIE` (`aie_linB'`), for any design.
    The paper's derivation writes `νᵢⱼ` for that effect, which does not change the sum either.
- label: "Example 3"
  sketch: |
    Take any design with at most one treated unit per cluster, equal cluster size `m`, and common
    treatment probability `q`. A unit is then exposed with probability `(m − 1)q`
    (`E_nbrInd`), which gives `τ_ADE`; within a cluster the effect of `i` on `j` is the first
    spillover contrast when `j` is treated plus the second when no cluster mate of `i` is, and it
    is zero across clusters (`E_pairEffect_expo`), which gives `τ_AIE`. The two-stage design
    treats at most one unit per cluster (`twoStage_atMostOne`) with `q = ρ/m` (`twoStage_marg`),
    which yields the printed display (`ade_aie_twoStage_expoOutcome`).
    In the line before the display of `τ_AIE` the paper prints `P(Cᵢ = 1)` for `P(Cᵢ = 0)`. Under the
    design `P(Cᵢ = 1) = ρ` (`E_clusTreated`) and `P(Wᵢ = 0, Cᵢ = 1) = ρ(m − 1)/m`
    (`E_untreated_clusTreated`), so the corrected coefficient is the display's, and the printed one
    differs from it by `(m − 1)(2ρ − 1)` (`twoStage_spill_coef`).
- label: "Example 3, large clusters"
  sketch: |
    Subtract the limiting weights from the exact display (`ade_aie_twoStage_expoOutcome`): what is left
    is `ρ/m` times a contrast of the average effects, for `τ_ADE` and for `τ_AIE/(m − 1)`
    (`twoStage_large_cluster`). The sentence prints `τ_ADE` for the second quantity. That version fails
    when treatment has own effect 1 and nothing spills over: `τ_ADE = 1` at every cluster size, while
    `τ_SPILL,0 = 0` (`twoStage_large_cluster_counterexample`).
```
