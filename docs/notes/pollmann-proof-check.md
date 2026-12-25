# Proof check: Pollmann, "Causal inference for spatial treatments"

**Version.** Every finding below is about arXiv v3. The published version (Econometrica 94(5),
2026) was not read, so a finding may already be fixed there.

**Date:** 2026-12-06
**Source:** arXiv 2011.00373 v3. The brief says the July 2026 PDF on the author's site has the
same theorems; I read only the arXiv LaTeX.

Read from: LaTeX source. This backfill read `main.tex` and `online_appendix.tex` (v3) under
`~/data/experiment-lib/papers/2011.00373/src/` on 2026-12-24. The original check also read the
arXiv LaTeX, as its Source line above says, and left no local copy.

**Method.**

- **Read by hand:** Section 2 (setup), Section 3 (Assumptions 1 to 4, Theorems 1 and 2,
  the remarks), Section 4.1 (Assumptions 5 and 6, Theorems 3 to 5), Appendix A.1 and A.2
  (proofs of Theorems 1 and 2), Online Appendix 5 (the variance derivation) and Online
  Appendix 6 (the nearest-location estimator). The review of 2026-12-24 also read the proofs of
  Theorems 3 to 5 and the Conley examples of Online Appendix 2.
- **Lean (M37):** `ExperimentLib/Papers/Pollmann/SpatialTreatment.lean` (paper-independent setup),
  `Pollmann.lean` (finite results), `PollmannVariance.lean` (Theorem 1(iv)),
  `PollmannCLT.lean` (Theorem 1(i), Theorem 1(v) under Assumption 3(a), Theorem 4) and
  `Papers/Pollmann/Witness.lean` (models of the asymptotic hypotheses).
- **Lean (review, 2026-12-24):** `RareTreatment.lean` (Theorem 1(i) and 1(v) fail without a lower
  bound on `n̄(d)`), the second conclusion of Theorem 4, and the conditional probabilities of Online
  Appendix 6.
- **Exact computation:** `tests/test_exact_pollmann.py`, in `Fraction` arithmetic.
- **Checks:** `scripts/axcheck.sh Pollmann` passes: no `sorry`, and every tagged alias uses only
  `propext`, `Classical.choice` and `Quot.sound`.

The provers that wrote the first versions of the three original files were stopped before
review. This pass re-read every definition and statement against the paper. The definitions
matched. `PollmannVariance.lean` held only the abstract quadratic-form split, so its header
promised theorems that did not exist; they are now proved.

## Summary

| Paper result | Verdict | Lean |
|---|---|---|
| Eqs. (1), (2), (3) and `τ̃` | Correct; `τ̃` prints `1{s ∋ S}` for `1{S ∋ s}` | `tauATT`, `tauMarg`, `tauHat`, `tauTilde`, `muT`, `muC` |
| Online Appendix 5, `τ_marg = μ_t − μ_c` | Correct | `tauMarg_eq_muT_sub_muC` |
| Theorem 1(i), `τ̂ − τ̃ →p 0` | **False without a lower bound on `n̄(d)`**, which v3 does not state (finding 7); proved with it. The statement is also weaker than what the paper uses it for (finding 3) | `tendstoInProb_tauHat_sub_tauTilde`, `tauHat_sub_tauTilde`, `abs_tauHat_sub_tauTilde_le`; counterexample: `RareTreatment.tauHat_sub_tauTilde_counterexample`; model: `tauHat_sub_tauTilde_witness` |
| Theorem 1(ii), `E τ̃ = τ(d)` | Correct | `E_tauTilde_eq_tauATT_of_additiveSep`, `tauMarg_eq_tauATT` |
| Theorem 1(iii), `E τ̃ = τ_marg(d)` | Correct; needs only `π_s < 1` | `E_tauTilde_eq_tauMarg`, `E_controlSum`, `bernoulli_remove_swap` |
| Theorem 1(iv), exact variance | Correct, with notational slips (finding 2); Assumption 1 is not needed | `var_tauTilde_eq_of_noEffectBeyond`, `var_tauTilde_exposure`, `quad_split` |
| Remark after Theorem 1, conservative variance | Correct (uses `w ≥ 0`) | `var_tauTilde_le`, `VAA_nonneg`, `VCT_nonneg` |
| Theorem 1(v), CLT | Proved under Assumption 3(a), with a lower bound on `n̄(d)` that v3 omits (finding 7) and a non-degeneracy condition scaled by `|𝕊|`, where Assumption 8(c) has `|𝕀|` (finding 8); the 3(b) version is not formalized | `tauTilde_clt`; counterexample: `RareTreatment.tauTilde_clt_counterexample`; model: `tauTilde_clt_witness` |
| Assumption 4 as printed | **Wrong**: it forces `Yᵢ(S) = Yᵢ(∅)` (finding 1) | `onlyNearestPrinted_const`, `tauATT_eq_zero_of_printed` |
| Theorem 2, identification | Correct with Assumption 4 read as `s' ≠ s`; in a finite population it holds without Assumptions 3(a) and 4 | `tauATT_eq_of_onlyNearest`, `tauATT_identified_full_support` |
| Online Appendix 6, `Nᵢ(0)` with `d < d₀` | Slip in the display: the prose says "within `d₀`", and a location at exactly `d₀` breaks identification under the display (finding 4) | `noneNearStrict_counterexample`; repair: `NoneNear`, `eq_noLoc_of_noneNear` |
| Online Appendix 6, the two conditional probabilities | Typos (finding 4) | `condE_isNearest_eq`, `condE_noneNear_eq`; joint forms: `Pr_isNearest_eq`, `Pr_noneNear_eq` |
| Definition of `π̂` before Theorem 4 | Typo: `1{S ∋ s}` for `1{S ∋ s'}` makes `π̂_s = 1{S ∋ s}` | `typeMeanPrinted_eq`, `typeMean` |
| Theorem 4, rate of `π̂` and `π̂_s = 0` off `𝕊` | Correct, both conclusions | `typeMean_rate_and_zero`, `Pr_typeMean_eq_zero`, `E_sum_sq_typeMean_le`, `tendstoInProb_typeMean_sq_err`; models: `typeMean_rate_and_zero_witness`, `typeMean_sq_err_witness` |
| The `π̂` of Theorem 4 and Assumption 6(iii) | Remark: this `π̂` needs clipping to satisfy 6(iii); the paper does not claim otherwise (finding 5) | `not_propBound_typeMean`, `typeMean_eq_one` |
| Theorem 3 (cross-fitted estimator) | Not formalized; it assumes the CLT it needs, and its proof uses a restriction on `π̂` it does not state (finding 6) | none |
| Theorem 5 (LASSO rate) | Not formalized | none |
| Online Appendix 2, second Conley example | Slip: the two variances are equal at `a₂ = −1`, not at `a₂ = 1` (finding 9) | none (exact test) |

An extra example shows that Theorem 1(ii) and (iii) cannot be read for the feasible `τ̂`: with
two locations, additive effects and `π = 1/2`, `τ(d) = E τ̃ = 2` while `E τ̂ = 5/4`
(`tauHat_biased_example`). The paper never claims otherwise.

## Paper outline

Added by the backfill of 2026-12-24, after the Lean. Statements are copied from the v3 LaTeX by
line range, with the paper's macros unexpanded (`\dnoeffect` is d_0, `\ind` the indicator, `\S` the
realized set, `\M` the realized exposure, `\N` the nearest-location indicators).

```yaml
estimand: "\\tau(d) and \\tau_{marginal}(d), Eqs. (1) and (2): weighted average effects on the treated at distance d, weighted by the design probabilities"
settings:
  finite_population:
    random: "the set of realized treatment locations"
    fixed: "individual locations, candidate locations, potential outcomes, weights, characteristics Z"
    law: "independent assignment with probabilities pi_s < 1 - c (Assumption 1) where assumed; Eqs. (1) to (3) are defined for any design"
    results: ["Setup", "Eq. (1)", "Eq. (2)", "Assumption 1", "Assumption 2", "Eq. (3)", "Exposure mapping", "Assumption 3", "Estimator τ̃", "Online Appendix 5, τ_marg = μ_t − μ_c", "Assumption 8", "Variance terms (Appendix)", "Theorem 1(ii)", "Theorem 1(iii)", "Theorem 1(iv)", "Remark after Theorem 1", "Assumption 4", "Theorem 2", "Online Appendix 6, τ̂_nearest", "Online Appendix 6, event Nᵢ(0)", "Online Appendix 6, conditional probabilities", "Assumption 5", "Definition of π̂", "Assumption 6", "Assumption 6(iii)", "Assumption 7"]
  sequence:
    random: "the set of realized treatment locations in each population k"
    fixed: "each population's locations, potential outcomes, weights, and characteristics"
    law: "independent assignment along populations with |S_k| and |I_k| growing; bounds uniform in k"
    results: ["Theorem 1(i)", "Theorem 1(i) at rate o_p(σ)", "Theorem 1(v)", "Theorem 1(v) under Assumption 3(b)", "Theorem 3", "Theorem 4", "Theorem 5"]
results:
  - label: "Setup"
    kind: "definition"
    source: "own"
    statement: |
      Each individual has a potential outcome \(Y_{i}(S)\) for each \(S\), and treatment effects are contrasts between different potential outcomes.
      The individual-level treatment effect compares the outcome of \(i\) when there is treatment at location \(s\) vs. no treatment at \(s\), holding fixed treatments at other locations: \(\tau_{i}(s\mid S) \equiv Y_{i}(S \cup \{s\}) - Y_{i}(S \setminus \{s\})\).
      \(\tau_{i}(s\mid S)\) is a marginal effect with background exposure \(S \setminus\{s\}\).
      Of particular interest is the treatment effect of \(s\) when there is no other (relevant) treatment: \(\tau_{i}(s) \equiv \tau_{i}(s\mid \{s\}) = Y_{i}(\{s\}) - Y_{i}(\emptyset)\).
      I use calligraphic letters or hats to denote random variables in contrast to regular and Greek letters used for fixed values.
      The realized treatment locations are \(\S \subset \mathbb{R}^{2}\), such that the observed outcome for individual \(i\) is \(\Y_{i} \equiv Y_{i}(\S)\).
      Let \(\pi_{s} \equiv \Pr(\S \ni s)\) be the experimental probability of treatment at location \(s\).
      The term \emph{candidate treatment locations} (\(\mathbb{S}\)) refers to locations \(s \in \mathbb{S} = \{s\in\mathbb{R}^{2}:\;\pi_{s}>0\}\), such that \(\S \subset \mathbb{S}\) with probability one.

      Along the sequence, populations, indexed by \(k\), grow in the sense that \(\abs{\mathbb{S}_{k}} \to \infty\) and \(\abs{\mathbb{I}_{k}} \to \infty\) as \(k \to \infty\).
      Additionally, for all asymptotic results, I assume outcomes and weights are bounded and weak bounds on the spatial concentration of observations hold as summarized in Assumption~\ref{as:regularity} in the appendix, with all bounds uniform over \(k\).
      I discuss estimators of average treatment effects on the treated (ATT) for a setting where all data are for a single large region with multiple candidate treatment locations across which treatment is randomized independently.
    inherits: []
    depends_on: []
    readings: []
  - label: "Eq. (1)"
    kind: "definition"
    source: "own"
    statement: |
      The estimand of interest is the expected (over the design distribution) average effect of the treatment on the treated (ATT) at a distance of approximately \(d\),
      \begin{equation}\label{eq:tau-ATT}
      \tau(d) \equiv \frac{\sum_{s\in\mathbb{S}} \Pr(\S \ni s) \sum_{i \in \mathbb{I}} w_{i}(s,d) \tau_{i}(s)}{\sum_{s \in \mathbb{S}} \Pr(\S \ni s) \sum_{i \in \mathbb{I}} w_{i}(s,d)},
      \end{equation}
      where the weights \(w_{i}(s,d)\) collect individuals at distance approximately \(d\).\footnote{In this paper, the choice of weights, such as binning, corresponds to the desired estimand rather than a kernel used to estimate a function at a point.}
      In practice, researchers often bin individuals within a bandwidth \(h\) around \(d\) together when distance is a continuous variable using weights \(w_{i}(s,d) \equiv \ind\{\abs{d(s,r_{i})-d}\leq h\}\).
      For simplicity of the results, throughout I assume that the weights are known (rather than estimated), \(w_{i}(s,d)\geq 0\), and \(w_{i}(s,d) = 0\) if \(d(s,r_{i}) > D\) for some \(D \in \mathbb{R}\) large enough that may depend on \(d\).
      Let \(\mathbb{I}_{s} = \{i\in\mathbb{I}: w_{i}(s,d) \neq 0\}\).
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Eq. (2)"
    kind: "definition"
    source: "own"
    statement: |
      Instead, the researcher may focus on an average \emph{marginal} effect of the treatment on the treated at \(d\):
      \begin{equation}\label{eq:tau-ATT-marginal}
      \tau_{\text{marginal}}(d) \equiv \frac{\sum_{S \in 2^{\mathbb{S}}} \Pr(\S = S) \sum_{s \in S} \sum_{i \in \mathbb{I}} w_{i}(s,d) \tau_{i}(s\mid S)}{\sum_{S \in 2^{\mathbb{S}}} \Pr(\S = S) \sum_{s \in S} \sum_{i \in \mathbb{I}} w_{i}(s,d)}
      .
      \end{equation}
      This effect aggregates the marginal effects of location \(s\) given all possible background exposures \(S\setminus\{s\}\) \citep[cf.][]{savje2021average}.
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Independent Assignment]\label{as:assign-independent}
          Treatment is assigned to candidate locations independently, with marginal probability \(\pi_{s} \equiv \Pr(\S \ni s)\) for location \(s\).
          For \(S \subset \mathbb{S}\):
          \begin{equation*}
          \Pr(\S = S) = \prod_{s \in S} \pi_{s} \prod_{s \in \mathbb{S} \setminus S} (1-\pi_{s}),
          \end{equation*}
          and the probability of treatment is bounded away from \(1\), \(\pi_{s} < 1-c\) for some \(c
      >0\).
      \end{assumption}
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Additively Separable Effects]\label{as:additive-separability} The effects of the treatment are additively separable. For all \(i \in \mathbb{I}\), \(S \subset \mathbb{S}\) and \(s \in S\):
      \begin{equation*}
      Y_{i}(S) - Y_{i}(S \setminus \{s\}) = Y_{i}(\{s\}) - Y_{i}(\emptyset) \equiv \tau_{i}(s).
      \end{equation*}
      \end{assumption}
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Eq. (3)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}\label{eq:tau-hat-single-additive}
      \hat{\tau}(d) \equiv
      \frac{\sum_{s\in\mathbb{S}} \ind\{\S \ni s\} \sum_{i\in\mathbb{I}} w_{i}(s,d) \Y_{i}}{\sum_{s\in\mathbb{S}} \ind\{\S \ni s\} \sum_{i\in\mathbb{I}} w_{i}(s,d)}
      -
      \frac{\sum_{s\in\mathbb{S}} \frac{\ind\{\S \niton s\}}{1-\pi_{s}}\pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d) \Y_{i}}{\sum_{s\in\mathbb{S}} \frac{\ind\{\S \niton s\}}{1-\pi_{s}} \pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d)}
      .
      \end{equation}
    inherits: []
    depends_on: ["Setup"]
    readings:
      - choice: "Value when no candidate location is treated or none is untreated, so a denominator is zero"
        reading: "The display says nothing; the event has positive probability in finite populations"
        evidence: "Degenerate in finite samples; its probability must vanish for the limit statements to make sense"
  - label: "Exposure mapping"
    kind: "definition"
    source: "own"
    statement: |
      To derive standard errors and show asymptotic normality, I assume that treatment effects are local: Treatments have no or relatively small effects on individuals far away from them.
      Let \(\dnoeffect{}\) be the known distance denoting ``far away,'' specified appropriately by the researcher depending on the treatment and outcome of interest.
      For individual \(i\), define the approximate exposure mapping \citep{Saevje2023} based on the set \(\mathbb{M}_{i} \equiv 2^{\{s \in \mathbb{S}: \; d(s,r_{i}) \leq \dnoeffect{}\}}\).
      Let the random variable \(\M_{i} \in \mathbb{M}_{i}\) be the realized approximate exposure, determining the realized treatment state of all candidate treatment locations within \(\dnoeffect{}\) of \(i\).
      Denote \(i\)'s ``potential outcome'' under exposure \(m \in \mathbb{M}_{i}\) by \(Y_{i}(m) \equiv E(\Y_{i} \mid \M_{i}=m)\).
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Assumption 3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Limit on Effects After Distance \(\dnoeffect{}\)]\label{as:no-effect-dist} Either
      \begin{enumerate}
          \item[(a)] the treatment has no effect at distances larger than \(\dnoeffect{}\) such that for all \(i \in \mathbb{I}\), \(S \subset \mathbb{S}\) with \(s \in S\): if \(d(s,r_{i}) > \dnoeffect{}\), then \(Y_{i}(S) = Y_{i}(S \setminus \{s\})\); or
          \item[(b)] the effect of treatments at distances larger than \(\dnoeffect{}\) are small relative to the variation in outcomes due to treatments at shorter distances: \(\frac{\epsilon}{\sigma} = o_{p}(1)\), where \\
      \(\epsilon \equiv
      \frac{1}{\abs{\mathbb{S}}}\sum_{s\in\mathbb{S}} \sum_{i\in\mathbb{I}} \frac{w_{i}(s,d)}{\bar{n}(d)}
      \Bigl(\ind\{\S\ni s\} - \frac{\ind\{\S\niton s\} \pi_{s}}{1-\pi_{s}}\Bigr) (\Y_{i} - Y_{i}(\M_{i}))\) \\
      with \(\bar{n}(d) \equiv \frac{1}{\mathbb{S}} \sum_{s\in\mathbb{S}} \pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d)\) the average (per location) expected number of treated individuals, and \(\sigma^{2}\) is the variance under (a) of an infeasible estimator \(\tilde{\tau}(d) \approx \hat{\tau}(d)\), defined in Theorem~\ref{thm:single-additive}.
      \end{enumerate}
      \end{assumption}
    inherits: []
    depends_on: ["Exposure mapping", "Estimator τ̃", "Theorem 1(iv)"]
    readings:
      - choice: "The normalization of nbar(d), printed 1/S"
        reading: "1/|S|, the average over candidate locations"
        evidence: "Online Appendix 5 and the denominator of tau tilde need |S| nbar(d) equal to the expected number treated"
  - label: "Estimator τ̃"
    kind: "definition"
    source: "own"
    statement: |
      Specifically, let
      \begin{equation*}
      \tilde{\tau}(d) \equiv \tau_{\text{marginal}}(d)
      +
      \frac{1}{\abs{\mathbb{S}}}\sum_{s\in\mathbb{S}} \sum_{i\in\mathbb{I}} \frac{w_{i}(s,d)}{\bar{n}(d)}
      \Bigl(\ind\{s\ni\S\} (\Y_{i} - \mu_{t}(d))
      - \frac{\ind\{s\niton\S\} \pi_{s}}{1-\pi_{s}} (\Y_{i} - \mu_{c}(d))\Bigr)
      \end{equation*}
      where \(\mu_{t}(d)\) and \(\mu_{c}(d)\) are defined with the same weights as \(\tau_{\text{marginal}}(d)\) (Equation~\ref{eq:tau-ATT-marginal}) but with \(Y_{i}(S)\) and \(Y_{i}(S\setminus \{s\})\), respectively, replacing \(\tau_{i}(s\mid S)\).
    inherits: []
    depends_on: ["Eq. (2)", "Eq. (3)", "Assumption 3"]
    readings:
      - choice: "The indicator printed 1{s ∋ S} and 1{s ∌ S}"
        reading: "1{S ∋ s} and 1{S ∌ s}"
        evidence: "Eq. (3) and the first display of Online Appendix 5 print them that way"
  - label: "Online Appendix 5, τ_marg = μ_t − μ_c"
    kind: "result"
    source: "own"
    statement: |
      Write the infeasible estimator as:
      \begin{equation*}
      \begin{aligned}
      \tilde{\tau} & = \mu_{t} - \mu_{c}
      + \frac{\sum_{s\in\mathbb{S}} \ind\{\S \ni s\} \sum_{i\in\mathbb{I}} w_{i}(s,d) (\Y_{i}-\mu_{t})}{\sum_{s\in\mathbb{S}} \pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d)}
      - \frac{\sum_{s\in\mathbb{S}} \ind\{\S \niton s\} \frac{\pi_{s}}{1-\pi_{s}} \sum_{i\in\mathbb{I}} w_{i}(s,d) (\Y_{i}-\mu_{c})}{\sum_{s\in\mathbb{S}} \pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d)} \\
      & = \mu_{t} - \mu_{c}
      + \frac{\sum_{s\in\mathbb{S}} \ind\{\S \ni s\} \sum_{i\in\mathbb{I}} w_{i}(s,d) (\Y_{i}-\mu_{t}) - \sum_{s\in\mathbb{S}} \ind\{\S \niton s\} \frac{\pi_{s}}{1-\pi_{s}} \sum_{i\in\mathbb{I}} w_{i}(s,d) (\Y_{i}-\mu_{c})}{\sum_{s\in\mathbb{S}} \pi_{s} \sum_{i\in\mathbb{I}} w_{i}(s,d)}
      \end{aligned}
      \end{equation*}
      where, for brevity, I suppress the dependence of \(\mu\) on \(d\) throughout.

    inherits: []
    depends_on: ["Eq. (2)", "Estimator τ̃"]
    readings:
      - choice: "Where the identity is stated"
        reading: "It is implicit: the display writes mu_t - mu_c where the definition of tau tilde writes tau_marginal"
        evidence: "The two expressions for tau tilde must agree"
  - label: "Assumption 8"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}\label{as:regularity} For the sequence of finite populations indexed by \(k\), there exist positive constants \(c_{1},\dots,c_{5}\) such that
      \begin{enumerate}[label=(\alph*)]
          \item Bounded potential outcomes, weights, and concentration: For each \(i\in \mathbb{I}\), \(S \subseteq \mathbb{S}_{k}\), and \(s \in \mathbb{S}_{k}\): \(\abs{Y_{i}(S)} < c_{1}\), \(\abs{w_{i}(s,d)} < c_{2}\), and \(\sum_{i\in\mathbb{I}_{k}} w_{i}(s,d) \in [c_{3},c_{4}]\).
          \item Minimum observation spacing: For any \(i,i' \in \mathbb{I}_{k}\) and \(s,s' \in \mathbb{S}_{k}\), \(d(r_{k,i},r_{k,i'}) > c_{5}\) if \(i \neq i'\), and \(d(s,s') > c_{5}\) if \(s \neq s'\).
          \item Asymptotic negligibility: \(\lim \inf_{k\to\infty} \abs{\mathbb{I}_{k}} \sigma_{k}^{2} > 0\) with \(\sigma_{k}\) defined in Theorem~\ref{thm:single-additive}(iv).
          \item Sample splitting: For each fold \(f\), \(\frac{1}{\abs{\mathbb{S}}} \sum_{s\in\mathbb{S}_{f}}\sum_{i\in\mathbb{I}_{s}} (\tilde{\mu}_{s,i} - \mu_{s,i})^{2} = O_{p}(\abs{\mathbb{S}}^{-1/2})\).
      \end{enumerate}
      \end{assumption}
    inherits: []
    depends_on: ["Setup", "Theorem 1(iv)"]
    readings:
      - choice: "Whether any part bounds the treatment probabilities from below"
        reading: "None does: parts (a) to (d) bound outcomes, weights, the per-location weight sum, spacing, |I| sigma^2, and fold error. Assumption 1 bounds pi only from above"
        evidence: "No lower bound on pi_s or on nbar(d) was found by searching main.tex and online_appendix.tex"
  - label: "Variance terms (Appendix)"
    kind: "definition"
    source: "own"
    statement: |
      \paragraph*{Notation}
      Let the random variable \(\M_{i}^{m} \equiv \ind\{\M_{i}=m\}\) be the indicator for whether exposure \(m\) of individual \(i\) is realized.
      Define the random variables \(\T_{s}^{t} \equiv \ind\{\S \ni s\}\) and \(\T_{s}^{c} \equiv \ind\{\S \niton s\}\) and probabilities \(\pi_{i,s}^{m,a} \equiv \Pr(\M_{i}^{m}\T_{s}^{a}=1)\) and \(\pi_{i,s,i',s'}^{m,a,m',a'} \equiv \Pr(\M_{i}^{m}\T_{s}^{a}=1 \text{ and } \M_{i'}^{m'}\T_{s'}^{a'}=1)\), which are straightforward to compute under Assumptions~\ref{as:assign-independent}~and~\ref{as:no-effect-dist}.

      The variance terms used in the statement of the theorem are, for \(a \in \{c,t\}\),
      \begin{equation*}
      \begin{aligned}
      \tilde{V}_{a}(d) & \equiv
      \frac{1}{\abs{\mathbb{S}}} \sum_{s\in\mathbb{S}} \sum_{i\in\mathbb{I}} \sum_{m\in\mathbb{M}_{i}} \pi_{i,s}^{m,a} \frac{w_{i}(s,d)}{\bar{n}(d)} v_{i,s}^{m,a}(d) (Y_{i}(m) - \mu_{a}(d))^{2} \\
      \end{aligned}
      \end{equation*}
      \begin{equation*}
      \begin{aligned}
      \tilde{V}_{\times}(d) & \equiv
      \frac{1}{\abs{\mathbb{S}}} \sum_{s\in\mathbb{S}} \sum_{s'\in\mathbb{S}} \sum_{i\in\mathbb{I}} \sum_{m\in\mathbb{M}_{i}} \sum_{i'\in\mathbb{I}} \sum_{m'\in\mathbb{M}_{i}} \sum_{a\in\{c,t\}} \sum_{a'\in\{c,t\}} \Biggl(\ind\{i \neq i' \text{ or } s \neq s' \text{ or } a \neq a'\} \\
      & \qquad \cdot \ind\{\pi_{i,i'}^{m,m'} > 0\} \bigl(\pi_{i,s,i',s'}^{m,a,m',a'} - \pi_{i,s}^{m,a} \pi_{i',s'}^{m',a'}\bigr) \Bigl(- \frac{\pi_{s}}{1-\pi_{s}}\Bigr)^{\ind\{a=c\}} \Bigl(- \frac{\pi_{s'}}{1-\pi_{s'}}\Bigr)^{\ind\{a'=c\}} \\
      & \qquad \cdot \frac{w_{i}(s,d) w_{i'}(s',d)}{\bar{n}(d)^{2}} (Y_{i}(m) - \mu_{a}(d)) (Y_{i'}(m') - \mu_{a'}(d)) \Biggr)\\
      \end{aligned}
      \end{equation*}
      \begin{equation*}
      \begin{aligned}
      \tilde{V}_{aa}(d) & \equiv
      \frac{2}{\abs{\mathbb{S}}} \sum_{a\in\{c,t\}} \sum_{s\in\mathbb{S}} \sum_{s'\in\mathbb{S}} \sum_{i\in\mathbb{I}} \sum_{m\in\mathbb{M}_{i}} \sum_{i'\in\mathbb{I}} \sum_{m'\in\mathbb{M}_{i}} \ind\{\pi_{i,i'}^{m,m'} = 0\} \pi_{i,s}^{m,a} \pi_{i',s'}^{m',a} \\
      & \qquad \qquad \cdot \Bigl(\frac{\pi_{s}}{1-\pi_{s}} \frac{\pi_{s'}}{1-\pi_{s'}}\Bigr)^{\ind\{a=c\}}
      \frac{w_{i}(s,d) w_{i'}(s',d)}{\bar{n}(d)^{2}} \Bigl(\frac{Y_{i}(m) + Y_{i'}(m')}{2} - \mu_{a}(d)\Bigr)^{2} \\
      \end{aligned}
      \end{equation*}
      \begin{equation*}
      \begin{aligned}
      \tilde{V}_{ct}(d) & \equiv
      \frac{1}{\abs{\mathbb{S}}} \sum_{s\in\mathbb{S}} \sum_{s'\in\mathbb{S}} \sum_{i\in\mathbb{I}} \sum_{m\in\mathbb{M}_{i}} \sum_{i'\in\mathbb{I}} \sum_{m'\in\mathbb{M}_{i}} \ind\{\pi_{i,i'}^{m,m'} = 0\} \pi_{i,s}^{m,t} \pi_{i',s'}^{m',c} \frac{\pi_{s'}}{1-\pi_{s'}} \\
      & \qquad \qquad \cdot
      \frac{w_{i}(s,d) w_{i'}(s',d)}{\bar{n}(d)^{2}} \bigl((Y_{i}(m) - Y_{i'}(m')) - (\mu_{t}(d) - \mu_{c}(d))\bigr)^{2}
      \end{aligned}
      \end{equation*}
      where the fixed, computable, weights \(v_{i,s}^{m,a}(d)\) are
      \begin{equation*}
      \begin{aligned}
      v_{i,s}^{m,a}(d) \equiv & \Bigl(\frac{\pi_{s}}{1-\pi_{s}}\Bigr)^{\ind\{a=c\}} \Bigl((1-\pi_{i,s}^{m,a}) \Bigl(\frac{\pi_{s}}{1-\pi_{s}}\Bigr)^{\ind\{a=c\}} \frac{w_{i}(s,d)}{\bar{n}(d)} \\
      & \qquad
      + \sum_{i'\in\mathbb{I}} \sum_{m'\in\mathbb{M}_{i}} \sum_{s'\in\mathbb{S}} \sum_{a'\in\{c,t\}} \ind\{\pi_{i,i'}^{m,m'} = 0\} \pi_{i',s'}^{m',a'} \Bigl(\frac{\pi_{s'}}{1-\pi_{s'}}\Bigr)^{\ind\{a'=c\}} \frac{w_{i'}(s',d)}{\bar{n}(d)}
      \Bigr) .
      \end{aligned}
      \end{equation*}
    inherits: []
    depends_on: ["Exposure mapping", "Estimator τ̃"]
    readings:
      - choice: "V_aa carries its own sum over a in {c,t} although it is indexed by a"
        reading: "V_aa is the single-arm term, without the sum"
        evidence: "Theorem 1(iv) subtracts both V_tt and V_cc, and the derivation in Online Appendix 5 has the two-arm sum once"
      - choice: "Inner sums over m' run over M_i"
        reading: "m' runs over M_i'"
        evidence: "m' is an exposure of individual i'"
  - label: "Theorem 1(i)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under regularity conditions (Assumption~\ref{as:regularity} in the appendix): \(\hat{\tau}(d) - \tilde{\tau}(d) \to_{p} 0\).
      \end{enumerate}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 8"]
    depends_on: ["Eq. (3)", "Estimator τ̃"]
    readings:
      - choice: "Whether independent assignment is assumed"
        reading: "Yes, from the opening sentence of the section"
        evidence: "The statement lists only the regularity conditions; the section studies independent randomization"
      - choice: "Whether the average treatment probability stays away from zero"
        reading: "Not stated. Without it the claim fails (one individual per location, pi = 1/|S|)"
        evidence: "Assumption 8 has no such bound; the proof uses root-|S| normality of the treated share"
  - label: "Theorem 1(i) at rate o_p(σ)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under regularity conditions (Assumption~\ref{as:regularity} in the appendix): \(\hat{\tau}(d) - \tilde{\tau}(d) \to_{p} 0\).
      \end{enumerate}
      \end{theorem}
    inherits: ["Assumption 1", "Assumption 8"]
    depends_on: ["Theorem 1(i)", "Theorem 1(iv)"]
    readings:
      - choice: "The rate of tau hat minus tau tilde"
        reading: "The paper states convergence in probability only; the o_p(sigma) rate is this note's, not a claim of the paper"
        evidence: "The text of part (i)"
  - label: "Theorem 1(ii)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under Assumptions~\ref{as:assign-independent}~and~\ref{as:additive-separability}: \(E(\tilde{\tau}(d)) = \tau(d)\) (unbiasedness for ATT).
      \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 2", "Eq. (1)", "Estimator τ̃"]
    readings: []
  - label: "Theorem 1(iii)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under Assumption~\ref{as:assign-independent}: \(E(\tilde{\tau}(d)) = \tau_{\text{marginal}}(d)\) (unbiasedness for marginal ATT).
      \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Eq. (2)", "Estimator τ̃"]
    readings: []
  - label: "Theorem 1(iv)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under Assumptions~\ref{as:assign-independent}~and~\ref{as:no-effect-dist}(a): The variance of \(\tilde{\tau}(d)\) is\\
          \(
          \var(\tilde{\tau}(d))
          = \sigma^{2} \equiv
          \bigl(\tilde{V}_{t}(d) + \tilde{V}_{c}(d) + \tilde{V}_{\times}(d) - \tilde{V}_{tt}(d) - \tilde{V}_{cc}(d) - \tilde{V}_{ct}(d)\bigr) / \abs{\mathbb{S}}
          \)\\
          with the notation defined in Appendix~\ref{app:proof-thm-single-additive}.
      \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Variance terms (Appendix)", "Estimator τ̃"]
    readings: []
  - label: "Theorem 1(v)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under Assumptions~\ref{as:assign-independent},~\ref{as:no-effect-dist}(b), and regularity conditions (Assumption~\ref{as:regularity} in the appendix): \\
          \(\frac{\tilde{\tau}(d)-\tau_{\text{marginal}}(d)}{\sigma} \stackrel{d}{\to} \mathcal{N}(0,1)\).
      \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Assumption 8", "Theorem 1(iv)", "Estimator τ̃"]
    readings:
      - choice: "The non-degeneracy condition"
        reading: "lim inf |I_k| sigma_k^2 > 0, Assumption 8(c)"
        evidence: "The statement invokes Assumption 8, which includes it"
      - choice: "Whether the average treatment probability stays away from zero"
        reading: "Not stated. Without it the claim fails (one individual per location, pi = 1/|S|, the limit of tau tilde is lattice valued)"
        evidence: "Assumption 8 has no such bound"
  - label: "Theorem 1(v) under Assumption 3(b)"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:single-additive}
      The estimator \(\hat{\tau}(d)\) is similar to the infeasible estimator \(\tilde{\tau}(d)\), which has analytically tractable design-based properties:
      \begin{enumerate}[label={(\roman*)}]
          \item Under Assumptions~\ref{as:assign-independent},~\ref{as:no-effect-dist}(b), and regularity conditions (Assumption~\ref{as:regularity} in the appendix): \\
          \(\frac{\tilde{\tau}(d)-\tau_{\text{marginal}}(d)}{\sigma} \stackrel{d}{\to} \mathcal{N}(0,1)\).
      \end{enumerate}
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Assumption 8", "Theorem 1(v)"]
    readings: []
  - label: "Remark after Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      The variance expression contains conceptually similar terms to the finite population design-based variance of the difference-in-means estimator in standard randomized experiments with individual-level treatments.
      The first two terms, \(\tilde{V}_{t}\) and \(\tilde{V}_{c}\), resemble variances of individual level potential outcomes corresponding to treatment and control of a candidate location at distance \(d\).
      The third term, \(\tilde{V}_{\times}(d)\) takes observable cross-products between distinct individuals, candidate treatment locations, or treatment states.
      The third term (jointly with the weighting inside \(\tilde{V}_{t}\) and \(\tilde{V}_{c}\)) adjusts for the correlation in the exposure to treatment of individuals who are close to one another, as well as for individuals with positive weight \(w_{i}(s,d)\) for multiple different locations \(s\).
      The final three terms, \(\tilde{V}_{tt}(d)\), \(\tilde{V}_{cc}(d)\), and \(\tilde{V}_{ct}(d)\), are averages of squares of differences in potential outcomes that cannot be observed simultaneously, and are therefore unobservable similar to the variance of treatment effects in the finite population design-based variance of the difference-in-means estimator in standard experiments.
      Dropping the final three terms yields a conservative estimator of the variance because these terms are non-negative by construction.
      \end{remark}
    inherits: ["Assumption 1", "Assumption 3"]
    depends_on: ["Theorem 1(iv)", "Variance terms (Appendix)"]
    readings:
      - choice: "Which remark"
        reading: "The first remark after Theorem 1, on the conservative variance"
        evidence: "The Lean tags it for nonnegativity of the three dropped terms"
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Only Nearest Realized Location Matters]\label{as:only-nearest} For all \(i \in \mathbb{I}\), \(S \subset \mathbb{S}\) with \(s \in S\), \(s' \in \mathbb{S}\): if \(d(s,r_{i}) \leq d(s',r_{i})\), then \(Y_{i}(S) = Y_{i}(S \cup \{s'\}) = Y_{i}(S \setminus \{s'\})\).
      \end{assumption}
    inherits: []
    depends_on: ["Setup"]
    readings:
      - choice: "Whether s' may equal s"
        reading: "s' differs from s"
        evidence: "With s' = s the assumption says removing any realized location changes nothing; the proof of Theorem 2 speaks of other locations farther from i than s"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:only-nearest-identification}
      The average effect of the treatment on the treated, \(\tau(d)\), is nonparametrically identified if Assumptions~\ref{as:assign-independent},~\ref{as:no-effect-dist}(a),~and~\ref{as:only-nearest} are satisfied.\\
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Assumption 4", "Eq. (1)"]
    readings:
      - choice: "Meaning of nonparametrically identified"
        reading: "tau(d) is a functional of the distribution of observed outcomes and treatment locations"
        evidence: "The proof exhibits events of positive probability on which Y_i(s) and Y_i(0) are observed"
  - label: "Online Appendix 6, τ̂_nearest"
    kind: "result"
    source: "own"
    statement: |
      The identification argument in the proof of Theorem~2 suggests the estimator
      \begin{equation*}
      \begin{aligned}
      \hat{\tau}_{\text{nearest}}(d) \equiv &
      \frac{\sum_{s \in \mathbb{S}} \ind\{\S \ni s\} \sum_{i \in \mathbb{I}} \frac{\N_{i}(s)}{\Pr(\N_{i}(s)=1 \mid \S \ni s)} w_{i}(s,d) \Y_{i}}{\sum_{s \in \mathbb{S}} \ind\{\S \ni s\} \sum_{i \in \mathbb{I}} \frac{\N_{i}(s)}{\Pr(\N_{i}(s)=1 \mid \S \ni s)} w_{i}(s,d)} \\
      &
      -
      \frac{\sum_{s \in \mathbb{S}} \frac{\ind\{\S \niton s\}}{1-\pi_{s}} \pi_{s} \sum_{i \in \mathbb{I}} \frac{\N_{i}(0)}{\Pr(\N_{i}(0)=1 \mid \S \niton s)} w_{i}(s,d) \Y_{i}}{\sum_{s \in \mathbb{S}} \frac{\ind\{\S \niton s\}}{1-\pi_{s}} \pi_{s} \sum_{i \in \mathbb{I}} \frac{\N_{i}(0)}{\Pr(\N_{i}(0)=1 \mid \S \niton s)} w_{i}(s,d)}
      \end{aligned}
      \end{equation*}
      It is straightforward to show that \(E(\hat{\tau}_{\text{nearest}}(d)) \approx \tau(d)\) and the approximate variance of the estimator can be derived analogously to the previous results.
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Assumption 4", "Online Appendix 6, event Nᵢ(0)", "Online Appendix 6, conditional probabilities"]
    readings: []
  - label: "Online Appendix 6, event Nᵢ(0)"
    kind: "definition"
    source: "own"
    statement: |
      where \(\N_{i}(s)\) is an indicator for \(s\) being the nearest realized treatment location to \(i\), and \(\N_{i}(0)\) is an indicator for no treatment location within \(\dnoeffect{}\) of \(i\) being realized:
      \begin{equation*}
      \begin{aligned}
      \N_{i}(s) & = \ind\{\S \ni s\} \prod_{s' \in \mathbb{S} \setminus \{s\}} (1 - \ind\{\S \ni s'\})^{\ind\{d(s',r_{i})<d(s,r_{i})\}} \\
      \N_{i}(0) & = \prod_{s \in \mathbb{S}} (1 - \ind\{\S \ni s\})^{\ind\{d(s,r_{i})<\dnoeffect{}\}}
      \end{aligned}
      \end{equation*}
    inherits: []
    depends_on: ["Setup", "Exposure mapping"]
    readings:
      - choice: "Strict or weak inequality at distance d_0"
        reading: "The display is strict. The prose says within d_0, and Assumption 3(a) and the exposure mapping use d <= d_0"
        evidence: "Lines of main.tex defining M_i and Assumption 3(a); the weak inequality is what identification needs"
  - label: "Online Appendix 6, conditional probabilities"
    kind: "result"
    source: "own"
    statement: |
      \begin{equation*}
      \begin{aligned}
      \Pr(\N_{i}(s)=1 \mid \S \ni s) & = \prod_{s' \in \mathbb{S} \setminus \{s\}} (1 - \pi_{s})^{\ind\{d(s',r_{i})<d(s,r_{i})\}} \\
      \Pr(\N_{i}(0)=1 \mid \S \niton s) & = \frac{1}{1-\pi_{s}} \prod_{s' \in \mathbb{S}} (1 - \pi_{s'})^{\ind\{d(s,r_{i})<\dnoeffect{}\}}
      .
      \end{aligned}
      \end{equation*}
    inherits: ["Assumption 1"]
    depends_on: ["Online Appendix 6, event Nᵢ(0)"]
    readings: []
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Characteristics-Determined Probabilities]\label{as:spatial-unconfoundedness}
      Among a known set of locations \(s \in \tilde{\mathbb{S}} \subset \mathbb{R}^{2}\), the treatment assignment probabilities depend solely on observed characteristics, \(\pi_{s} \equiv \Pr(\S \ni s) = p(Z_{s})\) where \(Z_{s}\) are observable characteristics of the spatial neighborhood of \(s\) and \(p: \tilde{\mathbb{Z}} \to [0,1]\) is a (possibly unknown) function.
      \end{assumption}
    inherits: []
    depends_on: ["Setup"]
    readings: []
  - label: "Definition of π̂"
    kind: "definition"
    source: "own"
    statement: |
      For a simple example of the estimator \(\hat{\pi}\), let \(\hat{\pi}_{s} = \sum_{s'\in\tilde{\mathbb{S}}} \ind\{Z_{s'} = Z_{s}\}\ind\{\S \ni s\}/ n_{Z_{s}}\), where \(n_{z} = \sum_{s\in\tilde{\mathbb{S}}} \ind\{Z_{s} = z\}\), be the average treatment status of locations with the same characteristics as \(s\).
    inherits: []
    depends_on: ["Assumption 5"]
    readings:
      - choice: "The treatment indicator printed 1{S ∋ s} inside the sum over s'"
        reading: "1{S ∋ s'}"
        evidence: "The sentence calls it the average treatment status of locations with the same characteristics as s"
  - label: "Assumption 6"
    kind: "assumption"
    source: "own"
    statement: |
      I show that for a class of estimators, the uncertainty in estimated treatment probabilities does not affect the asymptotic distribution of the estimators to first order.
      Extending recent theoretical advances \citep[for instance,][]{chernozhukov2018double} to a design-based finite population framework with spatial dependence, I study the estimator \(\hat{\tau}_{\text{dml}}(d) = \hat{\tau}(d,\hat{\pi},\hat{\mu})\) where
      \begin{equation*}
      \hat{\tau}(d,p,m) =
      \frac{\sum_{i \in \mathbb{I}} \sum_{s \in \mathbb{S}} w_{i}(s,d) \Bigl(\ind\{\S \ni s\} - \frac{\ind\{\S \not\ni s\}}{1-p_{s}} p_{s}\Bigr) (\Y_{i} - m_{s,i}(d))}
          {\sum_{i \in \mathbb{I}} \sum_{s \in \mathbb{S}} w_{i}(s,d) \ind\{\S \ni s\}}
      \end{equation*}
      with a choice of first step estimates for \(p\) and \(m\), \(\hat{\pi}\) and \(\hat{\mu}\), based on cross-fitting described below.
      With (infeasible) \(\pi \equiv (\pi_{s})_{s\in\mathbb{S}}\) and \(\mu\) such that, using covariates \(Z_{s,i}\) containing \(Z_{s}\),
      \begin{equation*}
      \mu_{s,i}(d) \equiv \frac{\sum_{s'\in\mathbb{S}} \sum_{i'\in\mathbb{I}} w_{i'}(s',d) \ind\{Z_{s',i'}=Z_{s,i}\} E(\Y_{i'} \mid \S \niton s')}{\sum_{s'\in\mathbb{S}} \sum_{i'\in\mathbb{I}} w_{i'}(s',d) \ind\{Z_{s',i'}=Z_{s,i}\}}
      \end{equation*}
      the estimator \(\hat{\tau}(d,\pi,\mu)\) is similar to the estimator \(\hat{\tau}(d)\) in Equation~\ref{eq:tau-hat-single-additive} with ``demeaned'' outcomes, and a result analogous to Theorem~\ref{thm:single-additive} applies.


      The first step estimates \(\hat{\pi}_{s}\) and \(\hat{\mu}_{s,i}\) are based on a random split of the candidate treatment locations into \(F\) folds, with \(F\) fixed, denoted by the partition \((\mathbb{S}_{f})_{f=1}^{F}\) of \(\mathbb{S}\) with \(f(s)\) the fold of \(s\).
      Create estimation samples containing observations that are design-based independent of observations in a fold \(f\) as follows.
      For \(I\subset\mathbb{I}\), let \(\mathbb{S}_{I} \equiv \{s\in\mathbb{S}: d(s,r_{i}) < \dnoeffect{} \text{ for some } i\in I\}\)
      be the locations that may affect individuals in \(I\) under Assumption~\ref{as:no-effect-dist}(a).
      Let \(\mathbb{I}_{f} \equiv \{i\in\mathbb{I}: d(s,r_{i})<\dnoeffect \text{ for some } i\in\mathbb{S}_{f}\}\) be the individuals who may be affected by treatment at locations in fold \(f\) under Assumption~\ref{as:no-effect-dist}(a).
      Let \(\tilde{\mathbb{I}}_{f} \equiv \bigcup_{s\in\mathbb{S}_{f}} \mathbb{I}_{s}\)
      be the individuals who receive weight by the estimand for being near a location in fold \(f\).
      The estimate \(\hat{\pi}_{s}\) is based only on candidate locations \(s' \in \mathbb{S} \setminus (\mathbb{S}_{f(s)}\cup\mathbb{S}_{\tilde{\mathbb{I}}_{f(s)}})\) that are neither in the same fold nor affect individuals receiving weight in the estimand for being near a location in the same fold.
      The estimate \(\hat{\mu}_{s,i}\) is based only on individuals \(i' \in \mathbb{I} \setminus (\mathbb{I}_{f(s)}\cup\tilde{\mathbb{I}}_{f(s)})\) who are neither affected by locations in the same fold nor receive weight in the estimand for being near a location in the same fold.
      The estimation samples are weighted random samples: locations and individuals far away from other locations are more likely to be included, but sample splitting is random.
      Hence, it is straightforward to reweight observations inversely by their inclusion probabilities, which, intuitively, are related to the probability that all locations are not in fold \(f(s)\).
      These sample splitting estimates ensure design-based independence of \((\hat{\pi}_{s},\hat{\mu}_{s,i})\) and \((\ind\{\S \ni s\},\Y_{i}\})\) under Assumptions~\ref{as:assign-independent}~and~\ref{as:no-effect-dist}(a).
      The individual folds cannot differ too much from the full sample, in the sense that, for each fold \(f\), \(\frac{1}{\abs{\mathbb{S}}} \sum_{s\in\mathbb{S}_{f}}\sum_{i\in\mathbb{I}_{s}} (\tilde{\mu}_{s,i} - \mu_{s,i})^{2} = O_{p}(\abs{\mathbb{S}}^{-1/2})\) where
      \(
      \tilde{\mu}_{s,i} = \frac{\sum_{s'\in\mathbb{S}_{f(s)}} \sum_{i'\in\mathbb{I}} w_{i'}(s') \ind\{Z_{s',i'}=Z_{s,i}\} E(\Y_{i'} \mid \S \niton s')}{\sum_{s'\in\mathbb{S}_{f(s)}} \sum_{i'\in\mathbb{I}} w_{i'}(s') \ind\{Z_{s',i'}=Z_{s,i}\}}
      \)
      similar to \(\mu\) but averaging only within fold \(f(s)\).
      Assumption~\ref{as:regularity}(d) in the appendix formally imposes this condition.
      \begin{assumption}\label{as:nuisance-quality}
      The first step estimates using sample splits described above converge sufficiently quickly such that, \\
      (i) \(\sqrt{\abs{\mathbb{S}}^{-1} \sum_{s\in\mathbb{S}} \sum_{i\in\mathbb{I}_{s}} (\hat{\mu}_{s,i} - \mu_{s,i})^{2}} = o_{p}(\abs{\mathbb{S}}^{-1/4})\), \\
      (ii) \(\sqrt{\abs{\mathbb{S}}^{-1} \sum_{s\in\mathbb{S}} (\hat{\pi}_{s}-\pi_{s})^{2}} = o_{p}(\abs{\mathbb{S}}^{-1/4})\), and \\
      (iii) with probability one, \(\hat{\pi}_{s} \in [0,1-c]\) for some \(c>0\), and \(\hat{\mu}_{s,i}\) is bounded for all \(s\) and \(i\).
      \end{assumption}
    inherits: []
    depends_on: ["Assumption 3", "Assumption 5"]
    readings: []
  - label: "Assumption 6(iii)"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}\label{as:nuisance-quality}
      The first step estimates using sample splits described above converge sufficiently quickly such that, \\
      (iii) with probability one, \(\hat{\pi}_{s} \in [0,1-c]\) for some \(c>0\), and \(\hat{\mu}_{s,i}\) is bounded for all \(s\) and \(i\).
      \end{assumption}
    inherits: []
    depends_on: ["Assumption 6"]
    readings:
      - choice: "Whether the paper claims that the example estimator of Theorem 4 satisfies it"
        reading: "No such claim is printed. The text offers it as a simple example and says Theorems 4 and 5 derive rates, without sample splitting"
        evidence: "The sentence before the example and Theorem 4's two conclusions"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:dml}
      Suppose Assumptions~\ref{as:assign-independent},~\ref{as:no-effect-dist}(a),~\ref{as:spatial-unconfoundedness},~and~\ref{as:nuisance-quality}, as well as regularity conditions (Assumption~\ref{as:regularity} in the appendix), hold, and \((\hat{\tau}(d,\pi,\mu) - \tau_{\text{marginal}}(d))/\sigma \stackrel{d}{\to}\mathcal{N}(0,1)\) where \(\sigma^{2} \equiv \var(\tilde{\tau}(d,\pi,\mu))\), with \(\tilde{\tau}(d,p,m)\) equal to \(\hat{\tau}(d,p,m)\) except that the denominator is replaced by its expectation, is such that \(1/\sigma = O(\sqrt{\abs{\mathbb{S}}})\).
      Then,
      \begin{equation*}
      \frac{\hat{\tau}(d,\hat{\pi},\hat{\mu})-\tau_{\text{marginal}}(d)}{\sigma} \stackrel{d}{\to} \mathcal{N}(0,1)
      \end{equation*}
      \end{theorem}

      \begin{remark}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 3", "Assumption 5", "Assumption 6", "Assumption 8"]
    readings: []
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:prop-score-hd} Under Assumptions~\ref{as:assign-independent}~and~\ref{as:spatial-unconfoundedness}, if \(\abs{\mathbb{Z}} = o(\sqrt{\abs{\mathbb{S}}})\), then \(\sqrt{\abs{\mathbb{S}}^{-1} \sum_{s\in\mathbb{S}} (\hat{\pi}_{s}-\pi_{s})^{2}} = o_{p}(\abs{\mathbb{S}}^{-1/4})\), and \(\hat{\pi}_{s} = 0\) with probability 1 for \(s\in\tilde{\mathbb{S}}\setminus\mathbb{S}\).
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 5", "Definition of π̂"]
    readings: []
  - label: "Assumption 7"
    kind: "assumption"
    source: "own"
    statement: |
      The formal result below, bounding the estimation error, uses a restriction of spatial dependence, which, effectively, is a strengthened form of Assumption~\ref{as:no-effect-dist}(b).
      The condition groups location-individual pairs \((s,i)\) into clusters \(c(s,i) \in \mathbb{C}\) such that dependence across clusters is limited.
      For pair \((s,i)\), define the approximate exposure mapping based on the set \(\mathbb{M}_{s,i} \equiv 2^{\{s' \in \mathbb{S}: \; c(s,i)=c(s',i') \text{ for some } i'\}}\).
      Let the random variable \(\M_{s,i} \in \mathbb{M}_{s,i}\) be the realized approximate exposure, determining the realized treatment state of all candidate treatment locations in the same cluster.
      Denote the \((s,i)\) ``potential outcome'' under exposure \(m \in \mathbb{M}_{s,i}\) by \(Y_{s,i}(m) \equiv E(\Y_{i} \mid \M_{s,i}=m)\), and the vector of weighted potential outcomes by \(\boldsymbol{Y}^{\boldsymbol{\M}}\) with \(\boldsymbol{Y}^{\boldsymbol{\M}}_{j} \equiv \sqrt{w_{i(j)}(s(j),d)} \ind\{\S \niton s(j)\} Y_{s(j),i(j)}(\M_{s(j),i(j)})\).
      \begin{assumption}[Many approximate clusters]\label{as:approximate-clusters}
      Observations \((s,i) \in \mathbb{S} \times \mathbb{I}\) with \(w_{i}(s,d) \neq 0\) can be grouped into approximate clusters \(c(s,i) \in \mathbb{C}\) such that (i) the number of observations per cluster is bounded, (ii) \(c(s,i) = c(s,i')\) for each \(s\) and any \(i,i'\), and (iii) \(\max_{l=1,\dots,L}\bigl\{\frac{\boldsymbol{\Z}_{\cdot,l}'(\boldsymbol{\Y} - \boldsymbol{Y}^{\boldsymbol{\M}})}{\dot{n}}\bigr\} = o_{p}(\sqrt{\ln(L)/\abs{\mathbb{C}}})\) with probability approaching 1.
      \end{assumption}

      In Assumption~\ref{as:approximate-clusters}(iii), \(\boldsymbol{\Y} - \boldsymbol{Y}^{\boldsymbol{\M}}\) computes how much treatments outside an observation's cluster affect its outcome under the realized assignment.
      These out-of-cluster effects are multiplied with the regressors and averaged over observations.
    inherits: []
    depends_on: ["Assumption 5"]
    readings: []
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      For the conditional outcome mean, consider a parametric assumption such as \(\mu_{s,i} = Z_{s,i} \beta\) for \(L\)-dimensional bounded row vector \(Z_{s,i}\).
      Under standard assumptions, one may estimate \(\beta\) by weighted regression of \(\Y_{i}\) on \(Z_{s,i}\) using each \((s,i) \in \mathbb{S} \times \mathbb{I}\) pair with \(w_{i}(s,d) \neq 0\) and \(s \notin \S\) as observations with weights \(w_{i}(s,d)\).
      In settings where the number of covariates grows (slowly) along the sequence of finite populations, the theorem below considers the estimator including a LASSO penalty under a sparsity assumption.
      To define the LASSO estimator formally, define the vector \(\boldsymbol{\Y}\) and matrix \(\boldsymbol{\Z}\) to include all pairs \((s,i) \in \mathbb{S} \times \mathbb{I}\) with \(w_{i}(s,d) \neq 0\), such that for row \(j\), \(\Y_{j} \equiv \sqrt{w_{i(j)}(s(j),d)} \ind\{\S \niton s(j)\} \Y_{i(j)}\) and \(\Z_{j} \equiv \sqrt{w_{i(j)}(s(j),d)} \ind\{\S \niton s\} Z_{i(j),s(j)}\).
      Both \(\boldsymbol{\Y}\) and \(\boldsymbol{\Z}\) are random due to their dependence on \(\S\).
      Let \(\dot{n}\) be the number of rows of \(\boldsymbol{\Y}\), and \(\lambda\) the penalty parameter.
      Then
      \begin{equation*}
      \hat{\beta} \in \arg \min_{\beta \in \mathbb{R}^{L}} \frac{1}{2 \dot{n}}(\boldsymbol{\Y} - \boldsymbol{\Z}\beta)'(\boldsymbol{\Y} - \boldsymbol{\Z}\beta) + \lambda \sum_{l=1}^{L} \abs{\beta_{l}},
      \qquad
      \hat{\mu}_{s,i} = Z_{s,i} \hat{\beta}
      .
      \end{equation*}
      \begin{theorem}\label{thm:spatial-lasso}
      Suppose Assumptions~\ref{as:assign-independent},~\ref{as:spatial-unconfoundedness},~and~\ref{as:approximate-clusters}, as well as regularity conditions (Assumption~\ref{as:regularity} in the appendix), hold.
      If the following two conditions hold,
      \begin{enumerate}
          \item linear conditional mean: \(\mu_{s,i} = Z_{s,i} \beta\) for all \((s,i) \in \mathbb{S} \times \mathbb{I}\) with \(w_{i}(s,d) \neq 0\),
          \item restricted eigenvalues: w.p. approaching 1 and \(\kappa>0\) bounded away from zero, \(\frac{1}{\dot{n}} \norm{\boldsymbol{\Z}x}_{2}^{2} \geq \kappa \norm{x}_{2}^{2}\) for all \(x \in \mathbb{R}^{L}\) such that \(\norm{x_{\beta=0}}_{1} \leq 3 \norm{x_{\beta\neq0}}_{1}\) where \(x_{\beta=0}\) and \(x_{\beta\neq0}\) are subvectors restricted to entries where corresponding entries \(\beta\) are (not) zero and \(\norm{a}_{p}\) denotes the \(\ell_{p}\) norm of the vector \(a\),
      \end{enumerate}
      then, for a sequence of finite populations with \(\abs{\mathbb{S}}\), \(\abs{\mathbb{I}}\), and \(\abs{\mathbb{C}}\) growing at equal rates and \(L\) growing,
      there exist constants \(C, \tilde{C} \in \mathbb{R}\) such that the LASSO with penalty parameter chosen as \(\lambda = \tilde{C} \sqrt{\ln(L)/\abs{\mathbb{S}}}\) yields estimation error
      \(\sqrt{\sum_{l=1}^{L} (\hat{\beta}_{l} - \beta_{l})^{2}} \leq C \sqrt{\norm{\beta}_{0} \ln(L)/\abs{\mathbb{S}}}\)
      with probability approaching one, where \(\norm{\beta}_{0}\) is the number of non-zero elements in \(\beta\).
      \end{theorem}
    inherits: []
    depends_on: ["Assumption 1", "Assumption 5", "Assumption 7", "Assumption 8"]
    readings: []
symbols:
  - name: "\\bar{n}(d)"
    meaning: "average over candidate locations of the expected number of weighted individuals; printed with 1/S for 1/|S|"
  - name: "\\sigma^2"
    meaning: "variance of tau tilde under Assumption 3(a), not of tau hat"
  - name: "\\mathbb{S}"
    meaning: "candidate locations, those with pi_s > 0; \\S is the realized random set"
  - name: "\\tilde{V}_{aa}"
    meaning: "single-arm unobservable variance term; the printed display also sums over a"
  - name: "w_i(s,d)"
    meaning: "known nonnegative weight of individual i for location s; zero beyond distance D"
  - name: "\\mu_{s,i}(d)"
    meaning: "type-conditional weighted mean of the outcome given s untreated; distinct from \\mu_t(d) and \\mu_c(d)"
```

## Findings

All findings are about arXiv v3; the published version was not read. Each one says what it rests on:
Lean, exact computation, or a hand derivation.

### 1. Assumption 4 as printed is degenerate

Assumption 4 says: for all `S`, `s ∈ S` and `s' ∈ 𝕊` with `d(s, rᵢ) ≤ d(s', rᵢ)`,
`Yᵢ(S) = Yᵢ(S ∪ {s'}) = Yᵢ(S ∖ {s'})`. Nothing excludes `s' = s`. With `s' = s` it says that
removing any realized location leaves `Yᵢ` unchanged, so every outcome equals `Yᵢ(∅)` and
`τ(d) = 0` (`onlyNearestPrinted_const`, `tauATT_eq_zero_of_printed`). The intended assumption
has `s' ≠ s` (`OnlyNearest`), and Theorem 2 is proved under that reading. (Lean.) With the weak
inequality, two locations equidistant from `i` must then have the same effect on `i`, since
`Yᵢ({s}) = Yᵢ({s, s'}) = Yᵢ({s'})`; that is what the paper prints, not a further assumption of the
Lean.

### 2. Theorem 1(iv): the variance is right, the notation slips

The formula `Var τ̃ = (Ṽ_t + Ṽ_c + Ṽ_× − Ṽ_tt − Ṽ_cc − Ṽ_ct)/|𝕊|` holds for any design and any
properly specified exposure mapping (`var_tauTilde_exposure`), and so under Assumption 3(a) with
the paper's `Mᵢ` (`var_tauTilde_eq_of_noEffectBeyond`). Independence (Assumption 1) is never used: the theorem
lists it, but the derivation in Online Appendix 5 only needs the inclusion probabilities.

The slips:

- The display of `Ṽ_aa` carries its own `∑_{a ∈ {c, t}}`. Read literally, `Ṽ_tt` and `Ṽ_cc`
  are then the same two-arm sum and the formula subtracts it twice. The Lean `VAA a` is the
  one-arm term; `VAA_add` shows the two arms add to the paper's two-arm sum.
- Every inner sum over `m'` is written `∑_{m' ∈ 𝕄_i}`; it should be `∑_{m' ∈ 𝕄_{i'}}`.
- In Online Appendix 5, the first line of eq. (single-region-observable-within-i) has
  `var(Mᵢᵐ Tₛᵃ) Ỹ` where the square `Ỹ²` is meant.

The algebra itself, splitting compatible from incompatible exposure pairs and applying the two
binomial formulas, checks out (`quad_split`). (Lean for the formula. That the literal two-arm
`Ṽ_aa` gives a different number is an exact computation in the test.)

### 3. Theorem 1(i) states less than the paper needs

Theorem 1(i) says only `τ̂ − τ̃ →p 0`. To carry the CLT of part (v) over to `τ̂` one needs
`τ̂ − τ̃ = o_p(σ)`. The proof's argument (each factor of the four products is `√|𝕊|`-asymptotically
normal) gives `O_p(1/|𝕊|)`, but the statement does not record it. By my derivation the rate holds,
and is `o_p(σ)`, under Assumption 3(a), `n̄(d)` bounded below, and `|𝕊|σ²` bounded below; without
Assumption 3(a) the ratio `T/W_t` need not approach `μ_t`. (Hand derivation; the rate is not
formalized.)

The mean-value expansion in the proof is not needed. The exact identity
`τ̂ − τ̃ = (T/W_t − μ_t)(1 − W_t/W̄) − (C/W_c − μ_c)(1 − W_c/W̄)` holds whenever `W̄ ≠ 0` and an arm
with zero total weight has a zero outcome total, as it does for nonnegative weights
(`tauHat_sub_tauTilde`). The formalized Theorem 1(i) bounds the first
factors by `2B` and applies Chebyshev to `W_t/W̄` and `W_c/W̄`, which gives `o_p(1)` at rate
`|𝕊|^{-1/2}`. The `O_p(1/|𝕊|)` rate would also need `T/W_t − μ_t →p 0` at rate `|𝕊|^{-1/2}`, a
ratio estimator, and is not formalized.

### 4. Online Appendix 6: slips in `Nᵢ(0)` and in two probabilities

`Nᵢ(0)` is defined as `∏_s (1 − 1{S ∋ s})^{1{d(s, rᵢ) < d₀}}`, with a strict inequality.
Assumption 3(a) only rules out effects from locations with `d(s, rᵢ) > d₀`, so a realized
location at exactly `d₀` can move `Yᵢ` while `Nᵢ(0) = 1`. One location at distance `d₀ = 1`
with effect 1 has `Pr(Nᵢ(0) = 1) = 1` and `E[Yᵢ ∣ Nᵢ(0) = 1] = 1/2 ≠ 0 = Yᵢ(∅)`
(`noneNearStrict_counterexample`, Lean). The event needs `d(s, rᵢ) ≤ d₀`, and then
`Yᵢ = Yᵢ(∅)` on it (`eq_noLoc_of_noneNear`). The sentence that introduces the display calls `Nᵢ(0)`
the indicator that no location "within `d₀`" is realized, and the exposure mapping uses `≤`, so this
is a slip in the display: severity nit.

Section 4.1 has the same strict inequality in `𝕊_I` and `𝕀_f`. There a location at exactly `d₀` from
a weighted individual stays in the sample that estimates `π̂_s`, although it can affect that
individual's outcome, so the independence of `π̂_s` and `Yᵢ` that the section claims can fail at the
boundary. (Hand derivation.)

The two probabilities below the display have typos. `Pr(Nᵢ(s) = 1 ∣ S ∋ s)` prints `(1 − π_s)`
inside the product over `s'`, where `(1 − π_{s'})` is meant (`condE_isNearest_eq`).
`Pr(Nᵢ(0) = 1 ∣ S ∌ s)` puts the exponent on `d(s, rᵢ)` instead of `d(s', rᵢ)`, and the factor
`1/(1 − π_s)` is right only when `s` itself is within `d₀` of `i`. For every `s` it is
`∏_{s' ≠ s, d(s', rᵢ) ≤ d₀} (1 − π_{s'})` (`condE_noneNear_eq`). The joint forms are
`Pr_isNearest_eq` and `Pr_noneNear_eq`. (Lean for the correct formulas; the test shows that the
printed ones give other numbers.)

### 5. The definition of `π̂`, and a remark on Assumption 6(iii)

The estimator before Theorem 4 is printed with `1{S ∋ s}` inside the sum over `s'`, which makes `π̂_s`
the treatment indicator (`typeMeanPrinted_eq`, Lean). The sentence calls it the average treatment
status of locations of the same type, so `1{S ∋ s'}` is meant (`typeMean`).

Remark, not an error. Assumption 6(iii) requires `π̂_s ∈ [0, 1 − c]` with probability one. With at
least one location and `0 < π_s < 1`, the type mean equals 1 with positive probability, so no `c > 0`
works (`not_propBound_typeMean`, Lean). The paper does not claim that its example satisfies 6(iii):
it offers it as a simple example and derives a rate. Clipping at `1 − c`, with the `c` of
Assumption 1, does not increase `|π̂_s − π_s|`, so it keeps the rate of Theorem 4. (Hand derivation,
checked on an example.) An earlier version of this note called this a false claim of the paper; that
was wrong.

### 6. Theorem 3 assumes its own CLT, and a restriction on `π̂`

Theorem 3 assumes that `(τ̂(d, π, μ) − τ_marg(d))/σ ⇒ N(0, 1)` for the infeasible estimator and
concludes the same for the cross-fitted one. The following remark says the assumption
"typically holds based on an analog of Theorem 1", but no such analog is proved for the demeaned
estimator. This is a gap in what the theorem delivers, not an error in it.

The proof also uses that `π̂_s = π̂_{s'}` when `Z_s = Z_{s'}` and the two locations share a fold.
Neither the theorem nor Assumption 6 says so. It matters: take one type, `π = 1/2`, one individual
per location, `Yᵢ = hᵢ = ±1` (half each, no effect), `μ̂ = μ = 0`, and `π̂_s = 1/2 + h_s |𝕊|^{-1/3}`.
Assumption 6 holds and the infeasible standard deviation is `2/√|𝕊|`, but the bias is about
`−4|𝕊|^{-1/3}`, so the standardized estimator diverges. (Hand derivation; the test computes the
expected numerator over the expected denominator exactly.) An estimate `p̂(Z_s)` has the property,
and every reader will take `π̂` that way, so this is a reading to record, not an error. The same
proof takes `1/∑_s ∑ᵢ wᵢ(s) 1{S ∋ s} = O_p(|𝕊|⁻¹)` from the regularity conditions, which needs the
bound of finding 7.

### 7. Theorem 1(i) and 1(v) need a lower bound on `n̄(d)`

Assumption 1 bounds the treatment probabilities away from one, and Assumption 8 bounds outcomes,
weights, spacing, and `|𝕀|σ²`. Nothing in v3 bounds `π_s`, or the average expected number treated
`n̄(d)`, away from zero (both LaTeX files were read and searched for such a condition). Without it
both parts are false.

Take `K` locations, `K` even, with one individual at each, `wᵢ(s) = 1{i = s}`, no treatment effect,
and outcomes `±1`, half each. Assumptions 1, 3(a), and 8(a) to (c) hold; 8(d) concerns only the
cross-fitted estimator. Let `N` be the number of realized locations and `T` the sum of their
outcomes.

- **`π_s = 2/K` (Lean, `RareTreatment.lean`).** With one location realized, `|τ̂ − τ̃| ≥ 1/4`, and the
  probability of that is at least `2(1 − 2/K)^K → 2e⁻²`, so 1(i) fails
  (`tauHat_sub_tauTilde_counterexample`). With none realized, `τ̃ = τ_marg`, with probability
  `(1 − 2/K)^K → e⁻²`. The limit of `(τ̃ − τ_marg)/σ` would have an atom, so 1(v) fails
  (`tauTilde_clt_counterexample`).
- **`π_s = 1/K` (exact computation).** Here `τ̃ = TK/(K − 1)`, `τ̂ = TK/(N(K − N))`, and
  `Var τ̃ = K/(K − 1)`. The probability that both arms are nonempty and `|τ̂ − τ̃| ≥ 1/4` stays above
  1/10 for `K = 10, 50, 100`, and `Pr(τ̃ = 0)` is at least `(1 − 1/K)^K → e⁻¹`.

Rare treatment is a genuine instance of the setting, not a degenerate one. Both parts hold once
`n̄(d) ≥ n_min > 0` (`tendstoInProb_tauHat_sub_tauTilde`; `tauTilde_clt` under Assumption 3(a)). The
paper's intended regime, a large number of treated locations, is clear, so the severity is minor: a
missing regularity condition.

### 8. Assumption 8(c) has the wrong scale for Theorem 1(v)

An earlier version of this note said that Theorem 1(v) omits a non-degeneracy condition. It does
not: Assumption 8(c) is `lim inf |𝕀_k| σ_k² > 0`. But the scale should be `|𝕊_k|`, as in
Theorem 3's `1/σ = O(√|𝕊|)`. Individuals with zero weight count in `|𝕀_k|` and add nothing to the
estimator.

Take `π = 1/2` and `K` locations with one individual each and weight one, plus `K²` individuals far
away with zero weight. All outcomes are 0, except that treatment at location 1 raises its
individual's outcome to 1. Then `σ² = (K − 1)/K³`, so `|𝕀|σ² → 1` and 8(c) holds, while
`|𝕊|σ² → 0`. The estimator is dominated by one coin: `(τ̃ − τ)/σ` tends to `±1` with probability 1/2
each, which is not normal. (Hand derivation of the limit. The test computes the distribution
exactly for `K = 100, 400, 1600`: the probability that the standardized estimator is within 1/2 of
zero is below 0.01, against 0.383 for a normal.)

The step of the proof that fails, here and in finding 7, is the check of Jenish and Prucha's
Assumption 2 "given bounded potential outcomes and weights": the summands `|𝕀_k| Z_{k,i}` are bounded
only if `|𝕀_k|/(|𝕊_k| n̄_k)` is. With that ratio bounded, 8(c) is the condition the proof needs. (Hand
derivation; Jenish and Prucha's paper was not consulted.) The Lean assumes `|𝕀| ≤ ρ|𝕊|`,
`n̄ ≥ n_min`, and `√|𝕊| σ ≥ σ_min`.

### 9. Online Appendix 2: where the rectangular kernel is right

In the second Conley example (Online Appendix 2, the section on Conley-type standard errors), v3
says that `σ²_rect < n Var(β̃₁)` "except when `a₂ = 1` and the two are equal". The paper's own formulas
give `n Var(β̃₁) − σ²_rect = (1 + a₂)²/32`, which is zero at `a₂ = −1`. At `a₂ = 1` the two are `1/100` and
`−23/200`. Both formulas, and the one for the triangular kernel, were reproduced by enumerating a
town. (Exact computation.) A slip in one sentence: nit.

### 10. Smaller readings

- After Assumption 3 the paper says "By construction, `E(ε) = 0`". That can fail when a location
  farther than `d₀` from `i` carries weight: with one individual, one location at distance `2 > d₀ = 1`,
  weight 1, `Y = 1{S ∋ s}`, and `π = 1/2`, `E ε = 1`. (Exact computation.) The theorem assumes
  `ε/σ = o_p(1)` and does not use the sentence. Nit.
- Assumption 7(iii) prints a maximum over `l` without absolute values, which the proof of Theorem 5
  uses. Nit; Theorem 5 is not formalized.

## What is formalized and how

- **Theorem 1(iv)** goes through an abstract quadratic form over the index `k = (i, m, s, a)`
  (`quad_split`), then identifies each paper term with a piece of it (`VA_add`, `VX_eq`,
  `VAA_add`, `VCT_eq`). Exposures that never occur are allowed in the index set; they carry
  zero probability and drop out.
- **Theorem 1(v)** is proved under Assumption 3(a) by writing `τ̃ − τ_marg` as
  `(1/|𝕊|) ∑ᵢ Zᵢ`, where `Zᵢ` reads only the locations with `wᵢ(s) ≠ 0` or within `d₀`. Two
  individuals with disjoint read sets are independent under Assumption 1, which gives a
  dependency graph, and the growing-degree dependency-graph CLT
  (`Statistics/DesignBased/GrowingDegreeCLT.lean`, after Ross 2011, Theorem 3.6) applies. The hypotheses are
  explicit: bounded outcomes and per-individual weight sums, `n̄ ≥ n_min > 0`,
  `π_s ∈ (0, 1 − c]`, dependency degree `mₙ` with `mₙ⁴/|𝕊| → 0`, `|𝕀| ≤ ρ|𝕊|`, and
  `√|𝕊| σ ≥ σ_min > 0`. The paper's regularity conditions (bounded outcomes and weights, minimum
  spacing) imply a bounded `mₙ` when the distance is a metric in the plane; the paper also allows
  asymmetric distances such as driving time, for which this argument does not apply. The last
  condition is the paper's `1/σ = O(√|𝕊|)` from Theorem 3. Assumption 8(c) states it scaled by `|𝕀|`,
  which is not enough (finding 8).
- **Theorem 4** is proved with the known set `𝕊̃` as the index type and `𝕊 = {s : π_s > 0}` inside
  it, so nothing is assumed about the number of types outside `𝕊` (`typeMean_rate_and_zero`). The
  proof is Markov's inequality on the exact second moment.
- **Models.** `Papers/Pollmann/Witness.lean` gives a sequence satisfying all hypotheses of Theorem 1(i),
  Theorem 1(v) and Theorem 4: `2(n + 1)` locations with one individual each, fair coins, no
  treatment effect and baselines `±1`, where `Var τ̃ = 4/|𝕊|` and `m = 1`. The hypotheses of the
  finite results (Assumptions 1, 2, 3(a) and 4 with `s' ≠ s`) are satisfied by the examples in
  `Pollmann.lean` (`tauHat_biased_example`) and by constant outcomes. For Theorem 4,
  `typeMean_rate_and_zero_witness` adds a type that is never treated.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem 1(i) | conditional | minor | v3 omits a lower bound on `n̄(d)`, and the claim fails without it (finding 7); the intended regime is clear. |
| Theorem 1(v) | partialProof | minor | Proved under Assumption 3(a) only; v3 omits the lower bound on `n̄(d)` (finding 7) and scales Assumption 8(c) by `|𝕀|` instead of `|𝕊|` (finding 8). |
| Assumption 4 | corrected | minor | As printed it forces `Yᵢ = Yᵢ(∅)`, but the intended `s' ≠ s` is obvious and Theorem 2 holds under it (finding 1). |
| Online Appendix 6, event `Nᵢ(0)` | corrected | nit | The strict inequality in the display contradicts the sentence that introduces it (finding 4). |
| Theorem 1(iv) | asStated | nit | Notational slips in the variance display; the formula is right (finding 2). |
| Estimator `τ̃` | asStated | nit | Prints `1{s ∋ S}` for `1{S ∋ s}`. |
| Online Appendix 6, conditional probabilities | corrected | nit | Typos in the products and exponents (finding 4). |
| Definition of `π̂` | corrected | nit | `1{S ∋ s}` for `1{S ∋ s'}` (finding 5). |
| Online Appendix 2, second example (not formalized) | none | nit | Equality is at `a₂ = −1`, not `a₂ = 1` (finding 9). |
| Theorem 2 | asStated | remark | Holds in a finite population without Assumptions 3(a) and 4. |
| Theorem 4 | asStated | remark | Its `π̂` needs clipping to satisfy Assumption 6(iii); the paper does not claim otherwise (finding 5). |
| Theorem 3 (not formalized) | none | remark | It assumes the CLT it needs, and its proof uses that `π̂_s` depends only on `Z_s` and the fold (finding 6). |

## Reviews

On 2026-12-24 two independent agents reviewed this note: one re-derived the results from the v3
LaTeX, and one back-translated the Lean statements. Applying their reviews changed four verdicts or
severities (Theorem 1(i), the event `Nᵢ(0)`, Theorem 4, and Assumption 6(iii)), corrected the
finding on Theorem 1(v), and added findings 7 to 10. The aliases and the counterexamples added in
that pass (`RareTreatment.lean`, `thm_4_full`, `thm_4_off_support`, the two conditional
probabilities, and the three repairs) were graded by the agent that added them, and
a second fresh reader agreed with all 16 grades. Not checked: the published version, the cited sources (Jenish and Prucha, Li and
Ding), Section 4.2 onward, and the application.

## Not formalized, and why

- **Theorem 1(v) under Assumption 3(b).** Assumption 3(b) is stated with
  `Yᵢ(m) = E(Yᵢ ∣ Mᵢ = m)`, a conditional expectation over assignments, and asks
  `ε/σ = o_p(1)`. The proof would be the 3(a) CLT applied to `∑ᵢ Zᵢ` built from `Yᵢ(Mᵢ)`
  plus Slutsky. That needs the conditional-expectation exposure outcomes, a variance identity
  for the new summands, and a Slutsky step in CDF form; feasible, but not done.
- **Theorem 1(i) at rate `o_p(σ)`.** See finding 3.
- **Theorem 3.** The estimator uses cross-fitting over spatial folds with inclusion-probability
  reweighting, and the result is a product-rate argument for nuisance errors under
  design-based dependence. It is a large formalization, and the theorem assumes the CLT it
  would most need (finding 6).
- **Theorem 5 (LASSO).** The basic inequality and the rate under restricted eigenvalues are upstream
  (see "Upstream search"). What is missing is the noise bound, with rows independent only across
  clusters, and the design-based assembly. Not done for the effort, not for lack of tools.
- **`τ̂_nearest`.** Online Appendix 6 only claims `E τ̂_nearest ≈ τ(d)` with no statement to
  check.

## Assumption ledger

| Hypothesis in the Lean | Where | Status |
|---|---|---|
| `n̄(d) ≥ n_min > 0` | Theorem 1(i), 1(v) | omitted by the paper; needed (finding 7, Lean) |
| `√|𝕊| σ ≥ σ_min > 0` | Theorem 1(v) | replaces Assumption 8(c), which has `|𝕀|`; 8(c) alone is not enough (finding 8, exact computation) |
| `|𝕀| ≤ ρ|𝕊|` | Theorem 1(v) | added. Individuals with zero weight do not enter `τ̃`, and spacing bounds the others per location, so it can likely be dropped; not proved |
| Assumption 3(a) | Theorem 1(v) | stronger than the paper's 3(b) |
| `mₙ⁴/|𝕊| → 0` for the dependency degree | Theorem 1(v) | implied by the minimum spacing and the cutoffs, for a metric distance |
| `∑_s wᵢ(s) ≤ W` per individual | Theorem 1(v) | implied by bounded weights, the cutoff `D`, and spacing, for a metric distance |
| `π_s > 0` | Theorem 1(i), 1(v), Theorem 2 | in the setting: `𝕊` is the set with `π_s > 0` |
| `W̄ ≠ 0`, and an arm with zero total weight has a zero outcome total | the identity behind Theorem 1(i) | regularity; the second holds for `w ≥ 0` |
| an empty arm of `τ̂` contributes `0/0 = 0` | Eq. (3), Theorem 1(i) | convention; the paper is silent. Under the bound on `n̄` the event has vanishing probability |
| `s' ≠ s` | Assumption 4, Theorem 2 | reading; needed (finding 1) |
| known locations `𝕊̃` finite | Theorem 4 | the paper allows infinitely many; those with `π = 0` do not enter the rate |

## Upstream search

Searched with `scripts/find-upstream.py`; logs in `~/data/experiment-lib/logs/upstream-search/`:
the `pollmann-rederive` and `pollmann-rederive2` runs, and `2026-12-24-pollmann-fixes.txt`.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Dependency-graph CLT (Theorem 1(v)) | present, used | `design_cdf_clt_of_depGraph_growing` (`ExperimentLib/Statistics/DesignBased/GrowingDegreeCLT.lean`) |
| Mixing CLT for random fields (Jenish and Prucha 2009) | absent | terms `Jenish|Prucha` (only our own docstrings), `random field` (Markov and stationary fields, no CLT among the top files), `mixing` (ergodic theory and time series in the top files; not read one by one). Not needed: dependence here has finite range |
| Chebyshev and convergence in probability on a finite design (Theorem 1(i)) | present, used | `FiniteDesign.chebyshev`, `FiniteDesign.TendstoInProb` (Causalean) |
| Slutsky in CDF form (Theorem 1(v) under 3(b)) | present, not used | `finiteDesign_cdf_converging_together` (`vendor/Causalean/Experimentation/DesignBased/Slutsky.lean`) |
| Conditional means on a finite design (Theorem 2, 3(b)) | present, used for Theorem 2 | `condE` (`ExperimentLib/Statistics/DesignBased/Conditional.lean`) |
| LASSO basic inequality (Theorem 5) | present, not used | `PaperLib.Matrix.IsLassoMinimizer.basic_inequality` (`Statistics/HighDimensional/SparseRegression.lean`) |
| LASSO rate under restricted eigenvalues (Theorem 5) | present, not used | `PaperLib.Matrix.IsLassoMinimizer.vecL2NormSq_sub_le_of_hasRestrictedEigenvalue` (same file); `TauCeti.lasso_restrictedEigenvalue`, `‖β̂ − β‖ ≤ 3λ√s/(2κ)` (`Statistics/HighDimensional/Lasso/Rates.lean`) |
| Noise bound for the LASSO (Theorem 5) | partial | `PaperLib.ProbabilityTheory.measureReal_forall_abs_empiricalNoiseCorr_le` (`SparseRegression.lean`) assumes a fixed design and noise independent across rows; here the design is random and rows are independent only across clusters |

An earlier version of this note said the LASSO tools were missing from Mathlib and Causalean. The
claim had no search behind it, and PaperLib and TauCeti have them.

## Statement grades

```yaml
- alias: eq_1
  label: "Eq. (1)"
  grade: matched
  back_translation: |
    Definition, for any design: tau = sum_s pi_s sum_i w_i(s) (Y_i({s}) - Y_i(empty))
    / sum_s pi_s sum_i w_i(s).
- alias: eq_2
  label: "Eq. (2)"
  grade: matched
  back_translation: |
    Definition, for any design: tau_marg = E[sum_{s in S} sum_i w_i(s) (Y_i(S + s) - Y_i(S - s))]
    / E[sum_{s in S} sum_i w_i(s)].
- alias: eq3
  label: "Eq. (3)"
  grade: matched
  back_translation: |
    Definition: tau_hat = (weighted mean of Y_i(S) over realized locations) minus (mean over
    unrealized locations with weights further multiplied by pi_s/(1 - pi_s)). An arm with zero
    total weight contributes 0.
- alias: tauTildeEstimate
  label: "Estimator τ̃"
  grade: matched
  back_translation: |
    Definition: tau_tilde = tau_marg + (1/|C|) sum_s sum_i (w_i(s)/nbar)
    [1{s in S} (Y_i(S) - mu_t) - 1{s not in S} pi_s/(1 - pi_s) (Y_i(S) - mu_c)], with
    nbar = (1/|C|) sum_s pi_s sum_i w_i(s), mu_t = E[sum_{s in S} sum_i w_i(s) Y_i(S)]/E[W],
    mu_c the same with Y_i(S - s), and W = sum_{s in S} sum_i w_i(s).
- alias: app5_tauMarg
  label: "Online Appendix 5, τ_marg = μ_t − μ_c"
  grade: matched
  back_translation: |
    For every design, weights, and outcomes: tau_marg = mu_t - mu_c.
- alias: thm_1_i
  label: "Theorem 1(i)"
  grade: extra hypothesis
  back_translation: |
    Along a sequence of populations with independent assignment, pi_s in (0, 1 - c], w ≥ 0,
    sum_i w_i(s) ≤ M, |Y_i(S)| ≤ B, |C_n| -> infinity, and the average expected number treated
    per location bounded below, nbar_n ≥ nmin > 0: tau_hat - tau_tilde -> 0 in probability.
- alias: thm_1_i_identity
  label: "Theorem 1(i)"
  grade: side result
  back_translation: |
    For any design and assignment with Wbar = sum_s pi_s sum_i w_i(s) != 0, and where each arm with
    zero total weight has zero weighted outcome total: tau_hat - tau_tilde
    = (T/W_t - mu_t)(1 - W_t/Wbar) - (C/W_c - mu_c)(1 - W_c/Wbar), with (T, W_t) the treated
    outcome and weight totals and (C, W_c) the odds-weighted control totals.
- alias: thm_1_i_bound
  label: "Theorem 1(i)"
  grade: side result
  back_translation: |
    For any design, w ≥ 0, |Y| ≤ B, and Wbar != 0, at every assignment:
    |tau_hat - tau_tilde| ≤ 2B (|1 - W_t/Wbar| + |1 - W_c/Wbar|).
- alias: thm_1_i_rare_counterexample
  label: "Theorem 1(i)"
  grade: side result
  back_translation: |
    For populations of K = 2(n + 2) locations with one individual each, w_i(s) = 1(i = s),
    outcomes b_i = +1 or -1 (half each) whatever is realized, and independent assignment with
    pi_s = 2/K: pi_s is positive and at most 1/2, K -> infinity, weights lie in [0, 1] and sum to one at each location,
    |Y| ≤ 1, no location has an effect at any distance, and K Var(tau_tilde) ≥ 1; yet tau_hat - tau_tilde does
    not converge to 0 in probability.
- alias: thm_1_ii
  label: "Theorem 1(ii)"
  grade: matched
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1 and additively separable effects
    (Y_i(S) - Y_i(S - s) = Y_i({s}) - Y_i(empty) for every s in S): E[tau_tilde] = tau.
- alias: thm_1_ii_marg
  label: "Theorem 1(ii)"
  grade: side result
  back_translation: |
    For any design, under additively separable effects: tau_marg = tau.
- alias: thm_1_iii
  label: "Theorem 1(iii)"
  grade: matched
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1, for any weights and outcomes:
    E[tau_tilde] = tau_marg.
- alias: thm_1_iv
  label: "Theorem 1(iv)"
  grade: matched
  back_translation: |
    For any design, if a location farther than d0 from i never changes Y_i, then with i's exposure
    equal to the realized locations within d0 of i:
    Var(tau_tilde) = (V_t + V_c + V_x - V_tt - V_cc - V_ct)/|C|, the appendix's variance terms,
    with V_aa the single-arm term and the second individual's exposure summed over its own set.
- alias: thm_1_iv_exposure
  label: "Theorem 1(iv)"
  grade: matched
  back_translation: |
    For any design and any exposure maps e_i into a finite set with Y_i(S) = y_i(e_i(S)):
    Var(tau_tilde) = (V_t + V_c + V_x - V_tt - V_cc - V_ct)/|C|.
- alias: remark_1_conservative
  label: "Remark after Theorem 1"
  grade: matched
  back_translation: |
    For any design, w ≥ 0, and no effect beyond d0: Var(tau_tilde) ≤ (V_t + V_c + V_x)/|C|.
    This is a bound on the variance by population quantities; no variance estimator appears.
- alias: remark_1_VAA
  label: "Remark after Theorem 1"
  grade: side result
  back_translation: |
    With w ≥ 0, the term V_aa is nonnegative for each arm a.
- alias: remark_1_VCT
  label: "Remark after Theorem 1"
  grade: side result
  back_translation: |
    With w ≥ 0, the term V_ct is nonnegative.
- alias: thm_1_v
  label: "Theorem 1(v)"
  grade: weaker
  back_translation: |
    Along a sequence with independent assignment, pi_s in (0, 1 - c], w ≥ 0, sum_s w_i(s) ≤ W,
    |Y| ≤ B, no effect beyond a fixed d0 (Assumption 3(a)), nbar_n ≥ nmin > 0; each individual's
    read set (locations with nonzero weight or within d0) meets those of at most m_n individuals,
    |I_n| ≤ rho |C_n|, m_n^4/|C_n| -> 0, and sqrt(|C_n|) sd(tau_tilde) ≥ sigma_min > 0:
    (tau_tilde - tau_marg)/sd(tau_tilde) converges in distribution to N(0, 1).
- alias: thm_1_v_rare_counterexample
  label: "Theorem 1(v)"
  grade: side result
  back_translation: |
    For populations of K = 2(n + 2) locations with one individual each, w_i(s) = 1(i = s),
    outcomes b_i = +1 or -1 (half each) whatever is realized, and independent assignment with
    pi_s = 2/K: pi_s is positive and at most 1/2, K -> infinity, weights lie in [0, 1] and sum to one at each location,
    |Y| ≤ 1, no location has an effect at any distance, and K Var(tau_tilde) ≥ 1; yet it is false that the
    CDF of (tau_tilde - tau_marg)/sd(tau_tilde) converges to the standard normal CDF at every point.
- alias: assumption_4_printed_const
  label: "Assumption 4"
  grade: counterexample
  back_translation: |
    If for all i, S, s in S, and any location s' (s' = s allowed) with d(s, i) ≤ d(s', i),
    Y_i(S) = Y_i(S + s') = Y_i(S - s'), then Y_i(S) = Y_i(empty) for every i and S.
- alias: assumption_4_printed_zero
  label: "Assumption 4"
  grade: side result
  back_translation: |
    Under the same printed condition, tau = 0 for every design and weights.
- alias: assumption_4_repaired
  label: "Assumption 4"
  grade: repair
  back_translation: |
    Definition: for every i, S, s in S, and s' != s with d(s, i) ≤ d(s', i),
    Y_i(S + s') = Y_i(S) = Y_i(S - s').
- alias: thm_2
  label: "Theorem 2"
  grade: matched
  back_translation: |
    Under independent assignment with 0 < pi_s < 1, no effect beyond d0, and only the nearest
    realized location mattering (for s in S and s' != s with d(s, i) ≤ d(s', i),
    Y_i(S + s') = Y_i(S) = Y_i(S - s')):
    tau = sum_s pi_s sum_i w_i(s) (E[Y_i | N_i(s)] - E[Y_i | N_i(0)]) / sum_s pi_s sum_i w_i(s),
    where N_i(s) is "s is realized and no realized location is strictly nearer to i" and N_i(0) is
    "no location within distance d0 (inclusive) of i is realized".
- alias: thm_2_full_support
  label: "Theorem 2"
  grade: side result
  back_translation: |
    Under independent assignment with 0 < pi_s < 1, for any outcomes (no locality or nearest-only
    condition): tau = sum_s pi_s sum_i w_i(s) (E[Y_i | S = {s}] - E[Y_i | S = empty])
    / sum_s pi_s sum_i w_i(s).
- alias: app6_noneNear_counterexample
  label: "Online Appendix 6, event Nᵢ(0)"
  grade: counterexample
  back_translation: |
    One location at distance 1 = d0 from one individual, Y(S) = 1 if the location is realized and
    0 otherwise, pi = 1/2: there is no effect beyond d0, the event "no location at distance < d0 is
    realized" has probability 1, and E[Y | that event] = 1/2 (while Y(empty) = 0).
- alias: app6_noneNear_repair
  label: "Online Appendix 6, event Nᵢ(0)"
  grade: repair
  back_translation: |
    If a location farther than d0 from i never changes Y_i, then Y_i(S) = Y_i(empty) for every S
    that contains no location within distance d0 (inclusive) of i.
- alias: app6_isNearest_cond
  label: "Online Appendix 6, conditional probabilities"
  grade: repair
  back_translation: |
    Under independent assignment with pi_t in [0, 1) for every t and pi_s positive, the conditional probability, given
    that s is realized, that no realized location is strictly nearer to i than s is
    the product of (1 - pi_t) over t with d(t, i) < d(s, i).
- alias: app6_noneNear_cond
  label: "Online Appendix 6, conditional probabilities"
  grade: repair
  back_translation: |
    Under independent assignment with 0 ≤ pi_t < 1, for every s, the conditional probability, given
    that s is not realized, that no location within distance d0 (inclusive) of i is realized is
    the product of (1 - pi_t) over t != s with d(t, i) ≤ d0.
- alias: app6_isNearest
  label: "Online Appendix 6, conditional probabilities"
  grade: side result
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1, the joint (unconditional) probability that s
    is realized and no realized location is strictly nearer to i is
    pi_s times the product of (1 - pi_t) over t with d(t, i) < d(s, i).
- alias: app6_noneNear
  label: "Online Appendix 6, conditional probabilities"
  grade: side result
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1, the unconditional probability that no location
    within distance d0 (inclusive) of i is realized is the product of (1 - pi_t) over those t.
- alias: pi_hat_printed
  label: "Definition of π̂"
  grade: counterexample
  back_translation: |
    The estimator with 1{s in S} inside the sum over same-type locations s', divided by the number
    of locations of s's type, equals 1{s in S}.
- alias: pi_hat
  label: "Definition of π̂"
  grade: repair
  back_translation: |
    Definition: pi_hat_s is the number of realized locations of s's type divided by the number of
    locations of s's type.
- alias: thm_4_full
  label: "Theorem 4"
  grade: matched
  back_translation: |
    The known locations are C_n, and the candidate set is S_n, those with pi_s > 0. Along a sequence
    with independent assignment, 0 ≤ pi_s < 1, pi constant within types, and
    (number of types present in S_n)/sqrt(|S_n|) -> 0:
    sqrt(|S_n|) (1/|S_n|) sum over S_n of (pi_hat_s - pi_s)^2 -> 0 in probability, and for every n and
    every known location s outside S_n, pi_hat_s = 0 with probability one. Here pi_hat_s is the share
    of realized locations among all known locations of s's type.
- alias: thm_4_bound
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1 and pi constant within types, and pi_hat_s the
    share of realized locations among those of s's type:
    E[sum_s (pi_hat_s - pi_s)^2] ≤ (number of types present)/4.
- alias: thm_4
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Along a sequence with independent assignment, 0 ≤ pi_s < 1, pi constant within types, and
    (number of types present among all known locations)/sqrt(|C_n|) -> 0:
    sqrt(|C_n|) (1/|C_n|) sum_s (pi_hat_s - pi_s)^2 -> 0 in probability, summing over all known
    locations. This is the first conclusion of the theorem when every known location is a candidate.
- alias: thm_4_off_support
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Under independent assignment with 0 ≤ pi_s < 1 and pi constant within types: if pi_s = 0, then
    pi_hat_s = 0 with probability one.
- alias: thm_4_propBound_fails
  label: "Theorem 4"
  grade: side result
  back_translation: |
    With a nonempty set of locations, independent assignment with 0 < pi_s < 1, any types, and any
    c > 0, it is false that every s has 0 ≤ pi_hat_s ≤ 1 - c with probability one, for the
    type-share estimator pi_hat.
```

## Proof sketches

```yaml
- label: "Eq. (1)"
  sketch: |
    This is a definition, `tauATT`, with nothing to prove: the design-probability weighted sum of
    the single-location effects divided by `∑_s π_s ∑ᵢ wᵢ(s)`. It is stated for any design on the
    assignments of the candidate locations.
- label: "Eq. (2)"
  sketch: |
    This is a definition, `tauMarg`: the expected weighted sum of marginal effects over realized
    locations divided by the expected treated weight. It is a ratio of expectations, for any
    design.
- label: "Eq. (3)"
  sketch: |
    This is a definition, `tauHat`: the treated ratio minus the odds-weighted control ratio. An
    arm with zero total weight gives `0/0 = 0`, a convention the paper does not address.
- label: "Estimator τ̃"
  sketch: |
    This is a definition, `tauTilde`, with the indicators read as `1{S ∋ s}` and `1{S ∌ s}`. The
    lemma `tauTilde_eq` rewrites it as `τ_marg` plus the centred treated and control totals
    divided by `|𝕊| n̄`, which is the form the later proofs use.
- label: "Online Appendix 5, τ_marg = μ_t − μ_c"
  sketch: |
    For a realized `s`, adding `s` to the assignment changes nothing, so the marginal effect is
    `Yᵢ(S) − Yᵢ(S ∖ {s})`. The numerator of `τ_marg` is then the difference of the numerators of
    `μ_t` and `μ_c` by linearity of expectation (`tauMarg_eq_muT_sub_muC`). No assumption on the
    design is used.
- label: "Theorem 1(i)"
  sketch: |
    The Lean adds a lower bound `n̄ ≥ n_min > 0`. An exact identity (`tauHat_sub_tauTilde`) writes
    `τ̂ − τ̃` as each centred ratio times one minus its realized weight over its expected weight. The
    ratios are bounded by `2B` (`abs_tauHat_sub_tauTilde_le`), and under independent assignment the
    variance of each normalized weight is of order `1/|𝕊|` (`var_treatedWeight_le`,
    `var_controlWeight_le`), so Chebyshev gives convergence in probability. The paper instead uses a
    mean value expansion and asymptotic normality of the four factors, which itself needs the bound.
    Without it, take one individual per location, no effect, outcomes `±1`, and `π = 2/K`: with one
    location realized the gap is at least `1/4` (`gap_singleLoc`), and that has probability at least
    `2(1 − 2/K)^K → 2e⁻²`.
- label: "Theorem 1(ii)"
  sketch: |
    Under additive separability each marginal effect of a realized location equals its
    single-location effect, so `τ_marg = τ(d)` for any design (`tauMarg_eq_tauATT`). Combining
    this with Theorem 1(iii), `E_tauTilde_eq_tauMarg`, gives `E τ̃ = τ(d)` under independent
    assignment.
- label: "Theorem 1(iii)"
  sketch: |
    Write `τ̃` as `τ_marg` plus centred treated and control totals. Under independent assignment,
    removing location `s` from a treated assignment has the same law as leaving `s` untreated
    (`bernoulli_remove_swap`), so the odds-weighted control total has the expectation of the
    total with each realized location removed (`E_controlSum`). Both weights have expectation
    `∑_s π_s ∑ᵢ wᵢ(s)`, so the centred terms have mean zero.
- label: "Theorem 1(iv)"
  sketch: |
    For a properly specified exposure mapping, `τ̃` is a constant plus a linear combination of the
    indicators of exposure and location status (`tauTilde_eq_quad`), so its variance is a double
    sum of covariances. `quad_split` separates compatible from incompatible exposure pairs, drops
    the joint probability on the latter, and applies the two binomial identities; `VA_add`,
    `VX_eq`, `VAA_add`, and `VCT_eq` match the pieces to the paper's terms, with `Ṽ_aa` read as a
    one-arm sum. Assumption 3(a) supplies the exposure mapping
    (`eq_restrictNear_of_noEffectBeyond`), and independence of the assignments is not used.
- label: "Remark after Theorem 1"
  sketch: |
    With nonnegative weights every summand of `Ṽ_aa` and `Ṽ_ct` is a product of probabilities,
    odds, weights, and a square (`VAA_nonneg`, `VCT_nonneg`). Dropping the three subtracted terms
    from the identity of Theorem 1(iv) therefore gives an upper bound on `Var τ̃`
    (`var_tauTilde_le`). It is a bound between population quantities, not a statement about an
    estimator.
- label: "Theorem 1(v)"
  sketch: |
    Proved under Assumption 3(a) with `|𝕀| ≤ ρ|𝕊|`, `n̄ ≥ n_min > 0`, `√|𝕊| σ ≥ σ_min > 0`, and a
    dependency degree `mₙ` with `mₙ⁴/|𝕊| → 0`. `τ̃ − τ_marg` is an average over individuals of bounded
    terms (`tauTilde_eq_sum`, `abs_zTerm_le`), each reading only the locations that carry weight or lie
    within `d₀` (`zTerm_local`), so terms with disjoint read sets are independent (`spatialDepGraph`).
    The growing-degree dependency-graph CLT (`design_cdf_clt_of_depGraph_growing`) then applies, in
    place of the paper's use of Jenish and Prucha's mixing CLT. The bound on `n̄` is needed: in the
    example of Theorem 1(i) no location is realized with probability tending to `e⁻²`, and then
    `τ̃ = τ_marg`, so the CDF would have to jump at 0, while `Φ` is continuous.
- label: "Assumption 4"
  sketch: |
    As printed `s'` may equal `s`, so removing any realized location leaves every outcome
    unchanged. Removing all locations one at a time (`eq_clearSet_of_forall_remove`) gives
    `Yᵢ(S) = Yᵢ(∅)` (`onlyNearestPrinted_const`), hence `τ(d) = 0`
    (`tauATT_eq_zero_of_printed`). The repair, `OnlyNearest`,
    requires `s' ≠ s`.
- label: "Theorem 2"
  sketch: |
    Assumption 4 with `s' ≠ s` lets every location at least as far as the nearest realized one be
    removed, so on `Nᵢ(s)` the outcome is `Yᵢ({s})` (`eq_single_of_isNearest`). Assumption 3(a)
    gives `Yᵢ(∅)` on `Nᵢ(0)` (`eq_noLoc_of_noneNear`). Both events have positive probability when
    `0 < π_s < 1`, so the conditional means identify each effect. A second result
    (`tauATT_identified_full_support`) conditions on the exact assignments `{s}` and `∅` and
    needs neither assumption.
- label: "Online Appendix 6, event Nᵢ(0)"
  sketch: |
    Take one location at distance exactly `d₀ = 1` from one individual, with effect 1 and `π = 1/2`. No
    location lies strictly within `d₀`, so the printed event always occurs and the conditional mean of
    the outcome is `1/2`, not `Yᵢ(∅) = 0` (`noneNearStrict_counterexample`). With `d(s, rᵢ) ≤ d₀` in the
    event, Assumption 3(a) lets every realized location be removed
    (`eq_restrictNear_of_noEffectBeyond`), so `Yᵢ = Yᵢ(∅)` (`eq_noLoc_of_noneNear`).
- label: "Online Appendix 6, conditional probabilities"
  sketch: |
    Each event's indicator is a product of one-location factors, so independence turns its probability
    into a product (`bernoulli_E_prod`): `π_s ∏ (1 − π_{s'})` over strictly nearer `s'` for `Nᵢ(s)`
    (`Pr_isNearest_eq`), and `∏ (1 − π_{s'})` over `d(s', rᵢ) ≤ d₀` for `Nᵢ(0)` (`Pr_noneNear_eq`).
    Dividing the first by `π_s` gives `Pr(Nᵢ(s) = 1 ∣ S ∋ s)`. For `Pr(Nᵢ(0) = 1 ∣ S ∌ s)`, the slice
    identity `bernoulli_E_ite` replaces the condition by setting `s` to unrealized, which is the
    unconditional event with `s` moved out of range, so `s` drops out of the product.
- label: "Definition of π̂"
  sketch: |
    With `1{S ∋ s}` inside the sum over `s'`, the summand does not depend on `s'`, so the sum is
    `n_{Z_s} 1{S ∋ s}` and the estimator is the treatment indicator (`typeMeanPrinted_eq`). The
    intended estimator is `typeMean`, with `1{S ∋ s'}`.
- label: "Theorem 4"
  sketch: |
    With probabilities constant within types, the type mean is unbiased and
    `E(π̂_s − π_s)² = π_s(1 − π_s)/n_{Z_s}` (`E_typeMean`, `E_sq_typeMean`). Summing over the candidate
    set, each type present there contributes at most `1/4` (`sum_inv_typeCount_le`,
    `E_sum_sq_typeMean_le_on`), and Markov's inequality gives the rate when the number of types is
    `o(√|𝕊|)`. For the second conclusion, an assignment that realizes any location of a type with
    `π = 0` has probability zero, so `π̂_s = 0` with probability one (`Pr_typeMean_eq_zero`). As a remark,
    all locations of a type are realized with positive probability, and then `π̂_s = 1`
    (`typeMean_eq_one`), so `π̂` must be clipped to satisfy Assumption 6(iii)
    (`not_propBound_typeMean`).
```
