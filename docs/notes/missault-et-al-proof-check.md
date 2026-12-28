# Proof check: Missault, Masoero, Delbé, Richardson & Imbens, "Robust and efficient multiple-unit switchback experimentation" (arXiv:2506.12654v1)

Lean: `ExperimentLib/Papers/MissaultEtAl/` (namespace `MissaultEtAl`): `Model.lean`,
`Designs.lean`, `CoinSampler.lean`, `Counterexamples.lean`, `Variance.lean`,
`StandardError.lean`, `Breakpoints.lean`, and the index `Paper.lean`. Python mirror:
`tests/test_exact_missault_et_al.py` (30 exact-arithmetic tests). Linear: JRN-643, JRN-714.

Read from: LaTeX source. The outline and the 2026-12-24 review read the arXiv v1 source
(`~/data/experiment-lib/papers/2506.12654/eprint/`); how the original check read the paper is
unrecorded.

## Summary

Theorem 1's unbiasedness claim holds for any design with marginals in `(0, 1)`. Theorem 2's holds
once both window probabilities are nonzero. Lemmas 2 and 4 hold, and the sampler built from
Lemmas 2 and 3 delivers regular and balanced assignments, as the paper says. The errors, most
serious first (Lean proves each counterexample and repair unless the item says otherwise):

1. **`σ̂` is not a consistent estimator of the standard error (major, finding 1).** Theorems 1
   and 2 claim it for any randomization design. Under the paper's own switchback design, where all
   units share the time assignment, identical units give `σ̂ = 0` on every draw while the
   standard error is `1/2`, for every `N ≥ 2`. What holds is weaker: with independently assigned
   units `σ̂²` is conservative in expectation. A reader who uses `σ̂` in a z-test, as §6 does, can
   get a standard error of zero.
2. **Lemma 1's program picks the wrong breakpoints (moderate, finding 2).** With `S = 6`, `m = 2`,
   and one breakpoint after the first, the program's only solution is `{1, 4}`, with worst-case
   variance `72B²/(16N)`. The breakpoints `{1, 2}` have `68B²/(16N)`. The program comes from
   Bojinov, Simchi-Levi, and Zhao, who leave the number of breakpoints free.
3. **Theorem 2 needs positive window probabilities (moderate, finding 3).** Marginals in `(0, 1)`
   are not enough. Under the alternating design every marginal is `1/2` and the estimator divides by
   zero. The paper states this condition nowhere.
4. **Definition 4 does not exclude cyclical patterns (moderate, finding 4).** The remark after it
   says that it does, and that `τ̂_ℓ` from any regular design is unbiased. The same alternating
   design refutes both.
5. **"The variance ... is conservative" (§5) fails under the paper's recommended sampler
   (moderate, finding 5).** With `N = 2`, `S = 4`, and `pS = 2`, `E[σ̂²] = 1/48` and
   `Var(τ̂) = 1/24`.
6. **Lemma 3 omits `p = 1/2` and the row condition (minor, finding 6).** Its proof uses both.
7. **Definition 6 can be empty (minor, finding 7).** No regular balanced design exists for the
   breakpoints of the paper's own §4.2.3 example, although the text offers the design "for an
   arbitrary choice of `K`".
8. Nits and remarks on Lemmas 1, 2, and 4, the sampler, Assumption 4, Appendix A, and the
   application (findings 8 to 11).

An earlier version of this note graded three things as errors that are not. The lag condition
`ℓ ≥ m` in Theorem 2 is supplied by §3.3 and by the proof. The sampler of Lemmas 2 and 3 does
sample from a regular balanced design under Definitions 4 and 6 as printed. Lemma 4's formula is
right for every row under its premise.

## Paper outline

Statements are verbatim from the LaTeX source (comment lines dropped, macros unexpanded).

```yaml
estimand: "tau, the average of Y^T - Y^C over all unit-steps, and tau_l, the same average over steps s > l"
settings:
  design-based:
    random: "the assignment matrix W in {0,1}^{N x S}"
    fixed: "the potential outcomes Y_{n,s}(W)"
    law: "any design (Theorems 1 and 2); regular, balanced, or regular balanced designs (section 4)"
    results: ["§3.1 potential outcomes", "Assumptions 1–3", "Assumption 4", "§3.3 estimands and estimators", "Theorem 1", "Theorem 2", "Theorems 1–2 variance estimator", "§3.3 lag zero", "§5 conservative variance estimator", "Definition 4", "Coin sampler after Definition 4", "Remark after Definition 4", "Assumption 5", "Lemma 1", "Definition 5", "§4.2.3 example", "Remark after Definition 5", "Definition 6", "§4.2.3 conditioned coins", "§4.2.3 sampler", "Lemma 2", "Proof of Lemma 2", "Lemma 3", "Lemma 4", "Display after Lemma 4", "Proof of Lemma 1", "Appendix A", "§5–6 simulations and application"]
results:
  - label: "§3.1 potential outcomes"
    kind: "definition"
    source: "own"
    statement: |2-
      We assume that there exists a ``potential outcome'' $Y_{\unitidx, \stepidx}(W)$, which is the value of a given metric of interest (e.g., clicks) for \ASIN{} $\unitidx$ at time $\stepidx$ when the randomization $W$ is applied.


      Additionally, we let $\ync$ and $\ynt$ denote the potential outcome of \ASIN{} $n$ at timestep $\stepidx$  observed if all \ASINs{} were respectively never treated at any timestep, and always treated across all timesteps:
      \[
          \ync=Y_{\unitidx, \stepidx}
              \left(
              \mathbf{0}^{\unittotal \times \steptotal}
              \right)
              \quad
                  \text{and}
              \quad
          \ynt=Y_{\unitidx, \stepidx}
          \left(
              \mathbf{1}^{\unittotal \times \steptotal}
          \right),
      \]
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumptions 1–3"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}[No cross-\ASIN{} spillovers]\label{as:sutva}
          The potential outcome for one \ASIN{} is a function of its own treatment assignments. Formally, for any $\unitidx \in [\unittotal]$ and $\stepidx \in [\steptotal]$, and any arbitrary sub-matrix assignments $W'_{1:\unitidx-1,\bullet}, W'''_{1:n-1,\bullet} \in \{0, 1\}^{\unitidx-1 \times \steptotal}$, $W''_{\unitidx+1:\unittotal,\bullet},W''''_{\unitidx+1:\unittotal,\bullet} \in \{0, 1\}^{\unittotal-
          \unitidx \times \steptotal}$, it holds:
          \begin{equation} \label{eq:SUTVA}
              Y_{\unitidx, \stepidx}
              \left(
                  \begin{bmatrix}
                      W'_{1:\unitidx-1,\bullet} \\
                      W_{\unitidx,\bullet} \\
                      W''_{\unitidx+1:\unittotal,\bullet}
                      \end{bmatrix}
                  \right)
                  =
              Y_{\unitidx, \stepidx}
              \left(
                  \begin{bmatrix}
                      W'''_{1:\unitidx-1,\bullet} \\
                      W_{\unitidx,\bullet} \\
                      W''''_{\unitidx+1:\unittotal,\bullet}
                  \end{bmatrix}
              \right)
              =
              Y_{\unitidx, \stepidx}
              \left(
                  W_{\unitidx,\bullet}
              \right).
          \end{equation}
      \end{assumption}
      \begin{assumption}[Non-anticipating Potential Outcomes] \label{as:potential}
      Let \cref{as:sutva} hold.
      Additionally, for any $\unitidx \in [\unittotal]$, $\stepidx \in [\steptotal]$, and  $W_{\bullet,1:\stepidx} \in \{0, 1\}^{\unittotal \times \stepidx}$,  $W'_{\bullet, \stepidx+1:\steptotal},W''_{\bullet, \stepidx+1:\steptotal} \in \{0, 1\}^{\unittotal \times \steptotal - \stepidx}$, it holds
          \[
              Y_{\unitidx, \stepidx}\left(W_{\unitidx,1:\stepidx}, W'_{\unitidx,\stepidx+1:\steptotal}\right)
              =
              Y_{\unitidx, \stepidx}\left(W_{\unitidx,1:\stepidx}, W''_{\unitidx,\stepidx+1:\steptotal}\right).
          \]
      \end{assumption}

      Under \cref{as:potential}, potential outcomes at a given timestep do not depend on \textit{future} assignments.

      \begin{assumption}[No Carryover Effects] \label{as:no_carryover}
      Let \cref{as:sutva} hold.
      For any $\unitidx \in [\unittotal]$, $\stepidx \in \{2, \ldots , \steptotal\}$, $W_{\bullet, \stepidx:\steptotal}\in\{0,1\}^{\unittotal \times \steptotal-\stepidx+1}$, and $W'_{\bullet,1:\stepidx-1},W''_{\bullet,1:\stepidx-1} \in \{0, 1\}^{\unittotal \times \stepidx-1}$,
      \[
          Y_{\unitidx, \stepidx}(W'_{\unitidx,1:\stepidx-1},
          W_{\unitidx, \stepidx:\steptotal})
          = Y_{\unitidx, \stepidx}(W''_{\unitidx,1: \stepidx-1}, W_{\unitidx, \stepidx:\steptotal}).
      \]
      \end{assumption}
    inherits: []
    depends_on: ["§3.1 potential outcomes"]
    readings:
      - choice: "Assumptions 2 and 3 are stated through Assumption 1."
        reading: "Y_{n,s} is a function of the row W_{n,•}; non-anticipation and no carryover then restrict it to W_{n,s}."
        evidence: "Each of Assumptions 2 and 3 opens with 'Let Assumption 1 hold'."
  - label: "Assumption 4"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}[$m$-Carryover Effects]\label{as:carryover} Let \cref{as:sutva} hold.  There exists a fixed and given $m \in \{1,2,\ldots,\steptotal-1\}$, such that for any $\unitidx \in [\unittotal]$, $\stepidx\in\{m+1, \dots , \steptotal\}, W_{\bullet, \stepidx-m:\steptotal}\in\{0,1\}^{\unittotal \times \steptotal-\stepidx+m+1}$, and for any $W'_{ \bullet,1:\stepidx-m+1},W''_{\bullet,1:\stepidx-m+1} \in \{0, 1\}^{\unittotal \times \stepidx-m+1}$, the following holds:
      $$
          Y_{\unitidx, \stepidx}(W'_{n,1:\stepidx-m-1}, W_{\unitidx, \stepidx-m:\steptotal})
          =
          Y_{\unitidx, \stepidx}(W''_{\unitidx,1:\stepidx-m-1}, W_{\unitidx,\stepidx-m:\steptotal})
      $$
      \end{assumption}
      Under \cref{as:carryover}, the outcome observed for unit $\unitidx$ at the $\stepidx$-th timestep, depends at most on $m$ previous assignments.
    inherits: []
    depends_on: ["Assumptions 1–3"]
    readings:
      - choice: "The quantified history blocks are written 1:s-m+1 but used as 1:s-m-1, and Assumption 2 is not restated."
        reading: "Y_{n,s} depends on W_{n,s-m:S} only; with Assumption 2, on W_{n,s-m:s}."
        evidence: "The display and the sentence after it ('depends at most on m previous assignments')."
  - label: "§3.3 estimands and estimators"
    kind: "definition"
    source: "own"
    statement: |2-

      Our estimand of interest is the average treatment effect \citep{imbens2010rubin}:
      \begin{equation}
      \label{eq:tau}
          \tau=\frac{1}{\unittotal\steptotal}\sum_{n=1}^{\unittotal}\sum_{\stepidx = 1}^{\steptotal} \left\{ \ynt - \ync \right\}.
      \end{equation}
      $\ynt$ and $\ync$ cannot both be observed: each pair $(\unitidx, \stepidx)$ is exposed to either treatment or control, not to both.
      In a randomized experiment, we expose (\ASIN{}-time) pairs to different treatments encoding their assignments via $W \in \{0,1\}^{\unittotal \times \steptotal}$.
      We then \emph{estimate} the effect of interest $\tau$ introduced in \Cref{eq:tau} from data with the ``Horvitz-Thompson'' estimator $\hat{\tau}(W)$ \citep{horvitz1952generalization}:
      \begin{align} \label{eq:hv_th}
      \begin{split}
          \hat{\tau}(W) =
              \frac{1}{\unittotal\steptotal}
                  \sum_{\unitidx = 1}^{\unittotal}
                  \sum_{\stepidx = 1}^{\steptotal}  &
                      \left\{ \frac{W_{\unitidx, \stepidx}}{P(W_{\unitidx, \stepidx}=1)}Y_{\unitidx, \stepidx}(W)  \right.\\
              & \left. - \frac{(1-W_{\unitidx, \stepidx})}{P(W_{\unitidx, \stepidx}=0)}Y_{\unitidx, \stepidx}(W) \right\}
      \end{split}
      \end{align}
      Here, $P(\cdot)$ denotes the probability of an assignment, which is typically known (and can be enforced) by the experimenter in the context of a randomized control trial (RCT, or A/B test).

      Carryover effects, where the outcome measured at a given timestep $\stepidx$ depends on the unit's previous treatment assignments, are a typical risk in switchback experiments.
      When these effects are present, the average treatment effect of \cref{eq:tau} itself is ill-defined. Consider how we would need information or assumptions about the pre-experiment period since observations at $\stepidx =1$ are impacted by pre-experiment assignments (at $\stepidx \leq 0$).
      To allow for a well-defined average treatment effect, without assumptions on the pre-experiment period,
      we consider an alternative estimand $\tau_\lag$, obtained by discarding a pre-defined number of ``burn-in'' $\lag \ge 0$ timesteps occurring at the beginning of the experiment.
      The intuition is that when a carryover effect is bounded by $\lag$ (i.e., an outcome measured at a timestep can only be impacted by at most by  $\lag$ previous timesteps), the new estimand will be well defined.
      We define the corresponding \textit{lag-$\lag$} average causal effect $\tau_\lag$ in \cref{eq:lag_p_tau}.
      This definition mirrors that of \citet{bojinov2023design} but is adapted to the multi-unit setting:
      \begin{equation} \label{eq:lag_p_tau}
      \tau_\lag =
          \frac{1}{\unittotal(\steptotal-\lag)}
          \sum_{\unitidx=1}^{\unittotal}
          \sum^{\steptotal}_{\stepidx = \lag+1}
              ( \ynt - \ync ).
      \end{equation}

      To estimate the \textit{lag-$\lag$} causal effect, we propose the following estimator:

      \begin{align}\label{eq:lag_p_hv_th}
      \begin{split}
          \hat{\tau}_\lag(W) & =
              \frac
                  {1}
                  {\unittotal(\steptotal-\lag)}
              \sum_{\unitidx=1}^{\unittotal}
              \sum_{\stepidx = \lag+1}^{\steptotal}
                  Y_{\unitidx, \stepidx}(W)
              \\
              &
              \left[
                  \frac
                      {1(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{1}^{\lag+1})}
                      {P(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{1}^{\lag+1})}
                  -
                    \frac
                      {1(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{0}^{\lag+1})}
                      {P(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{0}^{\lag+1})}
              \right].
      \end{split}
      \end{align}


      We conclude this section by formally characterizing assumptions under which $\hat{\tau}$ is an unbiased estimator of ${\tau}$ and $\hat{\tau}_\lag$ is an unbiased estimator of ${\tau}_\lag$, and provide corresponding variance estimators.
    inherits: []
    depends_on: ["§3.1 potential outcomes"]
    readings:
      - choice: "The window probabilities in the lagged estimator are divisors, and no positivity of them is stated."
        reading: "The estimator is defined only when both window probabilities are nonzero for every n and s > l."
        evidence: "The expression divides by them; Theorems 1 and 2 state positivity of the one-step marginals only."
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}[Unbiasedness and variance estimation of $\hat{\tau}$ for $\tau$ under Assumptions \ref{as:sutva}, \ref{as:potential} and \ref{as:no_carryover}] \label{thm:unbiased}
          Consider a randomized experiment with two treatments, $\unittotal$ \ASINs{} and $\steptotal$ timesteps.
          For any randomization design over both \ASINs{} and timesteps and such that $P(W_{\unitidx, \stepidx}~=~1)~ \in~ (0,1)$ for all $n$ and $\stepidx$, \cref{eq:hv_th} provides an unbiased estimate of \cref{eq:tau} when \cref{as:sutva}, \ref{as:potential} and \ref{as:no_carryover} hold.
          Moreover, defining the individual treatment effect ($\widehat{\mathrm{ITE}}_\unitidx$) as
          $$
          \widehat{\mathrm{ITE}}_\unitidx(W) =
          \frac{1}{\steptotal}
          \sum_{\stepidx = 1}^{\steptotal}
          \left[
              \frac
                  {W_{\unitidx, \stepidx}}
                  {P(W_{\unitidx, \stepidx}=1)}
              Y_{\unitidx, \stepidx}(W) -
              \frac
                  {(1-W_{\unitidx, \stepidx})}
                  {P(W_{\unitidx, \stepidx}=0)}
              Y_{\unitidx, \stepidx}(W)
          \right],
          $$
          a consistent estimator of the standard error of $\hat{\tau}$ is given by:
          $$
          \hat{\sigma}(W)
          :=
          \sqrt{
          \frac
              {1}
              {\unittotal(\unittotal-1)}
          \sum_{\unitidx=1}^{\unittotal}
              \left\{
                  \widehat{\mathrm{ITE}}_\unitidx(W) - \hat{\tau}(W)
              \right\}^2
          }.
          $$
      \end{theorem}
    inherits: ["Assumptions 1–3"]
    depends_on: ["§3.3 estimands and estimators"]
    readings: []
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{theorem}[Unbiasedness and variance estimation of $\hat{\tau}_\lag$ for $\tau_\lag$ under Assumptions \ref{as:sutva}, \ref{as:potential} and \ref{as:carryover}] \label{thm:unbiased_lagp}
          Consider a randomized experiment with two treatments, $\unittotal$ \ASINs{} and $\steptotal$ timesteps.
          Under any randomization design over both \ASINs{} and timesteps and such that $P(W_{\unitidx, \stepidx}=1) \in (0,1)$ for all $n$ and $\stepidx$, \cref{eq:lag_p_hv_th} is an unbiased estimate of \cref{eq:lag_p_tau} when \cref{as:sutva}, \ref{as:potential} and \ref{as:carryover} hold.
          Moreover, defining the $\lag$-lagged individual treatment effect ($\widehat{\mathrm{ITE}}_\unitidx^{(\lag)}$) as
          $$
          \widehat{\mathrm{ITE}}^{(\lag)}_\unitidx(W) =
              \frac
                  {1}
                  {(\steptotal-\lag)}
                  \sum_{\stepidx = \lag+1}^{\steptotal}
                  Y_{\unitidx, \stepidx}(W)
                  \left[
                  \frac
                      {1(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{1}^{\lag+1})}
                      {P(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{1}^{\lag+1})}
                  -
                \frac
                      {1(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{0}^{\lag+1})}
                      {P(W_{\unitidx,\stepidx-\lag:\stepidx}=\mathbf{0}^{\lag+1})}
              \right],
          $$
          then, a consistent estimator of the standard error of $\hat{\tau}_\lag$ is given by:
          $$
          \hat{\sigma}_{\lag}(W)
          :=
          \sqrt{\frac
              {1}
              {\unittotal(\unittotal-1)}
          \sum_{\unitidx=1}^{\unittotal}
              \left\{
                  \widehat{\text{ITE}}^{(\lag)}_\unitidx(W) - \hat{\tau}_\lag(W) .
              \right\}^2
          }.
          $$
      \end{theorem}
    inherits: ["Assumptions 1–3", "Assumption 4"]
    depends_on: ["§3.3 estimands and estimators"]
    readings:
      - choice: "The statement does not relate the lag l to the carryover order m."
        reading: "l >= m (the proof takes l = m = p)."
        evidence: "§3.3 ('when a carryover effect is bounded by l'); the proof in Appendix B writes p for both the lag and the order; §6 sets l = 1 for carryover limited to one day."
      - choice: "Positivity is assumed for one-step marginals in (0,1) only, for 'any randomization design'."
        reading: "The printed hypothesis is kept; window positivity is a separate missing hypothesis, not a reading of the theorem."
        evidence: "No passage states window positivity. The block-coin sampler after Definition 4 implies it for that sampler only, and Lemma 4 gives it for j < pS under its own design."
  - label: "Theorems 1–2 variance estimator"
    kind: "result"
    source: "own"
    statement: |2-
          a consistent estimator of the standard error of $\hat{\tau}$ is given by:
          $$
          \hat{\sigma}(W)
          :=
          \sqrt{
          \frac
              {1}
              {\unittotal(\unittotal-1)}
          \sum_{\unitidx=1}^{\unittotal}
              \left\{
                  \widehat{\mathrm{ITE}}_\unitidx(W) - \hat{\tau}(W)
              \right\}^2
          }.
          $$
          then, a consistent estimator of the standard error of $\hat{\tau}_\lag$ is given by:
          $$
          \hat{\sigma}_{\lag}(W)
          :=
          \sqrt{\frac
              {1}
              {\unittotal(\unittotal-1)}
          \sum_{\unitidx=1}^{\unittotal}
              \left\{
                  \widehat{\text{ITE}}^{(\lag)}_\unitidx(W) - \hat{\tau}_\lag(W) .
              \right\}^2
          }.
          $$
    inherits: ["Theorem 1", "Theorem 2"]
    depends_on: []
    readings:
      - choice: "'Consistent' is used with no asymptotic regime."
        reading: "The error of the estimator, sigma-hat minus the standard error, tends to zero in probability as N grows, for any design the theorem allows."
        evidence: "'Under any randomization design over both units and timesteps'; the counterexample has the same error 1/2 for every N >= 2 and S fixed, so it does not depend on how the regime is filled in."
  - label: "§3.3 lag zero"
    kind: "result"
    source: "own"
    statement: |2-

      Carryover effects, where the outcome measured at a given timestep $\stepidx$ depends on the unit's previous treatment assignments, are a typical risk in switchback experiments.
      When these effects are present, the average treatment effect of \cref{eq:tau} itself is ill-defined. Consider how we would need information or assumptions about the pre-experiment period since observations at $\stepidx =1$ are impacted by pre-experiment assignments (at $\stepidx \leq 0$).
      To allow for a well-defined average treatment effect, without assumptions on the pre-experiment period,
      we consider an alternative estimand $\tau_\lag$, obtained by discarding a pre-defined number of ``burn-in'' $\lag \ge 0$ timesteps occurring at the beginning of the experiment.
      The intuition is that when a carryover effect is bounded by $\lag$ (i.e., an outcome measured at a timestep can only be impacted by at most by  $\lag$ previous timesteps), the new estimand will be well defined.
      We define the corresponding \textit{lag-$\lag$} average causal effect $\tau_\lag$ in \cref{eq:lag_p_tau}.
    inherits: []
    depends_on: ["§3.3 estimands and estimators"]
    readings:
      - choice: "The paper states no identity at l = 0; the quoted text only allows l >= 0."
        reading: "At l = 0 the lagged estimator equals the plain one."
        evidence: "Substituting l = 0 in the lagged estimator gives the plain estimator; this is implicit, not claimed."
  - label: "§5 conservative variance estimator"
    kind: "result"
    source: "own"
    statement: |2-
          \item false positive rate (FPR); when $\sum_j\delta^{(j)} = 0$, to show that our variance estimators of \cref{thm:unbiased,thm:unbiased_lagp} is conservative
      We see that for all designs, the FPR does not exceed 0.05. Since our type-one error rate in the test was set at $\alpha=0.05$, these results highlight that the variance calculated per \cref{thm:unbiased} or \cref{thm:unbiased_lagp} is conservative.
    inherits: []
    depends_on: ["Theorems 1–2 variance estimator"]
    readings:
      - choice: "The sentence may be about the simulated data only or about the estimators in general."
        reading: "General: the variance estimators of Theorems 1 and 2 are conservative."
        evidence: "'the variance calculated per Theorem 1 or Theorem 2 is conservative' names the estimators, but it is inferred from false positive rates, so the narrower reading is open."
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{definition}[Regular switchback design]\label{def:regular}
          Given any selection of $K<\steptotal$ breakpoints $\mathbb{K} ~=~ \{1:=\stepidx_0<\stepidx_1<...<\stepidx_K \le \steptotal \} \subseteq [\steptotal]$, 	and any collection $\mathbb{Q} ~=~ [q_0,q_1,...,q_K]^\top \in (0,1)^{K+1}$ of weights in $(0,1)$, a $(\mathbb{K}, \mathbb{Q})$-regular switchback design is a probability distribution $\mathbf{P}$ on the space of matrix assignments $\{0,1\}^{\unittotal \times \steptotal}$ such that for $\stepidx \in [\stepidx_k, \stepidx_{k+1})$ a supported assignment $W$ satisfies
          \begin{equation}
              \mathbf{P}(W_{\unitidx, \stepidx} = 1) = q_k
          \quad
          \text{and}
          \quad
              W_{\unitidx, \stepidx}  = W_{\unitidx, \stepidx_k}.
              \label{eq:regular_assignment}
          \end{equation}
      \end{definition}
    inherits: []
    depends_on: []
    readings:
      - choice: "The definition fixes only one-step marginals and constancy within blocks; the text after it samples independent coins."
        reading: "Literal: any law with those marginals and constancy. Intended for the proof of Lemma 1: independent Bernoulli(q_k) coins across blocks and units."
        evidence: "Lemmas 2 and 3 need the literal reading (permutation rows are not independent across steps, complement rows are not independent across units); the proof of Lemma 1 needs the coin reading, under which the remark on cyclical patterns would also be true. The paper does not settle one reading."
      - choice: "K counts the breakpoints after the first."
        reading: "The set of breakpoints has K+1 elements, 1 = s_0 < ... < s_K, and s_{K+1} = S+1."
        evidence: "The display lists s_0 to s_K and Q has K+1 entries."
  - label: "Coin sampler after Definition 4"
    kind: "result"
    source: "own"
    statement: |2-
      Despite its seemingly convoluted definition, sampling valid matrix assignments from a regular switchback design is trivial: for each unit $\unitidx$ we flip $K+1$ independent biased coins (with $q_k > 0$ and $q_k<1$), $W_{\unitidx, \stepidx_k} ~\sim~ \mathrm{Bernoulli} (q_k)$, $k=0,\ldots,K$.
      Each treatment assignment is defined by the outcome of the corresponding coin via \cref{eq:regular_assignment}.
    inherits: []
    depends_on: ["Definition 4"]
    readings:
      - choice: "The text gives a sampler and does not state window positivity."
        reading: "The claim is that the coin sampler draws from a regular design. Window positivity is a derived consequence."
        evidence: "q_k in (0,1) and independence give positivity; the text itself claims only regularity."
  - label: "Remark after Definition 4"
    kind: "result"
    source: "own"
    statement: |2-
      By construction, the treatment assignment of a unit does not change between two breakpoints of $\mathbb{K}$. I.e., if two timesteps $\stepidx < \stepidx'$ satisfy $(\stepidx, \stepidx')\subset [\stepidx_{k}, \stepidx_{j})$ for some $k, j$, then $W_{\unitidx, \stepidx} = W_{\unitidx, \stepidx'}$.
      If $W \in \{0,1\}$ is sampled via the procedure above, every unit $\unitidx$ (i.e., a row in the assignment matrix $W$) is \textit{regular} in the sense of \citet{bojinov2023design}.
      Our definition also excludes any ``degenerate'' design where $W_{\unitidx, \stepidx}$ is guaranteed to have a pre-determined allocation (since that would imply $P(W_{\unitidx, \stepidx} = 1) \in \{0,1\}$), or where cyclical exposure patterns are enforced.
      Under the assumptions of \cref{thm:unbiased_lagp}, the  estimator $\hat{\tau}_\lag$ defined in \cref{eq:lag_p_hv_th} obtained from a regular switchback design is unbiased for the causal lag-$\lag$ estimand $\tau_\lag$ of \cref{eq:lag_p_tau}.
    inherits: ["Theorem 2"]
    depends_on: ["Definition 4"]
    readings:
      - choice: "'Our definition' may mean Definition 4 or the coin sampler."
        reading: "Definition 4 as displayed."
        evidence: "The sentence says 'Our definition also excludes'; under the coin sampler the exclusion is true."
  - label: "Assumption 5"
    kind: "assumption"
    source: "own"
    statement: |2-
      \begin{assumption}[Bounded potential outcome] \label{as:bounded}
          The potential outcomes $Y_{n,s}(W)$ are bounded for any choice of $\unitidx$, $\stepidx$ and $W$, i.e., $\exists B > 0$ such that $\forall \;\stepidx \in [\steptotal], \forall \; \unitidx \in [\unittotal], \forall \; W \in \{0,1\}^ {\unittotal \times \steptotal}, \; |Y_{\unitidx, \stepidx}(W)| \leq B$.
      \end{assumption}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |2-
          Fix a number of breakpoints $K \in \mathbb{N}$.
          Under assumptions \ref{as:sutva}, \ref{as:potential}, \ref{as:carryover} and \ref{as:bounded}, for a given carryover effect order $m$ as defined in \cref{as:carryover}, the minimax optimal choices of $\mathbb{K}^\star \in [S]^K$ and $\mathbb{Q}^\star \in [0,1]^K$ minimizing the variance of the estimator $\hat{\tau}_\lag$ in \cref{eq:lag_p_hv_th} under adversarial selection of the potential outcomes for an experiment over $\steptotal$ timesteps are respectively the solution to
          $$
              \mathbb{K}^\star=
              \min_{\mathbb{K} \subset[\steptotal]^K}
              \left\{
                  4\sum_{k=0}^K (s_{k+1}-s_k)^2
                  + 8m(s_K-s_1) + 4m^2K - 4m^2
                  + 4\sum_{k=1}^{K-1}[(m-s_{k+1}+s_k)^+]^2
              \right\},
          $$
          and $\mathbb{Q}^\star = \left[\frac{1}{2},\frac{1}{2}, \dots,\frac{1}{2}\right]^\top$, where $(a)^+:= \max\{0, a\}$.
    inherits: ["Assumptions 1–3", "Assumption 4", "Assumption 5"]
    depends_on: ["Definition 4", "§3.3 estimands and estimators"]
    readings:
      - choice: "The lag l of the estimator is not tied to m, and Q* is written with K entries."
        reading: "l = m and Q* has K+1 entries."
        evidence: "The proof applies Bojinov et al. with p for both; Q has K+1 entries in Definition 4."
      - choice: "The cited theorem minimizes over all sets of breakpoints; the lemma fixes their number K."
        reading: "K is fixed, as printed."
        evidence: "'Fix a number of breakpoints K'; the display minimizes over s_1, ..., s_K for that K."
  - label: "Definition 5"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{definition}[Balanced Switchback Designs]\label{def:balanced}
      Given $\unittotal$, $\steptotal$, and a fixed probability of treatment $p \in (0,1)$ such that $pN, pS \in \mathbb{N}$, the uniform probability over the following space of assignment matrices is  a $p$-balanced switchback design:
      $$
          \mathfrak{W}^{\mathrm{BSD}}_p :=
          \left\{
                  W \in \{0,1\}^{\unittotal \times \steptotal}:
          \forall n \in [N], \sum_{\stepidx=1}^\steptotal W_{\unitidx, \stepidx} = p\steptotal
          \;
          ,
          \forall\stepidx \in [S] \sum_{\unitidx=1}^\unittotal W_{\unitidx, \stepidx} = p\unittotal
         \right\}.
      $$
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "§4.2.3 example"
    kind: "result"
    source: "own"
    statement: |2-
      It is important to note that not every regular assignment matrix is balanced.
      Consider, for example, an experiment with $\steptotal=10$ total timesteps, $\mathbb{K} = \{1,2,3\}$, and $\mathbb{Q} = [\frac{1}{2},\frac{1}{2},\frac{1}{2},\frac{1}{2}]^\top$.
      This design satisfies \cref{eq:regular_assignment}, but it is not balanced.
      Indeed, the treatment assignment defined at $s=3$ determines whether an \ASIN{} $\unitidx$ will be in treatment or control for the subsequent $7$ timesteps, and so it is not the case that a unit will be exposed to treatment and control the same number of timesteps.
    inherits: []
    depends_on: ["Definition 4", "Definition 5"]
    readings:
      - choice: "Q has four entries for three breakpoints; 'not balanced' may mean some draw or every draw."
        reading: "q_k = 1/2 on three blocks; the paper claims only that the design is not balanced."
        evidence: "The paragraph opens with 'not every regular assignment matrix is balanced'."
  - label: "Remark after Definition 5"
    kind: "result"
    source: "own"
    statement: |2-
      Conversely, we do note that balanced designs are automatically regular with $\mathbb{K} = [\steptotal]$ and $\mathbb{Q} = [p, \ldots, p] \in (0,1)^{K+1}$, but that this limits the experimenter in their choice of randomization points: balancedness as defined by \citet{masoero2023efficient} implies randomization happens at every timestep $\stepidx=1,\dots,\steptotal$, with a constant treatment assignment probability equal to $p$.
    inherits: []
    depends_on: ["Definition 4", "Definition 5"]
    readings: []
  - label: "Definition 6"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{definition}[Regular balanced switchback designs (RBSDs)]
          Given $\unittotal$ and $\steptotal$, let $p ~\in~ (0,1)$ be such that $p \unittotal, p \steptotal \in \mathbb{N}$. Let $\mathbb{K} =\{1=: \stepidx_0 < \stepidx_1 < \dots < \stepidx_K \le \steptotal \}$ be a collection of breakpoints and $\mathbb{Q} = [ p, p, \ldots, p ]^\top \in (0,1)^{K+1}$ a collection of weights.
          A regular balanced switchback design is a probability distribution over assignment matrices corresponding to the following sampling mechanism:
           (i) first sample from a $(\mathbb{K}, \mathbb{Q})$-regular design and (ii) retain the sample only if it is $p$-balanced, i.e.\ if it is an assignment in $ \mathfrak{W}^{\mathrm{BSD}}_p$ as per \cref{def:balanced}.
      \end{definition}
    inherits: []
    depends_on: ["Definition 4", "Definition 5"]
    readings:
      - choice: "'A regular design' is any member of the class of Definition 4 or the coin sampler."
        reading: "Any member of the class of Definition 4 as printed."
        evidence: "Under the literal reading the Lemma 3 sampler is itself regular and balanced, so it is an RBSD; under the coin reading the RBSD law is uniform on the balanced set when K = [S]."
  - label: "§4.2.3 conditioned coins"
    kind: "definition"
    source: "own"
    statement: |2-
      \begin{definition}[Regular balanced switchback designs (RBSDs)]
          Given $\unittotal$ and $\steptotal$, let $p ~\in~ (0,1)$ be such that $p \unittotal, p \steptotal \in \mathbb{N}$. Let $\mathbb{K} =\{1=: \stepidx_0 < \stepidx_1 < \dots < \stepidx_K \le \steptotal \}$ be a collection of breakpoints and $\mathbb{Q} = [ p, p, \ldots, p ]^\top \in (0,1)^{K+1}$ a collection of weights.
          A regular balanced switchback design is a probability distribution over assignment matrices corresponding to the following sampling mechanism:
           (i) first sample from a $(\mathbb{K}, \mathbb{Q})$-regular design and (ii) retain the sample only if it is $p$-balanced, i.e.\ if it is an assignment in $ \mathfrak{W}^{\mathrm{BSD}}_p$ as per \cref{def:balanced}.
      \end{definition}
    inherits: []
    depends_on: ["Definition 6"]
    readings:
      - choice: "The paper states no claim about the law of coins conditioned on balance."
        reading: "The Lean note's label covers a derived fact about Definition 6 under the coin reading."
        evidence: "No sentence in the source says the conditioned law is uniform or counts balanced matrices."
  - label: "§4.2.3 sampler"
    kind: "result"
    source: "own"
    statement: |2-
      Sampling a regular balanced switchback design is not trivial.
      We provide in lemmas \ref{lemma:permutation} and \ref{lemma:complement} a way to efficiently sample from a RBSD  --- i.e., a practical algorithm to obtain a regular and balanced assignment $W$ for specific choices of $\mathbb{K}$ and $\mathbb{Q}$.
    inherits: []
    depends_on: ["Definition 6", "Lemma 2", "Lemma 3"]
    readings:
      - choice: "'Sample from a RBSD' may mean draw from the conditioned coin law or obtain a draw from some RBSD."
        reading: "The second: a draw that is regular and balanced, from a law that meets Definition 6."
        evidence: "The sentence continues 'i.e., a practical algorithm to obtain a regular and balanced assignment W for specific choices of K and Q'."
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}\label{lemma:permutation}
          Let $p \in (0,1)$ be chosen such that $p \steptotal$ is integer valued, and let $\mathbf{x} \in \{0,1\}^\steptotal$ with $\|\mathbf{x}\|_1 = p \steptotal$.
          The experimental design that samples matrix assignments $W \in \{0,1\}^{\unittotal \times \steptotal}$ by stacking vertically $\unittotal$ random permutations of the vector $\mathbf{x}$ is a \textit{regular} switchback design with $\mathbb{K}=\{1,2,..., \steptotal\}$ and $\mathbb{Q}= \{p, p ,.., p\}$
          whenever $1 < pS < S-1$.
      \end{lemma}
    inherits: []
    depends_on: ["Definition 4"]
    readings:
      - choice: "Regular in the literal sense of Definition 4 or in the coin sense."
        reading: "Literal."
        evidence: "The proof checks only the marginals and re-randomization at every step; permutation rows are not independent coins."
  - label: "Proof of Lemma 2"
    kind: "result"
    source: "own"
    statement: |2-
      We can show (ii) by observing that every row is a random permutation of $p\steptotal$ 1's and $(1-p)\steptotal$ 0's. This implies that for every \ASIN{} $\unitidx$ and position $\stepidx$, we have $p\steptotal(\steptotal-1)$ permutations that have a 1 on position $\stepidx$.
      Since there are $\steptotal!$ possible permutations $\Pr(W_{\unitidx, \stepidx} = 1) = \frac{p\steptotal (\steptotal-1)!}{\steptotal!} = \frac{p \steptotal}{\steptotal}=p$. Hence $\mathbb{Q}= \{p, p ,.., p\}$.
    inherits: ["Lemma 2"]
    depends_on: []
    readings: []
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}\label{lemma:complement}
      Let $\unittotal$ be an even number. For an assignment matrix $\tilde{W} \in \{0, 1\} ^ {\frac{\unittotal}{2} \times \steptotal}$,
      let
      $\tilde{W}':=1^{\frac{\unittotal}{2} \times \steptotal} - \tilde{W}$ be its complement.
      The matrix $W$ obtained by vertically stacking  $\tilde{W}$ with is complement $\tilde{W}'$ --- $W = \begin{bmatrix}
      \tilde{W}, &
      \tilde{W}'
      \end{bmatrix}^\top$ ---
       is a regular and balanced assignment matrix.
      \end{lemma}
    inherits: []
    depends_on: ["Lemma 2", "Definition 4", "Definition 5"]
    readings:
      - choice: "The statement takes an arbitrary W-tilde and names no p."
        reading: "Rows of W-tilde drawn as in Lemma 2 with p = 1/2."
        evidence: "The proof uses permutations of x with pS ones and Lemma 2, and writes N/2 = pN, which forces p = 1/2; the statement itself says neither."
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |2-
      \begin{lemma}\label{lemma:prob}
      Let $W$ be drawn from a RBSD like in \cref{lemma:complement}, with $p \steptotal \in \mathbb{N}$. For $j < p \steptotal$, the probability of observing a subsequence of 1's of length $j+1$ is given by
      \[
          P(W_{\unitidx, \stepidx-j:\stepidx}=1_{\stepidx-m:\stepidx})
          =
          \frac{\binom{p\steptotal}{j+1}}{\binom{\steptotal}{j+1}}.
      \]
      \end{lemma}
    inherits: ["Lemma 3"]
    depends_on: ["Lemma 2", "Definition 6"]
    readings:
      - choice: "The display writes 1_{s-m:s} for the window of length j+1, and p is not restated."
        reading: "The window is s-j to s, with s > j, and p = 1/2 as Lemma 3 needs."
        evidence: "The sentence before the display ('length j+1'); 'drawn from a RBSD like in Lemma 3', which is balanced only for p = 1/2."
  - label: "Display after Lemma 4"
    kind: "result"
    source: "own"
    statement: |2-
      For the case of $p=\frac{1}{2}$ and $j=1$, the probability above simplifies to $P(W_{\unitidx,\stepidx-j:\stepidx}=1_{\stepidx-j:\stepidx}) = \frac{\steptotal-2}{4(\steptotal-1)}$.
      Additionally, we see that $\lim_{\steptotal\to\inf} \frac{\steptotal-2}{4(\steptotal-1)} = \frac{1}{4} = p^{j+1}$.
      In words this means that for a \textit{long running} experiment the probability of observing $j+1$ consecutive treatments (or controls) approaches that of seeing consecutive heads when a fair coin is flipped $j+1$ times.
    inherits: ["Lemma 4"]
    depends_on: []
    readings: []
  - label: "Proof of Lemma 1"
    kind: "result"
    source: "own"
    statement: |2-
      First, under \cref{as:sutva}, the potential outcomes for one unit are unaffected by the treatment assignments of other units. This implies that we can consider the variance of the estimator for each unit independently.
      Secondly, due to the linearity of the estimator and the fact that the treatment assignments are independent across units, we can decompose the variance of the overall estimator as follows:
    inherits: ["Lemma 1"]
    depends_on: ["Definition 4"]
    readings:
      - choice: "Independence across units is asserted and not part of Definition 4."
        reading: "It holds for the coin sampler."
        evidence: "'for each unit n we flip K+1 independent biased coins'."
  - label: "Appendix A"
    kind: "result"
    source: "own"
    statement: |2-
      \section{Equivalence of time-bound carryover effects and interference network}
      \label{apdx:bojinov_aranov}
      We compare the estimator proposed by \cite{bojinov2023design} ---which is unbiased under the assumption of time-bound carryover effects and SUTVA--- with the estimator proposed in \cite{aronow2017sutva} --- Which uses a known network of interference ---. We show that they are equivalent under a carefully chosen interference network where each observation of a unit-timestep is a node in the graph with interference edges only existing between a node and the node of 1 timestep later.
      We defer the reader to the work of Aronow for detailed discussion of the below concepts, more formally we can state that for an \textit{exposure mapping} as follows:

      \begin{equation}
      f(\textbf{z}, t) = \begin{cases}
      d_{11}^{*}: & z_t z_{t-1} = 1 \\
      d_{10}^{\dagger}: & 1(1-z_{t-1}) = 1 \\
      d_{01}^{\ddagger}: & (1-z_t)z_{t-1} = 1 \\
      d_{00}^{\S}: & (1-z_t)(1-z_{t-1}) = 1
      \end{cases}
      \end{equation}
      $^{*}$Direct + Carryover, $^{\dagger}$Direct Only,
      $^{\ddagger}$Carryover Only, $^{\S}$No Exposure

      and as our choice of causal impact of interest is $d_{11} - d_{00}$, i.e. the incremental impact of a full roll-out. The \textit{generalized probability of exposure} for these operands is

      \begin{equation}
      \begin{aligned}
      \pi_t(d_{11}) &= \text{Prob}( z_t =1, z_{t-1}=1), \\
      \pi_t(d_{00}) &= \text{Prob}( z_t =0, z_{t-1}=0)
      \end{aligned}
      \end{equation}
      for which we can use the Horvitz-Thompson estimator proposed by Aronow as follows
      \begin{equation}
      \begin{aligned}
      y(d_{11})-y(d_{00}) = \sum_{t=1}^{T} & \left\{ Y_t \frac{\mathbb{I}(z_t z_{t-1})}{\text{Prob}(z_t =1, z_{t-1}=1)} -
       \right. \\
      & \left. \quad Y_t \frac{\mathbb{I}\big((1-z_t)(1-z_{t-1})\big)}{\text{Prob}(z_t =0, z_{t-1}=0)} \right\}
      \end{aligned}
      \end{equation}
      Which reduces to the estimator proposed by Bojinov, highlighting the network approach encompasses the simpler assumption of time-bounded carryovers.
    inherits: ["Assumptions 1–3"]
    depends_on: []
    readings: []
  - label: "§5–6 simulations and application"
    kind: "result"
    source: "own"
    statement: |2-
      In this section, we investigate the empirical performance of our proposed design on real data from an online e-commerce service.
      We consider in \cref{sec:aa} data from an A/A test -- where the treatment effect is a placebo.
      We use this data to empirically show that our proposed design (RBSD, \cref{sec:RBSDs}) produces estimates with lower variance than alternative available designs.
      Lower variability in the estimator naturally translates in higher efficiency, allowing practitioners to draw stronger conclusions from their experiments with the same amount of available data.

      Next, we consider semi-synthetic data in \cref{sec:simulation}, where we augment the A/A test data with simulated effects.
      This framework allows us to verify that even in the presence of carryover effects RBSDs yield unbiased yet precise estimators of the average treatment effects.
      In this section, we consider the results of multiple A/B test run on an online e-commerce service.
      Since the effects here considered are not simulated, no ground truth measurement is available to establish the quality of our findings.
      For that reason, we run each experiment using alternative experimental designs and adopt \textit{method triangulation} as proposed by \citet{carter2014use}. Specifically, both experiments test the same change and thus we expect the same item‐level average treatment effect (as formalized in \cref{eq:tau} and \cref{eq:lag_p_tau}), but the experiments differ in their randomization unit or randomization method. We compare estimates from both designs to strengthen our belief that our approach correctly estimates the average treatment effect.
    inherits: []
    depends_on: []
    readings: []
symbols:
  - name: "P(·)"
    meaning: "probability over the design"
  - name: "p"
    meaning: "treatment fraction in section 4; in the proofs of Theorem 2 and Lemma 1 it is the lag and the carryover order"
  - name: "m"
    meaning: "carryover order (Assumption 4); in the Lemma 4 display and proof it stands for j"
  - name: "K"
    meaning: "number of breakpoints after the first; the set has K+1 elements"
  - name: "\\sigma-hat"
    meaning: "standard error estimator, divisor N(N-1) under the square root"
  - name: "\\lag"
    meaning: "macro for ell, the burn-in lag"
```

## Findings

### 1. `σ̂` is not a consistent estimator of the standard error (major)

Theorem 1 holds "for any randomization design over both units and timesteps" with marginals in
`(0, 1)` and calls `σ̂` "a consistent estimator of the standard error of `τ̂`". Theorem 2 says the
same of `σ̂_ℓ`. The paper sets up no asymptotic regime, but no regime helps here.

**Shared time assignment (Lean, every `N ≥ 2`).** The paper's "Switchback-randomization" design
chooses `pS` of the `S` steps at random and treats all units on them. Take `S = 2`, `p = 1/2`, and
`Y_{n,s}(w) = w_s 1{s = 1}` for every unit. Then every `ITÊ_n` equals `W_1`, so `σ̂ = 0` on every
draw, while `Var(τ̂) = 1/4` whatever `N` is (`standard_error_counterexample`). The error of `σ̂` is
`1/2` with probability one, so `σ̂` is consistent neither in differences nor in ratio. For Theorem 2
take `S = 4`, `p = 1/2`, `m = ℓ = 1`, and `Y_{n,s}(w) = w_s 1{s = 2}`. The window probabilities are all
`1/6`, so the corrected Theorem 2 applies, and again `σ̂_1 = 0` on every draw, with `Var(τ̂_1) = 5/9`
(`standard_error_counterexample_lag`).

**The repair (Lean).** In every design, for `X_n = ITÊ_n` with mean `μ_n`,

`E[σ̂²] − Var(τ̂) = (Σ_n (μ_n − μ̄)² − Σ_{n≠n'} Cov(ITÊ_n, ITÊ_n'))/(N(N − 1))`

(`E_sig2_sub_Var`). When units are assigned independently the covariances vanish, so
`Var(τ̂) ≤ E[σ̂²]` (`conservative_independent_rows`), and the same holds for `τ̂_ℓ` at every lag
(`conservative_independent_rows_lag`). This is a statement about `σ̂²` in expectation. It is not
consistency, and it says nothing about `E[σ̂]`.

**Independence does not give consistency.** Take iid fair coins and `Y_{n,s}(w) = e_n w_s`, with
`e_n` alternating between 1 and 3 and `N` even. Then `Var(τ̂) = 5/(SN)` and `E[σ̂²] = Var(τ̂) +
1/(N − 1)`, so the ratio is `1 + SN/(5(N − 1))`, which tends to `1 + S/5`: `6/5` for `S = 1` and `7/5`
for `S = 2`. The formula is by hand from the identity, and exact enumeration confirms it for
`S = 1`, `N ≤ 6` and `S = 2`, `N ≤ 4`. By hand, the law of large numbers within each type of unit
gives `σ̂²/Var(τ̂) → 1 + S/5` in probability. So `σ̂` is conservative there, not consistent. (The
difference `σ̂ − SE` tends to zero, but so does `σ̂` itself, so only the ratio is informative.)

The severity is major because this is half of what each theorem claims, and §6's z-tests rest on it.

### 2. Lemma 1's program picks the wrong breakpoints (moderate)

Lemma 1 fixes `K` and says the minimax breakpoints solve the printed program. Take `S = 6`,
`m = ℓ = 2`, and `K = 1`. The objective is `4((s_1 − 1)² + (7 − s_1)²)`, whose only minimizer is
`s_1 = 4`. With fair coins and independent units:

| breakpoints | objective | `(S − m)² N Var(τ̂_2)`, worst case over `\|Y\| ≤ B` |
|---|---|---|
| `{1, 4}` | 72 | `72B²` |
| `{1, 2}` | 104 | `68B²` |

Lean proves that `{1, 4}` is the only solution, that `Var(τ̂_2) = 72B²/(16N)` under it at `Y ≡ B`,
and that `Var(τ̂_2) ≤ 68B²/(16N)` under `{1, 2}` for every outcome bounded by `B`, for any `N`
(`breakpoint_program_counterexample`). So the program's design is not minimax. Exact enumeration
over all outcome vertices gives the two worst cases as equalities for one unit (Python).

**How this differs from the cited theorem.** Theorem 2 of Bojinov, Simchi-Levi, and Zhao
(arXiv:2009.00148v4) states the same program (their (7)) but minimizes over all subsets of `[T]`,
so `K` is free. It adds a closed form for `T = nm`, `n ≥ 4`: `{1, 2m + 1, 3m + 1, …, (n − 2)m + 1}`.
Lemma 1 adds "Fix a number of breakpoints `K`".

- With `K ≥ 1` free, the closed form is right; Lean proves it in the
  `ExperimentLib/Papers/BojinovSimchiLeviZhao` folder. The program itself still fails for short
  horizons: at `S = 6`, `m = 2` it picks `{1, 4}` over all `K ≥ 1` too (`program7_not_equivalent`
  in that folder).
- With `K` fixed, the program fails even where the free version is right. At `S = 8 = 4m`, `m = 2`,
  `K = 2` the program's minimum is 136 and `{1, 4, 6}` attains it; the constant for that design at
  `Y ≡ B` is 136, against a worst case of 132 for `{1, 2, 5}`. With `K ≥ 1` free, both the program
  and the constants at `Y ≡ B` give `{1, 5}` at 128. These are exact computations, not Lean.

The severity is moderate because the paper uses Lemma 1 only as background (it goes on to
recommend balanced designs) and the closed form survives. The weights `Q* = 1/2` are not refuted.

### 3. Theorem 2 needs positive window probabilities (moderate)

Theorem 2 assumes only `P(W_{n,s} = 1) ∈ (0, 1)`, but the estimator divides by
`P(W_{n,s−ℓ:s} = 1^{ℓ+1})` and `P(W_{n,s−ℓ:s} = 0^{ℓ+1})`. Under the alternating design
`W_{n,s} = Z_n ⊕ (s mod 2)` every marginal is `1/2` and both window probabilities are zero for every
lag `ℓ ≥ 1` (`alternating_counterexample`), so the estimator is undefined. (Under Lean's convention
`x/0 = 0` it is `0`, while `τ_ℓ = 1` for `Y = W`.) No passage of the paper assumes positivity. The
problem also arises in the paper's own designs: the rows of Lemma 2 have only `pS` ones, so every
all-ones window vanishes when `ℓ + 1 > pS`, which is what the condition `j < pS` in Lemma 4 excludes.

The repair (Lean): with both window probabilities nonzero and `ℓ ≥ m`, `τ̂_ℓ` is unbiased for every
design (`E_tauLagHat_eq_tauLag`). Positive mass on the all-treated and all-control matrices suffices
(`E_tauLagHat_eq_tauLag_of_const`), and the coin sampler after Definition 4 has it
(`E_tauLagHat_coinSampler`). The severity is moderate, not major: the conclusion survives, and a
reader meets a zero denominator rather than a wrong number.

**The lag condition is a reading, not an error.** The printed theorem does not relate `ℓ` to `m`.
§3.3 introduces `τ_ℓ` for "when a carryover effect is bounded by `ℓ`", the proof writes `p` for both,
and §6 sets `ℓ = 1` for carryover limited to one day. So the intended hypothesis is `ℓ ≥ m`. It is
needed: with one unit, two steps, fair coins, `m = 1`, `ℓ = 0`, and `Y_2 = W_1`, every window
probability is `1/2`, yet `E[τ̂_0] = 0` and `τ_0 = 1/2` (`lag_below_m_counterexample`).

### 4. Definition 4 does not exclude cyclical patterns (moderate)

After Definition 4 the paper says "Our definition also excludes any 'degenerate' design ... where
cyclical exposure patterns are enforced", and that `τ̂_ℓ` "obtained from a regular switchback design
is unbiased". The alternating design is `(K, Q)`-regular with `K = [S]` and `Q = 1/2`
(`altDesign_regular`), and finding 3 shows that `τ̂_ℓ` is undefined under it.

Both sentences are true of the sampler described just before them, independent coins `Bernoulli(q_k)`
for each unit and block. Lean defines it (`coinSampler`) and proves that it is regular
(`isRegular_coinSampler`), that every window probability is positive (`piL_coinSampler_pos`), and
that Theorem 2 holds under it for `ℓ ≥ m`. Making the sampler the definition would not repair the
paper, though. Lemma 2's permutation rows are dependent across steps and Lemma 3's complement rows
are dependent across units, so both lemmas need Definition 4 as printed. The paper does not settle
on one reading.

### 5. `σ̂²` can be anti-conservative under the recommended sampler (moderate)

§5 says that "the variance calculated per Theorem 1 or Theorem 2 is conservative". It infers this
from simulated false positive rates, so a narrower reading (about the simulated data only) is open;
we grade the general one. It holds for independently assigned units (finding 1) and fails for the
design of Lemmas 2 and 3. With `N = 2`, `S = 4`, `pS = 2`, `Y_{1,s}(w) = w_s 1{s = 4}`, and
`Y_{2,s}(w) = w_s 1{s = 3}`, `E[σ̂²] = 1/48` and `Var(τ̂) = 1/24` (Lean,
`complement_anticonservative_four`). With `S = 2` and `pS = 1`, outside Lemma 2's stated range,
`σ̂² = 0` on every draw and `Var(τ̂) = 1/4` (Lean, `complement_anticonservative`).

This is not an artefact of two units. With `M` independent copies of the `S = 4` pair (`N = 2M`),
`Var(τ̂) = 1/(24M)` and `E[σ̂²] = 1/(24M) − 1/(48(2M − 1))`, so the ratio is below one for every `M`
and tends to `3/4`. The formula is by hand from the bias identity; exact enumeration confirms it for
`M ≤ 3`.

### 6. Lemma 3 omits two conditions that its proof uses (minor)

The statement takes any `W̃` and names no `p`. Stacking `W̃ = (1, 1)` on its complement gives rows with
2 and 0 ones, balanced for no `p` (`not_balanced_stack_ones`). For `p ≠ 1/2` it fails even when every
row of `W̃` has `pS` ones, because the complement rows have `(1 − p)S` (`not_balanced_stack_of_ne_half`).
The proof supplies what is missing: rows that are permutations of `x` with `‖x‖₁ = pS`, and
"`N/2 = pN`", which forces `p = 1/2`. With those conditions every draw is balanced
(`balanced_half_stack`) and the design is regular with `Q = 1/2` (`isRegular_compDesign_half`).

### 7. Definition 6 can be empty (minor)

The §4.2.3 example (`S = 10`, `K = {1, 2, 3}`, weights `1/2`) is offered as a regular design that "is
not balanced", which is true. More holds. A row that is constant from step 3 on has 0, 1, 2, 8, 9,
or 10 ones, never 5, so under every regular design with these breakpoints a draw is balanced with
probability zero (`paper_example_rbsd_empty`), and Definition 6 defines no design for them
(`not_isRBSD_paper_example`). The next paragraph proposes the design "for an arbitrary choice of `K`"
without a condition for it to exist. The example also gives four weights for three breakpoints.

### 8. The sampler of Lemmas 2 and 3 (remark)

The paper says these lemmas give "a way to efficiently sample from a RBSD, i.e., a practical
algorithm to obtain a regular and balanced assignment `W` for specific choices of `K` and `Q`". For
`p = 1/2` they do. Every draw is balanced, the design is regular, and since conditioning on balance
changes nothing it is an RBSD under Definitions 4 and 6 as printed (`isRBSD_compDesign_half`). Two
caveats:

- Its law is not uniform on the balanced matrices, which is what iid coins conditioned on balance
  give when `K = [S]`. It never produces a balanced matrix in which rows `n` and `n + N/2` agree
  somewhere, for example `1100, 0011, 1100, 0011` (Lean, `complement_sampler_misses_four`). With
  `N = 4`, `S = 2` it reaches 4 of 6 balanced matrices, and with `N = 4`, `S = 4` it reaches 36 of 90
  (exact computation). This depends on the fixed labelling of originals and complements.
- It covers only `K = [S]` and `p = 1/2`. The section's aim of keeping "the flexibility of choosing
  randomisation points" has no sampler.

### 9. Lemmas 2 and 4 (remark, nit)

- **Lemma 2** holds for `0 < pS < S`, and that range is necessary (Lean,
  `pos_lt_of_isRegular_permDesign`). The paper asks for `1 < pS < S − 1`. The proof counts
  "`pS(S − 1)` permutations" with a 1 at a given position; the count is `pS · (S − 1)!`, as the next
  display uses (nit, checked in Python).
- **Lemma 4** is right for every row under its premise, a draw as in Lemma 3, which is balanced only
  for `p = 1/2` (`piL_compDesign_half`). The display writes `1_{s−m:s}` for `1_{s−j:s}`, and the proof
  switches to `m` (nit). The window must lie inside the experiment (`s > j`). Off `p = 1/2`, outside
  the premise, a complement row has a run of ones with probability `C((1 − p)S, j+1)/C(S, j+1)`
  (`piL_compDesign_inr_true`). The condition `j < pS` is not needed for the formula, but it is what
  keeps the window probability nonzero (`piL_compDesign_inl_ne_zero_iff`,
  `piL_compDesign_inr_ne_zero_iff`). The display after the lemma and its limits hold.

### 10. The decomposition in the proof of Lemma 1 (nit)

The proof splits `Var(τ̂_ℓ)` into `(1/N²) Σ_n Var(ITÊ_n^{(ℓ)})` using "the fact that the treatment
assignments are independent across units". With independent rows that is right for every lag and
outcome (`Var_tauLagHat_of_independent_rows`). Definition 4 does not state the independence. The
time-only switchback with iid fair `Z_1, Z_2` is regular, and with `N = 2`, `S = 2`, `Y = W`, and
`ℓ = 1` its variance is `3`, against `3/2` for the per-unit sum
(`var_decomposition_counterexample`). The coin sampler makes the intended meaning plain, so this is
a slip in the definition. RBSDs, the paper's subject, have dependent rows by construction.

### 11. Smaller points

- **Application (remark, exact computation).** §6 reports an RBSD with `N = 40,581` and `S = 14`.
  Definition 6 needs `pN` and `pS` to be integers. The two numbers are coprime, so no `p` in `(0, 1)`
  qualifies. The paper does not say how the assignment was balanced.
- **Assumption 4 (nit)** quantifies over `W'_{•,1:s−m+1} ∈ {0,1}^{N×(s−m+1)}` but uses
  `W'_{n,1:s−m−1}`.
- **Lemma 1 (nit):** `Q* ∈ [0,1]^K` should have `K + 1` entries, "`K* = min`" should be `argmin`, and
  the lag of the estimator should be tied to `m`, as in the cited theorem.
- **Appendix A (nit):** exposure `d10` is written `1(1 − z_{t−1}) = 1`; it should be
  `z_t(1 − z_{t−1}) = 1`. The estimator has no `1/T` normalization, and `z_0` (pre-experiment) is
  needed at `t = 1`.
- **Not an error:** "the treatment assignment defined at `s = 3` determines ... the subsequent 7
  timesteps" (§4.2.3) is right, since steps 4 to 10 are 7 steps.

## Setting as formalized

`Model.lean`, `Designs.lean`, `CoinSampler.lean`.

- **Assignments and designs.** Units are any finite type `U` (`N = |U|`), steps are `Fin S`
  (the paper's step `s` is index `s − 1`). `Assign U S = U → Fin S → Bool`. A design is any
  `FiniteDesign (Assign U S)`.
- **Assumption 1** is built into the type `Outcomes U S = U → Fin S → (Fin S → Bool) → ℝ`: the
  outcome of unit `n` at step `s` is a function of the unit's own row. **Assumptions 2, 3, and 4** are
  `NonAnticipating`, `NoCarryover`, and `MCarryover m`. `depends_only_now` (2 and 3) and
  `depends_only_window` (2 and 4) are the reductions the proofs use.
- **Estimands and estimators.** `tau`, `tauHat`, `iteHat` (Theorem 1); `winSet`, `allOn`, `piL`,
  `lagSteps`, `tauLag`, `tauLagHat`, `iteLagHat` (Theorem 2). `sig2` is `σ̂²`. Window probabilities
  are design probabilities, as in the paper. Division by zero gives zero, so each theorem states
  which denominators must be nonzero.
- **Switchback design** (`switchback U S r`): `r = pS` of the `S` steps chosen without replacement,
  the same for every unit.
- **Definition 4** (`IsRegular D K q`): the first step is in `K`; `q k ∈ (0, 1)` for `k ∈ K`;
  the marginal at a breakpoint `k` is `q k`; and a supported row keeps its value from `s` to
  `s + 1` unless `s + 1 ∈ K`. That equals the paper's "`P(W_{n,s} = 1) = q_k` and
  `W_{n,s} = W_{n,s_k}` for `s ∈ [s_k, s_{k+1})`": constancy within a block follows by chaining
  (`IsRegular.const_chain`), and constancy makes the marginals equal within a block.
- **The coin sampler** (`coinSampler U K q`): independent rows, each reading one independent
  `Bernoulli(q_k)` coin per block.
- **Definition 5** (`Balanced p W`): row sums `pS`, column sums `pN`, as real equalities.
  `bsd p` is the uniform design on the balanced set (`uniformOn`).
- **Definition 6** (`IsRBSD D K p`): `D` is the law of a draw from some `(K, (p, …, p))`-regular
  design, in the sense of Definition 4 as printed, conditioned on balance.
- **Lemma 2's design** (`permDesign`) is a product, over units, of complete randomization of `r`
  of the `S` steps. That is the law of a uniformly random permutation of `x` with `‖x‖₁ = r`
  (each arrangement arises from `r!(S − r)!` permutations; checked in Python, not in Lean).
  **Lemma 3's matrix** is `stack W̃` on units `V ⊕ V`, and `compDesign` is `permDesign` pushed
  through `stack`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm 1 | `τ̂` unbiased for `τ` under A1 to A3, marginals in `(0, 1)` | As stated | `E_tauHat_eq_tau`, `depends_only_now` |
| Thms 1 and 2 | `σ̂`, `σ̂_ℓ` consistent for the standard error, any design | Corrected (major): false for the switchback design; conservative with independent units | `standard_error_counterexample`, `standard_error_counterexample_lag`, `conservative_independent_rows`, `conservative_independent_rows_lag`, `E_sig2_sub_Var` |
| Thm 2 | `τ̂_ℓ` unbiased for `τ_ℓ` under A1, A2, A4, marginals in `(0, 1)` | Corrected (moderate): needs nonzero window probabilities; `ℓ ≥ m` is a reading | `E_tauLagHat_eq_tauLag`, `E_tauLagHat_eq_tauLag_of_const`, `alternating_counterexample`, `lag_below_m_counterexample` |
| §3.3 | `τ̂_0 = τ̂` (implicit) | As stated | `tauLagHat_zero` |
| §5 | `σ̂²` is conservative | Corrected (moderate): with independent units; fails under Lemmas 2 and 3 | `conservative_independent_rows`, `conservative_independent_rows_lag`, `complement_anticonservative_four` |
| Defs 4, 5, 6 | regular, balanced, and regular balanced designs | As stated | `IsRegular`, `Balanced`, `IsRBSD` |
| After Def 4 | Coin sampler draws from a regular design | As stated | `isRegular_coinSampler`, `piL_coinSampler_pos`, `E_tauLagHat_coinSampler` |
| After Def 4 | Regular designs exclude cyclical patterns; `τ̂_ℓ` from any of them is unbiased | False (moderate) | `altDesign_regular`, `alternating_counterexample` |
| Lemma 1 | The program gives the minimax breakpoints for fixed `K` | False (moderate) | `breakpoint_program_counterexample` |
| Lemma 1 proof | `Var(τ̂_ℓ) = (1/N²) Σ_n Var(unit term)` | As stated (nit): with independent units, which Def 4 omits | `Var_tauLagHat_of_independent_rows`, `var_decomposition_counterexample` |
| After Def 5 | Balanced designs are regular with `K = [S]`, `Q = p` | As stated | `bsd_marg`, `bsd_regular` |
| §4.2.3 example | `S = 10`, `K = {1, 2, 3}` is regular but not balanced | As stated (minor): no draw is balanced, so Def 6 is empty | `paper_example_rbsd_empty`, `not_isRBSD_paper_example` |
| §4.2.3 | Lemmas 2 and 3 sample from an RBSD | As stated (remark), for `K = [S]`, `p = 1/2`; the law is not the uniform one | `isRBSD_compDesign_half`, `complement_sampler_misses_four` |
| Lemma 2 | Stacked permutations are regular with `K = [S]`, `Q = p` | As stated (remark), iff `0 < pS < S` | `isRegular_permDesign`, `pos_lt_of_isRegular_permDesign` |
| Lemma 3 | `W̃` stacked on `1 − W̃` is regular and balanced, any `W̃` | Corrected (minor): `p = 1/2` and rows with `S/2` ones | `not_balanced_stack_ones`, `not_balanced_stack_of_ne_half`, `balanced_half_stack`, `isRegular_compDesign_half` |
| Lemma 4 | Run of `j + 1` ones has probability `C(pS, j+1)/C(S, j+1)` | As stated (nit) | `piL_compDesign_half`, `piL_compDesign_eq`, `piL_compDesign_inr_true` |
| After Lemma 4 | `p = 1/2`, `j = 1`: `(S − 2)/(4(S − 1))`, and the limits | As stated | `piL_compDesign_half_two`, `tendsto_window_prob` |

## Assumption ledger

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorem 2 | both window probabilities nonzero at every kept step | they are divisors | omitted by the paper (finding 3) |
| Theorem 2 | `m ≤ ℓ` | the window must cover the carryover | stated elsewhere: §3.3 and the proof |
| Theorems 1 and 2, variance estimator; §5 | units assigned independently (`prodDesign`) | makes the unit estimates uncorrelated | omitted by the paper (findings 1 and 5) |
| Theorems 1 and 2, variance estimator | `N ≥ 2` | the divisor is `N(N − 1)` | regularity the expression presupposes |
| Proof of Lemma 1 | units assigned independently | same | asserted in the proof; not in Definition 4 (finding 10) |
| Coin sampler | `q k ∈ (0, 1)` at every step, not only at breakpoints | `q` is a function on all steps; values off `K` are not used | implied by the setting |
| Remark after Definition 5 | the balanced set is nonempty | the uniform design must exist | implied by `pN, pS ∈ ℕ` (by hand, not in Lean) |
| §4.2.3 example | at least one unit | with no units every matrix is balanced | implied by the setting |
| Definition 6 | the balanced event has positive probability | conditioning | presupposed; fails for the paper's example (finding 7) |
| Lemma 3 | `p = 1/2`, each row of `W̃` has `S/2` ones | balance | used in the proof, not stated (finding 6) |
| Lemma 4 and the display | `2r = S`; window inside the experiment (`j ≤ s − 1`) | `p = 1/2`; the window has `j + 1` steps | the first is the premise "like in Lemma 3"; the second is presupposed |

## Upstream search

Searched with `scripts/find-upstream.py -s missault-et-al`; the runs are in
`~/data/experiment-lib/logs/upstream-search/2026-12-24-missault-et-al.txt`, and the reviewer's in
`2026-12-24-missault-rederive.txt` and `2026-12-24-missault-rederive2.txt`.

- **Bojinov, Simchi-Levi, and Zhao's Theorems 1 and 2** (cited by Lemma 1): present in this repo,
  `ExperimentLib/Papers/BojinovSimchiLeviZhao` (`Paper.lean` `thm_2`; `Counterexamples.lean`
  `program7_not_equivalent`). Papers do not import each other's folders, so `Breakpoints.lean`
  proves the `S = 6` case directly.
- **Complete randomization and its moments** (used): present,
  `ExperimentLib/Statistics/DesignBased/CompleteRandomizationMoments.lean` (`crdMom_eq_choose`,
  `E_crdOn_all_true`, `E_crdOn_not`) and Causalean's `crdOn`.
- **Independent coins** (used): present, Causalean
  `Experimentation/DesignBased/Designs/Bernoulli.lean` (`bernoulliDesign`).
- **Conservative variance estimators**: present as a definition, Causalean
  `Experimentation/DesignBased/Variance/Conservative.lean` (`IsConservativeVarEst`). The theorems here
  state the same inequality directly. The bias identity `E_sig2_sub_Var` for arbitrary statistics
  was not searched for by its statement.
- **The law of a random permutation of a 0/1 vector** (Lemma 2's design): present, TauCeti
  `Probability/Distributions/Uniform/Permutation.lean`
  (`Finset.map_preimage_uniformOn_perm`: the preimage of a fixed set under a uniform permutation is
  uniform on sets of that size). Not used: it is stated for measures, and the Lean here defines the
  design by its uniform law. The bridge is not written.
- **Aronow and Samii's exposure mappings** (Appendix A, not formalized): present,
  `ExperimentLib/Core/Exposure/ExposureMapping.lean` and
  `vendor/Causalean/Experimentation/DesignBased/PotentialOutcome.lean`.

## Not formalized

- The permutation representation of Lemma 2's design (`permDesign` uses the equivalent uniform
  law on rows with `r` ones) and the count in the proof of Lemma 2: Python only.
- That iid coins conditioned on balance give the uniform balanced design, and the counts of
  balanced and reachable matrices: Python only, small cases.
- The fixed-`K` failure of Lemma 1 at `S = 8`, and the limits `1 + S/5` and `3/4` in findings 1 and
  5: exact computation for small sizes, the limits by hand.
- Whether Lemma 1's `Q* = 1/2` is right for a fixed `K` and several units: not checked here beyond
  the cited single-unit theorem.
- Appendix A (the Aronow and Samii equivalence): typos noted above, not formalized.
- §5 and §6 (simulations and the real-data experiment): not reproduced.

## Verification

- `scripts/lake-locked.sh build ExperimentLib.Papers.MissaultEtAl.Paper` succeeds, and
  `scripts/axcheck.sh MissaultEtAl` passes: every alias uses only `propext`, `Classical.choice`, and
  `Quot.sound`, none is flagged vacuous, and the one label about a sequence has a witness.
- The mirror test enumerates designs in exact rational arithmetic: 30 tests pass.
- Reviews (2026-12-24): a re-derivation from the LaTeX and a back-translation of the Lean, by
  separate agents. The fixes added statements after those reviews (`StandardError.lean`,
  `Breakpoints.lean`, `CoinSampler.lean`, and the additions to `Designs.lean` and `Variance.lean`).
  Their grades and sketches below were written by the agent that made the fixes; a second fresh
  reader then checked the grades and agreed with all 22.

## Statement grades

The reviewer back-translated the earlier Lean from the statements alone. The entries are updated to
the final Lean by the author of the changes, and a second fresh reader checked the new and
retargeted ones. "Side result" marks statements the paper does not make.

```yaml
- alias: assumptions_1_3_now
  label: "Assumptions 1–3"
  grade: matched
  back_translation: |
    Each potential outcome Y_{n,s} is a function of unit n's own assignment row (Assumption 1,
    built into the type). If Y is non-anticipating (unaffected by assignments after s) and has
    no carryover (unaffected by assignments before s), then rows that agree at step s give the
    same Y_{n,s}.
- alias: assumption_4_window
  label: "Assumption 4"
  grade: matched
  back_translation: |
    m-carryover: for every step s >= m+1, Y_{n,s} is unaffected by assignments before step s-m.
    If Y is also non-anticipating, then for s >= m+1 rows that agree at steps s-m, ..., s give
    the same Y_{n,s}.
- alias: thm_1
  label: "Theorem 1"
  grade: matched
  back_translation: |
    For every design D with 0 < P(W_{n,s}=1) < 1 for all n, s, and every Y that is
    non-anticipating with no carryover, E_D[tauhat] = tau, with tauhat the Horvitz-Thompson
    estimator and tau the average of Y(all 1) - Y(all 0) over unit-steps. The standard-error
    claim is not part of this statement.
- alias: thm_2
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For every design D and Y that is non-anticipating with m-carryover, every lag l >= m: if
    P(W_{n,s-l:s} = 1) and P(W_{n,s-l:s} = 0) are nonzero for every unit n and step s >= l+1,
    then E_D[tauhat_l] = tau_l.
- alias: thm_2_alternating_counterexample
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    One unit, S steps, Z a fair coin, W_s = Z xor (parity of s), Y_s = w_s. For 1 <= l < S the
    design is regular with every step a breakpoint and marginals 1/2, Y is non-anticipating with
    no carryover, and both window probabilities are 0 at every kept step. The estimator
    therefore divides by zero (with the convention x/0 = 0 it is identically 0), while tau_l =
    1.
- alias: thm_2_lag_counterexample
  label: "Theorem 2"
  grade: side result
  back_translation: |
    One unit, two steps, iid fair coins, Y_1 = 0 and Y_2 = w_1. Y is non-anticipating with
    1-carryover and every one-step probability is 1/2, yet E[tauhat_0] = 0 while tau_0 = 1/2.
- alias: thm_2_of_const
  label: "Theorem 2"
  grade: repair
  back_translation: |
    For l >= m and Y non-anticipating with m-carryover, if the design gives positive probability
    to the all-ones and to the all-zeros N x S matrices, then E[tauhat_l] = tau_l.
- alias: sec_3_3_lag_zero
  label: "§3.3 lag zero"
  grade: matched
  back_translation: |
    For every design, outcomes and assignment, tauhat_0(W) = tauhat(W).
- alias: thm_1_standard_error_counterexample
  label: "Theorems 1–2 variance estimator"
  grade: counterexample
  back_translation: |
    S = 2, one uniformly random step treated for all units together, Y_{n,1} = w_1 and Y_{n,2} =
    0, any number N >= 1 of units. The marginals are 1/2, Y is non-anticipating with no
    carryover, sig2 = 0 at every assignment of positive probability, and Var(tauhat) = 1/4. (For
    N = 1 the paper's sig2 is undefined and Lean's is 0/0 = 0.)
- alias: thm_2_standard_error_counterexample
  label: "Theorems 1–2 variance estimator"
  grade: counterexample
  back_translation: |
    S = 4, two uniformly random steps treated for all units together, Y_{n,2} = w_2 and zero at
    other steps, lag 1, any N >= 1. The marginals are 1/2, every one-valued and zero-valued
    window of length two has probability 1/6, Y is non-anticipating with 1-carryover, the lagged
    sig2 is 0 at every assignment of positive probability, and Var(tauhat_1) = 5/9.
- alias: thm_1_conservative
  label: "Theorems 1–2 variance estimator"
  grade: repair
  back_translation: |
    If the N >= 2 rows of the design are independent, then for any Y the lag-0 estimator
    satisfies Var(tauhat) <= E[sig2]. Conservative in expectation; not consistency.
- alias: thm_2_conservative
  label: "Theorems 1–2 variance estimator"
  grade: repair
  back_translation: |
    If the N >= 2 rows of the design are independent, then for any Y and any lag l,
    Var(tauhat_l) <= E[sig2_l], with sig2_l built from the lagged unit estimates. Conservative
    in expectation; not consistency.
- alias: thm_1_2_sig2_bias
  label: "Theorems 1–2 variance estimator"
  grade: side result
  back_translation: |
    For any design and any N >= 2 real statistics X_n with average Xbar and sig2 = sum (X_n -
    Xbar)^2 / (N(N-1)): E[sig2] - Var(Xbar) = [sum (mu_n - mubar)^2 - sum_{n != n'} Cov(X_n,
    X_n')] / (N(N-1)), where mu_n = E X_n. Nothing about consistency.
- alias: sec_5_conservative
  label: "§5 conservative variance estimator"
  grade: repair
  back_translation: |
    If the N >= 2 rows of the design are independent, then for any Y (own-row outcomes) the
    lag-0 estimator satisfies Var(tauhat) <= E[sig2], with sig2 built from the unit estimates
    ITEhat_n. The lagged estimator is not covered.
- alias: sec_5_conservative_lag
  label: "§5 conservative variance estimator"
  grade: repair
  back_translation: |
    If the N >= 2 rows of the design are independent, then for any Y and any lag l,
    Var(tauhat_l) <= E[sig2_l].
- alias: sec_5_anticonservative
  label: "§5 conservative variance estimator"
  grade: counterexample
  back_translation: |
    N = 2, S = 4: row 1 uniform over rows with two ones, row 2 its complement; Y_1 = w_4 at step
    4 and Y_2 = w_3 at step 3, zero elsewhere. The design is regular with marginals 1/2, Y is
    non-anticipating with no carryover, E[sig2] = 1/48 and Var(tauhat) = 1/24.
- alias: definition4
  label: "Definition 4"
  grade: matched
  back_translation: |
    A design is (K,q)-regular when K contains step 1, q_k is in (0,1) for k in K, P(W_{n,k}=1) =
    q_k for every unit n and k in K, and every supported assignment satisfies W_{n,s+1} =
    W_{n,s} whenever s+1 is not in K.
- alias: definition5
  label: "Definition 5"
  grade: matched
  back_translation: |
    An assignment matrix is p-balanced when every row has pS ones and every column has pN ones.
    (The uniform design on these matrices is a separate, untagged definition.)
- alias: definition6
  label: "Definition 6"
  grade: matched
  back_translation: |
    D is a regular balanced design for (K, p) when some (K, (p, ..., p))-regular design D0 gives
    p-balanced matrices positive probability and D is D0 conditioned on p-balance.
- alias: def_4_coin_sampler
  label: "Coin sampler after Definition 4"
  grade: matched
  back_translation: |
    If K contains step 1 and every q_k is in (0,1), then flipping independent Bernoulli(q_k)
    coins, one per unit and block, and holding each value to the end of its block gives a
    (K,q)-regular design.
- alias: def_4_sampler_window_pos
  label: "Coin sampler after Definition 4"
  grade: side result
  back_translation: |
    Under the coin sampler with every q_k in (0,1), for every unit, step, lag l, and value b,
    the probability that the window of length l+1 ending at that step equals b throughout is
    positive.
- alias: def_4_coin_sampler_unbiased
  label: "Coin sampler after Definition 4"
  grade: side result
  back_translation: |
    Under the coin sampler with every q_k in (0,1), if Y is non-anticipating with m-carryover
    and l >= m, then E[tauhat_l] = tau_l.
- alias: def_4_remark_counterexample
  label: "Remark after Definition 4"
  grade: counterexample
  back_translation: |
    The one-unit alternating design W_s = Z xor (parity of s), Z a fair coin, is regular with
    every step a breakpoint and q = 1/2. So regularity (Definition 4) does not exclude cyclical
    patterns.
- alias: def_4_remark_unbiased_counterexample
  label: "Remark after Definition 4"
  grade: counterexample
  back_translation: |
    The one-unit alternating design is regular with every step a breakpoint and q = 1/2, and for
    1 <= l < S both window probabilities are 0 at every kept step, so tauhat_l divides by zero
    (0 under x/0 = 0) while tau_l = 1 for Y = w_s.
- alias: def_5_remark
  label: "Remark after Definition 5"
  grade: regularity
  back_translation: |
    For 0 < p < 1, if some p-balanced N x S matrix exists, the uniform design on p-balanced
    matrices is regular with every step a breakpoint and q = p.
- alias: sec_4_2_3_example_empty
  label: "§4.2.3 example"
  grade: matched
  back_translation: |
    S = 10, breakpoints {1,2,3}, at least one unit: under every regular design with these
    breakpoints (any q), the probability that the draw is 1/2-balanced is 0.
- alias: sec_4_2_3_example_no_rbsd
  label: "§4.2.3 example"
  grade: side result
  back_translation: |
    S = 10, breakpoints {1,2,3}, at least one unit: no design is a regular balanced design in
    the sense of Definition 6 with p = 1/2.
- alias: lemma_2
  label: "Lemma 2"
  grade: matched
  back_translation: |
    For 0 < r < S, N independent rows, each uniform over rows with exactly r ones (the law of a
    random permutation of x), form a regular design with every step a breakpoint and q = r/S.
- alias: lemma_3_counterexample
  label: "Lemma 3"
  grade: counterexample
  back_translation: |
    Stacking the row (1,1) on its complement (0,0) gives a matrix that is p-balanced for no p.
- alias: lemma_3_balanced
  label: "Lemma 3"
  grade: repair
  back_translation: |
    If every row of W-tilde has S/2 ones, then W-tilde stacked on 1 - W-tilde is 1/2-balanced.
- alias: lemma_3_regular
  label: "Lemma 3"
  grade: repair
  back_translation: |
    For S = 2r, r >= 1: rows of W-tilde independent and uniform over rows with r ones, stacked
    on their complements, form a regular design with every step a breakpoint and q = 1/2.
- alias: sec_4_2_3_sampler
  label: "§4.2.3 sampler"
  grade: matched
  back_translation: |
    For S = 2r, r >= 1, and any number of original rows: every supported draw of the stacked
    design is 1/2-balanced, the design is regular with every step a breakpoint and q = 1/2, and
    it is a regular balanced design in the sense of Definition 6.
- alias: sec_4_2_3_sampler_misses
  label: "§4.2.3 sampler"
  grade: side result
  back_translation: |
    N = 4, S = 4, w* with rows 1100, 0011, 1100, 0011. Under any law of the two original rows,
    with units 3 and 4 the complements of units 1 and 2, w* has probability 0; under the uniform
    design on 1/2-balanced matrices it has positive probability.
- alias: lemma_4_all_rows
  label: "Lemma 4"
  grade: matched
  back_translation: |
    In the stacked design with S = 2r, for every unit, both values b, and s >= j+1: the unit
    equals b on {s-j, ..., s} with probability C(r, j+1) / C(S, j+1).
- alias: lemma_4
  label: "Lemma 4"
  grade: side result
  back_translation: |
    In the stacked design with r ones per original row, for s >= j+1: an original row is all
    ones on {s-j, ..., s}, and a complement row is all zeros there, each with probability C(r,
    j+1) / C(S, j+1).
- alias: lemma_4_complement
  label: "Lemma 4"
  grade: side result
  back_translation: |
    In the same design, for s >= j+1, a complement row is all ones on {s-j, ..., s} with
    probability C(S-r, j+1) / C(S, j+1).
- alias: lemma_4_half_two
  label: "Display after Lemma 4"
  grade: matched
  back_translation: |
    In the stacked design with S = 2r, r >= 1, for every unit, both values b, and s >= 2:
    P(W_{s-1} = W_s = b) = (S-2) / (4(S-1)).
- alias: lemma_4_half_limit
  label: "Display after Lemma 4"
  grade: matched
  back_translation: |
    As S = 2r grows, (S-2)/(4(S-1)) tends to 1/4, and for each fixed j, C(r, j+1)/C(2r, j+1)
    tends to (1/2)^(j+1).
- alias: lemma_1_counterexample
  label: "Lemma 1"
  grade: counterexample
  back_translation: |
    S = 6, m = l = 2, K = 1, any N >= 1, B > 0, independent fair coins per unit and block. Among
    all choices of the second breakpoint, the program's only minimizer is {1,4}. Both {1,4} and
    {1,2} give regular designs. Under {1,4} the outcome Y = B, which meets the assumptions, has
    Var(tauhat_2) = 9B^2/(2N). Under {1,2} every outcome bounded by B has Var(tauhat_2) at most
    17B^2/(4N), which is smaller.
- alias: lemma_1_decomposition
  label: "Proof of Lemma 1"
  grade: matched
  back_translation: |
    If the rows of the design are independent, then for any Y and lag l, Var(tauhat_l) = (1/N^2)
    sum_n Var(ITEhat_n^(l)).
- alias: lemma_1_decomposition_fails
  label: "Proof of Lemma 1"
  grade: side result
  back_translation: |
    Two units, two steps, both rows equal to iid fair coins (Z_1, Z_2), Y = w_s, lag 1. The
    design is regular with q = 1/2, yet Var(tauhat_1) = 3 while (1/N^2) sum_n Var(ITEhat_n) =
    3/2. The units are not independent.
```

## Proof sketches

```yaml
- label: "Assumptions 1–3"
  sketch: |
    Assumption 1 is built into the outcome type, which depends only on the unit's own row. Given
    rows that agree at step `s`, `depends_only_now` splices them into a third row that equals
    the first up to `s` and the second afterwards, then applies non-anticipation and no
    carryover in turn.
- label: "Assumption 4"
  sketch: |
    `depends_only_window` uses the same splice: non-anticipation replaces the future of the
    first row by that of the second, and `m`-carryover then replaces the steps before `s − m`.
    It needs the step index to be at least `m`.
- label: "Theorem 1"
  sketch: |
    For each unit and step, `depends_only_now` makes the observed outcome equal the all-treated
    value on `W = 1` and the all-control value on `W = 0`, so each inverse probability term has
    the right mean (`E_ht`). The marginals in `(0, 1)` give the nonzero denominators, with
    `pi0_eq` for the control arm. Linearity over units and steps finishes (`E_tauHat_eq_tau`).
    The sentence on the standard error is treated under its own label.
- label: "Theorem 2"
  sketch: |
    For `m ≤ ℓ`, `depends_only_window` shows that on an all-ones or all-zeros window the outcome
    equals the all-treated or all-control value, and `E_ht` with a nonzero window probability
    gives each term's mean (`E_tauLagHat_eq_tauLag`, `E_tauLagHat_eq_tauLag_of_const`). The
    condition `m ≤ ℓ`, which §3.3 supplies, is needed: two fair coins, `Y` at step 2 equal to
    the step-1 assignment and lag 0 give mean 0 against a target of 1/2
    (`lag_below_m_counterexample`). Positive marginals do not give positive windows: the
    alternating design has both window probabilities zero for every lag of at least 1, so the
    printed estimator is undefined; with Lean's `x/0 = 0` it is identically 0 while the target
    is 1 (`alternating_counterexample`).
- label: "§3.3 lag zero"
  sketch: |
    The lag-0 window is the single step (`winSet_zero`), so window probabilities are the
    marginals and the burn-in set is every step. The two indicator forms agree case by case
    (`iteLagHat_zero`, `tauLagHat_zero`).
- label: "Theorems 1–2 variance estimator"
  sketch: |
    With one time assignment for all units and identical outcomes, the unit estimates are equal
    on every draw, so `σ̂² = 0` (`sig2_eq_zero_of_eq`), while enumeration over the time
    assignments gives variances 1/4 (`S = 2`, lag 0) and 5/9 (`S = 4`, lag 1) for every number
    of units. In general `E_sig2_sub_Var` expands the sum of squared deviations and the variance
    of the mean: the bias is the spread of the unit means minus the off-diagonal covariances,
    over `N(N − 1)`. Independent rows make the covariances zero (`Cov_iteLagHat_ne`), so the
    bias is nonnegative (`conservative_independent_rows`, `conservative_independent_rows_lag`).
- label: "§5 conservative variance estimator"
  sketch: |
    With independent rows each unit estimate depends on its own row, so the covariances vanish
    (`Cov_prodDesign_ne`) and the bias identity is nonnegative (`sig2_conservative`,
    `conservative_independent_rows`), at every lag (`conservative_independent_rows_lag`). The
    claim fails for dependent rows: in the complement design with 2 units, 4 steps and 2 treated
    steps, with each unit's outcome nonzero only at one treated step, enumeration through
    `E_comp4` gives a mean variance estimate of 1/48 against a variance of 1/24
    (`complement_anticonservative_four`).
- label: "Definition 4"
  sketch: |
    A definition: breakpoints containing the first step, block probabilities in `(0, 1)`,
    matching marginals at breakpoints, and constancy between breakpoints on the support. It
    requires no independence.
- label: "Definition 5"
  sketch: |
    A definition: every row has `pS` ones and every column `pN` ones.
- label: "Definition 6"
  sketch: |
    A definition: the law of a draw from some regular design with constant weight `p`,
    conditioned on the event that the matrix is `p`-balanced, which must have positive
    probability.
- label: "Coin sampler after Definition 4"
  sketch: |
    Each unit's row copies one coin per block, so its value at a step is the coin at the start
    of the block (`blockStart`). The value is constant until the next breakpoint, and the coin
    at a breakpoint `k` has mean `q_k` (`pi1_coinSampler`); this is regularity
    (`isRegular_coinSampler`). All coins can agree, so both constant matrices have positive mass
    (`coinSampler_const_pos`), every window probability is positive (`piL_pos_of_const`), and
    the corrected Theorem 2 applies (`E_tauLagHat_coinSampler`).
- label: "Remark after Definition 4"
  sketch: |
    The alternating design `W_s = Z xor (s mod 2)` has every marginal 1/2 (`pi1_altDesign`).
    With every step a breakpoint, regularity asks only for that (`isRegular_univ`), so a
    cyclical design is regular (`altDesign_regular`). No two neighbouring steps agree, so both
    window probabilities are zero for every lag of at least 1 and the lagged estimator is
    undefined (`alternating_counterexample`). Under the coin sampler both sentences of the
    remark are true.
- label: "Remark after Definition 5"
  sketch: |
    Swapping two rows preserves balance (`Balanced.perm`), so all units have the same number of
    balanced matrices treating them at step `s`. Summing over units and using the column sum
    gives marginal `p` (`bsd_marg`), and `isRegular_univ` then gives regularity (`bsd_regular`).
- label: "§4.2.3 example"
  sketch: |
    Under the breakpoints `{1, 2, 3}` a supported row is constant from step 3 on
    (`IsRegular.const_chain`), so its count of ones is `a + b + 8c` with `a, b, c` in `{0, 1}`,
    never 5 (`row_count_ne_five`). Hence a draw is balanced with probability 0
    (`paper_example_rbsd_empty`). Definition 6 conditions on an event of positive probability,
    so no design meets it (`not_isRBSD_paper_example`).
- label: "Lemma 2"
  sketch: |
    The design is defined as independent uniform rows with `r` ones, which is the law of stacked
    random permutations (checked in Python only). The product structure reduces a marginal to
    one row (`E_permDesign_row`), where complete randomization gives `r/S` (`crdOn_prob`), and
    `isRegular_univ` finishes. Conversely regularity forces `0 < r < S`
    (`pos_lt_of_isRegular_permDesign`), weaker than the paper's condition.
- label: "Lemma 3"
  sketch: |
    Stacking the all-ones row on its complement gives row counts 2 and 0, so no `p` balances it
    (`not_balanced_stack_ones`). If every row of the half matrix has `S/2` ones, so does every
    complement row, and each column has one 1 per pair (`balanced_half_stack`). With Lemma 2
    rows both halves have marginal 1/2, computed with `E_crdOn_not` for the complements
    (`isRegular_compDesign_half`).
- label: "§4.2.3 sampler"
  sketch: |
    With `2r = S` every original row has `S/2` ones, so every supported draw is balanced
    (`balanced_of_compDesign_half`), and the design is regular (`isRegular_compDesign_half`).
    The balance event has probability one, so conditioning on it returns the same law, and the
    design is its own witness for Definition 6 (`isRBSD_compDesign_half`). The law is not the
    uniform one: units `n` and `n + N/2` never agree at any step (`stack_ne_of_eq`), so the
    balanced matrix 1100, 0011, 1100, 0011 is never drawn (`complement_sampler_misses_four`).
- label: "Lemma 4"
  sketch: |
    The probability of a run in one row is the probability that complete randomization treats a
    set of `j + 1` steps, `C(r, j+1)/C(S, j+1)` (`crd_all_true`, `card_winSet`,
    `crdMom_eq_choose`). A run in a complement row is the opposite run in the original row, and
    a run of zeros there is a run of ones under complete randomization of the other `S − r`
    steps (`E_crdOn_not`). With `2r = S` the two counts are equal, so one formula covers every
    row and both values (`piL_compDesign_half`).
- label: "Display after Lemma 4"
  sketch: |
    Apply the run probability to a two-step window and the second complete-randomization moment
    (`crdMom_two`) with `S = 2r`, then simplify (`piL_compDesign_half_two`). For the limits,
    write the binomial ratio as a ratio of falling factorials, a product of `j + 1` factors that
    each tend to 1/2 (`tendsto_window_prob`).
- label: "Lemma 1"
  sketch: |
    At `S = 6`, `m = 2`, `K = 1` the program's objective is `4((s_1 − 1)² + (7 − s_1)²)`, and
    checking the five choices gives `s_1 = 4` as its only minimizer. Independent units reduce
    the variance to a per-unit average, and four equally likely coin pairs give each unit's
    estimate as signed sums of outcomes. With breakpoints `{1, 4}` and `Y ≡ B` the variance is
    `9B²/(2N)` (`Var_iteLag_twoCoin_three`). With `{1, 2}` the bound `|Y| ≤ B` on each sum gives
    at most `17B²/(4N)` for every outcome (`Var_iteLag_twoCoin_one_le`). So the program's design
    has a larger worst case (`breakpoint_program_counterexample`).
- label: "Proof of Lemma 1"
  sketch: |
    The estimator is the average of the unit estimates, so its variance is a double sum of
    covariances over `N²`. With independent rows each unit estimate depends on its own row and
    the off-diagonal terms vanish (`Cov_iteLagHat_ne`, `Var_tauLagHat_of_independent_rows`).
    Definition 4 does not give the independence: two units sharing one pair of fair coins form a
    regular design, and with `Y = W` and lag 1 the variance is 3 while the per-unit sum gives
    3/2 (`var_decomposition_counterexample`).
```
