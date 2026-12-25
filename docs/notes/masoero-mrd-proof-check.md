# Proof check: Masoero, Vijaykumar, Richardson, McQueen, Rosen, Burdick, Bajari & Imbens, "Multiple Randomization Designs: Estimation and Inference with Interference" (arXiv:2112.13495v4)

Lean: `ExperimentLib/Papers/MasoeroEtAl/` (namespace `ExperimentLib.MasoeroEtAl`):
`Setting.lean`, `Moments.lean`, `Estimators.lean`, `VarianceEstimator.lean`, `Bounds.lean`,
`Appendix.lean`, `Witness.lean`, `Paper.lean`. Sorry-free; `scripts/axcheck.sh MasoeroEtAl`
passes for all 50 aliases and their witnesses (`propext`, `Classical.choice`, `Quot.sound` only). Built by the
`ExperimentLib.Papers.MasoeroEtAl.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_masoero_mrd.py` (24 exact-arithmetic enumeration tests). Source: arXiv v4
(the latest of four versions), LaTeX in `~/data/experiment-lib/papers/2112.13495/src`, released
under the arXiv non-exclusive distribution license 1.0, so `formalPapers := .ineligible`.
Linear: JRN-701.

Read from: LaTeX source (arXiv source of 2112.13495 in `~/data/experiment-lib/papers/2112.13495/src`, recorded
above as v4). The paper outline below was added on 2026-12-25 from the same source.

## Summary

The finite-sample core of the paper holds: under local interference and the simple multiple
randomization design (SMRD), the type estimators `Ȳ̂γ` are unbiased (Lemma 4.1, Theorem 4.2),
their variances are as in Lemma A.7, and their covariances are as in Theorem A.9. Five printed
results are false, and two of them are the ones a practitioner would use to build confidence
intervals.

1. **Theorem 4.3 (main text) drops a factor 2** on the interaction term. It prints
   `ν^B ζ^B + ν^S ζ^S + ν^B ν^S ζ^{BS}`; the covariance is
   `ν^B ζ^B + ν^S ζ^S + 2ν^B ν^S ζ^{BS}`, which is what the appendix restatement (Theorem A.9)
   says and what the proof derives. A single treated cell in a `4 × 4` SMRD with
   `I_T = J_T = 2` has `Var(Ȳ̂tt) = 3/256`; the printed formula gives `5/512`. Severity major:
   a reader computing variances from the main text gets them wrong whenever `Σ^{BS} ≠ 0`.
2. **The variance estimator of Theorem 4.4 is biased downward.** The two correction terms divide
   the residual sums `R̂^B = (1/(I_γ J_γ))∑∑(y − r̂ᵢ)²` and `R̂^S` by
   `(J − 1)(J_γ − 1)/(J − J_γ)` and `(I − 1)(I_γ − 1)/(I − I_γ)`. Unbiasedness needs `J` and
   `I` in place of `J − 1` and `I − 1`: the proof's own variance of a sample row mean (in the
   proof of Theorem A.16, via Lemma A.10) has the factor `(J − J_γ)/(J (J_γ − 1))`. With the correction,
   `E[Σ̂(γ)] = Var(Ȳ̂γ)` exactly, whenever `I_γ, J_γ ≥ 2`. The theorem does not restate that
   hypothesis, but the design section imposes it (`1 < I_T < I − 1` and `1 < J_T < J − 1`);
   `E_sigmaHat`, `thm_4_5`, and the Lemma A.18 results assume it. As printed,
   `E[Σ̂(γ)] = Var(Ȳ̂γ) − biasB E[R̂^B] − biasS E[R̂^S] ≤ Var(Ȳ̂γ)`, with
   `biasB = α^B/(1 − α^B) · (J − J_γ)/(J(J − 1)(J_γ − 1)) > 0` and `biasS` symmetric. A single
   column table `y_ij = 1{j = j₀}` gives `E[R̂^B] = (J_γ − 1)/(J J_γ) > 0`, so the bias is strict
   in every SMRD with `I_γ, J_γ ≥ 2`, for every such type (`4 × 4`, `I_T = J_T = 2`: `5/96` against `1/16`). The
   journal branch of the source (`\else`) has `J` and `I`, but flips the sign of the seller
   correction. Severity major: the printed estimator is anti-conservative.
3. **Theorem 4.5 holds only for the corrected estimator.** With the corrected `Σ̂`,
   `E[2(Σ̂(ib) + Σ̂(cc))] = 2(Var Ȳ̂ib + Var Ȳ̂cc) ≥ Var(Ȳ̂ib − Ȳ̂cc)` because
   `Var Ȳ̂ib + Var Ȳ̂cc + 2 Cov ≥ 0`. With the printed `Σ̂`, outcomes `1{j = j₀}` under `ib` and
   `−1{j = j₀}` under `cc` make `Ȳ̂cc = −Ȳ̂ib`, so the bound is tight and the printed bias breaks
   it: in a `4 × 4` SMRD with `I_T = J_T = 2`, `E[V̂^hi] = 5/24` against `Var = 1/4`. The proof
   also writes a product where the AM–GM step needs a sum (nit). Severity moderate.
4. **The general conservative estimator of Lemma A.18 (eq. (15) in §4.4) is not
   conservative.** It is `∑ β_γ² Σ̂_γ + ∑_{γ≠γ'} β_γ β_γ' (Σ̂_γ + Σ̂_γ')`. Young's inequality
   bounds `2β_γβ_γ' Cov` by `|β_γ β_γ'|(V_γ + V_γ')`, with absolute values; the printed formula
   keeps the sign. For the average treatment effect `β = (−1, 0, 0, 1)` its expectation is
   `−(Var Ȳ̂cc + Var Ȳ̂tt)` (ordered pairs) or `0` (unordered pairs), both below `Var(τ̂)` when
   `Var Ȳ̂tt > 0`. The paper is ambiguous between the two readings (its general variance formula
   writes `2∑_{γ≠γ'}`); Lean proves both fail: with the
   `Σ̂` printed in Theorem 4.4 (`lemma_A_18_printed_false`, a single treated column), with the
   corrected `Σ̂` (`lemma_A_18_false`), and with unordered pairs (`lemma_A_18_unordered_false`). With the corrected `Σ̂`, a single treated cell in the `4 × 4` SMRD gives `E = −3/256` and
   `Var(τ̂) = 3/256`. A conservative replacement is `(∑|β_γ|)(∑|β_γ| Σ̂_γ)`, since
   `Var(∑ c_γ X_γ) ≤ (∑|c_γ|)(∑|c_γ| Var X_γ)`; Lean proves it for every `β`. Theorem 4.7
   (consistency of this estimator) inherits the problem: its normalization by
   `E[V̂^hi]` presumes a positive expectation. Severity major.
5. **Lemma A.8 misprints three of its six pairwise covariances.** `(tt, is)` has `I` where
   `I − 1` belongs in the interaction coefficient; `(ib, cc)` gives the seller term the wrong
   sign and the inverse ratio (`−J_C/(2J_T(J − 1))` for `+J_T/(2J_C(J − 1))`), and the
   interaction coefficient has the inverted ratio too (its sign is right); `(is, cc)` has
   `I_C/I_T` for `I_T/I_C` in the buyer and interaction terms (visible only when
   `I_T ≠ I − I_T`). The other three pairs are right, and Theorem A.9 states all six
   correctly. For `(ib, cc)` with a single-column table in a `5 × 6` SMRD (`I_T = 2`,
   `J_T = 4`) the printed covariance is `−1/72` and the true one `1/18`. Lean refutes all three
   misprints: `(ib, cc)` with a single-column table (printed negative, true positive), `(tt, is)`
   with a single-cell table (true strictly below printed), and `(is, cc)` with a single-row
   table whenever `I_T ≠ I − I_T`. The Python mirror checks all six printed entries against
   enumeration (`test_lemma_A8_all_printed_entries`). The proof also juggles signs between lines
   (nit). Severity moderate.

Minor findings, verified by hand:

- **Lemma A.1** restates Lemma 3.5 for `w, w' ∈ {0,1}^{I×J}`; the appendix's standing restriction to
  one conjunctive SMRD supplies the equal numbers of selected buyers and sellers. The proof argues
  the converse: it shows that the local-interference conditions imply equal types, where the claim
  needs that equal types imply the conditions. Lean proves the statement. Severity minor.
- **Example 2.5.** The intermediate first-order condition `q_i = ∑_j r y_ij` should read
  `q_i = r ∑_j (m_ij + η w_ij)`. The final revenue formula is right and satisfies local
  interference, and so does the profit formula (both proved). Severity minor.
- **Lemma A.4** defines the error terms with `1/I_T` and the demeaned `D` for every type, which is
  right only for `tt` (the others need `1/I_C`, `1/J_C` and `−D`). Part (c) is stated for
  `γ ≠ γ'` but used for `γ = γ'`. Severity minor; not formalized (Lemma A.2 is, and the Lean
  covariance proof does not need A.4).
- **Lemma A.14** prints `J ∑ⱼ (x̄ⱼ − x̄)²` for `I ∑ⱼ (x̄ⱼ − x̄)²` (nit; proved corrected, with a
  counterexample to the printed form when `I ≠ J` and `J ≥ 2`).
- **Lemma A.13**'s proof uses the sample mean where the population mean is meant in `B^S`; **Lemma
  A.15**'s proof drops a square in one line; the proof of **Theorem A.16** writes `binom(J_γ, J)` for
  `binom(J, J_γ)` and puts the population column mean inside the sample estimator. All nits.
- **Definition 3.1.** The text credits exchangeability, condition (i), with ruling out designs that put
  probability one on one assignment. Condition (i) alone does not (a point mass on the all-zero matrix
  is exchangeable); the codomain `[0,1)`, or condition (ii) with `ω ∈ (0,1)`, does. Nit.
- **§4.1** writes the seller spillover `τ^S_spill` with the buyer symbol (nit, not a numbered
  result).

Not errors: Lemmas A.3, A.7, A.10, A.11 and Theorem A.9 are right as printed.

## Paper outline

Statements are extracted by script, by line range, from the `.tex` files under `src/content/` of
the arXiv source. TeX comments and inactive branches (`\iffalse`, the `\else` side of
`\ifarxiv`, and the `\ifresponse` side) are left out, macros are left as printed, and `[...]`
marks a jump between ranges. Theorem numbers are those of a local compile of the source
(`build/ArXivMain.aux`). Entries with a label that `Paper.lean` does not tag are definitions and
standing assumptions that the tagged results use. This block was added on 2026-12-25, after the
Lean existed, from the same source as the proof check.

```yaml
estimand: "tau(beta) = sum over gamma of beta_gamma ybarbar_gamma, the linear combination of the population type means under local interference"
settings:
  "finite population":
    random: "nothing; these are conditions on the potential outcomes"
    fixed: "I buyers, J sellers, potential outcomes y_ij(w)"
    law: "none; a deterministic statement about the outcome model"
    results: ["Potential outcomes", "Assumption 2.1", "Assumption 2.2", "Assumption 2.3", "Assumption 2.4", "Example 2.5", "Lemma A.14"]
  "designs":
    random: "the assignment matrix W"
    fixed: "I, J and the potential outcomes"
    law: "an MRD (exchangeable, fixed treated fraction); the SMRD draws I_T buyers and J_T sellers uniformly and independently and treats the pairs with both selected"
    results: ["Definition 3.1", "Definition 3.2", "Remark 3.3", "Definition 3.4", "Types", "Lemma 3.5", "Lemma A.1", "Appendix A standing setup"]
  "SMRD finite sample":
    random: "the buyer and seller selections"
    fixed: "potential outcomes y_ij(gamma), I, J, I_T, J_T"
    law: "SMRD under local interference"
    results: ["§4 Notation", "§4.1 Estimands", "§4.2 Estimator", "Lemma 4.1", "Theorem 4.2", "§4.3 Population variances", "§4.3 Weights", "Theorem 4.3", "§4.4 Sample quantities", "Theorem 4.4", "Young estimator, eq. (15)", "Theorem 4.5", "§A.1 Deviations", "Lemma A.2", "Lemma A.3", "Lemma A.4", "Lemma A.5", "Theorem A.6", "Lemma A.7", "Lemma A.8", "Theorem A.9", "§A.4 Sample quantities", "Lemma A.11", "Lemma A.12", "Lemma A.13", "Lemma A.15", "Theorem A.16", "Theorem A.17", "Lemma A.18"]
  "single population":
    random: "the treated index set"
    fixed: "I units with potential outcomes y_i(cc), y_i(tt)"
    law: "complete randomization of I_tt of I units, 2 <= I_tt <= I-2"
    results: ["Lemma A.10"]
  "asymptotic":
    random: "the SMRD assignments"
    fixed: "a sequence of finite populations with I, J to infinity"
    law: "SMRDs satisfying Assumption 4.6"
    results: ["Assumption 4.6", "Theorem 4.7", "Theorem A.19", "Lemmas A.20–A.26"]
  "CLT":
    random: "the SMRD assignment, the seller part written as a uniform permutation Pi"
    fixed: "one finite population and design"
    law: "SMRD under Assumption 4.6; a nonasymptotic bound"
    results: ["Theorem 4.8", "Remark 4.9", "Appendix B"]
results:
  - label: "Potential outcomes"
    kind: "definition"
    source: "own"
    statement: |
      In our generic {\buyer}-{\seller} example, one of the populations consists of  $I$ {\buyer}s, indexed  by $i~\in~\mmi~:=~\{1,\ldots,I\}$. The {\buyer}s interact with members of the second population, consisting of $J$ {\seller}s indexed by $j\in\mmj:=\{1,\ldots,J\}$.
      Over a fixed period of time, say a week or a month, we measure for each {\buyer-\seller} pair an outcome metric of engagement $Y_{ij}$ (\eg, the amount of money paid by {\buyer} $i$  to {\seller} $j$).
      The experimenter performs an intervention at the level of the {\buyer}-{\seller} pair $(i,j)$, via the randomized treatment assignment $W_{ij} \in \{\cc,\ct\}$.
      Critically, the treatment might not be offered to all buyers who interact with a particular seller, nor to all sellers for any given buyer. Let $\bw \in \{\wc, \wt\}^{I \times J}$ denote a random $I\times J$ matrix of treatment assignments with typical element $W_{ij}\in\{\wc,\wt\}$, and $\bww$ a realization of this matrix.
      We adopt the potential outcome framework \citep[see e.g.,][]{fisher1937design, neyman1923, imbens2015causal}: for each value ${\bww}$ of the $I \times J$ assignment matrix, $y_{ij}({\bf w})$ is the corresponding potential outcome for unit $(i,j)$, which is non-stochastic.
    inherits: []
    depends_on: []
    readings: []
  - label: "Assumption 2.1"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Strong No-Interference]\label{sutva}
      Potential outcomes satisfy the strong no-interference assumption if
      $y_{ij}(\bww)=y_{ij}(\bww')$,
      for all $(i,j)$ such that $w_{ij}=w'_{ij}$.
      \end{assumption}
    inherits: []
    depends_on: ["Potential outcomes"]
    readings: []
  - label: "Assumption 2.2"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[No-Interference for {\Buyer}s] \label{assp:no_buyer_interference}
      Potential outcomes satisfy the no-interference for {\buyer}s assumption if
      $y_{ij}(\bww)=y_{ij}(\bww')$
      for all $(i,j)$ such that
      $w_{ij'}=w'_{ij'}$ for all $j' \in \mmj$.
      \end{assumption}
    inherits: []
    depends_on: ["Potential outcomes"]
    readings: []
  - label: "Assumption 2.3"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[No-Interference for {\Seller}s] \label{assp:no_seller_interference}
      Potential outcomes satisfy the no-interference for {\seller}s assumption if
      $y_{ij}(\bww)=y_{ij}(\bww')$
      for all $(i,j)$ such that
      $w_{i'j}=w'_{i'j}$ for all $i' \in \mmi$.
      \end{assumption}
    inherits: []
    depends_on: ["Potential outcomes"]
    readings: []
  - label: "Assumption 2.4"
    kind: "assumption"
    source: "own"
    statement: |
      \begin{assumption}[Local Interference]\label{sutva_local}
      Potential outcomes satisfy the local interference assumption if
      $y_{ij}(\bww)=y_{ij}(\bww')$,
      for any pair $(i,j)$,  such that (a) the assignments for the pair $(i,j)$ coincide, $w_{ij} = w'_{ij}$, (b) the fraction of  treated {\seller}s for  {\buyer} $i$ coincide under $\bww$ and $\bww'$,
      and (c) the fraction of treated {\buyer}s for  {\seller} $j$ coincide under  $\bww$ and $\bww'$.
      \end{assumption}
    inherits: []
    depends_on: ["Potential outcomes"]
    readings:
      - choice: "fractions or counts"
        reading: "the fractions of treated pairs in row i and column j, equivalently the counts for fixed I and J"
        evidence: "I and J are fixed, so each fraction determines the count"
  - label: "Example 2.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}\label{example:strategic-local-interference} \normalfont
      Consider a two-sided platform where content creators $i ~\in~ [I]$ and advertisers $j \in [J]$ interact.
      Each content creator $i$ produces corresponding content with score $q^c_i$, and each advertiser places ads with corresponding advertisement quality $q^a_j$.
      In this model, each creator-advertiser pair generates revenue $y_{ij}$. In the absence of any intervention, revenue generated by $(i,j)$ is given by
      \[
      y_{ij} = m_{ij} \{q^c_i + q^a_j\},
      \]
      where the (fixed) scalar factor $m_{ij} \in \mathbb{R}$ reflects the compatibility between $i$ and $j$ (e.g., footwear ads might have higher compatibility with content produced by a creator focusing on sports).
      Creators and advertisers are compensated by the platform according to a contract: for each pair $(i,j)$, creator $i$ is compensated $r^c_i y_{ij}$ and advertiser $j$ is compensated $r^a_j y_{ij}$, and the platform keeps $(1 - r^c_i - r^a_j)y_{ij}$; the platform negotiates $r^c_i$, $r^a_j$ with each creator and advertiser.
      In practice, generating high-quality content requires costly effort. In particular, we suppose that both creators and advertisers maximize their total compensation minus the cost of effort:
      \[
      U^c_i =
      \left(
      \sum_{j=1}^J r^c_i y_{ij}
      \right)
      -
      \frac{(q^c_i)^2}{2},
      \qquad\text{and}\qquad
      U^a_j =
      \left(
      \sum_{i=1}^I r^a_j y_{ij}
      \right)
      -
      \frac{(q^a_j)^2}{2}.
      \]
      In the static Nash equilibrium, each creator and advertiser solves the maximization problem treating the other agents' inputs $q_{i}^c, q_j^a$ as fixed and known. This leads to the equilibrium actions
      \[
      q_i^c = \sum_{j=1}^J r^c_i y_{ij}, \quad\text{and}\quad q^a_j =  \sum_{i=1}^I r^a_j y_{ij}.
      \]
      The platform hosting the content creators and advertisers tests the impact of a subsidy via a binary intervention $\bww$ affecting the revenue as follows:
      \[
      y_{ij}(\bww) = (m_{ij} + \eta w_{ij})\{q^c_i(\mathbf{w}) + q^a_j(\mathbf{w})\}.
      \]
      Here, for $\eta \in \mathbb{R}$, the factor $\eta w_{ij} \in\{0,\eta\}$ represents an extra incentive paid by the platform ($\eta$ is the incentive, and $w_{ij}$ is a binary treatment variable).
      Notice that each agent's incentives depends on the average treatment status of their interactions. This influences their action, which creates precisely a local interference structure. At Nash equilibrium, the revenue $y_{ij}$ and profit $\pi_{ij}$ both satisfy local interference; they are given by
      \begin{equation}
      \begin{split}
      y_{ij}(\bww)
      &= (m_{ij} + \eta w_{ij})
      \left[
      Jr^c_i\left( \bar m^c_i+\eta\bar w^c_i \right)
      +Ir^a_j\left( \bar m^a_j+\eta\bar w^a_j\right)
      \right], \\
      \pi_{ij}(\bww)
      &= \{(1 - r_i^c - r_j^a)m_{ij} - ( r_i^c + r_j^a)\eta w_{ij})\}
      \left[
      Jr^c_i\left(\bar m^c_i+\eta\bar w^c_i)\right)
      +Ir^a_j\left(\bar m^a_j+\eta\bar w^a_j\right)
      \right],
      \end{split}
      \label{eq:potential-outcomes-local-interference}
      \end{equation}
      where $\bar w^c_i = \frac{1}{J}\sum_{j'=1}^J w_{ij'}$, and $\bar m^c_i ~=~ \frac{1}{J}\sum_{j'=1}^J m_{ij'}$  and $\bar m^a_j$, $\bar w^a_j$ are defined symmetrically.
      \end{example}
    inherits: []
    depends_on: ["Assumption 2.4"]
    readings:
      - choice: "which parts are claimed"
        reading: "that y_ij and the profit pi_ij both satisfy Assumption 2.4; the equilibrium formulas are how the two are obtained"
        evidence: "the example states that the revenue and profit both satisfy local interference"
  - label: "Definition 3.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Multiple Randomization Designs]\label{def:MED}
      A Multiple Randomization Design (MRD) is a probability distribution over $\mmw$, $p:\mmw\mapsto [0,1)$, such that
      \begin{inumerate}
      \item \label{s3d1-1} $p(\cdot)$ is row and column exchangeable, and
      \item \label{s3d1-2} there exists  $\ooww\in(0,1)$ such that for any $\bm{w} = (w_{ij}) \in \{0,1\}^{I \times J}$ in the support of $p$,
      \end{inumerate}
      \[
      \frac{1}{IJ}\sum_{i=1}^I\sum_{j=1}^J \been({w_{ij}=\wt})=\ooww.
      \]
      \end{definition}
      Note that a probability distribution $p(\cdot)$ over matrices $\mathbf{w}$ is said to be row (or column) exchangeable if, under $p(\cdot)$, any two assignments which differ by a permutation of the rows (or columns) are assigned the same probability. By imposing exchangeability of $p(\cdot)$ through \cref{def:MED}\ref{s3d1-1} we rule out the possibility of degenerate experiments in which a single value $\bww$ has probability one.
      Condition \ref{def:MED}\ref{s3d1-2} ensures that all assignments with positive probability have the same fraction $\ooww$ of treated {\buyer}-{\seller} pairs. It is not strictly necessary, but it helps us to derive exact finite-sample results in \cref{sec:estimation}, clarifying what can be learned without  large sample approximations.
    inherits: []
    depends_on: ["Potential outcomes"]
    readings:
      - choice: "which condition excludes degenerate designs"
        reading: "the text attributes it to condition (i), exchangeability; the codomain [0,1) and omega in (0,1) also matter"
        evidence: "the sentence after the definition refers to label s3d1-1, which is item (i)"
  - label: "Definition 3.2"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Homogeneous and Inhomogeneous Experiences]
      Assignment ${\bf w}$ induces a homogeneous experience for {\buyer}\ $i$ if $\owwi\in\{0,1\}$, and an inhomogeneous experience for {\buyer}\ $i$ if $\owwi\in(0,1)$.
      Similarly, it induces a homogeneous experience for {\seller} $j$ if $\owwj\in\{0,1\}$ and an inhomogeneous experience for {\seller} $j$ if $\owwj\in(0,1)$.
      \end{definition}
    inherits: []
    depends_on: []
    readings: []
  - label: "Remark 3.3"
    kind: "definition"
    source: "own"
    statement: |
      \begin{remark}
      A related experimental design is that of staggered adoption, or the ``stepped wedge'' design. There, units are assigned to the treatment at different points in time, but once assigned to the treatment they never exit. See
      \citet{athey2022design,
      hemming2015stepped} for analyses of these experiments, and
      \citet{xiong2023optimal} for optimal design.
      \end{remark}
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 3.4"
    kind: "definition"
    source: "own"
    statement: |
      To accomplish this goal, we randomize {\buyer}s and {\seller}s separately: we select at random $I_T$ buyers, with $1< I_T < I-1$ and assign them $W_i^{\rb}=1$. For the remaining \buyers, $W_i^{\rb}=0$, so that we have a {\buyer}-assignment random vector $\bm{\vec{W}}^{\rb} \in \{0,1\}^I$ with $\sum_i W_i^{\rb} = I_T$. Symmetrically, we select $J_T$ \sellers\ at random, with $1<J_T<J-1$ and assign them $W_j^{\rs} = 1$. The remaining sellers are assigned $W_j^{\rs} = 0$, yielding a {\seller}-assignment random vector $\bm{\vec{W}}^{\rs} \in \{0,1\}^J$ with $\sum_j W_j^{\rs} = J_T$.
      Then the assignment for the  pair $(i,j)$ is a function of the {\buyer} and {\seller} assignments $W_i^{\rb}$ and $W_j^{\rs}$.
      \begin{definition}[Simple Multiple Randomization Designs] \label{smrd}
      Given a population of $I$ buyers and $J$ sellers, a  Simple Multiple Randomization Design (SMRD) is an MRD in which, for fixed proportions $p^{\rb} = I_T/I \in (0,1)$ and $p^{\rs} = J_T/J \in (0,1)$, we randomly assign to each buyer $W_i^{\rb} \in \{0,1\}$ such that $\sum_{i} W_{i}^{\rb} = I_T$, and independently randomly assign each seller $W_j^{\rs} \in \{0,1\}$ such that
      $\sum_{j} W_j^{\rs} = J_T$.
      \revision{The pair $(i,j)$ is exposed to treatment via
      \begin{equation}
      W_{ij}=
      \begin{cases}
      \wt &\mbox{ \rm{if} } \min\left(w^\rb,w^\rs\right) = 1, \\
      \wc &\mbox{ \rm{otherwise}}.
      \end{cases}\label{eq:conjunctive}
      \end{equation}
      }
      \end{definition}
    inherits: []
    depends_on: ["Definition 3.1"]
    readings:
      - choice: "range of I_T and J_T"
        reading: "2 <= I_T <= I-2 and 2 <= J_T <= J-2"
        evidence: "the sentence before the definition selects I_T buyers with 1< I_T < I-1 and J_T sellers with 1<J_T<J-1; the definition itself only says the proportions lie in (0,1)"
  - label: "Types"
    kind: "definition"
    source: "own"
    statement: |
      In these SMRDs, the pairs of binary values  $(w^\rb_i,w^\rs_j)$ induce  four assignment types of {\buyer}-{\seller}  pairs (each type identified by a different color in the  assignment matrix \eqref{eq:smrd}):
      \begin{align} \label{eq:types}
      \type_{ij}=
      \begin{cases}
      \ccc &\mbox{ if } w^\rb_i=0,w^\rs_j=0 \; ({\rm so}\ w_{ij}=0), \\
      \icb &\mbox{ if } w^\rb_i=1,w^\rs_j=0 \; ({\rm so}\ w_{ij}=0), \\
      \ics &\mbox{ if } w^\rb_i=0,w^\rs_j=1\; ({\rm so}\ w_{ij}=0), \\
      \ctt &\mbox{ if } w^\rb_i=1,w^\rs_j=1 \; ({\rm so}\ w_{ij}=1).
      \end{cases}
      \end{align}
      Here, $\ccc$ is ``homogeneous control'', $\icb$ ``inhomogeneous {\buyer} control'', $\ics$ ``inhomogeneous {\seller} control'', and $\ctt$ ``treated''. Consistent with \cref{eq:conjunctive}, $w_{ij}=\ct$ if ${\type_{ij}=\ctt}$ and $w_{ij}=\cc$ otherwise. The values $w^\rb_i$ and $w^\rs_j$ can be inferred from the assignment matrix $\bww$, hence the type can be inferred from the assignment matrix, $\type_{ij}=\type_{ij}(\bww)$.
    inherits: []
    depends_on: ["Definition 3.4"]
    readings: []
  - label: "Lemma 3.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:local_interference}
      For $\bww, \bww'$ consistent with an SMRD and assuming that potential outcomes satisfy local interference (\cref{sutva_local}), potential outcomes can be written as a function of the assignment types only: for $\bww, \bww'$ it holds that
      \[
      \type_{ij}(\bww)=\type_{ij}(\bww')
      \Rightarrow
      y_{ij}(\bww)=y_{ij}(\bww').
      \]
      \end{lemma}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Types"]
    readings:
      - choice: "what consistent with an SMRD means"
        reading: "w and w' are both assignments of one SMRD, with the same I_T and J_T"
        evidence: "types are defined only for the assignments of an SMRD, which fixes I_T and J_T"
  - label: "§4 Notation"
    kind: "definition"
    source: "own"
    statement: |
      In what follows, for a given type $\type$, we let $I_\type$ ($J_\type$) denote the number of \buyers\ $i$ (\sellers\ $j$) for which there is at least one pair $(i,j)$ such that $\type_{ij} = \type$.
      For example, in the assignment of \cref{eq:smrd}, $I_\type=2$  and $J_\type=4$ for all $\type \in \types$.
      This is because the first two \buyers have pairs exposed to $\ccc, \ics$ (so that $I_\cc = I_\ics = 2$) and the last two have pairs exposed to $\icb, \ctt$ (so that $I_\icb = I_\ctt = 2$). A symmetric argument holds for sellers.
      Moreover, whenever we consider an SMRD for which local interference holds,
      we leverage \cref{lemma:local_interference} and --- with some abuse of notation --- write $y_{ij}(\type)$ instead of $y_{ij}(\bww)$.
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Lemma 3.5"]
    readings: []
  - label: "§4.1 Estimands"
    kind: "definition"
    source: "own"
    statement: |
      Define the population averages by type:
      \begin{equation}
      \meanpopulation{\type} :=\frac{1}{IJ}\sum_{i=1}^I\sum_{j=1}^J y_{ij}(\type),\; \text{for}\;  \type \in \types. \label{eq:meantypepopulation}
      \end{equation}
      For $\coefvec = [\beta_{\ccc},\beta_{\icb}, \beta_{\ics},\beta_{\ctt}]^\top$, we consider causal estimands that can be written as linear combinations of the $ \meanpopulation{\type} $  defined in \cref{eq:meantypepopulation}:
      \begin{equation}
      \tau(\coefvec) :=
      \beta_{\ccc}\meanpopulation{\ccc} +
      \beta_{\icb}\meanpopulation{\icb} +
      \beta_{\ics}\meanpopulation{\ics} +
      \beta_{\ctt}\meanpopulation{\ctt}. \label{eq:causal_estimands}
      \end{equation}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4 Notation"]
    readings: []
  - label: "§4.2 Estimator"
    kind: "definition"
    source: "own"
    statement: |
      Define the realized counterpart of the population average of the  {\buyer}-{\seller} pairs by type introduced in \cref{eq:meantypepopulation}:
      \begin{equation}
      \meanestimate{\type} := \frac{1}{I_{\type}J_{\type}}\sum_{i=1}^I\sum_{j=1}^J  y_{ij}(\type)\been({\Type_{ij}=\type}), \label{eq:meantypeestimate}
      \end{equation}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Types", "§4.1 Estimands"]
    readings: []
  - label: "Lemma 4.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:unbiasedness}
      Consider an SMRD in which local interference (\cref{sutva_local}) holds.
      The plug-in estimators in  \cref{eq:meantypeestimate} satisfy
      \[
      \mme\left[\meanestimate{\type}\right] =\meanpopulation{\type},\;\forall\; \type\in\types.
      \]
      \end{lemma}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4.2 Estimator"]
    readings: []
  - label: "Theorem 4.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:spillover_unbiasedness}
      Consider an SMRD where \cref{sutva_local} holds.
      The plug-in estimators
      \(
      \hat{\tau}(\coefvec) =
      \beta_{\ccc}\meanestimate{\ccc} +
      \beta_{\icb}\meanestimate{\icb} +
      \beta_{\ics}\meanestimate{\ics} +
      \beta_{\ctt}\meanestimate{\ctt}
      \)
      for  $\tau(\coefvec)$ defined in \cref{eq:causal_estimands} satisfy
      \begin{equation}
      \mme\left[ \hat{\tau}(\coefvec) \right] = {\tau}(\coefvec). \label{eq:linear_estimator}
      \end{equation}
      \end{theorem}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Lemma 4.1", "§4.1 Estimands"]
    readings: []
  - label: "§4.3 Population variances"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}
      \axismeanpopulation{i}{\rb}(\type)
      :=\frac{1}{J}\sum_{j=1}^J y_{ij}(\type),
      \qquad\text{and}\qquad
      \axismeanpopulation{j}{\rs}(\type)
      :=\frac{1}{I}\sum_{i=1}^I y_{ij}(\type). \label{eq:axismeanpopulation}
      \end{equation}
      Define the deviations from population averages  for {\buyer} $i$, {\seller} $j$, and interactions $(i,j)$:
      \begin{align*}
      \axisvariationmeanpopulation{i}{\rb}(\type)
      :=
      \axismeanpopulation{i}{\rb}(\type)-\meanpopulation{\type}
      ,
      \qquad
      \axisvariationmeanpopulation{j}{\rs}(\type)
      :=
      \axismeanpopulation{j}{\rs}(\type)-\meanpopulation{\type},
      \intertext{and}
      \axisvariationmeanpopulation{ij}{\rb\rs}(\type)
      :=
      y_{ij}(\type)
      -\axismeanpopulation{i}{\rb}(\type)
      -\axismeanpopulation{j}{\rs}(\type)
      +\meanpopulation{\type}.
      \end{align*}
      Next define the population variances for each type at the \buyer, \seller, and interaction level:
      \[
      \axisvariancepopulation{\type}{\rb}
      := \frac{\sum_{i=1}^I\left[\axisvariationmeanpopulation{i}{\rb}(\type)\right]^2}{I},
      \;
      \axisvariancepopulation{\type}{\rs}
      := \frac{\sum_{j=1}^J\left[\axisvariationmeanpopulation{j}{\rs}(\type)\right]^2}{J},
      \;
      \axisvariancepopulation{\type}{\rb\rs}
      ~:=~
      \frac{\sum_{i=1}^I
      \sum_{j=1}^J \left[
      \axisvariationmeanpopulation{ij}{\rb\rs}(\type)
      \right]^2}{IJ}.\]
      We additionally define for all $\type,\type'\in\types$ the following quantities, which can be interpreted as the average square deviation from the mean at the \buyer, \seller, and interaction level:
      \begin{align}
      \begin{split}
      \axisvariancecrosspopulation{\type,\type'}{\rb}
      :=
      &\sum_{i=1}^I\frac{\left[
      \axisvariationmeanpopulation{i}{\rb}(\type)
      - \axisvariationmeanpopulation{i}{\rb}(\type')
      \right]^2}{I},
      \qquad
      \axisvariancecrosspopulation{\type,\type'}{\rs}
      :=
      \sum_{j=1}^J
      \frac{\left[
      \axisvariationmeanpopulation{j}{\rs}(\type)
      - \axisvariationmeanpopulation{j}{\rs}(\type')
      \right]^2}{J},\\
      \quad \axisvariancecrosspopulation{\type,\type'}{\rb\rs}
      &:=
      \frac{1}{IJ}\sum_{i=1}^I \sum_{j=1}^J
      \left[
      \axisvariationmeanpopulation{ij}{\rb\rs}(\type)
      -\axisvariationmeanpopulation{ij}{\rb\rs}(\type')
      \right]^2.
      \label{eq:xis}
      \end{split}
      \end{align}
    inherits: []
    depends_on: ["§4.1 Estimands"]
    readings: []
  - label: "§4.3 Weights"
    kind: "definition"
    source: "own"
    statement: |
      \begin{equation}
      \alpha^\rb_{\type} := \frac{1}{I-1}\frac{I-I_{\type}}{I_{\type}}
      \qquad\text{and}\qquad
      \alpha^\rs_{\type} := \frac{1}{J-1}\frac{J-J_{\type}}{J_{\type}}.
      \label{eq:alpha_weights}
      \end{equation}
      [...]
      \[
      \nu^{\rb}_{\type,\type'} :=
      \begin{cases}
      \alpha^\rb_{\type}/2\mbox{ if } \type=\type',\text{ or } (\type,\type') \in \{(\ccc,\ics), (\ics,\ccc), (\icb,\ctt), (\ctt,\icb)\} \\
      - 1/(2(I-1)) \mbox{ otherwise,}
      \end{cases}
      \]
      and
      \[
      \nu^{\rs}_{\type,\type'}:=
      \begin{cases}
      \alpha^\rs_{\type}/2 \mbox{ if } \type = \type' \text{ or } (\type,\type') \in \{(\ccc,\icb),(\icb,\ccc), (\ics,\ctt), (\ctt,\ics)\} \\
      - 1/(2(J-1)) \mbox{ otherwise.}
      \end{cases}
      \]
    inherits: []
    depends_on: ["§4 Notation"]
    readings: []
  - label: "Theorem 4.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:covariance_characterization}
      For an SMRD where \cref{sutva_local} holds, and for all $\type,\type'$,
      \begin{equation*}
      \mmc\left[ \meanestimate{\type}, \meanestimate{\type'} \right]
      = \nu^{\rb}_{\type,\type'} \zeta^{\rb}_{\type,\type'} + \nu^{\rs}_{\type,\type'} \zeta^{\rs}_{\type,\type'} + \nu^{\rb}_{\type,\type'}\nu^{\rs}_{\type,\type'} \zeta^{\rb\rs}_{\type,\type'},
      \end{equation*}
      where for $x \in \{\rb,\rs,\rb\rs\}$,
      \(
      \zeta^{x}_{\type,\type'} :=  \axisvariancepopulation{\type}{x}+ \axisvariancepopulation{\type'}{x}- \axisvariancecrosspopulation{\type,\type'}{x}.
      \)
      \end{theorem}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4.3 Population variances", "§4.3 Weights", "§4.2 Estimator"]
    readings:
      - choice: "coefficient of the interaction term"
        reading: "as printed, nu^B nu^S zeta^{BS} with no factor 2; this is false"
        evidence: "Theorem A.9 restates the result with 2 nu^B nu^S zeta^{BS}, with the same nu and zeta; with gamma = gamma' the printed form gives half of the interaction term of Lemma A.7"
  - label: "§4.4 Sample quantities"
    kind: "definition"
    source: "own"
    statement: |
      Given a randomly drawn SMRD assignment matrix $\bw \in \mmw$, inducing corresponding types $\bm{\Gamma}$, let $\II_{\type}:=\{ i \in \mmi \;\text{s.t.}\; \Type_{ij}=\type\text{ for some }j\}$ with size $|\II_{\type}|=I_{\type}$ and $\JJ_{\type}:=\{ j \in \mmj \;\text{s.t.}\; \Type_{ij}=\type\text{ for some }i\}$ with size $|\JJ_{\type}|=J_{\type}$. From \cref{eq:types},  each $i\in\mmi$ belongs to exactly two sets $\II_{\type}$: if $W_i^{\rb}=0$, $i \in \II_\ccc$ and $i \in \II_{\ics}$.
      If $W_i^{\rb}=1$, $i \in \II_{\icb}$ and $i \in \II_{\ctt}$.
      Symmetrically, each $j \in \mmj$ belongs in exactly two sets $\JJ_{\type}$: if $W_j^{\rs}=0$, $j \in \JJ_\ccc$ and $j \in \JJ_{\icb}$, and if $W_j^{\rs}=1$, $j \in \JJ_{\ics}$ and $i \in \JJ_{\ctt}$. For $i\in\II_{\type}, j \in \JJ_{\type}$ the sample counterparts $\axismeanestimate{i}{\rb}(\type)$ of $\axismeanpopulation{i}{\rb}(\type)$ and $\axismeanestimate{j}{\rs}(\type)$ of $\axismeanpopulation{j}{\rs}(\type)$ are:
      \[
      \axismeanestimate{i}{\rb}(\type):=\frac{1}{J_{\type}}\sum_{j \in \JJ_{\type}} y_{ij}(\type),\qquad
      \axismeanestimate{j}{\rs}(\type):=\frac{1}{I_{\type}}\sum_{i \in \II_{\type}} y_{ij}(\type).
      \]
      We define estimator counterparts $\axisvarianceestimate{\type}{\rb}$ for $\axisvariancepopulation{\type}{\rb}$ ({\buyers}) and $\axisvarianceestimate{\type}{\rs}$ for $\axisvariancepopulation{\type}{\rs}$ ({\sellers}):
      \[
      \axisvarianceestimate{\type}{\rb}
      :=
      \frac{1}{I_{\type}} \sum_{{i\in\II_{\type}}}
      \left[
      \axismeanestimate{i}{\rb}(\type)
      - \meanestimate{\type}
      \right]^2
      ,
      \quad
      \axisvarianceestimate{\type}{\rs}
      :=
      \sum_{{j \in \JJ_{\type}}}
      \frac{1}{J_{\type}}\left[\axismeanestimate{j}{\rs}(\type)
      - \meanestimate{\type}\right]^2.
      \]
      For the interactions, we define the estimator counterpart $\axisvarianceestimate{\type}{\rb\rs}$ for $\axisvariancepopulation{\type}{\rb\rs}$:
      \[
      \axisvarianceestimate{\type}{\rb\rs}
      ~:=~ \sum_{i\in\II_{\type}, j\in\JJ_{\type}}
      \frac{\left(
      y_{i,j}(\type)
      - \axismeanestimate{i}{\rb}(\type)
      - \axismeanestimate{j}{\rs}(\type)
      + \meanestimate{\type}
      \right)^2}{I_{\type}J_{\type}}.
      \]
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4.2 Estimator"]
    readings: []
  - label: "Theorem 4.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:sample_variance_avg_effs}
      For an SMRD where \cref{sutva_local} holds, for all $\type\in \types$,
      \[
      \mme\left[\widehat{\Sigma}({\type})\right]= \mmv\left(\meanestimate{\type}\right), \quad\text{where}
      \]
      \begin{align*}
      \hat{\Sigma}({\type})
      &:= \frac{
      \alpha^{\rb}_{\type}\axisvarianceestimate{\type}{\rb}
      + \alpha^{\rs}_{\type}\axisvarianceestimate{\type}{\rs}
      +\alpha^{\rb}_{\type}\alpha^{\rs}_{\type}\axisvarianceestimate{\type}{\rb\rs}
      }{
      1 - \alpha^\rb_{\type} - \alpha^\rs_{\type} + \alpha^\rb_{\type} \alpha^\rs_{\type}
      }
      \\
      &- \frac{\frac{\alpha^\rb_{\type}}{(1-\alpha^\rb_{\type})}}{I_\type J_\type}
      \sum_{i \in \II_{\type}, j \in \JJ_{\type}}
      \frac{
      \left(y_{i,j}(\type)
      - \axismeanestimate{i}{\rb}(\type)\right)^2
      }{
      \frac{(J-1)(J_{\type}-1)}{(J-J_{\type})}
      }
      - \frac{\frac{\alpha^\rs_{\type}}{(1-\alpha^\rs_{\type})}}{I_\type J_\type}
      \sum_{i \in \II_{\type}, j \in \JJ_{\type}}
      \frac{
      \left(y_{i,j}(\type)
      - \axismeanestimate{j}{\rs}(\type)\right)^2
      }{
      \frac{(I-1)(I_{\type}-1)}{(I-I_{\type})}
      }.
      \end{align*}
      \end{theorem}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4.4 Sample quantities", "§4.3 Weights"]
    readings:
      - choice: "positivity of I_gamma - 1 and J_gamma - 1"
        reading: "I_gamma >= 2 and J_gamma >= 2 for every type"
        evidence: "Section 3.3 selects I_T with 1< I_T < I-1 and J_T with 1<J_T<J-1"
  - label: "Young estimator, eq. (15)"
    kind: "definition"
    source: "own"
    statement: |
      Young's inequality yields a conservative estimator for the variance of $\hat{\tau}(\coefvec)$:
      \begin{equation}
      \widehat{\mmv}\left(\hat{\tau}^{\rm hi}(\coefvec)\right) =
      \sum_{\type \in \types} \beta_\type^2 \hat{\Sigma}_\type + \sum_{\type \neq \type'} \beta_\type \beta_{\type'} \left(\hat{\Sigma}_\type + \hat{\Sigma}_{\type'}\right)
      \label{eq:young_cov}
      \end{equation}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Theorem 4.4"]
    readings:
      - choice: "ordered or unordered pairs in the second sum"
        reading: "either; the failure holds under both readings"
        evidence: "the sum is written over gamma != gamma' and the general variance formula in the proof of Lemma A.18 writes 2 times such a sum"
  - label: "Theorem 4.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:variance_bounds}
      Under the assumptions of \cref{thm:sample_variance_avg_effs} a conservative estimator of $ \mmv({{\hattauspillb}})$ is:
      \[
      \widehat{\mmv}^{\rm hi}(\hattauspillb) :=
      2 \left( \widehat{\Sigma}({\icb}) +
      \widehat{\Sigma}({\ccc}) \right).
      \]
      $\widehat{\mmv}^{\rm hi}(\hattauspillb) $ is conservative in the usual sense that $\mathbb{E}\left[\widehat{\mmv}^{\rm hi}(\hattauspillb)\right] \ge {\mmv}(\hattauspillb)$.
      \label{thm:sample_variance_spillover}
      \end{theorem}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: ["Theorem 4.4"]
    readings: []
  - label: "Assumption 4.6"
    kind: "assumption"
    source: "own"
    statement: |
      \revision{\begin{assumption} \label{ass:regularity}
      Consider an SMRD with $I$ \buyers{} and $J$ \sellers{}, and assume that the local interference assumption \cref{sutva_local} holds. We impose the following regularity conditions.
      \begin{enumerate}[label=(\roman*)]
      \item[(a)] \label{eq:assumption_a} Balance: for all $\type \in \types$, a valid assignment is characterized by fixed $I_\type$ and $J_{\type}$, with $I/I_{\type}, J/J_{\type} \le C_1$.
      \item[(b)] \label{eq:assumption_b} Boundedness: for all buyers and seller interactions $(i,j)$ and all types $\type$, $|y_{ij}(\type)| \le C_2$.
      \end{enumerate}
      \end{assumption}
    inherits: ["Definition 3.4", "Assumption 2.4"]
    depends_on: []
    readings: []
  - label: "Theorem 4.7"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:var-consistent}
      Let $\hat{\tau}(\coefvec)$ be the linear estimator given in \Cref{eq:linear_estimator}, and let $\widehat{\mmv}^{\rm hi}[ \hat{\tau}(\coefvec)]$ be its conservative variance estimator given in \cref{thm:sample_variance_avg_effs}.
      Then, in any sequence of SMRDs satisfying \cref{ass:regularity} and in which $(I^{-2} + J^{-2})/\mme\{ \widehat{\mmv}^{\rm hi}[ \hat{\tau}(\coefvec)]\} \to 0$, we have
      \[
      \frac{\widehat{\mmv}^{\rm hi}[ \hat{\tau}(\coefvec)]}{\mme\left\{\widehat{\mmv}^{\rm hi}[ \hat{\tau}(\coefvec)]\right\}}
      =
      1 + o_p(1).
      \]
      \end{theorem}
    inherits: ["Assumption 4.6", "Definition 3.4", "Assumption 2.4"]
    depends_on: ["Theorem 4.4", "Young estimator, eq. (15)", "Theorem 4.2"]
    readings:
      - choice: "which estimator hat V^hi is"
        reading: "the conservative estimator of eq. (15) and Lemma A.18"
        evidence: "the statement cites the label of Theorem 4.4, which defines only Sigma hat; the restatement (Theorem A.19) cites Theorem 4.5 and its proof uses Lemma A.18"
  - label: "Theorem 4.8"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{thm:clt}
      Consider an SMRD where \cref{sutva_local} and \cref{ass:regularity} hold.
      Then we have
      \begin{equation}
      \sup_{t \in \mathbb{R}} \left| \mathbb{P}\left\{ \frac{\hat{\tau}(\coefvec) - \tau(\coefvec)}{\sqrt{ \mmv\left[\hat{\tau}(\coefvec)\right]}} \le t \right\} - \Phi(t) \right| \le C\Delta^{\frac{1}{3}} \log\left(\frac{C}{\Delta}\right), \label{eq:berry-esseen}
      \end{equation}
      with $\Delta \coloneqq \frac{ C_1^2C_2(I^{-1} + J^{-1})}{\mmv\{\hattau(\coefvec)\}^{\frac{1}{2}}/\|\coefvec\|}$ and
      where $\Phi$ denotes the standard normal cumulative density function (CDF), and $C > 0$ is a universal constant.\footnote{We are very grateful to \citet{sudijono2025private}, who communicated an important idea that led to the correction of an error in the proof of \Cref{thm:clt}.}
      \end{theorem}
    inherits: ["Assumption 4.6", "Definition 3.4", "Assumption 2.4"]
    depends_on: ["§4.1 Estimands", "§4.2 Estimator"]
    readings: []
  - label: "Remark 4.9"
    kind: "definition"
    source: "own"
    statement: |
      \begin{remark}[Boundedness and sparsity]
      In addition to ruling out heavy-tailed potential outcome distributions, an important limitation of \cref{thm:clt} is \textit{sparsity}, when a large fraction of unit potential outcomes $y_{ij}(\type)$, or their differences $y_{ij}(\type)-y_{ij}(\type')$, are zero.
      Sparsity can also cause problems in CLTs for conventional randomized experiments such as the ones cited above.
      It may be especially relevant in our setting, however, where units correspond to pairwise interactions between large populations.
      Since $\hattau(\coefvec)$ is linear in observed outcomes $Y_{ij}$, the quantity
      \(
      C_{\coefvec} = {C_2}/ \{\mmv\{\hattau(\coefvec)\}^{\frac{1}{2}}/\|\coefvec\|\}
      \)
      appearing in our bound \eqref{eq:berry-esseen} is invariant to re-scaling observations (\eg, to ensure non-degeneracy of $\tau(\coefvec)$).
      \Cref{thm:clt} requires that $C_{\coefvec}$ be small in comparison to $\{I^{-1}+J^{-1}\}^{-1}$ for $I$ and $J$ large, allowing a limited degree of sparsity. For example, if potential outcomes are binary, if $I$ and $J$ are of the same order, and if half of the rows and columns have a fraction $2\mu$ of non-zero entries (while the rest are all zero), then our result requires $\mu$ to be much larger than $I^{-1/2}$.
      Generalizing \cref{thm:clt} to better accommodate heavy-tailed and sparse potential outcomes is an important direction for future work.
      \end{remark}
    inherits: []
    depends_on: ["Theorem 4.8"]
    readings: []
  - label: "Appendix A standing setup"
    kind: "assumption"
    source: "own"
    statement: |
      We consider conjunctive SMRDs (as per \Cref{smrd}) where local interference holds (\cref{sutva_local}), with a total of $I$ {\buyers}, $J$ {\sellers}, and $I\times J$ units.
      All \buyers{} and \sellers{} are endowed with random variables $W_i^\rb, W_j^\rs \in \{0,1\}$, so that $I>I_{\rt}>1$ and $J>J_{\rt}>1$, where $I_\rt := \sum_i W_i^\rb$, $J_\rt:=\sum_j W_j^\rs$.
    inherits: []
    depends_on: ["Definition 3.4", "Assumption 2.4"]
    readings: []
  - label: "§A.1 Deviations"
    kind: "definition"
    source: "own"
    statement: |
      Recall the definitions of the average outcomes for each {\buyer} and each {\seller}:
      \begin{equation*}
      \oybi(\type) := \frac{1}{J}\sum_{j=1}^J y_{ij}(\type), \quad
      \oysj(\type) := \frac{1}{I}\sum_{i=1}^I y_{ij}(\type) \quad\text{and}\quad
      \meanpopulation{\type} := \frac{1}{IJ}\sum_{i=1}^I \sum_{j=1}^J y_{ij}(\type).
      \end{equation*}
      [...]
      For each type $\type\in \types$, {\buyer} $i$ and {\seller} $j$, define the following deviations:
      \begin{equation*}
      \dyi(\type)  := \oybi(\type)-\meanpopulation{\type},
      \quad
      \dyj(\type)  := \oysj(\type)-\meanpopulation{\type},
      \quad
      \dyij(\type) := y_{ij}(\type)-\oybi(\type)-\oysj(\type)+\meanpopulation{\type}.
      \end{equation*}
      [...]
      Last, for $\type \in \types$ we let $I_\type$ be the number of {\buyers} eligible for type $\type$ and $J_\type$ be the number of {\sellers} eligible for type $\type$. Define $I_C := I - I_{\rt}$ and $J_C := J - J_{\rt}$, then
      $I_{\ccc} = I_{\rc}$, $J_\ccc = J_{\rc}$,
      $I_{\icb} = I_{\rt}$, $J_\icb = J_{\rc}$,
      $I_{\ics} = I_{\rc}$, $J_\ics = J_{\rt}$,
      $I_{\ctt} = I_{\rt}$, $J_\ctt = J_{\rt}$.
    inherits: []
    depends_on: ["Appendix A standing setup"]
    readings: []
  - label: "Lemma A.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[\Cref{lemma:local_interference}]
      Under local interference (\Cref{sutva_local}), potential outcomes can be written as a function of the assignment types only: for $\bww, \bww' \in \{0,1\}^{I \times J}$ it holds that
      \[
      \type_{ij}(\bww)=\type_{ij}(\bww')\Rightarrow y_{ij}(\bww)=y_{ij}(\bww').
      \]
      \end{lemma}
    inherits: ["Appendix A standing setup", "Assumption 2.4"]
    depends_on: ["Types"]
    readings:
      - choice: "which assignments w, w'"
        reading: "assignments of the SMRD with the design I_T and J_T, for which types are defined"
        evidence: "the appendix opens with We consider conjunctive SMRDs, with I_T and J_T the numbers of selected buyers and sellers, although the lemma writes {0,1}^{I x J}"
  - label: "Lemma A.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma_appendix0}
      The (doubly averaged) sample mean estimator
      [...]
      $\meanestimate{\type}$ can be decomposed as
      \begin{align}
      \meanestimate{\ctt} &= \meanpopulation{\ctt} +\frac{1}{I_\rt}\sum_{i=1}^IW^\rb_i\dyi(\ctt) +\frac{1}{J_\rt} \sum_{j=1}^J W^\rs_j\dyj(\ctt)
      + \frac{1}{I_\rt J_\rt}\sum_{i=1}^I\sum_{j=1}^J W^\rb_i W^\rs_j\dyij(\ctt),
      \nonumber
      \\
      \meanestimate{\icb}   &= \meanpopulation{\icb} + \frac{1}{I_\rt}\sum_{i=1}^I W^\rb_i\dyi(\icb) + \frac{1}{J_\rc} \sum_{j=1}^J(1-W^\rs_j)\dyj(\icb)
      + \frac{1}{I_\rt J_\rc}\sum_{i=1}^I\sum_{j=1}^JW^\rb_i(1-W^\rs_j)\dyij(\icb), \nonumber \\
      \meanestimate{\ics} &= \meanpopulation{\ics}+\frac{1}{I_\rc}\sum_{i=1}^I (1-W^\rb_i)\dyi(\ics)+\frac{1}{J_\rt} \sum_{j=1}^J W^\rs_j\dyj(\ics)
      + \frac{1}{I_\rc J_\rt}\sum_{i=1}^I\sum_{j=1}^J (1-W^\rb_i) W^\rs_j \dyij(\ics), \nonumber \\
      \begin{split}
      \meanestimate{\ccc}   &= \meanpopulation{\ccc} + \frac{1}{I_\rc} \sum_{i=1}^I(1-W^\rb_i) \dyi(\ccc)
      + \frac{1}{J_\rc} \sum_{j=1}^J(1-W^\rs_j)\dyj(\ccc)
      \\
      &
      \qquad \quad
      + \frac{1}{I_\rc J_\rc}\sum_{i=1}^I\sum_{j=1}^J (1-W^\rb_i)(1-W^\rs_j)\dyij(\ccc)
      .
      \label{eq:ycc}
      \end{split}
      \end{align}
      [...]
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.1 Deviations", "§4.2 Estimator"]
    readings: []
  - label: "Lemma A.3"
    kind: "result"
    source: "own"
    statement: |
      We use \cref{lemma_appendix0} to re-write the estimator $\meanestimate{\type}$ of $\meanpopulation{\type}$ as a linear combination of the random labels $W^\rb_i$, $W^\rs_j$ with non-stochastic coefficients.
      We use this to derive the first two moments of $(\meanestimate{\type}, \meanestimate{\type'})$ under the SMRD design.
      To do so, we define the demeaned treatment
      \(
      D_i^{\rb}=W^{\rb}_i- {I_\rt}/{I}, \quad \text{and} \quad D_j^{\rs}=W^{\rs}_j- {J_\rt}/{J}.
      \)
      [...]
      \begin{lemma} \label{lemma:demeaned}
      For $i\neq i' \in\mmi $,
      \(
      \mme\left[\db_i\right]=0, \quad
      \mmv\left(\db_i\right)= \frac{\irn\irt}{I^2}, \quad
      \mmc(\db_i,\db_{i'})= - \frac{\irn\irt}{I^2(I-1)}.
      \)
      For $j,j'\in\mmj$, $j\neq j'$,
      \(
      \mme[\ds_j]=0, \quad
      \mmv(\ds_j)=\frac{\jrn\jrt}{J^2}, \quad
      \mmc(\ds_j,\ds_{j'}) = - \frac{\jrn\jrt}{J^2(J-1)}.
      \)
      Finally, because $\db_i$ and $\ds_j$ are independent, we have
      \(
      \mmc(\db_i,\ds_j)=0, \quad \forall\; i,j.
      \)
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: []
    readings: []
  - label: "Lemma A.4"
    kind: "result"
    source: "own"
    statement: |
      Define the average residuals by assignment type, for $\type\in \types$:
      \[
      \oee_{\type}^\rb=\frac{1}{I_\rt}\sum_{i=1}^I D^\rb_i\dyi(\type),
      \quad
      \oee_{\type}^\rs=\frac{1}{J_\rt} \sum_{j=1}^JD^\rs_j\dyj(\type),
      \quad
      \ooe_{\type}^{\rb\rs}=\frac{1}{I_\rt J_\rt}\sum_{i=1}^I\sum_{j=1}^JD^\rb_i D^\rs_j\dyij(\type).
      \]
      [...]
      \begin{lemma}\label{lemma_appendix1}
      \begin{itemize}
      \item[(a)] The sample estimates $\meanestimate{\type}$, $\type \in \types$ can be written as the sums of four terms:
      \[
      \meanestimate{\type}=\meanpopulation{\type}+ \oee_{\type}^{\rb}+\oee_{\type}^{\rs}+\ooe_{\type}^{\rb\rs},
      \]
      \item[(b)] $\forall \; \type\in\{\ccc,\icb,\ics,\ctt\}$, the $\epsilon$ in the decomposition above are mean-zero error terms:
      \[
      \mme\left[\oee_{\type}^{\rb}\right]=\mme\left[\oee_{\type}^{\rs}\right]=\mme\left[\ooe_{\type}^{\rb\rs}\right]=0.
      \]
      \item[(c)] For all $\type \neq \type'\in\{\ccc,\icb,\ics,\ctt\}$, the error terms above are uncorrelated:
      \[
      \mmc\left(\oee_{\type}^{\rb},\oee_{\type'}^{\rs}\right)=\mmc\left(\oee_{\type}^{\rb},\ooe_{\type'}^{\rb\rs}\right)
      =\mmc\left(\oee_{\type}^{\rs},\ooe_{\type'}^{\rb\rs}\right)=0.
      \]
      \end{itemize}
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Lemma A.3", "§A.1 Deviations"]
    readings:
      - choice: "normalization of the error terms for types other than tt"
        reading: "as printed, 1/I_T, 1/J_T and D for every type, which is right only for tt"
        evidence: "the displayed definitions carry no dependence on gamma in the normalization"
  - label: "Lemma A.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}[\Cref{lemma:unbiasedness} in the main paper]
      Consider a SMRD in which \Cref{sutva_local} holds.
      [...]
      The plug-in estimators in  \Cref{eq:meantypeestimate} satisfy
      \[
      \mme\left[\meanestimate{\type}\right] =\meanpopulation{\type},\;\forall\; \type\in\types.
      \]
      [...]
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Lemma 4.1"]
    readings: []
  - label: "Theorem A.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Already \Cref{thm:spillover_unbiasedness} in the main paper]
      Consider a SMRD where \Cref{sutva_local} holds. The plug-in estimators $\hat{\tau}(\coefvec)$ for  $\tau(\coefvec)$ defined in \Cref{eq:causal_estimands} satisfy
      \begin{equation*}
      \mme\left[ \hat{\tau}(\coefvec) \right] = {\tau}(\coefvec),
      \quad
      \textrm{with }\quad
      \hat{\tau}(\coefvec) := \beta_{\ccc}\meanestimate{\ccc} +
      \beta_{\icb}\meanestimate{\icb} +
      \beta_{\ics}\meanestimate{\ics} +
      \beta_{\ctt}\meanestimate{\ctt}.
      \end{equation*}
      \end{theorem}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Theorem 4.2"]
    readings: []
  - label: "Lemma A.7"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma_appendix2}
      For $\type \in \types$, the variance of $\meanestimate{\type}$ is:
      \begin{align}
      \mmv_\type&:= \mmv\left(\meanestimate{\type}\right)
      =
      \frac{I-I_\type}{I_\type} \frac{1}{I-1} \axisvariancepopulation{\type}{\rb}
      + \frac{J - J_\type}{J_\type} \frac{1}{J-1} \axisvariancepopulation{\type}{\rs}
      + \frac{I-I_\type}{I_\type} \frac{1}{I-1} \frac{J-J_\type}{J_\type} \frac{1}{J-1} \axisvariancepopulation{\type}{\rb\rs} \nonumber \\
      &= \alpha_\type^\rb \axisvariancepopulation{\type}{\rb}  + \alpha_\type^\rs \axisvariancepopulation{\type}{\rs}  + \alpha_\type^\rb \alpha_\type^\rs \axisvariancepopulation{\type}{\rb \rs} \nonumber,
      \end{align}
      where $\alpha_\type^\rb$ and $\alpha_\type^\rs$ where defined in \cref{eq:alpha_weights} in the main text.
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§4.3 Population variances", "§4.3 Weights"]
    readings: []
  - label: "Lemma A.8"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lemma_appendix3}
      For $\type \neq \type' \in \types$, covariances of type estimators are
      [...]
      \begin{align*}
      \mmc_{\ctt,\icb}&:=
      \mmc\left(\meanestimate{\ctt},\meanestimate{\icb}\right) \\
      &=
      \frac{I_\rc}{2 I_\rt (I-1)}\left(\axisvariancepopulation{\ctt}{\rb}+\axisvariancepopulation{\icb}{\rb}-\axisvariancecrosspopulation{\ctt,\icb}{\rb} \right)
      - \frac{1}{2(J-1)}\left(\axisvariancepopulation{\ctt}{\rs}+\axisvariancepopulation{\icb}{\rs}-\axisvariancecrosspopulation{\ctt,\icb}{\rs} \right)
      \\
      &-\frac{I_\rc}{2I_\rt (I-1)(J-1)}\left(\axisvariancepopulation{\ctt}{\rb\rs}+\axisvariancepopulation{\icb}{\rb\rs}-\axisvariancecrosspopulation{\ctt,\icb}{\rb\rs} \right).
      \end{align*}
      [...]
      Similarly,
      \begin{align*}
      \mmc_{\ctt,\ics}&:= \mmc\left(\meanestimate{\ctt},\meanestimate{\ics}\right) \\
      &= -\frac{1}{2 (I-1)}\left(\axisvariancepopulation{\ctt}{\rb}+\axisvariancepopulation{\ics}{\rb}-\axisvariancecrosspopulation{\ctt,\ics}{\rb}\right)
      + \frac{J_{\rc}}{2J_{\rt}(J-1)}\left(\axisvariancepopulation{\ctt}{\rs}+\axisvariancepopulation{\ics}{\rs}-\axisvariancecrosspopulation{\ctt,\ics}{\rs}\right)
      \\
      &-\frac{J_\rc}{2IJ_\rt (J-1) }\left(\axisvariancepopulation{\ctt}{\rb\rs}+\axisvariancepopulation{\ics}{\rb\rs}-\axisvariancecrosspopulation{\ctt,\ics}{\rb\rs}\right),
      \end{align*}
      \begin{align*}
      \mmc_{\ctt,\ccc}&:= \mmc\left(\meanestimate{\ctt},\meanestimate{\ccc}\right) \\
      &= -\frac{1}{2 (I-1)}\left(\axisvariancepopulation{\ctt}{\rb}+\axisvariancepopulation{\ccc}{\rb}-\axisvariancecrosspopulation{\ctt,\ccc}{\rb}\right)
      - \frac{1}{2 (J-1)}\left(\axisvariancepopulation{\ctt}{\rs}+\axisvariancepopulation{\ccc}{\rs}-\axisvariancecrosspopulation{\ctt,\ccc}{\rs}\right)
      \\
      &+\frac{1}{2 (I-1) (J-1)}\left(\axisvariancepopulation{\ctt}{\rb\rs}+\axisvariancepopulation{\ccc}{\rb\rs}-\axisvariancecrosspopulation{\ctt,\ccc}{\rb\rs}\right),
      \end{align*}
      \begin{align*}
      \mmc_{\icb,\ics}&:= \mmc\left(\meanestimate{\icb},\meanestimate{\ics}\right) \\
      &= -\frac{1}{2 (I-1)}\left(\axisvariancepopulation{\icb}{\rb}+\axisvariancepopulation{\ics}{\rb}-\axisvariancecrosspopulation{\icb,\ics}{\rb}\right)
      - \frac{1}{2(J-1)}\left(\axisvariancepopulation{\icb}{\rs}+\axisvariancepopulation{\ics}{\rs}-\axisvariancecrosspopulation{\icb,\ics}{\rs}\right)
      \\
      &+\frac{1}{2(I-1)(J-1)}\left(\axisvariancepopulation{\icb}{\rb\rs}+\axisvariancepopulation{\ics}{\rb\rs}-\axisvariancecrosspopulation{\icb,\ics}{\rb\rs}\right),
      \end{align*}
      \begin{align*}
      \mmc_{\icb,\ccc}&:= \mmc\left(\meanestimate{\icb},\meanestimate{\ccc}\right) \\
      &= -\frac{1}{2 (I-1)}\left(\axisvariancepopulation{\icb}{\rb}+\axisvariancepopulation{\ccc}{\rb}-\axisvariancecrosspopulation{\icb,\ccc}{\rb}\right)
      -\frac{J_{\rc}}{2J_{\rt}(J-1)}\left(\axisvariancepopulation{\icb}{\rs}+\axisvariancepopulation{\ccc}{\rs}-\axisvariancecrosspopulation{\icb,\ccc}{\rs}\right)
      \\
      &-\frac{J_\rc}{2(I-1)J_{\rt}(J-1)}\left(\axisvariancepopulation{\icb}{\rb\rs}+\axisvariancepopulation{\ccc}{\rb\rs}-\axisvariancecrosspopulation{\icb,\ccc}{\rb\rs}\right),
      \end{align*}
      and last
      \begin{align*}
      \mmc_{\ics,\ccc}&:= \mmc\left(\meanestimate{\ics},\meanestimate{\ccc}\right) \\
      &=
      \frac{I_\rc}{2 I_\rt (I-1)}\left(\axisvariancepopulation{\ics}{\rb}+\axisvariancepopulation{\ccc}{\rb}-\axisvariancecrosspopulation{\ics,\ccc}{\rb}\right)
      - \frac{1}{2(J-1)}\left(\axisvariancepopulation{\ics}{\rs}+\axisvariancepopulation{\ccc}{\rs}-\axisvariancecrosspopulation{\ics,\ccc}{\rs}\right)
      \\
      &-\frac{I_\rc}{2I_\rt (I-1)(J-1)}\left(\axisvariancepopulation{\ics}{\rb\rs}+\axisvariancepopulation{\ccc}{\rb\rs}-\axisvariancecrosspopulation{\ics,\ccc}{\rb\rs}\right).
      \end{align*}
      [...]
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§4.3 Population variances", "Lemma A.4"]
    readings: []
  - label: "Theorem A.9"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[\Cref{thm:covariance_characterization} in the main paper] \label{thm:covariance_characterization_app}
      For a SMRD where \Cref{sutva_local} holds,
      \begin{equation}
      \mmc\left[ \meanestimate{\type}, \meanestimate{\type'} \right]
      =
      \nu^{\rb}_{\type,\type'} \zeta^{\rb}_{\type,\type'} +
      \nu^{\rs}_{\type,\type'} \zeta^{\rs}_{\type,\type'} +
      2 \nu^{\rb}_{\type,\type'} \nu^{\rs}_{\type,\type'} \zeta^{\rb\rs}_{\type,\type'},
      \label{eq:app_covariance_characterization}
      \end{equation}
      where for $x \in \{\rb,\rs,\rb\rs\}$,
      \(
      \zeta^{x}_{\type,\type'} :=  \axisvariancepopulation{\type}{x}+ \axisvariancepopulation{\type'}{x}- \axisvariancecrosspopulation{\type,\type'}{x}
      \)
      and
      \[
      \nu^{\rb}_{\type,\type'} :=
      \begin{cases}
      \alpha^\rb_{\type}/2\mbox{ if } \type=\type',\text{ or } (\type,\type') \in \{(\ccc,\ics), (\ics,\ccc), (\icb,\ctt), (\ctt,\icb)\} \\
      - 1/(2(I-1)) \mbox{ otherwise,}
      \end{cases}
      \]
      and
      \[
      \nu^{\rs}_{\type,\type'}:=
      \begin{cases}
      \alpha^\rs_{\type}/2 \mbox{ if } \type = \type' \text{ or } (\type,\type') \in \{(\ccc,\icb),(\icb,\ccc), (\ics,\ctt), (\ctt,\ics)\} \\
      - 1/(2(J-1)) \mbox{ otherwise.}
      \end{cases}
      \]
      \end{theorem}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Lemma A.7", "Lemma A.8"]
    readings: []
  - label: "Lemma A.10"
    kind: "result"
    source: "cited: cochran1977sampling1 Theorems 2.1, 2.2, 2.4"
    statement: |
      \begin{lemma} \label{lemma:pure_experiments}
      Let $y_i$, $i=1,\ldots,I$ be a population of $I$ units with (non-random) potential outcomes $y_i(\ccc)$ (if unit $i$ is in the control group) and $y_i(\ctt)$ (if unit $i$ is in the treatment group).
      Let the treatment group be identified by the index set $\II_{\ctt} = \{i_1,\ldots,i_{I_\ctt}\} \subset \{1,\ldots,I\}$, of size $|\II_\ctt| = I_\ctt$, with $2\le I_\ctt \le I-2$. Let $\II_\ccc = \{1,\ldots,I\} \setminus \II_\ctt$ be the index set of the $I_\ccc := I-I_\ctt$ units assigned to the control group. For $\type \in \{\ccc,\ctt\}$, let
      \[
      \bar{y}_{\type} = \frac{1}{I} \sum_{i=1}^I y_i(\type)        \quad\text{and}\quad
      s_{\type} = \frac{1}{I} \sum_{i=1}^I \left(y_i(\type) - \bar{y}_{\type} \right)^2.
      \]
      be the mean and variance of the potential outcomes in the population. Define the corresponding plug-in estimates for these  to be
      \[
      \widehat{\bar{Y}}_{\type} = \frac{1}{I_{\type}} \sum_{i \in \II_{\type}} y_i(\type),
      \quad\text{and}\quad
      \hat{S}_{\type} = \frac{1}{I_{\type}} \sum_{i \in \II_{\type}} \left(y_i(\type) - \widehat{\bar{Y}}_{\type} \right)^2.
      \]
      Then it holds
      \begin{align}
      \mme \left[ \widehat{\bar{Y}}_{\type} \right] = \bar{y}_{\type},
      \quad\text{and}\quad
      \mmv\left( \widehat{\bar{Y}}_{\type} \right) = \frac{I-I_{\type}}{I_{\type}} \frac{1}{I-1} s_{\type}, \nonumber
      \quad\text{and}\quad
      \mme\left( \hat{S}_{\type} \right) = \frac{I_{\type}-1}{I_{\type}} \frac{I}{I-1} s_{\type}. \label{eq:expectations_single_axis}
      \end{align}
      I.e., $\widehat{\bar{Y}}_{\type}$ is an unbiased estimate of the population mean $\bar{y}_{\type}$. We can obtain an unbiased estimate of the variance of this estimator by reweighing $\hat{S}_{\type}$:
      \begin{align}
      \widehat{\mmv}\left( \widehat{\bar{Y}}_{\type} \right) :=  \frac{I-I_{\type}}{I_{\type}-1}\frac{1}{I} \hat{S}_{\type}
      \quad \text{satisfies} \quad
      \mme\left[\widehat{\mmv}\left( \widehat{\bar{Y}}_{\type} \right)\right] = \mmv\left( \widehat{\bar{Y}}_{\type} \right).
      \end{align}
      [...]
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "§A.4 Sample quantities"
    kind: "definition"
    source: "own"
    statement: |
      Define the sample ``plug-in'' counterparts of the population quantities $\axisvariancepopulationscaled{\type}{\rb}, \axisvariancepopulationscaled{\type}{\rs}$ and $\axisvariancepopulationscaled{\type}{\rb\rs}$:
      \begin{equation*}
      \axisvarianceestimatescaled{\type}{\rb}= \frac{1}{I_{\type}}\sum_{i\in\II_{\type}} \left(\axismeanestimate{i}{\rb}(\type) - \meanestimate{\type} \right)^2,
      \quad
      \axisvarianceestimatescaled{\type}{\rs} = \frac{1}{J_{\type}}\sum_{j\in \JJ_{\type}} \left(\axismeanestimate{j}{\rs}(\type) - \meanestimate{\type} \right)^2,
      \end{equation*}
      and
      \begin{equation*}
      \axisvarianceestimatescaled{\type}{\rb\rs}
      :=
      \frac{1}{I_{\type}J_{\type}}\sum_{i \in \II_{\type}}
      \sum_{ j \in \JJ_{\type}}
      \left(y_{i,j}(\type) - \axismeanestimate{i}{\rb}(\type) - \axismeanestimate{j}{\rs}(\type) + \meanestimate{\type} \right)^2.
      \end{equation*}
      $\axisvarianceestimatescaled{\type}{\rb}, \axisvarianceestimatescaled{\type}{\rs}, \axisvarianceestimatescaled{\type}{\rb\rs}$ are stochastic and depend on the (random) assignment $\bw$ through the index sets $\II_{\type}, \JJ_{\type}$. Last, define the variances of partial averages over subsets $\JJ_\type$ and $\II_\type$
      \begin{align}
      \axisbias{\type}{\rb}:=
      \frac{
      \sum_{\JJ_{\type}} \sum_i \left\{ \axismeanfixedindex{i}{\JJ_{\type}}{\rb}(\type) - \axismeanpopulation{i}{\rb}(\type) \right\}^2
      }{
      I \binom{J}{J_{\type}}
      },
      \quad
      \axisbias{\type}{\rs}:=
      \frac{
      \sum_{\II_{\type}} \sum_j \left\{ \axismeanfixedindex{\II_{\type}}{j}{\rs}(\type) - \axismeanpopulation{j}{\rs}(\type)\right\}^2
      }{
      {J \binom{I}{I_{\type}}}}.
      \label{eq:bsMV}
      \end{align}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.1 Deviations", "§4.2 Estimator"]
    readings: []
  - label: "Lemma A.11"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:chi_variance}
      Let
      \begin{align}
      \chi^{2,\rb}_{\type}:=\mme\left[\sum_{i \in \II_{\type}} \left(\axismeanestimate{i}{\rb}(\type) - \meanpopulation{\type} \right)^2\right]. \label{eq:chi_2M}
      \end{align}
      It holds
      $\chi^{2,\rb}_{\type}= I_{\type} \left( \axisvariancepopulationscaled{\type}{\rb} +  \axisbias{\type}{\rb} \right)$,
      where $\axisbias{\type}{\rb}$ was defined in \cref{eq:bsMV}.
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.4 Sample quantities"]
    readings: []
  - label: "Lemma A.12"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:rows}
      It holds
      \begin{align}
      \mme\left[\axisvarianceestimatescaled{\type}{\rb}\right]= \axisvariancepopulationscaled{\type}{\rb} - \mmv\left(\meanestimate{\type}\right) + \axisbias{\type}{\rb}. \label{eq:var_dMRD_M}
      \end{align}
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.4 Sample quantities", "Lemma A.7"]
    readings: []
  - label: "Lemma A.13"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:columns}
      Recall $\axisbias{\type}{\rs}$ defined in \cref{eq:bsMV}. It holds
      \begin{align}
      \mme\left[\axisvarianceestimatescaled{\type}{\rs}\right]=\axisvariancepopulationscaled{\type}{\rs} - \mmv\left(\meanestimate{\type}\right) + \axisbias{\type}{\rs}, \label{eq:var_dMRD_V}
      \end{align}
      [...]
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.4 Sample quantities", "Lemma A.7"]
    readings: []
  - label: "Lemma A.14"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:square}
      Let $\bm{x} \in \mmr^{I \times J}$ be a matrix, and
      $\bar{\bar{x}}:=(IJ)^{-1}\sum_{i,j} x_{i,j}$
      be the grand  mean of the matrix, where averaging is uniform across entries. Let
      $\bar{x}_i^\rb:=J^{-1}\sum_j x_{i,j}$
      and
      $\bar{x}_j^\rs:=I^{-1}\sum_i x_{i,j}$
      be the average of the $i$-th row and of the $j$-th column respectively.
      It holds
      \begin{align*}
      \sum_{i,j}\left(x_{i,j} - \bar{\bar{x}}\right)^2 &= J \sum_{i} \left(\bar{x}_i^\rb - \bar{\bar{x}}\right)^2 + J \sum_{j} \left(\bar{x}_j^\rs - \bar{\bar{x}}\right)^2
      + \sum_{i,j}\left(x_{i,j} - \bar{x}_i^\rb - \bar{x}_j^\rs + \bar{\bar{x}}\right)^2.
      \end{align*}
      \end{lemma}
    inherits: []
    depends_on: []
    readings:
      - choice: "factor on the column term"
        reading: "as printed, J on both sums; the first display of the proof agrees, its last display has I on the column term and is the true identity"
        evidence: "the last display of the proof (arXiv branch) and eq. (sum_squares) use I on the column term"
  - label: "Lemma A.15"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{lemma:cross}
      [...]
      It holds
      \[
      \mme\left[\axisvarianceestimatescaled{\type}{\rb\rs}\right] = \axisvariancepopulationscaled{\type}{\rb\rs} + \mmv\left(\meanestimate{\type}\right) - \axisbias{\type}{\rb} - \axisbias{\type}{\rs}.
      \]
      [...]
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["§A.4 Sample quantities", "Lemma A.14"]
    readings: []
  - label: "Theorem A.16"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Already  \cref{thm:sample_variance_avg_effs} in the main paper]  \label{lemma:sample_variance_avg_effs_long}
      For a SMRD where \cref{sutva_local} holds, for all $\type\in \types$,
      [...]
      \[
      \mme\left[\widehat{\Sigma}_{\type}\right]= \mmv\left(\meanestimate{\type}\right),
      \]
      [...]
      where
      [...]
      \begin{align*}
      \hat{\Sigma}_{\type}&:= \frac{\alpha^{\rb}_{\type}\axisvarianceestimatescaled{\type}{\rb}
      +\alpha^{\rs}_{\type}\axisvarianceestimatescaled{\type}{\rs}
      +(\alpha^{\rb}_{\type}\alpha^{\rs}_{\type})\axisvarianceestimatescaled{\type}{\rb\rs}}{1 - \alpha^\rb_{\type} - \alpha^\rs_{\type} + \alpha^\rb_{\type} \alpha^\rs_{\type}} \\
      &-\frac{\alpha^\rb_{\type}}{1-\alpha^\rb_{\type}} \frac{J-J_\type}{(J-1)(J_{\type}-1)}\frac{1}{ J_\type I_{\type}} \sum_{i \in \II_{\type}}\sum_{j \in \JJ_{\type}} \left(y_{i,j}(\type) - \axismeanestimate{i}{\rb}(\type)\right)^2 \\
      & - \frac{\alpha^\rs_{\type}}{1-\alpha^\rs_{\type}} \frac{I - I_{\type}}{(I-1)(I_{\type}-1)}\frac{1}{I_{\type}J_{\type}} \sum_{j \in \JJ_{\type}} \sum_{i \in \II_{\type}} \left(y_{i,j}(\type) - \axismeanestimate{j}{\rs}(\type)\right)^2,
      \end{align*}
      and where we have used the previously defined (non-random) coefficients $\alpha^\rb_{\type}$ and $\alpha^\rs_{\type}$.
      [...]
      \end{theorem}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Theorem 4.4", "§A.4 Sample quantities"]
    readings: []
  - label: "Theorem A.17"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Already \cref{thm:variance_bounds} in the main paper] \label{proof_thm:variance_bounds}
      Under the assumptions of \cref{thm:sample_variance_avg_effs} a conservative estimator for $ \mmv({{\hattauspillb}})$ is:
      [...]
      \[
      \widehat{\mmv}^{\rm hi}(\hattauspillb)
      :=
      2
      \left\{
      \widehat{\Sigma}_{\icb} + \widehat{\Sigma}_{\ccc}
      \right\}
      .
      \]
      [...]
      \end{theorem}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Theorem 4.5", "Theorem A.16"]
    readings: []
  - label: "Lemma A.18"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma} \label{thm:general_variance_sample_causal}
      Let ${\tau}(\coefvec)$ be as in \cref{eq:causal_estimands}, and $\hat{\tau}(\coefvec)$ be its estimator counterpart as per \cref{eq:linear_estimator}.
      It holds
      \(
      \mme\left[ \hat{\tau}(\coefvec) \right] = {\tau}(\coefvec).
      \)
      Extending \cref{thm:sample_variance_spillover} yields a conservative estimator  of
      $\mmv\left( \hat{\tau}(\coefvec)\right)$ via
      \(
      \widehat{\mmv}^{\rm hi}\left( \hat{\tau}(\coefvec)\right) =
      \sum_{\type \in \types} \beta_\type^2 \hat{\Sigma}_\type +
      \sum_{\type \neq \type'}  \beta_\type \beta_{\type'} \left( { \hat{\Sigma}_\type} +  { \hat{\Sigma}_{\type'}} \right).
      \)
      \end{lemma}
    inherits: ["Appendix A standing setup"]
    depends_on: ["Young estimator, eq. (15)", "Theorem A.17"]
    readings:
      - choice: "absolute values on beta"
        reading: "as printed, signed products beta_gamma beta_gamma'; this is false for the average treatment effect"
        evidence: "neither eq. (15), the lemma, nor its proof has an absolute value on beta, and beta_ATE in Section 4.1 has mixed signs"
  - label: "Theorem A.19"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem} \label{eq:main_theorem}
      Consider any sequence of SMRDs in which $I,J \uparrow \infty$, where the local interference assumption holds, and which satisfy \cref{ass:regularity}.
      Let $\hat{\tau}(\coefvec)$ be the linear estimator introduced in \cref{thm:spillover_unbiasedness}, and let $\widehat{\mmv}^{\rm hi}\left( \hat{\tau}(\coefvec)\right)$ be its conservative variance estimator given in \cref{thm:variance_bounds}.
      Then, if $I^{-2} + J^{-2} = o\left(\mme\left\{ \widehat{\mmv}[ \hat{\tau}(\coefvec)]\right\}\right)$, we have
      \[
      \frac{\widehat{\mmv}^{\rm hi}\left( \hat{\tau}(\coefvec)\right)}{\mme\left\{\widehat{\mmv}^{\rm hi}\left( \hat{\tau}(\coefvec)\right)\right\}} = 1 + o_p(1).
      \]
      \end{theorem}
    inherits: ["Assumption 4.6", "Definition 3.4", "Assumption 2.4"]
    depends_on: ["Theorem 4.7", "Theorem 4.5", "Lemma A.18"]
    readings: []
  - label: "Lemmas A.20–A.26"
    kind: "result"
    source: "own"
    statement: |
      \revision{Given a parameter space $U$ along with random variables $\{X_u:u \in U\}$ and real numbers $\{t_u:u \in U\}$, in this section we write $X_u = \Opfin(t_u)$ if $\{X_u/t_u: u \in U\}$ is tight: $\sup_{u \in U} \mathbb{P}(|X_u/t_u| > r) \downarrow 0$ as $r \uparrow \infty$  \citep{billingsley2008probability}. This immediately implies the usual, sequential definition: given a sequence of elements $u_n \in U$ such that $X_{u_n} = \Opfin(t_{u_n})$, it follows immediately that $X_{u_n} = O_p(t_{u_n})$ in the usual sense, meaning that the sequence ${X_{u_n}/t_{u_n}}$ is tight: $\sup_n \mathbb{P}(|X_{u_n}/t_{u_n}| > r) \downarrow 0$ as $r \uparrow \infty$.
      We typically omit reference to the parameter space $U$ as it will be clear from context.
      }
      [...]
      \begin{lemma}[Single randomized convergence]\label{lem:single-randomized-redux}
      Let $a_1, a_2, \ldots, a_I$ be bounded real numbers, $|a_i| \le M$ for all $1 \le i \le I$.
      Write $\bar a = I^{-1}\sum_{i=1}^I a_i$ and $\sigma^2_a = I^{-1}\sum_{i=1}^I (a_i - \bar a)^2$.
      Then,
      \begin{align}
      \frac{1}{I_\type}\sum_{i \in \II_\type} \left(a_i - \bar a\right)^2 - \sigma^2_a = \Opfin\left(\sqrt{M^2\sigma^2_a/I_\type}\right)
      \quad\text{and}\quad
      \frac{1}{I_\type}\sum_{i \in \II_\type} a_i- \bar a =  \Opfin\left(\sqrt{\sigma^2_a/I_\type}\right). \label{eq:single-variance-bias2}
      \end{align}
      \end{lemma}
      [...]
      \begin{lemma} \label{lem:subg-max}
      Let $X_1, X_2, \ldots, X_n$ be random variables with the following tail bound property: for all $p \in (0,1)$ and all $i \in \{1,2,...,n\}$,
      \(
      \mathbb{P}\left(|X_i| > D\sqrt{\log(2/p)}\right) \leq p,
      \)
      where $D > 0$ is a constant.
      Then for a fixed probability $\eta \in (0,1)$,
      \ifarxiv
      \[
      \mathbb{P}\left(\max_{1 \leq i \leq n} |X_i| > D\sqrt{\log(2n/\eta)}\right) \leq \eta.
      \]
      \else
      \(
      \mathbb{P}\left(\max_{1 \leq i \leq n} |X_i| > D\sqrt{\log(2n/\eta)}\right) \leq \eta.
      \)
      \fi
      \end{lemma}
      [...]
      In what follows, we consider a bounded array of real numbers $A=(a_{ij})_{i \in [I], j \in [J]}$ such that for all $(i,j)$, $|a_{ij}| \le M$. For this array, we write:
      \[
      \bar{\bar{a}} = (IJ)^{-1}\sum_{i=1}^I\sum_{j=1}^J a_{ij},
      \quad
      \text{and}
      \quad
      \bar a_i = J^{-1}\sum_{j=1}^J a_{ij},
      \quad
      \text{and}
      \quad
      \sigma^2_{\bar a} = I^{-1}\sum_{i=1}^I (\bar a_i - \bar{\bar a})^2.
      \]
      [...]
      \begin{lemma}\label{lem:double-error-terms}
      Let $\II_\type$ be a random selection of $ I_\type \in \{2,\dots, I-2\}$ indices (and symmetrically $\JJ_\type$ a selection of a random selection of $ J_\type \in \{2,\dots, J-2\}$ indices). It holds:
      \begin{align}
      \frac{1}{I_\type J_\type} \sum_{i \in \II_\type} \sum_{j \in \JJ_\type} (a_{ij} - \bar{\bar{a}}) = \Opfin\left(M \left[ \sqrt{\frac{\sigma_{\bar a}^2}{I_\type}} + \sqrt{\frac{\log I}{I_\type J_\type }}
      \right]
      \right). \label{eq:double-bias-bound}
      \end{align}
      \end{lemma}
      [...]
      \begin{lemma} \label{lem:double-error-terms_var}
      Under the same assumptions of \cref{lem:double-error-terms},
      \begin{equation}
      \frac{1}{I_\type } \sum_{i \in \II_\type} \left( \frac{1}{J_\type} \sum_{j \in \JJ_\type} a_{ij} - \bar{a}_i\right)^2 = \Opfin\left(\frac{M^2}{J_\type} \right) \label{eq:double-var-bound}.
      \end{equation}
      \end{lemma}
      [...]
      \begin{lemma} \label{lem:variance_estimator_consistency_buyer}
      Consider a sequence of SMRDs with sample sizes $I, J \uparrow \infty$ where \cref{sutva_local} and \cref{ass:regularity} hold. Then,
      \begin{equation}\label{eq:sigma-b-error}
      \axisvarianceestimatescaled{\type}{\rb} = \sigma_\type^\rb + O_p\left(\sqrt{\sigma_\type^\rb[I_\type^{-1}+ J_\type^{-1}]} + J_\type^{-1}\right).
      \end{equation}
      \end{lemma}
      [...]
      \begin{lemma} \label{lem:variance_estimator_consistency_seller}
      Under the assumptions of \cref{lem:variance_estimator_consistency_buyer},
      \begin{equation}
      \label{eq:sigma-s-error}
      \axisvarianceestimatescaled{\type}{\rs} = \sigma_\type^\rs + O_p\left(\sqrt{\sigma_\type^\rs[I_\type^{-1}+ J_\type^{-1}]} + I_\type^{-1}\right).
      \end{equation}
      \end{lemma}
      [...]
      \begin{lemma} \label{lem:interaction_variance_consistency}
      Under the assumptions of \cref{lem:variance_estimator_consistency_buyer},
      \begin{equation*}\label{eq:sigma-bs-error}
      \axisvarianceestimate{\type}{\rb\rs} = \axisvariancepopulation{\type}{\rb\rs} + O_p\left(\sqrt{ [\sigma_\type^\rs+\sigma_\type^\rb][I_\type^{-1}+ J_\type^{-1}]}  + [I_\type^{-1}+ J_\type^{-1}] \right)
      \end{equation*}
      \end{lemma}
    inherits: ["Assumption 4.6", "Definition 3.4", "Assumption 2.4"]
    depends_on: ["§A.4 Sample quantities"]
    readings: []
  - label: "Appendix B"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}[Theorem 3 in  \citet{li2017general_app}] \label{thm:li3}
      Consider an SDRD under the local interference assumption. Conditionally on the sellers' assignments via $\pi : [J] \to [J]$, the experiment is equivalent to a single-randomized experiment with $I$ units and $Q=2$ treatments indexed by $W_i^{\rb} \in \{0,1\}$ and potential outcomes $\overline{\bm{y}}^{\rb}_{i, \pi}(W_i^{\rb}) \in \mmr^4$.
      The estimator $\widehat{\bm{\tau}}^{\pi}$ is unbiased for $ {\bm{\tau}}^{\pi}$:
      \[
      \mme\left[\widehat{\bm{\tau}}^{\pi}\right] = {\bm{\tau}}^{\pi}.
      \]
      The covariance of $\widehat{\bm{\tau}}^{\pi}$ is given by
      \begin{equation*}
      V^\pi:= \mmc\left\{  \widehat{\bm{\tau}}^{\pi} \right\} = \sum_{q=1}^Q \frac{1}{I_q} S_{q,q}^{\pi} - \frac{1}{I} S_{{\bm{\tau}}^{\pi}}^{2} ,
      \end{equation*}
      where
      {
      \[
      \frac{S_{0,0}^{\pi}}{I_0} + \frac{S_{1,1}^{\pi}}{I_1} = \sum_{i=1}^I
      \begin{psmallmatrix}
      \frac{ \left( \t(\ccc) \right)^2}{(I-1) I_0}
      & 0
      &   \frac{ \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I_0}
      &
      0
      \\
      0 &
      \frac{ \left( \t(\icb) \right)^2}{(I-1) I_1}
      & 0
      & \frac{\left( \t(\icb) \t(\ctt)  \right)}{(I-1) I_1} \\
      \frac{ \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I_0}
      & 0
      & \frac{ \left( \t(\ics) \right)^2}{(I-1) I_0}
      &
      0
      \\
      0 &
      \frac{ \left( \t(\icb) \t(\ctt)  \right)}{(I-1) I_1}
      & 0
      &
      \frac{ \left( \t(\ctt) \right)^2}{(I-1) I_1}
      \end{psmallmatrix},
      \]
      and
      \[
      \frac{S_{\bm{\tau}^{\pi}}^2}{I} = \sum_{i=1}^I
      \begin{psmallmatrix}
      \frac{ \left( \t(\ccc) \right)^2}{(I-1) I}
      & \frac{\left( \t(\ccc) \t(\icb)  \right)}{(I-1) I}
      &   \frac{ \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I}
      &
      \frac{\left( \t(\ccc) \t(\ctt)  \right)}{(I-1) I}
      \\
      \frac{ \left( \t(\ccc) \t(\icb)  \right)}{(I-1) I} &
      \frac{ \left( \t(\icb) \right)^2}{(I-1) I}
      & \frac{\sum_{i=1}^I \left( \t(\icb) \t(\ics)  \right)}{(I-1) I}
      & \frac{\left( \t(\icb) \t(\ctt)  \right)}{(I-1) I} \\
      \frac{ \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I}
      & \frac{ \left( \t(\icb) \t(\ics)  \right)}{(I-1) I}
      &   \frac{ \left( \t(\ics) \right)^2}{(I-1) I}
      &
      \frac{\left( \t(\ics) \t(\ctt)  \right)}{(I-1) I}
      \\
      \frac{ \left( \t(\ccc) \t(\ctt)  \right)}{(I-1) I} &
      \frac{ \left( \t(\icb) \t(\ctt)  \right)}{(I-1) I}
      & \frac{ \left( \t(\ics) \t(\ctt)  \right)}{(I-1) I}
      &
      \frac{ \left( \t(\ctt) \right)^2}{(I-1) I}
      \end{psmallmatrix}.
      \]}
      Hence,
      \begin{equation}
      {
      \mmc\left\{  \widehat{\bm{\tau}}^{\pi} \right\} =
      \sum_{i=1}^I
      \begin{psmallmatrix}
      \frac{ \frac{I_1}{I_0} \left( \t(\ccc) \right)^2}{(I-1) I}
      & - \frac{\left( \t(\ccc) \t(\icb)  \right)}{(I-1) I}
      &   \frac{ \frac{I_1}{I_0} \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I}
      &
      - \frac{\left( \t(\ccc) \t(\ctt)  \right)}{(I-1) I}
      \\
      - \frac{ \left( \t(\ccc) \t(\icb)  \right)}{(I-1) I} &
      \frac{ \frac{I_0}{I_1} \left( \t(\icb) \right)^2}{(I-1) I}
      & - \frac{\left( \t(\icb) \t(\ics)  \right)}{(I-1) I}
      &  \frac{ \frac{I_0}{I_1} \left( \t(\icb) \t(\ctt)  \right)}{(I-1) I} \\
      \frac{\frac{I_1}{I_0} \left( \t(\ccc) \t(\ics)  \right)}{(I-1) I}
      & - \frac{ \left( \t(\icb) \t(\ics)  \right)}{(I-1) I}
      &   \frac{ \frac{I_1}{I_0}\left( \t(\ics) \right)^2}{(I-1) I}
      &
      - \frac{\left( \t(\ics) \t(\ctt)  \right)}{(I-1) I}
      \\
      - \frac{ \left( \t(\ccc) \t(\ctt)  \right)}{(I-1) I} &
      \frac{\frac{I_0}{I_1} \left( \t(\icb) \t(\ctt)  \right)}{(I-1) I}
      & - \frac{ \left( \t(\ics) \t(\ctt)  \right)}{(I-1) I}
      &
      \frac{\frac{I_0}{I_1} \left( \t(\ctt) \right)^2}{(I-1) I}
      \end{psmallmatrix}.} \label{eq:cov-pi-exact}
      \end{equation}
      [...]
      \end{theorem}
      [...]
      \begin{theorem}[Theorem S4 in \citet{shi2022berry_app}] \label{shiS4}
      Let $V^{\pi} := \mmc\{\widehat{\bm{\tau}}^{\pi}\}$ as characterized in \eqref{eq:cov-pi-exact}. Then, there exists a universal constant $C$ such that for all $\bm{\alpha} \in \mathbb{R}^4$ with $\|\bm{\alpha}\|_2 = 1$,
      \begin{equation}
      \sup_{t \in \mathbb{R}} \left|\mathbb{P}\left\{\bm{\alpha}^\top (V^{\pi})^{-\frac{1}{2}}(\widehat{\bm{\tau}}^{\pi} -  \bm{\tau}^{\pi})> t  \right\} - \Phi(t)\right| \le C\max_{i \in [I]} \max_{q \in \{0,1\}} \frac{|\bm{\alpha}^\top (V^{\pi})^{-\frac{1}{2}} \dot{\bm{\overline{y}}}^{\rb}_{i, \pi}(q)|}{I_q}. \label{eq:shi-ding-beb}
      \end{equation}
      [...]
      \end{theorem}
      [...]
      \begin{lemma} \label{lem:clt-bounded2}
      Under the same setting of \Cref{shiS4} and further assuming bounded potential outcomes as per \cref{eq:assumption_b}(b):
      \begin{equation}
      \sup_{t \in \mathbb{R}}
      \left|\mathbb{P}\left\{\frac{\widehat{{\tau}}^{\pi}(\coefvec) -  {\tau}^{\pi}(\coefvec)}{\sqrt{\mmv\{\hat{\tau}^{\pi}(\coefvec)\}}}> t  \right\} - \Phi(t)\right|
      \le
      C \frac{C_2}{\min\{I_0, I_1\}}
      \frac{\|\coefvec\|_2}{\sqrt{\mmv\{\hat{\tau}^{\pi}(\coefvec)\}}}. \label{eq:shi-ding-beb3}
      \end{equation}
      [...]
      \end{lemma}
      [...]
      \begin{lemma}[\citet{talagrand1995concentration}, Theorem 5.1] \label{lem:talagrand-convex-distance}
      Let $\Pi: [J] \to [J]$ be a permutation chosen uniformly at random in $\PP^J$. Then for a set $S \subseteq \PP^J$,
      \[
      \bb{P}(\Pi \in S) \mme\left[\beef\exp\left\{\frac{\d(\Pi, S)^2}{16} \right\}\right] \le 1, \label{symmetric-isoperimetric}
      \]
      where we recall that the distance to the set $S$ is defined as $\d(\pi,S) = \inf_{s \in S}\d(\pi,s)$.
      [...]
      \end{lemma}
      [...]
      \begin{corollary}[Concentration for random permutations] \label{symmetric-concentration}
      Suppose that $X: \PP^J \to \bb{R}$ is $L$-Lispchitz continuous as per \Cref{eq:lipschitz}.
      Let $\Pi \in \PP^J$ be chosen uniformly at random.
      Then, for $t > 0$,
      \[
      \bb{P}\{ | X(\Pi) - \mme [X(\Pi)] | >  8  L t \} \le 2 e^{-t^2/8}.
      \]
      \end{corollary}
      [...]
      \begin{lemma}\label{lemma:talagrand-sum}
      For some $M >0$, let $\boldb=[b_1, \ldots, b_J]^\top \in [-M, M]^J$ be a vector of scalars, and let $\JJ_\type$ be one of the sets $\{\Pi(1), \Pi(2), \ldots, \Pi(J_0)\}$ (if $\type \in \{\ccc, \icb\}$) or $\{\Pi(J_0+1), \Pi(J_0+2), \ldots, \Pi(J)\}$ (if $\type \in \{\ics, \ctt\}$), so that $|\JJ_\type| = J_\type$.
      Put
      \(X_{\boldb}(\Pi) ~=~ \sum_{j\in\JJ_\type} b_{\Pi(j)},\) for $\Pi \sim \Unif(\PP^J)$.
      Then we have the bound
      \begin{align}
      \mathbb{P}\left\{|X_{\boldb}(\Pi) - \mathbb{E} \left[X_{\boldb}(\Pi)\right] | >  (8M\sqrt{J_\type})t \right\} & \le 2e^{-t^2/8}. \label{eq:subG-perm-tail-bound}
      \end{align}
      \end{lemma}
      [...]
      \begin{lemma}\label{lem:helpful-rewrite}
      Under \cref{eq:assumption_a}(a), for any $\type \in \types$ and any $b_1(\type), \dots, b_J(\type) \in [-M, M]$, there exists a collection of numbers $\tilde{b}_1(\type), \ldots, \tilde{b}_{J_0}(\type)$ with absolute value at most $2C_1M$, such that for any $\Pi \in \PP^J$,
      \ifarxiv
      \[
      \frac{1}{J_\type} \sum_{j\in \J_\type^\Pi} b_j(\type) = \frac{1}{J_{0}}\sum_{j=1}^{J_0} \tilde b_{\Pi(j)}(\type).
      \]
      [...]
      \fi
      Note, the left-hand side is a sum over $J_\type$ terms.The right-hand side is a sum over $J_0$ terms, irrespective of  $\type$.
      \end{lemma}
      [...]
      \begin{lemma}\label{lemma-mean-concentration}
      Let $\Pi$ be a uniform random permutation of $[J]$. Then under \cref{eq:assumption_a}, which imposes a balanced experiment with bounded potential outcomes, it holds
      \begin{equation}
      \mathbb{P} \left(|\tau^{\Pi}(\coefvec)- \tau(\coefvec)| > \left[32 J_0^{-1/2}C_2C_1\right]\|\coefvec\|_2t  \right) \le 2 e^{-t^2/8}. \label{eq:tail_mean}
      \end{equation}
      \end{lemma}
      [...]
      \begin{lemma}\label{lem:clt-conditional-mean}
      Assuming bounded potential outcomes as per \cref{eq:assumption_b}(b):
      \begin{equation}
      \sup_{t \in \mathbb{R}}
      \left|\mathbb{P}\left\{\frac{{{\tau}}^{\Pi}(\coefvec) -  {\tau}(\coefvec)}{\sqrt{\mmv\{{\tau}^{\Pi}(\coefvec)\}}} \le t  \right\} - \Phi(t)\right|
      \le
      \frac{C C_2}{\min\{J_0, J_1\}}
      \frac{\|\coefvec\|_2}{\sqrt{\mmv\{{\tau}^{\Pi}(\coefvec)\}} }.
      \end{equation}
      [...]
      \end{lemma}
      [...]
      \begin{lemma} \label{lemma:exp_cov}
      For $\type,\type' \in \types$ and $i, i' \in [I]$ define
      \[
      \rho_{i,i'}^{\type,\type'} := \mme_{\Pi}\left[ \axismeanfixedindex{i}{\JJ_{\type}^{\Pi}}{\rb}(\type) \axismeanfixedindex{i'}{\JJ_{\type'}^{\Pi}}{\rb}(\type') \right].
      \]
      Now, we characterize the entry $\mmc\left\{  \widehat{\bm{\tau}}^{\Pi} \right\}_{\type,\type'}$ associated with types $\type, \type'$:
      \[
      \mme_{\Pi}\left[ \mmc\left\{  \widehat{\bm{\tau}}^{\Pi} \right\}  \right]_{\type,\type'} = \kappa_{\type,\type'} \left\{\sum_{i=1}^I  \rho_{i, i}^{\type,\type'}   - \frac{1}{I} \sum_{i=1}^I \sum_{i'=1}^I  \rho_{i, i'}^{\type,\type'} \right\},
      \]
      where
      \[
      \kappa_{\type,\type'} =
      \begin{cases}
      1 &\mbox{ if } \type = \type' \\
      \frac{I - I_{\type}}{I_\type} \frac{1}{I(I-1)} &\mbox{ if } \type \neq \type' \land \JJ_{\type}^{\Pi} = \JJ_{\type'}^{\Pi} \text{(e.g., $\type =\ccc, \type' =\ics$)} \\
      - \frac{I - I_{\type}}{I_\type} \frac{1}{I(I-1)} &\mbox{ if } \type \neq \type' \land \JJ_{\type}^{\Pi} \neq \JJ_{\type'}^{\Pi} \text{(e.g., $\type = \ccc, \type'=\icb$)}.
      \end{cases}
      \]
      [...]
      \end{lemma}
      [...]
      \begin{definition}\label{defn:orlicz}
      For a real random variable $X$, and $k \ge 1$, we define  $\|X\|_{\psi_p}$ as the smallest $t > 0$ such that $\mme[\exp\{(X/t)^p\}] \le 2$, provided that such a $t$ exists (otherwise, it is $\infty$).
      For $X$, $Y$ real, Borel random variables:
      [...]
      \begin{enumerate}
      \item $\|aX + bY\|_{\psi_k} \le a\|X\|_{\psi_k} + b\|Y\|_{\psi_k}$ for $k=1,2$;
      \item $\|X - \mme[X]\|_{\psi_k} \le 2\|X\|_{\psi_k}$;
      \item if $\mathbb{P}(|X|>t) \le 2e^{-t^2/s_0^2}$ then $\|X\|_{\psi_2} \le Cs_0$
      \item \begin{enumerate}
      \item if $\|X\|_{\psi_2} \le s_1$ then  $\mathbb{P}(|X|>t) \le 2e^{-t^2/Cs_1^2}$, so $\bb{P}\{|X| \le s_1 \sqrt{C\log(2/\eta)}\} \ge 1-\eta$;
      \item if $\|X\|_{\psi_1} \le s_2$ then  $\mathbb{P}(|X|>t) \le 2e^{-t/Cs_2}$, so $\mathbb{P}\{|X| \le C s_2 \log(2/\eta)\} \ge 1-\eta$,
      \end{enumerate}
      \item $\|X^2\|_{\psi_1} \le \|X\|_{\psi_2}^2$.
      \end{enumerate}
      [...]
      \end{definition}
      [...]
      \begin{lemma}\label{lemma-concentration-cov} Under \cref{eq:assumption_b}, for a sufficiently large universal constant $C$, we have with probability at least $1-\eta$
      \begin{align*}
      \bigg|\mmv\{\hattau(\coefvec)|\Pi\} - \mme \left[ \mmv\{\hattau(\coefvec)|\Pi\} \right] \bigg| &\le \frac{CC_1^4C_2^2\|\coefvec\|_2^2}{J(I-1)}\log(4/\eta) \\
      & \qquad + \frac{CC_1^2C_2\|\coefvec\|_2}{\sqrt{J(I-1)}}
      \sqrt{\mme[\mmv\{\hattau(\coefvec)|\Pi\}]\log(4/\eta)}. \\
      \end{align*}
      \end{lemma}
      [...]
      \begin{lemma}[Lemma 2.1 of \cite{chernozhukov2016empirical}]\label{lemma:coupling-to-kolmogorov}
      Let $X$, $Y$ be real, Borel random variables.
      Suppose that $\mathbb{P}(|X-Y| > \nu) \le \eta$. Then
      \[
      \sup_{t \in \mathbb{R}}\left|\mathbb{P}(X \le t) - \mathbb{P}(Y \le t) \right| \le \eta + \sup_{t \in \mathbb{R}} \mathbb{P}(|Y - t| \le \nu).
      \]
      If $Y \sim N(0,1)$ is standard normal then the RHS of the bound above simplifies to $\eta + 2\nu$.
      \end{lemma}
      [...]
      \begin{lemma}\label{lemma:combine-coupling-with-kolmogorov} Let $X$, $Y$ be real, Borel random variables. Let $\Phi_\sigma(t) = \Phi(t/\sigma)$ be the CDF of a zero-mean Gaussian with variance $\sigma^2$.
      If $\bb{P}(|X-Y| > \nu ) \le \eta$ and $\sup_{t \in \bb{R}}|\bb{P}(Y \le t) - \Phi_\sigma(t)| \le \epsilon$, then
      \[
      \sup_{t \in \bb{R}}|\bb{P}(X \le t) - \Phi_\sigma(t)| \le \eta + 3\epsilon + 2\nu/\sigma.
      \]
      \end{lemma}
      [...]
      \begin{lemma}\label{gaussian-continuity}
      Let $\Phi$ be the standard Gaussian CDF. For any $\eta \in (0,1)$
      \begin{align}
      \sup_{s \in \mathbb{R}} \Big|\Phi\left(\frac{s-\mu_1}{\sigma_1}\right) - \Phi\left(\frac{s-\mu_2}{\sigma_2}\right) \Big| \le \eta + \frac{|\mu_1 - \mu_2|}{\sigma_2} + \frac{|\sigma_1-\sigma_2|}{\sigma_2}\sqrt{2\log(e/\eta)}.
      [...]
      \end{align}
      \end{lemma}
      [...]
      \begin{lemma}\label{lem:pi-measurable-substitution}
      Let $V$ be a discrete, real random variable. For a real, Borel random variable $X$, a cumulative distribution function $F$, and $\varepsilon: \bb{R} \to \bb{R}$, suppose that
      \[
      \sup_{t \in \bb{R}}|\bb{P}(X \le t \mid V) - F(t)| \le \varepsilon(V).
      \]
      Then, if $U = u(V)$ is a $\sigma(V)$-measurable random variable, it also holds that
      \[
      |\bb{P}(X \le U \mid V) - F(U)| \le \varepsilon(V).
      \]
      \end{lemma}
      [...]
      \begin{lemma}\label{lemma:simplified-conditional-clt} Under assumptions (a) and (b), it holds with probability $1 - \eta$  that
      \begin{equation}
      \sup_{t \in \mathbb{R}} \left|\mathbb{P}\left\{\frac{\widehat{{\tau}}^{\Pi}(\coefvec) -  {\tau}^{\Pi}(\coefvec)}{\sqrt{\mme[\mmv\{\hattau(\coefvec)|\Pi\}]}} \le t \middle|\Pi \right\} - \Phi(t)\right|
      \le \eta +
      \frac{CC_1^2C_2\|\coefvec\|_2(I^{-1} + J^{-1})}{\sqrt{\mme[\mmv\{\hattau(\coefvec)|\Pi\}]}}\log(C/\eta)
      \end{equation}
      \end{lemma}
      [...]
      \begin{lemma}\label{lem:tensorize-kolmogorov}
      Let $V$ be a discrete random variable, and $X$ be different $\sigma(V)$-measurable random variable.
      Let $Y$ be a real valued random variable.
      For $F, G$ conditional distribution functions with bounded densities $F'$ and $G'$,
      if for $\eta \in (0,1)$ and some numbers $\Delta(\eta), \Delta' > 0$,
      \begin{equation}
      \mathbb{P}\left\{\sup_{t \in \bb{R}} \left|\bb{P}(Y \le t \mid V) - F(t)\right| \le \Delta(\eta) \right\} \ge 1-\eta,
      \quad\text{and}\;
      \sup_{t \in \bb{R}} \left|\bb{P}(X \le t) - G(t)\right| \le \Delta'       \label{eq:condition_tensorize_kolmogorov}
      \end{equation}
      then, for $Z \sim F$ and $W \sim G$ independent of each other and of $(X, Y, V)$, we have
      \begin{align}
      \sup_{t \in \bb{R}}\left| \bb{P}\{X + Y \le t\} - \bb{P}\{X + Z \le t\}\right| &\le \eta + \Delta(\eta) \label{eq:tensorize-conditional}\\
      \sup_{t \in \bb{R}}\left| \bb{P}\{X + Z \le t\} - \bb{P}\{W + Z \le t\}\right| &\le \Delta' \label{eq:tensorize-unconditional}\\
      \sup_{t \in \bb{R}}\left| \bb{P}\{X + Y \le t\} - \bb{P}\{W + Z \le t\}\right| &\le \eta + \Delta(\eta) + \Delta'. \label{eq:tensorize-combined}
      \end{align}
      \end{lemma}
      [...]
      \begin{lemma}\label{lemma:tying-together}
      For some $\Delta_1>0$, suppose that
      \begin{align}
      \sup_{t \in \mathbb{R}}
      \left|\mathbb{P}\left\{\frac{{{\tau}}^{\Pi}(\coefvec) -  {\tau}(\coefvec)}{\sqrt{\mmv\{{\tau}^{\Pi}(\coefvec)\}}} \le  t  \right\} - \Phi(t)\right| &\le \frac{\Delta_1}{\sqrt{\mmv\{{\tau}^{\Pi}(\coefvec)\}}} \label{eq:ks-unocnditional}
      \intertext{and that with probability at least $1-\eta$,}
      \ \sup_{t \in \mathbb{R}} \left|\mathbb{P}\left\{\frac{\widehat{{\tau}}(\coefvec) -  {\tau}^{\Pi}(\coefvec)}{\sqrt{\mme[\mmv\{\hat{\tau}(\coefvec)|\Pi\}]}} \le  t  \middle| \Pi \right\} - \Phi(t)\right| &\le \eta + \frac{\Delta_2\log(C/\eta)}{\sqrt{\mme[\mmv\{\hat{\tau}(\coefvec)|\Pi\}]}} . \label{eq:ks-conditional}
      \intertext{Then, with $\xi(C,t) = C t \log(C / t)$ and some $\Delta_2>0$, we have}
      \sup_{u \in \mathbb{R}} \left|\mathbb{P}\left\{\frac{\widehat{{\tau}}(\coefvec) -  \tau(\coefvec)}{\sqrt{\mmv\{\hat{\tau}(\coefvec)\}}} \le  u \right\} - \Phi(u)\right| &\le \xi\left(C, \frac{(\Delta_1 + \Delta_2)^{1/3}}{\mmv\{\hat{\tau}(\coefvec)\}^{1/6}}\right).  \label{eq:generic-clt}
      \end{align}
      \end{lemma}
      [...]
      \begin{corollary}[\Cref{thm:clt} in the main paper]\label{cor:clt-appendix}
      Under Assumptions (a) and (b), it holds for universal constants $C, C' > 0$ that
      \[\sup_{t \in \mathbb{R}} \left|\mathbb{P}\left\{\frac{\widehat{{\tau}}(\coefvec) -  \tau(\coefvec)}{\sqrt{\mmv\{\hat{\tau}(\coefvec)\}}} \le  t \right\} - \Phi(t)\right| \le C'\Delta^{1/3}\log(C'/\Delta); \quad \Delta = \left(\frac{C C_1^2C_2\|\coefvec\|_2(I^{-1}+J^{-1})}{\sqrt{\mmv\{\hat{\tau}(\coefvec)\}}}\right).\]
      \end{corollary}
    inherits: ["Assumption 4.6", "Definition 3.4", "Assumption 2.4"]
    depends_on: ["Theorem 4.8"]
    readings: []
symbols:
  - name: "I_gamma, J_gamma"
    meaning: "numbers of buyers and sellers eligible for type gamma; fixed by the design, while the index sets are random (Section 4, Appendix A.1)"
  - name: "sigma_gamma^B, sigma_gamma^S, sigma_gamma^{BS}"
    meaning: "population variances with divisors I, J, IJ, written without a square (Section 4.3)"
  - name: "alpha_gamma^B"
    meaning: "(I - I_gamma) / ((I - 1) I_gamma); similarly alpha_gamma^S with J (eq. (14))"
  - name: "Sigma hat"
    meaning: "the variance estimator of Theorem 4.4; Sigma hat^B, Sigma hat^S, Sigma hat^{BS} are plug-in variances with divisors I_gamma, J_gamma, I_gamma J_gamma, not estimators of Var"
  - name: "Sigma_gamma"
    meaning: "in Appendix A.5, Var of the type estimator"
  - name: "D_i^B"
    meaning: "W_i^B - I_T / I, the same for every type"
```

## What is formalized

`Setting.lean`. Assignments `B → S → Bool`; Assumptions 2.1 to 2.4 as predicates on outcome
models (`StrongNoInterference`, `NoBuyerInterference`, `NoSellerInterference`,
`LocalInterference`). Local interference uses the numbers of treated pairs in row `i` and column
`j`; the paper uses the fractions, which is the same for fixed `I`, `J`. The four types `Ty` and
`tyOf`; Lemma 3.5 (`outcome_eq_of_tyOf_eq`, `outcome_eq_typeOutcomes`); Example 2.5.

`Moments.lean`. The SMRD `smrd IT JT` is `compoundCore (crdOn IT) (fun _ => crdOn JT)`:
independent complete randomizations of buyers and sellers. One-sided moments: for
`linStat s c z = ∑ 1{zᵢ = s} cᵢ`, `E = π_s ∑c` and
`E[linStat s c · linStat s' d] = ±κ(∑cd − ∑c∑d/N) + π_s π_s' ∑c∑d` (`E_linStat_mul`), from
`Var_crdOn_linear'` by polarization. Two-way statistics `∑∑ 1{w^B = sb}1{w^S = ss} x`: first
and second moments in four basic sums `P0 = ∑∑xx'`, `PB = ∑ᵢ rᵢr'ᵢ`, `PS = ∑ⱼ cⱼc'ⱼ`, `PT = TT'`.
These are general facts about two-way sampling without replacement and could move to
`Statistics/DesignBased/`; they stay in the paper folder for now.

`Estimators.lean`. Population quantities `mu`, `dB`, `dS`, `dBS`, `Σ^B`, `Σ^S`, `Σ^{BS}`,
`ξ`, `ζ` exactly as in eqs. (12) and (13) and Theorem 4.3; `ζ = 2 × cross moment`
(`zetaB_eq` and siblings).
`ybarHat` is eq. (10) (`ybarHat_eq_paper` gives the indicator form verbatim). Lemma 4.1,
Theorem 4.2, Lemma A.7, Theorem A.9, and the counterexamples to Theorem 4.3 and to the
three misprinted entries of Lemma A.8.
`Interior B S IT JT` is `0 < I_T < I`, `0 < J_T < J`.

`VarianceEstimator.lean`. The sample quantities of §4.4 with sums over `I_γ`, `J_γ` written as
indicator-weighted sums; `sigmaHatGen DJ DI` with `sigmaHat` (`DJ = J`, `DI = I`) and
`sigmaHatPrinted` (`J − 1`, `I − 1`). On the support every sample quantity is a fixed linear
combination of `T₁ = ∑_{I_γ} r̂ᵢ²`, `T₂ = ∑_{J_γ} ĉⱼ²`, `Ȳ̂²` and `T₄ = ∑∑ y²`; their
expectations come from the moment lemmas; the corrected Theorem 4.4 is then a rational identity.

`Bounds.lean`. The bias of the printed `Σ̂`, the strict counterexample, Theorem 4.5 and its
failure with the printed `Σ̂`, Lemma A.18's failure and the `ℓ¹` repair
(`var_linear_comb_le`).

`Appendix.lean`. Lemmas A.2, A.3, A.10 (both arms of a completely randomized experiment),
A.11, A.12, A.13, A.14 (corrected) and A.15. `B^B` and `B^S` (eq. (A.8)) are defined in closed
form, `(J − J_γ)/(J_γ(J − 1)) · (1/(IJ))∑∑(y − ȳᵢ)²`, the SRSWOR variance of a partial row mean
averaged over rows (Lemma A.10). The paper writes them as averages over all `J_γ`-subsets; the
two agree by Lemma A.10, which the formalization does not restate for subset averages.

`Witness.lean`. A `4 × 4` SMRD with `I_T = J_T = 2` is interior and has two buyers and two
sellers of every type, so every hypothesis is satisfiable.

## What is not formalized, and why

- Definitions 3.1 and 3.2 and Remark 3.3: general MRDs and the motivation for the SMRD. The
  formalization works with the SMRD.
- Lemma A.4: see above.
- Assumption 4.6, Theorems 4.7 and A.19, Theorem 4.8, Remark 4.9, Lemmas A.20 to A.26, and
  Appendix B (B.1 to B.20): asymptotic. I read the CLT proof for structure but did not check it
  line by line; Lemma B.10 (expected conditional covariance) is a finite-sample statement I did
  not verify. The four cited ingredients of the CLT proof stand upstream (PaperLib, under
  `Probability/`) as follows:
  - **Li and Ding (2017, Theorem 3)**, the finite-population CLT behind the conditional CLT of
    Appendix B: partial. `CentralLimitTheorem/FinitePopulationCLT.lean` has the Hájek and
    Li–Ding univariate and multivariate CLTs under complete randomization with two arms
    (`tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure`,
    `tendstoInDistribution_diffInMeans_creSubsetMeasure`,
    `tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure`). Gap: Theorem 3 is
    stated for general multi-arm designs and arbitrary linear combinations of arm means; the
    paper applies it conditionally on the seller assignment, which would also need the SMRD
    written as a complete randomization of buyers given sellers.
  - **Shi and Ding (2022, Theorem S4)**, a Berry–Esseen bound for design-based estimators:
    absent. Nearest: `Combinatorics/RandomPermutation/CombinatorialCLT.lean`, a Bolthausen–Stein
    `W₁` bound (`wassersteinEDist_one_linearStat_gaussianReal_le`) and Hoeffding's
    combinatorial CLT for linear permutation statistics. Gap: Theorem S4 bounds the Kolmogorov
    distance, with explicit constants, for multi-arm complete randomization; a `W₁` bound gives
    only a square-root Kolmogorov rate. The `CentralLimitTheorem/BerryEsseen/` files cover
    independent sums. Searched: `Shi.?Ding`, `Berry.?Esseen`, `finite.?population`,
    `creSubsetMeasure` and `complete randomization` in `BerryEsseen/` and
    `RandomPermutation/`.
  - **Talagrand (1995, Theorem 5.1)**, convex-distance concentration for random permutations:
    partial. `Concentration/TalagrandConvex.lean` has Theorem 4.1.1 for finite products of
    probability spaces (`talagrand_convexDist_concentration`,
    `talagrand_convexDist_measureReal_compl_le`). Gap: Theorem 5.1 is the version for the
    uniform measure on permutations, which is not a product space. Searched: `Talagrand`,
    `convex.?distance`, and `permutation`, `Perm` in the `Talagrand*.lean` files.
  - **Chernozhukov, Chetverikov and Kato (2016, Lemma 2.1)**, the coupling-to-Kolmogorov
    inequality `sup_t |P(X ≤ t) − P(Y ≤ t)| ≤ η + sup_t P(|Y − t| ≤ ν)` when
    `P(|X − Y| > ν) ≤ η`: absent, though elementary. Searched: `Chernozhukov`,
    `kolmogorov.?dist`, `levy.?concentration`, `Lévy concentration`,
    `coupling.{0,20}kolmogorov` across `.lake/packages`, `vendor` and `ExperimentLib`. The
    nearest Kolmogorov-distance results are paper-specific (for example
    `ExperimentLib/Papers/Harshaw/Kolmogorov.lean`, via Rinott's dependency-graph bound).

  The search command was
  `rg -i -g '*.lean' -e 'Li.?Ding|Shi.?Ding|Talagrand|Chernozhukov|Berry.?Esseen' .lake/packages
  vendor ExperimentLib`, followed by the targeted searches above.

## Statement grades

```yaml
- alias: "assumption_2_1"
  label: "Assumption 2.1"
  grade: "matched"
  back_translation: |
    Definition. Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential
    outcomes y_ij(w). Strong no-interference: for all w, w', (i,j), w_ij = w'_ij implies y_ij(w) =
    y_ij(w').
- alias: "assumption_2_2"
  label: "Assumption 2.2"
  grade: "matched"
  back_translation: |
    Definition. Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential
    outcomes y_ij(w). No interference for buyers: y_ij(w) = y_ij(w') whenever w and w' agree on the
    whole of buyer i's row (all sellers j').
- alias: "assumption_2_3"
  label: "Assumption 2.3"
  grade: "matched"
  back_translation: |
    Definition. Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential
    outcomes y_ij(w). No interference for sellers: y_ij(w) = y_ij(w') whenever w and w' agree on the
    whole of seller j's column (all buyers i').
- alias: "assumption_2_4"
  label: "Assumption 2.4"
  grade: "matched"
  back_translation: |
    Definition. Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential
    outcomes y_ij(w). Local interference: y_ij(w) = y_ij(w') whenever w_ij = w'_ij and the numbers
    of treated pairs in row i and in column j are the same (equivalently the fractions, since I and
    J are fixed).
- alias: "assumption_2_4_of_2_1"
  label: "Assumption 2.4"
  grade: "side result"
  back_translation: |
    Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential outcomes
    y_ij(w). Strong no-interference implies local interference.
- alias: "example_2_5"
  label: "Example 2.5"
  grade: "matched"
  back_translation: |
    Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS). For any reals m_ij, eta,
    rc_i, ra_j, the revenue y_ij(w) = (m_ij + eta w_ij)[J rc_i (mbar_i + eta wbar_i) + I ra_j
    (mbar_j + eta wbar_j)] satisfies local interference. The formula is a definition; that it is the
    Nash equilibrium is not stated.
- alias: "example_2_5_profit"
  label: "Example 2.5"
  grade: "matched"
  back_translation: |
    Same setting. For any reals m_ij, eta, rc_i, ra_j, the profit pi_ij(w) = {(1 - rc_i - ra_j) m_ij
    - (rc_i + ra_j) eta w_ij}[J rc_i (mbar_i + eta wbar_i) + I ra_j (mbar_j + eta wbar_j)] satisfies
    local interference. The formula is a definition; that it is the Nash equilibrium is not stated.
- alias: "definition_3_4"
  label: "Definition 3.4"
  grade: "matched"
  back_translation: |
    Definition. For I_T ≤ I and J_T ≤ J, the product of the uniform law on 0/1 buyer vectors with
    I_T ones and the uniform law on seller vectors with J_T ones; pair (i,j) is treated when both
    are selected. The values I_T, J_T equal to 0 or the full size, which the paper excludes, are
    allowed by the object but by no theorem.
- alias: "lemma_3_5"
  label: "Lemma 3.5"
  grade: "matched"
  back_translation: |
    Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential outcomes
    y_ij(w). y is locally interfering; (w^B,w^S), (w'^B,w'^S) are selections with equal numbers of
    selected buyers and of selected sellers; w, w' are the conjunctive assignments. If pair (i,j)
    has the same type under both, y_ij(w) = y_ij(w').
- alias: "lemma_3_5_typeOutcomes"
  label: "Lemma 3.5"
  grade: "matched"
  back_translation: |
    Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential outcomes
    y_ij(w). If y is locally interfering there is a type-indexed table (chosen from any selection
    with I_T, J_T giving (i,j) type g, and 0 if none) with y_ij(w) = y_ij(type of (i,j)) for every
    selection with I_T buyers and J_T sellers.
- alias: "lemma_A_1"
  label: "Lemma A.1"
  grade: "regularity"
  back_translation: |
    Buyers B (I = |B|), sellers S (J = |S|), assignments w in {0,1}^(BxS), potential outcomes
    y_ij(w). y is locally interfering; (w^B,w^S), (w'^B,w'^S) are selections with equal numbers of
    selected buyers and of selected sellers; w, w' are the conjunctive assignments. If pair (i,j)
    has the same type under both, y_ij(w) = y_ij(w'). (Same declaration as Lemma 3.5. The equal
    counts and conjunctive form are the appendix's standing restriction to one SMRD.)
- alias: "lemma_4_1"
  label: "Lemma 4.1"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For every type g and
    table y, E[Ybar_g] = the grand mean of y(g).
- alias: "lemma_A_5"
  label: "Lemma A.5"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For every type g and
    table y, E[Ybar_g] = the grand mean of y(g).
- alias: "thm_4_2"
  label: "Theorem 4.2"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For all coefficients
    beta_g, E[sum_g beta_g Ybar_g] = sum_g beta_g ybar_g, with ybar_g the grand mean of y(g).
- alias: "thm_A_6"
  label: "Theorem A.6"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For all coefficients
    beta_g, E[sum_g beta_g Ybar_g] = sum_g beta_g ybar_g, with ybar_g the grand mean of y(g).
- alias: "lemma_A_2"
  label: "Lemma A.2"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). For every type
    and every assignment of positive probability, Ybar_g = ybar_g + (1/I_g) sum_{I_g(w)} dB_i +
    (1/J_g) sum_{J_g(w)} dS_j + (1/(I_g J_g)) sum_{I_g(w)} sum_{J_g(w)} dBS_ij.
- alias: "lemma_A_3_mean"
  label: "Lemma A.3"
  grade: "matched"
  back_translation: |
    N units, a uniform K-subset with 0 ≤ K ≤ N, W_i its indicator: E[W_i - K/N] = 0 for every i.
- alias: "lemma_A_3_cov"
  label: "Lemma A.3"
  grade: "matched"
  back_translation: |
    N ≥ 2 units, a uniform K-subset: Cov(W_i, W_i') = K(N-K)/N^2 if i = i' and -K(N-K)/(N^2 (N-1))
    otherwise. These are also the covariances of D_i = W_i - K/N.
- alias: "lemma_A_3_indep"
  label: "Lemma A.3"
  grade: "matched"
  back_translation: |
    Independent uniform draws of an I_T-subset of buyers and a J_T-subset of sellers: Cov(f(w^B),
    h(w^S)) = 0 for all real f, h.
- alias: "lemma_A_7"
  label: "Lemma A.7"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For every g, Var(Ybar_g) = alpha^B
    Sigma^B + alpha^S Sigma^S + alpha^B alpha^S Sigma^BS.
- alias: "thm_A_9"
  label: "Theorem A.9"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. For all
    types g, g' (equal or not), Cov(Ybar_g, Ybar_g') = nu^B zeta^B + nu^S zeta^S + 2 nu^B nu^S
    zeta^BS.
- alias: "thm_4_3"
  label: "Theorem 4.3"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. For all
    types g, g' (equal or not), Cov(Ybar_g, Ybar_g') = nu^B zeta^B + nu^S zeta^S + 2 nu^B nu^S
    zeta^BS. (The interaction term has the factor 2 that the main text omits.)
- alias: "thm_4_3_counterexample"
  label: "Theorem 4.3"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. In every
    such design there is a table y with Cov(Ybar_tt, Ybar_tt) different from nu^B zeta^B + nu^S
    zeta^S + nu^B nu^S zeta^BS at (tt,tt), the formula as printed in Theorem 4.3.
- alias: "lemma_A_8"
  label: "Lemma A.8"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. For all
    types g, g' (equal or not), Cov(Ybar_g, Ybar_g') = nu^B zeta^B + nu^S zeta^S + 2 nu^B nu^S
    zeta^BS. (One general formula covering all six pairs of Lemma A.8.)
- alias: "lemma_A_8_counterexample"
  label: "Lemma A.8"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. With
    every table equal to the single column 1{j=j0}: the printed (ib,cc) expression -zeta^B/(2(I-1))
    - J_C zeta^S/(2 J_T (J-1)) - J_C zeta^BS/(2(I-1) J_T (J-1)), J_C = J - J_T, is negative while
    Cov(Ybar_ib, Ybar_cc) is positive. Only the seller term is exercised.
- alias: "lemma_A_8_tt_is_counterexample"
  label: "Lemma A.8"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. With
    every table equal to a single cell: Cov(Ybar_tt, Ybar_is) is strictly below the printed (tt,is)
    expression -zeta^B/(2(I-1)) + J_C zeta^S/(2 J_T (J-1)) - J_C zeta^BS/(2 I J_T (J-1)).
- alias: "lemma_A_8_is_cc_counterexample"
  label: "Lemma A.8"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). nu^B(g,g') = alpha^B_g/2 if g, g' share
    the buyer side, else -1/(2(I-1)); nu^S likewise for sellers; zeta^x(g,g') = Sigma^x_g +
    Sigma^x_g' - xi^x(g,g'), xi^x the mean squared difference of the two deviation arrays. If 2 I_T
    != I, with every table equal to a single row: Cov(Ybar_is, Ybar_cc) differs from the printed
    (is,cc) expression I_C zeta^B/(2 I_T (I-1)) - zeta^S/(2(J-1)) - I_C zeta^BS/(2 I_T (I-1)(J-1)),
    I_C = I - I_T. Only the buyer term is exercised.
- alias: "thm_4_4"
  label: "Theorem 4.4"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g ≥ 2 and J_g ≥ 2, E[SigHat_g] = Var(Ybar_g) for every table.
- alias: "thm_4_4_bias"
  label: "Theorem 4.4"
  grade: "side result"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g ≥ 2 and J_g ≥ 2, E[SigPr_g] = Var(Ybar_g) - cB E[R^B] - cS E[R^S], with cB =
    a/(1-a) (J-J_g)/(J_g-1) (1/(J-1) - 1/J) and cS = b/(1-b) (I-I_g)/(I_g-1) (1/(I-1) - 1/I).
- alias: "thm_4_4_counterexample"
  label: "Theorem 4.4"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g ≥ 2 and J_g ≥ 2 and type g has the single-column table 1{j=j0}, E[SigPr_g] <
    Var(Ybar_g), in every such design.
- alias: "thm_A_16"
  label: "Theorem A.16"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g ≥ 2 and J_g ≥ 2, E[SigHat_g] = Var(Ybar_g) for every table.
- alias: "thm_A_16_counterexample"
  label: "Theorem A.16"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g ≥ 2 and J_g ≥ 2 and type g has the single-column table 1{j=j0}, E[SigPr_g] <
    Var(Ybar_g), in every such design.
- alias: "thm_4_5"
  label: "Theorem 4.5"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). For any types g, g' with I_g, J_g, I_g', J_g' ≥ 2 and every table, Var(Ybar_g - Ybar_g')
    ≤ E[2(SigHat_g + SigHat_g')].
- alias: "thm_4_5_counterexample"
  label: "Theorem 4.5"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_T ≥ 2, I - I_T ≥ 2, J - J_T ≥ 2, with y(ib) = 1{j=j0}, y(cc) = -1{j=j0} and zero
    otherwise, E[2(SigPr_ib + SigPr_cc)] < Var(Ybar_ib - Ybar_cc).
- alias: "thm_A_17"
  label: "Theorem A.17"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). For any types g, g' with I_g, J_g, I_g', J_g' ≥ 2 and every table, Var(Ybar_g - Ybar_g')
    ≤ E[2(SigHat_g + SigHat_g')].
- alias: "thm_A_17_counterexample"
  label: "Theorem A.17"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_T ≥ 2, I - I_T ≥ 2, J - J_T ≥ 2, with y(ib) = 1{j=j0}, y(cc) = -1{j=j0} and zero
    otherwise, E[2(SigPr_ib + SigPr_cc)] < Var(Ybar_ib - Ybar_cc).
- alias: "lemma_A_18_printed_counterexample"
  label: "Lemma A.18"
  grade: "counterexample"
  back_translation: |
    SMRD with 0 < I_T < I, 0 < J_T < J, I_tt ≥ 2, and J_tt ≥ 2. The outcomes under type tt are 1
    in one column j0 and 0 elsewhere, and all outcomes under the other types are 0; beta =
    (-1,0,0,1) on (cc,ib,is,tt). Let SigPr_g be the estimator printed in Theorem 4.4 (divisors J - 1
    and I - 1) and V = sum_g beta_g^2 SigPr_g + sum over ordered pairs g != h of beta_g beta_h
    (SigPr_g + SigPr_h). Then E[V] < 0 < Var(sum_g beta_g Ybar_g).
- alias: "lemma_A_18_counterexample"
  label: "Lemma A.18"
  grade: "side result"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). beta = (-1,0,0,1) on (cc,ib,is,tt); y(tt) a single cell, other tables zero; I_g, J_g ≥ 2
    for cc and tt. Let V(s) = sum_g beta_g^2 s_g + sum over ordered pairs g != h of beta_g beta_h
    (s_g + s_h). Then E[V(SigHat)] < 0 < Var(sum_g beta_g Ybar_g). This refutes eq. (15) built from
    the unbiased SigHat, not from the printed SigPr.
- alias: "lemma_A_18_unordered_counterexample"
  label: "Lemma A.18"
  grade: "counterexample"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). Same beta and tables. With V_u(s) = sum_g beta_g^2 s_g + (1/2) sum over ordered pairs g !=
    h of beta_g beta_h (s_g + s_h), E[V_u(SigHat)] < Var(sum_g beta_g Ybar_g). V_u is identically 0
    at this beta for any s, so the same holds with the printed SigPr.
- alias: "lemma_A_18"
  label: "Lemma A.18"
  grade: "repair"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). If I_g, J_g ≥ 2 for all four types, then for every beta and table, Var(sum_g beta_g
    Ybar_g) ≤ E[(sum_g |beta_g|)(sum_g |beta_g| SigHat_g)]. The expression equals eq. (15) with
    |beta_g beta_h| in place of beta_g beta_h and the cross sum over unordered pairs.
- alias: "lemma_A_10_mean"
  label: "Lemma A.10"
  grade: "matched"
  back_translation: |
    N units, a uniform K-subset, one arm (selected, n = K, or unselected, n = N-K) with n ≥ 2 and N
    ≥ 2; ybar and s = population mean and variance (divisor N); Ybar_hat, S_hat = arm mean and arm
    variance (divisor n). E[Ybar_hat] = ybar.
- alias: "lemma_A_10_var"
  label: "Lemma A.10"
  grade: "matched"
  back_translation: |
    N units, a uniform K-subset, one arm (selected, n = K, or unselected, n = N-K) with n ≥ 2 and N
    ≥ 2; ybar and s = population mean and variance (divisor N); Ybar_hat, S_hat = arm mean and arm
    variance (divisor n). Var(Ybar_hat) = (N-n)/(n (N-1)) s.
- alias: "lemma_A_10_sampleVar"
  label: "Lemma A.10"
  grade: "matched"
  back_translation: |
    N units, a uniform K-subset, one arm (selected, n = K, or unselected, n = N-K) with n ≥ 2 and N
    ≥ 2; ybar and s = population mean and variance (divisor N); Ybar_hat, S_hat = arm mean and arm
    variance (divisor n). E[S_hat] = (n-1)/n N/(N-1) s.
- alias: "lemma_A_10_unbiased"
  label: "Lemma A.10"
  grade: "matched"
  back_translation: |
    N units, a uniform K-subset, one arm (selected, n = K, or unselected, n = N-K) with n ≥ 2 and N
    ≥ 2; ybar and s = population mean and variance (divisor N); Ybar_hat, S_hat = arm mean and arm
    variance (divisor n). E[(N-n)/((n-1) N) S_hat] = Var(Ybar_hat).
- alias: "lemma_A_11"
  label: "Lemma A.11"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). B^B_g =
    (J-J_g)/(J_g (J-1)) times the mean over (i,j) of (y_ij(g) - row mean_i)^2; B^S_g = (I-I_g)/(I_g
    (I-1)) times the mean of (y_ij(g) - column mean_j)^2. For every g, E[sum_{i in I_g(w)} (rhat_i -
    ybar_g)^2] = I_g (Sigma^B_g + B^B_g). B^B_g is in closed form; the paper writes it as an average
    over all J_g-subsets of sellers, which is equal to it.
- alias: "lemma_A_12"
  label: "Lemma A.12"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). B^B_g = (J-J_g)/(J_g (J-1)) times the mean over (i,j) of (y_ij(g) - row mean_i)^2; B^S_g =
    (I-I_g)/(I_g (I-1)) times the mean of (y_ij(g) - column mean_j)^2. For every g, E[SigB] =
    Sigma^B_g - Var(Ybar_g) + B^B_g.
- alias: "lemma_A_13"
  label: "Lemma A.13"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). B^B_g = (J-J_g)/(J_g (J-1)) times the mean over (i,j) of (y_ij(g) - row mean_i)^2; B^S_g =
    (I-I_g)/(I_g (I-1)) times the mean of (y_ij(g) - column mean_j)^2. For every g, E[SigS] =
    Sigma^S_g - Var(Ybar_g) + B^S_g.
- alias: "lemma_A_14"
  label: "Lemma A.14"
  grade: "repair"
  back_translation: |
    For nonempty B, S and any real table x with grand mean m, row means r_i, column means c_j:
    sum_ij (x_ij - m)^2 = J sum_i (r_i - m)^2 + I sum_j (c_j - m)^2 + sum_ij (x_ij - r_i - c_j +
    m)^2.
- alias: "lemma_A_14_counterexample"
  label: "Lemma A.14"
  grade: "counterexample"
  back_translation: |
    If I != 0, I != J and J ≥ 2, then for x_ij = 1{j=j0} the printed identity, with J on both the
    row and the column term, fails.
- alias: "lemma_A_15"
  label: "Lemma A.15"
  grade: "matched"
  back_translation: |
    SMRD: I_T of I buyers and, independently, J_T of J sellers are selected uniformly, 0 < I_T < I,
    0 < J_T < J. Types cc, ib, is, tt record which of buyer and seller is selected; y_ij(g) is an
    arbitrary type-indexed table; I_g is I_T or I - I_T and J_g is J_T or J - J_T according to the
    sides of g; Ybar_g is the mean of y_ij(g) over the I_g J_g pairs of type g. For a table x with
    grand mean m: dB_i = row mean - m, dS_j = column mean - m, dBS_ij = x_ij - row mean - column
    mean + m; Sigma^B, Sigma^S, Sigma^BS are the averages of their squares for y(g). alpha^B_g = (I
    - I_g)/(I_g (I-1)), alpha^S_g = (J - J_g)/(J_g (J-1)). For a realized assignment, I_g(w), J_g(w)
    are the buyers and sellers on g's sides; rhat_i, chat_j are the sample row and column means;
    SigB, SigS, SigBS are the sample analogues of Sigma^B, Sigma^S, Sigma^BS about Ybar_g; R^B, R^S
    are the block means of (y - rhat_i)^2 and (y - chat_j)^2. With a = alpha^B_g, b = alpha^S_g,
    H(D_J, D_I) = (a SigB + b SigS + ab SigBS)/((1-a)(1-b)) - a/(1-a) R^B (J-J_g)/((J_g-1) D_J) -
    b/(1-b) R^S (I-I_g)/((I_g-1) D_I). SigHat_g = H(J, I); the printed estimator SigPr_g = H(J-1,
    I-1). B^B_g = (J-J_g)/(J_g (J-1)) times the mean over (i,j) of (y_ij(g) - row mean_i)^2; B^S_g =
    (I-I_g)/(I_g (I-1)) times the mean of (y_ij(g) - column mean_j)^2. For every g, E[SigBS] =
    Sigma^BS_g + Var(Ybar_g) - B^B_g - B^S_g.
```

## Proof sketches

```yaml
- label: "Assumption 2.1"
  sketch: |
    A definition: `StrongNoInterference y` says the outcome of pair (i, j) is unchanged when the
    assignment changes elsewhere but keeps the same `w i j`. There is nothing to prove.
- label: "Assumption 2.2"
  sketch: |
    A definition: `NoBuyerInterference y` says the outcome of (i, j) depends on the assignment
    only through buyer i's row. There is nothing to prove.
- label: "Assumption 2.3"
  sketch: |
    A definition: `NoSellerInterference y` says the outcome of (i, j) depends on the assignment
    only through seller j's column. There is nothing to prove.
- label: "Assumption 2.4"
  sketch: |
    A definition: `LocalInterference y` says the outcome of (i, j) depends on the assignment
    only through `w i j`, the number of treated sellers in row i (`rowCount`) and the number of
    treated buyers in column j (`colCount`). The paper uses fractions, which are the same for
    fixed I and J. The companion `localInterference_of_strong` is immediate: if the outcome
    depends only on `w i j`, it depends on `w i j` and any further data.
- label: "Definition 3.4"
  sketch: |
    A definition: `smrd IT JT` is `compoundCore (crdOn IT) (fun _ => crdOn JT)`, a uniform set
    of I_T buyers crossed with an independent uniform set of J_T sellers, as a Causalean
    `FiniteDesign` on pairs of selection vectors. The pair (i, j) is treated when both are
    selected (`conj`). There is nothing to prove.
- label: "Example 2.5"
  sketch: |
    `example25Revenue` writes the equilibrium revenue of eq. (2) as a function of `w i j`,
    `rowCount w i` and `colCount w j` and the fixed primitives. `example_2_5_localInterference`
    is then a rewrite: if two assignments agree on those three numbers, the two expressions are
    literally equal, so `simp only` closes the goal. The Lean does not re-derive the
    equilibrium: the revenue formula is taken as given, so the misprinted first-order condition
    in the paper does not enter. `example_2_5_profit_localInterference` does the same for the
    profit formula.
- label: "Lemma 3.5"
  sketch: |
    Under `LocalInterference`, two SMRD assignments with the same type for (i, j) have the same
    `w i j` (both sides selected or not). Because `selCount wb` and `selCount ws` are fixed,
    `rowCount_conj` and `colCount_conj` show the row count is J_T if buyer i is selected and 0
    otherwise, and the column count is I_T if seller j is selected and 0 otherwise. So the three
    arguments of local interference agree and `outcome_eq_of_tyOf_eq` follows.
    `outcome_eq_typeOutcomes` picks any SMRD assignment of the right type with
    `Classical.choose` to define the table `typeOutcomes`, and applies the first result.
- label: "Lemma 4.1"
  sketch: |
    By `ybarHat_eq_paper`, Ȳ̂γ is the two-way statistic `twoStat γ.b γ.s (y γ)` divided by I_γ
    J_γ. `E_twoStat` computes its expectation by iterating over the buyer and seller
    randomizations (`E_smrd`) with `E_linStat`, giving π_B π_S ∑∑ y_ij(γ), where π_B I = I_γ and
    π_S J = J_γ. Dividing by I_γ J_γ leaves the grand mean `mu (y γ)`, by `field_simp` after
    unfolding `nB`, `nS`. The proof uses only the first moment of complete randomization
    (`crdOn_mean`), not the variance.
- label: "Lemma A.1"
  sketch: |
    The appendix restricts to one conjunctive SMRD, so this is `outcome_eq_of_tyOf_eq` (Lemma
    3.5): equal types give equal selections for buyer i and seller j, and equal `selCount` gives
    equal row and column counts, so `LocalInterference` applies. The paper's proof argues the
    converse direction (the local-interference conditions imply equal types), which does not give
    the claim.
- label: "Lemma A.10"
  sketch: |
    The four parts are proved for one arm of `crdOn K`, either side s. The mean
    `lemma_A_10_mean` is `E_linStat` divided by the arm size. The variance `lemma_A_10_var` is
    `FiniteDesign.Var_eq` and the polarized second moment `E_linStat_mul` (itself from
    `Var_crdOn_linear'`), with `popVar_mul` rewriting N s_y as ∑y² − (∑y)²/N and `field_simp;
    ring` closing it. For `lemma_A_10_sampleVar`, on the support the sample variance equals
    (1/n)∑1{z=s}y² − Ȳ̂² (`sum_mul_sub_sq`, `sum_bsel_of_supp`), so its expectation follows from
    `E_linStat` and the second moment. `lemma_A_10_unbiased` multiplies by (N−n)/((n−1)N) and
    compares with the variance. The proof uses `Var_crdOn_linear'` rather than PaperLib's
    `integral_uniformSampleVarHT_uniformSubsetMeasure`.
- label: "Lemma A.11"
  sketch: |
    Expand each square on the support: ∑_{I_γ}(r̂ᵢ − ȳ)² = T₁ − 2ȳ I_γ Ȳ̂ + ȳ² I_γ, using
    `sum_aW_rowHat` and `sum_aW`. Take expectations with `E_smrd_congr_supp`, linearity, and
    `E_ybarHat` (E Ȳ̂ = ȳ). `E_T1_div` gives E[T₁]/I_γ = Σ^B + B^B + ȳ², obtained from `E_T1`,
    `crossB_eq`, `sumsq_row` (∑∑(x − x̄ᵢ)² = Q₀ − Q_B/J) and the closed form of `bB`. Combining
    gives I_γ(Σ^B + B^B). The Lean works with the closed form of B^B, which the paper defines as
    an average over subsets.
- label: "Lemma A.12"
  sketch: |
    On the support, `sigBHat_eq` shows Σ̂^B = T₁/I_γ − Ȳ̂² (via `sum_mul_sub_sq` and
    `sum_aW_rowHat`). Its expectation is E[T₁]/I_γ − E[Ȳ̂²], where `E_T1_div` gives Σ^B + B^B +
    ȳ² and `E_ybarHat_sq_eq` gives Var(Ȳ̂γ) + ȳ² (from `E_ybarHat`). The ȳ² cancel, leaving Σ^B
    − Var(Ȳ̂γ) + B^B. The Lean uses the closed form of B^B in
    place of the paper's average over subsets.
- label: "Lemma A.13"
  sketch: |
    The seller-side mirror of Lemma A.12. `sigSHat_eq` gives Σ̂^S = T₂/J_γ − Ȳ̂² on the support.
    `E_T2_div` gives E[T₂]/J_γ = Σ^S + B^S + ȳ² (from `E_T2`, `crossS_eq`, `sumsq_col`), and
    `E_ybarHat_sq_eq` gives E[Ȳ̂²] = Var + ȳ², so E[Σ̂^S] = Σ^S − Var(Ȳ̂γ) + B^S. The paper's
    proof uses the sample mean where the population mean is meant in B^S; the Lean's closed form
    avoids this.
- label: "Lemma A.14"
  sketch: |
    Corrected. `lemma_A_14` expresses ∑∑(x − x̄)² in the four sums via `sumsq_mu` (Q₀ −
    Q_T/(IJ)), and each of J ∑(x̄ᵢ − x̄)², I ∑(x̄ⱼ − x̄)² and ∑∑ δ^{BS}² via `crossB_eq`,
    `crossS_eq`, `crossBS_eq`, so the identity is a rational identity closed by `field_simp;
    ring`. The column term carries the factor I (the number of buyers summed over each column),
    not J as printed. For `lemma_A_14_printed_false`, take the single-column table: Σ^B = Σ^{BS}
    = 0 and ∑ δ^S² = J Σ^S > 0 (`colTable_sigmas`), so the printed and true right-hand sides
    differ by (J − I) ∑ δ^S², which is nonzero when I ≠ J.
- label: "Lemma A.15"
  sketch: |
    On the support, `sigBSHat_eq` shows Σ̂^{BS} = R̂^B − Σ̂^S, and `resBHat_eq`, `sigSHat_eq`
    write that as T₄/(I_γJ_γ) − T₁/I_γ − (T₂/J_γ − Ȳ̂²). Take expectations with `E_T1_div`,
    `E_T2_div`, `E_T4_div` (E[T₄]/(I_γ J_γ) = Q₀/(IJ)) and `E_ybarHat_sq_eq`. Lemma A.14 divided
    by IJ gives Σ^{BS} = Q₀/(IJ) − ȳ² − Σ^B − Σ^S (`key`), and `ring` finishes: E[Σ̂^{BS}] =
    Σ^{BS} + Var(Ȳ̂γ) − B^B − B^S. The paper's proof drops a square in one line; the Lean does
    not follow that line.
- label: "Lemma A.18"
  sketch: |
    Corrected. The printed estimator `youngHat` uses the signed products β_γ β_γ' (Σ̂_γ +
    Σ̂_γ'), but the Young-type bound 2 β_γ β_γ' Cov ≤ |β_γ β_γ'| (Var + Var) needs absolute
    values (`mul_cov_le`). For the average effect β = (−1, 0, 0, 1), `youngHat_ate` shows
    `youngHat` equals −(Σ̂_cc + Σ̂_tt) and `youngHatUnordered_ate` shows the unordered reading
    is 0. Take the single treated cell `ateTable`: the cc outcomes vanish, so `Var_ybarHat_zero`
    gives Var Ȳ̂cc = 0, and Var Ȳ̂tt > 0 (`Var_ybarHat_ateTable_pos`, from
    `sigBS_cellTable_pos`). With `E_sigmaHat`, `lemma_A_18_false` gives expectation −Var Ȳ̂tt <
    0 < Var τ̂, and `lemma_A_18_unordered_false` gives 0 < Var τ̂. With the printed
    Σ̂, `lemma_A_18_printed_false` takes a single treated column: the cc table is zero, so the
    expectation is −E[Σ̂_tt], and the downward bias of Σ̂_tt (`biasB` times E[R̂^B]) is a fraction
    (I − I_γ)/(I (I_γ − 1)(J − 1)) < 1 of Var Ȳ̂tt, so E[Σ̂_tt] > 0. The repair `E_l1Hat_ge` shows
    (∑|β|)(∑|β| Σ̂) is conservative for every β: `var_linear_comb_le` bounds Var(∑ cᵢXᵢ) ≤
    (∑|cᵢ|)(∑|cᵢ| Var Xᵢ) by `mul_cov_le` and `FiniteDesign.Var_linear_comb`, and `E_sigmaHat`
    turns each Var into E Σ̂.
- label: "Lemma A.2"
  sketch: |
    Write each table as y_ij = ȳ + δ^B_i + δ^S_j + δ^{BS}_ij, which is the definition of `dB`,
    `dS`, `dBS` (`ring`). On the support of the SMRD, `sum_aW` and `sum_bW` give ∑ 1{i ∈ I_γ} =
    I_γ and ∑ 1{j ∈ J_γ} = J_γ (from `sum_bsel_of_supp`). Substituting the decomposition into
    `twoStat`, splitting the sum of four terms and using those counts gives the stated
    representation of `ybarHat`. The Lean takes this route directly, with no use of Lemma A.4.
- label: "Lemma A.3"
  sketch: |
    `lemma_A_3_mean` is `E_bsel` (an indicator has mean K/N) minus the constant K/N.
    `lemma_A_3_cov` reads W_i as `linStat true` of a unit vector (`linStat_single`) and applies
    the polarized second moment `E_linStat_mul`, then subtracts the product of means; the cases
    i = i' and i ≠ i' give K(N−K)/N² and −K(N−K)/(N²(N−1)) by `field_simp`. Demeaning does not
    change covariances, so the demeaned statement follows. `lemma_A_3_indep` writes the SMRD
    expectation as an iterated expectation (`E_smrd`), where the buyer function factors out of
    the inner seller expectation, so Cov = 0.
- label: "Lemma A.5"
  sketch: |
    Lemma A.5 restates Lemma 4.1 and is tagged to the same declaration, `E_ybarHat`. The proof
    is the one given for Lemma 4.1: the first moment of the two-way statistic (`E_twoStat`)
    divided by I_γ J_γ.
- label: "Lemma A.7"
  sketch: |
    The proof is a corollary of the covariance theorem. `Var_ybarHat` writes Var as Cov of
    `ybarHat γ` with itself (`FiniteDesign.Cov_self`), applies `Cov_ybarHat` with γ' = γ, and
    replaces each ζ by 2 Σ (`zetaB_eq`, `zetaS_eq`, `zetaBS_eq`). With γ = γ' both ν factors
    equal α/2, so the result is α^B Σ^B + α^S Σ^S + α^B α^S Σ^{BS} by `ring`. The Lean route
    differs from the paper's, which goes through the error terms of Lemma A.4.
- label: "Lemma A.8"
  sketch: |
    The correct pairwise covariances are the six cases of Theorem A.9 (`Cov_ybarHat`), so Lemma
    A.8's entries are checked against that formula. Three printed entries are false, and each
    has a Lean refutation using a table on which only one of Σ^B, Σ^S, Σ^{BS} is nonzero. For
    (ib, cc), `lemma_A_8_ib_cc_printed_false` uses the single-column table (`colTable_sigmas`:
    Σ^B = Σ^{BS} = 0, Σ^S > 0): the printed seller weight −J_C/(2 J_T (J − 1)) is negative,
    while the true weight ν^S = α^S/2 = J_T/(2 J_C (J − 1)) is positive, so the true covariance
    is positive. For (tt, is), `lemma_A_8_tt_is_printed_false` uses a single cell and shows the
    true value minus the printed value is −(J − J_T) c/(I (I − 1) J_T (J − 1)) < 0, since the
    printed interaction weight has I where I − 1 belongs. For (is, cc),
    `lemma_A_8_is_cc_printed_false` uses a single-row table (`rowTable_sigmas`) and shows
    equality would force (I − I_T) I_T = (I − I_T)², that is I_T = I − I_T, so the printed ratio
    I_C/I_T differs from I_T/I_C whenever I_T ≠ I_C. The other three entries are right and
    Theorem A.9 states all six correctly.
- label: "Theorem 4.2"
  sketch: |
    The estimator `tauHat` is the sum over the four types of β_γ `ybarHat`. Expectation is
    linear on a `FiniteDesign` (`FiniteDesign.E_add`, `FiniteDesign.E_const_mul`), so `E_tauHat`
    reduces to Lemma 4.1 type by type and the result is `tau β y`. The Lean route is the
    paper's.
- label: "Theorem 4.3"
  sketch: |
    The correct covariance is Theorem A.9 (`Cov_ybarHat`, proved from the moments of two-way
    statistics as for Theorem A.9), with interaction term 2 ν^B ν^S ζ^{BS}. The printed main-
    text formula has ν^B ν^S ζ^{BS}, so `Cov_ybarHat_sub_printedCov` shows the printed value is
    off by exactly ν^B ν^S ζ^{BS}. For the counterexample `thm_4_3_printed_false`, take the
    single-cell table y = 1{i = i₀, j = j₀} for every type and γ = γ' = tt: then
    `sigBS_cellTable_pos` gives Σ^{BS} = (1 − 1/I)(1 − 1/J)/(IJ) > 0, and α^B, α^S > 0, so the
    omitted term is strictly positive and the printed formula is wrong. In the 4 × 4 case with
    I_T = J_T = 2 the true variance is 3/256 against 5/512 printed. The failure is the dropped
    factor 2, which the paper's own proof of Theorem A.9 produces.
- label: "Theorem 4.4"
  sketch: |
    Corrected. On the support of the SMRD every sample quantity is a fixed linear combination of
    T₁ = ∑_{I_γ} r̂ᵢ², T₂ = ∑_{J_γ} ĉⱼ², Ȳ̂² and T₄ = ∑∑ y² (`sigBHat_eq`, `sigSHat_eq`,
    `resBHat_eq`, `resSHat_eq`, `sigBSHat_eq`, from `sum_mul_sub_sq` and the counts `sum_aW`,
    `sum_bW`), so `sigmaHatGen_eq_supp` rewrites Σ̂ as `sigmaHatLin`. `E_sigmaHatGen` takes
    expectations term by term; `E_T1`, `E_T2`, `E_T4` and `E_ybarHat_sq` give them from
    `E_linStat_mul` and `E_twoStat_mul` in P0, PB, PS, PT. With the correction terms divided by
    J (J_γ − 1)/(J − J_γ) and I (I_γ − 1)/(I − I_γ), `E_sigmaHat` is a rational identity equal
    to `Var_ybarHat`, closed by `field_simp; ring`, assuming I_γ, J_γ ≥ 2. The printed version
    has J − 1 and I − 1: `sigmaHatPrinted_eq` shows it is the corrected estimator minus biasB
    R̂^B + biasS R̂^S, with both biases positive (`biasB_pos`, `biasS_pos`) and R̂ nonnegative,
    so `E_sigmaHatPrinted_le` gives a downward bias. For `thm_4_4_printed_false` the single-
    column table has E[R̂^B] = (J_γ − 1)/(J J_γ) > 0 and E[R̂^S] = 0 (`E_res_of_colLike`), so
    the printed estimator is strictly below the variance in every SMRD and for every type with
    I_γ, J_γ ≥ 2. The
    proof of Theorem A.16 builds the correct estimator, with J and I; only the displayed theorem
    has J − 1 and I − 1.
- label: "Theorem 4.5"
  sketch: |
    Corrected. With the corrected estimator, `E_sigmaHat` gives E[2(Σ̂(γ) + Σ̂(γ'))] = 2 (Var
    Ȳ̂γ + Var Ȳ̂γ'). Since Var(Ȳ̂γ − Ȳ̂γ') = Var Ȳ̂γ + Var Ȳ̂γ' − 2 Cov, `thm_4_5` needs only
    Var Ȳ̂γ + Var Ȳ̂γ' + 2 Cov ≥ 0, which is `var_add_var_add_cov_nonneg` (the variance of the
    sum). This holds for every pair of types, not just (ib, cc), and the Lean uses a sum where
    the paper's AM-GM step writes a product. With the printed Σ̂ the estimator undershoots by
    2(biasB E[R̂^B] + ...): `thm_4_5_printed_false` takes outcomes 1{j = j₀} under ib and −1{j =
    j₀} under cc. Then Ȳ̂cc = −Ȳ̂ib, so Var Ȳ̂ib + Var Ȳ̂cc + 2 Cov = 0 and the bound is tight
    (`hzero`), and the downward bias from `E_res_of_colLike` breaks it. In the 4 × 4 case, E[V̂]
    = 5/24 < 1/4 = Var.
- label: "Theorem A.16"
  sketch: |
    Corrected, and a restatement of Theorem 4.4 with the same coefficients, so it is tagged to
    the same declarations. The Lean proof is that of Theorem 4.4: `E_sigmaHat` for the estimator
    with J and I in the correction terms (reduce Σ̂ to T₁, T₂, Ȳ̂², T₄ on the support, take
    expectations with `E_T1`, `E_T2`, `E_T4`, `E_ybarHat_sq`, close by `field_simp; ring`). The
    printed version is refuted by `thm_4_4_printed_false`: for a single-column table, E[R̂^B] >
    0 and the printed correction term divides by J − 1 instead of J, which makes the estimator
    biased downward.
- label: "Theorem A.17"
  sketch: |
    Corrected, and a restatement of Theorem 4.5, so it is tagged to the same declarations. The
    proof is that of Theorem 4.5: `thm_4_5` combines `E_sigmaHat` with
    `var_add_var_add_cov_nonneg` (Var X + Var Y + 2 Cov ≥ 0, the variance of the sum). The
    counterexample is `thm_4_5_printed_false`: outcomes 1{j = j₀} under ib and −1{j = j₀} under
    cc make the bound tight, and the printed Σ̂ is biased downward, so the printed estimator
    falls below the variance.
- label: "Theorem A.6"
  sketch: |
    Theorem A.6 restates Theorem 4.2 and is tagged to the same declaration, `E_tauHat`:
    linearity of expectation over the four types plus `E_ybarHat` (Lemma 4.1).
- label: "Theorem A.9"
  sketch: |
    The proof reduces to the first two moments of two-way statistics. `Cov_ybarHat` pulls the
    constants 1/(I_γ J_γ) out (`FiniteDesign.Cov_const_mul_left` and `_right`), writes Cov as
    E[XY] − E[X]E[Y] (`FiniteDesign.Cov_eq`), and uses `E_twoStat` and `E_twoStat_mul`. The
    latter conditions on the buyer draw and applies `E_linStat_mul` twice, once over sellers and
    once over buyers, so every second moment is a combination of four sums P0, PB, PS, PT.
    `crossB_eq`, `crossS_eq` and `crossBS_eq` rewrite the cross moments (ζ = 2 × cross moment)
    in the same four sums. Then `cases γ <;> cases γ'` gives 16 rational identities, each closed
    by `field_simp; ring`. The Lean avoids the paper's error-term expansion (Lemma A.4).
```

## Verification

Every finding above was checked twice: by exact enumeration of all `C(I, I_T) C(J, J_T)`
assignments in rational arithmetic (`tests/test_exact_masoero_mrd.py` and probes over random
integer tables), and in Lean. The Theorem 4.3 and A.8 findings were also checked by hand against
the appendix derivations. Random-table probes: Theorem A.9 matched 16 of 16 type pairs, the
printed Theorem 4.3 none; the corrected `Σ̂` was unbiased for all four types and the printed one
biased; of the six Lemma A.8 entries, `(tt, ib)`, `(tt, cc)` and `(ib, is)` matched and the
other three did not.

Statement grades (2026-12-25) changed one verdict: Lemma A.1 went from `conditional` to `asStated`,
since the appendix assumes one SMRD throughout. They also added the profit in Example 2.5 and
`lemma_A_18_printed_false`, because the earlier counterexample used the corrected `Σ̂` rather than the
printed one.

## Upstream results used

- Causalean: `FiniteDesign` (expectation, variance, covariance, `Var_linear_comb`,
  `Cov_linear_comb`, `E_nonneg`), `compoundCore` (two-stage designs), `crdOn`, `crdOn_mean`,
  `crdOn_supp`.
- ExperimentLib: `Statistics.DesignBased.CompleteRandomization.Var_crdOn_linear'`, the variance
  of a linear statistic under complete randomization, which gives every second moment here.
- Mathlib: finite sums, `field_simp`, `ring`, `positivity`.
- PaperLib's `integral_uniformSampleVarHT_uniformSubsetMeasure` covers the SRSWOR part of
  Lemma A.10 in measure-theoretic form; the `FiniteDesign` route was shorter here, so Lemma A.10
  is proved from `Var_crdOn_linear'` instead.
