# Proof check: estimation theory under network interference (Sussman & Airoldi)

**Date:** 2026-09-30
**Source:** Sussman & Airoldi, "Elements of estimation theory for causal effects in the
presence of network interference", arXiv:1702.03578 (2017; no journal version found). LaTeX
`manuscript.tex`, read from the arXiv source:

- §3: Definitions of NIA and the four structural assumptions;
- §4: the NIA, SANIA and SANASIA parametrizations, Proposition 4.1, the estimands (§4.2);
- §5: Propositions 5.1, 5.2 and 5.4, the SANASIA constraint (§5.1.3), Remark 5.3, Examples
  5.5–5.7 (empty graph, complete graph, triangle plus tail);
- §6: Theorems 6.1, 6.2 and 6.6, Examples 6.3 and 6.4, Proposition 6.5;
- §8 (Discussion), and Appendices A (parametrizations), B (MIV LUE under SANIA: the general
  Lagrange system, the proof of Theorem 6.2, the proof of Proposition 6.5) and C (Theorem C.1,
  the MIV LUE under SANASIA).
- §7 (simulations) was skimmed, not checked.

Read from: LaTeX source. This outline was backfilled on 2026-12-24 from the arXiv v1 e-print
(`~/data/experiment-lib/papers/1702.03578/src/manuscript.tex` and the files it inputs), downloaded
that day. The original check (2026-09-30) records, under "Source" above, that it read
`manuscript.tex` from the arXiv source; it left no local copy.

**Numbering.** The paper's definitions, remarks, examples, propositions and theorems share one
counter per section (`\newtheorem{...}[theorem]`), so the remarks and examples take numbers.
Below: Definition 3.1 is NIA, 3.3–3.6 the four structural assumptions (additive main effects,
additive interference, symmetrically received, symmetrically sent); Proposition 5.1 is
`prop:constraintNIA`, 5.2 `prop:existNIA`, 5.4 `prop:existSANIA`; Theorem 6.1
`thm:mivlueSUTVA`, 6.2 `thm:mivlueSANIA`, Proposition 6.5 `prop:vertex_trans` (inside Example
6.4), Theorem 6.6 the unlabelled NIA theorem of §6.3; Theorem C.1 `thm:mivlueSANASIA`. The Lean
docstrings use the same numbers (fixed 2026-10-01; they had used a separate counter). Equations
are cited by LaTeX label (`eq:HTscale`, `eq:strat_naive`, `eq:est_naive`), not number.

**Method.**

- **Read by hand:** every statement listed above and the proofs in §5 and Appendices B–C.
- **Lean:** the paper-independent `ExperimentLib/Core/Model/LinearUnbiased.lean` (linear unbiased
  estimators, integrated MSE, a Gauss–Markov criterion) and
  `ExperimentLib/Core/Model/NeighborhoodInterference.lean` (NIA and the structural assumptions as
  subspaces), and the paper's folder `ExperimentLib/Papers/SussmanAiroldi/` (see "Files"). No
  `sorry`; standard axioms only.
- **Numerical checks:** `tests/test_exact_sussman_airoldi.py` (23 test functions, 30 cases). A
  model class is a basis of outcome functions; an estimator is unbiased iff it reproduces the
  target on each basis function; the MIV LUE is the exact solution of the §6 Lagrange system.
  Everything is in `fractions.Fraction`, on networks of 2 to 5 units with every assignment
  enumerated, except the comparison with the Example 6.3 table, which is a floating-point solve.
- **Review (2026-12-24).** An independent re-derivation and an independent back-translation of the
  Lean led to the changes marked with that date. See "Review".

**Modeling choices.**

- *Designs.* Any `FiniteDesign Ω` with an assignment map `a : Ω → U → Bool`; the paper's `p(z)` is
  the pushforward. So cluster designs are covered, which the project needs for `tauHat` and SNIPE.
- *Networks* are in-neighborhoods (`InNbhd`): `j ∈ N i` is the paper's `g_ji = 1`. Directed
  networks are allowed, as in the paper.
- *Assumptions on `μ` itself.* Definitions 3.3–3.6 are stated in the paper for the neighborhood
  function `Ỹᵢ(zᵢ, z_{Nᵢ})`, which exists only under NIA. Lean states them for the potential
  outcomes directly; under NIA the two readings agree. Each assumption is linear in `μ`, so each
  model (SANIA, ANAIA, SANASIA) is a `Submodule` and LUE existence is a duality statement.
- *Priors are finite weightings.* The integrated variance is `ivar = ∑ₛ qₛ E_D[(τ̂ₛ − τ(Yₛ))²]`
  for a finite nonnegative weighting `q` of outcome functions `Yₛ` in the model. Only second
  moments enter, and every positive semidefinite second-moment structure is a finite sum of
  rank-one terms, so nothing is lost (by hand, not a Lean statement). "Uncorrelated across units"
  is the hypothesis `∑ₛ qₛ Yₛᵢ(z) Yₛⱼ(z) = 0` for `i ≠ j`: zero raw cross moments, which is zero
  covariance for the mean-zero priors the paper reduces to.
- *Optimality* is proved through one Gauss–Markov criterion (`ivar_le_of_kkt`, exact gap
  `ivar_eq_add`): if `w` is an LUE and its prior-weighted cross moment is, on the support, an
  outcome function in the model, `w` has the smallest `ivar` among all LUEs. This is the paper's
  KKT condition, stated so that no matrix inverse or nonsingularity is needed.
- *Uniqueness.* The paper says "the" MIV LUE. For a prior uncorrelated across units,
  `eq_of_isMIV_of_uncorr` shows that two MIV LUEs agree at every visited assignment and every unit
  whose outcome there has a positive second moment. For constant-parameter priors uniqueness is
  false (`miv_not_unique`).

## Summary

One main result is false. **Theorem C.1** (the MIV LUE under SANASIA) minimizes the wrong integrated
variance and has a sign error, and the closed form is not the MIV LUE even with the sign fixed. The other
findings are minor. The parametrizations, the existence results of §5, and Theorems 6.2
and 6.6 are right as stated.

1. **Theorem C.1, major.** On the triangle plus tail with four equally likely assignments, the exact
   MIV LUE is not of the printed form for any constants (Lean, `tt_paper_form_not_MIV`). With the
   printed sign of `Q` the weights are not even unbiased (exact computation).
2. **Theorem 6.1 part 1, minor.** The displayed Horvitz–Thompson weights omit the factor `1/n`, so
   they estimate `n β̄` (Lean, `sutvaHtPrinted_not_isLUE`).
3. **Example 5.6, minor.** The Horvitz–Thompson weights displayed for the complete graph omit the same
   factor (Lean, `completeHtPrinted_not_isLUE`). The example's other claims hold.
4. **Theorem 6.1 part 2 and Proposition 6.5, minor.** Under a constant prior the MIV LUE is not
   unique, so "the" should be "an" (Lean, `miv_not_unique`, `stratNaive_not_unique`).
5. **Appendix A, NASIA and SNASIA, minor.** These forms do not satisfy Definition 3.6 as it is
   printed, so "if and only if" fails (exact computation and by hand; not in Lean).

| Claim | Verdict | Where |
|---|---|---|
| Definition 3.5, "equivalently" | True under NIA | `nia_and_symRecv_iff` |
| Eq. (4.2), SANIA parametrization | True, as an iff | `sania_iff` |
| Appendix A, ANAIA parametrization | True | `anaia_iff`; equal to the linear model `linB` with `B` on the network and the diagonal, `anaia_iff_linB` |
| Appendix A, NASIA and SNASIA | "Iff" fails under Definition 3.6 as printed | section 1; Python |
| Proposition 4.1 | True, sharpened to an iff along `h`-edges | `sanasia_iff`, `sanasia_param` |
| §4.2, `β̄` is the mean of the `βᵢ` | True under NIA and its submodels | `dirEffect_niaOut`, `dirEffect_saniaOut`, `dirEffect_sanasiaOut` |
| Proposition 5.1, NIA constraints C1 to C4 | True | `nia_isLUE_iff` |
| §5.1.2, constraints C1, C2, C3′ | True | `sania_isLUE_iff` |
| Proposition 5.2 | True; the proof's second weight has a typo | `nia_exists_lue_iff`, `nia_isLUE_stratHT_zero` |
| Proposition 5.4 | True | `sania_exists_lue_iff`, `stratHT_isLUE` |
| §5.1.3, constraint C3″ | True | `sanasia_isLUE_iff` |
| §5.1.3, no concise iff for existence | Answered (new) | `sanasia_exists_lue_iff` |
| Example 5.6, complete graph | Corrected: the displayed HT weights omit `1/n`; the rest is true | `completeHtPrinted_not_isLUE`, `completeHtW_isLUE`, `complete_nia_exists_lue_iff`, `bernoulli_exists_lue`, `complete_dimW_not_isLUE`, `complete_no_lue` |
| Example 5.6, mixture of designs | True | `complete_mixture_exists_lue` |
| Example 5.7, triangle plus tail | True | `tt_no_lue_sania_card`, `bernoulli_exists_lue` |
| Theorem 6.1 part 1 | Corrected: the displayed weights omit `1/n` | `sutvaHtPrinted_not_isLUE`, `ht_isMIV_unique_sutva` |
| Theorem 6.1 part 2 | Corrected: an MIV LUE, not the only one | `dim_isMIV_sutva`, `miv_not_unique` |
| Theorem 6.2 | True, including uniqueness | `sania_isMIV_unique`, `mivSania_eq_sum` |
| Example 6.3, weight table | Reproduced to within 0.05 with the tail at unit 1; not formalized | Python |
| Proposition 6.5 | Corrected: unbiased and optimal, but not the only MIV LUE | `stratNaive_isLUE_isMIV`, `stratNaive_exact`, `stratNaive_not_unique` |
| Lemmas B.4 and B.5 | True | `card_aut_map_eq`, `Pr_cell_eq_cellCount_div` |
| Theorem 6.6 | True, including uniqueness | `nia_isMIV_unique`, `snia_isMIV_unique` |
| **Theorem C.1** | **False**; a sufficient condition replaces it | `sanasiaPrior_ivar`, `tt_paper_form_not_MIV`, `sanasia_isMIV_of_kkt`; Python |
| New: exposure HT is an MIV LUE for every uncorrelated prior | | `expoHT_isMIV`, `expo_exists_lue_iff` |
| New: `tauHat`, Ugander's estimator, and SNIPE are MIV LUEs in their models | | `tauHat_isMIV`, `htExp_fullExp_isMIV`, `snipe_isLUE`, `snipe_isMIV` (section 7) |

## Paper outline

Backfilled on 2026-12-24, after the Lean. Statements are copied by line range from the LaTeX, with
source comments dropped; `[...]` marks skipped lines.

```yaml
estimand: "\\bar{\\beta} = \\frac{1}{n} \\sum_{i=1}^n Y_i(\\mathbf{e}_i) - Y_i(\\mathbf{0}), the average direct treatment effect"
settings:
  design:
    random: "the assignment vector z only"
    fixed: "the network g and all potential outcomes Y_i(z)"
    law: "the known design p on {0,1}^n"
    results: ["Definition 3.1", "Definition 3.3", "Definition 3.4", "Definition 3.5", "Definition 3.6", "Eq. (4.2)", "Proposition 4.1", "Appendix A, ANAIA parametrization", "Appendix A, other parametrizations", "§4.2, β̄ is the mean of the βᵢ", "Proposition 5.1", "§5.1.2, SANIA constraints", "Proposition 5.2", "Proposition 5.4", "§5.1.3, constraint C3″", "§5.1.3, existence under SANASIA", "Remark 5.3", "Example 5.6", "Example 5.6, CRD mixture", "Example 5.7", "Example 5.7, under SANASIA"]
  prior-integrated:
    random: "z under p, and the model parameters under a prior used as a weighting"
    fixed: "the network g; unbiasedness is required at every fixed parameter value"
    law: "design p, and a prior of which only second moments matter"
    results: ["No uniformly MVLUE under SUTVA", "Theorem 6.1 part 1", "Theorem 6.1 part 2", "Theorem 6.2", "Example 6.3", "Proposition 6.5", "Lemma B.4", "Lemma B.5", "Theorem 6.6", "Theorem C.1", "Appendix B, general Lagrange system"]
  simulation:
    random: "random graphs, parameters drawn once per setting, and a sampled design support"
    fixed: "within a replicate, the graph, the potential outcomes (SANIA), and the support"
    law: "Erdos-Renyi or preferential attachment graphs; uniform on at most 2^13 nontrivial allocations"
    results: ["§7"]
results:
  - label: "§2.1, potential outcomes and design"
    kind: "definition"
    source: "own"
    statement: |
      Denote the population of experimental units as $[n]=\{1,2,\dotsc, n\}$.
      A treatment allocation vector, or simply an allocation, is a vector $\mathbf{z}\in \mathcal{Z}^n=\{0,1\}^n$ where the $i^{\text{th}}$ component $z_i$ represents the treatment assigned to unit $i$.
      Our results extend in a straightforward way to finite treatment regimes, but as notation can become unwieldy, we consider the binary treatment regime.
      The outcome for unit $i$ under allocation $\mathbf{z}$ is denoted as $Y_i(\bf{z})\in \Re$.
      [...]
      The design of a randomized trial is a probability distribution over all allocations with probability mass function denoted as $p:\mathcal{Z}^n\mapsto[0,1]$, also referred to as the randomization distribution.
      [...]
      In the experiment, a researcher will select an allocation $\mathbf{z}^{obs}$ distributed according to the design $p$.
      The observed data consists of the allocation $\mathbf{z}^{obs}$ and the outcomes $Y_i^{obs}=Y_i(\mathbf{z}^{obs})$.
      The support of the design is the set of allocations $\mathbf{z}\in \mathcal{Z}^n$ such that $p(\mathbf{z})>0$.
      We take the view of randomization-based inference so that for any fixed $\mathbf{z}$ the potential outcomes for all units are non-random, meaning that all randomness in the observed data is due to the random selection of the treatment allocation $\mathbf{z}^{obs}$.
      Hence, we use $\Pr$ and $\Ex$ to denote probability and expectation with respect to the design $p$.
      Occasionally, it will be useful to refer to the allocation where only unit $j$ is in the treatment group and all others are in the control group; this allocation will be denoted as $\mathbf{e}_j$.
    inherits: []
    depends_on: []
    readings: []
  - label: "§3.1, network notation"
    kind: "definition"
    source: "own"
    statement: |
      The network will be represented by a binary adjacency matrix $g=[g_{ij}]_{i,j=1}^{n}\in \{0,1\}^{n\times n}$.
      The entry $g_{ij}$ is $1$ if there is a edge from unit $i$ to unit $j$ and $0$ if there is no edge.
      For the purpose of identifiability, we assume that $g_{ii}=0$.
      For generality, the network is directed so that $g_{ij}$ need not equal $g_{ji}$, though all results below apply in the undirected case where $g_{ij}=g_{ji}$ for all $i,j$.
      We will say that unit $j$ is a neighbor of unit $i$ if $g_{ji}=1$.
      [...]
      The neighborhood of unit $i$ is the set of vertices with edges directed towards unit $i$.
      We denote the neighborhood by $\mathcal{N}_i=\{j: g_{ji}=1\}$.
      The degree of unit $i$ is denoted as $d_i=\sum_{j=1}^n g_{ji}=|\mathcal{N}_i|$.
      For unit $i$ and allocation $\mathbf{z}$, we denote the vector of treatments for the neighbors of unit $i$ by $\mathbf{z}_{\mathcal{N}_i}=(z_j)_{j\in \mathcal{N}_i} \in \{0,1\}^{d_i}$.
      The set of treated neighbors for unit $i$ is $\mathcal{N}_i^{\textbf{z}}=\{j:g_{ji}=1,z_j=1\}$.
      We define the treated degree of unit $i$, denoted $d^{\mathbf{z}}_i$, to be the number of treated neighbors of unit $i$, $d_i^{\mathbf{z}}=|\mathcal{N}_i^{\textbf{z}}|=(g^T \mathbf{z})_i$.
    inherits: []
    depends_on: ["§2.1, potential outcomes and design"]
    readings: []
  - label: "Definition 3.1"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Neighborhood Interference Assumption (NIA)]\label{def:nia}
      For a network $g\in\{0,1\}^{n\times n}$, the potential outcomes satisfy the neighborhood interference assumption for $g$ if for each unit $i\in[n]$ and all treatment  allocations $\mathbf{z},\mathbf{z}'\in \mathcal{Z}$ where $z_j=z_j'$ for all $j\in \mathcal{N}_i \cup\{i\}$, it holds that $Y_i(\mathbf{z})= Y_i(\mathbf{z}')$ .
      \end{definition}
      [...]
      Under NIA, we define an alternative function for the potential outcome in terms of the treatment of the unit $i$ and the treatment of its neighbors, which will help simplify exposition:
      let the function $\tilde{Y}_i:\{0,1\}\times \{0,1\}^{d_i} \mapsto \Re$ satisfy $Y_i(\mathbf{z}) = \tilde{Y}_i(z_i, \mathbf{z}_{\mathcal{N}_i})$ for all allocations $\mathbf{z}$.
    inherits: []
    depends_on: ["§3.1, network notation"]
    readings: []
  - label: "Definition 3.3"
    kind: "definition"
    source: "own"
    statement: |
      For each of the following definitions we assume that NIA holds.
      [...]
      \begin{definition}[Additivity of Main Effects]\label{def:add}
      The potential outcomes satisfy additivity of main effects if
      \begin{equation}\label{eq:add_main}
        \tilde{Y}_i(z_i,\mathbf{z}_{\mathcal{N}_i}) = \tilde{Y}_i(0,\bm{0})
      + (\tilde{Y}_i(z_i,\bm{0})-\tilde{Y}_i(0,\bm{0}))
      + (\tilde{Y}_i(0,\mathbf{z}_{\mathcal{N}_i})-\tilde{Y}_i(0,\bm{0}))
      \end{equation}
      for all treatments $\mathbf{z}$ and all units $i$.
      \end{definition}
    inherits: ["Definition 3.1"]
    depends_on: []
    readings: []
  - label: "Definition 3.4"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Additivity of Interference Effects]\label{def:aie}
      The potential outcomes satisfy additivity of interference effects if
      \begin{align}
       \quad    \tilde{Y}(z_i,\mathbf{z}_{\mathcal{N}_i}) &= \tilde{Y}(z_i,\bm{0}) + \sum_{j=1}^{d_i} \left(\tilde{Y}_i\left(z_i, (\mathbf{z}_{\mathcal{N}_i})_j \mathbf{e}_j\right)-\tilde{Y}\left(z_i,\bm{0}\right)\right),
      \end{align}
      for all allocations $\mathbf{z}$ and units $i$.
      Note that $\mathbf{e}_j\in \{0,1\}^d_i$ is zero in each coordinate except coordinate $j$.
      \end{definition}
    inherits: ["Definition 3.1"]
    depends_on: []
    readings:
      - choice: "the sum runs over j=1..d_i and the second argument is (z_{N_i})_j e_j"
        reading: "the j-th neighbour's treatment alone, with own treatment z_i and the other neighbours in control"
        evidence: "nia.tex: 'each summand is the additional effect of each neighbor's treatment'"
  - label: "Definition 3.5"
    kind: "definition"
    source: "own"
    statement: |
      \begin{definition}[Symmetrically Received Interference Effects]\label{def:sri}
      The potential outcomes have symmetrically received interference if
      \begin{equation}
        \tilde{Y}_i(z_i, \mathbf{z}_{\mathcal{N}_i}) = \tilde{Y}_i(z_i, \tau(\mathbf{z}_{\mathcal{N}_i})),
      \end{equation}
      for all allocations $\mathbf{z}$, units $i$, and permutations $\tau$ of vectors of length $d_i$.
      \end{definition}
      Equivalently, this means that $\tilde{Y}$ depends on its second argument only through the number of treated neighbors $d_i^{\mathbf{z}}$.
    inherits: ["Definition 3.1"]
    depends_on: []
    readings:
      - choice: "'Equivalently' is a claim, not part of the definition"
        reading: "under NIA, invariance under permutations of the neighbours' treatments iff dependence on z_{N_i} only through d_i^z"
        evidence: "the definition is stated for the neighbourhood function, which exists only under NIA"
  - label: "Definition 3.6"
    kind: "definition"
    source: "own"
    statement: |
      In this manuscript, we will only assume symmetrically sent interference effects in conjunction with additivity of interference effects.
      \begin{definition}[Symmetrically Sent Interference Effects]\label{def:ssi}
      If the potential outcomes satisfy additivitivity of interference effects (see Definition~\ref{def:aie}), then the potential outcomes have symmetrically sent interference if
      \begin{equation}
         Y_i(\mathbf{z}+\mathbf{e}_j)-Y_i(\mathbf{z}) = Y_{i'}(\mathbf{z}+\mathbf{e}_j)-Y_{i'}(\mathbf{z}), \label{eq:ssie}
      \end{equation}
      for units $j$ and allocations $\mathbf{z}$ where $z_j=0$, and units $i,i'$ where $g_{ji}=g_{ji'}=1$,
      where $\mathbf{e}_j$ is the allocation where only unit $j$ is in the treatment group.
      \end{definition}
    inherits: ["Definition 3.1", "Definition 3.4"]
    depends_on: []
    readings:
      - choice: "whether i and i' must have the same own treatment"
        reading: "no restriction, as printed; with additive main effects (SANASIA, the only formalized use) the two readings agree"
        evidence: "the display quantifies over every allocation with z_j = 0; models.tex uses the definition only with additive main effects"
  - label: "Eq. (4.2)"
    kind: "result"
    source: "own"
    statement: |
      Under SANIA, where symmetrically received interference effects and additivity of main effects are assumed, we abuse notation and redefine $\Gamma_i:\{0,1,\dotsc,d_i\} \mapsto \Re$ such that $\Gamma_i(d) = \tilde{Y}_i(0,\mathbf{z}_{\mathcal{N}_i})-\tilde{Y}_i(0,\bm{0})$ for all $\mathbf{z}$ where $\sum_{j\in \mathcal{N}_i} z_i =d$.
      This is well defined due to the symmetrically received interference effects assumption.
      Since the main effects are additive, we may also omit the $\Delta$ term, yielding
      \begin{equation}
        Y_i(\mathbf{z}) = \alpha_i+ \beta_i z_i + \Gamma_i(d_i^{\mathbf{z}}) \label{eq:param_sania}
      \end{equation}
      for all allocations $\mathbf{z}$.
      Here we have $2+d_i$ parameters which encode $2d_i+2$ distinct potential outcomes for unit $i$.
    inherits: ["Definition 3.1"]
    depends_on: ["Definition 3.3", "Definition 3.5"]
    readings:
      - choice: "'potential outcomes adhere to' the form: necessity only, or an equivalence"
        reading: "SANIA implies Y_i(z) = alpha_i + beta_i z_i + Gamma_i(d_i^z) with Gamma_i(0)=0; the converse also holds"
        evidence: "models.tex states the NIA parametrization as an equivalence and derives SANIA from it"
  - label: "Appendix A, ANAIA parametrization"
    kind: "result"
    source: "own"
    statement: |
      \begin{definition}[ANAIA]
      The potential outcomes satisfy additivity of main effects and additivity of interference effects if and only if the potential outcomes can be parameterized
      \begin{equation}
        Y_i(\mathbf{z}) = \alpha_i+\beta_i z_i + \sum_{j} \gamma_{ij} g_{ij} z_j
      \end{equation}
      for  $\alpha_i,\beta_i,\gamma_{ij}\in \Re$.
      \end{definition}
    inherits: ["Definition 3.1"]
    depends_on: ["Definition 3.3", "Definition 3.4"]
    readings:
      - choice: "g_{ij} in the sum, against N_i = {j : g_{ji}=1}"
        reading: "sum over j of gamma_{ij} g_{ji} z_j"
        evidence: "nia.tex defines the neighbourhood by g_{ji}; the NAIA and ANASIA displays in the same appendix use g_{ji}"
  - label: "Proposition 4.1"
    kind: "result"
    source: "own"
    statement: |
      The SANASIA assumption restricts SANIA further by assuming additivity of interference effects and symmetrically sent interference effect.
      This means that the functions $\Gamma_i$ must be additive.
      Since we restrict that $\Gamma_i(0)=0$, we have that $\Gamma_i$ is linear so that $\Gamma_i(d)=\gamma_i d$ for some $\gamma_i\in\Re$.
      Hence, the potential outcomes must satisfy
      \begin{equation}
          Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i +\gamma_i d_i^{\mathbf{z}}. \label{eq:paramSANASIA}
      \end{equation}
      Additionally, the interference effects are symmetrically sent.
      This implies that if $i,i'$ both have $j$ as a neighbor then the additive effect of $j$ being treated is the same for both $i$ and $i'$, so that $\gamma_i=\gamma_{i'}$.
      By iterating on this idea, one can show the following proposition which relies on construction of the undirected graph $h$ which indicates whether two nodes share a neighbor.
      [...]
      \begin{proposition}\label{prop:paramSANASIA}
      Let $h\in\{0,1\}^{n\times n}$ be an adjacency matrix where $h_{ij}=\bm{1}\{(g^T g)_{ij}>0\}$.
      Under SANASIA, the potential outcomes can be parametrized as
      $Y_i(\mathbf{z})= \alpha_i+\beta_i z_i+\gamma_i d_i^{\mathbf{z}}$
      where if $i$ and $i'$ are in the same connected component of $h$ then $\gamma_i=\gamma_{i'}$.
      \end{proposition}
    inherits: ["Definition 3.1"]
    depends_on: ["Eq. (4.2)", "Definition 3.4", "Definition 3.6"]
    readings: []
  - label: "§4.2, estimand"
    kind: "definition"
    source: "own"
    statement: |
      For the remainder of this manuscript, we will focus on estimation of $\bar{\beta}$, though the core ideas presented below apply to other estimands.
      The estimand $\bar{\beta}$ can be identified as the average direct treatment effect and under NIA and all submodels, including SUTVA, $\bar{\beta}$ can be defined in terms of the potential outcomes as
      \begin{equation}
        \bar{\beta} = \frac{1}{n} \sum_{i=1}^n Y_i(\mathbf{e}_i)- Y_i(\mathbf{0})
      \end{equation}
      where under $\mathbf{e}_i$ only unit $i$ receives treatment.
    inherits: []
    depends_on: ["Definition 3.1"]
    readings: []
  - label: "§4.2, β̄ is the mean of the βᵢ"
    kind: "result"
    source: "own"
    statement: |
      Finally, if SUTVA holds then the above estimand is simply $\bar{\beta}=\frac{1}{n}\sum_i \beta_i$.
      [...]
      For the remainder of this manuscript, we will focus on estimation of $\bar{\beta}$, though the core ideas presented below apply to other estimands.
      The estimand $\bar{\beta}$ can be identified as the average direct treatment effect and under NIA and all submodels, including SUTVA, $\bar{\beta}$ can be defined in terms of the potential outcomes as
      \begin{equation}
        \bar{\beta} = \frac{1}{n} \sum_{i=1}^n Y_i(\mathbf{e}_i)- Y_i(\mathbf{0})
      \end{equation}
      where under $\mathbf{e}_i$ only unit $i$ receives treatment.
    inherits: ["Definition 3.1"]
    depends_on: ["§4.2, estimand", "Eq. (4.2)", "Proposition 4.1"]
    readings:
      - choice: "the estimand is introduced both as the mean of the beta_i and by potential outcomes"
        reading: "(1/n) sum_i (Y_i(e_i) - Y_i(0)) = (1/n) sum_i beta_i under NIA and every submodel"
        evidence: "beta_i is defined in models.tex as Ytilde_i(1,0) - Ytilde_i(0,0)"
  - label: "§5, linear unbiased estimators"
    kind: "definition"
    source: "own"
    statement: |
      We also focus on linear estimators which are of the form $\hat{\beta}^{\mathbf{w}} = \sum_{i=1}^n w_i(\mathbf{z}) Y_i(\mathbf{z})$ where each $w_i:\mathcal{Z}^n \mapsto \Re$ is a function that gives the coefficient for unit $i$ under allocation $\mathbf{z}$.
      [...]
      We will require that  $\hat{\beta}^{\mathbf{w}}$ be unbiased for $\bar{\beta}$ with respect to the known design.
      For linear estimators, the requirement that $\hat{\beta}^{\mathbf{w}}$ is unbiased is equivalent to a set of linear constraints on the coefficients.
    inherits: []
    depends_on: ["§2.1, potential outcomes and design", "§4.2, estimand"]
    readings: []
  - label: "Proposition 5.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}\label{prop:constraintNIA}
      Under NIA, a linear estimator $\hat{\beta}^{\mathbf{w}}$ is unbiased for $\bar{\beta}$ if and only if
      for all $i\in[n]$, the following constraints hold:
      \begin{align*}
      &\quad \sum_{\mathbf{z}\in \mathcal{Z}} p(\mathbf{z}) w_i(\mathbf{z}) z_i = 1/n.	\tag{$\beta_i$ constraints) (C1} \\
      &\quad \sum_{\bf{z}\in \mathcal{Z}} p(\mathbf{z}) w_i(\mathbf{z} ) = 0,	\tag{$\alpha_i$ constraints) (C2}\\
      \forall \mathbf{z}'\in \{0,1\}^{d_i}\setminus\{0\},& \quad \sum_{\bf{z}\in \mathcal{Z}} p(\mathbf{z})  w_{i}(\mathbf{z}) \bm{1}\{\mathbf{z}_{\mathcal{N}_i}=\mathbf{z}'\}  = 0, \tag{$\Gamma_i(\mathbf{z}')$ constraints) (C3}\\
      \text{and} \quad \forall \mathbf{z}'\in \{0,1\}^{d_i}\setminus \{0\},& \quad \sum_{\bf{z}\in \mathcal{Z}} p(\mathbf{z})  w_{i}(\mathbf{z})z_i \bm{1}\{\mathbf{z}_{\mathcal{N}_i}=\mathbf{z}'\}  = 0, 	\tag{$\Delta_i(\mathbf{z}')$ constraints) (C4}
      \end{align*}
      \end{proposition}
    inherits: ["Definition 3.1"]
    depends_on: ["§5, linear unbiased estimators"]
    readings:
      - choice: "unbiased for which outcomes"
        reading: "for every array of potential outcomes satisfying NIA"
        evidence: "lues.tex: 'the requirement that the estimator is unbiased is equivalent to a set of linear constraints on the coefficients'"
  - label: "§5.1.2, SANIA constraints"
    kind: "result"
    source: "own"
    statement: |
      Under SANIA, where $Y_i(\mathbf{z}) = \alpha_i+\beta_i+\Gamma_i(d_i^{\mathbf{z}})$, the constraints C1 and C2  from Proposition~\ref{prop:constraintNIA} remain unchanged and constraint C4 is vacuous.
      [...]
      The constraint C3 for the $\Gamma_i$ coefficients are replaced with for all $i\in [n]$ it holds that
      \begin{align*}
      \forall d\in [d_i],& \quad \sum_{\bf{z}\in \mathcal{Z}} p(\mathbf{z})  w_{i}(\mathbf{z}) \bm{1}\{ d_i^\mathbf{z}=d\}  = 0. \tag{$\Gamma_i(d)$ coefficients) (C3$'$}
      \end{align*}
    inherits: ["Definition 3.1"]
    depends_on: ["Eq. (4.2)", "Proposition 5.1"]
    readings:
      - choice: "the restated parametrization has beta_i with no z_i"
        reading: "alpha_i + beta_i z_i + Gamma_i(d_i^z)"
        evidence: "Eq. (4.2) in models.tex"
  - label: "Proposition 5.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}\label{prop:existNIA}
      Under NIA, LUEs exist if and only if for each $i\in[n]$ there exist allocations $\mathbf{z},\mathbf{z}'$ such that $p(\mathbf{z})>0$, $p(\mathbf{z}')>0$, $d_i^\mathbf{z}=d_i^{\mathbf{z}'}=0$, $z_i=1$, and $z_i'=0$.
      \end{proposition}
    inherits: ["Definition 3.1"]
    depends_on: ["§5, linear unbiased estimators", "Proposition 5.1"]
    readings:
      - choice: "the proof sets w_i(z') = -p(z)^{-1}/n"
        reading: "w_i(z') = -p(z')^{-1}/n"
        evidence: "with the printed weight constraint C2 fails unless p(z)=p(z')"
  - label: "Proposition 5.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{proposition}\label{prop:existSANIA}
      Under SANIA,  LUEs exist if and only if for each $i\in[n]$ there exist allocations $\mathbf{z},\mathbf{z}'$ such that $p(\mathbf{z})>0$, $p(\mathbf{z}')>0$, $d_i^\mathbf{z}=d_i^{\mathbf{z}'}$, $z_i=1$, and $z_i'=0$.
      \end{proposition}
    inherits: ["Definition 3.1"]
    depends_on: ["§5, linear unbiased estimators", "Eq. (4.2)", "§5.1.2, SANIA constraints"]
    readings: []
  - label: "§5.1.3, constraint C3″"
    kind: "result"
    source: "own"
    statement: |
      The constraint C1 and C2 on the $\alpha_i$ and $\beta_i$ terms, respectively, are the same for SANASIA as under NIA and SANIA.
      [...]
      Let $\mathcal{C}_1,\dotsc, \mathcal{C}_K$ be the connected components of $h=\bm{I}\{ g^T g>0\}$, as described in Proposition~\ref{prop:paramSANASIA}.
      In this case, the only other assumption to ensure that $\hat{\beta}^{\mathbf{w}}$ is unbiased for $\beta$ is that
      \[
       \forall k\in[K],\quad  \sum_{\mathbf{z}} p(\mathbf{z}) \sum_{i \in \mathcal{C}_k} w_i(\mathbf{z})d_i^{\mathbf{z}} = 0. \tag{$\gamma_i$ constraint) (C3$''$}
      \]
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 4.1", "Proposition 5.1"]
    readings: []
  - label: "§5.1.3, existence under SANASIA"
    kind: "result"
    source: "own"
    statement: |
      Due to the nested nature of SANASIA and SANIA, a sufficient condition for unbiased estimates to exist is that the design satisfies Proposition~\ref{prop:existSANIA}.
      A necessary but insufficient condition is that for each unit $i$ there exist allocations $\mathbf{z},\mathbf{z}'$ such that $p(\mathbf{z})>0$, $p(\mathbf{z}')>0$ and $z_i=0$ and $z'_i=1$, the condition for the existence of unibased estimates under SUTVA.
      Under SANASIA, we have not found a concise necessary and sufficient condition for the existence unbiased estimators given a design.
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 4.1", "Proposition 5.4", "§5.1.3, constraint C3″"]
    readings: []
  - label: "Remark 5.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{remark}
      More generally we can consider designs derived from a collection of independent sets, which are subsets of vertices where no two vertices in the same subset are adjacent.
      An independent set for a network $g$ is a set $\mathcal{V}\subset [n]$ such that for all $i,j\in \mathcal{V}$, $g_{ij}=0$, meaning  there are no edges between units in $\mathcal{V}$.
      Let $\mathcal{V}_1,\dotsc,\mathcal{V}_M$ be a collection of disjoint independent sets whose union is $[n]$.
      Such a collection is called a proper vertex coloring and no two vertices of the same color are adjacent.
      An example of a proper vertex coloring is demonstrated in Figure~\ref{fig:ind_set}.
      Proper vertex colorings exist for every graph because the singleton $\{i\}$ is an independent set and hence $\{1\},\{2\},\dotsc, \{n\}$ is a proper vertex coloring.
      One can verify that the conditions of Proposition~\ref{prop:existNIA} will be satisfied by a design supported on $\bm{0}, \mathbf{z}^{(1)},\dotsc, \mathbf{z}^{(M)}$, where for each $m$, $\mathbf{z}^{(m)}$ is the allocation with treatment group $\mathcal{V}_m$.
      Designs based off of independent sets ensure unbiased estimates exist and they can also be used to minimize the presence of interference effects.\qed
      \end{remark}
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 5.2"]
    readings: []
  - label: "Example 5.6"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Complete Graph]
       On the other end of the spectrum, suppose that the graph is complete so that $g_{ij}=1$ for all $i\neq j$.
       In this case, NIA does not constrain the interference and by Proposition~\ref{prop:existNIA} unbiased estimators exist if and only if $p(\mathbf{e}_i)>0$ for all $i$ and $p(\bm{0})>0$.
       Note that a Bernoulli trial will satisfy this but a completely randomized design will not because $p(\mathbf{0})=0$ for all but trivial completely randomized designs.
       For any design where unbiased estimators exist, the Horvitz-Thompson estimator with \[ w_i(\mathbf{z}) = p(\mathbf{e}_i)^{-1} \mathbf{I}\{\mathbf{z}=\mathbf{e}_i\} - p(\bm{0})^{-1}\mathbf{I}\{\mathbf{z}=\bm{0}\}, \] will be unbiased.
       On the other hand, the naive difference of means estimator will never be unbiased in this case.
      If SANIA holds, completely randomized designs also do not yield unbiased estimators because the treated degree of a unit is determined by its treatment.
      For a completely randomize design with $k$ treated units, a unit that receives treatment will have $k-1$ treated neighbors whereas a unit that receives control will have $k$ treated neighbors, and hence the conditions of Proposition~\ref{prop:existSANIA} will not hold.
      It is also straightforward to show that the same is true even under SANASIA.
      If we consider a mixture of two completely randomized designed, one where $n_t$ units are treated and one where $n_t+1$ units are treated, then in this case unbiased estimators will exist for any $n_t < n$.  \qed
       \end{example}
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 5.2", "Proposition 5.4", "§5.1.3, constraint C3″"]
    readings:
      - choice: "the displayed Horvitz-Thompson weights have no factor 1/n"
        reading: "the printed weights estimate n times beta-bar; unbiasedness for beta-bar needs the factor 1/n"
        evidence: "the linear estimator is the unnormalised sum of w_i Y_i (lues.tex, Section 5) and Eq. (5.2) carries 1/n"
      - choice: "which designs the statement on completely randomized designs covers"
        reading: "designs with k treated, 0 < k < n"
        evidence: "the text excludes 'trivial completely randomized designs'"
  - label: "Example 5.6, CRD mixture"
    kind: "result"
    source: "own"
    statement: |
      If we consider a mixture of two completely randomized designed, one where $n_t$ units are treated and one where $n_t+1$ units are treated, then in this case unbiased estimators will exist for any $n_t < n$.  \qed
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 5.4", "Example 5.6"]
    readings:
      - choice: "which model and which mixture"
        reading: "SANIA, a mixture with positive weight on CRD(n_t) and CRD(n_t+1), n_t < n"
        evidence: "the sentence follows the SANIA paragraph of the example"
  - label: "Example 5.7"
    kind: "result"
    source: "own"
    statement: |
      Consider an undirected network on four nodes where the first three nodes are all connected and the fourth node is adjacent only to the third node, as illustrated in Figure~\ref{fig:tri_w_tail}.
      For this network, under SANIA, again the a Bernoulli trial will yield unbiased estimates while unbiased estimates do not exist for any completely randomized design because as in the complete graph example, the third node has all other nodes as neighbors.
      [...]
      Table~\ref{tab:tri_w_tail} shows the values of the potential outcomes under SANIA for all units and all allocations in a completely randomized design with two units treated.
      Hence, if the support of the design distribution is any subset of the allocations with exactly two treated units, then no unbiased estimator will exist since the treated degree for unit three is always two if the unit is in the control group and the treated degree is one if the unit is in the treatment group.
      This violates Proposition~\ref{prop:existSANIA}. \qed
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 5.4"]
    readings: []
  - label: "Example 5.7, under SANASIA"
    kind: "result"
    source: "own"
    statement: |
      For this network, under SANIA, again the a Bernoulli trial will yield unbiased estimates while unbiased estimates do not exist for any completely randomized design because as in the complete graph example, the third node has all other nodes as neighbors.
    inherits: ["Definition 3.1"]
    depends_on: ["Example 5.7", "§5.1.3, constraint C3″"]
    readings:
      - choice: "the label has no counterpart in the published text"
        reading: "the paper asserts nothing about SANASIA on this graph; the sentence quoted here is the SANIA claim the label refines"
        evidence: "the only SANASIA sentence in Example 5.7 is commented out in lues.tex and so is not part of the paper"
  - label: "No uniformly MVLUE under SUTVA"
    kind: "result"
    source: "own"
    statement: |
      Adopting the variance as our measure of performance for an unbiased estimate, we would ideally minimize variance for all values of the parameters to achieve a uniformly minimum variance LUE.
      However, this project is futile as such estimates do not exist even if one assumes there is no interference.
    inherits: []
    depends_on: ["§5, linear unbiased estimators"]
    readings: []
  - label: "§6, prior and integrated variance"
    kind: "assumption"
    source: "own"
    statement: |
      We propose minimizing the integrated variance (MIV) with respect to distributions on the parameters defined in Section~\ref{sec:param}.
      These distributions can be viewed as a prior distribution or as simply a weighting of the parameter space where accuracy is most desired.
      [...]
      \Sigma_{\xi} &= \mathrm{Cov}(\xi,\xi)\in\Re^{n\times n}\text{ and } \Sigma_{\xi,\xi'} = \mathrm{Cov}(\xi,\xi') \in\Re^{n\times n}
      \end{align*}
      [...]
      As is typical for linear estimates \citep{bickel2015mathematical,hoff2009first}, the MIV LUE will depend only on the covariance of the prior and not the explicit form of the prior distribution or higher moments so we do not specify these.
      [...]
      For SUTVA and all other models, it is sufficient to consider mean zero priors on the parameters of the model.
    inherits: []
    depends_on: ["§5, linear unbiased estimators"]
    readings:
      - choice: "integrated variance with or without subtracting the prior second moment of beta-bar"
        reading: "minimise the prior expectation of the design mean squared error over LUEs; the subtracted term is the same for every LUE"
        evidence: "mivlues.tex, 'integrated square error' before the display of Sigma(z); appendix_mivlue.tex minimises half the integrated mean square error"
  - label: "Theorem 6.1 part 1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:mivlueSUTVA}
      Suppose that the potential outcomes satisfy SUTVA and the design admits unbiased estimators.
      \begin{enumerate}
      \item For a prior where the parameters are mean zero and uncorrelated across units, the MIV LUE of $\bar{\beta}$ is the Horvitz-Thompson estimator with
      \[
        w_i(\mathbf{z}) = \frac{z_i}{\sum_{\mathbf{z}'} z_i' p(\mathbf{z}')}- \frac{1-z_i}{\sum_{\mathbf{z}'} (1-z_i') p(\mathbf{z}')} = \frac{2z_i-1}{\Pr[z_i^{obs}=z_i]}.
      \]
      [...]
      \end{theorem}
    inherits: ["§6, prior and integrated variance"]
    depends_on: ["Theorem 6.2"]
    readings:
      - choice: "the displayed weights have no factor 1/n"
        reading: "w_i(z) = (2 z_i - 1)/(n Pr[z_i^obs = z_i]); as printed the estimator is unbiased for n times beta-bar, not beta-bar"
        evidence: "Eq. (5.2), Theorem 6.2 on the empty graph, and the proof note after the theorem"
      - choice: "positivity of the second moments"
        reading: "Sigma(z)_ii > 0"
        evidence: "mivlues.tex, uncorrelated-prior subsection: 'where we require that Sigma(z)_ii > 0'"
  - label: "Theorem 6.1 part 2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:mivlueSUTVA}
      Suppose that the potential outcomes satisfy SUTVA and the design admits unbiased estimators.
      [...]
      \item For a prior where the parameters are constant across units, if the design is symmetric and does not contain $\bm{0}$ or $\bm{1}$ in its support, then the MIV LUE for $\bar{\beta}$ is the naive estimator with
      \[
      w_i(\mathbf{z}) =  \frac{z_i}{\sum_j z_j} - \frac{1-z_i}{n-\sum_j z_j}.
      \]
      \end{enumerate}
      \end{theorem}
    inherits: ["§6, prior and integrated variance"]
    depends_on: ["Proposition 6.5"]
    readings:
      - choice: "'the MIV LUE' asserts uniqueness"
        reading: "as printed, the naive estimator is the unique MIV LUE"
        evidence: "definite article; the integrated variance is zero under a constant prior, and no assumption in the source restores uniqueness"
      - choice: "'symmetric' design"
        reading: "p(z) = p(z') whenever z is a permutation of z'"
        evidence: "mivlues.tex, the paragraph before the theorem"
  - label: "Theorem 6.2"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:mivlueSANIA}
      Suppose the potential outcomes satisfy SANIA and the prior on the parameters has no correlation between units.
      If any unbiased estimators exist, then the weights for the MIV LUE are given by
      \begin{equation}
          w_i(\mathbf{z}) =\frac{C_{i,d_i^{\mathbf{z}}}}{ \sum_{d=0}^{n-1} C_{i,d} } \frac{(2z_i-1)}{ n \Pr[\mathbf{z}^{obs}_i = z_i, d^{\mathbf{z}^{obs}}_i = d_i^{\mathbf{z}}]}
          \label{eq:mivlue_sania}
      \end{equation}
      where we define
      \begin{align}
          C_{i,d} &=
       \left(   \sum_{\mathbf{z}} p(\mathbf{z}) \mathbf{I}\{d_i^{\mathbf{z}} = d\}  \frac{\Sigma(\mathbf{z})_{ii}  }{\Pr[z^{obs}_i=z_i, d^{\mathbf{z}^{obs}}_i=d]^2}  \right)^{-1}\\
       &= \left( \frac{\Sigma(0,d)_i}{\Pr[z_i^{obs}=0,d_i^{\mathbf{z}^{obs}}=d]} +\frac{\Sigma(1,d)_i}{\Pr[z_i^{obs}=1,d_i^{\mathbf{z}^{obs}}=d]}   \right)^{-1}.
      \label{eq:HTscale}
      \end{align}
      or $C_{i,d}=0$ if either denominator in Eq.~\eqref{eq:HTscale} is zero.
      \end{theorem}
    inherits: ["Definition 3.1", "§6, prior and integrated variance"]
    depends_on: ["Eq. (4.2)", "Proposition 5.4"]
    readings:
      - choice: "'no correlation between units' and positivity"
        reading: "parameters of distinct units are uncorrelated, dependence within a unit is allowed, and Sigma(z)_ii > 0"
        evidence: "mivlues.tex, the text before the theorem"
      - choice: "the two displays for C_{i,d} differ when exactly one cell is empty"
        reading: "C_{i,d} = 0 when either cell (z_i = 0 or 1, degree d) has probability zero"
        evidence: "the sentence after the display"
  - label: "Example 6.3"
    kind: "result"
    source: "own"
    statement: |
      \begin{example}[Triangle plus tail]\label{ex:tri_w_tail_mivlue}
      Consider again the graph from Example~\ref{ex:tri_w_tail_exist} and Figure~\ref{fig:tri_w_tail} with four nodes consisting of a triangle with one extra node adjacent to the first node in the triangle.
      We consider the prior where with probability one $\alpha_i=\alpha$, $\beta_i=\beta$, and $\Gamma_i=\Gamma$ for all $i$.
      The prior distribution will be $\alpha\sim\Normal(0,1)$, $\beta\sim\Normal(0,1)$, and $\Gamma_i(d)\sim \Normal(0,d)$.
      We consider the design which is a uniform sample over all allocations except for $\bm{0}$ and $\bm{1}$, essentially a Bernoulli trial with treatment probability 1/2 and the trivial allocations removed.
      The resulting weights for the MIV LUE are given in Table~\ref{tab:tri_w_tail_mivlue}.
      Careful investigation does not illuminate any straightforward pattern to these weights and moreover some weights seem nonsensical as high positive weights are given to units in the control group and visa versa.
      Nonetheless, using prior distributions such as these will often lead to well performing estimators but this lack of a clear pattern is prototypical of MIV LUEs.
      \qed
      \end{example}
    inherits: ["Definition 3.1", "§6, prior and integrated variance"]
    depends_on: ["Example 5.7"]
    readings:
      - choice: "the tail is on the 'first node', while the graph of Example 5.7 has it on the third"
        reading: "the table of weights is for the graph with node 4 adjacent to node 1"
        evidence: "all 14 (z_i, d_i^z) columns of the table match that graph; only 3 of 14 match the tail at node 3 (checked 2026-12-24)"
      - choice: "covariance of Gamma(d) across d is not stated here"
        reading: "alpha, beta, Gamma(1), Gamma(2), ... independent"
        evidence: "simulations.tex states this for the Equal prior; an exact minimizer under this reading is within 0.05 of every table entry (checked 2026-12-24), and the alternatives min(d,d') and d d' are not"
  - label: "Proposition 6.5"
    kind: "result"
    source: "own"
    statement: |
      A graph is vertex transitive if for all pairs of units $i,j$, there exists a graph automorphism $\tau_{ij}:[n]\mapsto[n]$ such that $\tau(i)=j$ \citep{godsil2013algebraic}.\footnote{A graph automorphism $\tau:[n]\mapsto[n]$ is a bijection where $g_{ij}=g_{\tau(i)\tau(j)}$ for all $i,j$.}
      [...]
      \begin{proposition}\label{prop:vertex_trans}
      Suppose that the graph $g$ is vertex transitive and suppose the design $p$ satisfies,
      \begin{enumerate}
          \item for any graph automorphism $\tau$ of $g$, $p(\mathbf{z})=p(\tau(\mathbf{z}))$ and
          \item for all allocations $\mathbf{z}$ where $\{d_i^{\mathbf{z}}: i\in[n], z_i=0\}\cap \{d_i^{\mathbf{z}}: i\in[n], z_i=1\}=\emptyset$, it holds that $p(\mathbf{z})=0$.
      \end{enumerate}
      Let $n_{z,d}=|\{i:z_i=z,d_i^{\mathbf{z}}=d\}|$.
      For any prior where for all $i,j$, it holds that almost surely $\alpha_i=\alpha_j$, $\beta_i=\beta_j$, and $\Gamma_i=\Gamma_j$, the MIV LUE has weights given by
      \begin{equation}
          w_i(\mathbf{z}) = \frac{C_{d_i^{\mathbf{z}}}(\mathbf{z})}{\sum_d C_d(\mathbf{z})} \frac{2z_i-1}{n_{z_i,d_i^{\mathbf{z}}}}, \label{eq:strat_naive}
      \end{equation}
      where
      \[
          C_d(\mathbf{z})=\mathbf{I}\{n_{0,d}>0, n_{1,d}>0 \} \left( \frac{1}{n_{0,d}}+\frac{1}{n_{1,d}} \right)^{-1}.
      \]
      \end{proposition}
    inherits: ["Definition 3.1", "§6, prior and integrated variance"]
    depends_on: ["Eq. (4.2)"]
    readings:
      - choice: "the model is not restated in the proposition"
        reading: "SANIA"
        evidence: "the example says 'For the SANIA case' and the proof uses alpha_i + beta_i z_i + Gamma_i(d)"
      - choice: "'the MIV LUE' asserts uniqueness"
        reading: "as printed, the stratified estimator is the unique MIV LUE"
        evidence: "definite article; the same wording as Theorem 6.1 part 2, which the paper derives from this proposition"
  - label: "Lemma B.4"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}\label{lem:auto}
      Suppose that $g$ is vertex transitive and let $T$ be the automorphism group for $g$.
      For any $i,j,k\in[n]$, the number of automorphisms $\tau$ where $\tau(i)=j$ is equal to the number of automorphisms where $\tau(i)=k$.
      \end{lemma}
    inherits: []
    depends_on: []
    readings: []
  - label: "Lemma B.5"
    kind: "result"
    source: "own"
    statement: |
      \begin{lemma}
      Under the conditions of Proposition~\ref{prop:vertex_trans} where the design $p$ is supported on a single orbit, $\Pr[z_i^{obs}=z, d_i^{\mathbf{z}^{obs}}=d]=n_{z,d}/n$.
      \end{lemma}
    inherits: ["Proposition 6.5"]
    depends_on: ["Lemma B.4"]
    readings:
      - choice: "n_{z,d} without an argument"
        reading: "the count at any fixed assignment in the orbit"
        evidence: "the text before the lemmas says the count is the same for all allocations in the support"
  - label: "Theorem 6.6"
    kind: "result"
    source: "own"
    statement: |
      Under NIA it holds that $Y_i(\mathbf{z})=\alpha_i+\beta_i z_i + \Gamma_i(d_i^{\mathbf{z}}) = \Delta_i(d_i^{\mathbf{z}}) z_i$ .
      [...]
      Indeed, if only NIA or NIA with symmetrically received interference (SNIA) can be assumed and we find the MIV LUE under an uncorrelated prior then non-zero weights will only be assigned to units with no treated neighbors, as detailed in the following result.
      \begin{theorem}
      Under NIA (or SNIA), for a prior on the parameters which is uncorrelated across units, the MIV LUE has weights
      \begin{equation}
         w_i(\mathbf{z}) = \frac{(2z_i-1)\mathbf{I}\{d_i^{\mathbf{z}}=0\}}{n\Pr[z^{obs}_i = z_i, d_i^{\mathbf{z}^{obs}}=0]}.
       \end{equation}
      \end{theorem}
    inherits: ["Definition 3.1", "§6, prior and integrated variance"]
    depends_on: ["§5, linear unbiased estimators"]
    readings:
      - choice: "the NIA outcome is printed with an equals sign and d_i^z"
        reading: "the theorem's hypothesis is NIA (or SNIA), with the parametrizations of models.tex and Appendix A"
        evidence: "the display in the preceding sentence is a slip; the theorem names the assumption"
      - choice: "existence and positivity are not restated"
        reading: "LUEs exist (Proposition 5.2) and Sigma(z)_ii > 0"
        evidence: "the weights divide by Pr[z_i, d_i = 0]; positivity as in Theorem 6.2"
  - label: "Appendix C, setting"
    kind: "assumption"
    source: "own"
    statement: |
      Consider the special case where the graph is undirected and not bipartite so that under SANASIA the potential outcomes can be parameterized as $Y_i(\mathbf{z}) = \alpha_i+\beta_i z_i +\gamma d^{\mathbf{z}}_i$.
      In this case, we need to consider a prior distribution over the parameters $\alpha_1,\dotsc,\alpha_n$, $\beta_1,\dotsc,\beta_n$, and $\gamma$.
      In the case of independent priors on all of these parameters, closed forms for the MIV LUE weights $\mathbf{w}(\mathbf{z})$ do exist but do not have a compact form.
      [...]
      As in the previous sections we assume that the priors are all mean zero.
      We will also assume, in the context of Proposition~\ref{prop:paramSANASIA}, that the graph $h$ has exactly one connected component so that the interference effects are equal for all units.
      The results are similar for $h$ with multiple connected components but the derivation requires additional notation and book keeping.
      [...]
      The mean square error for a LUE is
    inherits: ["Definition 3.1"]
    depends_on: ["Proposition 4.1", "§6, prior and integrated variance"]
    readings: []
  - label: "Theorem C.1"
    kind: "result"
    source: "own"
    statement: |
      \begin{theorem}\label{thm:mivlueSANASIA}
      Suppose the potential outcomes satisfy SANASIA and that the interference effect is constant so that $Y_i(\mathbf{z})=\alpha_i +\beta_i z_i +\gamma d_i^{\mathbf{z}}$.
      Suppose the prior distribution on the parameters satisfies $\mathrm{Cov}((\alpha_i,\beta_i),(\alpha_j,\beta_j))=0$ and that $\gamma$ is indepo and the prior on the parameters has no correlation between units.
      If any unbiased estimators exist, then the weights for the MIV LUE are given by
      \begin{equation}
          w_i(\mathbf{z}) = \frac{1}{n\sigma_i(\mathbf{z})}\left(  \frac{-b_i-Rb_i(g_i-h_i)}{b_i(a_i-b_i)}+ z_i \frac{a_i-R(h_ia_i-g_ib_i)}{b_i(a_i-b_i)} + R d_i^{\mathbf{z}}  \right).
          \label{eq:mivlue_sanasia}
      \end{equation}
      where we define the vectors $a,b,g,h\in \Re^n$ as
      \begin{align}
          a_i &= \sum_{\mathbf{z}} \frac{p(\mathbf{z})}{\sigma_i(\mathbf{z})} &b_i &= \sum_{\mathbf{z}} \frac{p(\mathbf{z}) z_i }{\sigma_i(\mathbf{z})},\\
          g_i &= \sum_{\mathbf{z}} p(\mathbf{z}) \frac{d_i^{\mathbf{z}}}{\sigma_i(\mathbf{z})}  & h_i &= \sum_{\mathbf{z}} p(\mathbf{z}) \frac{d_i^{\mathbf{z}} z_i}{\sigma_i(\mathbf{z})},
      \end{align}
      The scalar $R$ is defined in terms of
      \begin{align*}
      C&=-\sum_{\mathbf{z}} p(\mathbf{z}) \sum_i \frac{ {d_i^{\mathbf{z}}}^2 }{\sigma_i(\mathbf{z})}\in \Re,\text{ and }\\
      Q&=C+ g^T \mathrm{diag}(a-b)^{-1} g -2 g^T \mathrm{diag}(a-b)^{-1} h -h^T  \mathrm{diag}(a \circ b^{-1}  \circ(a-b)^{-1})h \in \Re,\\
      R&=Q^{-1} \left(h^T (a \circ b^{-1} \circ (a-b)^{-1}) - g^T (a-b)^{-1} \right)\in \Re.
      \end{align*}
      \end{theorem}
    inherits: ["Appendix C, setting"]
    depends_on: ["Proposition 4.1"]
    readings:
      - choice: "'gamma is indepo and the prior on the parameters has no correlation between units'"
        reading: "gamma is a single parameter, uncorrelated with every (alpha_i, beta_i); (alpha, beta) uncorrelated across units"
        evidence: "the theorem fixes Y_i = alpha_i + beta_i z_i + gamma d_i^z, and the appendix setup says the same"
      - choice: "sigma_i(z) is not defined in the theorem"
        reading: "sigma_alpha_i^2 + sigma_beta_i^2 z_i + sigma_gamma^2 d_i^z sum_j d_j^z"
        evidence: "defined in the derivation just above the theorem"
  - label: "Appendix B, general Lagrange system"
    kind: "result"
    source: "own"
    statement: |
      We will require that $\Sigma(\mathbf{z})$ is positive semidefinite for each $\mathbf{z}$ in the support of the design.
      Note, we do not require $\Sigma(\mathbf{z})$ to be nonsingular, since singular $\Sigma(\mathbf{z})$ arise for certain priors, such as those where parameters are almost surely constant across units.
      [...]
      Using the method of Lagrange multipliers we know that the best weights will be a stationary point function
      \begin{align*}
      L(\mathbf{w},\lambda) = \quad \frac{1}{2}&\sum_{\mathbf{z}} p(\mathbf{z}) \mathbf{w}(\mathbf{z})^T \Sigma(\mathbf{z}) \mathbf{w}(\mathbf{z}) \\
      + \lambda_\alpha^T &\sum_{\mathbf{z}} p(\mathbf{z}) \mathbf{w}(\mathbf{z}) \\
      + \lambda_\beta^T & \left( \sum_{\mathbf{z}} p(\mathbf{z}) \mathbf{w}(\mathbf{z}) \mathbf{z} - \frac{1}{n} \bm{1} \right) \\
      + \sum_{d=1}^{n-1} \lambda_{\Gamma d}^T  &\sum_{\mathbf{z}} p(\mathbf{z}) \mathbf{w}(\mathbf{z}) \mathbf{I}\{d^{\mathbf{z}} =d\}.
      \end{align*}
       where $\mathbf{w}:\{0,1\}^n \mapsto \Re^n$ and $\lambda_\alpha,\lambda_\beta,\lambda_{\Gamma 1},\dotsc, \lambda_{\Gamma n-1}\in \Re^n$ are vectors.
       Note that we use the notation $\mathbf{I}\{d^{\mathbf{z}} =d\}$ to refer to the vector of indicators, so that $\mathbf{I}\{d^{\mathbf{z}} =d\}_i=\mathbf{I}\{d^{\mathbf{z}}_i =d\}$.
       Similar abuses of notation will be made later, hopefully with minimum confusion for the reader.
       Finally, for a discrete random variable $X$, its support is the set of values which the random variable takes with some positive probability which we denote $\mathrm{supp}(X)= \{x: \Pr[X=x]>0\}$.
      In order to find the MIV LUE, we must find the Karus-Kuhn-Tucker (KKT) point \citep{boyd2004convex} for this problem which is the pair $\mathbf{w},\lambda$ which satisfies
      \[
          \nabla L \begin{pmatrix}
              \mathbf{w} \\ \lambda
          \end{pmatrix}  = \bm{0}.
      \]
    inherits: ["Definition 3.1", "§6, prior and integrated variance"]
    depends_on: ["Eq. (4.2)"]
    readings: []
  - label: "Appendix A, other parametrizations"
    kind: "result"
    source: "own"
    statement: |
      \begin{definition}[SNIA]
      If we assume symmetrically received interference effects then the potential outcomes can be parameterized as
      \begin{equation}
          Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i + \Gamma_i(d_i^{\mathbf{z}}) + \Delta_i(d_i^{\mathbf{z}})z_i ,
      \end{equation}
      where $\alpha_i,\beta_i\in\Re$ and $\Gamma_i,\Delta_i:\{0,\dotsc,d_i\}\mapsto\Re$.
      \end{definition}
      [...]
      \begin{definition}[ANIA]
      The potential outcomes satisfy additivity of main effects if and only if the the potential outcomes can be parameterized as
      \begin{align*}
      Y_i(\mathbf{z}) = \alpha_i +\beta_i z_i + \Gamma_i(\mathbf{z}_{\mathcal{N}_i})
      \end{align*}
      where $\alpha_i,\beta_i\in\Re$ and $\Gamma_i:\{0,1\}^{d_i}\mapsto \Re$.
      \end{definition}
      [...]
      \begin{definition}[NAIA]
      The potential outcomes satisfy additivity of interference effects if and only if the potential outcomes can be parameterized as
       \begin{equation}
          Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i + \sum_{j} \gamma_{ji} g_{ji} z_j +  \sum_{j} \delta_{ji} g_{ji} z_i z_j
       \end{equation}
       where for each $i,j\in[n]$, $\alpha_i,\beta_i,\gamma_{ij},\delta_{ij}\in \Re$.
       \end{definition}
      \begin{remark}
      Each $\gamma_{ji}$ represents the effect of unit $j$ being treated on the outcome of unit $i$ provided there is an edge from $j$ to $i$ and
      similarly, $\delta_{ij}$ represents the additional effect due to any interaction between  the treatments of $i$ and $j$.
      Note that for each unit $i$ there are still $2^{d_i+1}$ distinct potential outcomes but those outcomes can be parametrized using only $2d_i+2$ parameters. \qed
      \end{remark}
      [...]
      \begin{definition}[SNAIA]
      The potential outcomes satisfy symmetrically received interference effects and additivity of interference effects if and only if the potential outcomes can be parameterized
      \begin{align}
        Y_i(\mathbf{z}) &= \alpha_i + \beta_i z_i + \gamma_{i} d_i^{\mathbf{z}} +   \delta_{i} d_i^{\mathbf{z}} z_i
      \end{align}
      for some $\alpha_i,\beta_i,\gamma_i,\delta_i\in\Re$.
      \end{definition}
      [...]
      \begin{definition}[SANAIA]
      The potential outcomes satisfy symmetrically received interference effects, additivity of main effects, and additivity of interference effects if and only if the potential outcomes can be parameterized
      \begin{align}
        Y_i(\mathbf{z}) &= \alpha_i + \beta_i z_i + \gamma_{i} \sum_{j} g_{ji} z_j \\
        &= \alpha_i + \beta_i z_i + \gamma_{i} d_i^{\mathbf{z}}
      \end{align}
      for some $\alpha_i,\beta_i,\gamma_i\in \Re$.
      \end{definition}
      [...]
      \begin{definition}[NASIA]
      The potential outcomes satisfy additivity of interference effects and symmetrically sent interference effects if and only if the potential outcomes can be parameterized
      \begin{equation}
         Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i + \sum_{j} \gamma_j g_{ji} z_j +  \sum_{j} \delta_j g_{ji} z_i z_j
      \end{equation}
      for some $\alpha_i, \beta_i, \gamma_j, \delta_j\in \Re$.
      \end{definition}
      [...]
      \begin{definition}[ANASIA]
      The potential outcomes satisfy additivity of main effects, additivity of interference effects, and symmetrically sent interference effects  if and only if the potential outcomes can be parameterized
      \begin{equation}
         Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i + \sum_{j} \gamma_j g_{ji} z_j
      \end{equation}
      for some $\alpha_i, \beta_i, \gamma_j\in \Re$.
      \end{definition}
      [...]
      \begin{definition}[SNASIA]
      The potential outcomes satisfy symmetrically received interference effects, additivity of interference effects, and symmetrically sent interference effects  if and only if the potential outcomes can be parameterized
      \begin{equation}
         Y_i(\mathbf{z}) = \alpha_i + \beta_i z_i + \gamma_i d_i^{\mathbf{z}} + \delta_i d_i^{\mathbf{z}}.
      \end{equation}
      for some $\alpha_i, \beta_i, \gamma_i, \delta_i\in \Re$, where as in Proposition~\ref{prop:paramSANASIA}, $\gamma_i=\gamma_j$ and $\delta_i=\delta_j$ if $i$ and $j$ are in the same connected component of $h=\mathbf{I}\{g^T g>0\}$.
      \end{definition}
    inherits: ["Definition 3.1"]
    depends_on: ["Definition 3.3", "Definition 3.4", "Definition 3.5", "Definition 3.6"]
    readings: []
  - label: "§7"
    kind: "result"
    source: "own"
    statement: |
      First, we consider six different estimators which we detail here.
      \begin{description}
      \item[Naive] Difference of means between the treatment group and the control group (see Eq.~\eqref{eq:est_naive}). The Naive estimator is the MIV LUE under SUTVA for the prior where all parameters are constant across units and if the design is invariant under permutation of the units. The Naive estimator is not unbiased if there is interference.
      \item[Horvitz-Thompson] Inverse propensity score weighting ignoring interference (see Eq.~\eqref{eq:est_ht}). The Horvitz-Thompson estimator is the MIV LUE under SUTVA if the prior distribution is independent across units. This estimator is biased if there is interference.
      \item[Stratified Naive] A weighted difference of means estimator stratified according to treated degree (see Eq.~\eqref{eq:strat_naive}). This estimator is MIV LUE under certain strong symmetry conditions as described in Proposition~\ref{prop:vertex_trans} and other this estimator can be biased.
      \item[Independent] The MIV LUE under SANIA for the prior distribution where all parameters independent with $\alpha_i, \beta_i \sim \mathcal{N}(0,1)$ and $\Gamma_i(d)\sim \mathcal{N}(0,d)$ for all $i$ and $d$. (See Theorem~\ref{thm:mivlueSANIA}.)
      \item[Equal] The MIV LUE under SANIA for a prior where $\alpha_i=\alpha+\epsilon_i$, $\beta_i=\beta$ and $\Gamma_i=\Gamma$ for all $i$.
      The parameters $\alpha,\beta$ and $\Gamma(1),\dotsc,\Gamma(d)$ are all independent with $\Gamma(d)\sim \mathcal{N}(0,d)$ and $\alpha,\beta\sim \mathcal{N}(0,1)$.
      Additionally, $\epsilon_1,\dotsc, \epsilon_n \stackrel{iid}{\sim}\mathcal{N}(0,10^{-4})$.
      \item[SANASIA] The MIV LUE under SANASIA, where all parameters are independent and $\alpha_i,\beta_i \sim \mathcal{N}(0,1)$ and $\gamma\sim \mathcal{N}(0,1/n)$.
      [...]
      Finally, for each of the simulations we impose that SANIA holds for the potential outcomes.
      [...]
      First, ranks for the performance of each estimators are consistent across number of units and density.
      Typically, Equal has the lowest mean square error followed by Stratified Naive, Naive, SANASIA, Independent, and finally Horvitz-Thompson.
      However, in the case when the number of units is small and the graph is dense, this order can change.
    inherits: []
    depends_on: ["Theorem 6.2", "Proposition 6.5"]
    readings: []
symbols:
  - name: "\\mathcal{N}_i, g_{ji}"
    meaning: "in-neighbourhood {j : g_{ji}=1}; j affects i"
  - name: "\\bar{\\beta}"
    meaning: "(1/n) sum_i beta_i = (1/n) sum_i (Y_i(e_i) - Y_i(0)), the average direct effect"
  - name: "w_i(z)"
    meaning: "the estimator is sum_i w_i(z) Y_i(z) with no further 1/n; the weights carry the 1/n"
  - name: "\\Sigma(z)_{ii}, \\Sigma(z_i,d)_i"
    meaning: "prior second moment of Y_i(z); not a variance of the estimator"
  - name: "h"
    meaning: "1{(g^T g)_{ij} > 0} (shared in-neighbour); h_i in Theorem C.1 is a different object, sum_z p(z) d_i^z z_i / sigma_i(z)"
  - name: "g_i"
    meaning: "in Theorem C.1, sum_z p(z) d_i^z / sigma_i(z); g elsewhere is the adjacency matrix"
  - name: "C, C_{i,d}, C_d(z)"
    meaning: "C_{i,d} in Theorem 6.2 and C_d(z) in Proposition 6.5 are inverse-variance weights; C in Theorem C.1 is a negative scalar"
```

## 1. §§3–4: assumptions and parametrizations

- **Definition 3.5's "equivalently."** Symmetrically received interference is stated with
  permutations of the neighbors' treatments; the paper then says it is equivalent to depending
  only on the treated degree. Under NIA this is right (`nia_and_symRecv_iff`): if two assignments
  with the same own treatment and treated degree disagree on the neighborhood, some treated/control
  pair of disagreeing neighbors can be swapped, which reduces the disagreement (strong induction).
  Without NIA the permutation form says nothing about non-neighbors, so the hypothesis is needed; the paper states all of §3.3 under NIA.
- **SANIA (eq. (4.2))** `Yᵢ(z) = αᵢ + βᵢzᵢ + Γᵢ(dᵢᶻ)`, `Γᵢ(0) = 0`: iff (`sania_iff`). The
  paper's §5.1.2 restates it as `αᵢ + βᵢ + Γᵢ(dᵢᶻ)`, a typo for `βᵢzᵢ`.
- **ANAIA (Appendix A)** `Yᵢ(z) = αᵢ + βᵢzᵢ + ∑_{j∈Nᵢ} γᵢⱼzⱼ`: iff (`anaia_iff`). This is
  exactly the library's linear model `linB a B` with `Bᵢⱼ = 0` off the diagonal and the network
  (`anaia_iff_linB`). The appendix writes `γᵢⱼ gᵢⱼ zⱼ`; with the paper's convention
  (`g_ji = 1` means `j` affects `i`) it should be `g_ji`. Harmless for undirected graphs.
- **Proposition 4.1.** Under SANASIA, `Yᵢ(z) = αᵢ + βᵢzᵢ + γᵢdᵢᶻ` with `γ` constant on connected
  components of `h = 1{gᵀg > 0}` (`sanasia_param`). Sharpened: SANASIA holds **iff** this form
  holds with `γᵢ = γᵢ'` whenever `i`, `i'` share an in-neighbor (`sanasia_iff`), so the
  parametrization is exact, not just necessary. Python checks that breaking `h`-invariance breaks
  symmetrically sent interference (`test_parametrizations`).
- **Inclusions (Figure 1)** used below: `SANASIA.sania`, `SANASIA.anaia`, `SANIA.nia`,
  `ANAIA.nia`; SUTVA is NIA on the empty network (`nia_empty_iff_sutva`) and lies in SANASIA
  on every network (`sutva_sanasia`).
- **§4.2.** The paper says `β̄ = (1/n)∑ᵢ(Yᵢ(eᵢ) − Yᵢ(0))` is the mean of the `βᵢ` under NIA and every
  submodel. Both `eᵢ` and `0` give unit `i` no treated neighbor, so the interference terms cancel.
  Lean proves it for the NIA form `αᵢ + βᵢzᵢ + Γᵢ(z_{Nᵢ}) + zᵢΔᵢ(z_{Nᵢ})` with
  `Γᵢ(0) = Δᵢ(0) = 0` (`dirEffect_niaOut`), shows that this form is exactly NIA (`nia_iff`), and
  proves the SANIA and SANASIA cases (`dirEffect_saniaOut`, `dirEffect_sanasiaOut`).
- **NASIA and SNASIA (Appendix A), minor.** The NASIA form has an interaction term
  `∑ⱼ δⱼ g_ji zᵢzⱼ`, and the appendix says the assumptions hold "if and only if" the outcomes have this
  form. Definition 3.6 as printed fails for it. Let unit 0 point to units 1 and 2, with `δ₀ = 1` and
  every other parameter zero, so `Yᵢ(z) = zᵢz₀` for `i = 1, 2`. At `z = (0, 1, 0)` treating unit 0
  changes `Y₁` by 1 and `Y₂` by 0. The definition compares any two out-neighbors at the same `z`,
  with no condition on their own treatments. The intended reading, which compares units with equal
  own treatment, makes the witness disappear. With additive main effects (SANASIA, the only use
  outside the appendix) the two readings agree. The SNASIA display also lacks `zᵢ` on its second
  interference term, `δᵢdᵢᶻ` for `δᵢzᵢdᵢᶻ`. Checked by hand and, for the witness, exactly in Python
  (`test_appendix_a_nasia_violates_definition_3_6`); not in Lean.

Not formalized: the parameter counts, the remark that an undirected connected `g` has one
`h`-component unless bipartite (two), and the Appendix A parametrizations other than ANAIA.

## 2. §5: when linear unbiased estimators exist

**General principle (`Core/Model/LinearUnbiased.lean`).** For a model that is a linear subspace and a
linear target, an LUE exists iff the target vanishes on every model outcome that vanishes on the
design's support (`exists_isLUE_iff`; necessity is `IsLUE.target_eq_zero`). Every existence
result below is this duality made concrete.

- **Proposition 5.1 (NIA, C1–C4).** True as an iff (`nia_isLUE_iff`), with patterns `z'`
  ranging over neighborhood assignments with a treated neighbor and the indicator
  `nbrInd g i z' z = 1{z_{Nᵢ} = z'_{Nᵢ}}`. Necessity: test outcomes supported on unit `i`.
  Sufficiency: under NIA, `Yᵢ(z)` is its value with no treated neighbor plus one correction per
  nonzero neighborhood pattern (`nia_pattern_sum`), which is the paper's parametrization.
  Python: `test_proposition_5_1_nia_constraints`.
- **SANIA constraints (§5.1.2)** C1 `E[wᵢzᵢ] = 1/n`, C2 `E[wᵢ] = 0`, C3′ `E[wᵢ1{dᵢᶻ = d}] = 0`
  for `d ≥ 1`: iff (`sania_isLUE_iff`).
- **Proposition 5.2 (NIA).** An LUE exists iff each unit is, with positive probability, treated
  with no treated neighbors and in control with no treated neighbors (`nia_exists_lue_iff`). The
  sufficient estimator is HT on the cells `(1, 0)`, `(0, 0)` (`nia_isLUE_stratHT_zero`). The
  paper's proof sets `wᵢ(z') = −p(z)⁻¹/n`; it should be `−p(z')⁻¹/n`.
- **Proposition 5.4 (SANIA).** An LUE exists iff each unit has some treated degree `d` at which it
  is treated and in control with positive probability (`sania_exists_lue_iff`). The witness is
  the degree-stratified HT estimator (`stratHT`, `stratHT_isLUE`); with a common stratum it is
  Aronow & Samii's contrast estimator for the exposure (own treatment, treated degree)
  (`linEst_stratHT_eq_htEffectObs`).
- **SANASIA constraint C3″ (§5.1.3).** C1, C2 and `∑_{i∈Cₖ} E[wᵢdᵢᶻ] = 0` per `h`-component:
  iff (`sanasia_isLUE_iff`, stated with every `γ` constant along `h`-edges).
- **Existence under SANASIA (new).** The paper says it has "not found a concise necessary and
  sufficient condition". `sanasia_exists_lue_iff` gives one: (i) each unit is treated and in
  control with positive probability, and (ii) for every `h`-closed set `K` on which each unit's
  treated degree is a function of its own treatment on the support (`D₁ᵢ` when treated, `D₀ᵢ`
  when not), `∑_{i∈K}(D₀ᵢ − D₁ᵢ) = 0`. In words: an LUE fails to exist only when, on a whole
  `h`-component, the treated degree is pinned down by own treatment and the pinned values do not
  cancel. Python checks all three existence conditions against the linear-algebra answer on 5
  networks, on 120 random supports plus every CRD support each
  (`test_existence_props_5_2_5_4_and_sanasia`). The paper's remarks that (i) alone is necessary but insufficient, and that Proposition 5.4's
  condition is sufficient, both follow.
- **Remark 5.3** (designs from a proper coloring plus `0` satisfy Proposition 5.2): correct by
  inspection, not formalized.

**Example 5.6 (complete graph): corrected, minor.**

- *The displayed HT weights.* `wᵢ(z) = 1{z = eᵢ}/p(eᵢ) − 1{z = 0}/p(0)` "will be unbiased", but
  the paper's estimators are plain sums `∑ᵢ wᵢYᵢ` and its own Horvitz–Thompson weights carry `1/n`.
  As displayed, the estimator has expectation `n β̄` for every outcome function, so it is biased when
  `n ≥ 2` (`completeHtPrinted_not_isLUE`). With `1/n` it is unbiased (`completeHtW_isLUE`).
- *Existence under NIA.* An LUE exists iff `p(eᵢ) > 0` for all `i` and `p(0) > 0`
  (`complete_nia_exists_lue_iff`), so a Bernoulli trial admits one (`bernoulli_exists_lue`, on every
  network).
- *The naive estimator is never unbiased.* True under NIA for `n ≥ 2` and every design
  (`complete_dimW_not_isLUE`). Testing on the indicator of `z = e₀` for unit 0 forces `p(e₀) > 0`;
  testing on the same indicator for another unit forces its naive weight at `e₀`, which is
  `−1/(n − 1)`, to be zero.
- *Completely randomized designs.* With `k` treated, a treated unit has `k − 1` treated neighbors
  and a control unit `k`, so no design supported on assignments with `k` treated admits an LUE under
  NIA, SANIA, or SANASIA (`complete_no_lue`, from `complete_no_lue_sanasia`).
- *Mixtures.* If every assignment with `k` or `k + 1 ≤ n` treated has positive probability, an LUE
  exists under SANIA (`complete_mixture_exists_lue`).

Python: `test_example_5_6_ht_weights_omit_one_over_n`, `test_example_5_6_naive_never_unbiased`,
`test_section_5_2_examples`.

**Example 5.7 (triangle plus tail): true.** Units `0, 1, 2` form a triangle and `3` hangs off `2`
(0-indexed). Unit 2 is adjacent to everyone, so with `k` treated its treated degree is `k − 1` when
treated and `k` in control, and no design supported on assignments with `k` treated has an LUE under
SANIA (`tt_no_lue_sania_card`). A Bernoulli trial admits one (`bernoulli_exists_lue`). Python checks
every support for every `k` (`test_example_5_7_triangle_plus_tail`). **Under SANASIA an LUE exists**
when one, two, or three units are treated completely at random (exact computation, same test): the
single `h`-component lets the `γ` constraint be met in aggregate. So Proposition 5.4's condition is
sufficient but not necessary under SANASIA. The published text makes no SANASIA claim here; the
sentence that does is commented out in the source.

## 3. Theorem 6.1: corrected, minor (both parts)

- **Part 1** (HT is the MIV LUE under SUTVA for priors uncorrelated across units). The displayed
  weights `(2zᵢ − 1)/Pr[zᵢ]` omit the `1/n` that eq. (5.2) and Theorem 6.2 carry. The linear estimator
  is `∑ᵢ wᵢYᵢ`, so the displayed weights estimate `n β̄` and are not unbiased when `n ≥ 2`
  (`sutvaHtPrinted_not_isLUE`; Python `test_theorem_6_1_part_1_weights_omit_one_over_n`). With
  `1/n` the theorem holds for **every** prior uncorrelated across units: HT is unbiased, optimal, and
  the only minimizer wherever the prior second moment is positive (`ht_isMIV_unique_sutva`; Python
  `test_exposure_ht_is_miv_nia_snia_sutva`). This was graded a nit before 2026-12-24.
- **Part 2** (difference in means, constant prior, symmetric design without `0`, `1`). True in
  the sense that it attains the minimum, but trivially: under a constant prior the difference in
  means equals `β` at every assignment, so its integrated variance is zero (`dim_isMIV_sutva`).
  The proof follows the paper: the empty-network case of Proposition 6.5 (on the empty network
  every permutation is an automorphism and "balanced" means both arms are present), plus
  `stratNaive_empty`, which identifies the stratified naive estimator with the difference in
  means (`dimW`). Python: `test_theorem_6_1_part_2_difference_in_means`.
- **Not unique.** On 3 units with the design uniform on `{e₁, e₂, e₃}` (symmetric, excludes `0`
  and `1`), the difference in means and a second, different LUE both reproduce `β` exactly under
  every constant-parameter outcome (`miv_not_unique`; Python `test_miv_not_unique`). So "the MIV
  LUE" should be "an MIV LUE".

## 4. Theorem 6.2 and Theorem 6.6: true, with uniqueness

**Theorem 6.2** (`sania_isMIV_unique`). For a prior on SANIA outcomes uncorrelated across units, with
positive cell second moments `σᵢ(t, d)`, and an LUE existing (Proposition 5.4), the weights

```
wᵢ(z) = (C_{i,dᵢᶻ} / ∑_d C_{i,d}) · (2zᵢ − 1) / (n Pr[zᵢ = zᵢ, dᵢ = dᵢᶻ]),
C_{i,d} = (σᵢ(0,d)/Pr[0,d] + σᵢ(1,d)/Pr[1,d])⁻¹   (0 if either cell is empty),
```

are an LUE with the smallest integrated variance, and every LUE that attains it has the same weights
at every visited assignment. They are the inverse-variance-weighted average
of degree-stratified HT estimators, as the paper says (`mivSania_eq_sum`). Python solves the full
Lagrange system and recovers this formula exactly on the triangle plus tail under Bernoulli(1/2),
Bernoulli(1/3) and three random designs (`test_theorem_6_2_sania_uncorrelated`). The Appendix B
derivation was read but not checked line by line; the result is verified independently.

**Uniqueness** (`eq_of_isMIV_of_uncorr`, added 2026-12-24). If `w` and `w'` are both MIV LUEs, so is
their midpoint, and the parallelogram identity gives `∑ₛ qₛ E[(∑ᵢ (w'ᵢ − wᵢ)Yₛᵢ)²] ≤ 0`. With no
correlation across units this is `∑_z p(z) ∑ᵢ (w'ᵢ − wᵢ)² Σ(z)ᵢᵢ`, so the weights agree wherever
`p(z) Σ(z)ᵢᵢ > 0`. The paper requires `Σ(z)ᵢᵢ > 0`. Where it is zero, uniqueness can fail (Python,
`test_uncorrelated_prior_miv_unique_where_second_moment_positive`).

**Theorem 6.6** (§6.3, NIA or SNIA, uncorrelated prior): the HT estimator on the cells
`dᵢᶻ = 0` is unbiased and is the MIV LUE, unique wherever the prior second moment is positive
(`nia_isMIV_unique`, `snia_isMIV_unique`). Optimality is an instance of a general fact
(new): **under any exposure model, the exposure HT estimator is the MIV LUE for every prior
uncorrelated across units, whatever the variances** (`expoHT_isMIV`; existence
`expo_exists_lue_iff`). The HT weight puts mass only on the two reference exposures, so its cross
moment is constant on each exposure cell and the Gauss–Markov condition holds with no variance
information. Python: `test_exposure_ht_is_miv_nia_snia_sutva` (NIA and SNIA bases, random cell
variances, three networks). The §6.3 text writes the NIA outcome as
`αᵢ + βᵢzᵢ + Γᵢ(dᵢᶻ) = Δᵢ(dᵢᶻ)zᵢ`; it means `+`, and NIA's `Γᵢ`, `Δᵢ` take `z_{Nᵢ}`, not `dᵢᶻ`.

**Two slips in the §6 text** (by hand, no effect on any result). The integrated variance for an
uncorrelated prior under SUTVA has `zᵢ(σ_β² + σ_αβ²)`; the general display just above it has both
cross terms, so the covariance should be doubled. The integrated variance under SANIA subtracts
`(1/n)∑ᵢ Σ_β,ᵢᵢ`; it should be `1/n²`. That term does not depend on `w`.

## 5. Proposition 6.5: corrected, minor (not unique); Example 6.3 reproduced

On a vertex-transitive network with a design invariant under automorphisms and supported on
balanced assignments (some treated degree occurs among both arms), the stratified difference in
means

```
wᵢ(z) = (C_{dᵢᶻ}(z)/∑_d C_d(z)) (2zᵢ − 1)/n_{zᵢ,dᵢᶻ},   C_d = 1{n_{0,d}, n_{1,d} > 0}(1/n_{0,d} + 1/n_{1,d})⁻¹,
```

- is an LUE of `β̄` under **heterogeneous** SANIA (`stratNaive_isLUE`). The paper's appendix
  proves this too, by orbit counting; Lean averages over automorphisms (`E_unit_eq`), which
  avoids the orbit decomposition;
- equals `β` exactly at every balanced assignment when the parameters are equal across units
  (`stratNaive_exact`), so its integrated variance is zero under every constant-parameter prior
  (`stratNaive_isLUE_isMIV`). The paper's KKT verification is correct but unnecessary.

Python: unbiased on every SANIA basis function and exact under random constant parameters on the
5-cycle, 4-cycle and empty 3-network (`test_proposition_6_5_stratified_naive`). The paper says it could not show
the conditions are necessary; neither does this check.

**Not unique.** The proposition says "the MIV LUE has weights given by" the display. As with Theorem
6.1 part 2, zero variance makes the optimality trivial and other LUEs attain it. The same witness
applies: three units with no edges and one unit treated uniformly at random. That network is vertex
transitive, the design is invariant and balanced, and two different LUEs under SANIA have zero
integrated variance (Lean, `stratNaive_not_unique`; Python, `test_miv_not_unique`).
No assumption in the source restores uniqueness: Appendix B allows a singular `Σ(z)`, naming
constant parameters as an example. This was graded a remark before 2026-12-24.

**Example 6.3** (the MIV weights table for the triangle plus tail under a constant prior). An earlier
version of this note said the table could not be reproduced without guessing. That is withdrawn.

- *The graph.* The text puts the fourth node next to the first node of the triangle, while Example
  5.7 and its figure put it next to the third. The table settles it: all 14 printed
  `(zᵢ, dᵢᶻ)` columns match the tail at unit 1.
- *The prior.* The example gives `Γᵢ(d) ~ N(0, d)` but not the covariance across `d`. §7 states that
  the `Γ(d)` are independent for its "Equal" prior.
- *The result.* With `α`, `β`, `Γ(1)`, `Γ(2)`, `Γ(3)` independent, a floating-point solve of the
  Lagrange system has a solution within 0.05 of all 56 printed weights (the caption calls them
  approximate). Covariance `min(d, d')` misses by 0.48 and a common linear effect by 0.95. `Σ(z)` is
  singular, so the minimizer is not unique, and the comparison takes the one closest to the table
  (`test_example_6_3_table`).

## 6. Theorem C.1 (SANASIA): false, by the triangle-plus-tail counterexample

**Setting.** Appendix C takes `Yᵢ(z) = αᵢ + βᵢzᵢ + γdᵢᶻ` with one `γ` (one `h`-component), and a
prior with `αᵢ, βᵢ` uncorrelated across units (second moments `σ_{α,i}`, `σ_{β,i}`) and `γ`
uncorrelated with them (`σ_γ`). Lean realizes this prior as `sanasiaPriorQ`/`sanasiaPriorY`.

**Error 1: the integrated variance.** The common `γ` correlates all units:
`E[Yᵢ(z)Yⱼ(z)] = 1{i = j}(σ_{α,i} + σ_{β,i}zᵢ) + σ_γ dᵢᶻdⱼᶻ` (`sanasiaPrior_secondMoment`). So the
integrated MSE is

```
∑_z p(z) [ ∑ᵢ (σ_{α,i}wᵢ² + σ_{β,i}(wᵢzᵢ − 1/n)²) + σ_γ (∑ᵢ wᵢdᵢᶻ)² ]
```

(`sanasiaPrior_ivar`). Appendix C writes the interference term as `σ_γ ∑ᵢ wᵢ² dᵢᶻ ∑ⱼ dⱼᶻ`, a
Cauchy–Schwarz upper bound on `σ_γ(∑ᵢ wᵢdᵢᶻ)²`, and minimizes that diagonal surrogate. The rest
of the derivation inherits the surrogate.

**Error 2: the sign of `Q`.** By Woodbury, `Q = C + uᵀA⁻¹u` with `u = (g; h)`, and the
`(2,2)` block of `A⁻¹` is `+diag(a/(b(a − b)))`, so the last term of `Q` is
`+hᵀdiag(a∘b⁻¹∘(a − b)⁻¹)h`. The paper prints `−`. With the printed sign the weights are **not
even unbiased** (Python `test_appendix_c_triangle_plus_tail`, `test_appendix_c_triangle_uniform`).
With the sign fixed they are an LUE and are exactly the minimizer of the surrogate (same tests).

**The counterexample.** Triangle plus tail (`ttNbhd`; `h` is connected, `tt_share_all`), design
uniform on the four assignments `(0,1,0,0)`, `(0,1,0,1)`, `(1,0,1,0)`, `(1,1,0,0)` (`ttD`,
`ttAlloc`), every second moment equal to 1. Then:

- `wStar` (rational weights from the exact Lagrange system) is an LUE (`tt_wStar_isLUE`), is the
  MIV LUE (`tt_wStar_isMIV`, certificate `λ_α = (−7/2, −5, −9/2, −1)`, `λ_β = (5/2, 5, 9/2, 3)`,
  `λ_γ = 5/2`) and is the unique one (`tt_wStar_unique`);
- `wStar` is not of Theorem C.1's form `(Aᵢ + Bᵢzᵢ + Rdᵢᶻ)/σᵢ(z)` with the paper's
  `σᵢ(z) = σ_α + σ_βzᵢ + σ_γdᵢᶻ∑ⱼdⱼᶻ`, for any constants (`tt_wStar_not_paper_form`): unit 2 has the
  same own treatment and treated degree under assignments 1 and 3 but different `∑ⱼdⱼᶻ`;
- hence **every** unbiased estimator of that form, the corrected closed form included, has
  strictly larger integrated variance than `wStar` (`tt_paper_form_not_MIV`).

Numbers (integrated second moment `∑_z p(z) wᵀM(z)w`, which differs from `ivar` by a constant
common to all LUEs): `wStar` 15/4 = 3.75; the sign-corrected closed form 4.721. A second instance:
the triangle, design uniform on its six mixed assignments, `σ_α = σ_β = 1`, `σ_γ = 1/3`: the MIV
LUE has 134/31 ≈ 4.323, the corrected closed form 10826/2401 ≈ 4.509, and the printed form is
biased (`test_appendix_c_triangle_uniform`).

**What it refutes.** Theorem C.1's claim that its closed-form weights are the MIV LUE under
SANASIA. It does not touch §5's SANASIA unbiasedness results, Theorem 6.2 (SANIA, where the
prior really is diagonal), or the simulations' use of these weights as *an* unbiased estimator
(once `Q`'s sign is fixed they are unbiased; whether the simulations used the printed or a
corrected formula was not checked).

**Corrected statement** (`sanasia_isMIV_of_kkt`). An LUE over SANASIA is the MIV LUE under this
prior if, on the support,
`(σ_{α,i} + σ_{β,i}zᵢ)wᵢ + σ_γ dᵢᶻ ∑ⱼ dⱼᶻwⱼ = λ_{α,i} + λ_{β,i}zᵢ + λ_{γ,i}dᵢᶻ` with `λ_γ`
constant along `h`-edges. The cross term `σ_γ dᵢᶻ∑ⱼdⱼᶻwⱼ` couples units at each assignment, so the
solution is a per-assignment linear solve, not a per-unit closed form.

This is a sufficient condition for *an* MIV LUE; Lean proves neither necessity nor that a solution
exists.

Smaller points, all by hand. The theorem's hypothesis restricts covariances across units only, so
`Cov(αᵢ, βᵢ)` may be nonzero, but the appendix's `σᵢ(z)` omits `2zᵢCov(αᵢ, βᵢ)`. The solution for `λ`
has a global sign flip and the Woodbury display prints `+Q⁻¹`; the two cancel in the final weights.
The derivative `∂L/∂wᵢ(z)` carries a stray factor 2 that the next line drops. The statement's "`γ` is
indepo" is a typo; reading it as independent `γᵢ` does not rescue the variance, whose term would then
be `σ_γ wᵢ²(dᵢᶻ)²`.

## 7. What this means for the project: which estimator to prefer given `B`

The linear model `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼzⱼ` with `B` supported on the network and the diagonal is
exactly ANAIA (`anaia_iff_linB`). The results above sort the project's estimators by how much of
`B` one is willing to assume.

1. **`B` has no cut mass for the chosen clustering** (all spillovers within clusters). `tauHat`
   is unbiased for the GATE and is the MIV LUE for **every** prior uncorrelated across units, with
   no variance information (`tauHat_isMIV`, via `linB_expoSpec_cluster` and `expoHT_isMIV`;
   Python `test_tauhat_is_miv_under_within_cluster_interference`). This is the best case and the
   one cluster selection aims for. With cut mass, `tauHat` is biased by `bias_linB`.
2. **`B` is supported on the graph but crosses clusters** (ANAIA). SNIPE is an LUE of the GATE
   under Bernoulli cluster randomization (`snipe_isLUE`); the bias `(φ₁ − φ₀)(2p − 1)b_n` comes
   from `linearOutcome`'s interaction term, which lies outside ANAIA. SNIPE is the MIV LUE when the
   prior is uncorrelated across units and **homoskedastic** (each unit's `E[Yᵢ(z)²]` constant over
   assignments, e.g. independent mean-zero coefficients at `p = 1/2`) (`snipe_isMIV`). With an
   assignment-dependent variance the MIV LUE differs from SNIPE (Python only,
   `test_snipe_lue_and_miv_under_anaia`). So SNIPE is the Gauss–Markov estimator of this model,
   not a universally best one.
3. **Only NIA (nonlinear spillovers on the graph).** Ugander et al.'s full-neighborhood exposure
   HT is unbiased for the GATE and is the MIV LUE for every uncorrelated prior
   (`htExp_fullExp_isMIV`, via `linEst_expoHT_cnbhd`; Python
   `test_full_neighbourhood_exposure_is_miv_for_gate`). It needs every closed neighborhood fully
   treated and fully in control with positive probability (`expo_exists_lue_iff`), which is the
   exponential-in-degree overlap problem. Under NIA nothing linear does better on average.
4. **Correlated (homogeneous) effects.** When effects are close to equal across units, naive-type
   estimators win: the stratified difference in means has zero integrated variance under any
   constant-parameter prior (Proposition 6.5), and Theorem C.1's failure shows that a common
   spillover parameter makes the MIV LUE couple units in a way no per-unit HT formula captures.
   This matches the paper's simulations, where the "Equal" MIV LUE and the stratified naive
   estimator performed comparably and inverse-propensity estimators lost.

**The rule.** Under priors uncorrelated across units, the MIV LUE over an exposure model is that
model's exposure HT estimator whatever the variances (`expoHT_isMIV`). So for the project's
heterogeneous-effects setting, choosing an estimator is choosing a model for `B`: within-cluster
`B` gives `tauHat`, graph-supported linear `B` gives SNIPE (optimal under homoskedasticity),
graph-supported nonlinear interference gives Ugander's exposure HT. Assuming more lets the
estimator use more of the data and raises the bias if the assumption fails, which is exactly the
bias–variance trade-off clustersel's selection rule prices. These are statements about
unbiased estimators; the project's MSE-based selection can prefer a biased `tauHat` when
its cut-mass bias is small relative to the variance gap.

For the direct effect `β̄` (not the project's estimand) the analogues are Theorem 6.2's weighted
stratified HT (SANIA) and Theorem 6.6's `dᵢᶻ = 0` HT (NIA).

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index").

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Theorem C.1 | corrected | major | The main closed-form result of the SANASIA appendix is false: the integrated variance is wrong, `Q` has a sign error (the printed weights are not even unbiased), and the corrected closed form is still not the MIV LUE (section 6). A reader who implements it gets a biased or suboptimal estimator. Sections 5 and 6.2 are unaffected. |
| Theorem 6.1 part 2 | corrected | minor | Optimality is true (trivially, zero integrated variance) but "the" MIV LUE is not unique (`miv_not_unique`); "an" repairs it. |
| Theorem 6.1 part 1 | corrected | minor | The displayed weights omit the factor `1/n`, so as printed they are biased for `β̄` (`sutvaHtPrinted_not_isLUE`). A slip in a displayed conclusion, repaired by the paper's own eq. (5.2). Was asStated, nit. |
| Example 5.6 | corrected | minor | The same missing factor in the displayed HT weights (`completeHtPrinted_not_isLUE`); the other claims hold. Was asStated, none. |
| Proposition 6.5 | corrected | minor | "The" MIV LUE is not unique (`stratNaive_not_unique`), the same defect as Theorem 6.1 part 2. Was asStated, remark. |
| Appendix A, other parametrizations | notFormalized | minor | The NASIA and SNASIA "if and only if" fails under Definition 3.6 as printed; reading the definition at equal own treatment repairs it. Checked by hand and in Python. |
| Proposition 5.2 | asStated | nit | Typo in the proof's second weight (`p(z)⁻¹` for `p(z')⁻¹`). |
| Appendix A, ANAIA parametrization | asStated | nit | `g_ij` written for `g_ji`; harmless for undirected graphs. |
| §5.1.2 SANIA constraints | asStated | nit | The restated parametrization has `βᵢ` for `βᵢzᵢ`. |
| Theorem 6.6 | asStated | nit | Notational slip in the §6.3 NIA outcome (`Γᵢ`, `Δᵢ` take `z_{Nᵢ}`, not `dᵢᶻ`). |
| Proposition 4.1, §5.1.3 existence under SANASIA | asStated | remark | Not errors: Proposition 4.1 sharpened to an iff; the existence condition the paper says it lacks. |

## Assumption ledger

Hypotheses the Lean carries beyond the printed statements.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Theorems 6.1, 6.2, 6.6, C.1, Proposition 6.5 | The prior is a finite nonnegative weighting `q` of outcome functions | Defines `ivar` as a finite sum | Regularity: only second moments enter, and any second-moment matrix is a finite sum of rank-one terms (by hand) |
| Theorems 6.1 part 1, 6.2, 6.6 | Raw cross moments vanish: `∑ₛ qₛYₛᵢ(z)Yₛⱼ(z) = 0` for `i ≠ j` (`hunc`) | Makes the Lagrange condition diagonal | The paper's "uncorrelated" for mean-zero priors, to which §6 reduces |
| Theorems 6.1 part 1, 6.6 | Positive second moment at `(z, i)`, for uniqueness only | Zero-weight outcomes leave the weight free | Stated in the paper (§6: "we require that `Σ(z)ᵢᵢ > 0`") |
| Theorem 6.2 | Positive second moment in every cell `(t, d)`, `d ∈ ℕ` (`hσ`) | The inverse in `C_{i,d}`, and uniqueness | Close to stated: §6 requires `Σ(z)ᵢᵢ > 0` without saying for which `z`. Lean asks it of every cell, including cells the design never visits, which is slightly stronger than needed |
| Theorem 6.2 | `Γᵢ(0) = 0` for every draw (`hΓ0`) | Identifies `αᵢ` | Stated elsewhere in the paper (§4.1) |
| Theorem 6.2 | Every unit has a degree seen in both arms (`hex`) | "If any unbiased estimators exist" | Equivalent to the paper's hypothesis by Proposition 5.4 |
| Theorem 6.1 part 1 | `0 < Pr[zᵢ = 1] < 1` (`h1`, `h0`) | "The design admits unbiased estimators" | Equivalent to the paper's hypothesis |
| Theorem 6.6 | Both cells `(1, 0)`, `(0, 0)` have positive probability (`hπ`) | The printed weights divide by them | Implied by the setting (Proposition 5.2) |
| Example 5.6 (biased weights, naive estimator) | `n ≥ 2` (`Nontrivial U`) | With `n = 1` the factor `1/n` is 1 | Implied by the setting |
| §4.2 | `Δᵢ(0) = 0` (`hΔ`) | Makes `βᵢ` the direct effect | Stated elsewhere in the paper (§4.1) |

## Not formalized or not checked

- Remark 5.3, the Appendix A parametrizations other than ANAIA, the parameter counts, and the
  bipartite remark after Proposition 4.1.
- Example 5.7 under SANASIA (not a claim of the published text) and Example 6.3's weight table: Python
  only.
- The general (correlated-prior) Lagrange system of Appendix B beyond what the Gauss–Markov criterion
  covers, and the Karwa–Airoldi citation.
- The claim that no uniformly minimum variance LUE exists even under SUTVA. It fails in the degenerate
  case `n = 1`, where C1 and C2 leave only one LUE (by hand); for `n ≥ 2` it was not checked.
- The §5.2 claim that the naive estimator is unbiased for any permutation-invariant design needs `0`
  and `1` excluded from the support, as Theorem 6.1 part 2 says (by hand).
- §7 simulations and the simulation code.

## Upstream search

Run by the reviewer (log
`~/data/experiment-lib/logs/upstream-search/2026-12-24-sussman-airoldi-rederiv.txt`), and again for the
results added on that date (log `2026-12-24-sussman-airoldi-fixes.txt` in the same folder). Nothing found
replaces a proof here.

| Ingredient | Verdict | Evidence |
|---|---|---|
| Gauss–Markov theorem | partial | PaperLib `Statistics/LinearModel/GeneralizedLeastSquares.lean` (`aitken_blue_cov_sub_posSemidef`) and TauCeti `Statistics/Spatial/Kriging/Universal.lean` treat linear regression and kriging models, not design-based weights that vary with the assignment |
| Characterization and uniqueness of minimum variance unbiased estimators | partial | TauCeti `Statistics/Estimation/Unbiased.lean` (`isMinimumVarianceUnbiasedEstimator_iff_covariance_eq_zero`) has pointwise variance over a family of measures, not variance integrated over a prior |
| Horvitz–Thompson estimators, exposure mappings | partial | PaperLib `Statistics/SurveySampling/HorvitzThompson.lean` and Causalean `Experimentation/DesignBased/HT/` give unbiasedness and variance; no optimality |
| Existence of an unbiased linear estimator by duality | not searched | proved here from Mathlib's `LinearMap.exists_extend` (`exists_isLUE_iff`) |
| Woodbury identity (used only to check Appendix C by hand) | present | PaperLib `LinearAlgebra/Matrix/WoodburyIdentity.lean` |
| Vertex-transitive networks | partial | TauCeti `Combinatorics/SimpleGraph/Transitive.lean` is for undirected `SimpleGraph`; the paper's networks may be directed |
| Integrated variance over a prior, inverse-variance weighting | absent | terms `integrated variance`, `inverse.?variance`; the only hits outside this repo are unrelated |
| Neighborhood interference | absent | term `neighbou?rhood (interference\|treatment)`; no hits outside this repo |

## Files

- `ExperimentLib/Core/Model/LinearUnbiased.lean`: LUEs, existence by duality, `ivar`, the
  Gauss–Markov criterion.
- `ExperimentLib/Core/Model/NeighborhoodInterference.lean`: networks, treated degree, the assumptions
  as subspaces, `dirEffect`.
- In `ExperimentLib/Papers/SussmanAiroldi/`:
  - `SussmanAiroldi.lean`: §§3 and 4 (parametrizations, the link to `linB`).
  - `SussmanAiroldiLUE.lean`: §5.
  - `SussmanAiroldiMIV.lean`: exposure HT optimality, the `tauHat` and Ugander bridges.
  - `SussmanAiroldiSANIA.lean`: Theorem 6.2, Proposition 6.5, Theorem 6.1 part 2.
  - `SussmanAiroldiSANASIA.lean`: Appendix C and the counterexample.
  - `SussmanAiroldiUnique.lean`: uniqueness, the final forms of Theorems 6.1 part 1, 6.2, 6.6, and
    Proposition 6.5, and the weights printed in Theorem 6.1 part 1.
  - `SussmanAiroldiExamples.lean`: the NIA form of §4.2, Examples 5.6 and 5.7.
  - `SussmanAiroldiSnipe.lean`: SNIPE under ANAIA.
  - `Witness.lean`, `WitnessApplied.lean`: models that satisfy the hypotheses.
- `tests/test_exact_sussman_airoldi.py`.

## Review

Independent re-derivation and independent back-translation, both 2026-12-24 (reports in
`~/data/experiment-lib/logs/jrn-714/batch-9/`). The re-derivation confirmed Theorem C.1 and Theorem 6.1
part 2, found the missing `1/n` in Example 5.6, the non-uniqueness in Proposition 6.5, and the NASIA
slip, and reproduced the Example 6.3 table. The back-translation found that uniqueness, unbiasedness in
Theorem 6.6, and parts of Examples 5.6 and 5.7 and §4.2 were claimed but not proved; those are now in
Lean. The grades and sketches for the statements added or changed afterwards were written by the agent
that made the changes; a second reader then checked the grades, not the sketches ("Statement grades").

## Statement grades

The independent back-translation reviewer wrote the entries for the aliases that did not change. The
agent that changed the Lean on 2026-12-24 wrote these, from the final statements:
`sec_4_2_nia`, `sec_4_2_nia_iff`, `sec_4_2_sania`, `sec_4_2_sanasia`, `example_5_6`,
`example_5_6_exists`, `example_5_6_bernoulli`, `example_5_6_ht_printed`, `example_5_6_ht`,
`example_5_6_naive`, `example_5_6_mixture`, `example_5_7`, `example_5_7_bernoulli`,
`thm_6_1_part_1`, `thm_6_1_part_1_printed`, `thm_6_2`, `prop_6_5_miv`, `prop_6_5_not_unique`,
`thm_6_6_nia`, `thm_6_6_snia`. The entries for `lemma_B_4` and `lemma_B_5` were also written with
their Lean. A second reader then graded them from the Lean on 2026-12-24 and
disagreed on one, `sec_4_2_nia_iff`, now corrected.

```yaml
- alias: "def_3_1"
  label: "Definition 3.1"
  grade: "matched"
  back_translation: |
    Definition NIA(g, mu). g gives each unit i a finite set N_i of in-neighbors with i not in N_i (possibly asymmetric). mu_i(z) is a real potential outcome for each unit i and full assignment z in {0,1}^U.
    NIA: for all i, z, z', if z_i = z'_i and z_j = z'_j for every j in N_i, then mu_i(z) = mu_i(z').

- alias: "definition33"
  label: "Definition 3.3"
  grade: "matched"
  back_translation: |
    Definition AddMain(mu) (no network argument): for every unit i and assignment z,
    mu_i(z) = mu_i(z_i e_i) + mu_i(z with coordinate i set to 0) - mu_i(0),
    where z_i e_i gives unit i the value z_i and everyone else 0.
    Stated on mu itself. Under NIA, which the paper assumes for Definitions 3.3 to 3.6, it is the printed identity.

- alias: "definition34"
  label: "Definition 3.4"
  grade: "matched"
  back_translation: |
    Definition AddInterf(g, mu): for every i and z,
    mu_i(z) = mu_i(z_i e_i) + sum over j in N_i of [ mu_i(z_i e_i with coordinate j set to z_j) - mu_i(z_i e_i) ].
    The right side depends only on z_i and the neighbours' treatments, so the predicate implies NIA, which the paper assumes.

- alias: "definition35"
  label: "Definition 3.5"
  grade: "matched"
  back_translation: |
    Definition SymRecv(g, mu): for every i, z, and every permutation pi of the WHOLE unit set with pi(i) = i and (pi(j) in N_i iff j in N_i), mu_i(z o pi) = mu_i(z).
    pi may also permute units outside N_i; under NIA, which the paper assumes, this adds nothing.

- alias: "def_3_5_equiv"
  label: "Definition 3.5"
  grade: "matched"
  back_translation: |
    For any set U with decidable equality, network g, outcomes mu:
    [NIA(g, mu) and SymRecv(g, mu)] iff [for all i, z, z': z_i = z'_i and d_i(z) = d_i(z') imply mu_i(z) = mu_i(z')],
    where d_i(z) = number of j in N_i with z_j = 1.

- alias: "definition36"
  label: "Definition 3.6"
  grade: "matched"
  back_translation: |
    Definition SymSent(g, mu): for all units i, i', j and assignment z with j in N_i, j in N_i', and z_j = 0:
    mu_i(z with j set to 1) - mu_i(z) = mu_i'(z with j set to 1) - mu_i'(z).
    The equality is at a common z; nothing says the effect of j is the same across different z.

- alias: "eq_4_2"
  label: "Eq. (4.2)"
  grade: "matched"
  back_translation: |
    SANIA(g, mu) := NIA and AddMain and SymRecv.
    For any network g and outcomes mu: SANIA(g, mu) iff there exist alpha, beta: U → R and Gamma: U x N → R with Gamma_i(0) = 0 for all i, such that for all i, z:
    mu_i(z) = alpha_i + beta_i z_i + Gamma_i(d_i(z)).

- alias: "appA_anaia"
  label: "Appendix A, ANAIA parametrization"
  grade: "matched"
  back_translation: |
    ANAIA(g, mu) := NIA and AddMain and AddInterf.
    ANAIA(g, mu) iff there exist alpha, beta: U → R and gamma: U x U → R such that for all i, z:
    mu_i(z) = alpha_i + beta_i z_i + sum_{j in N_i} gamma_ij z_j.

- alias: "appA_anaia_linB"
  label: "Appendix A, ANAIA parametrization"
  grade: "matched"
  back_translation: |
    U finite. ANAIA(g, mu) iff there exist a: U → R and a matrix B with B_ij = 0 whenever j ≠ i and j not in N_i, such that mu_i(z) = a_i + sum_{j in U} B_ij z_j for all i, z.

- alias: "prop_4_1"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    SANASIA(g, mu) := NIA and AddMain and SymRecv and AddInterf and SymSent.
    If SANASIA(g, mu), then there exist alpha, beta, gamma: U → R with gamma_i = gamma_i' whenever i and i' are related by the equivalence closure of h (h(i,i') iff some k lies in both N_i and N_i'), and mu_i(z) = alpha_i + beta_i z_i + gamma_i d_i(z).
    One direction only.

- alias: "prop_4_1_iff"
  label: "Proposition 4.1"
  grade: "matched"
  back_translation: |
    SANASIA(g, mu) iff there exist alpha, beta, gamma: U → R with gamma_i = gamma_i' whenever N_i and N_i' intersect, and mu_i(z) = alpha_i + beta_i z_i + gamma_i d_i(z) for all i, z.

- alias: "sec_4_2_nia"
  label: "§4.2, β̄ is the mean of the βᵢ"
  grade: "matched"
  back_translation: |
    For any α, β, Γ, Δ with Δ_i(∅) = 0 for every i, and μ_i(z) = α_i + β_i z_i + Γ_i(T) + z_i Δ_i(T), where T is the set of treated in-neighbors of i: β̄(μ) = (1/n) ∑_i β_i. Γ_i(∅) = 0 is not needed.

- alias: "sec_4_2_nia_iff"
  label: "§4.2, β̄ is the mean of the βᵢ"
  grade: "side result"
  back_translation: |
    NIA(g, μ) iff there are α, β, Γ, Δ with Γ_i(∅) = Δ_i(∅) = 0 and μ_i(z) = α_i + β_i z_i + Γ_i(T) + z_i Δ_i(T), T the set of treated in-neighbors of i. With sec_4_2_nia this gives the claim for every NIA outcome.

- alias: "sec_4_2_sania"
  label: "§4.2, β̄ is the mean of the βᵢ"
  grade: "matched"
  back_translation: |
    For any α, β, Γ (no restriction on Γ(0)) and μ_i(z) = α_i + β_i z_i + Γ_i(d_i(z)): β̄(μ) = (1/n) ∑_i β_i. A submodel of the NIA case.

- alias: "sec_4_2_sanasia"
  label: "§4.2, β̄ is the mean of the βᵢ"
  grade: "matched"
  back_translation: |
    For any α, β, γ and μ_i(z) = α_i + β_i z_i + γ_i d_i(z): β̄(μ) = (1/n) ∑_i β_i. A submodel of the NIA case.

- alias: "prop_5_1"
  label: "Proposition 5.1"
  grade: "matched"
  back_translation: |
    Setting for all section 5 and 6 results: U finite with n units; (Omega, p) a finite probability space; a: Omega → {0,1}^U the assignment; weights w: Omega x U → R; linear estimator tau_w(omega; mu) = sum_i w_i(omega) mu_i(a(omega)). "w is an LUE of β̄ over class M" means E_p[tau_w(.; mu)] = β̄(mu) for every mu in M.
    Statement: for any w, w is an LUE over NIA iff for every unit i:
    C1: E[w_i z_i] = 1/n;  C2: E[w_i] = 0;
    C3: E[w_i 1{z_{N_i} = z'_{N_i}}] = 0 for every z' in {0,1}^U having some j in N_i with z'_j = 1;
    C4: E[w_i z_i 1{z_{N_i} = z'_{N_i}}] = 0 for the same z'.
    (z = a(omega).)
    Weights are functions of the design outcome omega, not necessarily of the assignment a(omega): a larger class than weights w(z) when a is not injective. Applies to every LUE statement below.

- alias: "sec_5_1_2"
  label: "§5.1.2, SANIA constraints"
  grade: "matched"
  back_translation: |
    w is an LUE of β̄ over SANIA iff for every i: E[w_i z_i] = 1/n, E[w_i] = 0, and E[w_i 1{d_i = d}] = 0 for every integer d ≥ 1.

- alias: "prop_5_2"
  label: "Proposition 5.2"
  grade: "matched"
  back_translation: |
    There exists w that is an LUE of β̄ over NIA iff for every unit i there is omega with p(omega) > 0, a_i = 1, d_i = 0, and there is omega' with p(omega') > 0, a_i = 0, d_i = 0.

- alias: "prop_5_2_stratHT"
  label: "Proposition 5.2"
  grade: "side result"
  back_translation: |
    pi_i(t,d) := Pr[z_i = t, d_i(z) = d].
    If pi_i(1,0) > 0 and pi_i(0,0) > 0 for every i, then the weights
    w_i = (1/n) [ 1{z_i=1, d_i=0}/pi_i(1,0) - 1{z_i=0, d_i=0}/pi_i(0,0) ]
    are an LUE of β̄ over NIA.

- alias: "prop_5_4"
  label: "Proposition 5.4"
  grade: "matched"
  back_translation: |
    There exists an LUE of β̄ over SANIA iff for every unit i there is a treated degree d (the same d for both arms, may vary with i) such that some positive-probability omega has a_i = 1, d_i = d and some positive-probability omega' has a_i = 0, d_i = d.

- alias: "prop_5_4_stratHT"
  label: "Proposition 5.4"
  grade: "side result"
  back_translation: |
    For any d: U → N with pi_i(1,d_i) > 0 and pi_i(0,d_i) > 0 for all i, the weights
    w_i = (1/n) [ 1{z_i=1, d_i(z)=d_i}/pi_i(1,d_i) - 1{z_i=0, d_i(z)=d_i}/pi_i(0,d_i) ]
    are an LUE of β̄ over SANIA.

- alias: "sec_5_1_3"
  label: "§5.1.3, constraint C3″"
  grade: "matched"
  back_translation: |
    w is an LUE of β̄ over SANASIA iff (E[w_i z_i] = 1/n and E[w_i] = 0 for every i) and, for every gamma: U → R constant on pairs with intersecting in-neighborhoods, sum_i gamma_i E[w_i d_i(z)] = 0.
    The paper states one constraint per connected component of h; this is equivalent by linearity.

- alias: "sec_5_1_3_exists"
  label: "§5.1.3, existence under SANASIA"
  grade: "matched"
  back_translation: |
    Omega with decidable equality. There exists an LUE of β̄ over SANASIA iff
    (i) every unit has a positive-probability omega with a_i = 1 and one with a_i = 0; and
    (ii) for every set K of units such that (i in K iff i' in K) whenever N_i and N_i' intersect, and all D0, D1: U → N such that for every i in K and every positive-probability omega, d_i(a(omega)) = D1_i if a_i = 1 and D0_i if a_i = 0: sum_{i in K} (D0_i - D1_i) = 0.
    The paper says it has no such condition; this one is new.

- alias: "example_5_6"
  label: "Example 5.6"
  grade: "matched"
  back_translation: |
    U finite and nonempty, N_i = U \ {i} (complete network). For any finite design and any k such that every positive-probability assignment has exactly k treated units, no weights are an LUE of β̄ over NIA, none over SANIA, and none over SANASIA. For k > n no design satisfies the support hypothesis.

- alias: "example_5_6_exists"
  label: "Example 5.6"
  grade: "matched"
  back_translation: |
    Complete network, U nonempty, any finite design. An LUE of β̄ over NIA exists iff each assignment e_i (only unit i treated) and the all-control assignment have positive probability.

- alias: "example_5_6_bernoulli"
  label: "Example 5.6"
  grade: "matched"
  back_translation: |
    Any network g on a finite U; units treated independently with probabilities 0 < p_i < 1. An LUE of β̄ over NIA exists, and one over SANIA exists.

- alias: "example_5_6_ht_printed"
  label: "Example 5.6"
  grade: "counterexample"
  back_translation: |
    Complete network, n ≥ 2, p(e_i) > 0 for every i and p(0) > 0. With w_i(z) = 1{z = e_i}/p(e_i) − 1{z = 0}/p(0), the estimator ∑_i w_i Y_i has expectation n β̄(μ) for every outcome function μ, and w is not an LUE of β̄ over NIA.

- alias: "example_5_6_ht"
  label: "Example 5.6"
  grade: "repair"
  back_translation: |
    Complete network, p(e_i) > 0 for every i and p(0) > 0. The weights (1/n)[1{z = e_i}/p(e_i) − 1{z = 0}/p(0)] are an LUE of β̄ over NIA.

- alias: "example_5_6_naive"
  label: "Example 5.6"
  grade: "regularity"
  back_translation: |
    Complete network, n ≥ 2, any finite design. The difference-in-means weights z_i/(∑_j z_j) − (1 − z_i)/(n − ∑_j z_j) (a zero denominator gives 0) are not an LUE of β̄ over NIA. n ≥ 2 is the added condition; with one unit there is no interference.

- alias: "example_5_6_mixture"
  label: "Example 5.6, CRD mixture"
  grade: "matched"
  back_translation: |
    Complete network, k < n, and every assignment with exactly k or exactly k + 1 treated units has positive probability (others may too). Then an LUE of β̄ over SANIA exists.

- alias: "example_5_7"
  label: "Example 5.7"
  grade: "matched"
  back_translation: |
    Four units; undirected edges 0-1, 0-2, 1-2, 2-3. For every k and every finite design whose positive-probability assignments all treat exactly k units, no weights are an LUE of β̄ over SANIA.

- alias: "example_5_7_bernoulli"
  label: "Example 5.7"
  grade: "matched"
  back_translation: |
    Any network g on a finite U; units treated independently with probabilities 0 < p_i < 1. An LUE of β̄ exists over NIA and over SANIA.

- alias: "thm_6_1_part_1"
  label: "Theorem 6.1 part 1"
  grade: "repair"
  back_translation: |
    Prior: a finite index set S, weights q_s ≥ 0, outcome functions Y_s; ivar(w) = ∑_s q_s E_p[(τ_w(Y_s) − β̄(Y_s))²]. 'Uncorrelated across units' is zero raw cross second moments: ∑_s q_s Y_si(z) Y_sj(z) = 0 for all z and i ≠ j.
    Hypotheses: 0 < Pr[z_i = 1] < 1 for every i; every Y_s satisfies SUTVA; uncorrelated across units.
    Conclusion: with π_i = Pr[z_i = 1], the weights (1/n)(z_i/π_i − (1 − z_i)/(1 − π_i)) are an LUE of β̄ over SUTVA; no LUE has smaller ivar; and any LUE whose ivar is no larger has the same weight at every positive-probability assignment and every unit with ∑_s q_s Y_si(z)² > 0.
    Differs from the printed statement by the factor 1/n.

- alias: "thm_6_1_part_1_printed"
  label: "Theorem 6.1 part 1"
  grade: "counterexample"
  back_translation: |
    n ≥ 2 and 0 < Pr[z_i = 1] < 1 for every i. With w_i(z) = z_i/π_i − (1 − z_i)/(1 − π_i), with no factor 1/n, the estimator ∑_i w_i Y_i has expectation n β̄(μ) for every SUTVA μ, and w is not an LUE of β̄ over SUTVA.

- alias: "thm_6_1_part_2"
  label: "Theorem 6.1 part 2"
  grade: "repair"
  back_translation: |
    Design D is a probability law directly on assignments z in {0,1}^U, invariant under every permutation of units, and every positive-probability z has at least one treated and one control unit. S finite, q_s ≥ 0, scalars alpha_s, beta_s.
    Difference-in-means weights: w_i = z_i / (sum_j z_j) - (1 - z_i)/(n - sum_j z_j).
    Conclusion: (1) w is an LUE of β̄ over all SUTVA outcomes (heterogeneous); (2) for the prior Y_si(z) = alpha_s + beta_s z_i (parameters identical across units), ivar(w) = 0; (3) ivar(w) ≤ ivar(w') for every LUE w' over SUTVA.
    Optimality is only for the constant-across-units-parameter prior, under which the minimum is exactly 0 (so (3) is immediate from (2)). It is not for priors uncorrelated across units.
    For n ≤ 1 no design satisfies the support hypothesis (vacuous).
    Off-support division by zero in the weights is junk 0; it does not affect expectations.

- alias: "thm_6_1_part_2_not_unique"
  label: "Theorem 6.1 part 2"
  grade: "counterexample"
  back_translation: |
    Three units, design uniform on the three assignments e_0, e_1, e_2 (exactly one treated). W1(e_k, i) = 1 if i = k else -1/2. W2(e_k, i) = W1(e_k,i) + 0 if i = k, +1 if i = k+1, -1 if i = k+2 (mod 3). For any finite S, q ≥ 0, alpha, beta with prior Y_si = alpha_s + beta_s z_i:
    W1 ≠ W2; W1 equals the difference-in-means weights; both are LUEs of β̄ over SUTVA; both have ivar 0; and both have ivar ≤ ivar(w) for every weight table w (unbiased or not).
    Refutes uniqueness on one instance, under the constant-parameter prior only.

- alias: "thm_6_2"
  label: "Theorem 6.2"
  grade: "regularity"
  back_translation: |
    Prior: a finite index set S, weights q_s ≥ 0, outcome functions Y_s; ivar(w) = ∑_s q_s E_p[(τ_w(Y_s) − β̄(Y_s))²]. 'Uncorrelated across units' is zero raw cross second moments: ∑_s q_s Y_si(z) Y_sj(z) = 0 for all z and i ≠ j.
    Draws Y_si(z) = α_si + β_si z_i + Γ_si(d_i(z)). σ_i(t,d) = ∑_s q_s (α_si + β_si t + Γ_si(d))²; π_i(t,d) = Pr[z_i = t, d_i = d]; C_id = (σ_i(1,d)/π_i(1,d) + σ_i(0,d)/π_i(0,d))^{-1} if both π are positive, else 0; C_i = ∑_d C_id.
    Hypotheses: Γ_si(0) = 0; uncorrelated across units; σ_i(t,d) > 0 for every i, t, and natural number d; every i has a d with π_i(1,d) > 0 and π_i(0,d) > 0.
    Conclusion: w_i = (C_{i,d}/C_i)(2z_i − 1)/(n π_i(z_i, d)) at d = d_i(z) is an LUE of β̄ over SANIA; no LUE has smaller ivar; and any LUE whose ivar is no larger equals w at every positive-probability assignment and every unit.
    Positivity is asked of every cell, including cells the design never visits. The last hypothesis is the Proposition 5.4 condition for an LUE to exist.

- alias: "thm_6_2_sum"
  label: "Theorem 6.2"
  grade: "side result"
  back_translation: |
    With the objects of thm_6_2 and NO hypotheses (arbitrary q, alpha, beta, Gamma, design): for every omega and i,
    w_i(omega) = sum_{d=0}^{n-1} (C_id / C_i) * h^(d)_i(omega),
    where h^(d) are the stratified HT weights (1/n)[1{z_i=1,d_i=d}/pi_i(1,d) - 1{z_i=0,d_i=d}/pi_i(0,d)].
    Holds as an identity with junk values: if C_i = 0 both sides are 0 and the coefficients do not sum to 1, so it is a 'weighted average' only when C_i > 0 (and q ≥ 0).

- alias: "prop_6_5"
  label: "Proposition 6.5"
  grade: "side result"
  back_translation: |
    g vertex-transitive: for all i, j there is a permutation sigma with (sigma(k) in N_{sigma(l)} iff k in N_l) and sigma(i) = j. Design D on assignments with D(z o sigma^{-1}) = D(z) for every automorphism sigma. n_{t,d}(z) = number of units with z_j = t and d_j(z) = d. z is balanced if some d has n_{0,d} > 0 and n_{1,d} > 0. Every positive-probability z is balanced.
    C_d(z) = (1/n_{0,d} + 1/n_{1,d})^{-1} if both counts > 0, else 0.
    Weights: w_i(z) = [C_{d_i}(z) / sum_{d=0}^{n-1} C_d(z)] * (2 z_i - 1) / n_{z_i, d_i}(z).
    Conclusion: w is an LUE of β̄ over SANIA (heterogeneous parameters).
    No design satisfies the balance hypothesis when n ≤ 1 (vacuous there).
    The hypotheses hold on the empty three-unit network with one unit treated at random (prop_6_5_not_unique).

- alias: "prop_6_5_exact"
  label: "Proposition 6.5"
  grade: "side result"
  back_translation: |
    Any network g (no transitivity, no design). For a balanced assignment z, scalars alpha, beta, and any Gamma: N → R:
    sum_i w_i(z) (alpha + beta z_i + Gamma(d_i(z))) = beta,
    with w the stratified difference-in-means weights above.

- alias: "prop_6_5_miv"
  label: "Proposition 6.5"
  grade: "repair"
  back_translation: |
    g vertex-transitive; a design on assignments invariant under every automorphism of g; every positive-probability assignment balanced (some d has both a treated and a control unit with treated degree d). Prior: S finite, q ≥ 0, Y_si(z) = α_s + β_s z_i + Γ_s(d_i(z)), parameters equal across units.
    Conclusion: the stratified difference-in-means weights are an LUE of β̄ over SANIA (heterogeneous parameters), have ivar 0, and have ivar ≤ that of every LUE. Uniqueness is not claimed.

- alias: "prop_6_5_not_unique"
  label: "Proposition 6.5"
  grade: "counterexample"
  back_translation: |
    Three units, no edges, design uniform on the three assignments with one treated unit. The network is vertex-transitive; permuting the units permutes the three assignments; each is balanced; W1 is the stratified difference-in-means weight table; W1 ≠ W2; and both are LUEs of β̄ over SANIA with ivar 0 for every finite weighting q (any sign) of outcomes α_s + β_s z_i + Γ_s(d_i(z)).
    Refutes uniqueness on one instance that meets the proposition's hypotheses.

- alias: "lemma_B_4"
  label: "Lemma B.4"
  grade: "matched"
  back_translation: |
    On a finite network in which every unit can be mapped to every other by an automorphism, for all i, j, k the number of automorphisms with σ(i) = j equals the number with σ(i) = k.

- alias: "lemma_B_5"
  label: "Lemma B.5"
  grade: "matched"
  back_translation: |
    Vertex-transitive network; design on assignments with D(z∘σ⁻¹) = D(z) for every automorphism σ, supported on {z₀∘σ⁻¹ : σ an automorphism}. For every unit i, treatment t, and d: P(z_i = t and d_i(z) = d) = n_{t,d}(z₀)/n. The balance condition of Proposition 6.5 is not needed.

- alias: "thm_6_6_nia"
  label: "Theorem 6.6"
  grade: "regularity"
  back_translation: |
    Prior: a finite index set S, weights q_s ≥ 0, outcome functions Y_s; ivar(w) = ∑_s q_s E_p[(τ_w(Y_s) − β̄(Y_s))²]. 'Uncorrelated across units' is zero raw cross second moments: ∑_s q_s Y_si(z) Y_sj(z) = 0 for all z and i ≠ j.
    Hypotheses: Pr[z_i = 1, d_i = 0] > 0 and Pr[z_i = 0, d_i = 0] > 0 for every i; every Y_s satisfies NIA; uncorrelated across units.
    Conclusion: h_i = (1/n)[1{z_i = 1, d_i = 0}/Pr − 1{z_i = 0, d_i = 0}/Pr] is an LUE of β̄ over NIA; no LUE has smaller ivar; and any LUE whose ivar is no larger has the same weight at every positive-probability assignment and every unit with ∑_s q_s Y_si(z)² > 0.

- alias: "thm_6_6_snia"
  label: "Theorem 6.6"
  grade: "regularity"
  back_translation: |
    As thm_6_6_nia, with NIA replaced throughout (draws, unbiasedness, and competing LUEs) by the class of outcomes in which μ_i(z) depends only on (z_i, d_i(z)).

- alias: "thm_C_1_ivar"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Prior built from reals sigma_alpha_i, sigma_beta_i (per unit) and sigma_gamma (no sign restriction): draw alpha = e_k (all else 0) with weight sigma_alpha_k; draw beta = e_k with weight sigma_beta_k; draw gamma identically 1 (common to all units, alpha=beta=0) with weight sigma_gamma; outcomes alpha_i + beta_i z_i + gamma_i d_i(z).
    For any design and ANY weights w:
    ivar(w) = E_p[ sum_i ( sigma_alpha_i w_i^2 + sigma_beta_i (w_i z_i - 1/n)^2 ) + sigma_gamma (sum_i w_i d_i(z))^2 ].
    This is a variance identity for one finite representation of the second moments; by itself it says nothing about the MIV weights or the printed formula.
    The interference effect is a single scalar gamma shared by all units.

- alias: "thm_C_1_wStar_lue"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Instance: the triangle-plus-tail network; four equally likely assignments (units 0..3) a1=(0,1,0,0), a2=(0,1,0,1), a3=(1,0,1,0), a4=(1,1,0,0). Weight table w* (rows a1..a4, columns units 0..3):
    (0,0,-1,-1), (-1,0,1/2,1), (1/2,-1,1,1), (1/2,1,-1/2,-1).
    Statement: w* is an LUE of β̄ over SANASIA on this network and design.

- alias: "thm_C_1_wStar_miv"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Same instance, prior with sigma_alpha_i = sigma_beta_i = sigma_gamma = 1. For every LUE w over SANASIA: ivar(w*) ≤ ivar(w).

- alias: "thm_C_1_wStar_unique"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Same instance and prior. If w is an LUE over SANASIA with ivar(w) ≤ ivar(w*), then w = w* at every assignment and unit.

- alias: "thm_C_1_not_paper_form"
  label: "Theorem C.1"
  grade: "side result"
  back_translation: |
    Same instance. Let s_i(k) = 1 + z_i(a_k) + d_i(a_k) * sum_j d_j(a_k). There are no per-unit constants A_i, B_i and single constant R with w*_i(a_k) s_i(k) = A_i + B_i z_i + R d_i(a_k) for all k, i.
    The second moment s_i agrees with sigma_i in the appendix (all variances one). The contradiction uses only unit 2 under a2 and a4.

- alias: "thm_C_1_counterexample"
  label: "Theorem C.1"
  grade: "counterexample"
  back_translation: |
    Same instance and unit prior. For any A, B: {0..3} → R and R in R: if the weights w_i(a_k) = (A_i + B_i z_i + R d_i)/s_i(k) are an LUE over SANASIA, then ivar(w*) < ivar(w).
    Conditional on unbiasedness of the form. A biased weight table of that form is not an LUE, so in neither case is the form the MIV LUE.

- alias: "thm_C_1_kkt"
  label: "Theorem C.1"
  grade: "repair"
  back_translation: |
    sigma_alpha_i, sigma_beta_i, sigma_gamma ≥ 0, the prior of thm_C_1_ivar, any network and design. Let w be an LUE over SANASIA, and lambda_alpha, lambda_beta, lambda_gamma: U → R with lambda_gamma equal on units with intersecting in-neighborhoods, such that for every positive-probability omega and every i:
    (sigma_alpha_i + sigma_beta_i z_i) w_i + sigma_gamma d_i sum_j d_j w_j = lambda_alpha_i + lambda_beta_i z_i + lambda_gamma_i d_i.
    Then ivar(w) ≤ ivar(w') for every LUE w' over SANASIA.
    Sufficient condition only: no necessity, no existence of such w or multipliers, and no closed form for the weights. The first-order condition is a hypothesis.
```

## Proof sketches

```yaml
- label: "Definition 3.1"
  sketch: |
    A definition, `NIA`: a unit's outcome is the same at two assignments that agree on its own
    treatment and on its in-neighbors. There is nothing to prove; the models built on it are linear
    subspaces (`niaSub`), which the existence results of Section 5 use.

- label: "Definition 3.3"
  sketch: |
    A definition, `AddMain`, stated on the potential outcomes rather than on the neighborhood
    function: each outcome equals the outcome with only the unit's own treatment, plus the outcome
    with the unit untreated, minus the all-control outcome. Under NIA this is the paper's display.

- label: "Definition 3.4"
  sketch: |
    A definition, `AddInterf`: holding own treatment fixed, the effect of the in-neighbors'
    treatments is the sum of the effects of treating each one alone. No proof is involved.

- label: "Definition 3.5"
  sketch: |
    `SymRecv` says that permuting the treatments of a unit's in-neighbors leaves its outcome
    unchanged, and `nia_and_symRecv_iff` shows that under NIA this is the same as depending only on
    own treatment and treated degree. For the nontrivial direction, induct on the number of
    in-neighbors at which two assignments with equal treated degree differ: a disagreement at `j`
    forces a second one at some `k` with the opposite value, and swapping `j` and `k` leaves the
    outcome unchanged while reducing the number of disagreements.

- label: "Definition 3.6"
  sketch: |
    A definition, `SymSent`: treating an untreated unit changes the outcomes of any two of its
    out-neighbors by the same amount at the same assignment. It does not require the two
    out-neighbors to have the same own treatment, which makes no difference when main effects are
    additive, as in every use here.

- label: "Eq. (4.2)"
  sketch: |
    `sania_iff`. Under SANIA, `nia_and_symRecv_iff` makes each outcome a function of own treatment
    and treated degree, so set `α` to the all-control outcome, `β` to the effect of treating the unit
    alone, and `Γ(d)` to the change at a control assignment with treated degree `d`; additivity of
    main effects then gives the form at every assignment. The converse checks the three assumptions
    directly on `saniaOut`.

- label: "Appendix A, ANAIA parametrization"
  sketch: |
    `anaia_iff` reads `α`, `β` and `γᵢⱼ` off the all-control assignment and the single-unit
    assignments, then uses additivity of main effects to separate own treatment and additivity of
    interference to sum over the in-neighbors. `anaia_iff_linB` rewrites the form as the linear model
    `linB`, with `β` on the diagonal of `B`, `γ` on the network, and zeros elsewhere.

- label: "Proposition 4.1"
  sketch: |
    `sanasia_iff` starts from the ANAIA form. Dependence on the treated degree alone, evaluated at
    two single in-neighbor assignments, shows that all in-neighbors of a unit send it the same
    spillover `γᵢ`, and symmetrically sent interference at the all-control assignment gives
    `γᵢ = γᵢ'` when `i` and `i'` share an in-neighbor; the converse is a direct check.
    `sanasia_param` extends the equality to connected components by induction on the equivalence
    closure.

- label: "§4.2, β̄ is the mean of the βᵢ"
  sketch: |
    Both the assignment treating only unit `i` and the all-control assignment give unit `i` no treated
    neighbor, so the interference terms cancel in `Yᵢ(eᵢ) − Yᵢ(0)` and only `βᵢ` remains
    (`dirEffect_niaOut`, `dirEffect_saniaOut`, `dirEffect_sanasiaOut`). `nia_iff` reads `Γᵢ` and `Δᵢ` off
    the outcome as the paper defines them, so every NIA outcome has the form.

- label: "Proposition 5.1"
  sketch: |
    `nia_isLUE_iff`. Necessity applies unbiasedness to outcomes supported on one unit: the constant,
    own treatment, a neighborhood-pattern indicator, and their product. Sufficiency writes an NIA
    outcome as its value with no treated neighbor plus one correction per nonzero neighborhood
    pattern (`nia_pattern_sum`), and the four constraints remove every term except the direct effect.

- label: "§5.1.2, SANIA constraints"
  sketch: |
    `sania_isLUE_iff`. Expand the design expectation over the SANIA form, splitting `Γᵢ(dᵢᶻ)` into a
    sum over degree indicators; necessity takes `α`, `β` or `Γ` equal to the indicator of one unit
    (and one degree), and sufficiency uses `Γᵢ(0) = 0` and the three constraints term by term.

- label: "Proposition 5.2"
  sketch: |
    `nia_exists_lue_iff`. If some unit is never, on the support, in cell `(t, 0)`, the indicator of
    that cell is an NIA outcome that vanishes on the support but has nonzero direct effect, so no
    unbiased estimator exists (`IsLUE.target_eq_zero`). Conversely the Horvitz-Thompson estimator on
    the cells `(1, 0)` and `(0, 0)` is unbiased (`nia_isLUE_stratHT_zero`), because under NIA the
    outcome on cell `(t, 0)` equals the outcome at `t eᵢ`.

- label: "Proposition 5.4"
  sketch: |
    `sania_exists_lue_iff`. If some unit has no treated degree at which it is seen both treated and
    in control, choose `αᵢ` and `Γᵢ` so that its outcome vanishes on the support while `βᵢ = 1`,
    which contradicts unbiasedness. Conversely pick such a degree for each unit and use the
    degree-stratified Horvitz-Thompson estimator, unbiased by the constraints of Section 5.1.2
    (`stratHT_isLUE`).

- label: "§5.1.3, constraint C3″"
  sketch: |
    `sanasia_isLUE_iff` expands the expectation over the form of `sanasia_iff`: varying `α` and `β`
    one unit at a time gives C1 and C2, and what is left must vanish for every `γ` constant along
    shared in-neighbors. Indicators of connected components span those `γ`, which is the paper's
    constraint.

- label: "§5.1.3, existence under SANASIA"
  sketch: |
    `sanasia_exists_lue_iff` uses the duality `exists_isLUE_iff`: an unbiased estimator exists exactly
    when every SANASIA outcome vanishing on the support has zero direct effect. Vanishing on the
    support forces `βᵢ = γᵢ(D₀ᵢ − D₁ᵢ)`, and on each level set of `γ` with `γ ≠ 0` the treated degree
    is pinned by own treatment; so the condition is that each unit is seen in both arms and that the
    pinned differences sum to zero on every such closed set.

- label: "Example 5.6"
  sketch: |
    On the complete network unit `i` has no treated neighbor only at `eᵢ` and `0`, so
    `complete_nia_exists_lue_iff` is Proposition 5.2 with the two cells named. The displayed weights are
    `n` times the degree-zero Horvitz-Thompson weights, which are unbiased (`completeHtW_isLUE`), so their
    expectation is `n β̄`; an outcome with `β̄ ≠ 0` shows they are not an LUE when `n ≥ 2`. The naive
    weights fail because the indicator of `z = eᵢ` as the outcome of unit `i` forces `p(eᵢ) > 0`, and as
    the outcome of another unit `j` forces that unit's naive weight at `eᵢ`, `−1/(n − 1)`, to be zero.
    With `k` treated a treated unit has treated degree `k − 1` and a control unit `k`, so the aggregate
    condition of `sanasia_exists_lue_iff` fails, and an LUE under NIA or SANIA would also be one under
    SANASIA. A Bernoulli trial gives every assignment positive probability.

- label: "Example 5.6, CRD mixture"
  sketch: |
    Fix a unit `i`. An assignment with `k + 1` treated units that include `i` gives it treated degree `k`,
    and so does an assignment with `k` treated units that exclude it; both exist because `k < n`. Both
    cells `(1, k)` and `(0, k)` therefore have positive probability, and `sania_exists_lue_iff` applies.

- label: "Example 5.7"
  sketch: |
    The unit adjacent to all others has treated degree equal to the number of other treated units, so with
    `k` treated in all it is `k − 1` when the unit is treated and `k` when it is not
    (`tt_tdeg_add`). No degree occurs in both arms, so the condition of `sania_exists_lue_iff` fails for
    that unit. A Bernoulli trial gives every assignment positive probability, so degree zero occurs in
    both arms for every unit (`bernoulli_exists_lue`).

- label: "Theorem 6.1 part 1"
  sketch: |
    The displayed weights are `n` times the repaired ones, so their expectation is `n β̄` for every SUTVA
    outcome, and the outcome `Yᵢ(z) = zᵢ` shows they are biased when `n ≥ 2`
    (`sutvaHtPrinted_not_isLUE`). For the repair, `ht_isMIV_sutva` treats own treatment as an exposure:
    with a prior uncorrelated across units, the estimator's cross moment with each outcome is itself a
    function of own treatment, so the Gauss-Markov criterion `ivar_le_of_kkt` gives optimality.
    Uniqueness is the midpoint argument `eq_of_isMIV_of_uncorr`: two minimizers differ by weights whose
    integrated square, `∑ p(z) ∑ᵢ (w'ᵢ − wᵢ)² Σ(z)ᵢᵢ`, is zero.

- label: "Theorem 6.1 part 2"
  sketch: |
    On the empty network the stratified difference in means is the difference in means
    (`stratNaive_empty`), so `dim_isMIV_sutva` follows from `stratNaive_isLUE` and
    `stratNaive_isMIV`: under a constant-parameter prior the estimate equals `β` at every assignment
    with both arms, and the integrated variance is zero. Uniqueness fails: with three units and one
    treated uniformly at random, a second weight table that also sums to zero and gives the treated
    unit weight 1 is unbiased with zero variance (`miv_not_unique`).

- label: "Theorem 6.2"
  sketch: |
    `sania_isMIV` checks C1, C2, and C3′ for the weights by writing them as a mixture of
    degree-stratified Horvitz-Thompson weights with coefficients `C_{i,d}/∑C` (`mivSania_eq_sum`).
    For optimality it exhibits a SANIA outcome equal, on the support, to each unit's weight times its
    cell second moment, using `C_{i,d}(σ₁/π₁ + σ₀/π₀) = 1`, and applies `ivar_le_of_kkt`. The paper
    instead solves the Lagrange equations. Uniqueness is `eq_of_isMIV_of_uncorr`: the midpoint of two
    minimizers is an LUE, so the parallelogram identity makes the integrated square of their difference
    zero, and every cell second moment is positive.

- label: "Proposition 6.5"
  sketch: |
    Unbiasedness (`stratNaive_isLUE`): vertex transitivity and design invariance give every unit the
    same moments (`E_unit_eq`, by reindexing assignments with an automorphism), and summing over units
    on a balanced assignment gives the `C_d`-weighted contrast of cell values (`sum_stratNaive_mul`),
    from which C1, C2, and C3′ follow. Under equal parameters that identity returns `β` exactly
    (`stratNaive_exact`), so the integrated variance is zero and no LUE does better. The paper instead
    counts orbits and verifies the KKT equations. The step from KKT to "the" MIV LUE fails because the
    second-moment matrix is singular: on three units with no edges and one treated at random, a second
    weight table is also an LUE with zero variance (`stratNaive_not_unique`).

- label: "Lemma B.4"
  sketch: |
    Take an automorphism `ρ` with `ρ(j) = k`. Composing with `ρ` maps the automorphisms that send `i` to
    `j` one-to-one onto those that send `i` to `k`, with inverse composition with `ρ⁻¹`. The paper
    proves the two inequalities separately.

- label: "Lemma B.5"
  sketch: |
    By transitivity and design invariance, the cell probability is the same for every unit
    (`E_unit_eq`). Summed over units it is the expected cell count, which is `n_{t,d}(z₀)` on the whole
    orbit because automorphisms preserve cell counts (`cellCount_aut`). Divide by `n`. The paper instead
    samples a uniform automorphism and counts with Lemma B.4.

- label: "Theorem 6.6"
  sketch: |
    Under NIA the outcome depends on the treated set of in-neighbors and own treatment, and the two
    reference exposures are exactly the cells `(1, 0)` and `(0, 0)` (`expoHT_eq_stratHT_zero`). So
    `nia_isMIV` and `snia_isMIV` are the general exposure result `expoHT_isMIV`, proved by
    `ivar_le_of_kkt`; unbiasedness of the weights is `nia_isLUE_stratHT_zero`, and uniqueness is the
    midpoint argument `eq_of_isMIV_of_uncorr`.

- label: "Theorem C.1"
  sketch: |
    The common `γ` makes the second moments diagonal plus `σ_γ dd^T`, so the interference term of the
    integrated error is `σ_γ(∑ᵢ wᵢdᵢᶻ)²` (`sanasiaPrior_ivar`), not the diagonal expression the
    appendix minimizes; the printed `Q` also has a sign error. On the triangle plus tail with four
    assignments, an exact table `wStar` satisfies the Lagrange condition and is the unique minimizer
    (`tt_wStar_isMIV`, `tt_wStar_unique`), and it is not of the theorem's per-unit form, so no
    unbiased estimator of that form attains the minimum (`tt_paper_form_not_MIV`). The repair is the
    sufficient condition `sanasia_isMIV_of_kkt`, solved jointly across units at each assignment.
```
