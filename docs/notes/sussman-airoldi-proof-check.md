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
- **Lean (M20):** paper-independent `lean/ClusterSel/LinearUnbiased.lean` (linear unbiased
  estimators, integrated MSE, a Gauss–Markov criterion) and `NeighborhoodInterference.lean`
  (NIA and the structural assumptions as subspaces); paper-specific `SussmanAiroldi.lean` (§§3–4),
  `SussmanAiroldiLUE.lean` (§5), `SussmanAiroldiMIV.lean` (exposure models, Theorems 6.1 part 1
  and 6.6), `SussmanAiroldiSANIA.lean` (Theorem 6.2, Proposition 6.5),
  `SussmanAiroldiSANASIA.lean` (Appendix C), `SussmanAiroldiSnipe.lean` (SNIPE). They build on
  `Estimator.lean`, `BiasReduction.lean` (M12), `Snipe.lean` (M8) and M15's exposure layer. All
  sorry-free; standard axioms only.
- **Numerical checks:** `tests/test_exact_sussman_airoldi.py` (17 tests, all passing). A model
  class is a basis of outcome functions; an estimator is unbiased iff it reproduces the target on
  each basis function; the MIV LUE is the exact solution of the §6 Lagrange system. Everything is
  in `fractions.Fraction`, on networks of 3–5 units with every assignment enumerated.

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
  rank-one terms, so nothing is lost. Means need not be zero (the paper's reduction to mean-zero
  priors is not needed). "Uncorrelated across units" is the hypothesis
  `∑ₛ qₛ Yₛᵢ(z) Yₛⱼ(z) = 0` for `i ≠ j`.
- *Optimality* is proved through one Gauss–Markov criterion (`ivar_le_of_kkt`, exact gap
  `ivar_eq_add`): if `w` is an LUE and its prior-weighted cross moment is, on the support, an
  outcome function in the model, `w` has the smallest `ivar` among all LUEs. This is the paper's
  KKT condition, stated so that no matrix inverse or nonsingularity is needed.

## Summary

  | Claim                                                                    | Kind                     | Verdict                                                                                                                                                                                                             |
  | ------------------------------------------------------------------------ | ------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Def. 3.5 "equivalently": depends only on `dᵢᶻ`                           | definition               | **True** under NIA (`nia_and_symRecv_iff`)                                                                                                                                                                          |
  | Eq. (4.2), SANIA parametrization                                         | parametrization          | **True**, as an iff (`sania_iff`)                                                                                                                                                                                   |
  | Appendix A, ANAIA parametrization                                        | parametrization          | **True** (`anaia_iff`); it is M12's `linB` with `B` on the network and the diagonal (`anaia_iff_linB`)                                                                                                              |
  | Proposition 4.1 (SANASIA: `γ` constant on components of `h`)             | parametrization          | **True**, sharpened to an iff along `h`-edges (`sanasia_iff`, `sanasia_param`)                                                                                                                                      |
  | §4.2: `β̄` is the mean of the `βᵢ`                                        | identity                 | **True** (`dirEffect_saniaOut`, `dirEffect_sanasiaOut`)                                                                                                                                                             |
  | Proposition 5.1 (NIA constraints C1–C4)                                  | characterization         | **True** (`nia_isLUE_iff`)                                                                                                                                                                                          |
  | §5.1.2 SANIA constraints C1, C2, C3′                                     | characterization         | **True** (`sania_isLUE_iff`)                                                                                                                                                                                        |
  | Proposition 5.2 (existence under NIA)                                    | characterization         | **True** (`nia_exists_lue_iff`, `nia_isLUE_stratHT_zero`); the proof's second weight has a typo                                                                                                                     |
  | Proposition 5.4 (existence under SANIA)                                  | characterization         | **True** (`sania_exists_lue_iff`, `stratHT_isLUE`)                                                                                                                                                                  |
  | §5.1.3 SANASIA constraint C3″                                            | characterization         | **True** (`sanasia_isLUE_iff`)                                                                                                                                                                                      |
  | §5.1.3: no concise iff for existence under SANASIA                       | open question            | **Answered** (`sanasia_exists_lue_iff`, new)                                                                                                                                                                        |
  | Example 5.6 (complete graph): CRD has no LUE, even under SANASIA         | impossibility            | **True** (`complete_no_lue_sanasia`); the CRD(k)+CRD(k+1) mixture: Python only                                                                                                                                      |
  | Example 5.7 (triangle plus tail): no LUE for CRD under SANIA             | impossibility            | **True** (`tt_no_lue_sania`, any design supported on two-treated assignments); under SANASIA an LUE **does** exist (Python)                                                                                         |
  | Theorem 6.1 part 1 (HT is the MIV LUE, SUTVA, uncorrelated prior)        | optimality               | **True**; the display omits `1/n` (`ht_isMIV_sutva`)                                                                                                                                                                |
  | Theorem 6.1 part 2 (difference in means is the MIV LUE, constant prior)  | optimality               | **True, but "the" is wrong** (`dim_isMIV_sutva`); not unique (`miv_not_unique`)                                                                                                                                     |
  | Theorem 6.2 (MIV LUE under SANIA, uncorrelated prior)                    | optimality + closed form | **True** (`sania_isMIV`, `mivSania_eq_sum`)                                                                                                                                                                         |
  | Example 6.3 (triangle plus tail, MIV weights table)                      | example                  | **Not checked**; its graph description contradicts Example 5.7                                                                                                                                                      |
  | Proposition 6.5 (stratified naive estimator, vertex-transitive)          | optimality               | **True**, and stronger: unbiased under heterogeneous SANIA (`stratNaive_isLUE`, `stratNaive_exact`, `stratNaive_isMIV`)                                                                                             |
  | Theorem 6.6 (NIA/SNIA: HT on `dᵢᶻ = 0` is the MIV LUE)                   | optimality               | **True** (`nia_isMIV`, `snia_isMIV`)                                                                                                                                                                                |
  | **Theorem C.1** (MIV LUE under SANASIA)                                  | optimality + closed form | **False.** The integrated variance is wrong, `Q` has a sign error, and the corrected closed form is still not the MIV LUE (`sanasiaPrior_ivar`, `tt_paper_form_not_MIV`; Python). Corrected: `sanasia_isMIV_of_kkt` |
  | *New:* exposure HT is the MIV LUE for every uncorrelated prior           | optimality               | `expoHT_isMIV`, `expo_exists_lue_iff`                                                                                                                                                                               |
  | *New:* `tauHat`, Ugander's estimator, SNIPE are MIV LUEs in their models | optimality               | `tauHat_isMIV`, `htExp_fullExp_isMIV`, `snipe_isLUE`, `snipe_isMIV` (§7 below)                                                                                                                                      |

## 1. §§3–4: assumptions and parametrizations — all true

- **Definition 3.5's "equivalently."** Symmetrically received interference is stated with
  permutations of the neighbors' treatments; the paper then says it is equivalent to depending
  only on the treated degree. Under NIA this is right (`nia_and_symRecv_iff`): if two assignments
  with the same own treatment and treated degree disagree on the neighborhood, some treated/control
  pair of disagreeing neighbors can be swapped, which reduces the disagreement (strong induction). Without NIA the permutation form says nothing about non-neighbors, so the
  hypothesis is needed; the paper states all of §3.3 under NIA.
- **SANIA (eq. (4.2))** `Yᵢ(z) = αᵢ + βᵢzᵢ + Γᵢ(dᵢᶻ)`, `Γᵢ(0) = 0`: iff (`sania_iff`). The
  paper's §5.1.2 restates it as `αᵢ + βᵢ + Γᵢ(dᵢᶻ)`, a typo for `βᵢzᵢ`.
- **ANAIA (Appendix A)** `Yᵢ(z) = αᵢ + βᵢzᵢ + ∑_{j∈Nᵢ} γᵢⱼzⱼ`: iff (`anaia_iff`). This is
  exactly M12's linear model `linB a B` with `Bᵢⱼ = 0` off the diagonal and the network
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
- **§4.2.** Under SANIA and SANASIA, `β̄ = (1/n)∑ᵢ(Yᵢ(eᵢ) − Yᵢ(0))` is the mean of the `βᵢ`, since
  both `eᵢ` and `0` give unit `i` treated degree zero (`dirEffect_saniaOut`,
  `dirEffect_sanasiaOut`).

Not formalized: the parameter counts, the remark that an undirected connected `g` has one
`h`-component unless bipartite (two), and the other eight Appendix A parametrizations.

## 2. §5: when linear unbiased estimators exist — true, and the open SANASIA case answered

**General principle (`LinearUnbiased.lean`).** For a model that is a linear subspace and a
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
  networks, on 120 random supports plus every CRD support each (`test_existence_props_5_2_5_3_and_sanasia`). The
  paper's remarks that (i) alone is necessary but insufficient, and that Proposition 5.4's
  condition is sufficient, both follow.
- **Remark 5.3** (designs from a proper coloring plus `0` satisfy Proposition 5.2): correct by
  inspection, not formalized.

**Example 5.6 (complete graph).** With `k` treated, a treated unit has `k − 1` treated neighbors
and a control unit `k`, so no CRD admits an LUE under SANIA, and, as the paper says without
proof, none under SANASIA either (`complete_no_lue_sanasia`, any design supported on assignments
with `k` treated). The mixture of CRD(`k`) and CRD(`k + 1`) admits an LUE under SANIA for every
`k < n` (Python, `n = 3, 4`, `test_section_5_2_examples`). The NIA condition `p(eᵢ), p(0) > 0` is
Proposition 5.2 on the complete graph (not stated separately in Lean). "The naive estimator will
never be unbiased" was not checked.

**Example 5.7 (triangle plus tail).** Units `0, 1, 2` form a triangle and `3` hangs off `2`
(0-indexed). Unit 2 is adjacent to everyone, so with two treated its treated degree is `1` when
treated and `2` in control, and no design supported on two-treated assignments has an LUE under
SANIA (`tt_no_lue_sania`; Python `test_example_5_7_triangle_plus_tail` checks every such support).
An ad hoc run of the Python helpers confirms the same for CRD(`k`), `k = 0, …, 4`. **Under SANASIA an LUE exists** for CRD(2) (same test; ad hoc, also `k = 1, 3`):
the single `h`-component lets the `γ` constraint be met in aggregate. So Proposition 5.4's
condition is sufficient but not necessary under SANASIA. The paper's commented-out source has
the same remark.

## 3. Theorem 6.1: right, except that "the" MIV LUE is not unique

- **Part 1** (HT is the MIV LUE under SUTVA for priors uncorrelated across units): true for **every** such prior (`ht_isMIV_sutva`). The displayed
  weights `(2zᵢ − 1)/Pr[zᵢ]` omit the `1/n` that eq. (5.2) and Theorem 6.2 carry; with `1/n` they
  are `sutvaHtW`. Python: `test_exposure_ht_is_miv_nia_snia_sutva`.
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

## 4. Theorem 6.2 and Theorem 6.6: true

**Theorem 6.2** (`sania_isMIV`). For a prior on SANIA outcomes uncorrelated across units, with
positive cell second moments `σᵢ(t, d)`, and an LUE existing (Proposition 5.4), the weights

```
wᵢ(z) = (C_{i,dᵢᶻ} / ∑_d C_{i,d}) · (2zᵢ − 1) / (n Pr[zᵢ = zᵢ, dᵢ = dᵢᶻ]),
C_{i,d} = (σᵢ(0,d)/Pr[0,d] + σᵢ(1,d)/Pr[1,d])⁻¹   (0 if either cell is empty),
```

are an LUE with the smallest integrated variance. They are the inverse-variance-weighted average
of degree-stratified HT estimators, as the paper says (`mivSania_eq_sum`). Python solves the full
Lagrange system and recovers this formula exactly on the triangle plus tail under Bernoulli(1/2),
Bernoulli(1/3) and three random designs (`test_theorem_6_2_sania_uncorrelated`). The Appendix B
derivation was read but not checked line by line; the result is verified independently.

**Theorem 6.6** (§6.3, NIA or SNIA, uncorrelated prior): the HT estimator on the cells
`dᵢᶻ = 0` is the MIV LUE (`nia_isMIV`, `snia_isMIV`). Both are instances of a general fact
(new): **under any exposure model, the exposure HT estimator is the MIV LUE for every prior
uncorrelated across units, whatever the variances** (`expoHT_isMIV`; existence
`expo_exists_lue_iff`). The HT weight puts mass only on the two reference exposures, so its cross
moment is constant on each exposure cell and the Gauss–Markov condition holds with no variance
information. Python: `test_exposure_ht_is_miv_nia_snia_sutva` (NIA and SNIA bases, random cell
variances, three networks). The §6.3 text writes the NIA outcome as
`αᵢ + βᵢzᵢ + Γᵢ(dᵢᶻ) = Δᵢ(dᵢᶻ)zᵢ`; it means `+`, and NIA's `Γᵢ`, `Δᵢ` take `z_{Nᵢ}`, not `dᵢᶻ`.

## 5. Proposition 6.5: true, with unbiasedness under heterogeneous effects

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
  (`stratNaive_isMIV`). The paper's KKT verification is correct but unnecessary.

Python: unbiased on every SANIA basis function and exact under random constant parameters on the
5-cycle, 4-cycle and empty 3-network (`test_proposition_6_3_stratified_naive`). As with Theorem
6.1 part 2, zero variance makes the optimality trivial and the minimizer not unique. The paper
says it could not show the conditions are necessary; neither does this check.

**Example 6.3** (the MIV weights table for the triangle plus tail under a constant prior) was not
checked. Its text says the fourth node is "adjacent to the first node in the triangle", while
Example 5.7 and its figure attach it to the third; the table's labeling depends on which. The
prior `Γᵢ(d) ~ N(0, d)` leaves the covariance across `d` unspecified, and with a singular `Σ(z)`
the minimizer need not be unique, so the table cannot be reproduced without guessing.

## 6. Theorem C.1 (SANASIA): false — the triangle-plus-tail counterexample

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

A minor point: the derivative `∂L/∂wᵢ(z)` carries a stray factor 2 that the next line drops; and
the statement's "`γ` is indepo" is a typo.

## 7. What this means for the project: which estimator to prefer given `B`

M12's linear model `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼzⱼ` with `B` supported on the network and the diagonal is
exactly ANAIA (`anaia_iff_linB`). The results above sort the project's estimators by how much of
`B` one is willing to assume.

1. **`B` has no cut mass for the chosen clustering** (all spillovers within clusters). `tauHat`
   is unbiased for the GATE and is the MIV LUE for **every** prior uncorrelated across units, with
   no variance information (`tauHat_isMIV`, via `linB_expoSpec_cluster` and `expoHT_isMIV`;
   Python `test_tauhat_is_miv_under_within_cluster_interference`). This is the best case and the
   one cluster selection aims for. With cut mass, `tauHat` is biased by M12's `bias_linB`.
2. **`B` is supported on the graph but crosses clusters** (ANAIA). SNIPE is an LUE of the GATE
   under Bernoulli cluster randomization (`snipe_isLUE`); M8's bias `(φ₁ − φ₀)(2p − 1)b_n` comes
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
   treated and fully in control with positive probability (`expo_exists_lue_iff`), which is M15's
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
| Theorem 6.1 part 1 | asStated | nit | The displayed weights omit the factor `1/n`. |
| Proposition 5.2 | asStated | nit | Typo in the proof's second weight (`p(z)⁻¹` for `p(z')⁻¹`). |
| Appendix A, ANAIA parametrization | asStated | nit | `g_ij` written for `g_ji`; harmless for undirected graphs. |
| §5.1.2 SANIA constraints | asStated | nit | The restated parametrization has `βᵢ` for `βᵢzᵢ`. |
| Theorem 6.6 | asStated | nit | Notational slip in the §6.3 NIA outcome (`Γᵢ`, `Δᵢ` take `z_{Nᵢ}`, not `dᵢᶻ`). |
| Proposition 4.1, Proposition 6.5, §5.1.3 existence under SANASIA | asStated | remark | Not errors: Proposition 4.1 sharpened to an iff; Proposition 6.5 holds under heterogeneous SANIA; the existence condition the paper says it lacks. |

## Not formalized or not checked

- Remark 5.3, the Appendix A parametrizations other than
  SANIA, ANAIA and SANASIA, the parameter counts, and the bipartite remark after
  Proposition 4.1.
- Example 5.6's mixture-of-CRDs claim and Example 5.7 under SANASIA: Python only. "The naive estimator is never
  unbiased on the complete graph", and the Karwa–Airoldi citation: not checked.
- Example 6.3's weight table; the general (correlated-prior) Lagrange system of Appendix B beyond
  what the Gauss–Markov criterion covers; the claim that no uniformly minimum variance LUE exists
  even under SUTVA.
- §7 simulations and the simulation code.

## Files

- `lean/ClusterSel/LinearUnbiased.lean`: LUEs, existence by duality, `ivar`, the Gauss–Markov
  criterion.
- `lean/ClusterSel/NeighborhoodInterference.lean`: networks, treated degree, the assumptions as
  subspaces, `dirEffect`.
- `lean/ClusterSel/SussmanAiroldi.lean`: §3 and §4 (parametrizations, M12 bridge).
- `lean/ClusterSel/SussmanAiroldiLUE.lean`: §5.
- `lean/ClusterSel/SussmanAiroldiMIV.lean`: exposure HT optimality, Theorem 6.1 part 1, Theorem
  6.6, `tauHat` and Ugander bridges.
- `lean/ClusterSel/SussmanAiroldiSANIA.lean`: Theorem 6.2, Proposition 6.5.
- `lean/ClusterSel/SussmanAiroldiSANASIA.lean`: Appendix C and the counterexample.
- `lean/ClusterSel/SussmanAiroldiSnipe.lean`: SNIPE under ANAIA.
- `tests/test_exact_sussman_airoldi.py`.
