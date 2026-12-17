# Handoff: Aronow & Samii (arXiv:1305.6156) formalization, plus Ugander leftovers

> **Status 2026-12-17: historical.** Everything this note plans is done. Aronow & Samii is
> formalized in `ExperimentLib/Papers/AronowSamii/`, with the re-derivation review; see
> `aronow-samii-proof-check.md`. What it leaves out is tagged `paper_not_formalized` in its
> `Paper.lean`: Proposition 6.2 (Wald intervals; the concentration of `V̂` is missing), the
> remaining §7 asymptotics, and §§9–10.

**Date:** 2026-09-30
**From:** the ugander-lean prover agent.
**Status in brief:** Aronow & Samii work has **not started**; no A&S Lean file exists yet. The
Ugander et al. (arXiv:1305.6979) formalization is **complete**: sorry-free, building, and
documented. It is milestone M15; Aronow & Samii is M16.

## Files created or changed

  | File                                   | State                                                                                         |
  | -------------------------------------- | --------------------------------------------------------------------------------------------- |
  | `lean/ClusterSel/Exposure.lean`        | New. Generic, paper-independent. Sorry-free.                                                  |
  | `lean/ClusterSel/ExposureCluster.lean` | New. Generic, for cluster randomization. Sorry-free.                                          |
  | `lean/ClusterSel/GraphBall.lean`       | New. Hop balls and restricted growth. Sorry-free.                                             |
  | `lean/ClusterSel/Ugander.lean`         | New. Ugander et al. §3 and Prop 4.3. Sorry-free. Imports `CrossCluster` only for `pairGraph`. |
  | `lean/ClusterSel/UganderGrowth.lean`   | New. Ugander et al. §4 (3-nets, Props 4.2 and 4.4). Sorry-free.                               |
  | `lean/ClusterSel.lean`                 | Imports the five files above (and `CrossCluster`, M14, from another agent).                   |
  | `lean/README.md`                       | New M15 row for Ugander. No M16 row yet; reserved for A&S.                                    |
  | `docs/notes/ugander-proof-check.md`    | Complete proof-check note. Points to arXiv:1305.6979 and notes that 1305.6156 is A&S.         |
  | `tests/test_exact_ugander.py`          | 72 exact-enumeration tests (58 by the author, 14 added in review); all pass.                  |

**Build and axioms** (as reported by the author; not re-run in review). The last `lake build` completed (8767 jobs) with no warnings in these
files. `#print axioms` on 38 main theorems gives only `[propext, Classical.choice, Quot.sound]`.
The script is in the scratchpad (`lt/Ax.lean`); recreate it if needed.

## Done: the generic layer A&S should build on (`Exposure.lean`)

**Setting.** Exposure conditions are events `σ : U → (U → Bool) → Prop` on unit-level
assignments. The design is any `FiniteDesign Ω`, with `a : Ω → U → Bool` giving the unit
assignment.

**Definitions:** `expProb` (`πᵢ`), `jointProb` (`π_ij`), `expInd`, `htExp` (the HT contrast of
two conditions), `htUnit`, `hatY` (the HT mean for one condition), `infl`
(`π_ij/(πᵢπⱼ) − 1`), and `ExposureSpec` (proper specification: the outcome is constant on each
condition).

**Theorems:**

- `E_htExp`: under proper specification with `πᵢ ≠ 0`, `E τ̂ = gate μ`.
- `var_htExp`: the exact variance as a sum over all ordered pairs `i, j` of four `infl` terms. No
  disjointness is needed.
- `var_htExp_decomp`: `Var τ̂ = Var Ŷ¹ + Var Ŷ⁰ − 2 Cov`.
- `var_hatY`: `Var Ŷˣ = (1/n²)[∑(1−π)/π y² + ∑_{i≠j}(π_ij − πᵢπⱼ)/(πᵢπⱼ) yᵢyⱼ]`.
- `cov_hatY`: the covariance formula, assuming the two conditions are disjoint.
- `var_htExp_le`: a generic upper bound from lower bounds on `π` and on pairwise inflation,
  given dependency sets.
- `var_htExp_ge`: a lower bound under positive association.
- `htExp_congr`: the estimator depends on the conditions only through their events.

`ExposureCluster.lean` adds the cluster-design specifics listed in `ugander-proof-check.md`.
Its `cov_htUnit_eq_zero` shows disjoint cluster sets give zero covariance.

## Important: Causalean already formalizes much of A&S

`.lake/packages/Causalean/Causalean/Experimentation/DesignBased/`:

- **`Exposure.lean`:** A&S's exposure mapping `f : Ω → Θ → Δ`, `expo`, `expoInd`, `prop`
  (`π_i(d)`), `propPairSame`, `propPairCross`, `Cov_expoInd_same`/`cross`,
  `propPairCross_self_of_ne`, `sum_prop_eq_one`. The docstrings cite A&S (2017).
- **`PotentialOutcome.lean`:** `ProperlySpecified`, `Yobs`.
- **`HT/Estimator.lean`:** `htTotal`, `htMean`, `htEffect`, `muTrue`, `tauTrue`.
- **`HT/Unbiased.lean`:** `E_htTotal` ("Lemma 4.1 (expectation)"), `E_htMean`, `E_htEffect`
  ("Proposition 4.4 (expectation)").
- **`HT/Variance.lean`:** `Var_htTotal_cov`, `Var_htTotal` ("Lemma 4.1 (variance)"),
  `Cov_htTotal_cov`, `Cov_htTotal` ("Proposition 4.4 (covariance)", with the diagonal
  `−∑ y y'` term).
- **`Variance/Conservative.lean`:** only `IsConservativeVarEst` (`Var X ≤ E V̂`) plus Chebyshev
  helpers. **The A&S variance estimator with the Young's-inequality correction is not there.**

**So:**

- Items (a) and (b) of the brief are largely done in Causalean, using a partition exposure
  mapping `f` into a finite `Δ`.
- The A&S milestone should *cite and wrap* those results with paper-numbered theorems, not
  duplicate them.
- It should prove the bridge: ClusterSel's event-based `htExp`/`hatY` equals Causalean's
  `htEffect`/`htMean` for a 3-valued exposure type (for example `Option Bool`: `some true = σ¹`,
  `some false = σ⁰`, `none` = neither), when `σ¹ᵢ ∩ σ⁰ᵢ = ∅`.
- The substantive new work is items (c), (d) and (f).

## What is known about the paper

**Only the abstract has been read.** It covers the framework (design, exposure mapping,
estimands), IPW estimators, conservative variance estimators "that account for the complex
clustering", consistency and asymptotic normality under local dependence, covariance adjustment,
ratio (Hájek) estimation, a naturalistic simulation, and a field experiment.

**Section list** (from `mcp__arxiv__list_paper_latex_sections`, main file
`interference-aoas-r2-corrected-2018-06-20.tex`):

- §3 "Treatment Assignment and Exposure Mappings"
- §4 "Average Potential Outcomes and Causal Effects"
- §5 "Variance Estimators"
- §6 "Asymptotics and Intervals" (6.1 Consistency, 6.2 Confidence Intervals)
- §7 "Refinements" (7.1 Covariance Adjustment, 7.2 Hájek Ratio Estimation Via Weighted Least
  Squares)
- §8 "Misspecification"
- §§9–10 simulation and application
- §12 Proofs:
  - `prop:sim-converge`, `lemma:ht`, `prop:bias-bound`, `prop:ht`;
  - "Key results for Propositions `lem:varbias`, `a2`, `ncov`, `prop:no-bias-cov`";
  - `prop:tau-consistent`, `prop:tau-interval`, `prop:misspec`.
- §13 "Simulation study exposure probabilities"

**No statement has been checked yet**, so no errors are known. Causalean's labels ("Lemma 4.1",
"Proposition 4.4") suggest `lemma:ht` is Lemma 4.1 and `prop:ht` is Prop 4.4; verify this against
the LaTeX.

**Definitions that differ from the paper:**

- ClusterSel's `htExp` normalizes by `1/n` and contrasts two conditions given as events.
- A&S work with totals `ȳ(d_k)` (Causalean's `htTotal`).
- Event conditions need not partition the assignment space; A&S's exposure mapping does.

## Ugander leftovers

There are none: every item in `ugander-proof-check.md` is proved, or listed there as not
formalized with a reason. The unformalized items are the §4.1 cycle computations (checked in
Python), component exposure, Monte Carlo core-exposure probabilities, the greedy algorithm
itself, and Figure 2(c).

**Errors found in Ugander et al.:**

- Prop 3.1's base case is wrong (Lean counterexample).
- The §4.1 cycle variances are half the true values.
- One claim in the proof of Prop 3.3 is false (Lean counterexample).
- Prop 4.3's statement and proof use different constants (both valid; a sharper bound is proved).
- Prop 4.4 uses a loose exponent (the stated constant is proved; a sharper one too).

## Next steps, in priority order

1. **Read the A&S LaTeX.** Fetch it with `mcp__arxiv__get_paper_latex` (1305.6156; the full text
   is ~75k characters, so save it to the scratchpad and read it in chunks). Record exact
   Lemma/Proposition numbers and statements, especially §5's variance estimators and the bound
   used when `π_ij = 0`.
2. **Create `AronowSamii.lean`** importing `ClusterSel.Exposure` and Causalean's `HT/*`:
   - restate Lemma 4.1 and Prop 4.4 (unbiasedness, variance, covariance) with paper numbering,
     proved by delegating to `E_htTotal`, `Var_htTotal`, `Cov_htTotal`;
   - prove the bridge between `htExp` and `htEffect` described above.
3. **Conservative variance estimator (§5).** This is the main new result.
   - Define `V̂[ŷ_T(d_k)]`: HT-weighted squares, plus a pairwise term over `π_ij > 0`, plus the
     Young's-inequality correction `(y_i²/(2π_i) + y_j²/(2π_j))` terms for `π_ij = 0`.
   - Prove `E V̂ ≥ Var` exactly in finite samples, via `2ab ≤ a² + b²` on the unidentified terms.
   - Do the same for the covariance estimator and for the contrast
     `V̂(τ̂) = V̂₁ + V̂₀ − 2Ĉov` with its bound (A&S use `−2Ĉov ≤` a Young's bound).
   - Check against the paper whether its expectation identity is exact or only an inequality.
   - Mirror each result in `tests/test_exact_aronow_samii.py`.
4. **Hájek estimator (§7.2):** definition; the finite-sample fact that it is exact when outcomes
   are constant, and invariance to location shifts; no unbiasedness claim.
5. **Special cases:**
   - `expHat` (Leung) is `htExp` with `σ¹ᵢ = {all clusters in Γᵢ treated}`: needs a lemma
     `T1 (Γ i) z = expInd …`.
   - `tauHat` is `htExp` with `σ¹ᵢ = {zᵢ = 1}`, via `expHat_singleton`.
6. **Asymptotics (§6):** attempt only if they follow from `LeungCLT` or
   `Core/Probability/GrowingDegreeCLT.lean` under a dependency graph of bounded degree; otherwise record them
   as left out.
7. **Paperwork:** README M16 row, `docs/notes/aronow-samii-proof-check.md`, and a final
   `lake build` plus `#print axioms`.

**Environment note.** Memory on this machine is tight when other sessions run Ray/python jobs.
Lean then pages for many minutes (about 1 s of CPU per minute). Check `top -l 1 | grep PhysMem`
before long builds, and build single modules (`lake build ClusterSel.X`) while iterating.
