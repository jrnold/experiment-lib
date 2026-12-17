# Handoff: M13 (Leung 2022), Theorem SA and the Theorem 3/4 vacuity fix

> **Status 2026-12-17: historical.** The review, commit, and Theorem SA(a) under α-mixing are done
> (JRN-628; `ExperimentLib/Papers/Leung2022/`, `leung-proof-check.md` finding 7). Still open:
> Theorem SA(b) under mixing (proved under finite-range dependence only) and near-epoch
> dependence, both tagged `paper_not_formalized`. The step 9 review is JRN-746.

**Date:** 2026-10-01. Nothing is committed. Details are in `leung-proof-check.md`
(findings 5 and 6).

## What is proved

All of it is sorry-free, with axioms `[propext, Classical.choice, Quot.sound]`.

### Theorem SA (`lean/ClusterSel/LeungSuperpop.lean`)

The claim is `Rₙ = o_p(1)`. `Rₙ` is Theorem 4's `biasR`, evaluated at randomly drawn
potential outcomes.

**`leung_theoremSA_mixing` (Leung's setting).** It assumes:

- α-mixing of the pairs `(Z̃ᵢ, Z̃ⱼ)` and `(Z̃ₖ, Z̃ₗ)`, with coefficient
  `≤ α̃(min cross distance)`;
- `α̃ ≥ 0`, nonincreasing, and `∑ (s+1) α̃(s) < ∞`;
- a common mean (SA.2(a));
- `ρ₀`-separated units;
- `mₙ/n → 0`;
- bounded outcomes with `Y > 0`, `|Γᵢ| ≤ 4`, and rows of `A` summing to at most
  `c n/m`, as in `leung_theorem4`.

**Compared with the paper:**

- SA.1 implies these hypotheses.
- SA.2(b) and `mₙ → ∞` are not needed.
- Near-epoch dependence is not covered.

**Other results in the file:**

- **Finite sample:** `leung_theoremSA_mixing_fixed`,
  `E[Rₙ²] ≤ (2W₄Y)⁴(256c²Λ/n + 256((m+3c)Λ/n)²)`.
- **Finite-range dependence:** `leung_theoremSA`, `leung_theoremSA_depGraph`,
  `leung_theoremSA_fixed`.
- **Parts (a) and (b),** for the statistic centered at the population mean ν:
  `leung_theoremSA_a` (exactly unbiased) and `leung_theoremSA_b` (`O(n/m²)`).

**New dependency** (removed 2026-12-09; LeungSuperpop now uses PaperLib `abs_covariance_le_four_mul_alphaMixing` via `abs_cov_comp_le_of_mixing`). `Core/Probability/Ibragimov.lean` proves `abs_cov_le_four_alpha_mul`:
`|Cov(f,g)| ≤ 4αFG` for bounded `f, g`.

**Python mirrors.** Seven new tests in `tests/test_exact_leung.py` (one added by the 2026-10-04 review). All 20 tests in the
file pass.

### Paper errors in Section 7

- **Centering slip (harmless).** Theorem 4's `Rₙ` centers at the sample mean `Z̃̄`, but
  Section 7 centers at `E[Z̃̄]`.
- **Typos.** One display has `(Z̃ᵢ−·)(Z̃ᵢ−·)` where the second factor should be `Z̃ⱼ`.
  Part (b) bounds `var(σ̃̂)` instead of `var(σ̃̂²)`.
- **Missing hypothesis in part (a).** It needs `mₙ = o(n)`, not just `mₙ → ∞`.
- **Bandwidth.** The proof inherits the eq. (A.1) bandwidth error (finding 2).

## leung_theorem3 / leung_theorem4 vacuity: confirmed and fixed

**The problem.** `hcard : card (U n) = n` makes the `n = 0` sum empty. So
`hσ 0 : σmin ≤ √0` contradicts `0 < σmin`. A scratch Lean proof derives `False` from
the old hypotheses. The same flaw was in `Deps.stein_cdf_clt_of_depGraph_leung`
(`hvar 0`).

**The fix.**

- `hσ` and `hvar` are now `∀ᶠ n in atTop`, which is Leung's `liminf σₙ > 0`.
- The helper `cdf_tendsto_of_decomp` changed the same way.
- The Theorem 3 proof standardizes by `max(σ', σmin)`.
- The Stein lemma shifts to stages `n + N`.

**Satisfiability.** `LeungWitness.lean` (`leung_theorem3_witness`,
`leung_theorem4_witness`) discharges every hypothesis on a model. Units are `Fin n`,
each its own cluster, with `Mₙ = n+1` and `Yᵢ(d) = 1[dᵢ]`.

**Audit of the other M13 statements.** None is vacuous:

- `leung_theorem2` and `_powerLaw`, `rate_of_bound`, `step1_bound_le`,
  `step1_grid_le` and `leung_theorem1` have fixed parameters with satisfiable
  hypotheses.
- Theorem SA's hypotheses all hold for constant outcomes.

## Root `ClusterSel` build clash (resolved)

Earlier today the root `ClusterSel` file failed: `HuLiWagerExample3.lean:267`
redefined `ClusterSel.uniformDesign`, which `MixtureDesign.lean:36` already defines.
It was not M13 code. Another agent has since resolved it, and the full `lake build`
passes as of 2026-10-01 (exit 0).

## Open

- Part (a) of Theorem SA as a limit (`E σ̃̂² → σ̃²`) under general mixing.
- The mixing-case `Var σ̃̂² = O(n/m²)`. It is stated in the note but not formalized.
- Near-epoch dependence.

## Next steps

1. Review the diff: `LeungSuperpop.lean`, `LeungWitness.lean`, `Core/Probability/Ibragimov.lean`,
   and the edits to `LeungCLT.lean`, `LeungVarEst.lean` and
   `Core/Probability/GrowingDegreeCLT.lean`.
2. Commit.
