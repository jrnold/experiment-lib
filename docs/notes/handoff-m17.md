# Handoff: Lean M17 (Jiang & Wang, arXiv:2309.00141) after 76632ee

> **Status 2026-12-17: historical.** Items 1, 2, and 4 are done (JRN-627;
> `jiang-wang-proof-check.md` §8): Theorem 3 with real exponential clocks and any positive
> eigenvector, the CLT under Algorithm 2's random clustering, and Lemma 5 (ill-posed as
> printed; corrected). Item 3 is half answered: the surrogate route needs the `(n/W)²` factor
> (`JiangWangSigned.lean`); whether Algorithm 1's actual outputs do is open. Also open: the
> Theorem 2 remark for weight-invariant randomizations, and Theorem 2's lower bound under real
> clocks. The step 9 review is JRN-747.

**Date:** 2026-10-01. **State:** everything listed here builds sorry-free, with only
`propext`, `Classical.choice` and `Quot.sound` (checked with `#print axioms` on every theorem
below). `uv run pytest -q tests/test_exact_jiang_wang.py`: 107 passed. Nothing is WIP; nothing
is committed. Full results and paper errors: `jiang-wang-proof-check.md`.

**Reviewed 2026-10-04** (see "Review 2026-10-04" there): no statement errors; witnesses for
Theorems 3, 4 and 5 in `JiangWangWitness.lean` (the Theorem 5 witness has no interference).

The full `lake build` passes (8825 jobs, 2026-10-01). An earlier failure was a name clash in
`HuLiWagerExample3.lean`, fixed by renaming its `uniformDesign` to `uniformDesignOfCard`.

## Proved since 76632ee

  | Paper                                      | Lean                                                                                                                                                         | Hypotheses vs the paper                                                                                                                                                                                                                                                                                                              |
  | ------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
  | Theorem 3 (Algorithm 2 unbiased, `ρ = λ*`) | `JiangWangAlgorithm2.lean`: `jw_theorem3`, `Pr_sel`, `sel_eq_of_meet`, `alg2_eq_iff`                                                                         | Clocks `Exp(ω_g)` enter only through their order; for integer rates `w` that order is the token ranking of `RandomRanking.lean` (`−log Beta(w,1) ~ Exp(w)`). Needs positive integer `w` with `Mw = λw`, i.e. a rational Perron vector. The proper partition is encoded as "each interacting pair lies in exactly one part" (`hpart`) |
  | Theorem 4 (`O(d³/(np(1−p)))`)              | `jw_theorem4_corrected`, `var_condMean_alg2_le`, `var_tauM_le_size`, `card_meets_le`, `card_partsOf_le`, `lam_le`, `one_le_lam`, `cov_sel`, `var_sum_le_dep` | `d` replaced by `Δ` (both directions); parts of at most `s` units, each spanned by its interacting pairs (`hspan`); `Nonempty P`; integer rates as above. Bound `(2s³Δ²M²/(q(1−q)) + 4s³Δ²γ² + s⁴Δ³γ²)/(np(1−p))`                                                                                                                    |
  | Lemma 8                                    | `jw_lemma8_corrected`                                                                                                                                        | Lemma 7 (corrected) at `η, δ ≤ s/n`, `δ_b ≤ 1/n`, plus `γ²λs³Δ²/n`; the paper has `V̄²(Y_M−Y_L)²d²λ*/n` and Corollary 1's `1/n`                                                                                                                                                                                                       |
  | Lemma 7                                    | `JiangWangAlgorithm1.lean`: `jw_lemma7_corrected`, `var_add_le_sq`                                                                                           | Any clustering and `ρ`; `V̂_c`, `V̂_b` are the corrected arm bounds (`var_tauC_le`, `var_tauB_le`), without the paper's inner square root                                                                                                                                                                                              |
  | Theorem 1, Algorithm 1, signed weights     | `var_tauM_le_jwS_signed`, `jwS_pair_le_pos`, `jw_theorem1_algorithm1_signed`                                                                                 | Only `W > 0` and `W_in ≠ 0`; the constant carries `(1 + n/W)²` (from `\|ρ\| ≥ W/n`), so `O(Δ²)` when `W = Θ(n)`                                                                                                                                                                                                                      |
  | Eq. (10), general `q`                      | `JiangWangCLT.lean`: `tauM_eq_sum`, `coefM_half`                                                                                                             | Coefficient `ρw̃/q + (1−ρ)(1−w̃)/(1−q)`; the paper's is the `q = 1/2` case                                                                                                                                                                                                                                                             |
  | Theorem 5 (CLT), condition (1)             | `jw_theorem5_corrected`, `termM_dep`, `card_depM_le`, `mixedDepGraph`                                                                                        | Fixed clustering (e.g. Algorithm 1's output), `ρₙ ≥ 1`, `\|Y\| ≤ Y`, clusters `≤ s`, `nbrCount ≤ Δₙ` with `(Δₙ+1)⁸/(n+1) → 0`, `sd(√(n+1) τ̂_m/ρₙ) ≥ σ_min > 0`. Indexed by `card U = n + 1` so that the variance condition is satisfiable at every `n`                                                                               |

Python mirrors (exact enumeration): `test_alg2_win_probability_weighted`,
`test_jw_theorem3_and_theorem4_corrected`, `test_jw_lemma8_corrected`,
`test_jw_lemma7_corrected`, `test_jw_theorem1_algorithm1_signed`,
`test_eq10_general_q_and_dependency_count`.

## Paper errors found in this round

- Theorem 4 and Theorem 5's dependency count need in-degrees bounded (`Δ`), not out-degree `d`
  (directed star; Theorem 4 refuted in Lean before this round, `jw_theorem4_fails`).
- Eq. (10) holds only at `q = 1/2`.
- Lemmas 7–8 use Corollary 1 (false) and take a square root twice.
- A.5 asserts `M` is always irreducible; false for disconnected networks.

## Also found

`leung_theorem3` (M13, `LeungCLT.lean`) has `card (U n) = n` and `∀ n, σmin ≤ sd(…)`; at
`n = 0` the sum is empty, so its hypotheses are unsatisfiable and the theorem is vacuous.
Reported to the lead for the M13 owner; not changed here.

## Open, with next steps

1. **Theorem 3/4 for irrational Perron vectors.** The token ranking needs integer rates. Next:
   either a continuous-clock design (not a `FiniteDesign`), or show the selection law depends
   continuously on `ω` and pass to a limit of rational approximations.
2. **CLT under Algorithm 2** (condition (2)). Next: work in `mixDesign (rankDesign (Tok w))
   mixedDesign`; terms depend on the clocks of parts within two `meets`-steps plus the sites of
   `gammaM`; build a `DepGraph` on that product and reuse `stein_cdf_clt_of_depGraph_growing`
   with degree `O(s³Δ³)`.
3. **Signed-weight Algorithm 1 with `W = o(n)`.** Exploration (`signed.py`-style greedy runs)
   found no family where the merges drive `ρ` below `1/2`; whether the `(n/W)²` factor is
   needed is open.
4. **Lemma 5** (regression adjustment, from Chin): skipped.
5. ~~`src/clustersel/extrapolation.py` docstring~~ already corrected in 76632ee.
