# Handoff: Lean library, paused 2026-10-01

> **Status 2026-12-17: historical.** The first steps on resume (review of M13 and M17, the vacuity
> sweep) and most of the M13 and M17 open items are done; see `handoff-m13.md` and
> `handoff-m17.md`. Still open from the lists below: in `ExperimentLib/Results/`, the `q → 1`
> limit as a `Tendsto` statement (M27), the regression variance and cluster-robust SEs (M26),
> the partial-enrollment variance (M25), and the Hájek remainder for unbounded weights or
> non-Bernoulli designs (M23b); a closed-form `q*` with interference (M27, may not exist); and
> Ugander & Yin's Lemma B.6 under plain complete randomization. Of the library plan, Leung's
> approximate neighborhood interference paper is queued as JRN-652; Chin, Gao & Ding, and the
> randomization-test papers (Athey, Eckles & Imbens; Basse, Feller & Toulis) are not queued.

**Start here when resuming Lean work.** This note gives the overall state; the per-milestone
detail is in `handoff-m13.md`, `handoff-m17.md` and the `*-proof-check.md` notes. The open-work
index is `future-analysis.md` §5, and the paper list is
`../superpowers/plans/2026-09-30-network-interference-library.md`.

## Update 2026-11-30: M27, mixed-design selection

- **New files:** `MixedSelection.lean` and `Results/WitnessMixedSelection.lean` (M27), imported by
  `lean/ClusterSel.lean` and listed in `lean/README.md`. They back the `mix:exp` and `mix:train`
  strategies of `select` (`extensions-results.md` §2, "Lean"). The mirror is
  `tests/test_exact_mixed_selection.py` (55 tests). It also checks the shipped
  `clustersel.extrapolation` functions: `jw_weights`, `jw_uncovered`, `jw_rho`,
  `jw_noise_variance`, `jw_effect_variance`, `jw_effect_arm_moments`, `jw_cluster_share`,
  `mixed_share`, `jw_re_moments` and the Monte Carlo fields of `mixed_components`. For the minimax
  weight it checks `jw_minimax_rho_symmetric`, `jw_minimax_weight`, `mixed_variance` and
  `minimax_quadratic`.
- **Main result.** Without interference, the exact variance of Jiang & Wang's estimator in the
  arm probability `q` is `ρ²(V_C + T)/q + (1 − ρ)²(V_B + T)/(1 − q) − T`. Its unique minimizer
  is `q* = √A/(√A + √B)`. `optimal_cluster_share`'s working formula is exact at the null and
  under mean-zero random effects. Once a planning effect is added (`T > 0`), the minimizers
  differ unless `V_C = V_B`.
- **Minimax weight (`mix:mse`, added the same day).** For a free weight `ρ` the exact MSE is
  `φ̄²β²(ρ − ρ*)² + ρ²V_c + (1 − ρ)²V_b + 2ρ(1 − ρ)C`, with `β = W_in/n`. The minimizer of the
  worst case over `|φ̄| ≤ φ_max` is `ρ_opt = (φ_max²β²ρ* + V_b − C)/(φ_max²β² + V_c + V_b − 2C)`.
  It tends to `ρ*` only when the variance does not grow with the spillover. The candidate search
  in `minimax_quadratic` is proved exact for strictly convex pieces. Its crossing roots lost
  precision when two leading coefficients agreed to about 1e-12. mixed-impl fixed that the same
  day with the stable quadratic formula, and the test is now a regression check.
- **Checks.** Sorry-free; `#print axioms` on all 90 theorems and lemmas of the two files gives
  only `propext`, `Classical.choice` and `Quot.sound`. The full `lake build` passes (3325 jobs).
- **Open:** a closed-form `q*` with interference. `Var(w'SD)` has terms linear in `q`, so it is
  not of the form `A/q + B/(1 − q)`. Also open: the `q → 1` limit as a `Tendsto` statement
  (only the lower bounds are proved).

## Update 2026-11-29: modules, M25, M26 and Ugander–Yin Lemma B.6

- **Every file is now a module** (`module`, `public import`, `@[expose] public section`;
  d61c8f0b). New files must use the same header; copy it from `LinearExposure.lean`.
- **New files** (f6ac1009), all imported by `lean/ClusterSel.lean` and listed in `lean/README.md`:
  - `Enrollment.lean` + `Results/WitnessEnrollment.lean` (M25): partial-enrollment bias
    (`extensions-results.md` §1, "Lean"). It corrected the note's excluded-set table row.
  - `Regression.lean` + `Results/Regression/Witness.lean` (M26): the regression on observed exposure,
    unbiased exactly at p = 1/2 and biased otherwise (`regression-estimator.md` § Lean).
  - `UganderYinComplete.lean`: Lemma B.6 is false for the paper's size-paired complete
    randomization (`ugander-yin-proof-check.md` finding 3).
- **Each was reviewed independently** (definitions against the Python or the paper, witnesses,
  numbers recomputed with separate code). The full `lake build` passes (3323 jobs).
- **Open:** Theorems 4.6–4.8 under the paired design; the plain complete-randomization bound;
  the variance and CR SEs of the regression; the partial-enrollment variance. See
  `future-analysis.md` §5, §6 and item 11.

## Update 2026-10-10: M23b, Hájek under linear exposure

- **New files:** `lean/ClusterSel/HajekExposure.lean` and `Results/Hajek/Witness.lean`, both
  imported by `lean/ClusterSel.lean`. The note is `hajek-ratio-bias.md` § Lean.
- **The closed form is proved, and the Python is correct.** `linearOutcomeW a α τ φ₁ φ₀` is the
  linear exposure model with any weights. `linearOutcome G` is the case `a = G.shareW`
  (`linearOutcome_eq_linearOutcomeW`). `lead_linearOutcomeW`: `L₁ − L₀` (`hajekLeadGen`) is
  `hajekLeadExpo`, which is `hajek_bias_leading_term_linear_exposure` term by term (`mu_a1`,
  `mu_a0`, `c1`, `c0`, `_ratio_terms`). Nothing in the Python or the note needed correcting.
- **The remainder is `O(1/K²)` under interference.** `hajek_dim_lead_le_div_K_sq_expo` assumes
  `|αᵢ|, |τᵢ|, |φ₁|, |φ₀| ≤ M`, absolute row sums of `a` at most one, and clusters of at most
  `s` units, plus `q = (1−p)^{K'} + p^{K'} < 1` (needs `K' ≥ 2`; `K'` is the number of nonempty
  clusters, and the constant depends on `p, M, s` only). Under these, `|E[DIM | both] − E[HT] − hajekLeadExpo|` is at most
  `expoConst p M s/K'² + 3M q + 6M q/(1 − q)`. Two pieces are new: the moments of quadratic
  forms in the coins (`E_quadSum_mul_sq`, `E_quadSum_mul_cube`, by induction like the M23
  `coinSum` lemmas), and ℓ¹ bounds that absorb unbounded cross-cluster in-weights (hubs).
  `hajek_dim_linearOutcome_le_div_K_sq` is the `linearOutcome` corollary, with `E[HT]`
  replaced by `GATE − (φ₁(1 − p) + φ₀ p) b_n`. Also `abs_hajekLeadExpo_le`: the leading term
  is `O(1/n)`.
- **Name clash caught by the full build:** the first name, `expoOutcome`, already existed in
  `HuLiWagerExample3.lean`. It was renamed to `linearOutcomeW`. Only the root build saw the clash.
- **Checks:** the full `lake build` passes (job count in the M23b report), no `sorry`.
  `#print axioms` on all 93 new declarations (80 in `HajekExposure`, 13 in the witness) gives
  only `propext`, `Classical.choice` and `Quot.sound`. `#min_imports`: `HajekLeading` for the
  library file, and `HajekExposure` plus `CrossCluster` for the witness.
- **Mirror:** `tests/test_exact_hajek_ratio.py`, 23 new exact-`Fraction` tests (59 in the
  file).
- **Open:** the constants are 300 to 8000 times loose on the mirror instances. There is no
  remainder bound for unbounded weights (row sums above one) or for designs other than
  Bernoulli.

## Update 2026-10-08: build speed

- **Builds were I/O-bound, not proof-bound.** Memory was short, so Mathlib's 5.9 GB of oleans no longer stayed in the page cache. `import Mathlib`
  alone took 92–133 s of wall time for 13 s of CPU. `LeungGeometry.lean` needed about 4 s of CPU
  and took 95 s.
- **Fix in the repo:** three modules imported all of Mathlib (`LeungGeometry`, `Deps/Ibragimov`,
  `Deps/Packing`). They now take the minimal imports from `#min_imports`, with
  `Mathlib.Algebra.BigOperators.Group.Finset.Defs` added for `open scoped BigOperators`.
  - The full build went from 8842 jobs to 3314.
  - A rebuild of the Leung stack takes 36 s.
  - `import ClusterSel` loads in 13 s.
- **Rules:**
  - **never `import Mathlib`**; use `#min_imports` before committing a new file;
  - **run at most one Lean agent at a time** when memory is tight (check `sysctl vm.swapusage`).
    Parallel agents evict each other's oleans.
- **Proofs are cheap.** `lake env lean -Dprofiler=true -Dprofiler.threshold=1000` on the seven
  largest files (LeungSuperpop, JiangWangUpper, LeungLowerBound, HajekRatio, HajekLeading,
  MixedDesign, LeungVarEst) found no declaration over 1 s. Each file checks in 5–20 s wall
  time, mostly import loading (1.5–11.5 s). No proof needs speeding up.

## Update 2026-10-08: vacuity sweep round 2, Hájek in Lean

- **Vacuity sweep finished** (round 2 in `vacuity-sweep.md`): M1–M12, M14, M22, the rest of M13
  (Theorem 1, Theorem SA) and M17. **No vacuous theorem**; nothing repaired. New witnesses in
  `lean/ClusterSel/Witness/`: `RandomEffects`, `Viviano`, `BiasReduction`, `HuLiWager`,
  `LeungSuperpop` (Theorem SA in the `mₙ = o(n)` regime with growing clusters and random
  outcomes), `LeungGrid` (Theorem 1 with interference) and `JiangWang`.
- **Hájek's `O(1/K)` ratio bias proved** (M23: `HajekRatio.lean`, `HajekLeading.lean`; summary
  in `hajek-ratio-bias.md` § Lean). For any bounded outcomes, `E[DIM | both arms] − E[HT]` is
  the leading term up to `O(H)`. With no interference the leading term is
  `hajek_bias_leading_term` and the remainder after it is `O(1/K²)`.
- Full `lake build` passes (8842 jobs before the import fix; 3314 after), no `sorry`. `#print axioms` on all 195 new
  declarations gives only `propext`, `Classical.choice` and `Quot.sound`.
- **Mirror test:** `tests/test_exact_hajek_ratio.py` (36 tests).
- **Next:** the open items below; the linear-exposure leading term of the Hájek bias.

## Update 2026-10-04: first steps done

- **M13 and M17 round 2 reviewed** (sonnet reviewers; "Review 2026-10-04" sections in
  `leung-proof-check.md` and `jiang-wang-proof-check.md`). No errors; two undisclosed
  hypothesis differences in `jw_theorem5_corrected` now recorded. New witnesses:
  `JiangWangWitness.lean`. New mirror tests: `test_superpop_mixing_second_moment`,
  `test_alg2_same_cluster_probability_weighted`. Witness limits: Leung's witnesses don't inhabit
  the `mₙ = o(n)` regime, and the Jiang–Wang Theorem 5 witness has no interference.
- **Vacuity sweep done** (`vacuity-sweep.md`, witnesses in `lean/ClusterSel/Witness/`). Every
  main theorem in M15, M16, M18, M20, M21, `Deps/` and `leung_theorem2` is satisfiable except
  `no_consistent_gate_estimator` (M21), which was vacuous (`Fin (n + 1)`: one unit makes
  `P(A) + P(B) = 1`). **Repaired** to `Fin (n + 2)`, witness
  `no_consistent_gate_estimator_witness`.
- Full `lake build` passes (8833 jobs), no `sorry`; `uv run pytest -q`: 994 passed, 1 skipped.
- **Not yet swept:** M1–M12, M14, M22 (finite statements, lower risk); JiangWang and the M13
  files other than via the reviews above.
- Next: the open items below.

## State at pause

- **Build:** the full `lake build` passes (8825 jobs) with no `sorry`. Every module under
  `lean/ClusterSel/` is imported by `lean/ClusterSel.lean`.
- **Python:** `uv run pytest -q` gives 988 passed and 1 skipped.
- **Axioms:** the agents ran `#print axioms` on each new theorem; all use only `propext`,
  `Classical.choice` and `Quot.sound`.

  | Milestone | Paper                              | State                                                                                                                                                                                                                            | Reviewed?                        |
  | --------- | ---------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------- |
  | M13       | Leung (2022 AoS), arXiv:2111.04219 | Theorem SA done (α-mixing and finite-range versions; Ibragimov inequality, since 2026-12-09 from PaperLib `abs_covariance_le_four_mul_alphaMixing`). Vacuous `leung_theorem3`, `leung_theorem4` and `stein_cdf_clt_of_depGraph_leung` repaired; witnesses in `LeungWitness.lean` | **No**                           |
  | M17       | Jiang & Wang, arXiv:2309.00141     | Round 1 committed (76632ee). Round 2 adds Theorem 4 with Δ, signed-weight Algorithm 1, Lemmas 7–8 corrected, Theorem 5 CLT for a fixed clustering, and Theorem 3 for integer rates                                               | **Round 2: no**                  |
  | M22       | Hu, Li & Wager, arXiv:2104.03802   | Complete; the paper has no asymptotic results                                                                                                                                                                                    | Yes (statements, LaTeX, vacuity) |
  | M20       | Sussman & Airoldi                  | Complete (committed 1b0c63d)                                                                                                                                                                                                     | Yes                              |
  | M18, M21  | Ugander & Yin; Basse & Airoldi     | Committed 041d454                                                                                                                                                                                                                | Partly: no vacuity check         |

## First steps on resume

1. **Review M13 and M17 round 2** with a `reviewer` agent, as done for M20 and M22:
   - statements match the paper;
   - hypotheses are disclosed;
   - no statement is vacuous;
   - the tests can fail.

   M13 changed three existing statements (`∀ n` → `∀ᶠ n in atTop`) to fix the vacuity, which
   needs particular attention. It is disclosed in `leung-proof-check.md` (finding 6).

2. **Library-wide vacuity sweep.** "Sorry-free with standard axioms" does not exclude
   hypotheses that contradict each other. Three were found in M13, all from a sequence
   indexed by `n` with `card (U n) = n` and a `∀ n` lower bound that fails at `n = 0`.
   - For each main theorem, exhibit an instance that satisfies its hypotheses, as
     `LeungWitness.lean` does.
   - Start with every sequence-indexed or asymptotic statement: M15, M16, M18, the
     `Deps/` CLTs, and `leung_theorem2`.
   - The M22 review checked M22 already.

3. Then the open items below.

## Open items (details in the milestone notes)

- **M13** (`handoff-m13.md`):
  - part (a) as a limit statement under general mixing;
  - the mixing-case variance bound `O(n/m²)`;
  - near-epoch dependence.
- **M17** (`handoff-m17.md`):
  - Theorems 3 and 4 for irrational Perron vectors;
  - the CLT under Algorithm 2's random clustering;
  - whether signed-weight Algorithm 1 needs the `(1 + n/W)²` factor when `W = o(n)`;
  - Lemma 5 (regression adjustment).
- **Library plan, not started:**
  - Tier 2: Leung (2022 Econometrica), Chin, Gao & Ding;
  - the optional randomization-test module: Athey–Eckles–Imbens, Basse–Feller–Toulis;
  - bipartite papers, which go in bipex's Lean (`B7+`), not here.
- ~~**Project result:** a Lean proof of Hájek's O(1/K) ratio bias.~~ Done 2026-10-08 (M23).

## How the agents worked (conventions to keep)

- **Agents:** `prover` agents (opus) for proofs, `reviewer` agents (sonnet) for review passes.
  One agent owns a file set at a time.

- **Lake lock:** concurrent agents serialize `lake` with `scripts/lake-locked.sh <lake args>`
  (a mkdir lock at `.lake/agent-lake.lock`); `scripts/axcheck.sh <Folder>` checks a paper's
  axioms under the same lock. See AGENTS.md, step 8.

- **Run a full `lake build` before calling anything sorry-free.**
  - A module that imports a broken file is never compiled, so on 2026-10-01
    `JiangWangTheorem1` and `SussmanAiroldiSANASIA` hid errors this way.
  - A duplicate top-level name only fails when the root file imports both modules (the
    `uniformDesign` clash).

- **Fixes to errors in published papers:** prove a counterexample to the printed statement,
  then the corrected statement. Record the error in the proof-check note; don't silently
  strengthen hypotheses.

- **Python mirrors:** every finite statement gets an exact-enumeration test
  (`tests/test_exact_*.py`, using `fractions`).
