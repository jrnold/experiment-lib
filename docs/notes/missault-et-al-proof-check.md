# Proof check: Missault, Masoero, Delbé, Richardson & Imbens, "Robust and efficient multiple-unit switchback experimentation" (arXiv:2506.12654v1)

Lean: `ExperimentLib/Papers/MissaultEtAl/` (namespace `MissaultEtAl`): `Model.lean`,
`Designs.lean`, `Counterexamples.lean`, `Variance.lean`. Sorry-free, standard axioms only
(`#print axioms` on 29 main theorems: `propext`, `Classical.choice`, `Quot.sound`). Built by the
`ExperimentLib.Papers.MissaultEtAl.+` glob in `lakefile.toml`; `ExperimentLib.lean`
does not import it. It reuses `YuAiroldiBorgsChayes.crd` and `E_crd_prod` for complete
randomization. Python mirror: `tests/test_exact_missault_et_al.py` (22 exact-arithmetic
enumeration tests). Linear: JRN-643.

## Summary

Theorem 1 holds for any design with marginals in `(0, 1)`. Lemma 4 holds for the original rows.
The other results need repairs:

1. **Theorem 2 is false as stated, for two reasons.**
   - It never requires the lag `ℓ` to be at least the carryover order `m`. Its proof writes `p`
     for both. §3.3 motivates `τ_ℓ` with "when a carryover effect is bounded by `ℓ`", so the
     intent is there, but the printed theorem omits it. With one unit, two steps, iid fair coins,
     `m = 1`, `ℓ = 0` and `Y_2 = W_1`, every window probability is `1/2`, yet `E[τ̂_0] = 0` and
     `τ_0 = 1/2`.
   - Marginals in `(0, 1)` do not make the window probabilities `P(W_{n,s−ℓ:s} = 1^{ℓ+1})`
     positive. The alternating design `W_{n,s} = Z_n ⊕ (s mod 2)` has every marginal `1/2`, but
     both window probabilities are `0` for every lag `ℓ ≥ 1`. The estimator divides by them, so
     it is undefined. (In Lean, where `x/0 = 0`, it is identically `0`, while `τ_ℓ = 1` for
     `Y_{n,s} = W_{n,s}`.)

   The repair: `ℓ ≥ m` and both window probabilities nonzero. Then `τ̂_ℓ` is unbiased for every
   design. The window probabilities are nonzero whenever the all-treated and all-control
   matrices both have positive mass (`E_tauLagHat_eq_tauLag_of_const`).
2. **Definition 4 does not exclude cyclical patterns.** The alternating design is
   `(K, Q)`-regular with `K = [S]`, `Q = 1/2`. So the remark after Definition 4 is false, and so
   is its claim that `τ̂_ℓ` from any regular design is unbiased (same counterexample). The text
   has the intended design in mind: "for each unit `n` we flip `K + 1` independent biased coins
   (with `q_k > 0` and `q_k < 1`), `W_{n,s_k} ~ Bernoulli(q_k)`". The natural repair is to make
   that sampler the definition: coins independent across blocks (and units). Then every window
   probability is a product of `q_k`'s and `(1 − q_k)`'s, so it is positive, and Theorem 2 holds
   with `ℓ ≥ m`. Lean proves the step that matters: positive mass on the two constant matrices
   (here `∏ q_k^N` and `∏ (1 − q_k)^N`) makes every window probability positive
   (`piL_pos_of_const`). Python checks the block-coin sampler directly.
3. **"Consistent" has no content, and `σ̂²` can be anti-conservative.** Theorems 1 and 2 call
   `σ̂²` a consistent estimator, but the paper sets up no asymptotic regime. §5 also calls it
   conservative (`5_simulations.tex`, lines 139 and 160, from the simulated false positive
   rates). What holds exactly in every design is
   `E[σ̂²] − Var(τ̂) = (Σ_n (μ_n − μ̄)² − Σ_{n≠n'} Cov(ITÊ_n, ITÊ_n'))/(N(N − 1))`, with
   `μ_n = E ITÊ_n`. With independent rows the covariances vanish and `σ̂²` is conservative. Under
   the paper's own Lemma 2 + 3 design they need not vanish. With `N = 2`, `S = 4`, `pS = 2`
   (inside Lemma 2's range) and `Y_{n,s}(w) = c_{n,s} w_s`, `c_0 = (0,0,0,1)`,
   `c_1 = (0,0,1,0)`, `E[σ̂²] = 1/48` while `Var(τ̂) = 1/24`. A smaller instance (`S = 2`,
   `pS = 1`, outside Lemma 2's stated range) has `σ̂² = 0` on every draw and `Var(τ̂) = 1/4`.
4. **The paper's RBSD example is empty.** With `S = 10`, `K = {1, 2, 3}` and `p = 1/2`, a row
   that is constant on steps 3 to 10 has 0, 1, 2, 8, 9 or 10 ones, never 5. The conditioning
   event of Definition 6 has probability `0` under every such regular design, so the RBSD does
   not exist. The paper says only that this design "is not balanced", which understates the
   problem.
5. **Lemma 3 is false as stated.** "Regular" is a property of a design, not of a matrix. More
   importantly, the stacked matrix is not balanced for an arbitrary `W̃`: `W̃ = (1, 1)` gives rows
   with 2 and 0 ones. It is not `p`-balanced for `p ≠ 1/2` either, since the complement rows have
   `(1 − p)S` ones. The repair: `p = 1/2` and every row of `W̃` with `S/2` ones. Then every draw is
   balanced and, with `W̃` from Lemma 2, the design is regular with `Q = 1/2`.
6. **The complement sampler produces regular balanced matrices but does not sample the RBSD
   law.** The paper offers Lemmas 2–3 as a way to sample "from a RBSD". With `K = [S]`, iid
   `Bernoulli(p)` coins conditioned on balance give the uniform law on the balanced set (every
   balanced matrix has the same weight; checked in Python). The complement sampler gives a
   different law: it never produces a balanced matrix in which rows `n` and `n + N/2` agree
   somewhere. With `N = 4`, `S = 2` there are 6 balanced matrices and it reaches 4; with `N = 4`,
   `S = 4`, `pS = 2` (inside Lemma 2's range) there are 90 and it reaches 36. Lean exhibits
   `1100, 0011, 1100, 0011` as balanced and never produced (`complement_sampler_misses_four`).
   Also, Lemmas 2–3 only ever give `K = [S]`, which is already Masoero et al.'s balanced design.
   The section's stated motivation, keeping "the flexibility of choosing randomisation points
   ... for an arbitrary choice of `K`", is not delivered by the sampler.
7. **Lemma 2's condition is stronger than needed.** `0 < pS < S` suffices, and is necessary.
8. **Lemma 4 needs `p = 1/2` for the complement rows.** For a complement row a run of `j + 1` ones
   has probability `C((1 − p)S, j + 1)/C(S, j + 1)`, equal to the stated `C(pS, j + 1)/C(S, j + 1)`
   only when `p = 1/2`. Under the corrected Lemma 3 this is automatic. The display writes
   `1_{s−m:s}` for `1_{s−j:s}`, and the proof switches to `m`. The hypothesis `j < pS` is not
   needed for the formula (which gives 0 when `j + 1 > pS`), but it is needed for Theorem 2 to
   apply at lag `j`: the window probability is nonzero iff `j + 1 ≤ pS` for original rows and
   `j + 1 ≤ (1 − p)S` for complement rows (`piL_compDesign_inl_ne_zero_iff`,
   `piL_compDesign_inr_ne_zero_iff`). The window must also lie inside the experiment
   (`s − j ≥ 1`).
9. **Definition 4 as written does not give the independence the proof of Lemma 1 uses.** The
   proof decomposes `Var(τ̂_ℓ) = (1/N²) Σ_n Var(unit term)` because "the treatment assignments
   are independent across units". That holds for the intended independent-coin designs, so the
   proof is fine for them, but Definition 4 does not require it. The time-only switchback
   `W_{n,s} = Z_s` with iid fair `Z_1, Z_2` is regular (`K = [S]`, `Q = 1/2`). With `N = 2`,
   `S = 2`, `Y = W` (Assumption 4 with `m = 1`) and `ℓ = 1`, `τ̂_1 = 4·1{Z_1 = Z_2 = 1}` has
   variance `3`, against `3/2` for the per-unit sum. RBSDs, the paper's subject, have dependent
   rows by construction.

Not errors:
- "the treatment assignment defined at `s = 3` determines ... the subsequent 7 timesteps"
  (§4.2.3) is right: steps 4 to 10 are 7 steps (8 including step 3).

Typos and minor issues:
- Lemma 2's proof counts "`pS(S − 1)` permutations" with a 1 at a given position; the count is
  `pS · (S − 1)!`, as the next display uses (likely a missing "!").
- Assumption 4 quantifies over `W'_{•,1:s−m+1} ∈ {0,1}^{N×(s−m+1)}` but uses `W'_{n,1:s−m−1}`.
- Lemma 1: `Q* ∈ [0,1]^K` should have `K + 1` entries; "`K* = min`" should be `argmin`;
  Bojinov et al.'s Theorem 2 takes the lag equal to `m`, which Lemma 1 does not state.
- Appendix A: exposure `d10` is written `1(1 − z_{t−1}) = 1`; it should be `z_t(1 − z_{t−1}) = 1`.
  The estimator has no `1/T` normalization, and `z_0` (pre-experiment) is needed at `t = 1`.

## Setting as formalized

`Model.lean`, `Designs.lean`.

- **Assignments and designs.** Units are any finite type `U` (`N = |U|`), steps are `Fin S`
  (the paper's step `s` is index `s − 1`). `Assign U S = U → Fin S → Bool`. A design is any
  `FiniteDesign (Assign U S)`.
- **Assumption 1** is built into the type `Outcomes U S = U → Fin S → (Fin S → Bool) → ℝ`: the
  outcome of unit `n` at step `s` is a function of the unit's own row. **Assumptions 2, 3, 4** are
  `NonAnticipating`, `NoCarryover` and `MCarryover m`. `depends_only_now` (2 + 3) and
  `depends_only_window` (2 + 4) are the reductions the proofs use.
- **Estimands and estimators.** `tau`, `tauHat`, `iteHat` (Theorem 1); `winSet`, `allOn`, `piL`,
  `lagSteps`, `tauLag`, `tauLagHat`, `iteLagHat` (Theorem 2). Window probabilities are design
  probabilities, as in the paper. Division by zero gives zero, so each theorem states which
  denominators must be nonzero.
- **Definition 4** (`IsRegular D K q`): the first step is in `K`; `q k ∈ (0, 1)` for `k ∈ K`;
  the marginal at a breakpoint `k` is `q k`; and a supported row keeps its value from `s` to
  `s + 1` unless `s + 1 ∈ K`. That equals the paper's "`P(W_{n,s} = 1) = q_k` and
  `W_{n,s} = W_{n,s_k}` for `s ∈ [s_k, s_{k+1})`": constancy within a block follows by chaining
  (`IsRegular.const_chain`), and constancy makes the marginals equal within a block.
- **Definition 5** (`Balanced p W`): row sums `pS`, column sums `pN`, as real equalities.
  `bsd p` is the uniform design on the balanced set (`uniformOn`).
- **Lemma 2's design** (`permDesign`) is a product, over units, of complete randomization of `r`
  of the `S` steps. That is the law of a uniformly random permutation of `x` with `‖x‖₁ = r`
  (each arrangement arises from `r!(S − r)!` permutations; checked in Python, not in Lean).
  **Lemma 3's matrix** is `stack W̃` on units `V ⊕ V`, and `compDesign` is `permDesign` pushed
  through `stack`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm 1 | `τ̂` unbiased for `τ` under A1–A3, marginals in `(0, 1)` | Holds, any design | `E_tauHat_eq_tau`, `depends_only_now` |
| Thm 1, 2 | `σ̂` "consistent" | No asymptotic setup; exact bias identity proved | `E_sig2_sub_Var` |
| §5 (lines 139, 160) | `σ̂²` (Thms 1, 2) is conservative | Holds with uncorrelated `ITÊ_n`, e.g. independent rows | `sig2_conservative`, `Cov_prodDesign_ne`, `conservative_independent_rows` |
| §5 (lines 139, 160) | ... including under RBSDs | **Anti-conservative** under the Lemma 2 + 3 design (`S = 4`, `pS = 2`; also `S = 2`) | `complement_anticonservative_four`, `comp4`, `complement_anticonservative`, `compPair_eq` |
| Thm 2 | `τ̂_ℓ` unbiased for `τ_ℓ` under A1, A2, A4, marginals in `(0, 1)` | **False**; holds with `ℓ ≥ m` and nonzero window probabilities (§3.3 says "bounded by `ℓ`", the theorem omits it) | `E_tauLagHat_eq_tauLag`, `depends_only_window`, `lag_below_m_counterexample`, `alternating_counterexample` |
| Text after Def 4 | Coin sampler, independent across blocks | Window probabilities positive, so Thm 2 holds with `ℓ ≥ m` | `Pr_pos_of_mem`, `piL_pos_of_const`, `E_tauLagHat_eq_tauLag_of_const`; sampler itself in Python |
| §3.3 | `τ̂_0 = τ̂` (implicit) | Holds | `iteLagHat_zero`, `tauLagHat_zero` |
| Text after Def 4 | Regular designs exclude cyclical patterns; `τ̂_ℓ` from any regular design unbiased | **False** (alternating design) | `altDesign_regular`, `alternating_counterexample` |
| Text after Def 5 | Balanced designs are regular with `K = [S]`, `Q = p` | Holds (uniform balanced design, `0 < p < 1`) | `bsd_marg`, `bsd_regular`, `Balanced.perm` |
| §4.2.3 example | `S = 10`, `K = {1,2,3}` design is regular but not balanced | Stronger: **no** draw is balanced, so the Def 6 RBSD is empty | `row_count_ne_five`, `paper_example_rbsd_empty` |
| Lemma 2 | Stacked permutations regular with `K = [S]`, `Q = p` if `1 < pS < S − 1` | Holds iff `0 < pS < S` | `pi1_permDesign`, `isRegular_permDesign`, `pos_lt_of_isRegular_permDesign` |
| Lemma 2 proof | `pS(S − 1)` permutations put a 1 at `s` | Typo: `pS · (S − 1)!` | Python only (`test_lemma2_marginals_and_count`) |
| Lemma 3 | `W̃` stacked on `1 − W̃` is regular and balanced, any `W̃` | **False** (any `W̃`; `p ≠ 1/2`); holds for `p = 1/2` and rows with `S/2` ones | `not_balanced_stack_ones`, `not_balanced_stack_of_ne_half`, `balanced_half_stack`, `isRegular_compDesign_half` |
| §4.2.3 | Lemmas 2–3 sample from an RBSD | Produce regular balanced matrices, but **do not sample the RBSD law** (miss balanced matrices); only `K = [S]` | `sampler_misses`, `stack_ne_of_eq`, `complement_sampler_misses` (`S = 2`), `complement_sampler_misses_four` (`S = 4`); counts 6 vs 4 and 90 vs 36 in Python |
| Lemma 4 | Run of `j + 1` ones has probability `C(pS, j+1)/C(S, j+1)` | Holds for original rows (and zeros in complement rows); complement rows' ones give `C((1−p)S, j+1)/C(S, j+1)`; nonzero iff `j + 1 ≤ pS` (resp. `(1 − p)S`) | `piL_compDesign_eq`, `pr_compDesign_inl_true`, `pr_compDesign_inr_false`, `piL_compDesign_inr_true`, `piL_compDesign_inl_ne_zero_iff`, `piL_compDesign_inr_ne_zero_iff`, `crdMom_eq_choose`, `card_winSet`, `E_crd_not` |
| After Lemma 4 | `p = 1/2`, `j = 1`: `(S − 2)/(4(S − 1))` | Holds (`S ≥ 2`, `s ≥ 2`) | `piL_compDesign_half_one` |
| Lemma 1 proof | `Var(τ̂_ℓ) = (1/N²) Σ_n Var(unit term)` | **Not implied by Def 4 as written** (fine for independent-coin designs) | `var_decomposition_counterexample` |

## Not formalized

- Lemma 1 itself (the minimax breakpoints and `Q* = 1/2`). It rests on Bojinov, Simchi-Levi &
  Zhao's single-unit Theorems 1 and 2, which are not formalized here. Only the decomposition step
  is checked.
- The permutation representation of Lemma 2's design (`permDesign` uses the equivalent uniform
  law on rows with `r` ones; the equivalence and the permutation count are checked in Python).
- That iid coins conditioned on balance give the uniform balanced design, and the counts of
  balanced and reachable matrices (6 vs 4 for `N = 4`, `S = 2`; 90 vs 36 for `N = 4`, `S = 4`):
  Python only.
- The block-coin sampler as a Lean design (it needs block starts); Lean has the general
  positivity step `piL_pos_of_const`, Python checks the sampler.
- Appendix A (the Aronow–Samii equivalence): typos noted above, not formalized.
- §5 and §6 (simulations and the real-data experiment).
