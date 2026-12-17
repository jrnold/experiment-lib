# Proof check: Jiang & Wang, mixed randomization under network interference

**Date:** 2026-09-30 (updated 2026-10-01: Lemma 3's lower half, Algorithm 1, Theorems 3–5; 2026-12-09: randomized clusterings, real clocks, signed factor, Lemma 5; 2026-12-17: the remark after Theorem 2 with real clocks)
**Source:** Jiang & Wang, "Causal inference under network interference using a mixture of
randomized experiments", arXiv:2309.00141 v2, LaTeX `template.tex`:

- §3: Assumptions 1–2, Definition 1 and eq. (2) (cluster design, `τ̂_cb`), Lemma 1,
  Definitions 2–3 (mixed design, mixed estimator), eqs. (4a)–(4b);
- §4: Lemma 2 and eq. (5), Lemma 3, Corollary 1, eq. (6), eq. (7) (the greedy objective
  `S`), Lemma 4, Algorithm 1, Theorem 1, Definition 4 (cycle network), Theorem 2; §4.3
  (Lemma 5, regression adjustment) skimmed;
- §5: eq. (9), Lemma 6, Definition 6 (proper edge partitioning), Algorithm 2, Theorems 3–4;
  §6: Lemmas 7–9, eq. (10), Theorem 5;
- appendix (`\appendix`, rendered A.1–A.8): A.1 (Lemma 3), A.2 (Lemma 4), A.3 (Theorem 1),
  A.4 (Theorem 2), A.5–A.7 (Theorems 3–5), A.8 (Theorem 6, matchings), all in full.

Numbering is from the rendered HTML (checked by text search): lemmas, theorems, definitions
and equations each run on one counter through the paper, so the regression-adjustment lemma
of §4.3 is Lemma 5, the weight-invariant lemma is **Lemma 6**, the randomized expectation is
**eq. (9)**, and the matching theorem of A.8 is **Theorem 6**.

Read from: LaTeX source (`template.tex`; the 2026-12-09 follow-up and this review's outline are checked against it, the first 2026-09-30 reading used the rendered HTML).

**Method.**

- **Read by hand:** every statement listed above and the proofs in A.1–A.8.
- **Lean (M17):** paper-independent `lean/ClusterSel/MixedDesign.lean` (the design, arm
  estimators, weighted linear model with `φ₁ ≠ φ₀`, exact moments) and `MixedSplit.lean` (the
  design given the split, the project's estimator); paper-specific `JiangWang.lean` (Lemmas 1,
  2, 6, the variance lower-bound instance and the corrected lower bound, Corollary 1, the
  counterexamples to Theorems 1 and 4), `JiangWangUpper.lean` (Lemma 3, both halves),
  `JiangWangTheorem1.lean` (eq. (6), Lemma 4, Theorem 6, corrected Theorem 1),
  `JiangWangAlgorithm1.lean` (Theorem 1 for Algorithm 1's output, Lemma 7),
  `JiangWangAlgorithm2.lean` (Algorithm 2: Theorems 3–4, Lemma 8), `JiangWangCLT.lean`
  (eq. (10), Theorem 5), `JiangWangCycle.lean`
  (Theorem 2's counterexample), `JiangWangExtrapolation.lean` (the bridge to
  `clustersel.extrapolation`, and the project's estimator over the split). All build sorry-free
  with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`; checked with
  `#print axioms` on the main theorems, including every theorem added on 2026-10-01).
- **Numerical checks:** `cluster-randomization/tests/test_exact_jiang_wang.py` on branch `cluster-randomization` (107 tests, all pass) enumerates every
  coin of the mixed design (an arm flag and a coin per cluster, a coin per unit) in exact
  rationals at `q = 2/5`, `p = 1/3`. For `JiangWangUpper.lean` and `JiangWangTheorem1.lean`:
  `cov_armBlock` and `cov_bernUnit` as exact equalities, `var_tauC_le`, `var_tauB_le`,
  `deltaJW_le`, `deltaB_le` (5 units, signed directed weights, four clusterings,
  `γ ∈ {0, 1, −3/2}`; largest variance/bound ratio 0.43), and `exists_matching_var_tauM_le` on the
  greedy pair clustering for the same weights (`{01|23|4}`, `Δ = 4`, `ρ = 401/208`) and a
  6-cycle. Algorithm 1 is run in full (brute-force maximum weight matching, then the greedy
  merges) on four small graphs, where the merges do fire (`test_jw_theorem1_algorithm1`).

**Modeling choices.**

- *The design is a product of independent coins* on `Site C U` (`mixedDesign`): arm flag
  `W_c ~ Bern(q)`, cluster coin `K_c ~ Bern(p)`, unit coin `B_i ~ Bern(p)`; unit `i` takes
  `K_{c(i)}` if `W_{c(i)} = 1`, else `B_i`. This is Definition 2.
- *Weights are a matrix* `v : U → U → ℝ` with `vᵢⱼ = 0` off `𝒩ᵢ`; "no self-weights"
  (`vᵢᵢ = 0`) encodes `i ∉ 𝒩ᵢ`. `W = ∑ᵢⱼ vᵢⱼ` (`totW`), `W_in` its within-cluster part
  (`inW`), `ρ = W/W_in` (`jwRho`).
- *Separate spillovers.* `wlinOutcome v α β φ₁ φ₀` is
  `Yᵢ(z) = αᵢ + βᵢzᵢ + (φ₁zᵢ + φ₀(1 − zᵢ)) ∑ⱼ vᵢⱼzⱼ`; Assumption 1 is `φ₁ = φ₀ = γ`.
- *Bounded outcomes* are `|Yᵢ(z)| ≤ M`, weaker than Assumption 2's `0 < Y_L ≤ Y ≤ Y_M`;
  the lower half of Lemma 3 uses `0 ≤ L ≤ Yᵢ(z)` (`L = Y_L`).
- *The project's estimator* (`MixedSplit`, `tauCorr`) conditions on the split, normalizes each
  arm by its realized size and uses the arm cut shares `b_c`, `b_u`; Jiang & Wang's divides by
  the expected arm size (`nq`, `n(1 − q)`) and fixes `ρ` from the whole graph.

## Summary

  | Claim                                                                                             | Kind            | Verdict                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
  | ------------------------------------------------------------------------------------------------- | --------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
  | Lemma 1 (cluster-design bias `(γ/n)∑ vᵢⱼ1{c(i) ≠ c(j)}`)                                          | exact formula   | **True** (`gate_sub_E_tauHat_eq`, an instance of M12's `bias_linB`; `test_jw_lemma1_cluster_design`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     |
  | Lemma 2 (`τ̂_m` unbiased iff `ρ = W/W_in`)                                                         | exact formula   | **"If" true, and also for `φ₁ ≠ φ₀`** (`E_tauM_jwRho_eq_gate`, exact bias `bias_tauM_wlin`). **"Only if" needs `γ ≠ 0`** (`E_tauM_eq_gate_iff` with `φ̄ ≠ 0`; `E_tauM_eq_gate_of_no_spill`). The proof's `E[τ̂_b] = β̄` fails when `φ₁ ≠ φ₀` (`E_tauB_wlin`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
  | Lemma 3 (`Var τ̂_c = Θ(η/(qp(1−p)) + δ)`)                                                          | two-sided bound | **True** with explicit constants: `Y_L²η/(qp(1−p)) + γ²δ ≤ Var τ̂_c ≤ Y_M²η/(qp(1−p)) + γ²δ` for `0 ≤ Y_L ≤ Y ≤ Y_M` (`var_tauC_bounds`, from `var_tauC_ge`, `var_tauC_le`, `var_tauC_eq`, `cov_armBlock`; `test_jw_lemma3_lower_half`, `test_var_arms_upper_bounds`, `test_cov_armBlock_and_bernUnit`). A.1's argument for the lower half does not work as written (§2)                                                                                                                                                                                                                                                                                                                                                             |
  | **Corollary 1** (`Var τ̂_b = Θ(1/(n(1−q)p(1−p)))`)                                                 | bound           | **False.** One cluster gives `Var τ̂_b ≥ q/(1−q)` for every `n` (`var_tauB_single_cluster`, `not_var_tauB_le_inv_n`; `test_corollary1_counterexample_single_cluster`). Corrected: `Var τ̂_b ≤ M²η/((1−q)p(1−p)) + γ²δ_b` (`var_tauB_le`; `test_var_arms_upper_bounds`)                                                                                                                                                                                                                                                                                                                                                                                                                                                            |
  | Eq. (6) (`Var τ̂_m ≤ (\|ρ\|sd_c + \|1−ρ\|sd_b)² ≤ 2ρ²Var τ̂_c + 2(1−ρ)²Var τ̂_b`) | inequality | **True**, both inequalities (`Var_linear_le_sq`, the Cauchy-Schwarz step, and `var_tauM_le_two`) |
  | Lemma 4 (`δ ≤ max_k \|C_k\|/n`)                                                                   | bound           | **True** (`deltaJW_le`); also `δ_b ≤ 1/n` (`deltaB_le`), `η ≤ s/n` (`eta_le`; `test_jw_lemma4_delta_bounds`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
  | **Theorem 6** (A.8: a matching carries `≥ W/(2d)`) | combinatorial | **False with the paper's `d = maxᵢ\|𝒩ᵢ\|`** (out-degree): on the directed star `d = 1`, `W = n`, and every clustering into pairs has `W_in ≤ 2` (`totW_starW_gt_two_mul_inW`; `test_theorem6_star_counterexample`). **Corrected** with `Δ` counting interacting units in either direction, by a greedy argument (`exists_matching`, `exists_pair_clustering`; `test_jw_theorem1_corrected`). Same defect as Theorem 1, now treated the same way |
  | **Theorem 1** (`Var τ̂_m = O(d²/(np(1−p)))`, `d = maxᵢ\|𝒩ᵢ\|`)                                     | upper bound     | **False with the paper's `d`** (out-degree): on a directed star every clustering has `Var τ̂_m ≥ 1/(qp(1−p))` with `d = 1` (`star_var_ge`, `not_var_tauM_le_outdeg_sq`; `test_star_*`). **Corrected** with `Δ` = interacting units in either direction, for the pair clustering: `Var τ̂_m ≤ Δ²(16M²/(q(1−q)) + 6γ²)/(np(1−p))` (`exists_matching_var_tauM_le`; `test_jw_theorem1_corrected`)                                                                                                                                                                                                                                                                                                                                                 |
  | Theorem 2, step 1 (`Var τ̂_m ≥ ρ²Var τ̂_c` for the constant instance)                               | exact formula   | **True**, exactly `ρ²η/(qp(1−p)) + (1−ρ)²/(n(1−q)p(1−p))` (`var_tauM_const`, `var_tauM_const_ge`; `test_var_tauM_const`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | **Theorem 2** (`Ω(min{κd, d²/κ}/(np(1−p)))` under any clustering; `Ω(d^1.5)` at `κ = √d`)         | lower bound     | **False.** Clique clusters on the `(d, κ)`-cycle give `O(d/(np(1−p)))` (`var_cliqueClus_le`, `exists_cycle_var_tauM_lt`; `test_theorem2_counterexample`, `test_theorem2_ratio_goes_to_zero`). Step (2-a) of the proof is wrong. Corrected lower bound `ρ²η ≥ δW²/n³` (`rho_sq_eta_ge`; `test_corrected_lower_bound`), so `Var τ̂_m ≥ δ/(nqp(1−p))` when `W = n` (`var_tauM_const_ge_delta_n`; `test_corrected_lower_bound_variance`). The remark that it covers randomized clusterings fails already for deterministic clusterings (point mass, `exists_cycle_var_tauM_mix_lt`); it is not refuted for weight-invariant randomizations (Lemma 6's class), where only the weaker corrected bound is proved: `Var τ̂_m ≥ δW²/(n³qp(1−p))` whenever `ρE[W_in] = W` (`var_tauM_mix_ge`; for Algorithm 2 with integer rates, `var_tauM_partCluster_ge`, and with the paper's real exponential clocks for any positive eigenvector, `var_tauM_partClusterR_ge`; §8)                                                                                                                                                                                                                                                                                                  |
  | Eq. (9), the remark before Lemma 6, and Lemma 6 (randomized clusterings; `P(c(i) = c(j)) = 1/ρ` ⇔ unbiased for all weights) | exact formula | **True** (`bias_randomized`, `E_tauM_eq_gate_of_pr_same`; `test_jw_lemma6_randomized_clusterings`). The "only way" remark: if one `ρ` is unbiased for every weight matrix Assumption 1 admits on `E` and some `γ ≠ 0`, then `ρ ≥ 1` and `P = 1/ρ` on every edge (`rho_pr_same_of_weightInvariant`, one-edge weights; `test_remark_before_lemma6_single_edge`) |
  | Theorem 1 for Algorithm 1's output (maximum weight matching, then merges lowering `S`)            | upper bound     | **True with `Δ` and nonnegative weights.** A maximum weight matching has `ρ ≤ 2Δ` (`maxMatching_totW_le`); with the corrected arm bounds and `ρ ≥ 1/2`, `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)S/(p(1−p))` (`var_tauM_le_jwS`); so every clustering with `S` at most the matching's has `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)Δ²(8/q + 2 + 4/(1−q))/(np(1−p))` (`var_tauM_le_of_matching`; `test_jw_theorem1_algorithm1`). Signed weights: `\|ρ\| ≥ W/n`, so `Var τ̂_m ≤ (2M²(1 + (1+n/W)²q/(1−q)) + 4γ²)Δ²(8/q+2+4/(1−q))/(np(1−p))` (`var_tauM_le_jwS_signed`, `var_tauM_le_of_matching_signed`; `test_jw_theorem1_algorithm1_signed`, instances with `ρ = 1/3` and `−4/5`): `O(Δ²)` when `W = Θ(n)`. **The factor is needed for the theorem as stated** (every clustering with `S ≤ S(matching)`): with `W = 1/8`, `Δ = 2`, `M = 2`, `γ = 0`, `q = p = 1/2`, `Var τ̂_m ≥ 3/16` for every `n` (`var_tauM_signed_unbounded`). That clustering is not an output of the merge loop; for actual outputs the question is open in Lean, with exact numerical evidence that the factor is needed (`n·Var` grows on a signed cycle; §8) |
  | Theorem 3 (Algorithm 2 with `ρ = λ*` is unbiased) | exact | **True** for connected networks, the paper's standing assumption (§3.1): `M` is irreducible (`isIrreducible_incM`), so by Perron-Frobenius (TauCeti) every nonzero nonnegative eigenvector is positive and its eigenvalue is the largest (`pos_of_incM_eigen`, `norm_le_of_incM_eigen`), and `E_tauM_partClusterR_eq_gate_of_connected` gives unbiasedness with real exponential clocks (`race_prob`, `Pr_sameCluster_real`). Also for integer rates (`E_tauM_partCluster_eq_gate`) and for any positive eigenvector of a possibly reducible `M` (`E_tauM_partClusterR_eq_gate`; witness with `λ = 1 + √2`, `E_tauM_partClusterR_path4`). **Finding (minor):** §3.1's "without loss of generality, we assume the graph is connected" is not WLOG for a single `ρ`: components with different Perron roots admit no common `ρ` and no positive eigenvector (§5) |
  | **Theorem 4** (`Var τ̂_m = O(d³/(np(1−p)))` under Algorithm 2) | upper bound | **False with the paper's `d`.** Directed star: `d = 1`; with `ρ = n − 1`, `Var τ̂_m ≥ (n−1)²/(nqp(1−p))` under every clustering (`star_var_rho_ge`, `not_var_tauM_le_outdeg_cube`; `test_theorem4_counterexample_star`). That `ρ = n − 1` is Algorithm 2's `λ*` on the star (the finest proper partition has every part containing the hub, so `M` is all ones) is shown by hand, not in Lean; the trivial one-part partition is also proper and gives `ρ = 1`, `η = 1`, again a non-vanishing variance. (A6) needs `d` to bound in-degrees too. A.6 also cites Corollary 1. **Corrected** with `Δ`, parts of at most `s` units spanned by their edges, integer clock rates: `Var τ̂_m ≤ (2s³Δ²M²/(q(1−q)) + 4s³Δ²γ² + s⁴Δ³γ²)/(np(1−p))` (`var_tauM_partCluster_le`, via `var_condMean_partCluster_le`; exact enumeration over all rankings) |
  | **Eq. (10)** (`τ̂_m` as one sum with coefficient `2(2ρw̃ − ρ − w̃ + 1)`) | identity | **False for `q ≠ 1/2`** (the paper's `q` is general; §7 uses `q = 0.9`): the printed coefficient holds only at `q = 1/2` (`coefM_half`). **Corrected**: the coefficient is `ρw̃/q + (1−ρ)(1−w̃)/(1−q)` (`tauM_eq_sum`; `test_eq10_needs_q_one_half`, `test_eq10_general_q_and_dependency_count`) |
  | Theorem 5 (CLT under Algorithm 1 with `d⁸/n → 0` or Algorithm 2 with `d¹²/n → 0`)                 | asymptotic      | **Proof needs `Δ`**: `D = O(d²)` (A.7) fails on the directed star (`D = n − 1`, `d = 1`). **Corrected, fixed clustering** (condition (1)): with `ρₙ ≥ 1`, bounded outcomes, clusters `≤ s`, `(Δₙ+1)⁸/n → 0` and `sd(√n τ̂_m/ρₙ) ≥ σ_min > 0`, `(τ̂_m − Eτ̂_m)/sd ⇒ N(0,1)` (`tendsto_cdf_tauM_std`, dependency count `s(Δ+1)²` `card_depM_le`, via `Deps.stein_cdf_clt_of_depGraph_growing`). Condition (2), Algorithm 2's random clustering: **a conditional version only**, standardized by the mean and sd given the clustering, with Rinott's Kolmogorov bound, the fixed-cluster rate `(Δₙ+1)⁸/n → 0`, a conditional sd floor for every clustering and integer rates (`kolmogorov_tauM_randomized`, `tendsto_cdf_tauM_partCluster`; §8). It is centred at `E[τ̂_m | clustering]`, not the TTE, so it gives no confidence interval; the paper's unconditional statement is not formalized                                                                                                                                                                                                                                                                    |
  | Lemmas 7–8 (plug-in variance bounds) | bounds | **As printed, not established** (Lemma 7's `Var̂(τ̂_b) = O(1/n)` is Corollary 1; doubled square root; the printed `δ` lacks `γ²`, and Lemma 8 writes `(Y_M − Y_L)` where the proof gives `γ`, which is not bounded by `Y_M − Y_L` when row sums are small). A failure of Lemma 7's bound for a general clustering (`W = 0`, `W_in ≠ 0`, so `ρ = 0`, and large clusters) is shown by hand only (§5). **Corrected:** `Var τ̂_m ≤ (\|ρ\|√V̂_c + \|1−ρ\|√V̂_b)²` with `V̂_c = M²η/(qp(1−p)) + γ²δ`, `V̂_b = M²η/((1−q)p(1−p)) + γ²δ_b`, no inner root (`var_tauM_le_arm_bounds`, via Cauchy–Schwarz `Var_linear_le_sq`); Lemma 8 for Algorithm 2 adds `γ²λs³Δ²/n` (`var_tauM_partCluster_le_arms`; `test_jw_lemma7_corrected`, `test_jw_lemma8_corrected`) |
  | Lemma 5 (regression adjustment, Chin)                                                             | cited           | **Ill-posed as printed**: OLS is undefined on the all-control assignment (`regMatrix_allControl_singular`), and condition (3) conditions on the `Xᵢ` only. **Corrected**: with `DᵀD` invertible on every assignment and `E[εᵢ1{D = M}] = 0` for every design matrix `M`, `E[β̂ + γ̂w̄] = β + γw̄`, without condition (2) (`E_tauRg_eq`, `ols_unbiased`; §8). Vacuous for the paper's designs, which put mass on singular assignments; it applies to designs supported on full-rank assignments (`E_tauRg_eq_random3`)                                                                                                                                                                                                                                                                                                       |
  | Lemma 9 (Ross 2011, Thm 3.6 as cited) | cited | **False as printed**, with `D` counting pairwise dependence: the `2^k − 1` parities of `k` signs are pairwise independent (`D = 1`) but sum to `∏(1+εᵢ) − 1`, so the Wasserstein distance stays near `√(2/π)` while the bound is `O(1/√n)` (by hand; `test_lemma9_pairwise_reading_fails_parity_family`, violated from `k = 6`). **Proved** for a dependency graph (independence across non-adjacent sets, which A.7 has) and unit variance, with `√8` for `√28` (`w1_stdNormal_of_dependencyGraph_fourthMoment`, ported from PaperLib) |
  | Project: `ρ = 1/(1 − b_n)`, `τ̂_m = τ̂_c + (ρ − 1)(τ̂_c − τ̂_b)`                                      | bridge          | **True** without isolated units (`jwRho_graphWeights`, `tauM_eq_extrapolation`, `jw_unbiased_linearOutcome`; `test_bridge_rho_is_one_over_one_minus_bn`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | Project: `τ̂_corr` unbiased "in expectation over the split" (`clustersel.extrapolation` docstring) | claimed         | **False with heterogeneous direct effects.** Two clusters of two units, no isolated units, a uniform split: `E[τ̂_corr] = GATE + 1/4`, even without interference (`tauCorr_split_biased`, `tauCorr_split_ne_gate`; `test_corrected_estimator_biased_over_split`)                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
  | Project: `φ₁ ≠ φ₀`                                                                                | claimed new     | **True, and needs no change to Jiang & Wang's `ρ`** (`jw_unbiased_linearOutcome`). Given the split: `E[τ̂_arm] = GATE_arm − φ̄ b_arm` (`E_armHT_het`), `E[τ̂_corr] = (1+k)GATE_c − kGATE_u` (`E_tauCorr`), unbiased with a homogeneous direct effect (`E_tauCorr_homogeneous`)                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
  | Project: exact variance `(1+k)²V_c + k²V_u`                                                       | claimed new     | **True given the split when no edge crosses it** (`var_tauCorr_no_cross`, via `cov_arms_eq_zero`); otherwise a cross term `−2k(1+k)Cov` (`var_tauCorr`; `test_corrected_variance_and_cross_arm_covariance`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
  | Project: optimal arm split `f* = √a/(√a + k)`                                                     | claimed new     | **True** for the working model `V_c = s₀²DE/f`, `V_u = s₀²/(1−f)` (`optimal_cluster_share`, `split_objective_ge`, `split_objective_at_opt`); the model itself is not derived                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
  | Project: break-even bias/SE `r*`                                                                  | claimed new     | **True** for the same model (`breakeven_iff`, `breakeven_nonneg`; `test_optimal_split_and_breakeven`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |

## Paper outline

```yaml
estimand: "TTE = E[mu(1) - mu(0)], mu(z) = (1/n) sum_i Y_i(z); under Assumption 1 it equals bar-beta + gamma W / n with W = sum_i sum_{j in N_i} v_ij (potential outcomes fixed, expectation over the assignment only)"
settings:
  fixed-clustering:
    random: "the assignment z only, through the mixed design: one arm flag W_k ~ Bernoulli(q) per cluster, then one shared coin per cluster-arm cluster and independent unit coins per Bernoulli-arm cluster, all Bernoulli(p)"
    fixed: "the potential-outcome parameters (alpha_i, beta_i, gamma, v_ij), the network, the clustering {C_1, ..., C_m}, and the constants rho, p, q"
    law: "Definition 2 (mixed randomization design); Definition 1 is the cluster-only design"
    results: ["Lemma 1", "Lemma 2", "Lemma 3", "Corollary 1", "Equation (6)", "Lemma 4", "Theorem 1", "Theorem 2", "Equation (10)", "Lemma 7"]
  randomized-clustering:
    random: "the clustering (drawn from a finite family, or by Algorithm 2's exponential clocks) and, independently, the mixed-design assignment given the clustering"
    fixed: "the potential-outcome parameters, the network, the proper edge partitioning, rho, p, q"
    law: "clustering drawn first, independently of the assignment coins; the weights v_ij are not used by the clustering algorithm in the weight-invariant case"
    results: ["Equation (9)", "Remark before Lemma 6", "Lemma 6", "Theorem 3", "Theorem 4", "Lemma 8", "Remark after Theorem 2"]
  asymptotic:
    random: "the assignment (and the clustering under condition (2) of Theorem 5)"
    fixed: "a sequence of networks of growing size n with fixed p and q, maximum cluster size O(1), potential outcomes bounded"
    law: "convergence in distribution as n grows, d^8/n -> 0 (condition 1) or d^12/n -> 0 (condition 2)"
    results: ["Theorem 5", "Lemma 9"]
  combinatorial:
    random: "nothing"
    fixed: "a weighted directed graph, its edge weights, and its maximum degree d"
    law: "deterministic statement about matchings and clusterings"
    results: ["Theorem 6", "Algorithm 1"]
  regression:
    random: "the assignment, under an unspecified design (Bernoulli, cluster or mixed)"
    fixed: "the network, the weights v_ij, the error terms as functions of the assignment"
    law: "OLS fit of Y_i on (1, z_i, sum_j v_ij z_j) across the n units"
    results: ["Definition 5", "Lemma 5"]
  simulation:
    random: "random geometric graphs, weights, parameters and assignments"
    fixed: "p = 0.5, q = 0.9, 10,000 replications"
    law: "Section 7 test instances"
    results: ["Section 7"]
results:
  - label: "Assumption 1"
    kind: "assumption"
    source: "own"
    statement: |
      We assume that
      the outcome function $Y_i(\BFz)$ of unit $i$ is given by
      \begin{equation}
      Y_i(\BFz)=\alpha_i+\beta_iz_i+\gamma\sum_{j\in \mathcal{N}_i}v_{ij}z_j,\quad\forall i\in V,
      \end{equation}
      where $\alpha_i$, $\beta_i$, $\gamma$, and $v_{ij}$'s are fixed constants, $\sum_{j\in \mathcal{N}_i}|v_{ij}|\le 1,\;\forall i\in V$ and $\sum_i\sum_{j\in \mathcal{N}_i} v_{ij}\ge 0$.
    inherits: []
    depends_on: []
    readings:
      - choice: "Whether i belongs to N_i, and what N_i means in the directed graph"
        reading: "i is not in N_i (no self-weight, v_ii = 0), and j in N_i means unit i's outcome depends on z_j, so d = max_i |N_i| counts the units that affect i (out-neighbours of i in the paper's graph)"
        evidence: "Section 4.3 states that N_i does not include i; Section 3.1 defines the directed edge (i,j) as i being affected by j, and Section 4.2 defines d := max_i |N_i|"
      - choice: "Sign of the weights"
        reading: "the v_ij may be negative; only the row condition (absolute row sums at most 1) and a nonnegative total sum_i sum_j v_ij are imposed"
        evidence: "Assumption 1 states absolute values in the row bound but not in the total sum; Section 7 draws weights from U(-1/r, 2/r)"
  - label: "Assumption 2"
    kind: "assumption"
    source: "own"
    statement: |
      There exist positive constants $Y_L$ and $Y_M$ such that $Y_L\le Y_i(\BFz)\le Y_M$ for all $i \in V$ and all $\BFz \in \{0,1\}^n$.
    inherits: []
    depends_on: []
    readings: []
  - label: "Definition 1"
    kind: "definition"
    source: "own"
    statement: |
      Let $p\in(0,1)$ be the treatment probability. Under cluster-based randomized design, each unit's treatment is a Bernoulli random variable, i.e., $z_i\sim$ Bernoulli($p$) for all $i \in V$. Moreover, for $i\ne j$, the correlation coefficient of $z_i$ and $z_j$ is $\text{corr}(z_i,z_j)=\boldsymbol{1}\{c(i)=c(j)\}$. The difference-in-means estimator for the TTE in cluster-based design (denoted by the subscript \emph{cb}) is
      \begin{equation}
      \hat\tau_{cb}=\frac{1}{n}\sum_{i=1}^n \left(\frac{z_i}{p}-\frac{1-z_i}{1-p}\right)Y_i(\BFz).
      \end{equation}
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "What the correlation condition determines"
        reading: "all units of a cluster share one Bernoulli(p) coin and different clusters use independent coins"
        evidence: "corr(z_i, z_j) = 1 forces equality of Bernoulli variables, and the proof of Lemma 1 uses only E[t_i z_j] = 1{c(i) = c(j)}"
  - label: "Definition 2"
    kind: "definition"
    source: "own"
    statement: |
      The mixed randomization design is generated as follows:
      \begin{enumerate}
      \item Let ${C_1, C_2, \dots, C_m }$ be a set of clusters forming a partition of the network $G(V, E)$. Let $\BFW \in {0,1}^m$ be a random vector indicating the assignment of each cluster to either the cluster-based or Bernoulli design. Specifically, $W_j = 1$ implies that cluster $C_j$ follows the cluster-based design, while $W_j = 0$ implies that cluster $C_j$ follows the Bernoulli design. The variables $W_j$ are i.i.d.\ Bernoulli random variables with mean $q$ ($\forall j \in [m]$). Let $\tilde{\BFw} \in {0,1}^n$ represent the corresponding unit-level assignment, where $\tilde{w}_i = W_{c(i)}$ for all $i \in V$.
      \item For cluster $C_j$, $j\in [m]$: if $W_j = 1$, assign all the units in this cluster treatment $z_i = 1$ with probability $p$, and assign all the units treatment $z_i = 0$ with probability $1-p$. If $W_j = 0$, assign treatment to the units in cluster $C_j$ by i.i.d.\ Bernoulli variables with mean $p$.
      \end{enumerate}
    inherits: []
    depends_on: ["Definition 1"]
    readings:
      - choice: "Independence of the two stages"
        reading: "the arm flags W_j, the cluster coins and the unit coins are all mutually independent"
        evidence: "the text says the randomization decisions in the two stages are independent; the proofs multiply expectations across clusters"
  - label: "Definition 3"
    kind: "definition"
    source: "own"
    statement: |
      Under the mixed randomization design in Definition 2, we call $\hat\tau_m$ the mixed estimator if $\hat\tau_m :=\rho\hat\tau_c+(1-\rho)\hat\tau_b$, where $\hat\tau_c$ and $\hat\tau_b$ are defined by
      \begin{align}
          \hat\tau_{c}&=\frac{1}{nq}\sum_{i=1}^n \tilde{w}_{i}\left(\frac{z_i}{p}-\frac{1-z_i}{1-p}\right)Y_i(\BFz),\\
          \hat\tau_{b}&=\frac{1}{n(1-q)}\sum_{i=1}^n (1-\tilde{w}_{i})\left(\frac{z_i}{p}-\frac{1-z_i}{1-p}\right)Y_i(\BFz),
      \end{align}
      and $\rho$ is a value specified before the experiment begins.
    inherits: []
    depends_on: ["Definition 2"]
    readings:
      - choice: "Normalisation of the arm estimators"
        reading: "divide by the expected arm sizes nq and n(1-q), not by the realised arm sizes"
        evidence: "equations (4a) and (4b) print nq and n(1-q), and the proof of Lemma 2 takes E[tau_b] = bar-beta with these divisors"
  - label: "Lemma 1"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption \ref{ass: linear model} and the cluster-based design in Definition \ref{def:cbr}, the estimator $\hat\tau_{cb}$ defined in Eq~\eqref{eq: cbr formula} has bias
      \begin{align}
      \text{TTE}-\E[\hat\tau_{cb}]=\frac{\gamma}{n}\sum_{i=1}^n\sum_{j\in \mathcal{N}_i}v_{ij}\boldsymbol{1}\{c(i)\ne c(j)\}.
      \end{align}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 1"]
    readings: []
  - label: "Lemma 2"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption \ref{ass: linear model} and the mixed randomization design, the estimator in Definition \ref{def: the mixed estimator} is unbiased if and only if
      \begin{align}
      \rho := \frac{\sum_{i=1}^n \sum_{j\in \mathcal{N}_i} v_{ij}}{\sum_{i=1}^n \sum_{j\in \mathcal{N}_i} v_{ij} \boldsymbol{1}\{c(i)=c(j)\}}.
      \end{align}
    inherits: ["Assumption 1"]
    depends_on: ["Definition 2", "Definition 3"]
    readings:
      - choice: "Quantifier in 'unbiased if and only if'"
        reading: "for the given parameters with gamma != 0 and a nonzero denominator (W_in != 0), E[tau_m] = TTE holds exactly when rho equals the displayed ratio"
        evidence: "the proof ends with 'equals the TTE if and only if (5)', dividing by gamma and by the denominator; with gamma = 0 every rho is unbiased"
  - label: "Lemma 3"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{ass: linear model} and \ref{ass: bounded outcomes}, and the mixed randomization design, the estimator defined in Eq~\eqref{eq: cluster-based arm estimator} has the following worst-case variance bound:
      \[
      \Var(\hat\tau_c) = \Theta\left(\frac{\eta}{qp(1-p)} + \delta \right),
      \]
      where
      \begin{align*}
      \eta := \frac{1}{n^2} \sum_{k=1}^m |C_k|^2,\quad
      \delta := \frac{1}{n^2} \sum_{1\leq k \ne l \leq m} \left(\sum_{i\in C_k} \sum_{i' \in \mathcal{N}_i \cap C_l} v_{ii'} \right) \left(\sum_{j \in C_l} \sum_{j' \in \mathcal{N}_j \cap C_k} v_{jj'} \right).
      \end{align*}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 2"]
    readings:
      - choice: "What the constants in Theta may depend on"
        reading: "two-sided bounds c*(eta/(q p (1-p))) + gamma^2 delta <= Var <= C*(eta/(q p (1-p))) + gamma^2 delta, with c and C depending only on Y_L and Y_M, not on n, the clustering or the network; gamma is a fixed nonzero constant and delta may be negative"
        evidence: "the proof's third term equals gamma^2 delta exactly, and delta is a signed double sum that is not bounded below by zero when the weights have both signs"
  - label: "Corollary 1"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{ass: linear model} and \ref{ass: bounded outcomes}, and the mixed randomization design, the estimator defined in Eq~\eqref{eq: Bernoulli arm estimator} has the following worst-case variance bound:
      \[
      \Var(\hat\tau_b) = \Theta\left(\frac{1}{n(1-q)p(1-p)}\right).
      \]
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 3", "Definition 2"]
    readings:
      - choice: "Which clusterings the corollary covers"
        reading: "every partition {C_k} of the mixed design (the arm flags W_k are drawn per cluster), with constants that do not depend on the partition"
        evidence: "the statement says 'the mixed randomization design' with no restriction on the clusters, and Appendix A.3 applies it to the clusters of a maximum weight matching and their merges"
  - label: "Equation (6)"
    kind: "result"
    source: "own"
    statement: |
      By the Cauchy--Schwarz inequality, $|\Cov(\hat\tau_c,\hat\tau_b)| \leq \sqrt{\Var(\hat\tau_c) \Var(\hat\tau_b)}$, so
      \begin{align}
      \Var(\hat\tau_m) \leq (|\rho|\sqrt{\Var(\hat\tau_c)} + |1-\rho|\sqrt{\Var(\hat\tau_b)})^2 \leq 2\rho^2 \Var(\hat\tau_c) + 2(1-\rho)^2 \Var(\hat\tau_b).
      \end{align}
    inherits: []
    depends_on: ["Definition 3"]
    readings:
      - choice: "A chain of two inequalities"
        reading: "the equation asserts both inequalities, for any fixed real rho"
        evidence: "both are printed in one display and the text uses the first in Lemma 7 and the second in Theorem 1's proof"
  - label: "Lemma 4"
    kind: "result"
    source: "own"
    statement: |
      We have the following bound for $\delta$ (defined in Lemma~\ref{lemma: cluster-based variance}):
      \[
      \delta \le \tilde{\delta} = \frac{\max_{k\in[m]} |C_k|}{n}.
      \]
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 3"]
    readings: []
  - label: "Equation (7)"
    kind: "definition"
    source: "own"
    statement: |
      \begin{align}
          S(\rho,\eta,\delta) = \frac{\rho^2\eta}{q} + \rho^2\delta p(1-p) + \frac{(1-\rho)^2}{n(1-q)}.
      \end{align}
    inherits: []
    depends_on: ["Lemma 3", "Corollary 1", "Equation (6)"]
    readings: []
  - label: "Algorithm 1"
    kind: "definition"
    source: "own"
    statement: |
      Input: a graph $G(V,E)$. Output: a clustering $\{C_1,C_2,\ldots\}$ of the graph.
      1. Find a maximum weight matching $M = \{(i_1,j_1), (i_2,j_2), ..., (i_m,j_m)\}$ of the graph $G$ using the weights $v_{ij}$ in Eq~\eqref{eq:interference model}.
      2. Initialize the clusters: $\BFC \leftarrow M$.
      3. For any $k \in [n]$ such that $\nexists j \in \mathcal{N}_k$ with $(k,j) \in M$ or $(j,k) \in M$: $\BFC \leftarrow \BFC \cup \{\{k\}\}$.
      4. While $\max_{C_{k_1}, C_{k_2} \in \BFC, k_1 \ne k_2} \Delta S_{\BFC}(C_{k_1}, C_{k_2}) > 0$: let $(C_k, C_l)$ be the argmax and set $\BFC \leftarrow \BFC / \{C_k, C_l\} \cup \{C_k \cup C_l\}$.
      5. Return $\BFC$.
    inherits: ["Assumption 1"]
    depends_on: ["Equation (7)"]
    readings:
      - choice: "Matching in a directed graph with signed weights"
        reading: "a matching is a set of vertex-disjoint unordered pairs {i,j} whose weight is v_ij + v_ji, and edges of negative weight may be left out"
        evidence: "Appendix A.3 deduces rho <= 2d from the matching's weight via the within-cluster sum, which counts both directions of a matched pair"
  - label: "Theorem 6"
    kind: "result"
    source: "own"
    statement: |
      For a graph $G(V, E)$ with the edge weights $\{v_{ij}\}_{(i,j) \in E}$ and the maximum degree $d$, the sum of weights in a maximum weight matching is at least $(\sum_{i\in V}\sum_{j\in \mathcal{N}_i}v_{ij})/{2d}$.
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "What 'maximum degree d' means in a directed graph"
        reading: "d := max_i |N_i| of Section 4.2, the number of units that affect a unit (out-neighbours in the paper's directed graph), as in Theorem 1"
        evidence: "the appendix theorem has no local definition of d, its conclusion sums over N_i, and Appendix A.3 applies it with the d of Section 4.2 ('Throughout the paper, we use d := max_i |N_i| to denote the maximum degree of the network'). Read this way it fails on the directed star (d = 1, W = n, a matching carries at most 2), the example that refutes Theorem 1, so both are graded corrected. The proof's decomposition into at most 2d matchings needs d to bound the undirected degree, which is the repair (Delta)"
      - choice: "The weight of a matching"
        reading: "the within-cluster weight sum_i sum_j v_ij 1{c(i) = c(j)} of the pair clustering the matching defines, i.e. the sum over matched pairs of v_ij + v_ji"
        evidence: "Appendix A.3 turns this theorem into rho <= 2d by reading it as a bound on the within-cluster sum"
  - label: "Theorem 1"
    kind: "result"
    source: "own"
    statement: |
      Under Assumptions~\ref{ass: linear model}--\ref{ass: bounded outcomes} and the mixed randomization design, the variance of the mixed estimator $\hat\tau_m$ using the clustering from Algorithm \ref{alg: greedy algorithm} is upper bounded by $O\left(\frac{d^2}{np(1-p)}\right)$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Algorithm 1", "Theorem 6", "Equation (6)", "Lemma 3", "Corollary 1", "Lemma 4", "Equation (7)"]
    readings:
      - choice: "The degree d"
        reading: "d := max_i |N_i|, the largest number of units that affect one unit"
        evidence: "the sentence 'Throughout the paper, we use d := max_i |N_i| to denote the maximum degree of the network' immediately precedes the theorem"
      - choice: "Constants hidden in O and the role of q"
        reading: "the constant may depend on q, Y_M, Y_L and gamma but not on n, d or p; q is a fixed constant"
        evidence: "the text just before the theorem fixes q as a constant; the abstract writes the bound with p and (1-p) explicit"
  - label: "Definition 4"
    kind: "definition"
    source: "own"
    statement: |
      We call a network $(d,\kappa)$-cycle with $1 \leq \kappa \leq d$ if each unit $i \in [n]$ is connected to the units indexed by $\{(i\pm 1)\mod n, (i\pm 2)\mod n, ..., (i\pm (\kappa-1))\mod n \}$ and $\{(i\pm \kappa)\mod n, (i\pm 2\kappa)\mod n, ..., (i\pm d\kappa)\mod n \}$.
    inherits: []
    depends_on: []
    readings:
      - choice: "Size of n relative to d and kappa"
        reading: "the definition is read literally for every n, with neighbour sets taken as sets (coinciding residues merge); the intended case is n > 2 d kappa"
        evidence: "the definition imposes no relation between n, d and kappa; the degree claim 'at most 2(d + kappa)' only needs the neighbour set to have at most that many elements"
  - label: "Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Consider a $(d,\kappa)$-cycle network whose potential outcomes are given by model~\ref{eq:interference model} with parameters $\alpha_i = 1$, $\beta_i = 0$ for all $i \in [n]$, $\gamma = 0$, and $v_{ij} = |\mathcal{N}_i|^{-1}$ for all $(i,j) \in E$.
      Then under any clustering algorithm, the estimator $\hat\tau_m$ in the mixed design (Definition~\ref{def: mixed randomization design}) satisfies
      \[
      \Var(\hat\tau_m) = \Omega\left(\frac{\min\{\kappa d, d^2/\kappa\}}{np(1-p)}\right).
      \]
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Definition 4", "Definition 2", "Lemma 2", "Lemma 3"]
    readings:
      - choice: "Which rho"
        reading: "rho is the unbiasing value of Eq (5), W/W_in, of the chosen clustering"
        evidence: "with gamma = 0 every rho is unbiased, but the proof writes rho^2 eta and bounds it through the within-cluster edge count, which is W/W_in; the design cannot know gamma = 0 in advance"
      - choice: "Uniformity of the constant in Omega"
        reading: "one constant c > 0 works for every n, d, kappa with 1 <= kappa <= d and every clustering, uniformly in d and kappa"
        evidence: "the text sets kappa = sqrt(d) and concludes Omega(d^1.5) for 'general networks with maximum degree d'"
      - choice: "'Any clustering algorithm'"
        reading: "every fixed partition of the units into clusters"
        evidence: "the proof bounds rho^2 eta over arbitrary cluster sizes t_1, ..., t_m; randomized clusterings are addressed by the separate sentence after the theorem"
  - label: "Remark after Theorem 2"
    kind: "result"
    source: "own"
    statement: |
      Notice that the lower bound in Theorem~\ref{The: lower bound cycle graph} holds even when using \emph{randomized} clusters, which will be studied in Section~\ref{sec: unknown interfernece}.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Theorem 2", "Equation (9)", "Lemma 6"]
    readings:
      - choice: "Which randomized clusterings"
        reading: "the narrow reading is the weight-invariant class of Section 5 (P(c(i) = c(j)) = 1/rho on every edge, rho E[W_in] = W); the broad reading is any distribution over clusterings with rho set for unbiasedness, which includes point masses"
        evidence: "the sentence points to Section 5, which studies the weight-invariant class; it does not rule out the broad class, and the claim 'holds even when' is a statement about every randomized clustering the design may use. The text does not settle which is meant, and the answer changes whether the remark is refuted (broad) or only left unproved (narrow)"
  - label: "Definition 5"
    kind: "definition"
    source: "own"
    statement: |
      The regression adjustment estimator $\hat\tau_{rg}$ is constructed through the following process: Fit an ordinary least squares (OLS) regression model for $Y_i$, $i \in [n]$, over covariates $(z_i, \sum_{j \in \mathcal{N}_i} v_{ij} z_j)$, $i \in [n]$, and obtain the estimated linear model:
      \[
      Y_i \approx \hat\alpha + \hat\beta z_i + \hat\gamma \sum_{j \in \mathcal{N}_i} v_{ij} z_j.
      \]
      Then use the coefficients to construct an estimator for the TTE, written as
      \[
      \hat\tau_{rg} = \hat\beta + \hat\gamma \sum_{j \in \mathcal{N}_i} v_{ij}.
      \]
    inherits: ["Assumption 1"]
    depends_on: []
    readings:
      - choice: "The free index i in the last display"
        reading: "tau_rg = beta-hat + gamma-hat * w-bar with w-bar = (1/n) sum_i sum_j v_ij"
        evidence: "the estimand is the TTE, which is bar-beta + gamma W/n under Assumption 1 (Lemma 2's proof), so the coefficient on gamma-hat must be the average total weight; the printed index i is not bound by any quantifier"
  - label: "Lemma 5"
    kind: "result"
    source: "cited: Chin (2019), Lemma/Theorem on unbiasedness of regression adjustment (not checked against the source, which is not in the repository)"
    statement: |
      The estimator defined in Definition \ref{def: regression adjustment} is unbiased if the following conditions hold:
      \begin{enumerate}
      \item The data-generation process is $Y_i = \alpha + \beta z_i + \gamma X_i(\BFz) + \epsilon_i$, where $X_i(\BFz) = \sum_{j \in \mathcal{N}_i} v_{ij} z_j$ is the covariate for the interference, and $\epsilon_i$ is the error term.
      \item $X_i(\BFz)$ and $z_i$ are independent for all $i \in [n]$.
      \item The errors are strictly exogenous: $E[\epsilon_i | X_1(\BFz), ..., X_n(\BFz)] = 0$ for all $i \in [n]$.
      \end{enumerate}
    inherits: []
    depends_on: ["Definition 5"]
    readings:
      - choice: "Where OLS is defined"
        reading: "the lemma is read as a statement about the design, with unbiasedness of beta-hat + gamma-hat w-bar for beta + gamma w-bar, which needs the OLS fit to exist; the paper does not say what happens on assignments where the regressors are collinear"
        evidence: "OLS needs the 3-column regressor matrix to have full column rank; on the all-control assignment the z column is zero"
      - choice: "What condition (3) conditions on"
        reading: "as printed, the interference covariates X_1(z), ..., X_n(z) only; OLS unbiasedness needs exogeneity given every regressor, including the z_i column"
        evidence: "the OLS error (D^T D)^{-1} D^T eps is a function of the whole design matrix D; the text itself explains the failure of condition (3) through eps_i depending on z_i"
  - label: "Equation (9)"
    kind: "result"
    source: "own"
    statement: |
      Consider a randomized clustering algorithm that produces $k$ different clusterings $\BFC_1, \BFC_2, \dots, \BFC_k$ for a graph $G(V, E)$. Each clustering $\BFC_l$ ($\forall l \in [k]$) is a set of clusters that forms a partition of the network, i.e., $\BFC_l = \{C_1^l, C_2^l, \dots, C_{m_l}^l\}$. Suppose $\BFC_l$ is generated by the clustering algorithm with probability $p(l)$, where $\sum_{l=1}^k p(l) = 1$. Let $c_l(i): V \to [m_l]$ be the function that maps each unit $i \in V$ to the cluster index in the $l^{\text{th}}$ clustering. Then, we can generalize the proof of Lemma~\ref{lemma: unbiased rho} to show that:
      \begin{align}
          \E[\hat\tau_m] = \bar\beta + \rho \frac{\gamma}{n} \sum_{i=1}^n \sum_{j \in \mathcal{N}_i} v_{ij} \sum_{l=1}^k p(l) \boldsymbol{1}\{c_l(i) = c_l(j)\}
          = \bar\beta + \rho \frac{\gamma}{n} \sum_{i=1}^n \sum_{j \in \mathcal{N}_i} v_{ij} P(c(i) = c(j)).
      \end{align}
    inherits: ["Assumption 1"]
    depends_on: ["Lemma 2", "Definition 2"]
    readings:
      - choice: "How the clustering is drawn"
        reading: "the clustering is drawn independently of the mixed-design coins, and rho is a fixed number not depending on the draw"
        evidence: "the displayed derivation 'generalizes the proof of Lemma 2' by averaging the fixed-clustering expectation over p(l)"
  - label: "Remark before Lemma 6"
    kind: "result"
    source: "own"
    statement: |
      We say that a randomized clustering algorithm is \emph{weight-invariant} if the value of $\E[\hat\tau_m]$ equals the TTE for a specific value of $\rho$ that does not depend on the weights $v_{ij}$ for all $(i,j) \in E$. The only way to achieve this is if there exists $\rho \geq 1$ such that $P(c(i) = c(j)) = 1/\rho$ for all $(i,j) \in E$.
    inherits: ["Assumption 1"]
    depends_on: ["Equation (9)"]
    readings:
      - choice: "Quantification over the weights"
        reading: "the clustering distribution and rho are fixed first; unbiasedness is required for every admissible weight matrix v (Assumption 1) and every gamma != 0"
        evidence: "'does not depend on the weights' only has content if the weights range over an admissible set; with one fixed v many pairs (rho, P) would work"
  - label: "Lemma 6"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{ass: linear model} and the mixed randomization design, if there exists a randomized clustering algorithm and a parameter $\rho \geq 1$ such that $P(c(i) = c(j)) = 1/\rho$ for all $(i,j) \in E$, then the mixed estimator $\hat\tau_m$ (defined in Definition~\ref{def: the mixed estimator}) is unbiased.
    inherits: ["Assumption 1"]
    depends_on: ["Equation (9)"]
    readings: []
  - label: "Definition 6"
    kind: "definition"
    source: "own"
    statement: |
      The edge partitioning $E = E_1 \cup E_2 \cup \dots \cup E_u$ is proper if:
      \begin{enumerate}
      \item $E_1, \dots, E_u$ are disjoint;
      \item $E_k = \{(i,j) \in E \mid i \in V(E_k), j \in V(E_k)\}$ for all $k \in [u]$.
      \end{enumerate}
      (Here $V(E_i)$ is the set of all nodes incident to edges in $E_i$.)
    inherits: []
    depends_on: []
    readings: []
  - label: "Algorithm 2"
    kind: "definition"
    source: "own"
    statement: |
      Input: a graph $G(V,E)$. Initialize the clustering $\BFC\leftarrow\{\}$, the edge partitioning $E=E_1\cup E_2\cup ...\cup E_u$, and the incidence matrix $M\in\{0,1\}_{u\times u}$ ($M_{ij} = 1$ if $V(E_i) \cap V(E_j) \neq \emptyset$, else $0$). Find the maximum eigenvalue $\lambda^*$ of $M$ and a corresponding eigenvector $\boldsymbol{\omega}$. For $i\in [u]$: $X_{i}\leftarrow \text{Exp}(\omega_{i})$ (sample from an Exponential distribution). For $i\in [u]$: if $X_{i}$ is smaller than $X_{j}$ for all $j\ne i$ with $M_{ij}=1$, then $\BFC\leftarrow \BFC\cup\{V(E_{i})\}$. For $v\in V$: if $v$ lies in no cluster of $\BFC$, then $\BFC\leftarrow \BFC\cup\{\{v\}\}$. Output the clustering $\BFC$.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 6"]
    readings:
      - choice: "Parametrisation of Exp(omega_i) and the diagonal of M"
        reading: "Exp(omega) has rate omega, and M_ii = 1, so the minimum over {l : M_il = 1} includes i itself"
        evidence: "Appendix A.5 computes the winning probability as omega_k / sum_{l : M_kl = 1} omega_l = omega_k / (M omega)_k, which is the rate parametrisation and uses the l = k term"
  - label: "Theorem 3"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{ass: linear model} and the mixed randomization design, if the clustering is generated by Algorithm~\ref{alg: weight-invariant clustering} with a proper edge partitioning, and the parameter of the mixed estimator is set as the maximum eigenvalue $\rho = \lambda^*$, then the mixed estimator $\hat\tau_m$ is unbiased.
    inherits: ["Assumption 1"]
    depends_on: ["Algorithm 2", "Definition 6", "Lemma 6"]
    readings:
      - choice: "Existence of a positive eigenvector"
        reading: "the network is connected (Section 3.1: 'Without loss of generality, we assume the graph is connected'), so M is irreducible and the Perron eigenvector of lambda* is strictly positive, as the exponential rates require"
        evidence: "Appendix A.5 asserts that M is irreducible and applies the Perron-Frobenius theorem; without connectedness the eigenvector can vanish on some components and Exp(0) is undefined"
  - label: "Theorem 4"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{ass: linear model}$\sim$\ref{ass: bounded outcomes} and the mixed randomization design, if we use Algorithm \ref{alg: weight-invariant clustering} with edge partitioning $E=E_1\cup...\cup E_u$ satisfying $|V(E_i)|=O(1)$, $\forall i\in [u]$, then the variance of the unbiased mixed estimator ($\rho=\lambda^*$) has the following upper bound
      \[\Var(\hat\tau_m)=O\left(\frac{d^3}{np(1-p)}\right)\]
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Algorithm 2", "Theorem 3", "Lemma 3", "Corollary 1", "Equation (6)", "Lemma 4"]
    readings:
      - choice: "The degree d and the O(1) part sizes"
        reading: "d := max_i |N_i| as in Theorem 1, the constant in |V(E_i)| = O(1) does not depend on n or d, and the variance is the total variance over both the clustering and the assignment"
        evidence: "the proof applies the law of total variance Var(E[tau|C]) + E[Var(tau|C)] and bounds sum_j M_ij by O(d) using |V(E_i)| = O(1) and the maximum degree d"
  - label: "Equation (10)"
    kind: "result"
    source: "own"
    statement: |
      Rewrite the estimator $\hat\tau_m$ in the following form:
      \begin{align}
          \hat\tau_m&=\frac{1}{n}\sum_{i=1}^n 2(2\rho \tilde{w}_{i}-\rho-\tilde{w}_{i}+1)\left(\frac{z_i}{p}-\frac{1-z_i}{1-p}\right)Y_i(\BFz),
      \end{align}
      where $\tilde{w}_{i}$ indicates whether unit $i$ received a cluster-based treatment assignment or a Bernoulli assignment.
    inherits: ["Assumption 1"]
    depends_on: ["Definition 3"]
    readings:
      - choice: "The value of q"
        reading: "q is the general fixed design constant of Definition 2, not 1/2"
        evidence: "Section 4.2 says q is a fixed constant and Section 7 runs the simulations at q = 0.9; no restriction q = 1/2 is stated near Eq (10)"
  - label: "Lemma 9"
    kind: "result"
    source: "cited: Ross (2011), Fundamentals of Stein's method, the local-dependence Wasserstein bound (Theorem 3.5 in arXiv:1109.1880v1; the paper cites it as Theorem 3.6)"
    statement: |
      Let $X_1, \ldots , X_n$ be random variables such that $\E[X_i^4] < \infty$, $\E[X_i] =0$, $\sigma^2 = \Var(\sum_{i=1}^n X_i)$, and define $W = \sum_{i=1}^n X_i/\sigma$. Let $D=|\max_i\{j| X_i \text{ and } X_j \text{ are dependent}\}|$. Then for a standard normal random variable $Z$, we have
      \begin{align*}
          d_W(W,Z)\le \frac{D^2}{\sigma^3}\sum_{i=1}^n \E[|X_i|^3]+ \frac{\sqrt{28} D^{3/2}}{\sqrt{\pi}\sigma^2}\sqrt{\sum_{i=1}^n \E[|X_i|^4]},
      \end{align*}
      where $d_W(\cdot,\cdot)$ is the Wasserstein metric.
    inherits: []
    depends_on: []
    readings:
      - choice: "The definition of D"
        reading: "as printed, D is the largest number of j (j = i included) with X_i and X_j dependent, i.e. pairwise dependence; the Lean result instead assumes a dependency graph (independence across non-adjacent sets), stronger than Ross's Definition 3.1 (X_i independent of the family outside its neighbourhood)"
        evidence: "the printed set is {j | X_i and X_j are dependent}; under that reading the bound fails for a pairwise independent parity family (Findings, section 5), so the theorem needs Ross's hypothesis, which A.7's terms have because they are functions of independent coins"
  - label: "Theorem 5"
    kind: "result"
    source: "own"
    statement: |
      Define $\sigma^2_n=\Var({\sqrt{n}}\hat\tau_m/{\rho})$. Under Assumption~\ref{ass: linear model}$\sim$\ref{ass: bounded outcomes} and the mixed randomization design, if $\liminf_{n\rightarrow\infty} \sigma^2_n>0$, the treatment probability $p$ is fixed, and the maximum cluster size is $O(1)$, we have
      \begin{align*}
          \frac{\sqrt{n}(\hat\tau_m-\E[\hat\tau_m])}{\sigma_n \rho}\mathop{\rightarrow}\limits^{d} N(0,1)
      \end{align*}
      under one of the following additional conditions:

      (1) The edge weights are know, the design applies Algorithm~\ref{alg: greedy algorithm}, and ${d^8}/{n}\rightarrow 0$;

      (2) The edge weights are unknow, the design applies Algorithm~\ref{alg: weight-invariant clustering}, and ${d^{12}}/{n}\rightarrow 0$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (10)", "Lemma 9", "Algorithm 1", "Algorithm 2", "Definition 2"]
    readings:
      - choice: "Sequence of networks and the unbiasing rho"
        reading: "a sequence of networks of size n with rho = rho_n the unbiasing weight, bounded outcomes, and d = d_n possibly growing; convergence in distribution is under the joint law of the clustering (condition 2) and the assignment"
        evidence: "the sigma_n^2 and d^8/n conditions only make sense along a sequence; Algorithm 2's clustering is random, and the theorem standardises by the unconditional mean and variance"
      - choice: "The degree d"
        reading: "d := max_i |N_i| of Section 4.2"
        evidence: "the proof bounds the dependency count D by O(d^2) and O(d^3) in terms of d"
  - label: "Lemma 7"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{ass: linear model}$\sim$\ref{ass: bounded outcomes} and Algorithm~\ref{alg: greedy algorithm}, we have
      \[\Var(\hat\tau_m)\le \widehat\Var_1(\hat\tau_m) = \left(|\rho|\sqrt{\widehat\Var(\hat\tau_c)}+|\rho-1|\sqrt{\widehat\Var(\hat\tau_b)}\right)^2,\]
      where
      \[\widehat\Var(\hat\tau_c)= \sqrt{\left(\frac{Y_M^2}{qp(1-p)}+2Y_M(Y_M-Y_L)\right)\eta+\delta},\]
      \[\widehat\Var(\hat\tau_b)= \sqrt{\left(\frac{Y_M^2}{(1-q)p(1-p)}+2Y_M(Y_M-Y_L+1)\right)/n},\]
      and $\rho$ is defined in Lemma~\ref{lemma: unbiased rho}, $\eta$ and $\delta$ are defined in Lemma~\ref{lemma: cluster-based variance}
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Equation (6)", "Lemma 3", "Corollary 1", "Algorithm 1"]
    readings:
      - choice: "The square roots inside Var-hat"
        reading: "Var-hat(tau_c) and Var-hat(tau_b) are the variance bounds themselves, without the printed inner square root"
        evidence: "they are named variances and enter Var-hat_1 under another square root; read literally the bound would be of fourth-root order and dimensionally inconsistent with the proof of Lemma 3 it cites"
  - label: "Lemma 8"
    kind: "result"
    source: "own"
    statement: |
      Under Assumption~\ref{ass: linear model}$\sim$\ref{ass: bounded outcomes} and Algorithm~\ref{alg: weight-invariant clustering}, we have
      \[\Var(\hat\tau_m)\le \widehat\Var_2(\hat\tau_m)= \bar E + \frac{\bar V^2}{n} (Y_M-Y_L)^2d^2\lambda^*,\]
      where $\bar V=\max_{i}|V(E_i)|$, $\lambda^*$ is the largest eigenvalue in Algorithm~\ref{alg: weight-invariant clustering} and $\bar E$ equals to the value of $\widehat\Var_1(\hat\tau_m)$ in Lemma~\ref{lem: exact upper bound greedy} with $\rho=\lambda^*$, $\eta=\delta=\bar V/n$.
    inherits: ["Assumption 1", "Assumption 2"]
    depends_on: ["Lemma 7", "Theorem 4", "Algorithm 2"]
    readings:
      - choice: "The reference to Lemma 7 and the roles of gamma and (Y_M - Y_L)"
        reading: "E-bar is the bound of Lemma 7 for the arms (with the inner roots removed as there), and the second term is the bound on Var(E[tau_m | clustering]) from the proof of Theorem 4"
        evidence: "the text says Lemma 8 'is based on the proof of Theorem 4' and E-bar 'equals the value of Var-hat_1 in Lemma 7'"
  - label: "Section 7"
    kind: "result"
    source: "own"
    statement: |
      These relationships confirm the $O(d^2 / n)$ bound established in Theorem~\ref{theorem: greedy algorihtm upper bound}.

      Since $\hat\tau_m$ is consistent, while $\hat\tau_{cb}$ is not, the mixed design approach will significantly outperform the cluster-based design approach under larger populations.
    inherits: []
    depends_on: ["Theorem 1"]
    readings: []
symbols:
  - name: "d"
    meaning: "max_i |N_i|, the largest number of units whose treatment affects one unit's outcome (Section 4.2); the paper also calls it the maximum degree of the network"
  - name: "eta, delta"
    meaning: "eta = n^{-2} sum_k |C_k|^2 and the signed double sum delta of Lemma 3; delta-tilde = max_k |C_k| / n bounds delta (Lemma 4)"
  - name: "rho"
    meaning: "the weight of the cluster arm in the mixed estimator; rho = W / W_in of Eq (5) when the estimator is unbiased for a fixed clustering"
  - name: "w-tilde"
    meaning: "the unit-level arm flag, w-tilde_i = W_{c(i)} = 1 when unit i's cluster follows the cluster-based design"
  - name: "Var-hat"
    meaning: "in Lemmas 7 and 8, a conservative variance bound that the paper defines with an extra square root"
```

## 1. Lemmas 1 and 2: the bias, and `φ₁ ≠ φ₀`

**Lemma 1** is M12's linear-model bias with `Bᵢⱼ = βᵢ1{j = i} + γvᵢⱼ` (`wlin_eq_linB`):
`TTE − E[τ̂_cb] = (γ/n) ∑ᵢⱼ vᵢⱼ 1{c(i) ≠ c(j)}` (`gate_sub_E_tauHat_eq`). The diagonal never enters the
cut, so `vᵢᵢ = 0` is not needed.

**Lemma 2, generalized.** With `vᵢᵢ = 0` and any fixed `ρ`,

```
E[τ̂_m] − TTE = φ̄ (ρ W_in − W)/n,   φ̄ = (1 − p)φ₁ + pφ₀      (bias_tauM_wlin)
```

from the arm means (`E_tauC_wlin`, `E_tauB_wlin`, `gate_wlin`):

- `E[τ̂_c] = β̄ + (1/n)∑ᵢⱼ vᵢⱼ(φ₁ if c(i) = c(j), else (φ₁ − φ₀)p)`;
- `E[τ̂_b] = β̄ + (φ₁ − φ₀)pW/n`;
- `TTE = β̄ + φ₁W/n`.

So `ρ = W/W_in` is unbiased for every `α, β, φ₁, φ₀` (`E_tauM_jwRho_eq_gate`). The paper's proof uses
`E[τ̂_b] = β̄`, which holds only for `φ₁ = φ₀`; the conclusion survives because the
Bernoulli arm's spillover term `(φ₁ − φ₀)pW/n` cancels between the arms.

**"Only if."** Unbiasedness forces `ρ W_in = W` exactly when `φ̄ ≠ 0` (`E_tauM_eq_gate_iff`). Under
Assumption 1, `φ̄ = γ`, so the paper's "if and only if" fails at `γ = 0`, where every `ρ` is
unbiased (`E_tauM_eq_gate_of_no_spill`). With separate spillovers it also fails for
nonzero `φ₁ = −pφ₀/(1 − p)` (`test_jw_lemma2_only_if_fails`). The lemma also needs
`W_in ≠ 0` for `ρ` to exist; the paper leaves that implicit.

## 2. Lemma 3, Corollary 1 and Lemma 4

**Lemma 3, upper half.** Write `τ̂_c = (1/(nq))∑_c X_c` with `X_c` cluster `c`'s HT sum. Under
the linear model, two clusters' terms are correlated only through reciprocal weights:
`Cov(X_c, X_c') = q²γ² u(c, c')u(c', c)`, `u(c, c') = ∑_{i∈c, j∈c'} vᵢⱼ` (`cov_armBlock`), and
`Var X_c ≤ M²|c|²q/(p(1−p))` (`var_armBlock_le`). Hence
`Var τ̂_c ≤ M²η/(qp(1−p)) + γ²δ` (`var_tauC_le`), the paper's `O(η/(qp(1−p)) + δ)` with
constants. The paper's `δ` is `deltaJW`. Like A.1, this drops the middle term of A.1's
decomposition, which is `−(1/n²)∑_c(∑_{i∈c}(βᵢ + γsᵢ))² ≤ 0`. A.1's definition
`rᵢ := ∑ⱼ vᵢⱼzᵢ` should read `zⱼ`.

**Lemma 3, lower half.** The cross-cluster term is exact, so
`Var τ̂_c = (1/(nq))²∑_c Var X_c + γ²δ` (`var_tauC_eq`). For the within-cluster term write
`X_c = f_c(K_c g_c(1) + (1 − K_c) g_c(0))` with `g_c(b)` cluster `c`'s outcome total when its
units are set to `b` (`armBlock_split`); `g_c(b)` depends only on other clusters' sites
(`gBlk_dependsOn`). Then, with `G_b = E g_c(b)` and `A_b = E g_c(b)² ≥ G_b²`,
`Var X_c = (q/p)A₁ + (q/(1−p))A₀ − q²(G₁ − G₀)² ≥ q((1−p)G₁ + pG₀)²/(p(1−p))`, and
outcomes `≥ L ≥ 0` give `G_b ≥ |c|L`, so `Var X_c ≥ L²|c|²q/(p(1−p))` (`var_armBlock_ge`, for
any outcomes, not only the linear model; tight for a constant outcome,
`test_jw_lemma3_lower_half_tight`). Hence `Var τ̂_c ≥ Y_L²η/(qp(1−p)) + γ²δ`
(`var_tauC_ge`), and with the upper half
`Y_L²η/(qp(1−p)) + γ²δ ≤ Var τ̂_c ≤ Y_M²η/(qp(1−p)) + γ²δ` (`var_tauC_bounds`). This is the paper's
`Θ` when `δ ≥ 0` (e.g. nonnegative weights). A.1's own argument for the lower half does not
go through: it bounds the first term of (A3) below by `Y_L²η/(qp(1−p))` but then subtracts the
second term, which it bounds only by `O(η)` with constant up to `Y_M²/2`, so for
`Y_M ≫ Y_L` and fixed `q, p` the difference can be negative. Exact enumeration: largest
lower-bound/variance ratio 0.85 on the 5-unit example.

**Corollary 1 is false.** The proof treats the Bernoulli arm as a cluster design with
singleton clusters. But arm membership is drawn per *cluster*, so the arm's size, and with it
`τ̂_b`, varies with the original clusters. Without interference the exact variance is

```
Var τ̂_b = (1/(1−q))(1/n²)∑ᵢ p(1−p)(yᵢ(1)/p + yᵢ(0)/(1−p))² + (q/(1−q))(1/n²)∑_c τ_c²
                                                                (var_tauB_noInt)
```

with `τ_c` cluster `c`'s total effect. The second term is `O(η)`, not `O(1/n)`. With one
cluster and `yᵢ(1) = 2`, `yᵢ(0) = 1` (Assumptions 1–2 hold), `τ̂_b = 0` with probability `q`
and `Var τ̂_b ≥ q/(1 − q)` for every `n` (`var_tauB_single_cluster`), so no `K` gives
`Var τ̂_b ≤ K/(n(1−q)p(1−p))` (`not_var_tauB_le_inv_n`). **Corrected:**
`Var τ̂_b ≤ M²η/((1−q)p(1−p)) + γ²δ_b`, `δ_b = (1/n²)∑_{c(i)≠c(j)} vᵢⱼvⱼᵢ ≤ 1/n`
(`var_tauB_le`, `cov_bernUnit`, `deltaB_le`). The `1/n` rate needs bounded cluster sizes.

The same mechanism makes the arms correlated even without interference:
`Cov(τ̂_c, τ̂_b) = −(1/n²)∑_c τ_c²` (`cov_tauC_tauB_noInt`). It vanishes for the constant
instance of Theorem 2, which is what A.4 uses.

**Lemma 4** holds as stated (`deltaJW_le`, with `∑ⱼ|vᵢⱼ| ≤ 1` and clusters of at most `s`
units). A.2's third line has `x_{ii'}` for `x_{ij'}`; harmless.

## 3. Theorem 1: the degree must count both directions

**The claim.** With `d := maxᵢ|𝒩ᵢ|` and Algorithm 1's clustering,
`Var τ̂_m = O(d²/(np(1−p)))`.

**The gap.** A.3 bounds `ρ ≤ 2d` by Theorem 6 (a maximum weight matching carries at least
`W/(2d)` in a graph "with maximum degree `d`"). Theorem 6's proof decomposes the graph into at
most `2d` matchings, which needs `d` to bound the degree in the *undirected* graph. The model's
graph is directed and `d` counts out-neighbors only. So Theorem 6 itself is false with the paper's
`d`: on the directed star below, every clustering into pairs has `W_in ≤ 2 < n/2 = W/(2d)` for
`n ≥ 5` (`totW_starW_gt_two_mul_inW`). Theorem 6 is therefore `corrected`, like Theorem 1
(outline reading of `d`).

**Counterexample (Lean).** The directed star `starW n`: every `i ≠ 0` has the single neighbor
`0`, and `0` has the single neighbor `1`. Then `d = 1` (`starW_outdeg`), `W = n`
(`totW_starW`), and any clustering has `W_in ≤ |C(0)|` (`inW_starW_le`), so
`ρ²η ≥ n²/|C(0)|² · |C(0)|²/n² = 1` (`star_rho_sq_eta_ge_one`). For Theorem 2's constant
instance (`αᵢ = 1`, `βᵢ = 0`, `γ = 0`) this gives `Var τ̂_m ≥ 1/(qp(1−p))` under **every**
clustering with `W_in ≠ 0` (`star_var_ge`), while the claimed bound `K/(np(1−p))` goes to
zero (`not_var_tauM_le_outdeg_sq`). The Lean statement quantifies over all clusterings, not
Algorithm 1 specifically; Algorithm 1's output is covered because it contains a matching edge
with positive weight, so `W_in > 0` (an argument about Algorithm 1 that is not formalized).
Python: `test_star_rho2_eta_at_least_one` (all partitions, `n = 2, 4, 7`) and
`test_star_variance_does_not_vanish`.

**Corrected statement (Lean).**
Let `Δ` bound, for every unit, the number of units it
interacts with in either direction (`nbrCount`). A greedy matching keeps `W_in ≥ W/(2Δ)`
(`exists_matching` gives `1/(4Δ)` of the symmetrized positive pair weight,
`exists_pair_clustering`), the same `ρ ≤ 2Δ` as A.3. With `|Yᵢ| ≤ M`, `vᵢᵢ = 0`,
`∑ⱼ|vᵢⱼ| ≤ 1` and `W > 0`, the pair clustering has

```
Var τ̂_m ≤ Δ² (16M²/(q(1−q)) + 6γ²) / (n p(1−p))           (exists_matching_var_tauM_le)
```

via eq. (6), the corrected arm bounds and `η, δ ≤ 2/n`, `δ_b ≤ 1/n`.

**Algorithm 1's output (Lean, `JiangWangAlgorithm1.lean`).**

- **(a) The maximum weight matching.** With the matching's value `matchVal` (pair weights
  `vᵢⱼ + vⱼᵢ`) as the objective, a maximum weight matching carries at least as much as the
  greedy matching of `exists_matching`, so `W ≤ 2ΔW_in` for it too (`maxMatching_totW_le`).
- **(b) The merge step.** A.3 argues that merging only lowers `S` (eq. (7)), whose Bernoulli
  term `(1−ρ)²/(n(1−q))` comes from Corollary 1. With the corrected arm bounds the Bernoulli
  arm contributes `(1−ρ)²M²η/((1−q)p(1−p))`, which `S` does not track. But when
  `ρ ≥ 1/2`, `(1−ρ)² ≤ ρ²`, so that term is at most `ρ²η` times a constant, which `S` does
  track: `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)S/(p(1−p))` (`var_tauM_le_jwS`, with `δ ≤ δ̃` from
  Lemma 4 and `δ_b ≤ 1/n`). With nonnegative weights `ρ ≥ 1` for every clustering with
  `W_in > 0` (`one_le_jwRho`), and the matching's surrogate is
  `S ≤ Δ²(8/q + 2 + 4/(1−q))/n` (`jwS_pair_le`). So every clustering whose `S` is at most the
  matching's (Algorithm 1's output, since merges are taken only when `S` drops, and merges
  only raise `W_in` with nonnegative weights) has
  `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)Δ²(8/q + 2 + 4/(1−q))/(np(1−p))` (`var_tauM_le_of_matching`).
  The merge loop itself is not formalized as a procedure; the theorem covers any clustering
  with a smaller surrogate. `test_jw_theorem1_algorithm1` runs Algorithm 1 on four graphs
  (paths, a star, `K₄`, a bowtie; the merges fire, down to a single cluster on three of them).
- **Open:** signed weights where some visited clustering has `ρ < 1/2`; there the surrogate
  does not control `(1−ρ)²η`.

## 4. Theorem 2: the lower bound is false

**Step 1 is right.** For the constant instance the arms are uncorrelated (every cluster
effect is zero) and

```
Var τ̂_m = ρ²η/(qp(1−p)) + (1−ρ)²/(n(1−q)p(1−p))          (var_tauM_const)
```

so `Var τ̂_m ≥ ρ²η/(qp(1−p))` (`var_tauM_const_ge`).

**Step 2 is wrong.** It bounds the within-cluster edges of a size-`t` cluster by `f(t)`, with
(2-a) `n₂^C ≤ t⌊(t−1)/κ⌋` type-2 edges for `t ≤ (d+1)κ`. That count holds for a run of
consecutive units, not for every set. The set `{b, b + κ, …, b + dκ}` has pairwise offsets
`κ, 2κ, …, dκ`, all type-2, so it is a clique of `d + 1` units with `d(d+1)` edges. At
`κ = s`, `d = s²`, `f(d+1) = (κ−1)(2t−κ) + t·s` is order `s³` while the clique has order `s⁴`
edges (`test_theorem2_counterexample` checks `d(d+1) > f(d+1)` for `s = 2…5`).

**Counterexample (Lean).** On `n = κ(d+1)r` units, cluster each block of `κ(d+1)` positions
by residue mod `κ` (`cliqueClus`). Every cluster is a clique of `d + 1` units
(`cliqueClus_adj`, `clusterSize_cliqueClus`), so `η = (d+1)/n` (`eta_cliqueClus`) and, with
`vᵢⱼ = 1/|𝒩ᵢ|` and degree at most `D = 2(κ−1) + 2d`, `ρ ≤ D/d` (`jwRho_cliqueClus_le`). Then

```
n p(1−p) Var τ̂_m ≤ (D/d)² ((d+1)/q + 1/(1−q))               (var_cliqueClus_le)
```

which is `O(d)` for `κ ≤ d`. At `κ = s`, `d = s²` the claimed rate is `min{κd, d²/κ} = s³`, so
for every `c > 0` and every `N` there is a cycle network with `n ≥ N` and `1 ≤ κ ≤ d` where
`Var τ̂_m < c·min{κd, d²/κ}/(np(1−p))` (`exists_cycle_var_tauM_lt`). Exactly, the ratio to the
claimed rate falls like `1/s` (`test_theorem2_ratio_goes_to_zero`, `s = 4…32`).

This refutes the theorem as used: with a constant independent of `d` and `κ`, which the
`Ω(d^1.5)` corollary requires. The instance has `γ = 0`, so every `ρ` is unbiased there; the
theorem is read with the unbiasing `ρ = W/W_in` of eq. (5) (outline reading), and the Lean uses
`jwRho`. `exists_cycle_var_tauM_lt` does not require `n > 2dκ` in its statement (the proof takes
`r = N + 1` blocks, so the cycles are proper once `N ≥ 2s²`); for a refutation that quantifies
over all `N` this is enough. For fixed `(d, κ)` as `n → ∞` the statement is vacuous, since
`n p(1−p) Var τ̂_m` does not depend on `n` for the clique clustering.

**Corrected lower bound (Lean).** For nonnegative weights with `vᵢᵢ = 0`, row sums at most
one and every `vᵢⱼ ≤ 1/δ`, every clustering with `W_in ≠ 0` has `ρ²η ≥ δW²/n³`
(`rho_sq_eta_ge`, by Sedrakyan's inequality over units; `test_corrected_lower_bound` on four
graphs, all partitions). With `vᵢⱼ = 1/|𝒩ᵢ|` and minimum degree `δ`, `W = n` (no isolated
units), so `ρ²η ≥ δ/n`. With `var_tauM_const_ge` the constant instance with the unbiasing `ρ`
has `Var τ̂_m ≥ δW²/(n³qp(1−p))` (`var_tauM_const_ge_delta`), which is `δ/(nqp(1−p))` when
`W = n` (`var_tauM_const_ge_delta_n`; `test_corrected_lower_bound_variance`). On the cycle network with `n > 2dκ` every unit has `D ≥ 2d` neighbors, so the clique clustering's `O(d)` is tight
there: the right order is `Θ(d)`, not `Ω(d^1.5)`.

**What is left.** Corrected Theorem 1 gives `O(Δ²)` and the corrected lower bound `Ω(δ)` on
regular graphs, a gap of a factor `Δ` (the paper claimed `√d`). Whether some graph forces more
than `Ω(d)` is not settled by these files. The remark that the lower bound "holds even when
using randomized clusters" is treated in §8.

## 5. Eq. (9), Lemma 6 and Algorithm 2 (Theorems 3–5, Lemmas 7–9)

For a clustering drawn from any finite design `DL` independently of the mixed design, and a
fixed `ρ`, the bias is `φ̄(ρ∑ᵢⱼ vᵢⱼ P(c(i) = c(j)) − W)/n` (`bias_randomized`), eq. (9)
with separate spillovers. If every pair with `vᵢⱼ ≠ 0` shares a cluster with probability
`1/ρ`, the estimator is unbiased (`E_tauM_eq_gate_of_pr_same`; the paper asks it of every edge and `ρ ≥ 1`,
the Lean needs only `ρ ≠ 0`). Python: path `0–1–2` with clusterings `{01|2}`, `{0|12}` at
probability `1/2` each (`test_jw_lemma6_randomized_clusterings`). The paper's sentence that
this is "the only way" to be weight-invariant is true (`rho_pr_same_of_weightInvariant`,
`JiangWangWeightInvariant.lean`): if one `ρ` makes `τ̂_m` unbiased for every weight matrix that
Assumption 1 admits on the edge set (support in `E`, absolute row sums at most 1, nonnegative
total) at some `γ ≠ 0`, then weight 1 on a single edge `(a, b)` in eq. (9) gives
`ρP(c(a) = c(b)) = 1`, and `P ≤ 1` gives `ρ ≥ 1`.

**Theorem 3 (A.5), by hand.** For a proper edge partitioning (Definition 6) an edge `(i, j)`
lies in exactly one part's vertex set, so `i, j` share a cluster iff that part is selected,
which happens iff its exponential clock beats those of all intersecting parts:
probability `ω_k/(Mω)_k = 1/λ*` when `Mω = λ*ω` with `ω > 0`. Lemma 6 then gives
unbiasedness. A.5 asserts `M` is irreducible "since `M` can be associated with a strongly
connected graph". That holds under the paper's standing assumption (§3.1, "Without loss of
generality, we assume the graph is connected"): every interacting pair lies in some part, and
consecutive edges of a path share a unit, so their parts meet. **Lean (`JiangWangPerron.lean`):**
`isIrreducible_incM` proves this, TauCeti's Perron-Frobenius theorem gives a positive eigenvector
(`exists_perron_incM`), every nonzero nonnegative eigenvector is that one up to scale
(`pos_of_incM_eigen`), and its eigenvalue bounds every complex eigenvalue, so it is the paper's
`λ*` (`norm_le_of_incM_eigen`). With the real-clock theorem of `JiangWangClocks.lean` this gives
Theorem 3 as stated (`E_tauM_partClusterR_eq_gate_of_connected`). **The finding is the
"without loss of generality".** For a disconnected network the components can have different
Perron roots (one isolated edge, `λ = 1`, next to a two-edge path, `λ = 2`;
`test_theorem3_connected_incidence_matrix_perron`). Then the eigenvector for `λ*` vanishes on the
smaller component, the clocks `Exp(0)` are undefined, and no single `ρ` makes every edge's
probability `1/ρ`, so the problem does not decompose into subgraphs with one mixed estimator.
Severity `minor`: the fix is to run the design per component or to assume equal Perron roots.

**Theorem 4 is false with the paper's `d` (Lean).** The directed star again: every unit
`i ≥ 1` points at the hub, the hub at unit 1, so `d = 1`. Its proper edge partition is
`{(1,0),(0,1)}, {(2,0)}, …, {(n−1,0)}`, parts of two units, all containing the hub, so `M` is
all ones and `ρ = λ* = n − 1` (every part is selected with probability `1/(n−1)`; any proper
partition with parts of at most `s` units gives `λ* ≥ (n−1)/(s−1)`). This is the finest proper
partition, not the only one: the one-part partition is proper too, with `ρ = 1` and `η = 1`, and
its variance does not vanish either. The Lean counterexample fixes `ρ = n − 1` and quantifies
over all clusterings; the identification `λ* = n − 1` is by hand. With that `ρ` the
constant instance has `Var τ̂_m ≥ (n−1)²/(nqp(1−p))` under every clustering
(`star_var_rho_ge`, via `η ≥ 1/n`, `eta_ge_inv`), so the total variance over Algorithm 2's
clustering is at least that, while the claim is `O(1/(np(1−p)))` (`not_var_tauM_le_outdeg_cube`;
`test_theorem4_counterexample_star`). The failing step is (A6), `∑ⱼ Mᵢⱼ = O(d)`, which needs
`d` to bound in-degrees as well. A.6 also uses Corollary 1 for `E[Var(τ̂_m | C)]`; with parts
of `O(1)` units the corrected bound has the same order. The rest of A.6 checks: the covariance
count `O(d²)` per edge given (A6), `|Cov(x_ij, x_kl)| ≤ 1/ρ`, and
`Var(E[τ̂_m | C]) = O(ρd²/n)`. A.6 writes `η = n⁻²∑|Cᵢ|` for `n⁻²∑|Cᵢ|²` (harmless with
`O(1)` clusters). With `Δ` in place of `d` the argument appears to go through; not formalized.

**Theorem 5 and Lemmas 7–9 (A.7, §6), by hand.**

- **Eq. (10)** writes `τ̂_m = (1/n)∑ 2(2ρw̃ᵢ − ρ − w̃ᵢ + 1)(zᵢ/p − (1−zᵢ)/(1−p))Yᵢ(z)`. That is
  `ρτ̂_c + (1−ρ)τ̂_b` only at `q = 1/2`; in general the coefficient is
  `ρw̃ᵢ/q + (1−ρ)(1−w̃ᵢ)/(1−q)` (`test_eq10_needs_q_one_half`). A.7 builds on it; with the
  general coefficient the moment bounds change only by constants depending on `q`.
- **Moment bounds.** `|Xᵢ| ≤ 2Y_M/(√n p(1−p))` should have `4` (the centering doubles it),
  and `ρ`-dependence through `q`; constants only.
- **Dependency count.** A.7 bounds `D = O(d²)` (Algorithm 1) by counting units whose
  neighbors share a cluster with unit `i`'s neighbors. That needs in-degrees bounded: on the
  directed star with `d = 1` every unit's outcome depends on the hub's treatment, so
  `D = n − 1` and Lemma 9's bound does not go to zero. (Heuristically the limit there is a
  scale mixture of normals over the hub's treatment, not `N(0, 1)`; not checked.) With `Δ` the
  counts `O(Δ²)` and `O(Δ³)` look right.
- **Lemma 9** is Ross's local-dependence bound: Theorem 3.5 of arXiv:1109.1880v1, with
  constant `√26`; the paper cites "Theorem 3.6" with `√28`, presumably from a later version
  (not checked), and `√28 ≥ √26` so the cited bound follows. Ross's hypothesis is that `Xᵢ` is
  independent of all `Xⱼ` outside its neighbourhood. **As printed, with `D` counting pairwise
  dependence, Lemma 9 is false.** Take `k` independent signs and the `n = 2^k − 1` parities
  `X_S = ∏_{i∈S} εᵢ`: they are pairwise independent, so `D = 1`, with `|X_S| = 1` and `σ² = n`.
  The bound is `(1 + √(28/π))/√n`. But `∑ X_S = ∏(1 + εᵢ) − 1 ∈ {−1, 2^k − 1}`, so
  `E|W| < 2/√n` and `d_W(W, Z) ≥ E|Z| − E|W| > √(2/π) − 2/√n`, which exceeds the bound from
  `k = 6` (`test_lemma9_pairwise_reading_fails_parity_family`; by hand, not in Lean). In A.7 the
  terms are functions of the coins of a unit's closed neighbourhood, so a dependency graph
  exists and the lemma applies. The Lean alias is ExperimentLib's port of PaperLib's
  dependency-graph bound (`w1_stdNormal_of_dependencyGraph_fourthMoment`, unit variance,
  constant `2√(2/π) = √8/√π`). Verdict `conditional`, severity `minor` (a misstated hypothesis of
  a cited lemma, harmless where it is used).
- **Lemmas 7–8** are plug-in bounds built from Lemma 3's constants and Corollary 1's `1/n`
  for `τ̂_b`, so Lemma 7 is not established (Corollary 1 is false); both define `Var̂` with a
  square root and then take another. On the 5-unit Algorithm 1 outputs Lemma 7's bound holds.
  A failure for a general clustering (by hand, from the step-9 review): take weights with
  `W = 0` and `W_in ≠ 0` (clusters of size `s`, positive weight inside, negative across,
  absolute row sums at most 1), so `ρ = 0` and `τ̂_m = τ̂_b`, and outcomes with `γ = 0`,
  `yᵢ(1) = 2`, `yᵢ(0) = 1`. Lemma 7's bound is then
  `V̂_b = O(1/n)` (inner root removed), while `Var τ̂_b ≥ (q/(1−q))s/n` from `var_tauB_noInt`,
  larger once `s` is large. That clustering is not shown to be an output of Algorithm 1, so the
  verdict text says "not established as printed". **Dropped constants:** the printed `δ` in
  `Var̂(τ̂_c)` lacks the factor `γ²` (Lemma 3's third term is exactly `γ²δ`), and Lemma 8 writes
  `(Y_M − Y_L)` where the proof gives `γ`. `|γ|` is not bounded by `Y_M − Y_L` when row sums are
  small (one neighbour with `v = ε` allows `|γ|` up to `(Y_M − Y_L)/ε`), so the printed constants
  can fail even with the doubled root removed. The Lean bounds use `M²` and `γ²` explicitly.
- **Other constants in A.7.** The dependency criterion uses `{c(k) : k ∈ 𝒩ᵢ}` and omits
  `c(i)` itself; `Lᵢ` also depends on `w̃ᵢ` and `zᵢ`, so closed neighbourhoods are needed
  (`termM_dep` uses `i` and its neighbours). The `Theorem 5` proof's `ρ ≥ 1` for
  `Xᵢ = (Lᵢ − E Lᵢ)/(√n ρ)` is not assumed by the paper (signed weights allow `ρ < 1`); the Lean
  assumes it and says so.

## 6. What this means for the project's extrapolation estimator

`docs/notes/extensions-results.md` §2 and `clustersel.extrapolation` build on Jiang & Wang
and claim four additions: `φ₁ ≠ φ₀`, the exact variance given the split, the optimal split,
and the break-even bias/SE.

- **The bridge.** The project's linear exposure model is Jiang & Wang's with row-normalized
  graph weights (`linearOutcome_eq_wlin`). Without isolated units, `W = n`,
  `W − W_in = n b_n` (`totW_sub_inW_graphWeights`), so `ρ = 1/(1 − b_n)` and `ρ − 1 =
  b_n/(1 − b_n)` (`jwRho_graphWeights`), and pointwise
  `τ̂_m = τ̂_c + (ρ − 1)(τ̂_c − τ̂_b)` (`tauM_eq_extrapolation`). Here `b_n` is the
  **whole graph's** cut share under the clustering, fixed before the split. The note's "with
  row-normalized weights `ρ = 1/(1 − b_c)`, which is exactly `τ̂_c + (b_c/(1 − b_c))(τ̂_c −
  τ̂_u)`" holds for that `b_n`, with Jiang & Wang's expected-size normalization. The
  project's estimator uses the realized arm sizes and the realized arm share `b_c`, so it is a
  different estimator, not "exactly" theirs: theirs is unbiased over the split, the project's
  given the split (below).
- **`φ₁ ≠ φ₀` is true but is not a gap in Jiang & Wang's estimator.** Their `ρ` stays exactly
  unbiased over the split for any `φ₁, φ₀` (`jw_unbiased_linearOutcome`), because the bias is
  `φ̄(ρW_in − W)/n` (§1). The new content is the formula `φ̄ = (1 − p)φ₁ + pφ₀` and its
  requirement that both arms use the same `p`, which Jiang & Wang's design has by
  construction. Phrase it as "extends their model; the estimator needs no change", not as a
  correction.
- **The project's conditional version.** Given the split, `E[τ̂_arm] = GATE_arm − φ̄ b_arm`
  with heterogeneous direct effects (`E_armHT_het`), so `τ̂_corr` with `k(b_u − b_c) = b_c`
  has mean `(1 + k)GATE_c − kGATE_u` (`E_tauCorr`). Without isolated units `b_u = 1`
  (`armCut_userArm`) and the arm GATEs are equal under a homogeneous direct effect
  (`armGate_homogeneous`), so it is unbiased given the split (`E_tauCorr_homogeneous`). This
  matches the note. **Over the random split it is biased with heterogeneous direct
  effects** (`tauCorr_split_biased`): with `k` computed from the realized split, the mean is
  `E_split[(1 + k)GATE_c − kGATE_u]`, and `k` is correlated with the arm GATEs whenever
  clusters differ in cut share and in mean direct effect. Four units, clusters `{0, 1}` and
  `{2, 3}`, edges `0–1, 0–2, 0–3, 2–3` (no isolated units), one cluster to each arm uniformly:
  `b_c = 1/3` or `1/2`, so `k = 1/2` or `1`, and with direct effects `0, 0, 1, 1` the mean is
  `GATE + 1/4 = GATE + (k_A − k_B)(β̄_A − β̄_B)/2`, for any `φ₁, φ₀`, including no
  interference (`tauCorr_split_ne_gate`; `test_corrected_estimator_biased_over_split`). The
  note's "approximately zero over the split" is the right reading; the docstring of
  `clustersel.extrapolation` ("or in expectation over the split ... is unbiased") is wrong.
  Jiang & Wang's estimator avoids this by fixing `ρ` from the whole graph and dividing by
  expected arm sizes (`jw_unbiased_linearOutcome`).
- **Exact variance.** `Var τ̂_corr = (1+k)²V_c + k²V_u − 2k(1+k)Cov` given the split
  (`var_tauCorr`), and the covariance is zero when no edge crosses the split
  (`cov_arms_eq_zero`, `var_tauCorr_no_cross`), in particular without interference. The note
  claims it "without interference", so the claim holds and is slightly generalized. It is a
  conditional variance; Jiang & Wang's unconditional arms are correlated even without
  interference (`cov_tauC_tauB_noInt`), so the two variances are not interchangeable.
- **Optimal split and break-even** are real-analysis facts about the working model
  `V_c = s₀²DE/f`, `V_u = s₀²/(1−f)`: `(1+k)²DE/f + k²/(1−f) ≥ (√a + k)²` with equality at
  `f* = √a/(√a + k)` (`optimal_cluster_share`, `split_objective_at_opt`), and the corrected
  design wins on MSE iff `r² > ((√a + k)² − DE)/DE` (`breakeven_iff`; `r*` is real by
  `breakeven_nonneg`). `test_optimal_split_and_breakeven` checks
  `clustersel.extrapolation.optimal_cluster_share` and `breakeven_bias_se_ratio` against them.
  The working model itself (that `V_c` scales as `1/f` with `k` fixed) is not derived.
- **Novelty, as far as these files show.** Jiang & Wang give variance *bounds* only; Corollary
  1 and Theorem 2 are wrong, and Theorems 1 and 4 need a `d` that bounds in-degrees too. The exact conditional variance, the optimal split and the break-even ratio do
  not appear in the paper. The `extrapolation-prior-art.md` verdicts (b)–(d) stand; (a) is new
  as a model extension, not as a fix.

## 7. Minor points

- The cycle network's degree is `2(d + κ − 1)`, not `2(d + κ)` (§4.2 text); `cycleDeg` uses
  the exact count.
- Lemma 1's proof, "`E[tᵢzⱼ] = 1{c(i) = c(j)}`", is right for the cluster design alone.

## 8. Follow-up 2026-12-09: randomized clusterings, real clocks, the signed bound, Lemma 5

Items from the earlier "Not formalized" list, checked against the LaTeX of v2 (`template.tex`),
then revised after an independent review that found two overclaims (the signed-factor scope and
the CLT rate comparison).

**Theorem 2 under randomized clusterings** (`JiangWangMixture.lean`). The remark after Theorem
2 says the lower bound "holds even when using randomized clusters". A fixed clustering is a
point-mass randomized clustering, so the remark fails already for deterministic clusterings
(`exists_cycle_var_tauM_mix_lt`, which only reuses `exists_cycle_var_tauM_lt`). It is **not refuted**
for weight-invariant randomizations (Lemma 6's class, every interacting pair together with
probability `1/ρ`), the case the remark is about; there only a weaker bound is proved. For any
finite design over clusterings and any fixed `ρ`, the constant instance has

```
Var τ̂_m = ρ² E[η]/(qp(1−p)) + (1−ρ)²/(n(1−q)p(1−p))         (var_tauM_const_mix)
```

because the conditional mean is `0` for every clustering. A fixed clustering has
`W_in² ≤ n³η/δ` when the weights lie in `[0, 1/δ]` with row sums at most 1 (`inW_sq_le`). If
`ρE[W_in] = W`, which is the unbiasing weight of eq. (9), then Jensen gives `ρ²E[η] ≥ δW²/n³`
(`rho_sq_E_eta_ge`), so `Var τ̂_m ≥ δW²/(n³qp(1−p))` (`var_tauM_mix_ge`; `W = n` case
`var_tauM_mix_ge_inv_n`). Lemma 6's condition implies `ρE[W_in] = W`
(`rho_E_inW_of_pr_same`), so the bound covers Algorithm 2 with `ρ = λ`: with integer clock
rates in the token-ranking model (`var_tauM_partCluster_ge`), and, since 2026-12-17, with the
paper's real exponential clocks for any positive eigenvector (`var_tauM_partClusterR_ge`, below).
Witnesses in `WitnessRandomized.lean`: the triangle with a uniformly
random edge clustering (`ρ = 3`, `E[η] = 5/9`), where the exact variance is
`5/(qp(1−p)) + 4/(3(1−q)p(1−p))` (`var_tri_random_const`) against the bound `2/(3qp(1−p))`, and
the same triangle under Algorithm 2 (`var_tauM_partCluster_ge_triangle`).

**Theorem 3 with real exponential clocks** (`JiangWangClocks.lean`). The earlier proof modeled
the clocks by token rankings, so it needed integer rates and covered only rational Perron
vectors. The new file models them directly: `clockMeasure ω` is independent `Exp(ω_g)` clocks,
part `g` wins when its clock is strictly below every part it meets (`selR`; ties have
probability zero), and `partClusterR` builds the clustering as `partCluster` does. Part `g` wins with
probability `ω_g/∑_{h meets g} ω_h` (`race_prob`), so with `Mω = λω`, `λ > 0` and a proper
partition, every interacting pair shares a cluster with probability `1/λ`
(`Pr_sameCluster_real`). Then `τ̂_m` with `ρ = λ` is unbiased for the GATE over the clocks and
the mixed design (`E_tauM_partClusterR_eq_gate`), for any positive real rates. The paper takes `λ` to be
the largest eigenvalue with its Perron vector; the Lean takes any eigenpair with a positive
eigenvector. These agree for irreducible `M`, and the Lean statement is stronger when `M` is
reducible. Witness: the path `0–1–2–3` with weight `1/2` on its edges, the three edges as parts,
rates `(1, √2, 1)` and `λ = 1 + √2` (`path_heig`, `path_lam_irrational`). No positive integer
eigenvector exists there (`path_no_integer_rates`; bounded search in
`test_path_no_integer_eigenvector_bounded_search`), so `E_tauM_partCluster_eq_gate` does not cover it, and
`E_tauM_partClusterR_path4` discharges every hypothesis. Theorem 4 and Lemma 8 still need integer
rates: their proofs go through `cov_sel` on the token ranking.

**The remark after Theorem 2 with real clocks** (`JiangWangClocksVariance.lean`, 2026-12-17,
JRN-750). The real-clock gap in the remark's corrected bound is closed. Algorithm 2's clustering
`partClusterR V x` takes values in the finite set `U → P ⊕ U`, and each fiber
`{x | partClusterR V x = c}` is measurable (`measurableSet_partClusterR_eq`: coordinatewise, the
event `c(x)(u) = inl g` is `selR V x g ∧ u ∈ V g`, and `c(x)(u) = inr u` is the complement of the
union of those). So the clustering's law under `clockMeasure ω` is a finite design
(`clusterLaw`), and every clock integral of a function of the clustering is its expectation
under that design (`integral_comp_partClusterR`, `E_clusterLaw`). Under `clusterLaw` an
interacting pair shares a cluster exactly when its part wins, which has probability
`ω_k/∑_{h meets k} ω_h = 1/λ` (`race_prob`, `heig`), so Lemma 6's condition holds,
`rho_E_inW_of_pr_same` gives `λE[W_in] = W`, and `var_tauM_mix_ge` applies to the mixture of
`clusterLaw` and the mixed design. The theorem states the variance directly over the clocks and
the design: `∫ E_D[τ̂_m²] dμ − (∫ E_D[τ̂_m] dμ)² ≥ δW²/(n³qp(1−p))`
(`var_tauM_partClusterR_ge`). Its hypotheses are those of the token version with positive real
rates `ω` in place of positive integers `w`; nothing is added. Witness: the path `0–1–2–3` of
Theorem 3's real-clock witness, rates `(1, √2, 1)`, `ρ = 1 + √2`, `δ = 2`, `W = 3`, `n = 4`, so the
bound is `9/(32qp(1−p))` (`var_tauM_partClusterR_path4`, which applies the theorem). Exactly,
`E[η] = (3√2 − 1)/8` and `ρ²E[η] = (9 + 7√2)/8 ≈ 2.36 ≥ 9/32`
(`test_path_witness_real_clock_variance_bound`, exact arithmetic in `Q(√2)`).

**Theorem 5, condition (2): a conditional version** (`JiangWangRandomCLT.lean`). Conditioning on
the clustering reduces the random case to the fixed one. For a fixed clustering, PaperLib's
Rinott bound (through `DepGraph.abs_map_depSum_Iic_sub_le` on `mixedDepGraph`) gives an explicit
Kolmogorov distance `rinottBound (s(Δ+1)²) n (2K/(σ_min√n))` between the standardized `τ̂_m`
and `Φ` (`kolmogorov_tauM`, `K = termBound q p Y`). Averaging over the clustering gives the same
bound for the statistic standardized by its *conditional* mean and sd, under the joint law
(`kolmogorov_tauM_randomized`). The bound is at most `(sA + 16s²A² + 10s²A³)√((Δ+1)⁸/n)` with
`A = 2K/σ_min` (`rinottBound_le`), so `(Δₙ+1)⁸/n → 0` gives the conditional CLT
(`clt_randomClustering`), and Algorithm 2 with integer rates, parts of at most `s` units and
`ρ = λₙ` is an instance (`tendsto_cdf_tauM_partCluster`).

This is weaker than the paper's statement in three ways.

- It is centred at `E[τ̂_m | clustering]`, which differs from the TTE by `φ̄(ρW_in − W)/n` for
  that clustering (`bias_tauM_wlin`), so it gives no confidence interval for the TTE. The paper
  standardizes by the unconditional mean and variance. The unconditional law is a mixture of
  conditional normals; it is normal only if the conditional sd `σ_C` concentrates around a
  constant and the conditional mean is asymptotically normal (or negligible) on that scale.
  `σ_C` must concentrate in either case. Proving this needs a dependency graph over the clocks
  and the coins together, and is not formalized.
- The rate is not a gain. `(Δ+1)⁸/n` is the paper's own fixed-cluster rate (condition (1),
  `d⁸/n`), because the statement conditions on the clustering; the paper's `d¹²/n` for
  condition (2) is the price of the random clocks (`D = O(d³)`), which the conditional statement
  never pays. Also `Δ = nbrCount` counts units interacting in either direction, which is not the
  paper's `d = maxᵢ|𝒩ᵢ|`.
- Hypotheses the paper does not make: `hσ` is a uniform floor on the conditional sd for every
  clustering in the support (the paper has only `liminf` of the unconditional `σₙ²` positive);
  `hs`, clusters of at most `s` units for every clustering (from parts of at most `s` units for
  Algorithm 2); `ρ ≥ 1` (for Algorithm 2, `ρ = λ ≥ 1` from positive integer rates,
  `one_le_lam`); and integer rates, since `tendsto_cdf_tauM_partCluster` uses the token-ranking model. The
  interference weights may have any sign.

Witnesses (`kolmogorov_tauM_randomized_witness`: the triangle's random clustering with its
unbiasing `ρ = 3`; `tendsto_cdf_tauM_partCluster_path`: Algorithm 2 with singleton parts on `n + 1`
units) are **consistency checks only**: both have `γ = 0`, and the second has a deterministic
clustering and no interference weights. A witness with a random clustering, interference in the
outcome, the unbiasing `ρ` and growing `n` needs a lower bound on `Var τ̂_m` with `γ ≠ 0` and
`ρ ≠ 1`, which is not in the repo.

**Algorithm 1's signed-weight bound: the surrogate route needs the `(n/W)²` factor**
(`JiangWangSigned.lean`). `var_tauM_le_of_matching_signed` bounds every clustering with
`S ≤ S(matching)`. The instance has `G` gadgets of 4 units, `n = 4G`. Pairs `(0,1)` and `(2,3)`
have weight `1/3` both ways, and units 1 and 3 have weight `−b`, `b = 2/3 − 1/(16G)`, so
`W = 1/8` for every `G`. Absolute row sums are at most 1, and `Δ = 2`. The pair matching is a
maximum weight matching (`spi_max`), with `W_in = 4G/3`. The clustering puts every role-3 unit in
one cluster and the rest in the other, with `W_in = 2G/3` and `ρ = 3/(16G)`, and its surrogate
is at most the matching's (`sclus_jwS_le`). With `α = β = 1`, `γ = 0` and `q = p = 1/2`,
`Var τ̂_m ≥ 3/16` for every `G` (`signed_var_ge`): `ρ → 0` puts almost all weight on the
Bernoulli arm, which is drawn cluster by cluster over two giant clusters. Any bound
`K·Δ²/(np(1−p))` equals `4K/G` here, so `var_tauM_signed_unbounded` gives, for every `K`,
an instance meeting every hypothesis of `var_tauM_le_of_matching_signed` where the factor-free
bound fails. So the factor cannot be dropped **from the theorem as stated**.

`S ≤ S(matching)` is necessary for an output of Algorithm 1 but not sufficient. The paper's
loop starts at the matching and merges the best pair while `ΔS > 0`. On the gadget it never
reaches the two-cluster clustering: it makes no merge for `G = 1` and stops at clusters of sizes
`2, 2, 4, …, 4` for `G = 2, 3, 5` (`test_jw_signed_gadget_greedy_stops_early`). Whether actual
outputs of Algorithm 1 need the factor is **open in Lean** (the merge loop is not formalized),
with numerical evidence that they do. On a signed cycle (`+1/2` on edges `(2k, 2k+1)`,
`−(1/2 − 1/(8n))` on edges `(2k+1, 2k+2)`, so `W = 1/8`, `Δ = 2`, row sums below 1, and the
positive edges are the unique maximum weight matching), the loop does absorb negative edges:
with `ρ` small, the `(1−ρ)²/(n(1−q))` term of `S` rewards raising `ρ`, and that outweighs the
`ρ²η/q` cost. It stops at arcs of about `√(8n)` units, so `η ≈ √(8/n)`. With the outcome above
and `q = p = 1/2`, the exact variance `19ρ²η + (1−ρ)²(18/n + η) − 2ρ(1−ρ)η` (checked against
full enumeration, `test_var_no_interference_half_formula`) gives `n·Var τ̂_m` of 22.6, 27.1, 31.3
for `n = 16, 32, 64` (exact runs, `test_signed_cycle_greedy_outputs_need_the_factor`) and 42.8,
47.6, 71.0 for `n = 128, 256, 512` (floating point), growing like `√n`. A factor-free bound
`K·Δ²/(np(1−p)) = 16K/n` would need `n·Var ≤ 16K`. A Lean proof would need the merge loop as a
procedure and a variance bound for the arc clusterings, for all `n`.

**Lemma 5** (`JiangWangRegression.lean`). Definition 5 fits OLS of `Yᵢ` on
`(1, zᵢ, ∑ⱼvᵢⱼzⱼ)`. The printed `τ̂_rg = β̂ + γ̂∑ⱼvᵢⱼ` keeps the unit index `i`; the Lean reads
it as `β̂ + γ̂w̄` for a fixed `w̄`. As printed the lemma is not well posed:

- OLS needs `DᵀD` invertible. On the all-control assignment the `z` column is zero
  (`regMatrix_allControl_singular`), and on the all-treated one it equals the intercept. Every
  design in the paper gives these assignments positive probability, so `τ̂_rg` is undefined with
  positive probability.
- Condition (3), `E[εᵢ | X₁(z), …, Xₙ(z)] = 0`, conditions on the interference covariates only.
  OLS's error `(DᵀD)⁻¹Dᵀε` depends on the whole design matrix, including the `z` column.

The corrected lemma conditions on everything OLS uses. If `DᵀD` is invertible on every
assignment and `E[εᵢ1{D = M}] = 0` for every matrix `M`, then the OLS coefficients are unbiased
(`ols_unbiased`, via `E_mul_of_exog`). So `E[β̂ + γ̂w̄] = β + γw̄` (`E_tauRg_eq`), and
condition (2) is not used. **Scope:** the invertibility hypothesis fails for every design in the
paper, so for those designs the corrected lemma is vacuous. It applies only to designs whose
support is restricted to full-rank assignments, for example a design conditioned on the
regression being estimable. Under the paper's model `εᵢ` also contains `(βᵢ − β̄)zᵢ`, which
depends on a column of `D`; that is the paper's own reason the estimator is biased there.
Condition (2), "`Xᵢ(z)` and `zᵢ` independent", is argued from `i ∉ 𝒩ᵢ`. That holds under
Bernoulli randomization, but under the cluster and mixed designs a neighbour in the same cluster
shares `zᵢ` (with probability `q` in the mixed design), so `Xᵢ` and `zᵢ` are dependent; the paper
does not say which design the regression comparison uses. The corrected lemma does not use
condition (2), so the Lean is unaffected. Chin (2019), the cited source, is not in Zotero or the
repo, so the quotation of its lemma is not checked against the source.
Witnesses: `E_tauRg_eq_fixed3` (3 units, a fixed assignment, a mean-zero error) and
`E_tauRg_eq_random3`, where the assignment is drawn uniformly from the only two full-rank
assignments of that network (unit `0` treated, or units `0` and `1`).

## Severities

Severities for the results index (`ExperimentLib/Papers/JiangWang/Paper.lean`), assigned
during the JRN-648 backfill from the findings above. Results not listed have severity `none`.

| Result | Verdict | Severity | Reason |
|---|---|---|---|
| Theorem 1 | corrected | `major` | False with the paper's out-degree `d` (directed star, `Var τ̂_m ≥ 1/(qp(1−p))`); needs `Δ`, and signed weights need an extra factor. |
| Theorem 2 | corrected | `major` | The lower bound is false (clique clusters give `O(d)`), and with it the `Ω(d^1.5)` headline. |
| Theorem 4 | corrected | `major` | False with the paper's `d` (directed star); the bound needs in-degrees bounded too. |
| Corollary 1 | corrected | `moderate` | False (single cluster); the corrected bound is what Lemmas 7–8 and Theorem 1 need. |
| Theorem 6 | corrected | `moderate` | False with the paper's out-degree `d` (directed star, `totW_starW_gt_two_mul_inW`); corrected with `Δ`. This is the gap behind Theorem 1. |
| Theorem 5 | partialProof | `moderate` | The dependency count `D = O(d²)` fails on the directed star; condition (1) is proved with `Δ` for a fixed clustering, condition (2) only conditionally on the clustering. |
| Remark after Theorem 2 | corrected | `moderate` | The randomized-clusters remark fails for point-mass clusterings; only a weaker bound is proved. |
| Lemma 3 | asStated | `moderate` | The statement holds, but A.1's lower-half argument fails as written. |
| Lemmas 7, 8 | corrected | `moderate` | Not established as printed (they use Corollary 1, a doubled square root, and drop `γ²`); corrected bounds proved. |
| Lemma 5 | corrected | `moderate` | Ill-posed as printed (OLS undefined on the all-control assignment, conditioning too weak); the corrected lemma is vacuous for the paper's designs. |
| Lemma 2 | conditional | `minor` | "Only if" needs `γ ≠ 0`; the proof's `E[τ̂_b] = β̄` fails for `φ₁ ≠ φ₀`. |
| Theorem 3 | asStated | `minor` | True for connected networks (Perron-Frobenius from TauCeti); the "without loss of generality" connectedness is not WLOG for one `ρ`. |
| Equation (10) | corrected | `minor` | The printed coefficient is right only at `q = 1/2`; the general coefficient is proved. |
| Lemma 9 | corrected | `minor` | False with `D` counting pairwise dependence (parity family, by hand); proved for a dependency graph, which A.7 has. |
| Lemma 4 | asStated | `nit` | A.2's third line has `x_{ii'}` for `x_{ij'}`. |

Changed in the step-9 review (2026-12-16): Theorem 6 `conditional` to `corrected` (the paper's
`d` is the out-degree, as for Theorem 1); Equation (10) `conditional` to `corrected` (the printed
identity is false for `q ≠ 1/2`); Theorem 5 `conditional` to `partialProof` (condition (2) is
proved only for the conditionally standardized statistic); Theorem 3 `conditional` to `asStated`
(the positive eigenvector is now derived); Lemma 9 `notFormalized`/`nit` to
`corrected`/`minor` (false as printed, shown by hand as for Lemma 7; the dependency-graph
version is proved);
the remark before Lemma 6 `notFormalized` to `asStated`.

## Not formalized

- Algorithm 1's merge loop as a procedure (covered through its surrogate `S`). So whether
  actual Algorithm 1 outputs need the signed-weight factor is open in Lean, with numerical
  evidence that they do (§8).
- The §7 simulations.
- Theorem 5 under Algorithm 2 with the paper's unconditional standardization, and with real
  clock rates (the conditional, integer-rate version is proved, §8). This is why Theorem 5 is
  `partialProof`.
- Lean counterexamples for Lemma 9's pairwise reading and for Lemma 7's printed bound (both
  by hand and in the Python test only), and the identification `λ* = n − 1` on the star.
- Whether Theorem 2's bound holds for weight-invariant randomized clusterings (not refuted; only
  `δW²/(n³qp(1−p))` is proved, §8).
- Lemma 5 for the paper's designs, which needs a convention for the singular draws.
- Theorem 4 and Lemma 8 for real (irrational) clock rates.

## Files

The Lean paths below replace the old `lean/ClusterSel/...` names used elsewhere in this note.

- `ExperimentLib/Core/Design/MixedDesign.lean`, `MixedSplit.lean`, `MixtureDesign.lean`
  (paper-independent).
- `ExperimentLib/Papers/JiangWang/`: `JiangWang.lean`, `JiangWangUpper.lean`,
  `JiangWangTheorem1.lean`, `JiangWangAlgorithm1.lean`, `JiangWangAlgorithm2.lean`,
  `JiangWangCLT.lean`, `JiangWangCycle.lean`, `JiangWangExtrapolation.lean`,
  `JiangWangWitness.lean`, `Witness.lean`; added 2026-12-09: `JiangWangMixture.lean`,
  `JiangWangRandomCLT.lean`, `JiangWangClocks.lean`, `JiangWangSigned.lean`,
  `JiangWangRegression.lean`, `WitnessRandomized.lean`; added 2026-12-16:
  `JiangWangPerron.lean`, `JiangWangStarMatching.lean`, `JiangWangWeightInvariant.lean`; added
  2026-12-17: `JiangWangClocksVariance.lean`.
- `tests/test_exact_jiang_wang.py`: 22 tests, 17 for the 2026-12-09 modules, 4 for the
  2026-12-16 additions and 1 for the 2026-12-17 real-clock bound. The 108 tests
  cited in the 2026-10-04 review are in `cluster-randomization/tests/test_exact_jiang_wang.py` on branch `cluster-randomization` (sibling project, not on
  main).

## Assumption ledger

Hypotheses the Lean carries that the paper does not state, by result.

| Result | Hypothesis | Why it is needed | Status |
|---|---|---|---|
| Lemma 2 ("only if") | `φ̄ ≠ 0` (`γ ≠ 0`), `W_in ≠ 0` | with `γ = 0` every `ρ` is unbiased; `ρ = W/W_in` needs `W_in ≠ 0` | omitted by the paper (finding) and regularity |
| Lemma 3 | `0 ≤ L ≤ Yᵢ(z) ≤ M` | the lower half needs a nonnegative floor; weaker than Assumption 2's `Y_L > 0` | implied by the setting |
| Lemma 4, Corollary 1 (corrected) | clusters of at most `s` units | the `1/n` rate of `δ`, `η`, `δ_b` | Lemma 4's own `max_k \|C_k\|`; for Corollary 1 omitted by the paper (finding) |
| Theorems 1, 4, 5, 6 (corrected) | `Δ` bounds interacting units in either direction | the paper's out-degree `d` fails on the directed star | omitted by the paper (finding) |
| Theorem 1 for Algorithm 1 | `vᵢⱼ ≥ 0`, or the `(1 + n/W)²` factor for signed weights | `ρ ≥ 1` for the surrogate route | omitted by the paper (finding) |
| Theorem 3 | the interaction network is connected | irreducibility of `M`, so the Perron vector is positive | stated elsewhere in the paper (§3.1); its "WLOG" is the finding |
| Theorem 3 | the edge set is the support of `v`, and connectivity is of that support | `thm_3_connected` builds `M` from the nonzero weights | regularity; if the paper's `E` has zero-weight pairs and is connected while the support is not, the result still follows from `thm_3_real` with `ω` from `v = 1_E`, but no single theorem states it |
| Theorem 3 (`thm_3_real`) | a positive eigenvector, any network | the clock rates must be positive | cited result (Perron-Frobenius) taken as a hypothesis, witness `E_tauM_partClusterR_path4`; discharged for connected networks by `thm_3_connected` |
| Theorems 3–4, Lemma 8, remark after Theorem 2 (integer-rate versions) | integer clock rates | the token-ranking model of exponential clocks | Lean modelling choice; real rates covered for Theorem 3 and the remark after Theorem 2 |
| Remark after Theorem 2 (`remark_thm_2_alg2_real`) | a positive eigenvector `Mω = λω` with `λ > 0`; nonempty parts; a nonempty population | the race probability `1/λ`; `n > 0` for the variance formula | the eigenvector as for `thm_3_real` (cited Perron-Frobenius, discharged for connected networks by `thm_3_connected`); the rest regularity; witness `var_tauM_partClusterR_path4` |
| Theorem 4, Lemma 8 (corrected) | parts of at most `s` units spanned by their edges (`hspan`) | the covariance count | the paper's `\|V(E_i)\| = O(1)`; `hspan` is implied by `V(E_i)` |
| Theorem 5 | `ρₙ ≥ 1`, an sd floor for every `n` (not `liminf`), clusters of at most `s` | the Rinott bound's scaling | `ρ ≥ 1` omitted by the paper (A.7 uses it); the floor is regularity |
| Theorem 5, condition (2) | conditional sd floor for every clustering; statistic standardized given the clustering | the conditional reduction | a weaker statement (`partialProof`) |
| Lemma 5 (corrected) | `DᵀD` invertible on every assignment; exogeneity given the whole design matrix | OLS must exist; conditioning on `X` only is too weak | omitted by the paper (finding) |
| Lemma 9 | a dependency graph (independence across non-adjacent sets); `Var(∑Xᵢ) = 1` | pairwise dependence is not enough (parity family); `σ = 1` is a rescaling | omitted by the paper (finding); regularity |
| Remark before Lemma 6 | unbiasedness at one `γ ≠ 0` for every admissible `v` on `E` | the outline's reading of "does not depend on the weights" | implied by the setting |

## Upstream search

Logs in `~/data/experiment-lib/logs/upstream-search/`: `2026-12-16-jiang-wang-review.txt`,
`2026-12-16-jiang-wang-review-clt.txt` and `2026-12-16-jiang-wang-review-misc.txt` (the step-9
re-derivation reviewer), `2026-12-16-jiang-wang-fixer-perron.txt` and
`2026-12-16-jiang-wang-fixer-ross.txt` (this round).

| Ingredient | Verdict | Declaration and file |
|---|---|---|
| Perron-Frobenius for irreducible nonnegative matrices (Theorem 3) | **present** | TauCeti `Matrix.IsIrreducible.exists_mulVec_eq_smul`, `Matrix.IsIrreducible.exists_pos_eq_smul_of_mulVec_eq_smul` (`TauCeti/LinearAlgebra/Matrix/PerronFrobenius/Irreducible.lean`), `Matrix.norm_le_of_mulVec_le_smul` (`.../Positive.lean`), with Mathlib's `Matrix.IsIrreducible`. Used in `JiangWangPerron.lean`. |
| Connected network implies irreducible incidence matrix | absent | searched `incidence matrix`, `irreducible`, `IsIrreducible` (fixer-perron log); proved here as `isIrreducible_incM`. |
| Ross (2011) local-dependence Wasserstein bound (Lemma 9) | **present** | PaperLib `ProbabilityTheory.IsPairDependencyNeighborhood.wassersteinEDist_one_sum_div_gaussianReal_le_ross` (`PaperLib/Probability/SteinMethod/DependencyGraph.lean`, constant `√26`, needs pair-complement independence). That module does not build on this repo's Lean ("Numeric projections are disallowed"), so the alias uses ExperimentLib's port of PaperLib's dependency-graph bound, `ExperimentLib.Probability.DependencyGraph.w1_stdNormal_of_dependencyGraph_fourthMoment` (`ExperimentLib/Probability/CentralLimitTheorem/DependencyGraphW1.lean`, unit variance, constant `√8`). |
| Rinott / Kolmogorov dependency-graph CLT (Theorem 5, the route the Lean uses) | present | PaperLib `IsStrongDependencyGraph.abs_measureReal_sum_sub_cdf_gaussianReal_le` (`.../SteinMethod/DependencyGraph/Rinott.lean`); ExperimentLib `Probability/RinottError.lean`, `Deps.stein_cdf_clt_of_depGraph_growing`. |
| Exponential race `P(g wins) = ω_g/∑ω_h` (Theorem 3) | **present (duplicate)** | PaperLib `ProbabilityTheory.expRace_measure_winnerSet`, `ae_ne_pi_expMeasure` (`PaperLib/Probability/MarkovChain/ExponentialRace.lean`). `race_prob` re-proves it; recorded in `docs/notes/upstream-map.md`, not deduplicated here. |
| Exponential clocks as a measure (Algorithm 2) | present | Mathlib `ProbabilityTheory.expMeasure`, `Measure.pi`; `JiangWangClocks.lean` builds Algorithm 2 on them, so the earlier "outside `FiniteDesign`" remark no longer applies. |
| Edge colouring with `Δ + 1` matchings (Theorem 6 / A.8) | partial | PaperLib `SimpleGraph.colorable_lineGraph_maxDegree_add_one` (Vizing, `PaperLib/Combinatorics/EdgeColoring/Vizing.lean`) gives a better constant for simple graphs but lacks the signed-weight and pair-clustering bookkeeping; `exists_matching` (greedy) is a different route. |
| Maximum weight matching | absent | only `JiangWang*` files match (review-misc log). |
| Cauchy-Schwarz for `Var(aX + bY)` (Eq. (6)) | present | ExperimentLib `ExperimentLib.Statistics.DesignBased.Var_linear_le_sq` (`Statistics/DesignBased/Variance.lean`). |
| OLS unbiasedness under strict exogeneity (Lemma 5) | partial | PaperLib `multipleOlsEstimate`, `multipleOlsEstimate_mulVec_add` (`Statistics/LinearModel/MultipleOLS.lean`) give the algebra; the design-based unbiasedness `ols_unbiased` was not found (`strict exogeneity`, `OLS`, review-misc log). |
| Weight invariance of randomized clusterings (remark before Lemma 6) | absent | `weight.?invariant` (fixer-ross log) matches only this paper's files. |
| Pairwise independent parity families (Lemma 9 counterexample) | not searched for a Lean Wasserstein lower bound | the counterexample is by hand and in Python only. |

Not searched: Chin (2019), the source of Lemma 5, which is not in Zotero or the repo.

## Statement grades

Pasted from the step-9 back-translation reviewer (`~/data/experiment-lib/reviews/jiang-wang/grades.md`).
The review fixes regraded `thm_3` (extra hypothesis to side result) and `thm_3_real` (cited
hypothesis to side result), because `thm_3_connected` now proves Theorem 3 as stated, and added
eight aliases: `eq_6_cauchy_schwarz`, `thm_6_counterexample`, `thm_3_connected`,
`thm_3_irreducible`, `thm_3_perron`, `thm_3_lambda_max`, `remark_lemma_6` and `lemma_9`. A second
independent reviewer, reading the new Lean first, wrote those eight entries and agreed with both
regrades (`~/data/experiment-lib/reviews/jiang-wang/grades-2.md`).

```yaml
- alias: lemma_1
  label: "Lemma 1"
  grade: matched
  back_translation: |
    Cluster design: coins are independent across clusters, units in one cluster share a coin of mean p
    (0 < p < 1). Outcomes Y_i(z) = α_i + β_i z_i + γ Σ_j v_ij z_j (self weights allowed; the diagonal
    never enters the cut). Then TTE − E[τ̂_cb] = (γ/n) Σ_i Σ_j v_ij 1{c(i) ≠ c(j)}, where
    τ̂_cb = (1/n) Σ_i (z_i/p − (1−z_i)/(1−p)) Y_i and TTE = (1/n) Σ_i (Y_i(1) − Y_i(0)). This is the paper's
    Lemma 1 with the neighbourhood sum written as a sum over v_ij (v_ij = 0 off N_i).
- alias: lemma_2
  label: "Lemma 2"
  grade: regularity
  back_translation: |
    Mixed design with q, p in (0,1), v_ii = 0 for all i, W_in = Σ_i Σ_j v_ij 1{c(j) = c(i)} ≠ 0, any α, β and
    spillover coefficients φ₁ (treated) and φ₀ (control). With ρ = W/W_in, W = Σ_ij v_ij, E[τ̂_m] = TTE. The
    paper states this for φ₁ = φ₀ = γ ("if" half of Lemma 2); v_ii = 0 is the paper's i not in N_i, and
    W_in ≠ 0 is what makes ρ defined. Lean proves more (φ₁ ≠ φ₀).
- alias: lemma_2_iff
  label: "Lemma 2"
  grade: extra hypothesis
  back_translation: |
    Same setting with v_ii = 0, n > 0, any real ρ, and the extra hypothesis φ̄ = (1−p)φ₁ + pφ₀ ≠ 0
    (with φ₁ = φ₀ = γ this is γ ≠ 0). Then E[τ̂_m] = TTE iff ρ W_in = W. The paper claims "iff ρ = W/W_in"
    with no condition on γ; the Lean "only if" needs γ ≠ 0, which the paper's setting does not entail.
- alias: lemma_2_only_if_needs_interference
  label: "Lemma 2"
  grade: side result
  back_translation: |
    With v_ii = 0 and φ₁ = φ₀ = 0 (γ = 0), E[τ̂_m] = TTE for every real ρ and every α, β. This is a check
    that the "only if" half of Lemma 2 fails without interference, not a version of the claim.
- alias: lemma_3
  label: "Lemma 3"
  grade: matched
  back_translation: |
    Mixed design, Y_i(z) = α_i + β_i z_i + γ Σ_j v_ij z_j (self weights allowed), constants 0 ≤ L ≤ M with
    L ≤ Y_i(z) ≤ M for all i, z. With η = n⁻² Σ_k |C_k|² and δ = n⁻² Σ_{k≠l} u(k,l) u(l,k), u(k,l) = Σ_{i in C_k,
    j in C_l} v_ij:
      L² η/(q p(1−p)) + γ² δ ≤ Var τ̂_c ≤ M² η/(q p(1−p)) + γ² δ.
    This is the paper's Θ(η/(qp(1−p)) + δ) with explicit constants (L ≥ 0 rather than L > 0, so more general).
- alias: cor_1_counterexample
  label: "Corollary 1"
  grade: counterexample
  back_translation: |
    For fixed q, p in (0,1): there is no real K such that for every n ≥ 1, with one cluster containing all n
    units and outcomes Y_i(1) = 2, Y_i(0) = 1 (no interference, bounded and positive), Var τ̂_b ≤
    K/(n(1−q)p(1−p)). So the 1/n rate of Corollary 1's upper half fails for the mixed design with an
    arbitrary clustering; it does satisfy Assumptions 1 and 2.
- alias: cor_1_single_cluster
  label: "Corollary 1"
  grade: side result
  back_translation: |
    Same instance (one cluster, Y_i(1) = 2, Y_i(0) = 1): Var τ̂_b ≥ q/(1−q) for every n ≥ 1, because with
    probability q the whole population is in the cluster arm and τ̂_b = 0. The quantitative form of the
    counterexample.
- alias: cor_1_corrected
  label: "Corollary 1"
  grade: repair
  back_translation: |
    Mixed design, v_ii = 0, Y_i(z) = α_i + β_i z_i + γ Σ_j v_ij z_j with |Y_i(z)| ≤ M. Then
    Var τ̂_b ≤ M² η/((1−q)p(1−p)) + γ² δ_b, with η = n⁻² Σ_k |C_k|² and δ_b = n⁻² Σ_{k≠l} Σ_{i in C_k, j in C_l}
    v_ij v_ji. The 1/n of the printed upper bound is replaced by the cluster-size term η plus the
    interaction term δ_b (which is the paper's singleton δ when clusters are singletons).
- alias: eq_6
  label: "Equation (6)"
  grade: matched
  back_translation: |
    For any clustering, any outcome map μ and any real ρ: Var(ρτ̂_c + (1−ρ)τ̂_b) ≤ 2ρ² Var τ̂_c +
    2(1−ρ)² Var τ̂_b. This is the paper's second inequality in eq. (6).
- alias: eq_6_cauchy_schwarz
  label: "Equation (6)"
  grade: matched
  back_translation: |
    For any finite design, any reals a, b and any two statistics X, Y,
    Var(aX + bY) <= (|a| sqrt(Var X) + |b| sqrt(Var Y))^2. With a = rho, b = 1 - rho, X = tau_c,
    Y = tau_b this is the first inequality of Eq. (6), which the paper derives from
    |Cov| <= sqrt(Var Var). The Lean statement is the general two-statistic form, with no
    restriction on the statistics.
- alias: lemma_4
  label: "Lemma 4"
  grade: matched
  back_translation: |
    If Σ_j |v_ij| ≤ 1 for every i and every cluster has at most s units, then δ ≤ s/n, with δ as in Lemma 3.
    With s = max_k |C_k| this is the paper's δ ≤ max_k |C_k|/n.
- alias: lemma_4_bernoulli
  label: "Lemma 4"
  grade: side result
  back_translation: |
    If Σ_j |v_ij| ≤ 1 for every i, then δ_b ≤ 1/n for every clustering, where δ_b = n⁻² Σ_{k≠l} Σ_{i in C_k,
    j in C_l} v_ij v_ji. The Bernoulli-arm companion used in the corrected Corollary 1; the paper has it only
    in the proof of Corollary 1 (singleton clusters).
- alias: lemma_4_eta
  label: "Lemma 4"
  grade: side result
  back_translation: |
    If every cluster has at most s units, then η = n⁻² Σ_k |C_k|² ≤ s/n. A proof step used with Lemma 4, not
    stated in the paper's Lemma 4.
- alias: thm_6_counterexample
  label: "Theorem 6"
  grade: counterexample
  back_translation: |
    Let n ≥ 5 and let W be the directed star: v_i0 = 1 for every i != 0 and v_01 = 1, all other
    weights 0 (every row has exactly one nonzero entry, so d = max_i |N_i| = 1, the paper's own
    definition at line 398; total weight W = n). For every clustering of the n units into clusters
    of size at most 2 (every clustering induced by a matching is one), the within-cluster weight
    W_in satisfies 2 * 1 * W_in is less than W. So no matching has weight ≥ W/(2d) = n/2. The Lean statement
    is for all clusterings with cluster size ≤ 2, which contains the matching case, and W_in counts
    both directions of a matched pair, which is the most generous reading of matching weight, so
    the counterexample survives any reading of "weight of a matching". It refutes Theorem 6 only
    with d the out-degree; with d the maximum in-plus-out neighbour count the repaired statement
    (alias thm_6) holds.
- alias: thm_6
  label: "Theorem 6"
  grade: repair
  back_translation: |
    For weights with v_ii = 0 and a number Δ such that every unit i has at most Δ units j with v_ij ≠ 0 or
    v_ji ≠ 0 (interaction in either direction), and any set S of units, there is an involution π (a matching,
    fixed points allowed) fixing every unit outside S with Σ_{i,j in S} max(v_ij + v_ji, 0) ≤ 4Δ Σ_i
    1{π(i) ≠ i} v_{i,π(i)}. The paper's Theorem 6 says a maximum weight matching carries at least
    (Σ_i Σ_{j in N_i} v_ij)/(2d) with d = max_i |N_i| (out-neighbours only). That is false for the directed
    star (d = 1); the Lean statement counts neighbours in both directions.
- alias: thm_6_pair_clustering
  label: "Theorem 6"
  grade: repair
  back_translation: |
    Same hypotheses (v_ii = 0, Δ bounds the two-sided neighbour count): there is an involution π such that the
    clustering {i, π(i)} has clusters of size at most 2 and W = Σ_ij v_ij ≤ 2Δ W_in, W_in the weight inside
    clusters. I.e. the pair clustering carries at least W/(2Δ), the paper's W/(2d) with d replaced by the
    two-sided Δ. No sign condition on v.
- alias: thm_1_counterexample
  label: "Theorem 1"
  grade: counterexample
  back_translation: |
    Directed star on n ≥ 2 units (every i ≥ 1 has the single neighbour 0 with weight 1, unit 0 has the single
    neighbour 1; every row has one nonzero weight, so d = max|N_i| = 1), outcomes α = 1, β = 0, γ = 0.
    For fixed q, p there is no K with Var τ̂_m ≤ K·1²/(n p(1−p)) for all n ≥ 2 and all clusterings with
    W_in ≠ 0 and ρ = W/W_in. So O(d²/(np(1−p))) fails for the paper's d, for any clustering.
- alias: thm_1_star
  label: "Theorem 1"
  grade: side result
  back_translation: |
    Same star and constant outcomes: for every n ≥ 2 and every clustering with W_in ≠ 0,
    Var τ̂_m ≥ 1/(q p(1−p)). The quantitative form of the counterexample.
- alias: thm_1_corrected
  label: "Theorem 1"
  grade: repair
  back_translation: |
    v_ii = 0, Σ_j |v_ij| ≤ 1, W > 0, Δ bounds the two-sided neighbour count. There is an involution π whose
    pair clustering has clusters of size at most 2, W_in > 0, ρ = W/W_in ≤ 2Δ, and for every α, β, γ, M with
    |Y_i(z)| ≤ M: Var τ̂_m ≤ Δ² (16M²/(q(1−q)) + 6γ²)/(n p(1−p)). I.e. O(Δ²/(np(1−p))) for the matching
    clustering, with the paper's d replaced by Δ; it is the initial matching of Algorithm 1, not its merged output.
- alias: thm_1_algorithm_1
  label: "Theorem 1"
  grade: repair
  back_translation: |
    Nonnegative weights v_ij ≥ 0, v_ii = 0, Σ_j |v_ij| ≤ 1, W > 0, Δ two-sided bound. Let π be an involution
    with maximum matching value Σ_i 1{π(i)≠i} v_{i,π(i)} among all involutions. For any clustering with
    W_in > 0 whose surrogate S(q,p,v,·) is at most the surrogate of the matching clustering {i, π(i)}:
    Var τ̂_m ≤ (2M²/(1−q) + 4γ²) Δ² (8/q + 2 + 4/(1−q))/(n p(1−p)) for |Y_i(z)| ≤ M. The merge loop of
    Algorithm 1 only lowers S, so its output is such a clustering. Needs v ≥ 0 and Δ instead of d.
- alias: thm_1_algorithm_1_signed
  label: "Theorem 1"
  grade: weaker
  back_translation: |
    Same as the previous entry without v ≥ 0 (signed weights allowed, W_in ≠ 0), conclusion
    Var τ̂_m ≤ (2M²(1 + (1 + n/W)² q/(1−q)) + 4γ²) Δ² (8/q + 2 + 4/(1−q))/(n p(1−p)). The extra factor
    (1 + n/W)² is O(1) only when W = Θ(n); the paper claims O(d²/(np(1−p))) with no such factor.
- alias: thm_1_signed_needs_factor
  label: "Theorem 1"
  grade: side result
  back_translation: |
    For every K there is a signed instance (G blocks of 4 units, Σ|v_i·| ≤ 1, W = 1/8, Δ ≤ 2, q = p = 1/2,
    |Y| ≤ 2, γ = 0) with a clustering of surrogate S at most that of the optimal matching, whose
    Var τ̂_m exceeds K·2²/(n·(1/4)). This shows the (1 + n/W)² factor cannot be dropped for "every clustering
    with S ≤ S(matching)"; the clustering is not shown to be an Algorithm 1 output, so it does not refute the
    paper's claim about Algorithm 1.
- alias: thm_2_counterexample
  label: "Theorem 2"
  grade: counterexample
  back_translation: |
    For every c > 0 and N there are d, κ, r with 0 < κ ≤ d and n = κ(d+1)r ≥ N such that on the (d, κ)-cycle
    (neighbours of i: the units at offsets ±1..±(κ−1) and ±κ..±dκ mod n), weights v_ij = 1/|N_i|,
    α = 1, β = 0, γ = 0, the clique clustering (block and position mod κ) with ρ = W/W_in has
    Var τ̂_m < c·min{κd, d²/κ}/(n p(1−p)). So the claimed Ω(min{κd, d²/κ}/(np(1−p))) under any clustering fails.
- alias: thm_2_clique_clustering
  label: "Theorem 2"
  grade: side result
  back_translation: |
    On the same cycle with the clique clustering (κ > 0, d ≥ 1, r > 0), n p(1−p) Var τ̂_m ≤
    (D/d)² ((d+1)/q + 1/(1−q)), D = 2(κ−1+d). The upper bound that makes the counterexample work.
- alias: thm_2_corrected
  label: "Theorem 2"
  grade: repair
  back_translation: |
    Weights with 0 ≤ v_ij, v_ii = 0, Σ_j v_ij ≤ 1, v_ij ≤ 1/δ for a constant δ > 0, and any clustering with
    W_in ≠ 0: ρ² η ≥ δ W²/n³, ρ = W/W_in. Replaces the claimed Ω(min{κd, d²/κ}/n) for ρ²η by the weaker
    δ W²/n³ (δ ~ d for 1/|N_i| weights on the cycle).
- alias: thm_2_corrected_variance
  label: "Theorem 2"
  grade: repair
  back_translation: |
    Same hypotheses plus W = n and constant outcomes (α = 1, β = 0, γ = 0): Var τ̂_m ≥ δ/(n q p(1−p)). The
    corrected lower bound Ω(δ/(np(1−p))) in place of Ω(min{κd, d²/κ}/(np(1−p))).
- alias: remark_thm_2_randomized_fails
  label: "Remark after Theorem 2"
  grade: counterexample
  back_translation: |
    The mixture design of a point-mass clustering distribution (clustering drawn from a one-point design)
    followed by the mixed design, on the same (d, κ)-cycle instance and clique clustering: for every c > 0
    there are d, κ, r with Var τ̂_m < c·min{κd, d²/κ}/(n p(1−p)). So "the lower bound holds even for
    randomized clusterings" fails already for deterministic ones.
- alias: remark_thm_2_randomized
  label: "Remark after Theorem 2"
  grade: repair
  back_translation: |
    Any finite distribution DL over clusterings, weights 0 ≤ v_ij, v_ii = 0, Σ_j v_ij ≤ 1, v_ij ≤ 1/δ, constant
    outcomes α = 1, β = 0, γ = 0, and ρ with ρ E_DL[W_in] = W (the unbiasedness relation): the total variance
    over (clustering, design) satisfies Var τ̂_m ≥ δ W²/(n³ q p(1−p)). Only this weaker bound is proved for
    randomized clusterings; the Ω(min{κd, d²/κ}) is not.
- alias: remark_thm_2_alg2
  label: "Remark after Theorem 2"
  grade: repair
  back_translation: |
    Algorithm 2 with integer clock rates w_g > 0 (token ranking), vertex sets V_g nonempty, a proper edge
    partitioning in the sense that each edge with v ≠ 0 lies in exactly one part, eigen relation
    Σ_{h meets g} w_h = λ w_g, weights 0 ≤ v_ij, v_ii = 0, rows ≤ 1, v_ij ≤ 1/δ, constant outcomes, ρ = λ:
    total Var τ̂_m ≥ δ W²/(n³ q p(1−p)). The same corrected bound for the weight-invariant design, integer rates only.
- alias: remark_thm_2_alg2_real
  label: "Remark after Theorem 2"
  grade: repair
  back_translation: |
    Algorithm 2 with independent real exponential clocks X_g ~ Exp(ω_g) for rates ω_g > 0 (any
    positive real vector), nonempty vertex sets V_g, a proper edge partitioning (each pair i, j
    with v_ij ≠ 0 lies together in exactly one part), v_ii = 0, and the eigen relation
    Σ_{h meets g} ω_h = λ ω_g with λ > 0 (meets includes g itself). Part g wins when X_g is
    strictly below X_h for every other part h meeting it; a unit in a winning part joins that
    part's cluster and every other unit is a singleton. Weights satisfy 0 ≤ v_ij, rows ≤ 1,
    v_ij ≤ 1/δ for some δ > 0, and n > 0; outcomes are the constant instance (α = 1, β = 0,
    γ = 0), and ρ = λ. Then, drawing the clocks first and then running the mixed design on the
    resulting clustering, ∫ E_D[τ̂_m² | X] dP(X) − (∫ E_D[τ̂_m | X] dP(X))² ≥ δ W² / (n³ q p (1 − p)),
    the joint variance of τ̂_m. This is the same corrected bound as remark_thm_2_alg2 with integer
    rates replaced by real rates. It is weaker than the printed Ω(min{κd, d²/κ}/(n p (1 − p))).
- alias: remark_lemma_6
  label: "Remark before Lemma 6"
  grade: regularity
  back_translation: |
    Fix a finite design over clusterings of U, a real rho, gamma != 0, and an irreflexive edge
    relation E. Suppose that for every weight matrix v supported on E with every absolute row sum
    ≤ 1 and total weight ≥ 0, and every alpha, beta, the mixed estimator with parameter rho has
    expectation (over clustering and assignment) equal to the TTE of Y_i(z) = alpha_i + beta_i z_i +
    gamma sum_j v_ij z_j. Then for every (a,b) in E: rho ≥ 1 and P(c(b) = c(a)) = 1/rho. This is
    the paper's "the only way to achieve this is if there exists rho ≥ 1 such that P(c(i) = c(j))
    = 1/rho for all (i,j) in E". Regularity: gamma != 0 is needed (gamma = 0 is trivially unbiased
    for every rho) and is implicit in the paper's fixed gamma; the design has finite support
    (the paper's k clusterings). The converse direction is Lemma 6 (alias lemma_6).
- alias: eq_9
  label: "Equation (9)"
  grade: matched
  back_translation: |
    For a finite distribution DL over clusterings (independent of the mixed design), v_ii = 0, any α, β, φ₁, φ₀, ρ:
    E_DL[E_mixed τ̂_m] − TTE = φ̄ (ρ Σ_ij v_ij P(c(i) = c(j)) − W)/n. With φ₁ = φ₀ = γ this is the paper's
    eq. (9): E[τ̂_m] = β̄ + ρ(γ/n) Σ v_ij P(c(i)=c(j)), minus TTE = β̄ + γW/n.
- alias: lemma_6
  label: "Lemma 6"
  grade: matched
  back_translation: |
    With DL a finite design over clusterings, v_ii = 0, ρ ≠ 0, and P(c(i) = c(j)) = 1/ρ for every pair with
    v_ij ≠ 0, E[τ̂_m] = TTE for all α, β, φ₁, φ₀. The paper asks P = 1/ρ on every edge with ρ ≥ 1; Lean needs
    only ρ ≠ 0 and only on pairs of nonzero weight.
- alias: thm_3_connected
  label: "Theorem 3"
  grade: regularity
  back_translation: |
    Let U be a finite unit set and v weights with v_ii = 0. Let V_g (g in a finite index set P) be
    nonempty subsets of U such that every pair with v_ij != 0 lies together in exactly one V_g (a
    proper edge partitioning of the support of v). Let the undirected graph on U with i ~ j iff
    v_ij != 0 or v_ji != 0 be connected (the paper's standing assumption, line 196). Let M be the
    P x P incidence matrix, M_gh = 1 iff V_g and V_h meet. Take any nonnegative nonzero omega with
    M omega = lam omega. Draw independent clocks X_g ~ Exp(omega_g), form Algorithm 2's clustering
    (V_g becomes a cluster if X_g is smaller than X_h for every meeting h != g; every other unit is
    a singleton), run the mixed design with probabilities q, p in (0,1), and set rho = lam. Then for
    every alpha, beta and every phi_1, phi_0 the expectation of the mixed estimator, averaged over
    the clocks, equals the TTE of Y_i(z) = alpha_i + beta_i z_i + (phi_1 z_i + phi_0 (1 - z_i))
    sum_j v_ij z_j. The paper's model is phi_1 = phi_0 = gamma, and Assumption 1's row-sum and
    total >= 0 constraints are not needed. The hypotheses "nonnegative nonzero eigenvector" are
    equivalent, for a connected network, to "Perron vector of the largest eigenvalue lambda*":
    pos_of_incM_eigen gives omega > 0 and lam > 0, and thm_3_lambda_max gives lam = spectral radius.
    So under the paper's hypotheses (lambda* and its eigenvector) the paper's Theorem 3 follows.
    Differences from the paper, all regularity: (i) the edge set is the support of v, and
    connectivity is of that support, while the paper's E may in principle include pairs with
    v_ij = 0; (ii) self-weights are excluded (hv); (iii) connectivity is weak (undirected), which
    is weaker than the "strongly connected" the A.5 proof invokes, so the Lean theorem is stronger;
    (iv) the paper's "for all weights on E" is the universally quantified v here, with the partition
    re-stated for each v.
- alias: thm_3_irreducible
  label: "Theorem 3"
  grade: side result
  back_translation: |
    If the graph on U with i ~ j iff v_ij != 0 or v_ji != 0 is connected, every V_g is nonempty and
    every pair with v_ij != 0 lies in some V_g, then the incidence matrix M (M_gh = 1 iff V_g and
    V_h meet) is irreducible. This is the step in A.5 "M is nonnegative and irreducible since M can
    be associated with a strongly connected graph", a proof step and not Theorem 3's statement.
- alias: thm_3_perron
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Under the same hypotheses (connected support graph, nonempty parts, every edge in some part)
    there exist lam > 0 and a strictly positive omega with M omega = lam omega, from Perron-Frobenius
    for irreducible matrices. This is the existence of the eigenpair that Algorithm 2 uses in its
    line 2 ("find the maximum eigenvalue lambda* of M and a corresponding eigenvector"). It does
    not itself say lam is the largest eigenvalue (that is thm_3_lambda_max), so it is a proof step.
- alias: thm_3_lambda_max
  label: "Theorem 3"
  grade: side result
  back_translation: |
    Let omega > 0 and M omega = lam omega for the incidence matrix of any family of vertex sets.
    Then every complex eigenvalue mu of M has |mu| <= lam, so lam is the spectral radius and the
    largest real eigenvalue. This identifies the eigenvalue used in thm_3_connected with the paper's
    lambda*, "the maximum eigenvalue of M" in Algorithm 2 and Theorem 3. A proof step of the
    paper's Theorem 3 (the paper only asserts it via Perron-Frobenius).
- alias: thm_3
  label: "Theorem 3"
  grade: side result
  back_translation: |
    v_ii = 0; vertex sets V_g nonempty; every edge (v_ij ≠ 0) lies in exactly one V_g; positive INTEGER rates
    w_g; a real λ > 0 with Σ_{h: V_h ∩ V_g ≠ ∅} w_h = λ w_g for every g (a positive integer eigenvector of the
    incidence matrix M, whose diagonal is 1). Clustering: draw a uniform ranking of the Σ w_g tokens; part g
    is selected iff one of its w_g tokens is above all tokens of parts meeting g; selected parts become
    clusters, other units are singletons. Then with ρ = λ, E over ranking and design of τ̂_m = TTE for all α,
    β, φ₁, φ₀. The paper uses real exponential clocks and the Perron vector; Lean needs integer rates and an
    eigenvector assumed to exist.
- alias: thm_3_real
  label: "Theorem 3"
  grade: side result
  back_translation: |
    As the previous entry with real rates ω_g > 0, independent exponential clocks X_g ~ Exp(ω_g) (product
    measure), part g selected iff X_g < X_h for all other parts h meeting g, and eigen relation
    Σ_{h meets g} ω_h = λ ω_g with λ > 0. Then E[τ̂_m] = TTE for ρ = λ. The positive eigenvector is the
    Perron-Frobenius output the paper cites (M irreducible for a connected network); it is a hypothesis here,
    with a satisfiable witness (path of 4 units, irrational rates).
- alias: thm_4_counterexample
  label: "Theorem 4"
  grade: counterexample
  back_translation: |
    Directed star on n ≥ 2 units (d = 1), α = 1, β = 0, γ = 0, ρ = n − 1. There is no K with
    Var τ̂_m ≤ K·1³/(n p(1−p)) for all n ≥ 2 and every clustering (hence every clustering Algorithm 2 produces).
    On the star Algorithm 2's M is the all-ones matrix of the n−1 parts, so λ* = n − 1 = ρ.
- alias: thm_4_star
  label: "Theorem 4"
  grade: side result
  back_translation: |
    Same star, ρ = n − 1: Var τ̂_m ≥ (n−1)²/(n q p(1−p)) for every clustering. Quantitative form of the
    counterexample.
- alias: thm_4_corrected
  label: "Theorem 4"
  grade: repair
  back_translation: |
    v_ii = 0, Σ_j |v_ij| ≤ 1, Δ two-sided neighbour bound, parts V_g nonempty with at most s units, each edge in
    exactly one part, each unit of a part has an interacting neighbour inside the part, integer rates w_g > 0
    with eigenvalue λ, |Y| ≤ M: total variance of τ̂_m (ranking and design, ρ = λ) is at most
    (2s³Δ²M²/(q(1−q)) + 4s³Δ²γ² + s⁴Δ³γ²)/(n p(1−p)). O(Δ³/(np(1−p))) for bounded s, integer rates, with
    the paper's d replaced by Δ.
- alias: eq_10_half
  label: "Equation (10)"
  grade: extra hypothesis
  back_translation: |
    At q = 1/2: the coefficient ρ w̃_i/q + (1−ρ)(1−w̃_i)/(1−q) of the HT term of unit i equals
    2(2ρ w̃_i − ρ − w̃_i + 1), the paper's eq. (10) coefficient. Holds only at q = 1/2, which the paper does
    not assume.
- alias: eq_10_general
  label: "Equation (10)"
  grade: repair
  back_translation: |
    For every q in (0,1): τ̂_m = (1/n) Σ_i L_i with L_i = (ρ w̃_i/q + (1−ρ)(1−w̃_i)/(1−q))
    (z_i/p − (1−z_i)/(1−p)) Y_i(z). The paper's eq. (10) with the coefficient 2(2ρw̃ − ρ − w̃ + 1), which is
    correct only at q = 1/2, replaced by the general coefficient.
- alias: thm_5_corrected
  label: "Theorem 5"
  grade: extra hypothesis
  back_translation: |
    A sequence of fixed clusterings on n+1 units with weights v_n, outcome parameters and spillovers φ₁, φ₀ of
    any size, |Y_i(z)| ≤ Y, clusters of size at most s, ρ_n ≥ 1, Δ_n bounding the two-sided neighbour count with
    (Δ_n+1)⁸/(n+1) → 0, and sd(√(n+1) τ̂_m/ρ_n) ≥ σ_min > 0 for every n. Then for every x,
    P((τ̂_m − Eτ̂_m)/sd τ̂_m ≤ x) → Φ(x). This is the paper's condition (1) with d replaced by the two-sided Δ,
    ρ_n ≥ 1, and the sd floor for all n rather than liminf; the clustering and ρ are arbitrary, not Algorithm 1's.
- alias: thm_5_random_kolmogorov
  label: "Theorem 5"
  grade: weaker
  back_translation: |
    For a finite design DL over clusterings, each of size at most s, ρ ≥ 1, Δ bounding the two-sided neighbour
    count, |Y| ≤ Y, and a conditional sd floor sd(√n τ̂_m/ρ | l) ≥ σ_min for EVERY clustering l: for every x,
    the sup distance |P_{(l, design)}((τ̂_m − E[τ̂_m | l])/sd(τ̂_m | l) ≤ x) − Φ(x)| is at most a Rinott
    bound in k = (Δ+1)²s, N = n, B = 2 termBound/(σ_min √n). The statistic is centred and scaled by the
    mean and sd GIVEN the clustering, a different statistic from the paper's unconditional
    (τ̂_m − Eτ̂_m)/sd τ̂_m, and a finite-n bound, not an asymptotic statement.
- alias: thm_5_random_clt
  label: "Theorem 5"
  grade: weaker
  back_translation: |
    Sequence version of the previous entry: clusterings drawn from finite designs DL_n, cluster size ≤ s,
    ρ_n ≥ 1, (Δ_n+1)⁸/(n+1) → 0, conditional sd floor for every n and every clustering l. Then the
    distribution function of the conditionally standardised statistic (τ̂_m − E[τ̂_m | l])/sd(τ̂_m | l),
    probability over (l, design), converges to Φ(x). Conditional on the clustering, not the paper's
    unconditional statement.
- alias: thm_5_alg2
  label: "Theorem 5"
  grade: weaker
  back_translation: |
    Algorithm 2 with integer rates (token ranking), parts of at most s units, eigen relation with λ_n, |Y| ≤ Y,
    (Δ_n+1)⁸/(n+1) → 0, conditional sd floor sd(√n τ̂_m/λ_n | ranking) ≥ σ_min for every ranking: the CDF over
    (ranking, design) of the standardised statistic (τ̂_m − E[τ̂_m | ranking])/sd(τ̂_m | ranking) converges to
    Φ. Conditional on the clustering, with the fixed-cluster rate (Δ+1)⁸ rather than the paper's d¹²; the
    paper's unconditional statement is not proved.
- alias: lemma_7_corrected
  label: "Lemma 7"
  grade: repair
  back_translation: |
    v_ii = 0, any clustering and real ρ, |Y_i(z)| ≤ M with the linear model: Var τ̂_m ≤ (|ρ| sqrt(M² η/(q p(1−p)) +
    γ² δ) + |1−ρ| sqrt(M² η/((1−q)p(1−p)) + γ² δ_b))². The paper's V̂_1 with the plug-in arm bounds, the Bernoulli
    arm corrected (η, δ_b in place of 1/n) and no doubled square root.
- alias: lemma_8_corrected
  label: "Lemma 8"
  grade: repair
  back_translation: |
    Algorithm 2 hypotheses of thm_4_corrected (integer rates, parts ≤ s units, Σ|v| ≤ 1, Δ): total
    Var τ̂_m ≤ (|λ| sqrt(M² (s/n)/(q p(1−p)) + γ² (s/n)) + |1−λ| sqrt(M² (s/n)/((1−q)p(1−p)) + γ²/n))² +
    γ² λ s³ Δ²/n. The paper's V̂_2 with the extra λ s³Δ² γ²/n term and the Bernoulli arm corrected.
- alias: lemma_5_singular
  label: "Lemma 5"
  grade: counterexample
  back_translation: |
    For any weights v, the design matrix with rows (1, z_i, Σ_j v_ij z_j) at the all-control assignment z = 0
    has first column 1 and the other two columns 0, so det(DᵀD) = 0: OLS is undefined there. Since the
    Bernoulli and mixed designs put positive mass on z = 0, the regression adjustment estimator of Lemma 5 is
    not defined under them.
- alias: lemma_5_ols
  label: "Lemma 5"
  grade: repair
  back_translation: |
    For a finite design D with design matrices X(ω) (units by coefficients) such that XᵀX is invertible for
    every ω, errors ε(ω) with E[ε_i 1{X = M}] = 0 for every matrix M and unit i (exogeneity given the whole design
    matrix), response y = Xθ + ε: E[OLS coefficient j] = θ_j. The paper's condition (3) conditions on the
    covariates X_i only, and no rank condition is stated.
- alias: lemma_5_corrected
  label: "Lemma 5"
  grade: repair
  back_translation: |
    For a design D over assignments z(ω) such that the regression matrix R(z) (rows (1, z_i, Σ_j v_ij z_j)) has
    RᵀR invertible for every ω, and errors with E[ε_i 1{R(z) = M}] = 0 for every M, responses Y_i = a + b z_i +
    γ Σ_j v_ij z_j + ε_i: E[β̂ + γ̂ w̄] = b + γ w̄ for any level w̄. Unbiasedness of the paper's τ̂_rg with the
    coefficient sum evaluated at a fixed w̄ (the paper's Σ_{j in N_i} v_ij depends on i), without condition (2).
- alias: lemma_9
  label: "Lemma 9"
  grade: repair
  back_translation: |
    Let G be a finite simple graph on V and X_i (i in V) measurable, centered, fourth-moment random
    variables such that for all disjoint A, B subsets of V with no G-edge between A and B, the
    families (X_a)_{a in A} and (X_b)_{b in B} are independent (a strong dependency graph). Let D
    bound |{i} union N_G(i)| for every i, and let W = sum X_i have E W^2 = 1. Then
    d_W(law W, N(0,1)) <= 2 sqrt(2/pi) D^{3/2} sqrt(sum E X_i^4) + D^2 sum E |X_i|^3.
    Compared with the printed Lemma 9 (Ross 2011, as cited): (i) the independence hypothesis is the
    dependency-graph one, with D counting graph neighbours, not "the number of j with X_j dependent
    on X_i" (pairwise), under which the printed lemma is false (pairwise independent parities give
    D = 1 with W1 near sqrt(2/pi)); (ii) unit variance sigma = 1 (the general sigma is the scaling
    in ExperimentLib.Probability.CentralLimitTheorem.DependencyGraph, not this alias);
    (iii) the constant sqrt(28)/sqrt(pi) is replaced by sqrt(8)/sqrt(pi) = 2 sqrt(2/pi), which is
    smaller, so the conclusion is stronger than the printed one under the stronger hypothesis.
    The repair is graded against the finding that the printed lemma fails under pairwise D.
```

## Proof sketches

```yaml
- label: "Lemma 1"
  sketch: |
    The weighted linear model is an instance of the Core linear-exposure model with coefficient matrix B_ij = beta_i 1{j = i} + gamma v_ij (`wlin_eq_linB`), so the Core bias formula `bias_linB` for cluster designs applies. It gives TTE minus E[tau_cb] equal to the weight of the pairs split by the clustering, which is (gamma/n) sum v_ij 1{c(i) != c(j)} (`gate_sub_E_tauHat_eq`). The diagonal never enters the cut, so v_ii = 0 is not needed.
- label: "Lemma 2"
  sketch: |
    The Lean proof computes both arm means for the model with separate treated and control spillovers phi_1 and phi_0 (`E_tauC_wlin`, `E_tauB_wlin`, `gate_wlin`) and combines them into the exact bias E[tau_m] - TTE = phibar (rho W_in - W)/n with phibar = (1-p) phi_1 + p phi_0 (`bias_tauM_wlin`). Setting rho = W/W_in gives unbiasedness (`E_tauM_jwRho_eq_gate`), also when phi_1 differs from phi_0, because the Bernoulli arm's spillover term cancels between the arms; the printed proof's E[tau_b] = beta-bar holds only for phi_1 = phi_0. The converse needs phibar != 0 (`E_tauM_eq_gate_iff`), and at gamma = 0 every rho is unbiased (`E_tauM_eq_gate_of_no_spill`), so the printed "if and only if" holds only for gamma != 0.
- label: "Lemma 3"
  sketch: |
    Write tau_c as (1/(nq)) times a sum of cluster blocks X_c. Under the linear model two blocks are correlated only through reciprocal cross-cluster weights, Cov(X_c, X_c') = q^2 gamma^2 u(c,c') u(c',c) (`cov_armBlock`), which sums to gamma^2 delta exactly (`var_tauC_eq`). Within a block, X_c = f_c (K_c g_c(1) + (1-K_c) g_c(0)) with g_c(b) independent of the cluster's own sites (`armBlock_split`, `gBlk_dependsOn`), so Var X_c is at most M^2 |c|^2 q/(p(1-p)) (`var_armBlock_le`) and at least L^2 |c|^2 q/(p(1-p)) for outcomes at least L (`var_armBlock_ge`); this gives the two-sided bound (`var_tauC_bounds`). The printed lower-half argument in A.1 subtracts a second term bounded only by a constant of order Y_M^2 times eta, and its middle display is not an identity, so for Y_M much larger than Y_L it can go negative; the Lean route avoids it by computing the block variance exactly.
- label: "Corollary 1"
  sketch: |
    The printed proof treats the Bernoulli arm as a cluster design with singleton clusters, but arm membership is drawn per original cluster. With one cluster, y_i(1) = 2 and y_i(0) = 1, tau_b is zero with probability q and otherwise equals the Bernoulli-design estimator with mean 1, so Var tau_b is at least q/(1-q) for every n (`var_tauB_single_cluster`), which rules out any bound K/(n(1-q)p(1-p)) (`not_var_tauB_le_inv_n`). The repair is Var tau_b at most M^2 eta/((1-q)p(1-p)) + gamma^2 delta_b with delta_b at most 1/n (`var_tauB_le`, via `cov_bernUnit` and `deltaB_le`); the 1/n rate then needs bounded cluster sizes.
- label: "Equation (6)"
  sketch: |
    The tagged statement is the last inequality of the printed chain: Var(rho A + (1-rho) B) is at most 2 rho^2 Var A + 2 (1-rho)^2 Var B, from (a + b)^2 at most 2a^2 + 2b^2 applied to the centred arms (`var_tauM_le_two`). The first inequality of the chain, the Cauchy-Schwarz bound (|rho| sd A + |1-rho| sd B)^2, is the general lemma `Var_linear_le_sq` (expand the variance and bound the covariance by `abs_Cov_le`), tagged as `eq_6_cauchy_schwarz` with a = rho, b = 1 - rho.
- label: "Lemma 4"
  sketch: |
    Bound the cluster-to-cluster weights by absolute values: |u(c,c')| is at most the absolute weight from c to c', and the reverse weight |u(c',c)| is at most the cluster size s because each row has absolute sum at most 1. Then the double sum over pairs of clusters is at most s times the total absolute weight, which is at most s n, so delta is at most s/n (`deltaJW_le`); the same argument with singleton clusters gives delta_b at most 1/n (`deltaB_le`), and eta = sum |C_k|^2/n^2 is at most s/n (`eta_le`). A.2's third line has x_ii' where x_ij' is meant, which does not affect the argument.
- label: "Theorem 6"
  sketch: |
    Take Delta bounding the number of units each unit interacts with in either direction. A greedy induction on a vertex set S picks the heaviest pair {a,b} (weight v_ab + v_ba) inside S, matches it, and recurses on S minus {a,b}; at most 4 Delta ordered pairs in S touch a or b and each is no heavier than the picked pair, so the total pair weight in S is at most 4 Delta times the matching's value (`exists_matching`). With S the whole vertex set, the pair clustering of the matching keeps within-cluster weight at least W/(2 Delta) (`exists_pair_clustering`). This replaces A.8's decomposition into matchings by a direct greedy argument, and it needs Delta to count both directions. With the paper's out-degree d it fails: on the directed star d = 1 and W = n, while within-cluster weight is at most the hub cluster's size (`inW_starW_le`), so any clustering into pairs keeps at most 2 < n/2 (`totW_starW_gt_two_mul_inW`).
- label: "Theorem 1"
  sketch: |
    Counterexample: on the directed star every unit points at the hub (out-degree d = 1), so W = n, while any clustering has within-cluster weight at most the hub cluster's size, giving rho^2 eta at least 1 (`inW_starW_le`, `star_rho_sq_eta_ge_one`). For the constant instance the exact variance is rho^2 eta/(qp(1-p)) + (1-rho)^2/(n(1-q)p(1-p)) (`var_tauM_const`), so Var is at least 1/(qp(1-p)) for every n (`star_var_ge`, `not_var_tauM_le_outdeg_sq`). Repair: with Delta counting interactions in both directions, the pair clustering of Theorem 6 has rho at most 2 Delta, eta and delta at most 2/n and delta_b at most 1/n (Lemma 4), and Equation (6) with the corrected arm bounds `var_tauC_le` and `var_tauB_le` gives Var at most Delta^2 (16 M^2/(q(1-q)) + 6 gamma^2)/(np(1-p)) (`exists_matching_var_tauM_le`). For Algorithm 1's output, a maximum weight matching also has rho at most 2 Delta (`maxMatching_totW_le`), and for rho at least 1/2 every clustering has Var at most (2M^2/(1-q) + 4 gamma^2) S/(p(1-p)) (`var_tauM_le_jwS`), so any clustering whose surrogate S is at most the matching's is covered (`var_tauM_le_of_matching`); with signed weights |rho| is only bounded below by W/n, which adds a factor (1+n/W)^2 that the theorem as stated cannot drop (`var_tauM_le_of_matching_signed`, `var_tauM_signed_unbounded`).
- label: "Theorem 2"
  sketch: |
    Step 1 of A.4 is right: for the constant instance the arms are uncorrelated and Var tau_m = rho^2 eta/(qp(1-p)) + (1-rho)^2/(n(1-q)p(1-p)) exactly (`var_tauM_const`). Step 2 is false: the count of within-cluster type-2 edges (2-a) holds only for runs of consecutive units, but {b, b+kappa, ..., b+d kappa} is a clique of d+1 units with d(d+1) edges. Clustering the cycle into these cliques (`cliqueClus`) gives eta = (d+1)/n and rho at most D/d with D = 2(kappa-1+d), hence n p(1-p) Var at most (D/d)^2 ((d+1)/q + 1/(1-q)) (`var_cliqueClus_le`), which is O(d) while the claimed rate is min{kappa d, d^2/kappa}; at kappa = s, d = s^2 the ratio falls like 1/s (`exists_cycle_var_tauM_lt`). The repair is rho^2 eta at least delta W^2/n^3 for every clustering, by Cauchy-Schwarz over units (`inW_sq_le`, `rho_sq_eta_ge`), so Var is at least delta/(nqp(1-p)) when W = n (`var_tauM_const_ge_delta_n`).
- label: "Remark after Theorem 2"
  sketch: |
    A fixed clustering is a point-mass randomized clustering, so the remark fails already there because Theorem 2 does (`exists_cycle_var_tauM_mix_lt`, which reuses the clique counterexample under the mixture design). For weight-invariant clusterings the remark is not refuted: for any finite design over clusterings and any rho the constant instance has Var = rho^2 E[eta]/(qp(1-p)) + (1-rho)^2/(n(1-q)p(1-p)) (`var_tauM_const_mix`), and if rho E[W_in] = W, Jensen with the pointwise bound W_in^2 at most n^3 eta/delta (`inW_sq_le`) gives rho^2 E[eta] at least delta W^2/n^3 (`rho_sq_E_eta_ge`). So Var is at least delta W^2/(n^3 qp(1-p)) (`var_tauM_mix_ge`), which covers Algorithm 2 with integer clock rates, since Lemma 6's condition implies rho E[W_in] = W (`rho_E_inW_of_pr_same`, `var_tauM_partCluster_ge`). With the paper's real exponential clocks the clustering takes finitely many values and each fiber is measurable, so its law is a finite design (`clusterLaw`) and clock integrals of functions of the clustering are expectations under it (`integral_comp_partClusterR`); the race probability 1/lambda (`race_prob`) gives Lemma 6's condition for that design, and `var_tauM_mix_ge` gives the same bound over the clocks and the design for any positive eigenvector (`var_tauM_partClusterR_ge`). This is weaker than the printed Omega(min{kappa d, d^2/kappa}).
- label: "Remark before Lemma 6"
  sketch: |
    Fix the clustering law, rho and gamma != 0, and suppose the estimator is unbiased for every weight matrix supported on the edge set E with absolute row sums at most 1 and nonnegative total. For an edge (a,b) put weight 1 on it and 0 elsewhere (`edgeW`); this is admissible because E has no loops. Eq. (9) (`bias_randomized`) gives bias gamma (rho P(c(a) = c(b)) - 1)/n, so rho P = 1; since P is at most 1 and positive, rho is at least 1 and P = 1/rho (`rho_pr_same_of_weightInvariant`).
- label: "Equation (9)"
  sketch: |
    Condition on the clustering drawn from a finite design independent of the mixed-design coins. For each clustering the bias is phibar (rho W_in(l) - W)/n by Lemma 2's computation (`bias_tauM_wlin`), and averaging over the draw replaces the indicator 1{c_l(i) = c_l(j)} by its probability, giving phibar (rho sum v_ij P(c(i) = c(j)) - W)/n (`bias_randomized`). With phi_1 = phi_0 = gamma this is the printed display.
- label: "Lemma 6"
  sketch: |
    Apply `bias_randomized`: if every pair with v_ij != 0 shares a cluster with probability 1/rho, the sum is rho (1/rho) W - W = 0, so the estimator is unbiased (`E_tauM_eq_gate_of_pr_same`). The Lean statement needs only rho != 0 and the probability condition on pairs with nonzero weight; the paper's rho at least 1 is automatic from a probability 1/rho at most 1.
- label: "Theorem 3"
  sketch: |
    For a proper edge partitioning every interacting pair lies in exactly one part (`hpart`), so the pair shares a cluster exactly when that part wins its race with the parts it meets, and two winners never meet (`sel_eq_of_meet`, `partCluster_eq_iff`). With integer rates the exponential race is a token ranking: the best of w uniform tokens has minus-log law Exp(w), so part g wins with probability w_g / sum over parts meeting g of w_h (`Pr_sel`), which is 1/lambda when M w = lambda w; then Lemma 6 gives unbiasedness (`E_tauM_partCluster_eq_gate`). The real-clock version proves the exponential race formula directly (`race_prob`, `Pr_sameCluster_real`, `E_tauM_partClusterR_eq_gate`) and takes any positive eigenvector, so it does not need integer rates, and it takes a positive eigenvector as a hypothesis. For a connected network the hypothesis is discharged (`JiangWangPerron.lean`): walk along a path of the interaction network; consecutive edges share a unit, and each edge lies in some part, so the parts along the path form a chain of meeting parts, and M (with positive diagonal) is irreducible (`isIrreducible_incM`). TauCeti's Perron-Frobenius theorem then gives a positive eigenvector, shows every nonzero nonnegative eigenvector is a positive multiple of it (`pos_of_incM_eigen`), and bounds every complex eigenvalue by its eigenvalue (`norm_le_of_incM_eigen`), so the rates and rho are the paper's omega and lambda* (`E_tauM_partClusterR_eq_gate_of_connected`).
- label: "Theorem 4"
  sketch: |
    Counterexample: on the directed star take the finest proper edge partitioning, {(1,0),(0,1)} and {(i,0)} for i at least 2 (the first two edges must share a part); every part contains the hub, so M is the all-ones matrix and rho = lambda* = n-1. For the constant instance Var is at least rho^2 eta/(qp(1-p)) with eta at least 1/n (`eta_ge_inv`), giving (n-1)^2/(n q p(1-p)) under every clustering (`star_var_rho_ge`, `not_var_tauM_le_outdeg_cube`); the failing step is A.6's sum of M_ij being O(d), which needs d to bound in-degrees too. Repair with Delta, parts of at most s units spanned by their edges and integer rates: the law of total variance splits Var into the conditional arm bounds, with eta and delta at most s/n, and Var(E[tau_m | clustering]), bounded by enumerating all token rankings and counting the covariance pairs (`var_condMean_partCluster_le`, `var_tauM_partCluster_le`).
- label: "Equation (10)"
  sketch: |
    Expand tau_m = rho tau_c + (1-rho) tau_b term by term over units. With the arm flag w_i the coefficient of (z_i/p - (1-z_i)/(1-p)) Y_i is rho w_i/q + (1-rho)(1-w_i)/(1-q), divided by n (`tauM_eq_sum`). At q = 1/2 this equals 2(2 rho w_i - rho - w_i + 1) by a ring identity (`coefM_half`), but for other q the printed coefficient is wrong.
- label: "Lemma 9"
  sketch: |
    The Lean result is ExperimentLib's port of PaperLib's dependency-graph Wasserstein bound (`w1_stdNormal_of_dependencyGraph_fourthMoment`): from a dependency graph build local-dependence neighbourhoods (`isLocalDependencyNeighborhood`), apply the Stein-method bound W1 <= sqrt(Var(sum X_i S_i)) sqrt(2/pi) + sum E|X_i S_i^2| with S_i the neighbourhood sum, and bound the variance by 4 D^3 sum E X_i^4 and the cubic term by D^2 sum E|X_i|^3. With unit variance this is Ross's Theorem 3.5 with sqrt(8) in place of sqrt(26) (and the paper's sqrt(28)); the general-sigma form follows by scaling. The printed pairwise-dependence reading is false: the 2^k - 1 parities of k signs are pairwise independent but their sum is prod(1 + e_i) - 1, far from normal.
- label: "Theorem 5"
  sketch: |
    For a fixed clustering write tau_m as an average of the terms L_i of `tauM_eq_sum`; each term depends only on the arm flags, cluster coins and unit coins of unit i and its neighbours (`termM_dep`), so with clusters of at most s units and every unit interacting with at most Delta units in either direction each term depends on at most s(Delta+1)^2 others (`card_depM_le`). The ExperimentLib growing-degree dependency-graph CLT (Rinott's Kolmogorov bound from PaperLib, `Deps.stein_cdf_clt_of_depGraph_growing`) gives a Kolmogorov distance of order sqrt((Delta+1)^8/n), so the standardized estimator converges to N(0,1) (`tendsto_cdf_tauM_std`); the paper's Wasserstein bound of Ross (Lemma 9) is not used. The printed D = O(d^2) fails with d the out-degree (on the directed star D = n-1). For condition (2) the Lean proves only a conditional statement: condition on the clustering, apply the fixed-clustering bound, and average (`kolmogorov_tauM_randomized`, `clt_randomClustering`, `tendsto_cdf_tauM_partCluster`), which standardizes by the conditional mean and sd, not the paper's unconditional ones.
- label: "Lemma 7"
  sketch: |
    Apply the Cauchy-Schwarz variance bound `Var_linear_le_sq` to rho tau_c + (1-rho) tau_b, then replace the arm variances by the corrected arm bounds M^2 eta/(qp(1-p)) + gamma^2 delta (`var_tauC_le`) and M^2 eta/((1-q)p(1-p)) + gamma^2 delta_b (`var_tauB_le`), using monotonicity of the square root (`var_tauM_le_arm_bounds`). As printed the lemma is not established: its bound for tau_b is the false Corollary 1 rate 1/n, and Var-hat carries a square root that Var-hat_1 takes again.
- label: "Lemma 8"
  sketch: |
    Use the law of total variance over Algorithm 2's clustering. The conditional part is bounded by the Lemma 7 style arm bounds with eta and delta at most s/n, and Var(E[tau_m | clustering]) is at most gamma^2 lambda s^3 Delta^2/n, by the token-ranking covariance count already used for Theorem 4 (`var_condMean_partCluster_le`, `var_tauM_partCluster_le_arms`). The paper's second term uses (Y_M - Y_L)^2 d^2 lambda* where the proof gives gamma^2, and again the out-degree d where Delta is needed.
- label: "Lemma 5"
  sketch: |
    As printed the lemma is not well posed: OLS needs D'D invertible, and on the all-control assignment the z column is zero, so the determinant vanishes (`regMatrix_allControl_singular`); all-treated is singular too, and every design in the paper gives these assignments positive probability. Condition (3) also conditions on the interference covariates only, while the OLS error (D'D)^{-1} D' eps depends on the whole design matrix. The corrected lemma writes the OLS coefficient as theta + (D'D)^{-1} D' eps, and if E[eps_i 1{D = M}] = 0 for every matrix M then E[f(D) eps] = 0 for every function f of D (`E_mul_of_exog`), so the coefficients are unbiased (`ols_unbiased`) and E[beta-hat + gamma-hat w-bar] = beta + gamma w-bar (`E_tauRg_eq`), without condition (2). The invertibility hypothesis fails for the paper's designs, so the repaired lemma is vacuous there and applies only to designs supported on full-rank assignments (`E_tauRg_eq_random3`).
```

## Review 2026-10-04 (round 2: Theorems 1 signed, 3, 4, 5, Lemmas 7-8)

Independent review of 3b40cd0 against the LaTeX of arXiv:2309.00141 (§3.1, §3.3, §4.1, §5, §6,
read again for this review). No error found in a round-2 statement; nothing in the Lean was
changed. Added `lean/ClusterSel/JiangWangWitness.lean` (imported by `ClusterSel.lean`) and
one Python test.

**Statements.**

- *Integer rates for `Exp(ω)` clocks.* Checked: the best of `w` iid uniform tokens has
  `-log` equal to the minimum of `w` iid `Exp(1)`, which is `Exp(w)`; the token ranking is the
  order of iid uniforms, so "g's top token beats every token of the parts g meets" is exactly
  "`X_g < X_h` for all `h` meeting `g`" (the paper's `M_gg = 1` is the `self_mem_meets`
  case). Parts independent, so the joint law of winners is that of Algorithm 2, not only the
  marginals `Pr_sel` (the variance proof needs `cov_sel`). Only rational Perron vectors are
  covered, as disclosed.
- *`hpart`.* The paper's two conditions (disjoint edge sets; `E_k` contains every edge inside
  `V(E_k)`) give exactly "each edge lies in one part and no other part contains both ends";
  the Lean asks this of every pair with `v_ij ≠ 0` only, and lets `V g` be any nonempty set
  (the paper's `V(E_k)` is spanned by its edges; `hspan` restores that for Theorem 4). So
  Theorem 3 is slightly more general than the paper. Positivity of `w` (`hw`) is needed:
  a zero rate is an infinite clock that never wins (the paper's eigenvector can have zero
  entries when `M` is reducible; see the A.5 point above).
- *Theorem 4 with `Δ`.* `nbrCount` counts `j` with `v_ij ≠ 0 ∨ v_ji ≠ 0`, so `Δ` bounds in-
  and out-degree together (the paper's `d`); with `s` fixed the bound is `O(Δ³/(n p(1-p)))`
  as in the paper. `hM : |Y| ≤ M` is implied by Assumption 2 (`M = Y_M`).
- *Lemmas 7-8, signed Theorem 1.* As disclosed in `handoff-m17.md`; the printed Lemma 7/8
  statements use Corollary 1 and a doubled square root.
- *Theorem 5.* Differences from the paper, all disclosed except the first two:
  (i) `hσ` is `σmin ≤ sd` for every `n`, not `liminf σₙ² > 0`; the two agree after dropping
  finitely many `n` and reindexing (the `n = 0` stage is the satisfiable case here, because
  `card U = n + 1`, see the witness); (ii) `ρₙ ≥ 1` is assumed (automatic for nonnegative
  weights, which covers Algorithm 1's output; the paper does not say); (iii) a fixed
  clustering (condition (1) only; condition (2), Algorithm 2's random clustering, is not
  proved); (iv) `(Δₙ+1)⁸/(n+1) → 0` with `Δ` the two-sided count, for `d⁸/n → 0`; (v) general `q`
  (eq. (10)'s coefficient).

**Non-vacuity** (`JiangWangWitness.lean`, `lake build` clean, standard axioms only).

- `E_tauM_partCluster_triangle`, `var_tauM_partCluster_triangle`: the triangle on 3 units (weights `1/2` off the
  diagonal), parts `V g = univ.erase g` (its three edges), unit rates, `λ = 3`, `s = 2`,
  `Δ = 2`, spillover outcome `Yᵢ = ∑ⱼ vᵢⱼzⱼ` (`γ = 1`, `M = 1`). Every hypothesis of both
  theorems is discharged, including the proper partition, `hspan`, `hrow` and `Mw = λw`.
- `tendsto_cdf_tauM_singletons`: units `Fin (n+1)`, singleton clusters, `v = 0`, `Yᵢ ≡ 1`, `ρ = 1`,
  `s = 1`, `Δₙ = 0`, `σmin = (q p(1-p))^{-1/2}`; `Var(√(n+1) τ̂_m) = 1/(q p(1-p))` exactly for
  every `n` (`var_tauM_const`), including `n = 0`. Limits: the instance has no interference
  (`Δₙ` bounded), so it shows the hypotheses are consistent but not that they hold with
  growing `Δₙ`; no growing-degree instance with a proved variance lower bound is in the
  repo.
- Hypotheses do not trivialize the conclusions: Theorem 3's conclusion is an equality that
  fails for `ρ ≠ λ` (`test_jw_theorem3_and_theorem4_corrected` with `λ = 2` fails), Theorem
  4's bound is an upper bound with room (the 4-cycle test is within a factor 4 to 20 of it).

**Python mirrors, mutation checks** (one change each to a copy, then reverted). Failing:
winner test flipped; `λ = 3 → 2`; Theorem 4 bound divided by 20 or 100; Eq. (10) coefficient
replaced by the `q = 1/2` form (fails at `q = 2/5`); a rate vector breaking `Mw = λw`.
Surviving, because the claims are slack upper bounds on these examples: Theorem 4 bound
divided by 4; Lemma 8's clock term divided by 20; dropping `(1 + n/W)²` in the signed bound;
`|1 - ρ| → |ρ|` in Lemma 7. So the tests would not catch a constant that is too large, only
one that is too small by more than the slack. Added `test_alg2_same_cluster_probability_weighted`:
for `w = (2,1,1,1,1)` on 5 parts over 8 units, every pair in every part shares a cluster iff
its part wins (`partCluster_eq_iff`), with probability exactly `1/3`; for unit rates (not an
eigenvector) it is not `1/3`. Theorem 5 itself has no numerical mirror (asymptotic); only
eq. (10) and the dependency count are checked (`test_eq10_general_q_and_dependency_count`).

**Build and axioms.** Full `lake build` passes (8826 jobs, with the witness file);
`#print axioms` on every round-2 theorem listed above and the three witnesses gives only
`propext`, `Classical.choice`, `Quot.sound`; no `sorry`/`admit` in `JiangWang*.lean` or
`RandomRanking.lean`. `uv run pytest -q tests/test_exact_jiang_wang.py` passes (108 tests; the file
is `cluster-randomization/tests/test_exact_jiang_wang.py` on branch `cluster-randomization`, not this project's `tests/`).
