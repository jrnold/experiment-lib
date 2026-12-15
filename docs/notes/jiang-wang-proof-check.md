# Proof check: Jiang & Wang, mixed randomization under network interference

**Date:** 2026-09-30 (updated 2026-10-01: Lemma 3's lower half, Algorithm 1, Theorems 3–5; 2026-12-09: randomized clusterings, real clocks, signed factor, Lemma 5)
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
  | Eq. (6) (`Var τ̂_m ≤ 2ρ²Var τ̂_c + 2(1−ρ)²Var τ̂_b`)                                                 | inequality      | **True** (`var_tauM_le_two`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
  | Lemma 4 (`δ ≤ max_k \|C_k\|/n`)                                                                   | bound           | **True** (`deltaJW_le`); also `δ_b ≤ 1/n` (`deltaB_le`), `η ≤ s/n` (`eta_le`; `test_jw_lemma4_delta_bounds`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
  | Theorem 6 (A.8: a matching carries `≥ W/(2d)`)                                                    | combinatorial   | **True if `d` bounds the number of units interacting in either direction**; proved by a greedy argument (`exists_matching`, `exists_pair_clustering`; `test_jw_theorem1_corrected`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                           |
  | **Theorem 1** (`Var τ̂_m = O(d²/(np(1−p)))`, `d = maxᵢ\|𝒩ᵢ\|`)                                     | upper bound     | **False with the paper's `d`** (out-degree): on a directed star every clustering has `Var τ̂_m ≥ 1/(qp(1−p))` with `d = 1` (`star_var_ge`, `not_var_tauM_le_outdeg_sq`; `test_star_*`). **Corrected** with `Δ` = interacting units in either direction, for the pair clustering: `Var τ̂_m ≤ Δ²(16M²/(q(1−q)) + 6γ²)/(np(1−p))` (`exists_matching_var_tauM_le`; `test_jw_theorem1_corrected`)                                                                                                                                                                                                                                                                                                                                                 |
  | Theorem 2, step 1 (`Var τ̂_m ≥ ρ²Var τ̂_c` for the constant instance)                               | exact formula   | **True**, exactly `ρ²η/(qp(1−p)) + (1−ρ)²/(n(1−q)p(1−p))` (`var_tauM_const`, `var_tauM_const_ge`; `test_var_tauM_const`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | **Theorem 2** (`Ω(min{κd, d²/κ}/(np(1−p)))` under any clustering; `Ω(d^1.5)` at `κ = √d`)         | lower bound     | **False.** Clique clusters on the `(d, κ)`-cycle give `O(d/(np(1−p)))` (`var_cliqueClus_le`, `exists_cycle_var_tauM_lt`; `test_theorem2_counterexample`, `test_theorem2_ratio_goes_to_zero`). Step (2-a) of the proof is wrong. Corrected lower bound `ρ²η ≥ δW²/n³` (`rho_sq_eta_ge`; `test_corrected_lower_bound`), so `Var τ̂_m ≥ δ/(nqp(1−p))` when `W = n` (`var_tauM_const_ge_delta_n`; `test_corrected_lower_bound_variance`). The remark that it covers randomized clusterings fails already for deterministic clusterings (point mass, `exists_cycle_var_tauM_mix_lt`); it is not refuted for weight-invariant randomizations (Lemma 6's class), where only the weaker corrected bound is proved: `Var τ̂_m ≥ δW²/(n³qp(1−p))` whenever `ρE[W_in] = W` (`var_tauM_mix_ge`; Algorithm 2 with integer rates only, `var_tauM_partCluster_ge`; §8)                                                                                                                                                                                                                                                                                                  |
  | Eq. (9) and Lemma 6 (randomized clusterings; `P(c(i) = c(j)) = 1/ρ` ⇒ unbiased)                   | exact formula   | **True** (`bias_randomized`, `E_tauM_eq_gate_of_pr_same`; `test_jw_lemma6_randomized_clusterings`). The "only way" remark before it is not formalized                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |
  | Theorem 1 for Algorithm 1's output (maximum weight matching, then merges lowering `S`)            | upper bound     | **True with `Δ` and nonnegative weights.** A maximum weight matching has `ρ ≤ 2Δ` (`maxMatching_totW_le`); with the corrected arm bounds and `ρ ≥ 1/2`, `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)S/(p(1−p))` (`var_tauM_le_jwS`); so every clustering with `S` at most the matching's has `Var τ̂_m ≤ (2M²/(1−q) + 4γ²)Δ²(8/q + 2 + 4/(1−q))/(np(1−p))` (`var_tauM_le_of_matching`; `test_jw_theorem1_algorithm1`). Signed weights: `\|ρ\| ≥ W/n`, so `Var τ̂_m ≤ (2M²(1 + (1+n/W)²q/(1−q)) + 4γ²)Δ²(8/q+2+4/(1−q))/(np(1−p))` (`var_tauM_le_jwS_signed`, `var_tauM_le_of_matching_signed`; `test_jw_theorem1_algorithm1_signed`, instances with `ρ = 1/3` and `−4/5`): `O(Δ²)` when `W = Θ(n)`. **The factor is needed for the theorem as stated** (every clustering with `S ≤ S(matching)`): with `W = 1/8`, `Δ = 2`, `M = 2`, `γ = 0`, `q = p = 1/2`, `Var τ̂_m ≥ 3/16` for every `n` (`var_tauM_signed_unbounded`). That clustering is not an output of the merge loop; for actual outputs the question is open in Lean, with exact numerical evidence that the factor is needed (`n·Var` grows on a signed cycle; §8) |
  | Theorem 3 (Algorithm 2 with `ρ = λ*` is unbiased)                                                 | exact           | **True when a positive eigenvector exists** (connected network). Lean for integer clock rates: exponential clocks only enter through their order, which for rates `w` is the token ranking (`Pr_sel`: part `g` wins w.p. `w_g/∑_{h meets g} w_h`; `sel_eq_of_meet`; `E_tauM_partCluster_eq_gate`; `test_alg2_win_probability_weighted`, `test_jw_theorem3_and_theorem4_corrected`). **Real clocks, any positive eigenvector** (irrational included; stronger than the paper's max-eigenvalue statement when `M` is reducible): `E_tauM_partClusterR_eq_gate` (`race_prob`, `Pr_sameCluster_real`; witness with `λ = 1 + √2` and no integer eigenvector, `E_tauM_partClusterR_path4`; §8). A.5 claims `M` is always irreducible; for a disconnected network whose parts have different Perron roots no positive eigenvector exists                                                                                                                                                                           |
  | **Theorem 4** (`Var τ̂_m = O(d³/(np(1−p)))` under Algorithm 2)                                     | upper bound     | **False with the paper's `d`.** Directed star: `d = 1`, parts of two units, every part contains the hub, so `ρ = λ* = n − 1` and `Var τ̂_m ≥ (n−1)²/(nqp(1−p))` under every clustering (`star_var_rho_ge`, `not_var_tauM_le_outdeg_cube`; `test_theorem4_counterexample_star`). (A6) needs `d` to bound in-degrees too. A.6 also cites Corollary 1. **Corrected** with `Δ`, parts of at most `s` units spanned by their edges, integer clock rates: `Var τ̂_m ≤ (2s³Δ²M²/(q(1−q)) + 4s³Δ²γ² + s⁴Δ³γ²)/(np(1−p))` (`var_tauM_partCluster_le`, via `var_condMean_partCluster_le`; exact enumeration over all rankings)                                                                                                                               |
  | Eq. (10) (`τ̂_m` as one sum with coefficient `2(2ρw̃ − ρ − w̃ + 1)`)                                 | identity        | **Only at `q = 1/2`** (`coefM_half`); in general the coefficient is `ρw̃/q + (1−ρ)(1−w̃)/(1−q)` (`tauM_eq_sum`; `test_eq10_needs_q_one_half`, `test_eq10_general_q_and_dependency_count`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       |
  | Theorem 5 (CLT under Algorithm 1 with `d⁸/n → 0` or Algorithm 2 with `d¹²/n → 0`)                 | asymptotic      | **Proof needs `Δ`**: `D = O(d²)` (A.7) fails on the directed star (`D = n − 1`, `d = 1`). **Corrected, fixed clustering** (condition (1)): with `ρₙ ≥ 1`, bounded outcomes, clusters `≤ s`, `(Δₙ+1)⁸/n → 0` and `sd(√n τ̂_m/ρₙ) ≥ σ_min > 0`, `(τ̂_m − Eτ̂_m)/sd ⇒ N(0,1)` (`tendsto_cdf_tauM_std`, dependency count `s(Δ+1)²` `card_depM_le`, via `Deps.stein_cdf_clt_of_depGraph_growing`). Condition (2), Algorithm 2's random clustering: **a conditional version only**, standardized by the mean and sd given the clustering, with Rinott's Kolmogorov bound, the fixed-cluster rate `(Δₙ+1)⁸/n → 0`, a conditional sd floor for every clustering and integer rates (`kolmogorov_tauM_randomized`, `tendsto_cdf_tauM_partCluster`; §8). It is centred at `E[τ̂_m | clustering]`, not the TTE, so it gives no confidence interval; the paper's unconditional statement is not formalized                                                                                                                                                                                                                                                                    |
  | Lemmas 7–8 (plug-in variance bounds)                                                              | bounds          | **As printed, not established** (Lemma 7's `Var̂(τ̂_b) = O(1/n)` is Corollary 1; doubled square root). **Corrected:** `Var τ̂_m ≤ (\|ρ\|√V̂_c + \|1−ρ\|√V̂_b)²` with `V̂_c = M²η/(qp(1−p)) + γ²δ`, `V̂_b = M²η/((1−q)p(1−p)) + γ²δ_b`, no inner root (`var_tauM_le_arm_bounds`, via Cauchy–Schwarz `var_add_le_sq`); Lemma 8 for Algorithm 2 adds `γ²λs³Δ²/n` (`var_tauM_partCluster_le_arms`; `test_jw_lemma7_corrected`, `test_jw_lemma8_corrected`)                                                                                                                                                                                                                                                                                           |
  | Lemma 5 (regression adjustment, Chin)                                                             | cited           | **Ill-posed as printed**: OLS is undefined on the all-control assignment (`regMatrix_allControl_singular`), and condition (3) conditions on the `Xᵢ` only. **Corrected**: with `DᵀD` invertible on every assignment and `E[εᵢ1{D = M}] = 0` for every design matrix `M`, `E[β̂ + γ̂w̄] = β + γw̄`, without condition (2) (`E_tauRg_eq`, `ols_unbiased`; §8). Vacuous for the paper's designs, which put mass on singular assignments; it applies to designs supported on full-rank assignments (`E_tauRg_eq_random3`)                                                                                                                                                                                                                                                                                                       |
  | Lemma 9 (Ross 2011, Thm 3.6)                                                                      | cited           | Statement matches Ross for dependency neighborhoods; the paper's "pairwise dependent" phrasing is weaker than Ross's hypothesis. Not formalized                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
  | Project: `ρ = 1/(1 − b_n)`, `τ̂_m = τ̂_c + (ρ − 1)(τ̂_c − τ̂_b)`                                      | bridge          | **True** without isolated units (`jwRho_graphWeights`, `tauM_eq_extrapolation`, `jw_unbiased_linearOutcome`; `test_bridge_rho_is_one_over_one_minus_bn`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                      |
  | Project: `τ̂_corr` unbiased "in expectation over the split" (`clustersel.extrapolation` docstring) | claimed         | **False with heterogeneous direct effects.** Two clusters of two units, no isolated units, a uniform split: `E[τ̂_corr] = GATE + 1/4`, even without interference (`tauCorr_split_biased`, `tauCorr_split_ne_gate`; `test_corrected_estimator_biased_over_split`)                                                                                                                                                                                                                                                                                                                                                                                                                                                               |
  | Project: `φ₁ ≠ φ₀`                                                                                | claimed new     | **True, and needs no change to Jiang & Wang's `ρ`** (`jw_unbiased_linearOutcome`). Given the split: `E[τ̂_arm] = GATE_arm − φ̄ b_arm` (`E_armHT_het`), `E[τ̂_corr] = (1+k)GATE_c − kGATE_u` (`E_tauCorr`), unbiased with a homogeneous direct effect (`E_tauCorr_homogeneous`)                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
  | Project: exact variance `(1+k)²V_c + k²V_u`                                                       | claimed new     | **True given the split when no edge crosses it** (`var_tauCorr_no_cross`, via `cov_arms_eq_zero`); otherwise a cross term `−2k(1+k)Cov` (`var_tauCorr`; `test_corrected_variance_and_cross_arm_covariance`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |
  | Project: optimal arm split `f* = √a/(√a + k)`                                                     | claimed new     | **True** for the working model `V_c = s₀²DE/f`, `V_u = s₀²/(1−f)` (`optimal_cluster_share`, `split_objective_ge`, `split_objective_at_opt`); the model itself is not derived                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
  | Project: break-even bias/SE `r*`                                                                  | claimed new     | **True** for the same model (`breakeven_iff`, `breakeven_nonneg`; `test_optimal_split_and_breakeven`)                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         |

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
graph is directed and `d` counts out-neighbors only.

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
`Ω(d^1.5)` corollary requires. For fixed `(d, κ)` as `n → ∞` the statement is vacuous, since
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
using randomized clusters" is not checked.

## 5. Eq. (9), Lemma 6 and Algorithm 2 (Theorems 3–5, Lemmas 7–9)

For a clustering drawn from any finite design `DL` independently of the mixed design, and a
fixed `ρ`, the bias is `φ̄(ρ∑ᵢⱼ vᵢⱼ P(c(i) = c(j)) − W)/n` (`bias_randomized`), eq. (9)
with separate spillovers. If every pair with `vᵢⱼ ≠ 0` shares a cluster with probability
`1/ρ`, the estimator is unbiased (`E_tauM_eq_gate_of_pr_same`; the paper asks it of every edge and `ρ ≥ 1`,
the Lean needs only `ρ ≠ 0`). Python: path `0–1–2` with clusterings `{01|2}`, `{0|12}` at
probability `1/2` each (`test_jw_lemma6_randomized_clusterings`). The paper's sentence that
this is "the only way" to be weight-invariant is not formalized.

**Theorem 3 (A.5), by hand.** For a proper edge partitioning (Definition 6) an edge `(i, j)`
lies in exactly one part's vertex set, so `i, j` share a cluster iff that part is selected,
which happens iff its exponential clock beats those of all intersecting parts:
probability `ω_k/(Mω)_k = 1/λ*` when `Mω = λ*ω` with `ω > 0`. Lemma 6 then gives
unbiasedness. The gap: A.5 asserts `M` is irreducible "since `M` can be associated with a
strongly connected graph". That holds only for a connected network. If the parts' incidence
graph has components with different Perron roots (e.g. one isolated edge, `λ = 1`, next to a
two-edge path, `λ = 2`), the eigenvector for `λ*` vanishes on the smaller component, the
clocks `Exp(0)` are undefined, and no single `ρ` makes every edge's probability `1/ρ`. The
theorem holds for connected networks (or per component with equal Perron roots). Not
formalized: Algorithm 2 needs continuous exponential clocks, outside `FiniteDesign`.

**Theorem 4 is false with the paper's `d` (Lean).** The directed star again: every unit
`i ≥ 1` points at the hub, the hub at unit 1, so `d = 1`. Its proper edge partition is
`{(1,0),(0,1)}, {(2,0)}, …, {(n−1,0)}`, parts of two units, all containing the hub, so `M` is
all ones and `ρ = λ* = n − 1` (every part is selected with probability `1/(n−1)`; any proper
partition with parts of at most `s` units gives `λ* ≥ (n−1)/(s−1)`). With that `ρ` the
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
- **Lemma 9** matches Ross (2011, Thm 3.6) for dependency neighborhoods; the paper's
  definition of `D` by pairwise dependence is weaker than Ross's hypothesis (independence of
  `Xᵢ` from all `Xⱼ` outside the neighborhood), which does hold here because the `Xᵢ` are
  functions of disjoint sets of independent coins.
- **Lemmas 7–8** are plug-in bounds built from Lemma 3's constants and Corollary 1's `1/n`
  for `τ̂_b`, so Lemma 7 is not established (Corollary 1 is false); both define `Var̂` with a
  square root and then take another. On the 5-unit Algorithm 1 outputs Lemma 7's bound holds;
  a failure needs large clusters with `ρ ≠ 1`, not searched for.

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
(`rho_E_inW_of_pr_same`), so the bound covers Algorithm 2 with `ρ = λ` (`var_tauM_partCluster_ge`), but
only with integer clock rates (the token-ranking model), not the real clocks of
`JiangWangClocks.lean`. Witnesses in `WitnessRandomized.lean`: the triangle with a uniformly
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
| Theorem 6 | conditional | `moderate` | Needs `d` to bound the degree in both directions; this is the gap behind Theorem 1. |
| Theorem 5 | conditional | `moderate` | The dependency count `D = O(d²)` fails on the directed star; only a fixed-clustering and a conditional version are proved. |
| Remark after Theorem 2 | corrected | `moderate` | The randomized-clusters remark fails for point-mass clusterings; only a weaker bound is proved. |
| Lemma 3 | asStated | `moderate` | The statement holds, but A.1's lower-half argument fails as written. |
| Lemmas 7, 8 | corrected | `moderate` | Not established as printed (they use Corollary 1 and a doubled square root). |
| Lemma 5 | corrected | `moderate` | Ill-posed as printed (OLS undefined on the all-control assignment, conditioning too weak); the corrected lemma is vacuous for the paper's designs. |
| Lemma 2 | conditional | `minor` | "Only if" needs `γ ≠ 0`; the proof's `E[τ̂_b] = β̄` fails for `φ₁ ≠ φ₀`. |
| Theorem 3 | conditional | `minor` | Needs a positive eigenvector; A.5's irreducibility claim fails for disconnected networks. |
| Equation (10) | conditional | `minor` | The coefficient is right only at `q = 1/2`. |
| Lemma 4 | asStated | `nit` | A.2's third line has `x_{ii'}` for `x_{ij'}`. |
| Lemma 9 (not formalized) | notFormalized | `nit` | "Pairwise dependent" is weaker than Ross's hypothesis, which holds here. |

## Not formalized

- The "only way" remark before Lemma 6.
- Algorithm 1's merge loop as a procedure (covered through its surrogate `S`). So whether
  actual Algorithm 1 outputs need the signed-weight factor is open in Lean, with numerical
  evidence that they do (§8).
- The §7 simulations.
- Theorem 5 under Algorithm 2 with the paper's unconditional standardization, and with real
  clock rates (the conditional, integer-rate version is proved, §8).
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
  `JiangWangRegression.lean`, `WitnessRandomized.lean`.
- `tests/test_exact_jiang_wang.py`: 17 exact tests for the 2026-12-09 modules. The 108 tests
  cited in the 2026-10-04 review are in `cluster-randomization/tests/test_exact_jiang_wang.py` on branch `cluster-randomization` (sibling project, not on
  main).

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
