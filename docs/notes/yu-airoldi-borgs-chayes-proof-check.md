# Proof check: Yu, Airoldi, Borgs & Chayes, "Estimating Total Treatment Effect in Randomized Experiments with Unknown Network Structure" (PNAS 119(44), 2022; arXiv:2205.12803v2)

Lean: `ExperimentLib/Papers/YuAiroldiBorgsChayes/` (namespace `YuAiroldiBorgsChayes`),
sorry-free, standard axioms only (`#print axioms` on 23 main theorems: `propext`,
`Classical.choice`, `Quot.sound`). Built by the `ExperimentLib.Papers.YuAiroldiBorgsChayes.+`
glob in `lakefile.toml`; `ExperimentLib.lean` does not import it. Python mirror:
`tests/test_exact_yu_airoldi_borgs_chayes.py` (40 exact-arithmetic enumeration tests). Linear:
JRN-640.

## Summary

The paper's main message holds. Given the average baseline, the estimator
`(1/p)(mean Y − mean α)` is unbiased under any design with equal marginal treatment
probabilities. Under complete randomization its variance is `(1 − p)/(p(n − 1))` times the
population variance of the influences `L_i`. Every result in Sections 5–8 and appendices A–C is
proved. So is the appendix's general variance under complete and cluster randomization.

The paper has five errors and several silent assumptions:

1. **Theorem 2 has a sign error.** The printed estimator is
   `(1/n) Σ (z_i/E z_i − (1 − z_i) ρ_i / E[1 − z_i]) (Y_i − α_i)`. The unbiased one has `+`.
   The paper's own proof derives `v_i = +ρ_i/(n E[1 − z_i])`, and its Corollary only follows from
   the `+` sign. Two units, one edge and complete randomization treating one give mean `−1/2`
   for the printed estimator and `1/2 = TTE` for the corrected one.
2. **Theorem 1's last sentence is false.** It says no unbiased individually weighted linear
   estimator exists on a fully connected network. The all-or-nothing design (everyone treated
   with probability `q`, nobody otherwise) with the Horvitz–Thompson weights is unbiased on any
   network. The repair: on a connected network an unbiased estimator exists if and only if the
   design is all-or-nothing almost surely and `0 < E z_i < 1`.
3. **The variance bound in §8.0.1 is off by one.** The paper bounds the population variance of
   the influences by `B² d_max²`. Two units with no edges and `β = ±B` give `B²`. The correct
   bound is `B²(d_max + 1)²`, because the `+1` is the direct effect. It is tight at
   `d_max = 1`: `β = (B, −B)`, `γ_01 = B`, `γ_10 = −B` (checked in Python,
   `test_variance_bound_tight_d1`; not in Lean).
4. **The appendix variance under complete randomization is missing a factor 2.** The `L–H` term
   should read `2 (1 − p) p (np − 1)/((n − 1)(n − 2)) · (n Σ_{j<k} (L_j + L_k) H_jk − 2 Σ L_i S)`.
   The general display carries the 2, and it is lost when the moments are substituted.
5. **The appendix cluster and cluster-stratified formulas are wrong as printed.**
   - The cluster display uses `L'_τ` instead of `L'_τ + H'_ττ` in the squared mean of its first
     term. Its pair coefficients also multiply every `H–H` term by 4 or drop the `L–H` factor 2,
     depending on how `H'` is read.
   - The correct statement reduces to the complete-randomization formula at the cluster level.
   - The stratified decomposition omits the factor 2 on `Σ Cov(A_τ, B_ττ')`.
   - Of the stratified closed forms, `Var B_ττ'` is right, while `Var A_τ` and `Cov(A_τ, B_ττ')`
     are not. These are checked in Python only.

Silent assumptions made explicit in Lean:
- `0 < E z_i` (Corollary);
- `0 < E z_i < 1` (Theorem 2);
- `ρ_i ≠ 1` (ATE_2);
- `ρ_i ≠ 0` and `E z_i < 1` (AIE_2);
- no self-edges (ATE, AIE and the appendix decomposition);
- at least one edge (AIE nonexistence: with no edges `AIE = 0` and zero weights are unbiased).

## Severities

Severities for the results index (`ExperimentLib/Papers/YuAiroldiBorgsChayes/Paper.lean`),
assigned during the JRN-648 backfill from the findings above. The paper numbers theorems and
corollaries on one counter: Theorem 1 (`thm:TTE`), Theorem 2 (`thm:TTE_2`), Corollary 3
(`thm:TTE_corr`), Theorem 4 (`thm:ATE`), Corollary 5 (`cor:ATE`), Theorem 6 (`thm:ATE_2`),
Theorem 7 (`thm:AIE`), Theorem 8 (`thm:AIE_2`). Results not listed have severity `none`.

| Result | Verdict | Severity | Reason |
|---|---|---|---|
| Theorem 2 | corrected | `major` | The sign error makes the estimator biased (mean `−1/2` against `TTE = 1/2` in the witness), so it changes what a reader would compute. |
| Theorem 1 | corrected | `moderate` | The last sentence is false (all-or-nothing design); the characterization and the paper's message survive. |
| Appendix D.1 (variance) | corrected | `moderate` | The closed form misses a factor 2 on the `L–H` term, so computed variances are wrong. |
| Appendix D.2 (cluster randomization) | corrected | `moderate` | The printed formula is wrong; the correct reduction is proved. |
| Appendix D.3 (not formalized) | notFormalized | `moderate` | The decomposition misses a factor 2 and two block formulas are wrong; checked in Python only. |
| Section 8.0.1 (variance bound) | corrected | `minor` | `B² d_max²` should be `B²(d_max + 1)²`; the rate is unchanged for `d_max ≥ 1`. |
| Corollary 3 | conditional | `minor` | Needs `E z_i > 0`, left implicit. |
| Theorems 4, 6, 7, 8 | conditional | `minor` | Silent hypotheses: no self-edges (Theorem 4), `ρ_i ≠ 1` (Theorem 6), `ρ_i ≠ 0` and `E z_i < 1` (Theorem 8), at least one edge (Theorem 7). |

## Setting as formalized

`Model.lean`, `Designs.lean`.

- **Outcomes.** `Params` has `α i`, `β i`, `γ k i` (the effect of `k`'s treatment on `i`), and
  `Y_i(z) = α_i + β_i z_i + Σ_k γ_{ki} z_k`. The network is a relation `E`;
  `Params.Supp E θ` says `γ_{ki} ≠ 0` only on edges. Every unbiasedness claim is "for every
  `θ` with `Supp E`", which is the paper's "for any configuration of the parameters".
- **Estimands.** `tte`, `ate`, `aie` are defined from potential outcomes, and `tte_eq`, `ate_eq`
  and `aie_eq` give the paper's parameter forms. `ate_eq` contains `γ_ii`, which is why the ATE
  results assume no self-edges.
- **Estimators.** `linEst w v` is `est(w, v)` and `adjEst w v` is `est_{−α}(w, v)`. `E_linEst` and
  `E_adjEst` write their means as linear forms in `(α, β, γ)`. Coefficient matching (`LF_eq_iff`)
  turns unbiasedness over the model class into the paper's `2n + |𝓔|` equations, in both
  directions.
- **Designs.** Any `FiniteDesign (U → Bool)`. Complete randomization (`crd`) is Causalean's
  uniform law on `k`-subsets, pushed to treatment vectors. Cluster randomization pushes `crd` on
  clusters to units. The saturation design is a `prodDesign` of within-cluster `crd`s. Conditional
  probabilities in the paper's conditions are multiplied out, so no condition divides by zero.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm `thm:TTE` | Unbiased `est(w, v)` must be HT with `P(z_k = z_i) = 1` on edges | Holds, proved as an iff | `unbiasedTTE_iff_coef`, `thm_TTE` |
| Thm `thm:TTE`, last sentence | None exists on a fully connected network | **False** (all-or-nothing design); repaired | `aon_unbiasedTTE`, `thm_TTE_last_sentence_false`, `thm_TTE_connected` |
| Display after `thm:TTE` | HT bias `(1/n) Σ (Cov/Var − 1) γ_{ki}` | Holds for every `θ` | `bias_HT` |
| Thm `thm:TTE_2` | Ratio condition ⇒ printed estimator unbiased | **Sign error**; the `+` version holds; necessity as an iff | `thm_TTE_2`, `thm_TTE_2_printed_biased`, `thm_TTE_2_iff` |
| Cor `thm:TTE_corr` | Equal marginals on edges ⇒ simple estimator unbiased; `(1/p)(mean Y − mean α)` | Holds; needs `E z_i > 0` | `thm_TTE_corr`, `thm_TTE_corr_const` |
| §7 | Bias `(1/n) Σ (E z_i / E z_k − 1) γ_{ik}`; `L_i`; `TTE = mean L` | Holds | `bias_simple`, `bias_simpleEst`, `infl`, `simpleEst_eq_infl`, `tte_eq_mean_infl`, `simpleEst_unbiased` |
| §8 | `Var = Σ L_i L_j Cov(z_i, z_j)/(n² p_i p_j)` | Holds | `var_simpleEst` |
| §8.0.1 CRD | `Var = (1 − p)/(p(n − 1)) · popVar L` | Holds | `cov_crd`, `var_crd_lin`, `var_simpleEst_crd` |
| §8.0.1 bound | `popVar L ≤ B² d_max²` | **False**; `B²(d + 1)²` holds and is tight | `popVar_bound_paper_false`, `popVar_infl_crd_le`, `var_simpleEst_crd_le` |
| §8.0.2 cluster RD | `Var = (1 − p)/(p(T − 1)) · popVar L'` | Holds, and for any cluster sizes | `pr_clusterRD`, `var_simpleEst_clusterRD` |
| §8.0.3 SRD | Uniform and general saturation variances; uniform unbiased | Holds | `pr_satRD`, `var_simpleEst_satRD`, `var_simpleEst_satRD_uniform`, `simpleEst_satRD_unbiased` |
| Thm `thm:ATE` | Unbiased for ATE ⇒ HT and `z_k ⊥ z_i` on edges | Holds as an iff (no self-edges) | `unbiasedATE_iff_coef`, `thm_ATE` |
| Cor `cor:ATE` | HT with Bernoulli is unbiased for ATE, dense effects | Holds | `cor_ATE`, `cor_ATE_bernoulli` |
| Thm `thm:ATE_2` | `P(z_i = 1 \| z_k = 1) = ρ_i` ⇒ estimator unbiased; CRD `ρ = (pn − 1)/(n − 1)` | Holds; needs `ρ_i ≠ 1`, `E z_i > 0` | `thm_ATE_2`, `thm_ATE_2_crd` |
| Thm `thm:AIE` | No unbiased `est(w, v)` for AIE | Holds iff the network has an edge | `thm_AIE`, `thm_AIE_empty` |
| Thm `thm:AIE_2` | `P(z_k = 1 \| z_i = 0) = ρ_i` ⇒ estimator unbiased; CRD `ρ = pn/(n − 1)` | Holds; needs `ρ_i ≠ 0`, `E z_i < 1` | `thm_AIE_2`, `thm_AIE_2_crd` |
| App. D, decomposition | `est = Σ v α + Σ L z + Σ_{i<j} H z z` | Holds; `H_ii = 0` needs no self-edges | `linEst_eq`, `coefH_symm`, `coefH_diag`, `qstat_eq_lt` |
| App. D, general variance | `Σ LL Cov + 2 Σ LH Cov + Σ HH Cov` | Holds | `Var_qstat_general`, `Var_linEst_general` |
| App. D.1 CRD moments | Second to fourth moments and covariances | Hold (all `k ≤ n`) | `E_crd_prod`, `crdMom_one`…`crdMom_four`, `Cov_crd_*` |
| App. D.1 CRD variance | Closed form | **Missing factor 2** on `L–H`; corrected | `Var_crd_linEst`, `crdVarFormula`, `paperCRDVar_sub`, `paperCRDVar_ne` |
| App. D.2 cluster RD | Closed form | **Wrong as printed**; correct reduction proved | `qstat_cluster`, `Var_clusterCRD_linEst` |
| App. D.3 stratified | Decomposition and four block formulas | Decomposition **missing factor 2**; `Var A`, `Cov(A, B)` wrong; `Var B` right | Python only (`test_stratified_decomposition_missing_factor_two`); not formalized |

The "≈" simplifications in appendices B and C replace the treated units' average baseline with the
population average. They are heuristics and are not formalized.

## Not formalized

- The cluster-stratified closed forms (appendix D.3). The decomposition error is checked in
  Python; the block formulas were checked once by hand-built enumeration (`Var B` agrees;
  `Var A`, `Cov(A, B)` disagree under the paper's display). `Cov(B_ττ', B_ττ'')` was not
  checked.
- The discussion claims in §8 about when cluster or saturation designs beat complete
  randomization (stated informally in the paper).
