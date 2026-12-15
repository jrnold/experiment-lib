# Proof check: Hu & Wager, "Switchback Experiments under Geometric Mixing" (arXiv:2209.00197v5)

Lean: `ExperimentLib/Papers/HuWager/` (namespace `HuWager`). It is sorry-free and uses
standard axioms only: `#print axioms` on 25 main results gives `propext`, `Classical.choice` and
`Quot.sound`. It is built by the `ExperimentLib.Papers.HuWager.+` glob in `lakefile.toml`, and
`ExperimentLib.lean` does not import it. The Python mirror is `tests/test_exact_hu_wager.py`:
45 exact-arithmetic tests over small Markov chains (`fractions.Fraction`). Linear: JRN-644.

Numbering follows v5, the latest arXiv version. Theorems, corollaries and lemmas share one counter:
Theorem 1 (`theo:GATE_mse`), Corollaries 2 and 3 (`coro:order_combined1`, `coro:order_combined2`),
Theorem 4 (CLT), Theorem 5 (`theo:IPW_mse`, the bias-corrected estimator), Theorem 6 (its CLT),
Supplement A's Corollaries 7 and 8 (`coro:design`, `coro:mse_filtered`), and the proof lemmas
11 (`mse_bias`), 12 (`mse_var`), 16 (`mse_bias_bc`), 17 (`mse_var_bc`) and 19 (`GammaCLT_bc`).

## Summary

The bias analysis holds. With explicit constants and no `O(·)` terms, the following are proved:

- the mixing bias of the regular switchback (difference-in-means) estimator (Theorem 1);
- the burn-in bias `Ψ b/l` (Theorem 1);
- the mixing part of the bias-corrected estimator's bias (Theorem 5), and an exact formula for the
  rest of that bias;
- Corollary 8's choice `l = b + C`, `b = (t_mix/2) log T`, as an explicit bound on Theorem 1's terms
  (the step from `ρ^{2b} T ≤ 1` and `l = b + C` to `t_mix log T/T` and the `o(·)` remainders is
  informal: `leading_at_log_block` is a ring identity).

The per-period mixing step `2Λ e^{−(t−1)/t_mix}` in the proof of Lemma 11 is proved, and it is
attained with equality at every position of a block by a copy chain (`per_period_bound_attained`).
Theorem 1's `O(2^{−k})` term is at most `2Λ 2^{−k}`. Without carryover the bias for `τ_FATE` is
exactly `−2^{−k} τ_FATE`. For Theorem 5, the exact no-carryover bias of the bias-corrected estimator
is proved (`bc_design_eq`). Its `O(1/k)` rate, `Σ_i |A_i − 1/k| = O(1/k)`, is checked numerically
for `k ≤ 12` only; an example shows the term is of exact order `1/k`, not `O(2^{−k})`.

The paper has two constants that do not follow from Theorem 1, and one unproved claim:

1. **Corollary 7's constant does not follow from Theorem 1.** Write `c = 1 − e^{−1/t_mix}`. At
   `b = 0`, Theorem 1's leading terms are the squared mixing bias `16Λ²/(c² l²)` and the clustered
   variance `16Λ²/k = 16Λ² l/T`.
   - At the stated `l = (4/3)^{1/3} c^{−2/3} T^{1/3}`, they sum to `28Λ² l/T`, about
     `30.82 Λ² c^{−2/3} T^{−2/3}`.
   - The minimum over `l` is at `c² l³ = 2T` and equals `24 · 2^{1/3} ≈ 30.24` in the same units.
   - The corollary states `48^{2/3} ≈ 13.21`, so Theorem 1 gives the stated bound at no block
     length. The `T^{−2/3}` rate (Corollary 2) is unaffected.
   - `48^{2/3} = 12 · (4/3)^{1/3}` is exactly the squared-bias term alone at the stated `l`
     (`16Λ²/(c² l²) = 12Λ² l/T`; Lean `bias_cube_eq_of_four_thirds`), so the variance term
     appears to have been dropped.
   - v5 gives no proof of Corollary 7 (nor of Corollaries 2, 3 and 8).
2. **Corollary 8's `6Λ²` is stale.** With `l = b + C` and `b = (t_mix/2) log T`, the variance
   term `16Λ²/k = 16Λ² l/T` is `8Λ² t_mix log T/T + O(1/T)`, and the squared mixing bias is
   `O(1/T)`. So Theorem 1 gives `(8Λ² + 2σ²/C) t_mix log T/T`, not `6Λ²`.
   - The `6` matches an older variance bound that v5 keeps commented out in an `\iffalse` block
     after Lemma 12 (main.tex lines 1664–1671, the bound at 1667–1668):
     `(8 + 1/(π(1 − π)))Λ²/k = 12Λ²/k` at `π = 1/2`, and `12/2 = 6`. Lemma 12's statement
     (main.tex 1658) and its proof (2265) replace it with `16Λ²/k`, which gives `8`.
   - The `2σ²/C` comes from the noise term `σ²/(π(1 − π) k(l − b)) = 4σ²/(k(l − b))`, which is the
     same in the old bound and in Lemma 12, so it still holds.
   - The same computation gives Theorem 5's stated `44Λ²` from its `88Λ²/k`, but that rests on
     Lemma 17, which is not formalized.
3. **Corollaries 2 and 7's lower bound is unproved.** The claim is that no regular switchback
   estimator can do better than `O(T^{−2/3})`. The "A Lower Bound" appendix in the source comes after
   `\end{document}` and is an unfinished Le Cam sketch. It ends at a bound of order `2^{−Q}` with
   `Q = log T` and never reaches a `T^{−2/3}` statement.

Both constants may still hold as statements, but nothing here shows it. Theorem 1's `16Λ²/k` is not
attained in the examples checked: with `k = 8` and random mixing chains the exact variance is below
Theorem 1's bound, which is itself below the trivial `4Λ²` (`test_dm_variance_vs_theorem1`), and the
largest variance found, from block-alternating means, has `k Var ≈ 5.4Λ²` at `k = 8` and `5.1Λ²` at
`k = 10` (`test_dm_variance_block_alternating`). These are small examples, not a bound.

The variance proofs (Lemmas 12 and 17) were read but not formalized, and no gap was found:

- Lemma 12: the noise term `σ²/(k(l − b)) E[k/k_1 + k/k_0]` and the Taylor step
  `E[k/max(k_1, 1)] = 2 + 2/k + o(1/k)` check out exactly in Python. The comparison with the
  Horvitz-Thompson form (`E[(1 − 2k_1/k)²] = 1/k`), Popoviciu's inequality and the geometric sum
  over block pairs give `16Λ²/k + 16Λ²ρ^b/(k(l − b)(1 − ρ))`.
- Lemma 17: `E[(1 − 4k_11/(k − 1))²] = (5(k − 1) − 2)/(k − 1)²` follows from
  `Var k_11 = (5(k − 1) − 2)/16`, checked exactly. The adjacent-pair count `3 Σ Var Q_i ≤ 24Λ²/(k − 1)`
  and the total `2 · 24 + 40 = 88` are consistent.

## Setting as formalized

`Model.lean`, `Design.lean`, `Bias.lean`.

**Model.**
- Periods, blocks and positions are 0-indexed: block `i < k` holds periods `il + s` for `s < l`, and
  the burn-in is `s < b`. The paper's period `(i − 1)l + t`, `t = 1, …, l`, is our `(i − 1, t − 1)`.
- A `Chain` on a finite state space has kernels `P n w` for the transition out of period `n` under
  treatment `w` (Assumption 1, `S_{t+1} ~ P_t^{W_t}(S_t)`) and mean outcomes `μ t s w`.
- `law D w n` is the law of `S_n` given the path `w` and the law `D` of `S_0`. Pre-experiment history
  enters only through `D`.
- The state space is finite (`Fintype St`); the paper allows a general state space.
- `Contraction ρ` is Assumption 2 in total variation, with `ρ = e^{−1/t_mix}`. `Bounded Λ` is
  Theorem 1's `|μ| ≤ Λ`, required at every state, time and arm. The paper requires it almost
  surely, so this is slightly stronger (it differs only on states the chain never reaches).
- `mu1`, `mu0` are the means under always-treat and always-control histories, from initial laws
  `D1`, `D0`. These are the paper's `L_1^t`, `L_0^t`: the stable effect `τ_t` (Definition 1) is
  defined conditionally on the kernels, and the pure past is summarized by the law of `S_0`. `fate`
  is eq. (lbfate) and `gate` is eq. (estimand_gape).

**Design.**
- `Z : Fin k → Bool` is uniform (i.i.d. Bernoulli(1/2)), and `W_t = Z_{⌊t/l⌋}` (Definition 2).
- `Ez` is the design expectation. The horizon is `T = k l`; the paper has `k = ⌊T/l⌋` and drops
  the leftover periods, so this is the case `l | T`.

**Estimators.**
- Each estimator is linear in `Y`, with self-normalized weights that depend only on `z` (`0/0 = 0`).
  Its expectation is `E_z[Σ_t c_t(z) E[Y_t | W = path z]]`, because the noise has conditional mean
  zero.
- `dmGiven` (eq. DM) and `bcGiven` (eq. IPW) are the estimators' conditional means given `z`, as
  functions of a mean profile.
- Two profiles are used: `mAct` is the experiment's `E[Y_t | W]`, and `mPure` is the pure-history
  mean at the assigned arm. Their difference is the carryover.
- The noise and the joint law of states enter only the variance, which is not formalized.

**Rates.** `Rates.lean` states Corollaries 7 and 8 as real inequalities on Theorem 1's leading
terms (`lead c Λ T l = 16Λ²/(c² l²) + 16Λ² l/T` at `b = 0`). The `o(·)` remainders, and the
passage from `l = b + C`, `b = (t_mix/2) log T` to a multiple of `t_mix log T/T`, are not
formalized. In the paper `l` and `b` are integers, so `C` is a positive integer; `leadTerms_le_of_mixing` holds
for every real `C > 0`.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 2 ⇒ mixing (proofs of Lemmas 11, 16) | Paths agreeing on `t − m, …, t` give means within `2Λρ^m` | Holds, any initial laws | `Chain.tv_law_le`, `Chain.abs_mean_sub_le` |
| Proof of Lemma 11, per-period step | Gap at 1-indexed position `t` is `≤ 2Λ e^{−(t−1)/t_mix}` | Holds; attained with equality at every `t` (copy chain) | `abs_mAct_sub_mPure_block`, `per_period_bound_attained`, `copyChain_contraction`; Python: `test_per_period_bound_attained` |
| Proof of Lemma 16, burn-in step | Gap at burn-in position `t` with no switch is `≤ 2Λ e^{−(l+t−1)/t_mix}` | Holds | `abs_mAct_sub_mPure_burnin` |
| Hájek weights | `E[Z_i k/k_1; k_1 ≥ 1] = 1 − 2^{−k}` | Holds | `sum_ind_div_k1`, `sum_ind_div_k0` |
| Thm 1 / Lemma 11, mixing bias | `≤ 4Λ e^{−b/t_mix}/((1 − ρ)(l − b)) + O(2^{−k})` | Holds; sharper `(1 − 2^{−k})4Λρ^b(1 − ρ^{l−b})/((1 − ρ)(l − b)) + 2^{−k}\|τ_FATE\|`, and `O(2^{−k}) ≤ 2Λ 2^{−k}` | `Ez_dm_pure`, `dm_carry_le`, `dm_bias_le`, `dm_bias_le_paper` |
| Thm 1 / Lemma 11, burn-in bias | `\|τ_FATE − τ_GATE\| ≤ Ψ b/l` | Holds (exact double-sum identity) | `gate_eq`, `fate_sub_gate`, `abs_fate_sub_gate_le` |
| Thm 1 / Lemma 12, variance | `≤ 16Λ²/k + 4σ²/(k(l − b)) + 16Λ²ρ^b/(k(l − b)(1 − ρ)) + O(1/k²)` | No gap found; not formalized | Python only: `test_dm_noise_term_exact`, `test_taylor_k_over_k1`, `test_dm_variance_vs_theorem1`, `test_dm_variance_block_alternating` |
| Cor. 2 | `l ≍ T^{1/3}`, `b = 0` ⇒ MSE `= O(T^{−2/3})` | Holds as a consequence of Theorem 1 | `lead_cube_eq_of_opt` (rate) |
| Cor. 7, constant | MSE `≤ 48^{2/3}Λ² c^{−2/3} T^{−2/3} + o` at `l = (4/3)^{1/3}c^{−2/3}T^{1/3}` | **Does not follow from Theorem 1**: `28Λ² l/T ≈ 30.82` there, at best `24 · 2^{1/3} ≈ 30.24`; `48^{2/3}` is the squared bias alone; no proof in v5 | `bias_lead_eq_of_four_thirds`, `lead_cube_eq_of_four_thirds`, `bias_cube_eq_of_four_thirds`, `lead_cube_ge`, `lead_cube_eq_of_opt`, `mse_constant_lt_lead` |
| Cors. 2 and 7, lower bound | No regular switchback beats `T^{−2/3}` | **Unproved** (draft appendix after `\end{document}`) | not formalized |
| Cor. 3 | `\|τ_FATE − τ_GATE\| = o(√(log T/T))`, `l = b + C`, `b = (t_mix/2) log T` ⇒ MSE `= O(log T/T)` | Holds as a consequence of Theorem 1 and Corollary 8's bound; the asymptotic step (`t_mix`, `log T`, `o(·)`) is informal | `leadTerms_le_of_mixing` |
| Cor. 8 | Same design ⇒ MSE for FATE `≤ (6Λ² + 2σ²/C) t_mix log T/T + o` | **`6Λ²` is stale** (from the commented-out `12Λ²/k` bound); Theorem 1 gives `8Λ²`. Rate and `2σ²/C` hold; the asymptotic step is informal (`leading_at_log_block` is a ring identity) | `leadTerms_le_of_mixing`, `leading_at_log_block` |
| Thm 5 / Lemma 16, mixing part | `4Λ e^{−b/t_mix}/((1 − ρ) l)` | Holds: `\|(E τ̂_BC − τ_GATE) − design\| ≤ 4Λρ^b(1 − ρ^l)/((1 − ρ) l)` | `bc_carry_le`, `bc_bias_le`, `bc_bias_le_design` |
| Thm 5 / Lemma 16, `O(1/k)` | Remaining bias | Exact design-bias formula proved in Lean (`bc_design_eq`); the `O(1/k)` rate (`Σ_i \|A_i − 1/k\| = O(1/k)`) checked numerically for `k ≤ 12` only. The term is needed: `Θ(1/k)` in the example below | `Ez_bc_pure`, `bc_design_eq`, `sum_wb_le`, `sum_wb_flip`, `wb_zero`; Python: `test_bc_design_eq`, `test_sum_wb_le`, `test_bc_weights_not_uniform`, `test_bc_weights_one_over_k_uniformly`, `test_bc_design_bias_order_one_over_k` |
| Thm 5 / Lemma 17, variance; MSE `44Λ² t_mix log T/T` | `Var ≤ 88Λ²/k + …` | No gap found on reading; not formalized. `44Λ²` rests on Lemma 17's `88`; the `88 → 44` arithmetic is checked | `leading_at_log_block`; Python: `test_var_sum_pairs`, `test_log_block_coefficients` |
| Proof of Lemma 19 | `Var Σ Z_i Z_{i−1} = 5k/16 + O(1)` | Holds (exactly `(5k − 2)/16`) | Python: `test_var_sum_pairs` |

**Example for Theorem 5's `O(1/k)`.** Take no carryover, `τ = 2Λ` everywhere except `−2Λ` in block
1's burn-in, `l = 10` and `b = 9`. The bias of the bias-corrected estimator is
`−((l − b)/l) 2^{−k+1}Λ + (b/l) 2Λ(P(k_11 ≥ 1) − (k − 2)/k)`, and `k · bias → 4Λ b/l = 3.6Λ`. The
burn-in weights `A_i = E[1{Z_i = Z_{i−1} = 1}/k_11]` are not uniform: for `k = 4` they are
`(0, 17/96, 7/48, 17/96)`. The first is 0 because block 1 has no predecessor, and the event
`k_11 = 0` has probability `F_{k+2}/2^k ≈ 0.809^k` (Fibonacci). Both are covered by the `O(1/k)`
remainder.

## Not formalized

- **Variance bounds (Theorem 1 / Lemma 12; Theorem 5 / Lemma 17).** They need the joint law of
  states, the noise, and second moments of the self-normalized weights. The proofs were read and
  their design-only inputs checked exactly in Python (see Summary).
- **CLTs (Theorems 4 and 6) and their lemmas (13 to 15, 18 to 20).** These are asymptotic:
  strong-mixing CLTs, Stein's method with dependency graphs, and the delta method. The design-only
  covariance input `Var Σ Z_i Z_{i−1}` checks out in Python. The long covariance display in the
  proof of Lemma 19 was not checked term by term.
- **The lower bound in Corollaries 2 and 7.** The paper does not prove it (see above).
- **Jackknife variance estimation (Lemma 9, Theorem 10), and Section 5's numerical experiments.**
