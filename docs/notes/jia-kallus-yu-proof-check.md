# Proof check: Jia, Kallus & Yu, "Clustered Switchback Designs for Experimentation Under Spatio-temporal Interference" (arXiv:2312.15574v6)

Linear: JRN-620. Lean: `ExperimentLib/Papers/JiaKallusYu/` (namespace `JiaKallusYu`), sorry-free,
standard axioms only. `ExperimentLib.lean` imports `Witness`, which imports every other module.

## Summary

The bias result (Proposition 3.2) holds as stated. The variance result (Proposition 3.3) and the
MSE result (Theorem 3.1) rest on two false lemmas (7.3 and 7.4) and on an unstated independence
assumption. Without that assumption both results fail outright: with a shared initial state,
Proposition 3.3 fails for `N ≥ 755` units and Theorem 3.1 fails for `N ≥ 1624` (`r = 5`), both
machine-checked. After repair, the bounds keep their shape (bias `O(e^{−r/t_mix})`, variance
`O((r + ℓ)/T · dependent-pair average)`), but the constants and the decay window change:
covariance decay starts at the end of a block, not at round `t`. The paper's rates in
Corollaries 3.4 to 3.8 survive with different constants once the initial states are independent
across units. Proposition 2.2's second part is false: the effect of the initial law on the GATE
is `Θ(t_mix/T)`, not `O(t_mix log(NT)/(NT))`.

Every hypothesis of the corrected Theorem 3.1 (`Model.mse_le`) is derived from the paper's
model with random states, noise and independent initial states (`FullModel.lean`). None of them
is an extra assumption.

## Setting as formalized

`Setting.lean`, `Model.lean`, `Markov.lean`, `FullModel.lean`.

- **Units and clusters.** There are `N` units `U` and clusters `K`, with `clus : U → K` and a
  neighbourhood `nb i ∋ i`. Rounds are `Fin T`, and blocks have length `ℓ`, so `blk t = ⌊t/ℓ⌋`.
- **Design.** Each cell `(k, b)` is treated independently with probability `q`
  (`Setup.design`, a product of coins).
- **Exposure and estimator.**
  - `X r a i t` indicates that every cell `(clus j, blk s)` with `j ∈ nb i` and `t − r ≤ s ≤ t`
    has arm `a`.
  - `Setup.gHT = X₁/p₁ − X₀/p₀`.
  - The truncated HT estimator is `Model.est r = (1/NT) Σ gHT · Y`.
- **Joint law.** The joint law is the assignment `A` times an environment `ω ~ κ(treat A)`
  (`Model.joint`, a `mixDesign`). The outcome is `Y i t (treat A) ω`.
- **Hypotheses.** The abstract theorems are stated on the conditional mean `m` and the
  conditional covariance `cc`:

  | Lean | Meaning | Paper | Derived in the full model by |
  |---|---|---|---|
  | `MeanBounded` | `0 ≤ m ≤ 1` | Assumption 2.1 | `Markov.full_meanBounded` |
  | `Causal` | `m i t` depends only on `nb i × [0, t]` | Assumption 2.3 (locality, no anticipation) | `Markov.full_causal` |
  | `Mixing ρ` | agreement on `nb i × [t−n, t]` implies `\|Δm\| ≤ ρ^n` | Lemma 6.1 from Assumption 2.4 | `Markov.full_mixing` |
  | `CondCov ρ` | `\|cc\| ≤ ρ^{\|t−t'\|}` for the same unit, `0` across units | Assumptions 2.2 to 2.4, independent initial states | `Markov.full_condCov` |
  | `SecondMoment M₂` | `E[Y² \| W] ≤ M₂` | `1 + σ²` (Assumptions 2.1, 2.2) | `Markov.full_secondMoment` |

  `ρ = e^{−1/t_mix}`.
- **Markov layer** (`Markov.lean`). Per-unit finite Markov chains whose transitions depend on
  the unit's neighbourhood treatment, with a Dobrushin-type contraction (`Markov.Contraction ρ`,
  Assumption 2.4). From these it proves Lemma 6.1 for state laws and means. `Markov.meanModel`
  is the deterministic model `Y = E[μ | W]`.
- **Full model** (`FullModel.lean`). The environment is every unit's state path
  `(S_{−1}, S_0, …, S_{T−1})` together with the noise.
  - `Markov.pathLaw` is unit `i`'s path law given `W`: the initial state from `init i`, then one
    kernel step per round.
  - `Markov.fullModel ν ε` takes the product of these path laws over units (independent initial
    states, independent transitions given `W`) and adds independent mean-zero noise `ε_{it} ~ ν_{it}`.
    So `Y_{it} = μ_{it}(S_{it}, W_{·t}) + ε_{it}`.
  - The Markov property (`pathE_two`) and the contraction give the same-unit bound
    `|Cov(f(S_t), g(S_{t'}))| ≤ ρ^{t'−t}` for `f, g ∈ [0, 1]` (`abs_cov_path_le`). The proof uses
    `Cov = Σ_s L(s) f(s) (H(s) − Σ_u L(u) H(u))` with `H(s) = ⟨δ_s P^{t'−t}, g⟩`, and
    `|H(s) − H(u)| ≤ d_TV(δ_s Pᵏ, δ_u Pᵏ) ≤ ρᵏ`. Cross-unit covariances vanish by product
    independence, and the noise drops out of covariances between distinct unit-rounds
    (`full_cc`).
  - `Markov.latentModel Dθ D` allows a joint initial law over `S^N` (a latent `θ ~ Dθ`, unit `i`
    started from `D θ i`) with the same per-unit kernels. Definition 2.2 allows any initial law.
  - Scope: the noise is independent of states and treatments. The paper allows noise that
    depends on `(S, W)` with `E[ε | S, W] = 0`.

## Claims

### Holds

- **Lemma 6.1** (`Markov.tv_law_le`): two treatment paths that agree on `[n − m, n]` give
  laws within TV `ρ^m`. The paper's count of contraction steps differs by one from ours in places,
  but the conclusion `ρ^m` holds.
- **Lemma 6.2** (`Model.perUnit_bias`): `|E[gHT·Y] − m(a·1)| ≤ ρ^r`.
- **Proposition 3.2** (`Model.bias_le`, `Model.bias_le_exp`): `|E Δ̂^r − Δ| ≤ 2ρ^r =
  2e^{−r/t_mix}`.
- **Proposition 2.2, part 1** (`Markov.tv_law_init_le`, `Markov.abs_mean_init_le`): two initial
  laws give state laws within `ρ^{t+1}·TV(D, D')`.
- **Lemma 2.8, under independent initial states** (`Model.cov_hD_eq_zero_of_not_dep`): HT terms
  of non-dependent units are uncorrelated.
- **Lemma 7.1, with a better constant** (`Model.abs_cov_hD_le_close`): `|Cov(Δ̂_{it}, Δ̂_{i't'})|
  ≤ M₂ √(v_{it} v_{i't'})` with `v = 1/p₁ + 1/p₀`. The paper's `4(1+σ²)/√(pp')` can be halved
  because `X₁X₀ = 0`.
- **Exposure probability** (`Setup.expProb_eq`, `Setup.expProb_ge`, `Setup.card_cells_le`):
  `p^r_{ita} = q_a^{|cells|} ≥ q_a^{d_Π(i)(1 + ⌈r/ℓ⌉)}`.
- **The model hypotheses follow from Assumptions 2.1 to 2.4 with independent initial states**
  (`Markov.full_meanBounded`, `full_causal`, `full_mixing`, `full_condCov`,
  `full_secondMoment`). See the table above.

### False or misstated

1. **Lemma 7.3 is false** (`Ex73.cov_exceeds_mixing_bound`).
   - The lemma claims `|Cov(Y_{it}, Y_{i't'} | W ∈ A)| ≤ e^{−|t−t'|/t_mix}`, but the conditioning
     event still leaves the shared block random.
   - Counterexample: one unit and one state (so the chain mixes at every rate), `T = ℓ = 2`,
     `Y_t = W_t`. Then `Cov(Y_0, Y_1) = 1/4`, while `ρ = 1/8` gives the bound `1/8`. With one
     state, `Y_t = W_t` is the same random variable in the mean model and the full model.
   - The lemma holds for `A` a single assignment, where `Y` reduces to the conditional
     covariance `cc`; that is the form `CondCov` assumes.

2. **Lemma 7.4 is false** (`Ex74.cov_hD_exceeds_block_bound`).
   - The lemma claims `|Cov(Δ̂_t, Δ̂_{t'})| ≤ 8e^{−|t−t'|/t_mix}` once `t + ℓ < t' − r`. But
     `m_{t'}` depends on the treatment of `t`'s whole block, whose influence decays only from the
     block's end.
   - Counterexample: the copy chain (stay with probability `ρ`, else jump to the current
     treatment) with `ρ = 1/2`, start state 0, random states, no noise, `T = 9`, `ℓ = 7`,
     `r = 0`, `t = 0`, `t' = 8`, and `μ(s) = s·w`. Then `Cov(Δ̂_0, Δ̂_8) = 129/2048`, against the
     bound `8ρ⁸ = 64/2048`.
     - The conditional-mean part is `127/2048` (`Ex74.meanModel_cov_hD_eq`, the value in the mean
       model).
     - The conditional-covariance part is `E[g_0 g_8 cc] = 2/2048`, from
       `Cov(Y_0, Y_8 | W) = W_0 W_8 p_0(1 − p_0) ρ⁸ = W_0 W_8/1024` (`CopyChain.full_cc`).
   - Corrected (`Model.abs_cov_hD_le_far`): for `t + ℓ + r ≤ t'`,
     `|Cov| ≤ 4ρ^{t'−t}[i = i'] + 8ρ^{t'−t−ℓ}`.

3. **Lemma 2.8, Proposition 3.3 and Theorem 3.1 need independent initial states**
   (`ExShared`, `Ex28.shared_state_dep_counterexample`).
   - Assumption 2.3 makes transitions independent across units, but Definition 2.2 lets the
     initial law `𝒟` on `S^N` be arbitrary.
   - Counterexample family (`ExShared`, a `Markov.latentModel` of the copy chain): `N` units with
     singleton clusters, no interference, `T = ℓ = 1`, `σ = 0`, and copy chains with `ρ = 1/2`
     (so `t_mix = 1/ln 2 ≈ 1.44`, `ExShared.tmix_facts`) that all start in one shared state
     `θ ~ Ber(1/2)`. Every exposure probability is `1/2` for every `r` (the window is the single
     round), so `p_i^min = min_{t,a} p^r_{ita} = 1/2`.
     - Units `i ≠ i'` are not adjacent in the dependence graph, yet
       `Cov(Δ̂_i, Δ̂_{i'}) = 1/16` (`ExShared.cov_hD_ne`; `Ex28.shared_state_dep_counterexample` is `N = 2`).
     - `Var Δ̂^r = (15/16)/N + (N−1)/(16N) = 1/16 + (14/16)/N` for every `r`, and the estimator is
       unbiased, so this is also the MSE (`ExShared.var_est`, `ExShared.mse_est`).
   - **Proposition 3.3 fails for `N ≥ 755`** (`ExShared.var_bound_lt_var_est`). At `r = 2 ≥ t_mix` its
     bound is `8·3·N^{−2}·Σ_{i≁i'} 1/√(p_i^min p_{i'}^min) = 48/N`, and
     `1/16 + (14/16)/N > 48/N` iff `N > 754`.
   - **Theorem 3.1 is not violated at `r = 2`.** Its bound adds the squared-bias term
     `4ρ^{2r} = 1/4`, which exceeds `1/16 + (14/16)/N` for every `N`. At `r = 3` the bias term
     is exactly `1/16`, so it is not violated there either.
   - **Theorem 3.1 fails for `r = 5` and `N ≥ 1624`** (`ExShared.mse_bound_lt_mse_est`). Its bound is
     `4ρ^{10} + 8·6·(2/N) = 1/256 + 96/N`, and `1/16 + (14/16)/N > 1/256 + 96/N` iff
     `N > 24352/15 ≈ 1623.5`.
     - Other radii (hand calculation, exact arithmetic): `r = 4` needs `N ≥ 1689`, `r = 6`
       `N ≥ 1807`, `r = 10` `N ≥ 2803`.
     - If eq. `eq:p_min`'s value `2^{−(1+r)}` is used for `p_i^min` instead of the true minimum
       `1/2`, the bound is larger, and the theorem still fails: at `r = 4` for `N ≥ 27289`
       (hand calculation).
   - The example uses `T = 1`, but the mechanism does not depend on it (hand argument, not
     formalized). With a shared start, the cross-unit covariance of the HT terms does not
     shrink with `N`, so `Var Δ̂^r` stays bounded below as `N → ∞` for any fixed `T` and `r`.
     Proposition 3.3's bound is `O(1/N)`, and Theorem 3.1's is `4ρ^{2r} + O(1/N)`, so both fail
     for large `N` (Theorem 3.1 once `r` is large enough that `4ρ^{2r}` is below the limit).
   - Fix: assume independent initial states (product `𝒟`). `Markov.fullModel` does, and then
     every hypothesis of the corrected bound holds (`Markov.full_condCov`).

4. **Proof of Proposition 3.3: counting slip.**
   - The number of rounds `t'` within distance `r + ℓ` of `t` is up to `2(r + ℓ) + 1`, not
     `r + ℓ` (`card_gap_le`).
   - The integral step pairs Lemma 7.4's `8` with a `4`, and `2∫8e^{−z/τ}dz = 16τe^{−(r+ℓ)/τ}`,
     not `8τ`.
   - The corrected bound uses the corrected Lemma 7.4 (`Model.var_le`):
     `Var ≤ (2(r+ℓ)+1)/T · M₂ · N^{−2} Σ_{i≁i'} √(V_i V_{i'})
     + 24ρ^{r+1}/((1−ρ)T) · N^{−2}|{i ≁ i'}|`.

5. **Theorem 3.1, corrected** (`Model.mse_le`; minimum-exposure form `Model.mse_le_pmin`, with
   `V_i = q^{−k_i} + (1−q)^{−k_i}` and `k_i = d_Π(i)(1 + ⌈r/ℓ⌉)`).
   - The paper's statement already includes the squared bias `4e^{−2r/t_mix}`, and so does
     `mse_le` (`4ρ^{2r}`). The corrections are only in the variance part:
     - the factor `2(r + ℓ) + 1` in place of `r + ℓ` (item 4). With the halved Lemma 7.1
       constant, the leading term for the fair design is
       `(4(r + ℓ) + 2)(1 + σ²)/T · N^{−2} Σ 1/√(p_i p_{i'})`, against the paper's `8(r + ℓ)`;
     - an explicit far-pair term `24ρ^{r+1}/((1 − ρ)T) · N^{−2}|{i ≁ i'}|` from the corrected
       Lemma 7.4, which the paper absorbs into the leading term (item 9, last bullet);
     - no `r ≥ t_mix` hypothesis.
   - It needs independent initial states (item 3).

6. **Proposition 2.2, part 2, is false** (`Ex22.abs_sub_gate_eq`).
   - The claim is that `|Δ_𝒟 − Δ_𝒟'| = O(t_mix log(NT)/(NT))`.
   - With copy chains, `T = 1`, and all units started in state 0 versus all in state 1, the
     difference is exactly `ρ` for every `N`. The GATE depends only on the conditional means,
     which are the same in the mean model and the full model (`Markov.full_m`).
   - The correct bound from part 1 is `(1/T)Σ_t 2ρ^{t+1} ≤ 2ρ/((1−ρ)T)`, which is `O(t_mix/T)`
     and has no `1/N`.

### Caveats (not errors in the results)

7. **Eq. `p_min` is an equality only for untruncated windows** (`ExPmin.pmin_ne`). With
   `T = ℓ = r = 1` and one unit, the exposure window is cut at round 0 and covers one cell, so
   `p = 1/2`, not `2^{−d(1+⌈r/ℓ⌉)} = 1/4`. Since `p = q_a^{|cells|}` (`Setup.expProb_eq`),
   equality holds once the window meets `1 + ⌈r/ℓ⌉` blocks. In general only `≥` holds
   (`Setup.expProb_ge`), and that is the direction the variance bound uses.

8. **Corollary 3.6 counts with `D` where it needs `D + 1`** (`card_dep_bound_counterexample`). For any
   setting without interference (`nb i = {i}`, so neighbourhoods are symmetric with maximum
   degree `D = 0`), the printed `|{i' : i ≁ i'}| ≤ D·d_Π(i)·N_c` gives 0, but every unit depends
   on itself. The corrected count is `Setup.card_dep_le`: `|{i' : i ≁ i'}| ≤ d_Π(i)·N_c·(D+1)`.
   For `D ≥ 1`, `D + 1 ≤ 2D`, so the rates are unchanged.

9. **Smaller issues** (not formalized):
   - **Assumption 2.2.** It only asks `E[ε_{it}ε_{i't'}] ≤ 0` off the diagonal. The proofs use
     `= 0` (independent noise). Negative correlation of the noise can raise the variance of
     `Y·gHT`, because `gHT` can be negative.
   - **Off-by-one in Assumption 2.3.** `P^w_{it}` uses `W_t` for the transition `t → t+1`, but
     the assumption and Lemma 6.1 treat `W_t` as acting on the transition into `S_t`. This repo
     uses the second convention.
   - **Typo in eq. 121723:** `X_{it1}` should be `X_{i't'1}`.
   - **Final absorption step of Proposition 3.3.** The step that folds the tail into the leading
     term needs `r` large relative to `t_mix` (`ρ^{r+1}/(1−ρ) ≲ (r+ℓ)`). It is not a general
     inequality.

## Severities

Severities for the results index (`ExperimentLib/Papers/JiaKallusYu/Paper.lean`), assigned
during the JRN-648 backfill from the findings above. Results not listed have severity `none`.

| Result | Verdict | Severity | Reason |
|---|---|---|---|
| Theorem 3.1 | corrected | `major` | The main MSE bound fails for `N ≥ 1624` without independent initial states, and its variance term needs the corrected constants. |
| Proposition 3.3 | corrected | `major` | The variance bound fails for `N ≥ 755` without independent initial states, and the printed proof miscounts rounds and constants. |
| Lemma 2.8 | corrected | `moderate` | Needs independent initial states; the main conclusion survives once they are assumed. |
| Lemma 7.3 | corrected | `moderate` | A proof lemma is false as printed; the single-assignment form is what the proofs need. |
| Lemma 7.4 | corrected | `moderate` | A proof lemma is false as printed; the decay window and constants change. |
| Proposition 2.2 (part 2) | falseCounterexample | `moderate` | A secondary rate is wrong (`Θ(t_mix/T)`, not `O(t_mix log(NT)/(NT))`). |
| Equation (p_min) | corrected | `minor` | Equality holds only for untruncated windows; `≥` is what the bound uses. |
| Corollary 3.6 | corrected | `minor` | `D` should be `D + 1`; the rates are unchanged for `D ≥ 1`. |
| Assumption 2.2 | conditional | `minor` | The paper asks `E[ε ε'] ≤ 0` off the diagonal; the proofs use independence. |
| Assumption 2.3 | asStated | `nit` | Off-by-one in which round `W_t` acts on; the repo uses the second convention. |
| Lemma 7.1 | asStated | `remark` | The constant can be halved because `X₁X₀ = 0`. |
| Corollary 3.9 (not formalized) | notFormalized | `remark` | Inherits Ugander and Yin's Lemma B.6, shown false for paired complete randomization; not checked here. |

## Non-vacuity

`Witness.lean`: the witness is the full model (`Markov.fullModel`) with two units in one
cluster, each in the other's neighbourhood, `T = 4`, `ℓ = 2`, the fair design, the copy chain
with `ρ = 1/2` started in state 0, and independent noise `±1/2` (`σ² = 1/4`).

- `W.hyps` derives every hypothesis of `mse_le` and `bias_le` from the model, with
  `M₂ = 1 + σ² = 5/4`. No hypothesis is assumed.
- `W.cc_ne_zero`: the conditional covariances are not trivial
  (`Cov(Y_{0,0}, Y_{0,1} | W = 1) = 1/8`).
- `W.dep`: the two units are adjacent in the dependence graph (shared cluster).
- `W.gate_ge`: the effect is not trivial (`Δ ≥ 1/2`).
- `W.mse` and `W.bias` apply the main theorems.

Every counterexample is also a non-vacuity witness for the hypotheses it satisfies.

## Modules

| Module | Contents |
|---|---|
| `Setting` | Design, exposure, cells, dependence graph, exposure-probability bounds |
| `Model` | HT terms, model structure, hypotheses |
| `Bias` | Lemma 6.2, Proposition 3.2 |
| `Variance` | Law of total covariance, Lemmas 7.1 and 2.8, corrected 7.4, Proposition 3.3, Theorem 3.1 |
| `Markov` | Finite Markov chains, TV, contraction, Lemma 6.1, Proposition 2.2 part 1, mean model |
| `CopyChain` | Copy chain: an exact-rate example of the contraction |
| `FullModel` | State paths, Markov property, full model with noise; derivation of every hypothesis; joint initial laws |
| `Counterexamples` | Lemmas 7.3, 7.4, 2.8; Proposition 3.3 and Theorem 3.1 with a shared start; `p_min`; Corollary 3.6; Proposition 2.2 part 2 |
| `Witness` | Minimum-exposure Theorem 3.1, non-vacuity witness |

## Not formalized

- **Corollary 3.4 and the choice `r*`.** These optimize the bound over `r`. They are calculus on
  top of `mse_le_pmin`, and the constants change after the corrections above.
- **Corollaries 3.5, 3.7 and 3.8.** These are rates for specific graphs (`κ`-growth with a 3-net
  clustering; a spatial grid). They need graph-specific counting, and the counts would inherit
  the `D + 1` correction.
- **Corollary 3.9 (randomized graph cluster randomization).** It relies on Ugander and Yin's
  Lemma B.6, which `ugander-yin-proof-check.md` (finding 3) shows is false for paired complete
  randomization.
- **Lower bound (Theorem 3.10 and the minimax discussion).** These are heavy probability results,
  out of scope.
- **The Hájek estimator, exposure-mapping extensions, and the simulations.**
- **Noise that depends on states or treatments.** `Markov.fullModel`'s noise is independent of
  `(S, W)`. Allowing `ε_{it}` to depend on `(S_{it}, W)` with `E[ε | S, W] = 0` and independent
  across unit-rounds given `(S, W)` would leave `CondCov` and `SecondMoment` unchanged, but it is
  not built.
- **The shared-start counterexample for `T > 1`.** Item 3's claim that the failure does not depend
  on `T = 1` is a hand argument.

## Verification

`lake build` (full package, Lean v4.36.0) ends with `Build completed successfully (7020 jobs).`

`#print axioms`, run on a scratch file outside the repo with `lake env lean`:

```text
'JiaKallusYu.Model.bias_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.bias_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.var_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.mse_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.mse_le_pmin' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.abs_cov_hD_le_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Model.cov_hD_eq_zero_of_not_dep' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.tv_law_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.tv_law_init_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.abs_cov_path_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.full_meanBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.full_causal' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.full_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.full_condCov' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.full_secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Markov.latent_cc_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.CopyChain.full_cc' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Setup.card_dep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Ex73.lemma73_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Ex74.lemma74_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Ex74.lemma74_meanModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.ExShared.var_est' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.ExShared.mse_est' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.ExShared.prop33_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.ExShared.thm31_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Ex28.lemma28_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.ExPmin.pmin_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.cor36_count_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.Ex22.prop22_gate_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.cc_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.dep' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.gate_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.mse' depends on axioms: [propext, Classical.choice, Quot.sound]
'JiaKallusYu.W.bias' depends on axioms: [propext, Classical.choice, Quot.sound]
```
