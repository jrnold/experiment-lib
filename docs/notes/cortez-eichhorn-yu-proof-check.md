# Proof check: Cortez, Eichhorn & Yu, "Staggered Rollout Designs Enable Causal Inference Under Interference Without Network Knowledge" (arXiv:2205.14552v4, NeurIPS 2022)

Lean: `ExperimentLib/Papers/CortezEichhornYu/` (namespace `CortezEichhornYu`), sorry-free,
standard axioms only. Built by the `ExperimentLib.Papers.CortezEichhornYu.+` glob in
`lakefile.toml`; `ExperimentLib.lean` does not import it. Python mirror:
`tests/test_exact_cortez_eichhorn_yu.py` (20 exact-arithmetic enumeration tests).

## Summary

The paper's main claims hold. Theorem 1 (staggered Bernoulli) and Theorem 2 (staggered complete
randomization) are proved in full, both halves, and so are Corollary 1 for both designs, the
bias half of Theorem 3 and the appendix theorem that extra rollout stages do not help a linear
model. The `O(·)` bounds are proved with explicit constants:

- Theorem 1: `Var ≤ 4(T+1)² d_in d_out Y² / (n Δ^{2T}) + 4(T+1) σ² / (n Δ^{2T})`;
- Theorem 2: `Var ≤ 4(T+1)² Y² (d_in d_out/n + β²/(n − β + 1)) (n/Δ_k)^{2T} + 4(T+1) σ²
  (n/Δ_k)^{2T}/n`, and, when `2β ≤ n + 2`, in the paper's shape with `2β²/k_1` in place of
  `β²/(n − β + 1)`;
- Theorem 3's bias: `|E TTÊ(k̂/n) − TTE| ≤ |TTE| · T · (1 − Δ)^n ≤ |TTE| · T · e^{−Δn}`.

Our `Δ^{2T}` equals the paper's `Δ^{2β}` only when `T = β`.

Nothing in the paper is false as stated, but the proofs have gaps and slips:

- unbiasedness needs neither `p_0 = 0` nor `T = β`;
- Lemma `crazy_bound`'s proof only works when `ab/(pn)` is small, although the lemma is true
  for all `a + b ≤ pn` (Lean: constant `ab/(k − b + 1)`; Python: constant 1);
- Theorem 2's disjoint-set covariance is `O(β²/n)`, not just the paper's `O(β²/k_1)`: the
  paper discards a factor `[k_{t'}/n]^b ≤ 1` (finding 11);
- the proof of the appendix theorem finds a critical point but never shows it is a minimum, and
  its uniqueness needs a positive network constant;
- Theorem 3's proof has several constant slips that `O(·)` absorbs.

The consistency remark (`d = o(log n)`) is far stronger than needed: `d_in d_out / n → 0`
suffices.

## Setting as formalized

`Model.lean`, `Design.lean`, `Lagrange.lean`, `Noise.lean`.

- **Outcomes.**
  - `Model U` has coefficients `c i S`, and `Y i z = Σ_S c i S · ∏_{j∈S} z_j`.
  - `HasDegree β` says `c i S = 0` when `|S| > β`.
  - `Supported N` says `c i S ≠ 0` implies `S ⊆ N i`.
  - `tte = (1/n) Σ_i (Y_i(1) − Y_i(0))`.
  - `absSum i = Σ_S |c i S|` plays the role of `Y_max`.
- **Staggered BRD.**
  - A `Schedule T` is monotone `p_0 ≤ ⋯ ≤ p_T` in `[0, 1]`.
  - Each unit draws an entry stage `v ∈ Fin (T+2)` independently with `P(v ≤ t) = p_t`
    (`stageDesign`, then `design U = prodDesign`). `v = T+1` means never treated.
  - Stage-`t` treatment is `treat t s i = [s_i ≤ t]`, which is monotone in `t`.
    This matches the paper's "treated units stay treated".
- **Staggered CRD** (`CRD.lean`).
  - A `Counts T` is monotone `k_0 ≤ ⋯ ≤ k_T`, with `k_T ≤ n`.
  - `Counts.design` is uniform over entry-stage vectors with `#{v_i ≤ t} = k_t` for every `t ≤ T`.
  - `support_nonempty` builds one such vector by ranking units.
- **Estimator.**
  - `est M x T z = Σ_{t≤T} w_t · (1/n) Σ_i Y_i(z^t)`, with `w_t = ℓ_t(1) − ℓ_t(0)` on the nodes
    `x_0, …, x_T` (`lag`, `wt`).
  - With general weights, `estW M α T z` is the same sum with `w_t` replaced by `α_t`.
- **Noise** (`Noise.lean`).
  - `Noise E` is any finite mean-zero law with variance `σ²`, drawn iid per `(unit, stage)`.
  - `joint D ν T = mixDesign D (field)`.
  - `estObs` is `est` on `Y + ε`.
  - **The noise theorems are proved for any finite-support mean-zero law with variance `σ²`, not
    for Gaussian noise.** The paper assumes iid `N(0, σ²)`, which is not a `FiniteDesign`. The
    proofs use only mean zero, the variance and independence, so the formulas are the same.

## Claims

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Thm `thm:ga_bern_var`, unbiasedness | BRD, distinct `p`, degree `β`: `E TTÊ = TTE` | Holds; `p_0 = 0` and `T = β` not needed (finding 1) | `unbiased_bernoulli`, generic `unbiased_of_marginals`; noise `unbiased_bernoulli_obs` |
| Thm `thm:ga_bern_var`, variance | `O(d²β²Y²Δ^{−2β}/n + σ²βΔ^{−2β}/n)` | Holds with explicit constant `4(T+1)² d_in d_out` (finding 7) | exact `var_est_eq`; `var_est_le`, `var_est_le_deg`, `var_bernoulli_le`; noise `var_estObs`, `var_bernoulli_obs_le` |
| Thm `thm:ga_cr_var`, unbiasedness | CRD, distinct `k`: `E TTÊ(k/n) = TTE` | Holds; same generalization | `unbiased_crd` (via `Counts.E_mono`, `E_mono_mul_inv`) |
| Thm `thm:ga_cr_var`, variance | `O(β²Y²(d²/n + β²/k_1)(n/Δ_k)^{2β} + …)` | Holds with explicit constants; covariance display valid for `t ≤ t'` only (finding 3); `B₂` is `O(β²/n)` when `2β ≤ n + 2`, sharper than stated (finding 11) | cross-stage moments `Counts.choose_mul_E_mono_pair`, `E_mono_pair_q`, `cov_mono_pair`; `B₂`: `abs_cov_mono_pair_le`, `abs_cov_mono_disjoint_le`; bound `var_crd_le`, noise `var_crd_obs_le`, paper's form `var_crd_obs_le_paper` |
| Cor `cor:lin_bounds`, BRD | `Var ≤ (1−p)/(np) L² + 2σ²/(np²)` | Holds, with the exact value | `var_linear_bernoulli_eq`, `var_linear_bernoulli_le`, `var_linear_bernoulli_obs_le` |
| Cor `cor:lin_bounds`, CRD | `Var ≤ (n−k)/((n−1)k) L² + 2σ²n/k²` | Holds, with the exact value; needs `n ≥ 2` (finding 10) | pair covariance `Counts.cov_ind`; `var_sum_ind`, `var_linear_crd_eq`, `var_linear_crd_le`, `var_linear_crd_obs_le` |
| Thm `thm:ga_varred` (`k̂` estimator), bias | bias decays exponentially in `n` | Holds exactly: bias `= −TTE · P(E₁ᶜ)`, `\|bias\| ≤ \|TTE\| T (1 − Δ)^n`, attained at `T = 1` (finding 12) | `E_estHat`, `bias_estHat`, `Schedule.prob_tie`, `abs_bias_estHat_le`, `abs_bias_estHat_le_exp` |
| Thm `thm:ga_varred` (`k̂` estimator), variance | `O(β²Y²(d²/n + β²/(p_1 n))Δ_p^{−2β} + …)` | Proof sketch checked; slips (finding 4) | Not formalized |
| Lemma `eq:gen_var_bound` | generic variance bound | Holds; `\|M_i\| ≤ d_in d_out` correct (finding 9) | `B₂ = 0`: `var_est_le`, `card_overlap_le`, `sum_overlap_le`; general `B₂`: `var_est_le_cov`, `var_est_le_cov_deg` |
| Lemma `lem:bern_interp_bound` | `max_t \|w_t\| = O(Δ^{−β})` | Holds: `\|w_t\| ≤ 2/Δ^T` | `abs_lag_le`, `abs_wt_le`, `sum_abs_wt_le`, `sum_wt_sq_le` |
| Lemma `lem:crazy_bound` | `\|[(pn−a)/(n−a)]^b/[pn/n]^b − 1\| = O(ab/(pn))` | True for `a + b ≤ pn`; proof has a gap (finding 2) | `crazy_bound_sum`, `crazy_bound` (`ab/(k − b + 1)`), `crazy_bound_O` (`2ab/k`), `crazy_bound_bracket`; scaled form `scaled_crazy_bound`; constant 1 in Python only |
| Lemma `lem:inv_bin_bound` | inverse-binomial moment | Typo, and unused (finding 5) | Not formalized |
| Thm `thm:extra_points_dont_help` (App.) | endpoint weights minimize variance among unbiased weightings | Holds; proof incomplete (finding 6) | `stageVar_ge`, `stageVar_endpoint`, `stageVar_eq_min_iff`, `extra_points_dont_help`, `extra_points_unique` |
| Remark after Thm 2 | consistent when `d = o(log n)` | Holds; far stronger than needed (finding 8) | `tail_bernoulli`, `tail_bernoulli_obs`, `consistent_bernoulli` |

Other results:

- `unbiased_linear_iff` says that a weighting is unbiased for every linear model exactly when
  `Σα = 0` and `Σα p = 1`. This makes precise the "unbiased" of the appendix theorem.
- `var_estW_linear` gives `Var = (1/n²) Σ_j (Σ_i c_{ij})² · stageVar α` for any weights.
- `E_mono_pair_mul_inv` (`ExchangePair.lean`) is the two-set extension of `E_mono_mul_inv`:
  for a permutation-invariant design, a permutation-invariant `h` and disjoint `S, S'`,
  `C(n, a) C(n − a, b) E[∏_S [P] ∏_{S'} [Q] h]` is the mean of the count of disjoint pairs. When
  `P` implies `Q` that count is `C(K_P, a) C(K_Q − a, b)` (`E_mono_pair_nested`).
- `E_est_mul_of_marginals` is `unbiased_of_marginals` given an event: if the monomial means
  weighted by `h ≥ 0` are `Q_{|S|}(x_t) E[h]`, then `E[TTÊ · h] = TTE · E[h]`.

## Findings

1. **Unbiasedness needs less than stated.** Theorems 1 and 2 assume `p_0 = 0` (respectively
   `k_0 = 0`) and exactly `β + 1` stages. The proof works for any distinct nodes and any
   `T ≥ β`.
   - The expected stage-`t` average is a polynomial of degree at most `β` in `p_t` (or in
     `k_t/n`). Lagrange interpolation on `T + 1 ≥ β + 1` distinct nodes reproduces it exactly
     (`sum_wt_eval`).
   - Python checks `p_0 = 1/5` and `T = 3 > β = 2`; Lean instantiates this case in
     `WitnessGeneral.lean` (`Deg2.unbiased`, `Deg2.variance`).
   - With `T < β` the estimator is biased (`test_biased_when_beta_exceeds_T`).
2. **Lemma `crazy_bound`.** The proof expands `∏(1 + O(a/pn))` binomially. This step is valid
   only when `ab/(pn)` is small. The sum's index should also run to `b`, not `b − 1`.
   - The lemma is true anyway, for `0 ≤ a ≤ k = pn`, `b ≤ k` and `a + b ≤ n`.
   - The ratio is at most 1 by negative association, and `1 − ratio ≤ ab/k`. Exact enumeration
     for `n < 25` attains the constant 1. An earlier hand argument gave the constant 2.
   - `O(ab/(pn))` therefore holds with constant 1. This is checked numerically, not in Lean.
   - Lean proves the lemma by induction on `b` instead of the expansion (`crazy_bound_sum`).
     Each new factor changes the ratio by at most `a/(k − b)`, so for `a + b ≤ k ≤ n`,
     `0 ≤ 1 − ratio ≤ Σ_{i<b} a/(k − i) ≤ ab/(k − b + 1)` (`crazy_bound`). When also
     `2b ≤ k + 2`, this is at most `2ab/k` (`crazy_bound_O`): the paper's `O(ab/(pn))`, constant
     2.
3. **Theorem 2's covariance display.** The display uses `[k_t/n]^{|S|} [(k_{t'} − |S|)/(n −
   |S|)]^{|S'|}` for the joint moment. That is right for `t ≤ t'`, so the units in `S` are
   already among the `k_{t'}` treated at `t'`.
   - It is not symmetric in `t` and `t'`.
   - The bound follows by symmetry (WLOG `t ≤ t'`), but the proof does not say so.
   - Lean proves the display for `t ≤ t'` (`Counts.E_mono_pair_q`) from nested two-set
     exchangeability: `C(n, a) C(n − a, b) E[∏_S z^t ∏_{S'} z^{t'}] = C(k_t, a) C(k_{t'} − a, b)`
     (`Counts.choose_mul_E_mono_pair`). `abs_cov_mono_disjoint_le` covers `t > t'` through
     `Cov_comm`. Python finds pairs with `t > t'` where the display gives the wrong joint
     moment (`test_crd_cross_stage_moments`).
4. **Theorem 3 (`k̂` estimator) proof slips.** None changes the `O(·)` conclusion.
   - `Δ_p − δp` should be `Δ_p − 2δp_T`.
   - For `|ℓ(1) − ℓ(0)|` the argument gives `2n^β`; the paper's `n^β` is not proved by it (not
     shown false).
   - An unconditional variance bound is used to bound conditional variances. This is valid only
     because the bound is a supremum over assignments.
   - The Chernoff bound `e^{−Δn/2}` is valid but loose: the exact tail is
     `(1 − Δ_t)^n ≤ e^{−Δn}`.
5. **Lemma `inv_bin_bound`.**
   - It has a typo: `np^{−β}` should be `(np)^{−β}`.
   - Nothing in the paper uses it.
   - The proof's last step (`a1_varcalc.tex` line 243) needs
     `exp(−3δ²np/(6 + 2δ)) < (np)^{−2β}` with `δ = 1/log n`, which holds only when
     `np ≳ log³ n`; "large enough `n`" hides this.
6. **Appendix theorem ("extra points don't help").** The proof sets the gradient of a Lagrangian
   to zero but does not argue that the critical point is a minimum. It is one, because the
   quadratic form `stageVar` is PSD. The formalization replaces the Lagrangian with a
   completing-the-square argument.
   - Write `X = Σ_t α_t[v ≤ t]` and `J = [1 ≤ v ≤ T]`.
   - The constraints give `XJ = X` and `E X = 1`.
   - So `0 ≤ E(X − cJ)² = stageVar α + 1 − c`, with `c = 1/(p_T − p_0)` (`E_sq_dev`).

   Further points:
   - The lower bound needs only `p_0 < p_T`. Coincident intermediate probabilities are allowed.
   - Uniqueness needs strictly increasing `p`.
   - Uniqueness also needs a positive network constant `Σ_j (Σ_i c_{ij})²`. When the constant is
     zero, every unbiased weighting has variance 0.
   - "Unbiased" must mean unbiased for every linear model (`unbiased_linear_iff`).
   - The proof writes `α_T` where it means `α_t`.
7. **Constant in Theorem 1.** Our bound has `(T + 1)²`, where the paper has `β²`. The two are the
   same up to `O(·)` when `T = β`. The paper's `β²` comes from replacing `Σ_S |c_{i,S}|` by
   `β · Y_max`, which is loose because `Y_max` already bounds `Σ_S |c_{i,S}|`. The real source
   of the square is the double sum over stages `t, t′`, so `(T + 1)²` is the honest constant.
8. **Consistency rate.** The paper remarks that `d = o(log n)` gives vanishing variance. With
   fixed `β`, `p` and `Y`, the explicit bound shows that `d_in d_out / n → 0` suffices
   (`consistent_bernoulli`). For example, `d = o(√n)` is enough.
9. **Lemma `gen_var_bound`.**
   - The count `|M_i| ≤ d_in d_out` of units whose neighbourhoods overlap `N_i` is correct
     (`card_overlap_le`).
   - Disjoint neighbourhoods give zero covariance under BRD (`cov_mono_disjoint`).
10. **Corollary, CRD part.** The CRD variance `(n − k)/((n − 1)k)` uses
    `Cov(z_j, z_{j'}) = −k(n − k)/(n²(n − 1))`, which needs `n ≥ 2` (`Counts.cov_ind`).
    - The exact variance is `(n − k)/(k n² (n − 1)) · (n Σ_j L̃_j² − (Σ_j L̃_j)²)`, with
      `L̃_j = Σ_i c_{ij}` (`Counts.var_linear_crd_eq`).
    - Dropping `−(Σ_j L̃_j)² ≤ 0` and using `|L̃_j| ≤ L_max` gives the paper's bound
      (`var_linear_crd_le`). Noise adds exactly `2σ²n/k²` (`var_linear_crd_obs_le`).
    - The witness `WitnessCRD.linear_crd_exact` has variance `1/4` on two units.
11. **Theorem 2's `B₂` is `O(β²/n)` when `2β ≤ n + 2`.** The paper bounds the covariance of monomials on disjoint
    sets by `[k_t/n]^a [k_{t'}/n]^b · |ratio − 1|`, bounds the two brackets by 1 and applies
    `crazy_bound`, getting `B₂ = O(β²/k_1)`.
    - Keeping the factor `[k_{t'}/n]^b` gives `[k_{t'}/n]^b − [(k_{t'} − a)/(n − a)]^b ≤
      Σ_{i<b} a/(n − i) ≤ ab/(n − b + 1)` (`scaled_crazy_bound`), with no condition beyond
      `a + b ≤ n`, which disjointness guarantees.
    - So `|Cov| ≤ β²/(n − β + 1)` for every pair of stages (`abs_cov_mono_disjoint_le`).
    - When `2β ≤ n + 2`, `n − β + 1 ≥ n/2`, so this is at most `2β²/n ≤ 2β²/k_1`: `O(β²/n)`, and
      no worse than the paper's `B₂` up to the factor 2. Without that condition the comparison
      can fail: for `β` close to `n` the bound is of order `β²`, larger than `β²/k_1` when
      `k_1` is large.
    - Theorem 2 then reads `Var ≤ 4(T+1)² Y² (d_in d_out/n + β²/(n − β + 1)) (n/Δ_k)^{2T} +
      4(T+1) σ² (n/Δ_k)^{2T}/n` (`var_crd_le`, `var_crd_obs_le`). When `2β ≤ n + 2` and
      `d_in d_out ≥ 1`, the `B₂` term is at most `2β² d_in d_out/n`, so it is absorbed into the
      `d²/n` term up to the factor `2β²`.
    - The paper's form, `2β²/k_1`, follows when `2β ≤ n + 2` (`var_crd_obs_le_paper`).
    - Like Theorem 1, neither `k_0 = 0` nor `T = β` is needed, and the constant is `(T+1)²`,
      not `β²` (finding 7).
12. **Theorem 3's bias is exact.** Let `E₁ = {k̂_0 < ⋯ < k̂_T}`. The estimator is 0 off `E₁`.
    - BRD is permutation invariant (`Schedule.permInvariant`), so given `k̂ = c` the stage
      moments are those of CRD(`c`). By `E_mono_mul_inv` with `h = [k̂ = c]`, for a model of
      degree `β ≤ T` and any schedule, `E[TTÊ(k̂/n)] = TTE · P(E₁)` (`E_estHat`). The bias is
      `−TTE · P(E₁ᶜ)` (`bias_estHat`), as the paper says.
    - A tie between stages `t` and `t + 1` means no unit enters at `t + 1`, so
      `P(k̂_{t+1} = k̂_t) = (1 − (p_{t+1} − p_t))^n` (`Schedule.prob_tie`).
    - With gaps at least `Δ`, `|bias| ≤ |TTE| · T · (1 − Δ)^n ≤ |TTE| · T · e^{−Δn}`
      (`abs_bias_estHat_le`, `_exp`). This replaces the paper's Chernoff `e^{−Δn/2}`
      (finding 4).
    - The bound is attained at `T = 1`: with `p = (0, 1/2)`, two units and TTE 1,
      `E[TTÊ(k̂/n)] = 3/4` (`WitnessCRD.E_estHat'`, `bias_tight`). With one gap the union bound
      over ties is exact; for `T ≥ 2` it need not be.

## Not formalized

- **Theorem 3 (`k̂`), variance.** The bias half is proved (finding 12). The variance bound is
  asymptotic: it conditions on a concentration event for `k̂` with tuning `δ = 1/log n`, bounds
  conditional variances with Theorem 2 at random nodes `k̂/n`, and holds only for "sufficiently
  large `n`". An explicit version would need a Chernoff bound for `k̂` and the law of total
  variance over count vectors. Neither is built here.
- **Lemma `crazy_bound` with constant 1.** Lean proves the constants `ab/(k − b + 1)` and `2ab/k`
  (finding 2). The sharp constant 1 is checked in Python only.
- **Lemma `inv_bin_bound`.** Unused (finding 5).
- **Experiments and the CLT.** The paper states no CLT. Consistency is covered by Chebyshev
  (`Asymptotic.lean`).

## Modules

| File | Lines | Content |
|---|---|---|
| `Model.lean` | 130 | `mono`, `Model`, `HasDegree`, `Supported`, `tte`, `absSum`, `influence`, `Y_depends_only` |
| `Lagrange.lean` | 167 | `lag`, `wt`, `sum_wt_eval`, `sum_wt_pow`, `abs_wt_le`, `sum_abs_wt_le`, `wt_two_nodes` |
| `Design.lean` | 186 | `Schedule`, `stageDesign`, `design`, `treat`, `E_mono`, `E_mono_mul` |
| `Unbiased.lean` | 112 | `est`, `E_est`, `unbiased_of_marginals`, `unbiased_bernoulli` |
| `Variance.lean` | 308 | `cov_mono`, `var_est_eq`, `var_est_le`, `card_overlap_le`, `var_bernoulli_le` |
| `Noise.lean` | 193 | `Noise`, `joint`, `estObs`, `var_estObs`, `var_bernoulli_obs_le` |
| `Linear.lean` | 304 | β = 1: `var_estW_linear`, `unbiased_linear_iff`, `var_linear_bernoulli_eq/_le/_obs_le` |
| `ExtraPoints.lean` | 281 | `stageVar_ge`, `stageVar_endpoint`, `stageVar_eq_min_iff`, `extra_points_dont_help`, `extra_points_unique` |
| `Exchange.lean` | 151 | `PermInvariant`, `E_comp_perm`, `sum_mono_powersetCard`, `E_mono_mul_inv`, `E_mono_inv` |
| `CRD.lean` | 254 | `crdPoly`, `Counts`, `Counts.design`, `support_nonempty`, `choose_mul_E_mono`, `unbiased_crd` |
| `Asymptotic.lean` | 107 | `tail_bernoulli`, `tail_bernoulli_obs`, `consistent_bernoulli` |
| `ExchangePair.lean` | 215 | `mono_map_perm`, `exists_perm_map_pair`, `sum_mono_powersetCard_of`, `sum_pair_mono`, `E_mono_pair_mul_inv`, `E_mono_pair_inv`, `E_mono_pair_nested` |
| `CrazyBound.lean` | 253 | `q`, `q_eq_bracket`, `q_succ`, `crazy_bound_sum`, `crazy_bound`, `crazy_bound_O`, `crazy_bound_bracket`, `scaled_crazy_bound_sum`, `scaled_crazy_bound` |
| `CRDVariance.lean` | 432 | `Counts.choose_mul_E_mono_pair`, `E_mono_q`, `E_mono_pair_q`, `cov_mono_pair`, `abs_cov_mono_pair_le`, `abs_cov_mono_disjoint_le`; `var_est_le_cov`, `var_est_le_cov_deg`; `var_crd_le`, `var_crd_obs_le`, `var_crd_obs_le_paper` |
| `CRDLinear.lean` | 262 | `Var_congr_support`, `Counts.E_ind`, `E_ind_pair`, `var_ind`, `cov_ind`, `var_sum_ind`, `var_linear_crd_eq`, `var_linear_crd_le`, `var_linear_crd_obs_le` |
| `RealizedCounts.lean` | 440 | `condDesign`, `E_est_mul_of_marginals`, `Schedule.permInvariant`, `estHat`, `E_estHat`, `bias_estHat`, `Schedule.prob_tie`, `abs_bias_estHat_le`, `abs_bias_estHat_le_exp` |
| `Witness.lean` | 163 | two units, `T = 1`, `p = (0, 1/2)`, `Y_i = z_i` (TTE 1), Rademacher noise, CRD counts `(0, 1)` |
| `WitnessGeneral.lean` | 194 | `Deg2`: three units, `β = 2`, `T = 3`, `p = (1/5, 2/5, 3/5, 4/5)`, `Y_i = z_i + z_i z_{i+1}` (`unbiased`, `variance`); `Seq`: `tail`, `tail_obs`, and `consistent` along `Fin (k+1)` with an edgeless network |
| `WitnessCRD.lean` | 232 | `crazy_value`, `crazy` (`k = 4`, `n = 6`, `a = 1`, `b = 2`); counts `(0, 1, 2)` on three units: `cross_moment` (`1/6`), `cross_cov` (`−1/18`), `cross_cov_le`; `Y_0 = z_0` under CRD(0, 1): `linear_crd_exact` (`1/4`), `linear_crd_le`, `variance_crd` (`≤ 64`), `variance_crd_paper` (`≤ 176`, Rademacher noise); `Y_0 = z_0`, `Y_1 = z_1` under counts `(0, 1, 2)` (`T = 2`, cross-stage covariances, exact variance `2/9`): `variance_crd_two_stage` (`≤ 1944`); `E_estHat'` (`3/4`), `bias_tight` |

## Verification

- `lake build` (all default targets): `Build completed successfully (7807 jobs)`.
  Log: `~/data/experiment-lib/cortez-full.log`.
- `grep -w 'sorry\|admit\|axiom'` finds nothing in `Papers/CortezEichhornYu/`.
- `#print axioms` on 28 main and witness theorems: each depends on
  `[propext, Classical.choice, Quot.sound]` only. Log:
  `~/data/experiment-lib/cortez-axioms.log`.
- Second pass (Theorem 2's variance, Corollary 1 for CRD, Theorem 3's bias, `crazy_bound`):
  `lake build`: `Build completed successfully (7873 jobs)`, log
  `~/data/experiment-lib/cey2-full.log`. `#print axioms` on 53 new theorems
  (`~/data/experiment-lib/cey2/CeyAxioms2.lean`): each depends on
  `[propext, Classical.choice, Quot.sound]` only. Log:
  `~/data/experiment-lib/cey2-axioms.log`.
- `uv run --no-project --with pytest python -m pytest tests/test_exact_cortez_eichhorn_yu.py`:
  27 passed. The checks are:
  - Lagrange identities;
  - BRD unbiasedness, including `p_0 > 0` and `T > β`, and bias when `T < β`;
  - the exact variance equals the flat covariance sum;
  - Theorem 1's bound;
  - the noise variance with Rademacher noise;
  - the β = 1 exact variance;
  - `var_estW_linear`;
  - the extra-points bound and its uniqueness over 200 random unbiased weightings;
  - CRD marginals and CRD unbiasedness;
  - Lemma `crazy_bound` (constant 1), and its Lean constants and scaled form;
  - CRD cross-stage moments, covariances and the `B₂` bound, including the asymmetry for
    `t > t'`;
  - Theorem 2's bound, with noise and in the paper's form (a smoke test: the `(n/Δ)^{2T}`
    factor makes it loose);
  - the sharp steps of Theorem 2's proof: the realized `B₂` against `β²/(n − β + 1)`,
    `var_est_le_cov` before the weights are bounded, and the `T = 2` witness's exact variance;
  - the CRD pair covariance and Corollary 1 for CRD;
  - Theorem 3's bias identity, tie probabilities and bias bound.
- The Python mirror lives in this project's `tests/`. The usual home,
  `bipartite-experiments/tests/`, is in an archived project.

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Assigned 2026-12-10 when the paper was tagged.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Lemma `crazy_bound` | asStated | moderate | The lemma is true but the proof's binomial expansion is valid only when `ab/(pn)` is small (finding 2): a wrong proof step. The `O(·)` claim is proved with constant 2. |
| Theorem 2 | asStated | minor | The covariance display is valid only for `t ≤ t'` and the proof does not say so (finding 3); repaired by symmetry. |
| Corollary 1 | asStated | minor | The CRD part needs `n ≥ 2` (finding 10), a missing hypothesis. |
| Appendix extra points theorem | asStated | minor | The proof finds a critical point without showing it is a minimum; uniqueness needs a positive network constant (finding 6). |
| Theorem 3 variance (not formalized) | notFormalized | nit | Proof slips that `O(·)` absorbs; none changes the `O(·)` conclusion (finding 4). |
| Lemma `inv_bin_bound` (not formalized) | notFormalized | nit | A typo that does not change the `O(·)` conclusion, an unused lemma, and a last step that needs `np ≳ log³ n` (finding 5). |
| Theorem 1, Theorem 3 bias, Remark after Theorem 2 | asStated | remark | Not errors: unbiasedness without `p_0 = 0` or `T = β`, the honest constant `(T+1)²` (finding 7), the exact bias (finding 12), and consistency from `d_in d_out / n → 0` (finding 8). |
| Lemma `gen_var_bound`, Lemma `bern_interp_bound` | asStated | none | Hold as printed. |
