# Proof check: Bojinov, Simchi-Levi & Zhao, "Design and Analysis of Switchback Experiments" (arXiv:2009.00148)

Lean: `ExperimentLib/Papers/BojinovSimchiLeviZhao/` (namespace
`ExperimentLib.BojinovSimchiLeviZhao`): `Setting.lean`, `Variance.lean`, `Minimax.lean`,
`Optimal.lean`, `Counterexamples.lean`, `Paper.lean`. Built by the
`ExperimentLib.Papers.BojinovSimchiLeviZhao.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_bojinov_simchi_levi_zhao.py` (exact `Fraction` enumeration over all coin
vectors and, for Theorem 2, over all designs with `T ≤ 12`). Linear: JRN-680.

Source: arXiv v4 (latest on 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2009.00148/src/main.tex`, PDF and text alongside.
Licence CC BY 4.0, so `formalPapers := .eligible`. Zotero `VC7CTVC2`; published in Management
Science (2023). The main text numbers Assumptions 1–4, Definition 1, Proposition 1, Lemmas 1–2,
Theorems 1–3 and Corollaries 1–2; the e-companion numbers Lemmas EC.1–EC.10 and Proposition EC.1.

## Summary

**The paper's main results are right.** The HT estimator is unbiased under `m`-carryover
(Proposition 1). Fair coins are minimax (Theorem 1). For `T = nm` with `n ≥ 4`, the design
`𝕋* = {1, 2m + 1, …, (n − 2)m + 1}` is minimax optimal (Theorem 2). Its variance is eq. (10)
(Lemma 2), and `σ̂²_U` is an unbiased estimator of an upper bound on that variance (Corollary 1).
All of these are proved in Lean with no `sorry`, as exact finite statements, except the uniqueness of the Theorem 2 optimum, which is not formalized.

**Theorem 2 has a new, much shorter proof.** The paper reduces the minimax problem to a subset
selection program (7) and solves it through Lemmas EC.7–EC.10, about ten pages. Lean proves
instead that every regular design has worst-case risk at least `16 m (T − 2m) B²/(T − m)²`, for
every `T` (`phi_ge`). The argument is half a page:
1. Write the worst case with fair coins as `B² phi/(T − m)²` with
   `phi = ∑_{t,t' ≥ m} g(|f^m(t) ∩ f^m(t')|)`, `g(0) = 0`, `g(j) = 2^{j+1}` (Lemma EC.6).
2. `g(j) ≥ 4j`, so `phi ≥ 4 ∑_u c_u²`, where `c_u` counts the periods whose window reads coin `u`.
3. A randomization point `u` with `m ≤ u ≤ T − m` is read by the `a_u` periods with
   `f(t − m) = u` and by the `m` periods `[u, u + m)`, so `c_u² ≥ (a_u + m)² ≥ 4m a_u`. The last
   point `u*` before period `m` is read by every period with `f(t − m) < m`; call their number
   `F`, so `c_{u*}² ≥ F² ≥ 4mF − 4m²`.
4. Every period `t ≥ m` counts once in `F` or in some `a_u`, so `phi ≥ 16m(T − m) − 16m²`.

`𝕋*` attains the bound (`phi_fStar`). For `m = 0` the bound `phi ≥ 4T` is attained by `[T]`.

**The reduction to program (7) fails for short horizons.** The closed form holds for `n ≥ 4`, but
Theorem 2's first claim, that the design problem is equivalent to (7), and Lemmas EC.7 and EC.10
fail at `T = 6`, `m = 2`. This is verified in Lean (`phi_T6_m2`) and in Python by enumerating every
design. I found two other minor errors and a number of nits:

1. **Lemma 1 "only two dominating strategies" is false for `m = 0` (minor).**
2. **Theorem 2's subset-selection claim, Lemma EC.7 and Lemma EC.10 fail at `T = 6`, `m = 2`
   (minor).**
3. **`τ_p = τ_m` is false for `p > m` (minor).** Section 3.4 and the proof of Corollary 2 say it.
4. **Theorem 3 omits Assumption 3, which its proof uses (minor).**
5. **Proposition EC.1's conditional target is misidentified (minor).**
6. Nits in the proofs of Lemmas EC.2–EC.4, EC.8, Lemma 2, Corollary 1, Theorem 3 and
   Corollary 2.

## Setting as formalized

Periods are 0-indexed, so the paper's period `t` is Lean's `t − 1`.
* A regular switchback design (Definition 1) is a map `f : Fin T → Fin T` with `f t ≤ t`,
  monotone and idempotent. `f t` is the randomization point that determines period `t`, and the
  randomization points are the range of `f`. Definition 1 requires `t₀ = 1` (here `f 0 = 0`,
  forced by `f t ≤ t`) and `K ≥ 1`. The Lean class also allows `K = 0`, the single coin, which
  matters for finding 2.
* Coins are independent with `Pr(W_u = 1) = q_u ∈ (0, 1)` at every period (`Coins`, a
  `bernoulliDesign`). Only the coins at randomization points are used.
* Potential outcomes `Y t w` take the whole assignment path. Assumptions 1–2 (non-anticipation
  and `m`-carryover) are `Carry m Y`: `Y t w` depends only on `w` over `[t − m, t]`. Assumption 3
  is `|Y| ≤ B`.
* The estimand `τ_p` and the HT estimator `τ̂_p` average over the periods `t ≥ p` (the paper's
  `{p + 1, …, T}`). `f^p(t)`, the randomization points that determine `[t − p, t]`, is `pts p t`.
* The risk is `E[(τ̂_p − τ_p)²]` (`Switchback.risk`). Since `τ̂_p` is unbiased this is the
  variance (`risk_eq_var`).

## Results

| Result | Lean | Verdict |
|---|---|---|
| Proposition 1 | `Switchback.E_tauHat` (every `p ≥ m`) | as stated |
| Lemma EC.3 | `E_htTerm_sq` | as stated (nit) |
| Lemma EC.4 | `E_htTerm_mul`, `Switchback.risk_eq` | as stated (nit) |
| Lemma 1 | `Switchback.risk_le_risk_yConst`, `riskMinus_eq`; `Counterexamples.yAlt_attains_worst_risk` | corrected (minor) |
| Lemma EC.5 | `Switchback.risk_plus_eq` | as stated |
| Lemma EC.2 | `elegant`, `elegant_eq_iff` | as stated (nit) |
| Theorem 1 | `Switchback.risk_yConst_half_le`, `risk_yConst_eq_half_iff` | as stated (nit) |
| Lemma EC.6 | `Switchback.risk_half_plus` | as stated |
| Theorem 2 | `Opt.fStar_minimax_risk`, `Switchback.phi_ge`, `Opt.phi_fStar`, `phi_ident_le`; `Counterexamples.phi_T6_m2` | corrected (minor) |
| Lemma EC.7 | `Counterexamples.phi_T6_m2` | false, counterexample (minor) |
| Lemma EC.10 | `Counterexamples.phi_T6_m2` | false, counterexample (minor) |
| Lemma 2 | `Opt.risk_fStar_half_eq` | as stated (nit) |
| Corollary 1 | `Opt.risk_fStar_half_le_VU2`, `Opt.E_sigma2_eq_VU2` | as stated (nit) |
| Corollary 2 | `Opt.risk_fStar_half_eq_of_carry_le` (part i) | partial proof (minor) |
| Section 3.4, `τ_p = τ_m` | `Counterexamples.tau_p_ne_tau_m` | false, counterexample (minor) |
| Theorem 3, Lemma EC.1 | none | not formalized |
| Lemmas EC.8, EC.9 | none (Python) | not formalized |
| Proposition EC.1 | none (Python) | not formalized (minor) |

## Findings

### 1. Lemma 1's "only two dominating strategies" is false for `m = 0` (minor)

Lemma 1 says the risk over `|Y| ≤ B` is maximized at `Y⁺ ≡ B` and `Y⁻ ≡ −B`, and only there. The
first part is right (`Switchback.risk_le_risk_yConst`, any `p ≥ m`). The uniqueness fails for `m = 0`: with
`T = 2`, `𝕋 = {1, 2}` and fair coins, the outcomes `Y = (1, −1)` (constant in the assignment) have
risk `2`, the same as `Y⁺` (Lean `yAlt_attains_worst_risk`). With no carryover, each period's term
depends only on `(Y_t(1) + Y_t(0))²`, so the sign can flip period by period. The lemma is also
silent on coordinates of `Y` that the risk never reads (outcomes off the persistent paths), so
uniqueness is false in that sense for every `m` (nit). Nothing downstream uses uniqueness.

### 2. Theorem 2's reduction, Lemma EC.7 and Lemma EC.10 fail at `T = 6`, `m = 2` (minor)

Theorem 2 says the design problem is equivalent to program (7), and the proof argues through
Lemma EC.7 (any optimal design has `t₁ ≥ m + 2` and `t_K ≤ T − m`) and Lemma EC.10 (the gaps differ
by at most one). At `T = 6`, `m = 2`, the only design with `K ≥ 1` that satisfies Lemma EC.7 is
`{1, 4}`, with `phi = 72`. But `{1, 2}` has `phi = 68`, the minimum over all designs with `K ≥ 1`,
and it violates both lemmas (its gaps are 1 and 5). The single coin `{1}` (`K = 0`, excluded by
Definition 1) has `phi = 64`, which meets the lower bound `16 m (T − 2m)`. Lean computes all three
values by `decide` (`phi_T6_m2`); Python enumerates all 32 designs. The failure needs a short
horizon (`T ≤ 3m + 1` in the Python sweep); the closed form for `T = nm`, `n ≥ 4`, is unaffected
and proved in Lean. The verdict for Theorem 2 is "corrected" because the closed form holds but the
first sentence does not. Lemma EC.8 held in every case checked.

### 3. `τ_p = τ_m` is false for `p > m` (minor)

Section 3.4 says that when `p > m`, "the lag-p causal effect is essentially the lag-m causal
effect", and the proof of Corollary 2 uses `τ_p = τ_m` and `τ̂_p = τ̂_m`. The potential outcomes
agree, but the estimands average over different periods (`{p + 1, …, T}` against
`{m + 1, …, T}`). With `m = 0`, `p = 1`, `T = 2` and `Y_t(w) = t·1{w_t = 1}`, `τ_0 = 3/2` and
`τ_1 = 2`, and `E τ̂_1 = τ_1 ≠ τ_0` (Lean `tau_p_ne_tau_m`). What is true is that `τ̂_p` is unbiased
for `τ_p` (`E_tauHat` for every `p ≥ m`) and that Lemma 2's formula gives `Var(τ̂_p)`
(`risk_fStar_half_eq_of_carry_le`), which is Corollary 2(i).

### 4. Theorem 3 omits Assumption 3 (minor)

Theorem 3 lists Assumptions 1–2 and the variance floor. Its proof applies the Romano and Wolf
(2000) CLT with `|X_{n,i}|` bounded, which needs Assumption 3. Without bounded outcomes one block
can carry a fixed share of the variance and the CLT fails. This is argued by hand, not in Lean. The
proof's bound `|X_{n,i}| ≤ B/(n − 1)` should be `4B/(n − 1)` (nit, the attained maximum checked
in Python); the rate is unaffected. Corollary 2(ii)
inherits the same omission.

### 5. Proposition EC.1's conditional target (minor)

Proposition EC.1 (`p < m`) gives `E[τ̂_p]` conditional on the assignments in
`[t − m, t − p − 1]`. The displays are right, but the text identifies the conditional expectation
with a lag-`p` estimand `τ^{(m)}_p`. With paper periods 1–5, `𝕋 = {1, 3}`, `m = 3`, `p = 1`,
`E[τ̂ term at t = 5 | W₂ = 1, W₃ = 0] = 0` while the stated target is `7` (Python). The proof also
writes "lag-t" for lag-`(t − 1)` (nit).

### 6. Nits

* Proposition 1's proof writes `Y_t^obs = Y_t(1_{p+1})` on the event `W_{t−p:t} = 1`, which needs
  `p ≥ m` (remark).
* Lemma EC.3 says `t ∈ [T]` where it means `t ≥ m + 1`. Lemma EC.4's case (3) writes the
  probability as `1 − 2/2^{J°}`, true only for fair coins.
* Lemma EC.2 writes `I ⊆ [T]` for `I ⊆ [n]`. The proofs of Lemma 1 and Theorem 1 write the cross
  sum as `∑_{t<t'}` without the factor 2; the conclusions are unaffected.
* Lemma EC.8's proof writes `4(m − 1)B²` for `4mB²`.
* Lemma 2's proof uses `Ȳ_0` where it means `Ȳ_k`; its eight-case enumeration is right.
* Corollary 1's printed `V^U1` has end coefficient 4 where the derivation gives 3. `V^U2`, which is
  what `σ̂²_U` estimates, is right.
* Corollary 2(ii)'s proof normalizes by `Var(τ̂_m)` instead of `Var(τ̂_p)` and centres at `τ_p`
  instead of `E τ̂_p`.

Assumption 4's sufficient condition (positive outcomes) is right. Example 8, Example EC.1, Table 1
and Example EC.2 match the Python enumeration.

## How each claim was verified

* Lean, sorry-free: Proposition 1, Lemmas EC.2–EC.6, Lemma 1 (domination), Theorem 1 with its
  equality case, the lower bound and its attainment for Theorem 2 (all `T`), Lemma 2,
  Corollary 1 (both parts), Corollary 2(i), and the counterexamples in findings 1–3.
* Python only: findings 4 (the constant) and 5, Lemmas EC.8–EC.9, Lemma 2 and Corollary 1 by
  enumeration as a cross-check, the uniqueness of `𝕋*` for small `(m, n)`, and the examples.
* By hand only: the claim in finding 4 that Theorem 3 needs Assumption 3.

## Not formalized

* Theorem 3, Corollary 2(ii) and Lemma EC.1: the Romano and Wolf (2000) CLT for `m`-dependent
  triangular arrays is not in the library. The library's dependency-graph CLT could probably
  replace it, but the `n`-replica asymptotics are not the exact content targeted here.
* Lemmas EC.8–EC.9: steps of the paper's proof of Theorem 2, made unnecessary by `phi_ge`.
* Uniqueness of `𝕋*` in Theorem 2: Lean proves optimality, not that `𝕋*` is the only optimum.
  Python confirms uniqueness for `(m, n)` in `(1, 4)`, `(1, 7)`, `(2, 4)`, `(2, 5)`, `(2, 6)` and
  `(3, 4)`.
* Proposition EC.1, Section 4.1 (exact randomization tests), Section 4.4 (identifying `m`), and
  Sections 5–6 (simulations and application).
