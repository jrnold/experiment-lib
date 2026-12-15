# Proof check: Bohle, Marynych & Meiners, "A fundamental problem of hypothesis testing with finite inventory in e-commerce" (arXiv:2006.05786)

Lean: `ExperimentLib/Papers/BohleMarynychMeiners/` (namespace
`ExperimentLib.BohleMarynychMeiners`). Sorry-free; `#print axioms` on all 18 aliases in
`Paper.lean` shows only `propext`, `Classical.choice` and `Quot.sound`. Built by the
`ExperimentLib.Papers.BohleMarynychMeiners.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_bohle_marynych_meiners.py` (exact `Fraction` checks of the chi-squared algebra,
`V₁` and the example numbers; float checks of the normal probabilities; every printed entry of `V`
against the step covariance; a seeded Monte Carlo of the walk for Theorem 3.9; 59 tests pass).

Source: arXiv v1 (the only version, checked 2026-12-12), LaTeX source in
`~/data/experiment-lib/papers/2006.05786/src/main.tex`, licence arXiv non-exclusive
distribution 1.0 (so `formalPapers := .ineligible`). Results are numbered within sections
(Example 1.1, Example 2.1, Theorem 3.1 to Theorem 3.9, Lemmas 4.1–4.2, Proposition 4.3) and
equations as `(s.k)`.

## Summary

The paper's main claim survives: with a rare good of inventory `c_n ~ d_∞√n` shared between arms,
the chi-squared statistic converges to `(𝒩 − a)²` with
`a = d_∞(p₀ − p₁)√(p(1 − p))/(m^η √(p_θ(1 − p_θ)))` (Theorem 3.1). The paper writes `𝒩 − a`;
the Lean derivation gives `𝒩 + a` (`mean_W` has the sign `+`). The two have the same law, since
`𝒩` is symmetric, so the sign does not matter. I checked the derivation of
Theorem 3.1 from Corollary 3.7 exactly in Lean (the limit reduces to one Gaussian `W` with
`Var W = p(1 − p)p_θ(1 − p_θ)`), checked that `V₁` is the covariance of one post-sell-out step,
and reproduced every number in the ranking examples. The limit theorems themselves (strong laws
for hitting times and a functional CLT in Skorokhod space) are not formalized; the library has no
invariance principle.

I found one moderate error, one minor error and several nits and remarks:

1. **Theorem 3.9's limit is wrong for `0 < c_∞ < 1/m^η` (moderate; verified by simulation, not
   in Lean).** The printed limit mixes time scales of correlated Brownian coordinates. At `t = 1`
   its `L⁽⁰⁾` coordinate has variance `0.0429` on a test case; the variance derived from the walk is
   `0.0319`, and a simulation gives `0.032 ± 0.001`. The case `c_∞ = 0` behind Theorems 3.1 and
   3.5 is unaffected.
2. **The covariance of the mixture `μ_p` is not `pC₁ + (1 − p)C₀` (minor).** The mixture adds
   `p(1 − p)(m₁ − m₀)(m₁ − m₀)ᵀ`. This feeds the `(ξ, η)` block of `V`, used only when `c_∞ > 0`.
3. **Remark on what the test gets wrong.** When `p₀ = p₁` the drift `a` is zero, so the chi-squared
   test keeps its level for the null it tests. The "false positives" are rejections of `p₀ = p₁`
   when `p₀ ≠ p₁` but the two designs perform equally on separate inventory (Example 3.6). The
   paper makes this argument; the abstract's "high false positive rates since the core assumption
   of independence ... is violated" compresses it.
4. **Example 3.8's power has a closed form (remark).** The joint event reduces to one Gaussian
   tail, so the power is `1 − Φ(z_{1−α/2} + a)`, below `α/2` for every `d_∞ > 0`. The paper
   estimates it by Monte Carlo.
5. **Nits:** the running example violates (A2); (A5) defines `R_k` through `S_k`; the law of
   `θ` is written with `δ_{(0,0)}`, `δ_{(1,0)}`; "Algorithm 2" for Algorithm 1; Theorem 3.1's strict
   `>` needs `a ≠ 0`.

## Setting as formalized

- `chiSq N₀ N₁ L₀ L₁` is the four-term statistic (3.1). `chiInf p pθ d₂ d₃ G₁ G₂ G₃` is the limit in
  Corollary 3.7, as a function of the Gaussian vector and the drifts. `V1 p pθ` is the matrix (3.4)
  and `quad V w = wᵀVw`.
- `step p pθ (I, Z)` is the post-sell-out step `(1{I = 0} − (1 − p), (1 − I)Z − (1 − p)p_θ,
  I·Z − p p_θ)` with `I ~ Ber(p)` and `Z = 1{θ > 0} ~ Ber(p_θ)` independent (`wJoint`). After the rare
  good sells out (at time `O(√n)`), `N⁽⁰⁾`, `L⁽⁰⁾` and `L⁽¹⁾` are sums of these steps.
- `ex μ f`, `var μ f` are the mean and variance of `f` under weights `μ` on a finite type.
- The ranking examples are exact rational arithmetic (`Ranking.*`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2, `C = pC₁ + (1 − p)C₀` | covariance of `μ_p` | false; mixture term missing (finding 2) | `mixVar_eq`, `mixVar_counterexample` |
| (A5) | the step rule | typo (nit) | none |
| Example 2.1 | `μ₀`, `μ₁`, `p₀`, `p₁`, `m^η` | correct; violates (A2) (nit) | `Ranking.alg0_tree_probs`, `_mu1`, `_rates`, `_violates_A2` |
| Eq. (3.1) | chi-squared statistic | `= n(L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))` | `chiSq_eq` |
| Theorem 3.1 | `χ² → (𝒩 − a)²` | reduction from Corollary 3.7 proved; limit not formalized | `chiInf_eq`, `var_W`, `mean_W`, `drift_eq`, `drift_zero` |
| Example 3.2, Eq. (3.2) | `a = −5√19/21`, rejection `0.1796` | correct | `Ranking.ranking_drift_eq`; Python |
| Theorems 3.3–3.4 | strong laws | fluid limits correct by hand; not formalized | none |
| Theorem 3.5, Eq. (3.4) | joint CLT, `V₁` | `V₁` is the step covariance | `V1_eq_stepCov`, `step_mean` |
| Eqs. (3.5)–(3.6) | pure-strategy limits | consistent with `V₁` at `p ∈ {0,1}` | none |
| Example 3.6 | `(p_i − p_θ)/m_i^η = 1/2` for both | correct | `Ranking.drift_ratios_eq_half` |
| Corollary 3.7 | limit of `χ²` | simplifies to `W²/(p(1 − p)p_θ(1 − p_θ))` | `chiInf_eq` |
| Example 3.8 | `349/896 > 223/842`; power `≈ 0.0019 < α/2` | correct; closed form (finding 4) | `Ranking.picky_drift_ratios`, `power_event_iff`; Python |
| Eq. (3.8) | `7 × 7` matrix `V` | all entries correct except the `(ξ, η)` block (finding 2) | Python |
| Theorem 3.9, Eq. (3.9) | FCLT, `0 < c_∞ < 1/m^η` | limit law wrong (finding 1) | Python Monte Carlo |
| Eq. (3.10), Lemmas 4.1–4.2, Prop. 4.3 | FCLT for `c_∞ > 1/m^η`, hitting times, Donsker | not checked in detail | none |

## Findings

### 1. Theorem 3.9's limit is wrong for `0 < c_∞ < 1/m^η` (moderate)

Before the rare good sells out, `L⁽⁰⁾` grows at rate `(1 − p)p₀`; afterwards at `(1 − p)p_θ`. The
sell-out time is `τ₁ ≈ c/m^η − √n B₅(c/(n m^η))/m^η`. So at `t = 1`, with `s = c_∞/m^η`,

`(L⁽⁰⁾_n − (1 − p)(p₀ − p_θ)c_n/m^η − n(1 − p)p_θ)/√n → B₁(s) + ((1 − p)(p_θ − p₀)/m^η) B₅(s) + B₆(1) − B₆(s)`,

where the three Brownian coordinates are evaluated at the same time `s`. The printed limit (3.9)
is `c_∞^{1/2}(B₁(t/m^η) + (1 − p)(p_θ − p₀)(m^η)^{3/2} B₅(t) − B₆(t/m^η)) + B₆(t)`. Each term
alone has the right law by Brownian scaling (`√c_∞ B₁(t/m^η) ≐ B₁(c_∞ t/m^η)`), but the scaling is
applied to each coordinate separately, which changes their joint law: `B₁` and `B₅` are correlated
and are read at different times, and `√c_∞ B₆(t/m^η)` and `B₆(t)` are no longer the two ends of one
path. On a test case (`p = 1/2`, `p_θ = 0.05`, `μ₀ = (0.9, 0.05, 0.05)`,
`μ₁ = (0.8, 0.05, 0.15)` on `(0,0), (1,0), (0,1)`, `c_∞ = 0.04`) the printed limit has variance
`0.0429`, the derived one `0.0319`, and 3000 simulated walks with `n = 20000` give
`0.032 ± 0.001` (`test_thm_3_9_variance_mc`). Writing `(m^η)^{−3/2}` for `(m^η)^{3/2}` does not fix
it (`0.0442`). I verified the discrepancy numerically; the derivation of the correct limit above
is a heuristic (I did not redo the paper's proof). Severity moderate: a stated theorem is wrong in
one regime, but the regime `c_∞ = 0` that carries the paper's message is unaffected, since there
every term with `c_∞^{1/2}` vanishes.

### 2. The covariance of `μ_p` (minor)

Section 2 says "the covariance matrix of the probability measure `μ_p` is then
`C = pC₁ + (1 − p)C₀`". For a mixture,
`Var_{μ_p} f = p Var_{μ₁} f + (1 − p) Var_{μ₀} f + p(1 − p)(m₁ − m₀)²` (`mixVar_eq`); with
`μ₀ = δ₀`, `μ₁ = δ₁` and `p = 1/2` both component variances are zero and the mixture variance is
`1/4` (`mixVar_counterexample`). `C` enters the matrix `V` (3.8) as `σ²_ξ`, `ρ_ξη`, `σ²_η`; all other
entries of `V` match the step covariance (`test_printed_V_matches_step_covariance`). `V`'s
`(ξ, η)` block matters only through `B₄`, `B₅`, which appear only for `c_∞ > 0`.

### 3. The test keeps its level for the null it tests (remark)

The drift `a` in Theorem 3.1 is proportional to `p₀ − p₁` (`mean_W`, `drift_eq`) and is zero
under the classical null `p₀ = p₁` (`drift_zero`). So in this model the chi-squared test of
`p₀ = p₁` is asymptotically exact even though the samples are dependent. What goes wrong is the
question: two designs with `p₀ ≠ p₁` can perform identically on separate inventory
(Example 3.6: `(p₀ − p_θ)/m₀^η = (p₁ − p_θ)/m₁^η = 1/2`), and the test rejects `p₀ = p₁` with
probability `0.18` there. The paper says this in Examples 3.2 and 3.6; the abstract's attribution
of the false positives to the violated independence assumption is a compression.

### 4. Example 3.8's power has a closed form (remark)

With `p = 1/2`, set `A = d₂ + G₂ − p_θG₁ − ½(d₂ + d₃ + G₂ + G₃)`. The second squared term in
(3.7) is `A²` again, and the limit of `C⁽⁰⁾ > C⁽¹⁾` is `2A > 0`. So the joint event is exactly
`A > ½√(p_θ(1 − p_θ)q)` (`power_event_iff`). `A` is Gaussian with standard deviation
`½√(p_θ(1 − p_θ))`, so the power is `1 − Φ(z_{0.975} + a)` with `a = 0.930852…`, about `0.00192`,
matching the Monte Carlo `0.001933`. Since `a > 0` scales with `d_∞`, the power is below
`α/2 = 0.025` for every `d_∞ > 0`, which the paper reads off a plot.

### 5. Nits

- Example 2.1's laws give `(1,1)` probability zero, but (A2) requires `μᵢ{(a,b)} > 0` for all
  `(a,b) ∈ {0,1}²` (`Ranking.not_forall_mu0_pos_and_mu1_pos`). No proof uses the positivity.
- (A5)'s second case defines `R_k = (S_k, (T_{k−1} + η_k) ∧ c_n)`, with `S_k` on both sides; it
  should be `S_{k−1} + ξ_k`.
- Example 2.1 gives the law of `θ ∈ ℕ₀` as `(19/20)δ_{(0,0)} + (1/20)δ_{(1,0)}`; it means
  `δ₀` and `δ₁`. It also says "Algorithm 2 does not perform better" for Algorithm 1.
- After Theorem 3.1, `P((𝒩 − a)² > q) > α` is strict only when `a ≠ 0`, i.e. `d_∞ > 0` and
  `p₀ ≠ p₁`.
- The proof of Theorem 3.9 for `c_∞ > 1/m^η` writes `P(B^{a,b,1}_n ∩ B^{a,b,1}_n)`, the same set
  twice.

### Checked and correct

Eq. (3.1) is the 2 × 2 Pearson statistic, `n(L₀N₁ − L₁N₀)²/(N₀N₁L(n − L))` (`chiSq_eq`). The
proof of Theorem 3.1 is right: the Corollary 3.7 limit is `W²/(p(1 − p)p_θ(1 − p_θ))`
(`chiInf_eq`), `Var W = p(1 − p)p_θ(1 − p_θ)` (`var_W`), and the drift is as printed (`mean_W`,
`drift_eq`). `V₁` is the covariance of the post-sell-out step (`V1_eq_stepCov`). Every number in
Examples 2.1, 3.2, 3.6 and 3.8 is right, including `−5√19/21 = −1.037833…`, the rejection
probabilities `0.1795898…` and `0.1536348…`, `349/896` and `223/842`. The fluid limits in
Theorem 3.4 are right by hand (the boundary case `c_∞ = 1/m^η` is not covered, a remark). The
expansion of `C⁽⁰⁾ > C⁽¹⁾` in Example 3.8 is right.

## Not formalized

- Theorems 3.3, 3.4, 3.5 and 3.9, Lemmas 4.1–4.2 and Proposition 4.3: strong laws for hitting
  times and a functional CLT in `D([0, ∞), ℝ⁷)`. The library has neither Donsker's theorem nor the
  Skorokhod topology. The weak-convergence step of Theorem 3.1 and Corollary 3.7 (continuous
  mapping) is also not formalized; only the exact algebra is.
- The normal probabilities (`0.1796`, `0.1536`, `0.0019`) are checked in Python, not Lean.
