# Proof check: Ham, Lindon, Tingley & Bojinov, "Design-Based Confidence Sequences: A General Approach to Risk Mitigation in Panel Experiments" (arXiv:2210.08639)

Lean: `ExperimentLib/Papers/HamBojinovLindon/` (namespace `ExperimentLib.HamBojinovLindon`).
Sorry-free; `#print axioms` on all 59 aliases in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.HamBojinovLindon.+`
glob in `lakefile.toml`. `Paper.lean` indexes the numbered results by the paper's numbering.
Python mirror: `tests/test_exact_ham_bojinov_lindon.py` (exact `Fraction` checks of Theorem 2.1
on 125 two-point designs, the proxy-outcome eqs. (9), (10) and (12), the Appendix B slip, the
panel counterexample and the `limsup` counterexample to Theorem C.1; floating-point checks of the
gamma and Gaussian mixtures, Fan's inequality on a grid, the mirror counterexample by quadrature
and Appendix F; 158 tests pass).
Linear: JRN-674. Zotero: `P74QMDC4`.

Source: arXiv v4 (20 Aug 2026, the latest on 2026-12-13); PDF, LaTeX source and a text dump in
`~/data/experiment-lib/papers/2210.08639/` (`src/`, `2210.08639v4.pdf`, `v4.txt`).
Licence: arXiv non-exclusive distribution license 1.0 (so `formalPapers := .ineligible`). v4 lists
the authors as Ham, Lindon, Tingley and Bojinov; the arXiv listing orders them Ham, Bojinov,
Lindon, Tingley, and gives the related DOI 10.1287/mnsc.2024.08235 (Management Science). Theorems
and lemmas share one counter per section (Lemma 3.1, Theorem 3.2; Theorem 4.1, Lemma 4.2,
Theorem 4.3); definitions, assumptions and examples are numbered separately; equations run
(1)–(17). Appendix C adds Theorem C.1 and Example C.1, and Appendix F derives the choice of `η`.

## Summary

The design-based core is right. Theorem 2.1 holds exactly, and with the outcome bound imposed at
every time the Fan supermartingale, Theorem C.1 and the lower half of Theorem 3.2 hold as
non-asymptotic, time-uniform statements under the randomization alone. I proved all of these in
Lean, including Fan, Grama & Liu's inequality itself, so no cited inequality enters as a
hypothesis. The asymptotic results (Theorem 4.1, Lemma 4.2 and Theorems 4.3, 5.1 and 5.2) rest
on Strassen's strong approximation, which neither Mathlib nor PaperLib has, and on martingale
strong laws; I checked their proofs by hand and formalized the exact steps, including the
repaired Step 3 of Theorem 4.1, proved from PaperLib's martingale growth estimate.

Findings, most severe first:

1. **Theorem 3.2's printed confidence limits are not a valid sequence (moderate; Lean
   counterexample).** `L_t` is printed as the infimum of the rejection set, which is `−∞`, and
   `U_t` mirrors by `τ ↦ 1 − τ`, a trick for `[0, 1]`-valued data. Under the evident reading the
   upper limit is `1 − L_t`, which misses the truth with probability one in a design that meets
   every assumption. Negating the outcomes gives a valid upper limit, proved in Lean.
2. **Theorem 4.1's Step 3 proves the wrong kind of consistency (moderate; gap by hand, repair
   in Lean).** It shows at best `σ̃²_t − σ̄²_t → 0`, but the coupling needs `σ̃²_t/σ̄²_t → 1`,
   which does not follow when `S̃_t` grows sublinearly, as Assumption 4.1 allows. Lean proves the
   repair: under the outcome bound, `(S_t − S̃_t)/S̃_t → 0` almost surely on `{S̃_t → ∞}`.
3. **Theorem 4.3's "stacking" needs within-period independence (moderate; Lean counterexample for
   the step, by hand for the rest).** Assumptions 4.2 to 4.4 allow one coin to assign several
   units in a period. Then `Var(τ̂_1 + τ̂_2) = 16 > 8 = σ²_1 + σ²_2`, and in the stacked filtration
   positivity fails. Theorem 5.2 inherits the gap.
4. **Assumption 2.2's `limsup` bound is too weak for the exact Theorems 3.2 and C.1 (minor; Lean
   counterexamples).** One large early outcome makes both miss with probability `1/2 > α`. The
   proofs use the bound at every time.
5. **Appendix F prints `e` for `e^{−1}` (minor; Lean).** The recommended `η` is off (by a factor
   of about 0.85 at `α = 0.05`); validity is unaffected.
6. **Appendix B misapplies AM–GM (minor; Lean).** Its choice of `a`, `b` gives the bound
   `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, not `σ²`. Theorem 2.1 is true.
7. Nits: an index slip in Theorem 2.1; eq. (3) is a tautology; index slips in `A_t` (Theorem 3.2,
   eq. (13)) and in Appendix C; `δ ≥ 0` should be `δ > 0`; Appendix D inverts the rejection set;
   "Taking `α = α̃/2`" is reversed; Assumption 4.3 lacks an absolute value; Assumption 4.1's
   sufficient conditions omit `σ*² > 0`; Theorem 5.2's rate drops the `1/n`; captions of
   Examples 5.1 and C.1 and of Tables 1 and 2 disagree with the text.
8. Remarks: Definition 4.1 is weak enough that the asymptotic claims survive findings 2 and 3;
   Strassen's theorem needs the true conditional variance to diverge (a case split covers the
   rest); `p_min` is defined as a realized minimum but must be fixed in advance; Examples 4.1 and
   A.1 and Figure 4's Cauchy errors violate the boundedness or positivity assumptions.

Verified versus suspected: findings 1, 3 (the variance step and the positivity failure), 4, 5
and 6 are proved in Lean, with exact or numerical mirrors in Python, and so is the repair in
finding 2. The gap in finding 2 (that the printed argument gives only absolute consistency),
finding 3's consequence for the asymptotic claim, and the remarks are hand arguments; I am
confident in them, but they are not machine-checked.

## Setting as formalized

- `SeqDesign μ 𝒢` (`Setting.lean`): one unit observed at draws `n = 0, 1, …` (the paper's
  `t = n + 1`) on a probability space with filtration `𝒢`. The assignment `W n` is
  `𝒢 (n + 1)`-measurable with `P(W n | 𝒢 n) = p n`; the propensity `p n` and the potential
  outcomes at the observed past, `a n = Y_t(w^obs, 1)` and `b n = Y_t(w^obs, 0)`, are
  `𝒢 n`-measurable. Outcomes may depend on the whole past (carryover) and propensities may adapt.
  Positivity is `ε ≤ p ≤ 1 − ε` (non-strict, so slightly more general than Assumption 2.1).
  `tauHat`, `sigmaHatSq` and `sigmaSq` are eqs. (4), (5) and (7).
- `Bounded m` (`Supermartingale.lean`): `|a| ≤ m p` and `|b| ≤ m(1 − p)` at every time and on
  every path, that is, both values of `τ̂` lie in `[−m, m]`. `bounded_of_paper` derives it from
  `|Y| ≤ M` at every time and `p_min ≤ p ≤ 1 − p_min`, with `m = M/p_min`. This replaces
  Assumption 2.2 (finding 4).
- The gamma mixture (`Gamma.lean`, `GammaMixture.lean`): Mathlib has `Γ` but neither the upper
  incomplete gamma function nor Kummer's `₁F₁`. The normalizer `Γ(δ) − Γ(δ, δ)` is kept as
  `γ(δ, δ) = ∫_0^δ e^{−v}v^{δ−1} dv` (`gammaLower`), and `V_t` as the mixture integral
  `VFun δ m (Σ τ̂) S_t t c = ∫_0^1 f(λ) exp(λ(Σ τ̂ − tc)/m + ψ(λ)S_t/m²) dλ`. `VFun_eq_kummer`
  proves Appendix D's integrand identity; the last step, Euler's integral
  `∫_0^1 e^{zu}(1 − u)^{b−2} du = ₁F₁(1; b; z)/(b − 1)`, is checked by hand and numerically.
- Witnesses (`Witness.lean`): i.i.d. fair coins on `ℕ → Bool` (`Measure.infinitePi`), the
  filtration of the first `n` coins, and `coinDesign a b` with `p ≡ 1/2` and deterministic
  outcomes. `coin_condExp` proves `P(W_n = 1 | 𝒢 n) = 1/2` from independence of the coordinates.
- The panel counterexample (`Panel.lean`) uses Causalean's `FiniteDesign` on `Bool` and
  `Bool × Bool`.
- Reused from the library: Ville's inequality (`Probability.Martingale.ville_prob`, from PaperLib's
  `Supermartingale.mul_measure_exists_ge_le`), the mixture supermartingale (PaperLib's
  `supermartingale_mixtureProcess`, via `Probability/Martingale/Mixture.lean`) and the normal-mixture closed form
  (`normal_mixture_closed_form`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Eqs. (1), (2) | coverage of an interval; validity of a sequence | definitions | none (the theorems state `P(∃ t, miss) ≤ α` directly) |
| Definition 2.1 | contemporaneous effect `τ_t` | definition | `SeqDesign.tau` |
| Eq. (3) | observed outcome | tautology as printed (nit) | `SeqDesign.Yobs` |
| Assumption 2.1 | `ε < p < 1 − ε` | as stated (non-strict) | `SeqDesign.p_ge`, `p_le` |
| Eqs. (4), (5), (7) | `τ̂`, `σ̂²`, `σ²` | definitions | `tauHat_eq_paper`, `sigmaHatSq_eq_paper`, `sigmaSq` |
| Theorem 2.1 | `E(τ̂ ∣ F) = τ`; `Var ≤ E(σ̂² ∣ F)` | true; Appendix B slip (finding 6), index slip (nit) | `condExp_tauHat`, `avg_condExp_tauHat`, `condExp_sigmaHatSq`, `condVar_tauHat`, `condVar_add_tau_sq`, `condVar_tauHat_le`; `appB_amgm_slip`, `amgm_correct` |
| Assumption 2.2 | `limsup \|Y\| ≤ M` | too weak for exact results (finding 4) | `Bounded`, `bounded_of_paper`; counterexamples below |
| Lemma 3.1 | Ville's inequality | library theorem | `ville_prob` |
| Eq. (13) | `exp(λA_t + B_tψ(λ))` supermartingale | true for `λ ∈ [0, 1)`; index slip (nit) | `fanProc_supermartingale`, `fan_inequality`, `fan_two_point` |
| Theorem 3.2 | gamma-mixture exact CS | printed limits fail (finding 1); needs the bound at every time (finding 4); corrected version proved | `measure_exists_VFun_ge_or_neg_le`, `measure_exists_VFun_ge_le`, `gammaMix_supermartingale`, `mixture_supermartingale`, `integral_gammaDensity`, `VFun_eq_kummer`, `VFun_antitone`; `mirrorDesign_upper_limit_fails`, `Vmir_counterexample`, `gammaMixture_limsup_counterexample` |
| Theorem C.1 | closed-form exact CS | true with the bound at every time (finding 4); nits | `measure_fanWidth_div_le_abs_mean_le`, `measure_fanWidth_le_abs_devSum_le`, `measure_fanWidth_le_devSum_le`; `fanWidth_limsup_counterexample` |
| Definition 4.1, eq. (6) | asymptotic CS | not formalized (remark 1) | none |
| Assumption 4.1 | `S̃_t → ∞` a.s. | not formalized (nit) | none |
| Theorem 4.1 | asymptotic CS | not formalized; Step 3 gap (finding 2); Step 1, eq. (14) and the Step 3 repair proved | `gauss_mixture_closed_form`, `gauss_boundary_iff`, `ae_tendsto_S_sub_Stilde_div`, `ae_isBigO_S_sub_Stilde` |
| Eq. (14) | mixture `< 1/α` iff inside the half-width | true | `gauss_boundary_iff` |
| Eqs. (15)–(17) | steps of Theorem 4.1's proof (Strassen) | not formalized | none |
| Example 4.1 | novelty-effect simulation | not formalized (remark) | none |
| Definition 4.2, Lemma 4.2 | ATE and its asymptotic CS | not formalized; reduction to Theorem 4.1 is right | none |
| Assumptions 4.2–4.4, eq. (8) | panel setting | not formalized (4.3: nit) | none |
| Theorem 4.3 | panel asymptotic CS by stacking | not formalized; stacking gap (finding 3) | `panel_coupled_var`, `panel_indep_var`, `panel_coupled_stacked_propensity`, `panel_coupled_mean` |
| Eqs. (9), (10), (12), Theorem 5.1 | proxy outcomes | reduction to shifted outcomes proved; asymptotics not formalized | `shift_tauHat`, `shift_sigmaHatSq`, `condVar_proxy_le`, `condExp_proxy`, `shift_tau` |
| Eq. (11) | nonlinear simulation model | not formalized | none |
| Assumptions 5.1, 5.2 | proxy variance conditions | not formalized | none |
| Theorem 5.2 | proxy panel CS | not formalized; inherits finding 3; rate drops `1/n` (nit) | none |
| Examples 5.1, A.1, C.1 | simulations | not formalized (nits, remark) | none |
| Appendix F | optimal `η` | derivative right; critical-point equation misprinted (finding 5) | `hasDerivAt_etaObj`, `etaObj_crit_iff`, `etaObj_deriv_at_printed`, `etaObj_printed_witness` |

Non-vacuity: `coinDesign` is a `SeqDesign` (`witness_coin_design`); `coinDesign_fanWidth_bound` shows that
`Y(1) ≡ 1`, `Y(0) ≡ 0`, `p ≡ 1/2` satisfies `Bounded 2` and the conclusion of Theorem C.1; and
`mirrorDesign_bounded` shows that the design of the mirror counterexample satisfies the
hypotheses of the corrected Theorem 3.2.

## Findings

### 1. Theorem 3.2's printed limits are not a valid confidence sequence (moderate)

Theorem 3.2 defines `L_t := inf{τ : V_t(τ) ≥ 2/α}` and
`U_t := 1 − inf{1 − τ : V_t(1 − τ) ≥ 2/α}`, where `V_t(τ)` is the gamma mixture evaluated with
`A_t = (Σ_j τ̂_j − tτ)/m`. Two things go wrong.

The inequality points the wrong way. `V_t` is antitone in the candidate (`VFun_antitone`): `A_t`
decreases in `τ`, and `V_t` integrates `exp(λA_t + …)` against a positive density. So
`{τ : V_t(τ) ≥ 2/α}` is the set of candidates rejected from below, a down-set. It is unbounded
below, so the printed `L_t` is `−∞` and the printed `U_t = 1 − L_t` is `+∞`: a vacuous interval.
Appendix D's root-finding sentence ("find all `{τ : V_t(τ) ≥ 1/α̃}`") has the same inversion. The
evident intent, `L'_t = inf{c : V_t(c) < 2/α}`, is a valid lower limit (`measure_exists_VFun_ge_le`:
`P(∃ t ≥ 1, V_t(τ̄_t) ≥ 2/α) ≤ α/2`, from the gamma-mixture supermartingale and Ville's
inequality).

The upper limit is not. The substitution `τ ↦ 1 − τ` is the mirror that Waudby-Smith and Ramdas
use for `[0, 1]`-valued observations, where `1 − X` is again `[0, 1]`-valued. Here it just
renames the variable: `{1 − τ : V_t(1 − τ) ≥ 2/α}` is the same set of numbers as
`{c : V_t(c) ≥ 2/α}`, so under the intended reading `U'_t = 1 − L'_t`, an upper limit computed from
the lower side's statistic. Counterexample (`mirrorDesign_upper_limit_fails`, `Vmir_counterexample`): take
`p ≡ 1/2`, `Y(1) ≡ 1` and `Y(0) ≡ −1` on every path. Then `τ̂_t = 2 = τ_t` whatever the coin,
`σ̂²_t = 4`, `M = 1`, `p_min = 1/2`, `m = 2`, and I take `δ = 1`. At `t = ⌈500/α⌉` and any
`α ∈ (0, 1)`, `V_t(c) ≥ 2/α` for every `c ≤ −1/2` while `V_t(2) ≤ 1 < 2/α`. Hence
`L'_t ≥ −1/2` and `U'_t ≤ 3/2 < 2 = τ̄_t` on every assignment path: the printed sequence misses
with probability one. The estimates are explicit: for `δ = 1` the density is
`e^{λ−1}/γ(1, 1) ≥ λ`, and on `[2/5, 1/2]` the exponent `t((9/4)λ + log(1 − λ))` is at least
`t/10`, so `V_t(−1/2) ≥ e^{t/10}/25`. The quadrature in the Python mirror shows the failure much
earlier: at `α = 0.05`, `L'_20 ≈ 0.237` and `U'_20 ≈ 0.763`; at `t = 100`, `U'_100 ≈ −0.249`
lies below `L'_100 ≈ 1.249`, so the printed interval is empty.

Repair (`measure_exists_VFun_ge_or_neg_le`): run the lower construction on the negated outcomes. `−τ̂` has the same
`σ̂² = τ̂²` and the same bound `m`, so `V⁻_t(c)`, the mixture with `−Σ τ̂` in place of `Σ τ̂`,
gives `U_t = −inf{c : V⁻_t(c) < 2/α}`, and
`P(∃ t ≥ 1 : V_t(τ̄_t) ≥ 2/α or V⁻_t(−τ̄_t) ≥ 2/α) ≤ α`. In the example `U_t = 4 − L'_t ≥ 2`.

The Lean proof of the corrected theorem has these parts: the Fan supermartingale
(`fanProc_supermartingale`), a general Fubini lemma for mixtures of bounded nonnegative
supermartingales (`mixture_supermartingale`), the normalization `∫_0^1 f = 1` by the substitutions
`u = 1 − λ`, `v = δu` (`integral_gammaDensity`), the mixture itself (`gammaMix_supermartingale`)
and its identification with `V_t(τ̄_t)` (`gammaMix_eq_VFun`). Severity: moderate rather than
major. The main conclusion, an exact design-based sequence from the gamma mixture, survives with
a one-line fix, and the error is visible in use (the printed interval is infinite, or empty once
`L'_t > 1/2`). Smaller slips in the same result: Appendix D allows `δ ≥ 0`, but `f` is undefined at
`δ = 0` (nit); `A_t` sums `τ̂_{t|t−1} − τ_t` over `j` (nit).

### 2. Theorem 4.1's Step 3 proves absolute, not relative, consistency (moderate)

Step 3 (Appendix E) replaces the true variance `σ̄²_t = S̃_t/t` by the estimate
`σ̃²_t = S_t/t`. The width uses `tσ̃²_t` where the coupling of Step 2 has `tσ̄²_t`, so Definition
4.1 needs `(S_t − S̃_t)/S̃_t → 0`, that is `σ̃²_t − σ̄²_t = o(σ̄²_t)`, which is how the step begins.
The proof then sets `U_t := σ̃²_t − σ̄²_t`, calls it a martingale difference sequence, and applies
Kronecker's lemma to `Σ U_i/i` to get `U_t → 0`. `U_t` is not a martingale difference (it is `1/t`
times the martingale `Σ_{j≤t}(σ̂²_j − σ²_j)`); the intended argument, with the increments
`d_j = σ̂²_j − σ²_j`, gives `σ̃²_t − σ̄²_t → 0`. That is absolute consistency. It implies the
relative version only if `σ̄²_t` stays away from zero, but Assumption 4.1 only asks `S̃_t → ∞`,
which allows `S̃_t` to grow like `√t` and `σ̄²_t → 0`.

Repair, verified in Lean (`RelativeConsistency.lean`, added for JRN-689). Under `Bounded m`
(both values of `τ̂` in `[−m, m]` at every time) and positivity `ε ≤ p ≤ 1 − ε`, almost surely,
if `S̃_t → ∞` then `(S_t − S̃_t)/S̃_t → 0` (`ae_tendsto_S_sub_Stilde_div`). The proof does not use
the strong law with the random normalizer `S̃_t` that I first sketched here (Chow 1965; Hall and
Heyde 1980, Theorem 2.18): PaperLib's Chow strong law
(`IsMartingaleDifference.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_rpow`) needs a
deterministic normalizer `b_n`, and `S̃_t` depends on the realized path, so its hypotheses do not
fit. Instead the increments `d_j = σ̂²_j − σ²_j`, martingale differences by Theorem 2.1, factor as
`d_j = σ_j e_j` with `σ_j = √σ²_j` predictable and `e_j = d_j/σ_j` a martingale difference
bounded by `√(2(m²/ε + m²))` (`sq_eNorm_le`: `(σ̂²)² ≤ (m²/ε)σ²` and `σ² ≤ m²`; where `σ_j = 0`
both potential outcomes vanish and `d_j = 0`). PaperLib's Lai–Wei growth estimate
(`IsMartingaleDifference.ae_isBigO_sum_inner_rpow`, `SublinearGrowthEstimate.lean`; hypotheses:
a probability space, a uniformly bounded martingale-difference sequence, a predictable multiplier
bounded at each stage) gives `S_t − S̃_t = Σ σ_j e_j = O((1 + S̃_t)^{3/4})` almost surely
(`ae_isBigO_S_sub_Stilde`, with `δ = 1/4`), which is `o(S̃_t)` on `{S̃_t → ∞}`. The rate is
stronger than the paper needs. The theorem survives. Two smaller points: Step 2 cites "strong
positivity in Assumption 2.2" for Assumption 2.1 (nit), and Strassen's approximation needs the
true conditional variance `Σ Var(u_j ∣ F_{j−1})` to diverge, which Assumption 4.1 does not give
(remark): in the design `Y(1) ≡ 1`, `Y(0) ≡ −1`, `p ≡ 1/2` the true variance is `0` while
`σ² = 4`. A case split covers it: if the true variance stays bounded, `Σ u_j` converges almost
surely and the width dominates. The boundary `g(V) = √((η²V + 1) log((η²V + 1)/α²))/η` is
increasing in `V`, so using the upper bound `σ²` only widens the sequence, as the paper says.

Lean covers Step 1: the Gaussian-mixture closed form
`∫ exp(λL − λ²V/2) dN(0, η²)(λ) = (1 + η²V)^{−1/2} exp(η²L²/(2(1 + η²V)))`
(`gauss_mixture_closed_form`, from the library's normal-mixture formula with variance `1/V`, one
observation and mean `L/V`) and eq. (14), the equivalence between `M_t < 1/α` and the printed
half-width (`gauss_boundary_iff`), and the repaired Step 3 (above). Strassen's strong
approximation is in neither Mathlib nor PaperLib (PaperLib's `MartingaleStrassen.lean` is the
unrelated 1965 coupling theorem, and its KMT coupling rests on an axiom and needs i.i.d. data), so
the theorem stays `notFormalized`, with the Step 3 repair as two more substitutes
(`thm_4_1_step_3_repair`, `thm_4_1_step_3_rate`). The verdict and the severity (moderate) are
unchanged: the theorem itself is still unproved and the gap in the printed proof is still there.

### 3. Theorem 4.3's stacking needs within-period independence (moderate)

Theorem 4.3's proof is omitted as "identical to that of Theorem 4.1 replacing time with
`t̃ = 1, …, nT` and stacking the panel data into one time series". Stacking treats
`Σ_i τ̂_{i,t}` as a sum of martingale differences whose conditional variances add up to at most
`Σ_i σ²_{i,t}`. That needs the assignments within a period to be conditionally independent given
the past. Assumption 4.3 conditions each unit's propensity on the past periods only, and
Assumption 4.4 bounds each unit's variance separately, so neither rules out one coin assigning
several units.

Counterexample (`Panel.lean`): one period, two units, `p = 1/2`, `Y_i(1) = Y_i(0) = 1`, so
`τ_i = 0`, `τ̂_i = ±2` and `σ²_i = 4`. If one fair coin assigns both units, every assumption holds,
`τ̂_1 + τ̂_2` is unbiased (`panel_coupled_mean`), and `Var(τ̂_1 + τ̂_2) = 16 > 8 = σ²_1 + σ²_2`
(`panel_coupled_var`); with independent coins it is `8` (`panel_indep_var`). In the stacked
filtration the second unit's propensity given the first unit's draw is `1`
(`panel_coupled_stacked_propensity`), so Assumption 2.1 fails for the stacked series and
Theorem 4.1 does not apply. Repeating the coupled period over time, `S_{•,t}` underestimates the
variance of `Σ_{i,j} τ̂_{i,j}` by a factor of `n`.

The asymptotic conclusion survives only through the weakness of Definition 4.1 (remark 1): the
stacked width is of order `√(nt log t)/(tn)` and the error, by the law of the iterated logarithm,
of order `√(n² t log log t)/(tn)`, so the width dominates eventually, but only once `log t` is
large compared with `n log log t`. For a panel of any size that is far beyond any experiment, so
the stated sequence is too narrow in practice. By hand, not in Lean. Theorem 5.2 inherits the gap;
its approximation rate also omits the `1/n` that Theorem 4.3's has (nit).

### 4. Assumption 2.2's `limsup` bound is too weak for the exact results (minor)

Assumption 2.2 asks `limsup_t |Y_t(w_{1:t})| ≤ M`, which says nothing about any finite stretch of
time. Theorems 3.2 and C.1 are non-asymptotic, and their proofs apply Fan's inequality to
`κ = τ̂_t/m`, which needs `τ̂_t ≥ −m` at every `t`.

Counterexamples (`Witness.lean`, `GammaCounterexamples.lean`): `p ≡ 1/2`, `M = 1`, so `m = 2`;
`Y_1(1) = 0`, `Y_1(0) = B` and every later outcome `0`, so the `limsup` is `0`. On `{W_1 = 1}`
(probability `1/2`), `τ̂_1 = 0`, `τ_1 = −B` and `S_1 = 0`. For Theorem C.1 the half-width at
`t = 1` is `6 log(2/α)`, below `B = 12/α`, so the sequence misses
(`fanWidth_limsup_counterexample`). For Theorem 3.2 with `δ = 1`,
`V_1(τ̄_1) = ∫ f(λ) e^{λB/2} dλ ≥ e^{B/4}/8 ≥ 2/α` at `B = 64/α`
(`gammaMixture_limsup_counterexample`). Both miss with probability `1/2 > α` for `α < 1/2`.

Repair: the bound at every time (`Bounded m`), which is what the proofs use; with it Theorem C.1
(`measure_fanWidth_div_le_abs_mean_le`) and the corrected Theorem 3.2 (`measure_exists_VFun_ge_or_neg_le`) are proved. Minor: the fix is a
one-word change and the proofs need no other change. Related remark: Theorem 3.2 defines
`p_min = min_{t,w} p_{t|t−1}(w)`, a realized minimum over the whole experiment, while the text
after it says `p_min` must be fixed before the experiment starts. The formalization takes `m` as a
constant with `|τ̂_t| ≤ m` on every path, which is the pre-specified reading. Assumption 4.3, the
panel analogue, also lacks the absolute value (`limsup Y_{i,t} ≤ M`; nit); for the asymptotic
results a `limsup` bound is enough.

### 5. Appendix F prints `e` for `e^{−1}` (minor)

With unit variances the squared width is proportional to `f(x) = ((tx + 1)/(t²x)) log((tx + 1)/α²)`,
`x = η²`. The printed derivative is right (`hasDerivAt_etaObj`). Setting it to zero gives
`log((tx + 1)/α²) = tx`, that is `(tx + 1)e^{−(tx+1)} = α²e^{−1}` (`etaObj_crit_iff`), so
`η* = √((−W_{−1}(−α²e^{−1}) − 1)/t*)`, as in Waudby-Smith et al. (2021). The paper prints
`−α² exp(1) = −(tx + 1)exp(−(tx + 1))` and `W_{−1}(−α² exp(1))`. At any solution of the printed
equation `f'(x) = −2/(t²x²) ≠ 0` (`etaObj_deriv_at_printed`), and such solutions exist
(`α = √(2e^{−3})`, `t = x = 1`: `etaObj_printed_witness`). At `α = 0.05` the right root is
`tx + 1 ≈ 9.21` and the printed one `≈ 6.93`, so the printed `η` is about `0.85` of the optimal
one (Python check). The printed existence condition "`−α² exp(1) ≥ −exp(1)`" is not the domain of
`W_{−1}` at the printed argument (that would need `α ≤ e^{−1}`); with `e^{−1}` on both sides it
is the right condition, `α ≤ 1`. The claim that the critical point is the unique minimizer
because both limits of `f` are infinite is incomplete, but true: `f'` has the sign of
`u − 1 − log u + 2 log α` with `u = tx + 1`, which increases on `u > 1` (remark; checked by hand
and on a grid). Validity does not depend on `η`.

### 6. Appendix B misapplies AM–GM (minor)

The exact conditional variance is `Y(1)²p₀/p₁ + Y(0)²p₁/p₀ + 2Y(1)Y(0)` (`condVar_tauHat`), with
`p₁ = p` and `p₀ = 1 − p`. Appendix B bounds the cross term by `a² + b² ≥ 2ab` with `a = p₀Y(1)`
and `b = p₁Y(0)`, which gives `2p₀Y(1)²/p₁ + 2p₁Y(0)²/p₀`, not the stated `σ²`. At `p₁ = 1/10`,
`Y = (1, 0)` this is `18`, while `σ² = 10` and the variance is `9` (`appB_amgm_slip`). With
`a = Y(1)`, `b = Y(0)` the same step gives `σ²` (`amgm_correct`), and exactly
`Var + τ² = σ²` (`condVar_add_tau_sq`). Theorem 2.1 holds as stated. Its first display also
averages `E(τ̂_t ∣ F_{t−1})` over `t` but leaves `τ_t` on the right; the average is the running
mean `τ̄_T` (`avg_condExp_tauHat`; nit).

### 7. Nits

- Eq. (3), `Y_t = 1(W_{1:t} = w^obs_{1:t}) Y_t(w^obs_{1:t})`, is a tautology since `w^obs` is the
  realized path; the intended statement is `Y_t = Σ_w 1(W_{1:t} = w) Y_t(w)`.
- Theorem C.1's proof says "Taking `α = α̃/2`" where it means `α̃ = α/2`, and its key display sums
  `τ̂_j − τ_t` over `j`.
- Assumption 4.1 writes `σ²_{t|t−1}` inside `Σ_j`, and its sufficient conditions
  (`S̃_t/t → σ*²`, or equal `σ²_t`) need `σ*² > 0` and a positive common value.
- Definition 4.2's text says Theorem 3.2 formalizes a growing population `N`; Lemma 4.2 does.
- Example 5.1: the caption of Figure 3 says the true effect "diminishes to zero", but `μ = 20`
  is fixed.
- Example C.1 states a constant effect of `0.10`, then a running mean of "roughly −0.1" and a
  "statistically significant negative treatment effect"; it also takes `M = 1` in "the same
  scenario as Example 4.1", whose outcomes are `N(25, 10²)`.
- Table 1's caption describes a last row (`n = 1`) that is not there and calls the
  "Type-1 Error" column a coverage proportion; Table 2's "Type-1 Error" column reports coverage
  (96% to 98%) and its caption cites Theorem 5.1, the single-series proxy result, for a two-unit
  panel (`n = 2`), where the panel results are Theorems 4.3 and 5.2.

### 8. Remarks

1. **Definition 4.1 is weak.** It asks only for some valid sequence whose width ratio to the
   stated one tends to `1` almost surely. With bounded outcomes, any width that eventually
   dominates the martingale iterated-logarithm envelope qualifies at every `α`: use a crude
   always-valid width (`2m`) before a deterministic time `T_α` chosen so that the stated width
   fails after `T_α` with probability at most `α`, and the stated width afterwards. This is why
   findings 2 and 3 leave the asymptotic claims true. By hand.
2. Examples 4.1 (i.i.d. `N(25, 10²)` outcomes) and 5.1 (Gaussian AR(1) outcomes), and Figure 4
   (Cauchy errors), use unbounded outcomes, so Assumption 2.2 fails in the simulations.
3. Example A.1's propensity `Ȳ_{1,n−1}/(Ȳ_{1,n−1} + Ȳ_{0,n−1})` with `N(1, 1)` and `N(2, 1)`
   rewards can leave `(0, 1)` when a sample mean is negative or the sum is near zero, so
   Assumption 2.1 can fail; the rewards are unbounded.
4. Fan, Grama and Liu's inequality `exp(λκ + κ²ψ(λ)) ≤ 1 + λκ` for `κ ≥ −1`, `λ ∈ [0, 1)`, with
   `ψ(λ) = λ + log(1 − λ)`, is proved in Lean (`fan_inequality`, by monotonicity of the gap). No
   cited inequality (Fan et al., Howard et al., Waudby-Smith et al.) enters as a hypothesis.

## Not formalized

- Theorem 4.1, Lemma 4.2 and Theorems 4.3, 5.1 and 5.2 as asymptotic statements: they need
  Strassen's strong approximation, which neither Mathlib nor PaperLib has. PaperLib now supplies
  the martingale strong laws and a one-sided martingale law of the iterated logarithm for bounded
  differences (`Martingale.ae_eventually_abs_sub_zero_le_of_abs_le`), so only the strong
  approximation is missing. The exact steps are proved (Step 1, eq. (14), the repaired Step 3,
  the proxy reduction, and the panel variance counterexample).
- Definition 4.1, Assumptions 4.1 to 4.4, 5.1 and 5.2, Definition 4.2 and eq. (8): the asymptotic
  and panel framework, which no formalized result uses.
- Kummer's function and Euler's integral for it, and the incomplete gamma function `Γ(δ, δ)`,
  which Mathlib lacks; the formalization keeps the integrals (see the setting).
- The simulations (Examples 4.1, 5.1, A.1 and C.1, Section 6 and the tables and figures).
