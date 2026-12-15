# Proof check: Johari, Koomen, Pekelis & Walsh, "Always Valid Inference: Continuous Monitoring of A/B Tests" (arXiv:1512.04922)

Lean: `ExperimentLib/Papers/JohariKoomenPekelisWalsh/` (namespace
`ExperimentLib.JohariKoomenPekelisWalsh`). Sorry-free; `#print axioms` on all 109 aliases in
`Paper.lean` shows only `propext`, `Classical.choice`, and `Quot.sound`. Built by the
`ExperimentLib.Papers.JohariKoomenPekelisWalsh.+` glob in `lakefile.toml`. `Paper.lean`
indexes the numbered results by the paper's numbering. Python mirror:
`tests/test_exact_johari_koomen_pekelis_walsh.py` (exact `Fraction` enumeration of Bernoulli mSPRT
path spaces, the step-up procedures, Example 1, and small FCR examples; floats and numerical
integration for the normal mixture and the asymptotic lemmas; 59 tests pass).

Source: arXiv v3 (16 July 2019, the latest), LaTeX source in
`~/data/experiment-lib/papers/1512.04922/src/`. `journal-or.tex` inputs the sections,
and Appendices A, B, and C are `journal_supp_optimality.tex`, `journal_supp_abtests.tex`, and
`journal_supp_multiple.tex`; line numbers below refer to these files. Licence: arXiv
non-exclusive distribution licence 1.0 (so `formalPapers := .ineligible`). The v3 source and the
arXiv listing name three authors (Johari, Pekelis, and Walsh), and the listing keeps the v1 title,
"Always Valid Inference: Bringing Sequential Analysis to A/B Testing". Koomen is an author of the
published version (Operations Research 70(3), 2022). Theorems, propositions, lemmas, and
definitions are each numbered through the whole paper: Theorems 1–6, Propositions 1–8, Lemmas
1–4, Definitions 1–5, and Example 1. Equations run (1)–(22); (20) reprints Lai & Siegmund (1979,
eq. 67), and (22) is the two-stream statistic of Appendix B.

## Summary

The always valid layer of the paper is correct, apart from the last sentence of Theorem 1(2).
Ville's inequality makes any nonnegative
supermartingale with mean at most one into a test of size `α` at threshold `1/α`. The mixture
likelihood ratio of eq. (7) is a nonnegative martingale with mean one for any exponential family
and any mixing distribution, so the mSPRT of eqs. (8)–(9) has size at most `α`, its p-value
`1/max(1, max_{k ≤ n} Λ_k)` is always valid, and inverting it gives always valid confidence
sequences (Proposition 1). For the normal mixture all of this holds in closed form, with power
one. Theorem 1(1), Propositions 7 and 8 (Bonferroni and BH-G at any stopping time), and Theorem 5
(with its events read at `T`) are proved as stated, and Theorems 4 and 6 are proved with the
readings below.

The errors are in the efficiency results of Section 5 and Appendices A and B, plus slips
elsewhere. I found one major error, five moderate ones, several minor ones, and some nits:

1. **Theorem 2 is false with Definition 3's infimum over `θ` (major).** For Bernoulli data the
   rule that also stops once rejection by `M` is impossible has the same power everywhere and
   about 0.43 times the run-length near the null. The proof bounds the ratio at one `θ₁`, which
   gives only "no uniform improvement".
2. **Proposition 5 inherits that gap (moderate).** It is proved by reduction to Theorem 2, so its
   infimum reading is unproved; for normal data the question is open.
3. **Proposition 4 is false when `M = c log(1/α)` (moderate).** The ratio of average run-lengths
   stays above a positive constant; the proof's `o(1)` steps need `M/log(1/α) → ∞`.
4. **Lemma 3 is false in its stated regime (moderate),** and also mislabels type II error as
   power, prints `Φ` for `1 − Φ`, and drops `φ(0)`.
5. **Lemma 2's proof gives an error of order `εM`, not `o(1)`; Theorem 3 needs `o(1)`
   (moderate).** Theorem 3's conjugate display also has the wrong sign (minor).
6. **The proofs of Theorems 4 and 6 claim that a maximum over `ρ` is attained at `ρ = 0` or
   `ρ = 1`. It is not, even for independent p-values (moderate).** Both theorems survive by a
   pointwise bound.
7. **Minor:** Theorem 6's conditions print `r` where the proof uses `r − 1`; Theorem 1(2)'s round
   trip fails at jumps; Example 1's FDR formula is wrong (the printed value exceeds one); in
   Proposition 6, `b` needs `4σ²`; Lemma 1's `λ` cannot be uniform in `ε`.
8. **Nits** in eq. (7), eq. (22), §7.1, Definition 4, and several proof displays.

Remarks: Definition 1 leaves `p_∞` undefined; Theorem 1(1) needs the nesting of Section 3 off one
null set; Theorem 5's proof needs the BH count nondecreasing in `n`; Lemma 4's proof makes a
false but unneeded boundedness claim; v3 does not print the normal-mixture closed form.

## Setting as formalized

- Always valid p-values are adapted `[0,1]`-valued processes on a filtered probability space, and
  Definition 1's bound is required on `{T < ∞}` at every stopping time (`IsAlwaysValidPValue`).
  It is equivalent to `P(∃ n, p_n ≤ s) ≤ s` (`isAlwaysValidPValue_iff`). A sequential test is a
  family `(T(α), δ(α))`, `α ∈ (0,1)`, nested at every sample point, with size at most `α`
  (`IsSequentialTest`). Stopping-time measurability is a separate hypothesis, and
  `seqPValue_anytime_ae` takes the nesting off one null set.
- Ville's inequality is derived from Mathlib's optional stopping theorem (now `Probability/Martingale/Ville.lean`, which uses PaperLib's `Supermartingale.mul_measure_exists_ge_le`). Mixtures
  of nonnegative mean-one martingales are martingales by Fubini, for any probability measure `H`
  on the parameters (`mixture_martingale`).
- Exponential families have densities `f₀(x) exp(θx − ψ(θ))` with respect to a reference measure,
  on any parameter set where they normalize; the data are iid under `θ₀` (`IsIIDExpFam`). Normal
  data are `IsIIDNormal`, and two streams are `IsTwoStreamNormal`.
- Multiple testing works with the vector of p-values at a stopping time. The step-up procedure
  takes thresholds `c_k` (`stepUpR`, `stepUpRej`), with `c_k = αk/m` for BH-I and
  `c_k = αk/(m H_m)` for BH-G, and the FDR is `E[FDP; T < ∞]`. Theorem 5's condition (14) and
  Theorem 6's conditions (16)–(17) are hypotheses. In Theorem 4 non-coverage is a set of pairs
  `(i, r)`, "the level-`(1 − αr/m)` interval of `i` misses", nested in `r`, with probability at
  most `αr/m`, and independent of the other experiments' p-values.
- Section 5 and Appendices A and B are formalized only in their exact steps: the information
  number, the change of measure behind Proposition 3, `ρ ≥ 1 − ν` for truncated tests, the
  minimization behind eq. (12), the conjugate first-order conditions of Theorem 3, and
  Proposition 2 from eq. (10) taken as hypotheses (`Efficiency.lean`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §3 | sequential test | definition | `IsSequentialTest` |
| Definition 1 | always valid p-value | correct (remark: `p_∞`) | `IsAlwaysValidPValue`, `isAlwaysValidPValue_iff`, `IsAnytimeValid.at_randomTime`, `IsAnytimeValid.iInf_le` |
| Theorem 1(1) | `inf {α : T(α) ≤ n, δ(α) = 1}` is always valid | correct (remark: nesting) | `seqPValue_isAlwaysValid`, `seqPValue_anytime`, `seqPValue_anytime_ae`; `Counterexamples.not_isAnytimeValid_of_ae_nesting` |
| Theorem 1(2) | `(T̃, δ̃)` is a sequential test; round trip | corrected (finding 9) | `pTest_isSequentialTest`, `Counterexamples.seqPValue_roundtrip_ne`, `pTest_seqPValue_le`, `le_pTest_seqPValue`, `pTest_mPValue` |
| Remark after Theorem 1 | monotone, minimal, one-to-one | correct (remark) | `seqPValue_anti`, `seqPValue_pTest_le`, `seqPValue_pTest` |
| Definition 2, Proposition 1 | always valid CIs by inversion | correct | `IsAlwaysValidCI`, `confSeq_isAlwaysValidCI`, `confSeq_coverage_stopping`, `confSeq_coverage_uniform`, `supermartingale_confSeq` |
| §5.2 | "standard martingale techniques" | correct (Ville) | `ville`, `ville_finite`, `ville_prob` |
| Eq. (7) | mixture likelihood ratio, a martingale | correct (nit) | `expFam_lr_prod`, `expFam_lr_prod_support`, `expFam_ratio_pow`, `expLR_martingale`, `expFam_mixture_martingale`, `mixture_martingale`, `prodProc_martingale` |
| Eqs. (8)–(9) | mSPRT has size `α`; its p-value | correct | `thresholdT`, `thresholdδ`, `threshold_isSequentialTest`, `expFam_msprt_typeI`, `mixture_typeI`, `seqPValue_threshold`, `expFam_pValue_isAlwaysValid`, `mPValue_isAlwaysValid` |
| §5.2 | power one | partial: normal mixture | `normalMixLR_power_one`, `normalMixLR_power_one_measure`, `exists_nat_normalMixLR_ge` |
| Eq. (10) | `T^H(α)/log(1/α) → I⁻¹` (cited) | partial: `I` only | `expFamInfo`, `expFamInfo_normal_mean`, `normal_kl` |
| §5.4 | normal mixture in closed form | correct (not printed in v3) | `normal_mixture_closed_form`, `normalMixLR_martingale`, `normalMixLR_typeI`, `normalPValue_isAlwaysValid`, `one_div_le_normalMixLR_iff`, `normal_confSeq_closedForm`, `normal_confSeq_alwaysValid` |
| §6.1 | two-stream normal p-values | correct | `twoSample_lr`, `IsTwoStreamNormal.diff`, `twoStream_typeI`, `twoStream_confSeq` |
| Eq. (22) | two-stream statistic | correct (nit) | `twoSample_lr_prod` |
| Proposition 2 | aggressive users | conditional on eq. (10) | `tendsto_runLength_power` |
| Proposition 3 | conservative users | partial: exact step | `withDensity_le_mul_add` |
| Definition 3, Theorem 2 | relative efficiency `→ 1` | false (finding 1) | not formalized; Python enumeration |
| Eq. (11), Theorem 3 | optimal mixing distribution | gap, sign (findings 5, 6) | `conjugate_firstOrder`, `conjugate_printed_sign` |
| Eq. (12) | `γ*²` for normal data | correct | `neg_inv_info_mul_log_pdf`, `mixObjective_min`, `mixture_ratio_eq` |
| Proposition 4 | `E ρ*/E ρ_f → 0` | false (finding 3) | `relRunLength_ge_typeII`, `withDensity_le_mul_add`; Python bounds |
| Proposition 5 | two-stream efficiency | gap (finding 2) | not formalized |
| Proposition 6 | two-stream `γ*²` | `b` needs `4σ²` (finding 11) | `twoStream_info` |
| Lemma 1 | exponential convergence | quantifiers (finding 12) | not formalized; Python |
| Lemma 2 | `Mρ` to `o(1)` | proof gives `O(εM)` (finding 5) | not formalized |
| Lemma 3 | average power asymptotics | false (finding 4) | not formalized; Python |
| Eq. (20) | Lai & Siegmund (1979, eq. 67) | cited | not formalized |
| §7.1 | FDR | correct (nit) | `fdp`, `stepUpFDR` |
| §7.2 | BH-I, BH-G | definitions | `stepUpR`, `stepUpRej`, `stepUp_card` |
| Theorem 4 | fixed-horizon FCR `≤ α(1 + j/m)` | conditional: proved with independence of the p-values, which the printed statement leaves out; false proof step (finding 7) | `fcr_fixed_horizon`, `fcp_le`, `stepUpRej_update_zero`, `stepUpRej_update_one`, `fcp` |
| Definition 4 | leave-one-out stopping times | corrected to the others-only count (nit) | `hitCountZero` |
| Theorem 5 | BH-I FDR at stopping times | partial: proved with the events read at `T`; the paper's stopping-time events agree only when the p-values are nonincreasing (remark) | `bhi_fdr_sequential'`, `bhi_fdr_sequential`, `bhi_fdr_of_cond`, `bhi_fdr_fixed_count`, `stepUpR_update_zero_iff` |
| Definition 5 | counts with `p^i ∈ {0, 1}` | definition | `selCountEvent` |
| Theorem 6 | sequential FCR | corrected to `r − 1`, the printed `r` is unchecked; false proof step (findings 7, 8) | `fcr_sequential`, `fcr_le_of_cond` |
| Proposition 7 | Bonferroni at any stopping time | correct | `bonferroni_fwer_le`, `bonferroni_fwer` |
| Proposition 8 | BH-G at any stopping time | correct (nits in proof) | `bhg_fdr`, `stepUp_fdr`, `stepUp_bucket_bound`, `hitBucket_sum_le` |
| Lemma 4 | the `H_m` bound | correct (remark) | `sum_sub_div_le_harmonic`, `sum_sub_div_eq_abel`, `sum_linear_sub_div_eq_harmonic` |
| Example 1 | BH-I does not commute | corrected (finding 10) | `printed_example_fdr_gt_one`, `lt_example_fdr_iff`, `example_fdr_cell_sum` |

Non-vacuity: `Counterexamples.rt_isSequentialTest` (the Theorem 1(2) coin test is a sequential
test that never gives up), `Counterexamples.ae_nested`, `exists_isIIDNormal`,
`exists_isTwoStreamNormal`, `exists_isIIDExpFam`, and `expFam_normal_norm` (the normal family is
normalized at every `θ`).

## Findings

### 1. Theorem 2 is false with Definition 3's infimum over `θ` (major)

Definition 3 (`journal_optimality_revised.tex` l.87–91) sets
`φ(M, α) = inf_{(T, δ)} inf_{θ ≠ θ₀} ρ(θ)/ρ(θ; α, M)` over feasible rules (`T ≤ M`, size `α`) with
at least the mSPRT's power at every `θ`. Theorem 2 (l.95–98) says `φ(M, α) → 1` for any mixing
distribution as `α → 0`, `M → ∞`, `M = O(log(1/α))`. So no such rule could be much faster at any
single `θ`. The introduction to Section 5 (l.10) states this reading ("lower on some non-null
effects"); Section 5.4 (l.171) states a weaker one ("no other test can offer a uniform
improvement at every `θ`").

Counterexample (hand proof, exact enumeration in the mirror). Take Bernoulli data with null `1/2`
and the uniform mixing distribution on the success probability, so
`Λ_n = 2^n s!(n − s)!/(n + 1)!` after `s` successes in `n` trials. Take threshold `1/α = 2^k` and
horizon `M = 4k`, that is `M = (4/log 2) log(1/α)`. The family meets Theorem 2's hypotheses. The
competitor runs the truncated mSPRT but also stops, without rejecting, once no continuation can
reach the threshold by `M` (curtailment). It makes the same decision on every path, so it is
feasible, has the same size, and has the same power at every `θ`. Rejection at `M` needs about
`p*M` successes (or failures), where `H(p*) = (3/4) log 2` for the binary entropy `H` in nats, so
`p* ≈ 0.7855`. Under success probability `p ∈ [1/2, p*)` a typical path loses the chance to reject
near `n = (1 − p*)M/(1 − p)`, while the truncated mSPRT runs to `M` with probability tending to
one. So the run-length ratio at `p` tends to `(1 − p*)/(1 − p)`, and `φ(M, α)` is at most about
`2(1 − p*) ≈ 0.43` in the limit. The mirror computes the ratio exactly: below `11/20` at
`p = 1/2, 11/20, 3/5` for `M = 16, 32, 64`, with identical power; in floats it is between 0.4
and 0.5 at `p = 0.55` for `M = 128, 256, 512`, and 0.446, 0.442, and 0.438 at the null for
`M = 256, 1024, 2048`.

The proof (`journal_supp_optimality.tex` l.5) says it suffices to find one `θ₁` at which no
feasible rule with at least the mSPRT's power is faster to first order. That shows the supremum
over `θ` of the ratio is at least `1 − o(1)`, the "no uniform improvement" reading, and the
counterexample is consistent with it. For normal data curtailment never triggers, since
rejection by `M` stays possible on every path, so this counterexample does not apply; I suspect,
from a large-deviation heuristic, that the infimum reading may hold for normal data, but I have
not shown it. Not formalized (asymptotic, on cited results); verified by hand and by enumeration.

### 2. Proposition 5 inherits Theorem 2's gap (moderate)

Appendix B (`journal_supp_abtests.tex` l.7–17) defines two-stream efficiency with the infimum over
`θ ≠ θ₀` and `μ`, and proves Proposition 5 by "The result follows by Theorem 2". Fixing `μ` is a
sound reduction to one-sample normal data with variance `2σ²`, but Theorem 2's proof gives only the
supremum reading, so the infimum reading of Proposition 5 is unproved. Finding 1 does not carry
over to normal data, so whether Proposition 5 holds is open. Not formalized.

### 3. Proposition 4 is false when `M = c log(1/α)` (moderate)

Proposition 4 (`journal_optimality_revised.tex` l.206–210) takes `G = N(0, τ²)`,
`H = N(0, γ*²)`, and the fixed-horizon sample size `n*` with the same average power, and claims
`E_G ρ*/E_G ρ_f → 0` when `M = O(log(1/α))`. Write `L = log(1/α)` and take unit variance and
`M = cL`. A truncated test that stops early only to reject runs to `M` whenever it does not
reject, so `ρ(θ) ≥ 1 − ν(θ)` (`relRunLength_ge_typeII`). By a change of measure
(`withDensity_le_mul_add` with `c = α^{−1/2}`), any size-`α` test on `M` observations has power at
most `√α + P_θ(log ℓ_M > L/2)`, which tends to `1{θ² > 1/c}`. So `E_G ρ* ≥ P_G(θ² ≤ 1/c) − o(1)`.
The two-sided `z`-test on `2M` observations already has at least that average power, so
`n* ≤ 2M` and `E_G ρ_f ≤ 2`. The ratio stays above `P_G(θ² ≤ 1/c)/2 > 0`. The mirror checks the
finite-`α` bounds (ratio above 0.15 for `c = 0.5, 1, 4` and `α` from `10⁻⁶` to `10⁻³⁰⁰`).

The proof (`journal_supp_optimality.tex` l.133–175) uses
`P_G(Ā) ∼ (2√2/τ)(L/M)^{1/2} = o(1)` and `E_G(1_A θ⁻²) L = o(M)`, both of which need
`M/L → ∞`: the aggressive regime of Proposition 2, where `ρ → 0` at every `θ` anyway. It also
needs `ρ_f` bounded below, where it writes `ρ_f = O(1)`, and Term 1's factor `4` (l.150) should be
`2`, as in eq. (12). I did not check whether the mSPRT still beats the fixed-horizon test by a
constant factor in this regime. Formalized: the two exact steps; the limit is not.

### 4. Lemma 3 is false in its stated regime (moderate)

Lemma 3 (`journal_supp_optimality.tex` l.77–108) gives, for `G = N(0, τ²)`,
`ν(M, α) ∼ C(α)(2√2/τ)(L/M)^{1/2}` for the mSPRT when `M = O(L)` and
`ν_f(n, α) ∼ C_f(α)(2√2/τ)(L/n)^{1/2}` for the fixed-horizon test when `n = Ω(L)`, with
`C_f(α) = ∫_0^1 Φ(√L (x − 1)) dx` and `C(α)` similar. Four slips, checked by hand and numerically:

- The quantities are average type II errors, not average powers: the proof writes
  `ν_f(θ) = Φ̄(|θ|√n − z)`, the type II error of the `z`-test.
- `Φ` should be `1 − Φ` in `C` and `C_f`; with `Φ` both tend to `0`.
- The proof's `φ(θ/τ) ∼ 1` should be `φ(θ/τ) → φ(0)`, so the constant lacks `φ(0) = (2π)^{−1/2}`
  (in the mirror the exact average is 0.41 times the printed form with `1 − Φ`).
- `S(θ, M, α)` has `L/M` where `M/L` is meant: the tail `P_θ(T > M)` must fall as `M` grows, and
  the normal approximation the paper uses for Theorem 2 (`journal_supp_optimality.tex` l.10, from
  Lai & Siegmund 1977) gives `(1/(2√2))(θ² M/L − 2)` for standard normal data.

Even repaired, the asymptotic is the small-`δ` expansion `2Φ(δ/τ) − 1 ≈ 2δφ(0)/τ` with
`δ = (2L/n)^{1/2}`, valid only when `n/L → ∞`. With `n = L` the average type II error of the
fixed-horizon test tends to `2Φ(√2) − 1 ≈ 0.843` (0.813, 0.831, 0.839, and 0.841 at
`α = 10⁻¹⁰, 10⁻³⁰, 10⁻¹⁰⁰, 10⁻³⁰⁰`), while the printed right side tends to `0` and the
corrected one is `2√2 φ(0) ≈ 1.13`, more than one. For the mSPRT with `M = cL`, eq. (10) gives
`P_θ(T^H(α) > M) → 1{θ² < 2/c}`, so the average type II error tends to `2Φ(√(2/c)/τ) − 1`, again
not the claimed form; and `M = O(L)` excludes `M/L → ∞`. The lemma is used only in Proposition
4's proof, which carries the same regime error. Not formalized.

### 5. Lemma 2's error is `O(εM)`, not `o(1)`; Theorem 3 needs `o(1)` (moderate)

Lemma 2 (`journal_supp_optimality.tex` l.43–75) claims
`Mρ(M, α) = E_G{1_A E_θ T^H(α)} + M P_G(Ā) + o(1)`. The proof fixes `ε`
and shows only `(1 − ε)M + o(1) ≤ E_θ T(M, α) ≤ M` on `Ā`, and loses `n₂ − M ≤ εM` on
`A \ B^ε`; it then says the result holds "on letting `ε → 0`". That gives an error `o(M)`, enough
for Proposition 4, not `o(1)`. Letting `ε` shrink with `α` does not help: with the normal-data
exponent of finding 12, the `o(1)` terms need `ε² log(1/α) → ∞`, while `εM → 0` needs
`ε = o(1/log(1/α))`. Also `O(α^{−λ/2} log α^{−1/2})` (l.65) should be `O(α^{λ/2} log(1/α))` (nit).

Theorem 3 (`journal_optimality_revised.tex` l.178–189) chooses `γ` to minimize the
`γ`-dependent part of `Mρ`, the term `−I(θ, θ₀)⁻¹ log h_γ(θ)` of eq. (20), which is `O(1)`. So it
needs Lemma 2 to `o(1)`. Read literally, "up to `o(1)` terms" in `E_G ρ_γ` makes the claim empty,
since `γ` changes `E_G ρ_γ` only by `O(1/M)` (the remark after the theorem says as much); the proof
(`journal_supp_optimality.tex` l.128) works with `Mρ`. I
suspect the true error in Lemma 2 is `O(1)`, from `θ` near the boundary of `A`, where `T^H(α)` and
`M` differ by `O(√M)` on a `G`-set of mass `O(M^{−1/2})`. Whether that error depends on `γ` I have
not checked, so Theorem 3's conclusion may or may not survive. Not formalized beyond finding 6.

### 6. Theorem 3's conjugate display has the wrong sign (minor, within Theorem 3)

For a conjugate family `h_γ(θ) = q(γ₁, γ₂) exp(γ₁θ − γ₂ψ(θ))` and weight `w = 1_A I⁻¹`, the
objective of eq. (11) is `−E[w] log q − γ₁ E[wθ] + γ₂ E[wψ]`. Its first-order conditions give
`(∂q/∂γ₁)/(∂q/∂γ₂) = −E[wθ]/E[wψ]`, the moment matching `E_h[θ] = E_w[θ]`, `E_h[ψ] = E_w[ψ]`. The
paper (`journal_optimality_revised.tex` l.186) prints the ratio without the minus sign. The two
agree only when `E[wθ] = 0`, as for
the paper's centered normal prior. `conjugate_firstOrder` proves the corrected relation and
`conjugate_printed_sign` shows the printed one then forces `∂q/∂γ₂ · E[wθ] = 0`; the mirror finds
the minimizer for an asymmetric weight and confirms the sign. Also, Theorem 3's proof
(`journal_supp_optimality.tex` l.128) writes `−2E[1_A I⁻¹ log h_γ]`, but eq. (20) gives
coefficient `−1`, since
`(1/2) log(H′(θ)²) = log h(θ)` (nit; the minimizer is the same). Eq. (12) itself is correct:
`P_G(A) = 2Φ(−b)` and `E_G[1_A θ⁻²] = (2/τ²)(φ(b)/b − Φ(−b))`, so the minimizer of
`a log γ² + p/γ²` is `τ²Φ(−b)/(φ(b)/b − Φ(−b))` (`mixture_ratio_eq`; the integrals by integration by
parts and numerically).

### 7. Theorems 4 and 6: the maximum over `ρ` is not attained at an endpoint (moderate)

In the proof of Theorem 4 (`journal_supp_multiple.tex` l.145–151), for `i ∈ J`, the paper bounds
`P(|J ∪ S^BH| = r | θ^i ∉ CI^i)` by `max_ρ P(|J ∪ S^BH| = r | p^i = ρ)` and says "it is easily
seen that this maximum must be attained at either `ρ = 0` or `ρ = 1`", then bounds it by the sum of
the two endpoint values. The claim about the maximum is false, even with independent p-values.
Mirror example: `m = 6`, `α = 1/2`, `J` has `i` and two others, `r = 5`, and the other five
p-values are independent with two-point laws. `P(|J ∪ S| = 5 | p^i = ρ)` is `309/1250` for
`ρ ≤ 4α/6` (including `ρ = 0`), `681/2500` for `4α/6 < ρ ≤ 5α/6`, and `513/2500` for larger `ρ`
(including `ρ = 1`).

The final bound still holds, more simply. The BH-I rejection set with `p^i = ρ` is the one with
`p^i = 0` if `i` is rejected and the one with `p^i = 1` if not (`stepUpRej_update_zero`,
`stepUpRej_update_one`), so `1{|J ∪ S| = r} ≤ 1{|J ∪ S₀| = r} + 1{|J ∪ S₁| = r}` pointwise, and
the conditional probabilities follow with no maximum over `ρ`. Theorem 6's proof (l.183–184)
repeats the step "as before". Lean proves both theorems through the pointwise bound (`fcp_le`,
`fcr_le_of_cond`). Theorem 4's proof also uses, without the statement saying so, that the
non-coverage events of experiment `i` are independent of the other experiments' p-values; the
statement says only "BH-I", which Section 7.2 introduces for independent data. The Lean statement
assumes it.

### 8. Theorem 6's conditions print `r` where the proof uses `r − 1` (minor)

Conditions (16)–(17) (`journal_multiple.tex` l.131–132) use
`(T_r)^{−i,J}_v ≤ T < (T_r^+)^{−i,J}_v`, "`r` experiments other than `i` are selected". The proof
(`journal_supp_multiple.tex` l.173–186) uses `(T_{r−1})^{−i,J}_v`, as does condition (14) of
Theorem 5. `fcr_sequential` states the conditions with `r − 1`. I did not check whether the
theorem holds with the printed conditions.

### 9. Theorem 1(2): the round trip fails at jumps (minor)

The last sentence of Theorem 1(2) (`journal_always_valid.tex` l.28) says that if `p` comes from
part (1) and `T = ∞` whenever `δ = 0`, then `(T̃(α), δ̃(α)) = (T(α), δ(α))`. Counterexample
(`Counterexamples.seqPValue_roundtrip_ne`): a fair coin, with `T(α) = 1` and `δ(α) = 1` on heads if
`α > 1/2`, and `T(α) = ∞`, `δ(α) = 0` otherwise. This is a sequential test that never gives up
(`rt_isSequentialTest`). Its p-value is `1/2` on heads at `n = 1`, so `T̃(1/2) = 1` on heads while
`T(1/2) = ∞`. Repair: `δ(α) = 1` gives `T̃(α) ≤ T(α)`, and `T(α′) ≤ T̃(α)` for `α < α′ < 1`
(`pTest_seqPValue_le`, `le_pTest_seqPValue`), so `T̃ = T` wherever `α ↦ T(α)` is right-continuous.
For the mSPRT the round trip is exact because its threshold is not strict (`pTest_mPValue`). The
remark after the theorem (l.42) then gives a one-to-one correspondence between monotone always
valid p-values and tests that never give up; it is onto the right-continuous tests only.

### 10. Example 1's FDR formula is wrong (minor)

Example 1 (`journal_supp_multiple.tex` l.88–90) claims that BH at its stopping time has FDR
`α + (α/16)(2 − 9α + 45α²) > α` for all `α ∈ (0,1)`. The printed value exceeds one at `α = 9/10`
(`printed_example_fdr_gt_one`). Exact enumeration (mirror, and by hand) gives `P(T = 1) = 3α/4` and
`FDR = 9α/8 − 3α²/16` (`example_fdr_cell_sum` adds the cells), which exceeds `α` only when
`α < 2/3` (`lt_example_fdr_iff`). The example still shows that BH-I does not commute with
always validity. Also "`p_{2,n} = 0` for `n ≥ 2`" should be `p_{4,n}` (the non-null), and
"`p_{1,1} ∼ U(0,1)`" should be `p_{i,1}`, independent for `i ≤ 3` (nits).

### 11. Proposition 6: `b` needs `4σ²` (minor)

Proposition 6 (`journal_supp_abtests.tex` l.20–25) prints `b = (2σ² log(1/α)/(Mτ²))^{1/2}`. The
pair differences have variance `2σ²`, so `I(θ, 0) = θ²/(4σ²)` (`twoStream_info`; the mirror checks
the KL divergence numerically) and `b = (4σ² log(1/α)/(Mτ²))^{1/2}` with `M` counting pairs. The
proof, "immediate from Theorem 3", also inherits finding 5. Not formalized beyond `I`.

### 12. Lemma 1's `λ` cannot be uniform in `ε` (minor)

Lemma 1 (`journal_supp_optimality.tex` l.30–34) gives, for fixed `H` and `θ ≠ θ₀`, one `λ > 0`
such that for every `ε ∈ (0,1)`, `P_θ(|T^H(α) − L/I| > εL/I) = O(α^λ)`. For `N(θ, 1)` data, null
`0`, and a normal mixture, the closed-form boundary gives
`P_θ(T^H(α) ≤ (1 − ε)L/I) ≥ P_θ(Λ_{n₁} ≥ 1/α) = α^{(1 − √(1 − ε))² + o(1)}`: the radius at
`n₁ ≈ (1 − ε)L/I` is about `θ/√(1 − ε)`, and the sample mean exceeds it with probability
`exp(−L(1 − √(1 − ε))²(1 + o(1)))`. So any `λ` fails once `(1 − √(1 − ε))² < λ`. The mirror,
with `ε = 1/10` and `λ = 1/100`, finds `log(P/α^λ)` equal to 5.2, 70, and 732 at
`log(1/α) = 10³, 10⁴, 10⁵`, and the exponent at `10⁵` within `10⁻⁴` of `(1 − √0.9)² ≈ 0.00263`.
Swapping the quantifiers repairs it; Lemma 2's proof fixes `ε` first and needs only `λ(ε)`.

### 13. Nits

- Eq. (7): the printed `(f_θ(S_n)/f_θ₀(S_n))^n` reads `0/0` when the sample mean is outside the
  support, as for Bernoulli data; the exponential form is meant (`expFam_lr_prod_support`).
- Eq. (22) (`journal_supp_abtests.tex` l.4–7): the test rejects when the statistic "ever exceeds
  `α`"; `α⁻¹` is meant. It also writes `f̃` for the normal density of the differences.
- §7.1 (`journal_multiple.tex` l.20): the FDR denominator `#{…} ∧ 1` should be `max(#{…}, 1)`.
- Definition 4 (`journal_multiple.tex` l.71) defines `(S^BH_n)^{−i}_0` as the BH-I rejections with
  `p^i_n = 0`, which include `i`. The proof of Theorem 5 (`journal_supp_multiple.tex` l.69–72) and
  the example after the theorem (`journal_multiple.tex` l.94–99, "1 if `r = x`") count only the
  other experiments, and so does `hitCountZero`.
- Proposition 8's proof (`journal_supp_multiple.tex` l.46–47) writes `T ≤ ∞` for `T < ∞`, and its
  display uses the BH-I thresholds `kα/m`; BH-G follows on replacing `α` by `α/H_m`, as in
  Benjamini & Yekutieli (2001).
- Theorem 5's proof (`journal_supp_multiple.tex` l.68) writes `M` for `m`.

## Remarks

- **Definition 1** allows `T = ∞` without defining `p_∞`. Lean requires the bound on `{T < ∞}` and
  shows it also holds for `p_∞ = inf_n p_n` (`IsAnytimeValid.iInf_le`).
- **Theorem 1(1)** relies on the nesting of Section 3, "`T(α)` is a.s. nonincreasing in `α`". With
  one null set for the whole family the theorem holds (`seqPValue_anytime_ae`, which needs only
  `δ` nested). With a separate null set for each pair `α ≤ β` it fails: on Lebesgue `[0,1]`, with
  `δ(α)(ω) = 1` iff `ω = 100α`, every test has size `0`, yet `P(p_1 ≤ 1/1000) ≥ 1/10`
  (`not_isAnytimeValid_of_ae_nesting`).
- **Theorem 5** is stated with the stopping-time events `(T_{r−1})^{−i}_0 ≤ T < (T^+_{r−1})^{−i}_0`.
  The proof's claim that the sets `{T_r ≤ T < T_r^+}` are disjoint and cover every value of `T`
  (`journal_supp_multiple.tex` l.62–64) needs the BH count nondecreasing in `n`, which holds for
  nonincreasing p-values such as
  those of Theorem 1(1). Lean states the theorem with the events at `T`, which agree with the
  paper's in that case, and once condition (14) is assumed the proof needs no independence.
- **Lemma 4**'s proof (`journal_supp_multiple.tex` l.32–35) says the functions in `𝓕` are bounded; `f(x) = (1 − x)^{−1/2}/2` is
  in `𝓕` and unbounded, but boundedness is not needed. The constraint `0 ≤ F_j ≤ kα/m` has `j` for
  `k`. The density assumption is also unnecessary: the discrete form (`sum_sub_div_le_harmonic`) covers any
  super-uniform distribution, atoms included.
- **§5.4**: v3 does not print the normal-mixture closed form
  `Λ_n = √(σ²/(σ² + nτ²)) exp(n²τ²(s_n − θ₀)²/(2σ²(σ² + nτ²)))` or the confidence-sequence radius
  `(2σ²(σ² + nτ²)/(n²τ²)) log(√((σ² + nτ²)/σ²)/α)`; both are proved in Lean.

## Not formalized

- Eqs. (1)–(2), the fixed-horizon definitions; Definitions 1 and 2 at a deterministic time cover
  them.
- Definition 3, Theorem 2, Theorem 3 as a limit, Lemmas 1–3, Propositions 2–6 as limits, eq. (10)
  as a limit, eq. (11), and eq. (20). They rest on cited limit theorems that the library does not
  have: Pollak & Siegmund (1975), Lai & Siegmund (1977, 1979), Lai & Wang (1994), and Hoeffding
  (1960). The exact steps are in `Efficiency.lean`. Findings 1–6, 11, and 12 about these results
  were checked by hand, and all but finding 2 also in the mirror.
- Power one for a general exponential family (Robbins & Siegmund 1974); only the normal mixture is
  proved.
- The binary-data normal approximation of §6.1 and the empirical Sections 5.6 and 6.2.
- The q-values of Appendix C.2; the mirror checks that thresholding them at `α` reproduces the
  Bonferroni, BH-I, and BH-G rejections.
