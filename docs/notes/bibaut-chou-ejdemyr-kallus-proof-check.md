# Proof check: Bibaut, Chou, Ejdemyr & Kallus, "Learning the Covariance of Treatment Effects Across Many Weak Experiments" (arXiv:2402.17637)

Lean: `ExperimentLib/Papers/BibautChouEjdemyrKallus/` (namespace
`ExperimentLib.BibautChouEjdemyrKallus`). Sorry-free; `#print axioms` on all 27 aliases in
`Paper.lean` shows only `propext`, `Classical.choice` and `Quot.sound`. Built by the
`ExperimentLib.Papers.BibautChouEjdemyrKallus.+` glob in `lakefile.toml`. The files import
only Mathlib (no `Core/`, no Causalean). Python mirror:
`tests/test_exact_bibaut_chou_ejdemyr_kallus.py` (exact `Fraction` enumeration of every outcome of
small designs; 29 tests pass). Linear: JRN-679.

Source: arXiv v2 (30 July 2024, the KDD '24 camera-ready), LaTeX in
`~/data/experiment-lib/papers/2402.17637/src/kdd-camera-ready.tex`. The arXiv licence
is the default non-exclusive distribution licence, but the document itself (and the ACM version,
DOI 10.1145/3637528.3672034) carries a CC BY 4.0 notice, so I set `formalPapers := .eligible`;
the lead should confirm. The paper numbers only Propositions 1–2 and Assumptions 1–2. Other claims
are unnumbered displays, labelled here by section: §2 setup, §3.1 no direct effects, §3.2 INSIDE
direct effects, §3.3 NPIV, §4.1 naive estimator, §4.2 jackknife, §4.3 LIMLK, §4.4 total
covariance (TC).

The brief asked for a "split-sample (cross-fold)" estimator. The paper has none; its §4.2
estimator is a leave-one-out (jackknife) product within each experiment. I formalized the paper's
jackknife, found it biased under the paper's design, and proved that a split-sample product is
the unbiased repair.

## Summary

The identification layer of §3.1 is correct, and the noise-subtraction idea of §4 is sound, but
three of the exact moment claims in §4 are wrong under the paper's own design, and two of the
identification claims need a stronger hypothesis than printed.

1. **The jackknifed second moment is biased under complete randomization (major).** The paper
   calls `E Λ̂₂(t) = τ(t)τ(t)ᵀ` "immediate". With exactly `n/2` units per arm,
   `E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`, where `μₜₐ` are the arm means. The
   bias is of order `1/n`, the same order as the naive estimator's noise bias, scales with the
   outcome level, and does not shrink as `K → ∞`. Proposition 2's `O(M/N)` bound and the
   consistency corollary for the jackknife fail with it. Proved exactly (`integral_lam2Hat`,
   `integral_jkHat`) and by counterexample (`jk_counterexample`).
2. **Proposition 1 is false as stated (moderate).** Its leading term uses uncentred moments
   `(∑ ππᵀ)⁻¹ ∑ ππᵀ E∇h`, but `θ₁` is built from centred covariances. A two-experiment example
   with `h(s) = s²/2` has `θ₁ = 2 + 3ε/2` and leading term `4/5` for every `ε`
   (`uncentred_lead_counterexample`). With the centred leading term and a conditioning assumption the
   remainder is `O(Mε)` (`abs_theta1_sub_centred_lead_le`).
3. **The printed INSIDE condition does not identify `β` (moderate).** `π_Yᵀ Π_S = 0`
   (uncentred orthogonality) leaves `θ₁ = β + Λ_SS⁻¹ Cov_K(Π_S, π_Y)`, which differs from `β`
   unless the direct effects or the first-stage effects average to zero
   (`inside_counterexample`, `theta1_eq_add`). The centred condition `Cov_K(Π_S, π_Y) = 0` is
   needed and suffices (`theta1_eq_iff`, `lam_inside`).
4. **The `k`-class identity does not reproduce TC (moderate).** It holds only if `Ω` is
   estimated by the within-experiment covariance of `D̃ = 2(2A − 1)D`, which estimates roughly
   `4Ω̄` plus a level term, not `Ω`. Checked exactly in Python.
5. **The naive bias and TC unbiasedness are off by `1 − 1/K` (minor).**
   `E Σ̂_K = Λ_K + (1 − 1/K)(4/n)Ω̄_K` (`integral_sigmaHat`), so `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω`, not
   `Λ_K` (`integral_tcHat`). Subtracting `(1 − 1/K)(4/n)Ω` is exactly unbiased
   (`integral_tcHat_fixed`). The conclusions survive: the gap is `O(1/N)`.
6. **The §3.1 error conditions are degenerate (minor), and three nits** (§2.1 arm sizes, the §3.2
   `Λ_SS` formula's dimensions, §4.3 wording).

Verified: findings 1, 2, 3 and 5 are proved in Lean and checked in Python; finding 4 is checked
in Python on exact rational data; finding 6 by hand.

## Setting as formalized

- **Moments** (`Moments.lean`). A `UnitModel` is a family of pairs `(Xᵤ, Yᵤ)` of square-integrable
  real random variables on any measure space, uncorrelated across distinct units
  (`UnitModel.ofIndep` derives this from pairwise independence). `X` is metric `g` and `Y` metric
  `h` of `D = [Y, S]`, so every matrix identity is proved entry by entry. The master identity
  `integral_lin_mul_lin` gives `E[(∑ aᵤXᵤ)(∑ bᵥYᵥ)]` for any weights; every moment below is a
  corollary of it or of `integral_offDiag'` (leave-one-out sums).
- **The design** (`Estimators.lean`). The paper's units are independent given the assignment
  (§2.1), so I condition on it: a unit is a cell label `(t, a, j) : Fin K × Bool × Fin m`, with
  `m = n/2` units per arm. A `CellModel` adds cell means `μX t a`, `μY t a` and within-cell
  covariances `Ωc t a = Ω_{t,a}[g, h]`, heteroskedastic in general. Because every result holds for
  every assignment with `m` per arm, it holds unconditionally under complete randomization.
- `tauHat` is `τ̂(t) = n⁻¹ ∑ D̃ᵢ` (treated mean minus control mean); `sigmaHat` is `Σ̂_K`,
  `tcHat` is `Λ̂ᵀᶜ_K`, `tauLoo` is `τ̂₋ᵢ(t)`, `lam2Hat` is `Λ̂₂(t)`, `jkHat` is `Λ̂ᴶᴷ_K`, and
  `cfHat` is the split-sample estimator. `CellModel.LamK` is `Λ_K[g, h]`.
- **Identification** (`Identification.lean`) is deterministic: `covK` is the divisor-`K`
  covariance over experiments, `lamSS`, `lamSY`, `lamYY` are the blocks of `Λ_K` built from the
  true ATE vectors, and `theta1` is `Λ_SS⁻¹ Λ_SY` with Mathlib's matrix inverse. The TLS parameter
  is handled through the kernel of `Λ_K` (`LamKernel`); see the §3.1 row below.
- **Proposition 1** (`NPIV.lean`) is for one secondary metric. The Taylor step enters as the
  hypothesis `|rₜ| ≤ M πₜ²/2`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| §2.2 | `Λ_K` | definition | `CellModel.LamK`, `covK`, `lamSS`, `lamSY`, `lamYY` |
| §2.3 | `θ₁ = Λ_SS⁻¹Λ_SY` | definition | `theta1` |
| §3.1 | `β = θ₁(Λ_K) = θ₂,Ψ(Λ_K)` with no direct effects | correct | `theta1_eq_of_linear`, `lam_kernel_iff`, `theta2_eq_of_linear`, `lam_kernel_witness` |
| §3.1 | error conditions `E[η \| S, U, A] = 0` | degenerate (finding 6, minor) | none |
| §3.1 | `h(S) = θᵢ(Λ_K)S` is a surrogate index | correct | `proxy_no_direct` |
| §3.2 | `Λ_K` block form and `θ₁ = β` under INSIDE `π_YᵀΠ_S = 0` | needs centred INSIDE (finding 3) | `inside_counterexample`, `inside_counterexample_value`, `theta1_eq_add`, `theta1_eq_iff`, `lam_inside` |
| §3.2 | `S`-mediated ATE equals the ATE on `θ₁ᵀS` | correct given `θ₁ = β` | `proxy_mediated` |
| Assumptions 1–2 | small effects, bounded Hessian | hypotheses | `hπ`, `hr` of `abs_theta1_sub_centred_lead_le` |
| Proposition 1 | `θ₁ = (∑ππᵀ)⁻¹∑ππᵀE∇h + O(Mε)` | false; repaired (finding 2) | `uncentred_lead_counterexample`, `abs_theta1_sub_centred_lead_le` |
| §4.1 | `E Σ̂_K = Λ_K + (4/n)Ω̄_K` | factor `1 − 1/K` missing (finding 5) | `integral_tauHat_mul`, `integral_sigmaHat` |
| §4.1 | naive `β̂` is 2SLS | not formalized | none |
| §4.2 | `E Λ̂₂(t) = τ(t)τ(t)ᵀ` | false under complete randomization (finding 1) | `integral_lam2Hat`, `jk_counterexample`; repair `integral_cfHat`, `integral_cfHat_cell` |
| Proposition 2 | `E Λ̂ᴶᴷ_K = Λ_K + O(M/N)` | false; exact formula, repaired under centring (finding 1) | `integral_jkHat`, `jk_counterexample`, `abs_integral_jkHat_sub_le` |
| §4.2 | `θᵢ(Λ̂ᴶᴷ_K)` consistent as `K → ∞` | fails with finding 1; LLN step not formalized | none |
| §4.3 | LIMLK = TLS on `Ω^{-1/2}`-transformed scatter | conclusion stands (finding 6, nit) | none |
| §4.4 | `E Λ̂ᵀᶜ_K = Λ_K` | off by `−(4/N)Ω` (finding 5) | `integral_tcHat`, `integral_tcHat_fixed` |
| §4.4 | `k`-class identity, `k = 1 + 4/n` | needs `Ω̂` from `D̃` (finding 4) | Python only |
| §5–6 | simulations, Netflix application | not formalized | none |

## Findings

### 1. The jackknifed second moment is biased under complete randomization (major)

§4.2 defines `D̃ = 2(2A − 1)D`, `τ̂₋ᵢ(t) = (n − 1)⁻¹ ∑_{j ≠ i} D̃ⱼ` and
`Λ̂₂(t) = n⁻¹ ∑ᵢ τ̂₋ᵢ(t) D̃ᵢᵀ = (n(n − 1))⁻¹ ∑_{i ≠ j} D̃ⱼD̃ᵢᵀ`, and says "it is immediate that the
Jackknifed second-order moment matrix is an unbiased estimate" of `τ(t)τ(t)ᵀ`. That holds when the
`D̃ᵢ` are independent with mean `τ(t)`, as under independent Bernoulli(1/2) assignment. The paper's
design (§2.1) has exactly `n` units per experiment and `n/2` per arm (the naive `τ̂` divides by
`n/2`), and §2.1 itself notes that this makes the observations dependent. Given the assignment,
`E D̃ⱼD̃ᵢᵀ = 4(2Aⱼ − 1)(2Aᵢ − 1) μ_{Aⱼ} μ_{Aᵢ}ᵀ` for `i ≠ j`, and summing over the `n(n − 1)` ordered
pairs, of which `n(n − 2)/2` are in the same arm, gives

`E Λ̂₂(t) = τ(t)τ(t)ᵀ − (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)`

(`integral_lin_mul_lin`'s off-diagonal form, `integral_lam2Hat`). Sign flips make same-arm pairs
contribute `+4μₐμₐᵀ` and cross-arm pairs `−4μ₁μ₀ᵀ`, and same-arm pairs are slightly rarer than
under independent assignment, so the level `μₜ₁ + μₜ₀` leaks in.

Consequences, all exact:

- `E Λ̂ᴶᴷ_K = Λ_K − (4/N)Ω̄_K − K⁻¹ ∑ₜ (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ/(n − 1)` (`integral_jkHat`). The
  middle term is the `O(M/N)` of Proposition 2; the last term is `O(‖μ‖²/n)`, is not controlled by
  the bound `M` on `Ω`, and does not shrink with `K`.
- Counterexample (`jk_counterexample`): constant outcomes `D ≡ c` have `Ω = 0` and `Λ_K = 0`, but
  `E Λ̂ᴶᴷ_K = −4c²/(n − 1)` for every `K ≥ 1` and every `n = 2m ≥ 2`. So Proposition 2 fails with
  `M = 0`, and `θᵢ(Λ̂ᴶᴷ_K)` is not consistent as `K → ∞` with `n` fixed.
- For metrics whose mean is comparable to their standard deviation, as with most engagement
  metrics, this bias is of the same size as the naive estimator's `(4/n)Ω̄` that the jackknife
  was meant to remove.

Repairs, both proved: (a) centre the outcomes within each experiment; then the bias is exactly
`−(4/N)Ω̄_K` and at most `4M/N` (`abs_integral_jkHat_sub_le`). Centring at the true experiment
mean is an oracle; centring at the sample mean reintroduces an `O(1/n)` term, which I did not
work out. (b) Use a split-sample product. If `τ̂⁽¹⁾(t)` and `τ̂⁽²⁾(t)` are differences in arm
means over two disjoint folds of experiment `t`, then `E τ̂⁽¹⁾_g τ̂⁽²⁾_h = τ_g τ_h` exactly, with
no level term, because the folds share no unit (`integral_lin_mul_lin_disjoint`). The estimator
`(1 − 1/K) K⁻¹ ∑ₜ τ̂⁽¹⁾(t)τ̂⁽²⁾(t)ᵀ − K⁻² ∑_{s ≠ t} τ̂(s)τ̂(t)ᵀ` is exactly unbiased for `Λ_K` under
heteroskedastic noise and uncentred outcomes (`integral_cfHat`; in the paper's design with folds
of `r` units per arm, `integral_cfHat_cell`). An arm-stratified leave-one-out (pairs within the
same arm, plus products of the two arm means) would also be unbiased; not formalized.

Python: the bias formula on `(K, m) ∈ {(1,1), (2,1), (1,2), (2,2)}` with skewed two-point
outcomes, the `Λ̂ᴶᴷ` expectation, the constant counterexample, unbiasedness under iid Bernoulli
assignment (`n = 3`), and split-sample unbiasedness.

Severity: major. The jackknife is one of the paper's three proposed estimators, and under the
paper's own design its central property (unbiasedness, and hence consistency in `K`) fails.

### 2. Proposition 1 is false as stated (moderate)

The proof writes `θ₁(Λ_K) = (∑ τ_Sτ_Sᵀ)⁻¹ ∑ π_S E[h(S(t,0) + π_S) − h(S(t,0))]`, replacing the
centred covariances in `Λ_K` with uncentred sums. These agree only if the effects average to zero
across experiments. Counterexample (`uncentred_lead_counterexample`): one secondary metric, `K = 2`,
`η = 0`, `S(t, 0) = μₜ` with `μ = (0, 1)`, `π = (ε, 2ε)`, `h(s) = s²/2` (`M = 1`). Then
`τ_Y(t) = πₜμₜ + πₜ²/2`, `θ₁ = Cov_K(π, τ_Y)/Var_K(π) = 2 + 3ε/2`, but the printed leading term is
`(ε²·0 + 4ε²·1)/(5ε²) = 4/5`. The gap is at least `6/5` for every `ε > 0`.

There is a second gap: even with centred moments the remainder is
`Λ_SS⁻¹ Cov_K(π, r)` with `|rₜ| ≤ Mπₜ²/2`, which is `O(Mε)` only if `Λ_SS ≳ ε²`, that is, if the
first-stage effects are not nearly collinear. The proof's last line skips this. Repair
(`abs_theta1_sub_centred_lead_le`, one secondary metric): if `Var_K(π) ≥ cε²` then
`|θ₁ − Cov_K(π, πg)/Var_K(π)| ≤ Mε/c` with `gₜ = E h'(S(t, 0))`. The vector case needs
`λ_min(Λ_SS) ≥ cε²`; not formalized. The proof also drops the factor `1/2` and one `π` from the
second-order term (a nit inside this finding).

Severity: moderate. The leading term changes, so the reader's interpretation of `θ₁` as an
"instrument-strength-weighted average gradient" is wrong unless the effects are centred, but the
estimators do not depend on it.

### 3. The printed INSIDE condition does not identify `β` (moderate)

§3.2 writes INSIDE as `π_Yᵀ Π_S = 0` and then gives `Λ_K` with zero off-diagonal blocks in the
direct-effect part, concluding `θ₁(Λ_K) = β`. The off-diagonal block is
`Cov_K(Π_S, π_Y) = K⁻¹ Π_Sᵀπ_Y − Π̄_S π̄_Y`, so uncentred orthogonality leaves `−Π̄_S π̄_Y`. In
general `θ₁(Λ_K) = β + Λ_SS⁻¹ Cov_K(Π_S, π_Y)` (`theta1_eq_add`), and `θ₁ = β` iff
`Cov_K(Π_S, π_Y) = 0` (`theta1_eq_iff`). Counterexample (`inside_counterexample`,
`inside_counterexample_value`): `K = 3`, `Π_S = (1, 2, 3)`, `π_Y = (2, −1, 0)`; then
`π_YᵀΠ_S = 0` but `Cov_K = −2/3`, `Var_K(Π_S) = 2/3`, and `θ₁ = β − 1`. Under centred INSIDE the
printed block form holds: `Λ_SY = Λ_SS β` and `Λ_YY = βᵀΛ_SSβ + Var_K(π_Y)` (`lam_inside`).

The Mendelian-randomization INSIDE assumption the paper cites is independence, whose sample
analogue is zero covariance, so the intent is clear; the printed formula is the error. The same
display writes `Λ_SS,K = Π_SᵀΠ_S/K − 1ᵀΠ_SΠ_Sᵀ1/K²`, whose second term is a scalar; it should be
`Π_Sᵀ11ᵀΠ_S/K²` (nit).

Severity: moderate. A reader who checks the printed orthogonality on data with nonzero mean effects
would conclude `θ₁ = β` when it is not.

### 4. The `k`-class identity does not reproduce TC (moderate)

§4.4 claims `θ₁(Λ̂ᵀᶜ_K) = S̃⁰ᵀ(I − (1 + 4/n)M_T)Ỹ⁰ / S̃⁰ᵀ(I − (1 + 4/n)M_T)S̃⁰` "using the
empirical within-experiment covariance for `Ω`", where `M_T` removes experiment means. Since
`D̃⁰ᵀP_TD̃⁰ = NΣ̂_K`, the right side is `θ₁` of `Σ̂_K − (4/n)W/N` with `W = D̃⁰ᵀM_TD̃⁰`, the
within-experiment scatter of `D̃ = 2(2A − 1)D`. Within experiment `t`, treated and control rows of
`D̃` have means `2D̄ₜ₁` and `−2D̄ₜ₀`, so `W/N` estimates `4Ω̄ + (μₜ₁ + μₜ₀)(μₜ₁ + μₜ₀)ᵀ` averaged
over experiments, not `Ω`. With `Ω̂` the within-cell covariance of `D` (divisor `N`), TC is
`N⁻¹ D̃⁰ᵀ(P_T − n⁻¹M_{T×A})D̃⁰`, with the projection on experiment-by-arm cells and coefficient
`1/n`. Checked exactly in Python on random rational data (`K = 3`, `m = 2`): the printed form and
TC differ, the corrected projection form equals TC, and adding a constant to every outcome changes
the printed `k`-class estimate but not TC. The definition `D̃⁰ = D(I − N⁻¹11ᵀ)D̃` is also garbled
(nit). Not formalized in Lean (projection matrices).

Severity: moderate. The claimed equivalence is a practical recipe; implementing it as printed
gives a level-dependent estimator that subtracts about four times the noise.

### 5. The naive bias and TC unbiasedness are off by `1 − 1/K` (minor)

`Cov(τ̂(t)) = (4/n)Ω̄_t` (`integral_tauHat_mul`), and the second term of `Σ̂_K` contributes
`−K⁻² ∑ₜ (4/n)Ω̄_t`, so `E Σ̂_K = Λ_K + (1 − 1/K)(4/n)Ω̄_K` (`integral_sigmaHat`), not
`Λ_K + (4/n)Ω̄_K`. `Λ_K` uses divisor `K` and the `τ(t)` are fixed, so no divisor change fixes
this. Under homoskedasticity, `E Λ̂ᵀᶜ_K = Λ_K − (4/N)Ω` with `N = Kn` (`integral_tcHat`), and
`Σ̂_K − (1 − 1/K)(4/n)Ω` is exactly unbiased (`integral_tcHat_fixed`). The §4.3 display
`E Ω^{-1/2}Σ̂_KΩ^{-1/2} = Ω^{-1/2}Λ_KΩ^{-1/2} + (4/n)I` has the same slip; the noise is still
isotropic, so the LIMLK argument is unaffected. Severity: minor; the gap is `O(1/N)` and every
consistency claim survives.

### 6. Smaller points

- **§3.1 error conditions (minor).** `E[η | S, U, A] = 0` forces `η = 0`: within an experiment,
  `η = S − μ_S(T) − π_S(T)A − γU` is a function of `(S, U, A)`. The condition on `ε` is fine,
  since `ε` is not a function of `(S, U, A)`. The intended condition for `η` is
  `E[η | U, A] = 0`. Verified by hand.
- **§2.1 arm sizes (nit).** "Two arms with `n` units" conflicts with `n/2` per arm in every
  estimator and `N = Kn`.
- **§4.3 wording (nit).** "We can recover the smallest eigenvector of `Λ_K` by applying `Ω^{-1/2}`"
  should say the smallest generalized eigenvector of `(Λ_K, Ω)`, which is what `θ₂,Ω` uses; the
  stated reason ("both have non-negative eigenvalues") does not imply the claim. The conclusion,
  consistency for `θ₂,Ω(Λ_K)`, is right.
- **Proposition 2's proof (remark).** The bias of the second term is exactly `−(4/N)Ω̄_K`
  (`integral_jkHat` with centred outcomes); the CLT detour is unnecessary, and as written it would
  need uniform integrability to pass from `Z_N ⇝ Z` to `E Z_NZ_Nᵀ → E ZZᵀ`.

## Not formalized

- Section 4.1's 2SLS equivalence and Section 4.3's LIMLK equivalence: they need matrix square
  roots and generalized eigenvectors, and no finding depends on them.
- Section 4.4's `k`-class identity: projection matrices; checked in Python (finding 4).
- Consistency statements (`K → ∞`): only exact expectations are formalized. The library's laws of
  large numbers are for identically distributed or dependency-graph sums; the experiments here are
  independent but not identically distributed, and the failure in finding 1 is already visible in
  the expectation.
- Proposition 1's Taylor step (the bound `|rₜ| ≤ Mπₜ²/2` is a hypothesis) and its vector case.
- The TLS parameter `θ₂,Ψ` for general `Λ_K` (generalized eigenproblems); the §3.1 claim is proved
  through the kernel of `Λ_K`, which is all it needs because `κ = 0` is attained and `κ ≥ 0`.
- Sections 5–6 (simulations and the Netflix application).
