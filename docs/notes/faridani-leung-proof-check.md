# Proof check: Faridani & Leung, "Designing Spatial Treatments" (arXiv:2609.08335)

Lean: `ExperimentLib/Papers/FaridaniLeung/` (namespace `ExperimentLib.FaridaniLeung`;
the index is `ExperimentLib.FaridaniLeung.Paper`). It has no `sorry`. `#print axioms` on
the 41 `Paper.lean` aliases shows only `propext`, `Classical.choice` and `Quot.sound`. The
`ExperimentLib.Papers.FaridaniLeung.+` glob in `lakefile.toml` builds it. Python mirror:
`tests/test_exact_faridani_leung.py` (exact `Fraction` enumeration of rankings and coins on small
point sets in one and two dimensions, the Rademacher and Paley–Zygmund facts and the witnesses).

Source: arXiv v1 (submitted 2026-09-08, the only version as of 2026-12-11), LaTeX source, arXiv
non-exclusive distribution licence 1.0, so the paper is ineligible for formal-papers. A copy and
`SOURCE.md` are in `~/data/experiment-lib/papers/2609.08335/`; the last few hundred
characters of the source (the end of Lemma B.6's proof and the bibliography) were truncated in
transfer. Assumptions 1–5, Theorems 1–4, Remarks 1–3 and Examples 1–2 have their own counters.
The appendix numbers by section: Definition A.1 and Lemma A.1 (§A), Lemmas B.1 (`ldt`), B.2
(`lNm`), B.3 (`lprod`), B.4 (`lovar`), B.5 (`lstein`) and B.6 (`lballprob`) and Definitions B.1
and B.2 (§B). The WIP files cited results by LaTeX label; `Paper.lean` uses these numbers.

## Summary

The design-based core of the paper is right. Conditional on the proto-sites, the Matérn II
thinning gives `ρᵢ = 1/Nᵢ`, the pair probabilities of eq. `Se2` are exact and at most `2/(NᵢNⱼ)`,
`θ̂*` is unbiased, eq. `s2e` is the exact variance, and the oracle variance estimator has mean
`Var(θ̂*) + B̃` exactly. Lean proves all of these, and the Rademacher and Paley–Zygmund core of
the minimax lower bound (Theorem 2).

I found no error that changes a headline rate, but four proofs have gaps that need new arguments:

- **Lemma B.3 (moderate).** True, but its proof for `|S| = 3, 4` is wrong. It bounds
  three-way ratios by products of pairwise ratios, and the three-way ratio is unbounded when the
  pairwise ones are at most 2. Lean proves the lemma for every `|S|` with the bound `|S|!`,
  deterministically, by a different argument (induction on the earliest-ranked point of the union
  of balls).
- **Lemma B.2 (moderate).** False when `supp(f)` has a boundary point where it is locally a
  cone of aperture at most 120° (an interval end in `d = 1`; a corner of the paper's own
  simulation square in `d = 2`). Only Lemma B.3 uses it, and B.3 holds anyway.
- **Lemma B.1 and eq. `Norder` (moderate).** `(hbc)`'s absolute `o(1)` accuracy is useless
  because the probabilities it approximates go to zero, and `maxᵢ N(i, c rₙ) = O(nβₙᵈ)` a.s. is
  false when `nβₙᵈ = o(log n)`, which Theorems 1 and 4 allow. The proofs that use the maximum
  appear to need only sums.
- **Theorem 3 (moderate).** The step "uniformly `Nᵢ = nω_dβₙᵈ f(X̃ᵢ)(1 + o(1))`" fails near the
  boundary and, for fixed `c`, everywhere. The limit is plausibly right, since only averages of
  `Nᵢ` enter, but the proof needs that argument.

Smaller problems: eq. `Zbias` has `r^{−γ}` where `(r − sup Δ)^{−γ}` is needed (Lean
counterexample for a finite analogue, extended to the paper's setting by argument; minor, the
rate survives). Theorem 2's Step 1 outcome satisfies Assumption 1 only
when `c ≥ 2^γ` (Lean counterexample; minor, rescaling fixes it). Eq. `Bconv` is missing a factor
`βₙ^{−d}`, and Theorem 4's proof drops a mean-zero cross term that needs an `o_p(1)` argument
(minor). Lemma B.6's two-ball version is false at a reentrant corner, though only the
one-ball case is used (minor). Assumption 2 as written fails in the paper's own simulation
(minor). The rest are typos.

The paper says the variance estimator is only asymptotically conservative, and that is right:
Lean gives a three-site configuration with `ℬₙ = −8/9` on which `E σ̃² < Var(θ̂*)` for every `p`.

Not formalized: the CLT of Theorem 1, the limits in Theorems 3 and 4, the minimax rate itself
(packing, Lemma A.1, Lemma B.6) and Lemmas B.1, B.2 and B.5. These are asymptotic statements
about random proto-sites in `ℝᵈ`, and the library has no Poisson or binomial point processes,
no Lebesgue-volume asymptotics for balls in a Lipschitz domain and no local-dependence
Wasserstein bound in Ross's form (3.9)–(3.12).

## Setting as formalized

- **Proto-sites and units.** Finitely many proto-sites `X : ι → E` in a metric space, fixed
  (the paper conditions on `𝒳ₙ` throughout its design-based steps). The radius `r = λβ` is a
  positive real. Units are a finite type with positions `ξ` and weights `η` (the paper's `η` is a
  random measure; here it is fixed, which is what the conditional statements need).
- **Design.** A uniformly random ranking of the proto-sites (Matérn marks; ties have probability
  zero), independent of i.i.d. Bernoulli(`p`) coins (`flDesign`). Site `i` is potential
  (`IsPotential`) when its mark is the lowest in `B(Xᵢ, r) ∩ 𝒳ₙ`, and treated when it is
  potential and its coin is heads.
- **Outcomes.** `Y : unit → Finset ι → ℝ`, the outcome of a unit given the set of treated
  sites; Assumption 1 is `Spillover`: two treatment sets that agree on the sites within `s` of a
  unit change its outcome by at most `c s^{−γ}`. Theorem 2 needs outcomes indexed by sets of
  points (`PtSpillover`).
- **Annulus weights.** `Δ` is a set of distances (the paper's interval); `annMean` averages the
  outcomes of units with `‖ξ − Xᵢ‖ ∈ Δ` with weights `η`, the paper's `μ(Xᵢ, S)`.
- **Variance estimator.** `σ̃²` (`sigmaOracle`) is the paper's `σ̂²` with the uncontaminated
  summands `Wᵢ` of `θ̂*` and centred at the oracle `τ̄ = E[θ̂* | 𝒳ₙ]` in place of `θ̂`, as in the
  paper's proof of Theorem 4; the kernel is `1{‖Xᵢ − Xⱼ‖ ≤ 2r}`.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 1 | spillovers decay like `c s^{−γ}` | As stated | `Spillover`, `PtSpillover` |
| §2.2 | potential sites are more than `r` apart | As stated ("at least `r`" in the text is `> r`) | `not_isPotential_pair` |
| §2.3 | `ρᵢ = 1/Nᵢ` | As stated | `Pr_isPotential` |
| §3.1 | `θ̂*` unbiased for `n⁻¹∑τ(Xᵢ)` | As stated; display typo `μ(Xᵢ, {∅})` | `E_thetaStar` |
| Eq. `Zbias` | `|θ̂ − θ̂*| ≤ c r^{−γ}·W` | **Corrected** to `(r − sup Δ)^{−γ}` (finding 5) | `zbias_counterexample`, `abs_thetaHat_sub_le`, `treated_agree` |
| Thm 1 | bias `O_p(r^{−γ})` and a CLT | Partial: bias with `E W = 2` exactly and an explicit Markov bound; CLT not formalized; its proof uses eq. `Norder` (finding 3) | `E_wBound`, `abs_bias_thetaHat_le`, `abs_bias_le_rpow`, `Pr_abs_thetaHat_sub_ge_le`; witness `witness_bias` |
| Remark 1 | the optimal `β` meets Ross's condition iff `γ > 2d` | As stated, for `λₙ = n^{1/d}` (the case the remark treats); Lean proves the exponent comparison | `four_fifths_lt_rate_exp_iff` |
| Eq. `optr` | bias and SD rates balance at `λ^{−d/(2+d/γ)}` | As stated | `optBeta_balance` |
| Remark 2 | `E|ℳ_r| ≤ nE[ρᵢ] = O(βₙ^{−d})` | Partial: `E[|ℳ_r| given 𝒳ₙ] = ∑ 1/Nᵢ` exactly; the order uses Lemma B.1 and is not formalized | `E_card_potential` |
| Thm 2 | minimax lower bound | Partial: Paley–Zygmund, `ES⁴ ≤ 3(ES²)²`, eq. `pz_bound` (`1/12`), the `1/24` tail and Step 3 proved; Step 1 needs `c ≥ 2^γ` (finding 6); packing not formalized | `paley_zygmund`, `E_radSum_four_le`, `Pr_radSum_sq_ge`, `Pr_radSum_ge_of_abs`, `exists_signs`, `stepY_spillover`, `stepY_not_spillover`; witness `ptSpillover_stepY_id` |
| Thm 3 | limit of `β^{−d}n Var(θ̂*)` | Partial: the exact `T₁ + T₂ + T₃` decomposition; limit not formalized (finding 4) | `var_sum_zStar` |
| Thm 4 | `σ̂²` asymptotically conservative | Partial: `E σ̃² = Var + B̃` and `B̃ = ℬₙ + n⁻²∑(τᵢ − τ̄)²` exactly; `ℬₙ < 0` possible; eq. `Bconv` scaling and a dropped cross term (finding 7) | `E_sigmaOracle`, `bTilde_eq`, `bPaper_neg`, `E_sigmaOracle_lt_var` |
| Eq. `Se2` | `NᵢNⱼP(i, j ∈ ℳ) = (Nᵢ + Nⱼ)/(Nᵢ + Nⱼ − mᵢⱼ) ≤ 2`; zero within `r`; independent beyond `2r` | As stated | `mul_Pr_isPotential_pair`, `mul_Pr_isPotential_pair_le_two`, `Pr_isPotential_pair_of_le`, `Pr_isPotential_pair_indep` |
| Lemma B.1 | local volumes, eq. `Norder` | Not formalized; **wrong as used** (finding 3) | — |
| Lemma B.2 | `Nᵢ/(Nᵢ − mᵢⱼ) = O(1)` a.s. | **False** at sharp boundary points (finding 2): the finite analogue fails in Lean; the a.s. statement is refuted by argument and checked numerically in Python | `lNm_ratio_unbounded` |
| Lemma B.3 | `∏Nₛ·P(S ⊆ ℳ) ≤ 24` for `|S| ≤ 4` | As stated, for every `|S|` with `|S|!`; proof wrong for `|S| = 3, 4` (finding 1) | `prod_mul_Pr_allPotential_le`, `prod_nCount_E_mInd_le`, `prod_mul_Pr_and_allPotential_le`, `lprod_ratio_unbounded` |
| Lemma B.4 | covariance of `Zᵢ*`, `Zⱼ*` | Exact covariances proved; the `O(n²βᵈ)` rate rests on `Norder` | `E_wStar_mul_sub`, `E_wStar_sq` |
| Eq. `s2e` | exact variance | As stated | `var_sum_zStar` |
| Lemma B.5 | local-dependence Wasserstein bound | Not formalized | — |
| Lemma B.6 | ball probabilities | Not formalized; two-ball form false (finding 8) | — |
| Lemma A.1, Def A.1 | packing numbers | Not formalized; typos (finding 10) | — |
| Assumptions 2–5, Examples 1–2, Remark 3, Defs B.1–B.2 | regularity and limits | Not formalized; Assumption 2 (finding 9) | — |

## Findings

1. **Lemma B.3's proof is wrong for `|S| = 3, 4`; the lemma is true (moderate).** For three
   sites the proof writes `P(i, j, k ∈ ℳ)` with the denominator
   `Nᵢ − mᵢⱼ − mᵢₖ` (after a union bound on the overlaps) and bounds `Nᵢ/(Nᵢ − mᵢⱼ − mᵢₖ)` by the
   pairwise ratios of Lemma B.2. The three-way ratio is not controlled by the pairwise ones: put
   `j` and `k` at distance `3r/2` on either side of `i` on a line with `K` proto-sites in each
   lens. Then `Nᵢ = 2K + 1`, `mᵢⱼ = mᵢₖ = K`, the pairwise ratios are below 2, and the three-way
   ratio is `2K + 1` (`lprod_ratio_unbounded`). In `d ≥ 2`, overlapping lenses can make
   `Nₛ − mₛₚ − mₛ_q ≤ 0`, so the denominator is not even positive. The four-site case also writes
   `ã_s^{−1}` for `(ã_s + 1)^{−1}`.

   The statement survives with a better argument. Let `U` be the union of the balls of `S`. Some
   site of `S` must hold the lowest mark in `U` for every site of `S` to be potential, and since
   the sites of `S` are more than `r` apart, that site's ball contains no other site of `S`.
   Conditioning on which site is lowest and swapping marks inside `U` gives
   `∏ₛNₛ·P(S ⊆ ℳ) ≤ |S|!` for every `S`, deterministically
   (`prod_mul_Pr_allPotential_le`, by induction through `prod_mul_Pr_and_allPotential_le`).
   `prod_nCount_E_mInd_le` is the paper's case `|S| ≤ 4` with the bound 24. Theorem 4 uses only this bound,
   so nothing downstream changes.

2. **Lemma B.2 is false at sharp boundary points (moderate).** The lemma claims
   `maxᵢ maxⱼ:‖Xᵢ−Xⱼ‖>rₙ Nᵢ/(Nᵢ − mᵢⱼ) = O(1)` a.s. Take `i` at a corner of `supp(f)` where the
   support is locally a cone of aperture `θ ≤ 120°` (the paper's simulation uses a square,
   `θ = 90°`) and `j` on the bisector at distance `r(1 + ε)`. Then `B(Xᵢ, r) ∩ supp(f)` is a
   sector, and when `θ ≤ 120°` `B(Xⱼ, r)` covers all of it except a sliver whose share of the
   sector vanishes as `ε → 0` (the far corners of the sector are within `r` of `Xⱼ` exactly when
   `θ ≤ 120°`). For the quarter disc (`θ = 90°`, `r = 1`) quadrature gives a volume ratio of
   about 18, 309 and 7,800 at `ε = 0.2, 0.05, 0.01`, growing like `0.78/ε²`
   (`test_lemma_b2_quarter_disc`). With `nβᵈ → ∞` proto-sites, the count ratio tracks the volume
   ratio, and there are sites this close to the corner and pairs at such small `ε` with high
   probability, so `Nᵢ/(Nᵢ − mᵢⱼ)` is unbounded. This is an argument, not a Lean proof. In
   `d = 1` an interval endpoint does the same, more simply: take `i` the leftmost proto-site and
   `j` the first proto-site beyond `Xᵢ + r`. Then `Nᵢ − mᵢⱼ` counts the proto-sites in
   `[Xᵢ, Xⱼ − r)`, a gap of order `1/n`, so it is `O_p(1)` while `Nᵢ ≍ nr`. A seeded sampling
   test with `n` up to 20,000 uniform points confirms it (`test_lemma_b2_sampling_d1`).
   `lNm_ratio_unbounded` proves the finite analogue on the unit grid `0, …, 2m + 1` with
   `r = m + 1/2`, where the end site and the site at `m + 1` give `Nᵢ/(Nᵢ − mᵢⱼ) = m + 1`. The proof's step `c_{x,x′} ≤ c_x` also fails
   (a half-plane boundary already breaks it). Only Lemma B.3 uses this lemma, and finding 1's
   argument needs nothing from it.

3. **Lemma B.1 and eq. `Norder` (moderate).** `(hbc)` approximates
   `P(Xᵢ ∈ B(x, βₙ))/βₙᵈ` within `o(1)` uniformly, but the quantity it is used for,
   `pᵢ = P(·)`, tends to zero, so the absolute bound says nothing about `pᵢ/(ω_dβₙᵈf)`; a relative
   bound is needed and holds in the interior (`f` continuous and bounded below). `(lebdt)` writes
   `Vol(B(x, 1) ∩ supp f)·f(x)`; at interior points it is `ω_d f(x)`, and at boundary points the
   intersection is with the rescaled support, not `supp f`. Eq. `Norder` claims
   `maxᵢ N(i, c rₙ) = O(nβₙᵈ)` a.s. With `nβₙᵈ = μₙ`, the maximum of `n` counts that are each
   binomial with mean of order `μₙ` is of order `log n/log(log n/μₙ)` when `μₙ = o(log n)`, which
   is much larger than `μₙ`. Theorems 1 and 4 allow such rates (for example `λ = n^{1/d}` and
   `nβᵈ = log log n` meets their conditions). Where the proofs use the maximum (Lemma B.4's rate
   and the bounds on `T₃` and on the variance of `σ̂²`), sums of `Nᵢ` would do, and
   `E∑ᵢNᵢᵏ = O(n(nβᵈ)ᵏ)` holds at every rate. I did not redo those proofs.

4. **Theorem 3's step `T₁` (moderate).** The proof replaces `Nᵢ` by `nω_dβₙᵈf(X̃ᵢ)(1 + o(1))`
   uniformly in `i`. This fails near the boundary (finding 3) and, with `c` fixed, everywhere:
   `Nᵢ` is a count with mean of order `nβᵈ`, so its relative error is of order `(nβᵈ)^{−1/2}`
   only when `nβᵈ → ∞`, and the maximum relative error is at least `√(3/c)` by a Chernoff bound
   when `nβᵈ = c log n`. The limit is plausibly right, because `T₁` is an average of `Nᵢ` times
   smooth functions, and a law of large numbers for `n⁻¹∑Nᵢ g(X̃ᵢ)` gives it. Lean proves the
   exact decomposition (`var_sum_zStar`).

5. **Eq. `Zbias` (minor).** The paper bounds the difference between an outcome under all treated
   sites and under site `i` alone by `c r^{−γ}`. The two treatment sets agree only on
   `B(x, r − Δᵢ)` (the nearest other potential site is more than `r` from `Xᵢ` and the unit is at
   distance `Δᵢ` from `Xᵢ`), so Assumption 1 gives `c(r − Δᵢ)^{−γ}` (`treated_agree`,
   `abs_thetaHat_sub_le`). `zbias_counterexample` has `c = γ = r = 1`, `Δ = 1/2`, sites at 0 and
   `11/10`, and a contamination of `5/3 > c r^{−γ} = 1`.

   That Lean counterexample is a finite analogue: two units, and outcomes defined only on sets of
   proto-sites. It extends to the paper's setting in `d = 1`. Let
   `η = δ_{1/2} + ε∑_{k∈ℤ} δ_{k/4}` with `ε = 1/10`, `Δ = [0, 1/2]`, `c = γ = r = 1`, and
   `Y_x(S) = −(5/3)·1{x = 1/2}·1{exactly one of 0, 11/10 ∈ S}` for every finite `S ⊂ ℝ`.
   Assumption 1 holds: `Y_x` is zero unless `x = 1/2`, and two sets on which `Y_{1/2}` differs
   must differ at `0` or `11/10`, at distances `1/2` and `3/5` from `1/2`. They can then agree on
   `B(1/2, s)` only for `s < 3/5`, where `5/3 < 1/s`. Assumption 2 holds: every window
   `[s − 1/2, s + 1/2]` has `η`-mass at least `4ε`, and the only nonzero outcome sits on the atom
   at `1/2` of mass `1 + ε`, so `∫_B |Y| dη ≤ 11/6 < 2` for every `B`. With proto-sites at `0` and
   `11/10` both potential (they are `1.1 > r` apart) and both treated,
   `|μ(0, 𝐒) − μ(0, {0})| = (1 + ε)(5/3)/(1 + 5ε) = 11/9 > 1 = c r^{−γ}`, while the corrected
   bound is `c(r − sup Δ)^{−γ} = 2`. Python checks this in exact arithmetic
   (`test_zbias_paper_setting`); I did not formalize it, since the Lean model has finitely many
   units and no Assumption 2. Since `sup Δ ≤ r/2` eventually, the
   rate `O_p(r^{−γ})` of Theorem 1 survives with the constant `2^{γ+1}c`
   (`abs_bias_le_rpow`, `Pr_abs_thetaHat_sub_ge_le`). The paper also argues that `W` concentrates;
   `E W = 2` exactly (`E_wBound`), so Markov's inequality suffices.

6. **Theorem 2, Step 1 needs `c ≥ 2^γ` (minor).** The proof's outcome is
   `a⁻¹D_{k(x)}(S)`, with `a = h^γ` and `D` an indicator of a treated point within `h` of
   `k(x)`, and `‖x − k(x)‖ ≤ h`. Two sets agreeing on `B(x, s)` give the same outcome when
   `s ≥ 2h`; for `s < 2h` the difference is `h^{−γ} ≤ 2^γ s^{−γ}`, so Assumption 1 holds with
   `c = 2^γ` (`stepY_spillover`) and fails for `c < 2^γ` (`stepY_not_spillover`, `γ = 1`). The
   theorem is stated for every `c > 0`. Scaling the outcome by `min(1, c/2^γ)` repairs it and
   changes only the constant. Lean also proves the Paley–Zygmund chain of Step 2 with the
   paper's constants (`1/12` in eq. `pz_bound`, then `1/24`) and Step 3.

7. **Eq. `Bconv` scaling and a dropped cross term in Theorem 4 (minor).** As displayed, `ℬₙ` converges to
   `Vol(B(0, 2))∫(τ_∞ − τ̄_∞)²f²`. With the paper's normalization `ℬₙ` is of order `βₙᵈ` and
   tends to zero; `βₙ^{−d}ℬₙ` has the displayed limit, which is what Theorem 4 compares with
   `βₙ^{−d}nσₙ²`. The last display of Step 4 in the proof also drops `β^{−d}` factors (nit).
   Separately, `ℬₙ` can be negative in finite samples: on three sites at `0, 3/2, 3` with
   `r = 1` and `τ = (1, −2, 1)`, `ℬₙ = −8/9` and `B̃ = −2/9`, so `E σ̃² = Var(θ̂*) − 2/9` for
   every `p` (`bPaper_neg`, `E_sigmaOracle_lt_var`). The paper only claims asymptotic
   conservativeness, which this does not contradict; I tag it as context for Theorem 4.

   Step 1 of the proof also drops a cross term. Writing `Wᵢ − τ̄ = Zᵢ* + (τᵢ − τ̄)` with
   `Zᵢ* = Wᵢ − τᵢ`, the double sum `n⁻²βₙ^{−d}∑ᵢⱼKᵢⱼ(Wᵢ − τ̄)(Wⱼ − τ̄)` splits into the `Z*Z*`
   term, the `ℬₙ`-type term, and `2n⁻²βₙ^{−d}∑ᵢ∑ⱼKᵢⱼZᵢ*(τⱼ − τ̄)`. The proof treats only the
   first two. The cross term has mean zero given `𝒳ₙ`. It is `n⁻²βₙ^{−d}∑ᵢaᵢZᵢ*` with
   `aᵢ = 2∑ⱼKᵢⱼ(τⱼ − τ̄) = O(nβₙᵈ)`. If `maxᵢ|aᵢ| = O(nβₙᵈ)`, the covariance bounds of Lemma B.4
   give it variance `O(βₙᵈ/n)`, so it is `o_p(1)`. The proof does not make this argument, and the
   bound on `maxᵢ|aᵢ|` is eq. `Norder` again (finding 3). Minor.

8. **Lemma B.6, two-ball form (minor).** The lemma bounds `P(X ∈ B(x, s) ∩ B(x′, s))` below by
   a multiple of `sᵈ` for `x, x′ ∈ supp f` at distance at most `s`. At a reentrant corner in
   `d = 2` (an L-shaped domain), two boundary points on either side of the notch have a lens that
   lies outside the support at every scale, so the probability is zero. Theorem 2 uses only
   `x = x′`, where the cone condition gives the bound.

9. **Assumption 2 (minor).** It asks for `∫_B |Yₓ(S)| dη(x) < M` for every bounded `B`,
   uniformly in `n`. In the paper's simulation, `η` is Poisson with intensity 1 on a growing
   region and outcomes have `N(0, 1)` noise, so the integral over a large ball grows with its
   volume. The proofs use sets of bounded diameter (balls of radius `r` or `2r`), and that version
   holds.

10. **Typos (nit).** The `θ̂*` display writes `μ(Xᵢ, {∅})` for `μ(Xᵢ, ∅)`. "Separated by at least
    `r`" is "more than `r`". "‖X̃ᵢ − X̃ⱼ‖ > 2rₙ" should be in `X`, not `X̃`. Lemma A.1 is stated
    for `λ⁻¹supp(f)` where `λ supp(f)` is meant, and its proof writes `o(tₙᵈ)` for `o(tₙ^{−d})`
    and `sₙ` for `tₙ`.

## Severities

| Result | Verdict | Severity | Why |
|---|---|---|---|
| Lemma B.3 | asStated | moderate | True, but the proof for `|S| = 3, 4` fails (finding 1). |
| Lemma B.2 | notFormalized | moderate | False at sharp boundary points (finding 2). |
| Lemma B.1 | notFormalized | moderate | `(hbc)` too weak; eq. `Norder` false for slow rates (finding 3). |
| Thm 1 | partialProof | moderate | CLT proof uses eq. `Norder` (finding 3); bias part proved. |
| Thm 3 | partialProof | moderate | Uniform `Nᵢ` approximation fails (finding 4). |
| Eq. `Zbias` | corrected | minor | `r^{−γ}` for `(r − sup Δ)^{−γ}` (finding 5). |
| Thm 2 | partialProof | minor | Step 1 needs `c ≥ 2^γ` (finding 6). |
| Thm 4 | partialProof | minor | Eq. `Bconv` missing `βₙ^{−d}`; Step 1 drops a mean-zero cross term (finding 7). |
| Lemma B.4 | partialProof | minor | The rate uses eq. `Norder`; the covariances are exact. |
| Lemma B.6 | notFormalized | minor | Two-ball form false; unused (finding 8). |
| Assumption 2 | notFormalized | minor | Fails as written in the paper's simulation (finding 9). |
| Lemma A.1, §3.1 | notFormalized, asStated | nit | Typos (finding 10). |

## Hypotheses added

- **Proto-sites fixed.** Every Lean result conditions on `𝒳ₙ`, as the paper's design-based steps
  do; the unit measure `η` is fixed too.
- **Theorem 1 (bias).** `sup Δ ≤ r/2` (the paper has `Δ` fixed and `r → ∞`), `0 < p < 1`,
  `0 < r`, `0 ≤ γ`, nonnegative unit masses and at least one site. The Lean result needs no
  bound on the outcomes (the paper invokes Assumption 2 for eq. `Zbias`), so it is stronger than
  the paper's step: Assumption 1 alone controls the contamination.
- **Theorem 2, Step 1.** `c ≥ 2^γ` and `‖x − k(x)‖ ≤ h`.
- **Lemma B.3.** Nothing: the bound holds for every finite configuration.

## Not formalized

- **The CLT (Theorem 1) and Lemma B.5.** Not formalized yet. Correction (2026-12-12): PaperLib
  does have Ross's local-dependence Wasserstein bound, Theorem 3.5
  (`PaperLib/Probability/SteinMethod/LocalDependence.lean`,
  `wassersteinEDist_one_localDependence_variance_le` and its `_l1` and `_of_bdd` variants), and
  the smoothing inequality from `W₁` to the Kolmogorov distance; the Kojevnikov, Marmer & Song
  formalization uses both. This note earlier said only Theorem 3.6 was available. Whether
  Theorem 3.5 gives the paper's (3.9)–(3.12) at the optimal rate is still to be checked.
- **Random proto-sites.** Lemmas B.1 and B.2, the limits in Theorems 3 and 4, eq. `Bconv`, and
  the almost-sure statements need binomial or Poisson point processes in `ℝᵈ`, volumes of balls
  intersected with a Lipschitz domain (Definitions B.1 and B.2) and uniform laws of large
  numbers. None of these is in Mathlib or the library.
- **The minimax rate.** Lemma A.1 (packing numbers) and Lemma B.6 are geometric-measure facts;
  the probabilistic core of Theorem 2 is proved, but assembling the rate needs them.
- **Assumptions 3–5, Examples 1–2, Remark 3.** Continuity and limit conditions on `f` and on the
  outcome means.

## Modules

| File | Contents |
|---|---|
| `Design.lean` | Rankings, `IsPotential`, `ρᵢ`, eq. `Se2`, the design, `θ̂*` and its mean, Remark 2 |
| `Bias.lean` | Assumption 1, `θ̂`, eq. `Zbias` corrected, `E W = 2`, Theorem 1's bias bound and rate |
| `Product.lean` | Lemma B.3 for every `|S|` |
| `Variance.lean` | Lemma B.4, eq. `s2e`, the oracle variance estimator, `B̃ = ℬₙ + …` |
| `Minimax.lean` | Paley–Zygmund, Rademacher sums, Theorem 2 Steps 1–3, eq. `optr`, Remark 1 |
| `Witness.lean` | counterexamples (eq. `Zbias`, `ℬₙ < 0`, Lemmas B.2 and B.3) and witnesses |
| `Paper.lean` | the index, by the paper's numbering |

The WIP files `FaridaniLeung.lean`, `FaridaniLeungVariance.lean` and `FaridaniLeungWitness.lean`
are split into these. Their statements were faithful except eq. `Zbias`, which the WIP had
already flagged with `zbias_counterexample`.

## Re-check of the triage

The triage note's claims hold: `ρᵢ = 1/Nᵢ`, eq. `Se2`, `θ̂*` unbiased and eq. `s2e` are exact;
the bias bound needs `r − sup Δ`; the Rademacher and Paley–Zygmund core is formalizable; and the
variance estimator is conservative only asymptotically (`ℬₙ` can be negative). Its listed gaps
are resolved as follows. Lemma B.3 for `|S| = 3, 4` is now proved (for every `|S|`). The
`(hbc)` gap is real and larger than noted (finding 3). Theorem 2's construction needs
`c ≥ 2^γ`, proved both ways.

## Verification

- `lake build ExperimentLib.Papers.FaridaniLeung.Paper` (6,149 jobs) succeeds. The only
  warnings in `FaridaniLeung/` are deprecations (`if_pos`, `if_true` and similar) and unused simp
  arguments in proofs carried over from the WIP.
- `#print axioms` on the 41 `Paper.lean` aliases: all `[propext, Classical.choice, Quot.sound]`
  (script and log: `~/data/experiment-lib/fl-axioms.lean`, `fl-axioms.log`).
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_faridani_leung.py`:
  300 passed.
