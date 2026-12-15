# Proof check: Su & Yan, "Scalable Network-Aware Experiment Design for Two-Sided Marketplaces" (arXiv:2606.08923)

LinkedIn's EgoCluster V3 and MultiEgoCluster. Linear: JRN-617. Lean:
`ExperimentLib/Papers/SuYan/` (namespace `SuYan`), sorry-free, standard axioms only.

The paper has one stated theorem (Appendix, per-iteration optimality of the alter assignment)
and two derivations presented as results: the residual-spillover bias correction (§6.3–6.4) and
the site-wide impact (SWI) reweighting (§6.5). The clustering algorithms (§4–5) are heuristics,
and I did not formalize them beyond the argmax step that the theorem is about.

Bottom line:

- The appendix theorem is true, and its proof is correct (`olr_argmax_le`).
- The §6.3 expectation identity `E[μ̂_naive] = τ n̄ (α_T − α_C)` is false as stated. The strong
  counterexample uses the paper's own setting: 0/1 weights, the argmax rule with no ties, and
  zero baseline (`expectation_identity_counterexample01`). There, `α_T − α_C = 0` and
  `(1 − OLR_T) − OLR_C = 0` in every realization, so the formula gives 0 under any reading of
  `α`, yet `E[μ̂_naive] = τ/2`. The identity also needs an unstated baseline-balance hypothesis.
- Conditional on an assignment, the identity and the §6.4 estimator need an independence or
  homogeneity condition: degree independent of treated fraction within each arm, and arms with
  equal mean degree. Without it they fail in single realizations, even with zero spillover.
- §6.4's `τ̂_corrected` estimates the per-alter `τ`, not an ego-level ATE. The ego-level
  full-treatment effect is `τ n̄` (`fullEffect`, `amean_fullEffect`), estimated by
  `μ̂_naive / (α̂_T − α̂_C)` (`fullEffect_estimator_exact`).
- The §6.5 reweighting identity is exact, and SWI recovers the population ATE when every
  stratum estimate equals its population CATE. As written, SWI uses uncorrected stratum
  contrasts, so it inherits the spillover attenuation.

## Setting (`Setting.lean`)

- Egos `E` (measured side) and alters `A` (treated side), with weights `w : E → A → ℝ`.
- An ego assignment `z`, an alter assignment `a` (from any clustering rule), and the surviving
  ego set `S`.
- The §6.2 model, `Yᵢ = Yᵢ(0) + τ nᵢᵀ`, is `outcome`. I use the weighted exposure
  `nT w a i = Σⱼ wᵢⱼ aⱼ`; 0/1 weights give the paper's alter counts.
- `olr`, `olrT` and `olrC` are the §4.5 overall loss rate (total loss weight over total weight),
  restricted to an arm.
- `alphaT` and `alphaC` are the paper's §6.3 `α`: the unweighted mean of `nᵢᵀ/nᵢ` over an arm.
- `nbar` is the pooled `n̄`, and `paperCorrected` is the §6.4 estimator.
- `contrast` is the exact exposure contrast `mean_T nᵀ − mean_C nᵀ`, and
  `correctedArm = naive / contrast`.
- A mean over an empty arm is 0 (`amean`). The expectation theorems do not need nonempty arms,
  but the randomized witness uses complete randomization, which never leaves an arm empty.

The paper's notation has a weights-versus-counts mismatch. The model counts alters (`nᵢᵀ`), but
OLR is computed from interaction weights (impressions). `1 − OLR_T` estimates the treated
fraction of *weight*. So the correction is coherent only if the outcome model is linear in
treated weight, or if all weights are 0/1. The theorems hold for any weights. The main
counterexamples and witnesses use 0/1 weights, so they also apply to the count model.

## Claim 1 (§6.3): `E[μ̂_naive] = τ n̄ (α_T − α_C)`

**Verdict: false as stated; it holds under extra conditions.**

The exact identity, for any single assignment, is `naive_decomp`:

    μ̂_naive = (Ȳ_T(0) − Ȳ_C(0)) + τ (mean_T nᵀ − mean_C nᵀ).

The exact denominator is `contrast_eq_olr`:
`mean_T nᵀ − mean_C nᵀ = n̄_T (1 − OLR_T) − n̄_C OLR_C`, with arm-specific mean degrees.
`one_sub_olrT` and `olrC_eq` show that `1 − OLR_T` and `OLR_C` are weight-aggregated treated
fractions (`Σ_T nᵀ / Σ_T n`), not the paper's unweighted `α`.

**The strong counterexample, in expectation, 0/1 weights.**

- `expectation_identity_counterexample01` (Ex7): three egos, the paired design on two
  complementary assignments, the argmax rule with no ties (`Ex7.a_eq_argmax`), zero baseline.
  - `α_T − α_C = 0` and `(1 − OLR_T) − OLR_C = 0` in both realizations, so the paper's formula
    gives 0 whether `α` is a per-realization mean or a pooled expectation.
  - Yet `E[μ̂_naive] = τ/2`.
- `cr_expectation_counterexample01` (Ex8): four egos under balanced complete randomization (six
  equally likely assignments, arms never empty), the argmax rule with no ties, zero baseline.
  - `E[μ̂_naive] = 3τ/4`.
  - The formula gives `τ n̄ E[α_T − α_C] = 5τ/8` with the paper's `α`, and
    `τ n̄ E[(1 − OLR_T) − OLR_C] = 5τ/6` with the OLR estimates.
  - The gaps are constant across realizations (1/2 and 2/3), so no reading of the expectation
    rescues the formula.
- `expectation_identity_counterexample` (Ex3) and `paperCorrected_expectation_counterexample`
  (Ex5) are two-ego versions. They need weight 2 on the shared alter, because with two egos a
  shared 0/1 alter always ties under the argmax rule. So they refute only the weighted reading
  of §6.2. Ex5 gives `E[μ̂_naive] = 2τ` against a predicted `3τ/2`.

**Conditional on the assignment, the identity needs an independence or homogeneity
condition.** These are single realizations. They show what the condition must exclude; they do
not refute a statement about expectations by themselves.

- `alpha_identity_counterexample` (Ex2): both arms have mean degree `n̄ = 2`, but degree and
  treated fraction are correlated within the treatment arm. Then `μ̂_naive = 1/2` while
  `τ n̄ (α_T − α_C) = 1`. The identity holds when degree is independent of the treated fraction
  within each arm and the arms have equal mean degree, or when `α` is weight-aggregated, as the
  OLR estimates are.
- `paperCorrected_counterexample` (Ex1): one treated ego with 1 alter, one control ego with 3,
  no shared alters, so `OLR_T = OLR_C = 0`. The paper's estimator returns `τ/2`, because the
  realized arm mean degree (1) differs from the pooled `n̄ = 2`. This is a finite-sample, or
  filter-induced, degree imbalance. Randomization balances degrees only in expectation, and V3's
  filter removes egos by loss, which correlates with degree.

**Missing hypothesis: baseline balance after filtering.** `E[Ȳ_T(0) − Ȳ_C(0)] = 0` is assumed
silently. V3's analysis set depends on the assignment.

- `E_baseline_eq_zero_inv`: the condition holds if some involution `σ` of the assignment space
  preserves the design, swaps the arms (`z (σ ω) = compl (z ω)`) and fixes the filter
  (`S (σ ω) = S ω`). Bernoulli(1/2) and balanced complete randomization have such a `σ`.
  `E_baseline_eq_zero` is the case `σ = compl` on `E → Bool`.
- `filter_selection_bias` (Ex6) shows the hypothesis is necessary. With no interference
  (`w = 0`), a filter that drops one ego only when it is in control gives `E[μ̂_naive] = 1/4`.
  This does not show that the paper's filter violates the hypothesis.
- Open: whether V3's filter satisfies `S (σ ω) = S ω`. `lossW_compl` proves that loss weights
  are unchanged when both ego and alter labels are swapped, but it needs
  `a (compl z) = compl (a z)`. The argmax rule breaks ties toward treatment, so that fails at
  ties. `lossW_compl` also says nothing about V3's iterated removal or the per-cell top-`s%`
  rule. A proof would need a formal model of the ranking and tie-breaking.

**The correct expectation statement** is `E_naive_symm_inv` (and `E_naive_symm`): under those
hypotheses and any alter rule, `E[μ̂_naive] = τ E[mean_T nᵀ − mean_C nᵀ]`, so
`E[μ̂_naive] / E[contrast] = τ` (`ratio_of_means_eq_tau_inv`). For any design,
`E_naive_decomp` gives `E[μ̂_naive] = E[baseline] + τ E[contrast]`.

The side claim "`α_T − α_C < 1`, so the naive estimator is attenuated" is right in the weighted
form. `gap_le_one` proves `(1 − OLR_T) − OLR_C ≤ 1` for nonnegative weights. Under the argmax
rule, `olrC_le_one_sub_olrT` proves the gap is nonnegative (a new lemma, not in the paper). The
gap can be exactly 0 with a nonzero naive effect (Ex7), so the correction can divide by zero.

## Claim 2 (§6.4): `τ̂_corrected = μ̂_naive / (n̄ (α̂_T − α̂_C))`

**Verdict: exact under unstated conditions, and in per-alter units.**

- `paperCorrected_exact`: the estimator returns `τ` exactly when all of the following hold:
  - both arms have mean degree `n̄`;
  - both arms have nonzero total weight;
  - the contrast is nonzero;
  - the baseline difference is zero.
- `paperCorrected_eq_correctedArm`: under equal arm mean degrees, it equals the arm-specific
  estimator `μ̂_naive / (n̄_T (1 − OLR_T) − n̄_C OLR_C)`.
- `correctedArm_eq`: in general `correctedArm = τ + baseline / contrast`, and
  `correctedArm_exact` gives `τ` when the baseline difference is zero.
- Ex1 shows what fails when the degree condition does not hold.

**Paper error: units.** `τ` is the effect *per treated alter* (§6.1). The estimator therefore
returns a per-alter slope, but the paper presents the corrected result as the ATE.

- Under the paper's model, the ego-level effect of treating every alter is `τ nᵢ`
  (`fullEffect`), with mean `τ n̄` (`amean_fullEffect`).
- `fullEffect_estimator_exact`: under the same hypotheses, `μ̂_naive / (α̂_T − α̂_C)` (without
  `n̄`) returns that mean full-treatment effect.
- SWI (§6.5) is ego-level, so `τ̂_corrected` cannot be plugged in as a stratum CATE (Claim 4).

**Caveats (not paper errors; the paper does not claim finite-sample unbiasedness).** Both
estimators are ratios with a random denominator.

- `correctedArm_ratio_bias` (Ex4): no spillover, `E[baseline] = 0` by symmetry, yet
  `E[correctedArm] = τ + 1/4`.
- Ex5's last component: the paper's estimator has mean `4τ/3`.
- The ratio of means is exact (`ratio_of_means_eq_tau_inv`).

The worked "interpretation" example (factor `1/0.6 ≈ 1.67`) is correct arithmetic.

## Claim 3 (Appendix theorem): per-iteration optimality of the alter assignment

**Verdict: true; the proof is correct.**

- `totalLoss_eq`: total loss weight is `Σⱼ (aⱼ ? W_C(j) : W_T(j))`.
- `totalLoss_argmax_le`: the argmax rule minimizes it over all alter-to-variant maps.
- `olr_argmax_le`: so it minimizes the overall loss rate, whose denominator `Σ_S nᵢ` does not
  depend on the alter assignment.

Caveats:

- The optimality is over alter-to-variant maps for a fixed surviving set and fixed ego
  assignment. It says nothing about the greedy ego-removal sequence.
- Minimizing OLR does not minimize the bias of the §6.4 estimator, which also depends on the
  arms' mean degrees.
- Ties go to treatment. This is harmless for optimality but breaks exact swap-equivariance.
- Assigning `j` to the highest-weight ego within its variant does not affect variant-level loss.

## Claim 4 (§6.5): SWI by CEM reweighting generalizes to the population

**Verdict: the identity is exact; the estimator as written mixes units and is uncorrected.**

- `sum_popWeight` and `popATE_eq_sum`: the weights sum to 1, and the population ATE is exactly
  `Σ_s w_s τ_s` (law of total expectation).
- `swi_sub_popATE`: `SWI − τ_pop = Σ_s w_s (τ̂_s − τ_s)`.
- `swi_eq_popATE`: SWI equals the population ATE under the hypothesis that every
  positive-weight stratum's estimate equals its population CATE. This is the law of total
  expectation. One interpretation of the paper's §10.1 assumption ("stratification features
  capture the relevant heterogeneity") is exactly this hypothesis, for the filtered sample.
  Under the paper's model the ego-level effect is `τ nᵢ`, and V3 removes high-loss egos, which
  tend to have high degree. So the hypothesis needs network size among the stratification
  features (the paper lists it as an option).

**Paper error: SWI averages uncorrected, attenuated contrasts.** Step 2 uses
`τ̂_s = Ȳ_s^T − Ȳ_s^C`.

- `swi_naive_attenuation`: if each stratum estimate is `τ · contrast_s` (zero baseline) and the
  unit effects are the full-treatment effects `τ nᵢ`, then
  `SWI − τ_pop = τ Σ_s w_s (contrast_s − n̄_s^pop)`.
- The paper never combines §6.4 with §6.5. The fix is per-stratum `μ̂_s / (α̂_{T,s} − α̂_{C,s})`
  (`fullEffect_estimator_exact`, ego-level units). That matches `τ n̄_s^pop` only if the
  stratum's sample mean degree matches its population mean degree. Plugging in the per-alter
  `τ̂_corrected` would put SWI in the wrong units.

**Caveat: trimming.** `trimmed_sub_popATE`: dropping strata outside `K` and renormalizing
targets the kept strata, which differs from the population ATE by
`Σ_{s∉K} w_s (τ_K − τ_s)`. `trimming_counterexample` gives 0 against `τ_pop = 1/2`. The paper
adjusts the weights but does not discuss the estimand.

Not formalized:

- The CI from per-stratum SEs. It treats strata as independent, but they share alters.
- The bootstrap and the ablation heuristic. Neither is a mathematical claim.

## Other statements checked

- **`E_naive_fixed_alters`.** If the alter assignment does not depend on the ego assignment
  (any fixed alter rule, clustered or not, conditioned on), and the design is arm-swap
  invariant, then `E[μ̂_naive] = 0` for every `τ`. §9.1's "individual alter randomization yields
  0% effect" is one case, and it holds in expectation under the §6.2 model.
- **§5.4, MultiEgoCluster justification.** Informal. Two egos in one multi-ego share a variant,
  but a shared alter still goes to the other variant when it has more weight to other
  multi-egos, so spillover through it remains. §5.2 also calls label-propagation communities
  "connected components". Not formalized.
- **§9.3, HT.** The displayed estimator pairs the unit's own assignment `Zᵢ` with an exposure
  probability `πᵢ`. An HT estimator of an exposure contrast uses exposure indicators
  `1{exposureᵢ = k} / πᵢ(k)`. The package's AronowSamii folder covers the correct version. Not
  formalized here.
- **§4.4 complexity and §4.5 MDE ∝ 1/√n.** Implementation and power heuristics, not checked.

## Lean files and theorem names

| File | Contents |
|---|---|
| `Setting.lean` | definitions; `lossW_of_true`, `lossW_of_false`, `amean_affine`, `fullEffect` |
| `BiasCorrection.lean` | `naive_decomp`, `one_sub_olrT`, `olrC_eq`, `amean_nT_armT`, `amean_nT_armC`, `contrast_eq_olr`, `correctedArm_eq`, `correctedArm_exact`, `paperCorrected_eq_correctedArm`, `paperCorrected_exact`, `amean_fullEffect`, `fullEffect_estimator_exact`; single-realization examples `paperCorrected_counterexample` (Ex1), `alpha_identity_counterexample` (Ex2) |
| `AlterOptimality.lean` | `totalLoss_eq`, `totalLoss_argmax_le`, `olr_argmax_le` (the paper's theorem), `olrC_le_one_sub_olrT`, `gap_le_one` |
| `Expectation.lean` | `E_naive_decomp`, `E_antisymm_inv`, `E_baseline_eq_zero_inv`, `E_naive_symm_inv`, `ratio_of_means_eq_tau_inv`, and their `compl` cases `E_antisymm_eq_zero`, `E_baseline_eq_zero`, `E_naive_symm`, `ratio_of_means_eq_tau`; `E_naive_fixed_alters`, `lossW_compl`, `uniformDesign_compl`; counterexamples `expectation_identity_counterexample01` (Ex7), `cr_expectation_counterexample01` (Ex8), weighted-only `expectation_identity_counterexample` (Ex3), `paperCorrected_expectation_counterexample` (Ex5); caveats `correctedArm_ratio_bias` (Ex4), `filter_selection_bias` (Ex6) |
| `SWI.lean` | `sum_popWeight`, `popATE_eq_sum`, `swi_sub_popATE`, `swi_eq_popATE`, `trimmed_sub_popATE`, `trimming_counterexample`, `swi_naive_attenuation` |
| `Witness.lean` | `paperCorrected_exact_witness` (W2: 0/1 weights, four egos, `OLR_T = OLR_C = 1/4`, argmax rule `W2.a_eq_argmax`, heterogeneous baseline `1, 3, 0, 4` with zero arm difference; also covers `fullEffect_estimator_exact`), `olrC_le_one_sub_olrT_witness`, `olr_argmax_le_witness`, `ratio_of_means_witness` (Ex8 complete randomization: arms nonempty in every realization, `E[contrast] = 3/4`), `swi_eq_popATE_witness`, `trimmed_sub_popATE_witness` |

Reused from the package: Causalean's `FiniteDesign` (`E`, `E_congr`, `E_add`, `E_const_mul`),
and `ExperimentLib.uniformDesign` and `E_uniformDesign` from
`Core/Design/MixtureDesign.lean`. Harshaw's `Bipartite.BGraph` requires rows that sum to one,
which does not fit unnormalized impression weights, so `Setting.lean` defines its own weights.

## Open

- Formalize V3's iterated stratified filter with an id-based tie-break, and prove
  `S (σ ω) = S ω`. That would discharge the filter hypothesis of `E_naive_symm_inv` for the
  actual algorithm.
- Prove the variance and CI validity of SWI under shared-alter dependence.
- Prove the O(1/n) bias of the ratio estimators under growing samples.

## Checks

- Each module builds with `lake build ExperimentLib.Papers.SuYan.<Module>`: Setting
  (1014 jobs), BiasCorrection (1033), AlterOptimality (1034), Expectation (2944), SWI (1036),
  Witness (2946).
- There is no `sorry`, `axiom` or `native_decide`.
- The modules are not yet imported by `ExperimentLib.lean` or listed in `README.md`, so
  the full `lake build` does not cover them yet.

`#print axioms` output, verbatim (scratch file outside the repo, `lake env lean`):

```text
'SuYan.naive_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.one_sub_olrT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.olrC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.contrast_eq_olr' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.correctedArm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.correctedArm_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.paperCorrected_eq_correctedArm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.paperCorrected_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.amean_fullEffect' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.fullEffect_estimator_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.paperCorrected_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.alpha_identity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.totalLoss_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.totalLoss_argmax_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.olr_argmax_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.olrC_le_one_sub_olrT' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.gap_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_naive_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_antisymm_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_baseline_eq_zero_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_naive_symm_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.ratio_of_means_eq_tau_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_antisymm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_baseline_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_naive_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.ratio_of_means_eq_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.E_naive_fixed_alters' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.lossW_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.expectation_identity_counterexample01' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.cr_expectation_counterexample01' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex7.a_eq_argmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex8.a_eq_argmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex8.z_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex8.arms_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.expectation_identity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.paperCorrected_expectation_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex3.a_eq_argmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.Ex5.a_eq_argmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.correctedArm_ratio_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.filter_selection_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.sum_popWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.popATE_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.swi_sub_popATE' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.swi_eq_popATE' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.trimmed_sub_popATE' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.trimming_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.swi_naive_attenuation' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.fullEffect' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.paperCorrected_exact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.W2.a_eq_argmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.olrC_le_one_sub_olrT_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.olr_argmax_le_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.ratio_of_means_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.swi_eq_popATE_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuYan.trimmed_sub_popATE_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Severities

The results index (`Paper.lean` tags, `docs/notes/results-index.md`) records a verdict and a
severity per result. This list is the source for the severities; the tags must agree with it.
Results not listed have severity `none`. Definitions of the levels are in the README ("Results
index"). Assigned 2026-12-10 when the paper was tagged.

| Result | Verdict | Severity | Why |
|---|---|---|---|
| §6.3 expectation identity | corrected | major | False as stated even in the paper's own 0/1-weight setting (`expectation_identity_counterexample01`, `cr_expectation_counterexample01`); the exact repair is proved. The identity is the basis of the bias correction. |
| §6.3 baseline balance after filtering | conditional | minor | A silently assumed hypothesis, shown necessary by `filter_selection_bias`; the paper's filter may satisfy it. |
| §6.4 corrected estimator | conditional | moderate | Exact only under unstated degree and baseline conditions, and it returns the per-alter `τ`, not the ego-level effect `τ n̄`. The main idea (correct by the contrast) survives, so not `major`. |
| §6.5 SWI generalizes | conditional | moderate | Holds when strata estimates equal their CATEs; as written the contrasts are uncorrected and attenuated. The reweighting identity itself is exact. |
| §6.3 attenuation claim, §6.4 ratio bias caveat, §6.5 trimming | asStated | remark | Not errors: the attenuation claim holds in weighted form (with a new nonnegativity lemma), and the ratio bias and trimming estimand are caveats the paper does not discuss. |
| Appendix theorem, §6.5 reweighting identity, §9.1 alter randomization | asStated | none | Hold as printed. |
