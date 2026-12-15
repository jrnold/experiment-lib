# Proof check: Masoero, Vijaykumar, Richardson, McQueen, Rosen, Burdick, Bajari & Imbens, "Multiple Randomization Designs: Estimation and Inference with Interference" (arXiv:2112.13495v4)

Lean: `ExperimentLib/Papers/MasoeroEtAl/` (namespace `ExperimentLib.MasoeroEtAl`):
`Setting.lean`, `Moments.lean`, `Estimators.lean`, `VarianceEstimator.lean`, `Bounds.lean`,
`Appendix.lean`, `Witness.lean`, `Paper.lean`. Sorry-free; `scripts/axcheck.sh MasoeroEtAl`
passes for all 54 aliases (`propext`, `Classical.choice`, `Quot.sound` only). Built by the
`ExperimentLib.Papers.MasoeroEtAl.+` glob in `lakefile.toml`. Python mirror:
`tests/test_exact_masoero_mrd.py` (20 exact-arithmetic enumeration tests). Source: arXiv v4
(the latest of four versions), LaTeX in `~/data/experiment-lib/papers/2112.13495/src`, released
under the arXiv non-exclusive distribution license 1.0, so `formalPapers := .ineligible`.
Linear: JRN-701.

## Summary

The finite-sample core of the paper holds: under local interference and the simple multiple
randomization design (SMRD), the type estimators `Ȳ̂γ` are unbiased (Lemma 4.1, Theorem 4.2),
their variances are as in Lemma A.7, and their covariances are as in Theorem A.9. Five printed
results are false, and two of them are the ones a practitioner would use to build confidence
intervals.

1. **Theorem 4.3 (main text) drops a factor 2** on the interaction term. It prints
   `ν^B ζ^B + ν^S ζ^S + ν^B ν^S ζ^{BS}`; the covariance is
   `ν^B ζ^B + ν^S ζ^S + 2ν^B ν^S ζ^{BS}`, which is what the appendix restatement (Theorem A.9)
   says and what the proof derives. A single treated cell in a `4 × 4` SMRD with
   `I_T = J_T = 2` has `Var(Ȳ̂tt) = 3/256`; the printed formula gives `5/512`. Severity major:
   a reader computing variances from the main text gets them wrong whenever `Σ^{BS} ≠ 0`.
2. **The variance estimator of Theorem 4.4 is biased downward.** The two correction terms divide
   the residual sums `R̂^B = (1/(I_γ J_γ))∑∑(y − r̂ᵢ)²` and `R̂^S` by
   `(J − 1)(J_γ − 1)/(J − J_γ)` and `(I − 1)(I_γ − 1)/(I − I_γ)`. Unbiasedness needs `J` and
   `I` in place of `J − 1` and `I − 1`: the proof's own variance of a sample row mean (Lemma A.12,
   via Lemma A.10) has the factor `(J − J_γ)/(J (J_γ − 1))`. With the correction,
   `E[Σ̂(γ)] = Var(Ȳ̂γ)` exactly, whenever `I_γ, J_γ ≥ 2`. The paper omits that hypothesis,
   but the estimator divides by `I_γ − 1` and `J_γ − 1`, so it is needed; `E_sigmaHat`,
   `thm_4_5` and the Lemma A.18 results assume it. As printed,
   `E[Σ̂(γ)] = Var(Ȳ̂γ) − biasB E[R̂^B] − biasS E[R̂^S] ≤ Var(Ȳ̂γ)`, with
   `biasB = α^B/(1 − α^B) · (J − J_γ)/(J(J − 1)(J_γ − 1)) > 0` and `biasS` symmetric. A single
   column table `y_ij = 1{j = j₀}` gives `E[R̂^B] = (J_γ − 1)/(J J_γ) > 0`, so the bias is strict
   in every SMRD and for every type (`4 × 4`, `I_T = J_T = 2`: `5/96` against `1/16`). The
   journal branch of the source (`\else`) has `J` and `I`, but flips the sign of the seller
   correction. Severity major: the printed estimator is anti-conservative.
3. **Theorem 4.5 holds only for the corrected estimator.** With the corrected `Σ̂`,
   `E[2(Σ̂(ib) + Σ̂(cc))] = 2(Var Ȳ̂ib + Var Ȳ̂cc) ≥ Var(Ȳ̂ib − Ȳ̂cc)` because
   `Var Ȳ̂ib + Var Ȳ̂cc + 2 Cov ≥ 0`. With the printed `Σ̂`, outcomes `1{j = j₀}` under `ib` and
   `−1{j = j₀}` under `cc` make `Ȳ̂cc = −Ȳ̂ib`, so the bound is tight and the printed bias breaks
   it: in a `4 × 4` SMRD with `I_T = J_T = 2`, `E[V̂^hi] = 5/24` against `Var = 1/4`. The proof
   also writes a product where the AM–GM step needs a sum (nit). Severity moderate.
4. **The general conservative estimator of Lemma A.18 (eq. (15) in §4.4) is not
   conservative.** It is `∑ β_γ² Σ̂_γ + ∑_{γ≠γ'} β_γ β_γ' (Σ̂_γ + Σ̂_γ')`. Young's inequality
   bounds `2β_γβ_γ' Cov` by `|β_γ β_γ'|(V_γ + V_γ')`, with absolute values; the printed formula
   keeps the sign. For the average treatment effect `β = (−1, 0, 0, 1)` its expectation is
   `−(Var Ȳ̂cc + Var Ȳ̂tt)` (ordered pairs) or `0` (unordered pairs), both below `Var(τ̂)` when
   `Var Ȳ̂tt > 0`. The paper is ambiguous between the two readings (its general variance formula
   writes `2∑_{γ≠γ'}`); Lean proves both fail (`lemma_A_18_false`,
   `lemma_A_18_unordered_false`). A single treated cell in the `4 × 4` SMRD gives `E = −3/256` and
   `Var(τ̂) = 3/256`. A conservative replacement is `(∑|β_γ|)(∑|β_γ| Σ̂_γ)`, since
   `Var(∑ c_γ X_γ) ≤ (∑|c_γ|)(∑|c_γ| Var X_γ)`; Lean proves it for every `β`. Theorem 4.7
   (consistency of this estimator) inherits the problem: its normalization by
   `E[V̂^hi]` presumes a positive expectation. Severity major.
5. **Lemma A.8 misprints three of its six pairwise covariances.** `(tt, is)` has `I` where
   `I − 1` belongs in the interaction coefficient; `(ib, cc)` gives the seller term the wrong
   sign and the inverse ratio (`−J_C/(2J_T(J − 1))` for `+J_T/(2J_C(J − 1))`), and the
   interaction coefficient has the inverted ratio too (its sign is right); `(is, cc)` has
   `I_C/I_T` for `I_T/I_C` in the buyer and interaction terms (visible only when
   `I_T ≠ I − I_T`). The other three pairs are right, and Theorem A.9 states all six
   correctly. For `(ib, cc)` with a single-column table in a `5 × 6` SMRD (`I_T = 2`,
   `J_T = 4`) the printed covariance is `−1/72` and the true one `1/18`. Lean refutes all three
   misprints: `(ib, cc)` with a single-column table (printed negative, true positive), `(tt, is)`
   with a single-cell table (true strictly below printed), and `(is, cc)` with a single-row
   table whenever `I_T ≠ I − I_T`. The Python mirror checks all six printed entries against
   enumeration (`test_lemma_A8_all_printed_entries`). The proof also juggles signs between lines
   (nit). Severity moderate.

Minor findings, verified by hand:

- **Lemma A.1** restates Lemma 3.5 for arbitrary `w, w' ∈ {0,1}^{I×J}`. Types are defined only
  for SMRD assignments, and under local interference the claim needs the same numbers of selected
  buyers and sellers. The proof argues the converse direction (equal outcomes from equal types is
  the claim; it shows the types agree). Lean proves Lemma 3.5 for assignments of one SMRD.
  Severity minor.
- **Example 2.5.** The intermediate first-order condition `q_i = ∑_j r y_ij` should read
  `q_i = r ∑_j (m_ij + η w_ij)`. The final revenue formula is right and satisfies local
  interference (proved). The paper also claims local interference for the profit `π_ij`; only
  the revenue is formalized. Severity minor.
- **Lemma A.4** defines the error terms with `1/I_T` and the demeaned `D` for every type, which is
  right only for `tt` (the others need `1/I_C`, `1/J_C` and `−D`). Part (c) is stated for
  `γ ≠ γ'` but used for `γ = γ'`. Severity minor; not formalized (Lemma A.2 is, and the Lean
  covariance proof does not need A.4).
- **Lemma A.14** prints `J ∑ⱼ (x̄ⱼ − x̄)²` for `I ∑ⱼ (x̄ⱼ − x̄)²` (nit; proved corrected, with a
  counterexample to the printed form when `I ≠ J`).
- **Lemma A.12** writes `binom(J_γ, J)` for `binom(J, J_γ)`; **Lemma A.13**'s proof uses the
  sample mean where the population mean is meant in `B^S`; **Lemma A.15**'s proof drops a square
  in one line. All nits; the statements are right and proved.
- **§4.1** writes the seller spillover `τ^S_spill` with the buyer symbol (nit, not a numbered
  result).

Not errors: the claim after Definition 3.1 that condition (ii) rules out degenerate designs is
right. Lemmas A.3, A.7, A.10, A.11 and Theorem A.9 are right as printed.

## What is formalized

`Setting.lean`. Assignments `B → S → Bool`; Assumptions 2.1 to 2.4 as predicates on outcome
models (`StrongNoInterference`, `NoBuyerInterference`, `NoSellerInterference`,
`LocalInterference`). Local interference uses the numbers of treated pairs in row `i` and column
`j`; the paper uses the fractions, which is the same for fixed `I`, `J`. The four types `Ty` and
`tyOf`; Lemma 3.5 (`outcome_eq_of_tyOf_eq`, `outcome_eq_typeOutcomes`); Example 2.5.

`Moments.lean`. The SMRD `smrd IT JT` is `compoundCore (crdOn IT) (fun _ => crdOn JT)`:
independent complete randomizations of buyers and sellers. One-sided moments: for
`linStat s c z = ∑ 1{zᵢ = s} cᵢ`, `E = π_s ∑c` and
`E[linStat s c · linStat s' d] = ±κ(∑cd − ∑c∑d/N) + π_s π_s' ∑c∑d` (`E_linStat_mul`), from
`Var_crdOn_linear'` by polarization. Two-way statistics `∑∑ 1{w^B = sb}1{w^S = ss} x`: first
and second moments in four basic sums `P0 = ∑∑xx'`, `PB = ∑ᵢ rᵢr'ᵢ`, `PS = ∑ⱼ cⱼc'ⱼ`, `PT = TT'`.
These are general facts about two-way sampling without replacement and could move to
`Statistics/DesignBased/`; they stay in the paper folder for now.

`Estimators.lean`. Population quantities `mu`, `dB`, `dS`, `dBS`, `Σ^B`, `Σ^S`, `Σ^{BS}`,
`ξ`, `ζ` exactly as in eqs. (12) and (13) and Theorem 4.3; `ζ = 2 × cross moment`
(`zetaB_eq` and siblings).
`ybarHat` is eq. (10) (`ybarHat_eq_paper` gives the indicator form verbatim). Lemma 4.1,
Theorem 4.2, Lemma A.7, Theorem A.9, and the counterexamples to Theorem 4.3 and to the
three misprinted entries of Lemma A.8.
`Interior B S IT JT` is `0 < I_T < I`, `0 < J_T < J`.

`VarianceEstimator.lean`. The sample quantities of §4.4 with sums over `I_γ`, `J_γ` written as
indicator-weighted sums; `sigmaHatGen DJ DI` with `sigmaHat` (`DJ = J`, `DI = I`) and
`sigmaHatPrinted` (`J − 1`, `I − 1`). On the support every sample quantity is a fixed linear
combination of `T₁ = ∑_{I_γ} r̂ᵢ²`, `T₂ = ∑_{J_γ} ĉⱼ²`, `Ȳ̂²` and `T₄ = ∑∑ y²`; their
expectations come from the moment lemmas; the corrected Theorem 4.4 is then a rational identity.

`Bounds.lean`. The bias of the printed `Σ̂`, the strict counterexample, Theorem 4.5 and its
failure with the printed `Σ̂`, Lemma A.18's failure and the `ℓ¹` repair
(`var_linear_comb_le`).

`Appendix.lean`. Lemmas A.2, A.3, A.10 (both arms of a completely randomized experiment),
A.11, A.12, A.13, A.14 (corrected) and A.15. `B^B` and `B^S` (eq. (A.8)) are defined in closed
form, `(J − J_γ)/(J_γ(J − 1)) · (1/(IJ))∑∑(y − ȳᵢ)²`, the SRSWOR variance of a partial row mean
averaged over rows (Lemma A.10). The paper writes them as averages over all `J_γ`-subsets; the
two agree by Lemma A.10, which the formalization does not restate for subset averages.

`Witness.lean`. A `4 × 4` SMRD with `I_T = J_T = 2` is interior and has two buyers and two
sellers of every type, so every hypothesis is satisfiable.

## What is not formalized, and why

- Definitions 3.1 and 3.2 and Remark 3.3: general MRDs and the motivation for the SMRD. The
  formalization works with the SMRD.
- Lemma A.4: see above.
- Assumption 4.6, Theorems 4.7 and A.19, Theorem 4.8, Remark 4.9, Lemmas A.20 to A.26, and
  Appendix B (B.1 to B.20): asymptotic. I read the CLT proof for structure but did not check it
  line by line; Lemma B.10 (expected conditional covariance) is a finite-sample statement I did
  not verify. The four cited ingredients of the CLT proof stand upstream (PaperLib, under
  `Probability/`) as follows:
  - **Li and Ding (2017, Theorem 3)**, the finite-population CLT behind the conditional CLT of
    Appendix B: partial. `CentralLimitTheorem/FinitePopulationCLT.lean` has the Hájek and
    Li–Ding univariate and multivariate CLTs under complete randomization with two arms
    (`tendstoInDistribution_sum_armSet_true_div_sqrt_creSubsetMeasure`,
    `tendstoInDistribution_diffInMeans_creSubsetMeasure`,
    `tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure`). Gap: Theorem 3 is
    stated for general multi-arm designs and arbitrary linear combinations of arm means; the
    paper applies it conditionally on the seller assignment, which would also need the SMRD
    written as a complete randomization of buyers given sellers.
  - **Shi and Ding (2022, Theorem S4)**, a Berry–Esseen bound for design-based estimators:
    absent. Nearest: `Combinatorics/RandomPermutation/CombinatorialCLT.lean`, a Bolthausen–Stein
    `W₁` bound (`wassersteinEDist_one_linearStat_gaussianReal_le`) and Hoeffding's
    combinatorial CLT for linear permutation statistics. Gap: Theorem S4 bounds the Kolmogorov
    distance, with explicit constants, for multi-arm complete randomization; a `W₁` bound gives
    only a square-root Kolmogorov rate. The `CentralLimitTheorem/BerryEsseen/` files cover
    independent sums. Searched: `Shi.?Ding`, `Berry.?Esseen`, `finite.?population`,
    `creSubsetMeasure` and `complete randomization` in `BerryEsseen/` and
    `RandomPermutation/`.
  - **Talagrand (1995, Theorem 5.1)**, convex-distance concentration for random permutations:
    partial. `Concentration/TalagrandConvex.lean` has Theorem 4.1.1 for finite products of
    probability spaces (`talagrand_convexDist_concentration`,
    `talagrand_convexDist_measureReal_compl_le`). Gap: Theorem 5.1 is the version for the
    uniform measure on permutations, which is not a product space. Searched: `Talagrand`,
    `convex.?distance`, and `permutation`, `Perm` in the `Talagrand*.lean` files.
  - **Chernozhukov, Chetverikov and Kato (2016, Lemma 2.1)**, the coupling-to-Kolmogorov
    inequality `sup_t |P(X ≤ t) − P(Y ≤ t)| ≤ η + sup_t P(|Y − t| ≤ ν)` when
    `P(|X − Y| > ν) ≤ η`: absent, though elementary. Searched: `Chernozhukov`,
    `kolmogorov.?dist`, `levy.?concentration`, `Lévy concentration`,
    `coupling.{0,20}kolmogorov` across `.lake/packages`, `vendor` and `ExperimentLib`. The
    nearest Kolmogorov-distance results are paper-specific (for example
    `ExperimentLib/Papers/Harshaw/Kolmogorov.lean`, via Rinott's dependency-graph bound).

  The search command was
  `rg -i -g '*.lean' -e 'Li.?Ding|Shi.?Ding|Talagrand|Chernozhukov|Berry.?Esseen' .lake/packages
  vendor ExperimentLib`, followed by the targeted searches above.

## Proof sketches

```yaml
- label: "Assumption 2.1"
  sketch: |
    A definition: `StrongNoInterference y` says the outcome of pair (i, j) is unchanged when the
    assignment changes elsewhere but keeps the same `w i j`. There is nothing to prove.
- label: "Assumption 2.2"
  sketch: |
    A definition: `NoBuyerInterference y` says the outcome of (i, j) depends on the assignment
    only through buyer i's row. There is nothing to prove.
- label: "Assumption 2.3"
  sketch: |
    A definition: `NoSellerInterference y` says the outcome of (i, j) depends on the assignment
    only through seller j's column. There is nothing to prove.
- label: "Assumption 2.4"
  sketch: |
    A definition: `LocalInterference y` says the outcome of (i, j) depends on the assignment
    only through `w i j`, the number of treated sellers in row i (`rowCount`) and the number of
    treated buyers in column j (`colCount`). The paper uses fractions, which are the same for
    fixed I and J. The companion `localInterference_of_strong` is immediate: if the outcome
    depends only on `w i j`, it depends on `w i j` and any further data.
- label: "Definition 3.4"
  sketch: |
    A definition: `smrd IT JT` is `compoundCore (crdOn IT) (fun _ => crdOn JT)`, a uniform set
    of I_T buyers crossed with an independent uniform set of J_T sellers, as a Causalean
    `FiniteDesign` on pairs of selection vectors. The pair (i, j) is treated when both are
    selected (`conj`). There is nothing to prove.
- label: "Example 2.5"
  sketch: |
    `example25Revenue` writes the equilibrium revenue of eq. (2) as a function of `w i j`,
    `rowCount w i` and `colCount w j` and the fixed primitives. `example_2_5_localInterference`
    is then a rewrite: if two assignments agree on those three numbers, the two expressions are
    literally equal, so `simp only` closes the goal. The Lean does not re-derive the
    equilibrium: the revenue formula is taken as given, so the misprinted first-order condition
    in the paper does not enter. Only the revenue is formalized, not the profit.
- label: "Lemma 3.5"
  sketch: |
    Under `LocalInterference`, two SMRD assignments with the same type for (i, j) have the same
    `w i j` (both sides selected or not). Because `selCount wb` and `selCount ws` are fixed,
    `rowCount_conj` and `colCount_conj` show the row count is J_T if buyer i is selected and 0
    otherwise, and the column count is I_T if seller j is selected and 0 otherwise. So the three
    arguments of local interference agree and `outcome_eq_of_tyOf_eq` follows.
    `outcome_eq_typeOutcomes` picks any SMRD assignment of the right type with
    `Classical.choose` to define the table `typeOutcomes`, and applies the first result.
- label: "Lemma 4.1"
  sketch: |
    By `ybarHat_eq_paper`, Ȳ̂γ is the two-way statistic `twoStat γ.b γ.s (y γ)` divided by I_γ
    J_γ. `E_twoStat` computes its expectation by iterating over the buyer and seller
    randomizations (`E_smrd`) with `E_linStat`, giving π_B π_S ∑∑ y_ij(γ), where π_B I = I_γ and
    π_S J = J_γ. Dividing by I_γ J_γ leaves the grand mean `mu (y γ)`, by `field_simp` after
    unfolding `nB`, `nS`. The proof uses only the first moment of complete randomization
    (`crdOn_mean`), not the variance.
- label: "Lemma A.1"
  sketch: |
    The restatement for arbitrary w, w' is not provable as printed, since types are only defined
    for SMRD assignments and the same numbers of selected buyers and sellers are needed. The
    Lean proves the repaired statement for two assignments of one SMRD, which is exactly
    `outcome_eq_of_tyOf_eq` (Lemma 3.5): equal types give equal selections for buyer i and
    seller j, and equal `selCount` gives equal row and column counts, so `LocalInterference`
    applies. The paper's proof argues the converse direction (equal outcomes from equal types
    shows the types agree), which does not give the claim.
- label: "Lemma A.10"
  sketch: |
    The four parts are proved for one arm of `crdOn K`, either side s. The mean
    `lemma_A_10_mean` is `E_linStat` divided by the arm size. The variance `lemma_A_10_var` is
    `FiniteDesign.Var_eq` and the polarized second moment `E_linStat_mul` (itself from
    `Var_crdOn_linear'`), with `popVar_mul` rewriting N s_y as ∑y² − (∑y)²/N and `field_simp;
    ring` closing it. For `lemma_A_10_sampleVar`, on the support the sample variance equals
    (1/n)∑1{z=s}y² − Ȳ̂² (`sum_mul_sub_sq`, `sum_bsel_of_supp`), so its expectation follows from
    `E_linStat` and the second moment. `lemma_A_10_unbiased` multiplies by (N−n)/((n−1)N) and
    compares with the variance. The proof uses `Var_crdOn_linear'` rather than PaperLib's
    `integral_uniformSampleVarHT_uniformSubsetMeasure`.
- label: "Lemma A.11"
  sketch: |
    Expand each square on the support: ∑_{I_γ}(r̂ᵢ − ȳ)² = T₁ − 2ȳ I_γ Ȳ̂ + ȳ² I_γ, using
    `sum_aW_rowHat` and `sum_aW`. Take expectations with `E_smrd_congr_supp`, linearity, and
    `E_ybarHat` (E Ȳ̂ = ȳ). `E_T1_div` gives E[T₁]/I_γ = Σ^B + B^B + ȳ², obtained from `E_T1`,
    `crossB_eq`, `sumsq_row` (∑∑(x − x̄ᵢ)² = Q₀ − Q_B/J) and the closed form of `bB`. Combining
    gives I_γ(Σ^B + B^B). The Lean works with the closed form of B^B, which the paper defines as
    an average over subsets.
- label: "Lemma A.12"
  sketch: |
    On the support, `sigBHat_eq` shows Σ̂^B = T₁/I_γ − Ȳ̂² (via `sum_mul_sub_sq` and
    `sum_aW_rowHat`). Its expectation is E[T₁]/I_γ − E[Ȳ̂²], where `E_T1_div` gives Σ^B + B^B +
    ȳ² and `E_ybarHat_sq_eq` gives Var(Ȳ̂γ) + ȳ² (from `E_ybarHat`). The ȳ² cancel, leaving Σ^B
    − Var(Ȳ̂γ) + B^B. The paper's proof writes binom(J_γ, J) for binom(J, J_γ); the Lean avoids
    subset averages by using the closed form of B^B.
- label: "Lemma A.13"
  sketch: |
    The seller-side mirror of Lemma A.12. `sigSHat_eq` gives Σ̂^S = T₂/J_γ − Ȳ̂² on the support.
    `E_T2_div` gives E[T₂]/J_γ = Σ^S + B^S + ȳ² (from `E_T2`, `crossS_eq`, `sumsq_col`), and
    `E_ybarHat_sq_eq` gives E[Ȳ̂²] = Var + ȳ², so E[Σ̂^S] = Σ^S − Var(Ȳ̂γ) + B^S. The paper's
    proof uses the sample mean where the population mean is meant in B^S; the Lean's closed form
    avoids this.
- label: "Lemma A.14"
  sketch: |
    Corrected. `lemma_A_14` expresses ∑∑(x − x̄)² in the four sums via `sumsq_mu` (Q₀ −
    Q_T/(IJ)), and each of J ∑(x̄ᵢ − x̄)², I ∑(x̄ⱼ − x̄)² and ∑∑ δ^{BS}² via `crossB_eq`,
    `crossS_eq`, `crossBS_eq`, so the identity is a rational identity closed by `field_simp;
    ring`. The column term carries the factor I (the number of buyers summed over each column),
    not J as printed. For `lemma_A_14_printed_false`, take the single-column table: Σ^B = Σ^{BS}
    = 0 and ∑ δ^S² = J Σ^S > 0 (`colTable_sigmas`), so the printed and true right-hand sides
    differ by (J − I) ∑ δ^S², which is nonzero when I ≠ J.
- label: "Lemma A.15"
  sketch: |
    On the support, `sigBSHat_eq` shows Σ̂^{BS} = R̂^B − Σ̂^S, and `resBHat_eq`, `sigSHat_eq`
    write that as T₄/(I_γJ_γ) − T₁/I_γ − (T₂/J_γ − Ȳ̂²). Take expectations with `E_T1_div`,
    `E_T2_div`, `E_T4_div` (E[T₄]/(I_γ J_γ) = Q₀/(IJ)) and `E_ybarHat_sq_eq`. Lemma A.14 divided
    by IJ gives Σ^{BS} = Q₀/(IJ) − ȳ² − Σ^B − Σ^S (`key`), and `ring` finishes: E[Σ̂^{BS}] =
    Σ^{BS} + Var(Ȳ̂γ) − B^B − B^S. The paper's proof drops a square in one line; the Lean does
    not follow that line.
- label: "Lemma A.18"
  sketch: |
    Corrected. The printed estimator `youngHat` uses the signed products β_γ β_γ' (Σ̂_γ +
    Σ̂_γ'), but the Young-type bound 2 β_γ β_γ' Cov ≤ |β_γ β_γ'| (Var + Var) needs absolute
    values (`mul_cov_le`). For the average effect β = (−1, 0, 0, 1), `youngHat_ate` shows
    `youngHat` equals −(Σ̂_cc + Σ̂_tt) and `youngHatUnordered_ate` shows the unordered reading
    is 0. Take the single treated cell `ateTable`: the cc outcomes vanish, so `Var_ybarHat_zero`
    gives Var Ȳ̂cc = 0, and Var Ȳ̂tt > 0 (`Var_ybarHat_ateTable_pos`, from
    `sigBS_cellTable_pos`). With `E_sigmaHat`, `lemma_A_18_false` gives expectation −Var Ȳ̂tt <
    0 < Var τ̂, and `lemma_A_18_unordered_false` gives 0 < Var τ̂. The repair `E_l1Hat_ge` shows
    (∑|β|)(∑|β| Σ̂) is conservative for every β: `var_linear_comb_le` bounds Var(∑ cᵢXᵢ) ≤
    (∑|cᵢ|)(∑|cᵢ| Var Xᵢ) by `mul_cov_le` and `FiniteDesign.Var_linear_comb`, and `E_sigmaHat`
    turns each Var into E Σ̂.
- label: "Lemma A.2"
  sketch: |
    Write each table as y_ij = ȳ + δ^B_i + δ^S_j + δ^{BS}_ij, which is the definition of `dB`,
    `dS`, `dBS` (`ring`). On the support of the SMRD, `sum_aW` and `sum_bW` give ∑ 1{i ∈ I_γ} =
    I_γ and ∑ 1{j ∈ J_γ} = J_γ (from `sum_bsel_of_supp`). Substituting the decomposition into
    `twoStat`, splitting the sum of four terms and using those counts gives the stated
    representation of `ybarHat`. The Lean takes this route directly, with no use of Lemma A.4.
- label: "Lemma A.3"
  sketch: |
    `lemma_A_3_mean` is `E_bsel` (an indicator has mean K/N) minus the constant K/N.
    `lemma_A_3_cov` reads W_i as `linStat true` of a unit vector (`linStat_single`) and applies
    the polarized second moment `E_linStat_mul`, then subtracts the product of means; the cases
    i = i' and i ≠ i' give K(N−K)/N² and −K(N−K)/(N²(N−1)) by `field_simp`. Demeaning does not
    change covariances, so the demeaned statement follows. `lemma_A_3_indep` writes the SMRD
    expectation as an iterated expectation (`E_smrd`), where the buyer function factors out of
    the inner seller expectation, so Cov = 0.
- label: "Lemma A.5"
  sketch: |
    Lemma A.5 restates Lemma 4.1 and is tagged to the same declaration, `E_ybarHat`. The proof
    is the one given for Lemma 4.1: the first moment of the two-way statistic (`E_twoStat`)
    divided by I_γ J_γ.
- label: "Lemma A.7"
  sketch: |
    The proof is a corollary of the covariance theorem. `Var_ybarHat` writes Var as Cov of
    `ybarHat γ` with itself (`FiniteDesign.Cov_self`), applies `Cov_ybarHat` with γ' = γ, and
    replaces each ζ by 2 Σ (`zetaB_eq`, `zetaS_eq`, `zetaBS_eq`). With γ = γ' both ν factors
    equal α/2, so the result is α^B Σ^B + α^S Σ^S + α^B α^S Σ^{BS} by `ring`. The Lean route
    differs from the paper's, which goes through the error terms of Lemma A.4.
- label: "Lemma A.8"
  sketch: |
    The correct pairwise covariances are the six cases of Theorem A.9 (`Cov_ybarHat`), so Lemma
    A.8's entries are checked against that formula. Three printed entries are false, and each
    has a Lean refutation using a table on which only one of Σ^B, Σ^S, Σ^{BS} is nonzero. For
    (ib, cc), `lemma_A_8_ib_cc_printed_false` uses the single-column table (`colTable_sigmas`:
    Σ^B = Σ^{BS} = 0, Σ^S > 0): the printed seller weight −J_C/(2 J_T (J − 1)) is negative,
    while the true weight ν^S = α^S/2 = J_T/(2 J_C (J − 1)) is positive, so the true covariance
    is positive. For (tt, is), `lemma_A_8_tt_is_printed_false` uses a single cell and shows the
    true value minus the printed value is −(J − J_T) c/(I (I − 1) J_T (J − 1)) < 0, since the
    printed interaction weight has I where I − 1 belongs. For (is, cc),
    `lemma_A_8_is_cc_printed_false` uses a single-row table (`rowTable_sigmas`) and shows
    equality would force (I − I_T) I_T = (I − I_T)², that is I_T = I − I_T, so the printed ratio
    I_C/I_T differs from I_T/I_C whenever I_T ≠ I_C. The other three entries are right and
    Theorem A.9 states all six correctly.
- label: "Theorem 4.2"
  sketch: |
    The estimator `tauHat` is the sum over the four types of β_γ `ybarHat`. Expectation is
    linear on a `FiniteDesign` (`FiniteDesign.E_add`, `FiniteDesign.E_const_mul`), so `E_tauHat`
    reduces to Lemma 4.1 type by type and the result is `tau β y`. The Lean route is the
    paper's.
- label: "Theorem 4.3"
  sketch: |
    The correct covariance is Theorem A.9 (`Cov_ybarHat`, proved from the moments of two-way
    statistics as for Theorem A.9), with interaction term 2 ν^B ν^S ζ^{BS}. The printed main-
    text formula has ν^B ν^S ζ^{BS}, so `Cov_ybarHat_sub_printedCov` shows the printed value is
    off by exactly ν^B ν^S ζ^{BS}. For the counterexample `thm_4_3_printed_false`, take the
    single-cell table y = 1{i = i₀, j = j₀} for every type and γ = γ' = tt: then
    `sigBS_cellTable_pos` gives Σ^{BS} = (1 − 1/I)(1 − 1/J)/(IJ) > 0, and α^B, α^S > 0, so the
    omitted term is strictly positive and the printed formula is wrong. In the 4 × 4 case with
    I_T = J_T = 2 the true variance is 3/256 against 5/512 printed. The failure is the dropped
    factor 2, which the paper's own proof of Theorem A.9 produces.
- label: "Theorem 4.4"
  sketch: |
    Corrected. On the support of the SMRD every sample quantity is a fixed linear combination of
    T₁ = ∑_{I_γ} r̂ᵢ², T₂ = ∑_{J_γ} ĉⱼ², Ȳ̂² and T₄ = ∑∑ y² (`sigBHat_eq`, `sigSHat_eq`,
    `resBHat_eq`, `resSHat_eq`, `sigBSHat_eq`, from `sum_mul_sub_sq` and the counts `sum_aW`,
    `sum_bW`), so `sigmaHatGen_eq_supp` rewrites Σ̂ as `sigmaHatLin`. `E_sigmaHatGen` takes
    expectations term by term; `E_T1`, `E_T2`, `E_T4` and `E_ybarHat_sq` give them from
    `E_linStat_mul` and `E_twoStat_mul` in P0, PB, PS, PT. With the correction terms divided by
    J (J_γ − 1)/(J − J_γ) and I (I_γ − 1)/(I − I_γ), `E_sigmaHat` is a rational identity equal
    to `Var_ybarHat`, closed by `field_simp; ring`, assuming I_γ, J_γ ≥ 2. The printed version
    has J − 1 and I − 1: `sigmaHatPrinted_eq` shows it is the corrected estimator minus biasB
    R̂^B + biasS R̂^S, with both biases positive (`biasB_pos`, `biasS_pos`) and R̂ nonnegative,
    so `E_sigmaHatPrinted_le` gives a downward bias. For `thm_4_4_printed_false` the single-
    column table has E[R̂^B] = (J_γ − 1)/(J J_γ) > 0 and E[R̂^S] = 0 (`E_res_of_colLike`), so
    the printed estimator is strictly below the variance in every SMRD and for every type. The
    step that fails in the printed argument is the proof's own Lemma A.12 variance of a sample
    row mean, which has J, not J − 1.
- label: "Theorem 4.5"
  sketch: |
    Corrected. With the corrected estimator, `E_sigmaHat` gives E[2(Σ̂(γ) + Σ̂(γ'))] = 2 (Var
    Ȳ̂γ + Var Ȳ̂γ'). Since Var(Ȳ̂γ − Ȳ̂γ') = Var Ȳ̂γ + Var Ȳ̂γ' − 2 Cov, `thm_4_5` needs only
    Var Ȳ̂γ + Var Ȳ̂γ' + 2 Cov ≥ 0, which is `var_add_var_add_cov_nonneg` (the variance of the
    sum). This holds for every pair of types, not just (ib, cc), and the Lean uses a sum where
    the paper's AM-GM step writes a product. With the printed Σ̂ the estimator undershoots by
    2(biasB E[R̂^B] + ...): `thm_4_5_printed_false` takes outcomes 1{j = j₀} under ib and −1{j =
    j₀} under cc. Then Ȳ̂cc = −Ȳ̂ib, so Var Ȳ̂ib + Var Ȳ̂cc + 2 Cov = 0 and the bound is tight
    (`hzero`), and the downward bias from `E_res_of_colLike` breaks it. In the 4 × 4 case, E[V̂]
    = 5/24 < 1/4 = Var.
- label: "Theorem A.16"
  sketch: |
    Corrected, and a restatement of Theorem 4.4 with the same coefficients, so it is tagged to
    the same declarations. The Lean proof is that of Theorem 4.4: `E_sigmaHat` for the estimator
    with J and I in the correction terms (reduce Σ̂ to T₁, T₂, Ȳ̂², T₄ on the support, take
    expectations with `E_T1`, `E_T2`, `E_T4`, `E_ybarHat_sq`, close by `field_simp; ring`). The
    printed version is refuted by `thm_4_4_printed_false`: for a single-column table, E[R̂^B] >
    0 and the printed correction term divides by J − 1 instead of J, which makes the estimator
    biased downward.
- label: "Theorem A.17"
  sketch: |
    Corrected, and a restatement of Theorem 4.5, so it is tagged to the same declarations. The
    proof is that of Theorem 4.5: `thm_4_5` combines `E_sigmaHat` with
    `var_add_var_add_cov_nonneg` (Var X + Var Y + 2 Cov ≥ 0, the variance of the sum). The
    counterexample is `thm_4_5_printed_false`: outcomes 1{j = j₀} under ib and −1{j = j₀} under
    cc make the bound tight, and the printed Σ̂ is biased downward, so the printed estimator
    falls below the variance.
- label: "Theorem A.6"
  sketch: |
    Theorem A.6 restates Theorem 4.2 and is tagged to the same declaration, `E_tauHat`:
    linearity of expectation over the four types plus `E_ybarHat` (Lemma 4.1).
- label: "Theorem A.9"
  sketch: |
    The proof reduces to the first two moments of two-way statistics. `Cov_ybarHat` pulls the
    constants 1/(I_γ J_γ) out (`FiniteDesign.Cov_const_mul_left` and `_right`), writes Cov as
    E[XY] − E[X]E[Y] (`FiniteDesign.Cov_eq`), and uses `E_twoStat` and `E_twoStat_mul`. The
    latter conditions on the buyer draw and applies `E_linStat_mul` twice, once over sellers and
    once over buyers, so every second moment is a combination of four sums P0, PB, PS, PT.
    `crossB_eq`, `crossS_eq` and `crossBS_eq` rewrite the cross moments (ζ = 2 × cross moment)
    in the same four sums. Then `cases γ <;> cases γ'` gives 16 rational identities, each closed
    by `field_simp; ring`. The Lean avoids the paper's error-term expansion (Lemma A.4).
```

## Verification

Every finding above was checked twice: by exact enumeration of all `C(I, I_T) C(J, J_T)`
assignments in rational arithmetic (`tests/test_exact_masoero_mrd.py` and probes over random
integer tables), and in Lean. The Theorem 4.3 and A.8 findings were also checked by hand against
the appendix derivations. Random-table probes: Theorem A.9 matched 16 of 16 type pairs, the
printed Theorem 4.3 none; the corrected `Σ̂` was unbiased for all four types and the printed one
biased; of the six Lemma A.8 entries, `(tt, ib)`, `(tt, cc)` and `(ib, is)` matched and the
other three did not.

## Upstream results used

- Causalean: `FiniteDesign` (expectation, variance, covariance, `Var_linear_comb`,
  `Cov_linear_comb`, `E_nonneg`), `compoundCore` (two-stage designs), `crdOn`, `crdOn_mean`,
  `crdOn_supp`.
- ExperimentLib: `Statistics.DesignBased.CompleteRandomization.Var_crdOn_linear'`, the variance
  of a linear statistic under complete randomization, which gives every second moment here.
- Mathlib: finite sums, `field_simp`, `ring`, `positivity`.
- PaperLib's `integral_uniformSampleVarHT_uniformSubsetMeasure` covers the SRSWOR part of
  Lemma A.10 in measure-theoretic form; the `FiniteDesign` route was shorter here, so Lemma A.10
  is proved from `Var_crdOn_linear'` instead.
