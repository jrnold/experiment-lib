# Proof check: Lu, Shi & Ding, "Estimating within-cluster and between-cluster spillover effects in randomized saturation designs" (arXiv:2603.19573)

Lean: `ExperimentLib/Papers/LuShiDing/` (namespace `ExperimentLib.LuShiDing`).
Sorry-free; `#print axioms` on all 39 aliases in `Paper.lean` shows only `propext`,
`Classical.choice` and `Quot.sound`. Built by the `ExperimentLib.Papers.LuShiDing.+` glob in
`lakefile.toml`. `Paper.lean` indexes the numbered results by the paper's numbering. Python
mirror: `tests/test_exact_lu_shi_ding.py` (exact `Fraction` enumeration of the Design Mechanism on
four and six villages, under the paper's design and an iid Bernoulli policy, the one-unit coin,
the Lemma A.3 count and the `depCount` bounds; 22 tests pass).

Source: arXiv v2 (latest on 2026-12-11), LaTeX source in
`~/data/experiment-lib/papers/2603.19573/src/rsd_20260524.tex`, licence
CC BY-NC-SA 4.0 (so `formalPapers := .ineligible`). Main-text equations run (1)–(4): (1)–(2)
define `S` and `H`, (3) is `DE`, (4) is the non-degeneracy condition. The supplement has Lemmas
A.1–A.3 and Theorem S1.

## Summary

The finite-population layer of the paper is correct, and much of it holds with no assumptions at
all. Every HT estimator is unbiased when the exposure probabilities are positive, Theorem 4.1 is
an exact identity for the HT estimators, `E ŝe² = Var` whenever all `πᵢⱼ > 0`, and the in-policy
identities of Section 2.2 hold. Under the randomized saturation design `H ⊥ (A, S)`, so
`BIE(a) = n⁻¹∑ᵢ∑ₛ P(Sᵢ = s | Aᵢ = a)[Yᵢ(a,s,1) − Yᵢ(a,s,0)]`.

I found one moderate error, three nits and several remarks:

1. **The dependency range is `2m + 1`, not `2m` (moderate).** Under the paper's own Design
   Mechanism and exposure mapping, two villages three steps apart have correlated exposures.
   Lemma A.1's row count and the CLT's dependency graph `ℬ^{2m}` should be `(Δ + 1)³` (for
   `m = 1`) and `ℬ^{2m+1}`. I prove the corrected row count. The conclusions survive because `Δ`
   is fixed.
2. **Theorem S1's displayed `V̄` is missing square roots (nit).** The statement (tex l.1188) prints
   a product of variances; the proof (l.1252) uses square roots and is correct.
3. **Lemma A.3's count is `4nD³`, not `nD³` (nit).** A constant slip.
4. **Notational slips in the proofs (nit).**

Remarks: Corollary 5.1's `πᵢⱼ > 0` fails for most cells when sublocations have two villages (a
missing caveat; Remark 5.1 covers the case, and the application has `Δ ≈ 20`); the Cauchy–Schwarz
estimator is conservative only asymptotically; Theorem 4.1 needs no assumptions for HT; positivity
excludes singleton clusters and isolated villages. The paper's claim of robustness to
misspecification concerns parametric outcome models; it assumes a correct exposure mapping
throughout.

## Setting as formalized

- Exposures `dᵢ : Ω → Bool × Bool × Bool` on any finite design `D`, with weights `γᵢ(e)` and
  outcomes `Yᵢ(e)`. `htW D d γ y e` is `Ŷᴴᵀ(e; Γ)`, `target γ y e` is `Ȳ(e; Γ)`, `lam` is `Λ`,
  `avar` is the paper's asymptotic covariance, and `seSq` is `ŝe²`. These are built on Causalean's
  Aronow & Samii HT layer (`htMean`, `htVarEst`).
- The saturation design is `Saturation.satDesign` from `Core/Design/SaturationDesign.lean`, and the
  Design Mechanism is `eggerDesign`. A local exposure mapping (`LocalExpo`) has `S` read only
  cluster-mates and `H` read only out-of-cluster close villages. `threshExpo` is eqs. (1)–(2).
  The closeness sets `𝒢ᵢ` need not be symmetric; the row-count bound `depCount_foot_le` takes the
  out-degree and in-degree separately, and `depCount_foot_le_sym` assumes symmetry.
- Asymptotics use the library's growing-degree dependency-graph Stein CLT (`localSum_clt`) and
  Chebyshev bound (`localMean_chebyshev`) on product designs over blocks. `tendsto_cdf_std_htW` is one
  Cramér–Wold direction `w` under an assumed variance floor `Var T_n ≥ σ²/n`, not Eq. (4) for the
  full 8-vector. Its `M_n⁴/n → 0` mildly generalizes the paper's fixed `Δ`;
  `tendsto_cdf_std_htW_sat_of_degree` is the fixed-`Δ` case with `M_n = (Δ + 1)³` discharged.

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Design Mechanism | `P(Aᵢ = 1) = 1/2` | correct | `Saturation.Pr_treat_egger` |
| Eqs. (1)–(2) | threshold `S`, `H` | definitions | `threshExpo` |
| Eq. (3), §2.2 | `DE`, `WIE(a)`, `BIE(a)` displays | correct | `DE_eq`, `WIE_eq`, `BIE_eq` |
| §2.2 under the design | `H ⊥ (A, S)`; `BIE(a)`, `WIE(a)` simplify | correct (remark) | `indep_H_AS`, `indep_H_A`, `BIE_sat`, `WIE_sat` |
| §3.1–3.2 | HT unbiased; `D̂E_ψ`, `ŴIE_ψ`, `B̂IE_ψ` unbiased | correct | `E_htW`, `E_DEhat`, `E_WIEhat`, `E_BIEhat` |
| §3.1 | Hájek error `A_n/B_n` | correct | `hajW_sub_target` |
| Assumptions 1–3 | bounded outcomes, positivity, degree | hypotheses | `hY`, `hπ`, `depCount` bound |
| Assumption 4 | dependence order `m`; "two or more steps apart behave independently" | range is `2m + 1` (finding 1) | `lam_eq_zero_of_disjoint`, `depCount_foot_le`, `depCount_foot_le_sym`; `Range.cov_H0_H5`, `Range.dist_0_5` |
| Theorem 4.1 | `n Cov = n⁻¹ YᵀΛY'` | exact identity, no assumptions (remark) | `Cov_htW`, `Var_htW`, `Var_lin_htW` |
| Theorem 4.2 | consistency and joint CLT | HT linear combinations only | `pr_abs_htW_sub_target_ge_le`, `tendsto_cdf_std_htW`, `tendsto_cdf_std_htW_sat`, `tendsto_cdf_std_htW_sat_of_degree` |
| Eq. (4) | non-degeneracy | hypothesis `hσv` in direction `w` | none |
| Corollary 5.1 | `n ŝe²` consistent, CIs valid | finite core only; caveat for small sublocations (finding 5) | `E_seSq`; `Witness.witness_joint_zero_mates`, `_near` |
| Remark 5.1 | `πᵢⱼ = 0` case | correct; bias formula proved | `E_seSq_bias` |
| §5.1 | `(∑ \|w\| ŝe)²` conservative | asymptotic only (remark) | `coin_E_vhat_lt_var` |
| §5.3 | covariate adjustment | not formalized | none |
| Lemma A.1 | `Δ^{2m}` nonzeros per row | `(Δ + 1)³` for `m = 1` (finding 1) | `Range.lam_0_5_ne_zero`, `lam_eq_zero_of_disjoint`, `depCount_foot_le_sym` |
| Lemma A.2 | Chen & Shao Berry–Esseen (cited) | not formalized; Stein CLT used | none |
| Lemma A.3 | double-sum variance `≤ nD³c̄²σ̄⁴` | constant slip (finding 3) | not formalized; Python check |
| Theorem S1 | `Var ≤ V̄`, CIs conservative | statement typo, proof correct (finding 2) | `var_sum_htW_le_vbar`; `coin_printed_vbar_lt` |

Non-vacuity: `Witness.witness_overlap` (positivity of all eight cells on the four-village
Design Mechanism example), `Witness.witness_joint_pos`, `Witness.witness_clt` (every hypothesis of
`tendsto_cdf_std_htW` holds along a sequence, with `Var = 7/(n + 1)`), `WitnessSat.witness_clt_sat`
(every hypothesis of `tendsto_cdf_std_htW_sat` holds together on the four-village example replicated
`n + 1` times: `πᵢ(e) ≥ 1/9`, at most 8 units meet each footprint, `8⁴/(4(n + 1)) → 0`, and
`Var T_n ≥ (1/6)²/N`), and `coin_positivity`.

## Findings

### 1. The dependency range is `2m + 1`, not `2m` (moderate)

After Assumption 4 the paper says units "separated by two or more steps behave independently",
and Lemma A.1 bounds the nonzeros of each row of `Λ` by `Δ^{2m}`; the CLT proof uses the
dependency graph `1{ℬ^{2m} > 0}`. Under a randomized saturation design this is too short. Village
`i`'s exposure reads the treatments of its neighbours, and those treatments share their
sublocation's saturation draw with every other village there. So two villages whose neighbours
sit in a common third sublocation are dependent.

Counterexample (`DependencyRange.lean`): six villages in sublocations `{0,1}`, `{2,3}`, `{4,5}`,
with `0` close to `2` and `5` close to `3`. In `ℬ`, `0` and `5` are at distance exactly 3
(`dist_0_5`). Under the Design Mechanism `H₀ = A₂` and `H₅ = A₃`, and
`Cov(1{H₀ = 1}, 1{H₅ = 1}) = ½(2/3)² + ½(1/3)² − ¼ = 5/18 − 1/4 = 1/36` (`cov_H0_H5`), so some
`Λ₀₅(e; e') ≠ 0` (`lam_0_5_ne_zero`). Assumption 4 holds here with `m = 1`.

Repair: `Λᵢⱼ = 0` once the sets of clusters met by the two footprints are disjoint
(`lam_eq_zero_of_disjoint`). I prove the row count: if clusters have at most `C` units, each unit
has at most `Δ` close units and each unit is close to at most `Δin` units, then at most
`(1 + Δ)(C + C Δin)` units have footprints that share a cluster with unit `i`'s
(`depCount_foot_le`). For a symmetric closeness relation and a village network of maximum degree
`Δ` this is `(Δ + 1)³` (`depCount_foot_le_sym`), in place of `Δ^{2m} = Δ²`. Theorem 4.2 survives
because `Δ` is fixed; `tendsto_cdf_std_htW_sat_of_degree` proves the CLT with this bound discharged.

### 2. Theorem S1's displayed `V̄` is missing square roots (nit)

The statement (tex l.1188) prints `V̄ = ∑ₑ∑ₑ' |wₑ||wₑ'| avar(e) avar(e')`, which is not an upper
bound on the variance: with one unit, a fair coin, `Y = 1/4` and `w = 𝟙_{(1,1,1)}`, the printed
`V̄ = 1/256` while the variance is `1/16` (`coin_printed_vbar_lt`). The proof (l.1252) uses
`V̄ = (∑ₑ |wₑ| √avar(e))²`, and `Var(∑ₑ wₑ Ŷ(e)) ≤ V̄` holds exactly (`var_sum_htW_le_vbar`). A typo in
the statement.

### 3. Lemma A.3 counts `nD³` tuples where there can be `4nD³` (nit)

The proof counts tuples `(i, j, r, s)` with `i ~ j`, `r ~ s` and one of `i, j` adjacent to one of
`r, s`, and bounds them by `nD³` through the path `i → j → r → s`. There are four choices of which
pair is adjacent, so the bound is `4nD³`. On a cycle with self-loops (`D = 3`) the count is
`39n > 27n` (Python check). The lemma holds with a larger constant. Not formalized.

### 4. Notational slips in the proofs (nit)

The consistency proof writes `Δ²` where the argument gives `Δ^{2m}` (and, by finding 1,
`(Δ + 1)^{2m+1}`). The display for `Var(B_n)` mixes `n⁻¹` and `n⁻²` prefactors.

### 5. Corollary 5.1's hypothesis fails in small sublocations (remark)

Corollary 5.1 assumes `πᵢⱼ(a,s,h; a,s,h) > 0` for all pairs. When a sublocation has two villages,
`Sᵢ` is the mate's treatment, so the mates can never both be in a cell with `a ≠ s`
(`witness_joint_zero_mates`). Likewise mutual close neighbours can never share a cell with
`a ≠ h` (`witness_joint_zero_near`). Remark 5.1 covers this case, and the bias of `ŝe²` is the
sum of the dropped products (`E_seSq_bias`); on the four-village example with `Y = 1` it is
positive. In the application (`Δ ≈ 20`) the case is rare, so this is a missing caveat for small
sublocations. Consistency of `n ŝe²` also needs `πᵢⱼ` bounded below uniformly, since `Ω`
divides by `πᵢⱼ`; under the Design Mechanism with bounded degree this holds whenever `πᵢⱼ > 0`.

### 6. The Cauchy–Schwarz estimator is not conservative in finite samples (remark)

`(ŝe₁ + ŝe₀)²` overestimates the variance only in the limit. On one unit with a fair coin between
cells `(1,1,1)` and `(0,0,1)` and `Y = 1`, `E V̂ = 2 < 4 = Var` (`coin_E_vhat_lt_var`). On the
four-village Design Mechanism example with the contrast `(1,1,1)` versus `(0,0,1)`,
`E V̂ ≈ 6.1 < 38/5 = Var` (Python check). The paper claims only asymptotic validity, so this is a
caveat.

### 7. Theorem 4.1 needs no assumptions for HT (remark)

For the HT estimators, Theorem 4.1 is an exact finite-population identity (`Cov_htW`); the
assumptions are used only for the Hájek linearization.

### 8. Positivity fails for singleton clusters and isolated villages (remark)

If a village has no sublocation-mates, `S` is constant; if it has no close out-of-sublocation
villages, `H` is constant. Either makes some `πᵢ(a, s, h) = 0`, so Assumption 2 excludes such
villages. The paper's data presumably meet this, but the condition is worth stating.

### 9. Misspecification robustness (none)

Contribution (i) says the estimators are robust to model misspecification. This refers to
parametric outcome models; the paper assumes a correctly specified exposure mapping (Section 1),
and nothing here tests that assumption.

## Not formalized

- Theorem 4.2 for the Hájek estimators and the joint 8-vector CLT. The HT linear combinations are
  done (consistency and one Cramér–Wold direction), and the exact Hájek decomposition is proved.
- Corollary 5.1's asymptotic parts (consistency of `n ŝe²` and coverage).
- Lemma A.2 (cited Berry–Esseen bound), Lemma A.3, Section 5.3 (covariate adjustment) and
  Section 6 (data analysis).
