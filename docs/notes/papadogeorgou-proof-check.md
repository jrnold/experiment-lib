# Proof check: Papadogeorgou, Song, Imbens & Mealli, "Causal inference when intervention units and outcome units differ" (arXiv:2507.20231)

Lean: `ExperimentLib/Papers/PapadogeorgouSongImbensMealli/` (namespace
`ExperimentLib.PSIM`). Sorry-free; `#print axioms` on all 180 theorems, lemmas, aliases and
witnesses shows only `propext`, `Classical.choice` and `Quot.sound`. Built by the
`ExperimentLib.Papers.PapadogeorgouSongImbensMealli.+` glob in `lakefile.toml`;
`ExperimentLib.lean` does not import it. `Paper.lean` indexes the numbered results by the
paper's numbering (`Paper.thm_1_b`, `Paper.prop_3`, `Paper.thm_5_counterexample`, ...). Python
mirror: `tests/test_exact_papadogeorgou.py` (exact `Fraction` enumeration of Bernoulli and
completely randomized designs).

Source: arXiv v1, LaTeX source (`~/data/experiment-lib/papers/2507.20231/tex/main.tex`),
licence CC BY-NC-ND 4.0. The paper numbers each environment with its own counter
(`\newtheorem{theorem}{Theorem}`, `\newtheorem{proposition}{Proposition}`, ...), so the results
are Theorems 1–5, Propositions 1–3, Corollary 1, Assumptions 1–2, Definitions 1–6, Remarks 1–3 and
Special Cases 1–12. The text after `\end{document}` (line 3150 on) is dead and was ignored.

## Summary

The all-or-none and stochastic-intervention theory is correct as printed: unbiasedness and the
exact variances (Theorems 1 and 3), the conservative variance estimators (Propositions 1–3, with
equality in Proposition 1 when every pair can be jointly at `a`), the status-quo variance remark,
the consistency theorem for `Ŷ(a)` (Theorem 2) and its Bernoulli corollary (Corollary 1, including
`κ` = number of overlapping pairs).

Three findings:

1. **Theorem 5 (the `+K` estimator) is wrong for `K ≥ 2`.** The weight `ρ_m` counts the ways to
   choose the outside controls with `N^c_m` of the target vector; the count belongs to the source
   vector `w^{*k}`. Counterexample: complete randomization of one treated unit among three, an
   outcome unit connected to one of them, `K = 2`: the printed estimator has mean `(5/3) Y(1)`
   while `E Ȳ^{+2} = Y(1)`. This holds under the reading that `N^c_m` is the control count of the
   argument `w`, which is the paper's own definition, the proof's last display and the form
   Special Cases 11 and 12 specialize. With the source count the estimator is unbiased under the paper's own
   assumptions; for `K = 1` the two weights agree, so Special Cases 11 and 12 stand.
2. **Theorem 4's proof has a false step; the theorem holds.** The proof bounds
   `∑_{w,w'} |r − 1| h h'` by `Γ_{mm'} = E[|r − 1| h h'/(π π')] = ∑ r |r − 1| h h'`, which fails
   where `r < 1`, in particular where `π_{mm'} = 0`. The theorem survives with constant 2:
   `Var Ŷ_h ≤ 2B²(MΔ + κΓ*)/M²`. The negative covariances are bounded by the positive ones because
   the variance of the IPW estimator with outcomes `|Y|` (that is, `M⁻¹ ∑_m |X_m|` when `h ≥ 0`)
   is non-negative.
3. **Two remarks are off (minor).** The prose after Theorem 4 says its correlation condition
   "reverts" to Theorem 2's for point masses; for a point mass `Γ = r|r − 1|`, not `|r − 1|`.
   Remark 3's bound `d_o ≥ N/M` needs every intervention unit to be connected to some outcome unit.

## Setting as formalized

Intervention units `N` and outcome units `M` are finite types; `S : M → Finset N` gives the
intervention sets. A design is a Causalean `FiniteDesign (N → Bool)`. Under B-SUTVA outcomes are
functions on local assignments `Loc S m = ↥(S m) → Bool` (`bsutva_factor` shows the reduction).
`pi1 D S m v` is the implied design (Definition 5) and `pi2` the joint law of two restrictions.
The IPW estimator is `hatY D S g Y` for any real weights `g`: `pt S a` gives `Ŷ(a)`, a stochastic
intervention `h` gives `Ŷ_h`, and `h' − h` gives `τ̂(α, α')`. Positivity is
`Pos D S g : g m v ≠ 0 → π_m(v) ≠ 0`. Consistency results take a sequence `E : ℕ → Exp` of finite
experiments and state convergence in probability. The `+K` estimand is a function of the realized
assignment, averaging over `K`-subsets of its controls (`barYplus`).

## Results

| Paper | Statement | Verdict | Lean |
|---|---|---|---|
| Assumption 1 | B-SUTVA | definition | `BSUTVA`, `bsutva_factor` |
| Definition 5 | implied design `π_𝒮` | definition | `pi1` |
| Definition 6 + display | implementable policies; `Ȳ_h = ∑_w Ȳ(w) g(w)` | correct | `Implementable`, `barY_of_implied` |
| Example after Def. 6 | overlapping all-treated / all-control is not implementable | correct | `not_implementable_conflict` |
| Special Case 9 | Bernoulli allocation is implementable | correct | `bern_implementable` |
| Theorem 1(a) | `Ŷ(a)`, `τ̂^aon`, `τ̂^sq_1`, `τ̂^sq_0` unbiased | correct | `E_hatYa`, `E_tauAon`, `E_tauSq1`, `E_tauSq0` |
| Theorem 1(b) | `Var Ŷ(a)` with `c_mm' = π_∪(a) − ππ'` | correct | `var_hatYa_eq`, `pi2_self_sub_pi1_mul_eq`, `pi2_cst_eq_Pr` |
| Theorem 1(c) | `Cov(Ŷ(0), Ŷ(1))`, `Var τ̂^aon` | correct | `cov_hatYa_eq_and_var_sub` |
| Remark 1 | overlap gives `π_{mm'}(0,1) = 0`; Bernoulli correlation iff overlap | correct | `pi2_cst_false_true_eq_zero_of_mem`, `corr_iff_overlap` |
| Proposition 1 | `V̂[Ŷ(a)]`, `V̂(τ̂^aon)` conservative; equality if all `π_∪(a) > 0` | correct | `var_hatYa_le_E_vhatA`, `E_vhatA_eq_var_hatYa`, `E_covLB_le`, `var_hatYa_sub_le_E_vhatAon` |
| Remark after Prop. 1/2 | same-sign outcomes: drop the third term, still conservative | correct | `trim_conservative` |
| Remark 2 | `Var(τ̂^sq_a − τ^sq_a) = Var Ŷ(1 − a)` | correct | `Var_tauSq1`, `Var_tauSq0` |
| Theorem 2 | consistency of `Ŷ(a)` | correct | `var_hatYa_le`, `hatYa_consistent` |
| Corollary 1 | Bernoulli: `κ` = overlapping pairs; `d_o = o(log M)`, `d_κ = o(log(M²/κ))` suffice | correct | `kappa_bern`, `hatYa_consistent_bern` |
| Remark 3 | `d_o ≥ N/M` | needs covering (finding 3) | `card_le_mul_dO`, `dO_lt_ratio_counterexample` |
| Theorem 3(a) | `Ŷ_h`, `τ̂(α, α')` unbiased | correct | `E_hatY`, `E_hatTau` |
| Theorem 3(b)–(c) | `Var Ŷ_h`, `Var τ̂(α, α')` | correct | `var_hatY_eq`, `var_hatY_sub_eq` |
| Proposition 2 | `E V̂(Ŷ_h) ≥ Var Ŷ_h` | correct | `var_hatY_le_E_vhatStoch` (`vhatStoch_eq`) |
| Proposition 3 | `E V̂(τ̂) ≥ Var τ̂`; all terms needed | correct | `var_hatY_sub_le_E_vhat`, `E_vhat`, `E_vhatNoB`, `E_vhatNoD` |
| Theorem 4 | consistency of `Ŷ_h` | true; proof step false (finding 2) | `var_hatY_le_stoch`, `hatY_consistent`, `gammaMM_bound_counterexample` |
| Prose after Theorem 4 | reverts to Theorem 2 for point masses | wrong (finding 3) | `gamma_pt` |
| Theorem 5 | `+K` estimator unbiased | false for `K ≥ 2` (finding 1) | `plusK_counterexample`, `plusK_unbiased` (corrected) |
| Special Case 11 | `K = 1` weight | correct | `rhoP_eq_rhoC_one` |
| Special Case 12 | CRD `K = 1` weight | correct | Python only |

## Witnesses

`Witness.lean`: three intervention units, two outcome units with `𝒩_0 = {0, 1}` and
`𝒩_1 = {1, 2}`, Bernoulli(1/2). Each outcome unit is connected to two intervention units, the
shared unit correlates the two all-`a` events (`π_∪ = 1/8 ≠ 1/16`, `Witness.corr`; `κ = 2`,
`Witness.kappa`). Theorem 1 and Proposition 1 apply (`Witness.hatYa_unbiased_and_conservative`); the Bernoulli(1/3)
stochastic intervention is implementable and satisfies Theorem 3 and Proposition 2
(`Witness.stoch_unbiased_and_conservative`). For Theorem 5, `crd32_unbiased` (in `PlusK.lean`) takes complete
randomization of two treated among three with the same overlapping sets `{0, 1}` and `{1, 2}`,
proves both assumptions of Theorem 5 (one control on the support; richer local vectors stay
possible) and applies the corrected theorem for every `K`. `plusK_counterexample` checks that its
design (one treated of three) also meets both assumptions. Python adds overlapping checks on
`CRD(5, 2)` and `CRD(6, 3)`.

## Findings

1. **Theorem 5, wrong weights for `K ≥ 2` (major).** The display before Theorem 5 defines
   `ρ_m(w) = [C(N^c, K) π(w)]⁻¹ ∑_k C(N^c − N^c_m, K − k) ∑_{w^{*k}} π(w^{*k})` with `N^c_m` the
   controls of `w`. In the proof (appendix, "For a general `K ≥ 1`"), the factor
   `C(N^c − N^c_m, K − k)` is the number of ways to treat `K − k` controls outside `𝒩_m` when the
   realized local vector is `w^{*k}`, so `N^c_m` is the number of controls of `w^{*k}`, which is
   `k` more than in `w`. The last display re-indexes from `w^{*k}` to `w` but keeps the count.
   Correct weight: `C(N^c − N^c_m(w^{*k}), K − k)` (`rhoC`). Lean: `plusK_unbiased` proves the
   corrected estimator unbiased under a fixed number of controls on the support and the paper's
   positivity condition; `plusK_counterexample` gives `CRD(3, 1)`, `𝒩 = {0}`, `K = 2`: printed
   `ρ(1) = 5`, `ρ(0) = 0`, mean `(5/3) Y(1)`; truth and corrected mean `Y(1)`. Python adds the
   four-unit example (`CRD(4, 2)`, `𝒩 = {0, 1}`, `Y ≡ 1`: printed mean 2, printed `ρ(1,1) = 10`,
   corrected 6) and random checks with `K` up to 3. For `K = 1` the two agree
   (`C(·, 0) = 1`), so Special Cases 11 and 12 are correct.

   Reading caveat: the notation is ambiguous. If `N^c_m` inside the sum is read as the control
   count of `w^{*k}`, the printed display is the corrected weight and is right. That reading does
   not match the paper's definition of `N^c_m` (the controls of the realized vector, just before
   the display), the proof's last display, which keeps the target's count while summing over
   `w^{*k}`, or Special Cases 11 and 12, which are then no longer specializations of it. The
   finding is stated under the paper's reading (`rhoP`'s docstring says so).
2. **Theorem 4, false proof step (moderate; the statement holds).** The proof bounds
   `|Cov(X_m, X_{m'})| ≤ B² ∑_{w,w'} |r − 1| h h'` and then claims
   `∑_{w,w'} |r − 1| h h' ≤ Γ_{mm'}`. Since `Γ_{mm'} = ∑ r|r − 1| h h'`, this fails wherever
   `r < 1`. Counterexample (`gammaMM_bound_counterexample`): two outcome units sharing one unit,
   `h_m = δ_all-treated`, `h_{m'} = δ_none`, `Y ≡ 1`: `Γ_{mm'} = 0`, the left side is 1 and the
   covariance is `−1`. Repair (`var_hatY_le_stoch`): with `X_m = h Y/π`, `|r − 1| = 2(r − 1)⁺ −
   (r − 1)`, `(r − 1)⁺ ≤ r|r − 1|`, and non-negativity of `Var(hatY D S h |Y|)` (the variance of
   `M⁻¹ ∑_m |X_m|`, since `h ≥ 0`) give
   `M² Var Ŷ_h ≤ 2B²(MΔ + κΓ*)`, so the consistency conditions are unchanged (`hatY_consistent`). Needs
   `h ≥ 0`, which stochastic interventions satisfy.
3. **Two remarks (minor).** (a) The paragraph after Theorem 4 says the correlation condition
   "reverts back" to Theorem 2's for point masses. For a point mass at `a`,
   `Γ_{mm'} = r|r − 1|` with `r = π_∪(a)/(π_m(a)π_{m'}(a))` (`gamma_pt`), versus Theorem 2's
   `|r − 1|`; they differ unless `r ∈ {0, 1}`. In the witness, `r = 2`, `Γ = 2`, `|r − 1| = 1`. The
   conditions coincide up to the factor `r ≤ 1/γ`. (b) Remark 3 claims `d_o ≥ N/M`; this holds
   when every intervention unit is in some intervention set (`card_le_mul_dO`) and fails
   otherwise: `dO_lt_ratio_counterexample` takes one outcome unit connected only to the first of
   two intervention units, with `d_o = 1` bounding the set sizes, the covering hypothesis false,
   and `M d_o = 1 < 2 = N`.

Checked and correct, though the text gives little detail: Proposition 1's third term (the Young
bound for pairs with `π_∪(a) = 0`), the equality case, and the same-sign remark; the claim after
Proposition 3 that every term is needed even when outcomes share a sign (`E_vhatNoB`,
`E_vhatNoD` give the exact bias without the `B` or `D` terms; Python gives instances where each
omission is anti-conservative); Corollary 1's derivation (when `κ > 0`, `d_κ ≥ 1` forces
`M²/κ → ∞`).

## Not formalized

- **§3, randomization tests** of the sharp null of no effect: classical Fisher tests on the
  bipartite exposure, nothing new to prove.
- **Special Cases 1–8 and 10**: definitions of estimands and examples (Bernoulli, complete
  randomization, direct and spillover effects, point masses, target exposures, the implementable
  CRD policy). The framework covers them through `hatY`/`barY` with the corresponding `h`.
- **Special Case 12** (complete-randomization `K = 1` weight): a closed form for
  `rhoP` at `K = 1`; checked exactly in Python.
- **§6, the high-speed-rail application** and Appendix C (results under the second-degree graph).

## Modules

- `Setting.lean`: local assignments, `pi1`, `pi2`, `hatY`, `barY`, `pt`, B-SUTVA.
- `Unbiased.lean`: Theorems 1(a) and 3(a), Remark 2, Definition 6 and its example.
- `Variance.lean`: `covK`, Theorems 1(b)–(c) and 3(b)–(c), Remark 1.
- `VarianceEst.lean`: the Proposition 3 estimator for any weights, its exact bias, Propositions
  1–3, the same-sign remark, the trimmed variants.
- `Consistency.lean`: Theorems 2 and 4 (finite bounds and sequences), the Theorem 4 step
  counterexample, `gamma_pt`.
- `Bernoulli.lean`: Bernoulli marginals, Special Case 9, Remark 1 under Bernoulli, Corollary 1,
  Remark 3.
- `PlusK.lean`: the `+K` estimand, printed and corrected weights, Theorem 5 corrected, Special
  Case 11, the `K = 2` counterexample, the overlapping witness `crd32_unbiased`.
- `Witness.lean`: the overlapping-sets witness.
- `Paper.lean`: aliases by paper numbering.

## Verification

- `lake build` (full) succeeds; logs `~/data/experiment-lib/psim-*.log`.
- `#print axioms`: `~/data/experiment-lib/psim-axioms.log` (script `PsimAxioms.lean`
  beside it); all 180 theorems, lemmas and aliases are `[propext, Classical.choice, Quot.sound]`.
- `uv run --no-project --with pytest python -m pytest -q tests/test_exact_papadogeorgou.py`:
  30 passed.

## Licence

CC BY-NC-ND 4.0. The paper is not eligible for formal-papers: the licence is non-commercial and
no-derivatives (NC-ND).
