# Proof check: Shekhar & Howard, "Choosing Online Experiment Designs under Interference in Ads, Recommendations, and Member-Experience Systems" (arXiv:2605.25290)

Lean: `ExperimentLib/Papers/ShekharHoward/` (namespace `ExperimentLib.ShekharHoward`):
`DesignChoice.lean` (Section 4), `Duality.lean` (Theorem 4.2 in general, 2026-12-13, JRN-689),
`Witness.lean` (non-vacuity), `Paper.lean` (the index). Built by
the `ExperimentLib.Papers.ShekharHoward.+` glob. Sorry-free; the aliases use only
`propext`, `Classical.choice` and `Quot.sound`. No Python mirror: the source had none.

Provenance: moved on 2026-12-13 from the budget-splitting project's `prior-work/`
(`PriorWork/ShekharHoward.lean`, `PriorWork/Witness/ShekharHoward.lean`, written 2026-12-11).
Statements are unchanged.

Source: arXiv v1 (24 May 2026, the only version); LaTeX in
`~/data/experiment-lib/papers/2605.25290/src/`. Licence: arXiv non-exclusive
distribution license 1.0 (`formalPapers := .ineligible`). Theorems, propositions and lemmas
share one counter per section (Theorem 4.1, Theorem 4.2, Proposition 4.3, Proposition 4.4,
Theorem 4.5, Lemma B.1); definitions are numbered 1 to 3.

## Summary

Section 4's results are right. Theorem 4.2's equality is Kantorovich–Rubinstein duality; it is
now proved as printed, for all probability measures with finite first moments on a Polish
exposure space, with the supremum attained. Proposition 4.4 holds as an equivalence.

Findings:

1. **Theorem 4.2 holds as printed (no finding; Lean).** Before 2026-12-13 it was proved in
   general only as `≤` (`W1_mem_upperBounds_lipGaps`), with equality only when one measure is a
   Dirac mass (`isGreatest_lipGaps_dirac_right` and `_left`), and was tagged `partialProof`
   (remark). `Duality.lean` now proves the equality for every pair, from TauCeti and PaperLib (see
   "Theorem 4.2 in general" below), and the label is `asStated` with no severity.
2. **Proposition 4.4 is an equivalence (remark; Lean).** For `g₂ < g₁` and `w_g > 0`, `d₂` has
   smaller surrogate risk iff `γ` exceeds the threshold (`surrogate_lt_iff`); the paper states
   only "if".

No errors were found.

## What is formalized

`W1 P Q` is the infimum over couplings of `∫⁻ edist`. Theorem 4.1 in coupling, `W1` and bias forms
(`enorm_integral_sub_le_coupling`, `abs_integral_sub_le_W1`, `abs_bias_le`); Theorem 4.2 in
general (`isGreatest_absLipGaps`, `isGreatest_lipGaps`, `isGreatest_biasGaps`, `W1_eq_iSup`), with
the earlier `≤` and Dirac forms kept, including the adversarial-residual consequence;
Proposition 4.3 (`finiteCatalog_le`,
with `lipschitzWith_sup'` for the remark after it); Proposition 4.4; Theorem 4.5 with eqs. (10)
and (11), exact recovery under the margin and the shortlist certificate (`robustSelector`).
Definitions 2 and 3 are `risk` and `robustRisk`, the latter over finite ambiguity sets and
catalogs, as Theorem 4.5 assumes.

Not formalized: Definition 1 (exposure mappings); Lemma B.1 (no uniformly best design without
componentwise dominance); the empirical sections.

## Theorem 4.2 in general (2026-12-13, JRN-689)

**What was missing.** The source formalization proved Theorem 4.2's `≤` direction for all `P`,
`Q` and equality only for a Dirac mass, because it predated TauCeti's Kantorovich–Rubinstein
duality.

**Upstream used.**

- `TauCeti.wassersteinEDist_one_eq_iSup` (TauCeti
  `MeasureTheory/OptimalTransport/Wasserstein/KantorovichRubinstein.lean`): for probability
  measures with `HasFiniteMoment 1` on a pseudometric space with `OpensMeasurableSpace`,
  `SecondCountableTopology` and `StandardBorelSpace`,
  `wassersteinEDist 1 μ ν = ⨆_{f 1-Lipschitz} ofReal(∫ f dμ − ∫ f dν)`.
- `MeasureTheory.exists_lipschitzWith_one_integral_sub_eq_wassersteinEDist_one` (PaperLib
  `MeasureTheory/OptimalTransport/RubinsteinAttainment.lean`): on a Polish pseudometric Borel space,
  some `1`-Lipschitz `f` attains `(wassersteinEDist 1 μ ν).toReal`. It rests on TauCeti's
  dual attainment (`exists_kantorovichDualValue_eq_of_le_add`), not on KMT or any axiom;
  `scripts/axcheck.sh ShekharHoward` reports only `propext`, `Classical.choice`, `Quot.sound`.

**How the hypotheses were met.**

- *`W1` versus `wassersteinEDist 1`.* The folder's `W1` is the infimum over couplings of
  `∫⁻ edist`; TauCeti's is the infimum of `eLpNorm edist 1 π`. The couplings agree
  (`isCoupling_iff_tauCeti`: `π.map Prod.fst = P` is TauCeti's `π.fst = P`). Mathlib's `eLpNorm`
  is `∞` for a function that is not almost everywhere strongly measurable, so the two costs agree
  only when `edist` is jointly measurable on `M × M`. `W1_le_wassersteinEDist_one` gives `≤` on
  any pseudometric space; `W1_eq_wassersteinEDist_one` gives equality on a second-countable Borel
  space (Mathlib's `measurable_edist`). `W1` was kept, not rebased, so no existing statement
  changed.
- *Space.* The paper states Theorem 4.2 on "the Polish metric space `(M, ρ)`" (the only place the
  uncommented source says Polish). The general results assume `[PseudoMetricSpace M]
  [MeasurableSpace M] [BorelSpace M] [PolishSpace M]`. Polish gives `SecondCountableTopology` and,
  with `BorelSpace`, `StandardBorelSpace`, so TauCeti's hypotheses hold; PaperLib's attainment
  assumes exactly Polish and Borel. The class allows a pseudometric, but a Polish space is T0, so
  this is the paper's metric case. `W1_eq_iSup` keeps TauCeti's weaker hypotheses (second-countable,
  standard Borel, no completeness), as an `ℝ≥0∞` supremum without attainment.
- *Finite first moments.* The paper assumes them for `P` and `Q`. The folder's
  `HasFiniteFirstMoment P` (`∃ x₀, ∫⁻ edist(x, x₀) dP < ∞`) is equivalent to TauCeti's
  `HasFiniteMoment 1 P` (`∃ x, MemLp (edist x ·) 1 P`) on a Borel space
  (`hasFiniteFirstMoment_iff_hasFiniteMoment_one`).
- *`L`.* The paper takes `L > 0`; the Lean statements take `L : ℝ≥0`, so `L = 0` is included.
  `F_L` is the paper's class (all `L`-Lipschitz `r`, no measurability required: Lipschitz
  functions are continuous).

**New declarations** (`Duality.lean`): `isCoupling_iff_tauCeti`, `transportCost_le_eLpNorm`,
`transportCost_eq_eLpNorm`, `W1_le_wassersteinEDist_one`, `W1_eq_wassersteinEDist_one`,
`hasFiniteFirstMoment_iff_hasFiniteMoment_one`, `HasFiniteFirstMoment.hasFiniteMoment_one`,
`W1_eq_iSup`, `lipschitzWith_const_mul_of_one`, `exists_lipschitzWith_integral_sub_eq_W1`,
`isGreatest_lipGaps` (signed gaps), `absLipGaps` and `isGreatest_absLipGaps` (eq. (6) as
printed, with the absolute value), `isGreatest_biasGaps` (the "consequently" part, for `E ≥ 0`).
`Witness.lean` adds `Q = (δ₀ + δ₂)/2` and `witness_minimax_general`, the general theorem on two
non-Dirac measures on `ℝ`.

**Tag changes** (`Paper.lean`). Every "Theorem 4.2" alias goes from `partialProof` with severity
`remark` to `asStated` with no severity: the printed equality is now proved under the printed
hypotheses. New aliases: `thm_4_2` (`isGreatest_absLipGaps`), `thm_4_2_signed`
(`isGreatest_lipGaps`), `thm_4_2_bias` (`isGreatest_biasGaps`), `thm_4_2_iSup` (`W1_eq_iSup`); new
witness `witness_thm_4_2_general`. The existing `thm_4_2_le`, `_dirac_right`, `_dirac_left`,
`thm_4_2_bias_le`, `_bias_dirac_right` and `_bias_dirac_left` keep their names and targets.

## Upstream

TauCeti, which PaperLib brings in, has the full Kantorovich–Rubinstein duality:
`TauCeti.wassersteinEDist_one_eq_iSup` (probability measures with finite first moments on a
second-countable pseudometric space with a standard Borel structure, in particular a Polish
space), with weak duality `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one` and
couplings in `TauCeti/MeasureTheory/OptimalTransport/`. PaperLib's
`MeasureTheory/OptimalTransport/RubinsteinAttainment.lean` adds attainment on Polish spaces. The
source formalization predates this check and defines its own `IsCoupling`, `transportCost` and
`W1`; they are kept so that every statement stays as in the source, and `Duality.lean` proves
that they agree with TauCeti's (above).
