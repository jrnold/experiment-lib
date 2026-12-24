/-
Zero-inflated priors in Deng, Li & Lu (arXiv:1910.03788v2): the Ghidorah posterior (Eqs. (9)–(10))
and the cold-start bounds of §4.3 (Eqs. (12)–(14)).

The prior is `a • δ₀ + b • P₁`: a point mass at zero (the null `H₀`, "practically negligible
effect") and an alternative `P₁` (`H₁`). Write `w = P(H₁ | Δ)` (`postWeight`), `m₁ = E(μ | Δ, H₁)`
and `V₁ = Var(μ | Δ, H₁)`. Then
* Eq. (12): `E(μ | Δ) = w m₁`, so `m₁ ≤ Δ` gives `E(μ | Δ) ≤ w Δ`. Log-concavity of `P₁` does not
  give `m₁ ≤ Δ`; `Symmetric.lean` has the counterexample and the proof for symmetric `P₁`;
* Eq. (13), first line: `Var(μ | Δ) = w V₁ + w(1 − w) m₁²`;
* Eq. (13), second line, is wrong: from `V₁ ≤ v` and `0 ≤ m₁ ≤ Δ` the bound is
  `w v + w(1 − w) Δ²`, not the printed `w v + w³(1 − w) Δ²`. The paper substituted the bound
  `w Δ` for the overall mean `E(μ | Δ)` where the conditional mean `m₁` belongs. With
  `P₁ = Normal(0, 3)`, `v = 1`, `Δ = 4` and prior weights that make `w = 1/2`, the hypotheses hold
  (`m₁ = 3`, `V₁ = 3/4`) but `Var(μ | Δ) = 21/8` exceeds the printed bound `3/2`;
* Eq. (14) inverts the Sellke–Bayarri–Berger bound: printed, the posterior odds of `H₁` are at
  most the prior odds times `−e z log z ≤ 1`, so no data could ever raise `P(H₁)`. With equal
  prior odds, `P₁ = Normal(0, 3)`, `v = 1` and `Δ = 4`, the posterior odds are `e⁶/2 > 1`.
  Sellke, Bayarri & Berger (2001) bound the Bayes factor `B₀₁ ≥ −e z log z`, which gives
  posterior odds at most the prior odds divided by `−e z log z`.

Eqs. (9)–(10) (Ghidorah, a zero, a Gaussian and a Laplace head) are the three-component case of
the same mixture rule: `postE_mix` applied twice.

Eq. (11), the adjusted p-value `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}` (`adjP`), counts the atom at
zero in both probabilities, so under a zero-inflated prior it is at least `2 P(H₀ | Δ)` and can
exceed one (`adjP_ge`, `adjP_gt_one`).
-/
module

public import ExperimentLib.Papers.DengLiLu.Conjugate

@[expose] public section

namespace ExperimentLib
namespace DengLiLu

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {v : ℝ≥0}

lemma marg_dirac (v : ℝ≥0) (Δ : ℝ) : marg (Measure.dirac 0) v Δ = like v 0 Δ := by
  simp [marg, integral_dirac]

lemma postE_dirac (hv : v ≠ 0) (h : ℝ → ℝ) (Δ : ℝ) : postE (Measure.dirac 0) v h Δ = h 0 := by
  simp only [postE, marg_dirac, integral_dirac]
  field_simp [(like_pos hv 0 Δ).ne']

section Mixture

variable {P₁ : Measure ℝ} [IsFiniteMeasure P₁] [NeZero P₁]

lemma marg_zeroMix_ne (hv : v ≠ 0) {a b : ℝ≥0} (hab : 0 < (a : ℝ) + b) (Δ : ℝ) :
    marg (a • Measure.dirac 0 + b • P₁) v Δ ≠ 0 :=
  (marg_mix_pos a b hab (marg_pos hv Δ) (marg_pos hv Δ)).ne'

lemma postWeight_mem (hv : v ≠ 0) (a b : ℝ≥0) (Δ : ℝ) :
    0 ≤ postWeight a b (Measure.dirac 0) P₁ v Δ ∧ postWeight a b (Measure.dirac 0) P₁ v Δ ≤ 1 :=
  postWeight_mem' a b (marg_pos hv Δ) (marg_pos hv Δ)

/-- Eq. (12), identity: `E(μ | Δ) = P(H₁ | Δ) E(μ | Δ, H₁)`. -/
theorem postMean_null_mixture (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) (Δ : ℝ) :
    postMean (a • Measure.dirac 0 + b • P₁) v Δ
      = postWeight a b (Measure.dirac 0) P₁ v Δ * postMean P₁ v Δ := by
  unfold postMean
  rw [postE_mix a b hab (marg_pos hv Δ) (marg_pos hv Δ) (integrable_id_mul_like hv Δ)
    (integrable_id_mul_like hv Δ),
    postE_dirac hv]
  ring

/-- Eq. (12), bound: if `E(μ | Δ, H₁) ≤ Δ` then `E(μ | Δ) ≤ P(H₁ | Δ) Δ`. -/
theorem postMean_null_mixture_le (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) {Δ : ℝ}
    (h1 : postMean P₁ v Δ ≤ Δ) :
    postMean (a • Measure.dirac 0 + b • P₁) v Δ ≤ postWeight a b (Measure.dirac 0) P₁ v Δ * Δ := by
  rw [postMean_null_mixture hv a b hab]
  exact mul_le_mul_of_nonneg_left h1 (postWeight_mem hv a b Δ).1

/-- Eq. (13), first line (law of total variance with a null component):
`Var(μ | Δ) = w V₁ + w(1 − w) m₁²`. -/
theorem postVar_null_mixture (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) (Δ : ℝ) :
    postVar (a • Measure.dirac 0 + b • P₁) v Δ
      = postWeight a b (Measure.dirac 0) P₁ v Δ * postVar P₁ v Δ
        + postWeight a b (Measure.dirac 0) P₁ v Δ * (1 - postWeight a b (Measure.dirac 0) P₁ v Δ)
          * postMean P₁ v Δ ^ 2 := by
  have hsq : ∀ (Q : Measure ℝ) [IsFiniteMeasure Q],
      Integrable (fun μ ↦ μ ^ 2 * like v μ Δ) Q := fun Q _ ↦ by
    simpa using integrable_sq_sub_mul_like (P := Q) hv Δ 0
  rw [postVar_eq hv (marg_zeroMix_ne hv hab Δ), postMean_null_mixture hv a b hab,
    postE_mix a b hab (marg_pos hv Δ) (marg_pos hv Δ) (hsq _) (hsq _), postE_dirac hv,
    postVar_eq hv (marg_pos (P := P₁) hv Δ).ne']
  ring

/-- Eq. (13), corrected bound: `V₁ ≤ v` and `m₁² ≤ Δ²` give `Var(μ | Δ) ≤ w v + w(1 − w) Δ²`. -/
theorem postVar_null_mixture_le (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) {Δ : ℝ}
    (hV : postVar P₁ v Δ ≤ v) (hm : postMean P₁ v Δ ^ 2 ≤ Δ ^ 2) :
    postVar (a • Measure.dirac 0 + b • P₁) v Δ
      ≤ postWeight a b (Measure.dirac 0) P₁ v Δ * v
        + postWeight a b (Measure.dirac 0) P₁ v Δ * (1 - postWeight a b (Measure.dirac 0) P₁ v Δ)
          * Δ ^ 2 := by
  rw [postVar_null_mixture hv a b hab]
  obtain ⟨h0, h1⟩ := postWeight_mem (P₁ := P₁) hv a b Δ
  have hw : 0 ≤ postWeight a b (Measure.dirac 0) P₁ v Δ
      * (1 - postWeight a b (Measure.dirac 0) P₁ v Δ) := mul_nonneg h0 (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left hV h0) (mul_le_mul_of_nonneg_left hm hw)

end Mixture

section Ghidorah

variable {PG PL : Measure ℝ} [IsFiniteMeasure PG] [IsFiniteMeasure PL] [NeZero PG] [NeZero PL]

/-- Eqs. (9)–(10), the Ghidorah posterior. For the prior `a • δ₀ + b • (c • P_G + d • P_L)` (a
zero, a Gaussian and a Laplace head, or any two heads), with `w = P(non-zero | Δ)`,
`u = P(L | Δ, non-zero)`, `p_G = w(1 − u)` and `p_L = w u`:
`E(μ | Δ) = p_G μ̂_G + p_L μ̂_L` and
`Var(μ | Δ) = p_G V_G + p_L V_L + p_G μ̂_G² + p_L μ̂_L² − E(μ | Δ)²`. -/
theorem postMean_and_postVar_ghidorah (hv : v ≠ 0) (a b c d : ℝ≥0) (hab : 0 < (a : ℝ) + b)
    (hcd : 0 < (c : ℝ) + d) (Δ : ℝ) :
    let w := postWeight a b (Measure.dirac 0) (c • PG + d • PL) v Δ
    let u := postWeight c d PG PL v Δ
    postMean (a • Measure.dirac 0 + b • (c • PG + d • PL)) v Δ
        = w * (1 - u) * postMean PG v Δ + w * u * postMean PL v Δ ∧
      postVar (a • Measure.dirac 0 + b • (c • PG + d • PL)) v Δ
        = w * (1 - u) * postVar PG v Δ + w * u * postVar PL v Δ
          + w * (1 - u) * postMean PG v Δ ^ 2 + w * u * postMean PL v Δ ^ 2
          - postMean (a • Measure.dirac 0 + b • (c • PG + d • PL)) v Δ ^ 2 := by
  intro w u
  have mQ : 0 < marg (c • PG + d • PL) v Δ :=
    marg_mix_pos c d hcd (marg_pos hv Δ) (marg_pos hv Δ)
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) v Δ := marg_pos hv Δ
  have mP := marg_mix_pos a b hab m0 mQ
  have hsq : ∀ (Q : Measure ℝ) [IsFiniteMeasure Q],
      Integrable (fun μ ↦ μ ^ 2 * like v μ Δ) Q := fun Q _ ↦ by
    simpa using integrable_sq_sub_mul_like (P := Q) hv Δ 0
  have hmean : postMean (a • Measure.dirac 0 + b • (c • PG + d • PL)) v Δ
      = w * (1 - u) * postMean PG v Δ + w * u * postMean PL v Δ := by
    unfold postMean
    rw [postE_mix a b hab m0 mQ (integrable_id_mul_like hv Δ) (integrable_id_mul_like hv Δ),
      postE_dirac hv,
      postE_mix c d hcd (marg_pos hv Δ) (marg_pos hv Δ) (integrable_id_mul_like hv Δ)
        (integrable_id_mul_like hv Δ)]
    ring
  refine ⟨hmean, ?_⟩
  rw [postVar_eq hv mP.ne', postVar_eq hv (marg_pos (P := PG) hv Δ).ne',
    postVar_eq hv (marg_pos (P := PL) hv Δ).ne',
    postE_mix a b hab m0 mQ (hsq _) (hsq _), postE_dirac hv,
    postE_mix c d hcd (marg_pos hv Δ) (marg_pos hv Δ) (hsq _) (hsq _)]
  ring

end Ghidorah

/-! ### The counterexamples -/

/-- The paper's printed bound in Eq. (13): `w v + w³(1 − w) Δ²`. -/
noncomputable def printedVarBound (w v Δ : ℝ) : ℝ := w * v + w ^ 3 * (1 - w) * Δ ^ 2

/-- The alternative `H₁ : μ ~ Normal(0, 3)` (log-concave, symmetric, unimodal at zero). -/
noncomputable abbrev altPrior : Measure ℝ := gaussianReal 0 3

lemma marg_alt : marg altPrior 1 4 = gaussianPDFReal 0 4 4 := by
  rw [marg_gauss (by norm_num) one_ne_zero]; norm_num

lemma postMean_alt : postMean altPrior 1 4 = 3 := by
  rw [postMean_gauss (by norm_num) one_ne_zero, postMeanG]; norm_num

lemma postVar_alt : postVar altPrior 1 4 = 3 / 4 := by
  rw [postVar_gauss (by norm_num) one_ne_zero, postVarG]; norm_num

/-- Prior weights `a = m₁/(m₀ + m₁)` on the null, `b = m₀/(m₀ + m₁)` on the alternative
(`mᵢ` the marginal densities at `Δ = 4`), chosen so that `P(H₁ | Δ = 4) = 1/2`. -/
noncomputable def wNull : ℝ≥0 :=
  Real.toNNReal (marg altPrior 1 4 / (marg (Measure.dirac 0) 1 4 + marg altPrior 1 4))

/-- See `wNull`. -/
noncomputable def wAlt : ℝ≥0 :=
  Real.toNNReal (marg (Measure.dirac 0) 1 4 / (marg (Measure.dirac 0) 1 4 + marg altPrior 1 4))

lemma wNull_add_wAlt : (wNull : ℝ) + wAlt = 1 := by
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 4 := marg_pos one_ne_zero 4
  have m1 : 0 < marg altPrior 1 4 := marg_pos one_ne_zero 4
  unfold wNull wAlt
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  field_simp; ring

lemma postWeight_half : postWeight wNull wAlt (Measure.dirac 0) altPrior 1 4 = 1 / 2 := by
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 4 := marg_pos one_ne_zero 4
  have m1 : 0 < marg altPrior 1 4 := marg_pos one_ne_zero 4
  unfold postWeight wNull wAlt
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  field_simp; ring

/-- Eq. (13), counterexample: with `P(H₁ | Δ) = 1/2`, `E(μ | Δ, H₁) = 3 ≤ Δ = 4` and
`Var(μ | Δ, H₁) = 3/4 ≤ v = 1`, the posterior variance is `21/8`, above the printed bound `3/2`
and below the corrected bound `9/2`. -/
theorem printedVarBound_counterexample :
    postMean altPrior 1 4 = 3 ∧ postVar altPrior 1 4 = 3 / 4 ∧
    postWeight wNull wAlt (Measure.dirac 0) altPrior 1 4 = 1 / 2 ∧
    postVar (wNull • Measure.dirac 0 + wAlt • altPrior) 1 4 = 21 / 8 ∧
    printedVarBound (1 / 2) 1 4 = 3 / 2 ∧
    printedVarBound (1 / 2) 1 4 < postVar (wNull • Measure.dirac 0 + wAlt • altPrior) 1 4 ∧
    postVar (wNull • Measure.dirac 0 + wAlt • altPrior) 1 4 ≤ 1 / 2 * 1 + 1 / 2 * (1 - 1 / 2) * 4
      ^ 2 := by
  have hab : 0 < (wNull : ℝ) + wAlt := by rw [wNull_add_wAlt]; norm_num
  have hV : postVar (wNull • Measure.dirac 0 + wAlt • altPrior) 1 4 = 21 / 8 := by
    rw [postVar_null_mixture one_ne_zero _ _ hab, postWeight_half, postVar_alt, postMean_alt]
    norm_num
  refine ⟨postMean_alt, postVar_alt, postWeight_half, hV, by norm_num [printedVarBound], ?_, ?_⟩
  · rw [hV]; norm_num [printedVarBound]
  · rw [hV]; norm_num

/-- The corrected bound of Eq. (13) as a function of `w = P(H₁ | Δ)`: `w v + w(1 − w) Δ²`. -/
noncomputable def varBound (w v Δ : ℝ) : ℝ := w * v + w * (1 - w) * Δ ^ 2

/-- §4.3 plugs an upper bound for `P(H₁ | Δ)` (from Eq. (14)) into Eq. (13). That does not bound
the variance, because `w v + w(1 − w) Δ²` is not monotone in `w`: it decreases once
`w > 1/2 + v/(2Δ²)`. In the Eq. (13) example (`w = 1/2`, `Var(μ | Δ) = 21/8`) the upper bound
`w̄ = 1 ≥ w` gives `1 < 21/8`. This `w̄` is not the paper's; `plugIn_counterexample` (`PlugIn.lean`)
uses the value from Eq. (14). -/
theorem varBound_not_mono :
    postWeight wNull wAlt (Measure.dirac 0) altPrior 1 4 ≤ 1 ∧ varBound 1 1 4 = 1 ∧
      varBound 1 1 4 < postVar (wNull • Measure.dirac 0 + wAlt • altPrior) 1 4 ∧
      varBound 1 1 4 < varBound (1 / 2) 1 4 := by
  obtain ⟨-, -, hw, hV, -⟩ := printedVarBound_counterexample
  refine ⟨by rw [hw]; norm_num, by norm_num [varBound], ?_, by norm_num [varBound]⟩
  rw [hV]; norm_num [varBound]

/-- `−e z log z ≤ 1` for every `z ∈ [0, 1]`. -/
lemma neg_e_mul_log_le_one {z : ℝ} (hz0 : 0 ≤ z) : -(rexp 1 * z * Real.log z) ≤ 1 := by
  rcases hz0.lt_or_eq with hz | hz
  · have he : 0 < rexp 1 * z := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (rexp 1 * z) by positivity)
    rw [Real.log_div one_ne_zero he.ne', Real.log_one, Real.log_mul (exp_pos 1).ne' hz.ne',
      Real.log_exp] at h
    have h2 : -Real.log z ≤ 1 / (rexp 1 * z) := by linarith
    have := mul_le_mul_of_nonneg_left h2 he.le
    rw [mul_one_div_cancel he.ne'] at this
    linarith
  · subst hz; simp

/-- The marginal-density ratio `m₁(4)/m₀(4) = e⁶/2` (alternative `Normal(0, 3)` against the
null, `v = 1`). -/
lemma bayesFactor_alt : marg altPrior 1 4 / marg (Measure.dirac 0) 1 4 = rexp 6 / 2 := by
  rw [marg_alt, marg_dirac]
  simp only [gaussianPDFReal, like]
  have h8 : √(2 * π * ((4 : ℝ≥0) : ℝ)) = 2 * √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
    rw [show (2 : ℝ) * π * ((4 : ℝ≥0) : ℝ) = 2 ^ 2 * (2 * π * ((1 : ℝ≥0) : ℝ)) by
      push_cast; ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [h8]
  have hs : 0 < √(2 * π * ((1 : ℝ≥0) : ℝ)) := by positivity
  have he : rexp (-(4 - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ)))
      = rexp 6 * rexp (-(4 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    rw [← exp_add]; congr 1; push_cast; norm_num
  rw [he]
  field_simp

/-- Eq. (14), the inverted Sellke–Bayarri–Berger bound. With equal prior odds the printed bound
says the posterior odds of `H₁` are at most `−e z log z ≤ 1` for every p-value `z ∈ [0, 1]`;
under the alternative `Normal(0, 3)`, `v = 1` and `Δ = 4`, they are `e⁶/2 > 1`. -/
theorem postOdds_gt_printed_sbb_bound (z : ℝ) (hz0 : 0 ≤ z) :
    let w := postWeight (1 / 2) (1 / 2) (Measure.dirac 0) altPrior 1 4
    w / (1 - w) = rexp 6 / 2 ∧
      (1 / 2) / (1 - 1 / 2) * -(rexp 1 * z * Real.log z) < w / (1 - w) := by
  intro w
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 4 := marg_pos one_ne_zero 4
  have m1 : 0 < marg altPrior 1 4 := marg_pos one_ne_zero 4
  have hodds : w / (1 - w) = rexp 6 / 2 := by
    rw [← bayesFactor_alt]
    have hw : w = marg altPrior 1 4 / (marg (Measure.dirac 0) 1 4 + marg altPrior 1 4) := by
      simp only [w, postWeight]; push_cast; field_simp
    have h1w : 1 - w
        = marg (Measure.dirac 0) 1 4 / (marg (Measure.dirac 0) 1 4 + marg altPrior 1 4) := by
      rw [hw]; field_simp; ring
    rw [h1w, hw]; field_simp
  refine ⟨hodds, ?_⟩
  rw [hodds]
  have h1 := neg_e_mul_log_le_one hz0
  have h7 : (7 : ℝ) ≤ rexp 6 := by linarith [add_one_le_exp (6 : ℝ)]
  norm_num
  linarith

/-! ### The adjusted p-value, Eq. (11) -/

/-- Eq. (11), the adjusted p-value `2 min{P(μ ≥ 0 | Δ), P(μ ≤ 0 | Δ)}`. -/
noncomputable def adjP (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) : ℝ :=
  2 * min (postE P v ((Set.Ici 0).indicator 1) Δ) (postE P v ((Set.Iic 0).indicator 1) Δ)

lemma integrable_indicator_mul_like {P : Measure ℝ} [IsFiniteMeasure P] (v : ℝ≥0) (Δ : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    Integrable (fun μ ↦ S.indicator (1 : ℝ → ℝ) μ * like v μ Δ) P := by
  refine ((integrable_like (P := P) v Δ).indicator hS).congr (ae_of_all _ fun μ ↦ ?_)
  by_cases h : μ ∈ S <;> simp [h]

lemma postE_indicator_nonneg (P : Measure ℝ) (v : ℝ≥0) (Δ : ℝ) (S : Set ℝ) :
    0 ≤ postE P v (S.indicator 1) Δ := by
  unfold postE marg
  refine div_nonneg (integral_nonneg fun μ ↦ mul_nonneg ?_ (like_nonneg v μ Δ))
    (integral_nonneg fun μ ↦ like_nonneg v μ Δ)
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) μ

section AdjP

variable {P₁ : Measure ℝ} [IsFiniteMeasure P₁] [NeZero P₁]

/-- Under a zero-inflated prior every event containing `0` has posterior probability at least
`P(H₀ | Δ) = 1 − w`. -/
lemma postE_indicator_ge (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) (Δ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (h0 : (0 : ℝ) ∈ S) :
    1 - postWeight a b (Measure.dirac 0) P₁ v Δ
      ≤ postE (a • Measure.dirac 0 + b • P₁) v (S.indicator 1) Δ := by
  rw [postE_mix a b hab (marg_pos hv Δ) (marg_pos hv Δ) (integrable_indicator_mul_like v Δ hS)
    (integrable_indicator_mul_like v Δ hS), postE_dirac hv]
  have h1 : S.indicator (1 : ℝ → ℝ) 0 = 1 := by simp [h0]
  rw [h1]
  have := mul_nonneg (postWeight_mem (P₁ := P₁) hv a b Δ).1 (postE_indicator_nonneg P₁ v Δ S)
  linarith

/-- Eq. (11) under a zero-inflated prior: the adjusted p-value is at least `2 P(H₀ | Δ)`, because
the atom at zero is counted in both `P(μ ≥ 0 | Δ)` and `P(μ ≤ 0 | Δ)`. It exceeds one whenever
`P(H₀ | Δ) > 1/2`. -/
theorem adjP_ge (hv : v ≠ 0) (a b : ℝ≥0) (hab : 0 < (a : ℝ) + b) (Δ : ℝ) :
    2 * (1 - postWeight a b (Measure.dirac 0) P₁ v Δ)
      ≤ adjP (a • Measure.dirac 0 + b • P₁) v Δ := by
  unfold adjP
  have h1 := postE_indicator_ge (P₁ := P₁) hv a b hab Δ measurableSet_Ici
    (Set.mem_Ici.mpr le_rfl)
  have h2 := postE_indicator_ge (P₁ := P₁) hv a b hab Δ measurableSet_Iic
    (Set.mem_Iic.mpr le_rfl)
  have := le_min h1 h2
  linarith

end AdjP

/-- The marginal-density ratio at `Δ = 0`: `m₁(0) = m₀(0)/2` (alternative `Normal(0, 3)`,
`v = 1`). -/
lemma marg_alt_zero : marg altPrior 1 0 = marg (Measure.dirac 0) 1 0 / 2 := by
  have h : marg altPrior 1 0 = gaussianPDFReal 0 4 0 := by
    rw [marg_gauss (by norm_num) one_ne_zero]; norm_num
  rw [h, marg_dirac]
  simp only [gaussianPDFReal, like]
  have h8 : √(2 * π * ((4 : ℝ≥0) : ℝ)) = 2 * √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
    rw [show (2 : ℝ) * π * ((4 : ℝ≥0) : ℝ) = 2 ^ 2 * (2 * π * ((1 : ℝ≥0) : ℝ)) by
      push_cast; ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have e4 : rexp (-(0 - 0) ^ 2 / (2 * ((4 : ℝ≥0) : ℝ))) = 1 := by simp
  have e1 : rexp (-(0 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) = 1 := by simp
  rw [h8, e4, e1, mul_inv]
  ring

/-- Eq. (11) can exceed one. With the prior `½ δ₀ + ½ Normal(0, 3)`, `v = 1` and `Δ = 0`,
`P(H₁ | Δ) = 1/3` and the adjusted p-value is at least `4/3` (its value is `5/3`). -/
theorem adjP_gt_one :
    postWeight (1 / 2) (1 / 2) (Measure.dirac 0) altPrior 1 0 = 1 / 3 ∧
      (4 / 3 : ℝ) ≤ adjP ((1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • altPrior) 1 0 := by
  have m0 : 0 < marg (Measure.dirac (0 : ℝ)) 1 0 := marg_pos one_ne_zero 0
  have hw : postWeight (1 / 2) (1 / 2) (Measure.dirac 0) altPrior 1 0 = 1 / 3 := by
    unfold postWeight
    rw [marg_alt_zero]; push_cast; field_simp; norm_num
  refine ⟨hw, ?_⟩
  have := adjP_ge (P₁ := altPrior) (v := 1) one_ne_zero (1 / 2) (1 / 2) (by norm_num) 0
  rw [hw] at this
  linarith

end DengLiLu
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.DengLiLu

@[deprecated (since := "2026-12-13")] alias eq_12 := postMean_null_mixture
@[deprecated (since := "2026-12-13")] alias eq_12_bound := postMean_null_mixture_le
@[deprecated (since := "2026-12-13")] alias eq_13 := postVar_null_mixture
@[deprecated (since := "2026-12-13")] alias eq_13_corrected := postVar_null_mixture_le
@[deprecated (since := "2026-12-13")] alias eq_9_10 := postMean_and_postVar_ghidorah
@[deprecated (since := "2026-12-13")] alias eq_13_counterexample := printedVarBound_counterexample
@[deprecated (since := "2026-12-13")] alias eq_14_inverted := postOdds_gt_printed_sbb_bound

end ExperimentLib.DengLiLu
