module

public import PaperLib.Statistics.SurveySampling.BlockDesign
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

/-!
# The leftover-traffic correction for viewer-side experiments

Su and Duan [su2024egocluster] set aside a reserve `P^R`, a simple random sample of the
ego-cluster traffic `P²` (`n_E` units), and run a viewer-side experiment on the reserve and the
leftover traffic `P¹` (`n_1` units). Their Equations (8) and (9) post-stratify each arm's mean,
`Mean = w Mean(reserve) + (1 − w) Mean(leftover)` with `w = n_E/(n_E + n_1)`; Equations (11) and
(12) give `Var = w² Var(reserve) + (1 − w)² Var(leftover)`, and Equation (13) the delta-method
variance of the relative lift, `Var_T/(Mean_C² n_T) + Mean_T² Var_C/(Mean_C⁴ n_C)`.

The post-stratified mean is unbiased for the population mean, and (11) is the variance of the
post-stratified mean when `Var(·)` is the variance of a stratum mean. Equation (13) understates
the variance under both readings of `Var(·)`: it divides the variance of the mean by `n_T` again,
or, with unit-level variances, it replaces `w² σ_R²/n_R + (1 − w)² σ_L²/n_L` by the smaller
`(w² σ_R² + (1 − w)² σ_L²)/(n_R + n_L)`.

## Main definitions

* `postStrat`: the post-stratified combination of Equations (8) and (9).
* `sampleMean`: the mean of a sample of planned size `m`.
* `varPS`, `paperVarPS`: the variance of a post-stratified mean of independent units, and the
  printed (11) with unit-level variances.
* `varRatio`, `paperVarRatio`: the delta-method variance of `Mean_T / Mean_C − 1`, and the
  printed (13).

## Main results

* `integral_postStratMean`, `integral_postStratMean_popShare`: Equations (8) and (9) are
  unbiased for the population mean.
* `variance_postStrat`: Equations (11) and (12) for independent stratum means.
* `varPostStrat_eq`: the variance of the post-stratified mean of independent units.
* `paperVarRatio_lt_varRatio`, `paperVarRatio_lt_of_varOfMean`: Equation (13) understates it.

## References

* [su2024egocluster]
* [cochran1977]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ExperimentLib.SuDuan

/-- The post-stratified combination `w a + (1 − w) b` of Equations (8) and (9): `a` is the
reserve mean, `b` the leftover mean, `w = n_E/(n_E + n_1)` the reserve weight. -/
def postStrat (w a b : ℝ) : ℝ := w * a + (1 - w) * b

/-- The mean `(∑_{i ∈ S} y i)/m` of `y` over a sample `S` of planned size `m`. -/
noncomputable def sampleMean {U : Type*} (y : U → ℝ) (m : ℕ) (S : Finset U) : ℝ :=
  (∑ i ∈ S, y i) / m

/-- The mean of a uniformly random `m`-subset is unbiased for the population mean. -/
theorem integral_sampleMean_uniformSubset {U : Type*} [Fintype U] {m : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ Fintype.card U) (y : U → ℝ) :
    ∫ S, sampleMean y m S ∂(uniformSubsetMeasure U m) = (∑ u, y u) / Fintype.card U := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp only [sampleMean]
  have h : ∫ S, (∑ i ∈ S, y i) ∂(uniformSubsetMeasure U m) =
      ((m : ℝ) / (Fintype.card U : ℝ)) * ∑ u, y u :=
    integral_sampleTotal_uniformSubsetMeasure hm1 hmN y
  rw [integral_div, h]
  field_simp

/-- **Equations (8) and (9) are unbiased.** If the treated (or control) reserve units are a
uniformly random `m`-subset `S` of the ego-cluster traffic `E` and the treated leftover units a
uniformly random `k`-subset `T` of the leftover traffic `L`, the post-stratified mean has
expectation `w ȳ_E + (1 − w) ȳ_L`, whatever the joint law of `S` and `T`. -/
theorem integral_postStratMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E L : Type*} [Fintype E] [Fintype L] {m k : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ Fintype.card E) (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card L)
    {S : Ω → Finset E} {T : Ω → Finset L} (hS : Measurable S) (hT : Measurable T)
    (hSlaw : P.map S = uniformSubsetMeasure E m) (hTlaw : P.map T = uniformSubsetMeasure L k)
    (yE : E → ℝ) (yL : L → ℝ) (w : ℝ) :
    ∫ ω, postStrat w (sampleMean yE m (S ω)) (sampleMean yL k (T ω)) ∂P =
      postStrat w ((∑ u, yE u) / Fintype.card E) ((∑ u, yL u) / Fintype.card L) := by
  have hSi : ∫ ω, sampleMean yE m (S ω) ∂P = (∑ u, yE u) / Fintype.card E := by
    rw [← integral_map hS.aemeasurable
      (measurable_of_countable (sampleMean yE m)).aestronglyMeasurable, hSlaw,
      integral_sampleMean_uniformSubset hm1 hmN]
  have hTi : ∫ ω, sampleMean yL k (T ω) ∂P = (∑ u, yL u) / Fintype.card L := by
    rw [← integral_map hT.aemeasurable
      (measurable_of_countable (sampleMean yL k)).aestronglyMeasurable, hTlaw,
      integral_sampleMean_uniformSubset hk1 hkN]
  have hSint : Integrable (fun ω => sampleMean yE m (S ω)) P := by
    have := isProbabilityMeasure_uniformSubsetMeasure (U := E) hmN
    have : Integrable (sampleMean yE m) (P.map S) := by rw [hSlaw]; exact Integrable.of_finite
    exact (integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable hS.aemeasurable).1 this
  have hTint : Integrable (fun ω => sampleMean yL k (T ω)) P := by
    have := isProbabilityMeasure_uniformSubsetMeasure (U := L) hkN
    have : Integrable (sampleMean yL k) (P.map T) := by rw [hTlaw]; exact Integrable.of_finite
    exact (integrable_map_measure
      (measurable_of_countable _).aestronglyMeasurable hT.aemeasurable).1 this
  simp only [postStrat]
  rw [integral_add (hSint.const_mul w) (hTint.const_mul (1 - w)), integral_const_mul,
    integral_const_mul, hSi, hTi]

/-- **Equations (8) and (9) with the paper's weights.** With `w = n_E/(n_E + n_1)` the
post-stratified mean is unbiased for the mean over the whole population `E ⊕ L`. -/
theorem integral_postStratMean_popShare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E L : Type*} [Fintype E] [Fintype L] {m k : ℕ} (hm1 : 1 ≤ m)
    (hmN : m ≤ Fintype.card E) (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card L)
    {S : Ω → Finset E} {T : Ω → Finset L} (hS : Measurable S) (hT : Measurable T)
    (hSlaw : P.map S = uniformSubsetMeasure E m) (hTlaw : P.map T = uniformSubsetMeasure L k)
    (yE : E → ℝ) (yL : L → ℝ) :
    ∫ ω, postStrat ((Fintype.card E : ℝ) / (Fintype.card E + Fintype.card L))
        (sampleMean yE m (S ω)) (sampleMean yL k (T ω)) ∂P =
      (∑ u : E ⊕ L, Sum.elim yE yL u) / Fintype.card (E ⊕ L) := by
  rw [integral_postStratMean hm1 hmN hk1 hkN hS hT hSlaw hTlaw]
  have hE : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card E ≠ 0)
  have hL : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card L ≠ 0)
  have hEL : (Fintype.card E : ℝ) + Fintype.card L ≠ 0 := by positivity
  rw [Fintype.sum_sum_type, Fintype.card_sum]
  simp only [postStrat, Sum.elim_inl, Sum.elim_inr, Nat.cast_add]
  field_simp
  ring

/-- **Equations (11) and (12)**, reading `Var(reserve)` and `Var(leftover)` as the variances of
the stratum means: for independent square-integrable stratum means,
`Var(w X_R + (1 − w) X_L) = w² Var X_R + (1 − w)² Var X_L`. -/
theorem variance_postStrat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {XR XL : Ω → ℝ}
    (hR : MemLp XR 2 P) (hL : MemLp XL 2 P) (hind : XR ⟂ᵢ[P] XL) (w : ℝ) :
    variance (fun ω => postStrat w (XR ω) (XL ω)) P =
      w ^ 2 * variance XR P + (1 - w) ^ 2 * variance XL P := by
  have hind' : (fun ω => w * XR ω) ⟂ᵢ[P] (fun ω => (1 - w) * XL ω) :=
    hind.comp (measurable_const_mul w) (measurable_const_mul (1 - w))
  simp only [postStrat]
  rw [IndepFun.variance_fun_add (hR.const_mul w) (hL.const_mul (1 - w)) hind',
    variance_const_mul, variance_const_mul]

/-- The variance `w² σ_R²/n_R + (1 − w)² σ_L²/n_L` of a post-stratified mean of `n_R`
independent reserve units of variance `σ_R²` and `n_L` leftover units of variance `σ_L²`. -/
noncomputable def varPS (w sR2 sL2 nR nL : ℝ) : ℝ :=
  w ^ 2 * sR2 / nR + (1 - w) ^ 2 * sL2 / nL

/-- Equation (11) as printed, with `Var(reserve)` and `Var(leftover)` read as the unit-level
variances `σ_R²` and `σ_L²`. -/
def paperVarPS (w sR2 sL2 : ℝ) : ℝ :=
  w ^ 2 * sR2 + (1 - w) ^ 2 * sL2

/-- **The variance of the post-stratified mean.** If the reserve units `Z (inl i)` and the
leftover units `Z (inr j)` of one arm are pairwise independent and square-integrable with
variances `σ_R²` and `σ_L²`, the post-stratified mean of Equation (8) has variance
`w² σ_R²/n_R + (1 − w)² σ_L²/n_L`. -/
theorem varPostStrat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ιR ιL : Type*}
    [Fintype ιR] [Fintype ιL] {Z : ιR ⊕ ιL → Ω → ℝ} (hZ : ∀ u, MemLp (Z u) 2 P)
    (hind : Pairwise fun u v => Z u ⟂ᵢ[P] Z v) {sR2 sL2 : ℝ}
    (hR : ∀ i, variance (Z (Sum.inl i)) P = sR2) (hL : ∀ j, variance (Z (Sum.inr j)) P = sL2)
    (w : ℝ) :
    variance (fun ω => postStrat w ((∑ i, Z (Sum.inl i) ω) / Fintype.card ιR)
        ((∑ j, Z (Sum.inr j) ω) / Fintype.card ιL)) P =
      varPS w sR2 sL2 (Fintype.card ιR) (Fintype.card ιL) := by
  set c : ιR ⊕ ιL → ℝ := Sum.elim (fun _ => w / Fintype.card ιR)
    (fun _ => (1 - w) / Fintype.card ιL) with hc
  have hfun : (fun ω => postStrat w ((∑ i, Z (Sum.inl i) ω) / Fintype.card ιR)
        ((∑ j, Z (Sum.inr j) ω) / Fintype.card ιL)) =
      ∑ u ∈ (univ : Finset (ιR ⊕ ιL)), fun ω => c u * Z u ω := by
    funext ω
    simp only [Finset.sum_apply, Fintype.sum_sum_type, hc, Sum.elim_inl, Sum.elim_inr,
      postStrat, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring
  rw [hfun, IndepFun.variance_sum (fun u _ => (hZ u).const_mul (c u))
    (fun u _ v _ huv => (hind huv).comp (measurable_const_mul _) (measurable_const_mul _))]
  simp only [variance_const_mul, Fintype.sum_sum_type, hc, Sum.elim_inl, Sum.elim_inr, hR, hL,
    Finset.sum_const, card_univ, nsmul_eq_mul, varPS]
  rcases Nat.eq_zero_or_pos (Fintype.card ιR) with hr | hr <;>
    rcases Nat.eq_zero_or_pos (Fintype.card ιL) with hl | hl
  · simp [hr, hl]
  · have : (Fintype.card ιL : ℝ) ≠ 0 := by positivity
    simp [hr]; field_simp
  · have : (Fintype.card ιR : ℝ) ≠ 0 := by positivity
    simp [hl]; field_simp
  · have : (Fintype.card ιR : ℝ) ≠ 0 := by positivity
    have : (Fintype.card ιL : ℝ) ≠ 0 := by positivity
    field_simp

/-- The first-order delta-method variance of `Mean_T / Mean_C − 1` for independent arms, from the
variances `VT` and `VC` of the arm estimates and their means `mT` and `mC`. -/
noncomputable def varRatio (VT VC mT mC : ℝ) : ℝ :=
  VT / mC ^ 2 + mT ^ 2 * VC / mC ^ 4

/-- Equation (13) as printed: `Var_T/(Mean_C² n_T) + Mean_T² Var_C/(Mean_C⁴ n_C)`. -/
noncomputable def paperVarRatio (varT varC nT nC mT mC : ℝ) : ℝ :=
  varT / (mC ^ 2 * nT) + mT ^ 2 * varC / (mC ^ 4 * nC)

/-- With unit-level variances, `(a + b)/(n_R + n_L) ≤ a/n_R + b/n_L`, strictly if `a + b > 0`. -/
theorem paperVarPS_div_le_varPS {w sR2 sL2 nR nL : ℝ} (hsR : 0 ≤ sR2) (hsL : 0 ≤ sL2)
    (hnR : 0 < nR) (hnL : 0 < nL) : paperVarPS w sR2 sL2 / (nR + nL) ≤ varPS w sR2 sL2 nR nL ∧
      (0 < paperVarPS w sR2 sL2 → paperVarPS w sR2 sL2 / (nR + nL) < varPS w sR2 sL2 nR nL) := by
  have ha : 0 ≤ w ^ 2 * sR2 := by positivity
  have hb : 0 ≤ (1 - w) ^ 2 * sL2 := by positivity
  have h1 : w ^ 2 * sR2 / (nR + nL) ≤ w ^ 2 * sR2 / nR :=
    div_le_div_of_nonneg_left ha hnR (by linarith)
  have h2 : (1 - w) ^ 2 * sL2 / (nR + nL) ≤ (1 - w) ^ 2 * sL2 / nL :=
    div_le_div_of_nonneg_left hb hnL (by linarith)
  simp only [paperVarPS, varPS, add_div]
  refine ⟨by linarith, fun hpos => ?_⟩
  rcases (show 0 < w ^ 2 * sR2 ∨ 0 < (1 - w) ^ 2 * sL2 by
    by_contra h; push Not at h; linarith) with h | h
  · have : w ^ 2 * sR2 / (nR + nL) < w ^ 2 * sR2 / nR :=
      div_lt_div_of_pos_left h hnR (by linarith)
    linarith
  · have : (1 - w) ^ 2 * sL2 / (nR + nL) < (1 - w) ^ 2 * sL2 / nL :=
      div_lt_div_of_pos_left h hnL (by linarith)
    linarith

/-- **Equation (13) understates the variance, unit-level reading.** With `Var_T` and `Var_C`
from Equations (11) and (12) read with unit-level variances and `n_T = n_{R,T} + n_{L,T}`,
`n_C = n_{R,C} + n_{L,C}`, the printed variance is strictly smaller than the delta-method
variance built from the true variances `varPS` of the post-stratified arm means
(`varPostStrat_eq`), as soon as the treatment arm has a positive weighted variance. -/
theorem paperVarRatio_lt_varRatio {w sRT sLT sRC sLC nRT nLT nRC nLC mT mC : ℝ}
    (hsRT : 0 ≤ sRT) (hsLT : 0 ≤ sLT) (hsRC : 0 ≤ sRC) (hsLC : 0 ≤ sLC)
    (hnRT : 0 < nRT) (hnLT : 0 < nLT) (hnRC : 0 < nRC) (hnLC : 0 < nLC) (hmC : mC ≠ 0)
    (hpos : 0 < paperVarPS w sRT sLT) :
    paperVarRatio (paperVarPS w sRT sLT) (paperVarPS w sRC sLC) (nRT + nLT) (nRC + nLC) mT mC <
      varRatio (varPS w sRT sLT nRT nLT) (varPS w sRC sLC nRC nLC) mT mC := by
  obtain ⟨-, hT⟩ := paperVarPS_div_le_varPS (w := w) hsRT hsLT hnRT hnLT
  obtain ⟨hC, -⟩ := paperVarPS_div_le_varPS (w := w) hsRC hsLC hnRC hnLC
  have hT := hT hpos
  have hm2 : 0 < mC ^ 2 := by positivity
  have hm4 : 0 < mC ^ 4 := by positivity
  simp only [paperVarRatio, varRatio]
  have e1 : paperVarPS w sRT sLT / (mC ^ 2 * (nRT + nLT)) =
      paperVarPS w sRT sLT / (nRT + nLT) / mC ^ 2 := by
    rw [div_div, mul_comm]
  have e2 : mT ^ 2 * paperVarPS w sRC sLC / (mC ^ 4 * (nRC + nLC)) =
      mT ^ 2 * (paperVarPS w sRC sLC / (nRC + nLC)) / mC ^ 4 := by
    have : nRC + nLC ≠ 0 := by linarith
    field_simp
  rw [e1, e2]
  have := div_lt_div_of_pos_right hT hm2
  have : mT ^ 2 * (paperVarPS w sRC sLC / (nRC + nLC)) / mC ^ 4 ≤
      mT ^ 2 * varPS w sRC sLC nRC nLC / mC ^ 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC (sq_nonneg _)) hm4.le
  linarith

/-- **Equation (13) understates the variance, variance-of-the-mean reading.** If `Var_T` and
`Var_C` are already the variances of the arm estimates (Equations (11) and (12) read as
variances of stratum means), the printed formula divides them by `n_T` and `n_C` again, and is
strictly smaller than the delta-method variance once `n_T, n_C > 1` and `Var_T > 0`. -/
theorem paperVarRatio_lt_of_varOfMean {VT VC nT nC mT mC : ℝ} (hVT : 0 < VT) (hVC : 0 ≤ VC)
    (hnT : 1 < nT) (hnC : 1 < nC) (hmC : mC ≠ 0) :
    paperVarRatio VT VC nT nC mT mC < varRatio VT VC mT mC := by
  have hm2 : 0 < mC ^ 2 := by positivity
  have hm4 : 0 < mC ^ 4 := by positivity
  simp only [paperVarRatio, varRatio]
  have h1 : VT / (mC ^ 2 * nT) < VT / mC ^ 2 :=
    div_lt_div_of_pos_left hVT hm2 (by nlinarith)
  have h2 : mT ^ 2 * VC / (mC ^ 4 * nC) ≤ mT ^ 2 * VC / mC ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) hm4 (by nlinarith)
  linarith

end ExperimentLib.SuDuan
