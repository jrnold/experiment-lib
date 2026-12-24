/-
Dominance of Eq. (1) of Dimmery, Bakshy & Sekhon (arXiv:1904.12918v1) with a common standard
error: for `K ≥ 4` arms and `m ~ N(μ, σ² I_K)`, the positive-part estimator shrinking toward the
grand mean has strictly smaller compound MSE than the sample means, for every `μ` and `σ ≠ 0`.

The proof reduces to the canonical problem of `PositivePart.lean` in dimension `K − 1`:

* `starProjection_contrast_apply`, `s2_eq_norm_sq`: `mₖ − m̄` is the orthogonal projection of `m`
  onto the contrast space `W = (span 1)ᗮ`, and `s² = ‖P m‖²`.
* `js_vec`: Eq. (1) is `m − ξ(m) P m` with `ξ = min(σ² (K − 3)/‖P m‖², 1)`.
* `loss_eq`: with `m = μ + σx`, the loss is `σ²‖x‖² + Φ(P x)`, where `Φ` depends only on the
  projection of `x`; `P x` is standard Gaussian on `W` (TauCeti), and an orthonormal basis of `W`
  turns `Φ` into `σ² (‖δ⁺(θ + z) − θ‖² − ‖z‖²)` in dimension `K − 1` (`phi_comp_symm`).
* `js_risk_lt`: `E ∑ₖ (mₖᴶˢ − μₖ)² < E ∑ₖ (mₖ − μₖ)² = K σ²`.

The grand-mean version needs `K ≥ 4` (dimension `K − 1 ≥ 3`); the paper cites Stein (1956) for
`K > 3`, which is right for this estimator, though Stein's result for a fixed target is `K ≥ 3`.
-/
module

public import ExperimentLib.Papers.DimmeryBakshySekhon.Estimator
public import ExperimentLib.Papers.DimmeryBakshySekhon.Heteroscedastic
public import ExperimentLib.Papers.DimmeryBakshySekhon.PositivePart
public import PaperLib.Statistics.Estimation.JamesStein.QuadraticRatioMoments
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace BigOperators

namespace ExperimentLib
namespace DimmeryBakshySekhon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The all-ones vector in `ℝ^K`. -/
noncomputable def onesV : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ => 1)

/-- The contrast space `W = (span 1)ᗮ = {x : ∑ₖ xₖ = 0}`. -/
noncomputable def contrast : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ (onesV (ι := ι)))ᗮ

omit [DecidableEq ι] in
lemma norm_onesV_sq : ‖(onesV : EuclideanSpace ℝ ι)‖ ^ 2 = Fintype.card ι := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [onesV]

omit [DecidableEq ι] in
lemma inner_onesV (y : EuclideanSpace ℝ ι) : ⟪(onesV : EuclideanSpace ℝ ι), y⟫ = ∑ k, y k := by
  simp [onesV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

omit [DecidableEq ι] in
/-- The projection onto the contrast space is centring at the grand mean. -/
lemma starProjection_contrast_apply (y : EuclideanSpace ℝ ι) (k : ι) :
    (contrast.starProjection y) k = y k - mbar (fun j => y j) := by
  rw [contrast, Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    inner_onesV, norm_onesV_sq]
  simp [onesV, mbar]

omit [DecidableEq ι] in
lemma s2_eq_norm_sq (y : EuclideanSpace ℝ ι) :
    s2 (fun j => y j) = ‖contrast.starProjection y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [s2, starProjection_contrast_apply]

/-- The common shrinkage factor at a point `w` of the contrast space. -/
noncomputable def xiW (σ2 : ℝ) (q : ℝ) : ℝ := min (σ2 * ((Fintype.card ι : ℝ) - 3) / q) 1

omit [DecidableEq ι] in
/-- Eq. (1) with a common `σ²` in vector form: `mᴶˢ = m − ξ(m) P m`. -/
lemma js_vec (σ2 : ℝ) (y : EuclideanSpace ℝ ι) (k : ι) :
    js (fun _ => σ2) (fun j => y j) k =
      (y - xiW (ι := ι) σ2 (‖contrast.starProjection y‖ ^ 2) • contrast.starProjection y) k := by
  simp only [js, xi, xiW, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    starProjection_contrast_apply, s2_eq_norm_sq]
  ring

omit [DecidableEq ι] in
lemma loss_vec (σ2 : ℝ) (y μ : EuclideanSpace ℝ ι) :
    ∑ k, (js (fun _ => σ2) (fun j => y j) k - μ k) ^ 2 =
      ‖y - xiW (ι := ι) σ2 (‖contrast.starProjection y‖ ^ 2) • contrast.starProjection y - μ‖
        ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [js_vec]

/-- The part of the loss that depends on the data only through its projection `u = P x`. -/
noncomputable def phi (σ : ℝ) (a : contrast (ι := ι)) (u : contrast (ι := ι)) : ℝ :=
  -2 * xiW (ι := ι) (σ ^ 2) (‖a + σ • u‖ ^ 2) * σ * ⟪u, a + σ • u⟫ +
    xiW (ι := ι) (σ ^ 2) (‖a + σ • u‖ ^ 2) ^ 2 * ‖a + σ • u‖ ^ 2

omit [DecidableEq ι] in
lemma measurable_phi (σ : ℝ) (a : contrast (ι := ι)) : Measurable (phi σ a) := by
  unfold phi xiW; fun_prop

omit [DecidableEq ι] in
/-- The loss at `m = μ + σ x` is `σ²‖x‖² + Φ(P x)`. -/
lemma loss_eq (σ : ℝ) (μ x : EuclideanSpace ℝ ι) :
    ‖(μ + σ • x) - xiW (ι := ι) (σ ^ 2) (‖contrast.starProjection (μ + σ • x)‖ ^ 2) •
        contrast.starProjection (μ + σ • x) - μ‖ ^ 2 =
      σ ^ 2 * ‖x‖ ^ 2 +
        phi σ (contrast.orthogonalProjectionOnto μ) (contrast.orthogonalProjectionOnto x) := by
  set a := contrast.orthogonalProjectionOnto μ
  set u := contrast.orthogonalProjectionOnto x
  have hP : contrast.starProjection (μ + σ • x)
    = ((a + σ • u : contrast) : EuclideanSpace ℝ ι) := by
    rw [Submodule.starProjection_apply, map_add, map_smul]
  have hn : ‖contrast.starProjection (μ + σ • x)‖ = ‖a + σ • u‖ := by
    rw [hP, Submodule.norm_coe]
  have hinner : ⟪x, ((a + σ • u : contrast) : EuclideanSpace ℝ ι)⟫ = ⟪u, a + σ • u⟫ := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [hn, hP]
  have : μ + σ • x - xiW (ι := ι) (σ ^ 2) (‖a + σ • u‖ ^ 2) •
        ((a + σ • u : contrast) : EuclideanSpace ℝ ι) - μ =
      σ • x - xiW (ι := ι) (σ ^ 2) (‖a + σ • u‖ ^ 2) •
        ((a + σ • u : contrast) : EuclideanSpace ℝ ι) := by abel
  rw [this, @norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hinner,
    Submodule.norm_coe]
  simp only [phi]
  ring

omit [DecidableEq ι] in
lemma onesV_ne_zero [Nonempty ι] : (onesV : EuclideanSpace ℝ ι) ≠ 0 := by
  intro h
  have := norm_onesV_sq (ι := ι)
  rw [h, norm_zero] at this
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  linarith

omit [DecidableEq ι] in
lemma finrank_contrast [Nonempty ι] :
    Module.finrank ℝ (contrast (ι := ι)) = Fintype.card ι - 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ ι) = (Fintype.card ι - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace]; have := Fintype.card_pos (α := ι); omega⟩
  exact Submodule.finrank_orthogonal_span_singleton onesV_ne_zero

/-- Canonical-coordinate algebra: with `v = θ + z`,
`‖(1 − ξ) v − θ‖² − ‖z‖² = −2ξ⟪z, v⟫ + ξ²‖v‖²`. -/
lemma canon_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ z : E) (ξ : ℝ) :
    ‖(1 - ξ) • (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2 = -2 * ξ * ⟪z, θ + z⟫ + ξ ^ 2 * ‖θ + z‖ ^ 2 := by
  have : (1 - ξ) • (θ + z) - θ = z - ξ • (θ + z) := by module
  rw [this, @norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  ring

lemma max_zero_one_sub (r : ℝ) : max 0 (1 - r) = 1 - min r 1 := by
  rcases le_total r 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- The orthonormal coordinates of the contrast space. -/
noncomputable abbrev eW : contrast (ι := ι) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (contrast (ι := ι)))) :=
  (stdOrthonormalBasis ℝ (contrast (ι := ι))).repr

omit [DecidableEq ι] in
/-- In orthonormal coordinates, `Φ = σ² (‖δ⁺(θ + z) − θ‖² − ‖z‖²)` with `θ = σ⁻¹ e(Pμ)`. -/
lemma phi_comp_symm [Nonempty ι] {σ : ℝ} (hσ : σ ≠ 0) (a : contrast (ι := ι))
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (contrast (ι := ι))))) :
    phi σ a (eW.symm z) =
      σ ^ 2 * (‖jsPlus (σ⁻¹ • eW a + z) - σ⁻¹ • eW a‖ ^ 2 - ‖z‖ ^ 2) := by
  set θ := σ⁻¹ • eW a
  have hw : a + σ • eW.symm z = eW.symm (σ • (θ + z)) := by
    simp only [θ, smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul, map_add, map_smul,
      LinearIsometryEquiv.symm_apply_apply]
  have hc : ((Fintype.card (Fin (Module.finrank ℝ (contrast (ι := ι)))) : ℕ) : ℝ) - 2 =
      (Fintype.card ι : ℝ) - 3 := by
    rw [Fintype.card_fin, finrank_contrast]
    have := Fintype.card_pos (α := ι)
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hxi : xiW (ι := ι) (σ ^ 2) (‖σ • (θ + z)‖ ^ 2) =
      min (((Fintype.card ι : ℝ) - 3) / ‖θ + z‖ ^ 2) 1 := by
    unfold xiW
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      mul_div_mul_left _ _ (pow_ne_zero 2 hσ)]
  unfold phi jsPlus
  rw [hw, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map, hxi, hc,
    max_zero_one_sub, canon_identity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right]
  ring

omit [DecidableEq ι] in
lemma integrable_sq_norm_std (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    Integrable (fun x : F => ‖x‖ ^ 2) (stdGaussian F) :=
  (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id

section Dominance

variable (hK : 4 ≤ Fintype.card ι)
include hK

/-- **Dominance of Eq. (1) with a common standard error** (`K ≥ 4`): for `m ~ N(μ, σ² I_K)` with
`σ ≠ 0`, the compound MSE of the positive-part estimator toward the grand mean is strictly below
that of the sample means. -/
theorem js_risk_lt (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ y, ∑ k, (js (fun _ => σ ^ 2) (fun j => y j) k - μ k) ^ 2
        ∂(multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) <
      ∫ y, ∑ k, (y k - μ k) ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set n := Module.finrank ℝ (contrast (ι := ι))
  have hn : 3 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    show 3 ≤ Module.finrank ℝ (contrast (ι := ι))
    rw [finrank_contrast]; omega
  have hN : multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => μ + σ • x) := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one μ σ]
    simp
  have hθN : ∀ θ : EuclideanSpace ℝ (Fin n), multivariateGaussian θ (1 : Matrix (Fin n) (Fin n) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z => θ + z) := by
    intro θ
    rw [← multivariateGaussian_zero_one]
    have := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one θ 1
    simpa using this.symm
  have hstdW : (stdGaussian (EuclideanSpace ℝ (Fin n))).map eW.symm
    = stdGaussian (contrast (ι := ι)) :=
    stdGaussian_map _
  have hstdP : (stdGaussian (EuclideanSpace ℝ ι)).map contrast.orthogonalProjectionOnto =
      stdGaussian (contrast (ι := ι)) := Submodule.map_orthogonalProjectionOnto_stdGaussian _
  set a := contrast.orthogonalProjectionOnto μ
  set θ : EuclideanSpace ℝ (Fin n) := σ⁻¹ • eW a
  -- The canonical integrand and its integral.
  have hG_int : Integrable (fun z => ‖jsPlus (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine Integrable.sub ?_ (integrable_sq_norm_std _)
    have h := integrable_norm_jsPlus_sub_sq hn θ
    rw [hθN, integrable_map_measure
      ((measurable_jsPlus.sub_const θ).norm.pow_const 2).aestronglyMeasurable (by fun_prop)] at h
    exact h
  have hG_lt : ∫ z, (‖jsPlus (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) < 0 := by
    have h1 := jsPlus_risk_lt hn θ
    rw [hθN, integral_map (by fun_prop)
      ((measurable_jsPlus.sub_const θ).norm.pow_const 2).aestronglyMeasurable] at h1
    have h2 := PaperLib.ProbabilityTheory.integral_norm_sq_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one
    rw [multivariateGaussian_zero_one, Matrix.trace_one] at h2
    have hI1 : Integrable (fun z => ‖jsPlus (θ + z) - θ‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      exact (hG_int.add (integrable_sq_norm_std (EuclideanSpace ℝ (Fin n)))).congr
        (Filter.Eventually.of_forall fun z => by simp)
    rw [integral_sub hI1 (integrable_sq_norm_std (EuclideanSpace ℝ (Fin n))), h2]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  -- Transport `Φ` back to the contrast space and to `ℝ^K`.
  have hphi_eq : ∀ z, phi σ a (eW.symm z) = σ ^ 2 * (‖jsPlus (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2) :=
    fun z => phi_comp_symm hσ a z
  have hphiW_int : Integrable (phi σ a) (stdGaussian (contrast (ι := ι))) := by
    rw [← hstdW, integrable_map_measure (measurable_phi σ a).aestronglyMeasurable (by fun_prop)]
    have : phi σ a ∘ eW.symm = fun z => σ ^ 2 * (‖jsPlus (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2) :=
      funext hphi_eq
    rw [this]; exact hG_int.const_mul _
  have hphiW : ∫ u, phi σ a u ∂(stdGaussian (contrast (ι := ι))) =
      σ ^ 2 * ∫ z, (‖jsPlus (θ + z) - θ‖ ^ 2 - ‖z‖ ^ 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← hstdW, integral_map (by fun_prop) (measurable_phi σ a).aestronglyMeasurable,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hphi_eq)
  have hphiV_int : Integrable (fun x => phi σ a (contrast.orthogonalProjectionOnto x))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [← hstdP, integrable_map_measure (measurable_phi σ a).aestronglyMeasurable
      (by fun_prop)] at hphiW_int
    exact hphiW_int
  have hphiV : ∫ x, phi σ a (contrast.orthogonalProjectionOnto x)
      ∂(stdGaussian (EuclideanSpace ℝ ι)) = ∫ u, phi σ a u ∂(stdGaussian (contrast (ι := ι))) := by
    rw [← hstdP, integral_map (by fun_prop) (measurable_phi σ a).aestronglyMeasurable]
  -- Both risks as integrals over `x ~ N(0, I_K)`.
  have hL : ∫ y, ∑ k, (js (fun _ => σ ^ 2) (fun j => y j) k - μ k) ^ 2
        ∂(multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) =
      ∫ x, (σ ^ 2 * ‖x‖ ^ 2 + phi σ a (contrast.orthogonalProjectionOnto x))
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    simp_rw [loss_vec]
    rw [hN, integral_map (by fun_prop) (by unfold xiW; fun_prop)]
    simp_rw [loss_eq]
    rfl
  have hR : ∫ y, ∑ k, (y k - μ k) ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) =
      ∫ x, σ ^ 2 * ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    have : ∀ y : EuclideanSpace ℝ ι, ∑ k, (y k - μ k) ^ 2 = ‖y - μ‖ ^ 2 := fun y => by
      rw [EuclideanSpace.real_norm_sq_eq]; simp
    simp_rw [this]
    rw [hN, integral_map (by fun_prop) (by fun_prop)]
    congr 1; funext x
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have eadd : ∫ x, (σ ^ 2 * ‖x‖ ^ 2 + phi σ a (contrast.orthogonalProjectionOnto x))
        ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x, σ ^ 2 * ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) +
        ∫ x, phi σ a (contrast.orthogonalProjectionOnto x) ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
    integral_add ((integrable_sq_norm_std (EuclideanSpace ℝ ι)).const_mul (σ ^ 2)) hphiV_int
  rw [hL, hR, eadd, hphiV, hphiW]
  have hσ2 : 0 < σ ^ 2 := by positivity
  nlinarith [mul_neg_of_pos_of_neg hσ2 hG_lt]

/-- **Appendix A**: if `mₖ ~ N(c, τ²)` i.i.d. and `K ≥ 4`, then `E[(K − 3)/s²] = 1/τ²`. -/
theorem integral_K3_div_s2 (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ y, ((Fintype.card ι : ℝ) - 3) / s2 (fun j => y j)
        ∂(multivariateGaussian (c • onesV) (τ ^ 2 • (1 : Matrix ι ι ℝ))) = 1 / τ ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set n := Module.finrank ℝ (contrast (ι := ι))
  have hnv : n = Fintype.card ι - 1 := finrank_contrast
  have hn : 3 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin, hnv]; omega
  have hN : multivariateGaussian (c • onesV) (τ ^ 2 • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => c • onesV + τ • x) := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one _ τ]
    simp
  have hstdW : (stdGaussian (EuclideanSpace ℝ (Fin n))).map eW.symm =
      stdGaussian (contrast (ι := ι)) := stdGaussian_map _
  have hstdP : (stdGaussian (EuclideanSpace ℝ ι)).map contrast.orthogonalProjectionOnto =
      stdGaussian (contrast (ι := ι)) := Submodule.map_orthogonalProjectionOnto_stdGaussian _
  have hs : ∀ x : EuclideanSpace ℝ ι, s2 (fun j => (c • onesV + τ • x : EuclideanSpace ℝ ι) j) =
      τ ^ 2 * ‖contrast.orthogonalProjectionOnto x‖ ^ 2 := by
    intro x
    have : (fun j => (c • onesV + τ • x : EuclideanSpace ℝ ι) j) = fun j => c + τ * x j := by
      funext j; simp [onesV]
    rw [this, s2_affine, s2_eq_norm_sq, Submodule.starProjection_apply, Submodule.norm_coe]
  have hmeas : Measurable fun y : EuclideanSpace ℝ ι =>
      ((Fintype.card ι : ℝ) - 3) / s2 (fun j => y j) := by
    unfold s2 mbar; fun_prop
  rw [hN, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  simp_rw [hs]
  have hf : ∀ q : ℝ, ((Fintype.card ι : ℝ) - 3) / (τ ^ 2 * q) =
      (((Fintype.card ι : ℝ) - 3) / τ ^ 2) * q⁻¹ := fun q => by
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
  simp_rw [hf]
  rw [integral_const_mul]
  have e1 : ∫ x, (‖contrast.orthogonalProjectionOnto x‖ ^ 2)⁻¹ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ u, (‖u‖ ^ 2)⁻¹ ∂(stdGaussian (contrast (ι := ι))) := by
    rw [← hstdP, integral_map (by fun_prop) (by fun_prop)]
  have e2 : ∫ u, (‖u‖ ^ 2)⁻¹ ∂(stdGaussian (contrast (ι := ι))) =
      ∫ z, (‖z‖ ^ 2)⁻¹ ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    rw [← hstdW, integral_map (by fun_prop) (by fun_prop)]
    simp only [LinearIsometryEquiv.norm_map]
    rfl
  have e3 := PaperLib.ProbabilityTheory.integral_inv_norm_sq_multivariateGaussian_zero hn
  rw [multivariateGaussian_zero_one, Fintype.card_fin] at e3
  rw [e1, e2, e3, hnv]
  have hK' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
  rw [Nat.cast_sub (by omega)]
  have : ((Fintype.card ι : ℝ) - 3) ≠ 0 := by linarith
  have h2 : ((Fintype.card ι : ℝ) - ((1 : ℕ) : ℝ) - 2) = (Fintype.card ι : ℝ) - 3 := by
    push_cast; ring
  rw [h2]
  field_simp

omit hK in
/-- **Appendix A**: `E m̄ = c` when every `mₖ` has mean `c`. -/
theorem integral_mbar [Nonempty ι] (c τ : ℝ) :
    ∫ y, mbar (fun j => y j) ∂(multivariateGaussian (c • onesV) (τ ^ 2 • (1 : Matrix ι ι ℝ))) =
      c := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mbar
  rw [integral_div, integral_finsetSum _ fun k _ =>
    (memLp_eval_multivariateGaussian _ _ k).integrable one_le_two]
  simp_rw [TauCeti.Probability.integral_eval_multivariateGaussian]
  simp [onesV]

omit hK in
/-- At `K = 3` the left side of `E[(K − 3)/s²] = 1/τ²` is zero, so the identity fails for every
`τ ≠ 0`. -/
theorem integral_K3_div_s2_card_three (h3 : Fintype.card ι = 3) (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ y, ((Fintype.card ι : ℝ) - 3) / s2 (fun j => y j)
        ∂(multivariateGaussian (c • onesV) (τ ^ 2 • (1 : Matrix ι ι ℝ))) = 0 ∧
      (0 : ℝ) ≠ 1 / τ ^ 2 := by
  refine ⟨by rw [h3]; norm_num, ?_⟩
  positivity

omit hK in
/-- The sample means' compound MSE is `K σ²`. -/
theorem mle_risk (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    ∫ y, ∑ k, (y k - μ k) ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) =
      Fintype.card ι * σ ^ 2 := by
  have h := PaperLib.ProbabilityTheory.integral_norm_sq_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) (Matrix.PosSemidef.one.smul (sq_nonneg σ))
  have hN : multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ)) =
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))).map (fun x => μ + x) := by
    have := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (Matrix.PosSemidef.one.smul (sq_nonneg σ)) μ 1
    simpa using this.symm
  have : ∀ y : EuclideanSpace ℝ ι, ∑ k, (y k - μ k) ^ 2 = ‖y - μ‖ ^ 2 := fun y => by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  simp_rw [this]
  rw [hN, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sub_cancel_left]
  rw [h, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

end Dominance

end DimmeryBakshySekhon
end ExperimentLib
