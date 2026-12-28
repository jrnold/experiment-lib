/-
The distributional half of Theorem A.1 and Corollary A.2 of Lindon, Ham, Tingley & Bojinov
(arXiv:2210.08589v5): the classical `F` test and confidence set, for any number `d` of tested
coefficients.

`K₀ = C(X) ≤ K₁ = C([X, Z])` are the column spaces, `r₀ = (I - P_X) Y` and `r₁ = (I - P_W) Y` the
residuals, and `Y ~ N(μ, σ² I)`.

* `lt_lrStat_iff`: the likelihood ratio exceeds `(1 + (d/ν) f_α)^{n/2}` exactly when `f > f_α`.
* `hasLaw_fStat_null`: under the null `μ ∈ C(X)`, `f ~ F(d, ν)`, `ν = n - p - d` (from TauCeti's
  law of the ratio of two orthogonal Gaussian projections). `fTest_size`: the test that rejects
  when `f` exceeds the `1 - α` quantile has size `α`.
* `fConfSet_coverage` (**Corollary A.2**): the confidence set has coverage exactly `1 - α`.

* `hasLaw_fStat_alt`: under the alternative `μ + Z δ`, `f` has the noncentral `F(d, ν, λ)` law with
  `λ = ‖(I - P_X) Z δ‖²/σ² = δ'Z̃'Z̃δ/σ²`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.ClassicalF
public import TauCeti.Probability.Distributions.FisherSnedecor.Gaussian
public import TauCeti.Probability.Distributions.FisherSnedecor.Quantile
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
public import TauCeti.Probability.Distributions.NoncentralF.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace

namespace ExperimentLib
namespace LindonHamTingley

/-- **Theorem A.1, equivalence of the tests.** `Λ > c_α` exactly when `f > f_α`, with
`c_α = (1 + (d/ν) f_α)^{n/2}`. -/
theorem lt_lrStat_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n d ν fα : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hν : 0 < ν) (hf : 0 ≤ fα) {K₀ K₁ : Submodule ℝ V} (hK : K₀ ≤ K₁)
    {Y r₀ r₁ : V} (h₀ : IsResidual K₀ Y r₀) (h₁ : IsResidual K₁ Y r₁) (hr₀ : r₀ ≠ 0)
    (hr₁ : r₁ ≠ 0) :
    (1 + d / ν * fα) ^ (n / 2) < lrStat n Y K₀ K₁ ↔ fα < fStat d ν r₀ r₁ := by
  have hF : 0 ≤ fStat d ν r₀ r₁ := by
    unfold fStat
    positivity
  rw [lrStat_eq_one_add_fStat_pow hn hd hν hK h₀ h₁ hr₀ hr₁,
    Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by positivity), add_lt_add_iff_left,
    mul_lt_mul_iff_of_pos_left (by positivity)]

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
  {Y : Ω → EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ ι} {σ : ℝ}
  {K₀ K₁ : Submodule ℝ (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- For a mean in `K₀`, the difference of the residuals is the projection of `Y - μ` on
`K₀ᗮ ⊓ K₁`. -/
lemma resid_sub_eq_proj (hK : K₀ ≤ K₁) (hμ : μ ∈ K₀) (y : EuclideanSpace ℝ ι) :
    K₀ᗮ.starProjection y - K₁ᗮ.starProjection y = (K₀ᗮ ⊓ K₁).starProjection (y - μ) := by
  have h0 : y - K₀ᗮ.starProjection y ∈ K₀ := by
    have := Submodule.sub_starProjection_mem_orthogonal (K := K₀ᗮ) y
    rwa [Submodule.orthogonal_orthogonal] at this
  have h1 : y - K₁ᗮ.starProjection y ∈ K₁ := by
    have := Submodule.sub_starProjection_mem_orthogonal (K := K₁ᗮ) y
    rwa [Submodule.orthogonal_orthogonal] at this
  have hm1 := Submodule.starProjection_apply_mem K₁ᗮ y
  have hm0 := Submodule.starProjection_apply_mem K₀ᗮ y
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.mem_inf.2 ⟨?_, ?_⟩) ?_).symm
  · exact Submodule.sub_mem _ hm0 (Submodule.orthogonal_le hK hm1)
  · have := K₁.sub_mem h1 (hK h0)
    rwa [sub_sub_sub_cancel_left] at this
  · have e : y - μ - (K₀ᗮ.starProjection y - K₁ᗮ.starProjection y) =
        (y - K₀ᗮ.starProjection y - μ) + K₁ᗮ.starProjection y := by abel
    rw [e, Submodule.mem_orthogonal]
    intro u hu
    rw [inner_add_right, Submodule.inner_left_of_mem_orthogonal (K₀.sub_mem h0 hμ) hu.1,
      Submodule.inner_right_of_mem_orthogonal hu.2 hm1, add_zero]

omit [DecidableEq ι] in
/-- For a mean in `K₁`, the residual on `K₁` is that of `Y - μ`. -/
lemma resid_eq_proj_sub (hμ : μ ∈ K₁) (y : EuclideanSpace ℝ ι) :
    K₁ᗮ.starProjection y = K₁ᗮ.starProjection (y - μ) := by
  rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero hμ, sub_zero]

/-- The law of the shifted statistic `f(Y - s)` when `Y ~ N(μ + s, σ² I)` with `μ ∈ C(X)`. -/
theorem hasLaw_fStat_shift {s : EuclideanSpace ℝ ι}
    (hY : HasLaw Y (multivariateGaussian (μ + s) (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) (hK : K₀ ≤ K₁) (hμ : μ ∈ K₀) {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (hdim₁ : Module.finrank ℝ K₀ + d = Module.finrank ℝ K₁)
    (hdim₂ : Module.finrank ℝ K₁ + ν = Fintype.card ι) :
    HasLaw (fun ω => fStat d ν (K₀ᗮ.starProjection (Y ω - s)) (K₁ᗮ.starProjection (Y ω - s)))
      (fisherSnedecorMeasure d ν) P := by
  have e1 : Module.finrank ℝ (K₀ᗮ ⊓ K₁ : Submodule ℝ (EuclideanSpace ℝ ι)) = d :=
    Submodule.finrank_add_inf_finrank_orthogonal' hK hdim₁
  have e2 : Module.finrank ℝ K₁ᗮ = ν := by
    have := K₁.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at this
    omega
  have hort : (K₀ᗮ ⊓ K₁) ⟂ K₁ᗮ := by
    rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_orthogonal]
    exact inf_le_right
  have h := hY.fisherSnedecor_starProjection_ratio hσ hort (by rwa [e1]) (by rwa [e2])
  rw [e1, e2] at h
  have hfun : (fun ω => fStat d ν (K₀ᗮ.starProjection (Y ω - s)) (K₁ᗮ.starProjection (Y ω - s))) =
      fun ω => (‖(K₀ᗮ ⊓ K₁).starProjection (Y ω - (μ + s))‖ ^ 2 / (d : ℝ)) /
        (‖K₁ᗮ.starProjection (Y ω - (μ + s))‖ ^ 2 / (ν : ℝ)) := by
    funext ω
    rw [fStat, resid_sub_eq_proj hK hμ, resid_eq_proj_sub (hK hμ), sub_sub, add_comm s μ]
  rw [hfun]
  exact h

/-- **Theorem A.1, the null law.** If `μ ∈ C(X)`, `f ~ F(d, ν)`. -/
theorem hasLaw_fStat_null (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) (hK : K₀ ≤ K₁) (hμ : μ ∈ K₀) {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (hdim₁ : Module.finrank ℝ K₀ + d = Module.finrank ℝ K₁)
    (hdim₂ : Module.finrank ℝ K₁ + ν = Fintype.card ι) :
    HasLaw (fun ω => fStat d ν (K₀ᗮ.starProjection (Y ω)) (K₁ᗮ.starProjection (Y ω)))
      (fisherSnedecorMeasure d ν) P := by
  simpa using hasLaw_fStat_shift (s := 0) (by simpa using hY) hσ hK hμ hd hν hdim₁ hdim₂

/-- **Theorem A.1, the law under the alternative.** If the mean is `μ + s` with `μ ∈ C(X)` and
`s = Z δ ∈ C(W)`, `f` has the noncentral `F(d, ν, λ)` law with `λ = ‖(I - P_X) s‖²/σ²`, which is
`δ'Z̃'Z̃δ/σ²`. -/
theorem hasLaw_fStat_alt {s : EuclideanSpace ℝ ι}
    (hY : HasLaw Y (multivariateGaussian (μ + s) (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) (hK : K₀ ≤ K₁) (hμ : μ ∈ K₀) (hs : s ∈ K₁) {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (hdim₁ : Module.finrank ℝ K₀ + d = Module.finrank ℝ K₁)
    (hdim₂ : Module.finrank ℝ K₁ + ν = Fintype.card ι) :
    HasLaw (fun ω => fStat d ν (K₀ᗮ.starProjection (Y ω)) (K₁ᗮ.starProjection (Y ω)))
      (noncentralFMeasure d ν ((‖K₀ᗮ.starProjection s‖₊ / ‖σ‖₊) ^ 2)) P := by
  have e1 : Module.finrank ℝ (K₀ᗮ ⊓ K₁ : Submodule ℝ (EuclideanSpace ℝ ι)) = d :=
    Submodule.finrank_add_inf_finrank_orthogonal' hK hdim₁
  have e2 : Module.finrank ℝ K₁ᗮ = ν := by
    have := K₁.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace] at this
    omega
  have hort : (K₀ᗮ ⊓ K₁) ⟂ K₁ᗮ := by
    rw [Submodule.isOrtho_iff_le, Submodule.orthogonal_orthogonal]
    exact inf_le_right
  have hm : μ + s ∈ K₁ := K₁.add_mem (hK hμ) hs
  have hcenter : (K₀ᗮ ⊓ K₁).starProjection (μ + s) = K₀ᗮ.starProjection s := by
    have h := resid_sub_eq_proj hK K₀.zero_mem (μ + s)
    rw [sub_zero] at h
    rw [← h, Submodule.starProjection_orthogonal_apply_eq_zero hm, sub_zero, map_add,
      Submodule.starProjection_orthogonal_apply_eq_zero hμ, zero_add]
  have hA := (hY.standardize_multivariateGaussian_smul_one
    hσ).norm_sq_starProjection_add_smul_stdGaussian_div_sq (K₀ᗮ ⊓ K₁) (μ + s) hσ
  rw [hcenter, e1] at hA
  have hB := hY.norm_sq_starProjection_sub_div_multivariateGaussian_smul_one hσ K₁ᗮ
  rw [e2] at hB
  have hind := (hY.indepFun_orthogonalProjectionOnto_multivariateGaussian_smul_one hort).comp
    (φ := fun k : (K₀ᗮ ⊓ K₁ : Submodule ℝ (EuclideanSpace ℝ ι)) => ‖k‖ ^ 2 / σ ^ 2)
    (ψ := fun l : K₁ᗮ => ‖l - K₁ᗮ.orthogonalProjectionOnto (μ + s)‖ ^ 2 / σ ^ 2)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp_def, ← Submodule.norm_coe, ← map_sub,
    ← Submodule.starProjection_apply] at hind
  simp only [smul_inv_smul₀ hσ, add_sub_cancel] at hA
  have h := hasLaw_noncentralF_of_noncentralChiSquared (by exact_mod_cast hd)
    (by exact_mod_cast hν) hind hA hB
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have hr := resid_sub_eq_proj hK K₀.zero_mem (Y ω)
  rw [sub_zero] at hr
  dsimp only
  rw [fStat, hr, resid_eq_proj_sub hm,
    div_right_comm (‖(K₀ᗮ ⊓ K₁).starProjection (Y ω)‖ ^ 2) (σ ^ 2),
    div_right_comm (‖K₁ᗮ.starProjection (Y ω - (μ + s))‖ ^ 2) (σ ^ 2),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hσ)]

/-- A statistic with law `F(d, ν)` is at most the `1 - α` quantile with probability `1 - α`. -/
lemma prob_le_quantile {f : Ω → ℝ} {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (h : HasLaw f (fisherSnedecorMeasure d ν) P) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    P {ω | f ω ≤ (fisherSnedecorMeasure d ν).quantile (1 - α)} = ENNReal.ofReal (1 - α) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have : IsProbabilityMeasure (fisherSnedecorMeasure d ν) :=
    isProbabilityMeasure_fisherSnedecorMeasure hd' hν'
  have hq := (quantile_fisherSnedecorMeasure_spec hd' hν' (u := 1 - α)
    ⟨by linarith, by linarith⟩).2
  change P (f ⁻¹' Set.Iic _) = _
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Iic, h.map_eq,
    ← ofReal_cdf, hq]

/-- **Theorem A.1, the size.** Under the null, `f` exceeds the `1 - α` quantile of `F(d, ν)` with
probability exactly `α`. -/
theorem fTest_size (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hσ : σ ≠ 0) (hK : K₀ ≤ K₁) (hμ : μ ∈ K₀) {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (hdim₁ : Module.finrank ℝ K₀ + d = Module.finrank ℝ K₁)
    (hdim₂ : Module.finrank ℝ K₁ + ν = Fintype.card ι) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P {ω | (fisherSnedecorMeasure d ν).quantile (1 - α) <
      fStat d ν (K₀ᗮ.starProjection (Y ω)) (K₁ᗮ.starProjection (Y ω))} = ENNReal.ofReal α := by
  have h := hasLaw_fStat_null hY hσ hK hμ hd hν hdim₁ hdim₂
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have : IsProbabilityMeasure (fisherSnedecorMeasure d ν) :=
    isProbabilityMeasure_fisherSnedecorMeasure hd' hν'
  have hq := (quantile_fisherSnedecorMeasure_spec hd' hν' (u := 1 - α)
    ⟨by linarith, by linarith⟩).2
  set q := (fisherSnedecorMeasure d ν).quantile (1 - α)
  change P ((fun ω => fStat d ν (K₀ᗮ.starProjection (Y ω)) (K₁ᗮ.starProjection (Y ω))) ⁻¹'
    Set.Ioi q) = _
  rw [← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ioi, h.map_eq,
    ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, hq,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]

/-- **Corollary A.2.** `W = [X, Z]` with `K₀ = C(X)` and `Z` a linear map from the tested
coefficients, `Y ~ N(μ₀ + Z δ, σ² I)` with `μ₀ ∈ C(X)`, and `δ̂` a least squares coefficient:
`Y - Z δ̂` minus the full residual lies in `C(X)`. The set
`{δ : ‖(I - P_X) Z (δ̂ - δ)‖² ≤ d s² f_α}`, `s² = ‖(I - P_W) Y‖²/ν`, contains the true `δ` with
probability exactly `1 - α`. -/
theorem fConfSet_coverage {D : Type*} [AddCommGroup D] [Module ℝ D]
    (Z : D →ₗ[ℝ] EuclideanSpace ℝ ι) {δ : D} (hμ : μ ∈ K₀)
    (hY : HasLaw Y (multivariateGaussian (μ + Z δ) (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) (hσ : σ ≠ 0)
    {d ν : ℕ} (hd : 0 < d) (hν : 0 < ν)
    (hdim₁ : Module.finrank ℝ K₀ + d =
      Module.finrank ℝ (K₀ ⊔ LinearMap.range Z : Submodule ℝ (EuclideanSpace ℝ ι)))
    (hdim₂ : Module.finrank ℝ (K₀ ⊔ LinearMap.range Z : Submodule ℝ (EuclideanSpace ℝ ι)) + ν =
      Fintype.card ι) {δh : Ω → D}
    (hδh : ∀ ω, Y ω - Z (δh ω) - (K₀ ⊔ LinearMap.range Z)ᗮ.starProjection (Y ω) ∈ K₀)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P {ω | δ ∈ {δ' : D | ‖K₀ᗮ.starProjection (Z (δh ω - δ'))‖ ^ 2 ≤
        d * (‖(K₀ ⊔ LinearMap.range Z)ᗮ.starProjection (Y ω)‖ ^ 2 / ν) *
          (fisherSnedecorMeasure d ν).quantile (1 - α)}} = ENNReal.ofReal (1 - α) := by
  set K₁ := K₀ ⊔ LinearMap.range Z with hK₁
  have hK : K₀ ≤ K₁ := le_sup_left
  have hZ : ∀ δ', Z δ' ∈ K₁ := fun δ' => Submodule.mem_sup_right (LinearMap.mem_range_self Z δ')
  have h := hasLaw_fStat_shift hY hσ hK hμ hd hν hdim₁ hdim₂
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have hr₁ : ∀ ω, K₁ᗮ.starProjection (Y ω - Z δ) = K₁ᗮ.starProjection (Y ω) := fun ω => by
    rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (hZ δ), sub_zero]
  have hr₀ : ∀ ω, K₀ᗮ.starProjection (Y ω - Z δ) - K₁ᗮ.starProjection (Y ω) =
      K₀ᗮ.starProjection (Z (δh ω - δ)) := by
    intro ω
    have e : Y ω - Z δ = (Y ω - Z (δh ω) - K₁ᗮ.starProjection (Y ω)) + Z (δh ω - δ) +
        K₁ᗮ.starProjection (Y ω) := by
      rw [map_sub]
      abel
    have hmem : K₁ᗮ.starProjection (Y ω) ∈ K₀ᗮ :=
      Submodule.orthogonal_le hK (Submodule.starProjection_apply_mem K₁ᗮ (Y ω))
    conv_lhs => rw [e]
    rw [map_add, map_add, Submodule.starProjection_orthogonal_apply_eq_zero (hδh ω), zero_add,
      Submodule.starProjection_eq_self_iff.2 hmem, add_sub_cancel_right]
  -- the full residual is almost surely nonzero, since `f` is
  have h0 : ∀ᵐ ω ∂P, 0 < fStat d ν (K₀ᗮ.starProjection (Y ω - Z δ))
      (K₁ᗮ.starProjection (Y ω - Z δ)) := by
    have hp := prob_le_quantile hd hν h one_pos le_rfl
    have hq0 := (quantile_fisherSnedecorMeasure_spec hd' hν' (u := 0) ⟨le_rfl, one_pos⟩).1
    rw [sub_self, ENNReal.ofReal_zero] at hp
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hp
    exact (not_lt.1 hω).trans hq0
  rw [← prob_le_quantile hd hν h hα0 hα1.le]
  refine measure_congr ?_
  filter_upwards [h0] with ω hω
  have hr : 0 < ‖K₁ᗮ.starProjection (Y ω)‖ ^ 2 := by
    rw [hr₁] at hω
    refine (sq_nonneg _).lt_of_ne fun hz => ?_
    rw [fStat, ← hz, zero_div, div_zero] at hω
    exact lt_irrefl _ hω
  change ‖K₀ᗮ.starProjection (Z (δh ω - δ))‖ ^ 2 ≤ _ ↔ fStat d ν _ _ ≤ _
  rw [hr₁, fStat, hr₀, div_le_iff₀ (by positivity), div_le_iff₀ hd']
  constructor <;> intro hle <;> linarith

end LindonHamTingley
end ExperimentLib
