/-
Kojevnikov, Marmer & Song (2021), "Limit theorems for network dependent random variables",
arXiv:1903.01059v6. A Stein-method Wasserstein bound for sums with *approximate* local dependence,
the analytic core of their Lemmas A.2–A.3.
-/
module

public import PaperLib.Probability.SteinMethod.LocalDependence
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# A Stein bound under approximate local dependence

For real random variables `ξ i` (`i` in a finite type) and arbitrary neighborhoods `A i`, put
`W = ∑ ξ i`, `ηᵢ = ∑_{j ∈ A i} ξ j` and `Wᵢ = W − ηᵢ`. Kojevnikov, Marmer & Song (proof of their
Lemma A.2) split the Stein discrepancy `E[f'(W) − W f(W)]` into three pieces:

* `A₁ = f'(W)(1 − ∑ ξᵢηᵢ)`, controlled by `Var(∑ ξᵢηᵢ)` and `1 − ∑ E ξᵢηᵢ`;
* `A₂`, a Taylor remainder, controlled by `∑ E|ξᵢ ηᵢ²|`;
* `A₃ = −∑ ξᵢ f(Wᵢ)`, controlled by the covariances of `ξᵢ` with bounded Lipschitz functions of
  the far sum `Wᵢ`.

`wasserstein_le_of_approxLocalDep` turns that split into a `1`-Wasserstein bound, using the
canonical Stein solutions of `1`-Lipschitz test functions from PaperLib. Unlike the
Chen–Goldstein–Shao bound `ProbabilityTheory.wassersteinEDist_one_localDependence_variance_le`,
no independence is assumed: `A₃` enters through a user-supplied bound `R i` on
`|E[ξᵢ g(Wᵢ)]|` over all `g` with `|g| ≤ 1` and `Lip g ≤ 1`. Under exact local dependence and
`E ξᵢ = 0`, `R i = 0`.

`kolmogorov_le_of_approxLocalDep` converts the bound to Kolmogorov distance with PaperLib's
smoothing inequality `kolmogorovSmirnovDist ≤ 2√W₁`.

The helper lemmas in the first section are copies of private lemmas of
`PaperLib.Probability.SteinMethod.LocalDependence` (Apache-2.0).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ExperimentLib
namespace KMS

/-! ### Helpers (copied from PaperLib, where they are private) -/

lemma memLp_sum_apply' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, MemLp (f j) p P) :
    MemLp (fun ω ↦ ∑ j ∈ s, f j ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha, ← Pi.add_def] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma abs_sub_sub_mul_deriv_le_mul_sq' {f : ℝ → ℝ} {C : ℝ} (hf : ContDiff ℝ 1 f)
    (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦
      (((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)).sub
        ((((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv
          (by ring) |>.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy; dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx; dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith' {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h → |∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have _ : IsProbabilityMeasure (P.map W) := ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable hγ_int.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

lemma integrable_sum_apply' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P :=
  memLp_one_iff_integrable.mp <| memLp_sum_apply' s fun j hj ↦ memLp_one_iff_integrable.mpr
    (hf j hj)

lemma integrable_abs_mul_sq_of_memLp_three' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 3 P) (hv : MemLp v 3 P) :
    Integrable (fun ω ↦ |u ω * v ω ^ 2|) P := by
  have hu3 : Integrable (fun ω ↦ |u ω| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hu.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hv3 : Integrable (fun ω ↦ |v ω| ^ 3) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hv.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  refine ((hu3.add (hv3.const_mul 2)).div_const 3).mono'
    (hu.aestronglyMeasurable.mul (hv.aestronglyMeasurable.pow 2)).norm (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg (v ω)),
    le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  have hfac : |u ω| ^ 3 + 2 * |v ω| ^ 3 - 3 * (|u ω| * v ω ^ 2) =
      (|u ω| - |v ω|) ^ 2 * (|u ω| + 2 * |v ω|) := by rw [← sq_abs (v ω)]; ring
  linarith [mul_nonneg (sq_nonneg (|u ω| - |v ω|)) (by positivity : 0 ≤ |u ω| + 2 * |v ω|)]

lemma memLp_two_mul_of_memLp_four' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 4 P) (hv : MemLp v 4 P) : MemLp (fun ω ↦ u ω * v ω) 2 P := by
  have hu4 : Integrable (fun ω ↦ |u ω| ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hu.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hv4 : Integrable (fun ω ↦ |v ω| ^ 4) P := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using
      hv.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have huv_meas := hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm huv_meas).mpr <|
    ((hu4.add hv4).div_const 2).mono' (huv_meas.norm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_mul, mul_pow,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|u ω| ^ 2 - |v ω| ^ 2)]

lemma integral_abs_sub_integral_le_sqrt_variance' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P) :
    ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P ≤ sqrt (variance Z P) := by
  set m := ∫ ω', Z ω' ∂P; set s := sqrt (variance Z P)
  have hint_abs : Integrable (fun ω ↦ |Z ω - m|) P :=
    ((hZ2.integrable one_le_two).sub (integrable_const m)).abs
  have hint_sq : Integrable (fun ω ↦ (Z ω - m) ^ 2) P := (hZ2.sub (memLp_const m)).integrable_sq
  have hvar : variance Z P = ∫ ω, (Z ω - m) ^ 2 ∂P := variance_eq_integral hZ2.aemeasurable
  by_cases hs0 : s = 0
  · have hAe := ae_eq_integral_of_variance_eq_zero hZ2 ((sqrt_eq_zero (variance_nonneg Z P)).mp hs0)
    have hzero : ∫ ω, |Z ω - m| ∂P = 0 :=
      (integral_congr_ae (hAe.mono fun ω hω ↦ by rw [hω, sub_self, abs_zero])).trans
        (integral_zero Ω ℝ)
    linarith [sqrt_nonneg (variance Z P)]
  · have hs_pos : 0 < s := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hs0)
    calc ∫ ω, |Z ω - m| ∂P
        ≤ ∫ ω, (s ^ 2 + (Z ω - m) ^ 2) / (2 * s) ∂P :=
          integral_mono hint_abs (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s))
            fun ω ↦ (le_div_iff₀ (by positivity)).mpr
              (by nlinarith [sq_nonneg (|Z ω - m| - s), sq_abs (Z ω - m)])
      _ = (s ^ 2 + variance Z P) / (2 * s) := by
          rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const, hvar]
          simp [probReal_univ]
      _ = s := by rw [← sq_sqrt (variance_nonneg Z P)]; field_simp [hs_pos.ne']; ring


/-! ### The approximate local-dependence Stein bound -/

lemma sqrt_two_div_pi_le_one : sqrt (2 / π) ≤ 1 := by
  rw [sqrt_le_one]
  rw [div_le_one pi_pos]; linarith [pi_gt_three]

/-- **Stein `1`-Wasserstein bound under approximate local dependence** (the decomposition in the
proof of Kojevnikov–Marmer–Song Lemma A.2). For `ξ i ∈ L⁴`, arbitrary neighborhoods `A i`,
`ηᵢ = ∑_{j ∈ A i} ξ j` and `W = ∑ ξ i`,
`W₁(Law W, N(0,1)) ≤ √(2/π)(√Var(∑ ξᵢηᵢ) + |1 − ∑ E ξᵢηᵢ|) + ∑ E|ξᵢηᵢ²| + ∑ R i`,
where `R i` bounds `|E[ξᵢ g(W − ηᵢ)]|` uniformly over `g` with `|g| ≤ 1` and `Lip g ≤ 1`. -/
theorem wasserstein_le_of_approxLocalDep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} (A : ι → Finset ι)
    (hmeas : ∀ i, Measurable (ξ i)) (h4 : ∀ i, MemLp (ξ i) 4 P) (R : ι → ℝ)
    (hR : ∀ i (g : ℝ → ℝ), (∀ x, |g x| ≤ 1) → LipschitzWith 1 g →
      |∫ ω, ξ i ω * g ((∑ j, ξ j ω) - localDepNeighborhoodSum A ξ i ω) ∂P| ≤ R i) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ∑ i, ξ i ω)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (sqrt (2 / π) *
          (sqrt (variance (fun ω ↦ ∑ i, ξ i ω * localDepNeighborhoodSum A ξ i ω) P) +
            |1 - ∑ i, ∫ ω, ξ i ω * localDepNeighborhoodSum A ξ i ω ∂P|) +
        ∑ i, ∫ ω, |ξ i ω * localDepNeighborhoodSum A ξ i ω ^ 2| ∂P + ∑ i, R i) := by
  let W : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω
  let η : ι → Ω → ℝ := localDepNeighborhoodSum A ξ
  have hη_def : ∀ i ω, η i ω = ∑ j ∈ A i, ξ j ω := fun i ω ↦ rfl
  have h3 : ∀ i, MemLp (ξ i) 3 P := fun i ↦ (h4 i).mono_exponent (by norm_num)
  have h2 : ∀ i, MemLp (ξ i) 2 P := fun i ↦ (h4 i).mono_exponent (by norm_num)
  have hξ_int : ∀ i, Integrable (ξ i) P := fun i ↦ (h2 i).integrable one_le_two
  have hW_meas : Measurable W := Finset.measurable_sum _ fun i _ ↦ hmeas i
  have hη_meas : ∀ i, Measurable (η i) := fun i ↦ by
    have : η i = fun ω ↦ ∑ j ∈ A i, ξ j ω := funext (hη_def i)
    rw [this]; exact Finset.measurable_sum _ fun j _ ↦ hmeas j
  have hW_int : Integrable W P := integrable_sum_apply' Finset.univ fun i _ ↦ hξ_int i
  have hη3 : ∀ i, MemLp (η i) 3 P := fun i ↦ memLp_sum_apply' (A i) fun j _ ↦ h3 j
  have hη4 : ∀ i, MemLp (η i) 4 P := fun i ↦ memLp_sum_apply' (A i) fun j _ ↦ h4 j
  have hη2 : ∀ i, MemLp (η i) 2 P := fun i ↦ (hη3 i).mono_exponent (by norm_num)
  have hprod2 : ∀ i, MemLp (fun ω ↦ ξ i ω * η i ω) 2 P := fun i ↦
    memLp_two_mul_of_memLp_four' (h4 i) (hη4 i)
  have hξη_int : ∀ i, Integrable (fun ω ↦ ξ i ω * η i ω) P := fun i ↦
    (hprod2 i).integrable one_le_two
  have hξη2_int : ∀ i, Integrable (fun ω ↦ |ξ i ω * η i ω ^ 2|) P :=
    fun i ↦ integrable_abs_mul_sq_of_memLp_three' (h3 i) (hη3 i)
  set c : ℝ := ∑ i, ∫ ω, ξ i ω * η i ω ∂P with hc_def
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith' hW_meas hW_int
    fun h hh ↦ ?_
  let f : ℝ → ℝ := normalSteinSol h
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol_of_lipschitzWith hh
  have hf_meas : Measurable f := hf_c1.continuous.measurable
  have hdf_meas : Measurable (deriv f) := (hf_c1.continuous_deriv le_rfl).measurable
  have hf_bdd : ∀ u, |f u| ≤ 1 := fun u ↦ by
    simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hh u
  have hdf_bdd : ∀ u, |deriv f u| ≤ sqrt (2 / π) := fun u ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hh u
  have hdf_lip : ∀ u v, |deriv f u - deriv f v| ≤ 2 * |u - v| := fun u v ↦ by
    simpa only [NNReal.coe_one, mul_one] using
      abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hh u v
  have hf_lip : LipschitzWith 1 f := by
    refine lipschitzWith_of_nnNorm_deriv_le (hf_c1.differentiable one_ne_zero) fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact (hdf_bdd x).trans sqrt_two_div_pi_le_one
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P :=
    ((integrable_const |h 0|).add hW_int.norm).mono'
      (hh.continuous.measurable.comp hW_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        have hlip := hh.dist_le_mul (W ω) 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
          Real.norm_eq_abs] at hlip ⊢
        linarith [abs_sub_abs_le_abs_sub (h (W ω)) (h 0)])
  have hdfW_int : Integrable (fun ω ↦ deriv f (W ω)) P :=
    Integrable.of_bound (hdf_meas.comp hW_meas).aestronglyMeasurable (sqrt (2 / π))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hdf_bdd (W ω))
  have hξf_int : ∀ i (g : Ω → ℝ), Measurable g → Integrable (fun ω ↦ ξ i ω * f (g ω)) P :=
    fun i g hg ↦ (hξ_int i).norm.mono'
      ((hmeas i).mul (hf_meas.comp hg)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf_bdd (g ω)))
  have hWi_meas : ∀ i, Measurable (fun ω ↦ W ω - η i ω) := fun i ↦ hW_meas.sub (hη_meas i)
  have hdiff_int : ∀ i, Integrable (fun ω ↦ ξ i ω * (f (W ω) - f (W ω - η i ω))) P := fun i ↦
    ((hξf_int i W hW_meas).sub (hξf_int i _ (hWi_meas i))).congr
      (ae_of_all _ fun _ ↦ (mul_sub _ _ _).symm)
  have hWf_eq : (fun ω ↦ W ω * f (W ω)) = fun ω ↦ ∑ i, ξ i ω * f (W ω) :=
    funext fun ω ↦ Finset.sum_mul Finset.univ (fun i ↦ ξ i ω) (f (W ω))
  have hWf_int : Integrable (fun ω ↦ W ω * f (W ω)) P := by
    rw [hWf_eq]; exact integrable_sum_apply' Finset.univ fun i _ ↦ hξf_int i W hW_meas
  -- Stein identity.
  have h1 : ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1 =
      ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := by
    calc ∫ ω, h (W ω) ∂P - ∫ z, h z ∂gaussianReal 0 1
        = ∫ ω, (h (W ω) - ∫ z, h z ∂gaussianReal 0 1) ∂P := by
          rw [integral_sub hhW_int (integrable_const _), integral_const]; simp [probReal_univ]
      _ = ∫ ω, (deriv f (W ω) - W ω * f (W ω)) ∂P := integral_congr_ae (ae_of_all _ fun ω ↦
          (normalSteinOp_normalSteinSol_of_lipschitzWith hh (W ω)).symm)
      _ = ∫ ω, deriv f (W ω) ∂P - ∫ ω, W ω * f (W ω) ∂P := integral_sub hdfW_int hWf_int
  have hsplit : ∫ ω, W ω * f (W ω) ∂P =
      ∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P +
        ∑ i, ∫ ω, ξ i ω * f (W ω - η i ω) ∂P := by
    rw [hWf_eq, integral_finsetSum Finset.univ fun i _ ↦ hξf_int i W hW_meas,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_add (hdiff_int i) (hξf_int i _ (hWi_meas i))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp only; ring)
  -- Remainders.
  let U : Ω → ℝ := fun ω ↦ ∑ i, (ξ i ω * η i ω - ∫ ω', ξ i ω' * η i ω' ∂P)
  have hU_int : Integrable U P :=
    integrable_sum_apply' Finset.univ fun i _ ↦ (hξη_int i).sub (integrable_const _)
  have hdfU_int : Integrable (fun ω ↦ deriv f (W ω) * U ω) P :=
    (hU_int.norm.const_mul (sqrt (2 / π))).mono'
      ((hdf_meas.comp hW_meas).aestronglyMeasurable.mul hU_int.1) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω)) (abs_nonneg _))
  have hξηdf_int : ∀ i, Integrable (fun ω ↦ ξ i ω * η i ω * deriv f (W ω)) P := fun i ↦
    ((hξη_int i).norm.const_mul (sqrt (2 / π))).mono'
      (((hmeas i).mul (hη_meas i)).mul (hdf_meas.comp hW_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (sqrt (2 / π))]
        exact mul_le_mul_of_nonneg_left (hdf_bdd (W ω)) (abs_nonneg _))
  let Rm : ι → Ω → ℝ := fun i ω ↦ ξ i ω * ((f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω))
  have hR_pt : ∀ i ω, |Rm i ω| ≤ |ξ i ω * η i ω ^ 2| := fun i ω ↦ by
    have ht := abs_sub_sub_mul_deriv_le_mul_sq' hf_c1 hdf_lip (W ω) (W ω - η i ω)
    have hrem : |(f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω)| ≤ η i ω ^ 2 := by
      rw [show f (W ω - η i ω) - f (W ω) - (W ω - η i ω - W ω) * deriv f (W ω) =
          -((f (W ω) - f (W ω - η i ω)) - η i ω * deriv f (W ω)) by ring, abs_neg,
        show (W ω - η i ω - W ω) ^ 2 = η i ω ^ 2 by ring] at ht; linarith
    dsimp only [Rm]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (η i ω))]
    exact mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
  have hR_int : ∀ i, Integrable (Rm i) P := fun i ↦ ((hdiff_int i).sub (hξηdf_int i)).congr
    (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, Rm]; ring)
  have hdecomp : ∫ ω, deriv f (W ω) ∂P - ∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P =
      (1 - c) * ∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (W ω) * U ω ∂P - ∑ i, ∫ ω, Rm i ω ∂P := by
    have e1 : ∫ ω, deriv f (W ω) * U ω ∂P =
        (∑ i, ∫ ω, ξ i ω * η i ω * deriv f (W ω) ∂P) - c * ∫ ω, deriv f (W ω) ∂P := by
      have hU_eq : (fun ω ↦ deriv f (W ω) * U ω) =
          fun ω ↦ (∑ i, ξ i ω * η i ω * deriv f (W ω)) - c * deriv f (W ω) := funext fun ω ↦ by
        dsimp only [U]; rw [Finset.sum_sub_distrib, ← hc_def, ← Finset.sum_mul]; ring
      rw [hU_eq, integral_sub (integrable_sum_apply' Finset.univ fun i _ ↦ hξηdf_int i)
        (hdfW_int.const_mul c), integral_finsetSum Finset.univ fun i _ ↦ hξηdf_int i,
        integral_const_mul]
    have e2 : ∑ i, ∫ ω, Rm i ω ∂P = (∑ i, ∫ ω, ξ i ω * (f (W ω) - f (W ω - η i ω)) ∂P) -
        ∑ i, ∫ ω, ξ i ω * η i ω * deriv f (W ω) ∂P := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← integral_sub (hdiff_int i) (hξηdf_int i)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply, Rm]; ring)
    rw [e1, e2]; ring
  rw [h1, hsplit, ← sub_sub, hdecomp]
  -- Bound the four pieces.
  have hb0 : |(1 - c) * ∫ ω, deriv f (W ω) ∂P| ≤ sqrt (2 / π) * |1 - c| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |deriv f (W ω)| ∂P ≤ ∫ _ω, sqrt (2 / π) ∂P :=
          integral_mono hdfW_int.abs (integrable_const _) fun ω ↦ hdf_bdd (W ω)
      _ = sqrt (2 / π) := by simp [probReal_univ]
  let Z : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω * η i ω
  have hZ2 : MemLp Z 2 P := memLp_sum_apply' Finset.univ fun i _ ↦ hprod2 i
  have hZ_mean : ∫ ω', Z ω' ∂P = c :=
    integral_finsetSum Finset.univ fun i _ ↦ (hprod2 i).integrable one_le_two
  have hU_eq : ∀ ω, U ω = Z ω - ∫ ω', Z ω' ∂P := fun ω ↦ by
    simp only [U, Z, Finset.sum_sub_distrib, hZ_mean, hc_def]
  have hb1 : |∫ ω, deriv f (W ω) * U ω ∂P| ≤
      sqrt (2 / π) * sqrt (variance Z P) := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |deriv f (W ω) * U ω| ∂P ≤ ∫ ω, sqrt (2 / π) * |U ω| ∂P :=
          integral_mono hdfU_int.abs (hU_int.abs.const_mul _) fun ω ↦ by
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hdf_bdd (W ω)) (abs_nonneg _)
      _ = sqrt (2 / π) * ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ∂P := by
          rw [integral_const_mul]; simp only [hU_eq]
      _ ≤ sqrt (2 / π) * sqrt (variance Z P) :=
          mul_le_mul_of_nonneg_left (integral_abs_sub_integral_le_sqrt_variance' hZ2)
            (sqrt_nonneg _)
  have hb2 : |∑ i, ∫ ω, Rm i ω ∂P| ≤ ∑ i, ∫ ω, |ξ i ω * η i ω ^ 2| ∂P :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      abs_integral_le_integral_abs.trans (integral_mono (hR_int i).abs (hξη2_int i) (hR_pt i))
  have hb3 : |∑ i, ∫ ω, ξ i ω * f (W ω - η i ω) ∂P| ≤ ∑ i, R i :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      hR i f hf_bdd hf_lip
  calc |(1 - c) * ∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (W ω) * U ω ∂P -
          ∑ i, ∫ ω, Rm i ω ∂P - ∑ i, ∫ ω, ξ i ω * f (W ω - η i ω) ∂P|
      ≤ |(1 - c) * ∫ ω, deriv f (W ω) ∂P| + |∫ ω, deriv f (W ω) * U ω ∂P| +
          |∑ i, ∫ ω, Rm i ω ∂P| + |∑ i, ∫ ω, ξ i ω * f (W ω - η i ω) ∂P| := by
        have := abs_sub (∫ ω, deriv f (W ω) * U ω ∂P) 0
        have a1 := abs_sub ((1 - c) * ∫ ω, deriv f (W ω) ∂P) (∫ ω, deriv f (W ω) * U ω ∂P)
        have a2 := abs_sub ((1 - c) * ∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (W ω) * U ω ∂P)
          (∑ i, ∫ ω, Rm i ω ∂P)
        have a3 := abs_sub ((1 - c) * ∫ ω, deriv f (W ω) ∂P - ∫ ω, deriv f (W ω) * U ω ∂P -
          ∑ i, ∫ ω, Rm i ω ∂P) (∑ i, ∫ ω, ξ i ω * f (W ω - η i ω) ∂P)
        linarith
    _ ≤ sqrt (2 / π) * |1 - c| + sqrt (2 / π) * sqrt (variance Z P) +
          ∑ i, ∫ ω, |ξ i ω * η i ω ^ 2| ∂P + ∑ i, R i := by linarith
    _ = _ := by ring

end KMS
end ExperimentLib
