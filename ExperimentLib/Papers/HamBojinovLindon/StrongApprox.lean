/-
Eq. (15) of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4, Appendix E, Step 2) is false
as printed.

Eq. (15) approximates `(1/t)∑_{j≤t} u_j`, `u_j = τ̂_j − τ_j`, by `(1/t)∑_{j≤t} σ_{j|j−1} Z_j` with
`Z_j` i.i.d. standard Gaussian and `σ²_{j|j−1}` the variance bound of eq. (7), up to
`o(S̃_t^{3/8} log(S̃_t)/t)` almost surely. Strassen's theorem gives this with the true conditional
standard deviation of `u_j`, not with the bound.

* `mirrorDesign` (`p ≡ 1/2`, `Y(1) ≡ 1`, `Y(0) ≡ −1`) has `u_j = 0` on every path and `σ²_j = 4`.
* `strongApprox_counterexample`: whatever i.i.d. standard Gaussians are used, on whatever space,
  the printed approximation fails for this design. If it held, `(∑_{j<t} Z_j)/√t` would tend to
  `0` almost surely, hence in probability, but it is `N(0, 1)` for every `t`.
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.GammaCounterexamples
public import ExperimentLib.Papers.HamBojinovLindon.GaussianCoverage
public import ExperimentLib.Papers.HamBojinovLindon.RelativeConsistency
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace ExperimentLib
namespace HamBojinovLindon

lemma mirrorDesign_sigmaSq (n : ℕ) (w : ℕ → Bool) : mirrorDesign.sigmaSq n w = 4 := by
  simp only [mirrorDesign, coinDesign, SeqDesign.sigmaSq]
  norm_num

lemma mirrorDesign_Stilde (n : ℕ) (w : ℕ → Bool) : mirrorDesign.Stilde n w = 4 * n := by
  simp [SeqDesign.Stilde, mirrorDesign_sigmaSq, mul_comm]

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : ℕ → Ω → ℝ}

lemma map_sum_gaussian (hZ : ∀ n, Measurable (Z n)) (hlaw : ∀ n, P.map (Z n) = gaussianReal 0 1)
    (hind : iIndepFun Z P) (n : ℕ) :
    P.map (fun ω => ∑ j ∈ range n, Z j ω) = gaussianReal 0 n := by
  induction n with
  | zero => simp [Measure.map_const]
  | succ n ih =>
    have hS : Measurable fun ω => ∑ j ∈ range n, Z j ω :=
      Finset.measurable_sum _ fun j _ => hZ j
    have h1 : IndepFun (fun ω => ∑ j ∈ range n, Z j ω) (Z n) P := by
      have := hind.indepFun_finsetSum_of_notMem hZ (s := range n) (i := n) (by simp)
      convert this using 1
      funext ω
      simp
    have h2 := gaussianReal_add_gaussianReal_of_indepFun h1 ⟨hS.aemeasurable, ih⟩
      ⟨(hZ n).aemeasurable, hlaw n⟩
    have h3 : (fun ω => ∑ j ∈ range (n + 1), Z j ω) =
        (fun ω => ∑ j ∈ range n, Z j ω) + Z n := by
      funext ω
      simp [Finset.sum_range_succ]
    rw [h3, h2]
    simp

lemma map_sum_div_sqrt (hZ : ∀ n, Measurable (Z n)) (hlaw : ∀ n, P.map (Z n) = gaussianReal 0 1)
    (hind : iIndepFun Z P) {n : ℕ} (hn : 0 < n) :
    P.map (fun ω => (√n)⁻¹ * ∑ j ∈ range n, Z j ω) = gaussianReal 0 1 := by
  have hS : Measurable fun ω => ∑ j ∈ range n, Z j ω :=
    Finset.measurable_sum _ fun j _ => hZ j
  have h := Measure.map_map (μ := P) (measurable_const_mul (√(n : ℝ))⁻¹) hS
  rw [map_sum_gaussian hZ hlaw hind, gaussianReal_map_const_mul] at h
  rw [show (fun ω => (√(n : ℝ))⁻¹ * ∑ j ∈ range n, Z j ω) =
    ((√(n : ℝ))⁻¹ * ·) ∘ fun ω => ∑ j ∈ range n, Z j ω from rfl, ← h]
  congr 1
  · simp
  · apply NNReal.coe_injective
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_natCast, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hn'.le]
    exact inv_mul_cancel₀ hn'.ne'

/-- The normalized Gaussian sums do not tend to `0` almost surely. -/
lemma not_ae_tendsto_sum_div_sqrt (hZ : ∀ n, Measurable (Z n))
    (hlaw : ∀ n, P.map (Z n) = gaussianReal 0 1) (hind : iIndepFun Z P) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (√n)⁻¹ * ∑ j ∈ range n, Z j ω) atTop (𝓝 0) := by
  intro h
  have hm : ∀ n : ℕ, Measurable fun ω => (√n)⁻¹ * ∑ j ∈ range n, Z j ω := fun n =>
    (Finset.measurable_sum _ fun j _ => hZ j).const_mul _
  have hmeas := tendstoInMeasure_of_tendsto_ae (g := fun _ => (0 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) h 1 one_pos
  have hset : MeasurableSet {x : ℝ | 1 ≤ edist x 0} :=
    measurableSet_le measurable_const (measurable_id.edist measurable_const)
  have hconst : ∀ᶠ n : ℕ in atTop,
      P {ω | 1 ≤ edist ((√n)⁻¹ * ∑ j ∈ range n, Z j ω) 0} =
        gaussianReal 0 1 {x : ℝ | 1 ≤ edist x 0} := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← map_sum_div_sqrt hZ hlaw hind hn, Measure.map_apply (hm n) hset]
    rfl
  have h0 : gaussianReal 0 1 {x : ℝ | 1 ≤ edist x 0} = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hmeas
  have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  have hsub : Set.Ici (1 : ℝ) ⊆ {x : ℝ | 1 ≤ edist x 0} := fun x hx => by
    have hx' : (1 : ℝ) ≤ x := hx
    show 1 ≤ edist x 0
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact ENNReal.one_le_ofReal.2 hx'
  have := measure_mono_null hsub hvol
  simp at this

end

/-- The rate `(4t)^{3/8} log(4t)/√t` is bounded. -/
lemma rate_isBigO : (fun n : ℕ => (√n)⁻¹ * ((4 * (n : ℝ)) ^ (3 / 8 : ℝ) * Real.log (4 * n)))
    =O[atTop] fun _ => (1 : ℝ) := by
  have h4 : Tendsto (fun n : ℕ => 4 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlog := ((isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).comp_tendsto h4).isBigO
  have h1 : (fun n : ℕ => (√n)⁻¹ * ((4 * (n : ℝ)) ^ (3 / 8 : ℝ) * Real.log (4 * n)))
      =O[atTop] fun n : ℕ => (√n)⁻¹ * ((4 * (n : ℝ)) ^ (3 / 8 : ℝ) * (4 * n) ^ (1 / 8 : ℝ)) :=
    (isBigO_refl _ _).mul ((isBigO_refl _ _).mul hlog)
  refine h1.trans (IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← Real.rpow_add (by positivity), show (3 / 8 + 1 / 8 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [show (√(n : ℝ))⁻¹ * (2 * √n) = 2 by field_simp]
  norm_num

/-- **Eq. (15) fails as printed.** In `mirrorDesign` the errors `u_j = τ̂_j − τ_j` vanish on every
assignment path, while `σ²_{j|j−1} = 4`. So for i.i.d. standard Gaussians `Z_j` on any
probability space, coupled in any way with the assignments `w`, it is not true that almost surely
`(1/t)∑ u_j = (1/t)∑ σ_{j|j−1} Z_j + o(S̃_t^{3/8} log(S̃_t)/t)`. -/
theorem strongApprox_counterexample :
    (∀ n w, mirrorDesign.tauHat n w - mirrorDesign.tau n w = 0) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ℕ → Ω → ℝ), (∀ n, Measurable (Z n)) → (∀ n, P.map (Z n) = gaussianReal 0 1) →
      iIndepFun Z P → ∀ w : Ω → ℕ → Bool,
      ¬ ∀ᵐ ω ∂P,
        (fun t : ℕ => 1 / (t : ℝ) * ∑ j ∈ range t,
            (mirrorDesign.tauHat j (w ω) - mirrorDesign.tau j (w ω))
          - 1 / (t : ℝ) * ∑ j ∈ range t, √(mirrorDesign.sigmaSq j (w ω)) * Z j ω) =o[atTop]
        fun t : ℕ => mirrorDesign.Stilde t (w ω) ^ (3 / 8 : ℝ) *
          Real.log (mirrorDesign.Stilde t (w ω)) / t := by
  refine ⟨fun n w => by rw [mirrorDesign_tauHat, mirrorDesign_tau, sub_self], ?_⟩
  intro Ω _ P _ Z hZ hlaw hind w h
  refine not_ae_tendsto_sum_div_sqrt hZ hlaw hind ?_
  filter_upwards [h] with ω hω
  simp only [mirrorDesign_tauHat, mirrorDesign_tau, sub_self, Finset.sum_const_zero, mul_zero,
    zero_sub, mirrorDesign_sigmaSq, mirrorDesign_Stilde, ← Finset.mul_sum] at hω
  have h2 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h2] at hω
  have h3 := (isBigO_refl (fun t : ℕ => (√(t : ℝ))⁻¹ * t) atTop).mul_isLittleO hω
  have h4 : (fun t : ℕ => (√(t : ℝ))⁻¹ * ∑ j ∈ range t, Z j ω) =o[atTop] fun _ => (1 : ℝ) := by
    have h5 : (fun t : ℕ => (√(t : ℝ))⁻¹ * t * ((4 * (t : ℝ)) ^ (3 / 8 : ℝ) *
        Real.log (4 * t) / t)) =O[atTop] fun _ => (1 : ℝ) := by
      refine (rate_isBigO).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with t ht
      have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
      field_simp
    have h6 := (h3.trans_isBigO h5).const_mul_left (-1 / 2)
    refine h6.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
    field_simp
  exact (isLittleO_one_iff ℝ).1 h4

end HamBojinovLindon
end ExperimentLib
