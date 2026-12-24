/-
Eq. (14) of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4, Appendix E, Step 1): the
Gaussian-mixture martingale and its time-uniform coverage.

The setting: `Z_1, Z_2, …` standard Gaussian, `Z_{n+1}` revealed after `𝒢 n` and independent of it,
and standard deviations `s_n` that are `𝒢 n`-measurable (the paper's `σ_{j|j−1}`, which may depend
on the past). No bound on `s_n` is needed.

* `gaussExp s Z l n = exp(∑_{j<n} (l s_j Z_j − l² s_j²/2))`, the paper's `M_t(λ)`;
  `gaussExp_martingale`: it is a martingale with mean `1`, for every `l`.
* `gaussMixture_eq`: its mixture over `l ~ N(0, η²)` in closed form, also when all `s_j` vanish.
* `gauss_mixture_coverage`: eq. (14). The events `{∀ t ≥ 1, M_t < 1/α}` and
  `{∀ t ≥ 1, |(1/t)∑ s_j Z_j| < half-width}` are equal and have probability at least `1 − α`.
* `gaussP`, `gaussFilt`: i.i.d. standard Gaussians on `ℕ → ℝ`, where the hypotheses hold
  (`gauss_mixture_coverage_model`).
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.Gaussian
public import ExperimentLib.Probability.Martingale.Mixture
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace ExperimentLib
namespace HamBojinovLindon

open Probability.Martingale Statistics.Sequential

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- `M_t(λ) = exp(∑_{j≤t} (λ σ_j Z_j − λ² σ_j²/2))` (Appendix E, Step 1), at `t = n`. -/
noncomputable def gaussExp (s Z : ℕ → Ω → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ j ∈ range n, (l * s j ω * Z j ω - l ^ 2 * s j ω ^ 2 / 2))

lemma gaussExp_eq (s Z : ℕ → Ω → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) :
    gaussExp s Z l n ω = Real.exp (l * (∑ j ∈ range n, s j ω * Z j ω) -
      l ^ 2 * (∑ j ∈ range n, s j ω ^ 2) / 2) := by
  rw [gaussExp, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  simp only [mul_assoc]

lemma gaussExp_nonneg (s Z : ℕ → Ω → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ gaussExp s Z l n ω :=
  (Real.exp_pos _).le

lemma gaussExp_succ (s Z : ℕ → Ω → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) :
    gaussExp s Z l (n + 1) ω =
      gaussExp s Z l n ω * Real.exp (l * s n ω * Z n ω - l ^ 2 * s n ω ^ 2 / 2) := by
  rw [gaussExp, gaussExp, Finset.sum_range_succ, Real.exp_add]

lemma lintegral_gaussian_tilt (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * z - t ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have hfun : (fun z : ℝ => Real.exp (t * z - t ^ 2 / 2)) =
      fun z => Real.exp (-(t ^ 2 / 2)) * Real.exp (t * z) := by
    funext z
    rw [← Real.exp_add]
    ring_nf
  have hint : Integrable (fun z : ℝ => Real.exp (t * z - t ^ 2 / 2)) (gaussianReal 0 1) := by
    rw [hfun]
    exact (integrable_exp_mul_gaussianReal t).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    hfun, integral_const_mul]
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  simp only [mgf] at h
  rw [h, ← Real.exp_add]
  simp

/-- One step: a past-measurable weight times the tilt `exp(l s_n Z_n − l² s_n²/2)` keeps its
integral, because `Z_n ~ N(0, 1)` is independent of the past. -/
lemma lintegral_mul_tilt {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0)
    {F : Ω → ℝ≥0∞} {s Z : Ω → ℝ} (hF : Measurable[m] F) (hs : Measurable[m] s)
    (hZ : Measurable Z) (hlaw : μ.map Z = gaussianReal 0 1)
    (hind : Indep (MeasurableSpace.comap Z inferInstance) m μ) (l : ℝ) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (l * s ω * Z ω - l ^ 2 * s ω ^ 2 / 2)) ∂μ =
      ∫⁻ ω, F ω ∂μ := by
  have hX : Measurable[m] fun ω => (F ω, s ω) := hF.prodMk hs
  have hX' : Measurable fun ω => (F ω, s ω) := hX.mono hm le_rfl
  have hindF : IndepFun (fun ω => (F ω, s ω)) Z μ :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind.symm hX.comap_le)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hZ.aemeasurable).1 hindF
  set G : (ℝ≥0∞ × ℝ) × ℝ → ℝ≥0∞ := fun q =>
    q.1.1 * ENNReal.ofReal (Real.exp (l * q.1.2 * q.2 - l ^ 2 * q.1.2 ^ 2 / 2)) with hG
  have hGm : Measurable G := by
    refine (measurable_fst.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp ?_)
    fun_prop
  calc ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (l * s ω * Z ω - l ^ 2 * s ω ^ 2 / 2)) ∂μ
      = ∫⁻ q, G q ∂(μ.map fun ω => ((F ω, s ω), Z ω)) :=
        (lintegral_map hGm (hX'.prodMk hZ)).symm
    _ = ∫⁻ x, ∫⁻ z, G (x, z) ∂(gaussianReal 0 1) ∂(μ.map fun ω => (F ω, s ω)) := by
        rw [hmap, hlaw, lintegral_prod _ hGm.aemeasurable]
    _ = ∫⁻ x, x.1 ∂(μ.map fun ω => (F ω, s ω)) := by
        refine lintegral_congr fun x => ?_
        simp only [hG]
        rw [lintegral_const_mul _ (by fun_prop)]
        have h := lintegral_gaussian_tilt (l * x.2)
        simp only [mul_pow] at h
        rw [h, mul_one]
    _ = ∫⁻ ω, F ω ∂μ := lintegral_map measurable_fst hX'

section Process

variable {s Z : ℕ → Ω → ℝ} (hs : ∀ n, Measurable[𝒢 n] (s n))
  (hZ : ∀ n, Measurable[𝒢 (n + 1)] (Z n))

include hs hZ

lemma measurable_gaussSum (n : ℕ) :
    Measurable[𝒢 n] fun ω => ∑ j ∈ range n, s j ω * Z j ω := by
  refine Finset.measurable_sum (range n) fun j hj => ?_
  have hj' : j + 1 ≤ n := Finset.mem_range.1 hj
  exact ((hs j).mono (𝒢.mono (by omega)) le_rfl).mul ((hZ j).mono (𝒢.mono hj') le_rfl)

omit hZ in
lemma measurable_gaussVar (n : ℕ) : Measurable[𝒢 n] fun ω => ∑ j ∈ range n, s j ω ^ 2 := by
  refine Finset.measurable_sum (range n) fun j hj => ?_
  exact ((hs j).mono (𝒢.mono (Finset.mem_range.1 hj).le) le_rfl).pow_const 2

lemma measurable_gaussExp (l : ℝ) (n : ℕ) : Measurable[𝒢 n] (gaussExp s Z l n) := by
  have h : gaussExp s Z l n = fun ω => Real.exp (l * (∑ j ∈ range n, s j ω * Z j ω) -
      l ^ 2 * (∑ j ∈ range n, s j ω ^ 2) / 2) := funext (gaussExp_eq s Z l n)
  rw [h]
  exact (((measurable_gaussSum hs hZ n).const_mul l).sub
    (((measurable_gaussVar hs n).const_mul (l ^ 2)).div_const 2)).exp

variable [IsProbabilityMeasure μ] (hlaw : ∀ n, μ.map (Z n) = gaussianReal 0 1)
  (hind : ∀ n, Indep (MeasurableSpace.comap (Z n) inferInstance) (𝒢 n) μ)

include hlaw hind

lemma setLIntegral_gaussExp_succ (l : ℝ) (n : ℕ) {A : Set Ω} (hA : MeasurableSet[𝒢 n] A) :
    ∫⁻ ω in A, ENNReal.ofReal (gaussExp s Z l (n + 1) ω) ∂μ =
      ∫⁻ ω in A, ENNReal.ofReal (gaussExp s Z l n ω) ∂μ := by
  have hA' : MeasurableSet A := 𝒢.le n A hA
  rw [← lintegral_indicator hA', ← lintegral_indicator hA']
  have hF : Measurable[𝒢 n] (A.indicator fun ω => ENNReal.ofReal (gaussExp s Z l n ω)) :=
    (ENNReal.measurable_ofReal.comp (measurable_gaussExp hs hZ l n)).indicator hA
  rw [← lintegral_mul_tilt (𝒢.le n) hF (hs n) ((hZ n).mono (𝒢.le (n + 1)) le_rfl) (hlaw n)
    (hind n) l]
  refine lintegral_congr fun ω => ?_
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, gaussExp_succ,
      ENNReal.ofReal_mul (gaussExp_nonneg s Z l n ω)]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]

lemma lintegral_gaussExp (l : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (gaussExp s Z l n ω) ∂μ = 1 := by
  induction n with
  | zero => simp [gaussExp]
  | succ n ih =>
    have h := setLIntegral_gaussExp_succ hs hZ hlaw hind l n (A := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [h, ih]

lemma integrable_gaussExp (l : ℝ) (n : ℕ) : Integrable (gaussExp s Z l n) μ := by
  refine ⟨((measurable_gaussExp hs hZ l n).mono (𝒢.le n) le_rfl).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => gaussExp_nonneg s Z l _ ω),
    lintegral_gaussExp hs hZ hlaw hind l n]
  exact ENNReal.one_lt_top

/-- `M_t(λ)` is a martingale, for predictable standard deviations (Appendix E, Step 1). -/
theorem gaussExp_martingale (l : ℝ) : Martingale (gaussExp s Z l) 𝒢 μ := by
  refine martingale_of_setIntegral_eq_succ
    (fun n => (measurable_gaussExp hs hZ l n).stronglyMeasurable)
    (integrable_gaussExp hs hZ hlaw hind l) fun n A hA => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => gaussExp_nonneg s Z l _ ω)
      (integrable_gaussExp hs hZ hlaw hind l n).aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => gaussExp_nonneg s Z l _ ω)
      (integrable_gaussExp hs hZ hlaw hind l (n + 1)).aestronglyMeasurable.restrict,
    setLIntegral_gaussExp_succ hs hZ hlaw hind l n hA]

end Process

/-- The `N(0, η²)` mixture of `M_t(λ)` in closed form, for every value of the variances. -/
lemma gaussMixture_eq (s Z : ℕ → Ω → ℝ) {η2 : ℝ≥0} (hη : η2 ≠ 0) (n : ℕ) (ω : Ω) :
    ∫ l, gaussExp s Z l n ω ∂(gaussianReal 0 η2) =
      √(1 / (1 + η2 * ∑ j ∈ range n, s j ω ^ 2)) *
        Real.exp (η2 * (∑ j ∈ range n, s j ω * Z j ω) ^ 2 /
          (2 * (1 + η2 * ∑ j ∈ range n, s j ω ^ 2))) := by
  simp only [gaussExp_eq]
  have hV0 : 0 ≤ ∑ j ∈ range n, s j ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hV0.eq_or_lt with hV | hV
  · have hz : ∀ j ∈ range n, s j ω = 0 := fun j hj =>
      pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hV.symm j hj)
    have hL : ∑ j ∈ range n, s j ω * Z j ω = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]
    rw [hL, ← hV]
    simp
  · exact gauss_mixture_closed_form hV hη _

/-- The printed half-width of eq. (14), squared: `2a/(t²η²) log(√a/α) = a/(t²η²) log(a/α²)`. -/
lemma log_sqrt_div {a α : ℝ} (ha : 0 < a) :
    2 * Real.log (√a / α) = Real.log (a / α ^ 2) := by
  have h : a / α ^ 2 = (√a / α) ^ 2 := by rw [div_pow, Real.sq_sqrt ha.le]
  rw [h, Real.log_pow]
  norm_num

/-- **Eq. (14).** For `Z_n ~ N(0, 1)` independent of `𝒢 n`, predictable standard deviations `s_n`
and `V_t = ∑_{j≤t} s_j²` (the paper's `t σ̄²_t`), the event that the Gaussian mixture stays below
`1/α` is the event that `|(1/t)∑_{j≤t} s_j Z_j|` stays inside the printed half-width, and it has
probability at least `1 − α`. -/
theorem gauss_mixture_coverage [IsProbabilityMeasure μ] {s Z : ℕ → Ω → ℝ}
    (hs : ∀ n, Measurable[𝒢 n] (s n)) (hZ : ∀ n, Measurable[𝒢 (n + 1)] (Z n))
    (hlaw : ∀ n, μ.map (Z n) = gaussianReal 0 1)
    (hind : ∀ n, Indep (MeasurableSpace.comap (Z n) inferInstance) (𝒢 n) μ)
    {η2 : ℝ≥0} (hη : η2 ≠ 0) {α : ℝ} (hα : 0 < α) :
    {ω | ∀ t : ℕ, 1 ≤ t → ∫ l, gaussExp s Z l t ω ∂(gaussianReal 0 η2) < 1 / α} =
        {ω | ∀ t : ℕ, 1 ≤ t → |1 / t * ∑ j ∈ range t, s j ω * Z j ω| <
          √(2 * ((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / (t ^ 2 * η2) *
            Real.log (√((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / α))} ∧
      ENNReal.ofReal (1 - α) ≤
        μ {ω | ∀ t : ℕ, 1 ≤ t → |1 / t * ∑ j ∈ range t, s j ω * Z j ω| <
          √(2 * ((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / (t ^ 2 * η2) *
            Real.log (√((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / α))} := by
  have hη0 : (0 : ℝ) < η2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hη)
  have hset : {ω | ∀ t : ℕ, 1 ≤ t → ∫ l, gaussExp s Z l t ω ∂(gaussianReal 0 η2) < 1 / α} =
      {ω | ∀ t : ℕ, 1 ≤ t → |1 / t * ∑ j ∈ range t, s j ω * Z j ω| <
        √(2 * ((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / (t ^ 2 * η2) *
          Real.log (√((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / α))} := by
    ext ω
    refine forall_congr' fun t => imp_congr_right fun ht => ?_
    have ht0 : (0 : ℝ) < t := Nat.cast_pos.2 ht
    have hV : 0 ≤ ∑ j ∈ range t, s j ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [gaussMixture_eq s Z hη, gauss_boundary_iff hV hη0 hα ht0, Real.lt_sqrt (abs_nonneg _),
      sq_abs]
    have ha : 0 < (∑ j ∈ range t, s j ω ^ 2) * η2 + 1 := by positivity
    have e1 : 2 * ((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / (t ^ 2 * η2) *
        Real.log (√((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / α) =
        ((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / (t ^ 2 * η2) *
          Real.log (((∑ j ∈ range t, s j ω ^ 2) * η2 + 1) / α ^ 2) := by
      rw [← log_sqrt_div ha]
      ring
    have e2 : 1 + (η2 : ℝ) * ∑ j ∈ range t, s j ω ^ 2 =
        (∑ j ∈ range t, s j ω ^ 2) * η2 + 1 := by ring
    rw [e1, e2, one_div_mul_eq_div]
  refine ⟨hset, ?_⟩
  rw [← hset]
  have hjoint : ∀ n, StronglyMeasurable[MeasurableSpace.prod inferInstance (𝒢 n)]
      (Function.uncurry fun (l : ℝ) ω => gaussExp s Z l n ω) := fun n => by
    have hfst : @Measurable (ℝ × Ω) ℝ (MeasurableSpace.prod inferInstance (𝒢 n)) _ Prod.fst :=
      @measurable_fst ℝ Ω _ (𝒢 n)
    have hsnd : @Measurable (ℝ × Ω) Ω (MeasurableSpace.prod inferInstance (𝒢 n)) (𝒢 n)
        Prod.snd := @measurable_snd ℝ Ω _ (𝒢 n)
    have hL := (measurable_gaussSum hs hZ n).comp hsnd
    have hV := (measurable_gaussVar hs n).comp hsnd
    have h : (Function.uncurry fun (l : ℝ) ω => gaussExp s Z l n ω) = fun p : ℝ × Ω =>
        Real.exp (p.1 * (∑ j ∈ range n, s j p.2 * Z j p.2) -
          p.1 ^ 2 * (∑ j ∈ range n, s j p.2 ^ 2) / 2) := funext fun p => gaussExp_eq s Z p.1 n p.2
    rw [h]
    exact (((hfst.mul hL).sub (((hfst.pow_const 2).mul hV).div_const 2)).exp).stronglyMeasurable
  have hville := mixture_typeI (gaussianReal 0 η2) (fun l => gaussExp s Z l)
    (gaussExp_martingale hs hZ hlaw hind) (fun _ _ _ => (Real.exp_pos _).le) hjoint
    (fun l => by simp [gaussExp]) hα
  have hcover : (Set.univ : Set Ω) ⊆
      {ω | ∀ t : ℕ, 1 ≤ t → ∫ l, gaussExp s Z l t ω ∂(gaussianReal 0 η2) < 1 / α} ∪
        {ω | ∃ n, 1 / α ≤ ∫ l, gaussExp s Z l n ω ∂(gaussianReal 0 η2)} := by
    intro ω _
    by_cases h : ∃ n, 1 / α ≤ ∫ l, gaussExp s Z l n ω ∂(gaussianReal 0 η2)
    · exact Or.inr h
    · push Not at h
      exact Or.inl fun t _ => h t
  have h1 : (1 : ℝ≥0∞) ≤
      μ {ω | ∀ t : ℕ, 1 ≤ t → ∫ l, gaussExp s Z l t ω ∂(gaussianReal 0 η2) < 1 / α} +
        ENNReal.ofReal α := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ _ := (measure_mono hcover).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add le_rfl hville
  rw [ENNReal.ofReal_sub _ hα.le, ENNReal.ofReal_one]
  exact tsub_le_iff_right.2 h1

/-! ### The hypotheses hold for i.i.d. standard Gaussians -/

/-- I.i.d. standard Gaussians on `ℕ → ℝ`. -/
noncomputable def gaussP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure gaussP := by
  unfold gaussP
  infer_instance

/-- The σ-algebra of the first `n` Gaussians. -/
def gaussFilt : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) where
  seq n := ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance
  mono' := fun _ _ h => biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

lemma gaussP_iIndepFun : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) gaussP :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ (x : ℝ) => x)
    (fun _ => measurable_id)

lemma gaussP_map (n : ℕ) : gaussP.map (fun ω : ℕ → ℝ => ω n) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ => gaussianReal 0 1) n

lemma gaussP_indep (n : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → ℝ => ω n) inferInstance) (gaussFilt n) gaussP := by
  have hi := gaussP_iIndepFun
  rw [iIndepFun_iff_iIndep] at hi
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi
    (S := {n}) (T := Set.Iio n) (Set.disjoint_singleton_left.2 (lt_irrefl n))
  rw [_root_.iSup_singleton] at h
  exact h

/-- Eq. (14) for i.i.d. standard Gaussians, unit variances, `η² = 1` and `α = 1/20`. -/
theorem gauss_mixture_coverage_model :
    ENNReal.ofReal (1 - 1 / 20) ≤
      gaussP {ω | ∀ t : ℕ, 1 ≤ t → |1 / t * ∑ j ∈ range t, (1 : ℝ) * ω j| <
        √(2 * ((∑ _j ∈ range t, (1 : ℝ) ^ 2) * (1 : ℝ≥0) + 1) / (t ^ 2 * (1 : ℝ≥0)) *
          Real.log (√((∑ _j ∈ range t, (1 : ℝ) ^ 2) * (1 : ℝ≥0) + 1) / (1 / 20)))} :=
  (gauss_mixture_coverage (𝒢 := gaussFilt) (s := fun _ _ => 1) (Z := fun n ω => ω n)
    (fun _ => measurable_const)
    (fun n => (comap_measurable (fun ω : ℕ → ℝ => ω n)).mono
      (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio (n + 1)) =>
        MeasurableSpace.comap (fun ω : ℕ → ℝ => ω j) inferInstance) n (Nat.lt_succ_self n))
      le_rfl)
    gaussP_map gaussP_indep one_ne_zero (by norm_num)).2

end HamBojinovLindon
end ExperimentLib
