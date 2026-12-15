/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6: moment bounds for censored products, used
by the covariance inequalities of Appendix A.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Setting
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Moment bounds for censoring tails

Under a uniform moment bound `E|Yᵢ|^p ≤ M` (`MomentBound`), with `Tᵢ = Yᵢ − φ_K(Yᵢ)`:

* `tail1`: `E|Tᵢ| ≤ M K^{1−p}` (`p ≥ 1`);
* `tail2`: `E|Tᵢ||Yⱼ| ≤ M K^{2−p}` (`p ≥ 2`);
* `tail3`: `E|Tᵢ||Yⱼ||Y_k| ≤ M K^{3−p}` (`p ≥ 3`);
* `tail4`: `E|Tᵢ||Yⱼ||Y_k||Y_l| ≤ M K^{4−p}` (`p ≥ 4`);
* `mom1`, `mom2`, `mom3`, `mom4`: `E|Yᵢ| ≤ 1 + M`, `E|YᵢYⱼ| ≤ 1 + 2M`, and `M` bounds for the
  products of three and four `|Y|`'s with total degree `p`.

The proofs replace Hölder's inequality by weighted AM–GM (`young2`–`young4`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace ExperimentLib
namespace KMS

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The censoring tail `Tᵢ = Yᵢ − φ_K(Yᵢ)`. -/
def tail (K : ℝ) (Y : ι → Ω → ℝ) (i : ι) (ω : Ω) : ℝ := Y i ω - censor K (Y i ω)

lemma MomentBound.measurable_tail {Y : ι → Ω → ℝ} {p M : ℝ} (hY : MomentBound P Y p M)
    (K : ℝ) (i : ι) : Measurable (tail K Y i) :=
  (hY.meas i).sub ((continuous_censor K).measurable.comp (hY.meas i))

lemma MomentBound.measurable_censor {Y : ι → Ω → ℝ} {p M : ℝ} (hY : MomentBound P Y p M)
    (K : ℝ) (i : ι) : Measurable (fun ω ↦ censor K (Y i ω)) :=
  (continuous_censor K).measurable.comp (hY.meas i)

omit [MeasurableSpace Ω] in
lemma abs_tail_le_abs {K : ℝ} (hK : 0 ≤ K) (Y : ι → Ω → ℝ) (i : ι) (ω : Ω) :
    |tail K Y i ω| ≤ |Y i ω| := by
  unfold tail
  have h := abs_censor_le_abs hK (Y i ω)
  unfold censor at h ⊢
  rcases le_total 0 (Y i ω) with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    rw [abs_le]; constructor
    · have : max (-K) (min K (Y i ω)) ≤ Y i ω := max_le (by linarith) (min_le_right _ _)
      linarith [le_abs_self (max (-K) (min K (Y i ω)))]
    · have : 0 ≤ max (-K) (min K (Y i ω)) := le_max_of_le_right (le_min hK h0)
      linarith
  · rw [abs_of_nonpos h0] at h ⊢
    rw [abs_le]; constructor
    · have : max (-K) (min K (Y i ω)) ≤ 0 := max_le (by linarith) ((min_le_right _ _).trans h0)
      linarith
    · have : Y i ω ≤ max (-K) (min K (Y i ω)) := le_max_of_le_right (le_min (by linarith) le_rfl)
      linarith

/-- Generic domination: a nonnegative function bounded by `c` times a convex combination of
`|Y_a|^p, |Y_b|^p, |Y_e|^p, |Y_f|^p` is integrable with integral at most `c M`. -/
lemma MomentBound.integral_le {Y : ι → Ω → ℝ} {p M : ℝ} (hY : MomentBound P Y p M)
    {F : Ω → ℝ} (hFm : AEStronglyMeasurable F P) (hF0 : ∀ ω, 0 ≤ F ω) {c : ℝ} (hc : 0 ≤ c)
    {w₁ w₂ w₃ w₄ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (h₄ : 0 ≤ w₄)
    (hw : w₁ + w₂ + w₃ + w₄ = 1) (a b e f : ι)
    (hle : ∀ ω, F ω ≤ c * (w₁ * |Y a ω| ^ p + w₂ * |Y b ω| ^ p + w₃ * |Y e ω| ^ p +
      w₄ * |Y f ω| ^ p)) :
    Integrable F P ∧ ∫ ω, F ω ∂P ≤ c * M := by
  have hD : Integrable (fun ω ↦ c * (w₁ * |Y a ω| ^ p + w₂ * |Y b ω| ^ p + w₃ * |Y e ω| ^ p +
      w₄ * |Y f ω| ^ p)) P :=
    ((((hY.int a).const_mul w₁).add ((hY.int b).const_mul w₂)).add
      ((hY.int e).const_mul w₃) |>.add ((hY.int f).const_mul w₄)).const_mul c
  have hFi : Integrable F P := hD.mono' hFm (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (hF0 ω)]; exact hle ω)
  refine ⟨hFi, (integral_mono hFi hD hle).trans ?_⟩
  have i1 : Integrable (fun ω ↦ w₁ * |Y a ω| ^ p) P := (hY.int a).const_mul w₁
  have i2 : Integrable (fun ω ↦ w₂ * |Y b ω| ^ p) P := (hY.int b).const_mul w₂
  have i3 : Integrable (fun ω ↦ w₃ * |Y e ω| ^ p) P := (hY.int e).const_mul w₃
  have i4 : Integrable (fun ω ↦ w₄ * |Y f ω| ^ p) P := (hY.int f).const_mul w₄
  have i12 : Integrable (fun ω ↦ w₁ * |Y a ω| ^ p + w₂ * |Y b ω| ^ p) P := i1.add i2
  have i123 : Integrable (fun ω ↦ w₁ * |Y a ω| ^ p + w₂ * |Y b ω| ^ p + w₃ * |Y e ω| ^ p) P :=
    i12.add i3
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have := hY.bound a; have := hY.bound b; have := hY.bound e; have := hY.bound f
  calc w₁ * ∫ ω, |Y a ω| ^ p ∂P + w₂ * ∫ ω, |Y b ω| ^ p ∂P + w₃ * ∫ ω, |Y e ω| ^ p ∂P +
        w₄ * ∫ ω, |Y f ω| ^ p ∂P ≤ w₁ * M + w₂ * M + w₃ * M + w₄ * M := by gcongr
    _ = M := by rw [← add_mul, ← add_mul, ← add_mul, hw, one_mul]

variable {Y : ι → Ω → ℝ} {p M : ℝ}

lemma MomentBound.tail1 (hY : MomentBound P Y p M) (hp : 1 ≤ p) {K : ℝ} (hK : 0 < K) (i : ι) :
    Integrable (fun ω ↦ |tail K Y i ω|) P ∧ ∫ ω, |tail K Y i ω| ∂P ≤ K ^ (1 - p) * M := by
  refine hY.integral_le ((hY.measurable_tail K i).abs).aestronglyMeasurable
    (fun _ ↦ abs_nonneg _) (by positivity) zero_le_one le_rfl le_rfl le_rfl (by norm_num)
    i i i i fun ω ↦ ?_
  have := abs_sub_censor_le hK hp (Y i ω)
  simp only [tail]; nlinarith [rpow_pos_of_pos hK (1 - p)]

lemma MomentBound.tail2 (hY : MomentBound P Y p M) (hp : 2 ≤ p) {K : ℝ} (hK : 0 < K)
    (i j : ι) :
    Integrable (fun ω ↦ |tail K Y i ω| * |Y j ω|) P ∧
      ∫ ω, |tail K Y i ω| * |Y j ω| ∂P ≤ K ^ (2 - p) * M := by
  have hp0 : 0 < p := by linarith
  refine hY.integral_le (F := fun ω ↦ |tail K Y i ω| * |Y j ω|) (c := K ^ (2 - p))
    (w₁ := (p - 1) / p) (w₂ := 1 / p) (w₃ := 0) (w₄ := 0)
    (((hY.measurable_tail K i).abs).mul (hY.meas j).abs).aestronglyMeasurable
    (fun _ ↦ by positivity) (by positivity) (div_nonneg (by linarith) hp0.le)
    (by positivity) le_rfl le_rfl (by field_simp; ring) i j i i fun ω ↦ ?_
  have ht := abs_sub_censor_le hK (q := p - 1) (by linarith) (Y i ω)
  rw [show (1 : ℝ) - (p - 1) = 2 - p by ring] at ht
  have hy := young2 (abs_nonneg (Y i ω)) (abs_nonneg (Y j ω)) (by linarith : 1 ≤ p)
  have hK' := rpow_pos_of_pos hK (2 - p)
  simp only [tail]
  calc |Y i ω - censor K (Y i ω)| * |Y j ω| ≤ |Y i ω| ^ (p - 1) * K ^ (2 - p) * |Y j ω| :=
        mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ = K ^ (2 - p) * (|Y i ω| ^ (p - 1) * |Y j ω|) := by ring
    _ ≤ K ^ (2 - p) * ((p - 1) / p * |Y i ω| ^ p + 1 / p * |Y j ω| ^ p) :=
        mul_le_mul_of_nonneg_left hy hK'.le
    _ = _ := by ring

lemma MomentBound.tail3 (hY : MomentBound P Y p M) (hp : 3 ≤ p) {K : ℝ} (hK : 0 < K)
    (i j k : ι) :
    Integrable (fun ω ↦ |tail K Y i ω| * |Y j ω| * |Y k ω|) P ∧
      ∫ ω, |tail K Y i ω| * |Y j ω| * |Y k ω| ∂P ≤ K ^ (3 - p) * M := by
  have hp0 : 0 < p := by linarith
  refine hY.integral_le (F := fun ω ↦ |tail K Y i ω| * |Y j ω| * |Y k ω|) (c := K ^ (3 - p))
    (w₁ := (p - 2) / p) (w₂ := 1 / p) (w₃ := 1 / p) (w₄ := 0)
    ((((hY.measurable_tail K i).abs).mul (hY.meas j).abs).mul
      (hY.meas k).abs).aestronglyMeasurable
    (fun _ ↦ by positivity) (by positivity) (div_nonneg (by linarith) hp0.le)
    (by positivity) (by positivity) le_rfl (by field_simp; ring) i j k i fun ω ↦ ?_
  have ht := abs_sub_censor_le hK (q := p - 2) (by linarith) (Y i ω)
  rw [show (1 : ℝ) - (p - 2) = 3 - p by ring] at ht
  have hy := young3 (abs_nonneg (Y i ω)) (abs_nonneg (Y j ω)) (abs_nonneg (Y k ω))
    (by linarith : 2 ≤ p)
  have hK' := rpow_pos_of_pos hK (3 - p)
  have hjk : 0 ≤ |Y j ω| * |Y k ω| := by positivity
  simp only [tail]
  calc |Y i ω - censor K (Y i ω)| * |Y j ω| * |Y k ω|
        = |Y i ω - censor K (Y i ω)| * (|Y j ω| * |Y k ω|) := by ring
    _ ≤ |Y i ω| ^ (p - 2) * K ^ (3 - p) * (|Y j ω| * |Y k ω|) :=
        mul_le_mul_of_nonneg_right ht hjk
    _ = K ^ (3 - p) * (|Y i ω| ^ (p - 2) * |Y j ω| * |Y k ω|) := by ring
    _ ≤ K ^ (3 - p) * ((p - 2) / p * |Y i ω| ^ p + 1 / p * |Y j ω| ^ p +
          1 / p * |Y k ω| ^ p) := mul_le_mul_of_nonneg_left hy hK'.le
    _ = _ := by ring

lemma MomentBound.tail4 (hY : MomentBound P Y p M) (hp : 4 ≤ p) {K : ℝ} (hK : 0 < K)
    (i j k l : ι) :
    Integrable (fun ω ↦ |tail K Y i ω| * |Y j ω| * |Y k ω| * |Y l ω|) P ∧
      ∫ ω, |tail K Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| ∂P ≤ K ^ (4 - p) * M := by
  have hp0 : 0 < p := by linarith
  refine hY.integral_le (F := fun ω ↦ |tail K Y i ω| * |Y j ω| * |Y k ω| * |Y l ω|)
    (c := K ^ (4 - p)) (w₁ := (p - 3) / p) (w₂ := 1 / p) (w₃ := 1 / p) (w₄ := 1 / p)
    (((((hY.measurable_tail K i).abs).mul (hY.meas j).abs).mul
      (hY.meas k).abs).mul (hY.meas l).abs).aestronglyMeasurable
    (fun _ ↦ by positivity) (by positivity) (div_nonneg (by linarith) hp0.le)
    (by positivity) (by positivity) (by positivity) (by field_simp; ring) i j k l fun ω ↦ ?_
  have ht := abs_sub_censor_le hK (q := p - 3) (by linarith) (Y i ω)
  rw [show (1 : ℝ) - (p - 3) = 4 - p by ring] at ht
  have hy := young4 (abs_nonneg (Y i ω)) (abs_nonneg (Y j ω)) (abs_nonneg (Y k ω))
    (abs_nonneg (Y l ω)) (by linarith : 3 ≤ p)
  have hK' := rpow_pos_of_pos hK (4 - p)
  have hjk : 0 ≤ |Y j ω| * |Y k ω| * |Y l ω| := by positivity
  simp only [tail]
  calc |Y i ω - censor K (Y i ω)| * |Y j ω| * |Y k ω| * |Y l ω|
        = |Y i ω - censor K (Y i ω)| * (|Y j ω| * |Y k ω| * |Y l ω|) := by ring
    _ ≤ |Y i ω| ^ (p - 3) * K ^ (4 - p) * (|Y j ω| * |Y k ω| * |Y l ω|) :=
        mul_le_mul_of_nonneg_right ht hjk
    _ = K ^ (4 - p) * (|Y i ω| ^ (p - 3) * |Y j ω| * |Y k ω| * |Y l ω|) := by ring
    _ ≤ K ^ (4 - p) * ((p - 3) / p * |Y i ω| ^ p + 1 / p * |Y j ω| ^ p +
          1 / p * |Y k ω| ^ p + 1 / p * |Y l ω| ^ p) := mul_le_mul_of_nonneg_left hy hK'.le
    _ = _ := by ring

/-- `E|Yᵢ| ≤ 1 + M`. -/
lemma MomentBound.mom1 (hY : MomentBound P Y p M) [IsProbabilityMeasure P] (hp : 1 ≤ p)
    (i : ι) : Integrable (fun ω ↦ |Y i ω|) P ∧ ∫ ω, |Y i ω| ∂P ≤ 1 + M := by
  have hD : Integrable (fun ω ↦ 1 + |Y i ω| ^ p) P := (integrable_const 1).add (hY.int i)
  have hle : ∀ ω, |Y i ω| ≤ 1 + |Y i ω| ^ p := fun ω ↦ le_one_add_rpow (abs_nonneg _) hp
  have hFi : Integrable (fun ω ↦ |Y i ω|) P :=
    hD.mono' (hY.meas i).abs.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hle ω)
  refine ⟨hFi, (integral_mono hFi hD hle).trans ?_⟩
  rw [integral_add (integrable_const 1) (hY.int i)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hY.bound i]

lemma MomentBound.integrable (hY : MomentBound P Y p M) [IsProbabilityMeasure P] (hp : 1 ≤ p)
    (i : ι) : Integrable (Y i) P :=
  (hY.mom1 hp i).1.mono' (hY.meas i).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs])

/-- `E|YᵢYⱼ| ≤ 1 + 2M`. -/
lemma MomentBound.mom2 (hY : MomentBound P Y p M) [IsProbabilityMeasure P] (hp : 2 ≤ p)
    (i j : ι) : Integrable (fun ω ↦ |Y i ω| * |Y j ω|) P ∧
      ∫ ω, |Y i ω| * |Y j ω| ∂P ≤ 1 + 2 * M := by
  have hD : Integrable (fun ω ↦ 1 + |Y i ω| ^ p + |Y j ω| ^ p) P :=
    ((integrable_const 1).add (hY.int i)).add (hY.int j)
  have hle : ∀ ω, |Y i ω| * |Y j ω| ≤ 1 + |Y i ω| ^ p + |Y j ω| ^ p := fun ω ↦
    mul_le_one_add_rpow_add_rpow (abs_nonneg _) (abs_nonneg _) hp
  have hFi : Integrable (fun ω ↦ |Y i ω| * |Y j ω|) P :=
    hD.mono' ((hY.meas i).abs.mul (hY.meas j).abs).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hFi, (integral_mono hFi hD hle).trans ?_⟩
  have i1 : Integrable (fun ω ↦ 1 + |Y i ω| ^ p) P := (integrable_const 1).add (hY.int i)
  rw [integral_add i1 (hY.int j), integral_add (integrable_const 1) (hY.int i)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hY.bound i, hY.bound j]

/-- `E|Yᵢ||Yⱼ||Y_k| ≤ M` for `p = 3`-type products: `E|Yᵢ|^{p−2}|Yⱼ||Y_k| ≤ M`; here we only
need the integrability and the crude bound `E|YᵢYⱼY_k| ≤ 1 + 3M` (`p ≥ 3`). -/
lemma MomentBound.mom3 (hY : MomentBound P Y p M) [IsProbabilityMeasure P] (hp : 3 ≤ p)
    (i j k : ι) : Integrable (fun ω ↦ |Y i ω| * |Y j ω| * |Y k ω|) P ∧
      ∫ ω, |Y i ω| * |Y j ω| * |Y k ω| ∂P ≤ 1 + 3 * M := by
  have hp0 : 0 < p := by linarith
  have hD : Integrable (fun ω ↦ 1 + (|Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p)) P :=
    (integrable_const 1).add (((hY.int i).add (hY.int j)).add (hY.int k))
  have hle : ∀ ω, |Y i ω| * |Y j ω| * |Y k ω| ≤
      1 + (|Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p) := fun ω ↦ by
    have h := young4 (a := 1) zero_le_one (abs_nonneg (Y i ω)) (abs_nonneg (Y j ω))
      (abs_nonneg (Y k ω)) hp
    rw [one_rpow, one_rpow, mul_one, one_mul] at h
    have h1 : (p - 3) / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have h2 : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have := rpow_nonneg (abs_nonneg (Y i ω)) p; have := rpow_nonneg (abs_nonneg (Y j ω)) p
    have := rpow_nonneg (abs_nonneg (Y k ω)) p
    nlinarith
  have hFi : Integrable (fun ω ↦ |Y i ω| * |Y j ω| * |Y k ω|) P :=
    hD.mono' (((hY.meas i).abs.mul (hY.meas j).abs).mul (hY.meas k).abs).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hFi, (integral_mono hFi hD hle).trans ?_⟩
  have i12 : Integrable (fun ω ↦ |Y i ω| ^ p + |Y j ω| ^ p) P := (hY.int i).add (hY.int j)
  have i123 : Integrable (fun ω ↦ |Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p) P :=
    i12.add (hY.int k)
  rw [integral_add (integrable_const 1) i123, integral_add i12 (hY.int k),
    integral_add (hY.int i) (hY.int j)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hY.bound i, hY.bound j, hY.bound k]

/-- `E|YᵢYⱼY_kY_l| ≤ 1 + 4M` (`p ≥ 4`). -/
lemma MomentBound.mom4 (hY : MomentBound P Y p M) [IsProbabilityMeasure P] (hp : 4 ≤ p)
    (i j k l : ι) : Integrable (fun ω ↦ |Y i ω| * |Y j ω| * |Y k ω| * |Y l ω|) P ∧
      ∫ ω, |Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| ∂P ≤ 1 + 4 * M := by
  have hD : Integrable (fun ω ↦ 1 + (|Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p +
      |Y l ω| ^ p)) P :=
    (integrable_const 1).add ((((hY.int i).add (hY.int j)).add (hY.int k)).add (hY.int l))
  have h4 : ∀ y : ℝ, 0 ≤ y → y ^ 4 ≤ 1 + y ^ p := fun y hy ↦ by
    have : y ^ 4 = y ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [this]
    rcases le_total y 1 with h | h
    · have : y ^ (4 : ℝ) ≤ 1 := rpow_le_one hy h (by norm_num)
      linarith [rpow_nonneg hy p]
    · linarith [rpow_le_rpow_of_exponent_le h hp]
  have hle : ∀ ω, |Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| ≤
      1 + (|Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p + |Y l ω| ^ p) := fun ω ↦ by
    have ha : 0 ≤ |Y i ω| := abs_nonneg _; have hb : 0 ≤ |Y j ω| := abs_nonneg _
    have hc : 0 ≤ |Y k ω| := abs_nonneg _; have he : 0 ≤ |Y l ω| := abs_nonneg _
    have key : |Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| ≤
        (|Y i ω| ^ 4 + |Y j ω| ^ 4 + |Y k ω| ^ 4 + |Y l ω| ^ 4) / 4 := by
      nlinarith [sq_nonneg (|Y i ω| * |Y j ω| - |Y k ω| * |Y l ω|),
        sq_nonneg (|Y i ω| ^ 2 - |Y j ω| ^ 2), sq_nonneg (|Y k ω| ^ 2 - |Y l ω| ^ 2),
        mul_nonneg ha hb, mul_nonneg hc he]
    have := h4 _ ha; have := h4 _ hb; have := h4 _ hc; have := h4 _ he
    have := rpow_nonneg ha p; have := rpow_nonneg hb p
    have := rpow_nonneg hc p; have := rpow_nonneg he p
    linarith
  have hFi : Integrable (fun ω ↦ |Y i ω| * |Y j ω| * |Y k ω| * |Y l ω|) P :=
    hD.mono' ((((hY.meas i).abs.mul (hY.meas j).abs).mul (hY.meas k).abs).mul
      (hY.meas l).abs).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hFi, (integral_mono hFi hD hle).trans ?_⟩
  have i12 : Integrable (fun ω ↦ |Y i ω| ^ p + |Y j ω| ^ p) P := (hY.int i).add (hY.int j)
  have i123 : Integrable (fun ω ↦ |Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p) P :=
    i12.add (hY.int k)
  have i1234 : Integrable (fun ω ↦ |Y i ω| ^ p + |Y j ω| ^ p + |Y k ω| ^ p + |Y l ω| ^ p) P :=
    i123.add (hY.int l)
  rw [integral_add (integrable_const 1) i1234, integral_add i123 (hY.int l),
    integral_add i12 (hY.int k), integral_add (hY.int i) (hY.int j)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith [hY.bound i, hY.bound j, hY.bound k, hY.bound l]

lemma MomentBound.M_nonneg (hY : MomentBound P Y p M) (i : ι) : 0 ≤ M :=
  (integral_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _).trans (hY.bound i)

end KMS
end ExperimentLib
