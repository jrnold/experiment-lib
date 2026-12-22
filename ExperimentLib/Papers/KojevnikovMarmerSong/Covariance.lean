/-
Kojevnikov, Marmer & Song (2021), arXiv:1903.01059v6, Appendix A: covariance inequalities for
ψ-dependent arrays (Theorem A.1, Corollaries A.1–A.2), in the instances their CLT uses.
-/
module

public import ExperimentLib.Papers.KojevnikovMarmerSong.Moments
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Covariance inequalities for ψ-dependent arrays

KMS bound covariances of unbounded functions of a ψ-dependent array by censoring: apply
ψ-dependence to the censored functions and control the tails by moments, then choose the
censoring level `K = θ^{−1/p}`. Their Theorem A.1 and Corollary A.2 state this for general
function classes and products. We prove the four instances their CLT (Lemma A.2) needs, with
explicit constants, under `E|Yᵢ|^p ≤ M`:

* `abs_pcov_far_le`: `|Cov(Yᵢ, g(Y_B))| ≤ (2C|B|(1 + L_g)(1 ∨ θ) + 2M) θ̲^{1 − 1/p}` for
  `|g| ≤ 1`, `g` `ℓ¹`-Lipschitz with constant `L_g` (the `A_{n,3}` term), `p > 1`;
* `abs_pcov_pair_le`: `|Cov(Yᵢ, Yⱼ)| ≤ (4C(1 ∨ θ) + 3M + M(1+M)) θ̲^{1 − 2/p}` (the
  `R_{n,2}` term), `p > 2`;
* `abs_pcov_triple_le`: `|Cov(|Yᵢ|Yⱼ, Y_k)| ≤ (12C(1 ∨ θ) + 4M + 2M(1+M)) θ̲^{1 − 3/p}` (the
  `A_{n,2}` term), `p > 3`;
* `abs_pcov_quad_le`: `|Cov(YᵢYⱼ, Y_kY_l)| ≤ (36C(1 ∨ θ) + 6M + 2M(1+2M)) θ̲^{1 − 4/p}` (the
  `R_{n,1}` term), `p > 4`,

where `θ = θ_s` for index sets at distance at least `s > 0` and `θ̲ = θ ∧ 1`. The shape
`(θ̄ ψ̄ + c μμ) θ̲^{1 − r/p}` is that of KMS Theorem A.1 (with `r` factors of total moment order
`r`). `abs_pcov_le_of_trunc` is the censoring decomposition common to all four.

The explicit constant of `abs_pcov_quad_le` is not that of Corollary A.2, and neither bound implies
the other. `exists_abs_pcov_quad_le` states the same inequality with an unspecified constant that
depends only on `(C, M, p)`; for `i ≠ j` and `k ≠ l` it follows from Corollary A.2 with
`a = b = 2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace ExperimentLib
namespace KMS

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Censoring decomposition of a covariance.** -/
lemma abs_pcov_le_of_trunc [IsProbabilityMeasure P] {F G F' G' : Ω → ℝ}
    (hF : Integrable F P) (hG : Integrable G P) (hF' : Integrable F' P) (hG' : Integrable G' P)
    (h1 : Integrable (fun ω ↦ (F ω - F' ω) * G ω) P)
    (h2 : Integrable (fun ω ↦ F' ω * (G ω - G' ω)) P)
    (h3 : Integrable (fun ω ↦ F' ω * G' ω) P) :
    |pcov P F G| ≤ |pcov P F' G'| + ∫ ω, |F ω - F' ω| * |G ω| ∂P +
      (∫ ω, |F ω - F' ω| ∂P) * ∫ ω, |G ω| ∂P + ∫ ω, |F' ω| * |G ω - G' ω| ∂P +
      (∫ ω, |F' ω| ∂P) * ∫ ω, |G ω - G' ω| ∂P := by
  have h12 : Integrable (fun ω ↦ (F ω - F' ω) * G ω + F' ω * (G ω - G' ω)) P := h1.add h2
  have hFG : ∫ ω, F ω * G ω ∂P = ∫ ω, (F ω - F' ω) * G ω ∂P +
      ∫ ω, F' ω * (G ω - G' ω) ∂P + ∫ ω, F' ω * G' ω ∂P := by
    rw [← integral_add h1 h2, ← integral_add h12 h3]; congr 1; ext ω; ring
  have hFF : Integrable (fun ω ↦ F ω - F' ω) P := hF.sub hF'
  have hGG : Integrable (fun ω ↦ G ω - G' ω) P := hG.sub hG'
  have hEF : ∫ ω, F ω ∂P = ∫ ω, (F ω - F' ω) ∂P + ∫ ω, F' ω ∂P := by
    rw [← integral_add hFF hF']; congr 1; ext ω; ring
  have hEG : ∫ ω, G ω ∂P = ∫ ω, (G ω - G' ω) ∂P + ∫ ω, G' ω ∂P := by
    rw [← integral_add hGG hG']; congr 1; ext ω; ring
  have b1 : |∫ ω, (F ω - F' ω) * G ω ∂P| ≤ ∫ ω, |F ω - F' ω| * |G ω| ∂P :=
    abs_integral_le_integral_abs.trans_eq (by congr 1; ext ω; rw [abs_mul])
  have b2 : |∫ ω, F' ω * (G ω - G' ω) ∂P| ≤ ∫ ω, |F' ω| * |G ω - G' ω| ∂P :=
    abs_integral_le_integral_abs.trans_eq (by congr 1; ext ω; rw [abs_mul])
  have b3 : |(∫ ω, (F ω - F' ω) ∂P) * ∫ ω, G ω ∂P| ≤
      (∫ ω, |F ω - F' ω| ∂P) * ∫ ω, |G ω| ∂P := by
    rw [abs_mul]
    exact mul_le_mul abs_integral_le_integral_abs abs_integral_le_integral_abs (abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have b4 : |(∫ ω, F' ω ∂P) * ∫ ω, (G ω - G' ω) ∂P| ≤
      (∫ ω, |F' ω| ∂P) * ∫ ω, |G ω - G' ω| ∂P := by
    rw [abs_mul]
    exact mul_le_mul abs_integral_le_integral_abs abs_integral_le_integral_abs (abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have key : pcov P F G = ∫ ω, (F ω - F' ω) * G ω ∂P + ∫ ω, F' ω * (G ω - G' ω) ∂P -
      (∫ ω, (F ω - F' ω) ∂P) * ∫ ω, G ω ∂P - (∫ ω, F' ω ∂P) * ∫ ω, (G ω - G' ω) ∂P +
      pcov P F' G' := by
    unfold pcov
    linear_combination hFG - (∫ ω, G ω ∂P) * hEF - (∫ ω, F' ω ∂P) * hEG
  rw [key]
  have := abs_add_le (∫ ω, (F ω - F' ω) * G ω ∂P + ∫ ω, F' ω * (G ω - G' ω) ∂P -
      (∫ ω, (F ω - F' ω) ∂P) * ∫ ω, G ω ∂P - (∫ ω, F' ω ∂P) * ∫ ω, (G ω - G' ω) ∂P)
      (pcov P F' G')
  have := abs_sub (∫ ω, (F ω - F' ω) * G ω ∂P + ∫ ω, F' ω * (G ω - G' ω) ∂P -
      (∫ ω, (F ω - F' ω) ∂P) * ∫ ω, G ω ∂P) ((∫ ω, F' ω ∂P) * ∫ ω, (G ω - G' ω) ∂P)
  have := abs_sub (∫ ω, (F ω - F' ω) * G ω ∂P + ∫ ω, F' ω * (G ω - G' ω) ∂P)
      ((∫ ω, (F ω - F' ω) ∂P) * ∫ ω, G ω ∂P)
  have := abs_add_le (∫ ω, (F ω - F' ω) * G ω ∂P) (∫ ω, F' ω * (G ω - G' ω) ∂P)
  linarith

omit [MeasurableSpace Ω] in
lemma abs_mul_sub_censor_mul_le {K : ℝ} (hK : 0 ≤ K) (a b : ℝ) :
    |a * b - censor K a * censor K b| ≤ |a - censor K a| * |b| + |a| * |b - censor K b| := by
  have e : a * b - censor K a * censor K b = (a - censor K a) * b + censor K a * (b - censor K b) :=
    by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_censor_le_abs hK a) (abs_nonneg _))

omit [MeasurableSpace Ω] in
lemma abs_absmul_sub_censor_le {K : ℝ} (hK : 0 ≤ K) (a b : ℝ) :
    |(|a| * b - |censor K a| * censor K b)| ≤ |a - censor K a| * |b| + |a| * |b - censor K b| := by
  have e : |a| * b - |censor K a| * censor K b =
      (|a| - |censor K a|) * b + |censor K a| * (b - censor K b) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub a (censor K a))
    (abs_nonneg _)) (mul_le_mul_of_nonneg_right (abs_censor_le_abs hK a) (abs_nonneg _))

lemma lipOn_censor_single (K : ℝ) (i : ι) :
    LipOn {i} 1 (fun x : ι → ℝ ↦ censor K (x i)) := fun x y ↦ by
  simpa [Finset.sum_singleton] using abs_censor_sub_censor_le K (x i) (y i)

lemma lipOn_censor_mul [DecidableEq ι] {K : ℝ} (hK : 0 ≤ K) (i j : ι) :
    LipOn {i, j} (2 * K) (fun x : ι → ℝ ↦ censor K (x i) * censor K (x j)) := fun x y ↦ by
  have hi : |x i - y i| ≤ ∑ a ∈ ({i, j} : Finset ι), |x a - y a| :=
    Finset.single_le_sum (f := fun a ↦ |x a - y a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_insert_self i {j})
  have hj : |x j - y j| ≤ ∑ a ∈ ({i, j} : Finset ι), |x a - y a| :=
    Finset.single_le_sum (f := fun a ↦ |x a - y a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  have e : censor K (x i) * censor K (x j) - censor K (y i) * censor K (y j) =
      censor K (x i) * (censor K (x j) - censor K (y j)) +
        (censor K (x i) - censor K (y i)) * censor K (y j) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_censor_le hK (x i); have h2 := abs_censor_le hK (y j)
  have h3 := abs_censor_sub_censor_le K (x j) (y j)
  have h4 := abs_censor_sub_censor_le K (x i) (y i)
  calc |censor K (x i)| * |censor K (x j) - censor K (y j)| +
        |censor K (x i) - censor K (y i)| * |censor K (y j)|
      ≤ K * |x j - y j| + |x i - y i| * K := by gcongr
    _ ≤ 2 * K * ∑ a ∈ ({i, j} : Finset ι), |x a - y a| := by nlinarith

lemma lipOn_abs_censor_mul [DecidableEq ι] {K : ℝ} (hK : 0 ≤ K) (i j : ι) :
    LipOn {i, j} (2 * K) (fun x : ι → ℝ ↦ |censor K (x i)| * censor K (x j)) := fun x y ↦ by
  have hi : |x i - y i| ≤ ∑ a ∈ ({i, j} : Finset ι), |x a - y a| :=
    Finset.single_le_sum (f := fun a ↦ |x a - y a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_insert_self i {j})
  have hj : |x j - y j| ≤ ∑ a ∈ ({i, j} : Finset ι), |x a - y a| :=
    Finset.single_le_sum (f := fun a ↦ |x a - y a|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  have e : |censor K (x i)| * censor K (x j) - |censor K (y i)| * censor K (y j) =
      |censor K (x i)| * (censor K (x j) - censor K (y j)) +
        (|censor K (x i)| - |censor K (y i)|) * censor K (y j) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_abs]
  have h1 := abs_censor_le hK (x i); have h2 := abs_censor_le hK (y j)
  have h3 := abs_censor_sub_censor_le K (x j) (y j)
  have h4 := (abs_abs_sub_abs_le_abs_sub (censor K (x i)) (censor K (y i))).trans
    (abs_censor_sub_censor_le K (x i) (y i))
  calc |censor K (x i)| * |censor K (x j) - censor K (y j)| +
        |(|censor K (x i)| - |censor K (y i)|)| * |censor K (y j)|
      ≤ K * |x j - y j| + |x i - y i| * K := by gcongr
    _ ≤ 2 * K * ∑ a ∈ ({i, j} : Finset ι), |x a - y a| := by nlinarith

lemma integrable_of_abs_le_const [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    {c : ℝ} (h : ∀ ω, |F ω| ≤ c) : Integrable F P :=
  Integrable.of_bound hF.aestronglyMeasurable c (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact h ω)

lemma integral_le_const_of_abs_le [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    {c : ℝ} (h : ∀ ω, |F ω| ≤ c) : ∫ ω, |F ω| ∂P ≤ c := by
  calc ∫ ω, |F ω| ∂P ≤ ∫ _ω, c ∂P :=
        integral_mono (integrable_of_abs_le_const hF h).abs (integrable_const c) h
    _ = c := by simp [probReal_univ]

variable [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {d : ι → ι → ℕ} {θ : ℕ → ℝ} {C p M : ℝ}

lemma rpow_le_rpow_of_one_le {K a b : ℝ} (hK : 1 ≤ K) (hab : a ≤ b) : K ^ a ≤ K ^ b :=
  rpow_le_rpow_of_exponent_le hK hab

/-- **Covariance with a bounded Lipschitz function of far coordinates** (the `A_{n,3}` term of
KMS Lemma A.2; Theorem A.1 with `q = ∞`). -/
theorem abs_pcov_far_le [Fintype ι] (hY : MomentBound P Y p M) (hp : 1 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) {s : ℕ} (hs : 0 < s) (hθ : 0 ≤ θ s) (i : ι)
    (B : Finset ι) (hB : ∀ j ∈ B, s ≤ d i j) (g : (ι → ℝ) → ℝ) {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hg1 : ∀ x, |g x| ≤ 1) (hgL : LipOn B Lg g) :
    |pcov P (Y i) (fun ω ↦ g (fun t ↦ Y t ω))| ≤
      (2 * C * B.card * (1 + Lg) * max 1 (θ s) + 2 * M) * (min (θ s) 1) ^ (1 - 1 / p) := by
  have hM := hY.M_nonneg i
  have hGm : Measurable (fun ω ↦ g (fun t ↦ Y t ω)) :=
    hgL.continuous.measurable.comp (measurable_pi_iff.mpr fun t ↦ hY.meas t)
  set G : Ω → ℝ := fun ω ↦ g (fun t ↦ Y t ω) with hG_def
  have hG1 : ∀ ω, |G ω| ≤ 1 := fun ω ↦ hg1 _
  have hGi : Integrable G P := integrable_of_abs_le_const hGm hG1
  refine le_of_forall_trunc (r := 1) zero_le_one hp hθ fun K hK ↦ ?_
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [rpow_one]
  set F' : Ω → ℝ := fun ω ↦ censor K (Y i ω)
  have hF'm : Measurable F' := hY.measurable_censor K i
  have hF'b : ∀ ω, |F' ω| ≤ K := fun ω ↦ abs_censor_le hK0.le _
  have hψ' := hψ {i} B s hs (by simpa using hB) (fun x ↦ censor K (x i)) g K 1 1 Lg
    (fun x ↦ abs_censor_le hK0.le _) (lipOn_censor_single K i) hg1 hgL
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hψ'
  have ⟨hT1, hT1b⟩ := hY.tail1 hp.le hK0 i
  have h1 : Integrable (fun ω ↦ (Y i ω - F' ω) * G ω) P :=
    hT1.mono' ((hY.measurable_tail K i).mul hGm).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hG1 ω))
  have h2 : Integrable (fun ω ↦ F' ω * (G ω - G ω)) P := by
    simp only [sub_self, mul_zero]; exact integrable_zero _ _ _
  have h3 : Integrable (fun ω ↦ F' ω * G ω) P :=
    integrable_of_abs_le_const (hF'm.mul hGm) (c := K) fun ω ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hG1 ω) |>.trans (hF'b ω)
  have hdec := abs_pcov_le_of_trunc (hY.integrable hp.le i) hGi
    (integrable_of_abs_le_const hF'm hF'b) hGi h1 h2 h3
  simp only [sub_self, abs_zero, mul_zero, integral_zero, add_zero] at hdec
  have e1 : ∫ ω, |Y i ω - F' ω| * |G ω| ∂P ≤ K ^ (1 - p) * M := by
    refine le_trans (integral_mono (h1.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul]))
      hT1 fun ω ↦ ?_) hT1b
    exact mul_le_of_le_one_right (abs_nonneg _) (hG1 ω)
  have e2 : (∫ ω, |Y i ω - F' ω| ∂P) * ∫ ω, |G ω| ∂P ≤ K ^ (1 - p) * M := by
    have hGint : ∫ ω, |G ω| ∂P ≤ 1 := integral_le_const_of_abs_le hGm hG1
    have hT0 : 0 ≤ ∫ ω, |Y i ω - F' ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    calc (∫ ω, |Y i ω - F' ω| ∂P) * ∫ ω, |G ω| ∂P ≤ (∫ ω, |Y i ω - F' ω| ∂P) * 1 :=
          mul_le_mul_of_nonneg_left hGint hT0
      _ ≤ K ^ (1 - p) * M := by rw [mul_one]; exact hT1b
  have hθK : C * B.card * (K + 1) * (1 + Lg) * θ s ≤ 2 * C * B.card * (1 + Lg) * K * θ s := by
    have : 0 ≤ C * B.card * (1 + Lg) * θ s := by positivity
    nlinarith
  linarith

lemma mul_rpow_eq {K : ℝ} (hK : 0 < K) (a : ℝ) : K * K ^ a = K ^ (a + 1) := by
  rw [rpow_add_one hK.ne', mul_comm]

/-- **Pair covariance** (the `R_{n,2}` term of KMS Lemma A.2; Theorem A.1 with `p = q`). -/
theorem abs_pcov_pair_le [DecidableEq ι] (hY : MomentBound P Y p M) (hp : 2 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) {s : ℕ} (hs : 0 < s) (hθ : 0 ≤ θ s)
    {i j : ι} (hij : s ≤ d i j) :
    |pcov P (Y i) (Y j)| ≤
      (4 * C * max 1 (θ s) + (3 * M + M * (1 + M))) * (min (θ s) 1) ^ (1 - 2 / p) := by
  have hM := hY.M_nonneg i
  refine le_of_forall_trunc (r := 2) zero_le_two hp hθ fun K hK ↦ ?_
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [rpow_two]
  set F' : Ω → ℝ := fun ω ↦ censor K (Y i ω)
  set G' : Ω → ℝ := fun ω ↦ censor K (Y j ω)
  have hF'm : Measurable F' := hY.measurable_censor K i
  have hG'm : Measurable G' := hY.measurable_censor K j
  have hF'b : ∀ ω, |F' ω| ≤ K := fun ω ↦ abs_censor_le hK0.le _
  have hG'b : ∀ ω, |G' ω| ≤ K := fun ω ↦ abs_censor_le hK0.le _
  have hψ' := hψ {i} {j} s hs (by simpa using hij) (fun x ↦ censor K (x i))
    (fun x ↦ censor K (x j)) K 1 K 1 (fun x ↦ abs_censor_le hK0.le _)
    (lipOn_censor_single K i) (fun x ↦ abs_censor_le hK0.le _) (lipOn_censor_single K j)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hψ'
  have ⟨hTi, hTib⟩ := hY.tail1 (by linarith) hK0 i
  have ⟨hTj, hTjb⟩ := hY.tail1 (by linarith) hK0 j
  have ⟨hT2i, hT2ib⟩ := hY.tail2 hp.le hK0 i j
  have ⟨hT2j, hT2jb⟩ := hY.tail2 hp.le hK0 j i
  have ⟨hYj1, hYj1b⟩ := hY.mom1 (by linarith) j
  have h1 : Integrable (fun ω ↦ (Y i ω - F' ω) * Y j ω) P :=
    hT2i.mono' ((hY.measurable_tail K i).mul (hY.meas j)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_mul]; rfl)
  have h2 : Integrable (fun ω ↦ F' ω * (Y j ω - G' ω)) P :=
    hT2j.mono' (hF'm.mul (hY.measurable_tail K j)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (abs_censor_le_abs hK0.le _) (abs_nonneg _))
  have h3 : Integrable (fun ω ↦ F' ω * G' ω) P :=
    integrable_of_abs_le_const (hF'm.mul hG'm) (c := K * K) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hF'b ω) (hG'b ω) (abs_nonneg _) hK0.le
  have hdec := abs_pcov_le_of_trunc (hY.integrable (by linarith) i)
    (hY.integrable (by linarith) j) (integrable_of_abs_le_const hF'm hF'b)
    (integrable_of_abs_le_const hG'm hG'b) h1 h2 h3
  have e1 : ∫ ω, |Y i ω - F' ω| * |Y j ω| ∂P ≤ K ^ (2 - p) * M := hT2ib
  have e2 : (∫ ω, |Y i ω - F' ω| ∂P) * ∫ ω, |Y j ω| ∂P ≤ K ^ (1 - p) * M * (1 + M) :=
    mul_le_mul hTib hYj1b (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have e3 : ∫ ω, |F' ω| * |Y j ω - G' ω| ∂P ≤ K ^ (2 - p) * M := by
    refine le_trans (integral_mono (h2.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul]))
      hT2j fun ω ↦ ?_) hT2jb
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_censor_le_abs hK0.le _) (abs_nonneg _)
  have e4 : (∫ ω, |F' ω| ∂P) * ∫ ω, |Y j ω - G' ω| ∂P ≤ K * (K ^ (1 - p) * M) :=
    mul_le_mul (integral_le_const_of_abs_le hF'm hF'b) hTjb
      (integral_nonneg fun _ ↦ abs_nonneg _) hK0.le
  have r1 : K ^ (1 - p) ≤ K ^ (2 - p) := rpow_le_rpow_of_one_le hK (by linarith)
  have r2 : K * K ^ (1 - p) = K ^ (2 - p) := by
    rw [mul_rpow_eq hK0]; congr 1; ring
  have hθK : C * (K + 1) * (K + 1) * θ s ≤ 4 * C * K ^ 2 * θ s := by
    have h0 : 0 ≤ C * θ s := mul_nonneg hC hθ
    have hq : (K + 1) * (K + 1) ≤ 4 * K ^ 2 := by nlinarith
    calc C * (K + 1) * (K + 1) * θ s = (C * θ s) * ((K + 1) * (K + 1)) := by ring
      _ ≤ (C * θ s) * (4 * K ^ 2) := mul_le_mul_of_nonneg_left hq h0
      _ = 4 * C * K ^ 2 * θ s := by ring
  have : K ^ (1 - p) * M * (1 + M) ≤ K ^ (2 - p) * (M * (1 + M)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right r1 (by positivity)
  nlinarith

/-- **Triple product covariance** `Cov(|Yᵢ|Yⱼ, Y_k)` (the `A_{n,2}` term of KMS Lemma A.2;
the shape of Corollary A.2 with `a = 2`, `b = 1`, for `|Yᵢ|Yⱼ` instead of a product of the `Y`s).
-/
theorem abs_pcov_triple_le [DecidableEq ι] (hY : MomentBound P Y p M) (hp : 3 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) {s : ℕ} (hs : 0 < s) (hθ : 0 ≤ θ s)
    {i j k : ι} (hik : s ≤ d i k) (hjk : s ≤ d j k) :
    |pcov P (fun ω ↦ |Y i ω| * Y j ω) (Y k)| ≤
      (12 * C * max 1 (θ s) + (4 * M + 2 * M * (1 + M))) * (min (θ s) 1) ^ (1 - 3 / p) := by
  have hM := hY.M_nonneg i
  refine le_of_forall_trunc (r := 3) (by norm_num) hp hθ fun K hK ↦ ?_
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hK3 : K ^ (3 : ℝ) = K ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hK3]
  set F : Ω → ℝ := fun ω ↦ |Y i ω| * Y j ω
  set F' : Ω → ℝ := fun ω ↦ |censor K (Y i ω)| * censor K (Y j ω)
  set G' : Ω → ℝ := fun ω ↦ censor K (Y k ω)
  have hFm : Measurable F := (hY.meas i).abs.mul (hY.meas j)
  have hF'm : Measurable F' := (hY.measurable_censor K i).abs.mul (hY.measurable_censor K j)
  have hG'm : Measurable G' := hY.measurable_censor K k
  have hF'b : ∀ ω, |F' ω| ≤ K * K := fun ω ↦ by
    simp only [F', abs_mul, abs_abs]
    exact mul_le_mul (abs_censor_le hK0.le _) (abs_censor_le hK0.le _) (abs_nonneg _) hK0.le
  have hG'b : ∀ ω, |G' ω| ≤ K := fun ω ↦ abs_censor_le hK0.le _
  have hψ' := hψ {i, j} {k} s hs (by
      intro a ha b hb
      rw [Finset.mem_singleton] at hb; subst hb
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]; exact hik
      · rw [Finset.mem_singleton.mp h]; exact hjk)
    (fun x ↦ |censor K (x i)| * censor K (x j)) (fun x ↦ censor K (x k)) (K * K) (2 * K) K 1
    (fun x ↦ by
      rw [abs_mul, abs_abs]
      exact mul_le_mul (abs_censor_le hK0.le _) (abs_censor_le hK0.le _) (abs_nonneg _) hK0.le)
    (lipOn_abs_censor_mul hK0.le i j) (fun x ↦ abs_censor_le hK0.le _)
    (lipOn_censor_single K k)
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hψ'
  have hcard : (({i, j} : Finset ι).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have hψ'' : |pcov P F' G'| ≤ 12 * C * K ^ 3 * θ s := by
    refine hψ'.trans ?_
    have h0 : 0 ≤ C * θ s := mul_nonneg hC hθ
    have hA : 0 ≤ (({i, j} : Finset ι).card : ℝ) := Nat.cast_nonneg _
    have hb1 : K * K + 2 * K ≤ 3 * K ^ 2 := by nlinarith
    have hb2 : K + 1 ≤ 2 * K := by linarith
    calc C * (({i, j} : Finset ι).card : ℝ) * (K * K + 2 * K) * (K + 1) * θ s
        = (C * θ s) * ((({i, j} : Finset ι).card : ℝ) * ((K * K + 2 * K) * (K + 1))) := by ring
      _ ≤ (C * θ s) * (2 * ((3 * K ^ 2) * (2 * K))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hcard (mul_le_mul hb1 hb2 (by positivity)
            (by positivity)) (by positivity) zero_le_two) h0
      _ = 12 * C * K ^ 3 * θ s := by ring
  have ⟨hT1k, hT1kb⟩ := hY.tail1 (by linarith) hK0 k
  have ⟨hT2i, hT2ib⟩ := hY.tail2 (by linarith) hK0 i j
  have ⟨hT2j, hT2jb⟩ := hY.tail2 (by linarith) hK0 j i
  have ⟨hT3i, hT3ib⟩ := hY.tail3 hp.le hK0 i j k
  have ⟨hT3j, hT3jb⟩ := hY.tail3 hp.le hK0 j i k
  have ⟨hYk1, hYk1b⟩ := hY.mom1 (by linarith) k
  have ⟨hm2, _⟩ := hY.mom2 (by linarith) i j
  have hFF : ∀ ω, |F ω - F' ω| ≤ |tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω| := by
    intro ω; have := abs_absmul_sub_censor_le hK0.le (Y i ω) (Y j ω)
    simp only [F, F', tail]; linarith [mul_comm (|Y i ω|) (|Y j ω - censor K (Y j ω)|)]
  have hFFi : Integrable (fun ω ↦ |F ω - F' ω|) P :=
    (hT2i.add hT2j).mono' (hFm.sub hF'm).abs.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hFF ω)
  have h1 : Integrable (fun ω ↦ (F ω - F' ω) * Y k ω) P :=
    (hT3i.add hT3j).mono' ((hFm.sub hF'm).mul (hY.meas k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |F ω - F' ω| * |Y k ω| ≤
              (|tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω|) * |Y k ω| :=
            mul_le_mul_of_nonneg_right (hFF ω) (abs_nonneg _)
          _ = _ := by simp only [Pi.add_apply]; ring)
  have h2 : Integrable (fun ω ↦ F' ω * (Y k ω - G' ω)) P :=
    (hT1k.const_mul (K * K)).mono' (hF'm.mul (hY.measurable_tail K k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hF'b ω) (abs_nonneg _))
  have h3 : Integrable (fun ω ↦ F' ω * G' ω) P :=
    integrable_of_abs_le_const (hF'm.mul hG'm) (c := K * K * K) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hF'b ω) (hG'b ω) (abs_nonneg _) (by positivity)
  have hFi : Integrable F P :=
    hm2.mono' hFm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul, abs_abs]; rfl)
  have hdec := abs_pcov_le_of_trunc hFi (hY.integrable (by linarith) k)
    (integrable_of_abs_le_const hF'm hF'b) (integrable_of_abs_le_const hG'm hG'b) h1 h2 h3
  have e1 : ∫ ω, |F ω - F' ω| * |Y k ω| ∂P ≤ 2 * (K ^ (3 - p) * M) := by
    calc ∫ ω, |F ω - F' ω| * |Y k ω| ∂P ≤
          ∫ ω, (|tail K Y i ω| * |Y j ω| * |Y k ω| + |tail K Y j ω| * |Y i ω| * |Y k ω|) ∂P :=
          integral_mono (h1.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul])) (hT3i.add hT3j)
            fun ω ↦ by
              calc |F ω - F' ω| * |Y k ω| ≤
                    (|tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω|) * |Y k ω| :=
                  mul_le_mul_of_nonneg_right (hFF ω) (abs_nonneg _)
                _ = _ := by ring
      _ ≤ 2 * (K ^ (3 - p) * M) := by rw [integral_add hT3i hT3j]; linarith
  have e2 : (∫ ω, |F ω - F' ω| ∂P) * ∫ ω, |Y k ω| ∂P ≤ 2 * (K ^ (2 - p) * M) * (1 + M) := by
    refine mul_le_mul ?_ hYk1b (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
    calc ∫ ω, |F ω - F' ω| ∂P ≤
          ∫ ω, (|tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω|) ∂P :=
          integral_mono hFFi (hT2i.add hT2j) hFF
      _ ≤ 2 * (K ^ (2 - p) * M) := by rw [integral_add hT2i hT2j]; linarith
  have e3 : ∫ ω, |F' ω| * |Y k ω - G' ω| ∂P ≤ K * K * (K ^ (1 - p) * M) := by
    calc ∫ ω, |F' ω| * |Y k ω - G' ω| ∂P ≤ ∫ ω, K * K * |tail K Y k ω| ∂P :=
          integral_mono (h2.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul]))
            (hT1k.const_mul _) fun ω ↦ mul_le_mul_of_nonneg_right (hF'b ω) (abs_nonneg _)
      _ ≤ K * K * (K ^ (1 - p) * M) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hT1kb (by positivity)
  have e4 : (∫ ω, |F' ω| ∂P) * ∫ ω, |Y k ω - G' ω| ∂P ≤ K * K * (K ^ (1 - p) * M) :=
    mul_le_mul (integral_le_const_of_abs_le hF'm hF'b) hT1kb
      (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have r1 : K ^ (2 - p) ≤ K ^ (3 - p) := rpow_le_rpow_of_one_le hK (by linarith)
  have r2 : K * K * K ^ (1 - p) = K ^ (3 - p) := by
    rw [mul_assoc, mul_rpow_eq hK0, mul_rpow_eq hK0]; congr 1; ring
  have : 2 * (K ^ (2 - p) * M) * (1 + M) ≤ K ^ (3 - p) * (2 * M * (1 + M)) := by
    have : 0 ≤ 2 * M * (1 + M) := by positivity
    nlinarith
  have e3' : K * K * (K ^ (1 - p) * M) = K ^ (3 - p) * M := by rw [← mul_assoc, r2]
  nlinarith

/-- **Quadruple product covariance** `Cov(YᵢYⱼ, Y_kY_l)` (the `R_{n,1}` term of KMS Lemma A.2;
the case `a = b = 2` of Corollary A.2, with a different explicit constant). -/
theorem abs_pcov_quad_le [DecidableEq ι] (hY : MomentBound P Y p M) (hp : 4 < p)
    (hψ : IsPsiDependent P Y d θ C) (hC : 0 ≤ C) {s : ℕ} (hs : 0 < s) (hθ : 0 ≤ θ s)
    {i j k l : ι} (hik : s ≤ d i k) (hjk : s ≤ d j k) (hil : s ≤ d i l) (hjl : s ≤ d j l) :
    |pcov P (fun ω ↦ Y i ω * Y j ω) (fun ω ↦ Y k ω * Y l ω)| ≤
      (36 * C * max 1 (θ s) + (6 * M + 2 * M * (1 + 2 * M))) * (min (θ s) 1) ^ (1 - 4 / p) := by
  have hM := hY.M_nonneg i
  refine le_of_forall_trunc (r := 4) (by norm_num) hp hθ fun K hK ↦ ?_
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hK4 : K ^ (4 : ℝ) = K ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hK4]
  set F : Ω → ℝ := fun ω ↦ Y i ω * Y j ω
  set G : Ω → ℝ := fun ω ↦ Y k ω * Y l ω
  set F' : Ω → ℝ := fun ω ↦ censor K (Y i ω) * censor K (Y j ω)
  set G' : Ω → ℝ := fun ω ↦ censor K (Y k ω) * censor K (Y l ω)
  have hFm : Measurable F := (hY.meas i).mul (hY.meas j)
  have hGm : Measurable G := (hY.meas k).mul (hY.meas l)
  have hF'm : Measurable F' := (hY.measurable_censor K i).mul (hY.measurable_censor K j)
  have hG'm : Measurable G' := (hY.measurable_censor K k).mul (hY.measurable_censor K l)
  have hKK : ∀ a b : ℝ, |censor K a * censor K b| ≤ K * K := fun a b ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_censor_le hK0.le _) (abs_censor_le hK0.le _) (abs_nonneg _) hK0.le
  have hF'b : ∀ ω, |F' ω| ≤ K * K := fun ω ↦ hKK _ _
  have hG'b : ∀ ω, |G' ω| ≤ K * K := fun ω ↦ hKK _ _
  have hψ' := hψ {i, j} {k, l} s hs (by
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp hb with h' | h'
      · rw [h, h']; exact hik
      · rw [h, Finset.mem_singleton.mp h']; exact hil
      · rw [Finset.mem_singleton.mp h, h']; exact hjk
      · rw [Finset.mem_singleton.mp h, Finset.mem_singleton.mp h']; exact hjl)
    (fun x ↦ censor K (x i) * censor K (x j)) (fun x ↦ censor K (x k) * censor K (x l))
    (K * K) (2 * K) (K * K) (2 * K) (fun x ↦ hKK _ _) (lipOn_censor_mul hK0.le i j)
    (fun x ↦ hKK _ _) (lipOn_censor_mul hK0.le k l)
  have hcard1 : (({i, j} : Finset ι).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hcard2 : (({k, l} : Finset ι).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  have hψ'' : |pcov P F' G'| ≤ 36 * C * K ^ 4 * θ s := by
    refine hψ'.trans ?_
    have h0 : 0 ≤ C * θ s := mul_nonneg hC hθ
    have hb1 : K * K + 2 * K ≤ 3 * K ^ 2 := by nlinarith
    calc C * (({i, j} : Finset ι).card : ℝ) * (({k, l} : Finset ι).card : ℝ) *
          (K * K + 2 * K) * (K * K + 2 * K) * θ s
        = (C * θ s) * ((({i, j} : Finset ι).card : ℝ) * (({k, l} : Finset ι).card : ℝ) *
          ((K * K + 2 * K) * (K * K + 2 * K))) := by ring
      _ ≤ (C * θ s) * (2 * 2 * ((3 * K ^ 2) * (3 * K ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hcard1 hcard2
            (by positivity) zero_le_two) (mul_le_mul hb1 hb1 (by positivity) (by positivity))
            (by positivity) (by positivity)) h0
      _ = 36 * C * K ^ 4 * θ s := by ring
  have ⟨hT2i, hT2ib⟩ := hY.tail2 (by linarith) hK0 i j
  have ⟨hT2j, hT2jb⟩ := hY.tail2 (by linarith) hK0 j i
  have ⟨hT2k, hT2kb⟩ := hY.tail2 (by linarith) hK0 k l
  have ⟨hT2l, hT2lb⟩ := hY.tail2 (by linarith) hK0 l k
  have ⟨hT4i, hT4ib⟩ := hY.tail4 hp.le hK0 i j k l
  have ⟨hT4j, hT4jb⟩ := hY.tail4 hp.le hK0 j i k l
  have ⟨hmF, _⟩ := hY.mom2 (by linarith) i j
  have ⟨hmG, hmGb⟩ := hY.mom2 (by linarith) k l
  have hFF : ∀ ω, |F ω - F' ω| ≤ |tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω| := by
    intro ω; have := abs_mul_sub_censor_mul_le hK0.le (Y i ω) (Y j ω)
    simp only [F, F', tail]; linarith [mul_comm (|Y i ω|) (|Y j ω - censor K (Y j ω)|)]
  have hGG : ∀ ω, |G ω - G' ω| ≤ |tail K Y k ω| * |Y l ω| + |tail K Y l ω| * |Y k ω| := by
    intro ω; have := abs_mul_sub_censor_mul_le hK0.le (Y k ω) (Y l ω)
    simp only [G, G', tail]; linarith [mul_comm (|Y k ω|) (|Y l ω - censor K (Y l ω)|)]
  have hFFi : Integrable (fun ω ↦ |F ω - F' ω|) P :=
    (hT2i.add hT2j).mono' (hFm.sub hF'm).abs.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hFF ω)
  have hGGi : Integrable (fun ω ↦ |G ω - G' ω|) P :=
    (hT2k.add hT2l).mono' (hGm.sub hG'm).abs.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hGG ω)
  have hpt1 : ∀ ω, |F ω - F' ω| * |G ω| ≤
      |tail K Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| +
        |tail K Y j ω| * |Y i ω| * |Y k ω| * |Y l ω| := fun ω ↦ by
    calc |F ω - F' ω| * |G ω| ≤
          (|tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω|) * (|Y k ω| * |Y l ω|) := by
          rw [show |G ω| = |Y k ω| * |Y l ω| from abs_mul _ _]
          exact mul_le_mul_of_nonneg_right (hFF ω) (by positivity)
      _ = _ := by ring
  have h1 : Integrable (fun ω ↦ (F ω - F' ω) * G ω) P :=
    (hT4i.add hT4j).mono' ((hFm.sub hF'm).mul hGm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_mul]; exact hpt1 ω)
  have h2 : Integrable (fun ω ↦ F' ω * (G ω - G' ω)) P :=
    (hGGi.const_mul (K * K)).mono' (hF'm.mul (hGm.sub hG'm)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hF'b ω) (abs_nonneg _))
  have h3 : Integrable (fun ω ↦ F' ω * G' ω) P :=
    integrable_of_abs_le_const (hF'm.mul hG'm) (c := K * K * (K * K)) fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hF'b ω) (hG'b ω) (abs_nonneg _) (by positivity)
  have hFi : Integrable F P :=
    hmF.mono' hFm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      simp only [F, Real.norm_eq_abs, abs_mul]; rfl)
  have hGi : Integrable G P :=
    hmG.mono' hGm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      simp only [G, Real.norm_eq_abs, abs_mul]; rfl)
  have hdec := abs_pcov_le_of_trunc hFi hGi (integrable_of_abs_le_const hF'm hF'b)
    (integrable_of_abs_le_const hG'm hG'b) h1 h2 h3
  have e1 : ∫ ω, |F ω - F' ω| * |G ω| ∂P ≤ 2 * (K ^ (4 - p) * M) := by
    calc ∫ ω, |F ω - F' ω| * |G ω| ∂P ≤
          ∫ ω, (|tail K Y i ω| * |Y j ω| * |Y k ω| * |Y l ω| +
            |tail K Y j ω| * |Y i ω| * |Y k ω| * |Y l ω|) ∂P :=
          integral_mono (h1.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul])) (hT4i.add hT4j)
            hpt1
      _ ≤ 2 * (K ^ (4 - p) * M) := by rw [integral_add hT4i hT4j]; linarith
  have hGabs : ∫ ω, |G ω| ∂P ≤ 1 + 2 * M := by
    refine le_trans (le_of_eq ?_) hmGb
    congr 1; ext ω; simp [G, abs_mul]
  have e2 : (∫ ω, |F ω - F' ω| ∂P) * ∫ ω, |G ω| ∂P ≤ 2 * (K ^ (2 - p) * M) * (1 + 2 * M) := by
    refine mul_le_mul ?_ hGabs (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
    calc ∫ ω, |F ω - F' ω| ∂P ≤
          ∫ ω, (|tail K Y i ω| * |Y j ω| + |tail K Y j ω| * |Y i ω|) ∂P :=
          integral_mono hFFi (hT2i.add hT2j) hFF
      _ ≤ 2 * (K ^ (2 - p) * M) := by rw [integral_add hT2i hT2j]; linarith
  have hGGint : ∫ ω, |G ω - G' ω| ∂P ≤ 2 * (K ^ (2 - p) * M) := by
    calc ∫ ω, |G ω - G' ω| ∂P ≤
          ∫ ω, (|tail K Y k ω| * |Y l ω| + |tail K Y l ω| * |Y k ω|) ∂P :=
          integral_mono hGGi (hT2k.add hT2l) hGG
      _ ≤ 2 * (K ^ (2 - p) * M) := by rw [integral_add hT2k hT2l]; linarith
  have e3 : ∫ ω, |F' ω| * |G ω - G' ω| ∂P ≤ K * K * (2 * (K ^ (2 - p) * M)) := by
    calc ∫ ω, |F' ω| * |G ω - G' ω| ∂P ≤ ∫ ω, K * K * |G ω - G' ω| ∂P :=
          integral_mono (h2.abs.congr (ae_of_all _ fun ω ↦ by simp [abs_mul]))
            (hGGi.const_mul _) fun ω ↦ mul_le_mul_of_nonneg_right (hF'b ω) (abs_nonneg _)
      _ ≤ _ := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hGGint (by positivity)
  have e4 : (∫ ω, |F' ω| ∂P) * ∫ ω, |G ω - G' ω| ∂P ≤ K * K * (2 * (K ^ (2 - p) * M)) :=
    mul_le_mul (integral_le_const_of_abs_le hF'm hF'b) hGGint
      (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have r1 : K ^ (2 - p) ≤ K ^ (4 - p) := rpow_le_rpow_of_one_le hK (by linarith)
  have r2 : K * K * K ^ (2 - p) = K ^ (4 - p) := by
    rw [mul_assoc, mul_rpow_eq hK0, mul_rpow_eq hK0]; congr 1; ring
  have : 2 * (K ^ (2 - p) * M) * (1 + 2 * M) ≤ K ^ (4 - p) * (2 * M * (1 + 2 * M)) := by
    have : 0 ≤ 2 * M * (1 + 2 * M) := by positivity
    nlinarith
  have e3' : K * K * (2 * (K ^ (2 - p) * M)) = 2 * (K ^ (4 - p) * M) := by
    rw [← r2]; ring
  nlinarith

/-- **Quadruple product covariance, constant not specified**: for `p > 4` and `C ≥ 0` there is a
constant `K`, depending only on `(C, M, p)`, with
`|Cov(YᵢYⱼ, Y_kY_l)| ≤ K (1 ∨ θ_s) (θ_s ∧ 1)^{1 − 4/p}` for every array with ψ-dependence constant
`C` and `E|Y|^p ≤ M`, and all nodes with `{i, j}` at distance at least `s > 0` from `{k, l}`. For
`i ≠ j` and `k ≠ l` this is a weaker form of KMS Corollary A.2 with `a = b = 2`, whose bound has an
explicit constant in terms of the norms of the `Y`s. The cases `i = j` and `k = l` (squares), which
the paper's proof of Lemma A.2 also uses, are included. -/
theorem exists_abs_pcov_quad_le {C p : ℝ} (M : ℝ) (hp : 4 < p) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ {Ω : Type*} {ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω}
      [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} {d : ι → ι → ℕ} {θ : ℕ → ℝ},
      MomentBound P Y p M → IsPsiDependent P Y d θ C →
      ∀ {s : ℕ}, 0 < s → 0 ≤ θ s →
      ∀ {i j k l : ι}, s ≤ d i k → s ≤ d j k → s ≤ d i l → s ≤ d j l →
        |pcov P (fun ω ↦ Y i ω * Y j ω) (fun ω ↦ Y k ω * Y l ω)| ≤
          K * max 1 (θ s) * (min (θ s) 1) ^ (1 - 4 / p) := by
  refine ⟨36 * C + (6 * M + 2 * M * (1 + 2 * M)), ?_⟩
  intro Ω ι _ _ P _ Y d θ hY hψ s hs hθ i j k l hik hjk hil hjl
  have hM := hY.M_nonneg i
  refine (abs_pcov_quad_le hY hp hψ hC hs hθ hik hjk hil hjl).trans
    (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (le_min hθ zero_le_one) _))
  have h1 : 1 ≤ max 1 (θ s) := le_max_left _ _
  have h2 : 0 ≤ 6 * M + 2 * M * (1 + 2 * M) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

end KMS
end ExperimentLib
