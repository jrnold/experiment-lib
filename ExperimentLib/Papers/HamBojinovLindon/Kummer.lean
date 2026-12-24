/-
Theorem 3.2 of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4) in the paper's special
functions, and the confidence limits it defines.

* `gammaLower_eq`: the normalizer is `Γ(δ) − Γ(δ, δ)`, with PaperLib's
  `Real.upperIncompleteGamma`.
* `VFun_eq_kummerM`: `V_t(c) = (δ^δ e^{−δ}/(Γ(δ) − Γ(δ, δ))) (1/(B + δ))
  ₁F₁(1; B + δ + 1; A + B + δ)`, the printed formula, with PaperLib's `Complex.kummerM` and its
  Euler integral.
* `not_bddBelow_VFun_ge`: for `t ≥ 1`, `{c | V_t(c) ≥ K}` is unbounded below for every `K`, so the
  printed `L_t = inf{c : V_t(c) ≥ 2/α}` is `−∞` in every design, not only in `mirrorDesign`.
* `bddBelow_VFun_lt`: for `t ≥ 1`, `{c | V_t(c) < K}` is bounded below, so
  `L'_t = inf{c : V_t(c) < 2/α}` is a real number whenever the set is nonempty.
* `measure_gammaMix_interval`: the corrected Theorem 3.2 as an interval. With probability at least
  `1 − α`, for every `t ≥ 1`, `L'_t ≤ τ̄_t ≤ −L'⁻_t`, where `L'⁻_t` is `L'_t` for negated outcomes.
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.GammaMixture
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open Finset (range)

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

/-- `γ(δ, δ) = Γ(δ) − Γ(δ, δ)`. -/
lemma gammaLower_eq {δ : ℝ} (hδ : 0 < δ) :
    gammaLower δ = Real.Gamma δ - Real.upperIncompleteGamma δ δ := by
  rw [Real.upperIncompleteGamma_eq_gamma_sub hδ, sub_sub_cancel,
    TauCeti.lowerIncompleteGamma_eq_integral hδ.le, gammaLower]
  exact intervalIntegral.integral_congr fun v _ => mul_comm _ _

/-- Euler's integral for `₁F₁(1; b + 1; z)`, `b > 0`:
`∫_0^1 e^{lz}(1 − l)^{b − 1} dl = ₁F₁(1; b + 1; z)/b`. -/
lemma integral_exp_mul_rpow_eq_kummerM {b : ℝ} (hb : 0 < b) (z : ℝ) :
    ((∫ l in Ioo (0 : ℝ) 1, Real.exp (l * z) * (1 - l) ^ (b - 1) : ℝ) : ℂ) =
      1 / (b : ℂ) * Complex.kummerM 1 (b + 1) z := by
  have h := Complex.kummerM_eq_euler_integral (a := 1) (b := b + 1) one_pos (by linarith) (z : ℂ)
  have hΓ : (Real.Gamma (b + 1) / (Real.Gamma 1 * Real.Gamma (b + 1 - 1)) : ℂ) = b := by
    rw [add_sub_cancel_right, Real.Gamma_add_one hb.ne', Real.Gamma_one]
    have : (Real.Gamma b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.Gamma_pos_of_pos hb).ne'
    push_cast
    field_simp
  have hint : (∫ t in (0 : ℝ)..1, Complex.exp (z * t) * (t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) *
      (1 - (t : ℂ)) ^ (((b + 1 - 1 : ℝ) : ℂ) - 1)) =
      ((∫ l in Ioo (0 : ℝ) 1, Real.exp (l * z) * (1 - l) ^ (b - 1) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
    have h1 : (0 : ℝ) ≤ 1 - l := by linarith [hl.2]
    simp only [Complex.ofReal_one, sub_self, Complex.cpow_zero, mul_one, add_sub_cancel_right]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow h1]
    push_cast
    rw [mul_comm (z : ℂ)]
  rw [hΓ, hint] at h
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hcast : Complex.kummerM 1 (b + 1) z = Complex.kummerM ((1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) z := by
    push_cast
    rfl
  rw [hcast, h, one_div, inv_mul_cancel_left₀ hb']

/-- **Theorem 3.2's formula for `V_t`.** For `δ > 0` and `S_t ≥ 0`, with `A = (∑ τ̂ − t c)/m` and
`B = S_t/m²`,
`V_t(c) = (δ^δ e^{−δ}/(Γ(δ) − Γ(δ, δ))) (1/(B + δ)) ₁F₁(1; B + δ + 1; A + B + δ)`. -/
theorem VFun_eq_kummerM {δ m sumHat S : ℝ} (hδ : 0 < δ) (hS : 0 ≤ S) (n : ℕ) (c : ℝ) :
    ((VFun δ m sumHat S n c : ℝ) : ℂ) =
      ((δ ^ δ * Real.exp (-δ) / (Real.Gamma δ - Real.upperIncompleteGamma δ δ) : ℝ) : ℂ) *
        (1 / ((S / m ^ 2 + δ : ℝ) : ℂ)) *
        Complex.kummerM 1 ((S / m ^ 2 + δ + 1 : ℝ) : ℂ)
          (((sumHat - n * c) / m + S / m ^ 2 + δ : ℝ) : ℂ) := by
  have hb : 0 < S / m ^ 2 + δ := by positivity
  rw [VFun_eq_kummer, Complex.ofReal_mul, integral_exp_mul_rpow_eq_kummerM hb,
    ← gammaLower_eq hδ, mul_assoc]
  push_cast
  rfl

/-! ### The confidence limits -/

/-- On `(1/2, 1)` the exponent exceeds `(∑ τ̂ − t c)/(2m)` plus a term free of `c`, so `V_t(c)`
grows without bound as `c → −∞`. -/
lemma exists_le_VFun {δ m sumHat S : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hS : 0 ≤ S) {n : ℕ}
    (hn : 0 < n) (K : ℝ) : ∃ c₀, ∀ c ≤ c₀, K ≤ VFun δ m sumHat S n c := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- the mass of the `c`-free factor on `(1/2, 1)`
  set g : ℝ → ℝ := fun l => gammaDensity δ l * Real.exp (fanPsi l * S / m ^ 2) with hg
  have hgV : g = fun l => gammaDensity δ l *
      Real.exp (l * (0 - n * 0) / m + fanPsi l * S / m ^ 2) := by
    funext l; simp [hg]
  have hgint : IntegrableOn g (Ioo 0 1) := by
    rw [hgV]; exact integrableOn_VFun hδ hm hS n 0
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := Ioo_subset_Ioo_left (by norm_num)
  have hgpos : ∀ l ∈ Ioo (0 : ℝ) 1, 0 < g l := fun l hl =>
    mul_pos (gammaDensity_pos hδ hl.2) (Real.exp_pos _)
  have hκ : 0 < ∫ l in Ioo (1 / 2 : ℝ) 1, g l := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun l hl => (hgpos l (hsub hl)).le))
      (hgint.mono_set hsub)]
    have : Function.support g ∩ Ioo (1 / 2 : ℝ) 1 = Ioo (1 / 2) 1 :=
      inter_eq_right.2 fun l hl => (hgpos l (hsub hl)).ne'
    rw [this, Real.volume_Ioo]
    norm_num
  set κ := ∫ l in Ioo (1 / 2 : ℝ) 1, g l with hκ_def
  refine ⟨min (sumHat / n) ((sumHat - 2 * m * (K / κ)) / n), fun c hc => ?_⟩
  have hc1 : n * c ≤ sumHat := by
    have := hc.trans (min_le_left _ _)
    rwa [le_div_iff₀ hn', mul_comm] at this
  have hc2 : 2 * m * (K / κ) ≤ sumHat - n * c := by
    have := hc.trans (min_le_right _ _)
    rw [le_div_iff₀ hn'] at this
    linarith
  have hK : K ≤ κ * Real.exp ((sumHat - n * c) / (2 * m)) := by
    have h1 : K / κ ≤ (sumHat - n * c) / (2 * m) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 := Real.add_one_le_exp ((sumHat - n * c) / (2 * m))
    calc K = κ * (K / κ) := by field_simp
      _ ≤ κ * Real.exp ((sumHat - n * c) / (2 * m)) :=
        mul_le_mul_of_nonneg_left (by linarith) hκ.le
  have hint := integrableOn_VFun (sumHat := sumHat) hδ hm hS n c
  calc K ≤ κ * Real.exp ((sumHat - n * c) / (2 * m)) := hK
    _ = ∫ l in Ioo (1 / 2 : ℝ) 1, g l * Real.exp ((sumHat - n * c) / (2 * m)) := by
        rw [integral_mul_const]
    _ ≤ ∫ l in Ioo (1 / 2 : ℝ) 1, gammaDensity δ l *
          Real.exp (l * (sumHat - n * c) / m + fanPsi l * S / m ^ 2) := by
        refine setIntegral_mono_on ((hgint.mono_set hsub).mul_const _) (hint.mono_set hsub)
          measurableSet_Ioo fun l hl => ?_
        rw [hg, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gammaDensity_pos hδ hl.2).le
        have h3 : (sumHat - n * c) / (2 * m) ≤ l * (sumHat - n * c) / m := by
          rw [div_le_div_iff₀ (by positivity) hm]
          nlinarith [mul_nonneg (sub_nonneg.2 hc1) hm.le, hl.1]
        linarith
    _ ≤ VFun δ m sumHat S n c :=
        setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun l hl =>
          mul_nonneg (gammaDensity_pos hδ hl.2).le (Real.exp_pos _).le))
          (ae_of_all _ fun _ hx => hsub hx)

/-- **The printed `L_t` is `−∞`.** For `t ≥ 1` the set `{c | V_t(c) ≥ K}`, whose infimum
Theorem 3.2 calls `L_t` (with `K = 2/α`), is unbounded below in every design. -/
theorem not_bddBelow_VFun_ge {δ m sumHat S : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hS : 0 ≤ S) {n : ℕ}
    (hn : 0 < n) (K : ℝ) : ¬ BddBelow {c | K ≤ VFun δ m sumHat S n c} := by
  obtain ⟨c₀, hc₀⟩ := exists_le_VFun (sumHat := sumHat) hδ hm hS hn K
  rintro ⟨b, hb⟩
  have h : min b c₀ - 1 ∈ {c | K ≤ VFun δ m sumHat S n c} :=
    hc₀ _ (by linarith [min_le_right b c₀])
  linarith [hb h, min_le_left b c₀]

/-- For `t ≥ 1` the non-rejected set `{c | V_t(c) < K}` is bounded below. -/
theorem bddBelow_VFun_lt {δ m sumHat S : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hS : 0 ≤ S) {n : ℕ}
    (hn : 0 < n) (K : ℝ) : BddBelow {c | VFun δ m sumHat S n c < K} := by
  obtain ⟨c₀, hc₀⟩ := exists_le_VFun (sumHat := sumHat) hδ hm hS hn K
  exact ⟨c₀, fun c hc => (not_le.1 fun h => absurd (hc₀ c h) (not_le.2 hc)).le⟩

namespace SeqDesign

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}
  {D : SeqDesign μ 𝒢}

/-- **Theorem 3.2 (corrected), as an interval.** With probability at least `1 − α`, for every
`t ≥ 1`, `L'_t ≤ τ̄_t ≤ U'_t`, where `L'_t = inf{c : V_t(c) < 2/α}` and `U'_t = −inf{c : V⁻_t(c) <
2/α}` with `V⁻_t` computed from the negated estimates `−τ̂` (same `S_t`). -/
theorem measure_gammaMix_interval [IsProbabilityMeasure μ] {δ m α : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hb : D.Bounded m) (hα : 0 < α) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | ∀ n : ℕ, 0 < n →
      sInf {c | VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n c < 2 / α} ≤
          (∑ j ∈ range n, D.tau j ω) / n ∧
        (∑ j ∈ range n, D.tau j ω) / n ≤
          -sInf {c | VFun δ m (-∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n c < 2 / α}} := by
  have h := measure_exists_VFun_ge_or_neg_le (μ := μ) (D := D) hδ hm hb hα
  rw [ENNReal.ofReal_sub _ hα.le, ENNReal.ofReal_one]
  refine tsub_le_iff_right.2 ?_
  calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ ≤ _ := measure_mono fun ω _ => ?_
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl h)
  by_cases hω : ∃ n : ℕ, 0 < n ∧
      (2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          ((∑ j ∈ range n, D.tau j ω) / n) ∨
        2 / α ≤ VFun δ m (-∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          (-((∑ j ∈ range n, D.tau j ω) / n)))
  · exact Or.inr hω
  · push Not at hω
    refine Or.inl fun n hn => ?_
    obtain ⟨h1, h2⟩ := hω n hn
    have hS : 0 ≤ D.S n ω := S_nonneg n ω
    exact ⟨csInf_le (bddBelow_VFun_lt hδ hm hS hn _) h1,
      le_neg_of_le_neg (csInf_le (bddBelow_VFun_lt hδ hm hS hn _) h2)⟩

end SeqDesign

end HamBojinovLindon
end ExperimentLib
