/-
Theorem 3.2 of Ham, Lindon, Tingley and Bojinov (arXiv:2210.08639v4): the gamma-mixture
confidence sequence, proved in corrected form.

* `VFun δ m sumHat S t c = ∫_0^1 f(λ) exp(λ(sumHat − t c)/m + ψ(λ)S/m²) dλ` is the paper's
  `V_t(c)` with `A_t = (∑ τ̂ − t c)/m` and `B_t = S_t/m²` (`VFun_eq_kummer` gives the Kummer
  integrand, and `VFun_eq_kummerM` in `Kummer.lean` the printed `₁F₁` formula). It is
  antitone in the candidate `c` (`VFun_antitone`), so the values `c` with `V_t(c) < 2/α` form an
  up-set, bounded below for `t ≥ 1` (`bddBelow_VFun_lt` in `Kummer.lean`), and the values with
  `V_t(c) ≥ 2/α` (the set whose infimum the paper prints) form a down-set.
* `gammaMix`: the mixture `∫ f(λ) M_t(λ) dλ` of the Fan supermartingales over `λ ∈ (0, 1)`, a
  supermartingale with initial value `1` (`gammaMix_supermartingale`, via
  `mixture_supermartingale`); at time `t ≥ 1` it equals `V_t(τ̄_t)` (`gammaMix_eq_VFun`).
* `measure_exists_VFun_ge_le`: `P(∃ t ≥ 1, V_t(τ̄_t) ≥ 2/α) ≤ α/2` (Ville).
  `measure_exists_VFun_ge_or_neg_le`: the same for the negated outcomes, which give the upper bound;
  jointly `≤ α`. With probability at least `1 − α`, for every `t ≥ 1`, `τ̄_t` is in
  `{c | V_t(c) < 2/α}` and `−τ̄_t` is in `{c | V⁻_t(c) < 2/α}`, where `V⁻` uses `−τ̂` (same `S_t`,
  since `(−τ̂)² = σ̂²`).
-/
module

public import ExperimentLib.Papers.HamBojinovLindon.Supermartingale
public import ExperimentLib.Probability.Martingale.Mixture
public import ExperimentLib.Papers.HamBojinovLindon.Gamma

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Set

namespace ExperimentLib
namespace HamBojinovLindon

open Probability

open Probability.Martingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m0}

/-- The paper's `V_t(c)` (Theorem 3.2), written as the gamma mixture at the candidate `c` for the
running mean: `∫_0^1 f(λ) exp(λ(∑ τ̂ − t c)/m + ψ(λ) S_t/m²) dλ`. -/
noncomputable def VFun (δ m sumHat S : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  ∫ l in Ioo (0 : ℝ) 1, gammaDensity δ l *
    Real.exp (l * (sumHat - n * c) / m + fanPsi l * S / m ^ 2)

/-- The exponent is at most `|∑ τ̂ − t c|/m` on `(0, 1)`. -/
lemma exponent_le {m y S l : ℝ} (hm : 0 < m) (hS : 0 ≤ S) (hl : l ∈ Ioo (0 : ℝ) 1) :
    l * y / m + fanPsi l * S / m ^ 2 ≤ |y| / m := by
  have h1 : l * y ≤ |y| := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, h'⟩
    · rw [h]; nlinarith [hl.1, hl.2]
    · rw [h]; nlinarith [hl.1, hl.2]
  have h2 : fanPsi l * S / m ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (fanPsi_nonpos hl.2) hS)
      (sq_nonneg m)
  have h3 : l * y / m ≤ |y| / m := div_le_div_of_nonneg_right h1 hm.le
  linarith

lemma integrableOn_VFun {δ m sumHat S : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hS : 0 ≤ S) (n : ℕ)
    (c : ℝ) : IntegrableOn (fun l => gammaDensity δ l *
      Real.exp (l * (sumHat - n * c) / m + fanPsi l * S / m ^ 2)) (Ioo 0 1) := by
  have hmeas : Measurable fun l : ℝ =>
      Real.exp (l * (sumHat - n * c) / m + fanPsi l * S / m ^ 2) := by
    unfold fanPsi
    fun_prop
  refine (integrableOn_gammaDensity hδ).mul_bdd hmeas.aestronglyMeasurable
    (c := Real.exp (|sumHat - n * c| / m)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun l hl => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (exponent_le hm hS hl)

/-- `V_t(c)` is antitone in the candidate `c`. -/
lemma VFun_antitone {δ m sumHat S : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hS : 0 ≤ S) (n : ℕ) :
    Antitone (VFun δ m sumHat S n) := by
  intro c c' hcc'
  refine setIntegral_mono_on (integrableOn_VFun hδ hm hS n c')
    (integrableOn_VFun hδ hm hS n c) measurableSet_Ioo fun l hl => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gammaDensity_pos hδ hl.2).le
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : l * (sumHat - n * c') ≤ l * (sumHat - n * c) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hl.1.le
  have := div_le_div_of_nonneg_right this hm.le
  linarith

/-- **Appendix D, closed form.** `V_t(c) = (δ^δ e^{−δ}/γ(δ,δ)) ∫_0^1 e^{λ(A + B + δ)}
(1 − λ)^{B + δ − 1} dλ` with `A = (∑ τ̂ − t c)/m`, `B = S_t/m²`; by Euler's integral the last
integral is `₁F₁(1; B + δ + 1; A + B + δ)/(B + δ)`. -/
theorem VFun_eq_kummer (δ m sumHat S : ℝ) (n : ℕ) (c : ℝ) :
    VFun δ m sumHat S n c = δ ^ δ * Real.exp (-δ) / gammaLower δ *
      ∫ l in Ioo (0 : ℝ) 1, Real.exp (l * ((sumHat - n * c) / m + S / m ^ 2 + δ)) *
        (1 - l) ^ (S / m ^ 2 + δ - 1) := by
  rw [VFun, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have h := gammaDensity_mul_exp (δ := δ) (A := (sumHat - n * c) / m) (B := S / m ^ 2) hl.2
  have he : l * (sumHat - n * c) / m + fanPsi l * S / m ^ 2 =
      l * ((sumHat - n * c) / m) + fanPsi l * (S / m ^ 2) := by ring
  rw [he, h]

namespace SeqDesign

variable (D : SeqDesign μ 𝒢)

/-- The Fan process for `λ ∈ [0, 1)`, and `1` otherwise (so the family is bounded). -/
noncomputable def fanProcC (m l : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if l ∈ Ico (0 : ℝ) 1 then D.fanProc m l n ω else 1

/-- The gamma-mixture process `M̃_t = ∫ f(λ) M_t(λ) dλ` (Appendix D). -/
noncomputable def gammaMix (δ m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∫ l, gammaWeight δ l * D.fanProcC m l n ω

variable {D}

lemma fanProcC_nonneg (m l : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ D.fanProcC m l n ω := by
  unfold fanProcC
  split_ifs
  · exact (D.fanProc_pos m l n ω).le
  · exact zero_le_one

lemma fanProcC_zero (m l : ℝ) (ω : Ω) : D.fanProcC m l 0 ω = 1 := by
  unfold fanProcC
  split_ifs
  · exact D.fanProc_zero m l ω
  · rfl

lemma fanProcC_supermartingale [IsFiniteMeasure μ] {m : ℝ} (hm : 0 < m) (hb : D.Bounded m)
    (l : ℝ) : Supermartingale (D.fanProcC m l) 𝒢 μ := by
  by_cases hl : l ∈ Ico (0 : ℝ) 1
  · have : D.fanProcC m l = D.fanProc m l := by
      funext n ω; simp [fanProcC, hl]
    rw [this]
    exact fanProc_supermartingale hm hb hl.1 hl.2
  · have : D.fanProcC m l = fun _ _ => (1 : ℝ) := by
      funext n ω; simp [fanProcC, hl]
    rw [this]
    exact (martingale_const 𝒢 μ (1 : ℝ)).supermartingale

lemma fanProcC_joint (m : ℝ) (n : ℕ) :
    StronglyMeasurable[MeasurableSpace.prod inferInstance (𝒢 n)]
      (Function.uncurry fun l ω => D.fanProcC m l n ω) := by
  have hfst : @Measurable (ℝ × Ω) ℝ (MeasurableSpace.prod inferInstance (𝒢 n)) _ Prod.fst :=
    @measurable_fst ℝ Ω _ (𝒢 n)
  have hsnd : @Measurable (ℝ × Ω) Ω (MeasurableSpace.prod inferInstance (𝒢 n)) (𝒢 n) Prod.snd :=
    @measurable_snd ℝ Ω _ (𝒢 n)
  have hdev := (D.measurable_devSum n).comp hsnd
  have hS := (D.measurable_S n).comp hsnd
  have hψ : Measurable fanPsi := by unfold fanPsi; fun_prop
  have hexp : @Measurable (ℝ × Ω) ℝ (MeasurableSpace.prod inferInstance (𝒢 n)) _
      (fun p => Real.exp (p.1 * D.devSum n p.2 / m + fanPsi p.1 * D.S n p.2 / m ^ 2)) :=
    (((hfst.mul hdev).div_const m).add (((hψ.comp hfst).mul hS).div_const _)).exp
  have hset : MeasurableSet[MeasurableSpace.prod inferInstance (𝒢 n)]
      {p : ℝ × Ω | p.1 ∈ Ico (0 : ℝ) 1} := hfst measurableSet_Ico
  exact (Measurable.ite hset hexp measurable_const).stronglyMeasurable

lemma abs_fanProcC_le {m : ℝ} (hm : 0 < m) (hb : D.Bounded m) (l : ℝ) (n : ℕ) (ω : Ω) :
    |D.fanProcC m l n ω| ≤ Real.exp (2 * n) := by
  rw [abs_of_nonneg (fanProcC_nonneg m l n ω)]
  unfold fanProcC
  split_ifs with hl
  · exact fanProc_le hm hb hl.1 hl.2 n ω
  · exact Real.one_le_exp (by positivity)

/-- **The gamma mixture is a supermartingale** (Appendix D). -/
theorem gammaMix_supermartingale [IsFiniteMeasure μ] {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hb : D.Bounded m) : Supermartingale (D.gammaMix δ m) 𝒢 μ :=
  mixture_supermartingale volume (gammaWeight δ) (measurable_gammaWeight δ)
    (integrable_gammaWeight hδ) (gammaWeight_nonneg hδ) (fun l => D.fanProcC m l)
    (fanProcC_supermartingale hm hb) (fun l n ω => fanProcC_nonneg m l n ω)
    (fun n => fanProcC_joint m n)
    (fun n => ⟨Real.exp (2 * n), fun l ω => abs_fanProcC_le hm hb l n ω⟩)

lemma gammaMix_zero {δ m : ℝ} (hδ : 0 < δ) (ω : Ω) : D.gammaMix δ m 0 ω = 1 := by
  simp only [gammaMix, fanProcC_zero, mul_one]
  exact integral_gammaWeight hδ

lemma gammaMix_nonneg {δ m : ℝ} (hδ : 0 < δ) (n : ℕ) (ω : Ω) : 0 ≤ D.gammaMix δ m n ω :=
  integral_nonneg fun l => mul_nonneg (gammaWeight_nonneg hδ l) (fanProcC_nonneg m l n ω)

/-- At `t ≥ 1` the mixture is the paper's `V_t` at the true running mean `τ̄_t`. -/
lemma gammaMix_eq_VFun (δ m : ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    D.gammaMix δ m n ω = VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
      ((∑ j ∈ range n, D.tau j ω) / n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hfun : (fun l => gammaWeight δ l * D.fanProcC m l n ω) =
      (Ioo (0 : ℝ) 1).indicator (fun l => gammaDensity δ l * D.fanProcC m l n ω) := by
    funext l
    simp only [gammaWeight, Set.indicator_mul_left]
  rw [gammaMix, hfun, integral_indicator measurableSet_Ioo, VFun]
  refine setIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have hl' : l ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hl
  simp only [fanProcC, hl', ite_true, fanProc, devSum, Finset.sum_sub_distrib]
  congr 3
  field_simp

/-- Ville's inequality for the gamma mixture. -/
lemma gammaMix_ville [IsProbabilityMeasure μ] {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hb : D.Bounded m) {c : ℝ} (hc : 0 < c) :
    μ {ω | ∃ n, c ≤ D.gammaMix δ m n ω} ≤ ENNReal.ofReal (1 / c) := by
  refine ville_prob (gammaMix_supermartingale hδ hm hb) (fun n ω => gammaMix_nonneg hδ n ω)
    ?_ hc
  have : D.gammaMix δ m 0 = fun _ => 1 := funext (gammaMix_zero hδ)
  rw [this, integral_const, smul_eq_mul, mul_one, probReal_univ]

/-- **Theorem 3.2, lower side (corrected).** The true running mean is rejected at some `t ≥ 1`,
`V_t(τ̄_t) ≥ 2/α`, with probability at most `α/2`. Equivalently, with probability at least
`1 − α/2`, for every `t ≥ 1`, `τ̄_t` lies in the up-set `{c | V_t(c) < 2/α}`, whose infimum is
the lower confidence bound. -/
theorem measure_exists_VFun_ge_le [IsProbabilityMeasure μ] {δ m α : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (hb : D.Bounded m) (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, 0 < n ∧ 2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
      ((∑ j ∈ range n, D.tau j ω) / n)} ≤ ENNReal.ofReal (α / 2) := by
  have hsub : {ω | ∃ n : ℕ, 0 < n ∧ 2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
      ((∑ j ∈ range n, D.tau j ω) / n)} ⊆ {ω | ∃ n, 2 / α ≤ D.gammaMix δ m n ω} := by
    rintro ω ⟨n, hn, h⟩
    exact ⟨n, by rwa [gammaMix_eq_VFun δ m hn ω]⟩
  refine (measure_mono hsub).trans ?_
  have := gammaMix_ville (μ := μ) (D := D) hδ hm hb (c := 2 / α) (by positivity)
  rwa [one_div_div] at this

/-- **Theorem 3.2 (corrected), both sides.** The upper bound comes from the negated outcomes
(`τ̂ ↦ −τ̂`, which keeps `S_t`), not from the mirror `τ ↦ 1 − τ`. Except on an event of
probability at most `α`, for every `t ≥ 1`: `V_t(τ̄_t) < 2/α` and `V⁻_t(−τ̄_t) < 2/α`. -/
theorem measure_exists_VFun_ge_or_neg_le [IsProbabilityMeasure μ] {δ m α : ℝ} (hδ : 0 < δ)
    (hm : 0 < m) (hb : D.Bounded m) (hα : 0 < α) :
    μ {ω | ∃ n : ℕ, 0 < n ∧
      (2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          ((∑ j ∈ range n, D.tau j ω) / n) ∨
        2 / α ≤ VFun δ m (-∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          (-((∑ j ∈ range n, D.tau j ω) / n)))} ≤ ENNReal.ofReal α := by
  have hsub : {ω | ∃ n : ℕ, 0 < n ∧
      (2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          ((∑ j ∈ range n, D.tau j ω) / n) ∨
        2 / α ≤ VFun δ m (-∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          (-((∑ j ∈ range n, D.tau j ω) / n)))} ⊆
      {ω | ∃ n : ℕ, 0 < n ∧ 2 / α ≤ VFun δ m (∑ j ∈ range n, D.tauHat j ω) (D.S n ω) n
          ((∑ j ∈ range n, D.tau j ω) / n)} ∪
      {ω | ∃ n : ℕ, 0 < n ∧ 2 / α ≤ VFun δ m (∑ j ∈ range n, D.neg.tauHat j ω) (D.neg.S n ω) n
          ((∑ j ∈ range n, D.neg.tau j ω) / n)} := by
    rintro ω ⟨n, hn, h | h⟩
    · left; exact ⟨n, hn, h⟩
    · right
      refine ⟨n, hn, ?_⟩
      simpa [Finset.sum_neg_distrib, neg_div] using h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h1 := measure_exists_VFun_ge_le (D := D) (μ := μ) hδ hm hb hα
  have h2 := measure_exists_VFun_ge_le (D := D.neg) (μ := μ) hδ hm (D.neg_bounded hb) hα
  calc _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end SeqDesign

end HamBojinovLindon
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.HamBojinovLindon.SeqDesign

@[deprecated (since := "2026-12-13")] alias thm_3_2_lower := measure_exists_VFun_ge_le
@[deprecated (since := "2026-12-13")] alias thm_3_2 := measure_exists_VFun_ge_or_neg_le

end ExperimentLib.HamBojinovLindon.SeqDesign
