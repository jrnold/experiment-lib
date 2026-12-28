/-
Park & Wager (arXiv:2603.25032v2), §4.2: comparing the limiting variances `V^HT` and `V^HAJ`.

* `vHT`, `vHaj`: the two variances for influence terms `R`, `Q` on any probability space, with
  `vHT_sub_vHaj`, `vHaj_le_vHT_iff`, `vHaj_le_vHT_of_Q_zero`.
* `influenceR`, `influenceQ`: the paper's `ℛᵢ` and `𝒬ᵢ` as functions of `Uᵢ`, for a kernel `L` and
  an outcome map `ℓ`. `KernelCondition` is Condition 2 and `IsOutcomeMap` says `ℓ : [0, 1] → ℱ` is
  measurable.
* `memLp_influence`: under Condition 2, `ℛᵢ + 𝒬ᵢ` is square integrable, so both variances are
  finite.
* `kernel_vHaj_le_vHT_iff`, `kernel_vHaj_le_vHT_of_zero`: the comparison for `(L, ℓ)` and `Uᵢ`
  uniform on `[0, 1]`.
* `memLp_four_of_graphon`: the dense-case remark that Condition 2(a) is automatic for a graphon.
* `vHT_lt_vHaj_witness`: `L ≡ 1`, `ℓ(t, w, x) = w (x − 1)`, `π = 1/2` satisfy the conditions and
  give `V^HT = 0 < 1/4 = V^HAJ`.
-/
module

public import ExperimentLib.Papers.ParkWager.Kernel
public import ExperimentLib.Papers.ParkWager.OutcomeClass
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

open scoped Topology ENNReal
open MeasureTheory ProbabilityTheory Set Filter
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

/-! ### The comparison on a probability space -/

section Comparison

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The [HT limiting variance](goal) `V^HT = π(1 − π) E[(R + Q)²]` for [a law](hyp:μ) and [the
influence terms](hyp:R,Q). -/
noncomputable def vHT (μ : Measure Ω) (π : ℝ) (R Q : Ω → ℝ) : ℝ :=
  π * (1 - π) * ∫ ω, (R ω + Q ω) ^ 2 ∂μ

/-- The [Hájek limiting variance](goal) `V^HAJ = π(1 − π)(Var(R + Q) + (E Q)²)` for [a
law](hyp:μ) and [the influence terms](hyp:R,Q). -/
noncomputable def vHaj (μ : Measure Ω) (π : ℝ) (R Q : Ω → ℝ) : ℝ :=
  π * (1 - π) * (variance (fun ω => R ω + Q ω) μ + (∫ ω, Q ω ∂μ) ^ 2)

/-- `V^HT − V^HAJ = π(1 − π)((E[R + Q])² − (E Q)²)`, from `E[X²] = Var X + (E X)²`, when
[`R + Q` is square integrable](hyp:hS). -/
theorem vHT_sub_vHaj (μ : Measure Ω) [IsProbabilityMeasure μ] (π : ℝ) (R Q : Ω → ℝ)
    (hS : MemLp (fun ω => R ω + Q ω) 2 μ) :
    vHT μ π R Q - vHaj μ π R Q
      = π * (1 - π) * ((∫ ω, (R ω + Q ω) ∂μ) ^ 2 - (∫ ω, Q ω ∂μ) ^ 2) := by
  have h := variance_eq_sub hS
  simp only [Pi.pow_apply] at h
  unfold vHT vHaj
  rw [h]
  ring

/-- **§4.2.** For [`π ∈ (0, 1)`](hyp:hπ0,hπ1) and [`R + Q` square integrable](hyp:hS),
[`V^HT ≥ V^HAJ` iff `(E[R + Q])² ≥ (E Q)²`](goal). -/
theorem vHaj_le_vHT_iff (μ : Measure Ω) [IsProbabilityMeasure μ] (π : ℝ) (hπ0 : 0 < π)
    (hπ1 : π < 1) (R Q : Ω → ℝ) (hS : MemLp (fun ω => R ω + Q ω) 2 μ) :
    vHaj μ π R Q ≤ vHT μ π R Q ↔ (∫ ω, Q ω ∂μ) ^ 2 ≤ (∫ ω, (R ω + Q ω) ∂μ) ^ 2 := by
  have hpos : 0 < π * (1 - π) := mul_pos hπ0 (sub_pos.mpr hπ1)
  rw [← sub_nonneg, vHT_sub_vHaj μ π R Q hS, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]

/-- Without interference (`Q = 0`) the Hájek variance is never larger. -/
theorem vHaj_le_vHT_of_Q_zero (μ : Measure Ω) [IsProbabilityMeasure μ] (π : ℝ) (hπ0 : 0 < π)
    (hπ1 : π < 1) (R Q : Ω → ℝ) (hS : MemLp (fun ω => R ω + Q ω) 2 μ) (hQ : ∀ ω, Q ω = 0) :
    vHaj μ π R Q ≤ vHT μ π R Q := by
  rw [vHaj_le_vHT_iff μ π hπ0 hπ1 R Q hS]
  simp only [hQ, integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact sq_nonneg _

end Comparison

/-! ### The paper's influence terms -/

/-- The [uniform law](goal) of `Uᵢ` on `[0, 1]`. -/
noncomputable abbrev unifLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unifLaw := ⟨by simp [unifLaw]⟩

/-- `ℓ : [0, 1] → ℱ` is [measurable](goal): each [`ℓ(t)`](hyp:ℓ) lies in the class `ℱ` with
[constant `C`](hyp:C), and `t ↦ ℓ(t, w, x)` is measurable for each `(w, x)`. -/
structure IsOutcomeMap (C : ℝ) (ℓ : ℝ → Bool → ℝ → ℝ) : Prop where
  mem : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ outcomeClass C
  meas : ∀ w, ∀ x ∈ Icc (0 : ℝ) 1, AEMeasurable (fun t => ℓ t w x) unifLaw

/-- **Condition 2** on [a kernel](hyp:L), with [the constant `c > 0`](hyp:c) of part (b):
(a) `L ∈ L⁴([0, 1]²)`; (b) `∫₀¹ min(1, L(u, v)) dv ≥ c` for every `u ∈ [0, 1]`. -/
structure KernelCondition (L : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  kernel : IsKernel L
  memLp : MemLp (fun p : ℝ × ℝ => L p.1 p.2) 4 (volume.restrict unitSq)
  pos : 0 < c
  lower : ∀ u ∈ Icc (0 : ℝ) 1, c ≤ ∫ v in Icc 0 1, min 1 (L u v)

/-- `ℓ′(t, w, x)`, [the derivative in the exposure](goal) of [the outcome map](hyp:ℓ). -/
noncomputable def outcomeDeriv (ℓ : ℝ → Bool → ℝ → ℝ) (t : ℝ) (w : Bool) (x : ℝ) : ℝ :=
  derivWithin (ℓ t w) (Icc 0 1) x

/-- The paper's [`ℛᵢ = ℓ(Uᵢ, 1, π)/π + ℓ(Uᵢ, 0, π)/(1 − π)`](goal) at `Uᵢ = u`. -/
noncomputable def influenceR (ℓ : ℝ → Bool → ℝ → ℝ) (π u : ℝ) : ℝ :=
  ℓ u true π / π + ℓ u false π / (1 - π)

/-- The paper's [`𝒬ᵢ`](goal) at `Uᵢ = u`: the integral over `Uⱼ = v` of
`L(u, v)(ℓ′(v, 1, π) − ℓ′(v, 0, π)) / ∫ L(s, v) ds`. -/
noncomputable def influenceQ (L : ℝ → ℝ → ℝ) (ℓ : ℝ → Bool → ℝ → ℝ) (π u : ℝ) : ℝ :=
  ∫ v in Icc 0 1, L u v * (outcomeDeriv ℓ v true π - outcomeDeriv ℓ v false π)
    / ∫ s in Icc 0 1, L s v

lemma IsOutcomeMap.abs_le {C : ℝ} {ℓ : ℝ → Bool → ℝ → ℝ} (h : IsOutcomeMap C ℓ) {t x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (w : Bool) : |ℓ t w x| ≤ C :=
  (classF_of_mem_outcomeClass (h.mem t ht) w).bound0 x hx

lemma IsOutcomeMap.abs_deriv_le {C : ℝ} {ℓ : ℝ → Bool → ℝ → ℝ} (h : IsOutcomeMap C ℓ) {t x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (w : Bool) : |outcomeDeriv ℓ t w x| ≤ C :=
  (classF_of_mem_outcomeClass (h.mem t ht) w).bound1 x hx

/-- `t ↦ ℓ′(t, w, π)` is measurable, as a limit of difference quotients. -/
lemma IsOutcomeMap.aemeasurable_deriv {C : ℝ} {ℓ : ℝ → Bool → ℝ → ℝ} (h : IsOutcomeMap C ℓ)
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (w : Bool) :
    AEMeasurable (fun t => outcomeDeriv ℓ t w π) unifLaw := by
  set s : ℕ → ℝ := fun n => (1 - π) * (1 / ((n : ℝ) + 1)) with hs
  have hq : 0 < 1 - π := sub_pos.mpr hπ1
  have hspos : ∀ n, 0 < s n := fun n => by positivity
  have hsle : ∀ n, s n ≤ 1 - π := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc s n ≤ (1 - π) * 1 := mul_le_mul_of_nonneg_left this hq.le
      _ = 1 - π := mul_one _
  have hs0 : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hspos n).ne'⟩
    simpa [hs] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - π)
  refine aemeasurable_of_tendsto_metrizable_ae' (μ := unifLaw)
    (f := fun n t => (s n)⁻¹ * (ℓ t w (π + s n) - ℓ t w π)) (fun n => ?_) ?_
  · exact (((h.meas w _ ⟨by linarith [hspos n], by linarith [hsle n]⟩).sub
      (h.meas w π ⟨hπ0.le, hπ1.le⟩)).const_mul _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hd := (classF_of_mem_outcomeClass (h.mem t ht) w).hasDeriv π ⟨hπ0.le, hπ1.le⟩
    have hd' := (hd.hasDerivAt (Icc_mem_nhds hπ0 hπ1)).tendsto_slope_zero
    exact (hd'.comp hs0).congr fun n => by simp [smul_eq_mul]

section Bounds

variable {L : ℝ → ℝ → ℝ} {c C π : ℝ} {ℓ : ℝ → Bool → ℝ → ℝ}

/-- The law of `(Uᵢ, Uⱼ)` is Lebesgue measure on the unit square. -/
lemma unifLaw_prod : unifLaw.prod unifLaw = volume.restrict unitSq := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

lemma ae_unifLaw_mem : ∀ᵐ u ∂unifLaw, u ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

/-- Condition 2(b) bounds the denominator of `𝒬ᵢ` below, for almost every `v`. -/
lemma KernelCondition.lower_ae (h : KernelCondition L c) :
    ∀ᵐ v ∂unifLaw, c ≤ ∫ s in Icc 0 1, L s v := by
  have hint : Integrable (fun p : ℝ × ℝ => L p.1 p.2) (unifLaw.prod unifLaw) := by
    rw [unifLaw_prod]; exact h.kernel.integrable
  filter_upwards [ae_unifLaw_mem, hint.prod_right_ae] with v hv hvi
  have e : ∫ s in Icc 0 1, L s v = ∫ s in Icc 0 1, L v s :=
    setIntegral_congr_fun measurableSet_Icc fun s hs => h.kernel.symm s hs v hv
  rw [e]
  exact (h.lower v hv).trans (integral_mono_of_nonneg
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => le_min zero_le_one
      (h.kernel.nonneg v hv s hs)) hvi (Eventually.of_forall fun s => min_le_right _ _))

/-- **`ℛᵢ + 𝒬ᵢ` has a finite second moment.** Under [Condition 2](hyp:hL), for [a measurable
`ℓ : [0, 1] → ℱ`](hyp:hℓ) and [`π ∈ (0, 1)`](hyp:hπ0,hπ1), [`ℛᵢ + 𝒬ᵢ ∈ L²`](goal). -/
theorem memLp_influence (hL : KernelCondition L c) (hℓ : IsOutcomeMap C ℓ) (hπ0 : 0 < π)
    (hπ1 : π < 1) :
    MemLp (fun u => influenceR ℓ π u + influenceQ L ℓ π u) 2 unifLaw := by
  have hπ : π ∈ Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hq : 0 < 1 - π := sub_pos.mpr hπ1
  have hR : MemLp (influenceR ℓ π) 2 unifLaw := by
    refine MemLp.of_bound (((hℓ.meas true π hπ).div_const π).add
      ((hℓ.meas false π hπ).div_const (1 - π))).aestronglyMeasurable (C / π + C / (1 - π)) ?_
    filter_upwards [ae_unifLaw_mem] with u hu
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hπ0]
      exact div_le_div_of_nonneg_right (hℓ.abs_le hu hπ true) hπ0.le
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hq]
      exact div_le_div_of_nonneg_right (hℓ.abs_le hu hπ false) hq.le
  refine hR.add ?_
  have hLm : AEStronglyMeasurable (fun p : ℝ × ℝ => L p.1 p.2) (unifLaw.prod unifLaw) := by
    rw [unifLaw_prod]; exact hL.memLp.aestronglyMeasurable
  have hL2 : MemLp (fun p : ℝ × ℝ => L p.1 p.2) 2 (unifLaw.prod unifLaw) := by
    rw [unifLaw_prod]
    have : IsFiniteMeasure (volume.restrict unitSq) := unifLaw_prod ▸ inferInstance
    exact hL.memLp.mono_exponent (by norm_num)
  have hLsq : Integrable (fun p : ℝ × ℝ => L p.1 p.2 ^ 2) (unifLaw.prod unifLaw) :=
    hL2.integrable_sq
  have hC : 0 ≤ C := (abs_nonneg _).trans (hℓ.abs_le (t := 0) (x := 0) (by simp) (by simp) true)
  -- measurability of `𝒬ᵢ`
  have hden : AEStronglyMeasurable (fun v => ∫ s in Icc 0 1, L s v) unifLaw :=
    hLm.prod_swap.integral_prod_right'
  have hnum : AEStronglyMeasurable
      (fun v => outcomeDeriv ℓ v true π - outcomeDeriv ℓ v false π) unifLaw :=
    ((hℓ.aemeasurable_deriv hπ0 hπ1 true).sub
      (hℓ.aemeasurable_deriv hπ0 hπ1 false)).aestronglyMeasurable
  have hQm : AEStronglyMeasurable (influenceQ L ℓ π) unifLaw := by
    refine AEStronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ =>
      L p.1 p.2 * (outcomeDeriv ℓ p.2 true π - outcomeDeriv ℓ p.2 false π)
        / ∫ s in Icc 0 1, L s p.2) ?_
    exact ((hLm.aemeasurable.mul hnum.comp_snd.aemeasurable).div
      hden.comp_snd.aemeasurable).aestronglyMeasurable
  -- `|𝒬ᵢ| ≤ (2C/c) ∫ L(u, v) dv` and Jensen's inequality
  have hG : Integrable (fun u => (2 * C / c) ^ 2 * ∫ v, L u v ^ 2 ∂unifLaw) unifLaw :=
    hLsq.integral_prod_left.const_mul _
  rw [memLp_two_iff_integrable_sq hQm]
  refine hG.mono' (hQm.pow 2) ?_
  filter_upwards [ae_unifLaw_mem, hLsq.prod_right_ae,
    (hL2.integrable one_le_two).prod_right_ae, hLm.prodMk_left] with u hu h2 h1 hm
  have hbound : |influenceQ L ℓ π u| ≤ ∫ v in Icc 0 1, 2 * C / c * L u v := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (h1.const_mul _) ?_)
    filter_upwards [ae_unifLaw_mem, hL.lower_ae] with v hv hlow
    have hd : 0 < ∫ s in Icc 0 1, L s v := hL.pos.trans_le hlow
    have hLnn := hL.kernel.nonneg u hu v hv
    have hab : |outcomeDeriv ℓ v true π - outcomeDeriv ℓ v false π| ≤ 2 * C := by
      have a1 := hℓ.abs_deriv_le hv hπ true
      have a2 := hℓ.abs_deriv_le hv hπ false
      have := abs_sub (outcomeDeriv ℓ v true π) (outcomeDeriv ℓ v false π)
      linarith
    change |L u v * _ / _| ≤ _
    rw [abs_div, abs_mul, abs_of_nonneg hLnn, abs_of_pos hd]
    calc L u v * |outcomeDeriv ℓ v true π - outcomeDeriv ℓ v false π| / ∫ s in Icc 0 1, L s v
        ≤ L u v * (2 * C) / c :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hab hLnn) hL.pos hlow
      _ = 2 * C / c * L u v := by ring
  have hJ : (∫ v in Icc 0 1, L u v) ^ 2 ≤ ∫ v, L u v ^ 2 ∂unifLaw := by
    have hmem : MemLp (fun v => L u v) 2 unifLaw := (memLp_two_iff_integrable_sq hm).mpr h2
    have := variance_eq_sub hmem
    have hv := variance_nonneg (fun v => L u v) unifLaw
    simp only [Pi.pow_apply] at this
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |influenceQ L ℓ π u| ^ 2 ≤ (∫ v in Icc 0 1, 2 * C / c * L u v) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = (2 * C / c) ^ 2 * (∫ v in Icc 0 1, L u v) ^ 2 := by rw [integral_const_mul, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (sq_nonneg _)

/-- **§4.2 for the paper's limit objects.** Under [Condition 2 on `L`](hyp:hL), for [a measurable
`ℓ : [0, 1] → ℱ`](hyp:hℓ), [`π ∈ (0, 1)`](hyp:hπ0,hπ1) and `Uᵢ` uniform on `[0, 1]`,
[`V^HT ≥ V^HAJ` iff `(E[ℛᵢ + 𝒬ᵢ])² ≥ (E 𝒬ᵢ)²`](goal). -/
theorem kernel_vHaj_le_vHT_iff (hL : KernelCondition L c) (hℓ : IsOutcomeMap C ℓ) (hπ0 : 0 < π)
    (hπ1 : π < 1) :
    vHaj unifLaw π (influenceR ℓ π) (influenceQ L ℓ π)
        ≤ vHT unifLaw π (influenceR ℓ π) (influenceQ L ℓ π)
      ↔ (∫ u, influenceQ L ℓ π u ∂unifLaw) ^ 2
        ≤ (∫ u, (influenceR ℓ π u + influenceQ L ℓ π u) ∂unifLaw) ^ 2 :=
  vHaj_le_vHT_iff unifLaw π hπ0 hπ1 _ _ (memLp_influence hL hℓ hπ0 hπ1)

/-- **§4.2, no interference.** If [no outcome function depends on the exposure](hyp:hno), then
`𝒬ᵢ = 0` and [the Hájek limiting variance is at most the HT one](goal). -/
theorem kernel_vHaj_le_vHT_of_no_interference (hL : KernelCondition L c) (hℓ : IsOutcomeMap C ℓ)
    (hπ0 : 0 < π) (hπ1 : π < 1)
    (hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ∀ x ∈ Icc (0 : ℝ) 1, ℓ t w x = ℓ t w 0) :
    (∀ u, influenceQ L ℓ π u = 0) ∧
      vHaj unifLaw π (influenceR ℓ π) (influenceQ L ℓ π)
        ≤ vHT unifLaw π (influenceR ℓ π) (influenceQ L ℓ π) := by
  have hπ : π ∈ Icc (0 : ℝ) 1 := ⟨hπ0.le, hπ1.le⟩
  have hd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w, outcomeDeriv ℓ v w π = 0 := fun v hv w => by
    unfold outcomeDeriv
    rw [derivWithin_congr (fun x hx => hno v hv w x hx) (hno v hv w π hπ)]
    exact congrFun (derivWithin_const _ _) _
  have hQ : ∀ u, influenceQ L ℓ π u = 0 := fun u => by
    unfold influenceQ
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc fun v hv => by
      simp [hd v hv], integral_zero]
  exact ⟨hQ, vHaj_le_vHT_of_Q_zero unifLaw π hπ0 hπ1 _ _ (memLp_influence hL hℓ hπ0 hπ1) hQ⟩

end Bounds

/-- **Dense case, Condition 2(a).** [A graphon](hyp:hm,h01), a measurable function on the unit
square with values in `[0, 1]`, [is in `L⁴([0, 1]²)`](goal). -/
theorem memLp_four_of_graphon (L : ℝ → ℝ → ℝ)
    (hm : AEStronglyMeasurable (fun p : ℝ × ℝ => L p.1 p.2) (volume.restrict unitSq))
    (h01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, L u v ∈ Icc (0 : ℝ) 1) :
    MemLp (fun p : ℝ × ℝ => L p.1 p.2) 4 (volume.restrict unitSq) := by
  have : IsFiniteMeasure (volume.restrict unitSq) := unifLaw_prod ▸ inferInstance
  refine MemLp.of_bound hm 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSq] with p hp
  have h := h01 _ hp.1 _ hp.2
  rw [Real.norm_of_nonneg h.1]
  exact h.2

/-! ### HT can have the smaller limiting variance -/

/-- [The outcome map](goal) `ℓ(t, w, x) = w (x − 1)`. -/
def shiftOutcome (_t : ℝ) (w : Bool) (x : ℝ) : ℝ := if w then x - 1 else 0

lemma shiftOutcome_true (t : ℝ) : shiftOutcome t true = fun x => x - 1 := by
  funext x; simp [shiftOutcome]

lemma shiftOutcome_false (t : ℝ) : shiftOutcome t false = fun _ => 0 := by
  funext x; simp [shiftOutcome]

lemma isOutcomeMap_shiftOutcome : IsOutcomeMap 1 shiftOutcome where
  mem t _ w := by
    have h0 : ∀ x : ℝ, HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc 0 1) x := fun x =>
      hasDerivWithinAt_const _ _ _
    cases w
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ⟨⟨?_, fun x _ => h0 x, ?_, ?_, ?_⟩,
        fun x _ => h0 x, ?_⟩⟩
      · intro x _
        rw [shiftOutcome_false]; exact h0 x
      all_goals intro x _; simp [shiftOutcome]
    · refine ⟨fun _ => 1, fun _ => 0, fun _ => 0, ⟨⟨?_, fun x _ => hasDerivWithinAt_const _ _ _,
        ?_, ?_, ?_⟩, fun x _ => h0 x, ?_⟩⟩
      · intro x _
        rw [shiftOutcome_true]; exact (hasDerivWithinAt_id x (Icc (0 : ℝ) 1)).sub_const 1
      · intro x hx
        simp only [shiftOutcome, ite_true]
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      all_goals intro x _; simp
  meas w x _ := by unfold shiftOutcome; exact aemeasurable_const

lemma kernelCondition_one : KernelCondition (fun _ _ => 1) 1 where
  kernel := isKernel_one
  memLp := by
    have : IsFiniteMeasure (volume.restrict unitSq) := unifLaw_prod ▸ inferInstance
    exact memLp_const _
  pos := one_pos
  lower u _ := by simp

/-- **Under interference HT can win.** The constant graphon `L ≡ 1` and `ℓ(t, w, x) = w (x − 1)`
satisfy Condition 2 and lie in the class `ℱ`. At `π = 1/2` they give `ℛᵢ = −1` and `𝒬ᵢ = 1`, so
[`V^HT = 0 < 1/4 = V^HAJ`](goal). -/
theorem vHT_lt_vHaj_witness :
    KernelCondition (fun _ _ => 1) 1 ∧ IsOutcomeMap 1 shiftOutcome
      ∧ vHT unifLaw (1 / 2) (influenceR shiftOutcome (1 / 2))
          (influenceQ (fun _ _ => 1) shiftOutcome (1 / 2)) = 0
      ∧ vHaj unifLaw (1 / 2) (influenceR shiftOutcome (1 / 2))
          (influenceQ (fun _ _ => 1) shiftOutcome (1 / 2)) = 1 / 4 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hU := uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) (1 / 2) hhalf
  have d1 : ∀ v, outcomeDeriv shiftOutcome v true (1 / 2) = 1 := fun v => by
    have h : HasDerivWithinAt (shiftOutcome v true) 1 (Icc 0 1) (1 / 2) := by
      rw [shiftOutcome_true]
      exact (hasDerivWithinAt_id (1 / 2 : ℝ) (Icc (0 : ℝ) 1)).sub_const 1
    exact h.derivWithin hU
  have d0 : ∀ v, outcomeDeriv shiftOutcome v false (1 / 2) = 0 := fun v => by
    have h : HasDerivWithinAt (shiftOutcome v false) 0 (Icc 0 1) (1 / 2) := by
      rw [shiftOutcome_false]
      exact hasDerivWithinAt_const (1 / 2 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)
    exact h.derivWithin hU
  have hR : influenceR shiftOutcome (1 / 2) = fun _ => -1 := by
    funext u
    simp only [influenceR, shiftOutcome]
    norm_num
  have hQ : influenceQ (fun _ _ => 1) shiftOutcome (1 / 2) = fun _ => 1 := by
    funext u
    simp only [influenceQ, d1, d0]
    simp
  refine ⟨kernelCondition_one, isOutcomeMap_shiftOutcome, ?_, ?_⟩
  · rw [vHT, hR, hQ]
    simp
  · rw [vHaj, hR, hQ]
    have hv : variance (fun _ : ℝ => (-1 : ℝ) + 1) unifLaw = 0 := by
      rw [variance_eq_sub (memLp_const _)]
      simp
    rw [hv]
    simp
    norm_num

end ParkWager

end ExperimentLib
