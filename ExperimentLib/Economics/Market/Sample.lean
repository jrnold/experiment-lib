module

public import ExperimentLib.Economics.Market.LimitEquilibrium
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Concentration.Hoeffding

/-!
# Markets sampled from a population of items

`t` items are drawn independently from the supply `μ` of a limit market and sold with supply `1/t`
each. The sampled market is a market on `Fin t` with `1/t` times the counting measure, so the
results on markets over a measure space apply to every sample. Averages over the sample concentrate
around population means by Hoeffding's inequality.

## Main definitions

* `sampleSupply`, `sampleValue`: the sampled market.
* `IsIIDSample`: items drawn independently from `μ`.

## Main results

* `meanTopBid_sample`: the revenue of the sampled market as an average.
* `IsIIDSample.measureReal_le`, `IsIIDSample.measureReal_abs_le`: Hoeffding's inequality.
* `IsIIDSample.integral_average_sub_sq_le`: the mean squared error of a sample average.
* `IsIIDSample.measureReal_compl_means_le`: all buyers' average values are near their means.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Lemma EC.4.
-/

open Finset MeasureTheory ProbabilityTheory

@[expose] public section

namespace ExperimentLib.Economics

variable {ι Θ Ω : Type*} {t : ℕ}

/-- [Supply `1/t` for each of `t` items](goal). -/
noncomputable def sampleSupply (t : ℕ) : Measure (Fin t) :=
  ENNReal.ofReal (1 / t) • Measure.count

/-- [The values of the sampled items](goal). -/
def sampleValue (v : ι → Θ → ℝ) (s : Fin t → Θ) : ι → Fin t → ℝ := fun i τ => v i (s τ)

theorem integral_sampleSupply (f : Fin t → ℝ) :
    ∫ τ, f τ ∂(sampleSupply t) = (t : ℝ)⁻¹ * ∑ τ, f τ := by
  rw [sampleSupply, integral_smul_count (by positivity), one_div]

theorem ae_sampleSupply_iff [NeZero t] {P : Fin t → Prop} :
    (∀ᵐ τ ∂(sampleSupply t), P τ) ↔ ∀ τ, P τ :=
  ae_smul_count_iff (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos t)))

instance : IsFiniteMeasure (sampleSupply t) := Measure.smul_finite _ ENNReal.ofReal_ne_top

instance [NeZero t] : IsProbabilityMeasure (sampleSupply t) where
  measure_univ := by
    have ht : (0 : ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
    rw [sampleSupply, _root_.smul_apply, Measure.count_apply_finite _ Set.finite_univ, smul_eq_mul]
    simp only [Set.Finite.toFinset_univ, card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast t, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel ht.ne', ENNReal.ofReal_one]

variable [MeasurableSpace Θ] {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ}

theorem IsBoundedValuation.sample (hv : IsBoundedValuation v V) (s : Fin t → Θ) :
    IsBoundedValuation (sampleValue v s) V :=
  ⟨fun _ => Measurable.of_discrete, fun i τ => hv.nonneg i (s τ), fun i τ => hv.le i (s τ)⟩

omit [MeasurableSpace Θ] in
/-- [Revenue in the sampled market is an average over its items](goal). -/
theorem meanTopBid_sample [Fintype ι] [Nonempty ι] (s : Fin t → Θ) (β : ι → ℝ) :
    meanTopBid (sampleSupply t) (sampleValue v s) β =
      (t : ℝ)⁻¹ * ∑ τ, topBid β (v · (s τ)) := integral_sampleSupply _

variable [MeasurableSpace Ω] {P : Measure Ω} {κ : Type*}

/-- [The probability of an event is at least one minus that of its complement](goal), measurable or
not. -/
theorem one_sub_le_measureReal_of_compl_le [IsProbabilityMeasure P] {A : Set Ω} {r : ℝ}
    (h : P.real Aᶜ ≤ r) : 1 - r ≤ P.real A := by
  have h1 := measureReal_union_le (μ := P) A Aᶜ
  rw [Set.union_compl_self, probReal_univ] at h1
  linarith

/-- [The items `θ τ` are independent draws from `μ`](goal). -/
structure IsIIDSample (P : Measure Ω) (μ : Measure Θ) (θ : κ → Ω → Θ) : Prop where
  measurable : ∀ τ, Measurable (θ τ)
  indep : iIndepFun θ P
  law : ∀ τ, P.map (θ τ) = μ

namespace IsIIDSample

theorem isProbabilityMeasure {θ : κ → Ω → Θ} (h : IsIIDSample P μ θ) : IsProbabilityMeasure P :=
  h.indep.isProbabilityMeasure

theorem isProbabilityMeasure' [Nonempty κ] {θ : κ → Ω → Θ} (h : IsIIDSample P μ θ) :
    IsProbabilityMeasure μ := by
  have := h.isProbabilityMeasure
  obtain ⟨τ⟩ := ‹Nonempty κ›
  rw [← h.law τ]
  exact (Measure.isProbabilityMeasure_map_iff (h.measurable τ).aemeasurable).mpr this

/-- [A subfamily of an independent sample is one](goal). -/
theorem comp {κ' : Type*} {θ : κ → Ω → Θ} (h : IsIIDSample P μ θ) {f : κ' → κ}
    (hf : Function.Injective f) : IsIIDSample P μ fun τ => θ (f τ) :=
  ⟨fun τ => h.measurable (f τ), h.indep.precomp hf, fun τ => h.law (f τ)⟩

theorem integral_comp {θ : κ → Ω → Θ} (h : IsIIDSample P μ θ) {g : Θ → ℝ} (hg : Measurable g)
    (τ : κ) : ∫ ω, g (θ τ ω) ∂P = ∫ x, g x ∂μ := by
  rw [← h.law τ, integral_map (h.measurable τ).aemeasurable hg.aestronglyMeasurable]

variable {θ : Fin t → Ω → Θ} {g : Θ → ℝ} {a b r : ℝ}

private theorem sum_sub_eq [NeZero t] (h : IsIIDSample P μ θ) (hg : Measurable g) (ω : Ω) :
    (t : ℝ)⁻¹ * ∑ τ, (g (θ τ ω) - ∫ ω', g (θ τ ω') ∂P) =
      (t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - ∫ x, g x ∂μ := by
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  simp only [h.integral_comp hg, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Hoeffding's inequality for the sampled market.** For [independent draws](hyp:h) and [a
function with values in `[a, b]`](hyp:hg,hab,hmem), [the sample average exceeds the mean by `r` or
more with probability at most `exp (-2 t r² / (b - a)²)`](goal). -/
theorem measureReal_le [NeZero t] (h : IsIIDSample P μ θ) (hg : Measurable g) (hab : a ≤ b)
    (hmem : ∀ x, g x ∈ Set.Icc a b) (hr : 0 ≤ r) :
    P.real {ω | r ≤ (t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - ∫ x, g x ∂μ} ≤
      Real.exp (-2 * t * r ^ 2 / (b - a) ^ 2) := by
  have := hoeffding_empiricalMean_ge_le (P := P) (Z := fun τ ω => g (θ τ ω))
    (h.indep.comp (fun _ => g) fun _ => hg) (fun τ => (hg.comp (h.measurable τ)).aemeasurable)
    (fun τ => ae_of_all _ fun ω => hmem _) hab hr
  simpa only [h.sum_sub_eq hg] using this

/-- **Hoeffding's inequality, two sides.** -/
theorem measureReal_abs_le [NeZero t] (h : IsIIDSample P μ θ) (hg : Measurable g) (hab : a ≤ b)
    (hmem : ∀ x, g x ∈ Set.Icc a b) (hr : 0 ≤ r) :
    P.real {ω | r ≤ |(t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - ∫ x, g x ∂μ|} ≤
      2 * Real.exp (-2 * t * r ^ 2 / (b - a) ^ 2) := by
  have := hoeffding_empiricalMean_abs_ge_le (P := P)
    (Z := fun τ ω => g (θ τ ω))
    (h.indep.comp (fun _ => g) fun _ => hg) (fun τ => (hg.comp (h.measurable τ)).aemeasurable)
    (fun τ => ae_of_all _ fun ω => hmem _) hab hr
  simpa only [h.sum_sub_eq hg] using this

theorem measurable_average (h : IsIIDSample P μ θ) (hg : Measurable g) :
    Measurable fun ω => (t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) :=
  (Finset.measurable_fun_sum _ fun τ _ => hg.comp (h.measurable τ)).const_mul _

/-- **Lemma EC.4(i), the event.** Let [the sample be independent draws](hyp:h), [the values lie in
`[0, V]`](hyp:hv) with [`V > 0`](hyp:hV), and [every mean value be `1`](hyp:hm). If [`t ≥ 2 V² log
(2 n / η)`](hyp:ht) with [`η > 0`](hyp:hη), then [with probability at most `η` some buyer's average
value lies outside `[1/2, 2]`](goal). -/
theorem measureReal_compl_means_le [Fintype ι] [Nonempty ι] [NeZero t] (h : IsIIDSample P μ θ)
    (hv : IsBoundedValuation v V) (hV : 0 < V) (hm : ∀ i, ∫ x, v i x ∂μ = 1) {η : ℝ} (hη : 0 < η)
    (ht : 2 * V ^ 2 * Real.log (2 * Fintype.card ι / η) ≤ t) :
    P.real {ω | ∀ i, 1 / 2 ≤ (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ∧
      (t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) ≤ 2}ᶜ ≤ η := by
  have := h.isProbabilityMeasure
  set A : ι → Set Ω := fun i => {ω | 1 / 2 ≤ |(t : ℝ)⁻¹ * ∑ τ, v i (θ τ ω) - ∫ x, v i x ∂μ|}
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : 2 * Real.exp (-2 * t * (1 / 2) ^ 2 / (V - 0) ^ 2) ≤ η / Fintype.card ι := by
    have h1 : Real.log (2 * Fintype.card ι / η) ≤ t / (2 * V ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : Real.exp (-2 * t * (1 / 2) ^ 2 / (V - 0) ^ 2) ≤ η / (2 * Fintype.card ι) := by
      have e : -2 * (t : ℝ) * (1 / 2) ^ 2 / (V - 0) ^ 2 = -(t / (2 * V ^ 2)) := by
        rw [sub_zero]; field_simp
      rw [e, show η / (2 * Fintype.card ι) = Real.exp (-Real.log (2 * Fintype.card ι / η)) by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
      exact Real.exp_le_exp.mpr (neg_le_neg h1)
    calc _ ≤ 2 * (η / (2 * Fintype.card ι)) := by gcongr
      _ = _ := by field_simp
  calc _ ≤ P.real (⋃ i, A i) := by
        refine measureReal_mono fun ω hω => ?_
        rw [Set.mem_iUnion]
        by_contra hcon
        push Not at hcon
        refine hω ?_
        rw [Set.mem_ofPred_eq]
        intro i
        have h1 := hcon i
        simp only [A, Set.mem_ofPred_eq, not_le, hm] at h1
        have := abs_lt.mp h1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    _ ≤ ∑ i, P.real (A i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, η / Fintype.card ι := sum_le_sum fun i _ =>
        (h.measureReal_abs_le (hv.measurable i) hV.le
          (fun x => ⟨hv.nonneg i x, hv.le i x⟩) (by norm_num)).trans hexp
    _ = η := by simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp

/-- [What holds for almost every item holds for every sampled item, almost surely](goal). -/
theorem ae_all [Countable κ] {θ : κ → Ω → Θ} (h : IsIIDSample P μ θ) {p : Θ → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ ω ∂P, ∀ τ, p (θ τ ω) := by
  refine ae_all_iff.mpr fun τ => ?_
  rw [← h.law τ] at hp
  exact ae_of_ae_map (h.measurable τ).aemeasurable hp

/-- **Mean squared error of a sample average.** For [independent draws](hyp:h) and [a
square-integrable `g`](hyp:hg), [`E (avg g - ∫ g dμ)² ≤ (∫ g² dμ) / t`](goal). -/
theorem integral_average_sub_sq_le [NeZero t] (h : IsIIDSample P μ θ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ((t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - ∫ x, g x ∂μ) ^ 2) P ∧
      ∫ ω, ((t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) - ∫ x, g x ∂μ) ^ 2 ∂P ≤ (∫ x, g x ^ 2 ∂μ) / t := by
  have := h.isProbabilityMeasure
  have := h.isProbabilityMeasure'
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  have hgm : ∀ τ, AEStronglyMeasurable g (P.map (θ τ)) := fun τ => by
    rw [h.law τ]; exact hg.aestronglyMeasurable
  have hm : ∀ τ, MemLp (fun ω => g (θ τ ω)) 2 P := fun τ => by
    have : MemLp g 2 (P.map (θ τ)) := by rwa [h.law τ]
    exact this.comp_of_map (h.measurable τ).aemeasurable
  have hi : ∀ τ, ∫ ω, g (θ τ ω) ∂P = ∫ x, g x ∂μ := fun τ => by
    rw [← integral_map (h.measurable τ).aemeasurable (hgm τ), h.law τ]
  have hi2 : ∀ τ, ∫ ω, g (θ τ ω) ^ 2 ∂P = ∫ x, g x ^ 2 ∂μ := fun τ => by
    rw [← integral_map (f := fun x => g x ^ 2) (h.measurable τ).aemeasurable ((hgm τ).pow 2),
      h.law τ]
  have hind : Set.Pairwise (univ : Finset (Fin t))
      fun σ τ => IndepFun (fun ω => g (θ σ ω)) (fun ω => g (θ τ ω)) P := fun σ _ τ _ hst =>
    (h.indep.comp₀ (fun _ => g) (fun τ => (h.measurable τ).aemeasurable)
      fun τ => (hgm τ).aemeasurable).indepFun hst
  set A : Ω → ℝ := fun ω => (t : ℝ)⁻¹ * ∑ τ, g (θ τ ω) with hA
  have hAm : MemLp A 2 P := (memLp_finsetSum _ fun τ _ => hm τ).const_mul _
  have hAi : ∫ ω, A ω ∂P = ∫ x, g x ∂μ := by
    simp only [hA]
    rw [integral_const_mul, integral_finsetSum _ fun τ _ => (hm τ).integrable one_le_two]
    simp only [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨(hAm.sub (memLp_const _)).integrable_sq, ?_⟩
  have hvar : ∫ ω, (A ω - ∫ x, g x ∂μ) ^ 2 ∂P = Var[A; P] := by
    rw [variance_eq_integral hAm.aestronglyMeasurable.aemeasurable, hAi]
  have hsum : Var[fun ω => ∑ τ, g (θ τ ω); P] = ∑ τ, Var[fun ω => g (θ τ ω); P] := by
    have := IndepFun.variance_sum (fun τ _ => hm τ) hind
    rw [← this]
    congr 1
    funext ω
    simp
  rw [hvar, hA, variance_const_mul, hsum]
  calc _ ≤ (t : ℝ)⁻¹ ^ 2 * ∑ _τ : Fin t, ∫ x, g x ^ 2 ∂μ := by
        gcongr with τ _
        refine (variance_le_expectation_sq (hm τ).aestronglyMeasurable).trans_eq ?_
        simpa using hi2 τ
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end IsIIDSample

/-- [The coordinates of a product measure are an independent sample](goal), so samples of every size
exist. -/
theorem isIIDSample_pi [Fintype κ] [IsProbabilityMeasure μ] :
    IsIIDSample (Measure.pi fun _ : κ => μ) μ fun τ (s : κ → Θ) => s τ where
  measurable τ := measurable_pi_apply τ
  indep := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  law τ := (measurePreserving_eval (fun _ => μ) τ).map_eq

end ExperimentLib.Economics
