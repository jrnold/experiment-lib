module

public import ExperimentLib.Papers.LiaoKroerInference.Concentration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Liao and Kroer (2024), Section 3.3: observed Nash welfare is biased downward

The log Nash welfare of a sample of `t` items is the minimum of an average, up to a constant. Its
mean is therefore at most the population value, and grows with `t`.

## Main definitions

* `IsSampleNashWelfare`: `r` is the log Nash welfare of an equilibrium of the sampled market.

## Main results

* `integral_sampleNashWelfare_le`: the bias is nonpositive.
* `integral_sampleNashWelfare_mono`: the mean is monotone in the number of items.

## References

* [liao2024statistical] Liao and Kroer, "Statistical Inference and A/B Testing in Fisher Markets
  and Paced Auctions" (arXiv:2406.15522), Section 3.3.
-/

open Finset MeasureTheory ProbabilityTheory

@[expose] public section

namespace ExperimentLib.LiaoKroerInference

open Economics

variable {ι Θ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Θ]
  {μ : Measure Θ} {v : ι → Θ → ℝ} {V : ℝ} {b β : ι → ℝ} {x : ι → Θ → ℝ} {t : ℕ}

/-- [`r` is the log Nash welfare of an equilibrium of the market with items `s`](goal). -/
def IsSampleNashWelfare (v : ι → Θ → ℝ) (b : ι → ℝ) (s : Fin t → Θ) (r : ℝ) : Prop :=
  ∃ β x, IsLimitLFM (sampleSupply t) (sampleValue v s) b β x ∧
    r = logNashWelfare b (meanUtility (sampleSupply t) (sampleValue v s) x)

/-- [Observed log Nash welfare is at most `H_t(β)` plus a constant](goal), for every positive
`β`. -/
theorem IsSampleNashWelfare.le (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i)
    {s : Fin t → Θ} {r : ℝ} (h : IsSampleNashWelfare v b s r) (hβ : ∀ i, 0 < β i) :
    r ≤ sampleDual v b s β + ∑ i, (b i * Real.log (b i) - b i) := by
  obtain ⟨β', x', h1, rfl⟩ := h
  rw [logNashWelfare, h1.sum_mul_log_utility (hv.sample s) hb]
  gcongr
  exact h1.dualObjective_le (hv.sample s) hb hβ

/-- **Section 3.3, negative bias.** Let [`F s` be the log Nash welfare of the market with items
`s`](hyp:hF), for almost every sample of `t` independent items, with [a finite mean](hyp:hFi). Then
[its mean is at most the log Nash welfare of the population](goal). -/
theorem integral_sampleNashWelfare_le [NeZero t] [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) (h : IsLimitLFM μ v b β x)
    {F : (Fin t → Θ) → ℝ} (hF : ∀ᵐ s ∂(Measure.pi fun _ => μ), IsSampleNashWelfare v b s (F s))
    (hFi : Integrable F (Measure.pi fun _ => μ)) :
    ∫ s, F s ∂(Measure.pi fun _ => μ) ≤ logNashWelfare b (meanUtility μ v x) := by
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  have hm := fun τ : Fin t => measurePreserving_eval (fun _ : Fin t => μ) τ
  have hi : ∀ τ : Fin t, Integrable (fun s : Fin t → Θ => topBid β (v · (s τ)))
      (Measure.pi fun _ => μ) := fun τ => (hm τ).integrable_comp_of_integrable
    (integrable_topBid hv β)
  have he : ∀ τ : Fin t, ∫ s : Fin t → Θ, topBid β (v · (s τ)) ∂(Measure.pi fun _ => μ) =
      meanTopBid μ v β := fun τ => by
    have := integral_map (hm τ).aemeasurable (f := fun ξ => topBid β (v · ξ))
      (measurable_topBid hv β).aestronglyMeasurable
    rw [(hm τ).map_eq] at this
    exact this.symm
  have hi2 : Integrable (fun s : Fin t → Θ => sampleDual v b s β) (Measure.pi fun _ => μ) := by
    simp only [sampleDual, dualObjective, meanTopBid_sample]
    exact ((integrable_finsetSum _ fun τ _ => hi τ).const_mul _).sub (integrable_const _)
  calc _ ≤ ∫ s, (sampleDual v b s β + ∑ i, (b i * Real.log (b i) - b i))
          ∂(Measure.pi fun _ : Fin t => μ) :=
        integral_mono_ae hFi (hi2.add (integrable_const _))
          (hF.mono fun s hs => hs.le hv hb h.beta_pos)
    _ = _ := by
        rw [integral_add hi2 (integrable_const _), logNashWelfare, h.sum_mul_log_utility hv hb]
        congr 1
        · simp only [sampleDual, dualObjective, meanTopBid_sample]
          rw [integral_sub ((integrable_finsetSum _ fun τ _ => hi τ).const_mul _)
            (integrable_const _), integral_const_mul, integral_finsetSum _ fun τ _ => hi τ]
          simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
            probReal_univ, one_smul]
          field_simp
        · simp

omit [MeasurableSpace Θ] in
/-- [A sample average of `t + 1` terms is the average of its leave-one-out averages](goal). -/
theorem average_leaveOneOut [NeZero t] (f : Fin (t + 1) → ℝ) :
    ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (t + 1), (t : ℝ)⁻¹ * ∑ τ : Fin t, f (j.succAbove τ) =
      ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ τ, f τ := by
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  have h1 : ∀ j : Fin (t + 1), ∑ τ : Fin t, f (j.succAbove τ) = ∑ τ, f τ - f j := fun j => by
    rw [Fin.sum_univ_succAbove f j]; ring
  congr 1
  simp only [h1]
  rw [← mul_sum, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Section 3.3, monotonicity.** With `F` and `F'` [the log Nash welfare of the markets with `t`
and `t + 1` independent items](hyp:hF,hF') and [finite means](hyp:hFi,hFi'), [the mean does not
decrease from `t` to `t + 1`](goal). -/
theorem integral_sampleNashWelfare_mono [NeZero t] [IsProbabilityMeasure μ]
    (hv : IsBoundedValuation v V) (hb : ∀ i, 0 < b i) {F : (Fin t → Θ) → ℝ}
    {F' : (Fin (t + 1) → Θ) → ℝ}
    (hF : ∀ᵐ s ∂(Measure.pi fun _ => μ), IsSampleNashWelfare v b s (F s))
    (hF' : ∀ᵐ s ∂(Measure.pi fun _ => μ), IsSampleNashWelfare v b s (F' s))
    (hFi : Integrable F (Measure.pi fun _ => μ)) (hFi' : Integrable F' (Measure.pi fun _ => μ)) :
    ∫ s, F s ∂(Measure.pi fun _ => μ) ≤ ∫ s, F' s ∂(Measure.pi fun _ => μ) := by
  have ht1 : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.succ_ne_zero
  -- dropping item `j` leaves a sample of `t` items
  have hm : ∀ j : Fin (t + 1), MeasurePreserving (fun (s : Fin (t + 1) → Θ) (τ : Fin t) =>
      s (j.succAbove τ)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := fun j =>
    measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ => μ) j)
  have hi : ∀ j : Fin (t + 1), Integrable (fun s : Fin (t + 1) → Θ =>
      F fun τ => s (j.succAbove τ)) (Measure.pi fun _ => μ) := fun j =>
    (hm j).integrable_comp_of_integrable hFi
  have he : ∀ j : Fin (t + 1), ∫ s : Fin (t + 1) → Θ, F (fun τ => s (j.succAbove τ))
      ∂(Measure.pi fun _ => μ) = ∫ s, F s ∂(Measure.pi fun _ => μ) := fun j => by
    have := integral_map (hm j).aemeasurable (f := F)
      (by rw [(hm j).map_eq]; exact hFi.aestronglyMeasurable)
    rw [(hm j).map_eq] at this
    exact this.symm
  calc _ = ∫ s : Fin (t + 1) → Θ, ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (t + 1),
          F (fun τ => s (j.succAbove τ))
          ∂(Measure.pi fun _ => μ) := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
        simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ _ := by
        refine integral_mono_ae ((integrable_finsetSum _ fun j _ => hi j).const_mul _) hFi' ?_
        filter_upwards [hF', ae_all_iff.mpr fun j => (hm j).quasiMeasurePreserving.ae hF]
          with s ⟨β', x', h1, h2⟩ h3
        rw [h2, logNashWelfare, h1.sum_mul_log_utility (hv.sample s) hb]
        set K := ∑ i, (b i * Real.log (b i) - b i)
        calc _ ≤ ((t + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (t + 1),
              (sampleDual v b (fun τ => s (j.succAbove τ)) β' + K) := by
              gcongr with j _
              exact (h3 j).le hv hb h1.beta_pos
          _ = _ := by
              simp only [sampleDual, dualObjective, meanTopBid_sample]
              rw [← average_leaveOneOut fun τ => topBid β' (v · (s τ))]
              simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              field_simp

end ExperimentLib.LiaoKroerInference
