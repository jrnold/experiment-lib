/-
The DKW inequality (4) of Lindon, Sanden & Shirikian (arXiv:2205.14762v2) for i.i.d. data,
from PaperLib's proof of Massart's inequality.

The paper's fixed-`n` and sequential results take eq. (4) as the hypothesis `DKW μ Fn F`. Here it
is discharged for an i.i.d. real sample: with `X : ℕ → Ω → ℝ` measurable, independent and each of
law `ν`, the empirical distribution functions of the first `n` observations satisfy
`DKW μ Fn (cdf ν)`. Massart's inequality is
`ProbabilityTheory.dvoretzkyKieferWolfowitz_massart` (PaperLib); it holds for every Borel
probability measure on `ℝ`, with atoms, so no continuity of the distribution function is needed.

* `ecdf_eq_empiricalCdfOfFintype`: the local `ecdf` is PaperLib's empirical distribution function
  of the first `n` observations.
* `cdf_unitValued`: a distribution function takes values in `[0, 1]`.
* `dkw_iid` (**eq. (4)**): an i.i.d. sample satisfies `DKW`.
* `band_fail_le_iid`, `measure_diffL_pos_le_of_iid`, `szorenyi_timeUniform_iid`: eqs. (5), Theorem
  3.4 and eq. (18) with the hypothesis discharged.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Witness
public import PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace ExperimentLib
namespace LindonSandenShirikian

/-- The local `ecdf` of the first `n ≥ 1` observations is PaperLib's empirical distribution
function of the sample `(xs 0, …, xs (n−1))`. -/
theorem ecdf_eq_empiricalCdfOfFintype (xs : ℕ → ℝ) (n : ℕ) [NeZero n] (t : ℝ) :
    ecdf xs n t = empiricalCdfOfFintype (fun i : Fin n => xs i) t := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => (Set.Iic t).indicator (1 : ℝ → ℝ) (xs i)) n]
  unfold ecdf
  have hsum : ∑ i ∈ Finset.range n, (Set.Iic t).indicator (1 : ℝ → ℝ) (xs i) =
      (((Finset.range n).filter fun i => xs i ≤ t).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : xs i ≤ t <;> simp [h]
  rw [hsum, div_eq_inv_mul]

/-- A distribution function takes values in `[0, 1]`. -/
theorem cdf_unitValued (ν : Measure ℝ) : UnitValued (cdf ν) :=
  fun t => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}

/-- **Eq. (4) for i.i.d. data** (Massart 1990, via PaperLib). If the observations `X i` are
measurable, mutually independent and each of law `ν`, the empirical distribution functions of the
first `n` observations satisfy the DKW inequality with Massart's constant against `F = cdf ν`.
No continuity of `F` is assumed. -/
theorem dkw_iid (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i, μ.map (X i) = ν) :
    DKW μ (fun n ω => ecdf (fun i => X i ω) n) (cdf ν) := by
  intro n hn ε hε
  have : NeZero n := ⟨by omega⟩
  have hY := dvoretzkyKieferWolfowitz_massart (P := μ) (μ := ν)
    (X := fun i : Fin n => X i) (fun i => hmeas i) (hindep.precomp Fin.val_injective)
    (fun i => hmap i) hε.le
  rw [Fintype.card_fin] at hY
  have hsub : {ω | ¬ Within (ecdf (fun i => X i ω) n) (cdf ν) ε} ⊆
      {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n => X i ω) : Measure ℝ)
          ν} := by
    intro ω hω
    simp only [Within, not_forall, not_le, mem_ofPred_eq] at hω ⊢
    obtain ⟨t, ht⟩ := hω
    rw [ecdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_def] at ht
    exact (ht.trans_le (abs_cdf_sub_le_kolmogorovSmirnovDist _ ν t)).le
  calc μ {ω | ¬ Within (ecdf (fun i => X i ω) n) (cdf ν) ε}
      ≤ μ {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n => X i ω) : Measure ℝ)
          ν} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | ε ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n => X i ω) : Measure ℝ)
          ν}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-2 * n * ε ^ 2)) := ENNReal.ofReal_le_ofReal hY

/-- **Eq. (5) for i.i.d. data.** The band at radius `ε_n(α)` fails with probability at most
`α`. -/
theorem band_fail_le_iid (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i, μ.map (X i) = ν) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    μ {ω | ¬ Within (ecdf (fun i => X i ω) n) (cdf ν) (dkwEps n α)} ≤ ENNReal.ofReal α :=
  band_fail_le (dkw_iid hmeas hindep hmap) hn hα0 hα2

/-- **Theorem 3.4, validity, for i.i.d. arms.** Each arm is an i.i.d. sample (`Xa` of law `νa`,
`Xb` of law `νb`; the arms need not be independent of each other). Under `F_a ≥ F_b`, the test
that rejects when some `d^l(α, x) > 0` has size at most `α`. -/
theorem measure_diffL_pos_le_of_iid {Xa Xb : ℕ → Ω → ℝ} {νa νb : Measure ℝ}
    [IsProbabilityMeasure νa]
    [IsProbabilityMeasure νb] (hma : ∀ i, Measurable (Xa i)) (hia : iIndepFun Xa μ)
    (hla : ∀ i, μ.map (Xa i) = νa) (hmb : ∀ i, Measurable (Xb i)) (hib : iIndepFun Xb μ)
    (hlb : ∀ i, μ.map (Xb i) = νb) (h0 : ∀ x, cdf νb x ≤ cdf νa x) {na nb : ℕ} (hna : 1 ≤ na)
    (hnb : 1 ≤ nb) {α : ℝ} (hα0 : 0 < α) (hα4 : α < 4) :
    μ {ω | ∃ x, 0 < diffL (ecdf (fun i => Xa i ω) na) (ecdf (fun i => Xb i ω) nb)
        (dkwEps na (α / 2)) (dkwEps nb (α / 2)) x} ≤ ENNReal.ofReal α :=
  measure_diffL_pos_le (Fan := fun n ω => ecdf (fun i => Xa i ω) n)
    (Fbn := fun n ω => ecdf (fun i => Xb i ω) n) (dkw_iid hma hia hla) (dkw_iid hmb hib hlb)
    (cdf_unitValued νa) (cdf_unitValued νb) h0 hna hnb hα0 hα4

/-- **Eq. (18) for i.i.d. data.** The radius of Szörényi et al. gives a time-uniform band at
every level `α ∈ (0, 1)`. -/
theorem szorenyi_timeUniform_iid (hmeas : ∀ i, Measurable (X i)) (hindep : iIndepFun X μ)
    (hmap : ∀ i, μ.map (X i) = ν) :
    TimeUniform μ (fun n ω => ecdf (fun i => X i ω) n) (cdf ν) (fun n α => szEps n α) 1 :=
  szorenyi_timeUniform (dkw_iid hmeas hindep hmap)

end LindonSandenShirikian
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LindonSandenShirikian

@[deprecated (since := "2026-12-13")] alias thm34_typeI_iid := measure_diffL_pos_le_of_iid

end ExperimentLib.LindonSandenShirikian
