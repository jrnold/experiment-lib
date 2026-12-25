module

public import ExperimentLib.Statistics.Sequential.GroupSequential.Boundary
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Data and Brownian motion have the canonical group-sequential law

`Canonical.lean` states every boundary for one probability space, the product measure
`stdNormalSeq`. This file connects it to the objects the papers write about: any sequence of
independent normal group statistics, and Brownian motion at the information times.

## Main results

* `map_eq_stdNormalSeq`: any independent standard normal sequence has law `stdNormalSeq`.
* `map_brownian_eq`: for a (pre-)Brownian motion `W`, the sequence `(W(t_k))_k` has the law of
  `(partialSum t k)_k`.

## References

* [pocock1977], [obrienfleming1979], [landemets1983]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace ExperimentLib.Statistics.Sequential.GroupSequential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Any sequence of independent standard normal variables, on any probability space, has the
canonical law `stdNormalSeq`. -/
theorem map_eq_stdNormalSeq [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} (hU : iIndepFun U P)
    (hlaw : ∀ i, HasLaw (U i) (gaussianReal 0 1) P) :
    P.map (fun x i => U i x) = stdNormalSeq := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun i => (hlaw i).aemeasurable).1 hU,
    stdNormalSeq]
  congr 1
  funext i
  exact (hlaw i).map_eq

theorem prevTime_nonneg {t : ℕ → ℝ} (ht : IsInfoTimes t) (k : ℕ) : 0 ≤ prevTime t k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (pos_of_isInfoTimes ht k).le

theorem monotone_prevTime {t : ℕ → ℝ} (ht : IsInfoTimes t) : Monotone (prevTime t) :=
  monotone_nat_of_le_succ fun k => sub_nonneg.1 (incr_pos ht k).le

/-- **Brownian motion at the looks.** If `W` has the finite-dimensional laws of Brownian motion,
then `(W(t_0), W(t_1), …)` has the law of `(partialSum t 0, partialSum t 1, …)`. -/
theorem map_brownian_eq {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {t : ℕ → ℝ}
    (ht : IsInfoTimes t) :
    P.map (fun x k => W (t k).toNNReal x) = stdNormalSeq.map (fun ω k => partialSum t k ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  set s : ℕ → ℝ≥0 := fun k => (prevTime t k).toNNReal
  have hs : Monotone s := fun i j hij => Real.toNNReal_le_toNNReal (monotone_prevTime ht hij)
  set U : ℕ → Ω → ℝ := fun i x => (√(incr t i))⁻¹ * (W (s (i + 1)) x - W (s i) x)
  have hind : iIndepFun U P :=
    (hW.hasIndepIncrements.nat hs).comp (fun i y => (√(incr t i))⁻¹ * y) fun i => by fun_prop
  have hlaw : ∀ i, HasLaw (U i) (gaussianReal 0 1) P := fun i => by
    have h := gaussianReal_const_mul (hW.hasLaw_sub (s (i + 1)) (s i)) (√(incr t i))⁻¹
    have hi := incr_pos ht i
    have hvar : NNReal.mk ((√(incr t i))⁻¹ ^ 2) (sq_nonneg _) *
        nnDist (s (i + 1)).val (s i).val = 1 := by
      apply NNReal.eq
      have h1 : ((s (i + 1) : ℝ≥0) : ℝ) = t i :=
        Real.coe_toNNReal _ (pos_of_isInfoTimes ht i).le
      have h2 : ((s i : ℝ≥0) : ℝ) = prevTime t i := Real.coe_toNNReal _ (prevTime_nonneg ht i)
      have h3 : |t i - prevTime t i| = incr t i := abs_of_pos hi
      push_cast
      rw [Real.dist_eq]
      change (√(incr t i))⁻¹ ^ 2 * |((s (i + 1) : ℝ≥0) : ℝ) - ((s i : ℝ≥0) : ℝ)| = 1
      rw [h1, h2, h3, inv_pow, Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
    rw [mul_zero, hvar] at h
    exact h
  have h_ae : (fun x k => W (t k).toNNReal x) =ᵐ[P]
      (fun ω k => partialSum t k ω) ∘ fun x i => U i x := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with x hx
    funext k
    have hterm : ∀ i ∈ range (k + 1), √(incr t i) * U i x = W (s (i + 1)) x - W (s i) x :=
      fun i _ => by
        have := (Real.sqrt_pos.2 (incr_pos ht i)).ne'
        simp only [U]
        field_simp
    have hs0 : s 0 = 0 := by simp [s, prevTime]
    simp only [Function.comp_apply, partialSum]
    rw [sum_congr rfl hterm, sum_range_sub (fun i => W (s i) x), hs0, hx, sub_zero]
    rfl
  have hmeas : Measurable fun (ω : ℕ → ℝ) (k : ℕ) => partialSum t k ω :=
    Measurable.of_eval fun k => (continuous_partialSum t k).measurable
  have hUm : AEMeasurable (fun x i => U i x) P :=
    AEMeasurable.of_eval fun i => (hlaw i).aemeasurable
  rw [Measure.map_congr h_ae, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hUm,
    map_eq_stdNormalSeq hind hlaw]

end ExperimentLib.Statistics.Sequential.GroupSequential
