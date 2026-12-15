module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure

/-!
# The canonical joint distribution of group-sequential statistics

A group-sequential trial looks at its data at information times `0 < t₀ < t₁ < ⋯`. Under the
null hypothesis the standardized statistic at look `k` is `Z_k = B(t_k) / √t_k` for a standard
Brownian motion `B`: a centered Gaussian vector with `Var Z_k = 1` and
`Cov(Z_j, Z_k) = √(t_j / t_k)` for `j ≤ k`. Every boundary of [pocock1977], [obrienfleming1979]
and [landemets1983] is a statement about this one law.

We build it from independent standard normals `ω₀, ω₁, …` (the product measure
`stdNormalSeq` on `ℕ → ℝ`): with increments `Δᵢ = tᵢ - tᵢ₋₁` (and `t₋₁ = 0`),
`B(t_k) = ∑_{i ≤ k} √Δᵢ ωᵢ` (`partialSum`) and `Z_k = B(t_k) / √t_k` (`zStat`). This is the
standardized partial sum of independent normal group means, and its increments are independent
with variances `Δᵢ`, so `(B(t_k))_k` has the finite-dimensional law of Brownian motion. All looks,
for every design, live on the same probability space, and `Z_k` uses only `t₀, …, t_k`.

## Main definitions

* `IsInfoTimes t`: `0 < t 0` and `t` is strictly increasing.
* `prevTime t k`: `t (k - 1)`, with `prevTime t 0 = 0`; `incr t k = t k - prevTime t k`.
* `stdNormalSeq`: the law of an i.i.d. `N(0, 1)` sequence.
* `partialSum t k`, `zStat t k`.

## Main results

* `map_zStat`: each `Z_k` is standard normal.
* `stdNormalSeq_zStat_eq`: `P(Z_k = c) = 0`.
* `exists_zStat_eq`: every sequence of values is `(Z_k(ω))_k` for some `ω`.
* `stdNormalSeq_pos_of_isOpen`: an open set of values of `(Z₀, …, Z_{n-1})` that is reached
  has positive probability (the joint law has full support).
* `zStat_congr`: `Z_k` depends on the times only through `t₀, …, t_k`.

## References

* [pocock1977], [obrienfleming1979], [landemets1983]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal

namespace ExperimentLib.Statistics.Sequential.GroupSequential

/-- Information times: positive and strictly increasing. Looks are numbered from `0`, so look
`k` is at information time `t k`. -/
structure IsInfoTimes (t : ℕ → ℝ) : Prop where
  pos : 0 < t 0
  strictMono : StrictMono t

/-- The previous value of a sequence, with `0` before the first: `prevTime t 0 = 0` and
`prevTime t (k + 1) = t k`. -/
def prevTime (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => t k

/-- The information added at look `k`: `t k - t (k - 1)`, or `t 0` at the first look. -/
def incr (t : ℕ → ℝ) (k : ℕ) : ℝ := t k - prevTime t k

theorem incr_pos {t : ℕ → ℝ} (ht : IsInfoTimes t) (k : ℕ) : 0 < incr t k := by
  cases k with
  | zero => simpa [incr, prevTime] using ht.pos
  | succ k => simpa [incr, prevTime] using ht.strictMono (Nat.lt_succ_self k)

theorem pos_of_isInfoTimes {t : ℕ → ℝ} (ht : IsInfoTimes t) (k : ℕ) : 0 < t k :=
  ht.pos.trans_le (ht.strictMono.monotone (Nat.zero_le k))

/-- Telescoping a shifted sequence: `∑_{i ≤ k} (g i - prevTime g i) = g k`. -/
theorem sum_range_sub_prevTime (g : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range (k + 1), (g i - prevTime g i) = g k := by
  have h := Finset.sum_range_sub (prevTime g) (k + 1)
  simpa [prevTime] using h

/-- The increments add up to the current time. -/
theorem sum_range_incr (t : ℕ → ℝ) (k : ℕ) : ∑ i ∈ range (k + 1), incr t i = t k :=
  sum_range_sub_prevTime t k

theorem prevTime_congr {t t' : ℕ → ℝ} {k : ℕ} (h : ∀ j ≤ k, t j = t' j) :
    prevTime t k = prevTime t' k := by
  cases k with
  | zero => rfl
  | succ k => exact h k (Nat.le_succ k)

/-- The law of an i.i.d. standard normal sequence. -/
noncomputable def stdNormalSeq : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure stdNormalSeq := by
  unfold stdNormalSeq
  infer_instance

/-- `B(t_k) = ∑_{i ≤ k} √Δᵢ ωᵢ`: Brownian motion observed at look `k`. -/
noncomputable def partialSum (t : ℕ → ℝ) (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k + 1), √(incr t i) * ω i

/-- The standardized statistic at look `k`: `Z_k = B(t_k) / √t_k`. -/
noncomputable def zStat (t : ℕ → ℝ) (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  partialSum t k ω / √(t k)

theorem continuous_partialSum (t : ℕ → ℝ) (k : ℕ) : Continuous (partialSum t k) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem continuous_zStat (t : ℕ → ℝ) (k : ℕ) : Continuous (zStat t k) :=
  (continuous_partialSum t k).div_const _

theorem measurable_zStat (t : ℕ → ℝ) (k : ℕ) : Measurable (zStat t k) :=
  (continuous_zStat t k).measurable

/-- `Z_k` depends on the times only through `t₀, …, t_k`. -/
theorem zStat_congr {t t' : ℕ → ℝ} {k : ℕ} (h : ∀ j ≤ k, t j = t' j) :
    zStat t k = zStat t' k := by
  funext ω
  have hinc : ∀ i ∈ range (k + 1), incr t i = incr t' i := fun i hi => by
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [incr, h i hi', prevTime_congr fun j hj => h j (hj.trans hi')]
  simp only [zStat, partialSum, h k le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hinc i hi]

/-- The coefficient of `ωᵢ` in `Z_k`. -/
noncomputable def coef (t : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if i ≤ k then √(incr t i) / √(t k) else 0

/-- `Z_k` as a sum over the first `n > k` coordinates. -/
theorem zStat_eq_sum (t : ℕ → ℝ) {k n : ℕ} (hk : k < n) (ω : ℕ → ℝ) :
    zStat t k ω = ∑ i ∈ range n, coef t k i * ω i := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hk))
    (fun i _ hi => by
      have : ¬ i ≤ k := fun h => hi (Finset.mem_range.2 (Nat.lt_succ_of_le h))
      simp [coef, this])]
  rw [zStat, partialSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [coef, hi', ite_true]
  ring

/-- A linear combination of independent standard normals is normal with variance the sum of
squared coefficients. -/
theorem map_pi_sum_mul {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun v => ∑ i, a i * v i) =
      gaussianReal 0 (∑ i, a i ^ 2).toNNReal := by
  set L : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 a)
  have hcomp : (fun v : ι → ℝ => ∑ i, a i * v i) = L ∘ (WithLp.toLp 2) := by
    funext v
    simp [L, PiLp.inner_apply, mul_comm]
  rw [hcomp, ← Measure.map_map L.continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]

/-- **Each `Z_k` is standard normal** under the canonical law. -/
theorem map_zStat {t : ℕ → ℝ} (ht : IsInfoTimes t) (k : ℕ) :
    stdNormalSeq.map (zStat t k) = gaussianReal 0 1 := by
  set I := Finset.range (k + 1)
  have hfun : zStat t k = (fun v : I → ℝ => ∑ i : I, coef t k i * v i) ∘ I.restrict := by
    funext ω
    rw [zStat_eq_sum t (Nat.lt_succ_self k), Function.comp_apply,
      ← Finset.sum_coe_sort I]
    rfl
  have hsum : ∑ i : I, coef t k i ^ 2 = 1 := by
    rw [Finset.sum_coe_sort I (fun i => coef t k i ^ 2)]
    have htk := pos_of_isInfoTimes ht k
    calc ∑ i ∈ I, coef t k i ^ 2 = ∑ i ∈ I, incr t i / t k := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          simp only [coef, hi', ite_true, div_pow,
            Real.sq_sqrt (incr_pos ht i).le, Real.sq_sqrt htk.le]
      _ = 1 := by rw [← Finset.sum_div, sum_range_incr, div_self htk.ne']
  set G : (I → ℝ) → ℝ := fun v => ∑ i : I, coef t k i * v i
  have hG : Measurable G :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
  have hR : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) := Finset.measurable_restrict I
  rw [hfun, show stdNormalSeq.map (G ∘ I.restrict) = (stdNormalSeq.map I.restrict).map G from
    (Measure.map_map hG hR).symm, stdNormalSeq, Measure.infinitePi_map_restrict,
    map_pi_sum_mul, hsum]
  simp

/-- `P(Z_k = c) = 0`. -/
theorem stdNormalSeq_zStat_eq {t : ℕ → ℝ} (ht : IsInfoTimes t) (k : ℕ) (c : ℝ) :
    stdNormalSeq {ω | zStat t k ω = c} = 0 := by
  have h := (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton c
  rw [← map_zStat ht k, Measure.map_apply (measurable_zStat t k) (measurableSet_singleton c)] at h
  simpa [Set.preimage, Set.mem_singleton_iff] using h

/-- **The statistics can take any values.** For every sequence `z` there is an `ω` with
`Z_k(ω) = z_k` for all `k`. -/
theorem exists_zStat_eq {t : ℕ → ℝ} (ht : IsInfoTimes t) (z : ℕ → ℝ) :
    ∃ ω, ∀ k, zStat t k ω = z k := by
  set g : ℕ → ℝ := fun i => z i * √(t i)
  refine ⟨fun i => (g i - prevTime g i) / √(incr t i), fun k => ?_⟩
  have hps : partialSum t k (fun i => (g i - prevTime g i) / √(incr t i)) = g k := by
    rw [partialSum, ← sum_range_sub_prevTime g k]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.sqrt_pos.2 (incr_pos ht i)
    field_simp
  rw [zStat, hps]
  have := Real.sqrt_pos.2 (pos_of_isInfoTimes ht k)
  simp only [g]
  field_simp

/-- **Full support.** If an open set `U` of values of `(Z₀, …, Z_{n-1})` is reached at some
`ω`, it has positive probability. -/
theorem stdNormalSeq_pos_of_isOpen {t : ℕ → ℝ} {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    (hne : ∃ ω, (fun j : Fin n => zStat t j ω) ∈ U) :
    0 < stdNormalSeq {ω | (fun j : Fin n => zStat t j ω) ∈ U} := by
  set I := Finset.range n
  set G : (I → ℝ) → (Fin n → ℝ) := fun v j => ∑ i : I, coef t j i * v i
  have hG : Continuous G :=
    continuous_pi fun j => continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_apply i)
  have hZ : ∀ ω, (fun j : Fin n => zStat t j ω) = G (I.restrict ω) := fun ω => by
    funext j
    rw [zStat_eq_sum t j.isLt, ← Finset.sum_coe_sort I]
    rfl
  have hset : {ω | (fun j : Fin n => zStat t j ω) ∈ U} = I.restrict ⁻¹' (G ⁻¹' U) := by
    ext ω
    simp [hZ ω]
  have hV : IsOpen (G ⁻¹' U) := hU.preimage hG
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  obtain ⟨ω₀, hω₀⟩ := hne
  rw [hset, ← Measure.map_apply (Finset.measurable_restrict I) hV.measurableSet, stdNormalSeq,
    Measure.infinitePi_map_restrict]
  exact hV.measure_pos _ ⟨I.restrict ω₀, by simpa [hZ ω₀] using hω₀⟩

end ExperimentLib.Statistics.Sequential.GroupSequential
