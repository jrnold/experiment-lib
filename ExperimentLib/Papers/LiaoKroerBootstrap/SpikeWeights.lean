module

public import ExperimentLib.Papers.LiaoKroerBootstrap.HessianExample
public import ExperimentLib.Statistics.Resampling.IndependentWeights

/-!
# Examples of exchangeable weights

One item, chosen at random, has the weight `1 + c √t`, and the others share the rest. These weights
satisfy every condition of Definition 5 of Liao and Kroer when its moment condition is read
separately for each sample size, but their moments of order above two are not bounded over the
sample size. The bootstrap then sees one item only, and its limit is not normal.

## Main definitions

* `spikeWeight`, `spikeWeights`: the weights and their law.

## Main results

* `isExchangeableWeights_spike`: conditions (1), (2), and (4) and all moments, for each `t`.
* `not_hasUniformWeightMoment_spike`: no uniform bound on a moment of order above two.
* `uniform_weights_witness`: Example 4 applied to uniform draws.

## References

* [liao2024bootstrapping] Liao and Kroer, "Bootstrapping Fisher Market Equilibrium and First-Price
  Pacing Equilibrium" (arXiv:2402.02303), Definition 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ExperimentLib.LiaoKroerBootstrap

open ExperimentLib.Statistics.Resampling

/-- [Weight `1 + c √t` on the first item and `1 - c √t / (t - 1)` on the others](goal), or `1` on
every item while the latter is negative. -/
noncomputable def spikeWeight (c : ℝ) (t : ℕ) (τ : Fin t) : ℝ :=
  if 2 ≤ t ∧ c * √t ≤ t - 1 then
    if (τ : ℕ) = 0 then 1 + c * √t else 1 - c * √t / (t - 1)
  else 1

/-- The [law of the spike weights in random order](goal). -/
noncomputable def spikeWeights (c : ℝ) (t : ℕ) : Measure (Fin t → ℝ) :=
  permutedWeights (spikeWeight c t)

instance (c : ℝ) (t : ℕ) : IsProbabilityMeasure (spikeWeights c t) := by
  unfold spikeWeights permutedWeights; infer_instance

variable {c : ℝ} {t : ℕ}

theorem eventually_spike (c : ℝ) : ∀ᶠ t : ℕ in atTop, 2 ≤ t ∧ c * √t ≤ t - 1 := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + 1) ^ 2)] with t h2 h3
  refine ⟨h2, ?_⟩
  have h4 : |c| + 1 ≤ √(t : ℝ) := Real.le_sqrt_of_sq_le h3
  have h5 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
  have h6 := le_abs_self c
  nlinarith [abs_nonneg c, Real.sqrt_nonneg (t : ℝ)]

theorem spikeWeight_nonneg (hc : 0 ≤ c) (τ : Fin t) : 0 ≤ spikeWeight c t τ := by
  rw [spikeWeight]
  split_ifs with h h0
  · positivity
  · have h2 : (2 : ℝ) ≤ t := by exact_mod_cast h.1
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h.2
  · exact zero_le_one

theorem sum_spikeWeight (h : 2 ≤ t ∧ c * √t ≤ t - 1) (f : ℝ → ℝ) :
    ∑ τ, f (spikeWeight c t τ) =
      f (1 + c * √t) + (t - 1) * f (1 - c * √t / (t - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp only [spikeWeight, ite_eq_left h, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_true,
    ite_false, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring_nf

/-- **The spike weights satisfy Definition 5 for each sample size.** For [`c > 0`](hyp:hc) [they are
exchangeable, nonnegative, and sum to `t`, their average squared deviation from `1` converges to
`c²`, and each weight has finite moments of every order](goal). -/
theorem isExchangeableWeights_spike (hc : 0 < c) :
    IsExchangeableWeights (spikeWeights c) c ∧ ∀ p > 0, HasWeightMoment (spikeWeights c) p := by
  have hsum : ∀ (t : ℕ) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin t)),
      ∑ τ, f ((spikeWeight c t ∘ σ) τ) = ∑ τ, f (spikeWeight c t τ) := fun t f σ =>
    Equiv.sum_comp σ fun τ => f (spikeWeight c t τ)
  refine ⟨⟨fun t => inferInstance, fun t σ => permutedWeights_exchangeable _ σ, fun t => ?_,
    fun t => ?_, fun ε hε => ?_, hc⟩, fun p hp t τ => ?_⟩
  · exact ae_empirical _ fun σ τ => spikeWeight_nonneg hc.le _
  · refine ae_empirical _ fun σ => ?_
    rw [hsum t (fun x => x) σ]
    by_cases h : 2 ≤ t ∧ c * √t ≤ t - 1
    · rw [sum_spikeWeight h fun x => x]
      have h2 : (2 : ℝ) ≤ t := by exact_mod_cast h.1
      have h3 : (t : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    · simp [spikeWeight, h]
  · have hlim : Tendsto (fun t : ℕ => c ^ 2 + c ^ 2 * ((t : ℝ) - 1)⁻¹) atTop (𝓝 (c ^ 2)) := by
      have h1 : Tendsto (fun t : ℕ => (t : ℝ) - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using (h1.inv_tendsto_atTop.const_mul (c ^ 2)).const_add (c ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε, eventually_spike c] with t h2 ht
    refine (measure_mono_null (t := {w | ¬|(t : ℝ)⁻¹ * ∑ τ, (w τ - 1) ^ 2 - c ^ 2| < ε})
      (fun w hw => not_lt.mpr hw) ?_).symm
    refine ae_iff.mp (ae_empirical _ fun σ => ?_)
    have h3 : (2 : ℝ) ≤ t := by exact_mod_cast ht.1
    have h4 : (t : ℝ) - 1 ≠ 0 := by linarith
    have h6 : (t : ℝ) ≠ 0 := by linarith
    have h7 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
    rw [hsum t (fun x => (x - 1) ^ 2) σ, sum_spikeWeight ht fun x => (x - 1) ^ 2]
    rw [Real.dist_eq] at h2
    have h5 : (t : ℝ)⁻¹ * ((1 + c * √t - 1) ^ 2 +
        (t - 1) * (1 - c * √t / (t - 1) - 1) ^ 2) = c ^ 2 + c ^ 2 * ((t : ℝ) - 1)⁻¹ := by
      have e1 : (1 + c * √(t : ℝ) - 1) ^ 2 = c ^ 2 * t := by
        rw [add_sub_cancel_left, mul_pow, h7]
      have e2 : (1 - c * √(t : ℝ) / (t - 1) - 1) ^ 2 = c ^ 2 * t / (t - 1) ^ 2 := by
        rw [sub_sub_cancel_left, neg_sq, div_pow, mul_pow, h7]
      rw [e1, e2]
      field_simp
    rw [h5]
    exact h2
  · refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
      (∑ σ, |spikeWeight c t σ| ^ p)) (ae_empirical _ fun σ => ENNReal.ofReal_le_ofReal ?_)) ?_
    · exact single_le_sum (f := fun σ => |spikeWeight c t σ| ^ p) (fun _ _ => by positivity)
        (mem_univ (σ τ))
    · rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top

/-- **The moments of the spike weights are not uniformly bounded.** For [`c > 0`](hyp:hc) and [an
order `p > 2`](hyp:hp), [no constant bounds the `p`-th moments for all sample sizes](goal). -/
theorem not_hasUniformWeightMoment_spike (hc : 0 < c) {p : ℝ} (hp : 2 < p) :
    ¬HasUniformWeightMoment (spikeWeights c) p := by
  rintro ⟨C, hC⟩
  -- the total moment is at least that of the spike
  have h1 : ∀ᶠ t : ℕ in atTop, c ^ p * (t : ℝ) ^ (p / 2 - 1) ≤ max C 0 := by
    filter_upwards [eventually_spike c] with t ht
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h2 : ENNReal.ofReal ((c * √t) ^ p) ≤ ∑ τ : Fin t,
        ∫⁻ w, ENNReal.ofReal (|w τ| ^ p) ∂spikeWeights c t := by
      rw [← lintegral_finsetSum _ fun τ _ => by fun_prop]
      calc ENNReal.ofReal ((c * √t) ^ p) = ∫⁻ _, ENNReal.ofReal ((c * √t) ^ p)
            ∂spikeWeights c t := by simp
        _ ≤ _ := lintegral_mono_ae (ae_empirical _ fun σ => ?_)
      let z : Fin t := ⟨0, by omega⟩
      refine le_trans ?_ (single_le_sum (f := fun τ => ENNReal.ofReal
        (|(spikeWeight c t ∘ σ) τ| ^ p)) (fun _ _ => zero_le) (mem_univ (σ.symm z)))
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      have e : spikeWeight c t z = 1 + c * √t := by
        rw [spikeWeight, ite_eq_left ht, ite_eq_left rfl]
      rw [Function.comp_apply, Equiv.apply_symm_apply, e]
      exact (by linarith : c * √(t : ℝ) ≤ 1 + c * √t).trans (le_abs_self _)
    have h3 : ENNReal.ofReal ((c * √t) ^ p) ≤ ENNReal.ofReal (t * max C 0) := by
      refine h2.trans ((sum_le_sum fun τ _ => hC t τ).trans ?_)
      rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_natCast]
      gcongr
      exact le_max_left _ _
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
    have h5 : (c * √(t : ℝ)) ^ p = t * (c ^ p * (t : ℝ) ^ (p / 2 - 1)) := by
      rw [Real.mul_rpow hc.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
        Real.rpow_sub ht0, Real.rpow_one]
      field_simp
    rw [h5] at h4
    exact le_of_mul_le_mul_left h4 ht0
  have h2 : Tendsto (fun t : ℕ => c ^ p * (t : ℝ) ^ (p / 2 - 1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  obtain ⟨t, h3, h4⟩ := (h1.and (h2.eventually_gt_atTop (max C 0))).exists
  exact absurd h3 (not_le.mpr h4)

/-- **Example 4 applies** to uniform draws on `[0, 1]`: [their normalized weights are exchangeable
bootstrap weights with `c² = Var w / (E w)² = 1/3`, and their third moments are bounded over the
sample size](goal). -/
theorem uniform_weights_witness :
    IsExchangeableWeights (independentWeights unitSupply) √(1 / 3) ∧
      HasUniformWeightMoment (independentWeights unitSupply) (2 + 1) := by
  have hmem : ∀ᵐ u ∂unitSupply, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hmean : ∫ u, u ∂unitSupply = 1 / 2 := by
    rw [integral_unitSupply, integral_id]; norm_num
  have hL : MemLp id 2 unitSupply := .of_bound aestronglyMeasurable_id 1 (hmem.mono fun u hu => by
    rw [id, Real.norm_of_nonneg hu.1]; exact hu.2)
  have hvar : Var[id; unitSupply] = 1 / 12 := by
    rw [variance_eq_sub hL]
    simp only [Pi.pow_apply, id, hmean]
    rw [integral_unitSupply, integral_pow]
    norm_num
  have h := isExchangeableWeights_independent (ρ := unitSupply) (hmem.mono fun u hu => hu.1)
    one_pos (.of_bound (by fun_prop) 1 (hmem.mono fun u hu => by
      rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg hu.1]
      exact Real.rpow_le_one hu.1 hu.2 (by norm_num))) (by rw [hvar]; norm_num)
  rw [hvar, hmean] at h
  norm_num at h ⊢
  exact h

/-- **Example 3 applies** with [a third of the items left out](goal). -/
theorem subsample_weights_witness :
    IsExchangeableWeights (subsampleWeights (1 / 3)) √(1 / 3 / (1 - 1 / 3)) :=
  (isExchangeableWeights_subsample (by norm_num) (by norm_num)).1

end ExperimentLib.LiaoKroerBootstrap
