/-
The time-uniform radius of eq. (17) (Lindon, Sanden & Shirikian, arXiv:2205.14762v2, citing
Darling & Robbins 1968).

* `darlingRobbinsEps`: `ε_n(α) = √((n+1)(2 log n − log(α(n* − 1)))/n²)`.
* `darlingRobbins_band_fail_le` (**eq. (17)**): for `n* ≥ 2` the band holds at every `n ≥ n*` except
  with probability at most `α`.

The proof is not Darling and Robbins's: Massart's constant in the DKW inequality gives
`2 exp(−2nε_n²) ≤ 2(α(n* − 1)/n²)² ≤ α(n* − 1)(1/(n − 1) − 1/n)`, which telescopes to `α`.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.IID

@[expose] public section

open MeasureTheory Set ProbabilityTheory

namespace ExperimentLib
namespace LindonSandenShirikian

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The radius of eq. (17), with `m = n*`. -/
noncomputable def darlingRobbinsEps (m n α : ℝ) : ℝ :=
  √((n + 1) * (2 * Real.log n - Real.log (α * (m - 1))) / n ^ 2)

/-- One term of the union bound: for `n ≥ m ≥ 2` and `α ≤ 1`, the radius is positive and
`2 exp(−2nε_n²) ≤ α(m − 1)(1/(n − 1) − 1/n)`. -/
lemma darlingRobbins_term {m n α : ℝ} (hm : 2 ≤ m) (hmn : m ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 < darlingRobbinsEps m n α ∧
      2 * Real.exp (-2 * n * darlingRobbinsEps m n α ^ 2) ≤
        α * (m - 1) * (1 / (n - 1) - 1 / n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  set c := α * (m - 1) with hc
  have hc0 : 0 < c := mul_pos hα0 (by linarith)
  have hcn : c ≤ n - 1 := by nlinarith
  set L := 2 * Real.log n - Real.log c with hL
  have hLeq : L = Real.log (n ^ 2 / c) := by
    rw [Real.log_div (by positivity) hc0.ne', Real.log_pow]
    push_cast
    rfl
  have hL0 : 0 < L := by
    rw [hLeq]
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hc0]
    nlinarith
  have hrad : 0 < (n + 1) * L / n ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.2 hrad, ?_⟩
  have hsq : darlingRobbinsEps m n α ^ 2 = (n + 1) * L / n ^ 2 := Real.sq_sqrt hrad.le
  have hexp : -2 * n * darlingRobbinsEps m n α ^ 2 ≤ -(L + L) := by
    rw [hsq]
    have e : -2 * n * ((n + 1) * L / n ^ 2) = -(L + L) - 2 * L / n := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ 2 * L / n := by positivity
    linarith
  have hE : Real.exp (-(L + L)) = (c / n ^ 2) ^ 2 := by
    rw [neg_add, Real.exp_add, Real.exp_neg, hLeq, Real.exp_log (by positivity), inv_div]
    ring
  calc 2 * Real.exp (-2 * n * darlingRobbinsEps m n α ^ 2)
      ≤ 2 * (c / n ^ 2) ^ 2 := by
        rw [← hE]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) two_pos.le
    _ ≤ c * (1 / (n - 1) - 1 / n) := by
        have e1 : 2 * (c / n ^ 2) ^ 2 = c * (2 * c / n ^ 4) := by
          field_simp
        have e2 : 1 / (n - 1) - 1 / n = 1 / ((n - 1) * n) := by
          field_simp
          ring
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 2 * c * ((n - 1) * n) ≤ 2 * (n - 1) * ((n - 1) * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h2 : 2 * (n - 1) * ((n - 1) * n) ≤ 1 * n ^ 4 := by
          have h3 : 2 * (n - 1) ^ 2 ≤ n ^ 3 := by nlinarith [sq_nonneg (n - 1)]
          nlinarith
        linarith

/-- **Eq. (17).** For `n* ≥ 2` and `α ∈ (0, 1]`, under the DKW inequality the band with radius
`ε_n(α) = √((n+1)(2 log n − log(α(n* − 1)))/n²)` holds at every `n ≥ n*` except with probability at
most `α`. The formula needs `n* ≥ 2`: at `n* = 1` it contains `log 0`. -/
theorem darlingRobbins_band_fail_le {Fn : ℕ → Ω → X → ℝ} {F : X → ℝ} (h : DKW μ Fn F) {m : ℕ}
    (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ {ω | ∃ n, m ≤ n ∧ ¬ Within (Fn n ω) F (darlingRobbinsEps m n α)} ≤ ENNReal.ofReal α := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set g : ℕ → ℝ := fun k => α * (m - 1) * (1 / ((m : ℝ) + k - 1)) with hg
  have hcast : ∀ k : ℕ, ((m + k : ℕ) : ℝ) = m + k := fun k => by push_cast; rfl
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ k := fun k => Nat.cast_nonneg k
  have hstep : ∀ k : ℕ, g k - g (k + 1) =
      α * (m - 1) * (1 / (((m + k : ℕ) : ℝ) - 1) - 1 / ((m + k : ℕ) : ℝ)) := by
    intro k
    simp only [hg, hcast]
    push_cast
    have e : (m : ℝ) + (k + 1) - 1 = m + k := by ring
    rw [e]
    ring
  have hterm : ∀ k : ℕ, μ {ω | ¬ Within (Fn (m + k) ω) F (darlingRobbinsEps m (m + k : ℕ) α)} ≤
      ENNReal.ofReal (g k - g (k + 1)) := by
    intro k
    obtain ⟨hpos, hle⟩ := darlingRobbins_term hm'
      (by rw [hcast]; linarith [hk0 k] : (m : ℝ) ≤ ((m + k : ℕ) : ℝ)) hα0 hα1
    refine (h (m + k) (by omega) _ hpos).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hstep]
    exact hle
  have hnn : ∀ k : ℕ, 0 ≤ g k - g (k + 1) := by
    intro k
    rw [hstep]
    have h1 := (darlingRobbins_term hm'
      (by rw [hcast]; linarith [hk0 k] : (m : ℝ) ≤ ((m + k : ℕ) : ℝ)) hα0 hα1).2
    exact le_trans (by positivity) h1
  calc μ {ω | ∃ n, m ≤ n ∧ ¬ Within (Fn n ω) F (darlingRobbinsEps m n α)}
      ≤ μ (⋃ k : ℕ, {ω | ¬ Within (Fn (m + k) ω) F (darlingRobbinsEps m (m + k : ℕ) α)}) := by
        refine measure_mono ?_
        rintro ω ⟨n, hn, hω⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact mem_iUnion.2 ⟨k, hω⟩
    _ ≤ ∑' k : ℕ, μ {ω | ¬ Within (Fn (m + k) ω) F (darlingRobbinsEps m (m + k : ℕ) α)} :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (g k - g (k + 1)) := tsum_le_tsum (Pi.le_def.2 hterm)
    _ ≤ ENNReal.ofReal α := by
        refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k, Finset.sum_range_sub']
        refine ENNReal.ofReal_le_ofReal ?_
        have hg0 : g 0 = α := by
          simp only [hg]
          have : (m : ℝ) - 1 ≠ 0 := by linarith
          push_cast
          rw [add_zero]
          field_simp
        have hgK : 0 ≤ g K := by
          simp only [hg]
          have h1 : 0 < (m : ℝ) + K - 1 := by linarith [hk0 K]
          have h2 : 0 ≤ (m : ℝ) - 1 := by linarith
          positivity
        linarith

/-- **Eq. (17) for i.i.d. data**, with no DKW hypothesis. -/
theorem darlingRobbins_band_fail_le_iid [IsProbabilityMeasure μ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {Y : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (Y i))
    (hindep : iIndepFun Y μ) (hmap : ∀ i, μ.map (Y i) = ν) {m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    μ {ω | ∃ n, m ≤ n ∧
      ¬ Within (ecdf (fun i => Y i ω) n) (cdf ν) (darlingRobbinsEps m n α)} ≤ ENNReal.ofReal α :=
  darlingRobbins_band_fail_le (dkw_iid hmeas hindep hmap) hm hα0 hα1

end LindonSandenShirikian
end ExperimentLib
