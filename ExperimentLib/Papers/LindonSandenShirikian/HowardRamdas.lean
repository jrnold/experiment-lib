/-
The time-uniform radius of eq. (19) and the maximum sample size of §3.3.3 (Lindon, Sanden &
Shirikian, arXiv:2205.14762v2).

* `HowardRamdasBound`: the statement of Howard & Ramdas (2022, Theorem 2, with `m = 1`), a cited
  hypothesis: `P(∃ n ≥ 1, ‖F_n − F‖∞ > 0.85 √((log log(en) + C)/n)) ≤ 1612 e^{−1.25C}` for `C ≥ 7`.
* `timeUniform_howard` (**eq. (19)**): under that bound the radius `howardEps` is time-uniform at
  every level below `howardLevelMax = 1612 e^{−35/4}`.
* `tendsto_howardEps`: the radius tends to zero.
* `stops_of_sampleSize`, `exists_sampleSize_stops` (**§3.3.3**): once `n_a, n_b ≥ n` with
  `2ε_n(α/2) ≤ r < τ/2`, all three tests of Table 1 have stopped, whatever the data, and such an
  `n` exists for every `τ > 0`.
-/
module

public import ExperimentLib.Papers.LindonSandenShirikian.Witness
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ExperimentLib
namespace LindonSandenShirikian

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Eq. (19) -/

/-- **Howard & Ramdas (2022, Theorem 2) with `m = 1`**, as a hypothesis on the empirical
distribution functions: for every `C ≥ 7`,
`P(∃ n ≥ 1, ‖F_n − F‖∞ > 0.85 √((log log(en) + C)/n)) ≤ 1612 e^{−1.25C}`. -/
def HowardRamdasBound (μ : Measure Ω) (Fn : ℕ → Ω → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ C : ℝ, 7 ≤ C →
    μ {ω | ∃ n : ℕ, 1 ≤ n ∧
      ¬ Within (Fn n ω) F (17 / 20 * √((Real.log (Real.log (Real.exp 1 * n)) + C) / n))} ≤
      ENNReal.ofReal (1612 * Real.exp (-(5 / 4 * C)))

/-- **Eq. (19).** Under Howard & Ramdas's bound, the radius
`ε_n(α) = 0.85 √((log log(en) + 0.8 log(1612/α))/n)` gives a confidence sequence (16) at every level
`α < 1612 e^{−35/4} ≈ 0.2554`. The paper states no restriction on `α`. -/
theorem timeUniform_howard {Fn : ℕ → Ω → X → ℝ} {F : X → ℝ} (h : HowardRamdasBound μ Fn F) :
    TimeUniform μ Fn F (fun n α => howardEps n α) howardLevelMax := by
  intro α h0 hmax
  have hC := h (4 / 5 * Real.log (1612 / α)) ((howard_range_iff h0).2 hmax.le)
  have e : 1612 * Real.exp (-(5 / 4 * (4 / 5 * Real.log (1612 / α)))) = α := by
    have e1 : 5 / 4 * (4 / 5 * Real.log (1612 / α)) = Real.log (1612 / α) := by ring
    rw [e1, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [e] at hC
  exact hC

/-- Point-mass data satisfy Howard & Ramdas's bound. -/
theorem howardRamdasBound_const (μ : Measure Ω) (c : ℝ) :
    HowardRamdasBound μ (fun n (_ : Ω) => ecdf (fun _ => c) n) (pointCDF c) := by
  intro C _
  have : {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ ¬ Within (ecdf (fun _ => c) n) (pointCDF c)
      (17 / 20 * √((Real.log (Real.log (Real.exp 1 * n)) + C) / n))} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
    exact fun n hn => within_const c hn (by positivity)
  rw [this, measure_empty]
  exact zero_le

/-- **Eq. (19) applied** to point-mass data. -/
theorem timeUniform_howard_const (μ : Measure Ω) (c : ℝ) :
    TimeUniform μ (fun n (_ : Ω) => ecdf (fun _ => c) n) (pointCDF c)
      (fun n α => howardEps n α) howardLevelMax :=
  timeUniform_howard (howardRamdasBound_const μ c)

/-! ### §3.3.3 -/

/-- **§3.3.3, the test of `A ≽ B` stops once the band is narrow.** If the band on `d` has width at
most `w < τ` everywhere, some `d^u(x) < 0` or `inf d^l > −τ`. -/
theorem stops_of_width_ge [Nonempty X] {Ga Gb : X → ℝ} {εa εb w τ : ℝ}
    (hw : ∀ x, diffU Ga Gb εa εb x - diffL Ga Gb εa εb x ≤ w) (hwτ : w < τ) :
    (∃ x, diffU Ga Gb εa εb x < 0) ∨ -τ < ⨅ x, diffL Ga Gb εa εb x := by
  by_cases h : ∃ x, diffU Ga Gb εa εb x < 0
  · exact Or.inl h
  · push Not at h
    refine Or.inr (lt_of_lt_of_le (neg_lt_neg hwτ) (le_ciInf fun x => ?_))
    linarith [hw x, h x]

/-- **§3.3.3, maximum sample size.** Let `n ≥ 1` give a band of radius `2ε_n(α/2) ≤ r` with the
radius of eq. (19), and let `r < τ/2`. Then at every `(n_a, n_b)` with `n_a, n_b ≥ n`, and for any
data, each of the three tests of Table 1 rejects or approximately accepts. -/
theorem stops_of_sampleSize [Nonempty X] {n na nb : ℕ} (hn : 1 ≤ n) (hna : n ≤ na)
    (hnb : n ≤ nb) {α r τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hr : 2 * howardEps n (α / 2) ≤ r)
    (hrτ : r < τ / 2) (Ga Gb : X → ℝ) :
    ((∃ x, 0 < diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) ∨
        (⨆ x, diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) < τ) ∧
      ((∃ x, diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x < 0) ∨
        -τ < ⨅ x, diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) ∧
      ((∃ x, 0 < diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x ∨
          diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x < 0) ∨
        normUp Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) < τ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ea := howardEps_anti hn' (by exact_mod_cast hna : (n : ℝ) ≤ na) (half_pos hα0)
    (by linarith)
  have eb := howardEps_anti hn' (by exact_mod_cast hnb : (n : ℝ) ≤ nb) (half_pos hα0)
    (by linarith)
  have hw := diffU_sub_diffL_le Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2))
  have hlt : 2 * (howardEps na (α / 2) + howardEps nb (α / 2)) < τ := by linarith
  exact ⟨stops_of_width hw hlt, stops_of_width_ge hw hlt, stops_of_width_two hw hlt⟩

/-- The radius of eq. (19) tends to zero as `n → ∞`. -/
theorem tendsto_howardEps (α : ℝ) : Tendsto (fun n : ℕ => howardEps n α) atTop (𝓝 0) := by
  set c := 4 / 5 * Real.log (1612 / α) with hc
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log (Real.exp 1 * n)) / n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_nonneg (loglog_nonneg hn') (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [Real.log_mul (Real.exp_pos 1).ne' hn0.ne', Real.log_exp]
      have := Real.log_le_sub_one_of_pos (by linarith [Real.log_nonneg hn'] :
        0 < 1 + Real.log (n : ℝ))
      linarith
  have hcn : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun n : ℕ => (Real.log (Real.log (Real.exp 1 * n)) + c) / (n : ℝ)) atTop
      (𝓝 0) := by
    simpa only [add_div, add_zero] using hll.add hcn
  have h := (hsum.sqrt).const_mul (17 / 20 : ℝ)
  rw [Real.sqrt_zero, mul_zero] at h
  exact h

/-- **§3.3.3: a maximum sample size exists.** For every level `α ∈ (0, 1]` and tolerance `τ > 0`
there is an `n` such that, once both arms have at least `n` observations, each of the three tests
of Table 1 with the radius of eq. (19) has rejected or approximately accepted, whatever the
data. -/
theorem exists_sampleSize_stops [Nonempty X] {α τ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ na nb : ℕ, n ≤ na → n ≤ nb → ∀ Ga Gb : X → ℝ,
      ((∃ x, 0 < diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) ∨
          (⨆ x, diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) < τ) ∧
        ((∃ x, diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x < 0) ∨
          -τ < ⨅ x, diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x) ∧
        ((∃ x, 0 < diffL Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x ∨
            diffU Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) x < 0) ∨
          normUp Ga Gb (howardEps na (α / 2)) (howardEps nb (α / 2)) < τ) := by
  have hev := ((tendsto_howardEps (α / 2)).eventually_lt_const (by positivity : 0 < τ / 8)).and
    (eventually_ge_atTop 1)
  obtain ⟨n, hlt, hn⟩ := hev.exists
  exact ⟨n, hn, fun na nb hna hnb Ga Gb =>
    stops_of_sampleSize (r := τ / 4) hn hna hnb hα0 hα1 (by linarith) (by linarith) Ga Gb⟩

end LindonSandenShirikian
end ExperimentLib
