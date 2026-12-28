/-
Park & Wager (arXiv:2603.25032v2), Conditions 1 and 3 and Lemma 10 (`interpret`).

* `ScaleCondition`: Condition 1 on the scale factors `ρₙ`. The `liminf` is taken in the extended
  reals, so a sequence unbounded below has `liminf = −∞` and fails the condition.
* `DegreeCondition`: Condition 3 on the degrees.
* `interpret_of_conditions`: Lemma 10, parts (a) to (e), with one choice of `α > −1`, `c′ > 0` and
  `C′ > 0`.
* `interpret_complete`: both conditions, and so the lemma, hold on `Kₙ` with `ρₙ = 1`.
* `not_minDeg_halfGraph`, `isolateFirst_breaks_minDeg`: Condition 3(b) fails for the half graph, and
  for a sequence that Lemma 4 obtains from `Kₙ`.
-/
module

public import ExperimentLib.Papers.ParkWager.Remarks
public import ExperimentLib.Papers.ParkWager.Kernel
public import ExperimentLib.Core.GraphExamples
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Degrees
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open ExperimentLib.Statistics.DesignBased.AnonymousInterference

namespace ExperimentLib

namespace ParkWager

/-- **Condition 1** on [scale factors `ρₙ ∈ (0, 1]`](hyp:ρ): (a) `ρₙ = 1` for all `n`, or `ρₙ → 0`
and `n ρₙ → ∞`; (b) `liminf log ρₙ / log n > −1`. -/
structure ScaleCondition (ρ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < ρ n
  le_one : ∀ n, ρ n ≤ 1
  scale : (∀ n, ρ n = 1) ∨
    (Tendsto ρ atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop)
  rate : (-1 : EReal) <
    liminf (fun n : ℕ => ((Real.log (ρ n) / Real.log n : ℝ) : EReal)) atTop

/-- **Condition 3** on [graphs](hyp:G) and [scale factors](hyp:ρ), with `dᵢ` the degree:
(a) `∑ᵢ dᵢ⁴ = O(n⁵ ρₙ⁴)`; (b) `minᵢ dᵢ = Ω(n ρₙ)`. -/
structure DegreeCondition (G : ∀ n, Graph (Fin n)) (ρ : ℕ → ℝ) : Prop where
  fourth : (fun n : ℕ => ∑ i, (((G n).N i).card : ℝ) ^ 4) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ 5 * ρ n ^ 4
  minDeg : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i, c * ((n : ℝ) * ρ n) ≤ ((G n).N i).card

/-- Condition 1(a) gives `n ρₙ → ∞` in both the dense and the sparse case. -/
lemma ScaleCondition.tendsto_mul {ρ : ℕ → ℝ} (h : ScaleCondition ρ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ n) atTop atTop := by
  rcases h.scale with h1 | h1
  · simpa [h1] using tendsto_natCast_atTop_atTop (R := ℝ)
  · exact h1.2

/-- **Lemma 10 (`interpret`).** Under [Condition 1](hyp:h1) and [Condition 3](hyp:h3) there are
constants `α > −1` and `c′, C′ > 0` such that [for all large `n`](goal), with `dᵢ = max 1 degᵢ`:
(a) `ρₙ ≥ n^α`; (b) `dᵢ ≥ c′ n ρₙ` for every `i`; (c) `∑ dᵢ⁴ ≤ C′ n⁵ ρₙ⁴`;
(d) `∑ dᵢ² ≤ √C′ n³ ρₙ²`; (e) `∑ dᵢ ≤ C′^{1/4} n² ρₙ`. -/
theorem interpret_of_conditions (G : ∀ n, Graph (Fin n)) (ρ : ℕ → ℝ) (h1 : ScaleCondition ρ)
    (h3 : DegreeCondition G ρ) :
    ∃ α c' C' : ℝ, -1 < α ∧ 0 < c' ∧ 0 < C' ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ α ≤ ρ n
        ∧ (∀ i, c' * ((n : ℝ) * ρ n) ≤ (G n).degC i)
        ∧ ∑ i, (G n).degC i ^ 4 ≤ C' * (n : ℝ) ^ 5 * ρ n ^ 4
        ∧ ∑ i, (G n).degC i ^ 2 ≤ Real.sqrt C' * (n : ℝ) ^ 3 * ρ n ^ 2
        ∧ ∑ i, (G n).degC i ≤ C' ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 * ρ n := by
  obtain ⟨α, hα1, hα2⟩ := EReal.lt_iff_exists_real_btwn.mp h1.rate
  obtain ⟨c, hc, hmin⟩ := h3.minDeg
  obtain ⟨K, hK, hbd⟩ := h3.fourth.exists_pos
  have ha := interpret_a ρ h1.pos α
    ((eventually_lt_of_lt_liminf hα2).mono fun n hn => by exact_mod_cast hn)
  have hα : -1 < α := by
    rw [← EReal.coe_one, ← EReal.coe_neg] at hα1
    exact EReal.coe_lt_coe_iff.mp hα1
  refine ⟨α, c, K, hα, hc, hK, ?_⟩
  filter_upwards [ha, hmin, hbd.bound, h1.tendsto_mul.eventually_ge_atTop (1 / c)]
    with n hna hnb hnc hnl
  have hd : ∀ i, (G n).degC i = ((G n).N i).card := fun i =>
    max_eq_right (((div_le_iff₀' hc).mp hnl).trans (hnb i))
  have h4 : ∑ i, (G n).degC i ^ 4 ≤ K * (n : ℝ) ^ 5 * ρ n ^ 4 := by
    have hρ := (h1.pos n).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hnc
    simp only [hd]
    linarith
  have hde := sum_degC_le_of_sum_pow_four_le (G n) K (ρ n) hK.le (h1.pos n).le (by simpa using h4)
  simp only [Fintype.card_fin] at hde
  exact ⟨hna, fun i => (hd i).symm ▸ hnb i, h4, hde.1, hde.2⟩

/-- Condition 1 holds in the dense case `ρₙ = 1`. -/
theorem scaleCondition_one : ScaleCondition fun _ => 1 where
  pos _ := one_pos
  le_one _ := le_rfl
  scale := Or.inl fun _ => rfl
  rate := by
    simp only [Real.log_one, zero_div, liminf_const]
    rw [← EReal.coe_one, ← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Condition 3 holds on the complete graphs with `ρₙ = 1`. -/
theorem degreeCondition_complete :
    DegreeCondition (fun n => Graph.complete (Fin n)) fun _ => 1 where
  fourth := IsBigO.of_bound 1 <| Eventually.of_forall fun n => by
    have h := sum_deg_pow_four_le (Graph.complete (Fin n))
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simpa using h
  minDeg := ⟨1 / 2, by norm_num, by
    filter_upwards [eventually_ge_atTop 2] with n hn i
    rw [Graph.card_N_complete_fin, Nat.cast_sub (by omega : 1 ≤ n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith⟩

/-- **Witness for Lemma 10.** On `Kₙ` with `ρₙ = 1` Conditions 1 and 3 hold, so [the constants of
the lemma exist](goal). -/
theorem interpret_complete :
    ∃ α c' C' : ℝ, -1 < α ∧ 0 < c' ∧ 0 < C' ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ α ≤ 1
        ∧ (∀ i, c' * ((n : ℝ) * 1) ≤ (Graph.complete (Fin n)).degC i)
        ∧ ∑ i, (Graph.complete (Fin n)).degC i ^ 4 ≤ C' * (n : ℝ) ^ 5 * 1 ^ 4
        ∧ ∑ i, (Graph.complete (Fin n)).degC i ^ 2 ≤ Real.sqrt C' * (n : ℝ) ^ 3 * 1 ^ 2
        ∧ ∑ i, (Graph.complete (Fin n)).degC i ≤ C' ^ (1 / 4 : ℝ) * (n : ℝ) ^ 2 * 1 :=
  interpret_of_conditions _ _ scaleCondition_one degreeCondition_complete

/-! ### Condition 3(b) can fail -/

/-- If [some unit has degree at most `1`](hyp:h) in every large graph, then [Condition 3(b) fails at
`ρₙ = 1`](goal). -/
lemma not_minDeg_of_card_le_one (G : ∀ n, Graph (Fin n))
    (h : ∀ᶠ n : ℕ in atTop, ∃ i, ((G n).N i).card ≤ 1) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i, c * ((n : ℝ) * 1) ≤ ((G n).N i).card := by
  rintro ⟨c, hc, hmin⟩
  have hbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / c)
  obtain ⟨n, ⟨i, hi⟩, hm, hn⟩ := (h.and (hmin.and hbig)).exists
  have h1 : (((G n).N i).card : ℝ) ≤ 1 := by exact_mod_cast hi
  have h2 := (div_lt_iff₀' hc).mp hn
  linarith [hm i]

/-- **The half graph violates Condition 3(b)** at its scale `ρₙ = 1`: unit `1` has degree `1`. -/
theorem not_minDeg_halfGraph :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i, c * ((n : ℝ) * 1) ≤ ((halfGraph n).N i).card := by
  refine not_minDeg_of_card_le_one halfGraph ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨0, (halfGraph_first m).le⟩

/-- [Condition 3 fails for the half graph](goal) at `ρₙ = 1`, by `not_minDeg_halfGraph`. -/
theorem not_degreeCondition_halfGraph : ¬ DegreeCondition halfGraph fun _ => 1 :=
  fun h => not_minDeg_halfGraph h.minDeg

/-- **Lemma 4 does not keep Condition 3(b).** The graphs `isolateFirst n`, which are `Kₙ` with every
edge at the first vertex deleted, [converge to the constant graphon `1` in cut norm but fail
Condition 3(b)](goal) at `ρₙ = 1`. `Kₙ` itself satisfies it (`degreeCondition_complete`). -/
theorem isolateFirst_breaks_minDeg :
    Tendsto (fun n : ℕ => kernelCutNorm fun u v =>
        (1 : ℝ)⁻¹ * stepFn (adj (isolateFirst n)) u v - 1) atTop (𝓝 0)
      ∧ ¬ ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in atTop, ∀ i, c * ((n : ℝ) * 1) ≤ ((isolateFirst n).N i).card := by
  refine ⟨isolateFirst_tendsto.1, not_minDeg_of_card_le_one isolateFirst ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨0, by rw [isolateFirst_tendsto.2 m]; exact zero_le_one⟩

end ParkWager

end ExperimentLib
