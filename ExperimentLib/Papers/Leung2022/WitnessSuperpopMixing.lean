/-
Witnesses (M13h): the hypotheses of `tendsto_integral_hac_of_mixing` and `abs_termB_le_sqrt` hold in
the paired-coin lattice model of `LeungSuperpopReach.lean`, at every stage.

* `tendsto_integral_hac_of_mixing_witness`: with grid radius `r_q = q + 1` (so `κ_q = r_q/2 → ∞`),
  every hypothesis of `tendsto_integral_hac_of_mixing` holds, with `σ̃² = 1/2` and
  `α̃(s) = 1[s ≤ 8]`. The conclusion `E σ̃̂² → 1/2` is then the repaired Theorem SA(a); the same
  model with `r = 2` is the counterexample `hac_unbiased_fails_of_fixed_kappa`, where
  `E σ̃̂² = 1/4`.
* `abs_termB_le_sqrt_witness`: on the `(16 · 2^q)²` lattice with `r = 2`, `m = (4 · 2^q)²` cells,
  `c₀ = 1/4`, spillover outcomes `Yᵢ(d) = 1[d_{partner i}]` (partners are `8` apart, beyond the
  exposure radius `κ = 1`) and `ψ(s) = 1[s < 8]` (so `ψ(0) = 1 > 0`, as Assumption 3 requires),
  every hypothesis of `abs_termB_le_sqrt` holds, so `|[B]| ≤ C/√(n m)` with `n = (16 · 2^q)²` and
  `m → ∞`. The interference is genuine (`μD_interferes`), and `[B] ≠ 0`: at `q = 0`,
  `test_lemmaB1_witness_grid` computes it exactly by enumerating all `2^16` cluster
  assignments.
-/
module

public import ExperimentLib.Papers.Leung2022.LeungSuperpopMixing
public import ExperimentLib.Papers.Leung2022.LeungSuperpopReach
public import ExperimentLib.Papers.Leung2022.LeungLemmaB1

@[expose] public section

open scoped BigOperators
open Finset Filter Topology MeasureTheory ProbabilityTheory
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Leung.Reach

/-- **Witness for `tendsto_integral_hac_of_mixing`.** In the paired-coin model with grid radius
`r_q = q + 1`, the repaired Theorem SA(a) applies and gives `E σ̃̂² → σ̃² = 1/2`. -/
theorem tendsto_integral_hac_of_mixing_witness (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun q : ℕ => ∫ ω, 1 / (Fintype.card (Pt q) : ℝ) * ∑ i, ∑ j,
        depA (gridΓ ((q : ℝ) + 1) (pos q)) i j *
        ((condMean p hp0 hp1 (gridClus ((q : ℝ) + 1) (pos q)) (gridΓ ((q : ℝ) + 1) (pos q))
            (μR q) i ω - 1 / 2)
          * (condMean p hp0 hp1 (gridClus ((q : ℝ) + 1) (pos q)) (gridΓ ((q : ℝ) + 1) (pos q))
            (μR q) j ω - 1 / 2)) ∂(coins q).toMeasure) atTop (𝓝 (1 / 2)) := by
  have hr : ∀ q : ℕ, (0 : ℝ) < (q : ℝ) + 1 := fun q => by positivity
  refine tendsto_integral_hac_of_mixing (fun q => (coins q).toMeasure) p hp0 hp1
    (fun q => gridClus ((q : ℝ) + 1) (pos q)) (fun q => gridΓ ((q : ℝ) + 1) (pos q))
    μR (fun q i d => measurable_μR q i d)
    (fun q i => card_gridΓ_le _ (hr q) _ i) 1 zero_le_one abs_μR_le
    (fun _ => 1 / 2) (fun q i => integral_condMean_R _ (hr q).le p hp0 hp1 q i)
    1 one_pos pos sep αR αR_nonneg αR_anti 45 αR_sum
    (fun q i k S T hS hT => hmix_R _ (hr q).le p hp0 hp1 q i k S T hS hT)
    (fun q => ((q : ℝ) + 1) / 2) ?_
    (fun q i j h => depA_gridΓ_of_dist_le _ (hr q).le (pos q) i j h) (1 / 2) ?_
  · refine Tendsto.atTop_div_const (by norm_num) ?_
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  · exact tendsto_const_nhds.congr fun q => (integral_var_R _ (hr q).le p hp0 hp1 q).symm

/-- The [spillover outcomes](goal) `Yᵢ(d) = 1[d_{partner i}]`: unit `i` responds only to the
treatment of its partner, `8` away (well beyond the exposure radius `κ = 1`). -/
noncomputable def μD (q : ℕ) (i : Pt q) (d : Pt q → Bool) : ℝ := if d (partner q i) then 1 else 0

/-- The [interference bound](goal) `ψ(s) = 1[s < 8]` (a `K`-neighborhood exposure mapping with
`K = 8`, the paper's own example after Assumption 3), with `ψ(0) = 1 > 0`. -/
noncomputable def ψD (s : ℝ) : ℝ := if s < 8 then 1 else 0

/-- **The interference is genuine.** Fixing every treatment within `κ = 1` of `i` (indeed within
any radius below `8`) does not fix `Yᵢ`: the witness is not a no-interference model. -/
theorem μD_interferes (q : ℕ) (i : Pt q) :
    ∃ d d' : Pt q → Bool, (∀ j ∈ ballU (pos q) i 7, d j = d' j) ∧ μD q i d ≠ μD q i d' := by
  refine ⟨fun j => decide (j = partner q i), fun _ => false, fun j hj => ?_, ?_⟩
  · have hd := (Finset.mem_filter.mp hj).2
    have hne : j ≠ partner q i := by
      rintro rfl; rw [dist_partner] at hd; norm_num at hd
    simp [hne]
  · simp [μD]

lemma ψD_sum (N : ℕ) : ∑ s ∈ Finset.range N, ((s : ℝ) + 1) * ψD (s / 6) ≤ 1176 := by
  have e : ∀ s : ℕ, ((s : ℝ) + 1) * ψD (s / 6) = if s < 48 then (s : ℝ) + 1 else 0 := fun s => by
    unfold ψD
    have hiff : (s : ℝ) / 6 < 8 ↔ s < 48 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6), show (8 : ℝ) * 6 = ((48 : ℕ) : ℝ) by norm_num,
        Nat.cast_lt]
    by_cases hs : s < 48
    · simp only [hiff.mpr hs, hs, ↓reduceIte, mul_one]
    · simp only [mt hiff.mp hs, hs, ↓reduceIte, mul_zero]
  simp only [e]
  rw [← Finset.sum_filter]
  calc ∑ s ∈ (Finset.range N).filter (fun s => s < 48), ((s : ℝ) + 1)
      ≤ ∑ s ∈ Finset.range 48, ((s : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
          fun s _ _ => by positivity
    _ = 1176 := by simp [Finset.sum_range_succ]; norm_num

/-- **Witness for `abs_termB_le_sqrt`.** On the `(16 · 2^q)²` lattice with cells of side `4`
(`m = (4 · 2^q)² → ∞`, `c₀ = 1/4`), with spillover outcomes `Yᵢ(d) = 1[d_{partner i}]` and
`ψ(s) = 1[s < 8]` (`ψ(0) = 1`, `Sψ = 1176`), every hypothesis of Lemma B.1 holds. The term `[B]`
is nonzero here: `test_lemmaB1_witness_grid` computes it exactly at `q = 0`. -/
theorem abs_termB_le_sqrt_witness (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (q : ℕ) :
    |termB p hp0 hp1 (gridClus 2 (pos q)) (gridΓ 2 (pos q)) (μD q)|
      ≤ (2 * (2 * (2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * 1 + 1))
            * (4 * (1 / 1 + 1) * (2 / 1 + 1)) * (2 * 1 + 1176)) * (6 / 1 + 1) ^ 2 * (1 / 4)
            * Real.sqrt (1 / 4)
          + 2 * (1 / p ^ 4 + 1 / (1 - p) ^ 4) ^ 2 * (2 * 1 + 1)
            * (4 * (1 / 1 + 1) * (2 / 1 + 1)) * 1176)
        / Real.sqrt (Fintype.card (Pt q) * ((4 * 2 ^ q : ℕ) : ℝ) ^ 2) := by
  have hn : (Fintype.card (Pt q) : ℝ) = (16 * 2 ^ q : ℕ) ^ 2 := by
    rw [card_pt]; push_cast; ring
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  refine abs_termB_le_sqrt one_pos 2 two_pos (pos q) (sep q) p hp0 hp1 (μD q) 1 zero_le_one
    (fun k d => by unfold μD; split_ifs <;> simp) ψD 1
    (fun s => by unfold ψD; split_ifs <;> norm_num) (fun s => by unfold ψD; split_ifs <;> norm_num)
    ?_ ?_ 1176 ψD_sum (((4 * 2 ^ q : ℕ) : ℝ) ^ 2) (1 / 4) (by positivity) ?_ (by norm_num) ?_ ?_
  · intro a b hab
    unfold ψD
    by_cases hb : b < 8
    · simp [hb, lt_of_le_of_lt hab hb]
    · simp only [hb, ↓reduceIte]; split_ifs <;> norm_num
  · intro i s d d' h
    unfold μD ψD
    by_cases hs : s < 8
    · simp only [hs, ↓reduceIte]
      split_ifs <;> norm_num
    · have hi : partner q i ∈ ballU (pos q) i s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [dist_partner]; linarith⟩
      simp only [h _ hi, hs, ↓reduceIte, sub_self, abs_zero, le_refl]
  · rw [hn]; push_cast
    have : (4 * 2 ^ q : ℝ) ^ 2 ≤ (16 * 2 ^ q) ^ 2 := by gcongr; norm_num
    exact this
  · rw [hn]; push_cast
    have h4 : (0 : ℝ) < (4 * 2 ^ q) ^ 2 := by positivity
    rw [le_div_iff₀ h4]
    apply le_of_eq
    ring
  · simp [card_cells_two]

end ExperimentLib.Leung.Reach

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.Leung.Reach

@[deprecated (since := "2026-12-13")] alias leung_lemmaB1_witness := abs_termB_le_sqrt_witness
@[deprecated (since := "2026-12-13")]
alias leung_theoremSA_a_mixing_witness := tendsto_integral_hac_of_mixing_witness

end ExperimentLib.Leung.Reach
