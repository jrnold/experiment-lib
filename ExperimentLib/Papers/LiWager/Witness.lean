/-
Non-vacuity witnesses for Li & Wager (arXiv:2007.13302v6).

* Theorem 4 (HT): the complete graph `Kₙ`, `π = 1/2`, and the outcome functions `fᵢ(1, x) = x`,
  `fᵢ(0, x) = 0` (Park & Wager's witness, in class `ℱ` with `C = 1`). With `ρₙ = 1`, `C′ = 1` and
  `c′ = 1/2`, every hypothesis of `htEst_clt_of_tendsto_var` holds, `Rᵢ + Qᵢ = 1 + 1 = 2` for
  `n ≥ 2`, so `π(1 − π)(1/n)∑(Rᵢ + Qᵢ)² = 1` and `√n(τ̂ᴴᵀ − τ̄_DIR) → N(0, 1)`
  (`witness_htEst_clt`). This is the graphon `G ≡ 1`; the paper's `V = π(1 − π)E[(R + Q)²]` is also
  `1` there.
* Lemma 2 (HT): the same population on `K₃` with `δ = 2` (`witness_E_htEst_remainder_sq_le`).
* Example 2 with `φ ≥ 0`: two cells, one community, `a₀ = a = 1/2`, `φ = (1, 0)`
  (`witness_half_E_exQ_sq_le`), and `[0, 1]` with `G ≡ 1/2`, `φ ≡ 1`
  (`witness_half_integral_comQ_sq_le`).
-/
module

public import ExperimentLib.Papers.LiWager.DirectCLT
public import ExperimentLib.Papers.LiWager.Graphon
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import ExperimentLib.Statistics.DesignBased.AnonymousInterference.Examples

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

namespace LiWagerWitness

open ExperimentLib.Statistics.DesignBased.AnonymousInterference (shareOutcome
  shareOutcomeDeriv shareOutcomeDeriv2 shareOutcome_classF psi_complete_shareOutcome gamma)

lemma degR_complete (n : ℕ) (i : Fin n) : degR (Graph.complete (Fin n)) i = ((n - 1 : ℕ) : ℝ) := by
  unfold degR
  rw [Graph.card_N_complete_fin]

lemma nonempty_complete (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ((Graph.complete (Fin n)).N i).Nonempty :=
  Finset.card_pos.mp (by rw [Graph.card_N_complete_fin]; omega)

/-- **Witness for Theorem 4 (HT).** On `Kₙ` with `π = 1/2`, `fᵢ(1, x) = x`, `fᵢ(0, x) = 0`,
[`√n(τ̂ᴴᵀ − τ̄_DIR) → N(0, 1)`](goal), with every hypothesis of `htEst_clt_of_tendsto_var`
discharged. -/
theorem witness_htEst_clt (hπ0 : (0 : ℝ) < 1 / 2) (hπ1 : (1 / 2 : ℝ) < 1) :
    TendstoInDistribution (fun (n : ℕ) z => Real.sqrt (n : ℝ) *
        (htEst (fun _ : Fin n => (1 / 2 : ℝ))
            (anonOutcome (Graph.complete (Fin n)) (shareOutcome n)) z
          - ade (bernC (1 / 2) hπ0.le hπ1.le)
              (anonOutcome (Graph.complete (Fin n)) (shareOutcome n))))
      atTop id (fun n => (bernC (U := Fin n) (1 / 2) hπ0.le hπ1.le).toMeasure)
      (gaussianReal 0 1) := by
  refine htEst_clt_of_tendsto_var (1 / 2) hπ0 hπ1 (fun n => Graph.complete (Fin n)) shareOutcome
    shareOutcomeDeriv shareOutcomeDeriv2
    1 zero_le_one shareOutcome_classF (fun _ => 1) (fun _ => one_pos) ?_ 1 (1 / 2) zero_le_one
    (by norm_num) ?_ ?_ 1 ?_ HasLaw.id
  · simpa using tendsto_natCast_atTop_atTop
  · refine Eventually.of_forall fun n => ?_
    simp only [degR_complete, one_pow, mul_one, one_mul]
    calc ∑ _i : Fin n, (((n - 1 : ℕ) : ℝ)) ^ 4 ≤ ∑ _i : Fin n, (n : ℝ) ^ 4 :=
          Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.sub_le n 1) 4
      _ = (n : ℝ) ^ 5 := by simp [Finset.card_univ]; ring
  · filter_upwards [eventually_ge_atTop 2] with n hn i
    rw [degR_complete, Nat.cast_sub (by omega : 1 ≤ n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [lw_psi_eq (Graph.complete (Fin n)) (nonempty_complete n hn),
      psi_complete_shareOutcome n hn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_one]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
    norm_num

/-- **Witness for Lemma 2 (HT).** The hypotheses of `E_htEst_remainder_sq_le` hold jointly on `K₃`
with `π = 1/2`, `C = 1` and `δ = 2`, so [its bound applies](goal). -/
theorem witness_E_htEst_remainder_sq_le :
    (bernC (U := Fin 3) (1 / 2) (by norm_num) (by norm_num)).E (fun z =>
        (htEst (fun _ : Fin 3 => (1 / 2 : ℝ))
            (anonOutcome (Graph.complete (Fin 3)) (shareOutcome 3)) z
          - ade (bernC (1 / 2) (by norm_num) (by norm_num))
              (anonOutcome (Graph.complete (Fin 3)) (shareOutcome 3))
          - lwLin (Graph.complete (Fin 3)) (shareOutcome 3)
              (fun i w => shareOutcomeDeriv 3 i w (1 / 2)) (1 / 2) z) ^ 2)
      ≤ 4 * (((1 * (1 / (1 / 2) + 1 / (1 - 1 / 2))) ^ 2
              + 4 * (1 / (1 / 2) + 1 / (1 - 1 / 2)) ^ 2 * 1 ^ 2) / ((Fintype.card (Fin 3) : ℝ) * 2)
          + ((1 * (1 / (1 / 2) + 1 / (1 - 1 / 2))) ^ 2
              + 10 * (1 / (1 / 2) + 1 / (1 - 1 / 2)) ^ 2 * 1 ^ 2)
            * ((∑ i, ∑ j, gamma (Graph.complete (Fin 3)) i j : ℕ) : ℝ)
            / ((Fintype.card (Fin 3) : ℝ) ^ 2 * 2 ^ 3)) :=
  E_htEst_remainder_sq_le (1 / 2) (by norm_num) (by norm_num) (Graph.complete (Fin 3))
    (shareOutcome 3) (shareOutcomeDeriv 3) (shareOutcomeDeriv2 3) 1 zero_le_one
    (shareOutcome_classF 3) 2 (by norm_num)
    (fun i => by rw [degR_complete]; norm_num) (by norm_num)

/-- **Witness for Example 2 with `φ ≥ 0`.** Two cells of mass `1/2` in one community with
`a₀ = a = 1/2` (so `G ≡ 1/2`) and `φ = (1, 0)` satisfy every hypothesis of `half_E_exQ_sq_le`,
so [its bound applies](goal). -/
theorem witness_half_E_exQ_sq_le :
    (1 / 2) * ∑ c : Fin 2, (1 / 2 : ℝ) * exQ (fun _ : Fin 2 => (1 / 2 : ℝ))
        (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 0]
        (fun _ => (0 : Fin 1)) c ^ 2
      ≤ (∑ c : Fin 2, (1 / 2 : ℝ) * (fun _ : Fin 2 => (1 / 2 : ℝ)) c ^ 2)
          / exBar0 (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) ^ 2
          * (∑ d : Fin 2, (1 / 2 : ℝ) * (![1, 0] : Fin 2 → ℝ) d) ^ 2
        + ∑ c : Fin 2, (1 / 2 : ℝ) * ((fun _ : Fin 2 => (1 / 2 : ℝ)) c ^ 2
          / exBar (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
              (fun _ => (0 : Fin 1)) 0 ^ 2
          * exPhiOn (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1, 0] (fun _ => (0 : Fin 1)) 0 ^ 2) := by
  have hb0 : (0 : ℝ) < exBar0 (fun _ => (1 / 2 : ℝ)) (fun _ : Fin 2 => 1 / 2) := by
    simp [exBar0]
  have hb : ∀ k : Fin 1,
      (0 : ℝ) < exBar (fun _ => (1 / 2 : ℝ)) (fun _ : Fin 2 => 1 / 2) (fun _ => (0 : Fin 1)) k := by
    intro k
    fin_cases k
    simp [exBar]
  exact half_E_exQ_sq_le (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) ![1, 0]
    (fun _ => (0 : Fin 1))
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun c => by fin_cases c <;> simp) hb0 hb

/-- **Witness for Example 2's repaired bound.** Types uniform on `[0, 1]`, one community,
`a₀ = a = 1/2` (so `G ≡ 1/2`) and `φ ≡ 1` satisfy every hypothesis of `half_integral_comQ_sq_le`,
so [its bound applies](goal). -/
theorem witness_half_integral_comQ_sq_le :
    (1 / 2) * ∫ u, comQ (volume : Measure unitInterval) (fun _ => 1 / 2) (fun _ => 1 / 2)
        (fun _ => 1) (fun _ => (0 : Fin 1)) u ^ 2
      ≤ (∫ _u : unitInterval, (1 / 2 : ℝ) ^ 2) / (∫ _u : unitInterval, (1 / 2 : ℝ)) ^ 2
          * (∫ _u : unitInterval, (1 : ℝ)) ^ 2
        + ∑ k : Fin 1, (volume : Measure unitInterval).real ((fun _ => (0 : Fin 1)) ⁻¹' {k})
            * ((⨍ _u in (fun _ : unitInterval => (0 : Fin 1)) ⁻¹' {k}, (1 / 2 : ℝ) ^ 2)
              / (⨍ _u in (fun _ : unitInterval => (0 : Fin 1)) ⁻¹' {k}, (1 / 2 : ℝ)) ^ 2)
            * (⨍ _u in (fun _ : unitInterval => (0 : Fin 1)) ⁻¹' {k}, (1 : ℝ)) ^ 2 := by
  refine half_integral_comQ_sq_le (volume : Measure unitInterval) (a0 := fun _ => 1 / 2)
    (a := fun _ => 1 / 2) (φ := fun _ => 1) (com := fun _ => (0 : Fin 1)) measurable_const
    measurable_const measurable_const (integrable_const _) (fun _ => by norm_num)
    (fun _ => by norm_num) (Or.inl fun _ => zero_le_one) (by simp) (fun k => ?_)
  fin_cases k
  simp

end LiWagerWitness

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.LiWagerWitness

@[deprecated (since := "2026-12-13")] alias witness_theorem4 := witness_htEst_clt
@[deprecated (since := "2026-12-13")] alias witness_lemma2 := witness_E_htEst_remainder_sq_le
@[deprecated (since := "2026-12-13")] alias witness_example2 := witness_half_E_exQ_sq_le

end ExperimentLib.LiWagerWitness
