/-
Instances of the sequence theorems for Lindon, Ham, Tingley & Bojinov (arXiv:2210.08589v5): the
hypotheses of Theorem 4.1, Corollary 4.3, the corrected Corollary 4.4, and Theorem 5.5 can all
hold. The design is that of `printed_counterexample`: an intercept and the columns
`(1, -1, 0, 0, …)` and `(1, 0, -1, 0, …)`.
-/
module

public import ExperimentLib.Papers.LindonHamTingley.PrintedContrast
public import ExperimentLib.Papers.LindonHamTingley.Radii

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace ExperimentLib
namespace LindonHamTingley

lemma exX_fullRank : FullRank exX (exZ 0) 4 := by
  refine ⟨exZ_li.comp Sum.inl Sum.inl_injective, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hb
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hb
  simp [exX, exZ] at h1 h3
  linarith

/-- Theorem 4.1 applied to an intercept and one tested column, with `β = 5` and `σ = 2`. -/
theorem olsBF_testMartingale_instance :
    Martingale (fun k => olsBF 1 exX (exZ 0) (4 + k)) (invFil exX 4)
      (lmLaw exX (exZ 0) (fun _ => 5) 0 2) :=
  (olsBF_testMartingale one_pos exX_fullRank (by simp) _ two_pos).1

/-- Corollary 4.3 applied to the same design, with `δ = 3` and `α = 1/20`. -/
theorem olsBF_cs_coverage_instance :
    lmLaw exX (exZ 0) (fun _ => 5) 3 2
        {y | ∃ n, 4 ≤ n ∧ (3 : ℝ) ∉ {d | olsBF 1 exX (exZ 0) n (y - d • exZ 0) ≤ 1 / (1 / 20)}} ≤
      ENNReal.ofReal (1 / 20) :=
  olsBF_cs_coverage one_pos exX_fullRank (by simp) _ _ two_pos (by norm_num)

lemma comb_e0 : comb exZ ![1, 0] = exZ 0 := by simp [comb]

lemma comb_e1 : comb exZ ![0, 1] = exZ 1 := by simp [comb]

lemma exAug_fullRank :
    FullRank (augDesign exX exZ fun _ : Unit => ![0, 1]) (comb exZ ![1, 0]) 4 := by
  refine ⟨?_, fun h => ?_⟩
  · have hinj : Function.Injective (Sum.map id (fun _ : Unit => (1 : Fin 2)) : Unit ⊕ Unit → _) :=
      Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
    convert exZ_li.comp _ hinj using 1
    funext j
    rcases j with j | j
    · rfl
    · simp [augDesign, comb_e1]
  · obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hb
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hb
    simp only [Fintype.sum_sum_type, augDesign, comb_e0, comb_e1] at h1 h3
    simp [exX, exZ] at h1 h3
    linarith

/-- The corrected Corollary 4.4 applied to the contrast `δ₁ = 2` with `δ = (2, 7)`. -/
theorem contrast_testMartingale_instance :
    Martingale (fun k => olsBF 1 (augDesign exX exZ fun _ : Unit => ![0, 1]) (comb exZ ![1, 0])
        (4 + k)) (invFil (augDesign exX exZ fun _ : Unit => ![0, 1]) 4)
      ((lmLaw exX (comb exZ ![2, 7]) 0 1 1).map
        fun y => y - ((2 : ℝ) / (![1, 0] ⬝ᵥ ![1, 0])) • comb exZ ![1, 0]) := by
  refine (contrast_testMartingale one_pos (e := ![1, 0]) (fun h => by simpa using congrFun h 0)
    (fun a ha => ?_) exAug_fullRank (by simp) 0 (by simp) one_pos).1
  rw [range_const, Submodule.mem_span_singleton]
  refine ⟨a 1, ?_⟩
  have h0 : a 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using ha
  funext i
  fin_cases i <;> simp [h0]

/-- Theorem 5.5 at `g = 1`, `α = 1/2`, `r = k = 1`. -/
theorem radii_instance :
    Tendsto (fun n : ℕ => (tRadius 1 (1 / 2) 1 1 n).toReal / gaussRadius 1 (1 / 2) 1 n) atTop
      (𝓝 1) :=
  (tendsto_tRadius_div_gaussRadius one_pos (by norm_num) (by norm_num) one_pos).2

end LindonHamTingley
end ExperimentLib
