/-
Hu, Li & Wager, "Average direct and indirect causal effects under interference",
Biometrika 109(4):1165–1172, 2022 (arXiv:2104.03802). See
`docs/notes/hu-li-wager-proof-check.md`.

Estimands (`ade`, `aie`, `aoe`) and the HT building blocks are in `DirectIndirect.lean`; the
Bernoulli expectation as a polynomial in `π` is in `BernoulliPoly.lean`. Definition 4, Theorems 1
and 2 and Appendix A are in `Core/Model/DirectIndirectBernoulli.lean` (other papers use them);
`oneOfTwo` is in `Core/Design/OneOfTwo.lean`.

* Definition 4 and Theorem 1: `infEffect` (the infinitesimal policy effect
  `∑ₖ ∂/∂πₖ E_π[Ȳ]`); `infEffect_eq_sum_margEffect` (any real `π`); `infEffect_eq_aoe`
  (`τ_AOE(π) = τ_INF(π)` for every Bernoulli design); the constant-`π` form
  `deriv_bernPoly_const_eq_aoe` and `infEffect_const` (`τ_INF = d/dπ₀ E_{π₀}[Ȳ]`).
* Appendix A: `hlw_ht_ade_unbiased` (Sävje et al., via Causalean's `htEst_unbiased`);
  Theorem 2 `E_htAIE_eq_aie_of_respectsGraph` (the HT estimator of the AIE is unbiased under the
  network condition (A.2)); `E_htAIE_eq_aie_complete` (no graph needed); the condition is needed:
  `htAIE_biased_of_missing_edge`.
* Remark 1: `exists_unbiased_ade_aie` (in a Bernoulli design both effects have an unbiased
  estimator that uses only the assignment and the observed outcomes).
* §3: `hhDE_bernoulli` (Hudgens–Halloran's direct effect is the ADE under Bernoulli designs);
  `hh_crd_counterexample` (not under complete randomization: HH ≠ 0 although no unit's own
  treatment affects it); `hhIE_bernoulli` (the conditional-mean indirect effect of two Bernoulli
  trials is `τ_IE(π, π')`, with the second expectation under `π'`); the printed display has `E_π`
  twice, and read literally is zero (`ieContrast_self`); normalizing the AIE as `τ_AMR` does
  breaks Theorem 1 (`amr_normalization_counterexample`).
* Remark 2: `remark_aie` (`τ_AIE = (n − 1)/√(nπ(1 − π))`); the printed `√n` is wrong
  (`remark_aie_counterexample`: `n = 4`, `π = 1/2` gives `3`, not `2`), but `τ_AIE` does diverge
  at the rate `√n` (`remark_aie_tendsto`).
-/
module

public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.Design.OneOfTwo
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

variable (y : U → (U → Bool) → ℝ)

/-! ### Theorems 1 and 2 and Appendix A

`infEffect_eq_aoe` (Theorem 1), `E_htAIE_eq_aie_of_respectsGraph` (Theorem 2) and
`hlw_ht_ade_unbiased` (Appendix A) are in `Core/Model/DirectIndirectBernoulli`; other papers use
them. -/

/-- Unit 1's outcome is unit 0's treatment; unit 0's outcome is zero. -/
def graphCexOutcome : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun j z => if j = 1 then (if z 0 then 1 else 0) else 0

/-- **Condition (A.2) is needed.** If the analyst's graph misses the edge `0 → 1`, the HT
estimator is identically zero while the AIE is `1/2`, under every Bernoulli design. -/
theorem htAIE_biased_of_missing_edge (π : Fin 2 → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) :
    ¬ RespectsGraph (fun _ _ => False) graphCexOutcome
      ∧ (bernoulliDesign π hp0 hp1).E (htAIE π (fun _ _ => False) graphCexOutcome) = 0
      ∧ aie (bernoulliDesign π hp0 hp1) graphCexOutcome = 1 / 2 := by
  have h01 : ∀ z, pairEffect graphCexOutcome 0 1 z = 1 := fun z => by
    simp [pairEffect, graphCexOutcome]
  have h10 : ∀ z, pairEffect graphCexOutcome 1 0 z = 0 := fun z => by
    simp [pairEffect, graphCexOutcome]
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h 0 1 (by decide) (fun h => h) (fun _ => false)
    rw [h01] at this
    exact one_ne_zero this
  · unfold htAIE
    simp
  · unfold aie
    have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [Fin.sum_univ_two, e0, e1, Finset.sum_singleton, Finset.sum_singleton,
      FiniteDesign.E_congr _ h01, FiniteDesign.E_congr _ h10, FiniteDesign.E_const,
      FiniteDesign.E_const]
    norm_num

/-- **Remark 1.** In a Bernoulli design with probabilities in `(0, 1)`, both `τ_ADE` and `τ_AIE`
admit an unbiased estimator: a function of the assignment and the observed outcomes `Yⱼ(W)` whose
mean is the effect for every outcome schedule. The witnesses are the Horvitz–Thompson estimators
of Appendix A, the second one on the complete graph. -/
theorem exists_unbiased_ade_aie (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) :
    ∃ Tade Taie : (U → Bool) → (U → ℝ) → ℝ, ∀ y : U → (U → Bool) → ℝ,
      (bernoulliDesign π hp0 hp1).E (fun z => Tade z (fun j => y j z))
          = ade (bernoulliDesign π hp0 hp1) y
        ∧ (bernoulliDesign π hp0 hp1).E (fun z => Taie z (fun j => y j z))
          = aie (bernoulliDesign π hp0 hp1) y :=
  ⟨fun z o => Causalean.Experimentation.UnknownInterference.htEst π (fun j _ => o j) z,
    fun z o => htAIE π (fun _ _ => True) (fun j _ => o j) z,
    fun y => ⟨hlw_ht_ade_unbiased y π hp0 hp1 hp0' hp1',
      E_htAIE_eq_aie_complete y π hp0 hp1 hp0' hp1'⟩⟩

/-! ### §3: the Hudgens–Halloran direct effect -/

/-- The [arm mean](goal) `E[X | Wᵢ = b]` under [a design](hyp:D), as a ratio of
expectations. -/
noncomputable def armMean (D : FiniteDesign (U → Bool)) (i : U) (b : Bool)
    (X : (U → Bool) → ℝ) : ℝ :=
  D.E (fun z => (if z i = b then (1 : ℝ) else 0) * X z)
    / D.E (fun z => if z i = b then (1 : ℝ) else 0)

/-- [Hudgens & Halloran's direct effect](goal) `(1/n) ∑ᵢ (E[Yᵢ | Wᵢ = 1] − E[Yᵢ | Wᵢ = 0])`. -/
noncomputable def hhDE (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (armMean D i true (y i) - armMean D i false (y i))

lemma armMean_bernoulli (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) (i : U)
    (b : Bool) (hb : coinW (π i) b ≠ 0) (X : (U → Bool) → ℝ) :
    armMean (bernoulliDesign π hp0 hp1) i b X
      = (bernoulliDesign π hp0 hp1).E (fun z => X (Function.update z i b)) := by
  have hden := E_ind_mul_bernoulli π hp0 hp1 i b (fun _ => 1)
  simp only [mul_one, FiniteDesign.E_const] at hden
  rw [armMean, E_ind_mul_bernoulli, hden, mul_div_cancel_left₀ _ hb]

/-- **§3: in a Bernoulli design `τ_HH,DE = τ_ADE`** (probabilities in `(0, 1)`). -/
theorem hhDE_bernoulli (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, π i ≠ 0) (hp1' : ∀ i, (1 : ℝ) - π i ≠ 0) :
    hhDE (bernoulliDesign π hp0 hp1) y = ade (bernoulliDesign π hp0 hp1) y := by
  unfold hhDE ade
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [armMean_bernoulli π hp0 hp1 i true (by simpa [coinW] using hp0' i),
    armMean_bernoulli π hp0 hp1 i false (by simpa [coinW] using hp1' i), ← FiniteDesign.E_sub]
  rfl

/-- Unit 0's outcome is unit 1's treatment; unit 1's outcome is zero. No unit's own treatment
affects its outcome. -/
def hhCexOutcome : Fin 2 → (Fin 2 → Bool) → ℝ :=
  fun j z => if j = 0 then (if z 1 then 1 else 0) else 0

/-- **§3: under complete randomization `τ_HH,DE` can be nonzero with no direct effects**: no
unit's own treatment changes its outcome at any assignment, so `τ_ADE = 0`, but
`τ_HH,DE = −1/2`. -/
theorem hh_crd_counterexample :
    (∀ i z, pairEffect hhCexOutcome i i z = 0) ∧ ade oneOfTwo hhCexOutcome = 0
      ∧ hhDE oneOfTwo hhCexOutcome = -1 / 2 := by
  have h0 : ∀ i z, pairEffect hhCexOutcome i i z = 0 := by
    intro i z
    fin_cases i <;> simp [pairEffect, hhCexOutcome, Function.update_of_ne]
  refine ⟨h0, ?_, ?_⟩
  · unfold ade
    simp [FiniteDesign.E_congr _ (h0 _)]
  · simp [hhDE, armMean, oneOfTwo, FiniteDesign.E_map, coinDesign_E, Fin.sum_univ_two,
      hhCexOutcome]
    norm_num

/-- The [indirect-effect contrast of two designs](goal),
`(1/n) ∑ᵢ (E_D[Yᵢ(wᵢ = 0; W₋ᵢ)] − E_D'[Yᵢ(wᵢ = 0; W₋ᵢ)])` (Hudgens & Halloran; §3's
`τ_IE(π, π')` with `D, D'` the Bernoulli designs). -/
noncomputable def ieContrast (D D' : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (D.E (fun z => y i (Function.update z i false))
    - D'.E (fun z => y i (Function.update z i false)))

/-- [Hudgens & Halloran's indirect effect of two designs](goal), written as §3 writes their direct
effect, with conditional expectations: `(1/n) ∑ᵢ (E_D[Yᵢ | Wᵢ = 0] − E_D'[Yᵢ | Wᵢ = 0])`. -/
noncomputable def hhIE (D D' : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (armMean D i false (y i) - armMean D' i false (y i))

/-- **§3: comparing two Bernoulli trials, the conditional-mean indirect effect reduces to
`τ_IE(π, π') = (1/n) ∑ᵢ (E_π[Yᵢ(wᵢ = 0; W₋ᵢ)] − E_π'[Yᵢ(wᵢ = 0; W₋ᵢ)])`**, for probabilities
below 1. This is the display with its second expectation under `π'`. -/
theorem hhIE_bernoulli (π π' : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (hp0' : ∀ i, 0 ≤ π' i) (hp1' : ∀ i, π' i ≤ 1) (h : ∀ i, (1 : ℝ) - π i ≠ 0)
    (h' : ∀ i, (1 : ℝ) - π' i ≠ 0) :
    hhIE (bernoulliDesign π hp0 hp1) (bernoulliDesign π' hp0' hp1') y
      = ieContrast (bernoulliDesign π hp0 hp1) (bernoulliDesign π' hp0' hp1') y := by
  unfold hhIE ieContrast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [armMean_bernoulli π hp0 hp1 i false (by simpa [coinW] using h i),
    armMean_bernoulli π' hp0' hp1' i false (by simpa [coinW] using h' i)]

/-- §3's display of `τ_IE(π, π')` prints `E_π` in both terms. Read literally it is zero for every
outcome schedule, so the second term is a typo for `E_π'`. -/
theorem ieContrast_self (D : FiniteDesign (U → Bool)) : ieContrast D D y = 0 := by
  simp [ieContrast]

/-- The [AIE normalized by the number of summands](goal), the analogue of `τ_AMR`'s
`|S_i(d)|⁻¹` with `S_i = U ∖ {i}`. -/
noncomputable def aieNorm (D : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) *
    ∑ i, (1 / ((Fintype.card U : ℝ) - 1)) * ∑ j ∈ univ.erase i, D.E (pairEffect y i j)

/-- Every unit's treatment adds one to every other unit's outcome. -/
noncomputable def amrCexOutcome : Fin 3 → (Fin 3 → Bool) → ℝ :=
  linB (fun _ => 0) (fun i j => if i = j then 0 else 1)

/-- **§3: normalizing the AIE as `τ_AMR` does breaks Theorem 1.** With three units each
affecting the other two, `τ_AIE = 2` but the normalized version is `1`, so
`τ_ADE + normalized ≠ τ_INF`, under every Bernoulli design. -/
theorem amr_normalization_counterexample (π : Fin 3 → ℝ) (hp0 : ∀ i, 0 ≤ π i)
    (hp1 : ∀ i, π i ≤ 1) :
    aie (bernoulliDesign π hp0 hp1) amrCexOutcome = 2
      ∧ aieNorm (bernoulliDesign π hp0 hp1) amrCexOutcome = 1
      ∧ ade (bernoulliDesign π hp0 hp1) amrCexOutcome
          + aieNorm (bernoulliDesign π hp0 hp1) amrCexOutcome ≠ infEffect π amrCexOutcome := by
  set D := bernoulliDesign π hp0 hp1
  have hsum : ∀ i : Fin 3, ∑ j ∈ univ.erase i, D.E (pairEffect amrCexOutcome i j) = 2 := by
    intro i
    have : ∀ j ∈ univ.erase i, D.E (pairEffect amrCexOutcome i j) = 1 := fun j hj => by
      rw [amrCexOutcome, E_pairEffect_linB, if_neg (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hade : ade D amrCexOutcome = 0 := by
    rw [amrCexOutcome, ade_linB]; simp
  have haie : aie D amrCexOutcome = 2 := by
    unfold aie; simp only [hsum]; norm_num
  have hnorm : aieNorm D amrCexOutcome = 1 := by
    unfold aieNorm; simp only [hsum]; norm_num
  refine ⟨haie, hnorm, ?_⟩
  rw [infEffect_eq_aoe amrCexOutcome π hp0 hp1, aoe_eq_ade_add_aie, hade, hnorm, haie]
  norm_num

/-! ### Remark 2: the `1/n` scaling -/

/-- [Remark 2's outcome](goal) `Yᵢ(w) = (∑ⱼ wⱼ − nπ)/√(nπ(1 − π))` for [a probability](hyp:π). -/
noncomputable def remarkOutcome (π : ℝ) : U → (U → Bool) → ℝ := fun _ z =>
  ((∑ k, if z k then (1 : ℝ) else 0) - (Fintype.card U : ℝ) * π)
    / Real.sqrt ((Fintype.card U : ℝ) * π * (1 - π))

lemma pairEffect_remarkOutcome (π : ℝ) (i j : U) (z : U → Bool) :
    pairEffect (remarkOutcome π) i j z = 1 / Real.sqrt ((Fintype.card U : ℝ) * π * (1 - π)) := by
  unfold pairEffect remarkOutcome
  rw [← sub_div, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Function.update_of_ne hk]
  · simp

/-- **Remark 2, corrected.** Under every design, `τ_AIE = (n − 1)/√(nπ(1 − π))`. -/
theorem remark_aie [Nonempty U] (D : FiniteDesign (U → Bool)) (π : ℝ) :
    aie D (remarkOutcome (U := U) π)
      = ((Fintype.card U : ℝ) - 1) / Real.sqrt ((Fintype.card U : ℝ) * π * (1 - π)) := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold aie
  simp only [fun i j => FiniteDesign.E_congr D (pairEffect_remarkOutcome (U := U) π i j),
    FiniteDesign.E_const, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, nsmul_eq_mul]
  have h1 : (1 : ℕ) ≤ Fintype.card U := Fintype.card_pos
  push_cast [h1]
  field_simp

/-- **Remark 2's `τ_AIE = √n` is wrong**: with `n = 4` and `π = 1/2` the scale
`√(nπ(1 − π))` is `1`, and `τ_AIE = 3`, not `√4 = 2`. -/
theorem remark_aie_counterexample (D : FiniteDesign (Fin 4 → Bool)) :
    aie D (remarkOutcome (U := Fin 4) (1 / 2)) = 3 ∧ Real.sqrt 4 = 2 := by
  rw [remark_aie]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, h4⟩
  norm_num

/-- **Remark 2's point holds for the corrected value.** For `0 < π < 1` and any sequence of
designs on `n + 1` units, `τ_AIE/√(n + 1) → 1/√(π(1 − π))`, so `τ_AIE` diverges at the rate `√n`.
The limit is at least `2`, so `√n` is not the right leading term either. -/
theorem remark_aie_tendsto {π : ℝ} (h0 : 0 < π) (h1 : π < 1)
    (D : ∀ n : ℕ, FiniteDesign (Fin (n + 1) → Bool)) :
    Filter.Tendsto (fun n : ℕ => aie (D n) (remarkOutcome (U := Fin (n + 1)) π)
        / Real.sqrt ((n : ℝ) + 1)) Filter.atTop (nhds (1 / Real.sqrt (π * (1 - π))))
      ∧ Filter.Tendsto (fun n : ℕ => aie (D n) (remarkOutcome (U := Fin (n + 1)) π))
        Filter.atTop Filter.atTop
      ∧ 2 ≤ 1 / Real.sqrt (π * (1 - π)) := by
  have hc : 0 < π * (1 - π) := mul_pos h0 (sub_pos.mpr h1)
  have hs : 0 < Real.sqrt (π * (1 - π)) := Real.sqrt_pos.mpr hc
  have hn : ∀ n : ℕ, 0 < Real.sqrt ((n : ℝ) + 1) := fun n => Real.sqrt_pos.mpr (by positivity)
  have key : ∀ n : ℕ, aie (D n) (remarkOutcome (U := Fin (n + 1)) π) / Real.sqrt ((n : ℝ) + 1)
      = (n : ℝ) / ((n : ℝ) + 1) * (1 / Real.sqrt (π * (1 - π))) := by
    intro n
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    rw [remark_aie, Fintype.card_fin]
    push_cast
    rw [mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), add_sub_cancel_right,
      div_div, mul_right_comm, hsq, div_mul_div_comm, mul_one]
  have hlim : Filter.Tendsto (fun n : ℕ => aie (D n) (remarkOutcome (U := Fin (n + 1)) π)
      / Real.sqrt ((n : ℝ) + 1)) Filter.atTop (nhds (1 / Real.sqrt (π * (1 - π)))) := by
    simp only [key]
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (1 / Real.sqrt (π * (1 - π)))
  have hroot : Filter.Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨hlim, ?_, ?_⟩
  · refine (hlim.pos_mul_atTop (by positivity) hroot).congr fun n => ?_
    exact div_mul_cancel₀ _ (hn n).ne'
  · rw [le_div_iff₀ hs]
    have : Real.sqrt (π * (1 - π)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_nonneg (π - 1 / 2)]
    linarith

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias hlw_theorem1 := infEffect_eq_aoe
@[deprecated (since := "2026-12-13")] alias hlw_theorem1_const := deriv_bernPoly_const_eq_aoe
@[deprecated (since := "2026-12-13")] alias hlw_theorem2 := E_htAIE_eq_aie_of_respectsGraph
@[deprecated (since := "2026-12-13")] alias hlw_theorem2_complete := E_htAIE_eq_aie_complete
@[deprecated (since := "2026-12-13")] alias theorem2_graph_needed := htAIE_biased_of_missing_edge

end ExperimentLib
