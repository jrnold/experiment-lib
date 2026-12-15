/-
M22: Hu, Li & Wager, "Average direct and indirect causal effects under interference",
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
* §3: `hhDE_bernoulli` (Hudgens–Halloran's direct effect is the ADE under Bernoulli designs);
  `hh_crd_counterexample` (not under complete randomization: HH ≠ 0 with no direct effects);
  the printed `τ_IE(π, π')` compares `E_π` with itself (`ieContrast_self`); normalizing the AIE
  as `τ_AMR` does breaks Theorem 1 (`amr_normalization_counterexample`).
* Remark 2: `remark_aie` (`τ_AIE = (n − 1)/√(nπ(1 − π))`); the printed `√n` is wrong
  (`remark_aie_counterexample`: `n = 4`, `π = 1/2` gives `3`, not `2`).
-/
module

public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.Design.OneOfTwo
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

/-- **§3: under complete randomization `τ_HH,DE` can be nonzero with no direct effects**:
`τ_ADE = 0` but `τ_HH,DE = −1/2`. -/
theorem hh_crd_counterexample :
    ade oneOfTwo hhCexOutcome = 0 ∧ hhDE oneOfTwo hhCexOutcome = -1 / 2 := by
  constructor
  · unfold ade
    have : ∀ i z, pairEffect hhCexOutcome i i z = 0 := by
      intro i z
      fin_cases i <;> simp [pairEffect, hhCexOutcome, Function.update_of_ne]
    simp [FiniteDesign.E_congr _ (this _)]
  · simp [hhDE, armMean, oneOfTwo, FiniteDesign.E_map, coinDesign_E, Fin.sum_univ_two,
      hhCexOutcome]
    norm_num

/-- The [indirect-effect contrast of two designs](goal),
`(1/n) ∑ᵢ (E_D[Yᵢ(wᵢ = 0; W₋ᵢ)] − E_D'[Yᵢ(wᵢ = 0; W₋ᵢ)])` (Hudgens & Halloran; §3's
`τ_IE(π, π')` with `D, D'` the Bernoulli designs). -/
noncomputable def ieContrast (D D' : FiniteDesign (U → Bool)) (y : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (D.E (fun z => y i (Function.update z i false))
    - D'.E (fun z => y i (Function.update z i false)))

/-- §3's display of `τ_IE(π, π')` takes both expectations under `π`, which makes it zero for
every outcome schedule: a typo for `E_π − E_π'`. -/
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

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias hlw_theorem1 := infEffect_eq_aoe
@[deprecated (since := "2026-12-13")] alias hlw_theorem1_const := deriv_bernPoly_const_eq_aoe
@[deprecated (since := "2026-12-13")] alias hlw_theorem2 := E_htAIE_eq_aie_of_respectsGraph
@[deprecated (since := "2026-12-13")] alias hlw_theorem2_complete := E_htAIE_eq_aie_complete
@[deprecated (since := "2026-12-13")] alias theorem2_graph_needed := htAIE_biased_of_missing_edge

end ExperimentLib
