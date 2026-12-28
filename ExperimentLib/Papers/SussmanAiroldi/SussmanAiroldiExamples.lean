module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANASIA
@[expose] public section

/-!
# Sussman and Airoldi: the NIA form of `β̄`, and Examples 5.6 and 5.7

## Main definitions

* `niaOut`: the NIA parametrization
  `Yᵢ(z) = αᵢ + βᵢ zᵢ + Γᵢ(Nᵢᶻ) + zᵢ Δᵢ(Nᵢᶻ)`, with `Nᵢᶻ` the set of treated in-neighbors.
* `completeNbhd`: the complete network.
* `completeHtW`, `completeHtPrinted`: the Horvitz–Thompson weights of Example 5.6 with and without
  the factor `1/n`.

## Main results

* `nia_iff`, `dirEffect_niaOut`: NIA is the parametrization, and `β̄` is the mean of the `βᵢ`.
* `complete_nia_exists_lue_iff`, `completeHtW_isLUE`, `completeHtPrinted_not_isLUE`,
  `complete_dimW_not_isLUE`, `complete_no_lue`, `complete_mixture_exists_lue`: Example 5.6.
* `nia_exists_lue_of_fullSupport`, `bernoulli_exists_lue`: Bernoulli trials admit an LUE on every
  network.
* `tt_no_lue_sania_card`: Example 5.7 for any number treated.

## References

* D. L. Sussman and E. M. Airoldi, "Elements of estimation theory for causal effects in the
  presence of network interference", arXiv:1702.03578. See
  `docs/notes/sussman-airoldi-proof-check.md`.
-/

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.SussmanAiroldi

variable {U Ω : Type*} [Fintype U] [DecidableEq U] [Fintype Ω]

/-! ### §4.2: `β̄` under NIA -/

section NIAForm

variable (g : InNbhd U)

/-- The [treated in-neighbors](goal) `Nᵢᶻ` of [unit `i`](hyp:i) under [an assignment](hyp:z). -/
def treatedNbrs (i : U) (z : U → Bool) : Finset U := (g.N i).filter fun j => z j = true

/-- The [NIA parametrization](goal) (S&A §4.1.1):
`Yᵢ(z) = αᵢ + βᵢ zᵢ + Γᵢ(Nᵢᶻ) + zᵢ Δᵢ(Nᵢᶻ)`. -/
noncomputable def niaOut (α β : U → ℝ) (Γ Δ : U → Finset U → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => α i + β i * treatInd i z + Γ i (treatedNbrs g i z)
    + treatInd i z * Δ i (treatedNbrs g i z)

omit [Fintype U] in
/-- **The NIA parametrization.** [An outcome function satisfies NIA iff it is `niaOut` for some
parameters with `Γᵢ(∅) = Δᵢ(∅) = 0`](goal). -/
theorem nia_iff (μ : U → (U → Bool) → ℝ) :
    NIA g μ ↔ ∃ (α β : U → ℝ) (Γ Δ : U → Finset U → ℝ),
      (∀ i, Γ i ∅ = 0) ∧ (∀ i, Δ i ∅ = 0) ∧ μ = niaOut g α β Γ Δ := by
  constructor
  · intro h
    let ind : Finset U → U → Bool := fun s j => decide (j ∈ s)
    have hind0 : ind ∅ = fun _ => false := by funext j; simp [ind]
    have hind1 : ∀ i, ind {i} = unitAlloc i true := by
      intro i; funext j; by_cases hj : j = i <;> simp [ind, unitAlloc, hj]
    refine ⟨fun i => μ i (fun _ => false),
      fun i => μ i (unitAlloc i true) - μ i (fun _ => false),
      fun i s => μ i (ind s) - μ i (fun _ => false),
      fun i s => μ i (ind (insert i s)) - μ i (ind s)
        - (μ i (unitAlloc i true) - μ i (fun _ => false)),
      fun i => by simp [hind0], fun i => by simp [hind0, hind1], ?_⟩
    funext i z
    have hi : i ∉ treatedNbrs g i z := fun hc => g.irrefl i (Finset.mem_filter.mp hc).1
    have hmem : ∀ j ∈ g.N i, (j ∈ treatedNbrs g i z ↔ z j = true) := fun j hj => by
      simp [treatedNbrs, hj]
    cases hz : z i
    · have e : μ i z = μ i (ind (treatedNbrs g i z)) := by
        refine h i _ _ (by simp [ind, hi, hz]) fun j hj => ?_
        rw [Bool.eq_iff_iff]
        simp [ind, hmem j hj]
      simp [niaOut, treatInd, hz, e]
    · have e : μ i z = μ i (ind (insert i (treatedNbrs g i z))) := by
        refine h i _ _ (by simp [ind, hz]) fun j hj => ?_
        have hji : j ≠ i := fun hc => g.irrefl i (hc ▸ hj)
        rw [Bool.eq_iff_iff]
        simp [ind, hmem j hj, hji]
      simp only [niaOut, treatInd, hz, ite_true, e]
      ring
  · rintro ⟨α, β, Γ, Δ, _, _, rfl⟩ i z z' h1 h2
    have : treatedNbrs g i z = treatedNbrs g i z' :=
      Finset.filter_congr fun j hj => by rw [h2 j hj]
    simp only [niaOut, treatInd, h1, this]

/-- **§4.2 under NIA.** With [`Δᵢ(∅) = 0`](hyp:hΔ), [`β̄` is the mean of the `βᵢ`](goal). -/
theorem dirEffect_niaOut (α β : U → ℝ) (Γ Δ : U → Finset U → ℝ) (hΔ : ∀ i, Δ i ∅ = 0) :
    dirEffect (niaOut g α β Γ Δ) = (1 / (Fintype.card U : ℝ)) * ∑ i, β i := by
  unfold dirEffect
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : treatedNbrs g i (unitAlloc i true) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j hj => by
      simp [unitAlloc, show j ≠ i from fun h => g.irrefl i (h ▸ hj)]
  have h0 : treatedNbrs g i (fun _ => false) = ∅ := by simp [treatedNbrs]
  simp [niaOut, h1, h0, hΔ, treatInd]

end NIAForm

/-! ### Bernoulli trials admit an LUE -/

/-- [A design that can produce every assignment](hyp:hfull) [admits an LUE of `β̄` under NIA, on
every network](goal), hence under every submodel. -/
theorem nia_exists_lue_of_fullSupport (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)
    (hfull : ∀ z, ∃ ω, 0 < D.p ω ∧ a ω = z) : ∃ w, IsLUE D a (NIA g) dirEffect w := by
  refine (nia_exists_lue_iff g D a).2 fun i => ⟨?_, ?_⟩
  · obtain ⟨ω, hω, h⟩ := hfull (unitAlloc i true)
    exact ⟨ω, hω, by simp [h], by rw [h]; exact g.tdeg_unitAlloc_self i true⟩
  · obtain ⟨ω, hω, h⟩ := hfull (fun _ => false)
    exact ⟨ω, hω, by simp [h], by rw [h]; exact g.tdeg_const_false i⟩

/-- **Bernoulli trials (Examples 5.6 and 5.7).** For [treatment probabilities strictly between zero
and one](hyp:h0,h1), [the Bernoulli design admits an LUE of `β̄` on every network, under NIA and
under SANIA](goal). -/
theorem bernoulli_exists_lue (g : InNbhd U) (p : U → ℝ) (h0 : ∀ i, 0 < p i)
    (h1 : ∀ i, p i < 1) :
    (∃ w, IsLUE (bernoulliDesign p (fun i => (h0 i).le) (fun i => (h1 i).le)) id (NIA g)
      dirEffect w) ∧
    ∃ w, IsLUE (bernoulliDesign p (fun i => (h0 i).le) (fun i => (h1 i).le)) id (SANIA g)
      dirEffect w := by
  obtain ⟨w, hw⟩ := nia_exists_lue_of_fullSupport g
    (bernoulliDesign p (fun i => (h0 i).le) (fun i => (h1 i).le)) id fun z =>
      ⟨z, by
        change 0 < ∏ i, cond (z i) (p i) (1 - p i)
        refine Finset.prod_pos fun i _ => ?_
        cases z i
        · exact sub_pos.mpr (h1 i)
        · exact h0 i, rfl⟩
  exact ⟨⟨w, hw⟩, w, fun μ hμ => hw μ hμ.nia⟩

/-! ### Example 5.6: the complete network -/

section Complete

/-- The [complete network](goal): every other unit is an in-neighbor. -/
def completeNbhd : InNbhd U := ⟨fun i => Finset.univ.erase i, fun i => by simp⟩

/-- On the complete network, [unit `i` is in arm `t` with no treated neighbor iff the assignment
is `t eᵢ`](goal). -/
lemma complete_cell_iff (i : U) (z : U → Bool) (t : Bool) :
    (z i = t ∧ (completeNbhd : InNbhd U).tdeg z i = 0) ↔ z = unitAlloc i t := by
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j = i
    · subst hj; simpa using h1
    · have := InNbhd.nbr_false_of_tdeg_zero _ h2 j (by simp [completeNbhd, hj])
      simp [unitAlloc, hj, this]
  · rintro rfl
    exact ⟨by simp, InNbhd.tdeg_unitAlloc_self _ i t⟩

/-- On the complete network [every outcome function satisfies NIA](goal). -/
lemma complete_nia (μ : U → (U → Bool) → ℝ) : NIA completeNbhd μ := by
  intro i z z' h1 h2
  have : z = z' := by
    funext j
    by_cases hj : j = i
    · rw [hj, h1]
    · exact h2 j (by simp [completeNbhd, hj])
  rw [this]

variable (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- **Example 5.6, existence under NIA.** On the complete network [an LUE of `β̄` exists iff every
`eᵢ` and the all-control assignment have positive probability](goal). -/
theorem complete_nia_exists_lue_iff [Nonempty U] :
    (∃ w, IsLUE D a (NIA completeNbhd) dirEffect w) ↔
      (∀ i, ∃ ω, 0 < D.p ω ∧ a ω = unitAlloc i true) ∧
        ∃ ω, 0 < D.p ω ∧ a ω = fun _ => false := by
  rw [nia_exists_lue_iff]
  simp only [complete_cell_iff, unitAlloc_false]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, (h (Classical.arbitrary U)).2⟩
  · rintro ⟨h1, h0⟩ i
    exact ⟨h1 i, h0⟩

/-- The [Horvitz–Thompson weights of Example 5.6 with the factor `1/n`](goal):
`(1/n)(1{z = eᵢ}/p(eᵢ) − 1{z = 0}/p(0))`. -/
noncomputable def completeHtW : Ω → U → ℝ := fun ω i =>
  (1 / (Fintype.card U : ℝ)) *
    ((if a ω = unitAlloc i true then 1 else 0) / D.Pr (fun ω => a ω = unitAlloc i true)
      - (if a ω = fun _ => false then 1 else 0) / D.Pr (fun ω => a ω = fun _ => false))

/-- The [Horvitz–Thompson weights printed in Example 5.6](goal):
`1{z = eᵢ}/p(eᵢ) − 1{z = 0}/p(0)`. -/
noncomputable def completeHtPrinted : Ω → U → ℝ := fun ω i =>
  (if a ω = unitAlloc i true then 1 else 0) / D.Pr (fun ω => a ω = unitAlloc i true)
    - (if a ω = fun _ => false then 1 else 0) / D.Pr (fun ω => a ω = fun _ => false)

/-- **Example 5.6, corrected.** On the complete network, if [every `eᵢ` and the all-control
assignment have positive probability](hyp:h1,h0), [the Horvitz–Thompson weights with the factor
`1/n` are an LUE of `β̄` under NIA](goal). -/
theorem completeHtW_isLUE (h1 : ∀ i, 0 < D.Pr (fun ω => a ω = unitAlloc i true))
    (h0 : 0 < D.Pr (fun ω => a ω = fun _ => false)) :
    IsLUE D a (NIA completeNbhd) dirEffect (completeHtW D a) := by
  have hp : ∀ i t, prop D (degExpo completeNbhd a) id i (t, 0)
      = D.Pr (fun ω => a ω = unitAlloc i t) := fun i t =>
    D.Pr_congr _ _ fun ω => by
      rw [← complete_cell_iff]; simp [expo, degExpo]
  have hW : completeHtW D a = stratHT completeNbhd D a (fun _ => 0) := by
    funext ω i
    simp only [stratHT, hp, expoInd_degExpo, complete_cell_iff, unitAlloc_false, completeHtW]
  rw [hW]
  refine nia_isLUE_stratHT_zero completeNbhd D a fun i => ⟨?_, ?_⟩
  · rw [hp]; exact h1 i
  · rw [hp]; simpa only [unitAlloc_false] using h0

/-- **The weights printed in Example 5.6 are biased.** With [two or more units](hyp:inst), and
[every `eᵢ` and the all-control assignment having positive probability](hyp:h1,h0), [the printed
estimator has expectation `n β̄` for every outcome function, so it is not an LUE of `β̄`](goal). -/
theorem completeHtPrinted_not_isLUE [inst : Nontrivial U]
    (h1 : ∀ i, 0 < D.Pr (fun ω => a ω = unitAlloc i true))
    (h0 : 0 < D.Pr (fun ω => a ω = fun _ => false)) :
    (∀ μ, D.E (linEst a (completeHtPrinted D a) μ) = (Fintype.card U : ℝ) * dirEffect μ) ∧
    ¬ IsLUE D a (NIA completeNbhd) dirEffect (completeHtPrinted D a) := by
  have hn : (1 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.one_lt_card
  have hn0 : (Fintype.card U : ℝ) ≠ 0 := by positivity
  have hE : ∀ μ, D.E (linEst a (completeHtPrinted D a) μ)
      = (Fintype.card U : ℝ) * dirEffect μ := by
    intro μ
    rw [← completeHtW_isLUE D a h1 h0 μ (complete_nia μ), ← FiniteDesign.E_const_mul]
    refine D.E_congr fun ω => ?_
    simp only [linEst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [completeHtPrinted, completeHtW]
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hn0, one_mul]
  refine ⟨hE, fun h => ?_⟩
  have e := (hE _).symm.trans (h (fun i z => treatInd i z) (complete_nia _))
  have hd : dirEffect (fun (i : U) z => treatInd i z) = 1 := by
    simp [dirEffect, treatInd, unitAlloc, hn0]
  rw [hd] at e
  linarith

/-- **Example 5.6, the naive estimator.** On the complete network with [two or more
units](hyp:inst), [the difference in means is not an LUE of `β̄` under NIA, whatever the
design](goal). Unbiasedness would need `p(e₀) > 0`, and at `e₀` the naive weights of the control
units would have to vanish. -/
theorem complete_dimW_not_isLUE [inst : Nontrivial U] :
    ¬ IsLUE D a (NIA completeNbhd) dirEffect (fun ω => dimW (a ω)) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne U
  have hn : (1 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.one_lt_card
  -- the indicator of `eᵢ` as the outcome of a single unit `k`
  let μ : U → U → (U → Bool) → ℝ := fun k l z =>
    if l = k then (if z = unitAlloc i true then 1 else 0) else 0
  have hne0 : (fun _ => false : U → Bool) ≠ unitAlloc i true := fun hc => by
    have := congrFun hc i; simp at this
  have hE : ∀ k, D.E (linEst a (fun ω => dimW (a ω)) (μ k))
      = dimW (unitAlloc i true) k * D.Pr (fun ω => a ω = unitAlloc i true) := by
    intro k
    unfold FiniteDesign.Pr
    rw [← FiniteDesign.E_const_mul]
    refine D.E_congr fun ω => ?_
    simp only [linEst, μ, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, FiniteDesign.ind]
    split_ifs with hω
    · rw [hω]
    · rfl
  have hP : D.Pr (fun ω => a ω = unitAlloc i true) ≠ 0 := by
    intro hz
    have e := (hE i).symm.trans (h _ (complete_nia _))
    rw [hz, mul_zero] at e
    unfold dirEffect at e
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [μ, hl]) (by simp)] at e
    simp only [μ, ite_true, ite_eq_right hne0, sub_zero, mul_one] at e
    have : (0 : ℝ) < 1 / (Fintype.card U : ℝ) := by positivity
    linarith
  have hj : dirEffect (μ j) = 0 := by
    have hji : unitAlloc j true ≠ unitAlloc i true := fun hc => by
      have := congrFun hc j; simp [unitAlloc, hij.symm] at this
    unfold dirEffect
    rw [Finset.sum_eq_zero fun l _ => ?_, mul_zero]
    by_cases hl : l = j
    · subst hl; simp [μ, hji, hne0]
    · simp [μ, hl]
  have e := (hE j).symm.trans (h _ (complete_nia _))
  rw [hj] at e
  have hw : dimW (unitAlloc i true) j = -(1 / ((Fintype.card U : ℝ) - 1)) := by
    simp [dimW, treatInd, unitAlloc, hij.symm]
  rw [hw] at e
  have : (0 : ℝ) < 1 / ((Fintype.card U : ℝ) - 1) := one_div_pos.mpr (by linarith)
  rcases mul_eq_zero.mp e with h' | h'
  · linarith
  · exact hP h'

/-- **Example 5.6, completely randomized designs.** On the complete network, [no design supported
on assignments with a fixed number `k` treated](hyp:hsupp) [admits an LUE of `β̄` under NIA, SANIA
or SANASIA](goal). -/
theorem complete_no_lue [DecidableEq Ω] [Nonempty U] (k : ℕ)
    (hsupp : ∀ ω, 0 < D.p ω → (Finset.univ.filter (fun j => a ω j = true)).card = k) :
    (¬ ∃ w, IsLUE D a (NIA completeNbhd) dirEffect w) ∧
      (¬ ∃ w, IsLUE D a (SANIA completeNbhd) dirEffect w) ∧
      ¬ ∃ w, IsLUE D a (SANASIA completeNbhd) dirEffect w := by
  have h := complete_no_lue_sanasia D a k hsupp
  exact ⟨fun ⟨w, hw⟩ => h ⟨w, fun μ hμ => hw μ hμ.sania.nia⟩,
    fun ⟨w, hw⟩ => h ⟨w, fun μ hμ => hw μ hμ.sania⟩, h⟩

/-- **Example 5.6, mixtures.** On the complete network, if [`k` is less than the number of
units](hyp:hk) and [every assignment with `k` or `k + 1` treated has positive
probability](hyp:hfull) (as in a mixture of the two completely randomized designs), [an LUE of `β̄`
exists under SANIA](goal). -/
theorem complete_mixture_exists_lue (k : ℕ) (hk : k < Fintype.card U)
    (hfull : ∀ z : U → Bool, (Finset.univ.filter (fun j => z j = true)).card = k ∨
      (Finset.univ.filter (fun j => z j = true)).card = k + 1 → ∃ ω, 0 < D.p ω ∧ a ω = z) :
    ∃ w, IsLUE D a (SANIA completeNbhd) dirEffect w := by
  refine (sania_exists_lue_iff completeNbhd D a).2 fun i => ⟨k, ?_⟩
  obtain ⟨s, hs, hsk⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase i) (n := k) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
  have his : i ∉ s := fun h => by simpa using hs h
  have hf : ∀ r : Finset U, (Finset.univ.filter fun j => decide (j ∈ r) = true) = r := by
    intro r; ext j; simp
  have hd : ∀ r : Finset U, (completeNbhd : InNbhd U).tdeg (fun j => decide (j ∈ r)) i
      = (r.erase i).card := by
    intro r
    unfold InNbhd.tdeg completeNbhd
    congr 1
    ext j; simp [and_comm]
  constructor
  · obtain ⟨ω, hω, h⟩ := hfull (fun j => decide (j ∈ insert i s)) (Or.inr (by
      rw [hf, Finset.card_insert_of_notMem his, hsk]))
    exact ⟨ω, hω, by simp [h], by rw [h, hd, Finset.erase_insert his, hsk]⟩
  · obtain ⟨ω, hω, h⟩ := hfull (fun j => decide (j ∈ s)) (Or.inl (by rw [hf, hsk]))
    exact ⟨ω, hω, by simp [h, his], by rw [h, hd, Finset.erase_eq_of_notMem his, hsk]⟩

end Complete

/-! ### Example 5.7: triangle plus tail -/

/-- On the triangle plus tail, [the treated degree of unit `2` (the paper's unit 3), plus one if
it is treated, is the number treated](goal). -/
lemma tt_tdeg_add (z : Fin 4 → Bool) :
    ttNbhd.tdeg z 2 + (if z 2 then 1 else 0) = (univ.filter fun j => z j = true).card := by
  revert z; decide

/-- **Example 5.7 (triangle plus tail).** For [any design supported on assignments that treat
exactly `k` units](hyp:hsupp), whatever `k`, [no LUE of `β̄` exists under SANIA](goal): unit `2`
(the paper's unit 3) neighbors every other unit, so its treated degree is `k − 1` when treated and
`k` in control. -/
theorem tt_no_lue_sania_card (D : FiniteDesign Ω) (a : Ω → Fin 4 → Bool) (k : ℕ)
    (hsupp : ∀ ω, 0 < D.p ω → (univ.filter fun j => a ω j = true).card = k) :
    ¬ ∃ w, IsLUE D a (SANIA ttNbhd) dirEffect w := by
  intro hex
  obtain ⟨d, ⟨ω, hω, h1, hd1⟩, ⟨ω', hω', h0, hd0⟩⟩ := (sania_exists_lue_iff ttNbhd D a).1 hex 2
  have e1 := tt_tdeg_add (a ω)
  have e0 := tt_tdeg_add (a ω')
  rw [hsupp ω hω, h1, hd1] at e1
  rw [hsupp ω' hω', h0, hd0] at e0
  simp at e1 e0
  omega

end ExperimentLib.SussmanAiroldi
