module

public import ExperimentLib.Papers.SussmanAiroldi.SussmanAiroldiSANIA
public import ExperimentLib.Papers.SussmanAiroldi.Witness
@[expose] public section

/-!
# Sussman and Airoldi: uniqueness of the MIV LUEs, and the printed weights of Theorem 6.1

The paper speaks of "the" minimum integrated variance linear unbiased estimator (MIV LUE). For a
prior that is uncorrelated across units this is justified wherever the prior second moment is
positive: two MIV LUEs agree at every visited assignment and every unit whose outcome there has a
positive second moment. For priors with parameters equal across units it is not
(`miv_not_unique`).

## Main results

* `eq_of_isMIV_of_uncorr`: the general uniqueness statement, by strict convexity.
* `ht_isMIV_unique_sutva`: Theorem 6.1 part 1 with the factor `1/n`, including uniqueness.
* `sutvaHtPrinted_not_isLUE`: the weights printed in Theorem 6.1 part 1 estimate `n β̄`, so they
  are not unbiased for `β̄` when `n ≥ 2`.
* `sania_isMIV_unique`: Theorem 6.2, including uniqueness.
* `nia_isMIV_unique`, `snia_isMIV_unique`: Theorem 6.6, including unbiasedness and uniqueness.
* `stratNaive_isLUE_isMIV`: Proposition 6.5 with "an" for "the": unbiased, zero integrated
  variance, and no LUE does better.
* `stratNaive_not_unique`: "the" is wrong there; a second LUE attains the same minimum.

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

/-! ### Uniqueness for priors uncorrelated across units -/

section Unique

variable {S : Type*} [Fintype S] (D : FiniteDesign Ω) (a : Ω → U → Bool)

omit [DecidableEq U] [Fintype Ω] in
/-- For a prior [uncorrelated across units](hyp:hunc) at an assignment, the [prior second moment
of a linear estimate is the weighted sum of the units' second moments](goal). -/
lemma sum_sq_linEst_of_uncorr (q : S → ℝ) (Y : S → U → (U → Bool) → ℝ) (w : Ω → U → ℝ) (ω : Ω)
    (hunc : ∀ i j, i ≠ j → ∑ s, q s * Y s i (a ω) * Y s j (a ω) = 0) :
    ∑ s, q s * linEst a w (Y s) ω ^ 2 = ∑ i, w ω i ^ 2 * ∑ s, q s * Y s i (a ω) ^ 2 := by
  calc ∑ s, q s * linEst a w (Y s) ω ^ 2
      = ∑ s, ∑ i, w ω i * (q s * Y s i (a ω) * linEst a w (Y s) ω) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : linEst a w (Y s) ω * linEst a w (Y s) ω
            = ∑ i, w ω i * Y s i (a ω) * linEst a w (Y s) ω := by
          rw [← Finset.sum_mul]; rfl
        rw [sq, h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, w ω i * ∑ s, q s * Y s i (a ω) * linEst a w (Y s) ω := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [crossMoment_of_uncorr a q Y w ω hunc i]
        ring

omit [DecidableEq U] in
/-- **Uniqueness of the MIV LUE for uncorrelated priors.** Let [`w` be an LUE](hyp:hw) that
[minimizes the integrated variance](hyp:hmin) for [a nonnegative weighting](hyp:hq) of outcomes
[uncorrelated across units](hyp:hunc), and let [`w'` be an LUE](hyp:hw') that [does no
worse](hyp:hle). Then [`w'` and `w` agree](goal) at [every visited assignment](hyp:hω) and every
unit whose outcome there has [a positive second moment](hyp:hpos). -/
theorem eq_of_isMIV_of_uncorr {M : (U → (U → Bool) → ℝ) → Prop}
    {τ : (U → (U → Bool) → ℝ) → ℝ} (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (Y : S → U → (U → Bool) → ℝ)
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0)
    {w w' : Ω → U → ℝ} (hw : IsLUE D a M τ w) (hw' : IsLUE D a M τ w')
    (hmin : ∀ v, IsLUE D a M τ v → ivar D a q Y τ w ≤ ivar D a q Y τ v)
    (hle : ivar D a q Y τ w' ≤ ivar D a q Y τ w) {ω : Ω} (hω : D.p ω ≠ 0) {i : U}
    (hpos : 0 < ∑ s, q s * Y s i (a ω) ^ 2) : w' ω i = w ω i := by
  -- the midpoint is an LUE
  set v : Ω → U → ℝ := fun ω i => (w ω i + w' ω i) / 2 with hv
  set Δ : Ω → U → ℝ := fun ω i => w' ω i - w ω i with hΔ
  have hvlin : ∀ μ ω, linEst a v μ ω = (1 / 2) * (linEst a w μ ω + linEst a w' μ ω) := by
    intro μ ω
    simp only [linEst, hv, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvL : IsLUE D a M τ v := by
    intro μ hμ
    rw [D.E_congr (hvlin μ), FiniteDesign.E_const_mul, FiniteDesign.E_add, hw μ hμ, hw' μ hμ]
    ring
  -- the parallelogram identity
  have hpar : ivar D a q Y τ v = (ivar D a q Y τ w + ivar D a q Y τ w') / 2
      - (∑ s, q s * D.E (fun ω => linEst a Δ (Y s) ω ^ 2)) / 4 := by
    unfold ivar FiniteDesign.E
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hvlin, hΔ, linEst_sub_weights a w' w]
    ring
  have hK : ∑ s, q s * D.E (fun ω => linEst a Δ (Y s) ω ^ 2) ≤ 0 := by
    have := hmin v hvL
    linarith
  -- the gap is a sum of nonnegative terms
  have hsum : ∑ s, q s * D.E (fun ω => linEst a Δ (Y s) ω ^ 2)
      = ∑ ω, D.p ω * ∑ i, Δ ω i ^ 2 * ∑ s, q s * Y s i (a ω) ^ 2 := by
    unfold FiniteDesign.E
    simp only [Finset.mul_sum (Finset.univ : Finset Ω)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← sum_sq_linEst_of_uncorr a q Y Δ ω (hunc (a ω)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hm : ∀ ω i, 0 ≤ Δ ω i ^ 2 * ∑ s, q s * Y s i (a ω) ^ 2 := fun ω i =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (sq_nonneg _))
  have hn : ∀ ω ∈ Finset.univ, 0 ≤ D.p ω * ∑ i, Δ ω i ^ 2 * ∑ s, q s * Y s i (a ω) ^ 2 :=
    fun ω _ => mul_nonneg (D.p_nonneg ω) (Finset.sum_nonneg fun i _ => hm ω i)
  rw [hsum] at hK
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (le_antisymm hK (Finset.sum_nonneg hn)) ω
    (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hm ω i).1
    ((mul_eq_zero.mp h1).resolve_left hω) i (Finset.mem_univ _)
  have h3 : Δ ω i = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.mp h2).resolve_right hpos.ne')
  exact sub_eq_zero.mp h3

end Unique

/-! ### Theorem 6.1, part 1 -/

section SUTVA

variable (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- **Theorem 6.1, part 1, with the factor `1/n`.** Under SUTVA, if [every unit is treated and in
control with positive probability](hyp:h1,h0), then for every prior [uncorrelated across
units](hyp:hunc) [the Horvitz–Thompson estimator with weights `(1/n)(zᵢ/πᵢ − (1 − zᵢ)/(1 − πᵢ))`
is an LUE of `β̄`, no LUE has smaller integrated variance, and every LUE that attains the minimum
has the same weights wherever the prior second moment is positive](goal). -/
theorem ht_isMIV_unique_sutva {S : Type*} [Fintype S]
    (h1 : ∀ i, 0 < D.Pr (fun ω => a ω i = true)) (h0 : ∀ i, D.Pr (fun ω => a ω i = true) < 1)
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, SUTVA (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    IsLUE D a SUTVA dirEffect (sutvaHtW D a) ∧
      (∀ w, IsLUE D a SUTVA dirEffect w →
        ivar D a q Y dirEffect (sutvaHtW D a) ≤ ivar D a q Y dirEffect w) ∧
      ∀ w, IsLUE D a SUTVA dirEffect w →
        ivar D a q Y dirEffect w ≤ ivar D a q Y dirEffect (sutvaHtW D a) →
        ∀ ω i, D.p ω ≠ 0 → 0 < ∑ s, q s * Y s i (a ω) ^ 2 → w ω i = sutvaHtW D a ω i := by
  obtain ⟨hL, hm⟩ := ht_isMIV_sutva D a h1 h0 q hq Y hY hunc
  exact ⟨hL, hm, fun w hw hle ω i hω hpos =>
    eq_of_isMIV_of_uncorr D a q hq Y hunc hL hw hm hle hω hpos⟩

/-- The [weights printed in Theorem 6.1 part 1](goal), `zᵢ/πᵢ − (1 − zᵢ)/(1 − πᵢ)`, without the
factor `1/n` of the paper's own Horvitz–Thompson estimator. -/
noncomputable def sutvaHtPrinted : Ω → U → ℝ := fun ω i =>
  treatInd i (a ω) / D.Pr (fun ω => a ω i = true)
    - (1 - treatInd i (a ω)) / (1 - D.Pr (fun ω => a ω i = true))

/-- The outcome equal to every unit's own treatment has [average direct effect one](goal). -/
lemma dirEffect_treatInd [Nonempty U] :
    dirEffect (fun (i : U) z => treatInd i z) = 1 := by
  have : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [dirEffect, treatInd, unitAlloc, this]

/-- **The weights printed in Theorem 6.1 part 1 are biased.** With [two or more
units](hyp:inst), and [every unit treated and in control with positive probability](hyp:h1,h0),
[the printed estimator has expectation `n β̄` for every SUTVA outcome, so it is not an LUE of
`β̄`](goal). -/
theorem sutvaHtPrinted_not_isLUE [inst : Nontrivial U]
    (h1 : ∀ i, 0 < D.Pr (fun ω => a ω i = true)) (h0 : ∀ i, D.Pr (fun ω => a ω i = true) < 1) :
    (∀ μ, SUTVA μ →
      D.E (linEst a (sutvaHtPrinted D a) μ) = (Fintype.card U : ℝ) * dirEffect μ) ∧
    ¬ IsLUE D a SUTVA dirEffect (sutvaHtPrinted D a) := by
  have hn : (1 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.one_lt_card
  have hL := (ht_isMIV_sutva (S := Empty) D a h1 h0 (fun _ => 0) (fun _ => le_rfl)
    (fun s => s.elim) (fun s => s.elim) (fun _ _ _ _ => by simp)).1
  have hE : ∀ μ, SUTVA μ →
      D.E (linEst a (sutvaHtPrinted D a) μ) = (Fintype.card U : ℝ) * dirEffect μ := by
    intro μ hμ
    rw [← hL μ hμ, ← FiniteDesign.E_const_mul]
    refine D.E_congr fun ω => ?_
    simp only [linEst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Fintype.card U : ℝ) ≠ 0 := by positivity
    simp only [sutvaHtPrinted, sutvaHtW]
    field_simp
  refine ⟨hE, fun h => ?_⟩
  have hS : SUTVA (fun (i : U) z => treatInd i z) := fun i z z' hz => by simp [treatInd, hz]
  have e := (hE _ hS).symm.trans (h _ hS)
  rw [dirEffect_treatInd] at e
  linarith

end SUTVA

/-! ### Theorem 6.2 -/

/-- **Theorem 6.2.** Suppose [the prior is a nonnegative weighting](hyp:hq) of [SANIA
outcomes](hyp:hΓ0) that is [uncorrelated across units](hyp:hunc), with [positive cell second
moments](hyp:hσ), and that [an LUE exists](hyp:hex) (Proposition 5.4). Then [the weights
`(C_{i,d}/∑C)(2zᵢ − 1)/(n Pr[zᵢ, dᵢᶻ])` define an LUE of `β̄`, no LUE has smaller integrated
variance, and every LUE that attains the minimum has the same weights at every visited
assignment](goal). -/
theorem sania_isMIV_unique {g : InNbhd U} {D : FiniteDesign Ω} {a : Ω → U → Bool}
    {S : Type*} [Fintype S] {q : S → ℝ} {αs βs : S → U → ℝ} {Γs : S → U → ℕ → ℝ}
    (hq : ∀ s, 0 ≤ q s) (hΓ0 : ∀ s i, Γs s i 0 = 0)
    (hunc : ∀ z i j, i ≠ j →
      ∑ s, q s * saniaDraw g αs βs Γs s i z * saniaDraw g αs βs Γs s j z = 0)
    (hσ : ∀ i t d, 0 < cellVar q αs βs Γs i t d)
    (hex : ∀ i, ∃ d, 0 < cellPr g D a i true d ∧ 0 < cellPr g D a i false d) :
    IsLUE D a (SANIA g) dirEffect (mivSania g D a q αs βs Γs) ∧
      (∀ w, IsLUE D a (SANIA g) dirEffect w →
        ivar D a q (saniaDraw g αs βs Γs) dirEffect (mivSania g D a q αs βs Γs)
          ≤ ivar D a q (saniaDraw g αs βs Γs) dirEffect w) ∧
      ∀ w, IsLUE D a (SANIA g) dirEffect w →
        ivar D a q (saniaDraw g αs βs Γs) dirEffect w
          ≤ ivar D a q (saniaDraw g αs βs Γs) dirEffect (mivSania g D a q αs βs Γs) →
        ∀ ω i, D.p ω ≠ 0 → w ω i = mivSania g D a q αs βs Γs ω i := by
  obtain ⟨hL, hm⟩ := sania_isMIV hq hΓ0 hunc hσ hex
  exact ⟨hL, hm, fun w hw hle ω i hω =>
    eq_of_isMIV_of_uncorr D a q hq _ hunc hL hw hm hle hω (by rw [sq_saniaDraw]; exact hσ _ _ _)⟩

open ExperimentLib.Witness.Deps (fair) in
open ExperimentLib.Witness.SussmanAiroldi in
/-- **`sania_isMIV_unique` is not vacuous.** Its hypotheses hold on [`n ≥ 1` units](hyp:hn) with
no interference edges, fair coins, and the Rademacher-baseline prior; so there [the Theorem 6.2
weights are the only MIV LUE at every visited assignment](goal). -/
theorem sania_isMIV_unique_witness (n : ℕ) (hn : 1 ≤ n) (w : (Fin n → Bool) → Fin n → ℝ)
    (hw : IsLUE (fair n) id (SANIA InNbhd.empty) dirEffect w)
    (hle : ivar (fair n) id (fair n).p
          (saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0)) dirEffect w
        ≤ ivar (fair n) id (fair n).p
          (saniaDraw InNbhd.empty (αw n) (fun _ _ => 0) (fun _ _ _ => 0)) dirEffect
          (mivSania InNbhd.empty (fair n) id (fair n).p (αw n) (fun _ _ => 0) (fun _ _ _ => 0)))
    (z : Fin n → Bool) (i : Fin n) (hz : (fair n).p z ≠ 0) :
    w z i = mivSania InNbhd.empty (fair n) id (fair n).p (αw n) (fun _ _ => 0)
      (fun _ _ _ => 0) z i :=
  (sania_isMIV_unique (g := InNbhd.empty) (D := fair n) (a := id) (q := (fair n).p)
    (αs := αw n) (βs := fun _ _ => 0) (Γs := fun _ _ _ => 0) (fair n).p_nonneg
    (fun _ _ => rfl) (hunc_w n) (hσ_w n hn) (hex_w n)).2.2 w hw hle z i hz

/-! ### Theorem 6.6 -/

section NIA

variable (g : InNbhd U) (D : FiniteDesign Ω) (a : Ω → U → Bool)

/-- **Theorem 6.6 (NIA).** If [both cells `(zᵢ, dᵢᶻ) = (1, 0)`, `(0, 0)` have positive probability
for every unit](hyp:hπ), then for every prior over NIA outcomes that is [uncorrelated across
units](hyp:hunc), [the HT estimator on those cells is an LUE of `β̄` over NIA, no LUE has smaller
integrated variance, and every LUE that attains the minimum has the same weights wherever the
prior second moment is positive](goal). -/
theorem nia_isMIV_unique {S : Type*} [Fintype S]
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, 0) ∧
      0 < prop D (degExpo g a) id i (false, 0))
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ) (hY : ∀ s, NIA g (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    IsLUE D a (NIA g) dirEffect (stratHT g D a (fun _ => 0)) ∧
      (∀ w, IsLUE D a (NIA g) dirEffect w →
        ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) ≤ ivar D a q Y dirEffect w) ∧
      ∀ w, IsLUE D a (NIA g) dirEffect w →
        ivar D a q Y dirEffect w ≤ ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) →
        ∀ ω i, D.p ω ≠ 0 → 0 < ∑ s, q s * Y s i (a ω) ^ 2 →
          w ω i = stratHT g D a (fun _ => 0) ω i := by
  have hL := nia_isLUE_stratHT_zero g D a hπ
  have hm := fun w (hw : IsLUE D a (NIA g) dirEffect w) => nia_isMIV g D a hπ q hq Y hY hunc hw
  exact ⟨hL, hm, fun w hw hle ω i hω hpos =>
    eq_of_isMIV_of_uncorr D a q hq Y hunc hL hw hm hle hω hpos⟩

/-- **Theorem 6.6 (SNIA).** The same three claims over outcomes that depend only on own treatment
and treated degree: under [positive cell probabilities](hyp:hπ) and a prior [uncorrelated across
units](hyp:hunc), [the HT estimator on the cells `dᵢᶻ = 0` is an LUE of `β̄`, minimizes the
integrated variance, and is the only minimizer wherever the prior second moment is
positive](goal). -/
theorem snia_isMIV_unique {S : Type*} [Fintype S]
    (hπ : ∀ i, 0 < prop D (degExpo g a) id i (true, 0) ∧
      0 < prop D (degExpo g a) id i (false, 0))
    (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (Y : S → U → (U → Bool) → ℝ)
    (hY : ∀ s, DependsOnTDeg g (Y s))
    (hunc : ∀ z i j, i ≠ j → ∑ s, q s * Y s i z * Y s j z = 0) :
    IsLUE D a (DependsOnTDeg g) dirEffect (stratHT g D a (fun _ => 0)) ∧
      (∀ w, IsLUE D a (DependsOnTDeg g) dirEffect w →
        ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) ≤ ivar D a q Y dirEffect w) ∧
      ∀ w, IsLUE D a (DependsOnTDeg g) dirEffect w →
        ivar D a q Y dirEffect w ≤ ivar D a q Y dirEffect (stratHT g D a (fun _ => 0)) →
        ∀ ω i, D.p ω ≠ 0 → 0 < ∑ s, q s * Y s i (a ω) ^ 2 →
          w ω i = stratHT g D a (fun _ => 0) ω i := by
  have hL : IsLUE D a (DependsOnTDeg g) dirEffect (stratHT g D a (fun _ => 0)) :=
    fun μ hμ => nia_isLUE_stratHT_zero g D a hπ μ hμ.nia
  have hm := fun w (hw : IsLUE D a (DependsOnTDeg g) dirEffect w) =>
    snia_isMIV g D a hπ q hq Y hY hunc hw
  exact ⟨hL, hm, fun w hw hle ω i hω hpos =>
    eq_of_isMIV_of_uncorr D a q hq Y hunc hL hw hm hle hω hpos⟩

end NIA

/-! ### Proposition 6.5 -/

/-- **Proposition 6.5, with "an" for "the".** On a [vertex-transitive network](hyp:hvt), with [a
design invariant under automorphisms](hyp:hD) and [supported on balanced assignments](hyp:hbal),
for [every nonnegative weighting](hyp:hq) of SANIA outcomes whose parameters are equal across
units, [the stratified difference in means is an LUE of `β̄` under SANIA, has zero integrated
variance, and no LUE has smaller integrated variance](goal). Other LUEs can attain the same
minimum (`stratNaive_not_unique`). -/
theorem stratNaive_isLUE_isMIV {g : InNbhd U} (hvt : VertexTransitive g)
    (D : FiniteDesign (U → Bool)) (hD : ∀ σ, IsAut g σ → ∀ z, D.p (z ∘ σ.symm) = D.p z)
    (hbal : ∀ z, D.p z ≠ 0 → Balanced g z) {S : Type*} [Fintype S] (q : S → ℝ)
    (hq : ∀ s, 0 ≤ q s) (αc βc : S → ℝ) (Γc : S → ℕ → ℝ) :
    IsLUE D id (SANIA g) dirEffect (stratNaive g) ∧
      ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s)) dirEffect
        (stratNaive g) = 0 ∧
      ∀ w, IsLUE D id (SANIA g) dirEffect w →
        ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s))
            dirEffect (stratNaive g)
          ≤ ivar D id q (fun s => saniaOut g (fun _ => αc s) (fun _ => βc s) (fun _ => Γc s))
            dirEffect w :=
  ⟨stratNaive_isLUE hvt D hD hbal,
    (stratNaive_isMIV D hbal q hq αc βc Γc (stratNaive g)).1,
    fun w _ => (stratNaive_isMIV D hbal q hq αc βc Γc w).2⟩

/-- **The MIV LUE of Proposition 6.5 is not unique.** Take three units with no edges and treat one
of them uniformly at random. [The network is vertex transitive, relabeling the units permutes the
three equally likely assignments, and each assignment is balanced, so the hypotheses of
Proposition 6.5 hold; `e3W₁` is the stratified difference in means; and `e3W₁` and the different
weights `e3W₂` are both LUEs of `β̄` under SANIA with zero integrated variance](goal) for every
weighting of outcomes with parameters equal across units. -/
theorem stratNaive_not_unique {S : Type*} [Fintype S] (q : S → ℝ) (αc βc : S → ℝ)
    (Γc : S → ℕ → ℝ) :
    VertexTransitive (InNbhd.empty : InNbhd (Fin 3)) ∧
      (∀ (σ : Equiv.Perm (Fin 3)) k, e3Alloc k ∘ σ.symm = e3Alloc (σ k)) ∧
      (∀ k, Balanced InNbhd.empty (e3Alloc k)) ∧
      (∀ k, e3W₁ k = stratNaive InNbhd.empty (e3Alloc k)) ∧ e3W₁ ≠ e3W₂ ∧
      ∀ W ∈ ({e3W₁, e3W₂} : Set (Fin 3 → Fin 3 → ℝ)),
        IsLUE e3D e3Alloc (SANIA InNbhd.empty) dirEffect W ∧
        ivar e3D e3Alloc q (fun s => saniaOut InNbhd.empty (fun _ => αc s) (fun _ => βc s)
          (fun _ => Γc s)) dirEffect W = 0 := by
  have hbal : ∀ k, Balanced InNbhd.empty (e3Alloc k) := fun k => by
    refine ⟨0, ?_, ?_⟩ <;> rw [cellCount_empty, ite_eq_left rfl] <;> revert k <;> decide
  have hY : (fun s => saniaOut (InNbhd.empty : InNbhd (Fin 3)) (fun _ => αc s) (fun _ => βc s)
      (fun _ => Γc s)) = constY (fun s => αc s + Γc s 0) βc := by
    funext s i z
    simp only [saniaOut, constY, tdeg_empty]
    ring
  -- `miv_not_unique` needs a nonnegative weighting; the integrated variance vanishes draw by draw
  have hz : ∀ W : Fin 3 → Fin 3 → ℝ, (∀ s, ivar e3D e3Alloc (fun _ : Unit => 1)
      (constY (fun _ => αc s + Γc s 0) (fun _ => βc s)) dirEffect W = 0) →
      ivar e3D e3Alloc q (constY (fun s => αc s + Γc s 0) βc) dirEffect W = 0 := fun W h => by
    unfold ivar
    refine Finset.sum_eq_zero fun s _ => ?_
    have := h s
    simp only [ivar, Finset.univ_unique, Finset.sum_singleton, one_mul] at this
    exact mul_eq_zero_of_right _ this
  have key := fun s => miv_not_unique (fun _ : Unit => 1) (fun _ => zero_le_one)
    (fun _ => αc s + Γc s 0) (fun _ => βc s)
  obtain ⟨hne, hdim, hL1, hL2, -⟩ := miv_not_unique (S := Empty) (fun _ => 0) (fun _ => le_rfl)
    (fun s => s.elim) (fun s => s.elim)
  have hS : ∀ {W}, IsLUE e3D e3Alloc SUTVA dirEffect W →
      IsLUE e3D e3Alloc (SANIA InNbhd.empty) dirEffect W := fun h μ hμ =>
    h μ fun i z z' hz => hμ.nia i z z' hz (by simp [InNbhd.empty])
  refine ⟨vertexTransitive_empty, fun σ k => ?_, hbal, fun k => ?_, hne, ?_⟩
  · funext i
    simp [e3Alloc, Equiv.symm_apply_eq]
  · rw [hdim k]
    funext i
    exact (stratNaive_empty (hbal k) i).symm
  · rintro W (rfl | rfl)
    · exact ⟨hS hL1, by rw [hY]; exact hz _ fun s => (key s).2.2.2.2.1⟩
    · exact ⟨hS hL2, by rw [hY]; exact hz _ fun s => (key s).2.2.2.2.2.1⟩

end ExperimentLib.SussmanAiroldi
