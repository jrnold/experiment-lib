/-
Hu, Li & Wager (2022), §4 Example 3: household exposure under a two-stage design. See
`docs/notes/hu-li-wager-proof-check.md`.

Units live in clusters (households); a unit is *exposed* when some other member of its cluster is
treated, and has four potential outcomes `Y11` (treated and exposed), `Y10` (treated), `Y01`
(exposed), `Y00` (neither) (`expoOutcome`).

* General form (`ade_expoOutcome_eq`, `aie_expoOutcome_eq`): for **any** design that treats at most
  one unit per cluster (`AtMostOnePerCluster`) and treats every unit with probability `q`, with
  clusters of size `m`,
  `τ_ADE = (m − 1)q τ_SELF,1 + (1 − (m − 1)q) τ_SELF,0` and
  `τ_AIE = (m − 1)(q τ_SPILL,1 + (1 − (m − 1)q) τ_SPILL,0)`.
* The paper's design (`twoStageDesign`): `R` of the `K` clusters treated by complete
  randomization, then one uniformly chosen member of each treated cluster. It treats at most one
  unit per cluster (`twoStage_atMostOne`) and each unit with probability `(R/K)/m`
  (`twoStage_marg`), so the paper's display (`exam3_targets2`) holds with `ρ = R/K`:
  `ade_aie_twoStage_expoOutcome`.
* The final display is right. The line before it in Appendix B has a typo in the coefficient on
  `τ_SPILL,0`: it prints `P(Cᵢ = 1)` where `P(Cᵢ = 0)` belongs. Under the paper's design the
  corrected coefficient is the one in the display, and the printed one equals it only when
  `ρ = 1/2` (`twoStage_spill_coef`; the algebra is `printed_spill_coef_eq_iff`).
* Large clusters: `τ_ADE − (ρ τ_SELF,1 + (1 − ρ) τ_SELF,0)` and `τ_AIE/(m − 1) − (1 − ρ) τ_SPILL,0`
  are `ρ/m` times a fixed contrast (`twoStage_large_cluster`). The paper's sentence prints `τ_ADE`
  for `τ_AIE/(m − 1)`; read literally it fails (`twoStage_large_cluster_counterexample`).
-/
module

public import ExperimentLib.Statistics.DesignBased.Designs
public import ExperimentLib.Papers.HuLiWager.HuLiWager
public import Causalean.Experimentation.DesignBased.Designs.CompleteRandomization
public import Causalean.Experimentation.DesignBased.TwoStage

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [DecidableEq C]

/-- Two statistics agreeing on the support of a design have the same expectation. -/
lemma E_congr_support {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) {X Y : Ω → ℝ}
    (h : ∀ z, D.p z ≠ 0 → X z = Y z) : D.E X = D.E Y := by
  unfold FiniteDesign.E
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : D.p z = 0
  · simp [hz]
  · rw [h z hz]

section General

variable (clus : U → C)

/-- The [other members of unit `i`'s cluster](goal). -/
def sibs (i : U) : Finset U := univ.filter (fun k => k ≠ i ∧ clus k = clus i)

/-- [Unit `i` is exposed](goal): some other member of its cluster is treated under [an
assignment](hyp:z). -/
def nbrTreated (i : U) (z : U → Bool) : Bool := decide (∃ k ∈ sibs clus i, z k = true)

/-- [Example 3's exposure model](goal): outcomes `Y11` (treated and exposed), `Y10` (treated),
`Y01` (exposed), `Y00` (neither). -/
def expoOutcome (Y11 Y10 Y01 Y00 : U → ℝ) : U → (U → Bool) → ℝ := fun i z =>
  if z i then (if nbrTreated clus i z then Y11 i else Y10 i)
  else (if nbrTreated clus i z then Y01 i else Y00 i)

/-- [The design treats at most one unit per cluster](goal) on its support. -/
def AtMostOnePerCluster (D : FiniteDesign (U → Bool)) : Prop :=
  ∀ z, D.p z ≠ 0 → ∀ k l, clus k = clus l → z k = true → z l = true → k = l

lemma mem_sibs {i k : U} : k ∈ sibs clus i ↔ k ≠ i ∧ clus k = clus i := by simp [sibs]

lemma nbrTreated_update_self (i : U) (b : Bool) (z : U → Bool) :
    nbrTreated clus i (Function.update z i b) = nbrTreated clus i z := by
  unfold nbrTreated
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk, hz⟩
    exact ⟨k, hk, by rwa [Function.update_of_ne ((mem_sibs clus).mp hk).1] at hz⟩
  · rintro ⟨k, hk, hz⟩
    exact ⟨k, hk, by rwa [Function.update_of_ne ((mem_sibs clus).mp hk).1]⟩

variable {clus}

/-- On the support of an at-most-one design, exposure is the treated count of the cluster-mates. -/
lemma nbrInd_eq_sum {D : FiniteDesign (U → Bool)} (hD : AtMostOnePerCluster clus D)
    {z : U → Bool} (hz : D.p z ≠ 0) (i : U) :
    (if nbrTreated clus i z then (1 : ℝ) else 0)
      = ∑ k ∈ sibs clus i, (if z k then (1 : ℝ) else 0) := by
  by_cases h : ∃ k ∈ sibs clus i, z k = true
  · obtain ⟨k₀, hk₀, hzk₀⟩ := h
    have hn : nbrTreated clus i z = true := by
      simp only [nbrTreated, decide_eq_true_eq]; exact ⟨k₀, hk₀, hzk₀⟩
    rw [if_pos hn, Finset.sum_eq_single_of_mem k₀ hk₀]
    · simp [hzk₀]
    · intro k hk hne
      have : z k = false := by
        by_contra hzk
        simp only [Bool.not_eq_false] at hzk
        exact hne (hD z hz k k₀ (((mem_sibs clus).mp hk).2.trans ((mem_sibs clus).mp hk₀).2.symm)
          hzk hzk₀)
      simp [this]
  · have hn : nbrTreated clus i z = false := by
      simp only [nbrTreated, decide_eq_false_iff_not]; exact h
    rw [if_neg (by simp [hn])]
    refine (Finset.sum_eq_zero fun k hk => ?_).symm
    have : z k = false := by
      by_contra hzk
      simp only [Bool.not_eq_false] at hzk
      exact h ⟨k, hk, hzk⟩
    simp [this]

variable {m : ℕ}

lemma card_sibs (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) (i : U) :
    ((sibs clus i).card : ℝ) = (m : ℝ) - 1 := by
  have he : sibs clus i = (univ.filter fun k => clus k = clus i).erase i := by
    ext k; simp [sibs, and_comm]
  have hi : i ∈ univ.filter fun k => clus k = clus i := by simp
  rw [he, Finset.card_erase_of_mem hi, hsize i]
  have : 1 ≤ m := by rw [← hsize i]; exact Finset.card_pos.mpr ⟨i, hi⟩
  push_cast [this]
  ring

variable {D : FiniteDesign (U → Bool)} {q : ℝ}

lemma E_nbrInd (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) (i : U) :
    D.E (fun z => if nbrTreated clus i z then (1 : ℝ) else 0) = ((m : ℝ) - 1) * q := by
  rw [E_congr_support D (fun z hz => nbrInd_eq_sum hD hz i), FiniteDesign.E_sum]
  simp only [hq, Finset.sum_const, nsmul_eq_mul, card_sibs hsize]

variable (Y11 Y10 Y01 Y00 : U → ℝ)

lemma pairEffect_expo_self (i : U) (z : U → Bool) :
    pairEffect (expoOutcome clus Y11 Y10 Y01 Y00) i i z
      = (if nbrTreated clus i z then (1 : ℝ) else 0) * (Y11 i - Y01 i)
        + (1 - (if nbrTreated clus i z then (1 : ℝ) else 0)) * (Y10 i - Y00 i) := by
  unfold pairEffect expoOutcome
  simp only [nbrTreated_update_self, Function.update_self, if_true, Bool.false_eq_true, if_false]
  cases nbrTreated clus i z <;> simp

/-- **Example 3, general form, direct effect.** -/
theorem ade_expoOutcome_eq (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) :
    ade D (expoOutcome clus Y11 Y10 Y01 Y00)
      = ((m : ℝ) - 1) * q * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y01 i))
        + (1 - ((m : ℝ) - 1) * q) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y10 i - Y00 i)) := by
  have hpt : ∀ i, D.E (pairEffect (expoOutcome clus Y11 Y10 Y01 Y00) i i)
      = ((m : ℝ) - 1) * q * (Y11 i - Y01 i) + (1 - ((m : ℝ) - 1) * q) * (Y10 i - Y00 i) := by
    intro i
    rw [FiniteDesign.E_congr D (pairEffect_expo_self Y11 Y10 Y01 Y00 i), FiniteDesign.E_add,
      FiniteDesign.E_mul_const, FiniteDesign.E_mul_const, FiniteDesign.E_sub,
      FiniteDesign.E_const, E_nbrInd hD hq hsize i]
  unfold ade
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq C] in
lemma pairEffect_expo_ne_cluster [DecidableEq C] {i j : U} (h : clus i ≠ clus j)
    (z : U → Bool) : pairEffect (expoOutcome clus Y11 Y10 Y01 Y00) i j z = 0 := by
  have hij : j ≠ i := fun e => h (e ▸ rfl)
  have hn : ∀ b, nbrTreated clus j (Function.update z i b) = nbrTreated clus j z := by
    intro b
    unfold nbrTreated
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk, hz⟩
      have hki : k ≠ i := fun e => h (e ▸ ((mem_sibs clus).mp hk).2)
      exact ⟨k, hk, by rwa [Function.update_of_ne hki] at hz⟩
    · rintro ⟨k, hk, hz⟩
      have hki : k ≠ i := fun e => h (e ▸ ((mem_sibs clus).mp hk).2)
      exact ⟨k, hk, by rwa [Function.update_of_ne hki]⟩
  unfold pairEffect expoOutcome
  simp only [hn, Function.update_of_ne hij, sub_self]

/-- Within a cluster, on the support of an at-most-one design, unit `i`'s effect on unit `j` is
`1(Wⱼ) τ_SPILL,1,j + 1(no cluster-mate of i treated) τ_SPILL,0,j`. -/
lemma pairEffect_expo_same_cluster (hD : AtMostOnePerCluster clus D) {i j : U} (hij : i ≠ j)
    (hc : clus i = clus j) {z : U → Bool} (hz : D.p z ≠ 0) :
    pairEffect (expoOutcome clus Y11 Y10 Y01 Y00) i j z
      = (if z j then (1 : ℝ) else 0) * (Y11 j - Y10 j)
        + (1 - ∑ k ∈ sibs clus i, (if z k then (1 : ℝ) else 0)) * (Y01 j - Y00 j) := by
  rw [← nbrInd_eq_sum hD hz i]
  have hzj : ∀ b, Function.update z i b j = z j := fun b => Function.update_of_ne hij.symm _ _
  have hjs : j ∈ sibs clus i := (mem_sibs clus).mpr ⟨hij.symm, hc.symm⟩
  have hisj : i ∈ sibs clus j := (mem_sibs clus).mpr ⟨hij, hc⟩
  have htrue : nbrTreated clus j (Function.update z i true) = true := by
    simp only [nbrTreated, decide_eq_true_eq]
    exact ⟨i, hisj, by simp⟩
  -- with `z j = false`, exposure of `j` after removing `i` is exposure of `i`
  have hfalse : z j = false →
      nbrTreated clus j (Function.update z i false) = nbrTreated clus i z := by
    intro hzjf
    unfold nbrTreated
    congr 1
    apply propext
    constructor
    · rintro ⟨k, hk, hzk⟩
      have hki : k ≠ i := by rintro rfl; simp at hzk
      rw [Function.update_of_ne hki] at hzk
      exact ⟨k, (mem_sibs clus).mpr ⟨hki, ((mem_sibs clus).mp hk).2.trans hc.symm⟩, hzk⟩
    · rintro ⟨k, hk, hzk⟩
      have hkj : k ≠ j := by rintro rfl; rw [hzjf] at hzk; exact Bool.false_ne_true hzk
      have hki : k ≠ i := ((mem_sibs clus).mp hk).1
      exact ⟨k, (mem_sibs clus).mpr ⟨hkj, ((mem_sibs clus).mp hk).2.trans hc⟩,
        by rw [Function.update_of_ne hki]; exact hzk⟩
  unfold pairEffect expoOutcome
  simp only [hzj, htrue, if_true]
  cases hzjv : z j
  · rw [hfalse hzjv]
    cases nbrTreated clus i z <;> simp
  · -- `j` treated: no other member of the cluster is treated
    have hni : nbrTreated clus i z = true := by
      simp only [nbrTreated, decide_eq_true_eq]; exact ⟨j, hjs, hzjv⟩
    have hnj : nbrTreated clus j (Function.update z i false) = false := by
      simp only [nbrTreated, decide_eq_false_iff_not]
      rintro ⟨k, hk, hzk⟩
      have hki : k ≠ i := by rintro rfl; simp at hzk
      rw [Function.update_of_ne hki] at hzk
      exact ((mem_sibs clus).mp hk).1 (hD z hz k j ((mem_sibs clus).mp hk).2 hzk hzjv)
    simp [hni, hnj]

lemma E_pairEffect_expo (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) {i j : U} (hij : i ≠ j) :
    D.E (pairEffect (expoOutcome clus Y11 Y10 Y01 Y00) i j)
      = if clus j = clus i then
          q * (Y11 j - Y10 j) + (1 - ((m : ℝ) - 1) * q) * (Y01 j - Y00 j) else 0 := by
  split_ifs with hc
  · rw [E_congr_support D (fun z hz => pairEffect_expo_same_cluster Y11 Y10 Y01 Y00 hD hij
      hc.symm hz), FiniteDesign.E_add, FiniteDesign.E_mul_const, FiniteDesign.E_mul_const,
      FiniteDesign.E_sub, FiniteDesign.E_const, FiniteDesign.E_sum, hq]
    simp only [hq, Finset.sum_const, nsmul_eq_mul, card_sibs hsize]
  · rw [FiniteDesign.E_congr D (pairEffect_expo_ne_cluster Y11 Y10 Y01 Y00 (Ne.symm hc)),
      FiniteDesign.E_const]

/-- **Example 3, general form, indirect effect.** -/
theorem aie_expoOutcome_eq (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) :
    aie D (expoOutcome clus Y11 Y10 Y01 Y00)
      = ((m : ℝ) - 1) * (q * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y10 i))
        + (1 - ((m : ℝ) - 1) * q) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y01 i - Y00 i))) := by
  set g : U → ℝ := fun j => q * (Y11 j - Y10 j) + (1 - ((m : ℝ) - 1) * q) * (Y01 j - Y00 j)
  unfold aie
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      E_pairEffect_expo Y11 Y10 Y01 Y00 hD hq hsize (Finset.ne_of_mem_erase hj).symm,
    sum_sum_erase_swap (fun j i => if clus j = clus i then g j else 0)]
  have hrow : ∀ i, ∑ j ∈ univ.erase i, (if clus i = clus j then g i else 0)
      = ((m : ℝ) - 1) * g i := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← card_sibs hsize i]
    congr 3
    ext k; simp [sibs, eq_comm, and_comm]
  simp only [hrow, g]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

variable (clus) in
/-- [Unit `i`'s cluster is treated](goal) (the paper's `Cᵢ = 1`): `i` or another member of its
cluster is treated under [an assignment](hyp:z). In the two-stage design a cluster is chosen at the
first stage exactly when one of its members ends up treated. -/
def clusTreated (i : U) (z : U → Bool) : Bool := z i || nbrTreated clus i z

/-- On the support of an at-most-one design a treated unit has no treated cluster-mate. -/
lemma nbrTreated_eq_false_of_treated (hD : AtMostOnePerCluster clus D) {z : U → Bool}
    (hz : D.p z ≠ 0) {i : U} (hi : z i = true) : nbrTreated clus i z = false := by
  simp only [nbrTreated, decide_eq_false_iff_not]
  rintro ⟨k, hk, hzk⟩
  exact ((mem_sibs clus).mp hk).1 (hD z hz k i ((mem_sibs clus).mp hk).2 hzk hi)

/-- `P(Cᵢ = 1) = mq`. -/
lemma E_clusTreated (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) (i : U) :
    D.E (fun z => if clusTreated clus i z then (1 : ℝ) else 0) = (m : ℝ) * q := by
  have h : ∀ z, D.p z ≠ 0 → (if clusTreated clus i z then (1 : ℝ) else 0)
      = (if z i then (1 : ℝ) else 0) + (if nbrTreated clus i z then (1 : ℝ) else 0) := by
    intro z hz
    cases hi : z i
    · simp [clusTreated, hi]
    · simp [clusTreated, hi, nbrTreated_eq_false_of_treated hD hz hi]
  rw [E_congr_support D h, FiniteDesign.E_add, hq, E_nbrInd hD hq hsize i]
  ring

/-- `P(Wᵢ = 0, Cᵢ = 1) = (m − 1)q`. -/
lemma E_untreated_clusTreated (hD : AtMostOnePerCluster clus D)
    (hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = q)
    (hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m) (i : U) :
    D.E (fun z => if z i = false ∧ clusTreated clus i z = true then (1 : ℝ) else 0)
      = ((m : ℝ) - 1) * q := by
  rw [← E_nbrInd hD hq hsize i]
  refine E_congr_support D fun z hz => ?_
  cases hi : z i
  · simp [clusTreated, hi]
  · simp [nbrTreated_eq_false_of_treated hD hz hi]

end General

/-! ### The paper's two-stage design -/

section TwoStage

variable [Fintype C] (clus : U → C)

/-- The [uniform design](goal) on [a nonempty finite type](hyp:h). -/
noncomputable abbrev uniformDesignOfCard (α : Type*) [Fintype α] (h : 0 < Fintype.card α) :
    FiniteDesign α :=
  @Statistics.DesignBased.uniformDesign α _ (Fintype.card_pos_iff.mp h)

/-- The [two-stage design of Example 3](goal): [`R` clusters](hyp:R) treated by complete
randomization, then one uniformly chosen member of each treated cluster. -/
noncomputable def twoStageDesign (R : ℕ) (hR : R ≤ Fintype.card C)
    (hne : ∀ c, 0 < Fintype.card {k // clus k = c}) : FiniteDesign (U → Bool) :=
  (compound (completeRandomization R hR)
      (fun _ c => uniformDesignOfCard {k // clus k = c} (hne c))).map
    (fun sw k => decide (clus k ∈ sw.1.val ∧ (sw.2 (clus k)).val = k))

theorem twoStage_atMostOne (R : ℕ) (hR : R ≤ Fintype.card C)
    (hne : ∀ c, 0 < Fintype.card {k // clus k = c}) :
    AtMostOnePerCluster clus (twoStageDesign clus R hR hne) := by
  intro z hz k l hkl hzk hzl
  rw [twoStageDesign, FiniteDesign.map_p] at hz
  obtain ⟨sw, _, hsw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hf : (fun k => decide (clus k ∈ sw.1.val ∧ (sw.2 (clus k)).val = k)) = z := by
    by_contra hne'
    exact hsw (by rw [if_neg hne'])
  rw [← hf] at hzk hzl
  simp only [decide_eq_true_eq] at hzk hzl
  have hcongr : ∀ c c' (h : c = c'), (sw.2 c).val = (sw.2 c').val := by
    rintro _ _ rfl; rfl
  rw [← hzk.2, ← hzl.2]
  exact hcongr _ _ hkl

theorem twoStage_marg (R : ℕ) (hR : R ≤ Fintype.card C)
    (hne : ∀ c, 0 < Fintype.card {k // clus k = c}) (k : U) :
    (twoStageDesign clus R hR hne).E (fun z => if z k then (1 : ℝ) else 0)
      = (R : ℝ) / (Fintype.card C : ℝ) * (1 / (Fintype.card {k' // clus k' = clus k} : ℝ)) := by
  rw [twoStageDesign, FiniteDesign.E_map]
  have hpt : ∀ sw : {S : Finset C // S.card = R} × ((c : C) → {k // clus k = c}),
      (if decide (clus k ∈ sw.1.val ∧ (sw.2 (clus k)).val = k) then (1 : ℝ) else 0)
        = (if clus k ∈ sw.1.val then (1 : ℝ) else 0)
          * (if (sw.2 (clus k)).val = k then (1 : ℝ) else 0) := by
    intro sw
    by_cases h1 : clus k ∈ sw.1.val <;> by_cases h2 : (sw.2 (clus k)).val = k <;> simp [h1, h2]
  rw [FiniteDesign.E_congr _ hpt, FiniteDesign.E_compound_factor (completeRandomization R hR)
    (fun _ c => uniformDesignOfCard {k // clus k = c} (hne c))
    (fun s => if clus k ∈ s.val then (1 : ℝ) else 0) (clus k)
    (fun w => if w.val = k then (1 : ℝ) else 0)]
  have hu : (uniformDesignOfCard {k' // clus k' = clus k} (hne (clus k))).E
      (fun w => if w.val = k then (1 : ℝ) else 0)
      = 1 / (Fintype.card {k' // clus k' = clus k} : ℝ) := by
    unfold FiniteDesign.E uniformDesignOfCard
    simp only [Statistics.DesignBased.uniformDesign_p]
    rw [Finset.sum_eq_single ⟨k, rfl⟩]
    · simp
    · intro w _ hw
      have : w.val ≠ k := fun e => hw (Subtype.ext e)
      simp [this]
    · simp
  rw [hu, FiniteDesign.E_mul_const]
  congr 1
  exact completeRandomization_incl R hR (clus k)

/-- **Example 3** (eq. `exam3_targets2`): under the two-stage design with clusters of size `m`
and `ρ = R/K`, `τ_ADE = (ρ − ρ/m) τ_SELF,1 + (1 − ρ + ρ/m) τ_SELF,0` and
`τ_AIE = (m − 1)((ρ/m) τ_SPILL,1 + (1 − ρ + ρ/m) τ_SPILL,0)`. -/
theorem ade_aie_twoStage_expoOutcome (R : ℕ) (hR : R ≤ Fintype.card C) (m : ℕ) (hm1 : 0 < m)
    (hm : ∀ c, Fintype.card {k // clus k = c} = m) (Y11 Y10 Y01 Y00 : U → ℝ) :
    let D := twoStageDesign clus R hR (fun c => by rw [hm c]; exact hm1)
    let ρ : ℝ := (R : ℝ) / (Fintype.card C : ℝ)
    ade D (expoOutcome clus Y11 Y10 Y01 Y00)
        = (ρ - ρ / m) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y01 i))
          + (1 - ρ + ρ / m) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y10 i - Y00 i))
      ∧ aie D (expoOutcome clus Y11 Y10 Y01 Y00)
        = ((m : ℝ) - 1) * (ρ / m * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y10 i))
          + (1 - ρ + ρ / m) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y01 i - Y00 i))) := by
  intro D ρ
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm1.ne'
  have hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m := fun i => by
    rw [← Fintype.card_subtype]; exact hm (clus i)
  have hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = ρ / m := fun k => by
    rw [twoStage_marg, hm (clus k)]; ring
  have hD := twoStage_atMostOne clus R hR (fun c => by rw [hm c]; exact hm1)
  refine ⟨?_, ?_⟩
  · rw [ade_expoOutcome_eq Y11 Y10 Y01 Y00 hD hq hsize]
    field_simp
    ring
  · rw [aie_expoOutcome_eq Y11 Y10 Y01 Y00 hD hq hsize]
    field_simp
    ring

/-- **Example 3 for large clusters**, with the exact error. Under the two-stage design,
`τ_ADE` differs from `ρ τ_SELF,1 + (1 − ρ) τ_SELF,0` by `(ρ/m)(τ_SELF,0 − τ_SELF,1)`, and
`τ_AIE/(m − 1)` differs from `(1 − ρ) τ_SPILL,0` by `(ρ/m)(τ_SPILL,1 + τ_SPILL,0)`. The paper's
sentence prints `τ_ADE` where `τ_AIE/(m − 1)` belongs. -/
theorem twoStage_large_cluster (R : ℕ) (hR : R ≤ Fintype.card C) (m : ℕ) (hm1 : 1 < m)
    (hm : ∀ c, Fintype.card {k // clus k = c} = m) (Y11 Y10 Y01 Y00 : U → ℝ) :
    let D := twoStageDesign clus R hR (fun c => by rw [hm c]; exact zero_lt_one.trans hm1)
    let ρ : ℝ := (R : ℝ) / (Fintype.card C : ℝ)
    let self1 := (1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y01 i)
    let self0 := (1 / (Fintype.card U : ℝ)) * ∑ i, (Y10 i - Y00 i)
    let spill1 := (1 / (Fintype.card U : ℝ)) * ∑ i, (Y11 i - Y10 i)
    let spill0 := (1 / (Fintype.card U : ℝ)) * ∑ i, (Y01 i - Y00 i)
    ade D (expoOutcome clus Y11 Y10 Y01 Y00) - (ρ * self1 + (1 - ρ) * self0)
        = ρ / m * (self0 - self1)
      ∧ aie D (expoOutcome clus Y11 Y10 Y01 Y00) / ((m : ℝ) - 1) - (1 - ρ) * spill0
        = ρ / m * (spill1 + spill0) := by
  intro D ρ self1 self0 spill1 spill0
  obtain ⟨h1, h2⟩ := ade_aie_twoStage_expoOutcome clus R hR m (zero_lt_one.trans hm1) hm
    Y11 Y10 Y01 Y00
  have hm' : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm1.ne')
  have h1' : ade D (expoOutcome clus Y11 Y10 Y01 Y00)
      = (ρ - ρ / m) * self1 + (1 - ρ + ρ / m) * self0 := h1
  have h2' : aie D (expoOutcome clus Y11 Y10 Y01 Y00)
      = ((m : ℝ) - 1) * (ρ / m * spill1 + (1 - ρ + ρ / m) * spill0) := h2
  refine ⟨?_, ?_⟩
  · rw [h1']; ring
  · rw [h2', mul_div_cancel_left₀ _ hm']; ring

/-- **The large-cluster sentence as printed fails.** If treatment raises a unit's own outcome from
0 to 1 and nothing spills over, then `τ_ADE = 1` for every cluster size and every `ρ`, while
`τ_SPILL,0` times the control probability is `0`. -/
theorem twoStage_large_cluster_counterexample [Nonempty U] (R : ℕ) (hR : R ≤ Fintype.card C)
    (m : ℕ) (hm1 : 0 < m) (hm : ∀ c, Fintype.card {k // clus k = c} = m) :
    let D := twoStageDesign clus R hR (fun c => by rw [hm c]; exact hm1)
    let ρ : ℝ := (R : ℝ) / (Fintype.card C : ℝ)
    let Y1 : U → ℝ := fun _ => 1
    let Y0 : U → ℝ := fun _ => 0
    ade D (expoOutcome clus Y1 Y1 Y0 Y0) = 1
      ∧ (1 - ρ) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y0 i - Y0 i)) = 0 := by
  intro D ρ Y1 Y0
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : (1 / (Fintype.card U : ℝ)) * ∑ i, (Y1 i - Y0 i) = 1 := by
    simp [Y1, Y0, hn]
  have h1 : ade D (expoOutcome clus Y1 Y1 Y0 Y0)
      = (ρ - ρ / m) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y1 i - Y0 i))
        + (1 - ρ + ρ / m) * ((1 / (Fintype.card U : ℝ)) * ∑ i, (Y1 i - Y0 i)) :=
    (ade_aie_twoStage_expoOutcome clus R hR m hm1 hm Y1 Y1 Y0 Y0).1
  refine ⟨?_, by simp⟩
  rw [h1, hs]
  ring

end TwoStage

/-- The algebra behind `twoStage_spill_coef`: with `P(Cᵢ = 1) = ρ` and
`P(Wᵢ = 0, Cᵢ = 1) = ρ(m − 1)/m`, the printed coefficient `(m − 1)ρ + ρ(m − 1)/m` equals
`(m − 1)(1 − ρ + ρ/m)` (for `m ≠ 1`) only when `ρ = 1/2`. -/
theorem printed_spill_coef_eq_iff (m ρ : ℝ) (hm : m ≠ 0) (hm1 : m ≠ 1) :
    (m - 1) * ρ + ρ * (m - 1) / m = (m - 1) * (1 - ρ + ρ / m) ↔ ρ = 1 / 2 := by
  have h1 : m - 1 ≠ 0 := sub_ne_zero.mpr hm1
  have key : (m - 1) * ρ + ρ * (m - 1) / m - (m - 1) * (1 - ρ + ρ / m)
      = (m - 1) * (2 * ρ - 1) := by
    field_simp
    ring
  constructor
  · intro h
    have : (m - 1) * (2 * ρ - 1) = 0 := by rw [← key, h, sub_self]
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h1
    · linarith
  · rintro rfl
    rw [← sub_eq_zero, key]
    ring

/-- **Example 3, the line before the final display of `τ_AIE`** (Appendix B), under the two-stage
design with clusters of size `m > 1`. For every unit `i`, the coefficient on `τ_SPILL,0` with
`P(Cᵢ = 0)`, `(m − 1)P(Cᵢ = 0) + P(Wᵢ = 0, Cᵢ = 1)`, is the `(m − 1)(1 − ρ + ρ/m)` of the
display. The printed one, with `P(Cᵢ = 1)` in place of `P(Cᵢ = 0)`, equals it only when
`ρ = 1/2`. -/
theorem twoStage_spill_coef {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
    (clus : U → C) (R : ℕ) (hR : R ≤ Fintype.card C) (m : ℕ) (hm1 : 1 < m)
    (hm : ∀ c, Fintype.card {k // clus k = c} = m) (i : U) :
    let D := twoStageDesign clus R hR (fun c => by rw [hm c]; exact zero_lt_one.trans hm1)
    let ρ : ℝ := (R : ℝ) / (Fintype.card C : ℝ)
    let pC1 := D.E (fun z => if clusTreated clus i z then (1 : ℝ) else 0)
    let pC0 := D.E (fun z => if clusTreated clus i z then (0 : ℝ) else 1)
    let pW0C1 := D.E (fun z => if z i = false ∧ clusTreated clus i z = true then (1 : ℝ) else 0)
    ((m : ℝ) - 1) * pC0 + pW0C1 = ((m : ℝ) - 1) * (1 - ρ + ρ / m)
      ∧ (((m : ℝ) - 1) * pC1 + pW0C1 = ((m : ℝ) - 1) * (1 - ρ + ρ / m) ↔ ρ = 1 / 2) := by
  intro D ρ pC1 pC0 pW0C1
  have hm0' : 0 < m := zero_lt_one.trans hm1
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0'.ne'
  have hsize : ∀ i, (univ.filter fun k => clus k = clus i).card = m := fun i => by
    rw [← Fintype.card_subtype]; exact hm (clus i)
  have hq : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = ρ / m := fun k => by
    rw [twoStage_marg, hm (clus k)]; ring
  have hD : AtMostOnePerCluster clus D :=
    twoStage_atMostOne clus R hR (fun c => by rw [hm c]; exact hm0')
  have h1 : pC1 = ρ := by
    rw [show pC1 = (m : ℝ) * (ρ / m) from E_clusTreated hD hq hsize i]
    field_simp
  have h0 : pC0 = 1 - ρ := by
    have h : ∀ z, (if clusTreated clus i z then (0 : ℝ) else 1)
        = 1 - (if clusTreated clus i z then (1 : ℝ) else 0) := fun z => by
      split_ifs <;> simp
    have h' : pC0 = 1 - pC1 := by
      change D.E _ = 1 - D.E _
      rw [FiniteDesign.E_congr D h, FiniteDesign.E_sub, FiniteDesign.E_const]
    rw [h', h1]
  have h01 : pW0C1 = ((m : ℝ) - 1) * (ρ / m) := E_untreated_clusTreated hD hq hsize i
  refine ⟨?_, ?_⟩
  · rw [h0, h01]; ring
  · rw [h1, h01, ← printed_spill_coef_eq_iff (m : ℝ) ρ hm0 (by exact_mod_cast hm1.ne'),
      show ((m : ℝ) - 1) * (ρ / m) = ρ * ((m : ℝ) - 1) / m by ring]

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias example3_ade := ade_expoOutcome_eq
@[deprecated (since := "2026-12-13")] alias example3_aie := aie_expoOutcome_eq
@[deprecated (since := "2026-12-13")] alias hlw_example3 := ade_aie_twoStage_expoOutcome
@[deprecated (since := "2026-12-13")] alias example3_printed_line_iff := printed_spill_coef_eq_iff

end ExperimentLib
