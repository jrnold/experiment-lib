/-
Hu, Li & Wager (2022), §4 Examples 1 and 2, and the bridge to the project's models. See
`docs/notes/hu-li-wager-proof-check.md`.

* Example 1 (linear-in-means on a directed graph `E`): `ade_limOutcome` (`τ_ADE = β₂`),
  `aie_limOutcome_eq` (`τ_AIE = β₃ · #{i : i has a neighbour}/n`), `ade_aie_limOutcome` (`τ_AIE =
  β₃` when every unit has a neighbour, as the paper's `0/0`-free model needs), for every design.
* Example 2 (saturated linear model): `satOutcome_eq_linB` (it is M12's `linB`),
  `ade_aie_satOutcome` (`τ_ADE = mean βᵢ`, `τ_AIE = (1/n) ∑ᵢ ∑_{j ≠ i} νᵢⱼ`), for every design.
* Project bridge, `linB` (M12): the cluster HT bias is minus the cross-cluster AIE
  (`ht_bias_linB_eq_neg_aieCross`), so the HT estimator targets `ADE + AIE − AIE_cross`
  (`E_tauHat_linB_eq`).
* Project bridge, linear exposure model (M3): for any design whose unit marginals are `p`,
  `ade_linearOutcome`, `aie_linearOutcome` (`(φ₁p + φ₀(1 − p)) · s` with `s` the share of
  units with a neighbour), `aieCross_linearOutcome` (`(φ₁p + φ₀(1 − p)) · b_n`);
  `aoe_linearOutcome_sub_gate` (`AOE − GATE = (φ₁ − φ₀)(2p − 1) s`, zero at `p = 1/2`);
  `bias_linearOutcome_eq_aieCross` (HT bias `= −AIE_cross − (φ₁ − φ₀)(1 − 2p) b_n`; minus
  the cross-cluster AIE exactly when `φ₁ = φ₀`, `p = 1/2` or `b_n = 0`).
-/
module

public import ExperimentLib.Papers.HuLiWager.HuLiWager
public import ExperimentLib.Core.Design.ClusterUnitDesign
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] in
/-- Switching unit `i` changes the treated count of a set `S` by `1(i ∈ S)`. -/
lemma sum_ind_update_sub (S : Finset U) (i : U) (z : U → Bool) :
    ∑ k ∈ S, (if Function.update z i true k then (1 : ℝ) else 0)
      - ∑ k ∈ S, (if Function.update z i false k then (1 : ℝ) else 0)
      = if i ∈ S then 1 else 0 := by
  rw [← Finset.sum_sub_distrib]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem i h]
    · simp
    · intro k _ hk
      simp [Function.update_of_ne hk]
  · refine Finset.sum_eq_zero fun k hk => ?_
    have : k ≠ i := fun e => h (e ▸ hk)
    simp [Function.update_of_ne this]

omit [Fintype U] in
lemma ind_update_sub (i j : U) (z : U → Bool) :
    (if Function.update z i true j then (1 : ℝ) else 0)
      - (if Function.update z i false j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-! ### Example 1: linear-in-means -/

section Example1

variable (Eg : U → U → Prop) [DecidableRel Eg]

/-- [Unit `i`'s neighbours](goal) `{j ≠ i : E_ij = 1}` in [the paper's edge matrix](hyp:Eg)
(`E_ij = 1`: `j`'s treatment may affect `i`). -/
def limNbrs (i : U) : Finset U := (univ.erase i).filter (Eg i)

/-- [Example 1's linear-in-means model](goal)
`Yᵢ = β₁ + β₂Wᵢ + β₃ ∑_{j ≠ i} E_ij Wⱼ / ∑_{j ≠ i} E_ij + εᵢ` (Lean reads `0/0` as `0`). -/
noncomputable def limOutcome (β₁ β₂ β₃ : ℝ) (ε : U → ℝ) : U → (U → Bool) → ℝ := fun i z =>
  β₁ + β₂ * (if z i then 1 else 0)
    + β₃ * (∑ j ∈ limNbrs Eg i, (if z j then (1 : ℝ) else 0)) / ((limNbrs Eg i).card : ℝ) + ε i

lemma not_mem_limNbrs_self (i : U) : i ∉ limNbrs Eg i := by simp [limNbrs]

lemma pairEffect_limOutcome (β₁ β₂ β₃ : ℝ) (ε : U → ℝ) (i j : U) (z : U → Bool) :
    pairEffect (limOutcome Eg β₁ β₂ β₃ ε) i j z
      = β₂ * (if j = i then 1 else 0)
        + β₃ * (if i ∈ limNbrs Eg j then 1 else 0) / ((limNbrs Eg j).card : ℝ) := by
  have h1 := sum_ind_update_sub (limNbrs Eg j) i z
  have h2 := ind_update_sub i j z
  unfold pairEffect limOutcome
  rw [← h1, ← h2]
  ring

/-- **Example 1, direct effect:** `τ_ADE = β₂`, for every design. -/
theorem ade_limOutcome [Nonempty U] (D : FiniteDesign (U → Bool)) (β₁ β₂ β₃ : ℝ)
    (ε : U → ℝ) : ade D (limOutcome Eg β₁ β₂ β₃ ε) = β₂ := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold ade
  simp only [fun i => FiniteDesign.E_congr D (pairEffect_limOutcome Eg β₁ β₂ β₃ ε i i),
    FiniteDesign.E_const, not_mem_limNbrs_self, if_true, if_false]
  simp only [mul_one, mul_zero, zero_div, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Example 1, indirect effect, in general:** `τ_AIE = β₃ · #{i : i has a neighbour}/n`, for
every design. -/
theorem aie_limOutcome_eq (D : FiniteDesign (U → Bool)) (β₁ β₂ β₃ : ℝ) (ε : U → ℝ) :
    aie D (limOutcome Eg β₁ β₂ β₃ ε)
      = β₃ * ((univ.filter fun i => (limNbrs Eg i).Nonempty).card : ℝ)
          / (Fintype.card U : ℝ) := by
  unfold aie
  have hpt : ∀ i, ∀ j ∈ univ.erase i, D.E (pairEffect (limOutcome Eg β₁ β₂ β₃ ε) i j)
      = β₃ * (if i ∈ limNbrs Eg j then 1 else 0) / ((limNbrs Eg j).card : ℝ) := by
    intro i j hj
    rw [FiniteDesign.E_congr D (pairEffect_limOutcome Eg β₁ β₂ β₃ ε i j), FiniteDesign.E_const,
      if_neg (Finset.ne_of_mem_erase hj)]
    ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpt i),
    sum_sum_erase_swap (fun j i => β₃ * (if i ∈ limNbrs Eg j then 1 else 0)
      / ((limNbrs Eg j).card : ℝ))]
  have hrow : ∀ i, ∑ j ∈ univ.erase i, β₃ * (if j ∈ limNbrs Eg i then (1 : ℝ) else 0)
      / ((limNbrs Eg i).card : ℝ) = if (limNbrs Eg i).Nonempty then β₃ else 0 := by
    intro i
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_boole]
    have hf : (univ.erase i).filter (fun j => j ∈ limNbrs Eg i) = limNbrs Eg i := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro h; exact (Finset.mem_filter.mp h).1
    rw [hf]
    split_ifs with hne
    · have : ((limNbrs Eg i).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  simp only [hrow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Example 1:** when every unit has a neighbour (so the model's denominators are nonzero),
`τ_ADE = β₂` and `τ_AIE = β₃`, for every design. -/
theorem ade_aie_limOutcome [Nonempty U] (D : FiniteDesign (U → Bool)) (β₁ β₂ β₃ : ℝ) (ε : U → ℝ)
    (h : ∀ i, (limNbrs Eg i).Nonempty) :
    ade D (limOutcome Eg β₁ β₂ β₃ ε) = β₂ ∧ aie D (limOutcome Eg β₁ β₂ β₃ ε) = β₃ := by
  refine ⟨ade_limOutcome Eg D β₁ β₂ β₃ ε, ?_⟩
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [aie_limOutcome_eq, Finset.filter_true_of_mem fun i _ => h i, Finset.card_univ]
  field_simp

end Example1

/-! ### Example 2: saturated linear model -/

/-- [Example 2's saturated linear model](goal) `Yᵢ = αᵢ + βᵢWᵢ + ∑_{j ≠ i} νᵢⱼWⱼ + εᵢ`. -/
noncomputable def satOutcome (α β : U → ℝ) (ν : U → U → ℝ) (ε : U → ℝ) :
    U → (U → Bool) → ℝ := fun i z =>
  α i + β i * (if z i then 1 else 0) + ∑ j ∈ univ.erase i, ν i j * (if z j then 1 else 0) + ε i

/-- The saturated model is `linB`, with direct effects on the diagonal. Under it the effect of `i`
on `j` is `ν_ji`; the derivation in Appendix B writes `ν_ij`, which leaves the double sum
unchanged. -/
theorem satOutcome_eq_linB (α β : U → ℝ) (ν : U → U → ℝ) (ε : U → ℝ) :
    satOutcome α β ν ε = linB (fun i => α i + ε i) (fun i j => if i = j then β i else ν i j) := by
  funext i z
  unfold satOutcome linB
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∑ j ∈ univ.erase i, (if i = j then β i else ν i j) * (if z j then (1 : ℝ) else 0)
      = ∑ j ∈ univ.erase i, ν i j * (if z j then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  simp only [this, if_true]
  ring

/-- **Example 2:** `τ_ADE = (1/n) ∑ᵢ βᵢ` and `τ_AIE = (1/n) ∑ᵢ ∑_{j ≠ i} νᵢⱼ`, for every
design. -/
theorem ade_aie_satOutcome (D : FiniteDesign (U → Bool)) (α β : U → ℝ) (ν : U → U → ℝ) (ε : U → ℝ) :
    ade D (satOutcome α β ν ε) = (1 / (Fintype.card U : ℝ)) * ∑ i, β i
      ∧ aie D (satOutcome α β ν ε)
          = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j ∈ univ.erase i, ν i j := by
  rw [satOutcome_eq_linB, ade_linB, aie_linB']
  refine ⟨by simp, ?_⟩
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]

/-! ### Project bridge: `linB` (M12) -/

section Bridge

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Under `linB`, the Horvitz–Thompson bias under cluster randomization is minus the
cross-cluster AIE (which does not depend on the design `D'`). -/
theorem ht_bias_linB_eq_neg_aieCross (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (D' : FiniteDesign (U → Bool)) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linB a B)) - gate (linB a B)
      = -aieCross D' (linB a B) clus := by
  rw [bias_linB clus a B p hp0 hp1, aieCross_linB]
  ring

/-- Under `linB`, the cluster HT estimator's mean is `ADE + AIE − AIE_cross`: it estimates the
direct effect plus the within-cluster indirect effect. -/
theorem E_tauHat_linB_eq (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (D' : FiniteDesign (U → Bool)) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linB a B))
      = ade D' (linB a B) + aie D' (linB a B) - aieCross D' (linB a B) clus := by
  have h := ht_bias_linB_eq_neg_aieCross clus a B p hp0 hp1 D'
  rw [← aoe_eq_ade_add_aie, aoe_linB]
  linarith

/-! ### Project bridge: the linear exposure model (M3) -/

variable (G : Graph U) (α : U → ℝ) (τd φ₁ φ₀ : ℝ)

omit [Fintype U] in
lemma treatedShare_update_self (i : U) (b : Bool) (z : U → Bool) :
    treatedShare G i (Function.update z i b) = treatedShare G i z := by
  unfold treatedShare
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k ≠ i := fun e => G.irrefl i (e ▸ hk)
  rw [Function.update_of_ne this]

omit [Fintype U] in
lemma pairEffect_linearOutcome_self (i : U) (z : U → Bool) :
    pairEffect (linearOutcome G α τd φ₁ φ₀) i i z = τd + (φ₁ - φ₀) * treatedShare G i z := by
  unfold pairEffect linearOutcome
  simp only [treatedShare_update_self, Function.update_self, if_true]
  simp
  ring

omit [Fintype U] in
lemma pairEffect_linearOutcome_ne {i j : U} (hij : i ≠ j) (z : U → Bool) :
    pairEffect (linearOutcome G α τd φ₁ φ₀) i j z
      = (φ₁ - φ₀) * ((if i ∈ G.N j then 1 else 0) / G.degC j) * (if z j then 1 else 0)
        + φ₀ * ((if i ∈ G.N j then 1 else 0) / G.degC j) := by
  have hs : treatedShare G j (Function.update z i true)
      - treatedShare G j (Function.update z i false)
      = (if i ∈ G.N j then 1 else 0) / G.degC j := by
    unfold treatedShare
    rw [← sub_div, sum_ind_update_sub]
  have hzj : ∀ b, Function.update z i b j = z j := fun b => Function.update_of_ne hij.symm _ _
  unfold pairEffect linearOutcome
  simp only [hzj]
  rw [← hs]
  split_ifs <;> ring

variable {D : FiniteDesign (U → Bool)} {p : ℝ}

lemma E_treatedShare (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p) (i : U) :
    D.E (treatedShare G i) = p * ((G.N i).card : ℝ) / G.degC i := by
  have h : ∀ z, treatedShare G i z
      = (1 / G.degC i) * ∑ k ∈ G.N i, (if z k then (1 : ℝ) else 0) := fun z => by
    rw [treatedShare]; ring
  rw [FiniteDesign.E_congr D h, FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [hm, Finset.sum_const, nsmul_eq_mul]
  ring

lemma E_pairEffect_linearOutcome_ne (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p)
    {i j : U} (hij : i ≠ j) :
    D.E (pairEffect (linearOutcome G α τd φ₁ φ₀) i j)
      = (φ₁ * p + φ₀ * (1 - p)) * ((if i ∈ G.N j then 1 else 0) / G.degC j) := by
  rw [FiniteDesign.E_congr D (pairEffect_linearOutcome_ne G α τd φ₁ φ₀ hij), FiniteDesign.E_add,
    FiniteDesign.E_const_mul, hm, FiniteDesign.E_const]
  ring

/-- **ADE under the linear exposure model**, for any design with unit marginals `p`:
`τd + (φ₁ − φ₀) p s`. -/
theorem ade_linearOutcome [Nonempty U] (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p) :
    ade D (linearOutcome G α τd φ₁ φ₀) = τd + (φ₁ - φ₀) * p * nbrShare G := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpt : ∀ i, D.E (pairEffect (linearOutcome G α τd φ₁ φ₀) i i)
      = τd + (φ₁ - φ₀) * p * (((G.N i).card : ℝ) / G.degC i) := by
    intro i
    rw [FiniteDesign.E_congr D (pairEffect_linearOutcome_self G α τd φ₁ φ₀ i), FiniteDesign.E_add,
      FiniteDesign.E_const, FiniteDesign.E_const_mul, E_treatedShare G hm]
    ring
  unfold ade nbrShare
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  field_simp

lemma sum_erase_mem_N (i : U) :
    ∑ j ∈ univ.erase i, (if j ∈ G.N i then (1 : ℝ) else 0) = ((G.N i).card : ℝ) := by
  rw [Finset.sum_boole]
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    and_iff_right_iff_imp]
  intro h e
  exact G.irrefl i (e ▸ h)

/-- **AIE under the linear exposure model**, for any design with unit marginals `p`:
`(φ₁p + φ₀(1 − p)) s`. -/
theorem aie_linearOutcome (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p) :
    aie D (linearOutcome G α τd φ₁ φ₀) = (φ₁ * p + φ₀ * (1 - p)) * nbrShare G := by
  unfold aie nbrShare
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      E_pairEffect_linearOutcome_ne G α τd φ₁ φ₀ hm (Finset.ne_of_mem_erase hj).symm,
    sum_sum_erase_swap (fun j i => (φ₁ * p + φ₀ * (1 - p))
      * ((if i ∈ G.N j then 1 else 0) / G.degC j))]
  have hrow : ∀ i, ∑ j ∈ univ.erase i, (φ₁ * p + φ₀ * (1 - p))
      * ((if j ∈ G.N i then (1 : ℝ) else 0) / G.degC i)
      = (φ₁ * p + φ₀ * (1 - p)) * (((G.N i).card : ℝ) / G.degC i) := by
    intro i
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_erase_mem_N]
  simp only [hrow, ← Finset.mul_sum]
  ring

omit [Fintype C] in
/-- **The cross-cluster AIE under the linear exposure model**, for any design with unit
marginals `p`: `(φ₁p + φ₀(1 − p)) b_n`. -/
theorem aieCross_linearOutcome (clus : U → C)
    (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p) :
    aieCross D (linearOutcome G α τd φ₁ φ₀) clus = (φ₁ * p + φ₀ * (1 - p)) * G.bn clus := by
  have hpt : ∀ i j, (if clus i = clus j then 0
      else D.E (pairEffect (linearOutcome G α τd φ₁ φ₀) i j))
      = (φ₁ * p + φ₀ * (1 - p))
        * ((if i ∈ G.N j ∧ clus i ≠ clus j then 1 else 0) / G.degC j) := by
    intro i j
    by_cases h : clus i = clus j
    · simp [h]
    · have hij : i ≠ j := fun e => h (e ▸ rfl)
      rw [if_neg h, E_pairEffect_linearOutcome_ne G α τd φ₁ φ₀ hm hij]
      simp [h]
  unfold aieCross Graph.bn
  simp only [hpt]
  rw [Finset.sum_comm]
  have hcol : ∀ j, ∑ i, (φ₁ * p + φ₀ * (1 - p))
      * ((if i ∈ G.N j ∧ clus i ≠ clus j then (1 : ℝ) else 0) / G.degC j)
      = (φ₁ * p + φ₀ * (1 - p)) * ((G.cut clus j : ℝ) / G.degC j) := by
    intro j
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_boole]
    congr 3
    unfold Graph.cut
    congr 1
    ext i
    simp
  simp only [hcol, ← Finset.mul_sum]
  ring

/-- **AOE versus GATE under the linear exposure model**: `AOE − GATE = (φ₁ − φ₀)(2p − 1) s` for
any design with unit marginals `p`. So the AOE is the GATE when `p = 1/2` (the outcome is
quadratic in the assignment, and a quadratic's secant slope over `[0, 1]` is its slope at
`1/2`), or when `φ₁ = φ₀` (linear outcome), and not otherwise unless `s = 0`. -/
theorem aoe_linearOutcome_sub_gate [Nonempty U]
    (hm : ∀ k, D.E (fun z => if z k then (1 : ℝ) else 0) = p) :
    aoe D (linearOutcome G α τd φ₁ φ₀) - gate (linearOutcome G α τd φ₁ φ₀)
      = (φ₁ - φ₀) * (2 * p - 1) * nbrShare G := by
  rw [aoe_eq_ade_add_aie, ade_linearOutcome G α τd φ₁ φ₀ hm, aie_linearOutcome G α τd φ₁ φ₀ hm,
    gate_linearOutcome]
  ring

/-- **HT bias versus the cross-cluster AIE under the linear exposure model.** Under cluster
randomization, the HT bias (M3, `bias_linearOutcome`) is
`−AIE_cross − (φ₁ − φ₀)(1 − 2p) b_n`, with `AIE_cross` taken under the same design. -/
theorem bias_linearOutcome_eq_aieCross (clus : U → C) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcome G α τd φ₁ φ₀))
      - gate (linearOutcome G α τd φ₁ φ₀)
      = -aieCross (unitDesign clus p hp0.le hp1.le) (linearOutcome G α τd φ₁ φ₀) clus
        - (φ₁ - φ₀) * (1 - 2 * p) * G.bn clus := by
  rw [bias_linearOutcome G clus α τd φ₁ φ₀ p hp0 hp1,
    aieCross_linearOutcome G α τd φ₁ φ₀ clus (unitDesign_marg clus p hp0 hp1)]
  ring

/-- With equal spillovers (`φ₁ = φ₀`), the cluster HT bias is exactly minus the cross-cluster
AIE. -/
theorem bias_linearOutcome_equal_eq_neg_aieCross (clus : U → C) (φ p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linearOutcome G α τd φ φ))
      - gate (linearOutcome G α τd φ φ)
      = -aieCross (unitDesign clus p hp0.le hp1.le) (linearOutcome G α τd φ φ) clus := by
  rw [bias_linearOutcome_eq_aieCross G α τd φ φ clus p hp0 hp1]
  ring

end Bridge

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias hlw_example1_ade := ade_limOutcome
@[deprecated (since := "2026-12-13")] alias hlw_example1_aie := aie_limOutcome_eq
@[deprecated (since := "2026-12-13")] alias hlw_example1 := ade_aie_limOutcome
@[deprecated (since := "2026-12-13")] alias hlw_example2 := ade_aie_satOutcome

end ExperimentLib
