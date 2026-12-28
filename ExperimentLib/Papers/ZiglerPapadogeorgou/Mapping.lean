/-
Interference mappings (§3.2, Figure 1, §5 opening) and the relation between `ℳ`-indexed and
`𝒫`-indexed effects (§4.3) for Zigler & Papadogeorgou (arXiv:1807.08660v1).

* Bipartite partial interference is a block mapping `t_{ji} = 1[c_𝒫(i) = c_ℳ(j)]`
  (`blockMap`). Its interference sets are equal within a cluster and disjoint across clusters
  (`blockMap_same_diff`; the paper's "`T_j = T_{j'}` in the same cluster, otherwise
  `T_j^⊤ T_{j'} = 0`"), and conversely every
  mapping with nonempty, pairwise equal-or-disjoint interference sets is a block mapping
  (`partial_iff`).
* Figure 1: the three `4 × 3` mappings; (a) and (b) are block mappings, (c) is not.
* §4.3 defines `𝒫`-indexed effects `DE_i(α)` by averaging `DE_{(i,j)}(α)` over the downwind set.
  Both indexings count the same edges: `∑_j |T_j| DE_j(α) = ∑_i |T^⊤_i| DE_i(α)`
  (`sum_card_DEj_eq`), so the population averages agree on biregular mappings
  (`DEbarM_eq_DEbarP`).
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Setting
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace ZP

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-! ### Partial interference -/

/-- The [block interference mapping](goal) of [a clustering of the interventional
units](hyp:cP) and [of the outcome units](hyp:cM): `m_j` is affected by exactly the `p_i` in its
cluster (§5: "`t_{ji} = 1` for all `p_i ∈ P^k`, `t_{ji} = 0` otherwise"). -/
def blockMap {κ : Type*} [DecidableEq κ] (cP : N → κ) (cM : M → κ) : M → N → Bool :=
  fun j i => decide (cP i = cM j)

/-- [Interference sets are pairwise equal or disjoint](goal) (`T_j = T_{j'}` or
`T_j^⊤ T_{j'} = 0`). -/
def EqOrDisjoint (S : M → Finset N) : Prop := ∀ j j', S j = S j' ∨ Disjoint (S j) (S j')

omit [Fintype M] [DecidableEq N] [DecidableEq M] in
/-- **§3.2 / §5.** Under [a block mapping](hyp:cP,cM), [interference sets of outcome units in the
same cluster are equal, and those of outcome units in different clusters are disjoint](goal). -/
theorem blockMap_same_diff {κ : Type*} [DecidableEq κ] (cP : N → κ) (cM : M → κ) :
    (∀ j j', cM j = cM j' → iset (blockMap cP cM) j = iset (blockMap cP cM) j') ∧
      ∀ j j', cM j ≠ cM j' → Disjoint (iset (blockMap cP cM) j) (iset (blockMap cP cM) j') := by
  refine ⟨fun j j' h => ?_, fun j j' h => ?_⟩
  · ext i; simp [blockMap, h]
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [mem_iset, blockMap, decide_eq_true_eq] at hi hi'
    exact h (hi.symm.trans hi')

omit [Fintype M] [DecidableEq N] [DecidableEq M] in
/-- Under [a block mapping](hyp:cP,cM), [any two interference sets are equal or disjoint](goal).
This is weaker than `blockMap_same_diff`, which also says which case holds. -/
theorem blockMap_eqOrDisjoint {κ : Type*} [DecidableEq κ] (cP : N → κ) (cM : M → κ) :
    EqOrDisjoint (iset (blockMap cP cM)) := fun j j' =>
  (em (cM j = cM j')).imp ((blockMap_same_diff cP cM).1 j j')
    ((blockMap_same_diff cP cM).2 j j')

omit [Fintype M] [DecidableEq M] in
/-- **Partial interference characterized.** For [a mapping with nonempty interference
sets](hyp:hne), [the interference sets are pairwise equal or disjoint iff the mapping is a block
mapping](goal) for some clustering (clusters labelled by their interventional units). -/
theorem partial_iff (T : M → N → Bool) (hne : ∀ j, (iset T j).Nonempty) :
    EqOrDisjoint (iset T) ↔ ∃ (cP : N → Finset N) (cM : M → Finset N), T = blockMap cP cM := by
  classical
  constructor
  · intro hS
    refine ⟨fun i => if h : ∃ j, i ∈ iset T j then iset T (Classical.choose h) else ∅,
      fun j => iset T j, ?_⟩
    funext j i
    simp only [blockMap]
    by_cases hij : T j i = true
    · have hex : ∃ j, i ∈ iset T j := ⟨j, by simpa using hij⟩
      have hc := Classical.choose_spec hex
      have heq : iset T (Classical.choose hex) = iset T j := by
        rcases hS (Classical.choose hex) j with h | h
        · exact h
        · exact absurd (by simpa using hij : i ∈ iset T j)
            (Finset.disjoint_left.1 h hc)
      rw [hij]; symm; rw [decide_eq_true_iff]
      split_ifs
      exact heq
    · rw [Bool.not_eq_true] at hij
      rw [hij]
      symm
      rw [decide_eq_false_iff_not]
      split_ifs with hex
      · intro heq
        have hc := Classical.choose_spec hex
        rw [heq] at hc
        simp [hij] at hc
      · intro heq
        obtain ⟨x, hx⟩ := hne j
        rw [← heq] at hx
        simp at hx
  · rintro ⟨cP, cM, rfl⟩
    exact blockMap_eqOrDisjoint cP cM

/-! ### Figure 1 -/

/-- Figure 1(a), clusters with SUTVA. -/
def Ta : Fin 4 → Fin 3 → Bool :=
  ![![true, false, false], ![true, false, false], ![false, true, false], ![false, false, true]]

/-- Figure 1(b), partial interference. -/
def Tb : Fin 4 → Fin 3 → Bool :=
  ![![true, true, false], ![true, true, false], ![false, false, true], ![false, false, true]]

/-- Figure 1(c), general interference. -/
def Tc : Fin 4 → Fin 3 → Bool :=
  ![![true, true, false], ![true, true, false], ![false, true, false], ![false, true, true]]

/-- **Figure 1(a).** [Each outcome unit has exactly one interventional unit](goal), and [the
mapping is a block mapping](goal) with clusters `{p₁ | m₁, m₂}`, `{p₂ | m₃}`, `{p₃ | m₄}`. -/
theorem Ta_eq_blockMap : (∀ j, (iset Ta j).card = 1) ∧
    Ta = blockMap (![0, 1, 2] : Fin 3 → Fin 3) (![0, 0, 1, 2] : Fin 4 → Fin 3) := by
  refine ⟨by decide, ?_⟩
  funext j i; fin_cases j <;> fin_cases i <;> rfl

/-- **Figure 1(b).** [The partial-interference mapping is the block mapping](goal) with clusters
`{p₁, p₂ | m₁, m₂}` and `{p₃ | m₃, m₄}`. -/
theorem Tb_eq_blockMap :
    Tb = blockMap (![0, 0, 1] : Fin 3 → Fin 2) (![0, 0, 1, 1] : Fin 4 → Fin 2) := by
  funext j i; fin_cases j <;> fin_cases i <;> rfl

/-- **Figure 1(c).** [The general mapping is not partial interference](goal): `T₁ = (1,1,0)` and
`T₃ = (0,1,0)` overlap without being equal. Also, as the text says, [the upwind set of `m₁` is
`{p₁, p₂}` and the downwind set of `p₂` is all of `ℳ`](goal). -/
theorem not_eqOrDisjoint_Tc : ¬ EqOrDisjoint (iset Tc) ∧ iset Tc 0 = {0, 1} ∧ dset Tc 1 = univ := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  rcases h 0 2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **Figure 1(c) is not a block mapping** for any clustering. -/
theorem Tc_ne_blockMap : ¬ ∃ (cP : Fin 3 → Finset (Fin 3)) (cM : Fin 4 → Finset (Fin 3)),
    Tc = blockMap cP cM := by
  rw [← partial_iff Tc (by decide)]
  exact not_eqOrDisjoint_Tc.1

/-! ### `ℳ`-indexed and `𝒫`-indexed effects (§4.3) -/

variable {S : M → Finset N}

/-- The [direct effect of `p_i` on `m_j`](goal), set to zero when `p_i ∉ T_j` (where it is zero
under structured SUTVA, `indCE_update_not_mem`). -/
noncomputable def DEpair (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) (j : M) (i : N) : ℝ :=
  if h : i ∈ S j then DEij Y π j ⟨i, h⟩ else 0

/-- The [`𝒫`-indexed direct effect](goal) `DE_i(α) = |T^⊤_i|⁻¹ ∑_{j ∈ T^⊤_i} DE_{(i,j)}(α)` of
§4.3 (each downwind `m_j` keeps its own allocation `α` of `T_j`). -/
noncomputable def DEi (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) (i : N) : ℝ :=
  (∑ j ∈ dsetS S i, DEpair Y π j i) / ((dsetS S i).card : ℝ)

/-- The [population-average `𝒫`-indexed direct effect](goal) `D̄E_𝒫(α) = P⁻¹ ∑_i DE_i(α)`. -/
noncomputable def DEbarP (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) : ℝ :=
  (∑ i, DEi Y π i) / (Fintype.card N : ℝ)

omit [Fintype N] [Fintype M] [DecidableEq M] in
lemma card_mul_DEj (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) (j : M) :
    ((S j).card : ℝ) * DEj Y π j = ∑ i ∈ S j, DEpair Y π j i := by
  rw [DEj_eq, ← Finset.sum_coe_sort (S j) (DEpair Y π j)]
  have hs : ∑ i : ↥(S j), DEpair Y π j i = ∑ i : ↥(S j), DEij Y π j i :=
    Finset.sum_congr rfl fun i _ => by simp [DEpair, i.2]
  rw [hs]
  by_cases h : (S j).card = 0
  · rw [Finset.card_eq_zero] at h
    have : IsEmpty ↥(S j) := by rw [h]; infer_instance
    simp [h]
  · have h' : ((S j).card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

omit [DecidableEq M] in
/-- Double counting of the edges `t_{ji} = 1`. -/
lemma sum_sum_mem_comm (S : M → Finset N) (d : M → N → ℝ) :
    ∑ j, ∑ i ∈ S j, d j i = ∑ i, ∑ j ∈ dsetS S i, d j i := by
  calc ∑ j, ∑ i ∈ S j, d j i = ∑ j, ∑ i, (if i ∈ S j then d j i else 0) :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i, ∑ j, (if i ∈ S j then d j i else 0) := Finset.sum_comm
    _ = ∑ i, ∑ j ∈ dsetS S i, d j i :=
        Finset.sum_congr rfl fun i _ => by rw [dsetS, Finset.sum_filter]

omit [DecidableEq M] in
/-- **`ℳ`- and `𝒫`-indexed effects count the same edges.**
[`∑_j |T_j| DE_j(α) = ∑_i |T^⊤_i| DE_i(α)`](goal), for any outcomes and allocation. -/
theorem sum_card_DEj_eq (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) :
    ∑ j, ((S j).card : ℝ) * DEj Y π j = ∑ i, ((dsetS S i).card : ℝ) * DEi Y π i := by
  simp_rw [card_mul_DEj]
  rw [sum_sum_mem_comm S (DEpair Y π)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold DEi
  by_cases h : (dsetS S i).card = 0
  · rw [Finset.card_eq_zero] at h; simp [h]
  · have h' : ((dsetS S i).card : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

omit [DecidableEq M] in
/-- **Biregular mappings.** If [every interference set has `d > 0` units and every downwind set
`d' > 0` units](hyp:hd,hd',hd0,hd0'), [the population `ℳ`- and `𝒫`-indexed direct effects
coincide](goal): `D̄E_ℳ(α) = D̄E_𝒫(α)`. -/
theorem DEbarM_eq_DEbarP (Y : (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) {d d' : ℕ}
    (hd : ∀ j, (S j).card = d) (hd' : ∀ i, (dsetS S i).card = d') (hd0 : d ≠ 0) (hd0' : d' ≠ 0) :
    DEbarM Y π = DEbarP Y π := by
  have hcount : (Fintype.card M : ℝ) * d = (Fintype.card N : ℝ) * d' := by
    have := sum_sum_mem_comm S (fun _ _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hd, hd', Finset.card_univ] at this
    exact this
  have key := sum_card_DEj_eq Y π
  simp only [hd, hd'] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  unfold DEbarM DEbarP
  have hd0r : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hd0r' : (d' : ℝ) ≠ 0 := by exact_mod_cast hd0'
  by_cases hM : (Fintype.card M : ℝ) = 0
  · have hN : (Fintype.card N : ℝ) = 0 := by
      rw [hM, zero_mul] at hcount
      exact (mul_eq_zero.1 hcount.symm).resolve_right hd0r'
    simp [hM, hN]
  · have hN : (Fintype.card N : ℝ) ≠ 0 := by
      intro hN; rw [hN, zero_mul] at hcount
      exact hM ((mul_eq_zero.1 hcount).resolve_right hd0r)
    rw [div_eq_div_iff hM hN]
    have : (∑ j, DEj Y π j) * (Fintype.card N : ℝ) * d'
        = (∑ i, DEi Y π i) * (Fintype.card M : ℝ) * d' := by
      calc (∑ j, DEj Y π j) * (Fintype.card N : ℝ) * d'
          = (d * ∑ j, DEj Y π j) * ((Fintype.card N : ℝ) * d') / d := by field_simp
        _ = (d' * ∑ i, DEi Y π i) * ((Fintype.card M : ℝ) * d) / d := by rw [key, hcount]
        _ = (∑ i, DEi Y π i) * (Fintype.card M : ℝ) * d' := by field_simp
    exact mul_right_cancel₀ hd0r' this

end ZP
end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib.ZP

@[deprecated (since := "2026-12-13")] alias fig_1a := Ta_eq_blockMap
@[deprecated (since := "2026-12-13")] alias fig_1b := Tb_eq_blockMap
@[deprecated (since := "2026-12-13")] alias fig_1c := not_eqOrDisjoint_Tc
@[deprecated (since := "2026-12-13")] alias fig_1c_not_block := Tc_ne_blockMap

end ExperimentLib.ZP
