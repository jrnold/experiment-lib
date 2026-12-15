/-
The setting and estimands of Zigler & Papadogeorgou, "Bipartite causal inference with
interference" (arXiv:1807.08660v1; Statistical Science 2021), §3–§4.

Interventional units `N` (power plants, `𝒫`) receive binary treatments `z : N → Bool`; outcome
units `M` (zip codes, `ℳ`) carry outcomes. The interference mapping is the `M × N` Boolean matrix
`T`; the interference set of `m_j` is `T_j = iset T j` and the set of outcome units downwind of
`p_i` is `T^⊤_i = dset T i`. Structured SUTVA (§3.2) is the B-SUTVA of the follow-up paper
(Papadogeorgou, Song, Imbens & Mealli 2025, namespace `PSIM`), so this file reuses its local
assignments `PSIM.Loc S j = ↥(S j) → Bool` and works with any `S : M → Finset N`
(`S = iset T` for a matrix).

The estimands of §4 average potential outcomes over a researcher-specified allocation of the
other units of `T_j`: for `p_i ∈ T_j`, the assignment of `T_j \ {p_i}` is `s : Oth S j i → Bool`,
`ins i a s` is the local assignment with `A_i = a` and `A_{(-i)} = s`, and an allocation strategy
`π j i a s` is `π(s | A_i = a; α)` (an `Alloc S`). Then `Yi` is eq. (2), `DEij`/`IEij` are
eqs. (3)–(4), `YM`/`DEj`/`IEj` are eqs. (5)–(7) and `DEstar`/`IEstar` are eqs. (8)–(9) for a
key-associated unit `key j ∈ T_j`.
-/
module

public import ExperimentLib.Core.Model.InterventionSets
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

open scoped BigOperators
open Finset

namespace ExperimentLib
namespace ZP

open PSIM (Loc res BSUTVA ext bsutva_factor)

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

/-! ### Interference mappings (§3.2) -/

/-- The [interference set](goal) `T_j` of [outcome unit `j`](hyp:j): the interventional units
`p_i` with `t_{ji} = 1` in [the interference mapping](hyp:T). -/
def iset (T : M → N → Bool) (j : M) : Finset N := univ.filter (fun i => T j i = true)

/-- The [downwind set](goal) `T^⊤_i` of [interventional unit `i`](hyp:i): the outcome units whose
interference set contains it. -/
def dset (T : M → N → Bool) (i : N) : Finset M := univ.filter (fun j => T j i = true)

omit [Fintype M] [DecidableEq N] [DecidableEq M] in
@[simp] lemma mem_iset (T : M → N → Bool) (j : M) (i : N) : i ∈ iset T j ↔ T j i = true := by
  simp [iset]

omit [Fintype N] [DecidableEq N] [DecidableEq M] in
@[simp] lemma mem_dset (T : M → N → Bool) (i : N) (j : M) : j ∈ dset T i ↔ T j i = true := by
  simp [dset]

/-- The outcome units whose [interference set](hyp:S) contains [`i`](hyp:i) (the
[downwind set](goal) for a set-valued mapping). -/
def dsetS (S : M → Finset N) (i : N) : Finset M := univ.filter (fun j => i ∈ S j)

/-- **Structured SUTVA (ii)** (§3.2) for [potential outcomes on full allocations](hyp:Yf) and
[an interference mapping](hyp:S): [two allocations that agree on `T_j` give `m_j` the same
outcome](goal). This is B-SUTVA of the 2025 follow-up (`PSIM.BSUTVA`). Part (i), "equal
allocations give equal outcomes", holds because `Yf j` is a function. -/
abbrev StructuredSUTVA (S : M → Finset N) (Yf : M → (N → Bool) → ℝ) : Prop := BSUTVA S Yf

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- **Structured SUTVA, "or equivalently" form** (§3.2): [structured SUTVA holds](goal) iff
[each potential outcome is a function of the subvector `A_{T_j = 1}`](goal):
`Y_j(A_{T_j=1}, A_{T_j≠1}) = Y_j(A_{T_j=1})`. -/
theorem structuredSUTVA_iff (S : M → Finset N) (Yf : M → (N → Bool) → ℝ) :
    StructuredSUTVA S Yf ↔ ∃ Y : (j : M) → Loc S j → ℝ, ∀ j z, Yf j z = Y j (res S j z) := by
  constructor
  · intro h
    exact ⟨fun j v => Yf j (ext S j v), fun j z => bsutva_factor S Yf h j z⟩
  · rintro ⟨Y, hY⟩ j z z' hzz
    rw [hY, hY]
    congr 1
    funext x
    exact hzz x.1 x.2

/-- The [primitive individual-level effect](goal) of eq. (1): `Y_j(a) − Y_j(a')` for
[two allocations](hyp:z,z') of all interventional units. -/
def indCE (Yf : M → (N → Bool) → ℝ) (j : M) (z z' : N → Bool) : ℝ := Yf j z - Yf j z'

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- Under [structured SUTVA](hyp:h), [an interventional unit outside `T_j`](hyp:hi) [has no
effect on `m_j`](goal): changing `A_i` alone leaves `Y_j` unchanged, so the "individual effect
for every `(p_i, m_j)` pair" of §4 is zero off the interference set. -/
theorem indCE_update_not_mem (S : M → Finset N) (Yf : M → (N → Bool) → ℝ)
    (h : StructuredSUTVA S Yf) (j : M) (i : N) (hi : i ∉ S j) (z : N → Bool) (b b' : Bool) :
    indCE Yf j (Function.update z i b) (Function.update z i b') = 0 := by
  unfold indCE
  rw [sub_eq_zero]
  refine h j _ _ fun n hn => ?_
  have : n ≠ i := fun h' => hi (h' ▸ hn)
  simp [Function.update_of_ne this]

/-! ### Splitting off one interventional unit -/

/-- The [other units](goal) `p_{k ≠ i} ∈ T_j` of [the interference set](hyp:S) of
[`m_j`](hyp:j), for [`p_i ∈ T_j`](hyp:i). -/
abbrev Oth (S : M → Finset N) (j : M) (i : ↥(S j)) : Type _ := {k : ↥(S j) // k ≠ i}

variable {S : M → Finset N} {j : M}

/-- The [local assignment](goal) `(A_i = a, A_{(-i)} = s)` on `T_j`, from [the treatment
`a`](hyp:a) of [`p_i`](hyp:i) and [the assignment `s`](hyp:s) of the other units. -/
def ins (i : ↥(S j)) (a : Bool) (s : Oth S j i → Bool) : Loc S j :=
  (Equiv.piSplitAt i (fun _ => Bool)).symm (a, s)

/-- The [subvector `A_{(-i)}`](goal) of [a local assignment](hyp:v) with [`p_i`](hyp:i)
removed. -/
def drop (i : ↥(S j)) (v : Loc S j) : Oth S j i → Bool := fun k => v k.1

omit [Fintype N] [Fintype M] [DecidableEq M] in
@[simp] lemma ins_self (i : ↥(S j)) (a : Bool) (s : Oth S j i → Bool) : ins i a s i = a := by
  simp [ins, Equiv.piSplitAt]

omit [Fintype N] [Fintype M] [DecidableEq M] in
lemma ins_ne (i : ↥(S j)) (a : Bool) (s : Oth S j i → Bool) (x : ↥(S j)) (hx : x ≠ i) :
    ins i a s x = s ⟨x, hx⟩ := by
  simp [ins, Equiv.piSplitAt, hx]

omit [Fintype N] [Fintype M] [DecidableEq M] in
@[simp] lemma drop_ins (i : ↥(S j)) (a : Bool) (s : Oth S j i → Bool) : drop i (ins i a s) = s := by
  funext k
  exact ins_ne i a s k.1 k.2

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- [Summing over local assignments with `A_i = a`](goal) is summing over the assignments `s`
of the other units: `∑_{v : v_i = a} F(v) = ∑_s F(a, s)`. -/
theorem sum_ins (i : ↥(S j)) (a : Bool) (F : Loc S j → ℝ) :
    ∑ v : Loc S j, (if v i = a then F v else 0) = ∑ s : Oth S j i → Bool, F (ins i a s) := by
  rw [← (Equiv.piSplitAt i (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type]
  have h : ∀ (b : Bool) (s : Oth S j i → Bool),
      (Equiv.piSplitAt i (fun _ => Bool)).symm (b, s) = ins i b s := fun _ _ => rfl
  simp only [h, ins_self]
  cases a <;> simp

/-! ### Allocation strategies and individual average potential outcomes (§4.1) -/

/-- An [allocation strategy](goal) `π(s | A_i = a; α)`: for each outcome unit `j`, each
`p_i ∈ T_j` and each `a`, weights on the assignments `s` of `p_{k ≠ i} ∈ T_j`
(the researcher-specified counterfactual allocation of eq. (2)). -/
abbrev Alloc (S : M → Finset N) : Type _ :=
  (j : M) → (i : ↥(S j)) → Bool → (Oth S j i → Bool) → ℝ

/-- [The allocation is a probability](goal): [each conditional law](hyp:π) sums to one. -/
def IsProb (π : Alloc S) : Prop := ∀ j i a, ∑ s, π j i a s = 1

/-- **Eq. (2).** The [individual average potential outcome](goal)
`Ȳ_j(A_i = a, α) = ∑_s Y_j(A_i = a, A_{(-i)} = s) π(s | A_i = a; α)` for
[outcomes `Y`](hyp:Y) on local assignments and [an allocation strategy](hyp:π). -/
noncomputable def Yi (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (j : M) (i : ↥(S j))
    (a : Bool) : ℝ :=
  ∑ s, Y j (ins i a s) * π j i a s

/-- **Eq. (3).** The [individual-level direct effect](goal)
`DE_{(i,j)}(α) = Ȳ_j(A_i = 1; α) − Ȳ_j(A_i = 0; α)`. -/
noncomputable def DEij (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (j : M) (i : ↥(S j)) : ℝ :=
  Yi Y π j i true - Yi Y π j i false

/-- **Eq. (4).** The [individual-level indirect effect](goal)
`IE^a_{(i,j)}(α, α') = Ȳ_j(A_i = a; α) − Ȳ_j(A_i = a; α')` for [two allocation
strategies](hyp:π,π'). -/
noncomputable def IEij (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (j : M) (i : ↥(S j))
    (a : Bool) : ℝ :=
  Yi Y π j i a - Yi Y π' j i a

/-! ### `ℳ`-indexed effects (§4.2) -/

/-- **Eq. (5).** The [`ℳ`-indexed average potential outcome](goal)
`Ȳ_j(a, α) = |T_j|⁻¹ ∑_{i ∈ T_j} Ȳ_j(A_i = a, α)`. -/
noncomputable def YM (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (j : M) (a : Bool) : ℝ :=
  (∑ i : ↥(S j), Yi Y π j i a) / ((S j).card : ℝ)

/-- The [`ℳ`-indexed direct effect](goal) `DE_j(α) = Ȳ_j(1, α) − Ȳ_j(0, α)` (first form of
eq. (6)). -/
noncomputable def DEj (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (j : M) : ℝ :=
  YM Y π j true - YM Y π j false

/-- The [`ℳ`-indexed indirect effect](goal) `IE^a_j(α, α') = Ȳ_j(a, α) − Ȳ_j(a, α')` (first form
of eq. (7)). -/
noncomputable def IEj (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (j : M) (a : Bool) : ℝ :=
  YM Y π j a - YM Y π' j a

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- **Eq. (6).** [`DE_j(α) = |T_j|⁻¹ ∑_{i ∈ T_j} DE_{(i,j)}(α)`](goal). -/
theorem DEj_eq (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (j : M) :
    DEj Y π j = (∑ i : ↥(S j), DEij Y π j i) / ((S j).card : ℝ) := by
  unfold DEj YM DEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- **Eq. (7).** [`IE^a_j(α, α') = |T_j|⁻¹ ∑_{i ∈ T_j} IE^a_{(i,j)}(α, α')`](goal). -/
theorem IEj_eq (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (j : M) (a : Bool) :
    IEj Y π π' j a = (∑ i : ↥(S j), IEij Y π π' j i a) / ((S j).card : ℝ) := by
  unfold IEj YM IEij
  rw [← sub_div, ← Finset.sum_sub_distrib]

/-- The [population-average `ℳ`-indexed direct effect](goal) `D̄E_ℳ(α) = M⁻¹ ∑_j DE_j(α)`. -/
noncomputable def DEbarM (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) : ℝ :=
  (∑ j, DEj Y π j) / (Fintype.card M : ℝ)

/-- The [population-average `ℳ`-indexed indirect effect](goal) `ĪE^a_ℳ(α, α') =
M⁻¹ ∑_j IE^a_j(α, α')` (the paper writes `IE_j(α)`, dropping `a` and `α'`). -/
noncomputable def IEbarM (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (a : Bool) : ℝ :=
  (∑ j, IEj Y π π' j a) / (Fintype.card M : ℝ)

/-! ### Key-associated effects (§4.4) -/

/-- **Eq. (8).** The [population key-associated direct effect](goal)
`D̄E^*(α) = M⁻¹ ∑_j DE_{(i*, j)}(α)` for [a key-associated unit `key j ∈ T_j`](hyp:key) of each
outcome unit. -/
noncomputable def DEstar (key : (j : M) → ↥(S j)) (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) :
    ℝ :=
  (∑ j, DEij Y π j (key j)) / (Fintype.card M : ℝ)

/-- **Eq. (9).** The [population key-associated indirect effect](goal)
`ĪE^{*a}(α, α') = M⁻¹ ∑_j IE^a_{(i*, j)}(α, α')`. -/
noncomputable def IEstar (key : (j : M) → ↥(S j)) (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S)
    (a : Bool) : ℝ :=
  (∑ j, IEij Y π π' j (key j) a) / (Fintype.card M : ℝ)

/-! ### Reduction to one interventional unit per outcome unit -/

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- **Figure 1(a) and `T = diag`: reduction to the usual two potential outcomes.** If
[`p_i` is the only unit in `T_j`](hyp:hS) and [the allocation is a probability](hyp:hπ),
[`Ȳ_j(A_i = a, α) = Y_j(a)`](goal), whatever the allocation. -/
theorem Yi_single (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (hπ : IsProb π) (j : M)
    (i : ↥(S j)) (hS : ∀ k : ↥(S j), k = i) (a : Bool) :
    Yi Y π j i a = Y j (fun _ => a) := by
  unfold Yi
  have hins : ∀ s, ins i a s = fun _ => a := fun s => by
    funext x; rw [hS x, ins_self]
  simp only [hins]
  rw [← Finset.mul_sum, hπ j i a, mul_one]

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- With [one interventional unit in `T_j`](hyp:hS), [`DE_{(i,j)}(α) = Y_j(1) − Y_j(0)`](goal),
the no-interference individual effect. -/
theorem DEij_single (Y : (j : M) → Loc S j → ℝ) (π : Alloc S) (hπ : IsProb π) (j : M)
    (i : ↥(S j)) (hS : ∀ k : ↥(S j), k = i) :
    DEij Y π j i = Y j (fun _ => true) - Y j (fun _ => false) := by
  unfold DEij; rw [Yi_single Y π hπ j i hS, Yi_single Y π hπ j i hS]

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- With [one interventional unit in `T_j`](hyp:hS), [every indirect effect is zero](goal). -/
theorem IEij_single (Y : (j : M) → Loc S j → ℝ) (π π' : Alloc S) (hπ : IsProb π)
    (hπ' : IsProb π') (j : M) (i : ↥(S j)) (hS : ∀ k : ↥(S j), k = i) (a : Bool) :
    IEij Y π π' j i a = 0 := by
  unfold IEij; rw [Yi_single Y π hπ j i hS, Yi_single Y π' hπ' j i hS, sub_self]

end ZP
end ExperimentLib
