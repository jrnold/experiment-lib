/-
Neighborhood interference and its structural assumptions (paper-independent; used by M20).

Definitions follow Sussman & Airoldi (arXiv:1702.03578, §3), stated directly on potential
outcomes `μ i z` indexed by the full unit-level assignment `z : U → Bool`.

* `InNbhd`: a possibly directed interference network given by in-neighborhoods. `j ∈ N i` is
  the paper's `g_ji = 1` ("unit `j` is a neighbor of unit `i`"). No self-loops.
  `Graph.toInNbhd` views an undirected `Graph` as one.
* `InNbhd.tdeg`: the treated degree `dᵢᶻ = |{j ∈ Nᵢ : zⱼ = 1}|`. `InNbhd.ShareNbr`: the
  relation `h_ii' = 1{(gᵀg)_ii' > 0}` of Proposition 4.1 (two units share a neighbor).
* `NIA` (Definition 3.1), `AddMain` (3.3), `AddInterf` (3.4), `SymRecv` (3.5, the permutation
  form), `SymSent` (3.6), `SUTVA`, and `DependsOnTDeg` (the "only through `dᵢᶻ`" form of 3.5).
  The paper states 3.3–3.6 for the neighborhood function `Ỹᵢ(zᵢ, z_{Nᵢ})`, which is defined under
  NIA. Here they are stated for `μ` itself, evaluating `Ỹᵢ(b, 0)` at `unitAlloc i b` and
  `Ỹᵢ(0, z_{Nᵢ})` at `update z i false`; under NIA the two readings agree.
* `dirEffect`: the average direct effect `β̄ = (1/n) ∑ᵢ (Yᵢ(eᵢ) − Yᵢ(0))` (§4.2).
* Each assumption is a linear condition on `μ`, so each is packaged as a `Submodule`
  (`niaSub`, `addMainSub`, …) and the paper's models are their infima.
-/
module

public import ExperimentLib.Core.Model.LinearUnbiased
public import ExperimentLib.Core.Graph
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

/-- A [possibly directed interference network](goal) given by in-neighborhoods: `j ∈ N i`
means unit `j`'s treatment may affect unit `i`. No unit is its own neighbor. -/
structure InNbhd (U : Type*) [DecidableEq U] where
  /-- The in-neighbors of each unit (the paper's `𝒩ᵢ = {j : g_ji = 1}`). -/
  N : U → Finset U
  /-- No self-loops (`g_ii = 0`). -/
  irrefl : ∀ i, i ∉ N i

variable {U : Type*} [DecidableEq U]

namespace InNbhd

variable (g : InNbhd U)

/-- The [treated degree](goal) `dᵢᶻ` of [a unit](hyp:i) under [an assignment](hyp:z): its number
of treated in-neighbors. -/
def tdeg (z : U → Bool) (i : U) : ℕ := ((g.N i).filter (fun j => z j = true)).card

/-- [Two units share an in-neighbor](goal): the paper's `h_ii' = 1{(gᵀg)_ii' > 0}`
(Proposition 4.1). -/
def ShareNbr (i i' : U) : Prop := ∃ k, k ∈ g.N i ∧ k ∈ g.N i'

/-- The [empty network](goal): no interference. -/
def empty : InNbhd U := ⟨fun _ => ∅, fun _ => Finset.notMem_empty _⟩

lemma tdeg_congr {z z' : U → Bool} {i : U} (h : ∀ j ∈ g.N i, z j = z' j) :
    g.tdeg z i = g.tdeg z' i := by
  unfold tdeg
  congr 1
  exact Finset.filter_congr fun j hj => by rw [h j hj]

lemma tdeg_update_self (z : U → Bool) (i : U) (b : Bool) :
    g.tdeg (Function.update z i b) i = g.tdeg z i :=
  g.tdeg_congr fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact g.irrefl _ hj)]

lemma tdeg_le_card (z : U → Bool) (i : U) : g.tdeg z i ≤ (g.N i).card :=
  Finset.card_filter_le _ _

lemma tdeg_lt_card [Fintype U] (z : U → Bool) (i : U) : g.tdeg z i < Fintype.card U := by
  refine lt_of_le_of_lt (g.tdeg_le_card z i) (Finset.card_lt_univ_of_notMem (x := i) ?_)
  exact g.irrefl i

lemma tdeg_const_false (i : U) : g.tdeg (fun _ => false) i = 0 := by
  simp [tdeg]

/-- Treating one more (untreated) in-neighbor raises the treated degree by one. -/
lemma tdeg_update_true {z : U → Bool} {i j : U} (hj : j ∈ g.N i) (hz : z j = false) :
    g.tdeg (Function.update z j true) i = g.tdeg z i + 1 := by
  unfold tdeg
  have : (g.N i).filter (fun k => Function.update z j true k = true)
      = insert j ((g.N i).filter (fun k => z k = true)) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [hj]
    · simp [hk]
  rw [this, Finset.card_insert_of_notMem (by simp [hz])]

/-- The indicator sum over the in-neighbors is the treated degree. -/
lemma sum_treatInd_eq_tdeg (z : U → Bool) (i : U) :
    ∑ j ∈ g.N i, treatInd j z = (g.tdeg z i : ℝ) := by
  unfold treatInd tdeg
  rw [Finset.sum_boole]

/-- A permutation that fixes the in-neighborhood setwise preserves the treated degree. -/
lemma tdeg_comp_perm (z : U → Bool) (i : U) (π : Equiv.Perm U)
    (hπ : ∀ j, π j ∈ g.N i ↔ j ∈ g.N i) : g.tdeg (z ∘ π) i = g.tdeg z i := by
  unfold tdeg
  refine Finset.card_bij (fun j _ => π j) (fun j hj => ?_) (fun _ _ _ _ h => π.injective h)
    (fun k hk => ⟨π.symm k, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Function.comp_apply] at hj ⊢
    exact ⟨(hπ j).2 hj.1, hj.2⟩
  · simp only [Finset.mem_filter, Function.comp_apply, Equiv.apply_symm_apply] at hk ⊢
    refine ⟨(hπ _).1 ?_, hk.2⟩
    simpa using hk.1

end InNbhd

/-- An [undirected `Graph` as an interference network](goal). -/
def Graph.toInNbhd (G : Graph U) : InNbhd U := ⟨G.N, G.irrefl⟩

/-- The [assignment treating at most one unit](goal): [unit `i`](hyp:i) gets [`b`](hyp:b),
everyone else control. `unitAlloc i true` is the paper's `eᵢ`; `unitAlloc i false` is `0`. -/
def unitAlloc (i : U) (b : Bool) : U → Bool := fun j => if j = i then b else false

@[simp] lemma unitAlloc_false (i : U) : unitAlloc i false = fun _ => false := by
  funext j; simp [unitAlloc]

@[simp] lemma unitAlloc_self (i : U) (b : Bool) : unitAlloc i b i = b := by simp [unitAlloc]

lemma InNbhd.tdeg_unitAlloc_self (g : InNbhd U) (i : U) (b : Bool) :
    g.tdeg (unitAlloc i b) i = 0 := by
  rw [← g.tdeg_const_false i]
  exact g.tdeg_congr fun j hj => by
    simp [unitAlloc, show j ≠ i from fun h => g.irrefl i (h ▸ hj)]

/-- For [potential outcomes](hyp:μ), the [average direct treatment effect](goal)
`β̄ = (1/n) ∑ᵢ (Yᵢ(eᵢ) − Yᵢ(0))` (S&A §4.2). -/
noncomputable def dirEffect [Fintype U] (μ : U → (U → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, (μ i (unitAlloc i true) - μ i (fun _ => false))

/-- `dirEffect` as a linear functional. -/
noncomputable def dirEffectL [Fintype U] : (U → (U → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun := dirEffect
  map_add' μ ν := by
    simp only [dirEffect, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' c μ := by
    simp only [dirEffect, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

@[simp] lemma dirEffectL_apply [Fintype U] (μ : U → (U → Bool) → ℝ) :
    dirEffectL μ = dirEffect μ := rfl

/-! ### The assumptions (S&A §3) -/

section Assumptions

variable (g : InNbhd U) (μ : U → (U → Bool) → ℝ)

/-- **Neighborhood interference (NIA, Definition 3.1).** [Unit `i`'s outcome depends only on
its own treatment and its in-neighbors' treatments](goal). -/
def NIA : Prop :=
  ∀ i z z', z i = z' i → (∀ j ∈ g.N i, z j = z' j) → μ i z = μ i z'

/-- **No interference (SUTVA).** [Each unit's outcome depends only on its own
treatment](goal). -/
def SUTVA : Prop := ∀ (i : U) z z', z i = z' i → μ i z = μ i z'

/-- **Additivity of main effects (Definition 3.3).** [`Ỹᵢ(zᵢ, z_N) = Ỹᵢ(0,0) + (Ỹᵢ(zᵢ,0) −
Ỹᵢ(0,0)) + (Ỹᵢ(0,z_N) − Ỹᵢ(0,0))`](goal): no interaction between own and neighbors'
treatments. -/
def AddMain : Prop :=
  ∀ (i : U) z, μ i z = μ i (unitAlloc i (z i)) + μ i (Function.update z i false)
    - μ i (fun _ => false)

/-- **Additivity of interference effects (Definition 3.4).** [`Ỹᵢ(zᵢ, z_N) = Ỹᵢ(zᵢ, 0) +
∑_{j ∈ Nᵢ} (Ỹᵢ(zᵢ, zⱼ eⱼ) − Ỹᵢ(zᵢ, 0))`](goal). -/
def AddInterf : Prop :=
  ∀ i z, μ i z = μ i (unitAlloc i (z i))
    + ∑ j ∈ g.N i, (μ i (Function.update (unitAlloc i (z i)) j (z j)) - μ i (unitAlloc i (z i)))

/-- **Symmetrically received interference (Definition 3.5).** [Permuting the treatments of a
unit's in-neighbors does not change its outcome](goal): for every permutation `π` of the units
that fixes `i` and maps `Nᵢ` onto itself, `μᵢ(z ∘ π) = μᵢ(z)`. -/
def SymRecv : Prop :=
  ∀ i z (π : Equiv.Perm U), π i = i → (∀ j, π j ∈ g.N i ↔ j ∈ g.N i) → μ i (z ∘ π) = μ i z

/-- [Unit `i`'s outcome depends on the assignment only through its own treatment and its
treated degree](goal) (the paper's restatement of Definition 3.5). -/
def DependsOnTDeg : Prop :=
  ∀ i z z', z i = z' i → g.tdeg z i = g.tdeg z' i → μ i z = μ i z'

/-- **Symmetrically sent interference (Definition 3.6).** [Treating an untreated unit `j` changes
the outcomes of all its out-neighbors by the same amount](goal). -/
def SymSent : Prop :=
  ∀ i i' j z, j ∈ g.N i → j ∈ g.N i' → z j = false →
    μ i (Function.update z j true) - μ i z = μ i' (Function.update z j true) - μ i' z

/-- **SANIA** (§4.1.2): NIA with symmetrically received interference and additive main
effects. -/
def SANIA : Prop := NIA g μ ∧ AddMain μ ∧ SymRecv g μ

/-- **ANAIA** (Appendix A): NIA with additive main and interference effects. -/
def ANAIA : Prop := NIA g μ ∧ AddMain μ ∧ AddInterf g μ

/-- **SANASIA** (§4.1.3): all four structural assumptions. -/
def SANASIA : Prop := NIA g μ ∧ AddMain μ ∧ SymRecv g μ ∧ AddInterf g μ ∧ SymSent g μ

end Assumptions

/-! ### Each model is a linear subspace -/

section Submodules

variable (g : InNbhd U)

/-- The [NIA outcome functions as a subspace](goal). -/
def niaSub : Submodule ℝ (U → (U → Bool) → ℝ) where
  carrier := {μ | NIA g μ}
  add_mem' {μ ν} hμ hν i z z' h1 h2 := by
    simp only [Pi.add_apply]; rw [hμ i z z' h1 h2, hν i z z' h1 h2]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c μ hμ i z z' h1 h2 := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hμ i z z' h1 h2]

/-- The [additive-main-effects outcome functions as a subspace](goal). -/
def addMainSub : Submodule ℝ (U → (U → Bool) → ℝ) where
  carrier := {μ | AddMain μ}
  add_mem' {μ ν} hμ hν i z := by
    simp only [Pi.add_apply]; linear_combination hμ i z + hν i z
  zero_mem' _ _ := by simp
  smul_mem' c μ hμ i z := by
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hμ i z

/-- The [symmetrically-received-interference outcome functions as a subspace](goal). -/
def symRecvSub : Submodule ℝ (U → (U → Bool) → ℝ) where
  carrier := {μ | SymRecv g μ}
  add_mem' {μ ν} hμ hν i z π h1 h2 := by
    simp only [Pi.add_apply]; rw [hμ i z π h1 h2, hν i z π h1 h2]
  zero_mem' _ _ _ _ _ := rfl
  smul_mem' c μ hμ i z π h1 h2 := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [hμ i z π h1 h2]

/-- The [additive-interference outcome functions as a subspace](goal). -/
def addInterfSub : Submodule ℝ (U → (U → Bool) → ℝ) where
  carrier := {μ | AddInterf g μ}
  add_mem' {μ ν} hμ hν i z := by
    simp only [Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
    linear_combination hμ i z + hν i z
  zero_mem' _ _ := by simp
  smul_mem' c μ hμ i z := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
    linear_combination c * hμ i z

/-- The [symmetrically-sent-interference outcome functions as a subspace](goal). -/
def symSentSub : Submodule ℝ (U → (U → Bool) → ℝ) where
  carrier := {μ | SymSent g μ}
  add_mem' {μ ν} hμ hν i i' j z h1 h2 h3 := by
    simp only [Pi.add_apply]
    linear_combination hμ i i' j z h1 h2 h3 + hν i i' j z h1 h2 h3
  zero_mem' _ _ _ _ _ _ _ := by simp
  smul_mem' c μ hμ i i' j z h1 h2 h3 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * hμ i i' j z h1 h2 h3

/-- The [SANIA model as a subspace](goal). -/
def saniaSub : Submodule ℝ (U → (U → Bool) → ℝ) := niaSub g ⊓ addMainSub ⊓ symRecvSub g

/-- The [ANAIA model as a subspace](goal). -/
def anaiaSub : Submodule ℝ (U → (U → Bool) → ℝ) := niaSub g ⊓ addMainSub ⊓ addInterfSub g

/-- The [SANASIA model as a subspace](goal). -/
def sanasiaSub : Submodule ℝ (U → (U → Bool) → ℝ) :=
  niaSub g ⊓ addMainSub ⊓ symRecvSub g ⊓ addInterfSub g ⊓ symSentSub g

lemma mem_saniaSub (μ : U → (U → Bool) → ℝ) : μ ∈ saniaSub g ↔ SANIA g μ := by
  simp only [saniaSub, Submodule.mem_inf, SANIA, and_assoc]; rfl

lemma mem_anaiaSub (μ : U → (U → Bool) → ℝ) : μ ∈ anaiaSub g ↔ ANAIA g μ := by
  simp only [anaiaSub, Submodule.mem_inf, ANAIA, and_assoc]; rfl

lemma mem_sanasiaSub (μ : U → (U → Bool) → ℝ) : μ ∈ sanasiaSub g ↔ SANASIA g μ := by
  simp only [sanasiaSub, Submodule.mem_inf, SANASIA, and_assoc]; rfl

end Submodules

end ExperimentLib
