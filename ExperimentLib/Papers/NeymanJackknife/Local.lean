/-
Park & Wager (arXiv:2604.24017v2), §5.2–5.3: Hoeffding components of local statistics under a
product design. Shared by `BiasVariance.lean` and `Covariates.lean`.

* `DependsOn N f`: `f(W)` is a function of `W_N` (`DepOutside Nᶜ f`).
* `intOut_of_dependsOn`: integrating out coordinates outside `N` leaves `f` unchanged.
* `hoeffding_eq_zero_of_not_subset`: the Hoeffding component `f_B` of such an `f` vanishes
  unless `B ⊆ N`.
* `hoeffding_sum`: Hoeffding components are linear.
* `Var_sum_eq`: `Var(∑ₖ cₖ fₖ) = ∑_{B ≠ ∅} E(∑ₖ cₖ (fₖ)_B)²`.
* The §5.2 setting: outcome units `U` with exposure sets `N i ⊆ ι`, a partition of `ι` given by
  `pt : ι → κ` (`part pt k = V_k`), halos `halo N A = H_A`, the counts `nu` (`ν_i`), `hStar`
  (`h_⋆`), `NStar` (`N_⋆`), `nuStar` (`ν_⋆`), `dStar` (`d_⋆`), the mean `tauHat ψ = n⁻¹ ∑ ψ_i`,
  the drop-and-recompute proxy `dropProxy` (Definition 2) and `vHatParts` (eq. (two_stage_NJ),
  `V̂ = ∑ₖ (τ̂ − f^{(−V_k)})²`). `dropProxy_computable`: the proxy is computable.
-/
module

public import ExperimentLib.Papers.NeymanJackknife.Independent
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace NeymanJackknife

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- [`f(W)` is a function of the coordinates in `N`](goal), for [a set of coordinates](hyp:N)
and [a statistic](hyp:f). -/
def DependsOn (N : Finset ι) (f : (∀ i, α i) → ℝ) : Prop := DepOutside Nᶜ f

omit [∀ i, Fintype (α i)] in
lemma dependsOn_iff (N : Finset ι) (f : (∀ i, α i) → ℝ) :
    DependsOn N f ↔ ∀ w w', (∀ i ∈ N, w i = w' i) → f w = f w' := by
  unfold DependsOn DepOutside
  simp only [Finset.mem_compl, not_not]

omit [∀ i, Fintype (α i)] in
/-- [`DependsOn N f`](hyp:N) is [the library's `ReadsOnly N f`](goal). -/
lemma dependsOn_iff_readsOnly (N : Finset ι) (f : (∀ i, α i) → ℝ) :
    DependsOn N f ↔ Statistics.DesignBased.ReadsOnly N f :=
  dependsOn_iff N f

omit [∀ i, Fintype (α i)] in
lemma DependsOn.mono {N N' : Finset ι} {f : (∀ i, α i) → ℝ} (h : DependsOn N f) (hN : N ⊆ N') :
    DependsOn N' f := by
  rw [dependsOn_iff] at h ⊢
  exact fun w w' hw => h w w' fun i hi => hw i (hN hi)

variable (D : ∀ i, FiniteDesign (α i))

/-- If [`f` depends only on `W_N`](hyp:hf) and [`A` misses `N`](hyp:hA), then [`E[f | W_{−A}] =
f`](goal). -/
lemma intOut_of_dependsOn {N A : Finset ι} {f : (∀ i, α i) → ℝ} (hf : DependsOn N f)
    (hA : Disjoint A N) : intOut D A f = f := by
  refine intOut_of_depOutside D A f fun w w' hw => ?_
  rw [dependsOn_iff] at hf
  exact hf w w' fun i hi => hw i (Finset.disjoint_right.mp hA hi)

/-- Integrating out [a coordinate `f` ignores](hyp:hj) commutes with the Hoeffding component:
[`E[f_B | W_{−j}] = f_B`](goal). -/
lemma intOut_hoeffding_of_dependsOn {N : Finset ι} {f : (∀ i, α i) → ℝ} (hf : DependsOn N f)
    {j : ι} (hj : j ∉ N) (B : Finset ι) : intOut D {j} (hoeffding D f B) = hoeffding D f B := by
  have hfj : intOut D {j} f = f := intOut_of_dependsOn D hf (Finset.disjoint_singleton_left.mpr hj)
  funext w
  unfold hoeffding
  have hlin := intOut_sum D B.powerset
    (fun C w => (-1 : ℝ) ^ (B.card + C.card) * intOut D Cᶜ f w) {j}
  rw [hlin]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [intOut_const_mul, intOut_intOut, Finset.union_comm, ← intOut_intOut, hfj]

/-- **Local Hoeffding components.** If [`f` depends only on `W_N`](hyp:hf) and [`B ⊄ N`](hyp:hB),
then [the Hoeffding component `f_B` is zero](goal). -/
theorem hoeffding_eq_zero_of_not_subset {N : Finset ι} {f : (∀ i, α i) → ℝ} (hf : DependsOn N f)
    {B : Finset ι} (hB : ¬ B ⊆ N) (w : ∀ i, α i) : hoeffding D f B w = 0 := by
  obtain ⟨j, hjB, hjN⟩ := Finset.not_subset.mp hB
  have h1 := intOut_hoeffding_of_dependsOn D hf hjN B
  have h2 := intOut_hoeffding D f {j} B
  rw [ite_eq_right (Finset.not_disjoint_iff.mpr ⟨j, Finset.mem_singleton_self j, hjB⟩)] at h2
  rw [← h1, h2]
  rfl

/-- [Hoeffding components are linear](goal): `(∑ₖ cₖ fₖ)_B = ∑ₖ cₖ (fₖ)_B`. -/
theorem hoeffding_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) (f : κ → (∀ i, α i) → ℝ)
    (B : Finset ι) (w : ∀ i, α i) :
    hoeffding D (fun v => ∑ k ∈ s, c k * f k v) B w = ∑ k ∈ s, c k * hoeffding D (f k) B w := by
  unfold hoeffding
  have hlin : ∀ C : Finset ι, intOut D Cᶜ (fun v => ∑ k ∈ s, c k * f k v) w
      = ∑ k ∈ s, c k * intOut D Cᶜ (f k) w := by
    intro C
    rw [intOut_sum D s (fun k v => c k * f k v) Cᶜ]
    exact Finset.sum_congr rfl fun k _ => by rw [intOut_const_mul]
  simp only [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun C _ => by ring

/-- [The variance of a linear combination is the sum over nonempty `B` of the mean square of its
Hoeffding component](goal): `Var(∑ₖ cₖ fₖ) = ∑_{B ≠ ∅} E(∑ₖ cₖ (fₖ)_B)²`. -/
theorem Var_sum_eq {κ : Type*} (s : Finset κ) (c : κ → ℝ) (f : κ → (∀ i, α i) → ℝ) :
    (prodDesign D).Var (fun v => ∑ k ∈ s, c k * f k v)
      = ∑ B ∈ Finset.univ.filter (fun B : Finset ι => B.Nonempty),
          (prodDesign D).E (fun w => (∑ k ∈ s, c k * hoeffding D (f k) B w) ^ 2) := by
  rw [Var_eq_sum_hoeffding]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact (prodDesign D).E_congr fun w => by rw [hoeffding_sum]

/-! ### The §5.2 setting -/

section Setting

variable {U : Type*} [Fintype U] [DecidableEq U] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- [The part `V_k = {j : pt j = k}`](goal) of [a partition of the randomization
coordinates](hyp:pt). -/
def part (pt : ι → κ) (k : κ) : Finset ι := Finset.univ.filter (fun j => pt j = k)

/-- [The halo `H_A = {i : N_i ∩ A ≠ ∅}`](goal) of [a set of coordinates](hyp:A) for [exposure
sets](hyp:N) (Definition 2). -/
def halo (N : U → Finset ι) (A : Finset ι) : Finset U :=
  Finset.univ.filter (fun i => ¬ Disjoint (N i) A)

/-- [`ν_i`, the number of parts that meet `N_i`](goal). -/
def nu (N : U → Finset ι) (pt : ι → κ) (i : U) : ℕ :=
  (Finset.univ.filter (fun k => ¬ Disjoint (N i) (part pt k))).card

/-- [`h_⋆ = max_j |H_{{j}}|`](goal), the most outcomes one coordinate reaches. -/
def hStar (N : U → Finset ι) : ℕ := Finset.univ.sup (fun j : ι => (halo N {j}).card)

/-- [`N_⋆ = max_i |N_i|`](goal). -/
def NStar (N : U → Finset ι) : ℕ := Finset.univ.sup (fun i : U => (N i).card)

/-- [`ν_⋆ = max_i ν_i`](goal). -/
def nuStar (N : U → Finset ι) (pt : ι → κ) : ℕ := Finset.univ.sup (fun i : U => nu N pt i)

/-- [`d_⋆ = max_k |D_k|`](goal) with `D_k = H_{V_k}`. -/
def dStar (N : U → Finset ι) (pt : ι → κ) : ℕ :=
  Finset.univ.sup (fun k : κ => (halo N (part pt k)).card)

/-- [The mean `τ̂ = n⁻¹ ∑ᵢ ψᵢ(W)`](goal) of [unit statistics](hyp:ψ) (the IPW estimator when `ψᵢ =
(Tᵢ/pᵢ − Cᵢ/qᵢ)Yᵢ`). -/
noncomputable def tauHat (ψ : U → (∀ i, α i) → ℝ) (w : ∀ i, α i) : ℝ :=
  (1 / (Fintype.card U : ℝ)) * ∑ i, ψ i w

/-- [The drop-and-recompute proxy](goal) `f^{(−A)} = (n − |H_A|)⁻¹ ∑_{i ∉ H_A} ψᵢ` (Definition 2,
§5.2). -/
noncomputable def dropProxy (N : U → Finset ι) (ψ : U → (∀ i, α i) → ℝ) (A : Finset ι)
    (w : ∀ i, α i) : ℝ :=
  (1 / ((Fintype.card U : ℝ) - (halo N A).card)) * ∑ i ∈ (halo N A)ᶜ, ψ i w

/-- [The Neyman Jackknife over the parts](goal), eq. (two_stage_NJ): `V̂ = ∑ₖ (τ̂ −
f^{(−V_k)})²`. -/
noncomputable def vHatParts (N : U → Finset ι) (pt : ι → κ) (ψ : U → (∀ i, α i) → ℝ)
    (w : ∀ i, α i) : ℝ :=
  ∑ k, (tauHat ψ w - dropProxy N ψ (part pt k) w) ^ 2

omit [∀ i, Fintype (α i)] [Fintype κ] [DecidableEq κ] in
/-- [The drop-and-recompute proxy is computable](goal) when [each `ψᵢ` depends only on
`W_{Nᵢ}`](hyp:hψ): `f^{(−A)}` reads only `W_{−A}`. -/
theorem dropProxy_computable (N : U → Finset ι) (ψ : U → (∀ i, α i) → ℝ)
    (hψ : ∀ i, DependsOn (N i) (ψ i)) : Computable (dropProxy N ψ) := by
  intro A w w' hw
  unfold dropProxy
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hdis : Disjoint (N i) A := by
    simpa [halo] using hi
  exact (dependsOn_iff _ _).mp (hψ i) w w' fun j hj =>
    hw j (Finset.disjoint_left.mp hdis hj)

end Setting

end NeymanJackknife
end ExperimentLib
