/-
Li & Wager (arXiv:2007.13302v6), the setting: Assumptions 1 and 3 and the moments of the
treated-neighbor counts. See `docs/notes/li-wager-proof-check.md`.

* Assumption 3 (anonymous interference): `anonOutcome` (`Yᵢ = fᵢ(Wᵢ, Mᵢ/Nᵢ)`, `0/0 = 0`) respects
  the graph (`lw_respectsGraph`), so HT is unbiased for `τ̄_DIR` (`lw_ht_dir_unbiased`, eq. `HT_unb`,
  from M22) and `τ̄_DIR` averages `E[fᵢ(1, Mᵢ/Nᵢ) − fᵢ(0, Mᵢ/Nᵢ)]` (`lw_ade_anon`).
* Moments under Bernoulli(`π`): `E[(Mᵢ/Nᵢ − π)²] = π(1 − π)/Nᵢ` (`E_fracTreated_sub_sq`), from
  `E[(∑ aᵢ(Wᵢ − π))²] = π(1 − π)∑aᵢ²` (`E_linForm_sq`, with `bernC`, in
  `Statistics/DesignBased/CenteredCoins.lean`).
* Assumption 1 (undirected graph): `sum_nbr_swap`, in `Core/GraphSum.lean`.
-/
module

public import ExperimentLib.Statistics.DesignBased.CenteredCoins
public import ExperimentLib.Core.Model.DirectIndirectBernoulli
public import ExperimentLib.Core.GraphSum
public import Causalean.Experimentation.DesignBased.ProductVariance

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.UnknownInterference (htEst htSummand)

namespace ExperimentLib

variable {U : Type*} [Fintype U] [DecidableEq U]

/-! ### Assumption 3: anonymous interference -/

/-- The [number of treated neighbors](goal) `Mᵢ = ∑_{j ∈ Nᵢ} Wⱼ` of [unit `i`](hyp:i) in
[a graph](hyp:G) under [an assignment](hyp:z). -/
noncomputable def numTreatedNbrs (G : Graph U) (z : U → Bool) (i : U) : ℝ :=
  ∑ j ∈ G.N i, treatInd j z

/-- The [degree](goal) `Nᵢ = |Nᵢ|` of [unit `i`](hyp:i) in [a graph](hyp:G), as a real. -/
noncomputable def degR (G : Graph U) (i : U) : ℝ := ((G.N i).card : ℝ)

/-- The [fraction of treated neighbors](goal) `Mᵢ/Nᵢ` (with Lean's `0/0 = 0`, the paper's
convention) of [unit `i`](hyp:i) in [a graph](hyp:G) under [an assignment](hyp:z). -/
noncomputable def fracTreated (G : Graph U) (z : U → Bool) (i : U) : ℝ :=
  numTreatedNbrs G z i / degR G i

/-- [Anonymous-interference potential outcomes](goal) (Assumption 3)
`Yᵢ(z) = fᵢ(zᵢ, Mᵢ/Nᵢ)` on [a graph](hyp:G), for [response functions](hyp:f). -/
noncomputable def anonOutcome (G : Graph U) (f : U → Bool → ℝ → ℝ) : U → (U → Bool) → ℝ :=
  fun i z => f i (z i) (fracTreated G z i)

/-- The [adjacency relation](goal) of [a graph](hyp:G): `j` is a neighbor of `i`. -/
def nbrAdj (G : Graph U) (i j : U) : Prop := j ∈ G.N i

instance (G : Graph U) : DecidableRel (nbrAdj G) := fun i j =>
  inferInstanceAs (Decidable (j ∈ G.N i))

omit [Fintype U] in
lemma numTreatedNbrs_update_of_not_mem (G : Graph U) (z : U → Bool) {i k : U}
    (hk : k ∉ G.N i) (b : Bool) :
    numTreatedNbrs G (Function.update z k b) i = numTreatedNbrs G z i := by
  unfold numTreatedNbrs
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  simp [treatInd, Function.update_of_ne hjk]

omit [Fintype U] in
lemma fracTreated_update_of_not_mem (G : Graph U) (z : U → Bool) {i k : U}
    (hk : k ∉ G.N i) (b : Bool) :
    fracTreated G (Function.update z k b) i = fracTreated G z i := by
  unfold fracTreated
  rw [numTreatedNbrs_update_of_not_mem G z hk]

omit [Fintype U] in
/-- **Assumption 3 respects the graph.** Under anonymous interference, unit `i`'s treatment
can change unit `j`'s outcome (`j ≠ i`) only if `j ∈ Nᵢ`: M22's condition (A.2) holds for the
adjacency relation. -/
theorem lw_respectsGraph (G : Graph U) (f : U → Bool → ℝ → ℝ) :
    RespectsGraph (nbrAdj G) (anonOutcome G f) := by
  intro i j hij hE z
  have hi : i ∉ G.N j := fun h => hE ((G.symm i j).mpr h)
  unfold pairEffect anonOutcome
  rw [Function.update_of_ne hij.symm, Function.update_of_ne hij.symm,
    fracTreated_update_of_not_mem G z hi, fracTreated_update_of_not_mem G z hi, sub_self]

omit [Fintype U] in
lemma pairEffect_anonOutcome_self (G : Graph U) (f : U → Bool → ℝ → ℝ) (i : U)
    (z : U → Bool) :
    pairEffect (anonOutcome G f) i i z
      = f i true (fracTreated G z i) - f i false (fracTreated G z i) := by
  unfold pairEffect anonOutcome
  rw [fracTreated_update_of_not_mem G z (G.irrefl i),
    fracTreated_update_of_not_mem G z (G.irrefl i)]
  simp

/-- Under anonymous interference and every design, `τ̄_DIR` (eq. `HH`) is the average of
`E[fᵢ(1, Mᵢ/Nᵢ) − fᵢ(0, Mᵢ/Nᵢ)]` (eq. `estimand_decompose`). -/
theorem lw_ade_anon (D : FiniteDesign (U → Bool)) (G : Graph U) (f : U → Bool → ℝ → ℝ) :
    ade D (anonOutcome G f) = (1 / (Fintype.card U : ℝ)) *
      ∑ i, D.E (fun z => f i true (fracTreated G z i) - f i false (fracTreated G z i)) := by
  unfold ade
  congr 1
  exact Finset.sum_congr rfl fun i _ => D.E_congr (pairEffect_anonOutcome_self G f i)

/-- **Eq. `HT_unb`.** Under anonymous interference and Bernoulli(`π`), `0 < π < 1`, the HT
estimator is unbiased for `τ̄_DIR` (M22's `hlw_ht_ade_unbiased`). -/
theorem lw_ht_dir_unbiased (G : Graph U) (f : U → Bool → ℝ → ℝ) (π : ℝ) (hπ0 : 0 < π)
    (hπ1 : π < 1) :
    (bernC π hπ0.le hπ1.le).E (htEst (fun _ : U => π) (anonOutcome G f))
      = ade (bernC π hπ0.le hπ1.le) (anonOutcome G f) :=
  hlw_ht_ade_unbiased _ (fun _ => π) _ _ (fun _ => hπ0.ne') (fun _ => sub_ne_zero.mpr hπ1.ne')

omit [Fintype U] in
/-- `Mᵢ − πNᵢ = ∑_{j ∈ Nᵢ} (Wⱼ − π)`. -/
lemma numTreatedNbrs_sub (G : Graph U) (z : U → Bool) (π : ℝ) (i : U) :
    numTreatedNbrs G z i - π * degR G i = ∑ j ∈ G.N i, (treatInd j z - π) := by
  unfold numTreatedNbrs degR
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

omit [Fintype U] in
lemma degR_pos (G : Graph U) {i : U} (hN : (G.N i).Nonempty) : 0 < degR G i := by
  unfold degR
  exact_mod_cast Finset.card_pos.mpr hN

omit [Fintype U] in
/-- For a unit with a neighbor, `Mᵢ/Nᵢ − π = ∑_{j ∈ Nᵢ} (Wⱼ − π)/Nᵢ`. -/
lemma fracTreated_sub (G : Graph U) (z : U → Bool) (π : ℝ) {i : U} (hN : (G.N i).Nonempty) :
    fracTreated G z i - π = ∑ j ∈ G.N i, (1 / degR G i) * (treatInd j z - π) := by
  have hd := (degR_pos G hN).ne'
  rw [← Finset.mul_sum, ← numTreatedNbrs_sub]
  unfold fracTreated
  field_simp

omit [Fintype U] in
lemma fracTreated_mem_Icc (G : Graph U) (z : U → Bool) (i : U) :
    0 ≤ fracTreated G z i ∧ fracTreated G z i ≤ 1 := by
  have hM0 : 0 ≤ numTreatedNbrs G z i :=
    Finset.sum_nonneg fun j _ => by unfold treatInd; split_ifs <;> norm_num
  have hMN : numTreatedNbrs G z i ≤ degR G i := by
    unfold numTreatedNbrs degR
    calc ∑ j ∈ G.N i, treatInd j z ≤ ∑ j ∈ G.N i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by unfold treatInd; split_ifs <;> norm_num
      _ = ((G.N i).card : ℝ) := by simp
  have hN0 : 0 ≤ degR G i := by unfold degR; positivity
  exact ⟨div_nonneg hM0 hN0, div_le_one_of_le₀ hMN hN0⟩

section FracMoments

variable (G : Graph U) (π : ℝ) (h0 : 0 ≤ π) (h1 : π ≤ 1)

/-- `E[Mᵢ/Nᵢ − π] = 0` for a unit with a neighbor. -/
lemma E_fracTreated_sub {i : U} (hN : (G.N i).Nonempty) :
    (bernC π h0 h1).E (fun z => fracTreated G z i - π) = 0 := by
  rw [FiniteDesign.E_congr _ (fun z => fracTreated_sub G z π hN), E_linForm]

/-- `E[(Mᵢ/Nᵢ − π)²] = π(1 − π)/Nᵢ` for a unit with a neighbor (the Binomial variance). -/
lemma E_fracTreated_sub_sq {i : U} (hN : (G.N i).Nonempty) :
    (bernC π h0 h1).E (fun z => (fracTreated G z i - π) ^ 2) = π * (1 - π) / degR G i := by
  have hd := (degR_pos G hN).ne'
  rw [FiniteDesign.E_congr _ (fun z => by rw [fracTreated_sub G z π hN]), E_linForm_sq]
  rw [Finset.sum_const, nsmul_eq_mul]
  change (degR G i) * (1 / degR G i) ^ 2 * (π * (1 - π)) = _
  field_simp

end FracMoments

omit [DecidableEq U] in
/-- The HT estimator with a common probability, `(1/n) ∑ᵢ Yᵢ(Wᵢ/π − (1 − Wᵢ)/(1 − π))`. -/
lemma htEst_const_eq (π : ℝ) (y : U → (U → Bool) → ℝ) (z : U → Bool) :
    htEst (fun _ : U => π) y z = (1 / (Fintype.card U : ℝ)) *
      ∑ i, y i z * (treatInd i z / π - (1 - treatInd i z) / (1 - π)) := by
  unfold htEst htSummand
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold treatInd
  by_cases h : z i <;> simp [h] <;> ring

omit [Fintype U] in
lemma numTreatedNbrs_update_mem (G : Graph U) (z : U → Bool) {i j : U} (hi : i ∈ G.N j)
    (b : Bool) :
    numTreatedNbrs G (Function.update z i b) j
      = (if b then 1 else 0) + ∑ k ∈ (G.N j).erase i, treatInd k z := by
  unfold numTreatedNbrs
  rw [← Finset.add_sum_erase _ _ hi]
  congr 1
  · simp [treatInd]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [treatInd, Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype U] in
lemma numTreatedNbrs_split (G : Graph U) (z : U → Bool) {i j : U} (hi : i ∈ G.N j) :
    numTreatedNbrs G z j = treatInd i z + ∑ k ∈ (G.N j).erase i, treatInd k z := by
  unfold numTreatedNbrs
  rw [← Finset.add_sum_erase _ _ hi]

end ExperimentLib
