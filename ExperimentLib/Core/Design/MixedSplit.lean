/-
The mixed design conditional on the split (paper-independent).

Once it is fixed which clusters are in the cluster arm, the mixed design is ordinary cluster
randomization with an *effective clustering*: cluster-arm units keep their cluster and
Bernoulli-arm ("user-arm") units are singletons (`effClus`). This file has the per-arm
Horvitz–Thompson estimators normalized by the realized arm size (the convention of
`clustersel.extrapolation.mixed_estimates`), their exact expectation under the linear exposure
model with separate spillovers and heterogeneous direct effects, and the independence of the
two arms when no edge crosses the split.
-/
module

public import ExperimentLib.Results.LinearExposure
@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace MixedSplit

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-- For [a clustering](hyp:clus) and [a split of the clusters](hyp:arm) (true: cluster arm),
the [effective clustering](goal): a cluster-arm unit keeps its cluster, a user-arm unit is a
singleton. -/
def effClus (clus : U → C) (arm : C → Bool) : U → C ⊕ U :=
  fun i => if arm (clus i) then Sum.inl (clus i) else Sum.inr i

/-- The [cluster-arm units](goal) under [a clustering](hyp:clus) and [a split](hyp:arm). -/
def clusterArm (clus : U → C) (arm : C → Bool) : Finset U :=
  univ.filter (fun i => arm (clus i) = true)

/-- The [user-arm units](goal) under [a clustering](hyp:clus) and [a split](hyp:arm). -/
def userArm (clus : U → C) (arm : C → Bool) : Finset U :=
  univ.filter (fun i => arm (clus i) = false)

/-- The [Horvitz–Thompson term of unit `i`](goal) under [treatment probability
`p`](hyp:p), [a clustering](hyp:eff), [potential outcomes](hyp:μ) and [a cluster
assignment](hyp:z). -/
noncomputable def htTerm {C' : Type*} (p : ℝ) (eff : U → C') (μ : U → (U → Bool) → ℝ)
    (i : U) (z : C' → Bool) : ℝ :=
  (unitTreatInd eff i z / p - (1 - unitTreatInd eff i z) / (1 - p)) * μ i (lift eff z)

/-- The [Horvitz–Thompson estimate over a set of units `S`](goal), normalized by `|S|`. -/
noncomputable def armHT {C' : Type*} (p : ℝ) (eff : U → C') (μ : U → (U → Bool) → ℝ)
    (S : Finset U) (z : C' → Bool) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, htTerm p eff μ i z

/-- The [average total effect over a set of units `S`](goal) for [potential
outcomes](hyp:μ). -/
noncomputable def armGate (μ : U → (U → Bool) → ℝ) (S : Finset U) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, (μ i (fun _ => true) - μ i (fun _ => false))

/-- The [mean cut share over a set of units `S`](goal) of [a clustering](hyp:eff) of [a
graph](hyp:G). -/
noncomputable def armCut (G : Graph U) {C' : Type*} [DecidableEq C'] (eff : U → C')
    (S : Finset U) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, (G.cut eff i : ℝ) / G.degC i

/-- The linear exposure model with [unit-level direct effects](hyp:β): `linearOutcome` with
`τd = 0` plus `βᵢ Dᵢ`. -/
noncomputable def hetOutcome (G : Graph U) (α β : U → ℝ) (φ₁ φ₀ : ℝ) :
    U → (U → Bool) → ℝ :=
  fun i d => linearOutcome G α 0 φ₁ φ₀ i d + β i * (if d i then 1 else 0)

omit [Fintype U] in
/-- The homogeneous model is the case `βᵢ = τd`. -/
lemma linearOutcome_eq_het (G : Graph U) (α : U → ℝ) (τd φ₁ φ₀ : ℝ) :
    linearOutcome G α τd φ₁ φ₀ = hetOutcome G α (fun _ => τd) φ₁ φ₀ := by
  funext i d
  simp only [hetOutcome, linearOutcome]
  ring

section Proofs

variable {C' : Type*} [Fintype C'] [DecidableEq C']

omit [Fintype U] in
/-- `μᵢ(1) − μᵢ(0) = βᵢ + φ₁ |Nᵢ|/deg⁺ᵢ` (zero spillover for isolated units). -/
lemma het_effect (G : Graph U) (α β : U → ℝ) (φ₁ φ₀ : ℝ) (i : U) :
    hetOutcome G α β φ₁ φ₀ i (fun _ => true) - hetOutcome G α β φ₁ φ₀ i (fun _ => false)
      = β i + φ₁ * ((G.N i).card : ℝ) / G.degC i := by
  simp [hetOutcome, linearOutcome, treatedShare]
  ring

omit [Fintype U] in
/-- Expectation of one unit's term under the heterogeneous linear model, for any
clustering. -/
lemma E_htTerm_het (G : Graph U) (eff : U → C') (α β : U → ℝ) (φ₁ φ₀ p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (i : U) :
    (design (C := C') p hp0.le hp1.le).E (htTerm p eff (hetOutcome G α β φ₁ φ₀) i)
      = β i + φ₁ * (((G.N i).card : ℝ) - (1 - p) * G.cut eff i) / G.degC i
        - φ₀ * p * G.cut eff i / G.degC i := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hsplit : ∀ z, htTerm p eff (hetOutcome G α β φ₁ φ₀) i z
      = (unitTreatInd eff i z / p - (1 - unitTreatInd eff i z) / (1 - p)) *
          linearOutcome G α 0 φ₁ φ₀ i (lift eff z)
        + β i / p * unitTreatInd eff i z := by
    intro z
    have hl : (if lift eff z i then (1 : ℝ) else 0) = unitTreatInd eff i z := rfl
    simp only [htTerm, hetOutcome, hl]
    rcases unitTreatInd_cases eff i z with h | h <;> rw [h] <;> field_simp <;> ring
  rw [(design (C := C') p hp0.le hp1.le).E_congr hsplit, FiniteDesign.E_add,
    E_integrand G eff α 0 φ₁ φ₀ p hp0 hp1 i, FiniteDesign.E_const_mul,
    E_unitTreatInd_design eff p hp0 hp1]
  field_simp
  ring

omit [Fintype U] in
/-- **Exact expectation of an arm estimator.** For [any set of units `S`](hyp:S) and [any
clustering](hyp:eff), under cluster randomization at [`p` strictly between zero and
one](hyp:hp0,hp1), `E[τ̂_S] = GATE_S − φ̄ b_S` with `φ̄ = φ₁(1 − p) + φ₀ p` and `b_S` the mean
cut share over `S`. -/
theorem E_armHT_het (G : Graph U) (eff : U → C') (α β : U → ℝ) (φ₁ φ₀ p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (S : Finset U) :
    (design (C := C') p hp0.le hp1.le).E (armHT p eff (hetOutcome G α β φ₁ φ₀) S)
      = armGate (hetOutcome G α β φ₁ φ₀) S - (φ₁ * (1 - p) + φ₀ * p) * armCut G eff S := by
  unfold armHT armGate armCut
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_htTerm_het G eff α β φ₁ φ₀ p hp0 hp1, het_effect]
  have h : ∀ i ∈ S, β i + φ₁ * (((G.N i).card : ℝ) - (1 - p) * G.cut eff i) / G.degC i
      - φ₀ * p * G.cut eff i / G.degC i
      = (β i + φ₁ * ((G.N i).card : ℝ) / G.degC i)
        - (φ₁ * (1 - p) + φ₀ * p) * ((G.cut eff i : ℝ) / G.degC i) := by
    intro i _
    have hdeg := (G.degC_pos i).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-! ### Independence of the arms when no edge crosses the split -/

omit [Fintype U] in
/-- A unit's outcome under the heterogeneous model depends only on its own and its
neighbors' treatments. -/
lemma hetOutcome_local (G : Graph U) (α β : U → ℝ) (φ₁ φ₀ : ℝ) (i : U) (d d' : U → Bool)
    (hi : d i = d' i) (hN : ∀ k ∈ G.N i, d k = d' k) :
    hetOutcome G α β φ₁ φ₀ i d = hetOutcome G α β φ₁ φ₀ i d' := by
  have hs : treatedShare G i d = treatedShare G i d' := by
    unfold treatedShare
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hN k hk]
  simp only [hetOutcome, linearOutcome, hs, hi]

omit [Fintype U] [Fintype C'] [DecidableEq C'] in
/-- One unit's term depends only on the cluster coins of the unit and its neighbors. -/
lemma htTerm_local (G : Graph U) (eff : U → C') (α β : U → ℝ) (φ₁ φ₀ p : ℝ) (i : U)
    (z z' : C' → Bool) (hi : z (eff i) = z' (eff i))
    (hN : ∀ k ∈ G.N i, z (eff k) = z' (eff k)) :
    htTerm p eff (hetOutcome G α β φ₁ φ₀) i z = htTerm p eff (hetOutcome G α β φ₁ φ₀) i z' := by
  have hu : unitTreatInd eff i z = unitTreatInd eff i z' := by
    simp only [unitTreatInd, treatInd, hi]
  unfold htTerm
  rw [hu, hetOutcome_local G α β φ₁ φ₀ i (lift eff z) (lift eff z') hi hN]

/-- The [cluster-arm coins](goal) under [a split](hyp:arm). -/
def clusterSites (arm : C → Bool) : Finset (C ⊕ U) :=
  (univ.filter (fun c => arm c = true)).image Sum.inl

/-- The [user-arm coins](goal) under [a clustering](hyp:clus) and [a split](hyp:arm). -/
def userSites (clus : U → C) (arm : C → Bool) : Finset (C ⊕ U) :=
  (userArm clus arm).image Sum.inr

/-- **The arms are independent when no edge crosses the split.** If [every neighbor of every
unit is in the unit's arm](hyp:hsplit), the two arm estimators are uncorrelated given the
split, whatever the outcomes of the heterogeneous linear model. -/
theorem cov_arms_eq_zero (G : Graph U) (clus : U → C) (arm : C → Bool)
    (hsplit : ∀ i, ∀ k ∈ G.N i, arm (clus k) = arm (clus i)) (α β : U → ℝ) (φ₁ φ₀ p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (design (C := C ⊕ U) p hp0 hp1).Cov
      (armHT p (effClus clus arm) (hetOutcome G α β φ₁ φ₀) (clusterArm clus arm))
      (armHT p (effClus clus arm) (hetOutcome G α β φ₁ φ₀) (userArm clus arm)) = 0 := by
  have hd : Disjoint (clusterSites arm) (userSites clus arm) := by
    simp [Finset.disjoint_left, clusterSites, userSites]
  have hc : ∀ k, arm (clus k) = true → effClus clus arm k ∈ clusterSites arm := by
    intro k hk; simp [effClus, clusterSites, hk]
  have hu : ∀ k, arm (clus k) = false → effClus clus arm k ∈ userSites clus arm := by
    intro k hk; simp [effClus, userSites, userArm, hk]
  have hloc : ∀ (S : Finset U) (B : Finset (C ⊕ U)),
      (∀ i ∈ S, effClus clus arm i ∈ B ∧ ∀ k ∈ G.N i, effClus clus arm k ∈ B) →
      ∀ z z' : C ⊕ U → Bool, (∀ s ∈ B, z s = z' s) →
        armHT p (effClus clus arm) (hetOutcome G α β φ₁ φ₀) S z
          = armHT p (effClus clus arm) (hetOutcome G α β φ₁ φ₀) S z' := by
    intro S B hS z z' hz
    unfold armHT
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact htTerm_local G _ α β φ₁ φ₀ p i z z' (hz _ (hS i hi).1)
      (fun k hk => hz _ ((hS i hi).2 k hk))
  unfold design clusterDesign bernoulliDesign
  refine FiniteDesign.Cov_prod_disjoint_zero _ _ _ hd _ _ (hloc _ _ ?_) (hloc _ _ ?_)
  · intro i hi
    have hi' : arm (clus i) = true := (Finset.mem_filter.mp hi).2
    exact ⟨hc i hi', fun k hk => hc k ((hsplit i k hk).trans hi')⟩
  · intro i hi
    have hi' : arm (clus i) = false := (Finset.mem_filter.mp hi).2
    exact ⟨hu i hi', fun k hk => hu k ((hsplit i k hk).trans hi')⟩

end Proofs

omit [Fintype U] [Fintype C] in
/-- A user-arm unit is a singleton: every neighbor is cut. -/
lemma cut_effClus_user (G : Graph U) (clus : U → C) (arm : C → Bool) (i : U)
    (hi : arm (clus i) = false) : G.cut (effClus clus arm) i = (G.N i).card := by
  unfold Graph.cut
  congr 1
  apply Finset.filter_true_of_mem
  intro k hk
  have hki : k ≠ i := fun e => G.irrefl i (e ▸ hk)
  simp only [effClus, hi, Bool.false_eq_true, if_false]
  split_ifs <;> simp [hki]

omit [Fintype C] in
/-- **`b_u = 1` without isolated units.** If [every unit has a neighbor](hyp:hN) and [the user
arm is nonempty](hyp:hne), the user arm's mean cut share is one. -/
theorem armCut_userArm (G : Graph U) (clus : U → C) (arm : C → Bool)
    (hN : ∀ i, (G.N i).Nonempty) (hne : (userArm clus arm).Nonempty) :
    armCut G (effClus clus arm) (userArm clus arm) = 1 := by
  unfold armCut
  have h1 : ∀ i ∈ userArm clus arm, (G.cut (effClus clus arm) i : ℝ) / G.degC i = 1 := by
    intro i hi
    rw [cut_effClus_user G clus arm i (Finset.mem_filter.mp hi).2]
    have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast (hN i).card_pos
    rw [Graph.degC, max_eq_right h1, div_self (by linarith)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (0 : ℝ) < (userArm clus arm).card := by exact_mod_cast hne.card_pos
  field_simp

omit [Fintype U] in
/-- Without isolated units and with a homogeneous direct effect, every nonempty arm has the
same GATE `τd + φ₁`. -/
theorem armGate_homogeneous (G : Graph U) (α : U → ℝ) (τd φ₁ φ₀ : ℝ)
    (hN : ∀ i, (G.N i).Nonempty) (S : Finset U) (hS : S.Nonempty) :
    armGate (hetOutcome G α (fun _ => τd) φ₁ φ₀) S = τd + φ₁ := by
  unfold armGate
  have h1 : ∀ i ∈ S, hetOutcome G α (fun _ => τd) φ₁ φ₀ i (fun _ => true)
      - hetOutcome G α (fun _ => τd) φ₁ φ₀ i (fun _ => false) = τd + φ₁ := by
    intro i _
    rw [het_effect]
    have h1 : (1 : ℝ) ≤ (G.N i).card := by exact_mod_cast (hN i).card_pos
    rw [Graph.degC, max_eq_right h1, mul_div_assoc, div_self (by linarith), mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  field_simp

end MixedSplit
end ExperimentLib
