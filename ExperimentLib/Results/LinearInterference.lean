module

public import ExperimentLib.Results.LinearExposure
public import ExperimentLib.Statistics.DesignBased.CompleteRandomization

/-!
# The linear interference model

The general linear outcome model `Yᵢ(z) = aᵢ + ∑ⱼ Bᵢⱼ zⱼ` [eckles2017] and the exact bias of the
cluster Horvitz–Thompson estimator under it, for Bernoulli cluster randomization and for
balanced (complete) cluster randomization.

## Main definitions

* `linB a B`: the linear outcome model with baselines `a` and interference matrix `B`.
* `cutMass B clus`: the interference mass `∑ᵢⱼ Bᵢⱼ 1[C(i) ≠ C(j)]` cut by a clustering.
* `OneSignedSpillovers B`: every off-diagonal entry of `B` has the same sign.
* `balancedDesign n₁`: complete randomization of exactly `n₁` clusters (Causalean's `crdOn`).

## Main results

* `gate_linB`: the GATE is the average row sum of `B`.
* `E_tauHat_linB`, `bias_linB`: under Bernoulli cluster randomization the HT bias is
  `−cutMass B clus / N`.
* `E_tauHat_balanced`, `bias_balanced`: under balanced cluster randomization cross-cluster
  pairs get weight `−1/(K − 1)`, and the bias is `−(K/(K − 1)) cutMass B clus / N`.

## Implementation notes

Moved from `Papers/EcklesKarrerUgander/{BiasReduction,BalancedBias}.lean` (JRN-688). Leung2022,
JiangWang, SussmanAiroldi, `Core/Model/DirectIndirect` and `Results/DiffInMeans` imported those
paper files for it. The names are unchanged.

## References

* [eckles2017]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]

/-! ### The model and Bernoulli cluster randomization -/

/-- The [general linear outcome model](goal) of Eckles et al. (their eq. for
`E_U[Y_i(z, U)]`): [a unit baseline](hyp:a) plus [an interference matrix](hyp:B) applied
to the assignment. The diagonal holds direct effects, the off-diagonal spillovers. -/
noncomputable def linB (a : U → ℝ) (B : U → U → ℝ) : U → (U → Bool) → ℝ :=
  fun i d => a i + ∑ j, B i j * (if d j then (1 : ℝ) else 0)

/-- For [an interference matrix](hyp:B) and [a clustering](hyp:clus), the [interference
mass cut by the clustering](goal): `∑_{i,j} B_ij 1[C(i) ≠ C(j)]`. Its absolute value is
Holtz et al.'s cluster quality `Q_C(B)` (Definition 1). -/
def cutMass {C' : Type*} [DecidableEq C'] (B : U → U → ℝ) (clus : U → C') : ℝ :=
  ∑ i, ∑ j, if clus i = clus j then 0 else B i j

/-- The sign condition shared by Eckles et al. (`B_ij ≥ 0`) and Holtz et al.
(off-diagonal entries of one sign): [every spillover, i.e. off-diagonal entry, of the
interference matrix](hyp:B) is nonnegative, or every one is nonpositive. The diagonal
(direct effects) is unrestricted. -/
def OneSignedSpillovers (B : U → U → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ B i j) ∨ (∀ i j, i ≠ j → B i j ≤ 0)

section Proofs

variable (clus : U → C)

omit [DecidableEq U] [Fintype C] [DecidableEq C] in
/-- Pointwise, a unit's Horvitz–Thompson term under `linB` is linear in the unit's own
indicator and in products with the other units' indicators. -/
lemma integrand_linB (a : U → ℝ) (B : U → U → ℝ) (p : ℝ) (i : U) (z : C → Bool) :
    (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
        linB a B i (lift clus z)
      = a i / p * unitTreatInd clus i z - a i / (1 - p)
        + a i / (1 - p) * unitTreatInd clus i z
        + ∑ j, (B i j / p * (unitTreatInd clus i z * unitTreatInd clus j z)
          - B i j / (1 - p) * (unitTreatInd clus j z
              - unitTreatInd clus i z * unitTreatInd clus j z)) := by
  have hlift : ∀ k, (if lift clus z k then (1 : ℝ) else 0) = unitTreatInd clus k z :=
    fun _ => rfl
  simp only [linB, hlift, mul_add, Finset.mul_sum]
  have : ∀ j, (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
      (B i j * unitTreatInd clus j z)
      = B i j / p * (unitTreatInd clus i z * unitTreatInd clus j z)
        - B i j / (1 - p) * (unitTreatInd clus j z
            - unitTreatInd clus i z * unitTreatInd clus j z) := fun j => by ring
  simp only [this]
  ring

omit [DecidableEq U] in
/-- Expectation of one unit's Horvitz–Thompson term under `linB`: the interference
coming from the unit's own cluster. -/
lemma E_integrand_linB (a : U → ℝ) (B : U → U → ℝ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (i : U) :
    (design (C := C) p hp0.le hp1.le).E
        (fun z => (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p)) *
          linB a B i (lift clus z))
      = ∑ j, if clus i = clus j then B i j else 0 := by
  have hp : p ≠ 0 := hp0.ne'
  have h1p : 1 - p ≠ 0 := by linarith
  have hE1 := E_unitTreatInd_design (C := C) clus p hp0 hp1
  have hE2 := E_pair_design (C := C) clus p hp0 hp1 i
  have hE3 := E_cross_design (C := C) clus p hp0 hp1 i
  have hj : ∀ x, B i x / p * (if clus x = clus i then p else p * p)
      - B i x / (1 - p) * (if clus x = clus i then 0 else p * (1 - p))
      = if clus i = clus x then B i x else 0 := fun x => by
    by_cases h : clus i = clus x
    · simp only [h, if_true]; field_simp; try ring
    · have h' : ¬ clus x = clus i := fun e => h e.symm
      simp only [h, h', if_false]; field_simp; ring
  have ha : a i / p * p - a i / (1 - p) + a i / (1 - p) * p = 0 := by field_simp; ring
  rw [(design (C := C) p hp0.le hp1.le).E_congr (integrand_linB clus a B p i)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_sum, FiniteDesign.E_const, hE1, hE2, hE3, hj]
  linarith

end Proofs

omit [DecidableEq U] in
/-- The GATE under `linB` is the average row sum of the interference matrix,
`(1/N) ∑_{i,j} B_ij` (Eckles et al., eq. `eq:linear_outcome_model`). -/
theorem gate_linB (a : U → ℝ) (B : U → U → ℝ) :
    gate (linB a B) = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, B i j := by
  unfold gate linB
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

omit [DecidableEq U] in
/-- **Expectation under cluster randomization.** For [a treatment probability strictly
between zero and one](hyp:hp0,hp1), the Horvitz–Thompson estimator's expectation is
`(1/N) ∑_{i,j} B_ij 1[C(i) = C(j)]`, which is also Eckles et al.'s `τ^gcr_ITR(1,0)`.
The baselines `a` drop out. -/
theorem E_tauHat_linB (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linB a B))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, if clus i = clus j then B i j else 0 := by
  unfold tauHat
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_integrand_linB clus a B p hp0 hp1]

omit [DecidableEq U] in
/-- **Exact bias.** Under Bernoulli(`p`) cluster randomization the Horvitz–Thompson bias
is minus the cut interference mass over `N`, for every `p` and every baseline. So Holtz
et al.'s cluster quality is exactly `N` times the absolute bias. -/
theorem bias_linB (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (design (C := C) p hp0.le hp1.le).E (tauHat p clus (linB a B)) - gate (linB a B)
      = -(1 / (Fintype.card U : ℝ)) * cutMass B clus := by
  rw [E_tauHat_linB clus a B p hp0 hp1, gate_linB, cutMass, neg_mul, ← mul_sub,
    ← mul_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Balanced cluster randomization -/

/-- The [balanced cluster-randomization design](goal): complete randomization treating
[exactly `n₁` clusters](hyp:n₁,hn), pushed forward to cluster assignments `C → Bool`. It is
Causalean's `crdOn` on the clusters. -/
noncomputable abbrev balancedDesign (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) :
    FiniteDesign (C → Bool) :=
  Causalean.Experimentation.TwoStageInterference.crdOn (U := C) n₁ hn

section Proofs

variable (clus : U → C)

omit [Fintype U] [DecidableEq U] [Fintype C] in
lemma unitTreatInd_balanced {n₁ : ℕ} (i : U) (S : {S : Finset C // S.card = n₁}) :
    unitTreatInd clus i (fun c => decide (c ∈ S.val))
      = FiniteDesign.ind (fun S : {S : Finset C // S.card = n₁} => clus i ∈ S.val) S := by
  simp [unitTreatInd, treatInd, FiniteDesign.ind]

omit [Fintype U] [DecidableEq U] in
lemma E_unitTreatInd_balanced (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) (j : U) :
    (balancedDesign (C := C) n₁ hn).E (unitTreatInd clus j)
      = (n₁ : ℝ) / (Fintype.card C : ℝ) := by
  rw [balancedDesign, Statistics.DesignBased.E_crdOn,
    FiniteDesign.E_congr _ fun S => unitTreatInd_balanced clus j S]
  exact completeRandomization_incl n₁ hn (clus j)

omit [Fintype U] [DecidableEq U] in
lemma E_pair_balanced (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C) (i k : U) :
    (balancedDesign (C := C) n₁ hn).E
        (fun z => unitTreatInd clus i z * unitTreatInd clus k z)
      = if clus k = clus i then (n₁ : ℝ) / (Fintype.card C : ℝ)
        else ((n₁ : ℝ) * ((n₁ : ℝ) - 1))
          / ((Fintype.card C : ℝ) * ((Fintype.card C : ℝ) - 1)) := by
  rw [balancedDesign, Statistics.DesignBased.E_crdOn, FiniteDesign.E_congr _ fun S => by
    rw [unitTreatInd_balanced clus i S, unitTreatInd_balanced clus k S]]
  split_ifs with h
  · rw [← completeRandomization_incl n₁ hn (clus i)]
    refine FiniteDesign.E_congr _ fun S => ?_
    simp only [FiniteDesign.ind, h]
    split_ifs <;> simp
  · rw [← completeRandomization_incl_pair n₁ hn (i := clus i) (j := clus k) (Ne.symm h)]
    refine FiniteDesign.E_congr _ fun S => ?_
    simp only [FiniteDesign.ind]
    split_ifs <;> simp_all

omit [DecidableEq U] in
/-- Expectation of one unit's Horvitz–Thompson term under balanced cluster
randomization: own-cluster interference counts fully, cross-cluster interference with
weight `−1/(K−1)`. -/
lemma E_integrand_balanced (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (i : U) :
    (balancedDesign (C := C) n₁ hn).E
        (fun z => (unitTreatInd clus i z / ((n₁ : ℝ) / Fintype.card C)
            - (1 - unitTreatInd clus i z) / (1 - (n₁ : ℝ) / Fintype.card C)) *
          linB a B i (lift clus z))
      = ∑ j, if clus i = clus j then B i j
          else -(B i j) / ((Fintype.card C : ℝ) - 1) := by
  set K : ℝ := ((Fintype.card C : ℕ) : ℝ) with hKdef
  set m : ℝ := ((n₁ : ℕ) : ℝ) with hmdef
  have hm0 : 0 < m := by rw [hmdef]; exact_mod_cast h0
  have hmK : m < K := by rw [hmdef, hKdef]; exact_mod_cast h1
  have hK0 : K ≠ 0 := by linarith
  have hK1 : K - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ m := by rw [hmdef]; exact_mod_cast h0
    linarith
  have hKm : K - m ≠ 0 := by linarith
  have hp : m / K ≠ 0 := div_ne_zero hm0.ne' hK0
  have h1p : 1 - m / K ≠ 0 := by
    rw [one_sub_div hK0]; exact div_ne_zero hKm hK0
  have hE1 := E_unitTreatInd_balanced (C := C) clus n₁ hn
  have hE2 := E_pair_balanced (C := C) clus n₁ hn i
  simp only [← hmdef, ← hKdef] at hE1 hE2
  have hE3 : ∀ k, (balancedDesign (C := C) n₁ hn).E
      (fun z => unitTreatInd clus k z - unitTreatInd clus i z * unitTreatInd clus k z)
      = (m / K) - (if clus k = clus i then m / K else (m * (m - 1)) / (K * (K - 1))) :=
    fun k => by rw [FiniteDesign.E_sub, hE1, hE2]
  have hj : ∀ x, B i x / (m / K) * (if clus x = clus i then m / K else
        (m * (m - 1)) / (K * (K - 1)))
      - B i x / (1 - m / K) * (m / K - (if clus x = clus i then m / K else
        (m * (m - 1)) / (K * (K - 1))))
      = if clus i = clus x then B i x else -(B i x) / (K - 1) := fun x => by
    by_cases h : clus i = clus x
    · simp only [h, if_true, sub_self, mul_zero, sub_zero]; field_simp
    · have h' : ¬ clus x = clus i := fun e => h e.symm
      simp only [h, h', if_false]
      field_simp
      ring
  have ha : a i / (m / K) * (m / K) - a i / (1 - m / K)
      + a i / (1 - m / K) * (m / K) = 0 := by field_simp; ring
  rw [(balancedDesign (C := C) n₁ hn).E_congr (integrand_linB clus a B (m / K) i)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_sum, FiniteDesign.E_const, hE1, hE2, hE3, hj]
  linarith

end Proofs

omit [DecidableEq U] in
/-- **EKU's balanced formula, for any number of treated clusters.** With [between one
and `K − 1` of the `K` clusters treated](hyp:h0,h1) and treatment probability
`p = n₁/K`, the Horvitz–Thompson expectation is
`(1/N) ∑_{i,j} B_ij (1[C(i)=C(j)] − 1[C(i)≠C(j)]/(K−1))`. -/
theorem E_tauHat_balanced (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    (balancedDesign (C := C) n₁ hn).E
        (tauHat ((n₁ : ℝ) / Fintype.card C) clus (linB a B))
      = (1 / (Fintype.card U : ℝ)) * ∑ i, ∑ j, if clus i = clus j then B i j
          else -(B i j) / ((Fintype.card C : ℝ) - 1) := by
  unfold tauHat
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum]
  simp only [E_integrand_balanced clus a B n₁ hn h0 h1]

omit [DecidableEq U] in
/-- **Exact bias under balanced cluster randomization.** The bias is the Bernoulli bias
inflated by `K/(K−1)`: `−(K/(K−1)) · cutMass B C / N`. -/
theorem bias_balanced (clus : U → C) (a : U → ℝ) (B : U → U → ℝ) (n₁ : ℕ)
    (hn : n₁ ≤ Fintype.card C) (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) :
    (balancedDesign (C := C) n₁ hn).E
        (tauHat ((n₁ : ℝ) / Fintype.card C) clus (linB a B)) - gate (linB a B)
      = -((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
          * (1 / (Fintype.card U : ℝ)) * cutMass B clus := by
  have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast (show 2 ≤ Fintype.card C by omega)
    linarith
  rw [E_tauHat_balanced clus a B n₁ hn h0 h1, gate_linB, cutMass]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · field_simp; ring

end ExperimentLib
