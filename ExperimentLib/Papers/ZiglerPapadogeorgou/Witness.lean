/-
Non-vacuity witnesses and the counterexample for Zigler & Papadogeorgou (arXiv:1807.08660v1).

`Clustered`: three power plants and three zip codes in two clusters, `P¹ = {p₀, p₁}`,
`M¹ = {m₀, m₁}` and `P² = {p₂}`, `M² = {m₂}` (Figure 1(b) with one zip code fewer). Each zip code
of the first cluster is affected by two plants; the key plant of `m_j` is `p_j`, so the two zip
codes of the first cluster have different key plants. Under the Bernoulli(1/2) assignment and the
§6 Bernoulli(1/2) allocation:

* the eq. (15)–(16) estimators are unbiased (`unbiased`, `unbiased_DE`);
* eq. (13) differs from eq. (8): with `DE_{(i*,j)} = (1, 1, 0)`, `D̄E^* = 2/3` but
  `K⁻¹ ∑_k DE^{k*} = 1/2` (`DEstar_ne_DEstarK`);
* eq. (14) differs from eq. (9): with outcomes that respond only to the non-key plant, `1/6`
  against `1/8` (`IEstar_ne_IEstarK`);
* the key-associated laws are not implementable (`not_implementable`).

`General`: the Figure 1(c) mapping (overlapping, not partial interference) under Bernoulli(1/2):
the 2025 estimator is unbiased for eq. (8) and for `D̄E_ℳ` (`unbiased_DEstar`, `unbiased_DEbarM`).

`Obs`: one cluster of two plants and two zip codes (each zip code affected by both), two cluster
types, the covariate equal to the type, and a covariate-dependent Bernoulli propensity (1/3 or
2/3): ignorability and positivity hold and eq. (15) identifies `E[Ȳ^k]` (`identified`).
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Bernoulli
public import ExperimentLib.Papers.ZiglerPapadogeorgou.Mapping
public import ExperimentLib.Papers.ZiglerPapadogeorgou.Observational

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

open PSIM (Loc res pi1 cb bern)

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- [Every local assignment is possible under a Bernoulli design](goal) with
[`0 < p < 1`](hyp:hp0,hp1). -/ theorem fullPos_bern {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : M →
Finset N) :
    FullPos (bern p hp0.le hp1.le) S := by
  intro j v
  rw [PSIM.pi1_bern]
  exact Finset.prod_ne_zero_iff.2 fun x _ => (PSIM.cb_pos hp0 hp1 (v x)).ne'

omit [Fintype M] [DecidableEq M] in
/-- [Every treatment vector has positive Bernoulli probability](goal) when
[`0 < p < 1`](hyp:hp0,hp1). -/ theorem bern_p_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (z : N →
Bool) :
    (bern p hp0.le hp1.le).p z ≠ 0 := by
  simp only [bern, bernoulliDesign, prodDesign_p, coinDesign]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by
    cases z i
    · simp only [Bool.cond_false]; linarith
    · simp only [Bool.cond_true]; linarith

omit [Fintype N] [Fintype M] [DecidableEq M] in
/-- With [outcome `c_j` when the key unit is treated and `0` otherwise](hyp:Y) and [a probability
allocation](hyp:hπ), [the key-associated direct effect is `c_j`](goal). -/
theorem DEij_keyInd {S : M → Finset N} (π : Alloc S) (hπ : IsProb π) (key : (j : M) → ↥(S j))
    (c : M → ℝ) (j : M) :
    DEij (fun j v => if v (key j) then c j else 0) π j (key j) = c j := by
  unfold DEij Yi
  simp only [ins_self, ↓reduceIte, Bool.false_eq_true, zero_mul, Finset.sum_const_zero,
    sub_zero]
  rw [← Finset.mul_sum, hπ j (key j) true, mul_one]

namespace Clustered

/-- Plant clusters `(0, 0, 1)`. -/
def cP : Fin 3 → Fin 2 := ![0, 0, 1]
/-- Zip-code clusters `(0, 0, 1)`. -/
def cM : Fin 3 → Fin 2 := ![0, 0, 1]
/-- The block (partial-interference) mapping. -/
abbrev S : Fin 3 → Finset (Fin 3) := iset (blockMap cP cM)

/-- The key plant of zip code `m_j` is `p_j`. -/
def key : (j : Fin 3) → ↥(S j) := fun j => ⟨j, by fin_cases j <;> decide⟩

/-- The Bernoulli(1/2) assignment. -/
noncomputable def D : FiniteDesign (Fin 3 → Bool) := bern (1 / 2) (by norm_num) (by norm_num)

/-- The §6 allocation with `α = 1/2`. -/
noncomputable def π : Alloc S := bernAlloc (1 / 2)

/-- [Partial interference with real interference](goal): `T₀ = T₁ = {p₀, p₁}`, `T₂ = {p₂}`,
the sets are equal or disjoint, and the key plants of `m₀` and `m₁` differ. -/
theorem structure_ : S 0 = {0, 1} ∧ S 1 = {0, 1} ∧ S 2 = {2} ∧ EqOrDisjoint S ∧
    (key 0).1 ≠ (key 1).1 :=
  ⟨by decide, by decide, by decide, blockMap_eqOrDisjoint cP cM, by decide⟩

lemma fullPos : FullPos D S := fullPos_bern (by norm_num) (by norm_num) S

/-- **Eqs. (15)–(16) are unbiased here.** -/
theorem unbiased (Y : (j : Fin 3) → Loc S j → ℝ) (a : Bool) (k : Fin 2) :
    D.E (hatYk D S π key cM Y a k) = Ybark Y π key cM a k ∧
      D.E (hatYpop D S π key cM Y a) = Ybarpop Y π key cM a :=
  ⟨E_hatYk D Y π key cM a (pos_of_fullPos D S fullPos _) k,
    E_hatYpop D Y π key cM a (pos_of_fullPos D S fullPos _)⟩

/-- **The direct-effect estimator is unbiased for eq. (13).** -/
theorem unbiased_DE (Y : (j : Fin 3) → Loc S j → ℝ) :
    D.E (fun z => hatYpop D S π key cM Y true z - hatYpop D S π key cM Y false z)
      = DEstarK Y π key cM :=
  E_hatDEstarK D Y π key cM (pos_of_fullPos D S fullPos _) (pos_of_fullPos D S fullPos _)

/-- Outcomes with `DE_{(i*,j)} = (1, 1, 0)`. -/
noncomputable def Y0 : (j : Fin 3) → Loc S j → ℝ :=
  fun j v => if v (key j) then (![1, 1, 0] : Fin 3 → ℝ) j else 0

lemma Mk0 : Mk cM 0 = {0, 1} := by decide
lemma Mk1 : Mk cM 1 = {2} := by decide

/-- **Eq. (13) is not eq. (8) with unequal cluster sizes** (counterexample to the text's "can be
constructed" for unequal sizes). [`D̄E^*(α) = 2/3` while
`K⁻¹ ∑_k DE^{k*}(α) = 1/2`](goal). -/
theorem DEstar_ne_DEstarK :
    DEstar key Y0 π = 2 / 3 ∧ DEstarK Y0 π key cM = 1 / 2 := by
  have hDE : ∀ j, DEij Y0 π j (key j) = (![1, 1, 0] : Fin 3 → ℝ) j :=
    DEij_keyInd π (bernAlloc_isProb _) key _
  refine ⟨?_, ?_⟩
  · unfold DEstar
    simp only [hDE, Fin.sum_univ_three]
    norm_num
  · unfold DEstarK
    simp only [DEk_eq, hDE, Fin.sum_univ_two, Mk0, Mk1]
    rw [Finset.sum_pair (by decide), Finset.sum_singleton]
    norm_num

/-- The non-key plant of `m₀` and `m₁` (and the only plant of `m₂`). -/
def oth : (j : Fin 3) → ↥(S j) := fun j => ⟨(![1, 0, 2] : Fin 3 → Fin 3) j, by
  fin_cases j <;> decide⟩

/-- Pure spillover outcomes: `m₀` and `m₁` respond only to their non-key plant, `m₂` to nothing. -/
noncomputable def Y1 : (j : Fin 3) → Loc S j → ℝ :=
  fun j v => if j = 2 then 0 else if v (oth j) then 1 else 0

lemma Yi_Y1 (α : ℝ) (a : Bool) (j : Fin 3) :
    Yi Y1 (bernAlloc α) j (key j) a = if j = 2 then 0 else α := by
  by_cases hj : j = 2
  · simp [Yi, Y1, hj]
  · have hne : oth j ≠ key j := by
      revert hj; fin_cases j <;> decide
    unfold Yi bernAlloc Y1
    simp only [hj, ite_false, ins_ne (key j) a _ (oth j) hne]
    calc _ = ∑ s : Oth S j (key j) → Bool,
          (∏ k, cb α (s k)) * (if s ⟨oth j, hne⟩ = true then 1 else 0) :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ = α := by rw [sum_prod_cb_ind]; simp [cb]

/-- **Eq. (14) is not eq. (9) with unequal cluster sizes** (counterexample to the text's "can be
constructed" for unequal sizes). On clusters of two and one zip codes, with Bernoulli allocations
at `α = 1/2` and `α' = 1/4`, [eq. (9) is `1/6` while eq. (14) is `1/8`](goal). -/
theorem IEstar_ne_IEstarK (a : Bool) :
    IEstar key Y1 (bernAlloc (1 / 2)) (bernAlloc (1 / 4)) a = 1 / 6 ∧
      IEstarK Y1 (bernAlloc (1 / 2)) (bernAlloc (1 / 4)) key cM a = 1 / 8 := by
  refine ⟨?_, ?_⟩
  · unfold IEstar
    simp only [IEij, Yi_Y1, Fin.sum_univ_three]
    norm_num
  · unfold IEstarK
    simp only [IEk_eq, IEij, Yi_Y1, Fin.sum_univ_two, Mk0, Mk1]
    rw [Finset.sum_pair (by decide), Finset.sum_singleton]
    norm_num

/-- **The key-associated laws are not implementable** (`m₀` fixes `p₀`, `m₁` randomizes it). -/
theorem not_implementable (a : Bool) : ¬ PSIM.Implementable S (gKey π key a) :=
  not_implementable_bern (by norm_num) (by norm_num) key a 0 1 0 (by decide) (by decide) rfl
    (by decide)

end Clustered

namespace General

/-- The key plants `(p₀, p₁, p₁, p₂)` for the Figure 1(c) mapping. -/
def key : (j : Fin 4) → ↥(iset Tc j) := fun j => ⟨(![0, 1, 1, 2] : Fin 4 → Fin 3) j, by
  fin_cases j <;> decide⟩

/-- **General interference (Figure 1(c)).** Under Bernoulli(1/2) and the Bernoulli(1/2)
allocation, [the 2025 estimator is unbiased for eq. (8)](goal). -/
theorem unbiased_DEstar (Y : (j : Fin 4) → Loc (iset Tc) j → ℝ) :
    (bern (1 / 2) (by norm_num) (by norm_num)).E (fun z =>
        PSIM.hatY (bern (1 / 2) (by norm_num) (by norm_num)) (iset Tc)
          (gKey (bernAlloc (1 / 2)) key true) Y z
        - PSIM.hatY (bern (1 / 2) (by norm_num) (by norm_num)) (iset Tc)
          (gKey (bernAlloc (1 / 2)) key false) Y z)
      = DEstar key Y (bernAlloc (1 / 2)) :=
  E_hatY_DEstar _ Y _ key
    (pos_of_fullPos _ _ (fullPos_bern (p := 1 / 2) (by norm_num) (by norm_num) _) _)
    (pos_of_fullPos _ _ (fullPos_bern (p := 1 / 2) (by norm_num) (by norm_num) _) _)

/-- [The 2025 estimator with `ℳ`-indexed weights is unbiased for `D̄E_ℳ`](goal) on Figure 1(c). -/
theorem unbiased_DEbarM (Y : (j : Fin 4) → Loc (iset Tc) j → ℝ) :
    (bern (1 / 2) (by norm_num) (by norm_num)).E (fun z =>
        PSIM.hatY (bern (1 / 2) (by norm_num) (by norm_num)) (iset Tc)
          (gAvg (bernAlloc (1 / 2)) true) Y z
        - PSIM.hatY (bern (1 / 2) (by norm_num) (by norm_num)) (iset Tc)
          (gAvg (bernAlloc (1 / 2)) false) Y z)
      = DEbarM Y (bernAlloc (1 / 2)) :=
  E_hatY_DEbarM _ Y _ (fullPos_bern (p := 1 / 2) (by norm_num) (by norm_num) _)

end General

namespace Obs

/-- One cluster: every zip code is affected by both plants. -/
abbrev S : Fin 2 → Finset (Fin 2) := fun _ => univ

/-- The key plant of `m_j` is `p_j`. -/
def key : (j : Fin 2) → ↥(S j) := fun j => ⟨j, Finset.mem_univ j⟩

/-- Two equally likely cluster types. -/
noncomputable def μ : FiniteDesign Bool := coinDesign (1 / 2) (by norm_num) (by norm_num)

/-- The propensity depends on the covariate: Bernoulli(1/3) or Bernoulli(2/3). -/
noncomputable def e1 : FiniteDesign (Fin 2 → Bool) := bern (1 / 3) (by norm_num) (by norm_num)

/-- Bernoulli(2/3). -/
noncomputable def e2 : FiniteDesign (Fin 2 → Bool) := bern (2 / 3) (by norm_num) (by norm_num)

/-- The covariate-dependent kernel. -/
noncomputable def e : Bool → FiniteDesign (Fin 2 → Bool) := fun x => if x then e1 else e2

/-- The joint law, with the covariate equal to the type. -/
noncomputable def P : FiniteDesign (Bool × (Fin 2 → Bool)) := jointOf id μ e

lemma e_ne_zero (x : Bool) (z : Fin 2 → Bool) : (e x).p z ≠ 0 := by
  cases x
  · exact bern_p_ne_zero (p := 2 / 3) (by norm_num) (by norm_num) z
  · exact bern_p_ne_zero (p := 1 / 3) (by norm_num) (by norm_num) z

/-- [Ignorability and positivity hold, and the propensity is the covariate-dependent
kernel](goal). -/
theorem assumptions : Ignorable P id ∧ Positivity P id ∧
    ∀ x z, prop P id x z = (e x).p z := by
  refine ⟨jointOf_ignorable μ e, jointOf_positivity μ e e_ne_zero, fun x z => ?_⟩
  refine prop_jointOf μ e x z ?_
  rw [pC_jointOf]
  cases x <;> norm_num [μ, coinDesign]

/-- **Eq. (15) identifies `E[Ȳ^k]`** in this observational cluster. -/
theorem identified (Y : Bool → (j : Fin 2) → Loc S j → ℝ) (a : Bool) :
    P.E (fun q => (∑ j, gKey (bernAlloc (1 / 2)) key a j (res S j q.2) * Y q.1 j (res S j q.2)
        / prop P id (id q.1) q.2) / (Fintype.card (Fin 2) : ℝ))
      = P.E (fun q => (∑ j, Yi (Y q.1) (bernAlloc (1 / 2)) j (key j) a)
        / (Fintype.card (Fin 2) : ℝ)) :=
  obs_hatYk id S (fun _ => rfl) P Y _ key a assumptions.1 assumptions.2.1

end Obs

end ZP
end ExperimentLib
