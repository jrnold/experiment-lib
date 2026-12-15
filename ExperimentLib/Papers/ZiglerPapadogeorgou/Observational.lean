/-
Identification under the observational assumptions of §5.2 (Assumptions 1–2) of Zigler &
Papadogeorgou (arXiv:1807.08660v1), on a finite joint law.

A cluster is drawn with a type `ω : Ω` (its covariates `W^k, X^k` and its table of potential
outcomes `Y^k(·)`) together with its treatment vector `z : Z`; `P` is their joint law and
`c : Ω → C` reads off the covariates. Ignorability (Assumption 2, `A^k ⊥ Y^k(·) | W^k, X^k`) is
stated as conditional independence of `z` and `ω` given `c(ω)`:
`P(ω, z) P_C(c ω) = P_Ω(ω) P_{CZ}(c ω, z)` (`Ignorable`). The propensity score is
`f(z | x) = P_{CZ}(x, z)/P_C(x)` (`prop`) and positivity (Assumption 1) is `f(z | c ω) > 0`
where `ω` has positive probability.

* `obs_ipw`: for any weights `G(ω, z)` with positivity where `G ≠ 0`,
  `E[G(ω, A)/f(A | c ω)] = E[∑_z G(ω, z)]`.
* `obs_hatYk`: the cluster IPTW estimator of eq. (15) (one cluster, `T_j = P^k` for every outcome
  unit) has mean `E[Ȳ^k(A_{i*} = a, α)]`, the super-population cluster average potential outcome.
* `jointOf`: a covariate law with an assignment kernel that depends only on the covariates; it is
  ignorable (`jointOf_ignorable`) and its propensity is the kernel (`prop_jointOf`), so the
  hypotheses are satisfiable (see `Witness.lean`).
-/
module

public import ExperimentLib.Papers.ZiglerPapadogeorgou.Estimator
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib
namespace ZP

variable {Ω C Z : Type*} [Fintype Ω] [DecidableEq C] [Fintype Z]
variable (P : FiniteDesign (Ω × Z)) (c : Ω → C)

/-- The [marginal law of the cluster type](goal) `P_Ω(ω)`. -/
noncomputable def pΩ (ω : Ω) : ℝ := ∑ z, P.p (ω, z)

/-- The [joint law of covariates and treatment](goal) `P_{CZ}(x, z)`. -/
noncomputable def pCZ (x : C) (z : Z) : ℝ := ∑ ω, if c ω = x then P.p (ω, z) else 0

/-- The [marginal law of the covariates](goal) `P_C(x)`. -/
noncomputable def pC (x : C) : ℝ := ∑ ω, if c ω = x then pΩ P ω else 0

/-- The [propensity score](goal) `f(z | x) = P_{CZ}(x, z)/P_C(x)`. -/
noncomputable def prop (x : C) (z : Z) : ℝ := pCZ P c x z / pC P c x

/-- **Assumption 2 (ignorability).** [The treatment vector is independent of the cluster type
given the covariates](goal): `P(ω, z) P_C(c ω) = P_Ω(ω) P_{CZ}(c ω, z)`. -/
def Ignorable : Prop := ∀ ω z, P.p (ω, z) * pC P c (c ω) = pΩ P ω * pCZ P c (c ω) z

/-- **Assumption 1 (positivity).** [Every treatment vector has positive propensity](goal) at the
covariates of every cluster type of positive probability. -/
def Positivity : Prop := ∀ ω z, pΩ P ω ≠ 0 → prop P c (c ω) z ≠ 0

/-- [Positivity where the weights are nonzero](goal), for [weights `G`](hyp:G). -/
def PosG (G : Ω → Z → ℝ) : Prop := ∀ ω z, pΩ P ω ≠ 0 → G ω z ≠ 0 → prop P c (c ω) z ≠ 0

omit [DecidableEq C] in
lemma pΩ_nonneg (ω : Ω) : 0 ≤ pΩ P ω := Finset.sum_nonneg fun _ _ => P.p_nonneg _

lemma pC_ge (ω : Ω) : pΩ P ω ≤ pC P c (c ω) := by
  unfold pC
  have := Finset.single_le_sum (f := fun ω' => if c ω' = c ω then pΩ P ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [pΩ_nonneg]) (Finset.mem_univ ω)
  simpa using this

omit [DecidableEq C] in
/-- [The expectation of a function of the cluster type](goal) is its `P_Ω`-average. -/
lemma E_fst (f : Ω → ℝ) : P.E (fun q => f q.1) = ∑ ω, pΩ P ω * f ω := by
  unfold FiniteDesign.E pΩ
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]

/-- **Identification by inverse propensity weighting.** Under [ignorability](hyp:hI) and
[positivity where `G ≠ 0`](hyp:hpos), [`E[G(ω, A)/f(A | c ω)] = E[∑_z G(ω, z)]`](goal). -/
theorem obs_ipw (G : Ω → Z → ℝ) (hI : Ignorable P c) (hpos : PosG P c G) :
    P.E (fun q => G q.1 q.2 / prop P c (c q.1) q.2) = P.E (fun q => ∑ z, G q.1 z) := by
  rw [E_fst P (fun ω => ∑ z, G ω z)]
  unfold FiniteDesign.E
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only
  by_cases hω : pΩ P ω = 0
  · have hp : P.p (ω, z) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ => P.p_nonneg (ω, z'))).1 hω z
        (Finset.mem_univ z)
    simp [hp, hω]
  · by_cases hG : G ω z = 0
    · simp [hG]
    · have hprop := hpos ω z hω hG
      have hC : pC P c (c ω) ≠ 0 :=
        (lt_of_lt_of_le (lt_of_le_of_ne (pΩ_nonneg P ω) (Ne.symm hω)) (pC_ge P c ω)).ne'
      have hCZ : pCZ P c (c ω) z ≠ 0 := by
        intro h; apply hprop; simp [prop, h]
      have := hI ω z
      unfold prop
      field_simp
      linear_combination this

/-- **Assumption 1 gives positivity for any weights.** -/
lemma posG_of_positivity (h : Positivity P c) (G : Ω → Z → ℝ) : PosG P c G :=
  fun ω z hω _ => h ω z hω

/-! ### A covariate law with an assignment kernel -/

/-- The [joint law](goal) of [a cluster-type law `μ`](hyp:μ) and [an assignment kernel `e`
depending only on the covariates](hyp:e): `P(ω, z) = μ(ω) e(c ω)(z)`. -/
noncomputable def jointOf (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) : FiniteDesign (Ω × Z) where
  p q := μ.p q.1 * (e (c q.1)).p q.2
  p_nonneg q := mul_nonneg (μ.p_nonneg _) ((e _).p_nonneg _)
  p_sum := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (e _).p_sum, mul_one]
    exact μ.p_sum

variable {c}

omit [DecidableEq C] in
lemma pΩ_jointOf (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) (ω : Ω) :
    pΩ (jointOf c μ e) ω = μ.p ω := by
  unfold pΩ jointOf; simp_rw [← Finset.mul_sum, (e _).p_sum, mul_one]

lemma pC_jointOf (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) (x : C) :
    pC (jointOf c μ e) c x = ∑ ω, if c ω = x then μ.p ω else 0 := by
  unfold pC; simp_rw [pΩ_jointOf]

lemma pCZ_jointOf (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) (x : C) (z : Z) :
    pCZ (jointOf c μ e) c x z = (∑ ω, if c ω = x then μ.p ω else 0) * (e x).p z := by
  unfold pCZ jointOf
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : c ω = x <;> simp [h]

/-- [A kernel that depends on the cluster only through its covariates is ignorable](goal). -/
theorem jointOf_ignorable (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) :
    Ignorable (jointOf c μ e) c := by
  intro ω z
  rw [pC_jointOf, pCZ_jointOf, pΩ_jointOf]
  simp only [jointOf]
  ring

/-- [The propensity of `jointOf` is the kernel](goal) at [covariates of positive
probability](hyp:hx). -/
theorem prop_jointOf (μ : FiniteDesign Ω) (e : C → FiniteDesign Z) (x : C) (z : Z)
    (hx : pC (jointOf c μ e) c x ≠ 0) : prop (jointOf c μ e) c x z = (e x).p z := by
  unfold prop
  rw [pCZ_jointOf]
  rw [pC_jointOf] at hx ⊢
  field_simp

/-- [Positivity holds for `jointOf`](goal) when [the kernel gives every treatment vector positive
probability](hyp:he). -/
theorem jointOf_positivity (μ : FiniteDesign Ω) (e : C → FiniteDesign Z)
    (he : ∀ x z, (e x).p z ≠ 0) : Positivity (jointOf c μ e) c := by
  intro ω z hω
  have hC : pC (jointOf c μ e) c (c ω) ≠ 0 :=
    (lt_of_lt_of_le (lt_of_le_of_ne (pΩ_nonneg _ ω) (Ne.symm hω)) (pC_ge _ c ω)).ne'
  rw [prop_jointOf μ e _ z hC]
  exact he _ z

/-! ### The cluster IPTW estimator, observationally -/

variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]

omit [Fintype M] in
/-- When [the interference set is all interventional units of the cluster](hyp:hS), [summing a
function of the restriction over treatment vectors sums it over local assignments](goal). -/
lemma sum_res_univ (S : M → Finset N) (j : M) (hS : S j = univ)
    (F : PSIM.Loc S j → ℝ) : ∑ z : N → Bool, F (PSIM.res S j z) = ∑ v, F v := by
  refine Fintype.sum_bijective (PSIM.res S j) ⟨fun z z' h => ?_, fun v => ?_⟩ _ _ fun _ => rfl
  · funext n
    have hn : n ∈ S j := hS ▸ Finset.mem_univ n
    exact congrFun h ⟨n, hn⟩
  · exact ⟨PSIM.ext S j v, by funext x; simp [PSIM.ext, PSIM.res, x.2]⟩

variable (c)

/-- **§5.2, observational form.** For one cluster with [`T_j = P^k` for every outcome
unit](hyp:hS), under [ignorability](hyp:hI) and [positivity](hyp:hpos), [the IPTW estimator of
eq. (15) with the cluster propensity score has mean `E[Ȳ^k(A_{i*} = a, α)]`](goal), the
super-population average of the cluster-level average potential outcome. -/
theorem obs_hatYk (S : M → Finset N) (hS : ∀ j, S j = univ) (P : FiniteDesign (Ω × (N → Bool)))
    (Y : Ω → (j : M) → PSIM.Loc S j → ℝ) (π : Alloc S) (key : (j : M) → ↥(S j)) (a : Bool)
    (hI : Ignorable P c) (hpos : Positivity P c) :
    P.E (fun q => (∑ j, gKey π key a j (PSIM.res S j q.2) * Y q.1 j (PSIM.res S j q.2)
        / prop P c (c q.1) q.2) / (Fintype.card M : ℝ))
      = P.E (fun q => (∑ j, Yi (Y q.1) π j (key j) a) / (Fintype.card M : ℝ)) := by
  have h := obs_ipw P c
    (fun ω z => (∑ j, gKey π key a j (PSIM.res S j z) * Y ω j (PSIM.res S j z))
      / (Fintype.card M : ℝ)) hI (posG_of_positivity P c hpos _)
  have hl : ∀ q : Ω × (N → Bool),
      (∑ j, gKey π key a j (PSIM.res S j q.2) * Y q.1 j (PSIM.res S j q.2)
        / prop P c (c q.1) q.2) / (Fintype.card M : ℝ)
      = (∑ j, gKey π key a j (PSIM.res S j q.2) * Y q.1 j (PSIM.res S j q.2))
        / (Fintype.card M : ℝ) / prop P c (c q.1) q.2 := fun q => by
    rw [← Finset.sum_div]; ring
  simp_rw [hl]
  rw [h]
  refine P.E_congr fun q => ?_
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_res_univ S j (hS j) (fun v => gKey π key a j v * Y q.1 j v)]
  exact sum_gAt_Y (Y q.1) π a j (key j)

end ZP
end ExperimentLib
