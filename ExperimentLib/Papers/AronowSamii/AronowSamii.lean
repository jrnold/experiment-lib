/-
M16b: Aronow & Samii (2017), "Estimating average causal effects under general interference,
with application to a social network experiment", Ann. Appl. Stat. 11(4), 1912–1947
(doi:10.1214/16-aoas1005, arXiv:1305.6156), §§4–6.

Causalean formalizes most of §§3–6 (`Causalean.Experimentation.DesignBased`,
`Causalean.Experimentation.ExposureMappingInterference`): Lemma 4.1 and Proposition 4.2
(`E_htTotal`, `Var_htTotal`, `E_htEffect`, `Cov_htTotal`), and in §5 Lemma 5.1 (`E_htVarEst`),
Propositions 5.1–5.6 (`E_htVarEst_eq_addBias`, `E_htVarEst_add_htA2_ge`, `E_htCovEst_le`,
`E_htCovEst_eq_of_noEffect`, `E_htCovEstA_le`, `E_htEffectVarEstA_ge`). They are checked against
the paper in `docs/notes/aronow-samii-proof-check.md`; this file adds what is missing.

* **§4 collected** under the paper's numbering: `E_htTotal_and_Var_htTotal`,
  `E_Var_htEffect_and_Cov_htTotal` (Causalean labels it 4.4), and eq. (5) as a standalone identity
  (`Var_htEffect`).
* **Exact biases of the §5 estimators** (the paper only gives inequalities).
  `E_htA2`; `E_htVarEst_add_htA2`: `E[V̂ + Â₂] = Var + ∑_{πᵢⱼ=0, i≠j} (yᵢ + yⱼ)²/2`;
  `E_htCovEstA`: `E[Ĉov_A] = Cov − ∑_{πᵢⱼ(k,l)=0} (yᵢ(d_k) − yⱼ(d_l))²/2` (all `i, j`, including
  `i = j`); `E_htEffectVarEstA`: the bias of the effect-variance estimator (eq. (11)) is `1/N²`
  times the sum of the three. Consequences: `E_htVarEst_add_htA2_eq_iff` (unbiased iff
  `yᵢ + yⱼ = 0` on every zero pair) and `E_htCovEstA_eq_iff` (unbiased iff `yᵢ(d_k) = yⱼ(d_l)` on
  every zero pair). `E_htCovEst_eq_iff` sharpens Proposition 5.4 to an iff
  (`htCovEstA_eq_htCovEst`: with positive off-diagonal cross probabilities `Ĉov_A = Ĉov`).
  In particular Proposition 5.4's no-effect condition makes `Ĉov` unbiased
  only because its zero pairs are the diagonal; for `Ĉov_A` with off-diagonal zero pairs no
  effect is not enough (`htCovEstA_noEffect_biased`).
* **`IsConservativeVarEst`** (Causalean's predicate `Var X ≤ E V̂`): the Young-corrected
  estimators satisfy it, `isConservative_htVarEst_add_htA2` (Prop. 5.2) and
  `isConservative_htEffectVarEstA` (Prop. 5.6); `chebyshev_htEffect` turns this into the
  finite-sample bound `Pr(|τ̂ − τ| ≥ ε) ≤ E V̂/ε²`.
* **Proposition 6.1 for the contrast** (`htEffect_consistent_of_bounded_dep`), under the paper's
  Conditions 3 and 4 as stated: `|yᵢ(d)| ≤ c₁`, `1/πᵢ(d) ≤ c₂`, and `∑ᵢ ∑ⱼ gᵢⱼ = o(N²)` with
  `gᵢⱼ = 0` iff `Dᵢ ⫫ Dⱼ` (`gAS`). Causalean proves the one-exposure mean version with a
  covariance-based indicator; `gdep_le_gAS` connects the two.
* **Condition 5 as printed is vacuous** (`literalDep_of_refl`): the §6.2 definition of the
  dependency indicator `h` says a pair of disjoint sets is independent when no `h`-edge leaves
  one set *without landing in the other*. Any reflexive `h` (in particular `h = 1[i = j]`,
  `m = 1`) satisfies it for every design, because a nonempty set always has the self-edge
  `(i, i)` leaving it. The intended condition is the usual dependency graph (no edge *between*
  the sets). `docs/notes/aronow-samii-proof-check.md` gives a design where Proposition 6.2's
  conclusion fails under the literal reading.
-/
module

public import Causalean.Experimentation.DesignBased.InProb
public import ExperimentLib.Core.Exposure.ExposureMapping
public import Causalean.Experimentation.ExposureMappingInterference.Variance.Conservative
public import Causalean.Experimentation.ExposureMappingInterference.Asymptotics.Consistency
public import Causalean.Experimentation.DesignBased.Variance.Conservative

@[expose] public section

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased
open Causalean.Experimentation.ExposureMappingInterference

namespace ExperimentLib

/-! ### §4: Lemma 4.1 and Proposition 4.2, collected from Causalean -/

section Sec4

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)

omit [DecidableEq ι] in
/-- **Eq. (5).** [`Var τ̂(d_k, d_l) = (1/N²){Var ŷᵀ(d_k) + Var ŷᵀ(d_l) − 2 Cov(ŷᵀ(d_k),
ŷᵀ(d_l))}`](goal), for any design and exposure mapping. -/
theorem Var_htEffect (dk dl : Δ) :
    D.Var (htEffect D y f θ dk dl)
      = (D.Var (htTotal D y f θ dk) + D.Var (htTotal D y f θ dl)
          - 2 * D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)) / (Fintype.card ι : ℝ) ^ 2 := by
  rw [D.Var_congr (Y := fun z => (Fintype.card ι : ℝ)⁻¹ * (htTotal D y f θ dk z
      - htTotal D y f θ dl z)) fun z => by unfold htEffect htMean; ring,
    FiniteDesign.Var_const_mul, FiniteDesign.Var_sub, div_eq_inv_mul, inv_pow]

/-- **Aronow & Samii, Lemma 4.1.** For [nonzero exposure probabilities](hyp:hpos), [`ŷᵀ(d)` is
unbiased for `yᵀ(d)` and its variance is eq. (2)](goal),
`∑ᵢ πᵢ(1 − πᵢ)(yᵢ/πᵢ)² + ∑ᵢ ∑_{j≠i} (πᵢⱼ − πᵢπⱼ)(yᵢ/πᵢ)(yⱼ/πⱼ)`. (Causalean's `E_htTotal`,
`Var_htTotal`; the variance identity needs no positivity.) -/
theorem E_htTotal_and_Var_htTotal (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (htTotal D y f θ d) = ∑ i, y i d ∧
    D.Var (htTotal D y f θ d)
      = (∑ i, prop D f θ i d * (1 - prop D f θ i d) * (y i d / prop D f θ i d) ^ 2)
        + ∑ i, ∑ j ∈ Finset.univ.erase i,
            (propPairSame D f θ i j d - prop D f θ i d * prop D f θ j d)
              * ((y i d / prop D f θ i d) * (y j d / prop D f θ j d)) :=
  ⟨E_htTotal D y f θ d hpos, Var_htTotal D y f θ d⟩

/-- **Aronow & Samii, Proposition 4.2.** For [distinct exposures](hyp:hne) with [nonzero
exposure probabilities](hyp:hk,hl), [`τ̂(d_k, d_l)` is unbiased (eq. (4)), its variance is eq. (5),
and the covariance of the totals is eq. (6)](goal),
`∑ᵢ ∑_{j≠i} (yᵢ(d_k)/πᵢ(d_k))(yⱼ(d_l)/πⱼ(d_l))[πᵢⱼ(d_k, d_l) − πᵢ(d_k)πⱼ(d_l)] − ∑ᵢ yᵢ(d_k)yᵢ(d_l)`.
(Causalean's `E_htEffect`, `Cov_htTotal`, which call this "Proposition 4.4".) -/
theorem E_Var_htEffect_and_Cov_htTotal (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (htEffect D y f θ dk dl) = tauTrue y dk dl ∧
    D.Var (htEffect D y f θ dk dl)
      = (D.Var (htTotal D y f θ dk) + D.Var (htTotal D y f θ dl)
          - 2 * D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)) / (Fintype.card ι : ℝ) ^ 2 ∧
    D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)
      = (∑ i, ∑ j ∈ Finset.univ.erase i,
            (propPairCross D f θ i j dk dl - prop D f θ i dk * prop D f θ j dl)
              * ((y i dk / prop D f θ i dk) * (y j dl / prop D f θ j dl)))
        - ∑ i, y i dk * y i dl :=
  ⟨E_htEffect D y f θ dk dl hk hl, Var_htEffect D y f θ dk dl,
    Cov_htTotal D y f θ dk dl hne hk hl⟩

end Sec4

/-! ### §5: exact biases of the variance estimators -/

section Bias

variable {Ω : Type*} [Fintype Ω] {ι Θ Δ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Δ]
  (D : FiniteDesign Ω) (y : ι → Δ → ℝ) (f : Ω → Θ → Δ) (θ : ι → Θ)

omit [Fintype ι] [DecidableEq ι] in
/-- `E[1(Dᵢ = d) Yᵢ²/(2πᵢ(d))] = yᵢ(d)²/2`. -/
lemma E_youngTerm (i : ι) (d : Δ) (hπ : prop D f θ i d ≠ 0) :
    D.E (fun z => expoInd f θ i d z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i d))
      = y i d ^ 2 / 2 := by
  rw [D.E_congr (Y := fun z => (y i d ^ 2 / (2 * prop D f θ i d)) * expoInd f θ i d z)
    fun z => by rw [expoInd_mul_Yobs_sq]; ring, D.E_const_mul, E_expoInd]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
/-- `E[1(Dᵢ = d_k) 1(Dⱼ = d_l) Yᵢ Yⱼ] = yᵢ(d_k) yⱼ(d_l) πᵢⱼ(d_k, d_l)`. -/
lemma E_crossTerm (i j : ι) (dk dl : Δ) :
    D.E (fun z => expoInd f θ i dk z * expoInd f θ j dl z * Yobs y f θ i z * Yobs y f θ j z)
      = y i dk * y j dl * propPairCross D f θ i j dk dl := by
  rw [D.E_congr (Y := fun z => (y i dk * y j dl) * (expoInd f θ i dk z * expoInd f θ j dl z))
    fun z => ?_, D.E_const_mul]
  · rfl
  · unfold expoInd FiniteDesign.ind Yobs
    by_cases h1 : expo f θ i z = dk <;> by_cases h2 : expo f θ j z = dl <;> simp [h1, h2]

/-- The expectation of the Young correction `Â₂(d)`: for [nonzero exposure
probabilities](hyp:hpos), [`E Â₂(d) = ∑ᵢ ∑_{j ≠ i, πᵢⱼ(d) = 0} (yᵢ(d)² + yⱼ(d)²)/2`](goal). -/
theorem E_htA2 (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (htA2 D y f θ d)
      = ∑ i, ∑ j ∈ Finset.univ.erase i,
          (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0)
            * (y i d ^ 2 / 2 + y j d ^ 2 / 2) := by
  unfold htA2
  rw [D.E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D.E_const_mul, D.E_add, E_youngTerm D y f θ i d (hpos i),
    E_youngTerm D y f θ j d (hpos j)]

/-- **Proposition 5.2, exact.** For [nonzero exposure probabilities](hyp:hpos), [`E[V̂ + Â₂] =
Var ŷᵀ(d) + ∑ᵢ ∑_{j ≠ i, πᵢⱼ(d) = 0} (yᵢ(d) + yⱼ(d))²/2`](goal). The paper's `A + E Â₂` is this
sum of squares, so the estimator is conservative. -/
theorem E_htVarEst_add_htA2 (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (fun z => htVarEst D y f θ d z + htA2 D y f θ d z)
      = D.Var (htTotal D y f θ d)
        + ∑ i, ∑ j ∈ Finset.univ.erase i,
            (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0) * (y i d + y j d) ^ 2 / 2 := by
  rw [D.E_add, E_htVarEst_eq_addBias D y f θ d hpos, E_htA2 D y f θ d hpos, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `V̂ + Â₂` is [unbiased](goal) iff [`yᵢ(d) + yⱼ(d) = 0` for every pair `i ≠ j` with
`πᵢⱼ(d) = 0`](hyp:). -/
theorem E_htVarEst_add_htA2_eq_iff (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.E (fun z => htVarEst D y f θ d z + htA2 D y f θ d z) = D.Var (htTotal D y f θ d)
      ↔ ∀ i j, i ≠ j → propPairSame D f θ i j d = 0 → y i d + y j d = 0 := by
  rw [E_htVarEst_add_htA2 D y f θ d hpos, add_eq_left]
  have hnn : ∀ i j, 0 ≤ (if propPairSame D f θ i j d = 0 then (1 : ℝ) else 0)
      * (y i d + y j d) ^ 2 / 2 := fun i j => by split_ifs <;> positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j]
  refine ⟨fun h j hij hz => ?_, fun h j hj => ?_⟩
  · have := h j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    rw [if_pos hz] at this
    nlinarith [sq_nonneg (y i d + y j d)]
  · by_cases hz : propPairSame D f θ i j d = 0
    · rw [if_pos hz, h j (Ne.symm (Finset.mem_erase.mp hj).1) hz]; ring
    · rw [if_neg hz]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- The first (Horvitz–Thompson) part of `Ĉov_A` has expectation equal to the identified part of
the covariance: pairs with `πᵢⱼ(d_k, d_l) = 0` drop out. -/
lemma E_htCovEstA_first (dk dl : Δ) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) (i j : ι) :
    D.E (fun z => expoInd f θ i dk z * expoInd f θ j dl z
        * ((propPairCross D f θ i j dk dl - prop D f θ i dk * prop D f θ j dl)
            / propPairCross D f θ i j dk dl)
        * ((Yobs y f θ i z / prop D f θ i dk) * (Yobs y f θ j z / prop D f θ j dl)))
      = (propPairCross D f θ i j dk dl - prop D f θ i dk * prop D f θ j dl)
          * ((y i dk / prop D f θ i dk) * (y j dl / prop D f θ j dl))
        + (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0) * (y i dk * y j dl) := by
  set c := (propPairCross D f θ i j dk dl - prop D f θ i dk * prop D f θ j dl)
    / propPairCross D f θ i j dk dl
  rw [D.E_congr (Y := fun z => (c * ((prop D f θ i dk)⁻¹ * (prop D f θ j dl)⁻¹))
      * (expoInd f θ i dk z * expoInd f θ j dl z * Yobs y f θ i z * Yobs y f θ j z))
    fun z => by rw [div_eq_mul_inv (Yobs y f θ i z), div_eq_mul_inv (Yobs y f θ j z)]; ring,
    D.E_const_mul, E_crossTerm]
  have hi := hk i
  have hj := hl j
  by_cases hz : propPairCross D f θ i j dk dl = 0
  · simp only [c, hz, if_true, div_zero, zero_mul, mul_zero, zero_sub]
    field_simp
    ring
  · simp only [c, hz, if_false]
    field_simp
    ring

/-- **Proposition 5.5, exact.** For [distinct exposures](hyp:hne) with [nonzero exposure
probabilities](hyp:hk,hl), [`E Ĉov_A = Cov(ŷᵀ(d_k), ŷᵀ(d_l)) − ∑ᵢ ∑ⱼ 1[πᵢⱼ(d_k, d_l) = 0]
(yᵢ(d_k) − yⱼ(d_l))²/2`](goal), the sum running over all `i, j` (the diagonal is always a zero
pair). -/
theorem E_htCovEstA (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (htCovEstA D y f θ dk dl)
      = D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)
        - ∑ i, ∑ j, (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
            * (y i dk - y j dl) ^ 2 / 2 := by
  rw [Cov_htTotal D y f θ dk dl hne hk hl]
  unfold htCovEstA
  rw [D.E_sub, D.E_sum, D.E_sum]
  simp_rw [D.E_sum]
  simp only [E_htCovEstA_first D y f θ dk dl hk hl]
  have hsq : ∀ i j, D.E (fun z => (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
      * (expoInd f θ i dk z * (Yobs y f θ i z) ^ 2 / (2 * prop D f θ i dk)
          + expoInd f θ j dl z * (Yobs y f θ j z) ^ 2 / (2 * prop D f θ j dl)))
      = (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
          * (y i dk ^ 2 / 2 + y j dl ^ 2 / 2) := fun i j => by
    rw [D.E_const_mul, D.E_add, E_youngTerm D y f θ i dk (hk i),
      E_youngTerm D y f θ j dl (hl j)]
  simp only [hsq]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
      * (y i dk - y j dl) ^ 2 / 2) (Finset.mem_univ i),
    Finset.sum_add_distrib, propPairCross_self_of_ne D f θ i hne]
  have hdiff : ∑ j ∈ Finset.univ.erase i,
      (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0) * (y i dk ^ 2 / 2 + y j dl ^ 2 / 2)
      = ∑ j ∈ Finset.univ.erase i,
          (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0) * (y i dk - y j dl) ^ 2 / 2
        + ∑ j ∈ Finset.univ.erase i,
          (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0) * (y i dk * y j dl) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  simp only [if_true]
  ring

/-- `Ĉov_A` is [unbiased](goal) iff [`yᵢ(d_k) = yⱼ(d_l)` on every zero pair
`πᵢⱼ(d_k, d_l) = 0`, including `i = j`](hyp:). -/
theorem E_htCovEstA_eq_iff (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (htCovEstA D y f θ dk dl) = D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)
      ↔ ∀ i j, propPairCross D f θ i j dk dl = 0 → y i dk = y j dl := by
  rw [E_htCovEstA D y f θ dk dl hne hk hl, sub_eq_self]
  have hnn : ∀ i j, 0 ≤ (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
      * (y i dk - y j dl) ^ 2 / 2 := fun i j => by split_ifs <;> positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j => ⟨fun h hz => ?_, fun h => ?_⟩
  · rw [if_pos hz] at h
    nlinarith [sq_nonneg (y i dk - y j dl)]
  · by_cases hz : propPairCross D f θ i j dk dl = 0
    · rw [if_pos hz, h hz]; ring
    · rw [if_neg hz]; ring

/-- When [every off-diagonal cross probability is positive](hyp:hjc), the general estimator
`Ĉov_A` (eq. (10)) [is the estimator `Ĉov` of eq. (8)](goal): the only zero pairs are the
diagonal ones. -/
theorem htCovEstA_eq_htCovEst (dk dl : Δ) (hne : dk ≠ dl)
    (hjc : ∀ i j, i ≠ j → propPairCross D f θ i j dk dl ≠ 0) :
    htCovEstA D y f θ dk dl = htCovEst D y f θ dk dl := by
  funext z
  unfold htCovEstA htCovEst
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg (hjc i j (Ne.symm hji)), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), if_pos (propPairCross_self_of_ne D f θ i hne),
    one_mul]

/-- **Proposition 5.4, sharpened.** When [every off-diagonal cross probability is
positive](hyp:hjc), `Ĉov` is [unbiased](goal) *iff* [`yᵢ(d_k) = yᵢ(d_l)` for every
unit](hyp:); the paper states only the "if" direction. -/
theorem E_htCovEst_eq_iff (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0)
    (hjc : ∀ i j, i ≠ j → propPairCross D f θ i j dk dl ≠ 0) :
    D.E (htCovEst D y f θ dk dl) = D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)
      ↔ ∀ i, y i dk = y i dl := by
  rw [← htCovEstA_eq_htCovEst D y f θ dk dl hne hjc, E_htCovEstA_eq_iff D y f θ dk dl hne hk hl]
  refine ⟨fun h i => h i i (propPairCross_self_of_ne D f θ i hne), fun h i j hz => ?_⟩
  by_cases hij : i = j
  · subst hij; exact h i
  · exact absurd hz (hjc i j hij)

/-- **Proposition 5.6, exact.** For [distinct exposures](hyp:hne) with [nonzero exposure
probabilities](hyp:hk,hl), [the bias of the effect-variance estimator (eq. (11))](goal) is
`(1/N²)[∑_{i≠j, πᵢⱼ(d_k)=0} (yᵢ(d_k) + yⱼ(d_k))²/2 + ∑_{i≠j, πᵢⱼ(d_l)=0} (yᵢ(d_l) + yⱼ(d_l))²/2
+ ∑_{i,j, πᵢⱼ(d_k,d_l)=0} (yᵢ(d_k) − yⱼ(d_l))²]`. -/
theorem E_htEffectVarEstA (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.E (htEffectVarEstA D y f θ dk dl)
      = D.Var (htEffect D y f θ dk dl)
        + ((∑ i, ∑ j ∈ Finset.univ.erase i,
              (if propPairSame D f θ i j dk = 0 then (1 : ℝ) else 0) * (y i dk + y j dk) ^ 2 / 2)
          + (∑ i, ∑ j ∈ Finset.univ.erase i,
              (if propPairSame D f θ i j dl = 0 then (1 : ℝ) else 0) * (y i dl + y j dl) ^ 2 / 2)
          + 2 * ∑ i, ∑ j, (if propPairCross D f θ i j dk dl = 0 then (1 : ℝ) else 0)
              * (y i dk - y j dl) ^ 2 / 2) / (Fintype.card ι : ℝ) ^ 2 := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hVar : D.Var (htEffect D y f θ dk dl)
      = N⁻¹ ^ 2 * (D.Var (htTotal D y f θ dk) + D.Var (htTotal D y f θ dl)
          - 2 * D.Cov (htTotal D y f θ dk) (htTotal D y f θ dl)) := by
    rw [D.Var_congr (Y := fun z => N⁻¹ * (htTotal D y f θ dk z - htTotal D y f θ dl z))
        (fun z => by unfold htEffect htMean; rw [div_eq_mul_inv, div_eq_mul_inv]; ring)]
    rw [FiniteDesign.Var_const_mul, FiniteDesign.Var_sub]
  have hE : D.E (htEffectVarEstA D y f θ dk dl)
      = N⁻¹ ^ 2 * (D.E (fun z => htVarEst D y f θ dk z + htA2 D y f θ dk z)
          + D.E (fun z => htVarEst D y f θ dl z + htA2 D y f θ dl z)
          - 2 * D.E (htCovEstA D y f θ dk dl)) := by
    rw [D.E_congr (Y := fun z => N⁻¹ ^ 2 *
        ((htVarEst D y f θ dk z + htA2 D y f θ dk z)
          + (htVarEst D y f θ dl z + htA2 D y f θ dl z) - 2 * htCovEstA D y f θ dk dl z))
        (fun z => by unfold htEffectVarEstA; rw [div_eq_mul_inv, mul_comm, ← hN]; ring)]
    rw [D.E_const_mul]
    congr 1
    rw [D.E_sub, D.E_add, D.E_const_mul]
  rw [hE, hVar, E_htVarEst_add_htA2 D y f θ dk hk, E_htVarEst_add_htA2 D y f θ dl hl,
    E_htCovEstA D y f θ dk dl hne hk hl, div_eq_inv_mul, inv_pow]
  ring

/-! #### Conservativeness in the sense of `FiniteDesign.IsConservativeVarEst` -/

/-- **Proposition 5.2 as `IsConservativeVarEst`.** For [nonzero exposure
probabilities](hyp:hpos), [`V̂ + Â₂` is a conservative variance estimator for `ŷᵀ(d)`](goal),
with bias `∑_{i≠j, πᵢⱼ(d)=0} (yᵢ + yⱼ)²/2`. -/
theorem isConservative_htVarEst_add_htA2 (d : Δ) (hpos : ∀ i, prop D f θ i d ≠ 0) :
    D.IsConservativeVarEst (fun z => htVarEst D y f θ d z + htA2 D y f θ d z)
      (htTotal D y f θ d) :=
  D.isConservativeVarEst_of_E_eq_add
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
    (E_htVarEst_add_htA2 D y f θ d hpos)

/-- **Proposition 5.6 as `IsConservativeVarEst`.** For [distinct exposures](hyp:hne) with
[nonzero exposure probabilities](hyp:hk,hl), [the effect-variance estimator (eq. (11)) is a
conservative variance estimator for `τ̂(d_k, d_l)`](goal), with the bias of
`E_htEffectVarEstA`. -/
theorem isConservative_htEffectVarEstA (dk dl : Δ) (hne : dk ≠ dl)
    (hk : ∀ i, prop D f θ i dk ≠ 0) (hl : ∀ i, prop D f θ i dl ≠ 0) :
    D.IsConservativeVarEst (htEffectVarEstA D y f θ dk dl) (htEffect D y f θ dk dl) :=
  D.isConservativeVarEst_of_E_eq_add
    (div_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity))
      (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)))
      (sq_nonneg _))
    (E_htEffectVarEstA D y f θ dk dl hne hk hl)

/-- **A finite-sample guarantee from the conservative estimator.** For [distinct
exposures](hyp:hne) with [nonzero exposure probabilities](hyp:hk,hl) and [any `ε > 0`](hyp:ε,hε),
[`Pr(|τ̂ − τ| ≥ ε) ≤ E V̂(τ̂)/ε²`](goal): Chebyshev with the estimable `E V̂` in place of the
unidentified variance (`FiniteDesign.chebyshev_conservative`). -/
theorem chebyshev_htEffect (dk dl : Δ) (hne : dk ≠ dl) (hk : ∀ i, prop D f θ i dk ≠ 0)
    (hl : ∀ i, prop D f θ i dl ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    D.Pr (fun z => ε ≤ |htEffect D y f θ dk dl z - tauTrue y dk dl|)
      ≤ D.E (htEffectVarEstA D y f θ dk dl) / ε ^ 2 := by
  rw [← E_htEffect D y f θ dk dl hk hl]
  exact D.chebyshev_conservative (isConservative_htEffectVarEstA D y f θ dk dl hne hk hl) hε

end Bias

/-- **No effect is not enough for `Ĉov_A`.** Proposition 5.4 (no effect makes `Ĉov` unbiased)
assumes `πᵢⱼ(d_k, d_l) > 0` off the diagonal, and it does not extend to `Ĉov_A`. Two units share
one fair coin, each unit's exposure is its own treatment, and the outcomes `y₁ ≡ 1`, `y₂ ≡ 2` do
not depend on the exposure. Every pair `(i, j)` is a zero pair (one unit treated and the other
not never happens), and the pairs `(1, 2)`, `(2, 1)` contribute `(yᵢ − yⱼ)²/2 = 1/2` each, so
[`E Ĉov_A < Cov`](goal). -/
theorem htCovEstA_noEffect_biased :
    ∃ (D : FiniteDesign Bool) (y : Fin 2 → Bool → ℝ),
      (∀ i, y i true = y i false) ∧
      D.E (htCovEstA D y (fun z (_ : Fin 2) => z) id true false)
        < D.Cov (htTotal D y (fun z (_ : Fin 2) => z) id true)
        (htTotal D y (fun z _ => z) id false) := by
  let D : FiniteDesign Bool := ⟨fun _ => 1 / 2, fun _ => by norm_num, by
    rw [Fintype.sum_bool]; norm_num⟩
  let y : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 2
  refine ⟨D, y, fun _ => rfl, ?_⟩
  have hp : ∀ (i : Fin 2) (b : Bool), prop D (fun z (_ : Fin 2) => z) id i b = 1 / 2 := by
    intro i b
    unfold prop FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind expo
    cases b <;> simp [D]
  rw [E_htCovEstA D y _ id true false (by decide) (fun i => by rw [hp]; norm_num)
    (fun i => by rw [hp]; norm_num), sub_lt_self_iff]
  have hz : ∀ i j : Fin 2, propPairCross D (fun z (_ : Fin 2) => z) id i j true false = 0 := by
    intro i j
    unfold propPairCross FiniteDesign.E expoInd FiniteDesign.ind expo
    simp
  simp only [hz, if_true, one_mul, Fin.sum_univ_two, y]
  norm_num

/-! ### §6.1: consistency of the contrast estimator (Proposition 6.1) -/

section Consistency

open Classical in
/-- A&S's [pairwise dependency indicator](goal) (§6.1): `gᵢⱼ = 0` if [the exposures of units
`i` and `j`](hyp:i,j) are independent under the design, else `1`. -/
noncomputable def gAS (E : Experiment) (i j : E.ι) : ℝ :=
  if ∀ a b : E.Δ, E.D.Pr (fun z => expo E.f E.θ i z = a ∧ expo E.f E.θ j z = b)
      = prop E.D E.f E.θ i a * prop E.D E.f E.θ j b then 0 else 1

/-- Causalean's covariance-based indicator is at most A&S's: independence of `Dᵢ, Dⱼ` makes the
exposure indicators uncorrelated. -/
theorem gdep_le_gAS (E : Experiment) (d : E.Δ) (i j : E.ι) : E.gdep d i j ≤ gAS E i j := by
  classical
  unfold gAS
  by_cases hind : ∀ a b : E.Δ, E.D.Pr (fun z => expo E.f E.θ i z = a ∧ expo E.f E.θ j z = b)
      = prop E.D E.f E.θ i a * prop E.D E.f E.θ j b
  · rw [if_pos hind]
    have hcov : E.D.Cov (expoInd E.f E.θ i d) (expoInd E.f E.θ j d) = 0 := by
      rw [Cov_expoInd_same, ← hind d d, sub_eq_zero]
      unfold propPairSame
      exact E.D.E_congr fun z => by
        unfold expoInd FiniteDesign.ind
        by_cases hi : expo E.f E.θ i z = d <;> by_cases hj : expo E.f E.θ j z = d <;>
          simp [hi, hj]
    unfold Experiment.gdep
    rw [if_pos hcov]
  · rw [if_neg hind]
    unfold Experiment.gdep
    split_ifs <;> norm_num

lemma gAS_nonneg (E : Experiment) (i j : E.ι) : 0 ≤ gAS E i j := by
  unfold gAS; split_ifs <;> norm_num

/-- **Aronow & Samii, Proposition 6.1.** Along [a sequence of experiments](hyp:Exp) with [two
exposures](hyp:dk,dl) of [nonzero probability](hyp:hk,hl), suppose Condition 3 ([outcomes
bounded by `c₁`](hyp:c1,hc1,hy) and [inverse exposure probabilities bounded by
`c₂`](hyp:c2,hc2,hπk,hπl)), [`N → ∞`](hyp:hN) and Condition 4 ([`∑ᵢ ∑ⱼ gᵢⱼ = o(N²)`](hyp:hdep)).
Then for [every `ε > 0`](hyp:ε,hε), [`Pr(|τ̂(d_k, d_l) − τ(d_k, d_l)| ≥ ε) → 0`](goal). The paper
proves the mean version and appeals to Slutsky; this is the union bound on Causalean's
`htMean_consistent_of_bounded_dependency`. -/
theorem htEffect_consistent_of_bounded_dep (Exp : ℕ → Experiment) (dk dl : ∀ n, (Exp n).Δ)
    (hk : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dk n) ≠ 0)
    (hl : ∀ n i, prop (Exp n).D (Exp n).f (Exp n).θ i (dl n) ≠ 0)
    {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hy : ∀ n i d, |(Exp n).y i d| ≤ c1)
    (hπk : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (dk n)| ≤ c2)
    (hπl : ∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (dl n)| ≤ c2)
    (hN : Tendsto (fun n => (Exp n).N) atTop atTop)
    (hdep : Tendsto (fun n => (∑ i, ∑ j, gAS (Exp n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Exp n).D.Pr (fun z =>
        ε ≤ |htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) z
          - tauTrue (Exp n).y (dk n) (dl n)|)) atTop (𝓝 0) := by
  have hbound : ∀ (d : ∀ n, (Exp n).Δ),
      (∀ n i, |1 / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c2) →
      ∀ n i, |(Exp n).y i (d n) / prop (Exp n).D (Exp n).f (Exp n).θ i (d n)| ≤ c1 * c2 := by
    intro d hπ n i
    rw [div_eq_mul_one_div, abs_mul]
    exact mul_le_mul (hy n i _) (hπ n i) (abs_nonneg _) hc1
  have hdep' : ∀ d : ∀ n, (Exp n).Δ, Tendsto (fun n =>
      (∑ i, ∑ j ∈ Finset.univ.erase i, (Exp n).gdep (d n) i j) / ((Exp n).N : ℝ) ^ 2)
      atTop (𝓝 0) := by
    intro d
    refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
      fun j _ => ?_) (sq_nonneg _)) (fun n => div_le_div_of_nonneg_right ?_ (sq_nonneg _)) hdep
    · unfold Experiment.gdep; split_ifs <;> norm_num
    · refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ =>
        gdep_le_gAS (Exp n) (d n) i j).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j _ _ => gAS_nonneg (Exp n) i j
  have hε2 : 0 < ε / 2 := half_pos hε
  have tk := htMean_consistent_of_bounded_dependency Exp dk hk (mul_nonneg hc1 hc2)
    (hbound dk hπk) hN (hdep' dk) hε2
  have tl := htMean_consistent_of_bounded_dependency Exp dl hl (mul_nonneg hc1 hc2)
    (hbound dl hπl) hN (hdep' dl) hε2
  refine squeeze_zero (fun n => (Exp n).D.Pr_nonneg _) (fun n => ?_) (by simpa using tk.add tl)
  refine ((Exp n).D.Pr_mono _ _ fun z hz => ?_).trans ((Exp n).D.Pr_or_le _ _)
  by_contra hcon
  push Not at hcon
  have e : htEffect (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) (dl n) z
      - tauTrue (Exp n).y (dk n) (dl n)
      = (htMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dk n) z - muTrue (Exp n).y (dk n))
        - (htMean (Exp n).D (Exp n).y (Exp n).f (Exp n).θ (dl n) z - muTrue (Exp n).y (dl n)) := by
    unfold htEffect tauTrue; ring
  rw [e] at hz
  have := abs_sub _ _ |>.trans_lt (add_lt_add hcon.1 hcon.2)
  linarith

end Consistency

/-! ### §6.2: Condition 5 as printed -/

section LiteralDep

variable {Ω : Type*} [Fintype Ω] {ι Δ : Type*} [DecidableEq Δ]

/-- Independence of the two blocks `(Xᵢ)_{i ∈ Γ₁}` and `(Xᵢ)_{i ∈ Γ₂}` of [a family of
exposures](hyp:X) under [a design](hyp:D): the joint pmf factorizes ([the condition](goal)). -/
def BlocksIndep (D : FiniteDesign Ω) (X : ι → Ω → Δ) (Γ1 Γ2 : Finset ι) : Prop :=
  ∀ a b : ι → Δ, D.Pr (fun z => (∀ i ∈ Γ1, X i z = a i) ∧ ∀ j ∈ Γ2, X j z = b j)
    = D.Pr (fun z => ∀ i ∈ Γ1, X i z = a i) * D.Pr (fun z => ∀ j ∈ Γ2, X j z = b j)

/-- **Condition 5's dependency indicator, as printed** (§6.2): `h` qualifies if for every pair of
disjoint sets `Γ₁`, `Γ₂` "such that there exists no pair `(i, j)` with `hᵢⱼ = 1` and either
(i) `i ∈ Γ₁` and `j ∉ Γ₂`, (ii) `j ∈ Γ₁` and `i ∉ Γ₂`, (iii) `i ∉ Γ₁` and `j ∈ Γ₂`, or (iv)
`j ∉ Γ₁` and `i ∈ Γ₂`", the blocks are independent ([the condition](goal) for [a
design](hyp:D), [exposures](hyp:X) and [an indicator](hyp:h)). -/
def LiteralDepIndicator (D : FiniteDesign Ω) (X : ι → Ω → Δ) (h : ι → ι → Prop) : Prop :=
  ∀ Γ1 Γ2 : Finset ι, Disjoint Γ1 Γ2 →
    (¬ ∃ i j, h i j ∧ ((i ∈ Γ1 ∧ j ∉ Γ2) ∨ (j ∈ Γ1 ∧ i ∉ Γ2) ∨ (i ∉ Γ1 ∧ j ∈ Γ2)
      ∨ (j ∉ Γ1 ∧ i ∈ Γ2))) →
    BlocksIndep D X Γ1 Γ2

/-- **Condition 5 as printed is vacuous.** For [any design](hyp:D) and [any exposures](hyp:X),
[every reflexive `h`](hyp:hrefl) — for instance `hᵢⱼ = 1[i = j]`, which has row sums `m = 1` —
[satisfies the printed definition](goal): a nonempty `Γ₁` (or `Γ₂`) has the self-pair `(i, i)`
leaving it, so the only admissible pair of sets is `(∅, ∅)`. The intended condition is that no
`h`-edge joins `Γ₁` and `Γ₂`. -/
theorem literalDep_of_refl (D : FiniteDesign Ω) (X : ι → Ω → Δ) (h : ι → ι → Prop)
    (hrefl : ∀ i, h i i) : LiteralDepIndicator D X h := by
  intro Γ1 Γ2 hdisj hno a b
  have e1 : Γ1 = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    hno ⟨i, i, hrefl i, Or.inl ⟨hi, Finset.disjoint_left.mp hdisj hi⟩⟩
  have e2 : Γ2 = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    hno ⟨i, i, hrefl i, Or.inr (Or.inr (Or.inl ⟨Finset.disjoint_right.mp hdisj hi, hi⟩))⟩
  subst e1 e2
  have hone : ∀ (A : Ω → Prop) [DecidablePred A], (∀ z, A z) → D.Pr A = 1 := by
    intro A _ hA
    unfold FiniteDesign.Pr
    rw [D.E_congr (Y := fun _ => 1) fun z => by unfold FiniteDesign.ind; simp [hA z]]
    exact D.E_const 1
  rw [hone _ fun z => ⟨fun i hi => absurd hi (Finset.notMem_empty i),
      fun i hi => absurd hi (Finset.notMem_empty i)⟩,
    hone _ fun z i hi => absurd hi (Finset.notMem_empty i),
    hone _ fun z i hi => absurd hi (Finset.notMem_empty i), mul_one]

end LiteralDep

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias aronow_samii_lemma_4_1 := E_htTotal_and_Var_htTotal
@[deprecated (since := "2026-12-13")] alias aronow_samii_prop_4_2 := E_Var_htEffect_and_Cov_htTotal
@[deprecated (since := "2026-12-13")]
alias aronow_samii_prop_6_1 := htEffect_consistent_of_bounded_dep

end ExperimentLib
