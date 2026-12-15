/-
# Ghost Ads: precision of direct and rescaled-ITT estimators (Lemma 2)

Lemma 2 of Johnson, Lewis and Nubbemeyer (2017) compares the variance of the direct ATET
estimator (ghost ads, or a refined eligibility criterion) with the ITT estimator rescaled by the
exposure rate. The proof (Web Appendix B) works in a sampling model: among `N` `ξ₁`-eligible
consumers, `τN` are treated and `ατN` of those are `ξ₂`-eligible (likewise `α(1 - τ)N` in
control); outcomes are independent draws with variance `σ²_{z,e}` in arm `z` and `ξ₂`-stratum
`e`. The ITT₁ estimator is the difference of arm means over all `ξ₁`-eligible consumers; the
ITT₂ estimator is the difference of arm means over the `ξ₂`-eligible. Rescaled estimators divide
by known exposure rates.

## Main definitions

* `armMean`, `stratumMean`, `ittHat1`, `ittHat2`: the estimators.
* `varITT1`, `varITT2`, `kappa`: the paper's variance formulas and its constant `K`.

## Main results

* `variance_ittHat1`, `variance_ittHat2`: the paper's variance formulas, from the sampling model.
* `varianceRatio_eq`: `Var(ATET_ITT₁)/Var(ATET_ITT₂) = 1 + ((1 - α)/α) K`.
* `variance_atetITT1_gt_atetITT2`: Lemma 2 B.
* `variance_atetITT_gt_atetGA`, `varianceRatio_GA_isBigO`, `tendsto_mul_varianceRatio`:
  Lemma 2 A.
* `varianceRatio_iid_eq`: the ratio when stratum counts are random (independent sampling): it
  gains the nonnegative term `(1 - α) M / A₁`.
* `prob_chain`: `α₁ = α α₂` for the exposure rates of nested eligibility criteria.

## References

* [johnson2017ghost] Johnson, Lewis and Nubbemeyer, "Ghost Ads: Improving the Economics of
  Measuring Online Ad Effectiveness", SSRN 2620078, January 12, 2017, Lemma 2 and its proof.
-/
module

public import ExperimentLib.ForMathlib.Probability.Moments.VarianceSum
public import ExperimentLib.Papers.JohnsonLewisNubbemeyer.Identification
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology Asymptotics

namespace ExperimentLib.JohnsonLewisNubbemeyer

/-! ### Exposure rates of nested criteria -/

/-- **Chain rule for exposure rates.** If `C ⊆ B`, then
`Pr[C | A] = Pr[B | A] · Pr[C | A ∩ B]`. With `A = {Z = T, ξ₁ = 1}`, `B = {ξ₂ = 1}` and
`C = {D = 1}`, this is `α₁ = α α₂` in the proof of Lemma 2 B. -/
theorem prob_chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B C : Set Ω}
    (hCB : C ⊆ B) (hAB : μ.real (A ∩ B) ≠ 0) :
    prob μ C A = prob μ B A * prob μ C (A ∩ B) := by
  have hABC : A ∩ B ∩ C = A ∩ C := by
    ext ω; constructor
    · exact fun h ↦ ⟨h.1.1, h.2⟩
    · exact fun h ↦ ⟨⟨h.1, hCB h.2⟩, h.2⟩
  unfold prob
  rw [hABC]
  field_simp

/-! ### The paper's variance formulas -/

/-- The variance of the ITT₁ estimator in the proof of Lemma 2 (p. 51):
`(ασ²_{T,1} + (1 - α)σ²_{T,0})/(τN) + (ασ²_{C,1} + (1 - α)σ²_{C,0})/((1 - τ)N)`, where
`σ2 z e` is the outcome variance in arm `z` (`true` = T) and `ξ₂`-stratum `e`. -/
noncomputable def varITT1 (σ2 : Bool → Bool → ℝ) (α τ N : ℝ) : ℝ :=
  (α * σ2 true true + (1 - α) * σ2 true false) / (τ * N) +
    (α * σ2 false true + (1 - α) * σ2 false false) / ((1 - τ) * N)

/-- The variance of the ITT₂ estimator in the proof of Lemma 2 (p. 51):
`σ²_{T,1}/(ατN) + σ²_{C,1}/(α(1 - τ)N)`. -/
noncomputable def varITT2 (σ2 : Bool → Bool → ℝ) (α τ N : ℝ) : ℝ :=
  σ2 true true / (α * τ * N) + σ2 false true / (α * (1 - τ) * N)

/-- The constant `K = ((1 - τ)σ²_{T,0} + τσ²_{C,0}) / ((1 - τ)σ²_{T,1} + τσ²_{C,1})` of the
proof of Lemma 2 (p. 52). -/
noncomputable def kappa (σ2 : Bool → Bool → ℝ) (τ : ℝ) : ℝ :=
  ((1 - τ) * σ2 true false + τ * σ2 false false) / ((1 - τ) * σ2 true true + τ * σ2 false true)

/-- `varITT1` over a common denominator. -/
lemma varITT1_eq (σ2 : Bool → Bool → ℝ) {α τ N : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N) :
    varITT1 σ2 α τ N =
      (α * ((1 - τ) * σ2 true true + τ * σ2 false true) +
        (1 - α) * ((1 - τ) * σ2 true false + τ * σ2 false false)) / (τ * (1 - τ) * N) := by
  have h1τ : 0 < 1 - τ := by linarith
  unfold varITT1
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
    (by positivity)]
  ring

/-- `varITT2` over a common denominator. -/
lemma varITT2_eq (σ2 : Bool → Bool → ℝ) {α τ N : ℝ} (hα : 0 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hN : 0 < N) :
    varITT2 σ2 α τ N =
      ((1 - τ) * σ2 true true + τ * σ2 false true) / (α * τ * (1 - τ) * N) := by
  have h1τ : 0 < 1 - τ := by linarith
  unfold varITT2
  rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
    (by positivity)]
  ring

/-- **The variance ratio of Lemma 2.** With exposure rates `α₁ = α α₂`,
`(Var(ITT₁)/α₁²) / (Var(ITT₂)/α₂²) = 1 + ((1 - α)/α) K`. -/
theorem varianceRatio_eq (σ2 : Bool → Bool → ℝ) {α α₁ α₂ τ N : ℝ} (hα : 0 < α)
    (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hA : 0 < (1 - τ) * σ2 true true + τ * σ2 false true) :
    (varITT1 σ2 α τ N / α₁ ^ 2) / (varITT2 σ2 α τ N / α₂ ^ 2) =
      1 + (1 - α) / α * kappa σ2 τ := by
  have h1τ : 0 < 1 - τ := by linarith
  subst hα₁
  rw [varITT1_eq σ2 hτ0 hτ1 hN, varITT2_eq σ2 hα hτ0 hτ1 hN, kappa]
  generalize (1 - τ) * σ2 true true + τ * σ2 false true = a at hA ⊢
  generalize (1 - τ) * σ2 true false + τ * σ2 false false = b
  have ha : a ≠ 0 := hA.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hτ' : τ ≠ 0 := hτ0.ne'
  have h1τ' : 1 - τ ≠ 0 := h1τ.ne'
  have hN' : N ≠ 0 := hN.ne'
  field_simp

/-- **Lemma 2, the strict inequality, on the formulas.** If `0 < α < 1` and the unexposed
strata have positive variance somewhere (`K > 0`), the rescaled ITT₁ variance exceeds the ITT₂
one. -/
theorem varITT2_lt_varITT1 (σ2 : Bool → Bool → ℝ) {α α₁ α₂ τ N : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hK : 0 < (1 - τ) * σ2 true false + τ * σ2 false false) :
    varITT2 σ2 α τ N / α₂ ^ 2 < varITT1 σ2 α τ N / α₁ ^ 2 := by
  have h1τ : 0 < 1 - τ := by linarith
  subst hα₁
  rw [varITT1_eq σ2 hτ0 hτ1 hN, varITT2_eq σ2 hα hτ0 hτ1 hN]
  generalize (1 - τ) * σ2 true true + τ * σ2 false true = a
  generalize (1 - τ) * σ2 true false + τ * σ2 false false = b at hK ⊢
  have hD : 0 < α ^ 2 * τ * (1 - τ) * N * α₂ ^ 2 := by positivity
  have eL : a / (α * τ * (1 - τ) * N) / α₂ ^ 2 = (α * a) / (α ^ 2 * τ * (1 - τ) * N * α₂ ^ 2) := by
    rw [div_div, div_eq_div_iff (by positivity) hD.ne']; ring
  have eR : (α * a + (1 - α) * b) / (τ * (1 - τ) * N) / (α * α₂) ^ 2 =
      (α * a + (1 - α) * b) / (α ^ 2 * τ * (1 - τ) * N * α₂ ^ 2) := by
    rw [div_div, div_eq_div_iff (by positivity) hD.ne']; ring
  rw [eL, eR]
  apply div_lt_div_of_pos_right _ hD
  have : 0 < (1 - α) * b := mul_pos (by linarith) hK
  linarith

/-! ### The sampling model -/

section Sampling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

/-- The number of sampled consumers in arm `z` and `ξ₂`-stratum `e`. -/
def cnt (arm stratum : ι → Bool) (z e : Bool) : ℕ :=
  (univ.filter fun i ↦ arm i = z ∧ stratum i = e).card

/-- The number of sampled consumers in arm `z`. -/
def armCnt (arm : ι → Bool) (z : Bool) : ℕ := (univ.filter fun i ↦ arm i = z).card

/-- The arm mean `Ê[y | Z = z, ξ₁ = 1]` over all sampled (`ξ₁`-eligible) consumers in arm `z`. -/
noncomputable def armMean (X : ι → Ω → ℝ) (arm : ι → Bool) (z : Bool) (ω : Ω) : ℝ :=
  (armCnt arm z : ℝ)⁻¹ * ∑ i ∈ univ.filter (fun i ↦ arm i = z), X i ω

/-- The stratum mean `Ê[y | Z = z, ξ₂ = 1]` over the `ξ₂`-eligible sampled consumers in arm
`z`. -/
noncomputable def stratumMean (X : ι → Ω → ℝ) (arm stratum : ι → Bool) (z : Bool) (ω : Ω) : ℝ :=
  (cnt arm stratum z true : ℝ)⁻¹ *
    ∑ i ∈ univ.filter (fun i ↦ arm i = z ∧ stratum i = true), X i ω

/-- `ITT₁ hat = Ê[y | Z = T, ξ₁ = 1] - Ê[y | Z = C, ξ₁ = 1]`. -/
noncomputable def ittHat1 (X : ι → Ω → ℝ) (arm : ι → Bool) (ω : Ω) : ℝ :=
  armMean X arm true ω - armMean X arm false ω

/-- `ITT₂ hat = Ê[y | Z = T, ξ₂ = 1] - Ê[y | Z = C, ξ₂ = 1]`. With `ξ₂ = D(T)` this is the
direct (ghost-ad) ATET estimator. -/
noncomputable def ittHat2 (X : ι → Ω → ℝ) (arm stratum : ι → Bool) (ω : Ω) : ℝ :=
  stratumMean X arm stratum true ω - stratumMean X arm stratum false ω

/-- A sum over units of a function of (arm, stratum) is a sum over the four cells weighted by
their counts. -/
lemma sum_eq_sum_cnt (arm stratum : ι → Bool) (f : Bool → Bool → ℝ) :
    ∑ i, f (arm i) (stratum i) =
      ∑ z, ∑ e, (cnt arm stratum z e : ℝ) * f z e := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun i ↦ (arm i, stratum i))
    (f := fun i ↦ f (arm i) (stratum i)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have : ∑ i ∈ univ with (arm i, stratum i) = (z, e), f (arm i) (stratum i) =
      ∑ i ∈ univ with (arm i = z ∧ stratum i = e), f z e := by
    refine Finset.sum_congr (by ext i; simp [Prod.ext_iff]) fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    rw [hi.2.1, hi.2.2]
  rw [this, Finset.sum_const, nsmul_eq_mul, cnt]

/-- `armCnt = cnt (stratum 1) + cnt (stratum 0)`. -/
lemma armCnt_eq (arm stratum : ι → Bool) (z : Bool) :
    (armCnt arm z : ℝ) = cnt arm stratum z true + cnt arm stratum z false := by
  classical
  unfold armCnt cnt
  rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
  · congr 2; ext i; by_cases h : stratum i = true <;> simp [h]
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.2] at h2; simp at h2

variable {X : ι → Ω → ℝ} {arm stratum : ι → Bool}

omit [MeasurableSpace Ω] in
lemma ittHat1_eq_sum (X : ι → Ω → ℝ) (arm : ι → Bool) :
    ittHat1 X arm = fun ω ↦ ∑ i, (if arm i then (armCnt arm true : ℝ)⁻¹
      else -(armCnt arm false : ℝ)⁻¹) * X i ω := by
  ext ω
  simp only [ittHat1, armMean, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases arm i <;> simp

omit [MeasurableSpace Ω] in
lemma ittHat2_eq_sum (X : ι → Ω → ℝ) (arm stratum : ι → Bool) :
    ittHat2 X arm stratum = fun ω ↦ ∑ i, (if stratum i then
      (if arm i then (cnt arm stratum true true : ℝ)⁻¹
        else -(cnt arm stratum false true : ℝ)⁻¹) else 0) * X i ω := by
  ext ω
  simp only [ittHat2, stratumMean, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases arm i <;> cases stratum i <;> simp

/-- **The variance of ITT₁ in the sampling model**: pairwise independent draws with variance
`σ²_{z,e}` by arm and stratum give
`Var(ITT₁ hat) = (n_{T,1}σ²_{T,1} + n_{T,0}σ²_{T,0})/n_T²`
`+ (n_{C,1}σ²_{C,1} + n_{C,0}σ²_{C,0})/n_C²`;
with the paper's counts this is `varITT1`. -/
theorem variance_ittHat1 (σ2 : Bool → Bool → ℝ) {α τ N : ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h10 : (cnt arm stratum true false : ℝ) = (1 - α) * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (h00 : (cnt arm stratum false false : ℝ) = (1 - α) * (1 - τ) * N)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N) :
    variance (ittHat1 X arm) μ = varITT1 σ2 α τ N := by
  have h1τ : 0 < 1 - τ := by linarith
  rw [ittHat1_eq_sum, IndepFun.variance_sum_mul _ (fun i _ ↦ hX i)
    (fun i _ j _ hij ↦ hind hij)]
  simp_rw [hvar]
  have := sum_eq_sum_cnt arm stratum (fun z e ↦ (if z then (armCnt arm true : ℝ)⁻¹
      else -(armCnt arm false : ℝ)⁻¹) ^ 2 * σ2 z e)
  rw [this, armCnt_eq arm stratum true, armCnt_eq arm stratum false]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [h11, h10, h01, h00]
  unfold varITT1
  have hτN : τ * N ≠ 0 := by positivity
  have h1τN : (1 - τ) * N ≠ 0 := by positivity
  field_simp
  ring

/-- **The variance of ITT₂ in the sampling model**:
`Var(ITT₂ hat) = σ²_{T,1}/n_{T,1} + σ²_{C,1}/n_{C,1}`; with the paper's counts this is
`varITT2`. -/
theorem variance_ittHat2 (σ2 : Bool → Bool → ℝ) {α τ N : ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (hα : 0 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N) :
    variance (ittHat2 X arm stratum) μ = varITT2 σ2 α τ N := by
  have h1τ : 0 < 1 - τ := by linarith
  rw [ittHat2_eq_sum, IndepFun.variance_sum_mul _ (fun i _ ↦ hX i)
    (fun i _ j _ hij ↦ hind hij)]
  simp_rw [hvar]
  have := sum_eq_sum_cnt arm stratum (fun z e ↦ (if e then (if z then
      (cnt arm stratum true true : ℝ)⁻¹ else -(cnt arm stratum false true : ℝ)⁻¹) else 0) ^ 2 *
      σ2 z e)
  rw [this]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [h11, h01]
  unfold varITT2
  have h1 : α * τ * N ≠ 0 := by positivity
  have h2 : α * (1 - τ) * N ≠ 0 := by positivity
  field_simp
  ring

/-- The variance of an estimator rescaled by a known exposure rate. -/
lemma variance_div_const (Y : Ω → ℝ) (a : ℝ) :
    variance (fun ω ↦ Y ω / a) μ = variance Y μ / a ^ 2 := by
  simp_rw [div_eq_inv_mul]
  rw [variance_const_mul, inv_pow]

/-- **Lemma 2 B.** In the sampling model, with nested criteria (`ξ₂`-eligible inside the
`ξ₁`-eligible sample), `α = Pr[ξ₂ = 1 | Z = T, ξ₁ = 1]` below one, exposure rates
`α₁ = α α₂` of the two ITT estimators, and some unexposed stratum with positive variance
(`K > 0`): `Var(ATET_ITT₁ hat) > Var(ATET_ITT₂ hat)`, where `ATET_ITTₖ hat = ITTₖ hat / αₖ`. -/
theorem variance_atetITT1_gt_atetITT2 (σ2 : Bool → Bool → ℝ) {α α₁ α₂ τ N : ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h10 : (cnt arm stratum true false : ℝ) = (1 - α) * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (h00 : (cnt arm stratum false false : ℝ) = (1 - α) * (1 - τ) * N)
    (hα : 0 < α) (hα1 : α < 1) (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hN : 0 < N)
    (hK : 0 < (1 - τ) * σ2 true false + τ * σ2 false false) :
    variance (fun ω ↦ ittHat2 X arm stratum ω / α₂) μ <
      variance (fun ω ↦ ittHat1 X arm ω / α₁) μ := by
  rw [variance_div_const, variance_div_const,
    variance_ittHat1 σ2 hX hind hvar h11 h10 h01 h00 hτ0 hτ1 hN,
    variance_ittHat2 σ2 hX hind hvar h11 h01 hα hτ0 hτ1 hN]
  exact varITT2_lt_varITT1 σ2 hα hα1 hα₂ hα₁ hτ0 hτ1 hN hK

/-- **Lemma 2 B, the ratio.** In the sampling model,
`Var(ATET_ITT₁ hat) / Var(ATET_ITT₂ hat) = 1 + ((1 - α)/α) K`. -/
theorem varianceRatio_atetITT (σ2 : Bool → Bool → ℝ) {α α₁ α₂ τ N : ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h10 : (cnt arm stratum true false : ℝ) = (1 - α) * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (h00 : (cnt arm stratum false false : ℝ) = (1 - α) * (1 - τ) * N)
    (hα : 0 < α) (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hA : 0 < (1 - τ) * σ2 true true + τ * σ2 false true) :
    variance (fun ω ↦ ittHat1 X arm ω / α₁) μ / variance (fun ω ↦ ittHat2 X arm stratum ω / α₂) μ =
      1 + (1 - α) / α * kappa σ2 τ := by
  rw [variance_div_const, variance_div_const,
    variance_ittHat1 σ2 hX hind hvar h11 h10 h01 h00 hτ0 hτ1 hN,
    variance_ittHat2 σ2 hX hind hvar h11 h01 hα hτ0 hτ1 hN]
  exact varianceRatio_eq σ2 hα hα₂ hα₁ hτ0 hτ1 hN hA

/-- **Lemma 2 A.** Take `ξ₂ = D(T)`: the strata are the (counterfactually) exposed, whose
exposure rate is `1`, so the direct ghost-ad estimator is `ATET_GA hat = ITT₂ hat`, and
`ATET_ITT hat = ITT hat / α` with `α = Pr[D = 1 | Z = T, ξ = 1]`. If `0 < α < 1` and the
unexposed have positive variance somewhere, `Var(ATET_ITT hat) > Var(ATET_GA hat)`. -/
theorem variance_atetITT_gt_atetGA (σ2 : Bool → Bool → ℝ) {α τ N : ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h10 : (cnt arm stratum true false : ℝ) = (1 - α) * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (h00 : (cnt arm stratum false false : ℝ) = (1 - α) * (1 - τ) * N)
    (hα : 0 < α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hK : 0 < (1 - τ) * σ2 true false + τ * σ2 false false) :
    variance (ittHat2 X arm stratum) μ < variance (fun ω ↦ ittHat1 X arm ω / α) μ := by
  have := variance_atetITT1_gt_atetITT2 σ2 hX hind hvar h11 h10 h01 h00 hα hα1
    one_ne_zero (mul_one α).symm hτ0 hτ1 hN hK
  simpa using this

/-- **Lemma 2 A, the ratio.** `Var(ATET_ITT hat) / Var(ATET_GA hat) = 1 + ((1 - α)/α) K`. -/
theorem varianceRatio_atetGA (σ2 : Bool → Bool → ℝ) {α τ N : ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hvar : ∀ i, variance (X i) μ = σ2 (arm i) (stratum i))
    (h11 : (cnt arm stratum true true : ℝ) = α * τ * N)
    (h10 : (cnt arm stratum true false : ℝ) = (1 - α) * τ * N)
    (h01 : (cnt arm stratum false true : ℝ) = α * (1 - τ) * N)
    (h00 : (cnt arm stratum false false : ℝ) = (1 - α) * (1 - τ) * N)
    (hα : 0 < α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hA : 0 < (1 - τ) * σ2 true true + τ * σ2 false true) :
    variance (fun ω ↦ ittHat1 X arm ω / α) μ / variance (ittHat2 X arm stratum) μ =
      1 + (1 - α) / α * kappa σ2 τ := by
  have := varianceRatio_atetITT σ2 hX hind hvar h11 h10 h01 h00 hα one_ne_zero
    (mul_one α).symm hτ0 hτ1 hN hA
  simpa using this

end Sampling

/-! ### Lemma 2 A: the order `O(1/α)` -/

/-- **Lemma 2 A, the order.** With `K` and `τ` fixed, the variance ratio
`1 + ((1 - α)/α) K` is `O(1/α)` as `α → 0⁺`. -/
theorem varianceRatio_GA_isBigO (K : ℝ) :
    (fun α : ℝ ↦ 1 + (1 - α) / α * K) =O[𝓝[>] 0] fun α ↦ α⁻¹ := by
  have h : ∀ α : ℝ, α ≠ 0 → 1 + (1 - α) / α * K = (α + (1 - α) * K) * α⁻¹ := by
    intro α hα; field_simp
  have hev : (fun α : ℝ ↦ 1 + (1 - α) / α * K) =ᶠ[𝓝[>] 0]
      fun α ↦ (α + (1 - α) * K) * α⁻¹ :=
    eventually_nhdsWithin_of_forall fun α hα ↦ h α (ne_of_gt hα)
  have hbd : (fun α : ℝ ↦ α + (1 - α) * K) =O[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    have hc : Tendsto (fun α : ℝ ↦ α + (1 - α) * K) (𝓝[>] 0) (𝓝 (0 + (1 - 0) * K)) :=
      (((continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)).tendsto
        0).mono_left nhdsWithin_le_nhds)
    exact hc.isBigO_one ℝ
  exact (hbd.mul (isBigO_refl (fun α : ℝ ↦ α⁻¹) (𝓝[>] 0))).congr' hev.symm
    (EventuallyEq.of_eq (funext fun α ↦ one_mul α⁻¹))

/-- **Lemma 2 A, the limit in the proof.** `α · (1 + ((1 - α)/α) K) → K` as `α → 0⁺`
(p. 52: the ratio over `1/α` tends to `K`). -/
theorem tendsto_mul_varianceRatio (K : ℝ) :
    Tendsto (fun α : ℝ ↦ α * (1 + (1 - α) / α * K)) (𝓝[>] 0) (𝓝 K) := by
  have hev : (fun α : ℝ ↦ α + (1 - α) * K) =ᶠ[𝓝[>] 0]
      fun α ↦ α * (1 + (1 - α) / α * K) :=
    eventually_nhdsWithin_of_forall fun α hα ↦ by
      have : α ≠ 0 := ne_of_gt hα
      field_simp
  have hc : Tendsto (fun α : ℝ ↦ α + (1 - α) * K) (𝓝[>] 0) (𝓝 (0 + (1 - 0) * K)) :=
    (((continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)).tendsto
      0).mono_left nhdsWithin_le_nhds)
  simpa using hc.congr' hev

/-- **Lemma 2, equal variances.** If all four strata have the same variance, the ratio is
`1/α` (p. 52). -/
theorem varianceRatio_eq_inv_of_eq {α τ : ℝ} (hα : 0 < α) (σ2 : Bool → Bool → ℝ) {s : ℝ}
    (hs : 0 < s) (hσ : ∀ z e, σ2 z e = s) :
    1 + (1 - α) / α * kappa σ2 τ = α⁻¹ := by
  have hk : kappa σ2 τ = 1 := by
    unfold kappa; simp only [hσ]
    rw [div_self]; nlinarith [hs]
  rw [hk]; field_simp; ring

/-! ### Remark: random stratum counts -/

/-- The variance of the ITT₁ estimator when the `N` eligible consumers are an independent sample,
so that the number exposed in each arm is random: each draw in arm `z` has the mixture variance
`ασ²_{z,1} + (1 - α)σ²_{z,0} + α(1 - α)Δ_z²`, where `Δ_z = μ_{z,1} - μ_{z,0}` is the difference
of stratum means. -/
noncomputable def varITT1iid (σ2 : Bool → Bool → ℝ) (Δ : Bool → ℝ) (α τ N : ℝ) : ℝ :=
  (α * σ2 true true + (1 - α) * σ2 true false + α * (1 - α) * Δ true ^ 2) / (τ * N) +
    (α * σ2 false true + (1 - α) * σ2 false false + α * (1 - α) * Δ false ^ 2) / ((1 - τ) * N)

/-- **Remark on Lemma 2: random stratum counts.** Under independent sampling the variance ratio
gains the term `(1 - α) M / A₁`, with `M = (1 - τ)Δ_T² + τΔ_C²` and
`A₁ = (1 - τ)σ²_{T,1} + τσ²_{C,1}` (the denominator of `K`):
`(Var_iid(ITT₁)/α₁²) / (Var(ITT₂)/α₂²) = 1 + ((1 - α)/α) K + (1 - α) M / A₁`. -/
theorem varianceRatio_iid_eq (σ2 : Bool → Bool → ℝ) (Δ : Bool → ℝ) {α α₁ α₂ τ N : ℝ}
    (hα : 0 < α) (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hN : 0 < N)
    (hA : 0 < (1 - τ) * σ2 true true + τ * σ2 false true) :
    (varITT1iid σ2 Δ α τ N / α₁ ^ 2) / (varITT2 σ2 α τ N / α₂ ^ 2) =
      1 + (1 - α) / α * kappa σ2 τ +
        (1 - α) * ((1 - τ) * Δ true ^ 2 + τ * Δ false ^ 2) /
          ((1 - τ) * σ2 true true + τ * σ2 false true) := by
  have h1τ : 0 < 1 - τ := by linarith
  subst hα₁
  have e1 : varITT1iid σ2 Δ α τ N =
      (α * ((1 - τ) * σ2 true true + τ * σ2 false true) +
        (1 - α) * ((1 - τ) * σ2 true false + τ * σ2 false false) +
        α * (1 - α) * ((1 - τ) * Δ true ^ 2 + τ * Δ false ^ 2)) / (τ * (1 - τ) * N) := by
    unfold varITT1iid
    rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity)
      (by positivity)]
    ring
  rw [e1, varITT2_eq σ2 hα hτ0 hτ1 hN, kappa]
  generalize (1 - τ) * σ2 true true + τ * σ2 false true = a at hA ⊢
  generalize (1 - τ) * σ2 true false + τ * σ2 false false = b
  generalize (1 - τ) * Δ true ^ 2 + τ * Δ false ^ 2 = m
  have ha : a ≠ 0 := hA.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hτ' : τ ≠ 0 := hτ0.ne'
  have h1τ' : 1 - τ ≠ 0 := h1τ.ne'
  have hN' : N ≠ 0 := hN.ne'
  field_simp

/-- Under random stratum counts the printed ratio is a lower bound for `α ≤ 1`. -/
theorem varianceRatio_le_iid (σ2 : Bool → Bool → ℝ) (Δ : Bool → ℝ) {α α₁ α₂ τ N : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hα₂ : α₂ ≠ 0) (hα₁ : α₁ = α * α₂) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hN : 0 < N) (hA : 0 < (1 - τ) * σ2 true true + τ * σ2 false true) :
    (varITT1 σ2 α τ N / α₁ ^ 2) / (varITT2 σ2 α τ N / α₂ ^ 2) ≤
      (varITT1iid σ2 Δ α τ N / α₁ ^ 2) / (varITT2 σ2 α τ N / α₂ ^ 2) := by
  have h1τ : 0 < 1 - τ := by linarith
  rw [varianceRatio_eq σ2 hα hα₂ hα₁ hτ0 hτ1 hN hA,
    varianceRatio_iid_eq σ2 Δ hα hα₂ hα₁ hτ0 hτ1 hN hA]
  have : 0 ≤ (1 - α) * ((1 - τ) * Δ true ^ 2 + τ * Δ false ^ 2) /
      ((1 - τ) * σ2 true true + τ * σ2 false true) :=
    div_nonneg (mul_nonneg (by linarith) (by positivity)) hA.le
  linarith

end ExperimentLib.JohnsonLewisNubbemeyer
