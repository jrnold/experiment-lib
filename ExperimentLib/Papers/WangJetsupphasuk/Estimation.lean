/-
Wang & Jetsupphasuk (arXiv:2106.15074v5): the estimator. Stabilized weights, weighted least
squares with a saturated MSM (eqs. (5) and (8), Table 1), the population normal equations of the
proof of Theorem 1 for `T = 2`, and the welfare derivative of Appendix A.2 for `T = 1`. See
`docs/notes/wang-jetsupphasuk-proof-check.md`.

* **Stabilized weights.** With `w_j = s_j(A_j)/e_j(A_j)`, the cell sums have
  `E[∑ w_j 1{A_j = a}] = ∑ s_j(a)` (`E_stabDen`) and `E[∑ w_j 1{A_j = a} μ_j(d)] =
  ∑ s_j(a) μ_j(a; d)` (`E_stabNum_prod`), so the ratio of expectations is an `s`-weighted mean of
  the `μ_j(a; d)` (`stab_ratio_sub_mean`): the AMR when `s_j(a)` is constant in `j`
  (`stab_ratio_eq_amr_of_const`), not in general (`wj_stabilized_counterexample`: `9/10` vs
  `1/2`, with unit-specific numerators `P(A_j = a)`, so `w_j = 1`).
* **WLS with a saturated MSM.** `wlsObj_eq_add` (the objective is the cell-mean objective plus
  `∑_h W_h (ĉ_h − c_h)²`), `wlsObj_cellMean_le`; a saturated MSM reaches every cell function
  (`msmEval_bijective`), so WLS fits the cell-wise weighted means (`wls_saturated`). `T = 2`:
  Table 1 (`msm2_values`), `msm2_eq_iff`; the inverse Gram matrix in the proof of Theorem 1 is right
  (`wj_gram_inv`), and with the printed limit vector it gives `β₁ = μ(1,0) − μ(0,0)`
  (`msm2_limit_mulVec_eq`), while the appendix prints `μ(0,1) − μ(0,0)` (`appendix_beta_swapped`).
* **Welfare (App. A.2), `T = 1`.** `∂E[Y_i]/∂π_j = μ_{i;j}(1) − μ_{i;j}(0)`
  (`wj_welfare_partial`); summed over `j` it is `∑_d (1/N) ∑_j |Ω_j(d)| (μ_j(1; d) − μ_j(0; d))`
  when the spheres cover every distance (`wj_welfare_T1`), and `∑_d c_d (μ(1; d) − μ(0; d))` with
  constant sphere sizes (`wj_welfare_T1_const`).
-/
module

public import ExperimentLib.Papers.WangJetsupphasuk.WangJetsupphasuk
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased (condE)

namespace ExperimentLib

/-! ### Stabilized weights: what the cell estimates target -/

section Stabilized

variable {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α] [DecidableEq α]

/-- The [weighted cell total](goal) `∑_j w_j 1{A_j = a} μ_j(d)` with [stabilized weights](hyp:s)
`w_j = s_j(A_j)/e_j(A_j)`, for [a design](hyp:D), [proximity sets](hyp:Ω), [potential
outcomes](hyp:y), [a cell](hyp:a) and [an assignment](hyp:z). With `s = 1` it is the unstabilized
IPW total. -/
noncomputable def stabNum (D : FiniteDesign (U → α)) (Ω : U → Finset U)
    (y : U → (U → α) → ℝ) (s : U → α → ℝ) (a : α) (z : U → α) : ℝ :=
  ∑ j, s j a * ipwTerm D (transOutcome Ω y j) j a z

/-- The [weighted cell count](goal) `∑_j w_j 1{A_j = a}` for [a design](hyp:D), [stabilized
weights](hyp:s), [a cell](hyp:a) and [an assignment](hyp:z). -/
noncomputable def stabDen (D : FiniteDesign (U → α)) (s : U → α → ℝ) (a : α) (z : U → α) : ℝ :=
  ∑ j, s j a * ipwTerm D (fun _ => 1) j a z

/-- [The weighted cell count has expectation `∑_j s_j(a)`](goal), for every design with
[`π_j(a) ≠ 0`](hyp:hπ). -/
theorem E_stabDen (D : FiniteDesign (U → α)) (s : U → α → ℝ) (a : α)
    (hπ : ∀ j, ownProb D j a ≠ 0) :
    D.E (stabDen D s a) = ∑ j, s j a := by
  unfold stabDen
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FiniteDesign.E_const_mul, E_ipwTerm_eq_condE]
  unfold condE
  have : D.E (fun ω => FiniteDesign.ind (fun z : U → α => z j = a) ω * 1)
      = D.Pr (fun z => z j = a) := by
    simp only [mul_one]; rfl
  rw [this, div_self (show D.Pr (fun z => z j = a) ≠ 0 from hπ j), mul_one]

/-- Under [a product design](hyp:Dk) with [`P(A_j = a) > 0`](hyp:hp), [the weighted cell total
has expectation `∑_j s_j(a) μ_j(a; d)`](goal). -/
theorem E_stabNum_prod (Dk : U → FiniteDesign α) (a : α) (hp : ∀ j, (Dk j).p a ≠ 0)
    (Ω : U → Finset U) (y : U → (U → α) → ℝ) (s : U → α → ℝ) :
    (prodDesign Dk).E (stabNum (prodDesign Dk) Ω y s a)
      = ∑ j, s j a * amrUnit (prodDesign Dk) y Ω j a := by
  unfold stabNum
  rw [FiniteDesign.E_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [FiniteDesign.E_const_mul, E_ipwTerm_prod Dk j a (hp j)]
  unfold transOutcome amrUnit margPO
  rw [E_proxAvg _ Ω (fun i z => y i (Function.update z j a)) j]

omit [DecidableEq U] in
/-- The [`s`-weighted mean minus the plain mean](goal) is an `s`-weighted covariance:
`∑ s_j μ_j/∑ s_j − (1/N) ∑ μ_j = ∑ (s_j − s̄)(μ_j − μ̄)/∑ s_j`, for [weights](hyp:s) with [a
nonzero total](hyp:hs) and [values](hyp:μ). So the stabilized target is the AMR iff the
numerators are uncorrelated with the unit-level responses. -/
theorem stab_ratio_sub_mean (s μ : U → ℝ) (hs : ∑ j, s j ≠ 0) :
    (∑ j, s j * μ j) / (∑ j, s j) - (1 / (Fintype.card U : ℝ)) * ∑ j, μ j
      = (∑ j, (s j - (1 / (Fintype.card U : ℝ)) * ∑ k, s k)
          * (μ j - (1 / (Fintype.card U : ℝ)) * ∑ k, μ k)) / (∑ j, s j) := by
  have hN : (Fintype.card U : ℝ) ≠ 0 := by
    intro h0
    apply hs
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    simp
  rw [eq_div_iff hs, sub_mul, div_mul_cancel₀ _ hs]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The stabilized cell estimate targets the AMR when the numerators do not depend on the
unit.** Under [a product design](hyp:Dk) with [`P(A_j = a) > 0`](hyp:hp) and [stabilized
numerators `s_j(a) = c ≠ 0` common to all units](hyp:hs,hc), [`E[num]/E[den] = μ(a; d)`](goal).
This is the pooled numerator `P(A^{(s)} | A^{(1:s−1)})` of the usual MSM. -/
theorem stab_ratio_eq_amr_of_const (Dk : U → FiniteDesign α) (a : α) (hp : ∀ j, (Dk j).p a ≠ 0)
    (Ω : U → Finset U) (y : U → (U → α) → ℝ) (s : U → α → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hs : ∀ j, s j a = c) :
    (prodDesign Dk).E (stabNum (prodDesign Dk) Ω y s a)
        / (prodDesign Dk).E (stabDen (prodDesign Dk) s a)
      = amr (prodDesign Dk) y Ω a := by
  rw [E_stabNum_prod Dk a hp, E_stabDen _ s a (fun j => by rw [ownProb_prod]; exact hp j), amr]
  simp only [hs, ← Finset.mul_sum, Finset.sum_const, card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty U with hU | hU
  · simp
  · have hN : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp

/-- Unit 0's outcome is `1`, unit 1's is `0`, with no interference. -/
def stabCexOutcome : Fin 2 → (Fin 2 → Bool) → ℝ := fun j _ => if j = 0 then 1 else 0

/-- **With unit-specific numerators the stabilized estimate does not target the AMR.**
Bernoulli design with `π = (9/10, 1/10)`, no confounders, so the paper's numerator
`P(A_j^{(1)})` equals the propensity and every weight is `1`; `d = 0`, `Y₀ = 1`, `Y₁ = 0`:
[`E[num]/E[den] = 9/10` while `μ(1; 0) = 1/2`](goal). -/
theorem wj_stabilized_counterexample :
    let D := bernoulliDesign ![9 / 10, 1 / 10] (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
    D.E (stabNum D (fun j => {j}) stabCexOutcome (fun j b => ownProb D j b) true)
        / D.E (stabDen D (fun j b => ownProb D j b) true) = 9 / 10
      ∧ amr D stabCexOutcome (fun j => {j}) true = 1 / 2 := by
  intro D
  have hD : D = prodDesign (fun i => coinDesign (![9 / 10, 1 / 10] i)
      (by fin_cases i <;> norm_num) (by fin_cases i <;> norm_num)) := rfl
  have hp : ∀ j, (coinDesign (![(9 : ℝ) / 10, 1 / 10] j) (by fin_cases j <;> norm_num)
      (by fin_cases j <;> norm_num)).p true ≠ 0 := by
    intro j; fin_cases j <;> norm_num [coinDesign]
  have hown : ∀ j, ownProb D j true = ![(9 : ℝ) / 10, 1 / 10] j := by
    intro j; rw [hD, ownProb_prod]; rfl
  have hπ : ∀ j, ownProb D j true ≠ 0 := by
    intro j; rw [hown j]; fin_cases j <;> norm_num
  have hamrU : ∀ j, amrUnit D stabCexOutcome (fun j => {j}) j true = if j = 0 then 1 else 0 := by
    intro j
    simp [amrUnit, proxAvg, margPO, stabCexOutcome, eq_comm]
  have hnum := E_stabNum_prod _ true hp (fun j => {j}) stabCexOutcome (fun j b => ownProb D j b)
  rw [← hD] at hnum
  refine ⟨?_, ?_⟩
  · rw [hnum, E_stabDen _ _ true hπ]
    simp only [hamrU, hown, Fin.sum_univ_two]
    norm_num
  · rw [amr, Fin.sum_univ_two, hamrU, hamrU]
    norm_num

end Stabilized

/-! ### Weighted least squares with a saturated MSM -/

section WLS

variable {ι H : Type*} [Fintype ι] [Fintype H] [DecidableEq H]

/-- The [weighted least-squares objective](goal) `∑_j w_j (y_j − c(A_j))²` of [weights](hyp:w),
[responses](hyp:y), [cells](hyp:A) and [cell values](hyp:c). -/
def wlsObj (w y : ι → ℝ) (A : ι → H) (c : H → ℝ) : ℝ := ∑ j, w j * (y j - c (A j)) ^ 2

/-- The [total weight of a cell](goal) `W_h = ∑_{A_j = h} w_j`. -/
def cellW (w : ι → ℝ) (A : ι → H) (h : H) : ℝ := ∑ j ∈ univ.filter (fun j => A j = h), w j

/-- The [weighted cell mean](goal) `ĉ_h = ∑_{A_j = h} w_j y_j/W_h` (`0` for a weightless
cell). -/
noncomputable def cellMean (w y : ι → ℝ) (A : ι → H) (h : H) : ℝ :=
  (∑ j ∈ univ.filter (fun j => A j = h), w j * y j) / cellW w A h

omit [Fintype H] in
lemma cell_resid_sum (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (A : ι → H) (h : H) :
    ∑ j ∈ univ.filter (fun j => A j = h), w j * (y j - cellMean w y A h) = 0 := by
  by_cases hW : cellW w A h = 0
  · have hz : ∀ j ∈ univ.filter (fun j => A j = h), w j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hW
    exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    unfold cellMean
    rw [show (∑ j ∈ univ.filter (fun j => A j = h), w j) = cellW w A h from rfl,
      mul_div_cancel₀ _ hW, sub_self]

/-- **WLS decomposition.** With [nonnegative weights](hyp:hw), for every [cell function](hyp:c),
[`∑_j w_j (y_j − c(A_j))² = ∑_j w_j (y_j − ĉ(A_j))² + ∑_h W_h (ĉ_h − c_h)²`](goal). -/
theorem wlsObj_eq_add (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (A : ι → H) (c : H → ℝ) :
    wlsObj w y A c = wlsObj w y A (cellMean w y A)
      + ∑ h, cellW w A h * (cellMean w y A h - c h) ^ 2 := by
  unfold wlsObj cellW
  rw [← Finset.sum_fiberwise univ A (fun j => w j * (y j - c (A j)) ^ 2),
    ← Finset.sum_fiberwise univ A (fun j => w j * (y j - cellMean w y A (A j)) ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hres := cell_resid_sum w y hw A h
  have e1 : ∑ j ∈ univ.filter (fun j => A j = h), w j * (y j - c (A j)) ^ 2
      = ∑ j ∈ univ.filter (fun j => A j = h), (w j * (y j - cellMean w y A h) ^ 2
        + 2 * (cellMean w y A h - c h) * (w j * (y j - cellMean w y A h))
        + w j * (cellMean w y A h - c h) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]; ring
  have e2 : ∑ j ∈ univ.filter (fun j => A j = h), w j * (y j - cellMean w y A (A j)) ^ 2
      = ∑ j ∈ univ.filter (fun j => A j = h), w j * (y j - cellMean w y A h) ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [e1, e2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hres,
    ← Finset.sum_mul]
  ring

/-- [The weighted cell means minimize the WLS objective over all cell functions](goal), for
[nonnegative weights](hyp:hw). -/
theorem wlsObj_cellMean_le (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (A : ι → H) (c : H → ℝ) :
    wlsObj w y A (cellMean w y A) ≤ wlsObj w y A c := by
  rw [wlsObj_eq_add w y hw A c]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun h _ => ?_)
  exact mul_nonneg (Finset.sum_nonneg fun j _ => hw j) (sq_nonneg _)

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The [saturated MSM](goal) `m(a)'β = ∑_{S ⊆ a} β_S`: [a history](hyp:a) is the set of treated
periods, the regressor `m(a)_S = ∏_{t ∈ S} a_t` is `1{S ⊆ a}`, and [the coefficients](hyp:β) are
indexed by sets of periods (eq. (5)). -/
def msmEval (β : Finset P → ℝ) (a : Finset P) : ℝ := ∑ S ∈ a.powerset, β S

/-- The saturated MSM as a linear map on `ℝ^{2^T}`. -/
def msmLin : (Finset P → ℝ) →ₗ[ℝ] (Finset P → ℝ) where
  toFun := msmEval
  map_add' β γ := by funext a; simp [msmEval, Finset.sum_add_distrib]
  map_smul' c β := by funext a; simp [msmEval, Finset.mul_sum]

omit [Fintype P] in
/-- [Distinct coefficient vectors give distinct AMR functions](goal) (by induction on `|S|`). -/
theorem msmEval_injective : Function.Injective (msmEval : (Finset P → ℝ) → Finset P → ℝ) := by
  intro β γ h
  have key : ∀ n, ∀ S : Finset P, S.card = n → β S = γ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS
      have hS' := congrFun h S
      unfold msmEval at hS'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S),
        ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)] at hS'
      have hrest : ∑ x ∈ S.powerset.erase S, β x = ∑ x ∈ S.powerset.erase S, γ x := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hT' := Finset.mem_erase.mp hT
        have hlt : T.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.mem_powerset.mp hT'.2, hT'.1⟩)
        exact ih T.card (hS ▸ hlt) T rfl
      linarith
  funext S
  exact key S.card S rfl

/-- **The MSM is saturated**: [every function of the history is `m(a)'β` for exactly one
`β`](goal), so the AMR is exactly linear in `β` and each coefficient is a linear combination of
AMRs. -/
theorem msmEval_bijective : Function.Bijective (msmEval : (Finset P → ℝ) → Finset P → ℝ) :=
  ⟨msmEval_injective,
  (LinearMap.injective_iff_surjective (f := (msmLin : (Finset P → ℝ) →ₗ[ℝ] _))).mp
    msmEval_injective⟩

/-- **WLS with a saturated MSM fits the cell-wise weighted means.** With [nonnegative
weights](hyp:hw), the coefficient `β̂` with `m(a)'β̂ = ĉ_a` [minimizes the WLS objective
`∑_j w_j (y_j − m(A_j)'β)²` over all `β`](goal) (eq. (8)). -/
theorem wls_saturated (w y : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (A : ι → Finset P)
    (β : Finset P → ℝ) :
    ∃ βhat : Finset P → ℝ, msmEval βhat = cellMean w y A
      ∧ wlsObj w y A (msmEval βhat) ≤ wlsObj w y A (msmEval β) := by
  obtain ⟨βhat, hβ⟩ := msmEval_bijective.2 (cellMean w y A)
  exact ⟨βhat, hβ, hβ ▸ wlsObj_cellMean_le w y hw A _⟩

/-! #### Two periods -/

/-- The [two-period MSM](goal) `β₀ + β₁a¹ + β₂a² + β₃a¹a²` (`m = (1, a¹, a², a¹a²)`) at
[coefficients](hyp:β) and [a history](hyp:a1,a2). -/
def msm2 (β : Fin 4 → ℝ) (a1 a2 : Bool) : ℝ :=
  β 0 + β 1 * (if a1 then 1 else 0) + β 2 * (if a2 then 1 else 0)
    + β 3 * (if a1 then 1 else 0) * (if a2 then 1 else 0)

/-- **Table 1**: [`μ(0,0) = β₀`, `μ(0,1) = β₀ + β₂`, `μ(1,0) = β₀ + β₁`, `μ(1,1) = β₀ + β₁ + β₂ +
β₃`](goal). -/
theorem msm2_values (β : Fin 4 → ℝ) :
    msm2 β false false = β 0 ∧ msm2 β false true = β 0 + β 2
      ∧ msm2 β true false = β 0 + β 1 ∧ msm2 β true true = β 0 + β 1 + β 2 + β 3 := by
  simp [msm2]

/-- [The two-period MSM fits the AMRs `μ` exactly iff `β = (μ₀₀, μ₁₀ − μ₀₀, μ₀₁ − μ₀₀, μ₁₁ −
μ₁₀ − μ₀₁ + μ₀₀)`](goal), for [AMRs](hyp:μ) indexed by `(a¹, a²)`. -/
theorem msm2_eq_iff (β : Fin 4 → ℝ) (μ : Bool → Bool → ℝ) :
    (∀ a1 a2, msm2 β a1 a2 = μ a1 a2)
      ↔ β = ![μ false false, μ true false - μ false false, μ false true - μ false false,
          μ true true - μ true false - μ false true + μ false false] := by
  constructor
  · intro h
    have h00 := h false false; have h01 := h false true
    have h10 := h true false; have h11 := h true true
    simp [msm2] at h00 h01 h10 h11
    funext k; fin_cases k <;> simp <;> linarith
  · rintro rfl a1 a2
    cases a1 <;> cases a2 <;> simp [msm2] <;> ring

/-- **The appendix's `β(d)` swaps `β₁` and `β₂`.** Its second entry is `μ(0,1) − μ(0,0)`; but
with `m = (1, a¹, a², a¹a²)` the coefficient of `a¹` is `μ(1,0) − μ(0,0)` (`msm2_eq_iff`). [The
printed vector fits `μ(1,0)` only if `μ(1,0) = μ(0,1)`](goal). -/
theorem appendix_beta_swapped (μ : Bool → Bool → ℝ) :
    msm2 ![μ false false, μ false true - μ false false, μ true false - μ false false,
        μ true true - μ false true - μ true false + μ false false] true false = μ true false
      ↔ μ true false = μ false true := by
  simp [msm2]
  constructor <;> (intro h; linarith)

/-- [The inverse Gram matrix in the proof of Theorem 1 is right](goal):
`(∑_a m(a)m(a)')⁻¹` for `T = 2` with unstabilized weights. -/
theorem wj_gram_inv :
    !![(4 : ℝ), 2, 2, 1; 2, 2, 1, 1; 2, 1, 2, 1; 1, 1, 1, 1]
      * !![(1 : ℝ), -1, -1, 1; -1, 2, 1, -2; -1, 1, 2, -2; 1, -2, -2, 4] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- **The limit in the proof of Theorem 1, `T = 2`.** The inverse Gram matrix times the printed
limit of `(1/N) ∑ Zᵢ(d)Yᵢ`, the vector `(∑_a μ(a), μ(1,0) + μ(1,1), μ(0,1) + μ(1,1), μ(1,1))`,
is [`(μ(0,0), μ(1,0) − μ(0,0), μ(0,1) − μ(0,0), μ(1,1) − μ(1,0) − μ(0,1) + μ(0,0))`](goal), for
[AMRs](hyp:μ) indexed by `(a¹, a²)`. This agrees with Table 1 (`msm2_eq_iff`); the appendix's
displayed `β(d)` swaps the middle two entries (`appendix_beta_swapped`). -/
theorem msm2_limit_mulVec_eq (μ : Bool → Bool → ℝ) :
    Matrix.mulVec !![(1 : ℝ), -1, -1, 1; -1, 2, 1, -2; -1, 1, 2, -2; 1, -2, -2, 4]
        ![μ false false + μ false true + μ true false + μ true true,
          μ true false + μ true true, μ false true + μ true true, μ true true]
      = ![μ false false, μ true false - μ false false, μ false true - μ false false,
          μ true true - μ true false - μ false true + μ false false] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

end WLS

/-! ### Welfare (Appendix A.2), one period -/

section Welfare

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- **Welfare derivative, one unit.** At [Bernoulli probabilities](hyp:π) [in
`[0, 1]`](hyp:hp0,hp1), [the derivative of `E[Y_i]` in `π_j` is `μ_{i;j}(1) − μ_{i;j}(0)`](goal). -/
theorem wj_welfare_partial (π : U → ℝ) (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1)
    (y : U → (U → Bool) → ℝ) (i j : U) :
    HasDerivAt (fun t => bernPoly (Function.update π j t) (y i))
      (margPO (bernoulliDesign π hp0 hp1) y i j true
        - margPO (bernoulliDesign π hp0 hp1) y i j false) (π j) := by
  have h := hasDerivAt_bernPoly_update π j (y i) (π j)
  rwa [margEffect_eq_E π hp0 hp1, FiniteDesign.E_sub] at h

/-- The [proximity sphere](goal) `Ω_j(d) = {i : d_ji = d}` of [a distance](hyp:dist). -/
def sphere {δ : Type*} [DecidableEq δ] (dist : U → U → δ) (d : δ) (j : U) : Finset U :=
  univ.filter (fun i => dist j i = d)

/-- **Welfare (Appendix A.2), `T = 1`, exact.** For [a distance with finitely many
values](hyp:dist) and [Bernoulli probabilities](hyp:π) [in `[0, 1]`](hyp:hp0,hp1), [the sum of
the partial derivatives of the welfare `W = (1/N) ∑ᵢ E[Yᵢ]` is
`∑_d (1/N) ∑_j |Ω_j(d)| (μ_j(1; d) − μ_j(0; d))`](goal). The paper writes `→` and a common
`|Ω(d)|`; the identity is exact, and the AMR appears only when the sphere sizes do not depend on
`j` (`wj_welfare_T1_const`). -/
theorem wj_welfare_T1 {δ : Type*} [Fintype δ] [DecidableEq δ] (dist : U → U → δ) (π : U → ℝ)
    (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) (y : U → (U → Bool) → ℝ) :
    infEffect π y = ∑ d, (1 / (Fintype.card U : ℝ)) * ∑ j, ((sphere dist d j).card : ℝ)
      * (amrUnit (bernoulliDesign π hp0 hp1) y (sphere dist d) j true
        - amrUnit (bernoulliDesign π hp0 hp1) y (sphere dist d) j false) := by
  set D := bernoulliDesign π hp0 hp1
  rw [infEffect_eq_aoe y π hp0 hp1, aoe, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcell : ∀ d, ((sphere dist d j).card : ℝ)
      * (amrUnit D y (sphere dist d) j true - amrUnit D y (sphere dist d) j false)
      = ∑ i ∈ sphere dist d j, D.E (pairEffect y j i) := by
    intro d
    unfold amrUnit proxAvg margPO pairEffect
    rw [← sub_div, ← Finset.sum_sub_distrib]
    by_cases h0 : (sphere dist d j).card = 0
    · rw [Finset.card_eq_zero.mp h0]; simp
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)]
      exact Finset.sum_congr rfl fun i _ => (FiniteDesign.E_sub _ _ _).symm
  simp only [hcell]
  unfold sphere
  exact (Finset.sum_fiberwise univ (fun i => dist j i) _).symm

/-- **Welfare, constant sphere sizes.** If [`|Ω_j(d)| = c_d` for every unit](hyp:hc), [the sum
of the welfare partials is `∑_d c_d (μ(1; d) − μ(0; d))`](goal), a combination of AMRs. -/
theorem wj_welfare_T1_const {δ : Type*} [Fintype δ] [DecidableEq δ] (dist : U → U → δ)
    (c : δ → ℝ) (hc : ∀ d j, ((sphere dist d j).card : ℝ) = c d) (π : U → ℝ)
    (hp0 : ∀ i, 0 ≤ π i) (hp1 : ∀ i, π i ≤ 1) (y : U → (U → Bool) → ℝ) :
    infEffect π y = ∑ d, c d * (amr (bernoulliDesign π hp0 hp1) y (sphere dist d) true
      - amr (bernoulliDesign π hp0 hp1) y (sphere dist d) false) := by
  rw [wj_welfare_T1 dist π hp0 hp1 y]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [hc, amr, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Welfare

end ExperimentLib

/-! ### Deprecated paper-numbered names -/

namespace ExperimentLib

@[deprecated (since := "2026-12-13")] alias wj_table1 := msm2_values
@[deprecated (since := "2026-12-13")] alias wj_thm1_limit_T2 := msm2_limit_mulVec_eq

end ExperimentLib
