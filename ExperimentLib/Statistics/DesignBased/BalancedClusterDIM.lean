module

public import ExperimentLib.Results.DiffInMeans

/-!
# Balanced cluster randomization: conditional means, covariances, and the bias of the
difference in means

Under balanced cluster randomization (`K_T` of `K` clusters treated uniformly at random, every
cluster of the same size), code a unit's assignment as `Z_i = ±1`. This file computes the
conditional means of another unit's `Z_j` given unit `i`'s arm, the covariance of a quadratic form
in the `Z_i`, the unit-level decomposition of the difference in means' bias for any potential
outcomes, and its exact bias under a linear exposure model `Y_i = α_i + β_i Z_i + γ_i (CZ)_i` for
any matrix `C` [brennan2022].

## Main definitions

* `pm b`: the `±1` code of a Boolean arm.
* `linExpOutcome α β γ C`: the linear exposure outcome model `α_i + β_i Z_i + γ_i Σ_j C_ij Z_j`.

## Main results

* `condE_add`, `condE_sub`, `condE_const_mul`, `condE_sum`, `condE_congr_on`, `condE_mono`,
  `abs_condE_le`: linearity, locality and monotonicity of `condE` on an event.
* `condE_pm_gap`: `E[Z_j | Z_i = 1] − E[Z_j | Z_i = −1]` is `2` in `i`'s cluster and `−2/(K−1)`
  outside it.
* `cov_pm`, `sum_mul_cov_pm`: `Cov(Z_i, Z_j) = 4p(1−p)` in a cluster and `−4p(1−p)/(K−1)`
  across clusters, so `Σ_ij Q_ij Cov(Z_i, Z_j) = 4p(1−p)(Σ_ij Q_ij − (K/(K−1)) Σ_{C(i)≠C(j)} Q_ij)`.
* `E_dim_sub_eq_condE`: the difference in means' bias as a sum of unit-level conditional gaps.
* `condE_gap_rowStochastic`: for a row-stochastic `C`, the conditional gaps of the exposure `CZ`
  from the assignment sum to `2(K/(K−1))` times the weight `i` puts outside its cluster.
* `bias_dim_linearExposure`: the exact bias `(2/N)(K/(K−1)) Σ_i γ_i Σ_{C(j)≠C(i)} C_ij`.

## Implementation notes

The design is `balancedDesign` (Causalean's `crdOn` on clusters) and the estimator is
`Results/DiffInMeans`'s `dim`; the linear-exposure bias is read off `bias_dim_balanced`.

## References

* [brennan2022]
-/

@[expose] public section

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Statistics.DesignBased

/-! ### Conditional expectation on an event -/

section CondE

variable {Ω : Type*} [Fintype Ω] (D : FiniteDesign Ω) (A : Ω → Prop) [DecidablePred A]

/-- `E(X | A)` depends only on the values of `X` on `A`. -/
theorem condE_congr_on {X Y : Ω → ℝ} (h : ∀ ω, A ω → X ω = Y ω) :
    condE D A X = condE D A Y := by
  unfold condE
  congr 1
  refine D.E_congr fun ω => ?_
  by_cases hA : A ω
  · rw [h ω hA]
  · simp [FiniteDesign.ind, hA]

/-- `E(X + Y | A) = E(X | A) + E(Y | A)`. -/
theorem condE_add (X Y : Ω → ℝ) :
    condE D A (fun ω => X ω + Y ω) = condE D A X + condE D A Y := by
  unfold condE
  rw [← add_div, ← FiniteDesign.E_add]
  congr 1
  exact D.E_congr fun ω => by ring

/-- `E(X − Y | A) = E(X | A) − E(Y | A)`. -/
theorem condE_sub (X Y : Ω → ℝ) :
    condE D A (fun ω => X ω - Y ω) = condE D A X - condE D A Y := by
  unfold condE
  rw [← sub_div, ← FiniteDesign.E_sub]
  congr 1
  exact D.E_congr fun ω => by ring

/-- `E(cX | A) = c E(X | A)`. -/
theorem condE_const_mul (c : ℝ) (X : Ω → ℝ) :
    condE D A (fun ω => c * X ω) = c * condE D A X := by
  unfold condE
  rw [mul_div_assoc', ← FiniteDesign.E_const_mul]
  congr 1
  exact D.E_congr fun ω => by ring

/-- `E(Σ_k f_k | A) = Σ_k E(f_k | A)`. -/
theorem condE_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    condE D A (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, condE D A (f k) := by
  unfold condE
  rw [← Finset.sum_div, ← FiniteDesign.E_sum]
  congr 1
  exact D.E_congr fun ω => by rw [Finset.mul_sum]

/-- `E(c | A) = c` when `A` has positive probability. -/
theorem condE_const (hA : D.Pr A ≠ 0) (c : ℝ) : condE D A (fun _ => c) = c :=
  condE_eq_of_on D A _ c (fun _ _ => rfl) hA

/-- `E(· | A)` is monotone in the values on `A`. -/
theorem condE_mono (hA : 0 < D.Pr A) {X Y : Ω → ℝ} (h : ∀ ω, A ω → X ω ≤ Y ω) :
    condE D A X ≤ condE D A Y := by
  unfold condE
  refine div_le_div_of_nonneg_right ?_ hA.le
  unfold FiniteDesign.E
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (D.p_nonneg ω)
  by_cases hω : A ω
  · simpa [FiniteDesign.ind, hω] using h ω hω
  · simp [FiniteDesign.ind, hω]

/-- `|E(X | A)| ≤ E(|X| | A)`. -/
theorem abs_condE_le (hA : 0 < D.Pr A) (X : Ω → ℝ) :
    |condE D A X| ≤ condE D A (fun ω => |X ω|) := by
  have hneg : condE D A (fun ω => -|X ω|) = -condE D A (fun ω => |X ω|) := by
    rw [show (fun ω => -|X ω|) = fun ω => (-1) * |X ω| from funext fun _ => by ring,
      condE_const_mul]
    ring
  refine abs_le.mpr ⟨?_, condE_mono D A hA fun ω _ => le_abs_self _⟩
  rw [← hneg]
  exact condE_mono D A hA fun ω _ => neg_abs_le _

end CondE

/-! ### Balanced cluster randomization with `±1` assignments -/

/-- The [`±1` code](goal) of [a Boolean arm](hyp:b): `1` for treatment, `−1` for control. -/
def pm (b : Bool) : ℝ := if b then 1 else -1

lemma pm_eq (b : Bool) : pm b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
  cases b <;> norm_num [pm]

/-- The [linear exposure outcome model](goal) `Y_i(Z) = α_i + β_i Z_i + γ_i Σ_j C_ij Z_j`, with
[unit coefficients](hyp:α,β,γ) and [an exposure matrix](hyp:Cm), on `±1` assignments. -/
noncomputable def linExpOutcome {U : Type*} [Fintype U] (α β γ : U → ℝ) (Cm : U → U → ℝ) :
    U → (U → Bool) → ℝ :=
  fun i d => α i + β i * pm (d i) + γ i * ∑ j, Cm i j * pm (d j)

section Balanced

variable {U C : Type*} [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
variable (clus : U → C) (n₁ : ℕ) (hn : n₁ ≤ Fintype.card C)

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma ind_treated (i : U) (z : C → Bool) :
    FiniteDesign.ind (fun z : C → Bool => z (clus i) = true) z = unitTreatInd clus i z := by
  simp [FiniteDesign.ind, unitTreatInd, treatInd]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma ind_control (i : U) (z : C → Bool) :
    FiniteDesign.ind (fun z : C → Bool => z (clus i) = false) z = 1 - unitTreatInd clus i z := by
  unfold FiniteDesign.ind unitTreatInd treatInd
  cases h : z (clus i) <;> simp [h]

omit [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C] in
lemma pm_eq_unitTreatInd (j : U) (z : C → Bool) :
    pm (z (clus j)) = 2 * unitTreatInd clus j z - 1 := by
  rw [pm_eq]; rfl

omit [Fintype U] [DecidableEq U] in
/-- Under [the balanced design](hyp:hn), [unit `i` is treated with probability `K_T/K`](goal). -/
theorem Pr_treated (i : U) :
    (balancedDesign (C := C) n₁ hn).Pr (fun z => z (clus i) = true)
      = (n₁ : ℝ) / Fintype.card C := by
  rw [FiniteDesign.Pr, FiniteDesign.E_congr _ (ind_treated clus i)]
  exact E_unitTreatInd_balanced clus n₁ hn i

omit [Fintype U] [DecidableEq U] in
/-- Under [the balanced design](hyp:hn), [unit `i` is in control with probability
`1 − K_T/K`](goal). -/
theorem Pr_control (i : U) :
    (balancedDesign (C := C) n₁ hn).Pr (fun z => z (clus i) = false)
      = 1 - (n₁ : ℝ) / Fintype.card C := by
  rw [FiniteDesign.Pr, FiniteDesign.E_congr _ (ind_control clus i), FiniteDesign.E_sub,
    FiniteDesign.E_const, E_unitTreatInd_balanced clus n₁ hn i]

section Strict

variable (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C)
include h0 h1

omit [Fintype U] [DecidableEq U] [DecidableEq C] in
lemma p_pos : 0 < (n₁ : ℝ) / Fintype.card C := by
  have ha : (0 : ℝ) < n₁ := by exact_mod_cast h0
  have hb : (n₁ : ℝ) < Fintype.card C := by exact_mod_cast h1
  exact div_pos ha (by linarith)

omit [Fintype U] [DecidableEq U] [DecidableEq C] h0 in
lemma p_lt_one : (n₁ : ℝ) / Fintype.card C < 1 := by
  have : (n₁ : ℝ) < Fintype.card C := by exact_mod_cast h1
  have hK : (0 : ℝ) < Fintype.card C := by linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  rw [div_lt_one hK]; exact this

omit [Fintype U] [DecidableEq U] in
lemma Pr_treated_pos (i : U) :
    0 < (balancedDesign (C := C) n₁ hn).Pr (fun z => z (clus i) = true) := by
  rw [Pr_treated]; exact p_pos n₁ h0 h1

omit [Fintype U] [DecidableEq U] h0 in
lemma Pr_control_pos (i : U) :
    0 < (balancedDesign (C := C) n₁ hn).Pr (fun z => z (clus i) = false) := by
  rw [Pr_control]; linarith [p_lt_one n₁ h1]

omit [Fintype U] [DecidableEq U] in
/-- **Conditional gap of another unit's assignment.** Under [the balanced design with
`0 < K_T < K`](hyp:h0,h1), [`E[Z_j | Z_i = 1] − E[Z_j | Z_i = −1]` is `2` when `j` is in `i`'s
cluster and `−2/(K−1)` otherwise](goal). -/
theorem condE_pm_gap (i j : U) :
    condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = true)
        (fun z => pm (z (clus j)))
      - condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = false)
        (fun z => pm (z (clus j)))
      = if clus j = clus i then 2 else -2 / ((Fintype.card C : ℝ) - 1) := by
  have hEi := E_unitTreatInd_balanced clus n₁ hn i
  have hEj := E_unitTreatInd_balanced clus n₁ hn j
  have hEij := E_pair_balanced clus n₁ hn i j
  have hPT := Pr_treated clus n₁ hn i
  have hPC := Pr_control clus n₁ hn i
  set D := balancedDesign (C := C) n₁ hn
  set K : ℝ := (Fintype.card C : ℝ) with hK
  set m : ℝ := (n₁ : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast h0
  have hmK : m < K := by rw [hm, hK]; exact_mod_cast h1
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast h0
  have hK0 : K ≠ 0 := by linarith
  have hK1 : K - 1 ≠ 0 := by linarith
  have hKm : K - m ≠ 0 := by linarith
  have hT : condE D (fun z => z (clus i) = true) (fun z => pm (z (clus j)))
      = (2 * D.E (fun z => unitTreatInd clus i z * unitTreatInd clus j z) - m / K) / (m / K) := by
    unfold condE
    rw [hPT]
    congr 1
    rw [D.E_congr (fun z => show FiniteDesign.ind (fun z : C → Bool => z (clus i) = true) z
        * pm (z (clus j)) = 2 * (unitTreatInd clus i z * unitTreatInd clus j z)
          - unitTreatInd clus i z by
      rw [ind_treated, pm_eq_unitTreatInd]; ring), FiniteDesign.E_sub, FiniteDesign.E_const_mul,
      hEi]
  have hC : condE D (fun z => z (clus i) = false) (fun z => pm (z (clus j)))
      = (2 * (m / K - D.E (fun z => unitTreatInd clus i z * unitTreatInd clus j z))
          - (1 - m / K)) / (1 - m / K) := by
    unfold condE
    rw [hPC]
    congr 1
    rw [D.E_congr (fun z => show FiniteDesign.ind (fun z : C → Bool => z (clus i) = false) z
        * pm (z (clus j)) = 2 * unitTreatInd clus j z
          - 2 * (unitTreatInd clus i z * unitTreatInd clus j z)
          - 1 + unitTreatInd clus i z by
      rw [ind_control, pm_eq_unitTreatInd]; ring), FiniteDesign.E_add, FiniteDesign.E_sub,
      FiniteDesign.E_sub, FiniteDesign.E_const_mul, FiniteDesign.E_const_mul,
      FiniteDesign.E_const, hEi, hEj]
    ring
  rw [hT, hC, hEij]
  have h1p : 1 - m / K ≠ 0 := by
    rw [one_sub_div hK0]; exact div_ne_zero hKm hK0
  split_ifs with h
  · field_simp; ring
  · field_simp; ring

omit [Fintype U] [DecidableEq U] in
/-- **Covariance of two `±1` assignments.** Under [the balanced design with
`0 < K_T < K`](hyp:h0,h1), with `p = K_T/K`, [`Cov(Z_i, Z_j)` is `4p(1−p)` in a cluster and
`−4p(1−p)/(K−1)` across clusters](goal). -/
theorem cov_pm (i j : U) :
    (balancedDesign (C := C) n₁ hn).Cov (fun z => pm (z (clus i))) (fun z => pm (z (clus j)))
      = 4 * ((n₁ : ℝ) / Fintype.card C) * (1 - (n₁ : ℝ) / Fintype.card C)
        * (if clus i = clus j then 1 else -1 / ((Fintype.card C : ℝ) - 1)) := by
  have hEi := E_unitTreatInd_balanced clus n₁ hn i
  have hEj := E_unitTreatInd_balanced clus n₁ hn j
  have hEij := E_pair_balanced clus n₁ hn i j
  set D := balancedDesign (C := C) n₁ hn
  set K : ℝ := (Fintype.card C : ℝ) with hK
  set m : ℝ := (n₁ : ℝ) with hm
  have hmK : m < K := by rw [hm, hK]; exact_mod_cast h1
  have hm1 : 1 ≤ m := by rw [hm]; exact_mod_cast h0
  have hK0 : K ≠ 0 := by linarith
  have hK1 : K - 1 ≠ 0 := by linarith
  rw [FiniteDesign.Cov_eq,
    D.E_congr (fun z => show pm (z (clus i)) * pm (z (clus j))
      = 4 * (unitTreatInd clus i z * unitTreatInd clus j z) - 2 * unitTreatInd clus i z
        - 2 * unitTreatInd clus j z + 1 by
      rw [pm_eq_unitTreatInd, pm_eq_unitTreatInd]; ring),
    D.E_congr (fun z => pm_eq_unitTreatInd clus i z),
    D.E_congr (fun z => pm_eq_unitTreatInd clus j z)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const, hEi, hEj, hEij]
  by_cases h : clus i = clus j
  · rw [ite_eq_left h.symm, ite_eq_left h]; ring
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; field_simp; ring

omit [DecidableEq U] in
/-- **Covariance of a quadratic form.** Under [the balanced design with
`0 < K_T < K`](hyp:h0,h1), for [any matrix `Q`](hyp:Q), [`Σ_ij Q_ij Cov(Z_i, Z_j) =
4p(1−p) (Σ_ij Q_ij − (K/(K−1)) Σ_{C(i)≠C(j)} Q_ij)`](goal), `p = K_T/K`. -/
theorem sum_mul_cov_pm (Q : U → U → ℝ) :
    ∑ i, ∑ j, Q i j * (balancedDesign (C := C) n₁ hn).Cov (fun z => pm (z (clus i)))
        (fun z => pm (z (clus j)))
      = 4 * ((n₁ : ℝ) / Fintype.card C) * (1 - (n₁ : ℝ) / Fintype.card C)
        * (∑ i, ∑ j, Q i j - (Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1)
            * ∑ i, ∑ j, (if clus i = clus j then 0 else Q i j)) := by
  have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast (show 2 ≤ Fintype.card C by omega)
    linarith
  simp only [cov_pm clus n₁ hn h0 h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> field_simp <;> ring

end Strict

/-! ### The bias of the difference in means -/

section Bias


omit [DecidableEq U] in
/-- **Unit-level bias decomposition.** Under [the balanced design with every cluster of size
`m` and `0 < K_T < K`](hyp:hsize,h0,h1), for [any potential outcomes `μ`](hyp:μ) and [any
reference values `y1`, `y0`](hyp:y1,y0), [`E[τ̂_DIM] − (1/N) Σ_i (y1_i − y0_i) = (1/N) Σ_i
(E[Y_i − y1_i | Z_i = 1] − E[Y_i − y0_i | Z_i = −1])`](goal). -/
theorem E_dim_sub_eq_condE (m : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (μ : U → (U → Bool) → ℝ) (y1 y0 : U → ℝ) :
    (balancedDesign (C := C) n₁ hn).E (dim clus μ)
        - (1 / (Fintype.card U : ℝ)) * ∑ i, (y1 i - y0 i)
      = (1 / (Fintype.card U : ℝ)) * ∑ i,
          (condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = true)
              (fun z => μ i (lift clus z) - y1 i)
            - condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = false)
              (fun z => μ i (lift clus z) - y0 i)) := by
  set D := balancedDesign (C := C) n₁ hn
  set p : ℝ := (n₁ : ℝ) / Fintype.card C with hp
  have hp0 : 0 < p := p_pos n₁ h0 h1
  have hp1 : p < 1 := p_lt_one n₁ h1
  have h1p : 1 - p ≠ 0 := by linarith
  rw [E_dim_balanced clus μ m n₁ hsize hn h0 h1]
  unfold tauHat
  rw [FiniteDesign.E_const_mul,
    FiniteDesign.E_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hEi := E_unitTreatInd_balanced clus n₁ hn i
  rw [← hp] at hEi
  unfold condE
  rw [Pr_treated clus n₁ hn i, Pr_control clus n₁ hn i, ← hp,
    D.E_congr (fun z => show FiniteDesign.ind (fun z : C → Bool => z (clus i) = true) z
        * (μ i (lift clus z) - y1 i)
      = unitTreatInd clus i z * μ i (lift clus z) - y1 i * unitTreatInd clus i z by
      rw [ind_treated]; ring),
    D.E_congr (fun z => show FiniteDesign.ind (fun z : C → Bool => z (clus i) = false) z
        * (μ i (lift clus z) - y0 i)
      = μ i (lift clus z) - unitTreatInd clus i z * μ i (lift clus z) - y0 i
        + y0 i * unitTreatInd clus i z by
      rw [ind_control]; ring),
    D.E_congr (fun z => show (unitTreatInd clus i z / p - (1 - unitTreatInd clus i z) / (1 - p))
        * μ i (lift clus z)
      = (1 / p + 1 / (1 - p)) * (unitTreatInd clus i z * μ i (lift clus z))
        - 1 / (1 - p) * μ i (lift clus z) by
      field_simp; ring)]
  simp only [FiniteDesign.E_add, FiniteDesign.E_sub, FiniteDesign.E_const_mul,
    FiniteDesign.E_const]
  simp only [show D.E (unitTreatInd clus i) = p from hEi]
  field_simp
  ring

omit [DecidableEq U] in
/-- **Conditional gaps of a row-stochastic exposure.** Under [the balanced design with
`0 < K_T < K`](hyp:h0,h1), let [`C` have row `i` summing to one](hyp:hrow) and
`e_i = Σ_j C_ij Z_j`. Then [`E[Z_i − e_i | Z_i = 1] + E[e_i − Z_i | Z_i = −1] =
2 (K/(K−1)) Σ_{C(j)≠C(i)} C_ij`](goal). -/
theorem condE_gap_rowStochastic (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (Cm : U → U → ℝ)
    (i : U) (hrow : ∑ j, Cm i j = 1) :
    condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = true)
        (fun z => pm (z (clus i)) - ∑ j, Cm i j * pm (z (clus j)))
      + condE (balancedDesign (C := C) n₁ hn) (fun z => z (clus i) = false)
        (fun z => ∑ j, Cm i j * pm (z (clus j)) - pm (z (clus i)))
      = 2 * ((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
        * ∑ j, (if clus i = clus j then 0 else Cm i j) := by
  set D := balancedDesign (C := C) n₁ hn
  have hK1 : (Fintype.card C : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast (show 2 ≤ Fintype.card C by omega)
    linarith
  have hT := (Pr_treated_pos clus n₁ hn h0 h1 i).ne'
  have hC := (Pr_control_pos clus n₁ hn h1 i).ne'
  have hTe : condE D (fun z => z (clus i) = true)
      (fun z => pm (z (clus i)) - ∑ j, Cm i j * pm (z (clus j)))
      = condE D (fun z => z (clus i) = true)
        (fun z => (fun _ => (1 : ℝ)) z - ∑ j, Cm i j * pm (z (clus j))) :=
    condE_congr_on D _ fun z hz => by simp [pm, hz]
  have hCe : condE D (fun z => z (clus i) = false)
      (fun z => ∑ j, Cm i j * pm (z (clus j)) - pm (z (clus i)))
      = condE D (fun z => z (clus i) = false)
        (fun z => ∑ j, Cm i j * pm (z (clus j)) - (fun _ => (-1 : ℝ)) z) :=
    condE_congr_on D _ fun z hz => by simp [pm, hz]
  rw [hTe, hCe, condE_sub, condE_sub, condE_const D _ hT, condE_const D _ hC, condE_sum,
    condE_sum]
  simp only [condE_const_mul]
  have hgap : ∀ j, Cm i j * condE D (fun z => z (clus i) = true) (fun z => pm (z (clus j)))
      - Cm i j * condE D (fun z => z (clus i) = false) (fun z => pm (z (clus j)))
      = Cm i j * (if clus j = clus i then 2 else -2 / ((Fintype.card C : ℝ) - 1)) := fun j => by
    rw [← mul_sub, condE_pm_gap clus n₁ hn h0 h1]
  have key : 1 - ∑ j, Cm i j * condE D (fun z => z (clus i) = true) (fun z => pm (z (clus j)))
      + (∑ j, Cm i j * condE D (fun z => z (clus i) = false) (fun z => pm (z (clus j))) - -1)
      = 2 * ∑ j, Cm i j
        - ∑ j, Cm i j * (if clus j = clus i then 2 else -2 / ((Fintype.card C : ℝ) - 1)) := by
    rw [hrow, ← Finset.sum_congr rfl fun j _ => hgap j, Finset.sum_sub_distrib]; ring
  rw [key, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : clus i = clus j
  · rw [ite_eq_left h.symm, ite_eq_left h]; ring
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; field_simp; ring

omit [Fintype C] [DecidableEq C] in
/-- The linear exposure model is `linB` with baseline `α_i − β_i − γ_i Σ_j C_ij` and
interference matrix `2γ_i C_ij + 2β_i 1[i = j]`. -/
lemma linExpOutcome_eq_linB (α β γ : U → ℝ) (Cm : U → U → ℝ) :
    linExpOutcome α β γ Cm
      = linB (fun i => α i - β i - γ i * ∑ j, Cm i j)
          (fun i j => 2 * γ i * Cm i j + if j = i then 2 * β i else 0) := by
  funext i d
  simp only [linExpOutcome, linB, pm_eq, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_one]
  ring_nf

/-- **Exact bias under a linear exposure model.** Under [the balanced design with every
cluster of size `m > 0` and `0 < K_T < K`](hyp:hsize,hm,h0,h1), for [the outcome model
`Y_i = α_i + β_i Z_i + γ_i Σ_j C_ij Z_j` with any matrix `C`](hyp:α,β,γ,Cm), [`τ − E[τ̂_DIM] =
(2/N)(K/(K−1)) Σ_i γ_i Σ_{C(j)≠C(i)} C_ij`](goal), where `τ` is the all-treated minus
all-control average. -/
theorem bias_dim_linearExposure (m : ℕ) (hsize : ∀ c, (univ.filter fun i => clus i = c).card = m)
    (h0 : 0 < n₁) (h1 : n₁ < Fintype.card C) (hm : 0 < m) (α β γ : U → ℝ) (Cm : U → U → ℝ) :
    gate (linExpOutcome α β γ Cm)
        - (balancedDesign (C := C) n₁ hn).E (dim clus (linExpOutcome α β γ Cm))
      = 2 / (Fintype.card U : ℝ) * ((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1))
        * ∑ i, γ i * ∑ j, (if clus i = clus j then 0 else Cm i j) := by
  have hE : (balancedDesign (C := C) n₁ hn).E (dim clus (linExpOutcome α β γ Cm))
      = condE (balancedDesign (C := C) n₁ hn) (BothArms clus)
          (dim clus (linExpOutcome α β γ Cm)) := by
    rw [condE_dim_balanced clus _ m n₁ hsize hm hn h0 h1, E_dim_balanced clus _ m n₁ hsize hn h0 h1]
  have hb := bias_dim_balanced clus (fun i => α i - β i - γ i * ∑ j, Cm i j)
    (fun i j => 2 * γ i * Cm i j + if j = i then 2 * β i else 0) m n₁ hsize hm hn h0 h1
  rw [← linExpOutcome_eq_linB] at hb
  have hcut : cutMass (fun i j => 2 * γ i * Cm i j + if j = i then 2 * β i else 0) clus
      = 2 * ∑ i, γ i * ∑ j, (if clus i = clus j then 0 else Cm i j) := by
    unfold cutMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : clus i = clus j
    · simp [h]
    · have hji : j ≠ i := fun e => h (e ▸ rfl)
      simp [h, hji]; ring
  rw [hE]
  linear_combination -hb + ((Fintype.card C : ℝ) / ((Fintype.card C : ℝ) - 1)
    * (1 / (Fintype.card U : ℝ))) * hcut

end Bias

end Balanced

end ExperimentLib.Statistics.DesignBased
