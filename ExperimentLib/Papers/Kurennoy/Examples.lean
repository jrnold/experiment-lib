module

public import ExperimentLib.Papers.Kurennoy.Optimality
public import ExperimentLib.Core.Model.BipartiteERL

/-!
# The Example of Section 3.2 and the full-participation reduction

Two finite checks from Section 3.2 of Kurennoy (2026).

* **The Example.** With `Y_a = ∑_{r ∈ D(a)} (α(1 - S_r) + S_r Z_r)`, the GATE is
  `N⁻¹ ∑_a |D(a)|`, the reduced-graph estimator has `E[τ̂_drop] = q · GATE`, and EARL is
  unbiased, `E[τ̂_EARL] = GATE`, whatever `α`.
* **EARL at `q = 1`.** When every randomisation unit is allocated and `q = 1`, the EARL weights
  are the ERL weights `∑_{r ∈ D(a)} (Z_r - p)/(p(1-p))`, and EARL equals the ERL estimator of
  Harshaw et al. (`Bipartite.erl`, eq. (6)) with the exposure `H_a`, the share of treated
  connections, under the Bernoulli(`p`) design.

## Main results

* `example_gate`, `example_earl_unbiased`, `example_drop_biased`: the three claims of the Example.
* `earl_one_eq`: at `q = 1` with full allocation, EARL is the second form of eq. (6).
* `earl_one_eq_erl`: and it equals `Bipartite.erl`, the first form of eq. (6).

## References

* [kurennoy2026earl], Section 3.2.
* [harshaw2023erl], eq. (1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

set_option linter.unusedSectionVars false

/-! ### The Example -/

/-- The outcome function of the Example: `y_a(s, z) = ∑_{r ∈ D(a)} (α(1 - s_r) + s_r z_r)`. -/
noncomputable def exY (α : ℝ) (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  ∑ r ∈ D a, (α * (1 - ind (c r).1) + ind (c r).1 * ind (c r).2)

/-- The additive coefficients of the Example: `(β₀, β₁, β₂, β₃) = (0, α, 1, 0)` on `D(a)`. -/
noncomputable def exBeta (α : ℝ) (D : A → Finset R) (a : A) (r : R) : Fin 4 → ℝ :=
  if r ∈ D a then ![0, α, 1, 0] else 0

lemma exY_eq_sum_contrib (α : ℝ) (D : A → Finset R) (a : A) (c : Cfg R) :
    exY α D a c = ∑ r, contrib (exBeta α D a r) (c r) := by
  rw [exY, ← Finset.sum_subset (subset_univ (D a)) fun r _ hr => ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    simp [exBeta, hr, contrib]
  · simp [exBeta, hr, contrib]

lemma assumption2_exY (α : ℝ) (D : A → Finset R) : Assumption2 D (exY α D) := by
  intro a
  refine ⟨fun c c' h => ?_, fun c c' hs hz => ?_⟩
  · exact Finset.sum_congr rfl fun r hr => by rw [h r hr]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [hs r]
    cases hc : (c' r).1
    · simp [ind]
    · rw [hz r hr (by rw [hs r, hc])]

lemma gammaA_exY (α : ℝ) (D : A → Finset R) (a : A) :
    gammaA (exY α D a) = (D a).card := by
  rw [gammaA_of_additive (exY_eq_sum_contrib α D a)]
  rw [← Finset.sum_subset (subset_univ (D a)) fun r _ hr => by simp [exBeta, hr]]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp [exBeta, hr]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

/-- The outcomes of the Example as random variables. -/
noncomputable def exYRV (α : ℝ) (D : A → Finset R) (S Z : Ω → R → Bool) (a : A) (ω : Ω) : ℝ :=
  exY α D a (cfg S Z ω)

lemma eOf_exYRV (h : Assumption1 q p P S Z) (α : ℝ) (D : A → Finset R) :
    eOf P S Z (exYRV α D S Z) = exY α D :=
  funext fun a => funext (condMean_comp_cfg h (exY α D a))

/-- **Example (Section 3.2), the GATE.** In the Example, `GATE = N⁻¹ ∑_a |D(a)|`. -/
theorem example_gate (h : Assumption1 q p P S Z) (α : ℝ) (D : A → Finset R) :
    gate (eOf P S Z (exYRV α D S Z)) = (1 / (Fintype.card A : ℝ)) * ∑ a, ((D a).card : ℝ) := by
  rw [eOf_exYRV h, gate]
  simp only [gammaA_exY]

/-- **Example (Section 3.2), EARL.** In the Example, `E[τ̂_EARL] = GATE` for every `α`. -/
theorem example_earl_unbiased (h : Assumption1 q p P S Z) (α : ℝ) (D : A → Finset R) :
    ∫ ω, earlRV q p D S Z (exYRV α D S Z) ω ∂P = gate (eOf P S Z (exYRV α D S Z)) := by
  refine earl_unbiased h D (fun a => h.integrable_comp (exY α D a)) ?_ ?_
  · rw [eOf_exYRV h]; exact assumption2_exY α D
  · rw [eOf_exYRV h]; exact fun a => ⟨_, exY_eq_sum_contrib α D a⟩

/-- **Example (Section 3.2), the reduced-graph estimator.** In the Example,
`E[τ̂_drop] = q · GATE` for every `α`: dropping the unallocated units biases ERL by the factor
`q`. -/
theorem example_drop_biased (h : Assumption1 q p P S Z) (α : ℝ) (D : A → Finset R) :
    ∫ ω, estCRV ind p D S Z (exYRV α D S Z) ω ∂P = q * gate (eOf P S Z (exYRV α D S Z)) := by
  have hI : ∀ a, Integrable (exYRV α D S Z a) P := fun a => h.integrable_comp (exY α D a)
  rw [integral_estCRV_eq h ind D hI fun a => by
      rw [eOf_exYRV h]; exact (assumption2_exY α D a).2,
    example_earl_unbiased h α D]
  simp [ind]

/-! ### EARL at `q = 1` -/

/-- The exposure `H_a`: the share of treated units among the connections of `a` (eq. (5));
`0` for an isolated unit. -/
noncomputable def Hsh (D : A → Finset R) (a : A) (c : Cfg R) : ℝ :=
  ((D a).card : ℝ)⁻¹ * ∑ r ∈ D a, ind (c r).2

/-- **EARL at `q = 1`, second form of eq. (6).** If every randomisation unit is allocated, EARL
with `q = 1` is `N⁻¹ ∑_a ∑_{r ∈ D(a)} (Z_r - p)/(p(1-p)) Y_a`. -/
theorem earl_one_eq (p : ℝ) (D : A → Finset R) (c : Cfg R) (hc : ∀ r, (c r).1 = true)
    (y : A → ℝ) :
    earl 1 p D c y = (1 / (Fintype.card A : ℝ)) * ∑ a, (∑ r ∈ D a, zt p (c r).2) * y a := by
  simp only [earl, estC, phiC, wEarl, hc, ind, ite_true, div_one, one_mul]

section ERL

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- The Bernoulli(`p`) assignment design with every unit allocated (`q = 1`). -/
noncomputable def fullDes : FiniteDesign (Cfg R) := des 1 p zero_le_one le_rfl hp0 hp1

lemma fullDes_E_single (r : R) (g : Bool → ℝ) :
    (fullDes (R := R) hp0 hp1).E (fun c => g (c r).2) = p * g true + (1 - p) * g false := by
  rw [fullDes, des_E_single zero_le_one le_rfl hp0 hp1 r (fun v => g v.2)]
  simp [cellW, Fintype.sum_prod_type]

lemma fullDes_E_two {r r' : R} (hr : r ≠ r') (g k : Bool → ℝ) :
    (fullDes (R := R) hp0 hp1).E (fun c => g (c r).2 * k (c r').2) =
      (p * g true + (1 - p) * g false) * (p * k true + (1 - p) * k false) := by
  rw [fullDes, des_E_two zero_le_one le_rfl hp0 hp1 hr (fun v => g v.2) (fun v => k v.2)]
  simp [cellW, Fintype.sum_prod_type]

lemma fullDes_E_Hsh (D : A → Finset R) (a : A) (hD : (D a).Nonempty) :
    (fullDes (R := R) hp0 hp1).E (Hsh D a) = p := by
  have hn : ((D a).card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  have hi : ∀ i : R, (fullDes (R := R) hp0 hp1).E (fun c => ind (c i).2) = p := fun i => by
    have := fullDes_E_single hp0 hp1 i ind
    simpa [ind] using this
  unfold Hsh
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sum, Finset.sum_congr rfl fun i _ => hi i,
    sum_const, nsmul_eq_mul]
  field_simp

lemma fullDes_E_centered_sq (D : A → Finset R) (a : A) :
    (fullDes (R := R) hp0 hp1).E (fun c => (∑ r ∈ D a, (ind (c r).2 - p)) ^ 2) =
      (D a).card * (p * (1 - p)) := by
  have hsq : (fun c : Cfg R => (∑ r ∈ D a, (ind (c r).2 - p)) ^ 2) =
      fun c => ∑ r ∈ D a, ∑ r' ∈ D a, (ind (c r).2 - p) * (ind (c r').2 - p) := by
    funext c; rw [sq, Finset.sum_mul_sum]
  rw [hsq, FiniteDesign.E_sum]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [FiniteDesign.E_sum, ← Finset.add_sum_erase _ _ hr]
  rw [Finset.sum_eq_zero fun r' hr' => ?_]
  · have := fullDes_E_single hp0 hp1 r (fun b => (ind b - p) * (ind b - p))
    rw [this]
    simp [ind]; ring
  · have := fullDes_E_two hp0 hp1 (Finset.ne_of_mem_erase hr').symm (fun b => ind b - p)
      (fun b => ind b - p)
    rw [this]
    simp [ind]; ring

lemma fullDes_Var_Hsh (D : A → Finset R) (a : A) (hD : (D a).Nonempty) :
    (fullDes (R := R) hp0 hp1).Var (Hsh D a) = p * (1 - p) / (D a).card := by
  have hn : ((D a).card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  unfold FiniteDesign.Var
  rw [fullDes_E_Hsh hp0 hp1 D a hD]
  have : ∀ c : Cfg R, (Hsh D a c - p) ^ 2 =
      ((D a).card : ℝ)⁻¹ ^ 2 * (∑ r ∈ D a, (ind (c r).2 - p)) ^ 2 := fun c => by
    rw [Hsh, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [FiniteDesign.E_congr _ this, FiniteDesign.E_const_mul, fullDes_E_centered_sq]
  field_simp

/-- **EARL at `q = 1` (Section 3.2): "setting `q = 1` formally recovers ERL".** If every
randomisation unit is allocated, EARL with `q = 1` equals the ERL estimator of Harshaw et al.
(`Bipartite.erl`) with exposure `H_a` under the Bernoulli(`p`) design, `0 < p < 1`: the first
form of eq. (6). -/
theorem earl_one_eq_erl (hp0 : 0 < p) (hp1 : p < 1) (D : A → Finset R) (c : Cfg R)
    (hc : ∀ r, (c r).1 = true) (y : A → ℝ) :
    earl 1 p D c y = Bipartite.erl (fullDes hp0.le hp1.le) (Hsh D) (fun a _ => y a) c := by
  rw [earl_one_eq p D c hc, Bipartite.erl]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Bipartite.tauI]
  rcases (D a).eq_empty_or_nonempty with he | hD
  · have h0 : Hsh D a = fun _ => 0 := by funext c'; simp [Hsh, he]
    simp [he, h0, FiniteDesign.E, FiniteDesign.Var]
  · have hn : ((D a).card : ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
    have hpq : p * (1 - p) ≠ 0 := mul_ne_zero hp0.ne' (by linarith)
    rw [fullDes_E_Hsh hp0.le hp1.le D a hD, fullDes_Var_Hsh hp0.le hp1.le D a hD, Hsh]
    simp only [zt, ← Finset.sum_div, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp

end ERL

end ExperimentLib.Kurennoy
