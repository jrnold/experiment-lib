module

public import ExperimentLib.Papers.Kurennoy.Design

/-!
# Unbiasedness of EARL (Theorem 3.2(b) and Remark 1)

Under A1, the expectation of `φ_a(S, Z) Y_a` is the design expectation of `φ_a e_a`, where
`e_a = E[Y_a | S, Z]`. Under A2(i) and A3 that is `γ_a = μ_a(1,1) - μ_a(1,0)` (Remark 1), and
averaging over `a` gives `E[τ̂_EARL] = GATE` (Theorem 3.2(b)). A2(ii) is not needed for (b).

## Main results

* `integral_comp_cfg_mul_eq`: `E[g(S, Z) Y_a] = E_design[g e_a]`.
* `integral_earlRV`: `E[τ̂_EARL] = N⁻¹ ∑_a E_design[φ_a e_a]`, for any outcome model.
* `integral_phi_mul_eq_gammaA` (**Remark 1**): `E[γ̂_a] = γ_a`.
* `earl_unbiased` (**Theorem 3.2(b)**): `E[τ̂_EARL] = GATE`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

namespace Assumption1

/-- A function of the configuration is bounded. -/
lemma abs_le_sum (g : Cfg R → ℝ) (c : Cfg R) : |g c| ≤ ∑ c', |g c'| :=
  Finset.single_le_sum (f := fun c' => |g c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)

/-- A function of the configuration is integrable. -/
lemma integrable_comp (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) :
    Integrable (fun ω => g (cfg S Z ω)) P :=
  Integrable.of_bound ((measurable_of_finite g).comp h.measurable_cfg).aestronglyMeasurable
    (∑ c', |g c'|) (ae_of_all _ fun ω => by simpa using abs_le_sum g (cfg S Z ω))

/-- A function of the configuration times an integrable variable is integrable. -/
lemma integrable_comp_mul (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) {f : Ω → ℝ}
    (hf : Integrable f P) : Integrable (fun ω => g (cfg S Z ω) * f ω) P :=
  hf.bdd_mul ((measurable_of_finite g).comp h.measurable_cfg).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using abs_le_sum g (cfg S Z ω))

end Assumption1

/-- `E[g(S, Z) Y_a] = E_design[g e_a]` under A1. -/
lemma integral_comp_cfg_mul_eq (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (g : Cfg R → ℝ) (a : A) :
    ∫ ω, g (cfg S Z ω) * Y a ω ∂P = h.design.E fun c => g c * eOf P S Z Y a c :=
  integral_comp_mul_eq_E h (hY a) g

/-- `E[τ̂_EARL] = N⁻¹ ∑_a E_design[φ_a e_a]` under A1, for any integrable outcomes. -/
theorem integral_earlRV (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) :
    ∫ ω, earlRV q p D S Z Y ω ∂P =
      (1 / (Fintype.card A : ℝ)) * ∑ a, h.design.E fun c => phi q p D a c * eOf P S Z Y a c := by
  simp only [earlRV, earl, estC]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => h.integrable_comp_mul _ (hY a)]
  congr 1
  exact Finset.sum_congr rfl fun a _ => integral_comp_cfg_mul_eq h hY (phi q p D a) a

/-- **Remark 1.** Under A1, with `Y_a` integrable, if `e_a` is local to `D(a)` (A2(i)) and
additive (A3), the unit-level estimate `γ̂_a = φ_a Y_a` is unbiased for
`γ_a = μ_a(1, 1) - μ_a(1, 0)`. -/
theorem integral_phi_mul_eq_gammaA (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hY : ∀ a, Integrable (Y a) P) (a : A)
    (hloc : IsLocal (D a) (eOf P S Z Y a)) (hadd : Additive (eOf P S Z Y a)) :
    ∫ ω, phi q p D a (cfg S Z ω) * Y a ω ∂P = gammaA (eOf P S Z Y a) := by
  rw [integral_comp_cfg_mul_eq h hY]
  exact E_phi_mul_eq_gammaA h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a hloc hadd

/-- **Remark 1**, with the paper's hypotheses A1–A3. -/
theorem remark_1 (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) (a : A) :
    ∫ ω, phi q p D a (cfg S Z ω) * Y a ω ∂P = gammaA (eOf P S Z Y a) :=
  integral_phi_mul_eq_gammaA h D hY a (h2 a).1 (h3 a)

/-- **Theorem 3.2(b).** Under A1, with integrable outcomes and Assumptions A2 and A3, EARL is
unbiased for the GATE: `E[τ̂_EARL] = GATE`. -/
theorem earl_unbiased (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (h2 : Assumption2 D (eOf P S Z Y))
    (h3 : Assumption3 (eOf P S Z Y)) :
    ∫ ω, earlRV q p D S Z Y ω ∂P = gate (eOf P S Z Y) := by
  rw [integral_earlRV h D hY, gate]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_comp_cfg_mul_eq h hY]
  exact remark_1 h D hY h2 h3 a

end ExperimentLib.Kurennoy
