module

public import ExperimentLib.Papers.Kurennoy.Independence
public import ExperimentLib.Papers.Kurennoy.Optimality
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The unbiased variance estimator (Theorem 3.5, Step 1)

Under A3* the conditional means are `e_a = B₀ + B₁ G_a + B₂ F_a`. The paper's variance estimator
is `V̂ = N⁻² ∑_{a₁, a₂} Y_{a₁} Y_{a₂} R_{a₁,a₂}` (eq. (19)), with `R = 0` for pairs that share no
randomisation unit and `R_{a₁,a₂} = φ_{a₁} φ_{a₂} - cᵀ(m - E[m])` for overlapping pairs (eq. (18)),
where `m` is the vector of 8 monomials
`(G₁, F₁, G₂, F₂, G₁G₂, G₁F₂, F₁G₂, F₁F₂)` off the diagonal and of 5 monomials
`(G, F, G², GF, F²)` on it, and `c` solves `Σ c = u` with `Σ` the design covariance matrix of `m`
and `u` the coordinate vector of the last monomial. The paper takes `c = Σ⁻¹ u` under A6; we
allow any solution of `Σ c = u` (`IsCalibrated`), which `Σ⁻¹ u` is whenever `Σ` is invertible
(`isCalibrated_inv_mulVec`).

We prove the first claim of Theorem 3.5: `E[V̂] = Var(τ̂_EARL)` for every `N` (`integral_vHat`),
and its form with the paper's `c = Σ⁻¹ u` (`integral_vHat_inv`).

## Main definitions

* `corr`: the centered correction `∑_i c_i (m_i - E[m_i])`.
* `mOff`, `mDiag`: the monomial vectors.
* `rW`: the weights `R_{a₁,a₂}`; `vHat`: the estimator `V̂`.

## Main results

* `integral_vHat` (**Theorem 3.5**, first claim): `E[V̂] = Var(τ̂_EARL)`.
* `integral_vHat_inv`: the same with the paper's `c = Σ⁻¹ u`, for invertible `Σ`.

## References

* [kurennoy2026earl], Section 3.4, eqs. (18)–(19), and the proof of Theorem 3.5, Step 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

set_option linter.unusedSectionVars false

/-! ### Calibrated corrections -/

section Calib

variable {X : Type*} [Fintype X] (d : FiniteDesign X) {ι : Type*} [Fintype ι]

/-- The centered correction `cᵀ(m - E[m])`. -/
noncomputable def corr (m : ι → X → ℝ) (c : ι → ℝ) (x : X) : ℝ :=
  ∑ i, c i * (m i x - d.E (m i))

/-- `c` solves `Σ c = u`, with `Σ` the design covariance matrix of `m`. -/
def IsCalibrated (m : ι → X → ℝ) (c u : ι → ℝ) : Prop :=
  ∀ j, ∑ i, d.Cov (m j) (m i) * c i = u j

/-- The paper's choice `c = Σ⁻¹ u` is calibrated when `Σ` is invertible. -/
lemma isCalibrated_inv_mulVec [DecidableEq ι] (m : ι → X → ℝ) (u : ι → ℝ)
    (hM : IsUnit (Matrix.of fun i j => d.Cov (m i) (m j)).det) :
    IsCalibrated d m ((Matrix.of fun i j => d.Cov (m i) (m j))⁻¹.mulVec u) u := by
  intro j
  have := congrFun (show (Matrix.of fun i j => d.Cov (m i) (m j)).mulVec
      ((Matrix.of fun i j => d.Cov (m i) (m j))⁻¹.mulVec u) = u by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]) j
  simpa [Matrix.mulVec, dotProduct] using this

lemma E_corr (m : ι → X → ℝ) (c : ι → ℝ) : d.E (corr d m c) = 0 := by
  unfold corr
  rw [FiniteDesign.E_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [FiniteDesign.E_const_mul, FiniteDesign.E_sub, FiniteDesign.E_const, sub_self, mul_zero]

lemma Cov_sub_const_left (X' Y : X → ℝ) (k : ℝ) :
    d.Cov (fun x => X' x - k) Y = d.Cov X' Y := by
  unfold FiniteDesign.Cov
  rw [FiniteDesign.E_sub, FiniteDesign.E_const]
  exact d.E_congr fun x => by ring

/-- A calibrated correction reproduces `u` against each monomial: `E[cᵀ(m - E m) m_j] = u_j`. -/
lemma E_corr_mul {m : ι → X → ℝ} {c u : ι → ℝ} (hc : IsCalibrated d m c u) (j : ι) :
    d.E (fun x => corr d m c x * m j x) = u j := by
  have hcov := d.Cov_eq (corr d m c) (m j)
  rw [E_corr, zero_mul, sub_zero] at hcov
  rw [← hcov, ← hc j]
  unfold corr
  rw [FiniteDesign.Cov_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FiniteDesign.Cov_const_mul_left, Cov_sub_const_left, FiniteDesign.Cov_comm, mul_comm]

end Calib

/-! ### Monomials -/

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- The 8 monomials of an off-diagonal pair, `(G₁, F₁, G₂, F₂, G₁G₂, G₁F₂, F₁G₂, F₁F₂)`. -/
noncomputable def mOff (D : A → Finset R) (a₁ a₂ : A) : Fin 8 → Cfg R → ℝ :=
  ![Gsh D a₁, Fsh D a₁, Gsh D a₂, Fsh D a₂,
    fun c => Gsh D a₁ c * Gsh D a₂ c, fun c => Gsh D a₁ c * Fsh D a₂ c,
    fun c => Fsh D a₁ c * Gsh D a₂ c, fun c => Fsh D a₁ c * Fsh D a₂ c]

/-- The 5 monomials of a diagonal pair, `(G, F, G², GF, F²)`. -/
noncomputable def mDiag (D : A → Finset R) (a : A) : Fin 5 → Cfg R → ℝ :=
  ![Gsh D a, Fsh D a, fun c => Gsh D a c * Gsh D a c, fun c => Gsh D a c * Fsh D a c,
    fun c => Fsh D a c * Fsh D a c]

/-- `u` selecting the last monomial. -/
def uLast (n : ℕ) : Fin (n + 1) → ℝ := fun i => if i = Fin.last n then 1 else 0

/-- The weights `R_{a₁,a₂}` of eq. (18). -/
noncomputable def rW (d : FiniteDesign (Cfg R)) (q p : ℝ) (D : A → Finset R)
    (cOff : A → A → Fin 8 → ℝ) (cDiag : A → Fin 5 → ℝ) (a₁ a₂ : A) (c : Cfg R) : ℝ :=
  if Disjoint (D a₁) (D a₂) then 0
  else if a₁ = a₂ then phi q p D a₁ c * phi q p D a₁ c - corr d (mDiag D a₁) (cDiag a₁) c
  else phi q p D a₁ c * phi q p D a₂ c - corr d (mOff D a₁ a₂) (cOff a₁ a₂) c

/-- The paper's off-diagonal correction `c = Σ⁻¹ u`, with `Σ` the design covariance matrix of
`mOff` (Lean's `⁻¹` is `0` when `Σ` is singular). -/
noncomputable def cOffInv (d : FiniteDesign (Cfg R)) (D : A → Finset R) (a₁ a₂ : A) :
    Fin 8 → ℝ :=
  (Matrix.of fun i j => d.Cov (mOff D a₁ a₂ i) (mOff D a₁ a₂ j))⁻¹.mulVec (uLast 7)

/-- The paper's diagonal correction `c = Σ⁻¹ u` for `mDiag`. -/
noncomputable def cDiagInv (d : FiniteDesign (Cfg R)) (D : A → Finset R) (a : A) : Fin 5 → ℝ :=
  (Matrix.of fun i j => d.Cov (mDiag D a i) (mDiag D a j))⁻¹.mulVec (uLast 4)

/-- Products of A3* means expand in the off-diagonal monomials. -/
lemma mul_eq_off (D : A → Finset R) (a₁ a₂ : A) (B B' : Fin 3 → ℝ) (c : Cfg R) :
    (B 0 + B 1 * Gsh D a₁ c + B 2 * Fsh D a₁ c) * (B' 0 + B' 1 * Gsh D a₂ c + B' 2 * Fsh D a₂ c)
      = B 0 * B' 0 + ∑ i, ![B 1 * B' 0, B 2 * B' 0, B 0 * B' 1, B 0 * B' 2, B 1 * B' 1,
          B 1 * B' 2, B 2 * B' 1, B 2 * B' 2] i * mOff D a₁ a₂ i c := by
  simp [Fin.sum_univ_eight, mOff]; ring

/-- Squares of A3* means expand in the diagonal monomials. -/
lemma sq_eq_diag (D : A → Finset R) (a : A) (B : Fin 3 → ℝ) (c : Cfg R) :
    (B 0 + B 1 * Gsh D a c + B 2 * Fsh D a c) * (B 0 + B 1 * Gsh D a c + B 2 * Fsh D a c)
      = B 0 * B 0 + ∑ i, ![2 * B 0 * B 1, 2 * B 0 * B 2, B 1 * B 1, 2 * B 1 * B 2, B 2 * B 2] i *
          mDiag D a i c := by
  simp [Fin.sum_univ_five, mDiag]; ring

/-- `E[cᵀ(m - E m) · (B₀ + ∑ bᵢ mᵢ)] = ∑ bᵢ uᵢ`. -/
lemma E_corr_mul_expand {X ι : Type*} [Fintype X] [Fintype ι] (d : FiniteDesign X)
    {m : ι → X → ℝ} {c u : ι → ℝ} (hc : IsCalibrated d m c u) (b₀ : ℝ) (b : ι → ℝ) :
    d.E (fun x => corr d m c x * (b₀ + ∑ i, b i * m i x)) = ∑ i, b i * u i := by
  have : ∀ x, corr d m c x * (b₀ + ∑ i, b i * m i x) =
      b₀ * corr d m c x + ∑ i, b i * (corr d m c x * m i x) := fun x => by
    rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  rw [d.E_congr this, FiniteDesign.E_add, FiniteDesign.E_const_mul, E_corr, mul_zero, zero_add,
    FiniteDesign.E_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [FiniteDesign.E_const_mul, E_corr_mul d hc]

/-! ### The estimator -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

/-- The variance estimator `V̂ = N⁻² ∑_{a₁,a₂} Y_{a₁} Y_{a₂} R_{a₁,a₂}` (eq. (19)). -/
noncomputable def vHat (d : FiniteDesign (Cfg R)) (q p : ℝ) (D : A → Finset R)
    (cOff : A → A → Fin 8 → ℝ) (cDiag : A → Fin 5 → ℝ) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ)
    (ω : Ω) : ℝ :=
  (1 / (Fintype.card A : ℝ)) ^ 2 *
    ∑ a₁, ∑ a₂, Y a₁ ω * Y a₂ ω * rW d q p D cOff cDiag a₁ a₂ (cfg S Z ω)

/-- The unit-level estimate `γ̂_a = φ_a Y_a`. -/
noncomputable def gHat (q p : ℝ) (D : A → Finset R) (S Z : Ω → R → Bool) (Y : A → Ω → ℝ)
    (a : A) (ω : Ω) : ℝ :=
  phi q p D a (cfg S Z ω) * Y a ω

lemma memLp_gHat (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hL2 : ∀ a, MemLp (Y a) 2 P) (a : A) : MemLp (gHat q p D S Z Y a) 2 P :=
  (hL2 a).of_le_mul (c := Kw q p D)
    ((measurable_phi_cfg h D a).aestronglyMeasurable.mul (hL2 a).aestronglyMeasurable)
    (ae_of_all _ fun ω => by
      rw [gHat, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_phi_le h.q_pos h.p_pos h.p_lt_one D a _)
        (abs_nonneg _))

/-- `Var(τ̂_EARL) = N⁻² ∑_{a₁,a₂} Cov(γ̂_{a₁}, γ̂_{a₂})`. -/
lemma variance_earlRV_eq_sum_cov (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hL2 : ∀ a, MemLp (Y a) 2 P) :
    variance (earlRV q p D S Z Y) P = (1 / (Fintype.card A : ℝ)) ^ 2 *
      ∑ a₁, ∑ a₂, cov[gHat q p D S Z Y a₁, gHat q p D S Z Y a₂; P] := by
  have hE : earlRV q p D S Z Y =
      fun ω => (1 / (Fintype.card A : ℝ)) * ∑ a, gHat q p D S Z Y a ω := rfl
  rw [← covariance_self (by rw [hE]; exact (Finset.aemeasurable_fun_sum _ fun a _ =>
      (memLp_gHat h D hL2 a).aestronglyMeasurable.aemeasurable).const_mul _), hE,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (memLp_gHat h D hL2) (memLp_gHat h D hL2)]
  ring

/-- Under A4*, `E[Y_a² | S, Z] = e_a² + E[ε_a²]`. -/
lemma condMean_sq (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ} (hYm : ∀ a, Measurable (Y a))
    (hL2 : ∀ a, MemLp (Y a) 2 P) (h4 : Assumption4Star P S Z Y) (a : A) (c : Cfg R) :
    condMean P S Z (fun ω => Y a ω * Y a ω) c =
      eOf P S Z Y a c * eOf P S Z Y a c + ∫ ω, err P S Z Y a ω * err P S Z Y a ω ∂P := by
  set e := eOf P S Z Y a
  set ε := err P S Z Y a
  have hεL2 : MemLp ε 2 P := (hL2 a).sub (memLp_comp_cfg h e)
  have hYI : Integrable (Y a) P := (hL2 a).integrable one_le_two
  have hεI : Integrable ε P := hεL2.integrable one_le_two
  have hpt : (fun ω => Y a ω * Y a ω) = fun ω => ((fun c => e c * e c) (cfg S Z ω) +
      (fun c => 2 * e c) (cfg S Z ω) * ε ω) + ε ω * ε ω := by
    funext ω; simp only [ε, err, e]; ring
  have hε0 : condMean P S Z ε c = 0 := by
    have : condMean P S Z ε c =
        condMean P S Z (Y a) c - condMean P S Z (fun ω => e (cfg S Z ω)) c :=
      condMean_sub hYI (h.integrable_comp e) c
    rw [this, condMean_comp_cfg h e c]
    exact sub_self _
  have hind : IndepFun (fun ω => ε ω * ε ω) (cfg S Z) P :=
    h4.2.comp (φ := fun x : A → ℝ => x a * x a) (ψ := id) (by fun_prop) measurable_id
  rw [hpt, condMean_add (f := fun ω => (fun c => e c * e c) (cfg S Z ω) +
      (fun c => 2 * e c) (cfg S Z ω) * ε ω) (g := fun ω => ε ω * ε ω)
      ((h.integrable_comp (fun c => e c * e c)).add
        (h.integrable_comp_mul (fun c => 2 * e c) hεI))
      (integrable_mul_of_memLp hεL2 hεL2),
    condMean_add (f := fun ω => (fun c => e c * e c) (cfg S Z ω))
      (g := fun ω => (fun c => 2 * e c) (cfg S Z ω) * ε ω)
      (h.integrable_comp (fun c => e c * e c)) (h.integrable_comp_mul (fun c => 2 * e c) hεI),
    condMean_comp_cfg h (fun c => e c * e c) c, condMean_comp_mul h (fun c => 2 * e c) ε c, hε0,
    condMean_of_indepFun (f := fun ω => ε ω * ε ω) h
      ((measurable_err h hYm a).mul (measurable_err h hYm a)) hind c]
  ring

/-- `E[γ̂_a] = E_design[φ_a e_a]`. -/
lemma integral_gHat (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) (a : A) :
    ∫ ω, gHat q p D S Z Y a ω ∂P = h.design.E fun c => phi q p D a c * eOf P S Z Y a c :=
  integral_comp_cfg_mul_eq h hY _ a

/-- Under A3*, `E[γ̂_a] = B₂` for a non-isolated unit. -/
lemma integral_gHat_eq (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hY : ∀ a, Integrable (Y a) P) {a : A} (ha : (D a).Nonempty) {B : Fin 3 → ℝ}
    (hB : ∀ c, eOf P S Z Y a c = B 0 + B 1 * Gsh D a c + B 2 * Fsh D a c) :
    ∫ ω, gHat q p D S Z Y a ω ∂P = B 2 := by
  rw [integral_gHat h D hY]
  have : ∀ c, phi q p D a c * eOf P S Z Y a c = B 0 * phi q p D a c +
      B 1 * (phi q p D a c * Gsh D a c) + B 2 * (phi q p D a c * Fsh D a c) := fun c => by
    rw [hB]; ring
  rw [h.design.E_congr this, FiniteDesign.E_add, FiniteDesign.E_add, FiniteDesign.E_const_mul,
    FiniteDesign.E_const_mul, FiniteDesign.E_const_mul]
  have h0 := E_phi h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a
  have h1 := E_phi_mul_Gsh h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a
  have h2 := E_phi_mul_Fsh h.q_pos h.q_lt_one h.p_pos h.p_lt_one D ha
  simp only [Assumption1.design] at *
  rw [h0, h1, h2]; ring

lemma isLocal_of_star {D : A → Finset R} {a : A} {f : Cfg R → ℝ} {B : Fin 3 → ℝ}
    (hB : ∀ c, f c = B 0 + B 1 * Gsh D a c + B 2 * Fsh D a c) : IsLocal (D a) f :=
  fun c c' hcc => by rw [hB, hB, Gsh_isLocal D a c c' hcc, Fsh_isLocal D a c c' hcc]

/-- **Theorem 3.5, first claim: `V̂` is unbiased.** Under A1, A3* and A4*, with measurable
square-integrable outcomes, and with every correction vector calibrated (`Σ c = u`, for instance
`c = Σ⁻¹ u` when `Σ` is invertible, as A6 guarantees), `E[V̂] = Var(τ̂_EARL)` for every `N`. -/
theorem integral_vHat (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hL2 : ∀ a, MemLp (Y a) 2 P)
    (h3 : Assumption3Star D (eOf P S Z Y)) (h4 : Assumption4Star P S Z Y)
    {cOff : A → A → Fin 8 → ℝ} {cDiag : A → Fin 5 → ℝ}
    (hOff : ∀ a₁ a₂, a₁ ≠ a₂ → ¬ Disjoint (D a₁) (D a₂) →
      IsCalibrated h.design (mOff D a₁ a₂) (cOff a₁ a₂) (uLast 7))
    (hDiag : ∀ a, (D a).Nonempty → IsCalibrated h.design (mDiag D a) (cDiag a) (uLast 4)) :
    ∫ ω, vHat h.design q p D cOff cDiag S Z Y ω ∂P = variance (earlRV q p D S Z Y) P := by
  have hY : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  have h4' : Assumption4 P S Z Y := h4.assumption4 h hYm hL2
  set d := h.design
  set e := eOf P S Z Y
  set N : ℝ := (Fintype.card A : ℝ)
  have hvar := variance_earlRV_eq_sum_cov h D hL2
  rw [hvar]
  unfold vHat
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ fun a₁ _ => integrable_finsetSum _ fun a₂ _ =>
    (h.integrable_comp_mul (rW d q p D cOff cDiag a₁ a₂)
      (integrable_mul_of_memLp (hL2 a₁) (hL2 a₂))).congr (ae_of_all _ fun ω => by
        simp only; ring)]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [integral_finsetSum _ fun a₂ _ =>
    (h.integrable_comp_mul (rW d q p D cOff cDiag a₁ a₂)
      (integrable_mul_of_memLp (hL2 a₁) (hL2 a₂))).congr (ae_of_all _ fun ω => by
        simp only; ring)]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  -- one pair
  set κ : Cfg R → ℝ := condMean P S Z (fun ω => Y a₁ ω * Y a₂ ω)
  have hYY : ∀ g : Cfg R → ℝ, ∫ ω, g (cfg S Z ω) * (Y a₁ ω * Y a₂ ω) ∂P =
      d.E fun c => g c * κ c := fun g => integral_comp_mul_mul_eq h hL2 g a₁ a₂
  have hlhs : ∫ ω, Y a₁ ω * Y a₂ ω * rW d q p D cOff cDiag a₁ a₂ (cfg S Z ω) ∂P =
      d.E fun c => rW d q p D cOff cDiag a₁ a₂ c * κ c := by
    rw [← hYY]; exact integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)
  have hcov : cov[gHat q p D S Z Y a₁, gHat q p D S Z Y a₂; P] =
      d.E (fun c => (phi q p D a₁ c * phi q p D a₂ c) * κ c) -
        (∫ ω, gHat q p D S Z Y a₁ ω ∂P) * ∫ ω, gHat q p D S Z Y a₂ ω ∂P := by
    rw [covariance_eq_sub (memLp_gHat h D hL2 a₁) (memLp_gHat h D hL2 a₂), ← hYY]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.mul_apply, gHat]; ring)
  rw [hlhs, hcov]
  obtain ⟨B, hB⟩ := h3 a₁
  obtain ⟨B', hB'⟩ := h3 a₂
  by_cases hdis : Disjoint (D a₁) (D a₂)
  · simp only [rW, hdis, ite_true, zero_mul]
    rw [show (d.E fun _ => (0 : ℝ)) = 0 from FiniteDesign.E_const _ 0]
    by_cases hpair : a₁ = a₂
    · subst hpair
      have hDe : D a₁ = ∅ := by simpa using hdis
      have hphi : ∀ c, phi q p D a₁ c = 0 := fun c => by simp [phi, phiC, hDe]
      have hg : ∫ ω, gHat q p D S Z Y a₁ ω ∂P = 0 := by
        simp [gHat, hphi]
      simp [hphi, hg]
    · -- disjoint supports factor under the product design
      have hκ : ∀ c, κ c = e a₁ c * e a₂ c := lemma_A_1_a h h4' hpair
      have hfac : d.E (fun c => phi q p D a₁ c * phi q p D a₂ c * κ c) =
          d.E (fun c => phi q p D a₁ c * e a₁ c) * d.E (fun c => phi q p D a₂ c * e a₂ c) := by
        rw [d.E_congr fun c => show phi q p D a₁ c * phi q p D a₂ c * κ c =
            (phi q p D a₁ c * e a₁ c) * (phi q p D a₂ c * e a₂ c) by rw [hκ]; ring]
        refine ExperimentLib.Statistics.DesignBased.E_mul_of_disjoint _ hdis ?_ ?_
        · exact fun c c' hc => by
            rw [phi_isLocal D a₁ c c' hc, isLocal_of_star hB c c' hc]
        · exact fun c c' hc => by
            rw [phi_isLocal D a₂ c c' hc, isLocal_of_star hB' c c' hc]
      rw [hfac, integral_gHat h D hY, integral_gHat h D hY]
      ring
  · simp only [rW, hdis, ite_false]
    have hne₁ : (D a₁).Nonempty := Finset.nonempty_of_ne_empty fun h0 => hdis (by simp [h0])
    have hne₂ : (D a₂).Nonempty := Finset.nonempty_of_ne_empty fun h0 => hdis (by simp [h0])
    by_cases hpair : a₁ = a₂
    · subst hpair
      simp only [ite_true]
      rw [integral_gHat_eq h D hY hne₁ hB]
      have hκ : ∀ c, κ c = e a₁ c * e a₁ c + ∫ ω, err P S Z Y a₁ ω * err P S Z Y a₁ ω ∂P :=
        condMean_sq h hYm hL2 h4 a₁
      set s2 := ∫ ω, err P S Z Y a₁ ω * err P S Z Y a₁ ω ∂P
      have hcorr : d.E (fun c => corr d (mDiag D a₁) (cDiag a₁) c * κ c) = B 2 * B 2 := by
        rw [d.E_congr fun c => show corr d (mDiag D a₁) (cDiag a₁) c * κ c =
            corr d (mDiag D a₁) (cDiag a₁) c * ((B 0 * B 0 + s2) + ∑ i, ![2 * B 0 * B 1,
              2 * B 0 * B 2, B 1 * B 1, 2 * B 1 * B 2, B 2 * B 2] i * mDiag D a₁ i c) by
          rw [hκ, hB, sq_eq_diag]; ring]
        rw [E_corr_mul_expand d (hDiag a₁ hne₁)]
        simp [uLast, Fin.last]
      rw [d.E_congr fun c => sub_mul _ _ (κ c), FiniteDesign.E_sub, hcorr]
    · simp only [hpair, ite_false]
      rw [integral_gHat_eq h D hY hne₁ hB, integral_gHat_eq h D hY hne₂ hB']
      have hκ : ∀ c, κ c = e a₁ c * e a₂ c := lemma_A_1_a h h4' hpair
      have hcorr : d.E (fun c => corr d (mOff D a₁ a₂) (cOff a₁ a₂) c * κ c) = B 2 * B' 2 := by
        rw [d.E_congr fun c => show corr d (mOff D a₁ a₂) (cOff a₁ a₂) c * κ c =
            corr d (mOff D a₁ a₂) (cOff a₁ a₂) c * (B 0 * B' 0 + ∑ i, ![B 1 * B' 0, B 2 * B' 0,
              B 0 * B' 1, B 0 * B' 2, B 1 * B' 1, B 1 * B' 2, B 2 * B' 1, B 2 * B' 2] i *
                mOff D a₁ a₂ i c) by rw [hκ, hB, hB', mul_eq_off]]
        rw [E_corr_mul_expand d (hOff a₁ a₂ hpair hdis)]
        simp [uLast, Fin.last]
      rw [d.E_congr fun c => sub_mul _ _ (κ c), FiniteDesign.E_sub, hcorr]

/-- **Theorem 3.5, first claim, with the paper's `c = Σ⁻¹ u`.** Under A1, A3* and A4*, with
measurable square-integrable outcomes, if every monomial covariance matrix `Σ` of an
overlapping pair is invertible (a consequence of A6), then `E[V̂] = Var(τ̂_EARL)` for the
estimator with `c = Σ⁻¹ u`. -/
theorem integral_vHat_inv (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (hYm : ∀ a, Measurable (Y a)) (hL2 : ∀ a, MemLp (Y a) 2 P)
    (h3 : Assumption3Star D (eOf P S Z Y)) (h4 : Assumption4Star P S Z Y)
    (hOff : ∀ a₁ a₂, a₁ ≠ a₂ → ¬ Disjoint (D a₁) (D a₂) →
      IsUnit (Matrix.of fun i j => h.design.Cov (mOff D a₁ a₂ i) (mOff D a₁ a₂ j)).det)
    (hDiag : ∀ a, (D a).Nonempty →
      IsUnit (Matrix.of fun i j => h.design.Cov (mDiag D a i) (mDiag D a j)).det) :
    ∫ ω, vHat h.design q p D (cOffInv h.design D) (cDiagInv h.design D) S Z Y ω ∂P =
      variance (earlRV q p D S Z Y) P :=
  integral_vHat h D hYm hL2 h3 h4
    (fun a₁ a₂ hne hdis => isCalibrated_inv_mulVec _ _ _ (hOff a₁ a₂ hne hdis))
    (fun a ha => isCalibrated_inv_mulVec _ _ _ (hDiag a ha))

/-! ### Randomisation inference under the strong null (Theorem 3.6, Step 1) -/

/-- The strong null `H₀*` (eq. (20)): every `e_a` is constant in `(s, z)`. -/
def StrongNull (e : A → Cfg R → ℝ) : Prop := ∀ a, ∃ k : ℝ, ∀ c, e a c = k

/-- **Theorem 3.6, Step 1.** Under A1 and A4*, with measurable square-integrable outcomes and
the strong null `H₀*`,
`Var(τ̂_EARL) = N⁻² ∑_{a₁,a₂} E[φ_{a₁} φ_{a₂}] E[Y_{a₁} Y_{a₂}]`, the variance that
re-randomisation reproduces. -/
theorem variance_earlRV_strongNull (h : Assumption1 q p P S Z) (D : A → Finset R)
    {Y : A → Ω → ℝ} (hYm : ∀ a, Measurable (Y a)) (hL2 : ∀ a, MemLp (Y a) 2 P)
    (h4 : Assumption4Star P S Z Y) (hnull : StrongNull (eOf P S Z Y)) :
    variance (earlRV q p D S Z Y) P = (1 / (Fintype.card A : ℝ)) ^ 2 *
      ∑ a₁, ∑ a₂, h.design.E (fun c => phi q p D a₁ c * phi q p D a₂ c) *
        ∫ ω, Y a₁ ω * Y a₂ ω ∂P := by
  have hY : ∀ a, Integrable (Y a) P := fun a => (hL2 a).integrable one_le_two
  choose k hk using hnull
  have hYk : ∀ a ω, Y a ω = k a + err P S Z Y a ω := fun a ω => by
    simp only [err, hk]; ring
  have hg0 : ∀ a, ∫ ω, gHat q p D S Z Y a ω ∂P = 0 := fun a => by
    rw [integral_gHat h D hY]
    rw [h.design.E_congr fun c => show phi q p D a c * eOf P S Z Y a c = k a * phi q p D a c by
      rw [hk]; ring, FiniteDesign.E_const_mul]
    have := E_phi h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a
    simp only [Assumption1.design] at *
    rw [this, mul_zero]
  rw [variance_earlRV_eq_sum_cov h D hL2]
  congr 1
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
  rw [covariance_eq_sub (memLp_gHat h D hL2 a₁) (memLp_gHat h D hL2 a₂), hg0, hg0, mul_zero,
    sub_zero]
  have hind : IndepFun (fun ω => Y a₁ ω * Y a₂ ω) (cfg S Z) P := by
    have := h4.2.comp (φ := fun x : A → ℝ => (k a₁ + x a₁) * (k a₂ + x a₂)) (ψ := id)
      (by fun_prop) measurable_id
    have hfun : (fun ω => Y a₁ ω * Y a₂ ω) = (fun x : A → ℝ => (k a₁ + x a₁) * (k a₂ + x a₂)) ∘
        (fun ω a => err P S Z Y a ω) := by
      funext ω; simp only [Function.comp_apply, ← hYk]
    rw [hfun]
    exact this
  have hκ : ∀ c, condMean P S Z (fun ω => Y a₁ ω * Y a₂ ω) c = ∫ ω, Y a₁ ω * Y a₂ ω ∂P :=
    condMean_of_indepFun h ((hYm a₁).mul (hYm a₂)) hind
  calc ∫ ω, (gHat q p D S Z Y a₁ * gHat q p D S Z Y a₂) ω ∂P
      = ∫ ω, (fun c => phi q p D a₁ c * phi q p D a₂ c) (cfg S Z ω) * (Y a₁ ω * Y a₂ ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.mul_apply, gHat]; ring)
    _ = h.design.E fun c => (phi q p D a₁ c * phi q p D a₂ c) *
          condMean P S Z (fun ω => Y a₁ ω * Y a₂ ω) c :=
        integral_comp_mul_mul_eq h hL2 (fun c => phi q p D a₁ c * phi q p D a₂ c) a₁ a₂
    _ = _ := by simp_rw [hκ]; rw [FiniteDesign.E_mul_const]

end ExperimentLib.Kurennoy
