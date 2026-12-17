module

public import ExperimentLib.Papers.Kurennoy.Witness

/-!
# Second moments: Lemmas A.1 and A.2

## Main results

* `condMean_sub`, `condMean_add`, `condMean_comp_mul`: the conditional mean given `(S, Z) = c` is
  linear and pulls out functions of `(S, Z)`.
* `lemma_A_1_a`: under A4, `E[Y_a Y_{a'} | S, Z] = e_a e_{a'}` for `a ≠ a'`.
* `integral_comp_mul_mul_eq`: `E[g(S, Z) Y_a Y_{a'}] = E_design[g m_{a a'}]`.
* `lemma_A_1_b`: under A1–A4, `E[(γ̂_a - γ_a)(γ̂_{a'} - γ_{a'})] = 0` when
  `D(a) ∩ D(a') = ∅`.
* `dA`, `dR`, `Kw`, `abs_phi_le` (**Lemma A.2**): `|φ_a| ≤ K_w = d_A/(q p(1-p))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Causalean.Experimentation.DesignBased
open ExperimentLib.Statistics.DesignBased

namespace ExperimentLib.Kurennoy

open Bipartite (ind)

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {q p : ℝ} {S Z : Ω → R → Bool}

/-! ### The conditional mean is linear -/

omit [DecidableEq R] [IsProbabilityMeasure P] in
lemma condMean_sub {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c : Cfg R) :
    condMean P S Z (fun ω => f ω - g ω) c = condMean P S Z f c - condMean P S Z g c := by
  simp only [condMean, setAverage_eq, smul_eq_mul]
  rw [integral_sub hf.integrableOn hg.integrableOn, mul_sub]

omit [DecidableEq R] [IsProbabilityMeasure P] in
lemma condMean_add {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c : Cfg R) :
    condMean P S Z (fun ω => f ω + g ω) c = condMean P S Z f c + condMean P S Z g c := by
  simp only [condMean, setAverage_eq, smul_eq_mul]
  rw [integral_add hf.integrableOn hg.integrableOn, mul_add]

omit [DecidableEq R] [IsProbabilityMeasure P] in
lemma condMean_comp_mul (h : Assumption1 q p P S Z) (g : Cfg R → ℝ) (f : Ω → ℝ) (c : Cfg R) :
    condMean P S Z (fun ω => g (cfg S Z ω) * f ω) c = g c * condMean P S Z f c :=
  setAverage_comp_mul_fiber h.measurable_cfg g f c

/-- The `L²` product of two outcomes is integrable. -/
lemma integrable_mul_of_memLp {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-! ### Lemma A.1 -/

/-- **Lemma A.1(a).** Under A1 and A4, `E[Y_a Y_{a'} | S, Z] = e_a(S, Z) e_{a'}(S, Z)` for
`a ≠ a'`, at every configuration. -/
theorem lemma_A_1_a (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ} (h4 : Assumption4 P S Z Y)
    {a a' : A} (hpair : a ≠ a') (c : Cfg R) :
    condMean P S Z (fun ω => Y a ω * Y a' ω) c = eOf P S Z Y a c * eOf P S Z Y a' c := by
  obtain ⟨hL2, hunc⟩ := h4
  have hI : ∀ b, Integrable (Y b) P := fun b => (hL2 b).integrable one_le_two
  set e := eOf P S Z Y
  have hε0 : ∀ b, condMean P S Z (err P S Z Y b) c = 0 := fun b => by
    show condMean P S Z (fun ω => Y b ω - e b (cfg S Z ω)) c = 0
    rw [condMean_sub (hI b) (h.integrable_comp (e b)), condMean_comp_cfg h]
    simp [e, eOf]
  have hexp : (fun ω => err P S Z Y a ω * err P S Z Y a' ω) = fun ω =>
      ((Y a ω * Y a' ω - e a (cfg S Z ω) * Y a' ω) - e a' (cfg S Z ω) * Y a ω) +
        (fun c => e a c * e a' c) (cfg S Z ω) := by
    funext ω; simp only [err, e]; ring
  have hu := hunc a a' hpair c
  have hYY := integrable_mul_of_memLp (hL2 a) (hL2 a')
  have i1 : Integrable (fun ω => Y a ω * Y a' ω - e a (cfg S Z ω) * Y a' ω) P :=
    hYY.sub (h.integrable_comp_mul _ (hI a'))
  have i2 : Integrable (fun ω => Y a ω * Y a' ω - e a (cfg S Z ω) * Y a' ω -
      e a' (cfg S Z ω) * Y a ω) P := i1.sub (h.integrable_comp_mul _ (hI a))
  rw [hε0, hε0, mul_zero, hexp,
    condMean_add (f := fun ω => Y a ω * Y a' ω - e a (cfg S Z ω) * Y a' ω -
      e a' (cfg S Z ω) * Y a ω) (g := fun ω => (fun c => e a c * e a' c) (cfg S Z ω)) i2
      (h.integrable_comp (fun c => e a c * e a' c)),
    condMean_sub (f := fun ω => Y a ω * Y a' ω - e a (cfg S Z ω) * Y a' ω)
      (g := fun ω => e a' (cfg S Z ω) * Y a ω) i1 (h.integrable_comp_mul _ (hI a)),
    condMean_sub (f := fun ω => Y a ω * Y a' ω) (g := fun ω => e a (cfg S Z ω) * Y a' ω) hYY
      (h.integrable_comp_mul _ (hI a')),
    condMean_comp_mul h, condMean_comp_mul h,
    condMean_comp_cfg h (fun c => e a c * e a' c)] at hu
  simp only [e, eOf] at hu ⊢
  linarith

/-- `E[g(S, Z) Y_a Y_{a'}] = E_design[g · E[Y_a Y_{a'} | ·]]` under A1, for `L²` outcomes. -/
lemma integral_comp_mul_mul_eq (h : Assumption1 q p P S Z) {Y : A → Ω → ℝ}
    (hL2 : ∀ a, MemLp (Y a) 2 P) (g : Cfg R → ℝ) (a a' : A) :
    ∫ ω, g (cfg S Z ω) * (Y a ω * Y a' ω) ∂P =
      h.design.E fun c => g c * condMean P S Z (fun ω => Y a ω * Y a' ω) c :=
  integral_comp_mul_eq_E h (integrable_mul_of_memLp (hL2 a) (hL2 a')) g

/-- Under A2(i), a unit with no connections has `γ_a = 0` and `φ_a = 0`. -/
lemma gammaA_eq_zero_of_isolated {Da : Finset R} {f : Cfg R → ℝ} (hloc : IsLocal Da f)
    (hD : Da = ∅) : gammaA f = 0 := by
  have hconst : ∀ c, f c = f (fun _ => (true, true)) := fun c => hloc _ _ (by simp [hD])
  simp only [gammaA, muA]
  simp_rw [hconst, ← Finset.sum_mul]
  have h11 : ∑ c : Cfg R, wt 1 1 c = 1 := (des (R := R) 1 1 zero_le_one le_rfl zero_le_one
    le_rfl).p_sum
  have h10 : ∑ c : Cfg R, wt 1 0 c = 1 := (des (R := R) 1 0 zero_le_one le_rfl le_rfl
    zero_le_one).p_sum
  rw [h11, h10, sub_self]

/-- **Lemma A.1(b).** Under A1, A2, A3 and A4, the unit-level errors of two units with no
common randomisation unit are uncorrelated: `E[(γ̂_a - γ_a)(γ̂_{a'} - γ_{a'})] = 0`. -/
theorem lemma_A_1_b (h : Assumption1 q p P S Z) (D : A → Finset R) {Y : A → Ω → ℝ}
    (h2 : Assumption2 D (eOf P S Z Y)) (h3 : Assumption3 (eOf P S Z Y))
    (h4 : Assumption4 P S Z Y) {a a' : A} (hD : Disjoint (D a) (D a')) :
    ∫ ω, (phi q p D a (cfg S Z ω) * Y a ω - gammaA (eOf P S Z Y a)) *
      (phi q p D a' (cfg S Z ω) * Y a' ω - gammaA (eOf P S Z Y a')) ∂P = 0 := by
  have hL2 := h4.1
  have hI : ∀ b, Integrable (Y b) P := fun b => (hL2 b).integrable one_le_two
  set e := eOf P S Z Y
  set γ := fun b => gammaA (e b)
  by_cases hpair : a = a'
  · -- then `D(a) = ∅`, so `φ_a = 0` and `γ_a = 0`
    subst hpair
    have hDe : D a = ∅ := by simpa using hD
    have hphi : ∀ c, phi q p D a c = 0 := fun c => by simp [phi, phiC, hDe]
    have hγ : γ a = 0 := gammaA_eq_zero_of_isolated (h2 a).1 hDe
    simp [hphi, γ] at hγ ⊢
    simp [hγ]
  have hEg : ∀ b, ∫ ω, phi q p D b (cfg S Z ω) * Y b ω ∂P = γ b := fun b =>
    remark_1 h D hI h2 h3 b
  have hprod : ∫ ω, (phi q p D a (cfg S Z ω) * Y a ω) * (phi q p D a' (cfg S Z ω) * Y a' ω) ∂P
      = γ a * γ a' := by
    have hpt : (fun ω => (phi q p D a (cfg S Z ω) * Y a ω) * (phi q p D a' (cfg S Z ω) * Y a' ω))
        = fun ω => (fun c => phi q p D a c * phi q p D a' c) (cfg S Z ω) * (Y a ω * Y a' ω) := by
      funext ω; ring
    rw [hpt]
    refine (integral_comp_mul_mul_eq h hL2 (fun c => phi q p D a c * phi q p D a' c) a a').trans ?_
    simp_rw [lemma_A_1_a h h4 hpair]
    rw [FiniteDesign.E_congr _ (fun c => show phi q p D a c * phi q p D a' c * (e a c * e a' c)
      = (phi q p D a c * e a c) * (phi q p D a' c * e a' c) by ring)]
    rw [show h.design = dA1 h.q_pos h.q_lt_one h.p_pos h.p_lt_one from rfl]
    erw [E_mul_of_disjoint _ hD (F := fun c => phi q p D a c * e a c)
        (G := fun c => phi q p D a' c * e a' c)
        (fun c c' hc => by simp only; rw [phi_isLocal D a c c' hc, (h2 a).1 c c' hc])
        (fun c c' hc => by simp only; rw [phi_isLocal D a' c c' hc, (h2 a').1 c c' hc])]
    exact congrArg₂ (· * ·)
      (E_phi_mul_eq_gammaA h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a (h2 a).1 (h3 a))
      (E_phi_mul_eq_gammaA h.q_pos h.q_lt_one h.p_pos h.p_lt_one D a' (h2 a').1 (h3 a'))
  have hint : ∀ b, Integrable (fun ω => phi q p D b (cfg S Z ω) * Y b ω) P := fun b =>
    h.integrable_comp_mul _ (hI b)
  have hint2 : Integrable (fun ω => (phi q p D a (cfg S Z ω) * Y a ω) *
      (phi q p D a' (cfg S Z ω) * Y a' ω)) P := by
    have := h.integrable_comp_mul (fun c => phi q p D a c * phi q p D a' c)
      (integrable_mul_of_memLp (hL2 a) (hL2 a'))
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only; ring
  have hexp : (fun ω => (phi q p D a (cfg S Z ω) * Y a ω - γ a) *
      (phi q p D a' (cfg S Z ω) * Y a' ω - γ a')) = fun ω =>
      ((phi q p D a (cfg S Z ω) * Y a ω) * (phi q p D a' (cfg S Z ω) * Y a' ω)
        - γ a' * (phi q p D a (cfg S Z ω) * Y a ω)) -
        (γ a * (phi q p D a' (cfg S Z ω) * Y a' ω) - γ a * γ a') := by
    funext ω; ring
  rw [hexp, integral_sub, integral_sub, integral_sub, integral_const_mul,
    integral_const_mul, hprod, hEg, hEg]
  · simp; ring
  all_goals first
    | exact hint2 | exact (hint a).const_mul _ | exact (hint a').const_mul _
    | exact integrable_const _ | exact hint2.sub ((hint a).const_mul _)
    | exact ((hint a').const_mul _).sub (integrable_const _)

/-! ### Lemma A.2 -/

/-- The maximum number of randomisation units joined to one analysis unit. -/
def dA (D : A → Finset R) : ℕ := univ.sup fun a => (D a).card

/-- The maximum number of analysis units joined to one randomisation unit. -/
def dR (D : A → Finset R) : ℕ := univ.sup fun r => (univ.filter fun a => r ∈ D a).card

/-- The weight bound `K_w = d_A/(q p(1-p))` (eq. (23)). -/
noncomputable def Kw (q p : ℝ) (D : A → Finset R) : ℝ := dA D / (q * (p * (1 - p)))

omit [DecidableEq R] [DecidableEq A] in
lemma card_le_dA (D : A → Finset R) (a : A) : (D a).card ≤ dA D :=
  Finset.le_sup (f := fun a => (D a).card) (Finset.mem_univ a)

/-- **Lemma A.2.** For `q, p ∈ (0, 1)` (Assumption A1), `|φ_a| ≤ K_w` at every configuration. -/
theorem abs_phi_le (hq0 : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (D : A → Finset R) (a : A)
    (c : Cfg R) : |phi q p D a c| ≤ Kw q p D := by
  have hpp : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hterm : ∀ r, |wEarl q (c r).1 * zt p (c r).2| ≤ 1 / (q * (p * (1 - p))) := by
    intro r
    rw [abs_mul, wEarl, zt, abs_div, abs_div, abs_of_pos hq0, abs_of_pos hpp]
    have h1 : |ind (c r).1| ≤ 1 := by cases (c r).1 <;> simp [ind]
    have h2 : |ind (c r).2 - p| ≤ 1 := by
      cases (c r).2 <;> simp [ind] <;> rw [abs_le] <;> constructor <;> linarith
    calc |ind (c r).1| / q * (|ind (c r).2 - p| / (p * (1 - p)))
        ≤ 1 / q * (1 / (p * (1 - p))) := by gcongr
      _ = 1 / (q * (p * (1 - p))) := by field_simp
  calc |phi q p D a c| ≤ ∑ r ∈ D a, |wEarl q (c r).1 * zt p (c r).2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ D a, 1 / (q * (p * (1 - p))) := Finset.sum_le_sum fun r _ => hterm r
    _ = (D a).card * (1 / (q * (p * (1 - p)))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ dA D * (1 / (q * (p * (1 - p)))) := by
        gcongr; exact_mod_cast card_le_dA D a
    _ = Kw q p D := by rw [Kw]; ring

lemma Kw_nonneg (hq0 : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (D : A → Finset R) : 0 ≤ Kw q p D := by
  have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  unfold Kw; positivity

end ExperimentLib.Kurennoy
